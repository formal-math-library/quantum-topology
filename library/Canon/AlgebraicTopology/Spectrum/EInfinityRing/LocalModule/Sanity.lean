import Canon.AlgebraicTopology.Spectrum.EInfinityRing.LocalModule
import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Local modules over an `E∞`-ring: tests

For a principal ideal `(t)` a module is local if and only if `t` acts on it by an isomorphism. The
modules over a discrete ring form its derived category, where the ordinary modules that are local
for `(t)` are those on which multiplication by `t` is a bijection.
-/

noncomputable section

namespace ComplementaryLemmas.LocalModuleTests

universe u v w

open CategoryTheory Limits Pretriangulated

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproductsOfShape ℕ C]
  {R : Type w} [CommRing R] [Linear R C]

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasCoproductsOfShape ℕ C] in
theorem smul_id_comp (t : R) {M N : C} (f : M ⟶ N) : (t • 𝟙 M) ≫ f = t • f := by
  rw [Linear.smul_comp, Category.id_comp]

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasCoproductsOfShape ℕ C] in
theorem comp_smul_id (t : R) {M N : C} (f : M ⟶ N) : f ≫ (t • 𝟙 N) = t • f := by
  rw [Linear.comp_smul, Category.comp_id]

theorem isZero_telescope_iff (X : ℕ → C) (f : ∀ i, X i ⟶ X (i + 1)) :
    IsZero (telescope X f) ↔ IsIso (𝟙 (∐ X) - telescopeShift X f) :=
  Triangle.isZero₃_iff_isIso₁ _ (distinguished_cocone_triangle
    (𝟙 (∐ X) - telescopeShift X f)).choose_spec.choose_spec.choose_spec

/-- The telescope of an object on which the square of `t` is zero vanishes. -/
theorem isZero_telescope_of_sq {N : C} {t : R} (h : (t * t) • 𝟙 N = 0) :
    IsZero (telescope (fun _ => N) fun _ => t • 𝟙 N) := by
  rw [isZero_telescope_iff]
  have hS : telescopeShift (fun _ : ℕ => N) (fun _ => t • 𝟙 N) ≫
      telescopeShift (fun _ : ℕ => N) (fun _ => t • 𝟙 N) = 0 := by
    refine Sigma.hom_ext _ _ fun k => ?_
    simp only [telescopeShift, colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc,
      colimit.ι_desc, comp_zero]
    rw [← Category.assoc, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id, h,
      zero_comp]
  generalize telescopeShift (fun _ : ℕ => N) (fun _ => t • 𝟙 N) = S at hS
  exact ⟨𝟙 _ + S, by simp [Preadditive.sub_comp, Preadditive.comp_add, hS],
    by simp [Preadditive.comp_sub, Preadditive.add_comp, hS]⟩

/-- If `t` acts by an isomorphism on `Z`, there are no maps to `Z` from an object with vanishing
telescope for `t`. -/
theorem eq_zero_of_isZero_telescope {N Z : C} {t : R} [IsIso (t • 𝟙 Z)]
    (h : IsZero (telescope (fun _ => N) fun _ => t • 𝟙 N)) (f : N ⟶ Z) : f = 0 := by
  have := (isZero_telescope_iff _ _).1 h
  let u : ℕ → (N ⟶ Z) := fun k => Nat.rec f (fun _ g => g ≫ inv (t • 𝟙 Z)) k
  have hu (k : ℕ) : t • u (k + 1) = u k := by
    change t • (u k ≫ inv (t • 𝟙 Z)) = u k
    rw [← Linear.comp_smul, ← Category.comp_id (t • inv (t • 𝟙 Z)), Linear.smul_comp,
      ← Linear.comp_smul, IsIso.inv_hom_id, Category.comp_id]
  have hF : (𝟙 (∐ fun _ : ℕ => N) - telescopeShift (fun _ => N) fun _ => t • 𝟙 N) ≫
      Sigma.desc u = 0 := by
    refine Sigma.hom_ext _ _ fun k => ?_
    simp [telescopeShift, Preadditive.sub_comp, hu]
  have hF' : Sigma.desc u = 0 := (cancel_epi _).1 (hF.trans comp_zero.symm)
  exact (Sigma.ι_desc u 0).symm.trans ((congrArg (Sigma.ι (fun _ : ℕ => N) 0 ≫ ·) hF').trans
    comp_zero)

/-- For a principal ideal `(t)` a module is local if and only if `t` acts by an isomorphism. -/
theorem isLocalModule_span_singleton_iff [∀ n : ℤ, (shiftFunctor C n).Linear R] (t : R) (M : C) :
    IsLocalModule (Ideal.span {t}) M ↔ IsIso (t • 𝟙 M) := by
  constructor
  · intro h
    obtain ⟨N, i, p, hT⟩ := distinguished_cocone_triangle (t • 𝟙 M)
    have hi : t • i = 0 := (smul_id_comp t i).symm.trans (comp_distTriang_mor_zero₁₂ _ hT)
    have hp : t • p = 0 := by
      have h : p ≫ (t • 𝟙 M)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
      rwa [Functor.map_smul, CategoryTheory.Functor.map_id, comp_smul_id] at h
    obtain ⟨g, hg⟩ : ∃ g : M⟦(1 : ℤ)⟧ ⟶ N, t • 𝟙 N = p ≫ g :=
      Triangle.yoneda_exact₃ _ hT (t • 𝟙 N) ((comp_smul_id t i).trans hi)
    have hN : (t * t) • 𝟙 N = 0 := by
      rw [mul_smul, hg, ← Linear.smul_comp, hp, zero_comp]
    have hp0 : p = 0 := by
      refine (h N (fun s hs => isZero_telescope_of_sq ?_) 1).elim p 0
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hs
      rw [mul_mul_mul_comm, mul_smul, hN, smul_zero]
    have : Mono (t • 𝟙 M) := Triangle.mono₁ _ hT hp0
    have := isSplitMono_of_mono (t • 𝟙 M)
    have h' : (t • 𝟙 M) ≫ retraction (t • 𝟙 M) = 𝟙 M := IsSplitMono.id _
    exact ⟨retraction (t • 𝟙 M), h', (comp_smul_id t _).trans ((smul_id_comp t _).symm.trans h')⟩
  · intro h N hN n
    have : IsIso (t • 𝟙 (M⟦n⟧)) := by
      rw [← CategoryTheory.Functor.map_id, ← Functor.map_smul]
      infer_instance
    have h0 := hN t (Ideal.mem_span_singleton_self t)
    exact ⟨fun f g => (eq_zero_of_isZero_telescope h0 f).trans
      (eq_zero_of_isZero_telescope h0 g).symm⟩

/-- A module that is local for an ideal is local for every larger ideal. -/
theorem IsLocalModule.mono {I J : Ideal R} (h : I ≤ J) {M : C} (hM : IsLocalModule I M) :
    IsLocalModule J M :=
  fun N hN => hM N fun t ht => hN t (h ht)

/-- A module is local for the zero ideal if and only if it is zero. -/
theorem isLocalModule_bot_iff (M : C) : IsLocalModule (⊥ : Ideal R) M ↔ IsZero M := by
  constructor
  · intro h
    have h0 := h (M⟦(0 : ℤ)⟧) (fun t ht => isZero_telescope_of_sq (by
      rw [Ideal.mem_bot.1 ht, mul_zero, zero_smul])) 0
    exact ((IsZero.iff_id_eq_zero _).2 (h0.elim _ _)).of_iso ((shiftFunctorZero C ℤ).symm.app M)
  · exact fun h N _ n => ⟨fun f g => ((shiftFunctor C n).map_isZero h).eq_of_tgt f g⟩

end General

section Discrete

variable {R : Type} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{0} R)]

/-- Over a discrete ring an ordinary module is local for the ideal `(t)` if and only if
multiplication by `t` is a bijection of the module. -/
theorem isLocalModule_single_iff (t : R) (N : ModuleCat.{0} R) :
    IsLocalModule (Ideal.span {t}) ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj N) ↔
      Function.Bijective fun x : N => t • x := by
  rw [isLocalModule_span_singleton_iff, ← CategoryTheory.Functor.map_id, ← Functor.map_smul,
    isIso_iff_of_reflects_iso, ConcreteCategory.isIso_iff_bijective]
  rfl

/-- Over a discrete ring an ordinary module is `p`-local if and only if every prime number other
than `p` acts on it by a bijection. -/
theorem isPLocalModule_single_iff (p : ℕ) (N : ModuleCat.{0} R) :
    IsPLocalModule R p ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj N) ↔
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → Function.Bijective fun x : N => (ℓ : R) • x :=
  forall₃_congr fun ℓ _ _ => isLocalModule_single_iff (ℓ : R) N

/-- The field of rational numbers, as a module over itself, is local for every prime number. -/
example [HasDerivedCategory.{w} (ModuleCat.{0} ℚ)] (p : ℕ) :
    IsPLocalModule ℚ p ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj
      (ModuleCat.of ℚ ℚ)) :=
  (isPLocalModule_single_iff p _).2 fun ℓ hℓ _ => by
    have h0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
    exact ⟨fun _ _ h => mul_left_cancel₀ h0 h, fun x => ⟨(x : ℚ) / ℓ, mul_div_cancel₀ x h0⟩⟩

/-- The Gaussian integers, as a module over themselves, are local for no prime number. -/
example [HasDerivedCategory.{w} (ModuleCat.{0} GaussianInt)] (p : ℕ) :
    ¬IsPLocalModule GaussianInt p ((DerivedCategory.singleFunctor (ModuleCat.{0} GaussianInt) 0).obj
      (ModuleCat.of GaussianInt GaussianInt)) := fun h => by
  obtain ⟨ℓ, hp, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
  obtain ⟨x, hx⟩ := ((isPLocalModule_single_iff p _).1 h ℓ hℓ (by omega)).2 (1 : GaussianInt)
  have h1 : (ℓ : ℤ) * Zsqrtd.re x = 1 := by
    simpa using congrArg Zsqrtd.re (hx : (ℓ : GaussianInt) * x = 1)
  exact hℓ.one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 ⟨_, h1.symm⟩))

end Discrete

end ComplementaryLemmas.LocalModuleTests

end
