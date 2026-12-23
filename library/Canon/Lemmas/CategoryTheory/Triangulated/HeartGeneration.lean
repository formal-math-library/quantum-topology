import Canon.Lemmas.CategoryTheory.Triangulated.DirectSummands
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Canon.Lemmas.CategoryTheory.Triangulated.ResidueFieldGeneration

/-!
# Objects over all primes generate

Let `U` be a compact generator of a triangulated category, without maps from `U⟦n⟧` to `U` for `n`
negative or large, and `A` a noetherian ring such that the objects with maps from `U` in degree zero
alone are the modules over `A`.  An object of this kind lies over a prime ideal if the elements of
the ideal act on it by zero and the others invertibly.  A localising subcategory that contains a
non-zero object over each prime ideal is everything.

## Main definitions and results

* `CategoryTheory.Triangulated.IsResidueObject`: objects over a prime ideal.
* `CategoryTheory.Triangulated.exists_triangle_of_shortExact`: short exact sequences are triangles.
* `CategoryTheory.Triangulated.preservesCoproducts_of_heart`: sums of modules are sums.
* `CategoryTheory.Triangulated.forall_of_prime_objects`: generation.
-/

universe w v u

open CategoryTheory Limits Pretriangulated Opposite DirectSum

namespace CategoryTheory.Triangulated

open CompactLocalizing

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {U : C}

/-- Isomorphisms are detected by the shifts of an object that detects zero objects. -/
theorem isIso_of_bijective_shift (hgen : ∀ X : C, (∀ (n : ℤ) (f : U⟦n⟧ ⟶ X), f = 0) → IsZero X)
    {X Y : C} (f : X ⟶ Y) (hf : ∀ n : ℤ, Function.Bijective fun a : U⟦n⟧ ⟶ X => a ≫ f) :
    IsIso f :=
  isIso_of_bijective_of_detects (fun n : ℤ => U⟦n⟧)
    (fun i n => ⟨i + n, ⟨(shiftFunctorAdd C i n).app U⟩⟩) (fun Z hZ => hgen Z hZ) f hf

omit [HasZeroObject C] [Pretriangulated C] in
/-- Vanishing of maps from a shift is stable under shifts. -/
theorem forall_hom_shift_eq_zero {X : C} {m k m' : ℤ} (h : m + k = m')
    (hX : ∀ f : U⟦m⟧ ⟶ X, f = 0) (f : U⟦m'⟧ ⟶ X⟦k⟧) : f = 0 := by
  let s : (U⟦m⟧)⟦k⟧ ≅ U⟦m'⟧ := (shiftFunctorAdd' C m k m' h).symm.app U
  obtain ⟨g, hg⟩ := (shiftFunctor C k).map_surjective (s.hom ≫ f)
  rw [← cancel_epi s.hom, ← hg, hX g, Functor.map_zero, comp_zero]

variable {A : Type w} [CommRing A] {Φ : ModuleCat.{w} A ⥤ C}

section Functor

variable [Φ.PreservesZeroMorphisms]
  (hgen : ∀ X : C, (∀ (n : ℤ) (f : U⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (e : ∀ V, (U⟦(0 : ℤ)⟧ ⟶ Φ.obj V) ≃+ V)
  (he : ∀ {V W : ModuleCat.{w} A} (f : V ⟶ W) (a : U⟦(0 : ℤ)⟧ ⟶ Φ.obj V),
    e W (a ≫ Φ.map f) = f (e V a))
  (hdeg : ∀ (n : ℤ), n ≠ 0 → ∀ (V : ModuleCat.{w} A) (f : U⟦n⟧ ⟶ Φ.obj V), f = 0)

include hgen he hdeg

/-- Short exact sequences of modules go to triangles. -/
theorem exists_triangle_of_shortExact (S : ShortComplex (ModuleCat.{w} A)) (hS : S.ShortExact) :
    ∃ δ : Φ.obj S.X₃ ⟶ (Φ.obj S.X₁)⟦(1 : ℤ)⟧,
      Triangle.mk (Φ.map S.f) (Φ.map S.g) δ ∈ distTriang C := by
  have hf : Function.Injective S.f := (ModuleCat.mono_iff_injective _).1 hS.mono_f
  have hg : Function.Surjective S.g := (ModuleCat.epi_iff_surjective _).1 hS.epi_g
  obtain ⟨Z, q, δ, hT⟩ := distinguished_cocone_triangle (Φ.map S.f)
  have h0 : Φ.map S.f ≫ Φ.map S.g = 0 := by rw [← Φ.map_comp, S.zero, Φ.map_zero]
  obtain ⟨h, hh⟩ : ∃ h, Φ.map S.g = q ≫ h := Triangle.yoneda_exact₂ _ hT _ h0
  have : IsIso h := by
    refine isIso_of_bijective_shift hgen h fun n => ⟨fun a b hab => sub_eq_zero.1 ?_, fun b => ?_⟩
    · obtain ⟨c, hc⟩ : ∃ c, c = a - b := ⟨_, rfl⟩
      have hch : c ≫ h = 0 := by rw [hc, Preadditive.sub_comp]; exact sub_eq_zero.2 hab
      have hcδ : c ≫ δ = 0 := by
        by_cases hn : n = 1
        · subst hn
          let s : (U⟦(0 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ U⟦(1 : ℤ)⟧ :=
            (shiftFunctorAdd' C (0 : ℤ) 1 1 (by norm_num)).symm.app U
          obtain ⟨d, hd⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (s.hom ≫ c ≫ δ)
          have h1 : δ ≫ (Φ.map S.f)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
          have h2 : d ≫ Φ.map S.f = 0 := (shiftFunctor C (1 : ℤ)).map_injective (by
            rw [Functor.map_comp, hd, Category.assoc, Category.assoc, h1, comp_zero, comp_zero,
              Functor.map_zero])
          have h3 : d = 0 := (e _).injective (hf (by
            rw [← he, h2, map_zero, map_zero, map_zero]))
          rw [h3, Functor.map_zero] at hd
          rw [← cancel_epi s.hom, ← hd, comp_zero]
        · exact forall_hom_shift_eq_zero (sub_add_cancel n 1)
            (fun f => hdeg (n - 1) (by omega) _ f) _
      obtain ⟨d, hd⟩ : ∃ d, c = d ≫ q := Triangle.coyoneda_exact₃ _ hT c hcδ
      rw [← hc, hd]
      by_cases hn : n = 0
      · subst hn
        have h1 : S.g (e _ d) = 0 := by
          rw [← he, hh, ← Category.assoc, ← hd, hch, map_zero]
        obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS.exact _ h1
        have h2 : d = (e _).symm x ≫ Φ.map S.f := (e _).injective (by
          rw [he, AddEquiv.apply_symm_apply, hx])
        have h3 : Φ.map S.f ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
        rw [h2, Category.assoc, h3, comp_zero]
      · rw [hdeg n hn _ d, zero_comp]
    · by_cases hn : n = 0
      · subst hn
        obtain ⟨x, hx⟩ := hg (e _ b)
        refine ⟨(e _).symm x ≫ q, (e _).injective ?_⟩
        rw [← hx]
        exact (congrArg (e _) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hh.symm))).trans
          ((he _ _).trans (congrArg S.g ((e _).apply_symm_apply x)))
      · exact ⟨0, zero_comp.trans (hdeg n hn _ b).symm⟩
  exact ⟨inv h ≫ δ, isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (asIso h).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((congrArg (· ≫ inv h) hh).trans (((Category.assoc _ _ _).trans
      ((congrArg (q ≫ ·) (IsIso.hom_inv_id h)).trans (Category.comp_id q))).trans
        (Category.id_comp q).symm))
    ((congrArg (_ ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id _)).trans (Category.comp_id _)))⟩

/-- Sums of modules go to sums. -/
theorem preservesCoproducts_of_heart [HasCoproducts.{w} C]
    (hc : ∀ n : ℤ, finitelySupported.{w} C (U⟦n⟧)) (J : Type w) :
    PreservesColimitsOfShape (Discrete J) Φ := by
  classical
  refine ⟨fun {K} => ?_⟩
  suffices ∀ V : J → ModuleCat.{w} A, PreservesColimit (Discrete.functor V) Φ from
    have := this fun j => K.obj ⟨j⟩
    preservesColimit_of_iso_diagram Φ (Discrete.natIsoFunctor (F := K)).symm
  intro V
  have hι : ∀ j, Sigma.ι (fun j => Φ.obj (V j)) j ≫ sigmaComparison Φ V = Φ.map (Sigma.ι V j) :=
    fun j => ι_comp_sigmaComparison Φ V j
  have hsum : ∀ y : ⨁ j, V j, ∃ a : U⟦(0 : ℤ)⟧ ⟶ ∐ fun j => Φ.obj (V j),
      e _ (a ≫ sigmaComparison Φ V) = (ModuleCat.coprodIsoDirectSum V).inv y := fun y => by
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, by rw [zero_comp, map_zero, map_zero]⟩
    | of j v =>
      refine ⟨(e _).symm v ≫ Sigma.ι (fun j => Φ.obj (V j)) j, ?_⟩
      rw [Category.assoc, hι, he, AddEquiv.apply_symm_apply]
      exact (ModuleCat.lof_coprodIsoDirectSum_inv_apply V j v).symm
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [Preadditive.add_comp, map_add, map_add, ha, hb]⟩
  have : IsIso (sigmaComparison Φ V) := by
    refine isIso_of_bijective_shift hgen _ fun n => ⟨fun a b hab => sub_eq_zero.1 ?_, fun b => ?_⟩
    · obtain ⟨c, hc'⟩ : ∃ c, c = a - b := ⟨_, rfl⟩
      have hch : c ≫ sigmaComparison Φ V = 0 := by
        rw [hc', Preadditive.sub_comp]; exact sub_eq_zero.2 hab
      rw [← hc']
      obtain ⟨s, hs⟩ := hc n _ c
      rw [hs]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hπ : proj (fun j => Φ.obj (V j)) j = sigmaComparison Φ V ≫ Φ.map (proj V j) := by
        refine Sigma.hom_ext _ _ fun i => ?_
        rw [← Category.assoc, hι, ← Φ.map_comp]
        by_cases hij : i = j
        · subst hij
          rw [ι_proj_self, ι_proj_self, Φ.map_id]
        · rw [ι_proj_of_ne _ hij, ι_proj_of_ne _ hij, Φ.map_zero]
      rw [hπ, ← Category.assoc c, hch, zero_comp, zero_comp]
    · by_cases hn : n = 0
      · subst hn
        obtain ⟨a, ha⟩ := hsum ((ModuleCat.coprodIsoDirectSum V).hom (e _ b))
        refine ⟨a, (e _).injective (ha.trans ?_)⟩
        exact ConcreteCategory.congr_hom (ModuleCat.coprodIsoDirectSum V).hom_inv_id (e _ b)
      · exact ⟨0, zero_comp.trans (hdeg n hn _ b).symm⟩
  exact PreservesCoproduct.of_iso_comparison Φ V

end Functor

/-- An object *over the prime ideal* `p` of a ring that acts on `U`: maps from `U` to it have degree
zero and are not all zero, the elements of `p` kill them and the other elements act bijectively. -/
structure IsResidueObject (c : A → (U ⟶ U)) (p : Ideal A) (X : C) : Prop where
  /-- Maps from `U` have degree zero. -/
  hom_eq_zero (n : ℤ) (hn : n ≠ 0) (f : U⟦n⟧ ⟶ X) : f = 0
  /-- There is a non-zero map. -/
  exists_ne_zero : ∃ f : U ⟶ X, f ≠ 0
  /-- The elements of `p` kill the maps. -/
  comp_eq_zero (a : A) (ha : a ∈ p) (f : U ⟶ X) : c a ≫ f = 0
  /-- The other elements act bijectively. -/
  bijective_comp (a : A) (ha : a ∉ p) : Function.Bijective fun f : U ⟶ X => c a ≫ f

section Generation

variable [IsTriangulated C] [HasCoproducts.{w} C] [IsNoetherianRing A] [Φ.PreservesZeroMorphisms]
  (hc : ∀ n : ℤ, finitelySupported.{w} C (U⟦n⟧))
  (hgen : ∀ X : C, (∀ (n : ℤ) (f : U⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (e : ∀ V, (U ⟶ Φ.obj V) ≃+ V)
  (he : ∀ {V W : ModuleCat.{w} A} (f : V ⟶ W) (a : U ⟶ Φ.obj V), e W (a ≫ Φ.map f) = f (e V a))
  (hdeg : ∀ (n : ℤ), n ≠ 0 → ∀ (V : ModuleCat.{w} A) (f : U⟦n⟧ ⟶ Φ.obj V), f = 0)
  (hess : ∀ X : C, (∀ n : ℤ, n ≠ 0 → ∀ f : U⟦n⟧ ⟶ X, f = 0) → Φ.essImage X)
  (c : A → (U ⟶ U)) (hce : ∀ (a : A) (V : ModuleCat.{w} A) (x : U ⟶ Φ.obj V),
    e V (c a ≫ x) = a • e V x)
  (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
  [∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)]
  (hκ : ∀ (p : Ideal A) [p.IsPrime], ∃ X : C, Q X ∧ IsResidueObject c p X)

include hc hgen he hdeg hess hce hκ

/-- A localising property of objects over all primes holds at all objects in degree zero. -/
theorem prop_of_prime_objects (X : C) (hX : ∀ n : ℤ, n ≠ 0 → ∀ f : U⟦n⟧ ⟶ X, f = 0) : Q X := by
  classical
  obtain ⟨V, ⟨i⟩⟩ := hess X hX
  refine Q.prop_of_iso i ?_
  let z := (shiftFunctorZero C ℤ).app U
  let e₀ : ∀ V, (U⟦(0 : ℤ)⟧ ⟶ Φ.obj V) ≃+ V := fun V =>
    (AddEquiv.mk' ⟨fun f => z.inv ≫ f, fun f => z.hom ≫ f, fun f => by simp, fun f => by simp⟩
      fun f g => Preadditive.comp_add _ _ _ _ _ _).trans (e V)
  have he₀ : ∀ {V W : ModuleCat.{w} A} (f : V ⟶ W) (a : U⟦(0 : ℤ)⟧ ⟶ Φ.obj V),
      e₀ W (a ≫ Φ.map f) = f (e₀ V a) := fun {V W} f a =>
    (congrArg (e W) (Category.assoc z.inv a (Φ.map f)).symm).trans (he f (z.inv ≫ a))
  have hcop := preservesCoproducts_of_heart hgen e₀ he₀ hdeg hc
  have : Q.IsStableUnderRetracts := SatakeTheory.isStableUnderRetracts_of_coproducts.{w} Q
  refine prop_obj_of_residueField (ι := PUnit.{1}) (G := fun _ => U) Q (fun _ n => hc n)
    (fun X hX => hgen X fun n f => hX ⟨⟩ n f) Φ (exists_triangle_of_shortExact hgen e₀ he₀ hdeg)
    (fun _ n hn V f => hdeg n hn V f) (fun p _ => ?_) V
  obtain ⟨Y, hQ, hY, ⟨f, hf⟩, h₀, h₁⟩ := hκ p
  obtain ⟨W, ⟨j⟩⟩ := hess Y hY
  let E : (U ⟶ Y) ≃ W := j.symm.homToEquiv.trans (e W).toEquiv
  have hE : ∀ a g, E (c a ≫ g) = a • E g := fun a g =>
    (congrArg (e W) (Category.assoc _ _ _)).trans (hce a W _)
  have hE₀ : E 0 = 0 := (congrArg (e W) zero_comp).trans (map_zero _)
  obtain ⟨J, ⟨ε⟩⟩ := ModuleCat.exists_residueField_equiv_of_bijective p W
    (fun a ha w => by rw [← E.apply_symm_apply w, ← hE, h₀ a ha, hE₀])
    fun a ha => by
      have : (fun w : W => a • w) = E ∘ (fun g => c a ≫ g) ∘ E.symm :=
        funext fun w => ((hE a _).trans (congrArg _ (E.apply_symm_apply w))).symm
      exact this ▸ E.bijective.comp ((h₁ a ha).comp E.symm.bijective)
  obtain ⟨j₀⟩ : Nonempty J := by
    by_contra hJ
    have : IsEmpty J := not_nonempty_iff.1 hJ
    exact hf (E.injective (ε.symm.injective (Subsingleton.elim _ _)))
  let r : Retract (ModuleCat.of A p.ResidueField) W :=
    { i := ModuleCat.ofHom (ε.toLinearMap ∘ₗ DirectSum.lof A J (fun _ => p.ResidueField) j₀)
      r := ModuleCat.ofHom (DirectSum.component A J (fun _ => p.ResidueField) j₀ ∘ₗ
        ε.symm.toLinearMap)
      retract := ModuleCat.hom_ext (LinearMap.ext fun x => by simp) }
  exact Q.prop_of_retract (r.map Φ) (Q.prop_of_iso j.symm hQ)

variable (htr : ∀ (X : C) (n : ℤ), ∃ T ∈ distTriang C, Nonempty (T.obj₂ ≅ X) ∧
    (∀ m < n, ∀ a : U⟦m⟧ ⟶ T.obj₁, a = 0) ∧ ∀ m, n ≤ m → ∀ a : U⟦m⟧ ⟶ T.obj₃, a = 0)

include htr

/-- A localising property of objects over all primes holds at all bounded objects. -/
theorem prop_of_bounded (l : ℕ) : ∀ (a : ℤ) (X : C), (∀ m < a, ∀ f : U⟦m⟧ ⟶ X, f = 0) →
    (∀ m, a + l ≤ m → ∀ f : U⟦m⟧ ⟶ X, f = 0) → Q X := by
  induction l with
  | zero =>
    intro a X h₁ h₂
    exact Q.prop_of_isZero (hgen X fun n f => (lt_or_ge n a).elim (fun h => h₁ n h f)
      fun h => h₂ n (by simpa using h) f)
  | succ l ih =>
    intro a X h₁ h₂
    obtain ⟨T, hT, ⟨i⟩, hP, hB⟩ := htr X (a + 1)
    have hi : ∀ m : ℤ, (∀ f : U⟦m⟧ ⟶ X, f = 0) → ∀ f : U⟦m⟧ ⟶ T.obj₂, f = 0 := fun m hm f =>
      (cancel_mono i.hom).1 ((hm _).trans zero_comp.symm)
    have hB' : ∀ m < a, ∀ x : U⟦m⟧ ⟶ T.obj₃, x = 0 := fun m hm x => by
      have h0 : x ≫ T.mor₃ = 0 := forall_hom_shift_eq_zero (sub_add_cancel m 1)
        (fun y => hP (m - 1) (by omega) y) _
      obtain ⟨y, hy⟩ : ∃ y, x = y ≫ T.mor₂ := Triangle.coyoneda_exact₃ _ hT x h0
      rw [hy, hi m (h₁ m hm) y, zero_comp]
    refine Q.prop_of_iso i (Q.ext_of_isTriangulatedClosed₂ _ hT
      (ih (a + 1) T.obj₁ hP fun m hm x => ?_) ?_)
    · have h0 : x ≫ T.mor₁ = 0 := hi m (h₂ m (by push_cast; omega)) _
      obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) x h0
      rw [hy]
      have : y = 0 := forall_hom_shift_eq_zero (show m + 1 + -1 = m by omega)
        (fun z => hB (m + 1) (by omega) z) _
      rw [this]
      exact zero_comp
    · have := prop_of_prime_objects hc hgen e he hdeg hess c hce Q hκ (T.obj₃⟦-a⟧) fun n hn x =>
        forall_hom_shift_eq_zero (show n + a + -a = n by omega) (fun y =>
          (lt_or_gt_of_ne hn).elim (fun h => hB' (n + a) (by omega) y)
            fun h => hB (n + a) (by omega) y) x
      exact Q.prop_of_iso ((shiftFunctorCompIsoId C (-a) a (by omega)).app _) (Q.le_shift a _ this)

/-- **Objects over all primes generate** a triangulated category with a compact generator without
negative self-extensions and with finitely many positive ones. -/
theorem forall_of_prime_objects [∀ (n : ℤ) (Y : C), Small.{w} (U⟦n⟧ ⟶ Y)] (N : ℕ)
    (h₀ : ∀ n : ℤ, n < 0 → ∀ f : U⟦n⟧ ⟶ U, f = 0) (hN : ∀ n : ℤ, N ≤ n → ∀ f : U⟦n⟧ ⟶ U, f = 0)
    (X : C) : Q X :=
  prop_of_compact_generators_of_small (ι := PUnit.{w + 1}) Q (fun _ => U) (fun _ n => hc n)
    (fun _ => prop_of_bounded hc hgen e he hdeg hess c hce Q hκ htr N 0 U h₀ fun n hn =>
      hN n (by simpa using hn))
    (fun X hX => hgen X fun n f => hX ⟨⟩ n f) X

end Generation

end CategoryTheory.Triangulated
