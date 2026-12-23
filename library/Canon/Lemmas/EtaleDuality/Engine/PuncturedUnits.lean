import Canon.Lemmas.EtaleDuality.Engine.KummerCover
import Canon.Lemmas.EtaleDuality.Engine.SeparablyClosed
import Canon.Lemmas.EtaleDuality.Engine.UnitPull

/-!
# Roots of unity on the punctured line

Let `k` be a field that contains the roots of unity of degree `n`. The functions on the punctured
line over an extension field of `k` have no other roots of unity of degree `n`. So the Galois group
of the Kummer cover acts trivially on the roots of unity of the cover.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry LaurentPolynomial TensorProduct
open StatementNotions.EtaleCohomology Supplements.EtaleCohomology

namespace EtaleDuality

section Constant

variable {k : Type u} [Field k] {n : ℕ} [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) {κ : Type u}
  [CommRing κ] [CharP κ n] {W : Scheme.{u}} [IsIntegral W] (b : W ⟶ Spec (.of k))

include hζ

/-- The additive maps to the units of an integral scheme over `k` are constant, if `k` contains the
roots of unity. -/
theorem isIso_unitConst : IsIso (unitConst κ b) := by
  let f : .of k ⟶ Γ(W, ⊤) := (Scheme.ΓSpecIso (.of k)).inv ≫ b.appTop
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨injective_unitConst κ b,
    fun (x : HomModule κ (Additive Γ(W, ⊤)ˣ)) ↦ HomModule.exists_map_eq
      (φ := MonoidHom.toAdditive (Units.map (f.hom : k →* Γ(W, ⊤))))
        (Units.map_injective f.hom.injective) x fun a ↦ ?_⟩
  have h : n • x a = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective (f := f.hom) f.hom.injective).eq_pow_of_pow_eq_one
    (congrArg (fun u : Additive Γ(W, ⊤)ˣ ↦ (u.toMul : Γ(W, ⊤))) h)
  refine ⟨.ofMul ((hζ.isUnit (NeZero.ne n)).unit ^ i), Additive.toMul.injective (Units.ext ?_)⟩
  exact (map_pow f.hom ζ i).trans hi

include b in
/-- The additive maps to the units of integral schemes over `k` are the same, if `k` contains the
roots of unity. -/
theorem isIso_unitFunctor_map_appTop {W' : Scheme.{u}} [IsIntegral W'] (f : W' ⟶ W) :
    IsIso ((unitFunctor κ).map f.appTop) := by
  have := isIso_unitConst hζ (κ := κ) b
  have := isIso_unitConst hζ (κ := κ) (f ≫ b)
  exact (isIso_comp_left_iff (unitConst κ b) _).1 (unitConst_comp κ f b ▸ this)

/-- Endomorphisms of an integral scheme over `k` act trivially on the additive maps to the units, if
`k` contains the roots of unity. -/
theorem unitFunctor_map_appTop {γ : W ⟶ W} (hγ : γ ≫ b = b) :
    (unitFunctor κ).map γ.appTop = 𝟙 _ := by
  have := isIso_unitConst hζ (κ := κ) b
  rw [← cancel_epi (unitConst κ b), unitConst_comp, hγ, Category.comp_id]

end Constant

variable {k Ω : Type u} [Field k] [Field Ω] {W : Scheme.{u}} {s : Spec (.of Ω) ⟶ Spec (.of k)}
  {t : W ⟶ Spec (.of Ω)} {y : W ⟶ Spec (.of k[T;T⁻¹])}
  (h : IsPullback t y s (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))))

include h

/-- The punctured line over a field is an integral scheme. -/
theorem isIntegral_of_isPullback_laurent : IsIntegral W := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective s
  let _ : Algebra k Ω := φ.hom.toAlgebra
  let e := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k Ω k[T;T⁻¹])).isoIsPullback _ _ h
  have : IsDomain (Ω ⊗[k] k[T;T⁻¹]) := (laurentEquiv k Ω).toMulEquiv.isDomain
  have : IsIntegral (Spec (.of (Ω ⊗[k] k[T;T⁻¹]))) := inferInstance
  have : Nonempty W := ⟨e.hom (Nonempty.some inferInstance)⟩
  exact isIntegral_of_isOpenImmersion e.inv

variable {n : ℕ}

/-- The Kummer cover of the punctured line is a punctured line. -/
theorem isPullback_coverSnd [Etale (kummerCover k n)] (U : W.Etale) [IsIso U.hom] :
    IsPullback (((coverFst (kummerCover k n) y U).left ≫ U.hom) ≫ t)
      (coverSnd (kummerCover k n) y U) s
        (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  have h₁ : IsPullback U.hom (U.hom ≫ y) y (𝟙 _) := .of_horiz_isIso ⟨by simp⟩
  have h₂ := ((isPullback_cover (kummerCover k n) y U).paste_horiz h₁).paste_horiz h
  have h₃ : kummerCover k n ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) =
      Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) :=
    (Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (kummerHom k n).comp_algebraMap))
  rwa [Category.comp_id, h₃] at h₂

variable [IsSepClosed Ω] {κ : Type u} [CommRing κ] [CharP κ n] [NeZero n] {ζ : kˣ}
  (hζ : IsPrimitiveRoot ζ n)

include hζ in
/-- The sheaf of the maps to the units on a separably closed field is the direct image of the one on
the punctured line. -/
theorem isIso_unitRestriction_laurent : IsIso (unitRestriction κ t) := by
  let S := ComplementaryLemmas.EtalePoint.sections (Spec (.of Ω)) κ
  have := isIntegral_of_isPullback_laurent h
  let i := pullback.snd (𝟙 (Spec (.of Ω))) t
  have : Nonempty ↥(pullback (𝟙 (Spec (.of Ω))) t) := ⟨inv i (Nonempty.some inferInstance)⟩
  have := isIntegral_of_isOpenImmersion i
  have : IsIso (S.map (unitRestriction κ t)) := isIso_unitFunctor_map_appTop
    (IsPrimitiveRoot.coe_units_iff.2 hζ) s (pullback.fst (𝟙 _) t)
  exact isIso_of_reflects_iso _ S

/-- The extension of the Kummer cover does not give new sections of the maps to the units on the
punctured line. -/
theorem push_map_extension_π_eq_zero (hn : (n : k) ≠ 0) : (EtaleSheaf.push κ t).map
    ((((isCyclicCover_kummerCover hn hζ).cover y).extension κ).π.app (unitSheaf κ W)) = 0 := by
  have := etale_kummerCover hn
  let T := (isCyclicCover_kummerCover hn hζ).cover y
  let M := unitSheaf κ W
  let F := EtaleSheaf.push κ t
  have h₁ : F.map ((T.diff κ).app M) = 0 := by
    refine (ComplementaryLemmas.EtalePoint.sections (Spec (.of Ω)) κ).map_injective ?_
    let U := t.etaleBaseChange.obj (.mk (𝟙 _))
    have : IsIso U.hom := inferInstanceAs (IsIso (pullback.snd (𝟙 _) t))
    have : IsIntegral (T.functor.obj U).left :=
      isIntegral_of_isPullback_laurent (isPullback_coverSnd h U)
    refine sub_eq_zero.2 (unitFunctor_map_appTop (W := (T.functor.obj U).left)
      (IsPrimitiveRoot.coe_units_iff.2 hζ) ((T.functor.obj U).hom ≫ t ≫ s) ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ t ≫ s) (MorphismProperty.Over.w (T.shift.app U)))
  have h₂ : pullback.snd ((T.diff κ).app M) ((T.incl κ).app M) ≫ (T.incl κ).app M =
      pullback.fst _ _ ≫ (T.diff κ).app M := pullback.condition.symm
  refine (cancel_mono (F.map ((T.incl κ).app M))).1 ((F.map_comp _ _).symm.trans
    ((congrArg F.map h₂).trans ((F.map_comp _ _).trans ?_)))
  exact (congrArg (_ ≫ ·) h₁).trans (comp_zero.trans zero_comp.symm)

end EtaleDuality
