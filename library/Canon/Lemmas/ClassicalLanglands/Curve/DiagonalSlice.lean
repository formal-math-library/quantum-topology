import Canon.Lemmas.ClassicalLanglands.Curve.DiagonalEquation
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The diagonal equation on a slice

Let `a` be a rational point of a curve `X`.  On the slice `X × a` of `X × X` the equation of the
diagonal restricts to a uniformiser at `a`.

## Main definitions

* `AlgebraicGeometry.slice`: the map `z ↦ (z, a)`.

## Main results

* `AlgebraicGeometry.associated_stalkMap_twoPointDiff`: the uniformiser.
* `AlgebraicGeometry.slice_notMem_range_diagonal`: other points stay off the diagonal.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (a : 𝟙_ _ ⟶ X)

/-- The slice `z ↦ (z, a)` through a rational point. -/
abbrev slice : X ⟶ X ⊗ X :=
  lift (𝟙 X) (toUnit X ≫ a)

/-- The constant map to a rational point sends everything to that point. -/
theorem toUnit_comp_apply (z : X.left) (w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    (toUnit X ≫ a).left z = a.left w := by
  have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
  exact congrArg a.left (Subsingleton.elim ((toUnit X).left z) w)

/-- A slice meets the diagonal only at its point. -/
theorem slice_notMem_range_diagonal {z : X.left} (w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left)
    (hz : z ≠ a.left w) : (slice a).left z ∉ Set.range (lift (𝟙 X) (𝟙 X)).left := by
  rintro ⟨r, hr⟩
  refine hz ?_
  have h₁ : r = z := by
    have e₁ : (fst X X).left ((lift (𝟙 X) (𝟙 X)).left r) = r :=
      congrArg (fun φ : X ⟶ X => φ.left r) (lift_fst (𝟙 X) (𝟙 X))
    have e₂ : (fst X X).left ((slice a).left z) = z :=
      congrArg (fun φ : X ⟶ X => φ.left z) (lift_fst (𝟙 X) (toUnit X ≫ a))
    rw [← e₁, hr, e₂]
  have h₂ : r = a.left w := by
    have e₁ : (snd X X).left ((lift (𝟙 X) (𝟙 X)).left r) = r :=
      congrArg (fun φ : X ⟶ X => φ.left r) (lift_snd (𝟙 X) (𝟙 X))
    have e₂ : (snd X X).left ((slice a).left z) = a.left w :=
      (congrArg (fun φ : X ⟶ X => φ.left z) (lift_snd (𝟙 X) (toUnit X ≫ a))).trans
        (toUnit_comp_apply a z w)
    rw [← e₁, hr, e₂]
  exact h₁.symm.trans h₂

/-- The slice sends its point to the diagonal. -/
theorem slice_apply (w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    (slice a).left (a.left w) = (lift (𝟙 X) (𝟙 X)).left (a.left w) := by
  have h : a ≫ slice a = a ≫ lift (𝟙 X) (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  exact congrArg (fun φ : 𝟙_ _ ⟶ X ⊗ X => φ.left w) h

/-- A germ of functions at a rational point that vanishes there is killed by the constant map to
that point. -/
theorem stalkMap_toUnit_comp_eq_zero (z : X.left) {O : X.left.Opens} (g : Γ(X.left, O))
    (hzO : (toUnit X ≫ a).left z ∈ O)
    (hg : ¬ IsUnit (X.left.presheaf.germ O _ hzO g)) :
    X.left.presheaf.germ ((toUnit X ≫ a).left ⁻¹ᵁ O) z hzO
      ((toUnit X ≫ a).left.app O g) = 0 := by
  have h0 : a.left.stalkMap ((toUnit X).left z) (X.left.presheaf.germ O _ hzO g) = 0 := by
    have hunit : ∀ e : (Spec (CommRingCat.of k)).presheaf.stalk ((toUnit X).left z),
        e ≠ 0 → IsUnit e := by
      intro e he
      obtain ⟨V, hV, c, rfl⟩ := (Spec (CommRingCat.of k)).presheaf.exists_germ_eq e
      obtain rfl : V = ⊤ := top_le_iff.1 fun v _ => by
        rw [Subsingleton.elim v ((toUnit X).left z)]; exact hV
      have hc : (Scheme.ΓSpecIso (CommRingCat.of k)).hom c ≠ 0 := fun h0 => he <| by
        rw [show c = 0 from (ConcreteCategory.bijective_of_isIso
          (Scheme.ΓSpecIso (CommRingCat.of k)).hom).1 (h0.trans (map_zero _).symm), map_zero]
      refine IsUnit.map _ ?_
      have := (isUnit_iff_ne_zero.2 hc).map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
      exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of k)) c) ▸ this
    by_contra hne
    have : IsLocalHom (a.left.stalkMap ((toUnit X).left z)).hom := inferInstance
    exact hg (this.map_nonunit _ (hunit _ hne))
  show X.left.presheaf.germ (((toUnit X).left ≫ a.left) ⁻¹ᵁ O) z hzO
    (((toUnit X).left ≫ a.left).app O g) = 0
  erw [Scheme.Hom.comp_app, CategoryTheory.comp_apply]
  refine (Scheme.Hom.germ_stalkMap_apply (toUnit X).left (a.left ⁻¹ᵁ O) z hzO _).symm.trans ?_
  refine (congrArg ((toUnit X).left.stalkMap z) ?_).trans (map_zero _)
  exact (Scheme.Hom.germ_stalkMap_apply a.left O ((toUnit X).left z) hzO g).symm.trans h0

/-- **The uniformiser on a slice**: an equation which divides all differences of inverse images
on the diagonal restricts to a uniformiser at the point of the slice. -/
theorem associated_stalkMap_twoPointDiff (w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left)
    [IsDomain (X.left.presheaf.stalk (a.left w))]
    [IsDiscreteValuationRing (X.left.presheaf.stalk (a.left w))]
    {U : X.left.Opens} (x : Γ(X.left, U))
    (hU : (slice a).left (a.left w) ∈ bothPreimage U)
    (hdiv : ∀ {O : X.left.Opens} (g : Γ(X.left, O))
      (hyO : (slice a).left (a.left w) ∈ bothPreimage O),
      (X ⊗ X).left.presheaf.germ _ _ hU (twoPointDiff x) ∣
        (X ⊗ X).left.presheaf.germ _ _ hyO (twoPointDiff g))
    {ϖ : X.left.presheaf.stalk (a.left w)} (hϖ : Irreducible ϖ) :
    Associated ((slice a).left.stalkMap (a.left w)
      ((X ⊗ X).left.presheaf.germ _ _ hU (twoPointDiff x))) ϖ := by
  obtain ⟨O, hzO, g, hg⟩ := X.left.presheaf.exists_germ_eq ϖ
  have hyO : (slice a).left (a.left w) ∈ bothPreimage O := by
    have e₁ : (fst X X).left ((slice a).left (a.left w)) = (a.left w) :=
      congrArg (fun φ : X ⟶ X => φ.left (a.left w)) (lift_fst (𝟙 X) (toUnit X ≫ a))
    have e₂ : (snd X X).left ((slice a).left (a.left w)) = (a.left w) :=
      (congrArg (fun φ : X ⟶ X => φ.left (a.left w)) (lift_snd (𝟙 X) (toUnit X ≫ a))).trans
        (toUnit_comp_apply a (a.left w) w)
    exact ⟨show _ ∈ O from e₁.symm ▸ hzO, show _ ∈ O from e₂.symm ▸ hzO⟩
  -- on the slice the difference of the inverse images of `g` is `g`
  have hval : (slice a).left.stalkMap (a.left w)
      ((X ⊗ X).left.presheaf.germ _ _ hyO (twoPointDiff g)) =
      ϖ := by
    have hz2 : (toUnit X ≫ a).left (a.left w) ∈ O := (toUnit_comp_apply a (a.left w) w).symm ▸ hzO
    have hnu : ¬ IsUnit (X.left.presheaf.germ O _ hz2 g) := by
      have : ∀ z' (hz' : z' ∈ O), (a.left w) = z' → ¬ IsUnit (X.left.presheaf.germ O z' hz' g) := by
        rintro _ hz' rfl
        exact hg ▸ hϖ.not_isUnit
      exact this _ hz2 (toUnit_comp_apply a (a.left w) w).symm
    have key : ∀ (π : X ⊗ X ⟶ X) (φ : X ⟶ X), slice a ≫ π = φ →
        ∀ (e : bothPreimage O ≤ π.left ⁻¹ᵁ O) (hz : φ.left (a.left w) ∈ O),
          (slice a).left.stalkMap (a.left w) ((X ⊗ X).left.presheaf.germ _ _ hyO
            (π.left.appLE O (bothPreimage O) e g)) =
              X.left.presheaf.germ (φ.left ⁻¹ᵁ O) (a.left w) hz (φ.left.app O g) := by
      intro π φ hπ e hz
      subst hπ
      rw [Scheme.Hom.germ_stalkMap_apply]
      have e' : (slice a).left ⁻¹ᵁ bothPreimage O ≤ ((slice a).left ≫ π.left) ⁻¹ᵁ O :=
        fun r hr => e hr
      have hc : π.left.appLE O (bothPreimage O) e ≫ (slice a).left.app (bothPreimage O) =
          ((slice a).left ≫ π.left).appLE O _ e' := by
        rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      refine (congrArg _ (ConcreteCategory.congr_hom hc g)).trans ?_
      delta Scheme.Hom.appLE
      rw [CategoryTheory.comp_apply]
      exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).trans rfl
    rw [twoPointDiff, map_sub, map_sub, key _ _ (lift_fst (𝟙 X) (toUnit X ≫ a)) _ hzO,
      key _ _ (lift_snd (𝟙 X) (toUnit X ≫ a)) _ hz2,
      stalkMap_toUnit_comp_eq_zero a (a.left w) g hz2 hnu, sub_zero]
    exact hg
  have hdvd : (slice a).left.stalkMap (a.left w)
      ((X ⊗ X).left.presheaf.germ _ _ hU (twoPointDiff x)) ∣
      ϖ := hval ▸ map_dvd ((slice a).left.stalkMap (a.left w)).hom (hdiv g hyO)
  refine ((hϖ.dvd_iff.1 hdvd).resolve_left fun hu => ?_).symm
  -- the equation vanishes on the diagonal
  have hu' : IsUnit ((X ⊗ X).left.presheaf.germ _ _ hU (twoPointDiff x)) :=
    (isUnit_map_iff ((slice a).left.stalkMap (a.left w)).hom _).1 hu
  have hd : (lift (𝟙 X) (𝟙 X)).left (a.left w) ∈ bothPreimage U := slice_apply a w ▸ hU
  have hu'' : IsUnit ((X ⊗ X).left.presheaf.germ _ _ hd (twoPointDiff x)) := by
    have : ∀ y (hy : y ∈ bothPreimage U), y = (slice a).left (a.left w) →
        IsUnit ((X ⊗ X).left.presheaf.germ _ y hy (twoPointDiff x)) := by
      rintro _ hy rfl
      exact hu'
    exact this _ hd (slice_apply a w).symm
  have h0 := hu''.map ((lift (𝟙 X) (𝟙 X)).left.stalkMap (a.left w)).hom
  rw [Scheme.Hom.germ_stalkMap_apply] at h0
  have : (lift (𝟙 X) (𝟙 X)).left.app (bothPreimage U) (twoPointDiff x) = 0 := by
    have key : ∀ (π : X ⊗ X ⟶ X), lift (𝟙 X) (𝟙 X) ≫ π = 𝟙 X →
        ∀ (e : bothPreimage U ≤ π.left ⁻¹ᵁ U) (e' : (lift (𝟙 X) (𝟙 X)).left ⁻¹ᵁ bothPreimage U ≤ U),
          π.left.appLE U _ e ≫ (lift (𝟙 X) (𝟙 X)).left.app (bothPreimage U) =
            X.left.presheaf.map (homOfLE e').op := by
      intro π hπ e e'
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      have hl : (lift (𝟙 X) (𝟙 X)).left ≫ π.left = 𝟙 X.left := congrArg CommaMorphism.left hπ
      simp only [hl]
      simp [Scheme.Hom.appLE]
      exact Category.id_comp _
    have e' : (lift (𝟙 X) (𝟙 X)).left ⁻¹ᵁ bothPreimage U ≤ U := fun r hr => by
      have e : (fst X X).left ((lift (𝟙 X) (𝟙 X)).left r) = r :=
        congrArg (fun φ : X ⟶ X => φ.left r) (lift_fst (𝟙 X) (𝟙 X))
      exact e ▸ hr.1
    rw [twoPointDiff, map_sub]
    exact sub_eq_zero.2 ((ConcreteCategory.congr_hom (key _ (lift_fst _ _) _ e') x).trans
      (ConcreteCategory.congr_hom (key _ (lift_snd _ _) _ e') x).symm)
  rw [this, map_zero] at h0
  exact not_isUnit_zero h0

end AlgebraicGeometry
