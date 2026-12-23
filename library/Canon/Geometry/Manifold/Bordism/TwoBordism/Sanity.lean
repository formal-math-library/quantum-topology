import Canon.Geometry.Manifold.Bordism.TwoBordism
import Canon.Lemmas.Bordism.CurveCylinderMap
import Canon.Lemmas.Manifold.QuadrantBoundaryOrientation
import Canon.Lemmas.Manifold.TangentOrientationMap

/-!
# Cylinders over curves as 2-bordisms

The cylinder over a 1-dimensional cobordism `W` is a 2-bordism from `W` to itself, and it is none
from `W` to the cobordism with the opposite orientation.  Cylinders over composable cobordisms are
composed horizontally, and two cylinders over `W` vertically, to cylinders.  Isomorphism of
2-bordisms is an equivalence relation.
-/

noncomputable section

open Set Topology Manifold CurveCylinder Checks
open scoped ContDiff

universe u

namespace ClosedOrientedManifold.TwoBordism

section Cylinder

variable {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} 0}

/-- The cylinder over a 1-dimensional cobordism, as a 2-bordism from the cobordism to itself. -/
def cylinder (W : Cobordism Y₀ Y₁) : TwoBordism W W where
  S := Cyl W.W
  isManifold := inferInstanceAs (IsManifold (𝓠 2) ∞ (Cyl W.W))
  faces := isTwoFaces.janichStructure
  g₀ x := toCyl W.W (x, 0)
  g₁ x := toCyl W.W (x, 1)
  f₀ p := toCyl W.W (W.inclIn p.1, p.2)
  f₁ p := toCyl W.W (W.inclOut p.1, p.2)
  isSmoothEmbedding_g₀ := isSmoothEmbedding_toCyl_comp (isSmoothEmbedding_end (Or.inl rfl))
  isSmoothEmbedding_g₁ := isSmoothEmbedding_toCyl_comp (isSmoothEmbedding_end (Or.inr rfl))
  isSmoothEmbedding_f₀ := isSmoothEmbedding_toCyl_comp (W.isSmoothEmbedding_inclIn.prodMap .id)
  isSmoothEmbedding_f₁ := isSmoothEmbedding_toCyl_comp (W.isSmoothEmbedding_inclOut.prodMap .id)
  range_g := range_ends W.W
  range_f := range_sides W.range_union W.disjoint_range
  g₀_inclIn _ := rfl
  g₀_inclOut _ := rfl
  g₁_inclIn _ := rfl
  g₁_inclOut _ := rfl
  exists_orientation := exists_boundary_orientation W.orientation

/-- The cylinder over a 1-dimensional cobordism `W` is a 2-bordism from `W` to itself. -/
theorem exists_cylinder (W : Cobordism Y₀ Y₁) :
    ∃ (S : TwoBordism W W) (φ : (W.W × unitInterval) ≃ₘ^∞⟮model, 𝓠 2⟯ S.S),
      (∀ x, S.g₀ x = φ (x, 0)) ∧ (∀ x, S.g₁ x = φ (x, 1)) ∧
        (∀ p, S.f₀ p = φ (W.inclIn p.1, p.2)) ∧ ∀ p, S.f₁ p = φ (W.inclOut p.1, p.2) :=
  ⟨cylinder W, toCyl W.W, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The cylinder over a curve is not a 2-bordism from the curve to the curve with the opposite
orientation. -/
theorem not_exists_cylinder_dual (W : Cobordism Y₀ Y₀) [Nonempty W.W] :
    ¬∃ (S : TwoBordism W W.dual) (φ : (W.W × unitInterval) ≃ₘ^∞⟮model, 𝓠 2⟯ S.S),
      (∀ x, S.g₀ x = φ (x, 0)) ∧ ∀ x, S.g₁ x = φ (x, 1) := by
  rintro ⟨S, φ, h₀, h₁⟩
  obtain ⟨o, ho₀, ho₁⟩ := S.exists_orientation
  obtain ⟨o', ho'⟩ := o.exists_isPreservedBy (φ.symm.trans (toCyl W.W))
  have k₀ := ho₀.diffeomorph_comp (S.isSmoothEmbedding_g₀.contMDiff.mdifferentiable (by simp)) _ ho'
  have k₁ := ho₁.diffeomorph_comp (S.isSmoothEmbedding_g₁.contMDiff.mdifferentiable (by simp)) _ ho'
  have e₀ : φ.symm.trans (toCyl W.W) ∘ S.g₀ = fun x => toCyl W.W (x, 0) := funext fun x =>
    congrArg (toCyl W.W) ((congrArg φ.symm (h₀ x)).trans (φ.symm_apply_apply _))
  have e₁ : φ.symm.trans (toCyl W.W) ∘ S.g₁ = fun x => toCyl W.W (x, 1) := funext fun x =>
    congrArg (toCyl W.W) ((congrArg φ.symm (h₁ x)).trans (φ.symm_apply_apply _))
  rw [e₀] at k₀
  rw [e₁] at k₁
  have h := eq_neg_of_boundary_orientation k₀ k₁ W.orientation (Classical.arbitrary W.W)
  exact Module.Ray.ne_neg_self _ ((h.trans (_root_.Orientation.neg_neg_eq _)).symm)

/-- The cylinder over a composite of two 1-dimensional cobordisms is the horizontal composite of
the cylinders over them. -/
theorem isHorizontalGluing_cylinder {W : Cobordism Y₀ Y₁} {W' : Cobordism Y₁ Y₂}
    {V : Cobordism Y₀ Y₂} (h : W.IsGluing W' V) : ∃ (e : W.W → V.W) (e' : W'.W → V.W),
      (cylinder W).IsHorizontalGluing (cylinder W') (cylinder V) e e' e e' := by
  obtain ⟨e, e', h1, h2, h3, h1', h2', h3', -, -, hu, hi, hm, h4, h4'⟩ := h
  have hid : ∀ t, Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : unitInterval → unitInterval) t) :=
    fun t => by
      rw [mfderiv_id]
      exact Function.injective_id
  refine ⟨e, e', map e id, map e' id, contMDiff_map h1 contMDiff_id, isClosedEmbedding_map h2 .id,
    mfderiv_map_injective h1 contMDiff_id h3 hid, contMDiff_map h1' contMDiff_id,
    isClosedEmbedding_map h2' .id, mfderiv_map_injective h1' contMDiff_id h3' hid, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun q => ?_
    obtain ⟨⟨x, t⟩, rfl⟩ := exists_toCyl_eq q
    exact (hu.symm.subset (mem_univ x)).imp (fun hx => toCyl_mem_range_map.2 ⟨hx, t, rfl⟩)
      fun hx => toCyl_mem_range_map.2 ⟨hx, t, rfl⟩
  · ext q
    obtain ⟨⟨x, t⟩, rfl⟩ := exists_toCyl_eq q
    refine Iff.trans (and_congr toCyl_mem_range_map toCyl_mem_range_map) ?_
    constructor
    · rintro ⟨⟨hx, -⟩, hx', -⟩
      obtain ⟨y, rfl⟩ := hi.subset ⟨hx, hx'⟩
      exact ⟨(y, t), map_toCyl e id (W.inclOut y, t)⟩
    · rintro ⟨⟨y, s⟩, hy⟩
      have h := (toCyl V.W).injective ((map_toCyl e id (W.inclOut y, s)).symm.trans hy)
      have hx := hi.symm.subset ⟨y, congrArg Prod.fst h⟩
      exact ⟨⟨hx.1, t, rfl⟩, hx.2, t, rfl⟩
  · exact funext fun p => (map_toCyl e id (W.inclOut p.1, p.2)).trans
      ((congrArg (fun x => toCyl V.W (x, p.2)) (congrFun hm p.1)).trans
        (map_toCyl e' id (W'.inclIn p.1, p.2)).symm)
  · exact funext fun p => (map_toCyl e id (W.inclIn p.1, p.2)).trans
      (congrArg (fun x => toCyl V.W (x, p.2)) (congrFun h4 p.1))
  · exact funext fun p => (map_toCyl e' id (W'.inclOut p.1, p.2)).trans
      (congrArg (fun x => toCyl V.W (x, p.2)) (congrFun h4' p.1))
  · exact funext fun x => (map_toCyl e id (x, 0)).symm
  · exact funext fun x => (map_toCyl e' id (x, 0)).symm
  · exact funext fun x => (map_toCyl e id (x, 1)).symm
  · exact funext fun x => (map_toCyl e' id (x, 1)).symm

/-- Two cylinders over a 1-dimensional cobordism, one after the other, make up the cylinder. -/
theorem isVerticalGluing_cylinder (W : Cobordism Y₀ Y₁) :
    (cylinder W).IsVerticalGluing (cylinder W) (cylinder W) := by
  have hid : ∀ x, Function.Injective (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1))
      (id : W.W → W.W) x) := fun x => by
    rw [mfderiv_id]
    exact Function.injective_id
  have hl := contMDiff_of_affine (σ := lower) fun _ => rfl
  have hu := contMDiff_of_affine (σ := upper) fun _ => rfl
  have h2 : (2⁻¹ : ℝ) ≠ 0 := by norm_num
  refine ⟨map id lower, map id upper, contMDiff_map contMDiff_id hl,
    isClosedEmbedding_map .id (hl.continuous.isClosedEmbedding strictMono_lower.injective),
    mfderiv_map_injective contMDiff_id hl hid (mfderiv_injective_of_affine h2 fun _ => rfl),
    contMDiff_map contMDiff_id hu,
    isClosedEmbedding_map .id (hu.continuous.isClosedEmbedding strictMono_upper.injective),
    mfderiv_map_injective contMDiff_id hu hid (mfderiv_injective_of_affine h2 fun _ => rfl),
    ?_, ?_, ?_, ?_, ?_, lower 1, lower, upper, hl.continuous, strictMono_lower, lower_zero, rfl,
    hu.continuous, strictMono_upper, lower_one.symm, upper_one, ?_, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun q => ?_
    obtain ⟨⟨x, t⟩, rfl⟩ := exists_toCyl_eq q
    exact (le_total (t : ℝ) 2⁻¹).imp
      (fun h => toCyl_mem_range_map.2 ⟨⟨x, rfl⟩, mem_range_lower.2 h⟩)
      fun h => toCyl_mem_range_map.2 ⟨⟨x, rfl⟩, mem_range_upper.2 h⟩
  · ext q
    obtain ⟨⟨x, t⟩, rfl⟩ := exists_toCyl_eq q
    refine Iff.trans (and_congr toCyl_mem_range_map toCyl_mem_range_map) ?_
    constructor
    · rintro ⟨⟨-, h⟩, -, h'⟩
      have ht : lower 1 = t := Subtype.ext ((by norm_num [lower] : (lower 1 : ℝ) = 2⁻¹).trans
        (le_antisymm (mem_range_upper.1 h') (mem_range_lower.1 h)))
      exact ⟨x, (map_toCyl id lower (x, 1)).trans (congrArg (fun t => toCyl W.W (x, t)) ht)⟩
    · rintro ⟨y, hy⟩
      have h := (toCyl W.W).injective ((map_toCyl id lower (y, 1)).symm.trans hy)
      have ht : lower 1 = t := congrArg Prod.snd h
      exact ⟨⟨⟨x, rfl⟩, 1, ht⟩, ⟨x, rfl⟩, 0, lower_one.symm.trans ht⟩
  · exact funext fun x => (map_toCyl id lower (x, 1)).trans
      ((congrArg (fun t => toCyl W.W (x, t)) lower_one).trans (map_toCyl id upper (x, 0)).symm)
  · exact funext fun x => (map_toCyl id lower (x, 0)).trans
      (congrArg (fun t => toCyl W.W (x, t)) lower_zero)
  · exact funext fun x => (map_toCyl id upper (x, 1)).trans
      (congrArg (fun t => toCyl W.W (x, t)) upper_one)
  · exact funext fun p => map_toCyl id lower (W.inclIn p.1, p.2)
  · exact funext fun p => map_toCyl id upper (W.inclIn p.1, p.2)
  · exact funext fun p => map_toCyl id lower (W.inclOut p.1, p.2)
  · exact funext fun p => map_toCyl id upper (W.inclOut p.1, p.2)

end Cylinder

section Isomorphic

variable {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n} {W₀ W₁ : Cobordism Y₀ Y₁}

/-- Isomorphism of 2-bordisms is an equivalence relation. -/
theorem isomorphic_equivalence : Equivalence (Isomorphic (W₀ := W₀) (W₁ := W₁)) where
  refl S := ⟨.refl _ _ _, rfl, rfl, rfl, rfl⟩
  symm := by
    rintro S S' ⟨h, h₁, h₂, h₃, h₄⟩
    refine ⟨h.symm, ?_, ?_, ?_, ?_⟩ <;>
    · first | rw [← h₁] | rw [← h₂] | rw [← h₃] | rw [← h₄]
      exact funext fun x => h.symm_apply_apply _
  trans := by
    rintro S S' S'' ⟨h, h₁, h₂, h₃, h₄⟩ ⟨k, k₁, k₂, k₃, k₄⟩
    refine ⟨h.trans k, ?_, ?_, ?_, ?_⟩
    exacts [(congrArg (k ∘ ·) h₁).trans k₁, (congrArg (k ∘ ·) h₂).trans k₂,
      (congrArg (k ∘ ·) h₃).trans k₃, (congrArg (k ∘ ·) h₄).trans k₄]

/-- Two 2-bordisms have the same class exactly when they are isomorphic. -/
theorem toClass_eq_toClass_iff {S S' : TwoBordism W₀ W₁} :
    S.toClass = S'.toClass ↔ S.Isomorphic S' :=
  Quot.eq.trans isomorphic_equivalence.eqvGen_iff

end Isomorphic

end ClosedOrientedManifold.TwoBordism

end
