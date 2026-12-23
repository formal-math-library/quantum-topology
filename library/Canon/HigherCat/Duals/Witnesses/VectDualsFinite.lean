import Canon.HigherCat.Duals.Witnesses.TensorFamilyArrows
import Canon.Lemmas.HigherCat.AdjunctionUnit

/-!
# Dualizable vector spaces are finite-dimensional

In the symmetric monoidal category of vector spaces over a field `K` under the tensor product
(`HigherCat.vectGamma K`), an object with a dual is a finite-dimensional vector space: the
coevaluation is an element of a tensor product, a finite sum of pure tensors, and the triangle
identity writes every vector as a combination of the finitely many first entries. Here this is
proved for the notions of the library: an adjunction cell of the bar construction is a
4-simplex, a 4-tuple of vector spaces inside one commutative algebra, whose unit and counit are
morphisms between tuples cut out of it, and the argument is carried out inside that algebra.

## Main statements

* `HigherCat.TensorFamily.finite_of_isAdjunctionCell`: the second factor of a 4-tuple of vector
  spaces that presents an adjunction in the bar construction is finite-dimensional.
* `HigherCat.TensorFamily.finite_of_isAdjointPair`: a 1-morphism of the bar construction of
  vector spaces with a right adjoint is a finite-dimensional vector space.
* `HigherCat.module_finite_of_isFullyDualizable_vectGamma`: a fully dualizable object of the
  symmetric monoidal category of vector spaces is finite-dimensional.
* `HigherCat.not_hasDuals_vectGamma`: the symmetric monoidal category of all vector spaces
  does not have duals.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace TensorFamily

variable {K : Type u} [Field K]

/-- The finiteness argument for a dualizable vector space, inside the ambient algebra of a
4-tuple `Ω`. Let `w₁` be a morphism between triples cut out of `Ω` whose first factors are the
unit line and the tensor product of the factors `2` and `3`, and `w₂` one whose first factors
are the factor `2` and whose second factors are the tensor product of the factors `3` and `4`
and the unit line. Suppose that `w₁` is the identity on the second factor, the factor `4`, that
`w₂` is the identity on the first factor, and that every vector `a` of the factor `2` is
obtained from some vector `b` of the factor `4` by applying `w₁` and then `w₂` to the total
tensor products. Then the factor `2` is finite-dimensional: `w₁` multiplies by the image `θ`
of the unit, a finite sum of products `p * q` with `p` in the factor `2`, and `w₂` sends
`p * (q * b)` to a multiple of `p`. -/
theorem finite_of_maps (Ω : TensorFamily K 4)
    {φ₁ φ₁' φ₂ φ₂' : @Quiver.Hom SegalGamma _ (4 : ℕ) (2 : ℕ)}
    (w₁ : Ω.along φ₁ ⟶ Ω.along φ₁') (w₂ : Ω.along φ₂ ⟶ Ω.along φ₂')
    (h1 : φ₁.hom.toFun ⁻¹' {1} = ∅) (h3 : φ₁'.hom.toFun ⁻¹' {1} = {2} ∪ {3})
    (h5 : φ₂.hom.toFun ⁻¹' {1} = {2}) (h6 : φ₂.hom.toFun ⁻¹' {2} = {3} ∪ {4})
    (h8 : φ₂'.hom.toFun ⁻¹' {2} = ∅)
    (F1 : ∀ x ∈ Ω.V {4}, w₁.Maps {2} x x) (F2 : ∀ a ∈ Ω.V {2}, w₂.Maps {1} a a)
    (F3 : ∀ a ∈ Ω.V {2}, ∃ b ∈ Ω.V {4}, ∀ y v : Ω.R, w₁.Maps ({1} ∪ {2}) b y →
      w₂.Maps ({1} ∪ {2}) y v → v = a) :
    Module.Finite K (Ω.V {2}) := by
  have d12 : Disjoint ({1} : Set (Fin 3)) {2} := Set.disjoint_singleton.2 (by decide)
  have z1 : (0 : Fin 3) ∉ ({1} : Set (Fin 3)) := by decide
  have z2 : (0 : Fin 3) ∉ ({2} : Set (Fin 3)) := by decide
  have d23 : Disjoint ({2} : Set (Fin 5)) {3} := Set.disjoint_singleton.2 (by decide)
  have d34 : Disjoint ({3} : Set (Fin 5)) {4} := Set.disjoint_singleton.2 (by decide)
  have y2 : (0 : Fin 5) ∉ ({2} : Set (Fin 5)) := by decide
  have y3 : (0 : Fin 5) ∉ ({3} : Set (Fin 5)) := by decide
  have y4 : (0 : Fin 5) ∉ ({4} : Set (Fin 5)) := by decide
  have y34 : (0 : Fin 5) ∉ ({3} ∪ {4} : Set (Fin 5)) := by decide
  have d234 : Disjoint ({2} : Set (Fin 5)) ({3} ∪ {4}) := by
    rw [Set.disjoint_union_right]
    exact ⟨d23, Set.disjoint_singleton.2 (by decide)⟩
  -- the domain of the second map
  have hmem : ∀ x ∈ Ω.V {2} * Ω.V {3}, ∀ b ∈ Ω.V {4},
      x * b ∈ Ω.V (φ₂.hom.toFun ⁻¹' ({1} ∪ {2})) := fun x hx b hb => by
    rw [Set.preimage_union, h5, h6, Ω.V_union _ _ y2 y34 d234, Ω.V_union _ _ y3 y4 d34,
      ← mul_assoc]
    exact Submodule.mul_mem_mul hx hb
  -- the coevaluation element
  obtain ⟨θ, hθ⟩ : ∃ θ : Ω.R, w₁.Maps {1} (1 : Ω.R) θ := w₁.exists_maps (S := {1}) (by
    rw [V_along, h1]
    exact Ω.one_mem)
  have hθ23 : θ ∈ Ω.V {2} * Ω.V {3} := by
    have := hθ.mem_right
    rwa [V_along, h3, Ω.V_union _ _ y2 y3 d23] at this
  have key1 : ∀ x ∈ Ω.V {4}, w₁.Maps ({1} ∪ {2}) x (θ * x) := fun x hx => by
    have h : w₁.Maps ({1} ∪ {2}) ((1 : Ω.R) * x) (θ * x) := hθ.mul z1 z2 d12 (F1 x hx)
    rwa [one_mul] at h
  have key2 : ∀ a ∈ Ω.V {2}, ∀ y ∈ Ω.V ({3} ∪ {4}), ∃ c ∈ Ω.V ∅,
      w₂.Maps ({1} ∪ {2}) (a * y) (a * c) := fun a ha y hy => by
    obtain ⟨c, hc⟩ : ∃ c : Ω.R, w₂.Maps {2} y c :=
      w₂.exists_maps (S := {2}) (by rwa [V_along, h6])
    refine ⟨c, ?_, (F2 a ha).mul z1 z2 d12 hc⟩
    have := hc.mem_right
    rwa [V_along, h8] at this
  obtain ⟨T, T', hT, hT', hθT⟩ := Submodule.mem_span_mul_finite_of_mem_mul hθ23
  rw [← Submodule.span_mul_span] at hθT
  have hTle : Submodule.span K (T : Set Ω.R) ≤ Ω.V {2} := Submodule.span_le.2 hT
  have hT'le : Submodule.span K (T' : Set Ω.R) ≤ Ω.V {3} := Submodule.span_le.2 hT'
  have claim : ∀ θ' ∈ Submodule.span K (T : Set Ω.R) * Submodule.span K (T' : Set Ω.R),
      θ' ∈ Ω.V {2} * Ω.V {3} ∧ ∀ b ∈ Ω.V {4}, ∀ v : Ω.R, w₂.Maps ({1} ∪ {2}) (θ' * b) v →
        v ∈ Submodule.span K (T : Set Ω.R) := by
    intro θ' hθ'
    refine Submodule.mul_induction_on hθ' (fun p hp q hq => ?_) (fun x y ihx ihy => ?_)
    · refine ⟨Submodule.mul_mem_mul (hTle hp) (hT'le hq), fun b hb v hv => ?_⟩
      obtain ⟨c, hc, hpc⟩ := key2 p (hTle hp) (q * b) (Ω.mul_mem y3 y4 d34 (hT'le hq) hb)
      rw [mul_assoc] at hv
      rw [hv.unique hpc]
      rw [Ω.V_empty] at hc
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hc
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hp
    · refine ⟨add_mem ihx.1 ihy.1, fun b hb v hv => ?_⟩
      obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Ω.R, w₂.Maps ({1} ∪ {2}) (x * b) v₁ :=
        w₂.exists_maps (S := {1} ∪ {2}) (hmem x ihx.1 b hb)
      obtain ⟨v₂, hv₂⟩ : ∃ v₂ : Ω.R, w₂.Maps ({1} ∪ {2}) (y * b) v₂ :=
        w₂.exists_maps (S := {1} ∪ {2}) (hmem y ihy.1 b hb)
      rw [add_mul] at hv
      have hsum : w₂.Maps ({1} ∪ {2}) (x * b + y * b) (v₁ + v₂) := hv₁.add hv₂
      rw [hv.unique hsum]
      exact add_mem (ihx.2 b hb v₁ hv₁) (ihy.2 b hb v₂ hv₂)
  have hle : Ω.V {2} ≤ Submodule.span K (T : Set Ω.R) := fun a ha => by
    obtain ⟨b, hb, hab⟩ := F3 a ha
    obtain ⟨v, hv⟩ : ∃ v : Ω.R, w₂.Maps ({1} ∪ {2}) (θ * b) v :=
      w₂.exists_maps (S := {1} ∪ {2}) (hmem θ hθ23 b hb)
    rw [← hab _ v (key1 b hb) hv]
    exact (claim θ hθT).2 b hb v hv
  exact Module.Finite.iff_fg.2 ⟨T, le_antisymm hTle hle⟩


/-- If a 4-tuple `Ω` of vector spaces presents an adjunction in the bar construction of vector
spaces, its factor with label `2`, the left adjoint, is finite-dimensional. -/
theorem finite_of_isAdjunctionCell (Ω : TensorFamily K 4)
    (h : AdmitsAdjoints.IsAdjunctionCell (gammaBar (tensorFamilyGamma K)) (isoNervePoint Ω)) :
    Module.Finite K (Ω.V {2}) := by
  obtain ⟨A, B, C, D, T, T', hAs, hAt, hBs, hBt, -, -, -, -, hTs, hTt, -, -, hA, hB, -, -, -, -,
    ⟨z, hz1, hz2⟩, -⟩ := (unitCounitCell_iff_adjunctionArrows
      (Y := gammaBar (tensorFamilyGamma K)) (isoNervePoint Ω)).1 h
  rw [triangleOf_gammaBar_isoNervePoint] at hAs hAt hBs hBt hTs hTt
  obtain ⟨w₁, rfl⟩ : ∃ w₁ : Ω.along (cutHom (SimplexCategory.mkOfLeComp (n := 4) 3 (3 ⊔ 3)
      (3 ⊔ 3 ⊔ 4) le_sup_left le_sup_left)) ⟶ Ω.along (cutHom (SimplexCategory.mkOfLeComp
      (n := 4) 1 (1 ⊔ 3) (1 ⊔ 3 ⊔ 4) le_sup_left le_sup_left)), A = isoNerveArrow w₁ :=
    exists_isoNerveArrow_of_src_tgt A hAs hAt
  obtain ⟨w₂, rfl⟩ : ∃ w₂ : Ω.along (cutHom (SimplexCategory.mkOfLeComp (n := 4) 1 (1 ⊔ 2)
      (1 ⊔ 2 ⊔ 4) le_sup_left le_sup_left)) ⟶ Ω.along (cutHom (SimplexCategory.mkOfLeComp
      (n := 4) 1 (1 ⊔ 2) (1 ⊔ 2 ⊔ 2) le_sup_left le_sup_left)), B = isoNerveArrow w₂ :=
    exists_isoNerveArrow_of_src_tgt B hBs hBt
  obtain ⟨t, rfl⟩ : ∃ t : Ω.along (cutHom (SimplexCategory.mkOfLeComp (n := 4) 0 (0 ⊔ 1)
      (0 ⊔ 1 ⊔ 2) le_sup_left le_sup_left)) ⟶ Ω.along (cutHom (SimplexCategory.mkOfLeComp
      (n := 4) 2 (2 ⊔ 3) (2 ⊔ 3 ⊔ 4) le_sup_left le_sup_left)), T = isoNerveArrow t :=
    exists_isoNerveArrow_of_src_tgt T hTs hTt
  have hid : ∀ a b : Fin 5, HoArrow.id (edgeOf (gammaBar (tensorFamilyGamma K))
      (isoNervePoint Ω) a b) = isoNerveArrow (𝟙 (Ω.along (cutHom
        (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left)))) := fun a b =>
    (congrArg HoArrow.id (edgeOf_gammaBar_isoNervePoint Ω a b)).trans (isoNerveArrow_id _)
  have hA' : isoNerveArrow (Ω.alongMap (cutHom (SimplexCategory.δ 0)) w₁) =
      isoNerveArrow (𝟙 (Ω.along (cutHom (SimplexCategory.mkOfLe (n := 4) 3 (3 ⊔ 4)
        le_sup_left)))) :=
    (map_gammaBar_isoNerveArrow_along Ω (SimplexCategory.δ 0) w₁).symm.trans (hA.trans (hid 3 4))
  have hB' : isoNerveArrow (Ω.alongMap (cutHom (SimplexCategory.δ 2)) w₂) =
      isoNerveArrow (𝟙 (Ω.along (cutHom (SimplexCategory.mkOfLe (n := 4) 1 (1 ⊔ 2)
        le_sup_left)))) :=
    (map_gammaBar_isoNerveArrow_along Ω (SimplexCategory.δ 2) w₂).symm.trans (hB.trans (hid 1 2))
  have hz1' : HoArrow.IsComposite (isoNerveArrow (Ω.alongMap (cutHom (SimplexCategory.δ 1)) w₁))
      (isoNerveArrow (Ω.alongMap (cutHom (SimplexCategory.δ 1)) w₂)) z :=
    (map_gammaBar_isoNerveArrow_along Ω (SimplexCategory.δ 1) w₁) ▸
      (map_gammaBar_isoNerveArrow_along Ω (SimplexCategory.δ 1) w₂) ▸ hz1
  obtain ⟨ζ, rfl⟩ : ∃ ζ : Ω.along (cutHom (SimplexCategory.mkOfLeComp (n := 4) 3 (3 ⊔ 3)
      (3 ⊔ 3 ⊔ 4) le_sup_left le_sup_left) ≫ cutHom (SimplexCategory.δ 1)) ⟶
      Ω.along (cutHom (SimplexCategory.mkOfLeComp (n := 4) 1 (1 ⊔ 2) (1 ⊔ 2 ⊔ 2) le_sup_left
        le_sup_left) ≫ cutHom (SimplexCategory.δ 1)), z = isoNerveArrow ζ :=
    exists_isoNerveArrow_of_src_tgt z
      (hz1'.endpoints.2.1.trans (isoNerveArrow_src _))
      (hz1'.endpoints.2.2.trans (isoNerveArrow_tgt _))
  have hz2' : HoArrow.IsComposite (isoNerveArrow (Ω.alongMap (cutHom (SimplexCategory.δ 0)) t))
      (isoNerveArrow ζ) (isoNerveArrow (𝟙 (Ω.along (cutHom (SimplexCategory.mkOfLe (n := 4) 1
        (1 ⊔ 2) le_sup_left))))) :=
    (map_gammaBar_isoNerveArrow_along Ω (SimplexCategory.δ 0) t) ▸ (hid 1 2) ▸ hz2
  have s1 : (cutHom (SimplexCategory.δ (0 : Fin 3))).hom.toFun ⁻¹' {1} = ({2} : Set (Fin 3)) := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    revert j
    decide
  have s2 : (cutHom (SimplexCategory.δ (2 : Fin 3))).hom.toFun ⁻¹' {1} = ({1} : Set (Fin 3)) := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    revert j
    decide
  have s3 : (cutHom (SimplexCategory.δ (1 : Fin 3))).hom.toFun ⁻¹' {1} =
      ({1} ∪ {2} : Set (Fin 3)) := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    revert j
    decide
  have s4 : (cutHom (SimplexCategory.mkOfLe (n := 4) 3 (3 ⊔ 4) le_sup_left)).hom.toFun ⁻¹' {1} =
      ({4} : Set (Fin 5)) := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    revert j
    decide
  have s5 : (cutHom (SimplexCategory.mkOfLe (n := 4) 1 (1 ⊔ 2) le_sup_left)).hom.toFun ⁻¹' {1} =
      ({2} : Set (Fin 5)) := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    revert j
    decide
  have s6 : (cutHom (SimplexCategory.mkOfLeComp (n := 4) 0 (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left
      le_sup_left)).hom.toFun ⁻¹' {2} = ({2} : Set (Fin 5)) := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    revert j
    decide
  have s7 : (cutHom (SimplexCategory.mkOfLeComp (n := 4) 2 (2 ⊔ 3) (2 ⊔ 3 ⊔ 4) le_sup_left
      le_sup_left)).hom.toFun ⁻¹' {2} = ({4} : Set (Fin 5)) := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    revert j
    decide
  refine finite_of_maps Ω w₁ w₂ ?_ ?_ ?_ ?_ ?_ (fun x hx => ?_) (fun a ha => ?_)
    (fun a ha => ?_)
  · ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    revert j
    decide
  · ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    revert j
    decide
  · ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    revert j
    decide
  · ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    revert j
    decide
  · ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    revert j
    decide
  · have h1 := (maps_iff_of_isoNerveArrow_eq Ω hA' (cutHom_comp_eq (by decide))
      (cutHom_comp_eq (by decide)) {1} x x).2 (Hom.maps_id.2 ⟨by rwa [V_along, s4], rfl⟩)
    have h2 := (alongMap_maps Ω _ w₁ {1} x x).1 h1
    rwa [s1] at h2
  · have h1 := (maps_iff_of_isoNerveArrow_eq Ω hB' (cutHom_comp_eq (by decide))
      (cutHom_comp_eq (by decide)) {1} a a).2 (Hom.maps_id.2 ⟨by rwa [V_along, s5], rfl⟩)
    have h2 := (alongMap_maps Ω _ w₂ {1} a a).1 h1
    rwa [s2] at h2
  · obtain ⟨b, hb⟩ : ∃ b : Ω.R, t.Maps {2} a b := t.exists_maps (by rwa [V_along, s6])
    have hb4 : b ∈ Ω.V {4} := by
      have := hb.mem_right
      rwa [V_along, s7] at this
    refine ⟨b, hb4, fun y v hy hv => ?_⟩
    have hζ : ζ.Maps {1} b v := maps_of_isComposite Ω hz1'
      ((cutHom_comp_eq (χ := SimplexCategory.mkOfLe (n := 4) 1 4 (by decide)) (by decide)).trans
        (cutHom_comp_eq (by decide)).symm)
      rfl rfl (y := y) ((alongMap_maps Ω _ w₁ {1} b y).2 (by rwa [s3]))
      ((alongMap_maps Ω _ w₂ {1} y v).2 (by rwa [s3]))
    have hid := maps_of_isComposite Ω hz2'
      ((cutHom_comp_eq (χ := SimplexCategory.mkOfLe (n := 4) 3 4 (by decide)) (by decide)).trans
        (cutHom_comp_eq (by decide)).symm) (cutHom_comp_eq (by decide)) (cutHom_comp_eq (by decide))
      (y := b) ((alongMap_maps Ω _ t {1} a b).2 (by rwa [s1])) hζ
    exact (Hom.maps_id.1 hid).2.symm


/-- A 1-morphism of the bar construction of vector spaces that has a right adjoint is a
finite-dimensional vector space. -/
theorem finite_of_isAdjointPair
    (l r : (((gammaBar (tensorFamilyGamma K)) _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (h : AdmitsAdjoints.IsAdjointPair (gammaBar (tensorFamilyGamma K)) l r) :
    Module.Finite K ((isoNerveObj (C := TensorFamily K 1) l).V {1}) := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, -⟩ := h
  obtain ⟨Ω, rfl⟩ : ∃ Ω : TensorFamily K 4, isoNervePoint Ω = ω :=
    ⟨_, isoNervePoint_isoNerveObj (C := TensorFamily K 4) ω⟩
  obtain ⟨f, rfl⟩ : ∃ f : isoNerveObj (C := TensorFamily K 1) l ⟶
      Ω.along (cutHom (SimplexCategory.mkOfLe (n := 4) 1 (1 ⊔ 2) le_sup_left)),
      e = isoNerveArrow f :=
    exists_isoNerveArrow_of_src_tgt e
      (hes.trans (isoNervePoint_isoNerveObj (C := TensorFamily K 1) l).symm)
      (het.trans (edgeOf_gammaBar_isoNervePoint Ω 1 2))
  have hf : IsIso f := (isIso_isoNerveArrow_iff f).1 he
  have s5 : (cutHom (SimplexCategory.mkOfLe (n := 4) 1 (1 ⊔ 2) le_sup_left)).hom.toFun ⁻¹' {1} =
      ({2} : Set (Fin 5)) := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    revert j
    decide
  have h2 : Module.Finite K (Ω.V {2}) := finite_of_isAdjunctionCell Ω hω
  have h1 : Module.Finite K ((Ω.along (cutHom (SimplexCategory.mkOfLe (n := 4) 1 (1 ⊔ 2)
      le_sup_left))).V {1}) := by
    rw [V_along, s5]
    exact h2
  exact Module.Finite.equiv (appEquiv (asIso f) {1}).symm

end TensorFamily

variable (K : Type u) [Field K]

/-- A fully dualizable object of the symmetric monoidal category of vector spaces has a
finite-dimensional underlying vector space: it is equivalent to the image of an object with a
dual, and a symmetric monoidal functor carries duals to duals. -/
theorem module_finite_of_isFullyDualizable_vectGamma (x : ((vectGamma K).obj (1 : ℕ)).Obj)
    (h : IsFullyDualizable (vectGamma K) x) : Module.Finite K (vectGamma.space K x) := by
  obtain ⟨D, F, d, -, hD, hx⟩ := h
  obtain ⟨g, hg⟩ := exists_isAdjointPair_gammaBar_of_hasDuals hD (tensorFamilyGamma K) F d
  have : Module.Finite K (vectGamma.space K
      (((F.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) d)) :=
    TensorFamily.finite_of_isAdjointPair _ _ hg
  obtain ⟨e⟩ := (isEquivalentObj_vectGamma_iff K _ _).1 hx
  exact Module.Finite.equiv e

/-- If the object given by a vector space `V` is fully dualizable, then `V` is
finite-dimensional. -/
theorem module_finite_of_isFullyDualizable_vectGamma_object (V : ModuleCat.{u} K)
    (h : IsFullyDualizable (vectGamma K) (vectGamma.object K V)) : Module.Finite K V := by
  have := module_finite_of_isFullyDualizable_vectGamma K _ h
  exact Module.Finite.equiv (vectGamma.spaceObjectEquiv K V)

/-- The symmetric monoidal category of all vector spaces over a field does not have duals: the
space of finitely supported functions on the natural numbers is not finite-dimensional. -/
theorem not_hasDuals_vectGamma : ¬ HasDuals (vectGamma K) := by
  intro h
  have hfd : IsFullyDualizable (vectGamma K)
      (vectGamma.object K (ModuleCat.of K (ULift.{u} ℕ →₀ K))) :=
    ⟨vectGamma K, 𝟙 _, _, isSymmetricMonoidal_vectGamma K, h,
      (isEquivalentObj_vectGamma_iff K _ _).2 ⟨LinearEquiv.refl K _⟩⟩
  have := module_finite_of_isFullyDualizable_vectGamma_object K _ hfd
  have hfin : Finite (ULift.{u} ℕ) :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K) (ι := ULift.{u} ℕ))
  exact not_finite (ULift.{u} ℕ)

end HigherCat
