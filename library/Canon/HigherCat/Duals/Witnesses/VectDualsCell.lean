import Canon.HigherCat.Duals.Witnesses.FdTensorFamilyArrows
import Canon.Lemmas.HigherCat.AdjunctionUnit

/-!
# A duality pairing gives an adjunction in the bar construction of vector spaces

Let `Ω` be a 4-tuple of finite-dimensional vector spaces with all its tensor products, a
4-simplex of the bar construction of the finite-dimensional vector spaces. If the factors `1`
and `3` are identified, the factors `2` and `4` are identified, and the factors `1` and `2` are
in duality, by a bilinear pairing and a finite family of pairs of vectors satisfying the two
triangle identities, then `Ω` presents an adjunction in the sense of
`HigherCat.AdmitsAdjoints.IsAdjunctionCell`: the factor `2` is left adjoint to the factor `3`.
The unit multiplies by the coevaluation element, the counit is the pairing, and all the
conditions are verified on elements of the ambient algebra of `Ω`.

## Main statements

* `HigherCat.TensorFamily.isAdjunctionCell_of_pairing`: the adjunction cell of a duality
  pairing.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The map of pointed sets from `⟨n⟩` to `⟨2⟩` induced by the inclusion of the vertices
`a ≤ b ≤ c` of a triangle of an `n`-simplex: it sends the labels after `a` up to `b` to `1`,
those after `b` up to `c` to `2` and the others to the base point. -/
abbrev triCut {n : ℕ} (a b c : Fin (n + 1)) : @Quiver.Hom SegalGamma _ (n : ℕ) (2 : ℕ) :=
  cutHom (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left)

/-- The map of pointed sets from `⟨2⟩` to `⟨1⟩` induced by the face `i` of a triangle. -/
abbrev faceCut (i : Fin 3) : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) :=
  cutHom (SimplexCategory.δ i)

/-- The map of pointed sets from `⟨n⟩` to `⟨1⟩` induced by the inclusion of the vertices
`a ≤ b` of an edge of an `n`-simplex: it sends the labels after `a` up to `b` to `1` and the
others to the base point. -/
abbrev edgeCut {n : ℕ} (a b : Fin (n + 1)) : @Quiver.Hom SegalGamma _ (n : ℕ) (1 : ℕ) :=
  cutHom (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left)

/-- Two maps of pointed sets in Segal's category are equal when they agree at every
element; for explicit maps this is decidable. -/
theorem segalGamma_hom_ext {m k : ℕ} {φ φ' : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    (h : ∀ j, φ.hom.toFun j = φ'.hom.toFun j) : φ = φ' :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext h))

/-- A composition relation between arrows of a homotopy category may be transported along
equalities of the three arrows. -/
theorem HoArrow.IsComposite.of_eq {X : SimplicialObject SSet.{u}} {a b c a' b' c' : HoArrow X}
    (h : HoArrow.IsComposite a' b' c') (ha : a = a') (hb : b = b') (hc : c = c') :
    HoArrow.IsComposite a b c := by
  subst ha hb hc
  exact h

namespace TensorFamily

variable {K : Type u} [Field K]

/-- The identification of the field with the empty tensor product sends a scalar `c` to
`c` times the unit. -/
theorem coe_unitEquiv {m : ℕ} (X : TensorFamily K m) (c : K) : (X.unitEquiv c : X.R) = c • 1 := by
  have h : X.unitEquiv c = c • X.unitEquiv 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [h, Submodule.coe_smul, coe_unitEquiv_one]

section Cell

variable (Ω : (finiteDimensional K 4).FullSubcategory)

/-- Multiplication by an element `θ` of the tensor product of the factors `2` and `3` is a
linear map from the empty tensor product, the line spanned by the unit, to that tensor
product. -/
theorem exists_linearMap_mul_right {θ : Ω.obj.R} (hθ : θ ∈ Ω.obj.V ({2} ∪ {3})) :
    ∃ L : Ω.obj.V ∅ →ₗ[K] Ω.obj.V ({2} ∪ {3}), ∀ (x : Ω.obj.R) (hx : x ∈ Ω.obj.V ∅),
      (L ⟨x, hx⟩ : Ω.obj.R) = x * θ := by
  have hmaps : ∀ x ∈ Ω.obj.V ∅, LinearMap.mulRight K θ x ∈ Ω.obj.V ({2} ∪ {3}) := by
    intro x hx
    rw [Ω.obj.V_empty] at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hx
    rw [LinearMap.mulRight_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ c hθ
  exact ⟨(LinearMap.mulRight K θ).restrict hmaps, fun x hx => rfl⟩

/-- A bilinear pairing `B` of the factors `1` and `2` gives a linear map from their tensor
product to the empty tensor product sending a product `x * y` to `B x y` times the unit. -/
theorem exists_linearMap_pairing (B : Ω.obj.V {1} →ₗ[K] Ω.obj.V {2} →ₗ[K] K) :
    ∃ L : Ω.obj.V ({1} ∪ {2}) →ₗ[K] Ω.obj.V ∅, ∀ (x : Ω.obj.V {1}) (y : Ω.obj.V {2})
      (h : (x : Ω.obj.R) * (y : Ω.obj.R) ∈ Ω.obj.V ({1} ∪ {2})),
      (L ⟨(x : Ω.obj.R) * (y : Ω.obj.R), h⟩ : Ω.obj.R) = B x y • 1 := by
  have y1 : (0 : Fin 5) ∉ ({1} : Set (Fin 5)) := by decide
  have y2 : (0 : Fin 5) ∉ ({2} : Set (Fin 5)) := by decide
  have d12 : Disjoint ({1} : Set (Fin 5)) {2} := Set.disjoint_singleton.2 (by decide)
  refine ⟨Ω.obj.unitEquiv.toLinearMap ∘ₗ TensorProduct.lift B ∘ₗ
    (Ω.obj.mulEquiv {1} {2} y1 y2 d12).symm.toLinearMap, fun x y h => ?_⟩
  have e : (Ω.obj.mulEquiv {1} {2} y1 y2 d12).symm ⟨(x : Ω.obj.R) * (y : Ω.obj.R), h⟩ =
      x ⊗ₜ[K] y := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (Ω.obj.coe_mulEquiv_tmul {1} {2} y1 y2 d12 x y).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, e,
    TensorProduct.lift.tmul, coe_unitEquiv]


/-- A duality pairing gives an adjunction cell. Let `Ω` be a 4-tuple of finite-dimensional
vector spaces, with linear equivalences `τ₁` of the factors `1` and `3` and `τ₂` of the factors
`2` and `4`, a bilinear pairing `B` of the factors `1` and `2`, and finitely many vectors `p i`
of the factor `2` and `q i` of the factor `1` such that `∑ i, B (q i) a • p i = a` and
`∑ i, B x (p i) • q i = x` for all `a` and `x`. Then `Ω`, as a 4-simplex of the bar
construction of the finite-dimensional vector spaces, presents an adjunction: the unit
multiplies by `∑ i, p i * τ₁ (q i)`, the counit is the pairing, the four whiskerings are
morphisms between triangles of `Ω` built from these, and the triangle identities are the two
identities of the pairing. -/
theorem isAdjunctionCell_of_pairing (τ₁ : Ω.obj.V {1} ≃ₗ[K] Ω.obj.V {3})
    (τ₂ : Ω.obj.V {2} ≃ₗ[K] Ω.obj.V {4}) (B : Ω.obj.V {1} →ₗ[K] Ω.obj.V {2} →ₗ[K] K)
    {I : Type*} [Fintype I] (p : I → Ω.obj.V {2}) (q : I → Ω.obj.V {1})
    (Z1 : ∀ a : Ω.obj.V {2}, ∑ i, B (q i) a • (p i : Ω.obj.R) = a)
    (Z2 : ∀ x : Ω.obj.V {1}, ∑ i, B x (p i) • (q i : Ω.obj.R) = x) :
    AdmitsAdjoints.IsAdjunctionCell (gammaBar (fdTensorFamilyGamma K)) (isoNervePoint Ω) := by
  have y1 : (0 : Fin 5) ∉ ({1} : Set (Fin 5)) := by decide
  have y2 : (0 : Fin 5) ∉ ({2} : Set (Fin 5)) := by decide
  have y3 : (0 : Fin 5) ∉ ({3} : Set (Fin 5)) := by decide
  have y4 : (0 : Fin 5) ∉ ({4} : Set (Fin 5)) := by decide
  have d12 : Disjoint ({1} : Set (Fin 5)) {2} := Set.disjoint_singleton.2 (by decide)
  have d23 : Disjoint ({2} : Set (Fin 5)) {3} := Set.disjoint_singleton.2 (by decide)
  have d34 : Disjoint ({3} : Set (Fin 5)) {4} := Set.disjoint_singleton.2 (by decide)
  have z1 : (0 : Fin 3) ∉ ({1} : Set (Fin 3)) := by decide
  have z2 : (0 : Fin 3) ∉ ({2} : Set (Fin 3)) := by decide
  have e12 : Disjoint ({1} : Set (Fin 3)) {2} := Set.disjoint_singleton.2 (by decide)
  have sd0 : (faceCut 0).hom.toFun ⁻¹' {1} = ({2} : Set (Fin 3)) :=
    preimage_eq_of_forall _ (by decide)
  have sd1 : (faceCut 1).hom.toFun ⁻¹' {1} = ({1} ∪ {2} : Set (Fin 3)) :=
    preimage_eq_of_forall _ (by decide)
  have sd2 : (faceCut 2).hom.toFun ⁻¹' {1} = ({1} : Set (Fin 3)) :=
    preimage_eq_of_forall _ (by decide)
  -- the coevaluation element
  obtain ⟨θ, hθdef⟩ : ∃ θ : Ω.obj.R, θ = ∑ i, (p i : Ω.obj.R) * (τ₁ (q i) : Ω.obj.R) := ⟨_, rfl⟩
  have hθ : θ ∈ Ω.obj.V ({2} ∪ {3}) := by
    rw [hθdef]
    exact sum_mem fun i _ => Ω.obj.mul_mem y2 y3 d23 (p i).2 (τ₁ (q i)).2
  obtain ⟨Lη, hLη⟩ := exists_linearMap_mul_right Ω hθ
  obtain ⟨Lε, hLε⟩ := exists_linearMap_pairing Ω B
  -- the six morphisms
  obtain ⟨T, hT1, hT2⟩ := exists_hom_along₂ Ω.obj (triCut 0 1 2) (triCut 2 3 4)
    (preimage_eq_of_forall _ (by decide)) (preimage_eq_of_forall _ (by decide))
    (preimage_eq_of_forall _ (by decide)) (preimage_eq_of_forall _ (by decide))
    (isLinearGraph_of_linearMap τ₁.toLinearMap) (isLinearGraph_of_linearMap τ₂.toLinearMap)
  obtain ⟨T', hT'1, hT'2⟩ := exists_hom_along₂ Ω.obj (triCut 2 3 4) (triCut 0 1 2)
    (preimage_eq_of_forall _ (by decide)) (preimage_eq_of_forall _ (by decide))
    (preimage_eq_of_forall _ (by decide)) (preimage_eq_of_forall _ (by decide))
    (isLinearGraph_of_linearMap τ₁.symm.toLinearMap)
    (isLinearGraph_of_linearMap τ₂.symm.toLinearMap)
  obtain ⟨mC, hC1, hC2⟩ := exists_hom_along₂ Ω.obj (triCut 0 1 1) (triCut 0 1 3)
    (preimage_eq_of_forall _ (by decide)) (preimage_eq_of_forall _ (by decide))
    (preimage_eq_of_forall _ (by decide)) (preimage_eq_of_forall _ (by decide))
    (isLinearGraph_id (Ω.obj.V {1})) (isLinearGraph_of_linearMap Lη)
  obtain ⟨mD, hD1, hD2⟩ := exists_hom_along₂ Ω.obj (triCut 0 2 3) (triCut 2 2 3)
    (preimage_eq_of_forall _ (by decide)) (preimage_eq_of_forall _ (by decide))
    (preimage_eq_of_forall _ (by decide)) (preimage_eq_of_forall _ (by decide))
    (isLinearGraph_of_linearMap Lε) (isLinearGraph_id (Ω.obj.V {3}))
  obtain ⟨mA, hA1, hA2⟩ := exists_hom_along₂ Ω.obj (triCut 3 3 4) (triCut 1 3 4)
    (preimage_eq_of_forall _ (by decide)) (preimage_eq_of_forall _ (by decide))
    (preimage_eq_of_forall _ (by decide)) (preimage_eq_of_forall _ (by decide))
    (isLinearGraph_of_linearMap Lη) (isLinearGraph_id (Ω.obj.V {4}))
  have gT' : IsLinearGraph (Ω.obj.V ({3} ∪ {4})) (Ω.obj.V ({1} ∪ {2}))
      (T'.Maps ({1} ∪ {2})) := by
    have h := T'.isLinearGraph ({1} ∪ {2})
    have s1 : (triCut (n := 4) 2 3 4).hom.toFun ⁻¹' ({1} ∪ {2}) = ({3} ∪ {4} : Set (Fin 5)) :=
      preimage_eq_of_forall _ (by decide)
    have s2 : (triCut (n := 4) 0 1 2).hom.toFun ⁻¹' ({1} ∪ {2}) = ({1} ∪ {2} : Set (Fin 5)) :=
      preimage_eq_of_forall _ (by decide)
    rw [V_along, V_along, s1, s2] at h
    exact h
  obtain ⟨mB, hB1, hB2⟩ := exists_hom_along₂ Ω.obj (triCut 1 2 4) (triCut 1 2 2)
    (preimage_eq_of_forall _ (by decide)) (preimage_eq_of_forall _ (by decide))
    (preimage_eq_of_forall _ (by decide)) (preimage_eq_of_forall _ (by decide))
    (isLinearGraph_id (Ω.obj.V {2})) (gT'.comp ((isLinearGraph_of_linearMap Lε).congr hD1))
  -- values of the six morphisms
  have tT2 : ∀ a : Ω.obj.V {2}, T.Maps {2} (a : Ω.obj.R) (τ₂ a : Ω.obj.R) :=
    fun a => (hT2 _ _).2 ⟨a.2, rfl⟩
  have tT'1 : ∀ x : Ω.obj.V {1}, T'.Maps {1} (τ₁ x : Ω.obj.R) (x : Ω.obj.R) :=
    fun x => (hT'1 _ _).2 ⟨(τ₁ x).2, congrArg Subtype.val (τ₁.symm_apply_apply x)⟩
  have tT'2 : ∀ a : Ω.obj.V {2}, T'.Maps {2} (τ₂ a : Ω.obj.R) (a : Ω.obj.R) :=
    fun a => (hT'2 _ _).2 ⟨(τ₂ a).2, congrArg Subtype.val (τ₂.symm_apply_apply a)⟩
  have tA1 : mA.Maps {1} (1 : Ω.obj.R) θ :=
    (hA1 _ _).2 ⟨Ω.obj.one_mem, (hLη 1 _).trans (one_mul θ)⟩
  have tA2 : ∀ y ∈ Ω.obj.V {4}, mA.Maps {2} y y := fun y hy => (hA2 _ _).2 ⟨hy, rfl⟩
  have tC1 : ∀ x ∈ Ω.obj.V {1}, mC.Maps {1} x x := fun x hx => (hC1 _ _).2 ⟨hx, rfl⟩
  have tC2 : mC.Maps {2} (1 : Ω.obj.R) θ :=
    (hC2 _ _).2 ⟨Ω.obj.one_mem, (hLη 1 _).trans (one_mul θ)⟩
  have tD1 : ∀ (x : Ω.obj.V {1}) (y : Ω.obj.V {2}),
      mD.Maps {1} ((x : Ω.obj.R) * (y : Ω.obj.R)) (B x y • (1 : Ω.obj.R)) :=
    fun x y => (hD1 _ _).2 ⟨Ω.obj.mul_mem y1 y2 d12 x.2 y.2, hLε x y _⟩
  have tD2 : ∀ z ∈ Ω.obj.V {3}, mD.Maps {2} z z := fun z hz => (hD2 _ _).2 ⟨hz, rfl⟩
  have tB1 : ∀ a ∈ Ω.obj.V {2}, mB.Maps {1} a a := fun a ha => (hB1 _ _).2 ⟨ha, rfl⟩
  -- faces
  have face0 : ∀ {φ₁ φ₂ : @Quiver.Hom SegalGamma _ (4 : ℕ) (2 : ℕ)}
      (f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂) (x y : Ω.obj.R),
      (Ω.obj.alongMap (faceCut 0) f).Maps {1} x y ↔ f.Maps {2} x y := fun f x y => by
    rw [alongMap_maps, sd0]
  have face1 : ∀ {φ₁ φ₂ : @Quiver.Hom SegalGamma _ (4 : ℕ) (2 : ℕ)}
      (f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂) (x y : Ω.obj.R),
      (Ω.obj.alongMap (faceCut 1) f).Maps {1} x y ↔ f.Maps ({1} ∪ {2}) x y := fun f x y => by
    rw [alongMap_maps, sd1]
  have face2 : ∀ {φ₁ φ₂ : @Quiver.Hom SegalGamma _ (4 : ℕ) (2 : ℕ)}
      (f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂) (x y : Ω.obj.R),
      (Ω.obj.alongMap (faceCut 2) f).Maps {1} x y ↔ f.Maps {1} x y := fun f x y => by
    rw [alongMap_maps, sd2]
  have face : ∀ (i : Fin 3) {φ₁ φ₂ : @Quiver.Hom SegalGamma _ (4 : ℕ) (2 : ℕ)}
      (f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂),
      HoArrow.map ((gammaBar (fdTensorFamilyGamma K)).δ i) (fdArrow Ω f) =
        fdArrow Ω (Ω.obj.alongMap (faceCut i) f) :=
    fun i _ _ f => map_fdArrow Ω (SimplexCategory.δ i) f
  have hid : ∀ a b : Fin 5, HoArrow.id (edgeOf (gammaBar (fdTensorFamilyGamma K))
      (isoNervePoint Ω) a b) = fdArrow Ω (𝟙 (Ω.obj.along (edgeCut a b))) := fun a b =>
    (congrArg HoArrow.id (edgeOf_gammaBar_fd Ω a b)).trans (fdArrow_id Ω _)
  refine (unitCounitCell_iff_adjunctionArrows (Y := gammaBar (fdTensorFamilyGamma K))
    (isoNervePoint Ω)).2 ⟨fdArrow Ω mA, fdArrow Ω mB, fdArrow Ω mC, fdArrow Ω mD, fdArrow Ω T,
    fdArrow Ω T', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (fdArrow_src Ω mA).trans (triangleOf_gammaBar_fd Ω 3 3 4).symm
  · exact (fdArrow_tgt Ω mA).trans (triangleOf_gammaBar_fd Ω 1 3 4).symm
  · exact (fdArrow_src Ω mB).trans (triangleOf_gammaBar_fd Ω 1 2 4).symm
  · exact (fdArrow_tgt Ω mB).trans (triangleOf_gammaBar_fd Ω 1 2 2).symm
  · exact (fdArrow_src Ω mC).trans (triangleOf_gammaBar_fd Ω 0 1 1).symm
  · exact (fdArrow_tgt Ω mC).trans (triangleOf_gammaBar_fd Ω 0 1 3).symm
  · exact (fdArrow_src Ω mD).trans (triangleOf_gammaBar_fd Ω 0 2 3).symm
  · exact (fdArrow_tgt Ω mD).trans (triangleOf_gammaBar_fd Ω 2 2 3).symm
  · exact (fdArrow_src Ω T).trans (triangleOf_gammaBar_fd Ω 0 1 2).symm
  · exact (fdArrow_tgt Ω T).trans (triangleOf_gammaBar_fd Ω 2 3 4).symm
  · refine (isComposite_fdArrow_id_of_maps Ω rfl rfl rfl (Fin.forall_fin_two.2
      ⟨fun x y z hxy hyz => ?_, fun x y z hxy hyz => ?_⟩)).of_eq rfl rfl
      ((congrArg HoArrow.id (fdArrow_src Ω T)).trans (fdArrow_id Ω _))
    · obtain ⟨hx, rfl⟩ := (hT1 x y).1 hxy
      obtain ⟨hy, rfl⟩ := (hT'1 _ z).1 hyz
      exact (congrArg Subtype.val (τ₁.symm_apply_apply ⟨x, hx⟩)).symm
    · obtain ⟨hx, rfl⟩ := (hT2 x y).1 hxy
      obtain ⟨hy, rfl⟩ := (hT'2 _ z).1 hyz
      exact (congrArg Subtype.val (τ₂.symm_apply_apply ⟨x, hx⟩)).symm
  · refine (isComposite_fdArrow_id_of_maps Ω rfl rfl rfl (Fin.forall_fin_two.2
      ⟨fun x y z hxy hyz => ?_, fun x y z hxy hyz => ?_⟩)).of_eq rfl rfl
      ((congrArg HoArrow.id (fdArrow_tgt Ω T)).trans (fdArrow_id Ω _))
    · obtain ⟨hx, rfl⟩ := (hT'1 x y).1 hxy
      obtain ⟨hy, rfl⟩ := (hT1 _ z).1 hyz
      exact (congrArg Subtype.val (τ₁.apply_symm_apply ⟨x, hx⟩)).symm
    · obtain ⟨hx, rfl⟩ := (hT'2 x y).1 hxy
      obtain ⟨hy, rfl⟩ := (hT2 _ z).1 hyz
      exact (congrArg Subtype.val (τ₂.apply_symm_apply ⟨x, hx⟩)).symm
  · exact (face 0 mA).trans ((fdArrow_eq_id_of_maps Ω (segalGamma_hom_ext (by decide))
      (segalGamma_hom_ext (by decide)) (Fin.forall_fin_one.2 fun x y hxy =>
        ((hA2 x y).1 ((face0 mA x y).1 hxy)).2)).trans (hid 3 4).symm)
  · exact (face 2 mB).trans ((fdArrow_eq_id_of_maps Ω (segalGamma_hom_ext (by decide))
      (segalGamma_hom_ext (by decide)) (Fin.forall_fin_one.2 fun x y hxy =>
        ((hB1 x y).1 ((face2 mB x y).1 hxy)).2)).trans (hid 1 2).symm)
  · exact (face 2 mC).trans ((fdArrow_eq_id_of_maps Ω (segalGamma_hom_ext (by decide))
      (segalGamma_hom_ext (by decide)) (Fin.forall_fin_one.2 fun x y hxy =>
        ((hC1 x y).1 ((face2 mC x y).1 hxy)).2)).trans (hid 0 1).symm)
  · exact (face 0 mD).trans ((fdArrow_eq_id_of_maps Ω (segalGamma_hom_ext (by decide))
      (segalGamma_hom_ext (by decide)) (Fin.forall_fin_one.2 fun x y hxy =>
        ((hD2 x y).1 ((face0 mD x y).1 hxy)).2)).trans (hid 2 3).symm)
  · have hunit : ∀ x y : Ω.obj.R, T'.Maps ∅ x y → x ∈ Ω.obj.V ∅ ∧ x = y := by
      intro x y h
      have hx : x ∈ Ω.obj.V ∅ := h.mem_left
      refine ⟨hx, ?_⟩
      rw [Ω.obj.V_empty] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hx
      have h1 : T'.Maps ∅ (c • (1 : Ω.obj.R)) (c • (1 : Ω.obj.R)) := T'.maps_one.smul c
      rw [← Algebra.algebraMap_eq_smul_one] at h1
      exact h.unique h1 |>.symm
    have s0 : (fun j => (cutHom (SimplexCategory.σ (0 : Fin 1))).hom.toFun
        ((cutHom (SimplexCategory.δ (1 : Fin 2))).hom.toFun ((faceCut 0).hom.toFun j))) ⁻¹' {1} =
        (∅ : Set (Fin 3)) := preimage_eq_of_forall _ (by decide)
    have h1 : HoArrow.map ((gammaBar (fdTensorFamilyGamma K)).σ 0)
        (HoArrow.map ((gammaBar (fdTensorFamilyGamma K)).δ 1)
          (HoArrow.map ((gammaBar (fdTensorFamilyGamma K)).δ 0) (fdArrow Ω T'))) =
        fdArrow Ω (Ω.obj.alongMap (cutHom (SimplexCategory.σ (0 : Fin 1)))
          (Ω.obj.alongMap (cutHom (SimplexCategory.δ (1 : Fin 2)))
            (Ω.obj.alongMap (faceCut 0) T'))) :=
      (congrArg (fun u => HoArrow.map ((gammaBar (fdTensorFamilyGamma K)).σ 0)
        (HoArrow.map ((gammaBar (fdTensorFamilyGamma K)).δ 1) u)) (face 0 T')).trans
        ((congrArg (HoArrow.map ((gammaBar (fdTensorFamilyGamma K)).σ 0))
          (map_fdArrow Ω (SimplexCategory.δ (1 : Fin 2)) _)).trans
          (map_fdArrow Ω (SimplexCategory.σ (0 : Fin 1)) _))
    refine (isComposite_fdArrow_of_maps Ω (segalGamma_hom_ext (by decide))
      (segalGamma_hom_ext (by decide)) (segalGamma_hom_ext (by decide))
      (Fin.forall_fin_one.2 fun x y z hxy hyz => ?_)).of_eq h1 (face 0 mC) (face 2 mA)
    have hxy' : T'.Maps ((fun j => (cutHom (SimplexCategory.σ (0 : Fin 1))).hom.toFun
        ((cutHom (SimplexCategory.δ (1 : Fin 2))).hom.toFun ((faceCut 0).hom.toFun j))) ⁻¹' {1})
        x y := hxy
    rw [s0] at hxy'
    obtain ⟨hx, rfl⟩ := hunit x y hxy'
    obtain ⟨-, rfl⟩ := (hC2 x z).1 ((face0 mC x z).1 hyz)
    exact (face2 mA x _).2 ((hA1 x _).2 ⟨hx, rfl⟩)
  · exact (isComposite_fdArrow_of_maps Ω (segalGamma_hom_ext (by decide))
      (segalGamma_hom_ext (by decide)) (segalGamma_hom_ext (by decide))
      (Fin.forall_fin_one.2 fun x y z hxy hyz => (face0 mB x z).2 ((hB2 x z).2
        ⟨y, (face1 T' x y).1 hxy, (face2 mD y z).1 hyz⟩))).of_eq (face 1 T') (face 2 mD)
      (face 0 mB)
  · obtain ⟨w, hw, hwm⟩ := exists_isComposite_fdArrow Ω
      (segalGamma_hom_ext (by decide) : triCut (n := 4) 1 3 4 ≫ faceCut 1 =
        triCut (n := 4) 1 2 4 ≫ faceCut 1)
      (Ω.obj.alongMap (faceCut 1) mA) (Ω.obj.alongMap (faceCut 1) mB)
    refine ⟨fdArrow Ω w, hw.of_eq (face 1 mA) (face 1 mB) rfl, ?_⟩
    refine (isComposite_fdArrow_id_of_maps Ω (segalGamma_hom_ext (by decide))
      (segalGamma_hom_ext (by decide)) (segalGamma_hom_ext (by decide))
      (Fin.forall_fin_one.2 fun x y z hxy hyz => ?_)).of_eq (face 0 T) rfl (hid 1 2)
    obtain ⟨hx, rfl⟩ := (hT2 x y).1 ((face0 T x y).1 hxy)
    obtain ⟨y', hy1, hy2⟩ := (hwm {1} _ z).1 hyz
    have hy1' := (face1 mA _ y').1 hy1
    have hy2' := (face1 mB y' z).1 hy2
    have hA : mA.Maps ({1} ∪ {2}) ((1 : Ω.obj.R) * (τ₂ ⟨x, hx⟩ : Ω.obj.R))
        (θ * (τ₂ ⟨x, hx⟩ : Ω.obj.R)) := tA1.mul z1 z2 e12 (tA2 _ (τ₂ ⟨x, hx⟩).2)
    rw [one_mul] at hA
    have hsum : θ * (τ₂ ⟨x, hx⟩ : Ω.obj.R) = ∑ i, (p i : Ω.obj.R) *
        ((τ₁ (q i) : Ω.obj.R) * (τ₂ ⟨x, hx⟩ : Ω.obj.R)) := by
      rw [hθdef, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    have hB : mB.Maps ({1} ∪ {2}) (∑ i, (p i : Ω.obj.R) *
        ((τ₁ (q i) : Ω.obj.R) * (τ₂ ⟨x, hx⟩ : Ω.obj.R)) : Ω.obj.R)
        (∑ i, (p i : Ω.obj.R) * (B (q i) ⟨x, hx⟩ • (1 : Ω.obj.R)) : Ω.obj.R) :=
      mB.maps_sum _ _ _ _ fun i _ => (tB1 _ (p i).2).mul z1 z2 e12 ((hB2 _ _).2
        ⟨(q i : Ω.obj.R) * x, (tT'1 (q i)).mul z1 z2 e12 (tT'2 ⟨x, hx⟩), tD1 (q i) ⟨x, hx⟩⟩)
    rw [hy1'.unique hA, hsum] at hy2'
    rw [hy2'.unique hB]
    exact (Z1 ⟨x, hx⟩).symm.trans (Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm, mul_one])
  · obtain ⟨w, hw, hwm⟩ := exists_isComposite_fdArrow Ω
      (segalGamma_hom_ext (by decide) : triCut (n := 4) 0 1 3 ≫ faceCut 1 =
        triCut (n := 4) 0 2 3 ≫ faceCut 1)
      (Ω.obj.alongMap (faceCut 1) mC) (Ω.obj.alongMap (faceCut 1) mD)
    refine ⟨fdArrow Ω w, hw.of_eq (face 1 mC) (face 1 mD) rfl, ?_⟩
    refine (isComposite_fdArrow_id_of_maps Ω (segalGamma_hom_ext (by decide))
      (segalGamma_hom_ext (by decide)) (segalGamma_hom_ext (by decide))
      (Fin.forall_fin_one.2 fun x y z hxy hyz => ?_)).of_eq rfl (face 2 T') (hid 0 1)
    obtain ⟨y', hy1, hy2⟩ := (hwm {1} x y).1 hxy
    have hy1' := (face1 mC x y').1 hy1
    have hy2' := (face1 mD y' y).1 hy2
    have hyz' := (face2 T' y z).1 hyz
    have hx : x ∈ Ω.obj.V {1} := by
      have h := hy1'.mem_left
      have s : (triCut (n := 4) 0 1 1).hom.toFun ⁻¹' ({1} ∪ {2}) = ({1} : Set (Fin 5)) :=
        preimage_eq_of_forall _ (by decide)
      rwa [V_along, s] at h
    have hC : mC.Maps ({1} ∪ {2}) (x * (1 : Ω.obj.R)) (x * θ) :=
      (tC1 x hx).mul z1 z2 e12 tC2
    rw [mul_one] at hC
    have hsum : x * θ = ∑ i, (x * (p i : Ω.obj.R)) * (τ₁ (q i) : Ω.obj.R) := by
      rw [hθdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    have hD : mD.Maps ({1} ∪ {2})
        (∑ i, (x * (p i : Ω.obj.R)) * (τ₁ (q i) : Ω.obj.R) : Ω.obj.R)
        (∑ i, (B ⟨x, hx⟩ (p i) • (1 : Ω.obj.R)) * (τ₁ (q i) : Ω.obj.R) : Ω.obj.R) :=
      mD.maps_sum _ _ _ _ fun i _ => (tD1 ⟨x, hx⟩ (p i)).mul z1 z2 e12 (tD2 _ (τ₁ (q i)).2)
    have e : (∑ i, (B ⟨x, hx⟩ (p i) • (1 : Ω.obj.R)) * (τ₁ (q i) : Ω.obj.R) : Ω.obj.R) =
        ∑ i, B ⟨x, hx⟩ (p i) • (τ₁ (q i) : Ω.obj.R) :=
      Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, one_mul]
    have hT' : T'.Maps {1} (∑ i, B ⟨x, hx⟩ (p i) • (τ₁ (q i) : Ω.obj.R) : Ω.obj.R)
        (∑ i, B ⟨x, hx⟩ (p i) • (q i : Ω.obj.R) : Ω.obj.R) :=
      T'.maps_sum {1} Finset.univ (fun i => B ⟨x, hx⟩ (p i) • (τ₁ (q i) : Ω.obj.R))
        (fun i => B ⟨x, hx⟩ (p i) • (q i : Ω.obj.R)) fun i _ => (tT'1 (q i)).smul _
    rw [hy1'.unique hC, hsum] at hy2'
    rw [hy2'.unique hD, e] at hyz'
    rw [hyz'.unique hT']
    exact (Z2 ⟨x, hx⟩).symm

end Cell

end TensorFamily

end HigherCat
