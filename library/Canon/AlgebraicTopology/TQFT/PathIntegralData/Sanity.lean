import Canon.AlgebraicTopology.TQFT.PathIntegralData
import Canon.QT.Bordism.Combinatorial
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis

open CategoryTheory MonoidalCategory

noncomputable section

universe v u₁ v₁

namespace PathIntegralData

variable {K : Type v} [Field K] {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]

/-- Degenerate case (`Y(∅) = k`): the state space of the empty object is one-dimensional.
Catalogue: qt-def-path-integral-data-y-candidate-tqft-data. -/
theorem finrank_space_tensorUnit (Y : PathIntegralData K B) :
    Module.finrank K (Y.space (𝟙_ B)) = 1 := by
  rw [Y.unitIso.toLinearEquiv.finrank_eq]
  exact Module.finrank_self K

/-- Characterisation (gluing isomorphisms): dimensions of state spaces multiply under disjoint
union, `dim Y(E ⊔ F) = dim Y(E) · dim Y(F)`.
Catalogue: qt-def-path-integral-data-y-candidate-tqft-data. -/
theorem finrank_space_tensorObj (Y : PathIntegralData K B) (E F : B) :
    Module.finrank K (Y.space (E ⊗ F)) =
      Module.finrank K (Y.space E) * Module.finrank K (Y.space F) := by
  rw [(Y.tensorIso E F).toLinearEquiv.finrank_eq]
  exact Module.finrank_tensorProduct

end PathIntegralData

namespace PathIntegralDataSanity

open PathIntegralData

/-- Line data on any monoidal category `B`: `Y(E) = K` for every object `E`, `Y(∅) = K` by the
identity, every state `K → K` the identity and the gluing isomorphism `K ≅ K ⊗ K` the inverse left
unitor. -/
def lineData (K : Type v) [Field K] (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B] :
    PathIntegralData K B where
  space _ := 𝟙_ (ModuleCat.{v} K)
  unitIso := Iso.refl _
  state _ := 𝟙 _
  tensorIso _ _ := (λ_ (𝟙_ (ModuleCat.{v} K))).symm

/-- Degenerate inhabitant on Kock's skeleton of `2Cob`: the line data over `ℚ`. -/
def lineDataTwoCob : PathIntegralData ℚ Bordism.Combinatorial.TwoCobSkel :=
  lineData ℚ Bordism.Combinatorial.TwoCobSkel

/-- Degenerate inhabitant on signed points with matchings: the line data over `ℚ`. -/
def lineDataPoints : PathIntegralData ℚ Bordism.Combinatorial.OrientedPoints :=
  lineData ℚ Bordism.Combinatorial.OrientedPoints

/-- The line data are degenerate: the circle of Kock's skeleton gets a one-dimensional space. -/
theorem finrank_lineDataTwoCob_circle :
    Module.finrank ℚ (lineDataTwoCob.space (⟨1⟩ : Bordism.Combinatorial.TwoCobSkel)) = 1 :=
  Module.finrank_self ℚ

/-- The state of the closed circle under the line data on signed points is the identity of the
line: the data do not see the circle (degenerate). -/
theorem lineDataPoints_state_circle :
    lineDataPoints.state Bordism.Combinatorial.OrientedPoints.circle = 𝟙 _ :=
  rfl

section TwoDim

open Bordism.Combinatorial TensorProduct

/-- The colourings of a set of points `X` by two colours. -/
abbrev Colouring (X : Type) : Type := X → Bool

/-- The rational functions on the colourings of a set of points `X`: a space with one basis vector
for each colouring, of dimension `2 ^ |X|`; a model of `(ℚ²)^{⊗ X}`. -/
abbrev ColourSpace (X : Type) : Type := Colouring X → ℚ

/-- The gluing isomorphism `ColourSpace (α ⊔ β) ≅ ColourSpace α ⊗ ColourSpace β`: a colouring of a
disjoint union is a pair of colourings, and a function `w` goes to the sum of
`w (x ⊔ y) • δ_x ⊗ δ_y` over all pairs `(x, y)`. -/
def colourTensorEquiv (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    ColourSpace (α ⊕ β) ≃ₗ[ℚ] ColourSpace α ⊗[ℚ] ColourSpace β :=
  (LinearEquiv.funCongrLeft ℚ ℚ (Equiv.sumArrowEquivProdArrow α β Bool).symm) ≪≫ₗ
    ((Pi.basisFun ℚ (Colouring α)).tensorProduct (Pi.basisFun ℚ (Colouring β))).equivFun.symm

/-- The vector of a bordism `f : ∅ → E` (arcs and `f.circles` circles): its value is
`2 ^ f.circles` at the colourings that are constant along every arc of `f` (an arc runs from a
tail, a minus point of `E`, to a head, a plus point of `E`), and `0` at the other colourings. -/
def arcVector {E : OrientedPoints} (f : OneCob.Hom OrientedPoints.unitPts E) :
    ColourSpace E.Pt :=
  fun c => if ∀ t : OrientedPoints.Tail OrientedPoints.unitPts E,
      Sum.elim (fun e : Empty => e.elim) c (OrientedPoints.tailPt t) =
        Sum.elim (fun e : Empty => e.elim) c (OrientedPoints.headPt (f.arc t))
    then 2 ^ f.circles else 0

/-- Path integral data on signed points over `ℚ` with a plane at the point: the data of the
source's 1-dimensional theory for `V = ℚ²` (Carqueville–Runkel, §3.1, p. 19, quoted above).
`Y(E)` is the space of functions on the two-colourings of the points of `E`; `Y(∅) ≅ ℚ` is the
evaluation at the one colouring of no points; the state of a bordism `f : ∅ → E` sends `1` to
`arcVector f`; `Y(E ⊔ F) ≅ Y(E) ⊗ Y(F)` is `colourTensorEquiv`.

Shown below, of this term of `PathIntegralData`: both points get a plane
(`finrank_twoDimData_plusPt`, `finrank_twoDimData_minusPt`); the state of the circle is the number
`2` (`twoDimData_state_circle`); the state of the interval `∅ → •₊ ⊔ •₋` is a nondegenerate
copairing (`twoDimData_interval_nondegenerate`).

NOT shown. `PathIntegralData` has four data fields and no law, so being a term of it says nothing
about compatibility: nothing here ties the states to the composition of bordisms (Lemma 2.4 (ii)
b), cutting), the states of disjoint unions are not tested (Lemma 2.4 (ii) c)), the coherence of
the gluing isomorphisms is not tested (Lemma 2.4 (ii) d)), and it is not shown that these data
extend to a symmetric monoidal functor (Lemma 2.4 (i)). -/
def twoDimData : PathIntegralData ℚ OrientedPoints where
  space E := ModuleCat.of ℚ (ColourSpace E.Pt)
  unitIso := (LinearEquiv.funUnique (Colouring Empty) ℚ ℚ).toModuleIso
  state {E} f := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (ColourSpace E.Pt) (arcVector f))
  tensorIso E F := (colourTensorEquiv E.Pt F.Pt).toModuleIso

/-- The state of `f` under `twoDimData` sends `1` to the vector of `f`. -/
theorem twoDimData_state_apply_one {E : OrientedPoints} (f : 𝟙_ OrientedPoints ⟶ E) :
    (twoDimData.state f).hom (1 : ℚ) = arcVector f :=
  one_smul ℚ (arcVector f)

/-- The functions on the two colourings of one point form a plane. -/
theorem finrank_colourSpace_fin_one : Module.finrank ℚ (ColourSpace (Fin 1)) = 2 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    pow_one]

/-- Not the line data: the positively oriented point gets a plane, `dim Y(•₊) = 2`. -/
theorem finrank_twoDimData_plusPt :
    Module.finrank ℚ (twoDimData.space OrientedPoints.plusPt) = 2 :=
  finrank_colourSpace_fin_one

/-- The negatively oriented point gets a plane, `dim Y(•₋) = 2`. -/
theorem finrank_twoDimData_minusPt :
    Module.finrank ℚ (twoDimData.space OrientedPoints.minusPt) = 2 :=
  finrank_colourSpace_fin_one

/-- The composite `η ≫ β ≫ ε` has exactly one closed component. Composition in
`OrientedPoints` is computable and the sets of points involved are finite, so this is checked by
evaluating both sides. -/
theorem circles_circle : OneCob.Hom.circles OrientedPoints.circle = 1 := by decide

/-- A bordism `∅ → ∅` has no arc, so the vector of the circle is `2 ^ 1 = 2`. -/
theorem arcVector_circle (c : Colouring Empty) : arcVector OrientedPoints.circle c = 2 := by
  unfold arcVector
  rw [if_pos, circles_circle, pow_one]
  rintro (⟨x, _⟩ | ⟨x, _⟩) <;> exact x.elim

/-- The circle is the number `2`: the state of `circle : ∅ → ∅`, read through `Y(∅) ≅ ℚ`, is
multiplication by `2 = dim ℚ²`.
See more: Carqueville–Runkel, Corollary 2.8, p. 14, applied with `E` the point. -/
theorem twoDimData_state_circle :
    twoDimData.state OrientedPoints.circle ≫ twoDimData.unitIso.hom =
      (2 : ℚ) • 𝟙 (𝟙_ (ModuleCat ℚ)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  show twoDimData.unitIso.hom.hom ((twoDimData.state OrientedPoints.circle).hom (1 : ℚ)) =
    (2 : ℚ) • (1 : ℚ)
  rw [twoDimData_state_apply_one]
  show arcVector OrientedPoints.circle default = (2 : ℚ) • (1 : ℚ)
  rw [arcVector_circle, smul_eq_mul, mul_one]

/-- Contracting the second factor of the image of `w` under the gluing isomorphism with a
functional `φ`: the coordinate at `x` is the sum of `w (x ⊔ y) * φ δ_y` over `y`. -/
theorem rid_lTensor_colourTensorEquiv (α β : Type) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (w : ColourSpace (α ⊕ β)) (φ : Module.Dual ℚ (ColourSpace β))
    (x : Colouring α) :
    TensorProduct.rid ℚ (ColourSpace α)
        (LinearMap.lTensor (ColourSpace α) φ (colourTensorEquiv α β w)) x =
      ∑ y : Colouring β, w (Sum.elim x y) * φ (Pi.single y 1) := by
  unfold colourTensorEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
    Module.Basis.equivFun_symm_apply, LinearMap.funLeft_apply, Module.Basis.tensorProduct_apply',
    Pi.basisFun_apply, Fintype.sum_prod_type, map_sum, map_smul, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rfl

/-- The two points `•₊ ⊔ •₋` as the object `plusPt ⊗ plusPt.dual`: the plus point on the left,
the minus point on the right. -/
abbrev plusDualPts : OrientedPoints := OrientedPoints.plusPt.disjUnion OrientedPoints.plusPt.dual

/-- A bordism `∅ → •₊ ⊔ •₋` has exactly one arc, from the minus point to the plus point, so its
vector is supported on the colourings with the same colour at the two points. -/
theorem arcVector_plusDualPts (f : OneCob.Hom OrientedPoints.unitPts plusDualPts)
    (c : Colouring (Fin 1 ⊕ Fin 1)) :
    arcVector f c = if c (Sum.inr 0) = c (Sum.inl 0) then 2 ^ f.circles else 0 := by
  unfold arcVector
  have key : (∀ t : OrientedPoints.unitPts.Tail plusDualPts,
      Sum.elim (fun e : Empty => e.elim) c (OrientedPoints.tailPt t) =
        Sum.elim (fun e : Empty => e.elim) c (OrientedPoints.headPt (f.arc t))) ↔
      c (Sum.inr 0) = c (Sum.inl 0) := by
    constructor
    · intro h
      have h0 := h (Sum.inr ⟨Sum.inr (0 : Fin 1), rfl⟩)
      rcases hk : f.arc (Sum.inr ⟨Sum.inr (0 : Fin 1), rfl⟩) with ⟨e, _⟩ | ⟨(i | i), hi⟩
      · exact e.elim
      · rw [hk] at h0
        have hi0 : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst hi0
        exact h0
      · exact Bool.noConfusion hi
    · intro h t
      rcases t with ⟨e, _⟩ | ⟨(i | i), hi⟩
      · exact e.elim
      · exact Bool.noConfusion hi
      · have hi0 : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst hi0
        rcases hk : f.arc (Sum.inr ⟨Sum.inr (0 : Fin 1), hi⟩) with ⟨e, _⟩ | ⟨(j | j), hj⟩
        · exact e.elim
        · have hj0 : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          subst hj0
          exact h
        · exact Bool.noConfusion hj
  exact if_congr key rfl rfl

/-- For a vector `w` with the value `a` at the colourings with the same colour at the two points
and `0` at the other colourings, the contraction of the image of `w` with a functional `φ` has the
coordinates `a * φ δ_x`. -/
theorem rid_lTensor_colourTensorEquiv_diagonal (a : ℚ) (w : ColourSpace (Fin 1 ⊕ Fin 1))
    (hw : ∀ c, w c = if c (Sum.inr 0) = c (Sum.inl 0) then a else 0)
    (φ : Module.Dual ℚ (ColourSpace (Fin 1))) (x : Colouring (Fin 1)) :
    TensorProduct.rid ℚ (ColourSpace (Fin 1))
        (LinearMap.lTensor (ColourSpace (Fin 1)) φ (colourTensorEquiv (Fin 1) (Fin 1) w)) x =
      a * φ (Pi.single x 1) := by
  rw [rid_lTensor_colourTensorEquiv]
  have hw' : ∀ y : Colouring (Fin 1), w (Sum.elim x y) = if y = x then a else 0 := by
    intro y
    rw [hw]
    refine if_congr ?_ rfl rfl
    show y 0 = x 0 ↔ y = x
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      exact h
    · intro h
      rw [h]
  simp only [hw']
  rw [Finset.sum_eq_single x]
  · rw [if_pos rfl]
  · intro y _ hy
    rw [if_neg hy, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- A map from the dual of `ι → ℚ` to `ι → ℚ` whose coordinates are a fixed nonzero multiple of
the values of the functional at the standard basis is bijective. -/
theorem bijective_of_apply_single {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℚ) (ha : a ≠ 0)
    (F : Module.Dual ℚ (ι → ℚ) → (ι → ℚ))
    (hF : ∀ φ x, F φ x = a * φ (Pi.single x 1)) : Function.Bijective F := by
  constructor
  ·
    intro φ ψ h
    apply (Pi.basisFun ℚ ι).ext
    intro x
    have h1 := congrFun h x
    rw [hF, hF] at h1
    rw [Pi.basisFun_apply]
    exact mul_left_cancel₀ ha h1
  ·
    intro v
    refine ⟨(Pi.basisFun ℚ ι).constr ℚ (fun x => a⁻¹ * v x), ?_⟩
    funext x
    rw [hF, ← Pi.basisFun_apply, Module.Basis.constr_basis, mul_inv_cancel_left₀ ha]

/-- The interval is a nondegenerate copairing. Let `c ∈ Y(•₊) ⊗ Y(•₋)` be the image of `1` under
the state of the interval `η : ∅ → •₊ ⊔ •₋`, followed by the gluing isomorphism. Then the
contraction `φ ↦ (id ⊗ φ)(c)` is a bijection from the dual of `Y(•₋)` onto `Y(•₊)`.
Here the point `E` of the source is `•₊`.
See more: Carqueville–Runkel, Lemma 2.4 (ii) a), p. 12.
Convention: the source does not define "nondegenerate copairing" at that item. This library
takes it to mean that the contraction is bijective. -/
theorem twoDimData_interval_nondegenerate :
    Function.Bijective
      (fun φ : Module.Dual ℚ (twoDimData.space OrientedPoints.plusPt.dual) =>
        TensorProduct.rid ℚ (twoDimData.space OrientedPoints.plusPt)
          (LinearMap.lTensor (twoDimData.space OrientedPoints.plusPt) φ
            ((twoDimData.state (η_ OrientedPoints.plusPt OrientedPoints.plusPt.dual) ≫
                (twoDimData.tensorIso OrientedPoints.plusPt OrientedPoints.plusPt.dual).hom).hom
              (1 : ℚ)))) := by
  have hc : (twoDimData.state (η_ OrientedPoints.plusPt OrientedPoints.plusPt.dual) ≫
      (twoDimData.tensorIso OrientedPoints.plusPt OrientedPoints.plusPt.dual).hom).hom (1 : ℚ) =
      colourTensorEquiv (Fin 1) (Fin 1)
        (arcVector (E := plusDualPts) (η_ OrientedPoints.plusPt OrientedPoints.plusPt.dual)) := by
    show colourTensorEquiv (Fin 1) (Fin 1)
      ((twoDimData.state (η_ OrientedPoints.plusPt OrientedPoints.plusPt.dual)).hom (1 : ℚ)) = _
    rw [twoDimData_state_apply_one]
  rw [hc]
  exact bijective_of_apply_single (ι := Colouring (Fin 1))
    (2 ^ OneCob.Hom.circles (η_ OrientedPoints.plusPt OrientedPoints.plusPt.dual))
    (pow_ne_zero _ two_ne_zero) _
    (rid_lTensor_colourTensorEquiv_diagonal _
      (arcVector (E := plusDualPts) (η_ OrientedPoints.plusPt OrientedPoints.plusPt.dual))
      (arcVector_plusDualPts _))

end TwoDim

end PathIntegralDataSanity

#print axioms PathIntegralData.finrank_space_tensorUnit
#print axioms PathIntegralData.finrank_space_tensorObj
#print axioms PathIntegralDataSanity.lineDataTwoCob
#print axioms PathIntegralDataSanity.lineDataPoints
#print axioms PathIntegralDataSanity.finrank_lineDataTwoCob_circle
#print axioms PathIntegralDataSanity.lineDataPoints_state_circle
#print axioms PathIntegralDataSanity.colourTensorEquiv
#print axioms PathIntegralDataSanity.arcVector
#print axioms PathIntegralDataSanity.twoDimData
#print axioms PathIntegralDataSanity.twoDimData_state_apply_one
#print axioms PathIntegralDataSanity.finrank_colourSpace_fin_one
#print axioms PathIntegralDataSanity.finrank_twoDimData_plusPt
#print axioms PathIntegralDataSanity.finrank_twoDimData_minusPt
#print axioms PathIntegralDataSanity.circles_circle
#print axioms PathIntegralDataSanity.arcVector_circle
#print axioms PathIntegralDataSanity.twoDimData_state_circle
#print axioms PathIntegralDataSanity.rid_lTensor_colourTensorEquiv
#print axioms PathIntegralDataSanity.arcVector_plusDualPts
#print axioms PathIntegralDataSanity.rid_lTensor_colourTensorEquiv_diagonal
#print axioms PathIntegralDataSanity.bijective_of_apply_single
#print axioms PathIntegralDataSanity.twoDimData_interval_nondegenerate

