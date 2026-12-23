import Canon.Bridge.Proofs.ShadowStateSum.Value.RowForm
import Canon.Bridge.Proofs.ShadowStateSum.Value.RowRegion
import Canon.Bridge.Proofs.ShadowStateSum.Value.Surgery

/-!
# The invariant read from the row of a triangulated shadow

When the smoothed boundary is pictured in the row of a triangulated shadow, with framings that add
up with the half turns of the crossings to the gleams, its invariant is the Gauss sum to the
signature of the manifold times a power of `D` times the weighted sum of the row, as soon as the
signature is that of the gleams on the weights of the regions with flux zero.

## Main definitions

* `Canon.ShadowRow.IsPicturedIn`: the manifold has pictures in the blocks of row data.

## Main results

* `Canon.ShadowRow.isInvariant_rowData`: the invariant.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Topology Geometry Geometry.SimplicialComplex
  Canon.GluingSpines
open scoped Manifold ContDiff

namespace Canon.ShadowRow

open SlicedTangle StateSum Link CraneYetter
open ChainMail (closeRow)

/-- An oriented manifold is pictured in row data, its labels turned by `turn`: a space
homeomorphic to it preserving orientation has pictures in the used parts of the blocks, one of
them preserving orientation at a point inside. -/
def IsPicturedIn {ν σ τ : Type} [Fintype ν] [DecidableEq ν] (R : RowData ν σ τ) (turn : τ → ℝ → ℝ)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) : Prop :=
  ∃ (Y : ClosedOrientedManifold 3) (reg : ν → Set Y.carrier) (face : σ → Set Y.carrier)
    (H : σ → Y.carrier → ℂ × ℝ) (rim : ν → Fin 10 → Set Y.carrier)
    (angle : ν → Fin 10 → Y.carrier → Circle) (torus : τ → Circle × ℂ → Y.carrier)
    (P : ∀ ξ, UsedPicture (R.pattern ξ).arcs (R.fingers ξ) (R.usedArcs ξ) (reg ξ)
      (fun l => face (R.side ξ l).1) (fun l => faceChart H (R.side ξ l)) (rim ξ) (angle ξ)),
    ConnectedSpace Y.carrier ∧
      IsUsedSpace (fun ξ => (R.pattern ξ).arcs) (fun ξ => R.fingers ξ) (fun ξ => R.usedArcs ξ)
        R.side (fun ξ => (P ξ).picture) (R.turnAlong turn) reg face rim angle torus R.arcLabel ∧
      (∃ ξ₀ y₀ z₀, reg ξ₀ ∈ 𝓝 y₀ ∧ (P ξ₀).picture y₀ = toSphereThree z₀ ∧ z₀ ∉ starOuter ∧
        IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
          (P ξ₀).picture y₀) ∧
      AreOrientedHomeomorphic o.toOther Y.orientation

attribute [local instance high] instBEqOfDecidableEq

universe w v u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {W T : SimplicialComplex ℝ E} (oW : W.Orientation 4) {X : Set E}
  (hT : T.faces.Finite) (hTX : T.space = X) (hX : IsClosedPLSimplePolyhedron X)
  (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)] (hK : IsSpineComplex T)
  {region : Finset E → Regions X}
  (hreg : ∀ t ∈ T.faces, t.card = 3 → (region t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))
  [Fintype (RowBlock ε F)] [Fintype (ThreeJoint ε F)] [Fintype (TwoJoint ε F)]
  [Fintype (Triangle T)] [Fintype (Regions X)]
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ a : SimpleClass C, HasScalarEnd_o k a.rep] [Fintype (SimpleClass C)]

include hT hTX hX hreg in
omit [Fintype (ThreeJoint ε F)] [Fintype (TwoJoint ε F)] [Fintype (RowBlock ε F)]
  [Fintype (Triangle T)] [Fintype (Regions X)] in
/-- Classes of the region map: the pairs of two strands join exactly the triangles of one
region. -/
theorem region_classes (n : Triangle T → ℤ) :
    (∀ c, region ((rowData ε F hK n).doublePair c).1.1 =
        region ((rowData ε F hK n).doublePair c).2.1) ∧
      ∀ Δ Δ' : Triangle T, region Δ.1 = region Δ'.1 →
        Relation.EqvGen (fun a a' => ∃ c, (rowData ε F hK n).doublePair c = (a, a')) Δ Δ' := by
  subst hTX
  exact ⟨region_doublePair ε F hK n fun _ _ _ _ => region_eq_of_regularEdge hT hX hreg,
    fun Δ Δ' h => eqvGen_doublePair ε F hK n
      (linked_of_region_eq hT hX hreg Δ.2.1 Δ.2.2 Δ'.2.1 Δ'.2.2 h)⟩

open Classical in
/-- **The invariant read from the row**, for framings that add up to the gleams and the signature
of the gleams. -/
theorem isInvariant_rowData {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.otherTwist C = θ)
    (hsimple : ∀ X : C, Simple X → IsSimpleObject k X) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (n : Triangle T → ℤ)
    (L : ∀ Y : Regions X, RegionLineField oW X Y.1) {g : Regions X → ℤ}
    (hg : ∀ Y, IsHalfTurnCount (L Y).gleam (g Y))
    (hgleam : ∀ Y, g Y = ∑ Δ with region Δ.1 = Y, (2 * n Δ + rowHalves ε F Δ))
    (hsign : ∀ q : QuadraticForm ℝ (ShadowSignature.fluxFree hT ε region),
      (∀ z, q z = ∑ Y, (L Y).gleam * z.1 Y ^ 2) → oW.signature = (sigPos q : ℤ) - sigNeg q)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    (hpic : ∀ turn : Triangle T → ℝ → ℝ,
      (∀ Δ, Continuous (turn Δ) ∧ (∀ x ≤ 1 / 4, turn Δ x = 0) ∧ ∀ x, 3 / 4 ≤ x → turn Δ x = n Δ) →
        IsPicturedIn (rowData ε F hK n) turn o)
    {ι : (Regions X → SimpleClass C) → ThreeJoint ε F → Type*} [∀ φ c, Fintype (ι φ c)]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      ∀ φ c, Module.Basis (ι φ c) k (𝟙_ C ⟶ endsObject (fun Z : C => Z)
        (regionEnds (rowData ε F hK n).threeEnds (rowData ε F hK n).doublePair
          (fun c => (rowData ε F hK n).dir (.inr c) 1) (fun Δ : Triangle T => region Δ.1) φ
          (.inl c)))) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ReshetikhinTuraev.IsInvariant k θ D M o
      (TensorCat.gaussSum k θ (-1) ^ oW.signature *
        D ^ (-oW.signature + Fintype.card (RowJoint ε F) - Fintype.card (Triangle T) -
          Fintype.card (RowBlock ε F) : ℤ) *
        ∑ φ : Regions X → SimpleClass C,
          (∏ q, qdim k (φ q).rep ^
            (((Finset.univ.filter fun e : Triangle T => region e.1 = q).card : ℤ) -
              (Finset.univ.filter fun c =>
                region ((rowData ε F hK n).doublePair c).1.1 = q).card)) *
            (∏ e : Triangle T, twistScalar k (φ (region e.1)).rep ^ n e) *
            ∑ p : ∀ c, ι φ c, ∏ ξ, endScalar k (X := 𝟙_ C)
              (((rowData ε F hK n).regionBlock (slots_rowData_inr ε F hK n)
                  (dir_rowData_inr ε F hK n) (fun Δ : Triangle T => region Δ.1)
                  (fun q => (φ q).rep) ξ).eval (fun Z => Z) (noCouponMap fun Z : C => Z) ≫
                closeRow (fun Z => Z)
                  (sideEnds (regionEnds (rowData ε F hK n).threeEnds (rowData ε F hK n).doublePair
                    (fun c => (rowData ε F hK n).dir (.inr c) 1)
                    (fun Δ : Triangle T => region Δ.1) φ))
                  (regionFunctional (rowData ε F hK n).threeEnds (rowData ε F hK n).doublePair
                    (fun c => (rowData ε F hK n).dir (.inr c) 1) (fun Δ : Triangle T => region Δ.1)
                    (region_classes hT hTX hX ε F hK hreg n).1 φ
                    (fun c => traceDual (b φ c) (p c)) (fun c => b φ c (p c)))
                  ((rowData ε F hK n).blockSides ξ))) := by
  obtain ⟨hpair, hregion⟩ := region_classes hT hTX hX ε F hK hreg n
  have hbeside : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
      T.IsOrderedFace ![v, y, b] → region {v, y, a} = region {v, y, b} := by
    subst hTX
    exact fun _ _ _ _ => region_eq_of_regularEdge hT hX hreg
  have hsurj : Function.Surjective fun Δ : Triangle T => region Δ.1 := by
    subst hTX
    exact exists_triangle_of_region hT hX hreg
  let P : (ShadowSignature.fluxFree hT ε region) → Regions X → ℝ := fun z => z.1
  let q : QuadraticForm ℝ (ShadowSignature.fluxFree hT ε region) :=
    ∑ Y, (L Y).gleam • QuadraticMap.linMulLin
      ((LinearMap.proj Y).comp (ShadowSignature.fluxFree hT ε region).subtype)
      ((LinearMap.proj Y).comp (ShadowSignature.fluxFree hT ε region).subtype)
  have hq : ∀ z, q z = ∑ Y, (L Y).gleam * z.1 Y ^ 2 := fun z => by
    simp [q, sq]
  have hq' : ∀ z, q z = ∑ Δ, ((n Δ : ℝ) + (rowHalves ε F Δ : ℝ) / 2) *
      regionWeight region z.1 Δ ^ 2 := fun z => by
    rw [hq, ← Finset.sum_fiberwise Finset.univ (fun Δ : Triangle T => region Δ.1)]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hY : (L Y).gleam = (g Y : ℝ) / 2 := by
      have := hg Y
      rw [IsHalfTurnCount] at this
      linarith
    rw [hY, hgleam Y, Int.cast_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Δ hΔ => ?_
    rw [regionWeight, (Finset.mem_filter.1 hΔ).2]
    push_cast
    ring
  have hs := hsign q hq
  obtain ⟨turn, hturn, hmain⟩ := (rowData ε F hK n).exists_turn_isInvariant
    (slots_rowData_inr ε F hK n) (dir_rowData_inr ε F hK n)
    (fun Δ : Triangle T => region Δ.1) hpair hθ hsimple hD (slots_rowData_nonempty ε F hK n)
    (hasOneMovingEnd_rowData ε F hK n) hsurj hregion (s := oW.signature)
    (fun M ec dc hb φ₀ φ₁ h₀ h₁ hword hfr hmer => by
      rw [hs]
      exact sigmaPos_sub_sigmaNeg_rowData hK n hbeside hpair hregion hb hword hfr hmer q hq') b
  obtain ⟨Y, reg, face, H, rim, angle, torus, pic, hconn, hused, ⟨ξ₀, y₀, z₀, hy, hz, hz', hor⟩,
    hom⟩ := hpic turn hturn
  have : ConnectedSpace M := by
    obtain ⟨e, -⟩ := hom
    exact e.symm.surjective.connectedSpace e.symm.continuous
  exact hmain Y pic hused hy hz hz' hor hom

end Canon.ShadowRow

end
