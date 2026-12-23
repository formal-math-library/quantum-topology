import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismGeneral.Values.Proofs.Exchange.FibreComplete
import Canon.CobordismGeneral.Values.Proofs.Hom.FibreAdjunctions
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PairAdjoints

/-!
# Adjointability in homotopy fibres, in every universe

In a complete n-fold Segal space with adjoints for `i`-morphisms every `i`-morphism is
adjointable, and adjointability of all morphisms of the source passes to the homotopy fibres of a
map into a space with complete rows. These are the statements of
`CobordismGeneral.Values.isAdjointable_cells` and `CobordismGeneral.Values.isAdjointable_pairFibre`,
which are stated in universe `0`, with the universe left free.

## Main results

* `CobordismLurie.RecursiveAdjoints.isAdjointable_cells`
* `CobordismLurie.RecursiveAdjoints.isAdjointable_pairFibre`
-/

universe u

open CobordismGeneral CobordismGeneral.Values
open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismGeneral.Exchange
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace CobordismLurie.RecursiveAdjoints

/-- With adjoints for `i`-morphisms every `i`-morphism of a complete space is adjointable. -/
theorem isAdjointable_cells {N : ℕ} {X : NUpleSimplicialSpace.{u} N}
    (hX : IsCompleteNFoldSegal X) {i : ℕ} (hiN : i < N)
    (hA : AdmitsAdjoints i X) (f : levelPoint (X.cells i) 1) : IsAdjointable (X.cells i) f := by
  refine ⟨Set.univ, trivial, fun g _ ↦ ?_⟩
  have hc := fun a ↦ DualPart.isCompleteSegalSpace_cells_row hiN (hX.2.2 ⟨i, hiN⟩) a
  have path : ∀ {x : HoArrow ((X.cells i).obj (op (.mk 1)))}, x.IsIso →
      SSet.π₀.mk x.src = SSet.π₀.mk x.tgt := fun hx ↦ π₀_eq_of_isIso_arrow (hc _) _ hx
  obtain ⟨⟨l, ω, hω, -, e, he, hs, ht⟩, ⟨r, ω', hω', ⟨e', he', hs', ht'⟩, -⟩⟩ := hA g
  have h := path he
  have h' := path he'
  rw [hs, ht] at h
  rw [hs', ht'] at h'
  exact ⟨⟨ω', hω', h'.symm, trivial⟩, ω, hω, h.symm, trivial⟩

/-- An adjunction of the homotopy bicategory gives adjunction data on a 4-simplex. -/
theorem exists_isTriangleData_of_adjunction {W : SimplicialObject (SimplicialObject SSet.{u})}
    {S : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}
    {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    ∃ (ω : levelPoint W 4) (α : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
      (β : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) (_ : IsIso α) (_ : IsIso β)
      (η : h.isPinned.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3))
      (ε : h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)),
      h.isPinned.IsTriangleData α β η ε ∧ SSet.π₀.mk (edgeOf W ω 1 2) = SSet.π₀.mk f.edge ∧
        SSet.π₀.mk (edgeOf W ω 2 3) = SSet.π₀.mk g.edge := by
  obtain ⟨ω, h₀, h₁, h₂, h₃⟩ := h.exists_four g.edge f.edge g.edge f.edge
    (g.end_eq.trans f.start_eq.symm) (f.end_eq.trans g.start_eq.symm)
    (g.end_eq.trans f.start_eq.symm)
  obtain ⟨B₀⟩ : Nonempty ((⟨edgeOf W ω 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point g) := HoPoint.nonempty_iso_of_π₀_eq h₀
  obtain ⟨A₁⟩ : Nonempty ((⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point f) := HoPoint.nonempty_iso_of_π₀_eq h₁
  obtain ⟨B₂⟩ : Nonempty ((⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point g) := HoPoint.nonempty_iso_of_π₀_eq h₂
  obtain ⟨A₃⟩ : Nonempty ((⟨edgeOf W ω 3 4⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point f) := HoPoint.nonempty_iso_of_π₀_eq h₃
  exact ⟨ω, _, _, inferInstance, inferInstance, _, _,
    (isTriangleData_on_iff B₀ A₁ B₂ A₃ adj.unit adj.counit).2
      ((triangles_iff adj.unit adj.counit).1 ⟨adj.left_triangle, adj.right_triangle⟩), h₁, h₂⟩

/-- The rows of the pinned space are complete when those of the given space are. -/
theorem isCompleteSegalSpace_pinned_row {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (hc : ∀ a, IsCompleteSegalSpace (Y.obj a)) (a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((pinned Y).obj a) :=
  isCompleteSegalSpace_hoPullbackFunctor _ _ (hc a)
    (isCompleteSegalSpace_comp_vertexPower_obj (hc _) a)
    (isCompleteSegalSpace_comp_vertexPower_obj
      ((isCompleteSegalSpace_const_iff _).2 (discrete_kanComplex (levelPoint Y 0))) a)

variable {X Y : SimplicialObject (SimplicialObject SSet.{u})} {s : Y ⟶ X} (y : levelPoint X 0)
  (hX : ∀ a, IsCompleteSegalSpace (X.obj a))
  (hX' : ∀ b, IsSegalSpace (X ⋙ (evaluation _ _).obj b))
  (hY : ∀ a, IsCompleteSegalSpace (Y.obj a))
  (hY' : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hX hX' hY hY' in
/-- The pinned homotopy fibre of a map to a space with complete rows is a fibre over a point of a
complete row of edges. -/
theorem isPointFibre_pinned :
    IsPointFibre (pinnedMap (pairIncl s y)) (pinnedMap (pairProj s)) (markedPoint y)
      (pinnedMark (pairFibre s y)) (pinnedMark (pairTotal s)) (pinnedMark X) := by
  have hXs := fun a => (hX a).1
  have hYs := fun a => (hY a).1
  have hF : ∀ b, IsSegalSpace (pairFibre s y ⋙ (evaluation _ _).obj b) := fun b =>
    have := kanComplex_stdSimplex_zero.{u}
    isSegalSpace_hoPullbackFunctor (Functor.whiskerRight s ((evaluation _ _).obj b))
      (Functor.whiskerRight (pointRows y ≫ 𝟙 X) ((evaluation _ _).obj b)) (hY' b) (hX' b)
      (isSegalSpace_const (Δ[0] : SSet.{u}))
  have hQ : ∀ b, IsSegalSpace (pairTotal s ⋙ (evaluation _ _).obj b) := fun b =>
    isSegalSpace_hoPullbackFunctor (Functor.whiskerRight s ((evaluation _ _).obj b))
      (Functor.whiskerRight (𝟙 X) ((evaluation _ _).obj b)) (hY' b) (hX' b) (hX' b)
  exact ⟨isMarked_pinned (isSegalSpace_pairFibre_row y hXs hYs) hF,
    isMarked_pinned (isSegalSpace_pairTotal_row hXs hYs) hQ, isMarked_pinned hXs hX',
    isFibreOver_pinned (s := s) y hXs hYs, isCompleteSegalSpace_pinned_row hX _⟩

include hX hX' hY hY' in
/-- **Adjointability passes to homotopy fibres.**  If every morphism of the source is adjointable,
then so is every morphism of a homotopy fibre of a map to a space with complete rows. -/
theorem isAdjointable_pairFibre (hA : ∀ f : levelPoint Y 1, IsAdjointable Y f)
    (g : levelPoint (pairFibre s y) 1) : IsAdjointable (pairFibre s y) g := by
  refine ⟨Set.univ, trivial, fun g _ => ?_⟩
  have hXs := fun a => (hX a).1
  have hYs := fun a => (hY a).1
  have hB := isPointFibre_pinned (s := s) y hX hX' hY hY'
  have hW := isMarked_pinned hYs hY'
  obtain ⟨c, hc, -⟩ := exists_pinned_point g
    (fun v => markedPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) g))
    (fun _ => mapPoint_pinnedι_markedPoint _)
  let jc := mapPoint (pinnedMap (pairIncl s y)) c
  let q₀ := mapPoint (pinnedMap (pairFst s)) jc
  let c₀ : (⟨markOf _ (startOf q₀)⟩ : MarkedBicat hW) ⟶ ⟨markOf _ (endOf q₀)⟩ := ⟨q₀, rfl, rfl⟩
  constructor
  · obtain ⟨g', ⟨adj⟩⟩ := exists_rightAdjoint hYs hY' (hY _) c₀ (hA _)
    obtain ⟨ω, α, β, _, _, η, ε, hd, e₁₂, -⟩ := exists_isTriangleData_of_adjunction adj
    have m₁ := congrFun (marksOf_eq_of_π₀_eq e₁₂) (0 : Fin 2)
    have m₂ := congrFun (marksOf_eq_of_π₀_eq e₁₂) (1 : Fin 2)
    rw [(marksOf_edgeOf ω (by decide)).1] at m₁
    rw [(marksOf_edgeOf ω (by decide)).2] at m₂
    obtain ⟨Ω, A, B, _, _, Η, Ε, hD, hΩ, image⟩ := exists_pairTotal_lift hXs hYs hY'
      hB.markedQ.isPinned hW.isPinned hd (marksOf jc 0) (marksOf jc 1)
      ((marksOf_mapPoint jc 0).symm.trans m₁.symm) ((marksOf_mapPoint jc 1).symm.trans m₂.symm)
    obtain ⟨ωP, aP, bP, _, _, ηP, εP, hP, e⟩ := hB.exists_rightAdjoint hD c
      (π₀_edgeOf_eq_of_pairFst hXs hYs (by decide) (congrFun hΩ 1) (congrFun hΩ 2)
        ((image 1 2).trans e₁₂))
    refine ⟨_, UnitCounitCell.map (pinnedι (pairFibre s y))
      (hB.markedP.isPinned.isAdjunctionCell_of_isTriangleData aP bP ηP εP hP), ?_, Set.mem_univ _⟩
    rw [← IsPinned.mapPoint_edgeOf, ← hc]
    exact π₀_mapPoint_eq (pinnedι (pairFibre s y)) e
  · obtain ⟨g', ⟨adj⟩⟩ := exists_leftAdjoint hYs hY' (hY _) c₀ (hA _)
    obtain ⟨ω, α, β, _, _, η, ε, hd, -, e₂₃⟩ := exists_isTriangleData_of_adjunction adj
    have m₁ := congrFun (marksOf_eq_of_π₀_eq e₂₃) (0 : Fin 2)
    have m₂ := congrFun (marksOf_eq_of_π₀_eq e₂₃) (1 : Fin 2)
    rw [(marksOf_edgeOf ω (by decide)).1] at m₁
    rw [(marksOf_edgeOf ω (by decide)).2] at m₂
    obtain ⟨Ω, A, B, _, _, Η, Ε, hD, hΩ, image⟩ := exists_pairTotal_lift hXs hYs hY'
      hB.markedQ.isPinned hW.isPinned hd (marksOf jc 1) (marksOf jc 0)
      ((marksOf_mapPoint jc 1).symm.trans
        (m₂.symm.trans (marksOf_adjunction hYs hY' hW.isPinned α β 3)))
      ((marksOf_mapPoint jc 0).symm.trans m₁.symm)
    obtain ⟨ωP, aP, bP, _, _, ηP, εP, hP, e⟩ := hB.exists_leftAdjoint hD c
      (π₀_edgeOf_eq_of_pairFst hXs hYs (by decide) (congrFun hΩ 2) (congrFun hΩ 3)
        ((image 2 3).trans e₂₃))
    refine ⟨_, UnitCounitCell.map (pinnedι (pairFibre s y))
      (hB.markedP.isPinned.isAdjunctionCell_of_isTriangleData aP bP ηP εP hP), ?_, Set.mem_univ _⟩
    rw [← IsPinned.mapPoint_edgeOf, ← hc]
    exact π₀_mapPoint_eq (pinnedι (pairFibre s y)) e

end CobordismLurie.RecursiveAdjoints
