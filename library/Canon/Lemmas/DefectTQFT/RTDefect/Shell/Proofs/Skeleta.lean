/-
Changing the 1-skeleta of the walls in a Reshetikhin–Turaev theory.
-/
import Canon.Lemmas.DefectTQFT.RT.IsModular
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.HalfDiscs
import Canon.Lemmas.FurtherNotions.RTDefect.ProductNetwork
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.LocalReplacement

/-!
# The 1-skeleta of walls

A wall with the algebra `A` becomes a ribbon graph by a choice of a 1-skeleton, a graph on the wall
that divides it into discs and half-discs: its edges are strands of `A` and its vertices products
and coproducts, and it ends on the lines at the sides of the wall in actions and coactions.  A
Reshetikhin–Turaev theory does not see which 1-skeleton is chosen: in a disc of the wall, and in a
half-disc beside a line, every 1-skeleton can take the place of every other one with the same ends.

## Main definitions and results

* `DefectTQFT.RTDefect.IsDiscSkeleton A D`: the 1-skeleta of a disc in a wall.
* `DefectTQFT.RTDefect.AreSkeleta A D D'`: two 1-skeleta of a disc or of a half-disc.
* `DefectTQFT.RTDefect.IsSkeletonChange A W W'`: cobordisms that differ by such a skeleton.
* `DefectTQFT.RTDefect.IsSkeletonChange.map_eq`: they have one map.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB BordismB DGGPR DGGPR.Spanning
open DefectTQFT.FrobeniusNetwork DefectTQFT.RT
open scoped Manifold

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Disc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A] {X Y : Boundary C}

/-- The diagram `D` shows a **1-skeleton of a disc** in a wall with the algebra `A`.  The disc is
the plane of the centres.  The skeleton is a connected graph in it, so that it divides the disc into
discs: strands of `A`, which are framed by the normal of the disc, with products and coproducts of
`A` at the points where three of them meet. -/
structure IsDiscSkeleton (D : Diagram X Y) : Prop where
  /-- The skeleton lies in the plane. -/
  isUpright : IsUprightDiagram D
  /-- All its strands carry `A`. -/
  colour : ∀ r, D.colouring.ribbon r = A
  /-- Strands at a vertex are directed from its lower side to its upper side. -/
  dir : ∀ r e c top, (r, e) ∈ D.graph.legs c top → D.graph.dir r = true
  /-- Three strands meet at every vertex. -/
  coupon : ∀ c, IsTrivalent D c (.mk μ[A]) (.mk Δ[A])
  /-- The skeleton is connected. -/
  isPreconnected : _root_.IsPreconnected (planarTrace D)

/-- The diagrams show **two 1-skeleta** with the same ends in a wall with the algebra `A`: of a
disc, or of a half-disc beside a line. -/
def AreSkeleta (D D' : Diagram X Y) : Prop :=
  (X.colWord = [] ∧ Y.colWord ≠ [] ∧ IsDiscSkeleton A D ∧ IsDiscSkeleton A D') ∨
    ∃ (M : C) (_ : ModObj A M) (ℓ : ℝ), IsHalfDiscSkeleton A M ℓ D ∧ IsHalfDiscSkeleton A M ℓ D'

variable {A}

theorem IsDiscSkeleton.isPieceNetwork {D : Diagram X Y} (hD : IsDiscSkeleton A D) :
    IsPieceNetwork A D :=
  ⟨hD.isUpright, hD.colour, hD.dir, fun c => (hD.coupon c).readsAsPieces⟩

theorem AreSkeleta.isUpright {D D' : Diagram X Y} (h : AreSkeleta A D D') :
    IsUprightDiagram D ∧ IsUprightDiagram D' := by
  obtain ⟨-, -, hD, hD'⟩ | ⟨M, _, ℓ, hD, hD'⟩ := h
  exacts [⟨hD.isUpright, hD'.isUpright⟩, ⟨hD.isUpright, hD'.isUpright⟩]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **All 1-skeleta of a disc with the same ends have one value.** -/
theorem IsDiscSkeleton.presentedVal_eq (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {D D' : Diagram X Y}
    (hD : IsDiscSkeleton A D) (hD' : IsDiscSkeleton A D') (hX : X.IsCentred) (hY : Y.IsCentred)
    (hX0 : X.colWord = []) (hY0 : Y.colWord ≠ []) :
    D.presentedVal hθ hX hY = D'.presentedVal hθ hX hY := by
  have hX0 : X.colWord.length = 0 := by rw [hX0]; rfl
  have i₀ : Fin Y.colWord.length := ⟨0, List.length_pos_iff.2 hY0⟩
  have key {D : Diagram X Y} (hD : IsDiscSkeleton A D) {x y} (hx : x ∈ planarTrace D)
      (hy : y ∈ planarTrace D) : x ∈ connectedComponentIn (planarTrace D) y :=
    hD.isPreconnected.subset_connectedComponentIn hy subset_rfl hx
  have he {D : Diagram X Y} (i : Fin Y.colWord.length) : edgePoints Y true i ∈ planarTrace D :=
    edgePoints_mem_planarTrace D true i
  obtain ⟨w, hw, hc⟩ := hD.isPieceNetwork.exists_word hθ hs hX hY hX0
  obtain ⟨w', hw', hc'⟩ := hD'.isPieceNetwork.exists_word hθ hs hX hY hX0
  have hlink {D : Diagram X Y} (hD : IsDiscSkeleton A D) : ∀ x ∈ planarTrace D,
      ∃ i, x ∈ connectedComponentIn (planarTrace D) (edgePoints Y true i) :=
    fun x hx => ⟨i₀, key hD hx (he i₀)⟩
  have heq : w.count = w'.count := funext fun t => by
    rw [hc, hc']
    exact card_colourings_eq_of_linked he he (hlink hD) (hlink hD')
      (fun i j => iff_of_true (key hD (he j) (he i)) (key hD' (he j) (he i))) _
  have hodd : ¬ ∀ t, 2 ∣ w.count t := fun h2 => by
    have h1 := h2 (toCol fun _ => true)
    classical
    rw [hc, card_colourings_of_linked he (hlink hD), ofCol_toCol] at h1
    simp at h1
  rw [w.eval_eq_of_count_eq A hμΔ w' heq hodd] at hw
  have hv : planarValue hθ D hX hY = planarValue hθ D' hX hY := hw.unique A hw'
  simpa [planarValue] using hv

/-- **All 1-skeleta with the same ends have one value.** -/
theorem AreSkeleta.presentedVal_eq (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {D D' : Diagram X Y}
    (h : AreSkeleta A D D') (hX : X.IsCentred) (hY : Y.IsCentred) :
    D.presentedVal hθ hX hY = D'.presentedVal hθ hX hY := by
  obtain ⟨hX0, hY0, hD, hD'⟩ | ⟨M, _, ℓ, hD, hD'⟩ := h
  exacts [hD.presentedVal_eq hθ hs hμΔ hD' hX hY hX0 hY0, hD.presentedVal_eq hθ hs hμΔ hD' hX hY]

end Disc

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : DecoratedSurface C}

/-- The cobordism `W'` is `W` with **another 1-skeleton** in a disc of a wall with the algebra `A`,
or in a half-disc beside a line: in a column of the bordism their graphs show two 1-skeleta with the
same ends, and elsewhere they are equal. -/
def IsSkeletonChange (A : C) [FrobeniusObj A] (W W' : DecoratedCobordism S S') : Prop :=
  ∃ (B : BordismB S.surface S'.surface) (G G' : CobordismGraph B) (n : ℤ),
    W = ⟨B, G, n⟩ ∧ W' = ⟨B, G', n⟩ ∧
    ∃ (X Y : Boundary C) (D D' : Diagram X Y) (U : Set (ℝ × ℝ × ℝ)) (χ : ℝ × ℝ × ℝ → B.carrier)
      (rest : BordismFigure C B.carrier),
      X.IsCentred ∧ Y.IsCentred ∧ AreSkeleta A D D' ∧
        LatticeConjectures.Skein.IsSpaceChart B.orientation χ U ∧ column ⊆ U ∧
        (∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) ∧ (∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column) ∧
        G.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn X Y D.figure) ∧
        G'.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn X Y D'.figure)

/-- **A Reshetikhin–Turaev theory does not see the 1-skeleta of the walls.** -/
theorem IsSkeletonChange.map_eq {A : C} [FrobeniusObj A] {r : k} (Z : RTTheory k θ r)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {W W' : DecoratedCobordism S S'} (h : IsSkeletonChange A W W') : Z.map W = Z.map W' := by
  obtain ⟨B, G, G', n, rfl, rfl, X, Y, D, D', U, χ, rest, hX, hY, h, hχ, hU, hr₁, hr₂, hG, hG'⟩ := h
  have key {D : Diagram X Y} (hD : IsUprightDiagram D) (c) : ∀ q ∈ unitSquare,
      (D.plaque c q).1 = 1 / 2 ∧ ∃ s : ℝ, 0 < s ∧ fderiv ℝ (D.plaque c) q (0, 1) = (0, 0, s) := by
    obtain ⟨l, r, b, t, -, hbt, he⟩ := hD.upright c
    exact fun q hq => ⟨congrArg Prod.fst (he q hq), t - b, sub_pos.2 hbt, by
      simp [fderiv_plaque_upright he hq]⟩
  exact FieldTheoryResults.Orbifold.Local.map_eq_of_column Z hX hY Z.isModular Z.sq_eq_premodularDim
    (key h.isUpright.1) (key h.isUpright.2) (h.presentedVal_eq Z.isModular.1.2 hs hμΔ hX hY)
    hχ hU hr₁ hr₂ hG hG'

end DefectTQFT.RTDefect
