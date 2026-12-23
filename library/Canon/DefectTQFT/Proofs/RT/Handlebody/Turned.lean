/-
The fillings by the handlebody with loops, turned by a diffeomorphism of the handlebody.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Model
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Extension
import Canon.DGGPR.Proofs.Local.ImageFamily
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Turned fillings

A diffeomorphism of the handlebody carries the graph of a filling with loops to a graph in the
same handlebody.  If it restricts to a diffeomorphism of the surface, the operator of the latter
carries the vector of the filling to a multiple of the vector of the turned filling.  Two such
diffeomorphisms are described here by what they do near the graph: a turn of the two feet between
neighbouring holes, and a turn of the loop over a hole at its top.

## Main definitions

* `DefectTQFT.HandlebodyModel.turnedFilling`: the turned filling.
* `DefectTQFT.HandlebodyModel.gapTurn`, `DefectTQFT.HandlebodyModel.topTurn`: the two turns.
* `DefectTQFT.HandlebodyModel.IsTurnNearGraph`: a diffeomorphism is a given map near the graph.

## Main results

* `DefectTQFT.HandlebodyModel.figure_turnedFilling`: its figure is the image of the figure.
* `DefectTQFT.HandlebodyModel.exists_fillingVector_turned`: its vector.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DGGPR.Spanning
open DGGPR.StateSpace (Handlebody.openSolid Handlebody.toSpace)

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

variable (g : ℕ)

/-- The diffeomorphisms of the handlebody. -/
abbrev HandlebodyDiffeo : Type :=
  (StateSpace.Handlebody.bordism g).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
    (StateSpace.Handlebody.bordism g).carrier

/-! ### Two turns -/

/-- The ratio of the axes of a turn: a quarter of a unit across is half the thickness of the
layer. -/
def turnRatio : ℝ :=
  1 / (4 * layer)

/-- The angle of a turn that goes once round between the places `a` and `b`. -/
def turnAngle (a b t : ℝ) : ℝ :=
  2 * Real.pi * smoothStep a b t

/-- The middle of the gap after the hole `j`. -/
def gapMiddle (j : ℕ) : ℝ :=
  3 * ((j : ℝ) + 1) + 3 / 2

/-- The full turn of the feet on the two sides of the gap after the hole `j`, about the line
through the middle of the gap along the second axis of space, made at the ordinates from
`-17/10` to `-13/10`. -/
def gapTurn (j : ℕ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if |q.1 - gapMiddle j| < 1 / 10 then
    let A := turnAngle (-(17 / 10)) (-(13 / 10)) q.2.1
    (gapMiddle j + (q.1 - gapMiddle j) * Real.cos A + turnRatio * q.2.2 * Real.sin A, q.2.1,
      q.2.2 * Real.cos A - (q.1 - gapMiddle j) * Real.sin A / turnRatio)
  else q

/-- The centre of the hole `j`. -/
def holeMiddle (j : ℕ) : ℝ :=
  3 * ((j : ℝ) + 1)

/-- The ordinate of the loop over the hole `j` near its top. -/
def topOrdinate (j : ℕ) (x : ℝ) : ℝ :=
  -2 + 207 / 50 * √(1 - ((x - holeMiddle j) / (29 / 20)) ^ 2)

/-- The full turn of the loop over the hole `j` about itself, made at the abscissae within `1/10`
of the centre of the hole. -/
def topTurn (j : ℕ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if |q.1 - holeMiddle j| < 1 / 5 ∧ |q.2.1 - topOrdinate j q.1| < 1 / 10 then
    let A := turnAngle (holeMiddle j - 1 / 10) (holeMiddle j + 1 / 10) q.1
    let κ := topOrdinate j q.1
    (q.1, κ + (q.2.1 - κ) * Real.cos A - turnRatio * q.2.2 * Real.sin A,
      q.2.2 * Real.cos A + (q.2.1 - κ) * Real.sin A / turnRatio)
  else q

/-- The points of space on the loops and on the coupon. -/
def graphPoints : Set (ℝ × ℝ × ℝ) :=
  cubeToSpace g '' ((⋃ j, StateSpace.Handlebody.loopStrand g j '' Icc 0 1) ∪
    StateSpace.Handlebody.handleSquare g '' unitSquare)

/-- Near the graph the diffeomorphism `Φ` is the map `T` of space. -/
def IsTurnNearGraph (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Φ : HandlebodyDiffeo g) : Prop :=
  ∃ V : Set (ℝ × ℝ × ℝ), IsOpen V ∧ graphPoints g ⊆ V ∧
    ∀ w, Handlebody.toSpace g w ∈ V → Handlebody.toSpace g (Φ w) = T (Handlebody.toSpace g w)

/-! ### The turned filling -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {g} in
/-- **The filling turned by a diffeomorphism.** -/
def turnedFilling (Φ : HandlebodyDiffeo g)
    (hΦ : (StateSpace.Handlebody.bordism g).orientation.Preserves
      (StateSpace.Handlebody.bordism g).orientation Φ)
    (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)) :
    DecoratedCobordism DecoratedSurface.empty (handleSurface (C := C) g) :=
  ⟨StateSpace.Handlebody.bordism g,
    { handleCobordismGraph g X φ with
      chart := fun _ => Φ ∘ cubeChart g
      contMDiffOn_chart := fun _ => Φ.contMDiff.comp_contMDiffOn (contMDiffOn_cubeChart g)
      injOn_chart := fun _ _ hp _ hq h => injOn_cubeChart g hp hq (Φ.injective h)
      preservesAt_chart := fun _ p hp => (hΦ _).comp (preservesAt_cubeChart g hp)
        (Φ.mdifferentiable (by simp) _)
        (((contMDiffOn_cubeChart g).contMDiffAt
          ((isOpen_cubeNhd g).mem_nhds hp)).mdifferentiableAt (by simp))
      bottom_end := fun _ ha => False.elim ha
      marks_bottom := fun _ hp => False.elim hp
      top_end := fun _ ha => (Set.mem_range.1 ha).choose.elim0
      marks_top := fun _ hp => False.elim hp }, 0⟩

variable {g}

/-- All points of the drawing are in the part of the cube carried into the handlebody. -/
theorem handleDiagram_support_subset_cubeNhd {X : Fin (g + 1) → C}
    {φ : 𝟙_ C ⟶ rowObj (footRow g X)} :
    (StateSpace.Handlebody.handleDiagram g [] (loopColours g X) φ).support ⊆ cubeNhd g :=
  fun p hp => handleDiagram_support_subset ⟨hp, by
    let D := StateSpace.Handlebody.handleDiagram g [] (loopColours g X) φ
    rcases hp with hp | hp
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      refine D.strand_mem_openCube r s hs fun e he => ?_
      obtain ⟨i, -⟩ := (StateSpace.Handlebody.isFree_handleGraph_iff g _).1 he
      exact i.elim0
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact D.plaque_mem_openCube c q hq⟩

/-- **The figure of the turned filling** is the image of the figure of the filling. -/
theorem figure_turnedFilling (Φ : HandlebodyDiffeo g)
    (hΦ : (StateSpace.Handlebody.bordism g).orientation.Preserves
      (StateSpace.Handlebody.bordism g).orientation Φ)
    (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)) :
    (turnedFilling Φ hΦ X φ).graph.figure = BordismFigure.map (C := C)
      (X := (handleFilling g X φ).toBordismB.carrier)
      (Y := (turnedFilling Φ hΦ X φ).toBordismB.carrier) Φ
      (handleFilling g X φ).graph.figure := by
  let D₀ := StateSpace.Handlebody.handleDiagram g [] (loopColours g X) φ
  let F₀ : Figure C := ({z ∈ D₀.figure.1 | z.1 ∈ openCube}, D₀.figure.2)
  show (⨆ _ : (cubeNhd g).Nonempty, Figure.image (𝓡∂ (2 + 1)) (Φ ∘ cubeChart g) F₀) =
    BordismFigure.map Φ (⨆ _ : (cubeNhd g).Nonempty, Figure.image (𝓡∂ (2 + 1)) (cubeChart g) F₀)
  by_cases h : (cubeNhd g).Nonempty
  · rw [ciSup_pos h, ciSup_pos h]
    exact (map_figureImage (cubeChart g) Φ F₀ (fun z hz => ((contMDiffOn_cubeChart g).contMDiffAt
      ((isOpen_cubeNhd g).mem_nhds (handleDiagram_support_subset_cubeNhd
        (D₀.fst_mem_support_of_mem_figure hz.1)))).mdifferentiableAt (by simp))
      fun z _ => Φ.mdifferentiable (by simp) _).symm
  · rw [iSup_neg h, iSup_neg h]
    exact Prod.ext (image_empty _).symm (image_empty _).symm

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The vector of the turned filling.** -/
theorem exists_fillingVector_turned (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (Φ : HandlebodyDiffeo g)
    (hΦ : (StateSpace.Handlebody.bordism g).orientation.Preserves
      (StateSpace.Handlebody.bordism g).orientation Φ)
    {f : (handleSurface (C := C) g).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (handleSurface (C := C) g).surface.carrier}
    (hf : (handleSurface (C := C) g).surface.orientation.Preserves
      (handleSurface (C := C) g).surface.orientation f)
    (hbd : ∀ y, Φ ((StateSpace.Handlebody.bordism g).outEnd y) =
      (StateSpace.Handlebody.bordism g).outEnd (f y))
    {A : Z.obj (handleSurface g) ⟶ Z.obj (handleSurface g)} (hA : IsCylinderOperator Z.map f A) :
    ∃ c : k, c ≠ 0 ∧ ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)),
      A.hom (fillingVector Z.map Z.unit (handleFilling g X φ)) =
        c • fillingVector Z.map Z.unit (turnedFilling Φ hΦ X φ) := by
  obtain ⟨c, hc, hc'⟩ := RT.exists_fillingVector_of_boundary hθ hD Z (S := handleSurface g)
    (T := handleSurface g) (W' := StateSpace.Handlebody.bordism g)
    (W := StateSpace.Handlebody.bordism g) hf (image_empty _) hA Φ hΦ hbd 0 0
  refine ⟨c, hc, fun X φ => ?_⟩
  let D₀ := StateSpace.Handlebody.handleDiagram g [] (loopColours g X) φ
  let K : Set (StateSpace.Handlebody.bordism g).carrier := (Φ ∘ cubeChart g) '' D₀.support
  have hsub := handleDiagram_support_subset_cubeNhd (X := X) (φ := φ)
  have hK : IsClosed K := (D₀.isCompact_support.image_of_continuousOn
    (Φ.continuous.comp_continuousOn ((contMDiffOn_cubeChart g).continuousOn.mono hsub))).isClosed
  refine hc' (handleFilling g X φ).graph (turnedFilling Φ hΦ X φ).graph K hK
    ?_ ?_ ?_ (figure_turnedFilling Φ hΦ X φ).symm
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨y, hy⟩
    have h1 : Handlebody.toSpace g (cubeChart g p) ∈ Handlebody.openSolid g := by
      rw [toSpace_cubeChart g (hsub hp)]
      exact (hsub hp).2
    have h2 : cubeChart g p = (StateSpace.Handlebody.bordism g).outEnd (f.symm y) :=
      Φ.toEquiv.injective ((hy.symm.trans (congrArg (StateSpace.Handlebody.bordism g).outEnd
        (f.apply_symm_apply y).symm)).trans (hbd _).symm)
    rw [h2] at h1
    change _ < Canon.HandlebodyProfile.rounded _ (Skein.ofCoords3
      (Knot.coords3 (Canon.DoubleModel.spaceCollar (g + 1) (_, _)))) at h1
    rw [Skein.ofCoords3_coords3, Canon.DoubleModel.rounded_spaceCollar] at h1
    have h0 : Canon.Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
      Manifold.halfLineCoord_mk_of_nonneg le_rfl
    simp only [Prod.swap_prod_mk, h0, Canon.DoubleModel.collarLevel_zero] at h1
    exact lt_irrefl _ h1
  · intro z hz
    let F₀ : Figure C := ({z ∈ D₀.figure.1 | z.1 ∈ openCube}, D₀.figure.2)
    change z ∈ (⨆ _ : (cubeNhd g).Nonempty,
      Figure.image (𝓡∂ (2 + 1)) (Φ ∘ cubeChart g) F₀).1 at hz
    rw [Prod.fst_iSup, iSup_eq_iUnion] at hz
    obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    exact ⟨z₀.1, Diagram.fst_mem_support_of_mem_figure _ hz₀.1, rfl⟩
  · intro w hw q
    let F₀ : Figure C := ({z ∈ D₀.figure.1 | z.1 ∈ openCube}, D₀.figure.2)
    change w ∈ (⨆ _ : (cubeNhd g).Nonempty,
      Figure.image (𝓡∂ (2 + 1)) (Φ ∘ cubeChart g) F₀).2 at hw
    rw [Prod.snd_iSup, iSup_eq_iUnion] at hw
    obtain ⟨-, hw⟩ := Set.mem_iUnion.1 hw
    obtain ⟨w₀, hw₀, -, ρ, hρ, -⟩ := hw
    obtain ⟨c, rfl⟩ := hw₀
    exact ⟨D₀.plaque c (ρ q), Or.inr (mem_iUnion.2 ⟨c, ⟨_, (ρ q).2, rfl⟩⟩),
      (hρ q).symm⟩

end DefectTQFT.HandlebodyModel

end
