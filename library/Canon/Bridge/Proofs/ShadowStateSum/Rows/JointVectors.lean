import Canon.Bridge.Proofs.ShadowStateSum.Rows.GermVectors

/-!
# The vectors at the pairs of a row

In a colouring of the regions the bundle at a pair of three strands has the legs of a germ, and
that at the pair of two letters `H` four legs of the germs of its vertex.  So the pair of an edge
takes the basis chosen at its first end, that at a step the basis of the germ relisted, and that
of two letters `H` any basis.

## Main definitions

* `Canon.ShadowRow.colouredEnds`: the bundles of the row in the colours of the regions.
* `Canon.ShadowRow.JointIndex`, `Canon.ShadowRow.jointBasis`: the bases at the pairs.

## Main results

* `Canon.ShadowRow.colouredEnds_edge`, `Canon.ShadowRow.colouredEnds_step`,
  `Canon.ShadowRow.colouredEnds_core`: the bundles.
-/

noncomputable section

open CategoryTheory MonoidalCategory Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

universe w v u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (hK : IsSpineComplex T) (n : Triangle T → ℤ) {C : Type u} [Category.{v} C] [Abelian C]
  {Q : Type} (region : Finset E → Q)
  (hbeside : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
    T.IsOrderedFace ![v, y, b] → region {v, y, a} = region {v, y, b})
  (φ : Q → SimpleClass C)

/-- The bundles of the row in the colours of the regions. -/
abbrev colouredEnds : RowJoint ε F → List (TangleEnd C) :=
  regionEnds (rowData ε F hK n).threeEnds (rowData ε F hK n).doublePair
    (fun c => (rowData ε F hK n).dir (.inr c) 1) (fun Δ : Triangle T => region Δ.1) φ

omit [Nonempty (Triangle T)] [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
theorem map_threeSlots {α β : Type*} (a : Bool) (f : Fin 3 → α) (G : α → β) :
    (((List.finRange 4).filter (· ∈ threeSlots a)).map fun m => G (spreadThree a f m)) =
      [G (f 0), G (f 1), G (f 2)] := by
  cases a <;> rfl

/-- The bundle at the pair of an edge: the legs of its first end. -/
theorem colouredEnds_edge (e : FirstEnds F) :
    colouredEnds ε F hK n region φ (.inl (.edge e)) =
      [legEnd (germLeg ε (φ ∘ region) e.1.1 e.1.2 (F.side e.1.1 e.1.2 0)),
        legEnd (germLeg ε (φ ∘ region) e.1.1 e.1.2 (F.side e.1.1 e.1.2 1)),
        legEnd (germLeg ε (φ ∘ region) e.1.1 e.1.2 (F.side e.1.1 e.1.2 2))] := by
  refine (sideEnds_regionEnds ε F hK n region φ (x := (.inl (.edge e), true))
    ⟨fun m => Iff.rfl, rfl⟩).trans ((map_threeSlots false
      (legStrand ε F ⟨e.1, e.2.1⟩ ⟨id, fun _ ↦ false⟩)
      fun p => legEnd (legColour (φ ∘ region) p)).trans ?_)
  simp [legColour, legStrand, chainTriangle, chainPoint, germLeg,
    val_toTriangle (F.isOrderedFace_side e.2.1 _)]

include hbeside in
/-- The bundle at a step: the legs of the germ in the listing there. -/
theorem colouredEnds_step (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    colouredEnds ε F hK n region φ (.inl (.step g j)) =
      [legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0)),
        legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 1)),
        legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 2))] := by
  refine (sideEnds_regionEnds ε F hK n region φ (x := (.inl (.step g j), true))
    ⟨fun m => Iff.rfl, rfl⟩).trans ((map_threeSlots (innerFlag F g j)
      (legStrand ε F g (stateAt ε F g.1.1 g.1.2 j))
      fun p => legEnd (legColour (φ ∘ region) p)).trans ?_)
  simp only [legColour_legStrand ε F hK (col := φ ∘ region)
    (fun v y a b hy ha hb => congrArg φ (hbeside v y a b hy ha hb)) g j.2.le]
  rfl

include hbeside in
/-- The bundle between two letters `H`: two legs of each of their germs. -/
theorem colouredEnds_core (v : TrueVertex T) (s : Bool) :
    let g := v.germ F (cond s 3 0)
    let g' := v.germ F (cond s 2 1)
    colouredEnds ε F hK n region φ (.inl (.core v s)) =
      [legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g 0 0)),
        legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g 0 1)),
        legEnd (germLeg ε (φ ∘ region) g'.1.1 g'.1.2 (stepListing ε F g' 0 1)),
        legEnd (germLeg ε (φ ∘ region) g'.1.1 g'.1.2 (stepListing ε F g' 0 2))] := by
  intro g g'
  refine (sideEnds_regionEnds ε F hK n region φ (x := (.inl (.core v s), true))
    ⟨fun m => Iff.rfl, rfl⟩).trans ?_
  have hcol : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
      T.IsOrderedFace ![v, y, b] → (φ ∘ region) {v, y, a} = (φ ∘ region) {v, y, b} :=
    fun v y a b hy ha hb => congrArg φ (hbeside v y a b hy ha hb)
  simp [jointSlots, sideStrand_true, jointStrand, coreLeg, List.finRange_succ, legColour_legStrand ε F hK hcol,
    g, g', stepListing]

variable {k : Type w} [Field k] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [TensorCat.IsFusion k C] {r : SimpleClass C → k}
  (hθ : TensorCat.IsRibbon (twistIso : 𝟭 C ≅ 𝟭 C))
  (htw : ∀ a : SimpleClass C,
    (twistIso : 𝟭 C ≅ 𝟭 C).hom.app a.rep = r a ^ 2 • 𝟙 a.rep)
  (hr : ∀ a, r a ≠ 0)

variable (k) in
/-- The index at a pair: for three strands that at the first end of the edge. -/
@[reducible] def JointIndex : ThreeJoint ε F → Type v
  | .edge e => EdgeIndex ε F k (φ ∘ region) e
  | .step g _ => EdgeIndex ε F k (φ ∘ region) (germEdge F g)
  | .core v s => Module.Free.ChooseBasisIndex k
      (𝟙_ C ⟶ endsObject (fun Z : C => Z) (colouredEnds ε F hK n region φ (.inl (.core v s))))

instance fintypeJointIndex (c : ThreeJoint ε F) : Fintype (JointIndex ε F hK n region φ k c) :=
  haveI := fun X Y : C => TensorCat.IsLocallyFinite.finite_hom (k := k) X Y
  match c with
  | .edge e => inferInstanceAs (Fintype (EdgeIndex ε F k (φ ∘ region) e))
  | .step g _ => inferInstanceAs (Fintype (EdgeIndex ε F k (φ ∘ region) (germEdge F g)))
  | .core v s => inferInstanceAs (Fintype (Module.Free.ChooseBasisIndex k
      (𝟙_ C ⟶ endsObject (fun Z : C => Z) (colouredEnds ε F hK n region φ (.inl (.core v s))))))

/-- **The basis at a pair.** -/
def jointBasis : ∀ c : ThreeJoint ε F, Module.Basis (JointIndex ε F hK n region φ k c) k
    (𝟙_ C ⟶ endsObject (fun Z : C => Z) (colouredEnds ε F hK n region φ (.inl c)))
  | .edge e => (Module.Free.chooseBasis k
      (germSpace colourObj ε F (φ ∘ region) e.1.1 e.1.2)).map
        (legsEquiv k (colouredEnds_edge ε F hK n region φ e))
  | .step g j => (stepBasis ε F hθ htw hr (φ ∘ region) g j j.2.le).map
      (legsEquiv k (colouredEnds_step ε F hK n region hbeside φ g j))
  | .core _ _ => Module.Free.chooseBasis k _

end Canon.ShadowRow

end
