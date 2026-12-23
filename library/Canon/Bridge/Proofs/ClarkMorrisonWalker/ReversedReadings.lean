/-
Readings of the inverses of moves from readings of the moves.
-/
import Canon.Bridge.Proofs.BarNatan.BigonRelations
import Canon.Bridge.Proofs.BarNatan.KinkRelations
import Canon.Bridge.Proofs.BarNatan.TriangleRows
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelInverse
import Canon.Bridge.Proofs.ClarkMorrisonWalker.StepReadings

/-!
# Readings of inverse moves

A step whose maps are, up to homotopy, the read maps of a Reidemeister move between relabellings
has an inverse step, whose maps are the homotopy inverses of its maps.  These are, up to homotopy,
the read maps of the move undone between the inverse relabellings: all maps of a move that keeps
left colourings are homotopic, so a map that inverts one of them inverts each.

## Main results

* `ClarkMorrisonWalker.HasMoveStepReading`: a reading by a move, not undone;
* `ClarkMorrisonWalker.exists_homotopyEquiv_of_isReadMap`: read maps of moves are equivalences;
* `ClarkMorrisonWalker.hasStepReading_reversed`: the reading of the inverse step;
* `ClarkMorrisonWalker.hasStepReading_r1`, `hasStepReading_r2`, `hasStepReading_r3Inv`: the
  removals and the inverse third move.
-/

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram MovieStep)
open Canon.LinkHomology (DressedStep ReidemeisterMove)

/-- The inverse of the inverse of a relabelling is the relabelling. -/
theorem Canon.LinkDiagram.Relabelling.inverse_inverse {D X : Canon.LinkDiagram}
    (M : D.Relabelling X) : M.inverse.inverse = M := by
  cases M
  simp [Canon.LinkDiagram.Relabelling.inverse, Canon.LinkDiagram.Relabelling.between,
    Canon.LinkHomology.identityRelabelling]

namespace Canon.LinkHomology.DressedStep

variable {P Q : Σ P : Diagram.PD, P.Orientation}

/-- Dressed steps that underlie one step have the same relations. -/
theorem stepRel_eq_of_underlies {s : Knot.MovieStep P Q}
    {μ ν : DressedStep (P.1.toLinkDiagram P.2) (Q.1.toLinkDiagram Q.2)} (hμ : μ.Underlies s)
    (hν : ν.Underlies s) : μ.stepRel = ν.stepRel := by
  obtain ⟨-, a₁, a₂, a₃, a₄⟩ := hμ
  obtain ⟨-, b₁, b₂, b₃, b₄⟩ := hν
  have e₁ : μ.stepRel.crossing = ν.stepRel.crossing := funext₂ fun k k' => propext
    ((and_iff_left rfl).symm.trans ((((a₁ (k, 0) (k', 0)).symm.trans (b₁ _ _))).trans
      (and_iff_left rfl)))
  have e₂ : μ.stepRel.circle = ν.stepRel.circle :=
    funext₂ fun k l => propext ((a₂ k l).symm.trans (b₂ k l))
  have e₃ : μ.stepRel.circleSlot = ν.stepRel.circleSlot :=
    funext₂ fun k y => propext ((a₃ k y).symm.trans (b₃ k y))
  have e₄ : μ.stepRel.slotCircle = ν.stepRel.slotCircle :=
    funext₂ fun x l => propext ((a₄ x l).symm.trans (b₄ x l))
  revert e₁ e₂ e₃ e₄
  cases μ.stepRel
  cases ν.stepRel
  rintro rfl rfl rfl rfl
  rfl

/-- If the relations of readings of a step and of one back are swapped, every reading by a move,
read backwards, is one of the step back. -/
theorem underlies_reversed {s : Knot.MovieStep P Q} {s' : Knot.MovieStep Q P}
    {μ : DressedStep (P.1.toLinkDiagram P.2) (Q.1.toLinkDiagram Q.2)}
    {μ' : DressedStep (Q.1.toLinkDiagram Q.2) (P.1.toLinkDiagram P.2)} (hμ : μ.Underlies s)
    (hμ' : μ'.Underlies s') (hsw : μ'.stepRel = μ.stepRel.swap) (hk : s'.kind = s.kind)
    {S S' : LinkDiagram} {pre : (P.1.toLinkDiagram P.2).Relabelling S}
    {m : LinkHomology.ReidemeisterMove S S'} {post : S'.Relabelling (Q.1.toLinkDiagram Q.2)}
    (h : DressedStep.Underlies ⟨S, S', pre, .move m, post⟩ s) :
    (reversed m pre post).Underlies s' := by
  refine ⟨h.1.trans hk.symm, ?_⟩
  rw [reversed_stepRel, stepRel_eq_of_underlies h hμ, ← hsw]
  exact hμ'.2

end Canon.LinkHomology.DressedStep

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} {h : IsSquareZero GaussianInt gaussianUnitI D}
  {h' : IsSquareZero GaussianInt gaussianUnitI D'}

/-- The maps of a move that keeps left colourings are homotopic. -/
theorem quotient_map_eq_of_isDisorientedMoveMap (m : LinkHomology.ReidemeisterMove D D')
    (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar) {k : PointColouring D}
    {k' : PointColouring D'} (hk : D.IsLeftColouring k) (hk' : D'.IsLeftColouring k')
    (hkeep : m.KeepsColours k k') {φ ψ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : m.IsDisorientedMoveMap φ) (hψ : m.IsDisorientedMoveMap ψ) :
    (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ := by
  obtain ⟨κ, hκ⟩ := exists_isComparisonAt hD hk.isCanonicalColour
  obtain ⟨κ', hκ'⟩ := exists_isComparisonAt hD' hk'.isCanonicalColour
  obtain ⟨χ, hχ⟩ := (LinkHomology.MovieStep.move m).exists_isFormalStepMap ℤ hD hD'
  exact (quotient_map_eq_liftClass_of_keepsColours (s := .move m) hκ hκ' hkeep hφ hχ).trans
    (quotient_map_eq_liftClass_of_keepsColours (s := .move m) hκ hκ' hkeep hψ hχ).symm

/-- Composites of mutually inverse relabelling maps around mutually inverse classes are mutually
inverse. -/
theorem quotient_map_reversed_comp {S S' : LinkDiagram}
    {g : IsSquareZero GaussianInt gaussianUnitI S}
    {g' : IsSquareZero GaussianInt gaussianUnitI S'}
    {a : disorientedComplex D h ⟶ disorientedComplex S g}
    {a' : disorientedComplex S g ⟶ disorientedComplex D h}
    {b : disorientedComplex S g ⟶ disorientedComplex S' g'}
    {b' : disorientedComplex S' g' ⟶ disorientedComplex S g}
    {c : disorientedComplex S' g' ⟶ disorientedComplex D' h'}
    {c' : disorientedComplex D' h' ⟶ disorientedComplex S' g'}
    (ha : a ≫ a' = 𝟙 _) (hc : c ≫ c' = 𝟙 _)
    (hb : (HomotopyCategory.quotient _ _).map b ≫ (HomotopyCategory.quotient _ _).map b' = 𝟙 _) :
    (HomotopyCategory.quotient _ _).map (a ≫ b ≫ c) ≫
      (HomotopyCategory.quotient _ _).map (c' ≫ b' ≫ a') = 𝟙 _ := by
  rw [← Functor.map_comp]
  simp only [Category.assoc, reassoc_of% hc]
  simp only [Functor.map_comp]
  rw [reassoc_of% hb, ← Functor.map_comp, ha, CategoryTheory.Functor.map_id]

end Canon.ClarkMorrisonWalker

namespace ClarkMorrisonWalker

/-- The maps of a step are, up to homotopy, the read maps of a Reidemeister move, not undone,
between relabellings, with points off the bigon and agreeing colours. -/
def HasMoveStepReading {X Y : OrientedTangleDiagram []}
    (σ : MovieStep X Y) : Prop :=
  X.linkTangle.IsPlanar → Y.linkTangle.IsPlanar →
    ∃ (S S' : Canon.LinkDiagram) (pre : X.linkCode.Relabelling S) (m : ReidemeisterMove S S')
      (post : S'.Relabelling Y.linkCode),
      let μ : DressedStep X.linkCode Y.linkCode := ⟨S, S', pre, .move m, post⟩
      μ.Underlies σ.toKnot ∧ μ.HasOuterPoints ∧ μ.Compat X.leftColour Y.leftColour ∧
        (∀ φ, IsReadMap μ φ → IsStepMap σ φ) ∧
        ∀ φ, IsStepMap σ φ → ∃ ψ, IsReadMap μ ψ ∧
          (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ

/-- A reading by a move is a reading. -/
theorem HasMoveStepReading.hasStepReading {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y}
    (h : HasMoveStepReading σ) : HasStepReading σ := fun hX hY =>
  let ⟨S, S', pre, m, post, hμ⟩ := h hX hY
  ⟨⟨S, S', pre, .move m, post⟩, hμ⟩

/-- The read maps of a move that keeps left colourings are homotopy equivalences. -/
theorem exists_homotopyEquiv_of_isReadMap {X Y : OrientedTangleDiagram []}
    {S S' : Canon.LinkDiagram} {pre : X.linkCode.Relabelling S} {m : ReidemeisterMove S S'}
    {post : S'.Relabelling Y.linkCode}
    (hS : (Canon.VirtualTangleDiagram.ofLinkDiagram S).IsPlanar)
    (hS' : (Canon.VirtualTangleDiagram.ofLinkDiagram S').IsPlanar)
    {k : Canon.LinkHomology.PointColouring S} {k' : Canon.LinkHomology.PointColouring S'}
    (hk : S.IsLeftColouring k) (hk' : S'.IsLeftColouring k') (hkeep : m.KeepsColours k k')
    {φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y}
    (hφ : IsReadMap ⟨S, S', pre, .move m, post⟩ φ) :
    ∃ e : HomotopyEquiv (recordComplex GaussianInt gaussianI X)
      (recordComplex GaussianInt gaussianI Y), e.hom = φ := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := hφ
  obtain ⟨b', b₀, hb₀, ⟨H₁⟩, ⟨H₂⟩⟩ := (m.exists_disorientedMaps hS hS' hk hk' hkeep
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)).2
  obtain ⟨a', ha', -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    pre.inverse
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
  obtain ⟨c', hc', -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    post.inverse
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
  have hq := Canon.ClarkMorrisonWalker.quotient_map_eq_of_isDisorientedMoveMap m hS hS' hk hk'
    hkeep hb hb₀
  have hbb : (HomotopyCategory.quotient _ _).map b ≫ (HomotopyCategory.quotient _ _).map b' =
      𝟙 _ := by
    rw [hq, ← Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ H₁,
      CategoryTheory.Functor.map_id]
  have hbb' : (HomotopyCategory.quotient _ _).map b' ≫ (HomotopyCategory.quotient _ _).map b =
      𝟙 _ := by
    rw [hq, ← Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ H₂,
      CategoryTheory.Functor.map_id]
  have hFG := Canon.ClarkMorrisonWalker.quotient_map_reversed_comp
    (Canon.ClarkMorrisonWalker.relabelMap_comp_inverse pre ha ha')
    (Canon.ClarkMorrisonWalker.relabelMap_comp_inverse post hc hc') hbb
  have hGF := Canon.ClarkMorrisonWalker.quotient_map_reversed_comp
    (Canon.ClarkMorrisonWalker.relabelMap_comp_inverse post.inverse hc'
      (by rw [post.inverse_inverse]; exact hc))
    (Canon.ClarkMorrisonWalker.relabelMap_comp_inverse pre.inverse ha'
      (by rw [pre.inverse_inverse]; exact ha)) hbb'
  exact ⟨⟨_, Diagram.PD.readChainMap (ω := gaussianI) (o := Y.toCode.2) (o' := X.toCode.2)
      (c' ≫ b' ≫ a'),
    (Homotopy.ofEq (Diagram.PD.readChainMap_comp _ _).symm).trans
      ((Diagram.PD.readHomotopy (ω := gaussianI) (HomotopyCategory.homotopyOfEq _ _
        ((Functor.map_comp _ _ _).trans (hFG.trans
          ((HomotopyCategory.quotient _ _).map_id _).symm)))).trans
        (Homotopy.ofEq Diagram.PD.readChainMap_id)),
    (Homotopy.ofEq (Diagram.PD.readChainMap_comp _ _).symm).trans
      ((Diagram.PD.readHomotopy (ω := gaussianI) (HomotopyCategory.homotopyOfEq _ _
        ((Functor.map_comp _ _ _).trans (hGF.trans
          ((HomotopyCategory.quotient _ _).map_id _).symm)))).trans
        (Homotopy.ofEq Diagram.PD.readChainMap_id))⟩, rfl⟩

/-- **The maps of a move read backwards**: a homotopy equivalence whose inverse is, up to
homotopy, read by a move is, up to homotopy, read by the move undone. -/
theorem exists_isReadMap_reversed {X Y : OrientedTangleDiagram []} (hX : X.linkTangle.IsPlanar)
    (hY : Y.linkTangle.IsPlanar) {S S' : Canon.LinkDiagram} {pre : X.linkCode.Relabelling S}
    {m : ReidemeisterMove S S'} {post : S'.Relabelling Y.linkCode}
    (ho : (⟨S, S', pre, .move m, post⟩ : DressedStep X.linkCode Y.linkCode).HasOuterPoints)
    (hc : (⟨S, S', pre, .move m, post⟩ : DressedStep X.linkCode Y.linkCode).Compat X.leftColour
      Y.leftColour)
    (e : HomotopyEquiv (recordComplex GaussianInt gaussianI Y)
      (recordComplex GaussianInt gaussianI X))
    (hr : ∃ ψ, IsReadMap (⟨S, S', pre, .move m, post⟩ : DressedStep X.linkCode Y.linkCode) ψ ∧
      (HomotopyCategory.quotient _ _).map e.inv = (HomotopyCategory.quotient _ _).map ψ) :
    ∃ ψ, IsReadMap (DressedStep.reversed m pre post) ψ ∧
      (HomotopyCategory.quotient _ _).map e.hom = (HomotopyCategory.quotient _ _).map ψ := by
  obtain ⟨_, ⟨a, b, c, ha, hb, hc₀, rfl⟩, hq⟩ := hr
  obtain ⟨c₁, c₂, e₁, hstep, e₂⟩ := hc
  have hl₁ := Canon.LinkHomology.isLeftColouring_of_comp_point pre
    X.isLeftColouring_leftColour e₁
  have hl₂ : S'.IsLeftColouring c₂ :=
    (funext e₂ : (fun p => Y.leftColour (post.point p)) = c₂) ▸
      Y.isLeftColouring_leftColour.comp_point post
  have hkeep : m.KeepsColours c₁ c₂ := hstep.keepsColours hl₁ hl₂ (by cases m <;> exact ho)
  have hS := Canon.LinkDiagram.SlidTriangle.isPlanar_of_relabelling pre.inverse hX
  have hS' := Canon.LinkDiagram.SlidTriangle.isPlanar_of_relabelling post hY
  obtain ⟨b', hb'⟩ := (m.exists_disorientedMaps hS hS' hl₁ hl₂ hkeep
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)).2
  obtain ⟨a', ha', -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    post.inverse
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
  obtain ⟨c', hc', -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    pre.inverse
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
    (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI _)
  refine ⟨_, ⟨a', b', c', ha', hb', hc', rfl⟩, ?_⟩
  obtain ⟨b₀, hb₀, ⟨H₁⟩, -⟩ := hb'
  have hbb : (HomotopyCategory.quotient _ _).map b ≫ (HomotopyCategory.quotient _ _).map b' =
      𝟙 _ := by
    rw [Canon.ClarkMorrisonWalker.quotient_map_eq_of_isDisorientedMoveMap m hS hS' hl₁ hl₂
      hkeep hb hb₀, ← Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ H₁,
      CategoryTheory.Functor.map_id]
  have hFG := Canon.ClarkMorrisonWalker.quotient_map_reversed_comp
    (Canon.ClarkMorrisonWalker.relabelMap_comp_inverse pre ha hc')
    (Canon.ClarkMorrisonWalker.relabelMap_comp_inverse post hc₀ ha') hbb
  have hr : (HomotopyCategory.quotient _ _).map e.inv ≫ (HomotopyCategory.quotient _ _).map
      (Diagram.PD.readChainMap (ω := gaussianI)
        (o := Y.toCode.2) (o' := X.toCode.2) (a' ≫ b' ≫ c')) = 𝟙 _ :=
    (congrArg (· ≫ _) hq).trans
      ((congrArg₂ (· ≫ ·) (Diagram.PD.readClass_quotient_map _).symm
        (Diagram.PD.readClass_quotient_map _).symm).trans
      ((Diagram.PD.readClass_comp _ _).symm.trans
        ((congrArg (Diagram.PD.readClass (ω := gaussianI)) hFG).trans Diagram.PD.readClass_id)))
  rw [← Category.comp_id ((HomotopyCategory.quotient _ _).map e.hom), ← hr, ← Category.assoc,
    ← Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ e.homotopyHomInvId,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- **A move read backwards reads the inverse step.** -/
theorem hasStepReading_reversed {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y}
    {σ' : MovieStep Y X}
    (hu : ∀ (S S' : Canon.LinkDiagram) (pre : X.linkCode.Relabelling S)
      (m : ReidemeisterMove S S') (post : S'.Relabelling Y.linkCode),
      DressedStep.Underlies ⟨S, S', pre, .move m, post⟩ σ.toKnot →
        (DressedStep.reversed m pre post).Underlies σ'.toKnot)
    (hinv : ∀ φ : recordComplex GaussianInt gaussianI Y ⟶
        recordComplex GaussianInt gaussianI X,
      IsStepMap σ' φ ↔ ∃ e : HomotopyEquiv (recordComplex GaussianInt gaussianI Y)
        (recordComplex GaussianInt gaussianI X), e.hom = φ ∧ IsStepMap σ e.inv)
    (h : HasMoveStepReading σ) : HasStepReading σ' := by
  intro hY hX
  obtain ⟨S, S', pre, m, post, hμu, ho, hc, hmk, hall⟩ := h hX hY
  refine ⟨DressedStep.reversed m pre post, hu S S' pre m post hμu, ?_,
    DressedStep.compat_reversed m pre post hc, ?_, ?_⟩
  · cases m <;> exact ho
  · rintro _ ⟨a', b', c', ha', ⟨b, hb, ⟨H₁⟩, ⟨H₂⟩⟩, hc', rfl⟩
    obtain ⟨a, ha, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel pre
      (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
        Canon.ClarkMorrisonWalker.gaussianUnitI _)
      (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
        Canon.ClarkMorrisonWalker.gaussianUnitI _)
    obtain ⟨c, hc, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel post
      (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
        Canon.ClarkMorrisonWalker.gaussianUnitI _)
      (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
        Canon.ClarkMorrisonWalker.gaussianUnitI _)
    have hac : a ≫ c' = 𝟙 _ := Canon.ClarkMorrisonWalker.relabelMap_comp_inverse pre ha hc'
    have hca : c ≫ a' = 𝟙 _ := Canon.ClarkMorrisonWalker.relabelMap_comp_inverse post hc ha'
    have hac' : a' ≫ c = 𝟙 _ := Canon.ClarkMorrisonWalker.relabelMap_comp_inverse post.inverse
      ha' (by rw [post.inverse_inverse]; exact hc)
    have hca' : c' ≫ a = 𝟙 _ := Canon.ClarkMorrisonWalker.relabelMap_comp_inverse pre.inverse
      hc' (by rw [pre.inverse_inverse]; exact ha)
    have hbb := (Functor.map_comp _ b b').symm.trans
      ((HomotopyCategory.eq_of_homotopy _ _ H₁).trans ((HomotopyCategory.quotient _ _).map_id _))
    have hbb' := (Functor.map_comp _ b' b).symm.trans
      ((HomotopyCategory.eq_of_homotopy _ _ H₂).trans ((HomotopyCategory.quotient _ _).map_id _))
    have hFG := Canon.ClarkMorrisonWalker.quotient_map_reversed_comp hac hca hbb
    have hGF := Canon.ClarkMorrisonWalker.quotient_map_reversed_comp hac' hca' hbb'
    refine (hinv _).2 ⟨⟨_, Diagram.PD.readChainMap (ω := gaussianI)
      (o := X.toCode.2) (o' := Y.toCode.2) (a ≫ b ≫ c), ?_, ?_⟩, rfl,
      hmk _ ⟨a, b, c, ha, hb, hc, rfl⟩⟩
    · exact (Homotopy.ofEq (Diagram.PD.readChainMap_comp _ _).symm).trans
        ((Diagram.PD.readHomotopy (ω := gaussianI) (HomotopyCategory.homotopyOfEq _ _
          ((Functor.map_comp _ _ _).trans (hGF.trans
            ((HomotopyCategory.quotient _ _).map_id _).symm)))).trans
          (Homotopy.ofEq Diagram.PD.readChainMap_id))
    · exact (Homotopy.ofEq (Diagram.PD.readChainMap_comp _ _).symm).trans
        ((Diagram.PD.readHomotopy (ω := gaussianI) (HomotopyCategory.homotopyOfEq _ _
          ((Functor.map_comp _ _ _).trans (hFG.trans
            ((HomotopyCategory.quotient _ _).map_id _).symm)))).trans
          (Homotopy.ofEq Diagram.PD.readChainMap_id))
  · intro φ hφ
    obtain ⟨e, rfl, he⟩ := (hinv φ).1 hφ
    exact exists_isReadMap_reversed hX hY ho hc e (hall e.inv he)

variable {d : ℕ} {ss : Fin d → List Bool}

section Kink

open BarNatan.OrientedTangleDiagram (kink strand)

variable {b a : Bool}
  (D : BarNatan.OrientedPlanarArcCode (Fin (d + 1)) (BarNatan.withActiveString [a, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (BarNatan.withActive (strand a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (BarNatan.withActive (strand a) T))) ≃
    D.SeamLoop (BarNatan.withActive (strand a) T))
  (hJ : D.IsRegionGluing (BarNatan.withActive (strand a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (BarNatan.withActive (kink b a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (BarNatan.withActive (kink b a) T))) ≃
    D.SeamLoop (BarNatan.withActive (kink b a) T))
  (hJ' : D.IsRegionGluing (BarNatan.withActive (kink b a) T) J')

/-- **Taking a curl out is read by first moves undone, if putting it in is read by first moves.** -/
theorem hasStepReading_r1
    (h : HasMoveStepReading (MovieStep.act D (.r1Inv b a) T J ν hJ J' ν' hJ')) :
    HasStepReading (MovieStep.act D (.r1 b a) T J' ν' hJ' J ν hJ) :=
  hasStepReading_reversed
    (fun _ _ _ _ _ hμ => DressedStep.underlies_reversed (D.underlies_kinkStep T J ν hJ J' ν' hJ')
      (D.underlies_unkinkStep T J ν hJ J' ν' hJ')
      (DressedStep.stepRel_unmove_eq_swap _ _ _)
      rfl hμ)
    (fun _ =>
      ⟨fun ⟨hω, e, he, ha⟩ => ⟨e, he, hω, ha⟩, fun ⟨e, he, hω, ha⟩ => ⟨hω, e, he, ha⟩⟩) h

end Kink

section Bigon

open BarNatan.OrientedTangleDiagram (bigon parallel)

variable {a c : Bool}
  (D : BarNatan.OrientedPlanarArcCode (Fin (d + 1))
    (BarNatan.withActiveString [a, c, !c, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (BarNatan.withActive (parallel a c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (BarNatan.withActive (parallel a c) T))) ≃
    D.SeamLoop (BarNatan.withActive (parallel a c) T))
  (hJ : D.IsRegionGluing (BarNatan.withActive (parallel a c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (BarNatan.withActive (bigon a c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (BarNatan.withActive (bigon a c) T))) ≃
    D.SeamLoop (BarNatan.withActive (bigon a c) T))
  (hJ' : D.IsRegionGluing (BarNatan.withActive (bigon a c) T) J')

/-- **Removing a bigon is read by second moves undone, if creating it is read by second moves.** -/
theorem hasStepReading_r2
    (h : HasMoveStepReading (MovieStep.act D (.r2Inv a c) T J ν hJ J' ν' hJ')) :
    HasStepReading (MovieStep.act D (.r2 a c) T J' ν' hJ' J ν hJ) :=
  hasStepReading_reversed
    (fun _ _ _ _ _ hμ => DressedStep.underlies_reversed
      (D.underlies_bigonReadingInv T J ν hJ J' ν' hJ')
      (D.underlies_bigonReading T J ν hJ J' ν' hJ')
      (DressedStep.stepRel_unmove_eq_swap _ _ _)
      rfl hμ)
    (fun _ =>
      ⟨fun ⟨hω, e, he, ha⟩ => ⟨e, he, hω, ha⟩, fun ⟨e, he, hω, ha⟩ => ⟨hω, e, he, ha⟩⟩) h

end Bigon

section Triangle

open BarNatan.OrientedTangleDiagram (triangle triangle')

variable {p : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : BarNatan.OrientedPlanarArcCode (Fin (d + 1))
    (BarNatan.withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (BarNatan.withActive (triangle p a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (BarNatan.withActive (triangle p a b c) T))) ≃
    D.SeamLoop (BarNatan.withActive (triangle p a b c) T))
  (hJ : D.IsRegionGluing (BarNatan.withActive (triangle p a b c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (BarNatan.withActive (triangle' p a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (BarNatan.withActive (triangle' p a b c) T))) ≃
    D.SeamLoop (BarNatan.withActive (triangle' p a b c) T))
  (hJ' : D.IsRegionGluing (BarNatan.withActive (triangle' p a b c) T) J')

/-- **The inverse of a third move is read by third moves undone, if the move is read by third
moves.** -/
theorem hasStepReading_r3Inv
    (h : HasMoveStepReading (MovieStep.thirdStep D T J ν hJ J' ν' hJ')) :
    HasStepReading (MovieStep.thirdStepInv D T J ν hJ J' ν' hJ') :=
  hasStepReading_reversed
    (fun _ _ pre M post hu => MovieStep.underlies_thirdStepInv D T J ν hJ J' ν' hJ' hu hu.1
      (DressedStep.reversed_stepRel M pre post))
    (fun _ => ⟨fun ⟨hω, e, he, hφ⟩ => ⟨e, he, hω, hφ⟩, fun ⟨e, he, hω, hφ⟩ => ⟨hω, e, he, hφ⟩⟩) h

end Triangle

end ClarkMorrisonWalker

end
