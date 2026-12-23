import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.DerivedGeometry.Postnikov.LevelHomology
import Canon.Lemmas.DerivedGeometry.Postnikov.LevelUnits
import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.InfinityCat.AtlasApex
import Canon.Lemmas.InfinityCat.AtlasEdges
import Canon.Lemmas.InfinityCat.CospanLifts

/-!
# Postnikov cospans and towers in the image of an atlas

Let `p : E ⟶ W` be a left fibration of left fibrations over animated algebras with `E` trivial.
A point over the source of a map with a retraction, or of a map bijective on homology, is in the
image of `p` when its transport is, and when points of `E ×_W E` lift backwards along maps
bijective on `H₀` a cospan of image points lifts to `E`.  If `W` is moreover local along the
squares of the stages, a diagram on a Postnikov tower is in the image as soon as its value at the
stage `0` is.

## Main results

* `DerivedGeometry.mem_range_of_retraction`, `DerivedGeometry.mem_range_of_isHomologyBijective`:
  detection along an edge.
* `DerivedGeometry.exists_lift_cospanDiagram`: lifting of cospans.
* `DerivedGeometry.mem_range_postnikovStep`: one step of the tower.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization
open SSet (leftFibrations Edge)

noncomputable section

/-- The image of a left fibration is closed under targets of edges. -/
theorem SSet.leftFibrations.range_edge {E W : SSet.{u}} {p : E ⟶ W} (hp : leftFibrations p)
    {x y : W _⦋0⦌} (d : Edge x y) (hx : x ∈ Set.range (p.app (op ⦋0⦌))) :
    y ∈ Set.range (p.app (op ⦋0⦌)) := by
  obtain ⟨e, rfl⟩ := hx
  obtain ⟨e', -, he'⟩ := hp.exists_lift_edge e d.edge d.src_eq
  exact ⟨E.δ 0 e', (SSet.δ_naturality_apply p 0 e').trans
    ((congrArg (W.δ 0) he').trans d.tgt_eq)⟩

namespace DerivedGeometry

open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The edge of animated algebras of a map of algebras. -/
abbrev resolutionEdge {P P' : CommDGAlgCat.{u} k} (f : P ⟶ P') :
    Edge (resolvedPoint P) (resolvedPoint P') :=
  (algebraEdge (R := resolvedAlgebra P) (S := resolvedAlgebra P') (resolutionMap f)).map
    (toAnimated k)

/-- The edges of a resolved diagram are those of its maps. -/
theorem resolvedDiagram_edge {J : Type} [SmallCategory J] (D : J ⥤ CommDGAlgCat.{u} k) {i j : J}
    (g : i ⟶ j) :
    (resolvedDiagram D).app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map g)) =
      (resolutionEdge (D.map g)).edge :=
  congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
    (ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm))

/-- Composites of maps give triangles of animated algebras. -/
theorem nonempty_compStruct_resolutionEdge {P P' P'' : CommDGAlgCat.{u} k} (f : P ⟶ P')
    (g : P' ⟶ P'') {h : P ⟶ P''} (e : f ≫ g = h) :
    Nonempty (Edge.CompStruct (resolutionEdge f) (resolutionEdge g) (resolutionEdge h)) := by
  subst e
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff
    (algebraMapHom (R := resolvedAlgebra P) (S := resolvedAlgebra P') (resolutionMap f))
    (algebraMapHom (R := resolvedAlgebra P') (S := resolvedAlgebra P'') (resolutionMap g))
    (algebraMapHom (R := resolvedAlgebra P) (S := resolvedAlgebra P'')
      (resolutionMap (f ≫ g)))).2 ((resolveFunctor (k := k)).map_comp f g).symm
  exact ⟨(c.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)).map (toAnimated k)⟩

/-- The identity gives the identity edge. -/
theorem resolutionEdge_id (P : CommDGAlgCat.{u} k) :
    resolutionEdge (𝟙 P) = Edge.id (resolvedPoint P) := by
  have h : algebraMapHom (R := resolvedAlgebra P) (S := resolvedAlgebra P) (resolutionMap (𝟙 P)) =
      𝟙 (resolvedAlgebra P) := (resolveFunctor (k := k)).map_id P
  let R : (semifreeAlgebras k).Obj := resolvedAlgebra P
  refine ((congrArg (fun g => ((nerve.edgeMk (g : R ⟶ R)).map
    (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)).map (toAnimated k)) h).trans ?_ :)
  exact (congrArg (fun e => (SSet.Edge.map e
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)).map (toAnimated k))
    (nerve.edgeMk_id R)).trans
    ((congrArg (fun e => SSet.Edge.map e (toAnimated k)) (Edge.map_id _ _)).trans (Edge.map_id _ _))

/-- A map of connective algebras bijective on homology has an invertible edge. -/
theorem isInvertibleEdge_resolutionEdge {P P' : CommDGAlgCat.{u} k} (hP : ∀ i < 0, P.obj.deg i = ⊥)
    (hP' : ∀ i < 0, P'.obj.deg i = ⊥) {f : P ⟶ P'} (hf : IsHomologyBijective f) :
    InfinityCat.IsInvertibleEdge (resolutionEdge f) := by
  exact InfinityCat.IsInvertibleEdge.map (IsHomologyBijective.isInvertibleEdge_algebraEdge
    (R := resolvedAlgebra P) (S := resolvedAlgebra P')
    (isHomologyBijective_resolutionMap hP hP' hf)) (toAnimated k)

variable {E W : Over (animatedAlgebras k : SSet.{u + 1})} (p : E ⟶ W)

/-- A point whose transport along a map with a retraction is in the image is in the image. -/
theorem mem_range_of_retraction (hW : leftFibrations W.hom) (hp : leftFibrations p.left)
    {P P' : CommDGAlgCat.{u} k} {f : P ⟶ P'} {r : P' ⟶ P} (hr : f ≫ r = 𝟙 P)
    {x y : W.left _⦋0⦌} (d : Edge x y) (hd : W.hom.app _ d.edge = (resolutionEdge f).edge)
    (hy : y ∈ Set.range (p.left.app (op ⦋0⦌))) : x ∈ Set.range (p.left.app (op ⦋0⦌)) := by
  have hx : W.hom.app _ x = resolvedPoint P := by
    rw [← d.src_eq, SSet.δ_naturality_apply, hd, (resolutionEdge f).src_eq]
  have hy' : W.hom.app _ y = resolvedPoint P' := by
    rw [← d.tgt_eq, SSet.δ_naturality_apply, hd, (resolutionEdge f).tgt_eq]
  obtain ⟨s⟩ := nonempty_compStruct_resolutionEdge f r hr
  have hid : (resolutionEdge (𝟙 P)).edge = (Edge.id (W.hom.app _ x)).edge := by
    rw [resolutionEdge_id, hx]
  obtain ⟨g, -, -⟩ := hW.exists_left_inverse_over d
    (g := Edge.mk (resolutionEdge r).edge ((resolutionEdge r).src_eq.trans hy'.symm)
      ((resolutionEdge r).tgt_eq.trans hx.symm))
    (Edge.CompStruct.mk s.simplex (s.d₂.trans hd.symm) s.d₀ (s.d₁.trans hid))
  exact hp.range_edge g hy

/-- A point whose transport along a map bijective on homology is in the image is in the image. -/
theorem mem_range_of_isHomologyBijective (hW : leftFibrations W.hom) (hp : leftFibrations p.left)
    {P P' : CommDGAlgCat.{u} k} (hP : ∀ i < 0, P.obj.deg i = ⊥) (hP' : ∀ i < 0, P'.obj.deg i = ⊥)
    {f : P ⟶ P'} (hf : IsHomologyBijective f) {x y : W.left _⦋0⦌} (d : Edge x y)
    (hd : W.hom.app _ d.edge = (resolutionEdge f).edge)
    (hy : y ∈ Set.range (p.left.app (op ⦋0⦌))) : x ∈ Set.range (p.left.app (op ⦋0⦌)) := by
  have := animatedAlgebras.quasicategory k
  have := hW.innerFibration
  have : SSet.Quasicategory W.left := SSet.quasicategory_of_innerFibration W.hom
  have h : W.left.IsInvertibleEdge d.edge := hW.isInvertibleEdge_of_map (by
    rw [hd]
    exact (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_resolutionEdge hP hP' hf))
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge d).2 h).nonempty_invStruct
  exact hp.range_edge I.inv hy

/-- If a point's transport along a composite `a ≫ c`, with `c` bijective on homology, is in the
image, so is its transport along `a`. -/
theorem mem_range_of_factor (hW : leftFibrations W.hom) (hp : leftFibrations p.left)
    {P P' P'' : CommDGAlgCat.{u} k} (hP' : ∀ i < 0, P'.obj.deg i = ⊥)
    (hP'' : ∀ i < 0, P''.obj.deg i = ⊥) {a : P ⟶ P'} {c : P' ⟶ P''} {h : P ⟶ P''}
    (hac : a ≫ c = h) (hc : IsHomologyBijective c) {x w z : W.left _⦋0⦌} (el : Edge x w)
    (hel : W.hom.app _ el.edge = (resolutionEdge a).edge) (d : Edge x z)
    (hd : W.hom.app _ d.edge = (resolutionEdge h).edge)
    (hz : z ∈ Set.range (p.left.app (op ⦋0⦌))) : w ∈ Set.range (p.left.app (op ⦋0⦌)) := by
  obtain ⟨c', hc'₁, hc'⟩ := hW.exists_lift_edge w (resolutionEdge c).edge
    ((resolutionEdge c).src_eq.trans (by
      rw [← el.tgt_eq, SSet.δ_naturality_apply, hel, (resolutionEdge a).tgt_eq]))
  let ec : Edge w (W.left.δ 0 c') := Edge.mk c' hc'₁ rfl
  obtain ⟨s⟩ := nonempty_compStruct_resolutionEdge a c hac
  let b : Edge (W.hom.app _ x) (W.hom.app _ (W.left.δ 0 c')) :=
    Edge.mk (resolutionEdge h).edge
      (by rw [← hd, ← SSet.δ_naturality_apply, d.src_eq])
      (by rw [SSet.δ_naturality_apply, hc', (resolutionEdge _).tgt_eq, (resolutionEdge c).tgt_eq])
  obtain ⟨e'', he'', -⟩ := hW.exists_composite el ec (b := b)
    (Edge.CompStruct.mk s.simplex (s.d₂.trans hel.symm) (s.d₀.trans hc'.symm) s.d₁)
  obtain ⟨s'⟩ := nonempty_compStruct_resolutionEdge h (𝟙 _) (Category.comp_id _)
  have hz' : W.hom.app _ z = resolvedPoint P'' := by
    rw [← d.tgt_eq, SSet.δ_naturality_apply, hd, (resolutionEdge _).tgt_eq]
  have hc₀ : W.hom.app _ (W.left.δ 0 c') = resolvedPoint P'' := by
    rw [SSet.δ_naturality_apply, hc', (resolutionEdge c).tgt_eq]
  obtain ⟨g, -, -⟩ := hW.exists_comparison d e''
    (b := Edge.mk (resolutionEdge (𝟙 P'')).edge
      ((resolutionEdge _).src_eq.trans hz'.symm) ((resolutionEdge _).tgt_eq.trans hc₀.symm))
    (Edge.CompStruct.mk s'.simplex (s'.d₂.trans hd.symm) s'.d₀ (s'.d₁.trans he''.symm))
  exact mem_range_of_isHomologyBijective p hW hp hP' hP'' hc ec hc' (hp.range_edge g hz)

/-- The self-intersection of the atlas lifts backwards along maps bijective on `H₀`. -/
def HasBackLifts : Prop :=
  ∀ {P P' : CommDGAlgCat.{u} k}, (∀ i < 0, P.obj.deg i = ⊥) → (∀ i < 0, P'.obj.deg i = ⊥) →
    ∀ {f : P ⟶ P'}, Function.Bijective (CommDGAlgCat.homologyZeroMap f) →
      ∀ r : (pullback p.left p.left) _⦋0⦌,
        (pullback.snd p.left p.left ≫ p.left ≫ W.hom).app _ r = resolvedPoint P' →
          ∃ d : (pullback p.left p.left) _⦋1⦌, (pullback p.left p.left).δ 0 d = r ∧
            (pullback.snd p.left p.left ≫ p.left ≫ W.hom).app _ d = (resolutionEdge f).edge

variable {p}

/-- An edge over a map bijective on `H₀` with source in the image lifts with any given end. -/
theorem HasBackLifts.exists_edge_to (hback : HasBackLifts p) (hW : leftFibrations W.hom)
    (hp : leftFibrations p.left)
    (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom) {P P' : CommDGAlgCat.{u} k}
    (hP : ∀ i < 0, P.obj.deg i = ⊥) (hP' : ∀ i < 0, P'.obj.deg i = ⊥) {f : P ⟶ P'}
    (hf : Function.Bijective (CommDGAlgCat.homologyZeroMap f)) (b : W.left _⦋1⦌)
    (hb : W.hom.app _ b = (resolutionEdge f).edge)
    (hb₁ : W.left.δ 1 b ∈ Set.range (p.left.app (op ⦋0⦌))) (e : E.left _⦋0⦌)
    (he : p.left.app _ e = W.left.δ 0 b) :
    ∃ d : E.left _⦋1⦌, E.left.δ 0 d = e ∧ p.left.app _ d = b := by
  have := animatedAlgebras.quasicategory k
  refine hW.exists_edge_to_of_backLift hp (by rwa [Over.w p]) b hb₁ e he fun r hr => ?_
  obtain ⟨d, hd, hd'⟩ := hback hP hP' hf r
    (hr.trans (by rw [SSet.δ_naturality_apply, hb, (resolutionEdge f).tgt_eq]))
  exact ⟨d, hd, hd'.trans hb.symm⟩

/-- **A cospan of points in the image lifts.** -/
theorem exists_lift_cospanDiagram (hback : HasBackLifts p) (hW : leftFibrations W.hom)
    (hp : leftFibrations p.left)
    (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom)
    (D : WalkingCospan ⥤ CommDGAlgCat.{u} k) (hD : ∀ j, ∀ i < 0, (D.obj j).obj.deg i = ⊥)
    (hr : Function.Bijective (CommDGAlgCat.homologyZeroMap (D.map WalkingCospan.Hom.inr)))
    (y : Over.mk (resolvedDiagram D) ⟶ W)
    (hy : ∀ j, y.left.app _ j ∈ Set.range (p.left.app (op ⦋0⦌))) : ∃ e, e ≫ p = y := by
  let bl := y.left.app _ (cospanInl.{u + 1})
  let br := y.left.app _ (cospanInr.{u + 1})
  have hbr : W.hom.app _ br = (resolutionEdge (D.map WalkingCospan.Hom.inr)).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w y) _) _).trans
      (resolvedDiagram_edge D _)
  obtain ⟨el, hel⟩ : W.left.δ 1 bl ∈ Set.range (p.left.app (op ⦋0⦌)) := by
    rw [← SSet.δ_naturality_apply]
    exact hy _
  obtain ⟨dl, -, hdl⟩ := hp.exists_lift_edge el bl hel.symm
  obtain ⟨dr, hdr₀, hdr⟩ := hback.exists_edge_to hW hp hE (hD WalkingCospan.right)
    (hD WalkingCospan.one) hr br hbr
    (by rw [← SSet.δ_naturality_apply]; exact hy _) (E.left.δ 0 dl)
    (by
      rw [SSet.δ_naturality_apply, hdl]
      exact (SSet.δ_naturality_apply y.left 0 _).symm.trans
        ((congrArg (y.left.app _)
          ((nerve.edgeMk (AsSmall.up.map WalkingCospan.Hom.inl)).tgt_eq.trans
          (nerve.edgeMk (AsSmall.up.map WalkingCospan.Hom.inr)).tgt_eq.symm)).trans
          (SSet.δ_naturality_apply y.left 0 _)))
  obtain ⟨F, hF, -, -⟩ := exists_lift_cospan p.left y.left dl dr hdl hdr hdr₀.symm
  exact ⟨Over.homMk F (by rw [← Over.w p, ← Category.assoc, hF]; exact Over.w y),
    Over.OverMorphism.ext hF⟩

omit [Algebra ℚ k] in
/-- The bottom of a square of a stage is bijective on `H₀`. -/
theorem bijective_homologyZeroMap_bottom {S₀ : StrictSemifree k} (S : Under S₀) (n : ℕ) :
    Function.Bijective
      (CommDGAlgCat.homologyZeroMap (postnikovSquareZero S.right.deg_eq_bot n).bottom) := by
  let η := levelUnit (squareUnit S₀ n)
  let D := coneFunctor (postnikovSquareZero S.right.deg_eq_bot n).squareCone
  have e : (η (WithInitial.of WalkingCospan.right)).app S ≫
      D.map (WithInitial.incl.map WalkingCospan.Hom.inr) =
      (η (WithInitial.of WalkingCospan.one)).app S := by
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact ((D.map_comp (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right))
      (WithInitial.incl.map WalkingCospan.Hom.inr)).symm.trans
      (congrArg D.map (WithInitial.starInitial.hom_ext _
        (WithInitial.starInitial.to (WithInitial.of WalkingCospan.one)))) :)
  refine CommDGAlgCat.bijective_homologyZeroMap_of_comp
    ((η (WithInitial.of WalkingCospan.right)).app S) _
    (bijective_squareUnit S₀ n (WithInitial.of WalkingCospan.right) S) ?_
  exact (congrArg (fun g => Function.Bijective (CommDGAlgCat.homologyZeroMap g)) e).mpr
    (bijective_squareUnit S₀ n (WithInitial.of WalkingCospan.one) S)

/-- **Points over the apex of a square.** When `W` is local along the square of `Q`, a point over
the apex is in the image when its transport along a composite through the cover with a map
bijective on homology is. -/
theorem mem_range_apex_of_square (hback : HasBackLifts p) (hW : leftFibrations W.hom)
    (hp : leftFibrations p.left)
    (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom) {A P'' : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hP'' : ∀ i < 0, P''.obj.deg i = ⊥) (Q : SquareZeroIdeals A)
    (hbot : Function.Bijective (CommDGAlgCat.homologyZeroMap Q.bottom))
    (hloc : SSet.IsLocalAlong (coneInclusion Q.squareCone) W)
    {c : Q.cover ⟶ P''} {h : A ⟶ P''} (hac : Q.incl ≫ c = h) (hc : IsHomologyBijective c)
    {x z : W.left _⦋0⦌} (d : Edge x z) (hd : W.hom.app _ d.edge = (resolutionEdge h).edge)
    (hz : z ∈ Set.range (p.left.app (op ⦋0⦌))) : x ∈ Set.range (p.left.app (op ⦋0⦌)) := by
  let D := coneFunctor Q.squareCone
  let ψ := resolvedDiagram D
  let t : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))) _⦋0⦌ :=
    ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)
  have := mono_coneInclusion Q.squareCone
  have hx : W.hom.app _ x = ψ.app _ t := by
    rw [← d.src_eq, SSet.δ_naturality_apply, hd, (resolutionEdge _).src_eq]
    exact (resolvedDiagram_app D WithInitial.star).symm
  -- extend the point over the square
  have := leftAnodyne_const_asSmall.{u + 1} (J := WithInitial WalkingCospan)
    WithInitial.starInitial _ hW
  have sq : CommSq (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ W.left) (SSet.const t) W.hom ψ :=
    ⟨by rw [SSet.const_comp, SSet.const_comp, hx]⟩
  let ξ : Over.mk ψ ⟶ W := Over.homMk sq.lift sq.fac_right
  have hξt : ξ.left.app _ t = x := by
    have h := congrArg SSet.yonedaEquiv sq.fac_left
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    exact h
  let val : WithInitial WalkingCospan → W.left _⦋0⦌ := fun j =>
    ξ.left.app _ (ComposableArrows.mk₀ (AsSmall.up.obj j))
  have hedge : ∀ {i j : WithInitial WalkingCospan} (g : i ⟶ j), ∃ e : Edge (val i) (val j),
      W.hom.app _ e.edge = (resolutionEdge (D.map g)).edge := fun {i j} g =>
    ⟨(nerve.edgeMk (AsSmall.up.map g)).map ξ.left,
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ξ) _) _).trans
        (resolvedDiagram_edge D g)⟩
  obtain ⟨el, hel⟩ := hedge (WithInitial.starInitial.to (WithInitial.of WalkingCospan.left))
  -- the value over the cover is in the image
  have hl : val (WithInitial.of WalkingCospan.left) ∈ Set.range (p.left.app (op ⦋0⦌)) :=
    mem_range_of_factor p hW hp (Q.cover_connective hA) hP'' (a := Q.incl) hac hc
      (Edge.mk el.edge (el.src_eq.trans hξt) el.tgt_eq) hel d hd hz
  -- so are all values on the cospan
  obtain ⟨e₁, -⟩ := hedge (WithInitial.incl.map (WalkingCospan.Hom.inl))
  have ho : val (WithInitial.of WalkingCospan.one) ∈ Set.range (p.left.app (op ⦋0⦌)) :=
    hp.range_edge e₁ hl
  obtain ⟨e₂, he₂⟩ := hedge (WithInitial.incl.map (WalkingCospan.Hom.inr))
  have hrt : val (WithInitial.of WalkingCospan.right) ∈ Set.range (p.left.app (op ⦋0⦌)) :=
    mem_range_of_retraction p hW hp Q.bottom_baseRetraction e₂ he₂ ho
  let i := coneInclusion Q.squareCone
  have hD : resolvedDiagram (cospan Q.toBase Q.bottom) =
      nerveMap (shapeIncl.{u} WalkingCospan) ≫ ψ := rfl
  let y : Over.mk (resolvedDiagram (cospan Q.toBase Q.bottom)) ⟶ W :=
    Over.homMk (i.left ≫ ξ.left) ((Category.assoc _ _ _).trans
      ((congrArg (i.left ≫ ·) (Over.w ξ)).trans hD.symm))
  have hconn : ∀ j, ∀ i < 0, ((cospan Q.toBase Q.bottom).obj j).obj.deg i = ⊥ := fun j =>
    match j with
    | WalkingCospan.left => Q.cover_connective hA
    | WalkingCospan.right => commQuotient_connective _ hA
    | WalkingCospan.one => commQuotient_connective _ (Q.cover_connective hA)
  obtain ⟨e, he⟩ := exists_lift_cospanDiagram hback hW hp hE _
    hconn hbot y fun v => by
      obtain ⟨⟨j⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
      show ξ.left.app _ (i.left.app _ _) ∈ _
      rw [show i.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up j)) =
        ComposableArrows.mk₀ (AsSmall.up.obj (WithInitial.of j)) from ComposableArrows.ext₀ rfl]
      match j with
      | WalkingCospan.left => exact hl
      | WalkingCospan.right => exact hrt
      | WalkingCospan.one => exact ho
  rw [← hξt]
  exact mem_range_of_restricts ((SSet.isLocalAlong_iff_restricts i hW).1 hloc) p hp hE ξ
    (Over.homMk e.left ((Over.w e).trans hD)) (Over.OverMorphism.ext
      (show e.left ≫ p.left = _ from (congrArg CommaMorphism.left he))) t

/-- **One step of the tower.** A point over `τₙ₊₁ A` whose transport to `τₙ A` is in the image is
in the image, when `W` is local along the square of the step. -/
theorem mem_range_postnikovStep (hback : HasBackLifts p) (hW : leftFibrations W.hom)
    (hp : leftFibrations p.left)
    (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom) {S₀ : StrictSemifree k}
    (S : Under S₀) (n : ℕ)
    (hloc : SSet.IsLocalAlong (coneInclusion (postnikovSquareZero S.right.deg_eq_bot n).squareCone)
      W)
    {x z : W.left _⦋0⦌} (d : Edge x z)
    (hd : W.hom.app _ d.edge = (resolutionEdge (postnikovStep S.right.deg_eq_bot n)).edge)
    (hz : z ∈ Set.range (p.left.app (op ⦋0⦌))) : x ∈ Set.range (p.left.app (op ⦋0⦌)) :=
  mem_range_apex_of_square hback hW hp hE
    (fun i hi => postnikov_connective S.right.deg_eq_bot (n + 1) i hi)
    (fun i hi => postnikov_connective S.right.deg_eq_bot n i hi) _
    (bijective_homologyZeroMap_bottom S n) hloc
    (by rw [SquareZeroIdeals.incl_toQuot_assoc, commQuotientMap_postnikovForget])
    (isHomologyBijective_toQuot_forget S.right.deg_eq_bot n) d hd hz

end DerivedGeometry

end
