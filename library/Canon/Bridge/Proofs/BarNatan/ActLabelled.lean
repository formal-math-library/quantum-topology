/-
Entries in a hole as labelled surfaces, and the handle over a loop of the hole.
-/
import Canon.Bridge.Proofs.BarNatan.ActSurface
import Canon.Bridge.Proofs.BarNatan.LabelledSurface

/-!
# Labelled surfaces in a diagram

An entry in the hole `0` whose glued surface has the classes and genera of a labelling of the
circles is that labelled surface on the codes.  A loop of the hole alone on its component keeps
the genus it has in the hole.

## Main results

* `BarNatan.ArcDiagram.genus_map_holeLoop`: the genus over an isolated loop of a hole;
* `BarNatan.OrientedTangleDiagram.codeEntry_homMk_eq_labelledSurface`;
* `BarNatan.OrientedPlanarArcCode.codeEntry_actCob_eq_labelledSurface`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BarNatan

open CategoryTheory

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} (D : ArcDiagram ι ks 0)
  {O O' : ∀ i, Smoothing (ks i)} (C : ∀ i, Cobordism (O i) (O' i))

/-- The genus over a loop of a hole that is alone on its component in the hole and in the glued
surface. -/
theorem genus_map_holeLoop (hD : D.IsDrawable) (i₀ : ι) (l : (O i₀).Loop ⊕ (O' i₀).Loop)
    (h₀ : ∀ p, (C i₀).rel.r (Sum.inr l) p → p = Sum.inr l)
    (h : ∀ y, (D.map C).rel.r (D.holeLoop i₀ (Sum.inr l)) y → y = D.holeLoop i₀ (Sum.inr l)) :
    (D.map C).genus (D.holeLoop i₀ (Sum.inr l)) = (C i₀).genus (Sum.inr l) := by
  classical
  obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (O i).even
  have hw := D.weight_map t ht (hD.smoothing_pair O) (hD.smoothing_pair O') C
    (D.holeLoop i₀ (Sum.inr l))
  have hone : ∀ {k : ℕ} {S S' : Smoothing k} (E : Cobordism S S') (u : S.Loop ⊕ S'.Loop),
      (∀ p, E.rel.r (Sum.inr u) p → p = Sum.inr u) → E.cls (Sum.inr u) = {Sum.inr u} :=
    fun E u hu => Finset.ext fun p => by
      rw [E.mem_cls, Finset.mem_singleton]
      exact ⟨hu p, fun e => e ▸ E.rel.refl _⟩
  have hport : ∀ {k : ℕ} (S S' : Smoothing k) (g : ℕ) (u : S.Loop ⊕ S'.Loop),
      partWeight S S' g {Sum.inr u} = 1 - 2 * (g : ℤ) := fun S S' g u => by
    unfold partWeight circleCount pointCount
    rw [Finset.filter_eq_empty_iff.2 fun i _ e => Sum.inl_ne_inr (Finset.mem_singleton.1 e),
      show (Finset.univ.filter fun v : S.Loop ⊕ S'.Loop => Sum.inr v ∈
        ({Sum.inr u} : Finset (Port S S'))) = {u} from by ext; simp]
    simp
    ring
  unfold Cobordism.weight mapWeight at hw
  have hK : ∀ i p, D.holePort O O' i p ∈
      D.mapCls C (D.outPort O O' (D.holeLoop i₀ (Sum.inr l))) →
      D.holeLoop i p = D.holeLoop i₀ (Sum.inr l) := by
    intro i p hp
    rw [D.mem_mapCls C] at hp
    refine h _ ((D.mapGlue C).trans hp ?_)
    exact D.mapGlue_vertexPort C (D.holePort O O' i p)
  have hcase : ∀ i p, D.holeLoop i p = D.holeLoop (O := O) (O' := O') i₀ (Sum.inr l) →
      ∃ e : i = i₀, (e ▸ p) = Sum.inr l := by
    intro i p e
    rcases p with q | p | p <;> rcases l with l | l
    all_goals first
      | cases e; done
      | (have h1 := Sum.inl_injective (Sum.inr_injective (Sum.inl_injective (Sum.inr_injective e)))
         obtain rfl : i = i₀ := congrArg Sigma.fst h1
         exact ⟨rfl, congrArg (fun l => Sum.inr (Sum.inl l)) (eq_of_heq (Sigma.mk.inj h1).2)⟩)
      | (have h1 := Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective e)))
         obtain rfl : i = i₀ := congrArg Sigma.fst h1
         exact ⟨rfl, congrArg (fun l => Sum.inr (Sum.inr l)) (eq_of_heq (Sigma.mk.inj h1).2)⟩)
  have hself : D.holePort O O' i₀ (Sum.inr l) ∈
      D.mapCls C (D.outPort O O' (D.holeLoop i₀ (Sum.inr l))) := by
    rw [D.mem_mapCls C]
    exact (D.mapGlue C).symm (D.mapGlue_vertexPort C (D.holePort O O' i₀ (Sum.inr l)))
  rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (fun hi => absurd (Finset.mem_univ _) hi),
    hone _ _ h₀ |> fun e => show ((Finset.univ.filter fun p => D.holePort O O' i₀ p ∈
      D.mapCls C (D.outPort O O' (D.holeLoop i₀ (Sum.inr l)))).image (C i₀).cls) =
      {{Sum.inr l}} from ?_, Finset.sum_singleton, Finset.sup_singleton, hport] at hw
  · obtain ⟨u, hu⟩ : ∃ u, D.holeLoop i₀ (O := O) (O' := O') (Sum.inr l) = Sum.inr u := by
      cases l <;> exact ⟨_, rfl⟩
    rw [hu] at hw h ⊢
    rw [hone _ _ h, hport] at hw
    omega
  · refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image.2 ⟨_,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hself⟩, e⟩, fun r hr => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨_, rfl⟩ := hcase _ _ (hK _ _ (Finset.mem_filter.1 hp).2)
    exact e
  · rw [Finset.filter_eq_empty_iff.2 fun p _ hp => hi (hcase i p (hK i p hp)).choose]
    rfl

end ArcDiagram

namespace OrientedTangleDiagram

open Canon.UnorientedVirtualTangleDiagram (stateSmoothing)
open Canon.BarNatan (ComponentData UndottedCob atomMap)

/-- A cobordism and a labelling with the same classes and genera have the same components. -/
theorem otherCob_surf_components {O O' : Smoothing 0} {A A' L : Type} [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] [DecidableEq L] (C : Cobordism O O') (ε : O.Loop ≃ A)
    (ε' : O'.Loop ≃ A') (f : A ⊕ A' → L) (γ : L → ℕ) (hc : C.closed = 0)
    (hrel : ∀ x y, C.rel.r (Sum.inr x) (Sum.inr y) ↔
      f (Sum.map ε ε' x) = f (Sum.map ε ε' y))
    (hgenus : ∀ x, C.genus (Sum.inr x) = γ (f (Sum.map ε ε' x))) :
    (otherCob (Cobordism.surf (O := circleLoops (Canon.BarNatan.Smoothing.ofCircles A))
      (O' := circleLoops (Canon.BarNatan.Smoothing.ofCircles A')) f γ 0)).components =
      (otherCob C).components.map
        (ComponentData.map (atomMap (S := Canon.BarNatan.Smoothing.ofCircles A)
          (T := Canon.BarNatan.Smoothing.ofCircles A') ε ε' id)) := by
  classical
  set F := Cobordism.surf (O := circleLoops (Canon.BarNatan.Smoothing.ofCircles A))
      (O' := circleLoops (Canon.BarNatan.Smoothing.ofCircles A')) f γ 0
  let π : Port O O' ≃ Port (circleLoops (Canon.BarNatan.Smoothing.ofCircles A))
      (circleLoops (Canon.BarNatan.Smoothing.ofCircles A')) :=
    (Equiv.refl (Fin 0)).sumCongr (ε.sumCongr ε')
  have hr : ∀ x y, F.rel.r (π x) (π y) ↔ C.rel.r x y := by
    rintro (i | x) (j | y) <;> first | exact i.elim0 | exact j.elim0 | exact (hrel x y).symm
  have hcls : ∀ x, F.cls (π x) = (C.cls x).image π := fun x => Finset.ext fun a => by
    obtain ⟨y, rfl⟩ := π.surjective a
    rw [π.injective.mem_finset_image, Cobordism.mem_cls, Cobordism.mem_cls, hr]
  have himage : Finset.univ.image F.cls =
      (Finset.univ.image C.cls).image fun K => K.image π := by
    ext P
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨x, rfl⟩ := π.surjective a
      exact ⟨_, ⟨x, rfl⟩, (hcls x).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, hcls x⟩
  rw [otherCob_components, otherCob_components, Cobordism.otherClosed, Cobordism.otherClosed, hc,
    show F.closed = 0 from rfl, Multiset.map_zero, Multiset.map_zero, add_zero, add_zero,
    Cobordism.otherOpen, Cobordism.otherOpen, himage,
    Finset.image_val_of_injOn (Finset.image_injective π.injective).injOn, Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun K hK => ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hK
  have hg : ∀ y, F.genus (π y) = C.genus y := by
    rintro (i | y)
    · exact i.elim0
    · exact (hgenus y).symm
  refine ComponentData.ext ?_ ?_ rfl
  · refine (Finset.image_image ..).trans (Eq.trans ?_ (Finset.image_image ..).symm)
    refine Finset.image_congr fun y _ => ?_
    rcases y with i | y | y
    · exact i.elim0
    · rfl
    · rfl
  · show (_ : ℤ) = _
    simp only [Function.comp_apply, Cobordism.otherPiece, surfacePiece, ComponentData.map_degree,
      Finset.sup_image, Finset.card_image_of_injective _ π.injective,
      Finset.card_image_of_injective _ (portAtom _ _).injective,
      show F.genus ∘ π = C.genus from funext hg]

variable {X Y : OrientedTangleDiagram []} (hX : X.linkTangle.IsPlanar)
  (hY : Y.linkTangle.IsPlanar) {s : X.State} {t : Y.State}

/-- A cobordism with the classes and genera of a labelling of the circles is that labelled
surface on the codes. -/
theorem codeEntry_homMk_eq_labelledSurface {L : Type} [DecidableEq L]
    (C : Cobordism (X.smoothing s) (Y.smoothing t))
    (f : (stateSmoothing hX (X.stateSet s)).Circle ⊕ (stateSmoothing hY (Y.stateSet t)).Circle → L)
    (γ : L → ℕ) (hc : C.closed = 0)
    (hrel : ∀ x y, C.rel.r (Sum.inr x) (Sum.inr y) ↔
      f (Sum.map (X.loopCircleEquiv hX s) (Y.loopCircleEquiv hY t) x) =
        f (Sum.map (X.loopCircleEquiv hX s) (Y.loopCircleEquiv hY t) y))
    (hgenus : ∀ x, C.genus (Sum.inr x) =
      γ (f (Sum.map (X.loopCircleEquiv hX s) (Y.loopCircleEquiv hY t) x))) :
    codeEntry hX hY (Cob3l.homMk C) = labelledSurface f γ := by
  classical
  have key : ∀ (S T : Canon.BarNatan.Smoothing 0) (ε : (X.smoothing s).Loop ≃ S.Circle)
      (ε' : (Y.smoothing t).Loop ≃ T.Circle) (f : S.Circle ⊕ T.Circle → L),
      (∀ x y, C.rel.r (Sum.inr x) (Sum.inr y) ↔ f (Sum.map ε ε' x) = f (Sum.map ε ε' y)) →
      (∀ x, C.genus (Sum.inr x) = γ (f (Sum.map ε ε' x))) →
      ∃ (g : Canon.BarNatan.Cobordism S T) (hu : g.IsUndotted),
        g.components = (otherCob C).components.map
          (ComponentData.map (atomMap (S := S) (T := T) ε ε' id)) ∧
        UndottedCob.ofCobordism (X := ⟨S⟩) (Y := ⟨T⟩) g hu = labelledSurface f γ := by
    intro S T ε ε' f hrel hgenus
    obtain ⟨A, N⟩ := S
    obtain rfl : N = (Canon.BarNatan.Smoothing.ofCircles A).matching :=
      OrientedTangleDiagram.matching_eq ⟨A, N⟩ (.ofCircles A)
    obtain ⟨A', N'⟩ := T
    obtain rfl : N' = (Canon.BarNatan.Smoothing.ofCircles A').matching :=
      OrientedTangleDiagram.matching_eq ⟨A', N'⟩ (.ofCircles A')
    refine ⟨_, isUndotted_otherCob _, otherCob_surf_components C ε ε' f γ hc hrel hgenus, ?_⟩
    unfold labelledSurface
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Subtype.ext (toUndotted_map_homMk (O := circleLoops (.ofCircles A))
      (O' := circleLoops (.ofCircles A')) _).symm
  obtain ⟨g, hu, hg, he⟩ := key _ _ _ _ f hrel hgenus
  exact (codeEntry_homMk hX hY C g hu hg).trans he

end OrientedTangleDiagram


namespace OrientedPlanarArcCode

open ArcDiagram
open OrientedTangleDiagram (codeEntry)
open Canon.LinkHomology (MarkedPoint)
open Canon.BarNatan.Cobordism (LinkStep)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf stateSmoothing)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)
  (C₀ : Cobordism (L.smoothing (pieceState (withActive L T) a 0))
    (L'.smoothing (pieceState (withActive L' T) a' 0)))
  (hX : (D.composite (withActive L T) J ν hJ).linkTangle.IsPlanar)
  (hY : (D.composite (withActive L' T) J' ν' hJ').linkTangle.IsPlanar)

/-- An atom between the smoothings of two states, as a circle of one of them. -/
def atomCircle : Canon.BarNatan.Atom
      (stateSmoothing hX ((D.composite (withActive L T) J ν hJ).stateSet a))
      (stateSmoothing hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')) →
    (stateSmoothing hX ((D.composite (withActive L T) J ν hJ).stateSet a)).Circle ⊕
      (stateSmoothing hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')).Circle :=
  Sum.elim Sum.inl (Sum.elim Sum.inr fun i => i.elim0)

/-- The circle of a port of the glued cobordism. -/
def actCircle (x : Port (D.toPlanarArcCode.toArcDiagram.smoothing fun j =>
      (withActive L T j).smoothing (pieceState (withActive L T) a j))
    (D.toPlanarArcCode.toArcDiagram.smoothing fun j =>
      (withActive L' T j).smoothing (pieceState (withActive L' T) a' j))) :=
  D.atomCircle T J ν hJ J' ν' hJ' a a' hX hY (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY x)

/-- What the links join has one label. -/
theorem label_eq_of_circleLink {Λ : Type}
    {P : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop}
    {f : (stateSmoothing hX ((D.composite (withActive L T) J ν hJ).stateSet a)).Circle ⊕
      (stateSmoothing hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')).Circle → Λ}
    (hR : ∀ p q, P p q → f (.inl (closedCircleOf hX _ p)) = f (.inr (closedCircleOf hY _ q)))
    {u v} (huv : D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P u v) :
    f (D.atomCircle T J ν hJ J' ν' hJ' a a' hX hY u) =
      f (D.atomCircle T J ν hJ J' ν' hJ' a a' hX hY v) := by
  induction huv with
  | rel u v huv =>
    obtain ⟨C, C', rfl, rfl, p, q, hpq, rfl, rfl⟩ := huv
    exact hR p q hpq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem actCircle_injective :
    Function.Injective (D.actCircle T J ν hJ J' ν' hJ' a a' hX hY) := by
  intro x y h
  refine D.actAtom_injective T J ν hJ J' ν' hJ' a a' hX hY ?_
  rcases x with i | x | x <;> rcases y with j | y | y <;>
    first
    | exact i.elim0
    | exact j.elim0
    | exact congrArg Sum.inl (Sum.inl_injective h)
    | exact absurd h Sum.inl_ne_inr
    | exact absurd h Sum.inr_ne_inl
    | exact congrArg (fun C => Sum.inr (Sum.inl C)) (Sum.inr_injective h)

variable (ha : ∀ j : Fin d,
  pieceState (withActive L T) a j.succ = pieceState (withActive L' T) a' j.succ)
include ha

/-- When the only loop of the hole alone on its component is alone in the glued surface as well,
and the degree leaves room for its handles only, these are all the handles. -/
theorem actCob_genus_handle (hc : C₀.closed = 0)
    (l : (L.smoothing (pieceState (withActive L T) a 0)).Loop ⊕
      (L'.smoothing (pieceState (withActive L' T) a' 0)).Loop)
    (hone : ∀ l', l' ≠ l → ∃ y, y ≠ Sum.inr l' ∧ C₀.rel.r (Sum.inr l') y)
    (h₀ : ∀ p, C₀.rel.r (Sum.inr l) p → p = Sum.inr l)
    (hd : (0 : ℤ) ≤ C₀.degree + 2 * C₀.genus (Sum.inr l))
    (h : ∀ y, (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r
        (D.toPlanarArcCode.toArcDiagram.holeLoop 0 (Sum.inr l)) y →
      y = D.toPlanarArcCode.toArcDiagram.holeLoop 0 (Sum.inr l))
    (x : Port _ _) :
    (D.actCob T J ν hJ J' ν' hJ' a a' C₀).genus x =
      if x = D.toPlanarArcCode.toArcDiagram.holeLoop
          (O := fun j => (withActive L T j).smoothing (pieceState (withActive L T) a j))
          (O' := fun j => (withActive L' T j).smoothing (pieceState (withActive L' T) a' j)) 0
          (Sum.inr l) then C₀.genus (Sum.inr l) else 0 := by
  classical
  have hg := D.toPlanarArcCode.toArcDiagram.genus_map_holeLoop
    (D.actPieces T J ν hJ J' ν' hJ' a a' C₀) D.toPlanarArcCode.isRegions.1 0 l h₀ h
  split_ifs with hx
  · subst hx
    exact hg
  refine Cobordism.genus_eq_zero_of_not_rel (D.actCob_closed T J ν hJ J' ν' hJ' a a' C₀ ha hc)
    {D.toPlanarArcCode.toArcDiagram.holeLoop 0 (Sum.inr l)}
    (fun y hy => D.exists_rel_actCob_ne T J ν hJ J' ν' hJ' a a' C₀ ha {l}
      (fun l' hl' => hone l' fun e => hl' (Finset.mem_singleton.2 e)) y fun l' hl' e => hy ?_)
    (x := D.toPlanarArcCode.toArcDiagram.holeLoop 0 (Sum.inr l)) ?_ fun hr => hx (h x hr)
  · rw [Finset.mem_singleton.1 hl'] at e
    exact Finset.mem_singleton.2 e
  · rw [D.actCob_degree T J ν hJ J' ν' hJ' a a' C₀ ha]
    erw [hg, Finset.card_singleton]
    simp only [Nat.cast_one]
    exact le_add_of_nonneg_left hd


/-- The entry with `C₀` in the hole `0` is the surface of a labelling of the circles that
separates what the links `P` join. -/
theorem codeEntry_actCob_eq_labelledSurface {Λ : Type} [DecidableEq Λ]
    (P : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop)
    (f : (stateSmoothing hX ((D.composite (withActive L T) J ν hJ).stateSet a)).Circle ⊕
      (stateSmoothing hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')).Circle → Λ)
    (γ : Λ → ℕ) (hc : C₀.closed = 0)
    (hR : ∀ p q, P p q → f (.inl (closedCircleOf hX _ p)) = f (.inr (closedCircleOf hY _ q)))
    (hgen : ∀ u v, f u = f v → D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.map id Sum.inl u) (Sum.map id Sum.inl v))
    (hcurve : ∀ z, D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _ (D.placePoint (withActive L T) J ν hJ (Sum.inl z))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (D.placePoint (withActive L' T) J' ν' hJ' (Sum.inl z))))))
    (harc : ∀ l, D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _ (Sum.inr (D.arcLoopNumber (withActive L T) J ν hJ l))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (Sum.inr (D.arcLoopNumber (withActive L' T) J' ν' hJ' l))))))
    (hpiece : ∀ (j : Fin d) (l : Fin (T j).arcs.loops),
      D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _
        (Sum.inr (D.pieceLoopNumber (withActive L T) J ν hJ j.succ l))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (Sum.inr (D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l))))))
    (hdart : ∀ (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4),
      D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _ (Sum.inl ((D.composite (withActive L T) J ν hJ).dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) p))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (Sum.inl ((D.composite (withActive L' T) J' ν' hJ').dartSlot
          (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L' T i).numCrossings)) p))))))
    (hlocal : ∀ x y, C₀.rel.r x y → D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY (D.toPlanarArcCode.toArcDiagram.holeLoop 0 x))
      (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY (D.toPlanarArcCode.toArcDiagram.holeLoop 0 y)))
    (hback : ∀ p q, P p q → (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r
      (D.botAt T J ν hJ J' ν' hJ' a a' hX p) (D.topAt T J ν hJ J' ν' hJ' a a' hY q))
    (hgenus : ∀ x, (D.actCob T J ν hJ J' ν' hJ' a a' C₀).genus x =
      γ (f (D.actCircle T J ν hJ J' ν' hJ' a a' hX hY x))) :
    codeEntry hX hY (Cob3l.homMk (Cobordism.ofRel (D.SameCurve (withActive L T) J ν hJ a)) ≫
      D.toPlanarArcCode.toArcDiagram.coblMap D.toPlanarArcCode.isRegions.1
        (X := fun j => Cob3l.of
          ((withActive L T j).smoothing (pieceState (withActive L T) a j)))
        (Y := fun j => Cob3l.of
          ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
        (Fin.cases
          (motive := fun j =>
            Cob3l.of ((withActive L T j).smoothing (pieceState (withActive L T) a j)) ⟶
              Cob3l.of ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
          (Cob3l.homMk C₀)
          (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
            (pieceState (withActive L T) a j.succ)
            (pieceState (withActive L' T) a' j.succ))) ≫
      Cob3l.homMk (Cobordism.ofRel
        (Function.swap (D.SameCurve (withActive L' T) J' ν' hJ' a')))) =
      labelledSurface f γ := by
  classical
  rw [D.codeEntry_actCob_transport T J ν hJ J' ν' hJ' a a' C₀ hX hY ha]
  have hrel : ∀ x y, (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r x y ↔
      f (D.actCircle T J ν hJ J' ν' hJ' a a' hX hY x) =
        f (D.actCircle T J ν hJ J' ν' hJ' a a' hX hY y) := by
    intro x y
    refine ⟨fun h => D.label_eq_of_circleLink T J ν hJ J' ν' hJ' a a' hX hY hR
      (D.circleLink_of_rel T J ν hJ J' ν' hJ' a a' C₀ hX hY ha P hcurve harc hpiece hdart hlocal
        _ _ h), fun h => D.rel_of_circleLink T J ν hJ J' ν' hJ' a a' C₀ hX hY P hback _ _ ?_⟩
    have := hgen _ _ h
    rcases x with i | x | x <;> rcases y with j | y | y <;>
      first | exact i.elim0 | exact j.elim0 | exact this
  refine OrientedTangleDiagram.codeEntry_homMk_eq_labelledSurface hX hY _ f γ
    (D.actCob_closed T J ν hJ J' ν' hJ' a a' C₀ ha hc) (fun x y => ?_) fun x => ?_
  · refine (hrel _ _).trans (Iff.of_eq ?_)
    rcases x with x | x <;> rcases y with y | y <;>
      simp [actCircle, atomCircle, actAtom, portEquiv, worldCircle, Smoothing.Iso.symm]
  · refine (hgenus _).trans (congrArg (fun u => γ (f u)) ?_)
    rcases x with x | x <;>
      simp [actCircle, atomCircle, actAtom, portEquiv, worldCircle, Smoothing.Iso.symm]

end OrientedPlanarArcCode


namespace OrientedTangleDiagram

variable {X Y : OrientedTangleDiagram []} (hX : X.linkTangle.IsPlanar)
  (hY : Y.linkTangle.IsPlanar)

/-- A difference of entries is read as the difference. -/
theorem codeEntry_sub {s : X.State} {t : Y.State}
    (f g : Cob3l.of (X.smoothing s) ⟶ Cob3l.of (Y.smoothing t)) :
    codeEntry hX hY (f - g) = codeEntry hX hY f - codeEntry hX hY g := by
  simp only [codeEntry, Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub]

end OrientedTangleDiagram

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

/-- The entry that `g` in the hole `0` and products outside give, without its sign. -/
def headEntry (g : Cob3l.of (L.smoothing (pieceState (withActive L T) a 0)) ⟶
    Cob3l.of (L'.smoothing (pieceState (withActive L' T) a' 0))) :=
  Cob3l.homMk (Cobordism.ofRel (D.SameCurve (withActive L T) J ν hJ a)) ≫
    D.toPlanarArcCode.toArcDiagram.coblMap D.toPlanarArcCode.isRegions.1
      (X := fun j => Cob3l.of ((withActive L T j).smoothing (pieceState (withActive L T) a j)))
      (Y := fun j => Cob3l.of ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
      (Fin.cases
        (motive := fun j =>
          Cob3l.of ((withActive L T j).smoothing (pieceState (withActive L T) a j)) ⟶
            Cob3l.of ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
        g (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
          (pieceState (withActive L T) a j.succ) (pieceState (withActive L' T) a' j.succ))) ≫
    Cob3l.homMk (Cobordism.ofRel (Function.swap (D.SameCurve (withActive L' T) J' ν' hJ' a')))

theorem actEntry_eq_headEntry
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b')) :
    D.actEntry f T J ν hJ J' ν' hJ' a a' =
      ((-1 : ℤ) ^ ((L.numNegative + L'.numNegative) *
          ∑ j : Fin d, cubeHeight (pieceState (withActive L T) a j.succ))) •
        D.headEntry T J ν hJ J' ν' hJ' a a'
          (f (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0)) := by
  unfold actEntry headEntry
  rfl

theorem headEntry_sub (g h : Cob3l.of (L.smoothing (pieceState (withActive L T) a 0)) ⟶
    Cob3l.of (L'.smoothing (pieceState (withActive L' T) a' 0))) :
    D.headEntry T J ν hJ J' ν' hJ' a a' (g - h) =
      D.headEntry T J ν hJ J' ν' hJ' a a' g - D.headEntry T J ν hJ J' ν' hJ' a a' h := by
  classical
  unfold headEntry
  rw [← Preadditive.comp_sub, ← Preadditive.sub_comp]
  refine congrArg (fun x => _ ≫ x ≫ _) ?_
  have hF := D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp D.toPlanarArcCode.isRegions.1
  let X : ∀ j, Cob3l (withActiveString s₀ ss j).length := fun j => Cob3l.of
    ((withActive L T j).smoothing (pieceState (withActive L T) a j))
  let Y : ∀ j, Cob3l (withActiveString s₀ ss j).length := fun j => Cob3l.of
    ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j))
  let F : (X 0 ⟶ Y 0) → ∀ j, X j ⟶ Y j := fun u => Fin.cases (motive := fun j => X j ⟶ Y j) u
    (fun j => cubeDelta (fun v => Cob3l.of ((T j).smoothing v))
      (pieceState (withActive L T) a j.succ) (pieceState (withActive L' T) a' j.succ))
  have hu : ∀ u, Function.update (F g) 0 u = F u := fun u => funext fun j => by
    cases j using Fin.cases with
    | zero => exact Function.update_self (f := F g) 0 u
    | succ j => exact Function.update_of_ne (Fin.succ_ne_zero j) u (F g)
  have e := hF.map_update_sub (X := X) (Y := Y) (F g) 0 g h
  rw [hu, hu, hu] at e
  exact e

end OrientedPlanarArcCode

end BarNatan
