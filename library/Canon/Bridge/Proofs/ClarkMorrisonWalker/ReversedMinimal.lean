/-
Minimal surfaces inside a diagram, upside down.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MinimalSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StateReverse

/-!
# Minimal surfaces upside down

An interaction in a hole read backwards has as its minimal surfaces, between the copies, the
minimal surfaces of the interaction upside down.

## Main results

* `ClarkMorrisonWalker.exists_isMinimalSeamSurface_reverse`;
* `ClarkMorrisonWalker.exists_of_isMinimalSeamSurface_reverse`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode CategoryTheory Sum
open Canon.ClarkMorrisonWalker (EndPoint IsMinimalSeamSurface StateHom StateMark dottedMap
  pointEquiv)

section Disk

variable {s : List Bool} {L L' : OrientedTangleDiagram s}

/-- A pairing of the marks in a hole, read with the two diagrams exchanged. -/
abbrev swapMate (mate : HoleMark L L' → HoleMark L L') (x : HoleMark L' L) : HoleMark L' L :=
  (mate x.swap).swap

theorem swapMate_swapMate (mate : HoleMark L L' → HoleMark L L') :
    swapMate (swapMate mate) = mate :=
  funext fun x => by simp only [swapMate, swap_swap]

theorem StrandStep.eqvGen_swap {v : L.State} {w : L'.State} {p q : DiskPoint L L'}
    (h : Relation.EqvGen (StrandStep L L' v w) p q) :
    Relation.EqvGen (StrandStep L' L w v) p.swap q.swap := by
  induction h with
  | rel p q h =>
    rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨k, i, rfl, rfl⟩ | ⟨k, i, rfl, rfl⟩ |
      ⟨y, rfl, rfl⟩
    exacts [.rel _ _ (StrandStep.arc' x), .rel _ _ (StrandStep.arc x),
      .rel _ _ (StrandStep.smooth' k i), .rel _ _ (StrandStep.smooth k i),
      .symm _ _ (.rel _ _ (StrandStep.glue y))]
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem liesAtDart_swap {v : L.State} {w : L'.State} {m : HoleMark L L'} {x : DiskPoint L L'}
    (h : LiesAtDart L L' v w m x) : LiesAtDart L' L w v m.swap x.swap := by
  rcases m with ⟨k, t⟩ | ⟨k, t⟩ <;> obtain ⟨hk, p, rfl, hp⟩ := h <;> exact ⟨hk, p, rfl, hp⟩

/-- Seams that stay on strands do so with the diagrams exchanged. -/
theorem staysOnStrands_swap {v : L.State} {w : L'.State} {mate : HoleMark L L' → HoleMark L L'}
    (h : StaysOnStrands L L' v w mate) : StaysOnStrands L' L w v (swapMate mate) := by
  intro m x hx
  obtain ⟨m, rfl⟩ : ∃ n, Sum.swap n = m := ⟨m.swap, swap_swap m⟩
  obtain ⟨x, rfl⟩ : ∃ y, Sum.swap y = x := ⟨x.swap, swap_swap x⟩
  have hx' := liesAtDart_swap hx
  rw [swap_swap, swap_swap] at hx'
  obtain ⟨y, hy, hxy⟩ := h m x hx'
  refine ⟨y.swap, ?_, StrandStep.eqvGen_swap hxy⟩
  show LiesAtDart L' L w v (mate m.swap.swap).swap y.swap
  rw [swap_swap]
  exact liesAtDart_swap hy

end Disk

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {φ : L.DartTransfer L'}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {P Q : Canon.LinkDiagram} {M : (D.composite (withActive L T) J ν hJ).linkCode.Relabelling P}
  {N : (D.composite (withActive L' T) J' ν' hJ').linkCode.Relabelling Q}
  {e : Fin P.numCrossings → Fin Q.numCrossings} {K : Set (Fin P.numCrossings)}
  {join : EndPoint P Q → EndPoint P Q → Prop}
  {a : (D.composite (withActive L T) J ν hJ).State}
  {a' : (D.composite (withActive L' T) J' ν' hJ').State}
  {mate : HoleMark L L' → HoleMark L L'}

/-- The seams of an interaction read backwards. -/
theorem actMate_swap (z : RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
    RecordMark (D.composite (withActive L' T) J' ν' hJ') a') :
    actMate D T J' ν' hJ' J ν hJ (swapMate mate) (a := a') (a' := a) z.swap =
      (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a') z).swap := by
  rcases z with n | n
  · simp only [swap_inl, actMate]
    rcases holeCrossing L T n.1.1 with k | y
    · simp only [elim_inl, swapMate, swap_inr]
      rcases mate (inl (k, n.2)) with ⟨k', t⟩ | ⟨k', t⟩ <;>
        (simp only [holeMarkOr, swap_inl, swap_inr]; generalize markAt _ _ _ _ = o; cases o <;> rfl)
    · simp only [elim_inr]
      generalize markAt _ _ _ _ = o
      cases o <;> rfl
  · simp only [swap_inr, actMate]
    rcases holeCrossing L' T n.1.1 with k | y
    · simp only [elim_inl, swapMate, swap_inl]
      rcases mate (inr (k, n.2)) with ⟨k', t⟩ | ⟨k', t⟩ <;>
        (simp only [holeMarkOr, swap_inl, swap_inr]; generalize markAt _ _ _ _ = o; cases o <;> rfl)
    · simp only [elim_inr]
      generalize markAt _ _ _ _ = o
      cases o <;> rfl

theorem codeMate_swap (z : CodeMark D T J ν hJ J' ν' hJ' a a') :
    codeMate D T J' ν' hJ' J ν hJ a' a (swapMate mate) z.swap =
      (codeMate D T J ν hJ J' ν' hJ' a a' mate z).swap := by
  unfold codeMate
  have hs : ∀ {α β γ δ : Type} (f : α → γ) (g : β → δ) (x : α ⊕ β),
      Sum.map g f x.swap = (Sum.map f g x).swap := fun f g x => by rcases x with x | x <;> rfl
  rw [hs, actMate_swap, hs]

/-- The joins of an interaction without joins of its own read backwards. -/
theorem actJoin_swap_iff (p q : CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode ⊕
      CodePoint (D.composite (withActive L T) J ν hJ).toCode) :
    ActJoin D T J' ν' hJ' J ν hJ (fun _ _ => False) p q ↔
      ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) q.swap p.swap := by
  constructor
  · rintro (⟨u, v, z, rfl, rfl, hu, hv⟩ | ⟨x, rfl, rfl⟩ | ⟨x, y, hf, -⟩)
    exacts [.inl ⟨v, u, z, rfl, rfl, hv, hu⟩, .inr (.inl ⟨x, rfl, rfl⟩), hf.elim]
  · rintro (⟨u, v, z, hu', hv', hu, hv⟩ | ⟨x, hu, hv⟩ | ⟨x, y, hf, -⟩)
    · exact .inl ⟨v, u, z, (swap_swap p).symm.trans (congrArg Sum.swap hv'),
        (swap_swap q).symm.trans (congrArg Sum.swap hu'), hv, hu⟩
    · exact .inr (.inl ⟨x, (swap_swap p).symm.trans (congrArg Sum.swap hv),
        (swap_swap q).symm.trans (congrArg Sum.swap hu)⟩)
    · exact hf.elim

/-- The pairing backwards is a pairing when the pairing is. -/
theorem isSeamPairing_swapMate (hp : IsSeamPairing (Diagram.PD.stateMate
    (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a')))) :
    IsSeamPairing (Diagram.PD.stateMate
      (actMate D T J' ν' hJ' J ν hJ (swapMate mate) (a := a') (a' := a))) := by
  refine Diagram.PD.isSeamPairing_of_codeMate
    ((D.composite (withActive L' T) J' ν' hJ').toCode.1.mem_stateFinset a')
    ((D.composite (withActive L T) J ν hJ).toCode.1.mem_stateFinset a) ?_
  have h : codeMate D T J' ν' hJ' J ν hJ a' a (swapMate mate) =
      fun z => (codeMate D T J ν hJ J' ν' hJ' a a' mate z.swap).swap := funext fun z => by
    rw [← codeMate_swap, swap_swap]
  refine Eq.subst (motive := fun μ => Canon.ClarkMorrisonWalker.IsSeamPairing
    (S := Canon.ClarkMorrisonWalker.disorientedSmoothing
      (D.composite (withActive L' T) J' ν' hJ').linkCode
      ((D.composite (withActive L' T) J' ν' hJ').stateSet a'))
    (T := Canon.ClarkMorrisonWalker.disorientedSmoothing
      (D.composite (withActive L T) J ν hJ).linkCode
      ((D.composite (withActive L T) J ν hJ).stateSet a)) μ) h.symm ?_
  exact (isSeamPairing_actCodeMate hp).swap

include φ in
/-- The surface backwards, on the codes. -/
theorem isHomeomorphic_toOther_revActSurface (h0 : L.arcs.loops = 0)
    (hp : IsSeamPairing (Diagram.PD.stateMate
      (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))))
    (hp' : IsSeamPairing (Diagram.PD.stateMate
      (actMate D T J' ν' hJ' J ν hJ (swapMate mate) (a := a') (a' := a)))) :
    ((Diagram.PD.stateSurface hp'
      (ActJoin D T J' ν' hJ' J ν hJ fun _ _ => False)).toOther.relabel
      ((D.composite (withActive L' T) J' ν' hJ').toCode.1.codeRelabelling _
        ((D.composite (withActive L' T) J' ν' hJ').toCode.1.mem_stateFinset a'))
      ((D.composite (withActive L T) J ν hJ).toCode.1.codeRelabelling _
        ((D.composite (withActive L T) J ν hJ).toCode.1.mem_stateFinset a))).IsHomeomorphic
      (Canon.ClarkMorrisonWalker.stateSurface (isSeamPairing_actCodeMate hp).swap
        fun z z' => outerJoin D φ T J ν hJ J' ν' hJ' z'.swap z.swap) := by
  have hcode := isSeamPairing_actCodeMate hp
  refine (Diagram.PD.toOther_stateSurface_isHomeomorphic
    ((D.composite (withActive L' T) J' ν' hJ').toCode.1.mem_stateFinset a')
    ((D.composite (withActive L T) J ν hJ).toCode.1.mem_stateFinset a)
    (ActJoin D T J' ν' hJ' J ν hJ fun _ _ => False) hp').trans ?_
  have hrev := fun (J₀ : EndPoint (D.composite (withActive L T) J ν hJ).linkCode
      (D.composite (withActive L' T) J' ν' hJ').linkCode →
      EndPoint (D.composite (withActive L T) J ν hJ).linkCode
        (D.composite (withActive L' T) J' ν' hJ').linkCode → Prop)
    {μ'} (hμ' : Canon.ClarkMorrisonWalker.IsSeamPairing μ') {J₁}
    (hm : ∀ z, μ' z.swap = (codeMate D T J ν hJ J' ν' hJ' a a' mate z).swap)
    (hj : ∀ z z', J₁ z z' ↔ J₀ z'.swap z.swap) =>
      Canon.ClarkMorrisonWalker.isHomeomorphic_reverse_stateSurface (join := J₀) (join' := J₁)
        hcode hμ' hm hj
  refine (hrev (fun p q => ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False)
      (Sum.map (codePoint _) (codePoint _) p) (Sum.map (codePoint _) (codePoint _) q))
    _ codeMate_swap fun z z' => ?_).symm.trans ?_
  · refine (actJoin_swap_iff _ _).trans (Iff.of_eq ?_)
    rcases z with z | z <;> rcases z' with z' | z' <;> rfl
  · rw [stateSurface_actJoin D φ T J ν hJ J' ν' hJ' h0 hcode]
    exact hrev _ hcode.swap (fun z => congrArg (fun o =>
      (codeMate D T J ν hJ J' ν' hJ' a a' mate o).swap) (swap_swap z)) fun _ _ => Iff.rfl

variable {μ₁ : StateMark P (imageState M a) ⊕ StateMark Q (imageState N a') →
    StateMark P (imageState M a) ⊕ StateMark Q (imageState N a')}
  (hG : IsHoleCopy D φ T J ν hJ J' ν' hJ' M N e K join)
  (hp : IsSeamPairing (Diagram.PD.stateMate
    (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))))
  (hp' : IsSeamPairing (Diagram.PD.stateMate
    (actMate D T J' ν' hJ' J ν hJ (swapMate mate) (a := a') (a' := a))))
  (hm₁ : Canon.ClarkMorrisonWalker.IsSeamPairing
    (S := Canon.ClarkMorrisonWalker.disorientedSmoothing P (imageState M a))
    (T := Canon.ClarkMorrisonWalker.disorientedSmoothing Q (imageState N a')) μ₁)
  (hm : ∀ z, μ₁ (imageMark M N a a' z) =
    imageMark M N a a' (codeMate D T J ν hJ J' ν' hJ' a a' mate z))

include hG hp hm in
/-- **The surface backwards is the copy upside down**, times the signs, and of the same Euler
characteristic. -/
theorem relabelledHom_revSurface (h0 : L.arcs.loops = 0) :
    (∀ {R : Type} [CommRing R] {ω : Rˣ} (k : R) hu, relabelledHom R ω N M a' a
        (k • DisCob.ofSurface (Diagram.PD.stateSurface hp'
          (ActJoin D T J' ν' hJ' J ν hJ fun _ _ => False))) =
      dottedMap (((copySign M N a a' : R) * k) •
        (Canon.ClarkMorrisonWalker.UndottedDisorientedCob.ofSurface
          (Canon.ClarkMorrisonWalker.stateSurface hm₁ join).reverse hu :
          StateHom R ω (imageState N a') (imageState M a)))) ∧
    (Diagram.PD.stateSurface hp' (ActJoin D T J' ν' hJ' J ν hJ fun _ _ => False)).eulerChar =
      (Canon.ClarkMorrisonWalker.stateSurface hm₁ join).eulerChar := by
  have hm' : ∀ z, (μ₁ (imageMark N M a' a z).swap).swap = imageMark N M a' a
      ((codeMate D T J ν hJ J' ν' hJ' a a' mate z.swap).swap) := fun z => by
    rw [show (imageMark N M a' a z).swap = imageMark M N a a' z.swap by
      rcases z with z | z <;> rfl, hm]
    generalize codeMate D T J ν hJ J' ν' hJ' a a' mate z.swap = w
    rcases w with w | w <;> rfl
  have hj : ∀ p q, (fun z z' => join z'.swap z.swap)
      (Sum.map (pointEquiv N) (pointEquiv M) p) (Sum.map (pointEquiv N) (pointEquiv M) q) ↔
      (fun z z' => outerJoin D φ T J ν hJ J' ν' hJ' z'.swap z.swap) p q := fun p q => by
    refine Iff.trans (Iff.of_eq ?_) (hG.join_iff q.swap p.swap)
    rcases p with p | p <;> rcases q with q | q <;> rfl
  have hS := isHomeomorphic_toOther_revActSurface (φ := φ) h0 hp hp'
  refine ⟨fun k hu => ?_, ?_⟩
  · rw [Canon.ClarkMorrisonWalker.ofSurface_reverse_stateSurface hm₁ hu, ← copySign_comm]
    exact relabelledHom_surface hS hm₁.swap hm' hj k
  · exact (eulerChar_surface hS hm₁.swap hm' hj).trans
      (Canon.ClarkMorrisonWalker.eulerChar_stateSurface_swap hm₁ join)

omit hp hp' hm₁ hm
include hG

/-- **A minimal surface of the interaction backwards is one between the copies upside down.** -/
theorem exists_isMinimalSeamSurface_reverse (h0 : L.arcs.loops = 0)
    (hend : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)
    {mate' : HoleMark L' L → HoleMark L' L}
    (hp' : IsSeamPairing (Diagram.PD.stateMate
      (actMate D T J' ν' hJ' J ν hJ mate' (a := a') (a' := a))))
    (hout : AgreesOutside L' L T a' a)
    (hs : StaysOnStrands L' L (holeState L' T a') (holeState L T a) mate')
    (he : (Diagram.PD.stateSurface hp'
      (ActJoin D T J' ν' hJ' J ν hJ fun _ _ => False)).eulerChar = 0) :
    ∃ f, IsMinimalSeamSurface e K join (imageState M a) (imageState N a') f ∧
      ∀ {R : Type} [CommRing R] {ω : Rˣ} (k : R), ∃ hf, relabelledHom R ω N M a' a
          (k • DisCob.ofSurface (Diagram.PD.stateSurface hp'
            (ActJoin D T J' ν' hJ' J ν hJ fun _ _ => False))) =
        dottedMap (((copySign M N a a' : R) * k) •
          (Canon.ClarkMorrisonWalker.UndottedDisorientedCob.ofSurface f.reverse hf :
            StateHom R ω (imageState N a') (imageState M a))) := by
  obtain ⟨mate, rfl⟩ : ∃ mate, swapMate mate = mate' :=
    ⟨swapMate mate', swapMate_swapMate mate'⟩
  have hs' : StaysOnStrands L L' (holeState L T a) (holeState L' T a') mate :=
    swapMate_swapMate mate ▸ staysOnStrands_swap hs
  have hp : IsSeamPairing (Diagram.PD.stateMate
      (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))) :=
    Eq.subst (motive := fun μ => IsSeamPairing (Diagram.PD.stateMate
      (actMate D T J ν hJ J' ν' hJ' μ (a := a) (a' := a')))) (swapMate_swapMate mate)
      (isSeamPairing_swapMate hp')
  let z := imageMark M N a a'
  have hcode := isSeamPairing_actCodeMate hp
  have hm : ∀ x, z (codeMate D T J ν hJ J' ν' hJ' a a' mate (z.symm (z x))) =
      z (codeMate D T J ν hJ J' ν' hJ' a a' mate x) := fun x => by rw [z.symm_apply_apply]
  have hm₁ : Canon.ClarkMorrisonWalker.IsSeamPairing
      (S := Canon.ClarkMorrisonWalker.disorientedSmoothing P (imageState M a))
      (T := Canon.ClarkMorrisonWalker.disorientedSmoothing Q (imageState N a'))
      (fun x => z (codeMate D T J ν hJ J' ν' hJ' a a' mate (z.symm x))) :=
    hcode.conj (S' := Canon.ClarkMorrisonWalker.disorientedSmoothing P (imageState M a))
      (T' := Canon.ClarkMorrisonWalker.disorientedSmoothing Q (imageState N a')) z
      (by rintro (n | n) <;> rfl) hm
  obtain ⟨hval, hchar⟩ := relabelledHom_revSurface hG hp hp' hm₁ hm h0
  refine ⟨_, Canon.ClarkMorrisonWalker.isMinimalSeamSurface_iff.2 ⟨_, hm₁,
    (isLocalSeams_imageMark_iff hG hcode hm).2 (minimalSeams_codeMate D φ T J ν hJ J' ν' hJ'
      hend (agreesOutside_iff_agreeOutside.1 fun y => (hout y).symm) hs'), rfl,
    hchar.symm.trans he⟩, fun k => ⟨?_, hval k _⟩⟩
  intro p hpr
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hpr
  exact Canon.ClarkMorrisonWalker.DisorientedSurface.isUndotted_ofLinks _ _ q hq

/-- **A minimal surface between the copies, upside down, is that of the interaction backwards.** -/
theorem exists_of_isMinimalSeamSurface_reverse (h0 : L.arcs.loops = 0)
    (hend : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)
    (hout : AgreesOutside L' L T a' a)
    {f : Canon.ClarkMorrisonWalker.DisorientedSurface
      (Canon.ClarkMorrisonWalker.disorientedSmoothing P (imageState M a))
      (Canon.ClarkMorrisonWalker.disorientedSmoothing Q (imageState N a'))}
    (hf : IsMinimalSeamSurface e K join (imageState M a) (imageState N a') f) :
    ∃ mate', StaysOnStrands L' L (holeState L' T a') (holeState L T a) mate' ∧
      ∃ hp' : IsSeamPairing (Diagram.PD.stateMate
        (actMate D T J' ν' hJ' J ν hJ mate' (a := a') (a' := a))),
      (Diagram.PD.stateSurface hp'
        (ActJoin D T J' ν' hJ' J ν hJ fun _ _ => False)).eulerChar = 0 ∧
      ∀ {R : Type} [CommRing R] {ω : Rˣ} (k : R) hu, relabelledHom R ω N M a' a
          (k • DisCob.ofSurface (Diagram.PD.stateSurface hp'
            (ActJoin D T J' ν' hJ' J ν hJ fun _ _ => False))) =
        dottedMap (((copySign M N a a' : R) * k) •
          (Canon.ClarkMorrisonWalker.UndottedDisorientedCob.ofSurface f.reverse hu :
            StateHom R ω (imageState N a') (imageState M a))) := by
  obtain ⟨mate, hs, hp, μ₁, hm₁, he, rfl, hm⟩ :=
    exists_mate_of_isMinimalSeamSurface hG hend (fun y => (hout y).symm) hf
  have hp' := isSeamPairing_swapMate hp
  obtain ⟨hval, hchar⟩ := relabelledHom_revSurface hG hp hp' hm₁ hm h0
  exact ⟨_, staysOnStrands_swap hs, hp', hchar.trans he, fun k hu => hval k hu⟩

end ClarkMorrisonWalker

end
