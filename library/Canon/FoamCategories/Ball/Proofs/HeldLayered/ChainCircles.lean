/-
The circles of a completion without crossings, by the chains of the inside and of the outside.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.InnerChains
import Canon.Lemmas.FloerLinks.Locality.CircleWeb
import Canon.Lemmas.FloerLinks.Window.OutsideLinear

/-!
# Circles of a completion

In a diagram without crossings following segments make circles.  Where it completes an inside of
chains and its segments outside are labelled by the arcs at whose starts they arrive, the end of
arc `j` going on to the start of arc `σ j`, its circles are the loops and the classes of arcs under
`σ`.

## Main results

* `FloerLinks.LocalMaps.exists_circle_of_names`: circles from names of the segments.
* `FloerLinks.LocalMaps.exists_circle_of_closure`: **the circles of a completion.**
-/

noncomputable section

open GlFoam FoamCat Set Relation
open FloerLinks.Locality

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {U : Set (ℝ × ℝ)} {D F : DrawnDiagram} {m k l K n : ℕ}

/-- Arcs start at different points. -/
theorem InnerChains.source_injective (C : InnerChains U D k l) : Function.Injective C.source :=
  fun i j h => by
    obtain ⟨e, he, ht⟩ := (C.source_rim i).2
    obtain ⟨e', he', ht'⟩ := (C.source_rim j).2
    obtain rfl : e = e' := Subtype.ext (D.tail_injective (ht.trans (h.trans ht'.symm)))
    exact Sum.inl_injective (he.symm.trans he')

/-- Arcs end at different points. -/
theorem InnerChains.target_injective (C : InnerChains U D k l) : Function.Injective C.target :=
  fun i j h => by
    obtain ⟨e, he, ht⟩ := (C.target_rim i).2
    obtain ⟨e', he', ht'⟩ := (C.target_rim j).2
    obtain rfl : e = e' := Subtype.ext (D.head_injective (ht.trans (h.trans ht'.symm)))
    exact Sum.inl_injective (he.symm.trans he')

/-- Where following segments lead from one to another they lead back. -/
theorem reflTransGen_of_eqvGen_follows {e e' : Fin F.numEdges}
    (h : EqvGen (fun x y => F.head x = F.tail y) e e') :
    ReflTransGen (fun x y => F.head x = F.tail y) e e' := by
  let σ : Fin F.numEdges → Fin F.numEdges := fun x => (F.existsUnique_next x).choose
  have hσ : ∀ x, F.head x = F.tail (σ x) := fun x =>
    (F.existsUnique_next x).choose_spec.1.symm
  have hinj : Function.Injective σ := fun x y h =>
    F.head_injective (by rw [hσ, hσ, h])
  have hiter : ∀ x i, ReflTransGen (fun x y => F.head x = F.tail y) x (σ^[i] x) := by
    intro x i
    induction i with
    | zero => exact .refl
    | succ i ih => exact ih.tail (by rw [Function.iterate_succ_apply']; exact hσ _)
  have hback : ∀ {x y}, ReflTransGen (fun x y => F.head x = F.tail y) x y →
      ReflTransGen (fun x y => F.head x = F.tail y) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      obtain rfl : c = σ b := F.tail_injective (hbc.symm.trans (hσ b))
      obtain ⟨p, hp, hper⟩ := hinj.mem_periodicPts b
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      have hb : σ^[q] (σ b) = b := (Function.iterate_succ_apply σ q b).symm.trans hper
      exact ((congrArg _ hb).mp (hiter (σ b) q)).trans ih
  induction h with
  | rel x y h => exact .single h
  | refl x => exact .refl
  | symm x y _ ih => exact hback ih
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- **Names of the segments of a diagram without crossings name the circles of its resolution**,
where following segments have one name and one name is joined by following segments. -/
theorem exists_circle_of_names (hF : F.numCrossings = 0) (hu : F.IsUncoloured) (s : F.State)
    {name : Fin F.numEdges → Fin n} (hsurj : Function.Surjective name)
    (hnext : ∀ a b, F.head a = F.tail b → name a = name b)
    (hjoin : ∀ a b, name a = name b → EqvGen (fun x y => F.head x = F.tail y) a b) :
    ∃ circle : Fin (F.resolution s).numEdges → Fin n, IsCircleWeb (F.resolution s) circle ∧
      ∀ i q, (F.resolution s).tail i = F.tail q → circle i = name q := by
  have : IsEmpty (Fin F.numCrossings) := by rw [hF]; infer_instance
  have hth : ∀ q, F.pieceThickness s (.inl q) = 1 := fun q => by
    have hp : F.IsPlain q := fun c => isEmptyElim c
    simp [DrawnDiagram.pieceThickness, hp, hu q]
  have hedge : ∀ i : Fin (F.resolution s).numEdges, ∃ q, F.pieceAt s i = .inl q := fun i => by
    rcases F.pieceAt s i with q | ⟨c, _⟩
    exacts [⟨q, rfl⟩, isEmptyElim c]
  choose edge hedge using hedge
  have hat : ∀ q, ∃ i, (F.resolution s).tail i = F.tail q ∧ (F.resolution s).head i = F.head q :=
    fun q => by
      obtain ⟨i, it, ih, -⟩ := ResolutionPieces.exists_segment F s (.inl q) (by rw [hth]; omega)
      exact ⟨i, it, ih⟩
  have htl : ∀ i, (F.resolution s).tail i = F.tail (edge i) := fun i =>
    congrArg F.pieceTail (hedge i)
  have hhd : ∀ i, (F.resolution s).head i = F.head (edge i) := fun i =>
    congrArg F.pieceHead (hedge i)
  have hinj : Function.Injective edge := fun i j h =>
    F.pieceAt_injective s (by rw [hedge, hedge, h])
  have hsur : Function.Surjective edge := fun q => by
    obtain ⟨i, it, -⟩ := hat q
    exact ⟨i, F.tail_injective ((htl i).symm.trans it)⟩
  have hcirc : ∀ i q, (F.resolution s).tail i = F.tail q → name (edge i) = name q := fun i q h => by
    rw [F.tail_injective ((htl i).symm.trans h)]
  refine ⟨fun i => name (edge i), ⟨fun i => ?_, fun p => ?_, hsurj.comp hsur, fun i j h => ?_,
    fun i j h => ?_⟩, hcirc⟩
  · exact (congrArg (F.pieceThickness s) (hedge i)).trans (hth _)
  · exact not_isVertex_resolution_of_node_ne s fun c => isEmptyElim c
  · exact hnext _ _ (by rwa [← hhd, ← htl])
  · have key : ∀ {a b}, ReflTransGen (fun x y => F.head x = F.tail y) a b → ∀ i' j',
        edge i' = a → edge j' = b →
        ReflTransGen (fun x y => (F.resolution s).head x = (F.resolution s).tail y) i' j' := by
      intro a b hab
      induction hab with
      | refl => intro i' j' h₁ h₂; obtain rfl := hinj (h₁.trans h₂.symm); exact .refl
      | @tail b c _ hbc ih =>
        intro i' j' h₁ h₂
        obtain ⟨b', hb'⟩ := hsur b
        exact (ih i' b' h₁ hb').tail (by rw [hhd, htl, hb', h₂]; exact hbc)
    exact key (reflTransGen_of_eqvGen_follows (hjoin _ _ h)) i j rfl rfl

open Classical in
/-- **The circles of a completion:** the loops and the classes of arcs under `σ`, where the
segments outside are labelled by the arcs at whose starts they arrive and the end of arc `j` goes
on to the start of arc `σ j`. -/
theorem exists_circle_of_closure (hF : F.numCrossings = 0) (hu : F.IsUncoloured)
    (hfit : FitsDisc F U 0) (hsF : SameInside D F U m 0) (hrim : TouchesRimAtEnds D U)
    (C : InnerChains U D k l) (lab : {e // ¬ InDisc F U e} → Fin k) {σ : Fin k → Fin k}
    (hnext : ∀ e e', F.head e.1 = F.tail e'.1 → lab e = lab e')
    (hjoin : ∀ e e', lab e = lab e' →
      EqvGen (fun x y : {e // ¬ InDisc F U e} => F.head x.1 = F.tail y.1) e e')
    (hhead : ∀ e, F.head e.1 ∈ U → F.head e.1 = C.source (lab e))
    (htail : ∀ e, F.tail e.1 ∈ U → ∃ j, σ j = lab e ∧ F.tail e.1 = C.target j)
    {π : Fin k → Fin K} (hπs : Function.Surjective π)
    (hπ : ∀ i j, π i = π j ↔ EqvGen (fun a b => σ a = b) i j) (s : F.State) :
    ∃ circle : Fin (F.resolution s).numEdges → Fin (K + l),
      IsCircleWeb (F.resolution s) circle ∧
      (∀ i (q : {e // InDisc D U e}), (F.resolution s).tail i = D.tail q.1 →
        circle i = finSumFinEquiv (Sum.map π id (C.name q))) ∧
      ∀ i (e : {e // ¬ InDisc F U e}), (F.resolution s).tail i = F.tail e.1 →
        circle i = finSumFinEquiv (.inl (π (lab e))) := by
  let R := fun x y => F.head x = F.tail y
  have twin : ∀ {a}, InDisc F U a → ∃ q : {e // InDisc D U e},
      D.tail q.1 = F.tail a ∧ D.head q.1 = F.head a := fun ha => by
    obtain ⟨q, hq, ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm hsF) ha
    exact ⟨⟨q, hq⟩, ht.symm, hh.symm⟩
  have twin' : ∀ q : {e // InDisc D U e}, ∃ a, InDisc F U a ∧
      F.tail a = D.tail q.1 ∧ F.head a = D.head q.1 := fun q => by
    obtain ⟨a, ha, ht, hh⟩ := exists_inDisc_of_sameInside hsF q.2
    exact ⟨a, ha, ht.symm, hh.symm⟩
  choose tw htw htwt htwh using twin'
  -- what follows the end of an arc and what precedes its start are outside
  have hbefore : ∀ j, ∃ e : {e // ¬ InDisc F U e}, F.head e.1 = C.source j ∧ lab e = j := by
    intro j
    obtain ⟨hint, q, hq, hqs⟩ := C.source_rim j
    obtain ⟨e', he', hee⟩ := ((hrim q.1 q.2).1).resolve_left (hqs ▸ hint)
    obtain ⟨a, ha⟩ := (F.existsUnique_prev (tw q)).exists
    have hhd : F.head a = C.source j := ha.trans ((htwt q).trans hqs)
    have hout : ¬ InDisc F U a := fun hin => by
      obtain ⟨p, -, ph⟩ := twin hin
      exact he' (D.head_injective (ph.trans (hhd.trans (hqs.symm.trans hee.symm))) ▸ p.2)
    refine ⟨⟨a, hout⟩, hhd, C.source_injective ?_⟩
    exact (hhead ⟨a, hout⟩ (by rw [hhd, ← hqs]; exact q.2.1)).symm.trans hhd
  have hafter : ∀ j, ∃ e : {e // ¬ InDisc F U e}, F.tail e.1 = C.target j ∧ lab e = σ j := by
    intro j
    obtain ⟨hint, q, hq, hqs⟩ := C.target_rim j
    obtain ⟨e', he', hee⟩ := ((hrim q.1 q.2).2).resolve_left (hqs ▸ hint)
    obtain ⟨a, ha⟩ := (F.existsUnique_next (tw q)).exists
    have htl : F.tail a = C.target j := ha.trans ((htwh q).trans hqs)
    have hout : ¬ InDisc F U a := fun hin => by
      obtain ⟨p, pt, -⟩ := twin hin
      exact he' (D.tail_injective (pt.trans (htl.trans (hqs.symm.trans hee.symm))) ▸ p.2)
    obtain ⟨i, hi, hi'⟩ := htail ⟨a, hout⟩ (by rw [htl, ← hqs]; exact q.2.2)
    obtain rfl : i = j := C.target_injective (hi'.symm.trans htl)
    exact ⟨⟨a, hout⟩, htl, hi.symm⟩
  choose before hbh hbl using hbefore
  choose after hat hal using hafter
  choose tq htqt htqh using fun a : {a // InDisc F U a} => twin a.2
  let name : Fin F.numEdges → Fin (K + l) := fun a =>
    finSumFinEquiv (if h : InDisc F U a then Sum.map π id (C.name (tq ⟨a, h⟩))
      else .inl (π (lab ⟨a, h⟩)))
  have nameIn : ∀ q : {e // InDisc D U e}, name (tw q) =
      finSumFinEquiv (Sum.map π id (C.name q)) := fun q => by
    simp only [name, dif_pos (htw q)]
    rw [show tq ⟨tw q, htw q⟩ = q from Subtype.ext (D.tail_injective ((htqt _).trans (htwt q)))]
  have nameOut : ∀ e : {e // ¬ InDisc F U e}, name e.1 = finSumFinEquiv (.inl (π (lab e))) :=
    fun e => by simp only [name, dif_neg e.2]
  have cases : ∀ a, (∃ q, tw q = a) ∨ ∃ e : {e // ¬ InDisc F U e}, e.1 = a := fun a => by
    by_cases h : InDisc F U a
    exacts [.inl ⟨tq ⟨a, h⟩, F.tail_injective ((htwt _).trans (htqt ⟨a, h⟩))⟩, .inr ⟨⟨a, h⟩, rfl⟩]
  -- following segments have one name
  have hnext' : ∀ a b, F.head a = F.tail b → name a = name b := by
    intro a b hab
    rcases cases a with ⟨q, rfl⟩ | ⟨e, rfl⟩ <;> rcases cases b with ⟨q', rfl⟩ | ⟨e', rfl⟩
    · rw [nameIn, nameIn, C.name_next q q' ((htwh q).symm.trans (hab.trans (htwt q')))]
    · have hx : F.head (tw q) ∉ interior U := fun h =>
        notMem_interior_of_not_inDisc hfit e'.2 (left_mem_segment ℝ _ _) (hab ▸ h)
      obtain ⟨j, hj, hjt⟩ := C.head_rim q (htwh q ▸ hx)
      obtain ⟨i, hi, hi'⟩ := htail e' (hab ▸ (htw q).2)
      obtain rfl : i = j := C.target_injective (by rw [← hi', ← hab, htwh, hjt])
      rw [nameIn, nameOut, hj, ← hi, Sum.map_inl, (hπ i (σ i)).2 (.rel _ _ rfl)]
    · have hx : F.tail (tw q') ∉ interior U := fun h =>
        notMem_interior_of_not_inDisc hfit e.2 (right_mem_segment ℝ _ _) (hab.symm ▸ h)
      obtain ⟨j, hj, hjt⟩ := C.tail_rim q' (htwt q' ▸ hx)
      have hl : lab e = j := C.source_injective (by
        rw [← hhead e (hab.symm ▸ (htw q').1), hab, htwt, hjt])
      rw [nameIn, nameOut, hj, hl, Sum.map_inl]
    · rw [nameOut, nameOut, hnext e e' hab]
  -- one name is joined: through the starts of the arcs
  have outJoin : ∀ {e e'}, lab e = lab e' → EqvGen R e.1 e'.1 := fun {e e'} h => by
    have h' := hjoin e e' h
    clear h
    induction h' with
    | rel x y h => exact .rel _ _ h
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
  have inJoin : ∀ {q q'}, C.name q = C.name q' → EqvGen R (tw q) (tw q') := fun {q q'} h => by
    have h' := C.chained q q' h
    clear h
    induction h' with
    | rel x y h => exact .rel _ _ ((htwh x).trans (h.trans (htwt y).symm))
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
  have arcJoin : ∀ q j, C.name q = .inl j → EqvGen R (tw q) (before j).1 := fun q j hq => by
    obtain ⟨q₀, hq₀, hqs⟩ := (C.source_rim j).2
    refine .trans _ _ _ (inJoin (hq.trans hq₀.symm)) (.symm _ _ (.rel _ _ ?_))
    exact (hbh j).trans (hqs.symm.trans (htwt q₀).symm)
  have stepJoin : ∀ j, EqvGen R (before j).1 (before (σ j)).1 := fun j => by
    obtain ⟨q, hq, hqt⟩ := (C.target_rim j).2
    exact .trans _ _ _ (.symm _ _ (arcJoin q j hq)) (.trans _ _ _
      (.rel _ _ ((htwh q).trans (hqt.trans (hat j).symm)))
      (outJoin ((hal j).trans (hbl (σ j)).symm)))
  have classJoin : ∀ {i j}, π i = π j → EqvGen R (before i).1 (before j).1 := fun {i j} h => by
    have h' := (hπ i j).1 h
    clear h
    induction h' with
    | rel x y h => exact h ▸ stepJoin x
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hjoin' : ∀ a b, name a = name b → EqvGen R a b := by
    have toArc : ∀ a j, name a = finSumFinEquiv (.inl j) →
        ∃ i, π i = j ∧ EqvGen R a (before i).1 := fun a j ha => by
      rcases cases a with ⟨q, rfl⟩ | ⟨e, rfl⟩
      · rw [nameIn, EmbeddingLike.apply_eq_iff_eq] at ha
        rcases hq : C.name q with i | i <;> rw [hq] at ha <;> simp at ha
        exact ⟨i, ha, arcJoin q i hq⟩
      · rw [nameOut, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at ha
        exact ⟨lab e, ha, outJoin (hbl (lab e)).symm⟩
    have toLoop : ∀ a j, name a = finSumFinEquiv (.inr j) →
        ∃ q, tw q = a ∧ C.name q = .inr j := fun a j ha => by
      rcases cases a with ⟨q, rfl⟩ | ⟨e, rfl⟩
      · rw [nameIn, EmbeddingLike.apply_eq_iff_eq] at ha
        rcases hq : C.name q with i | i <;> rw [hq] at ha <;> simp at ha
        exact ⟨q, rfl, hq.trans (congrArg _ ha)⟩
      · rw [nameOut, EmbeddingLike.apply_eq_iff_eq] at ha
        simp at ha
    intro a b hab
    obtain ⟨x, hx⟩ := finSumFinEquiv.surjective (name a)
    rcases x with j | j
    · obtain ⟨i, hi, hia⟩ := toArc a j hx.symm
      obtain ⟨i', hi', hib⟩ := toArc b j (hab.symm.trans hx.symm)
      exact .trans _ _ _ hia (.trans _ _ _ (classJoin (hi.trans hi'.symm)) (.symm _ _ hib))
    · obtain ⟨q, rfl, hq⟩ := toLoop a j hx.symm
      obtain ⟨q', rfl, hq'⟩ := toLoop b j (hab.symm.trans hx.symm)
      exact inJoin (hq.trans hq'.symm)
  have hsurj : Function.Surjective name := fun x => by
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    rcases x with j | j
    · obtain ⟨i, rfl⟩ := hπs j
      obtain ⟨q, hq⟩ := C.surjective (.inl i)
      exact ⟨tw q, by rw [nameIn, hq]; rfl⟩
    · obtain ⟨q, hq⟩ := C.surjective (.inr j)
      exact ⟨tw q, by rw [nameIn, hq]; rfl⟩
  obtain ⟨circle, hcw, hcn⟩ := exists_circle_of_names hF hu s hsurj hnext' hjoin'
  exact ⟨circle, hcw, fun i q ht => (hcn i (tw q) (ht.trans (htwt q).symm)).trans (nameIn q),
    fun i e ht => (hcn i e.1 ht).trans (nameOut e)⟩

end FloerLinks.LocalMaps

end
