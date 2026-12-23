/-
Glued surfaces between states with any number of seams, compared by labels.
-/
import Canon.Lemmas.ClarkMorrisonWalker.GlueLabels

/-!
# Glued surfaces with several seams read by labels

The seams of two surfaces between states glued at a middle state are the classes of their ends that
mates and middle marks generate.  With labels of these classes, two composites that agree on the
outer points and marks, on the regions at the sides of every seam and on the Euler characteristic
of every region are homeomorphic, also when seams close up.

## Main results

* `Diagram.PD.SeamLabelling`: labels of glued seams.
* `Diagram.PD.glue_isHomeomorphic_seams`: composites with the same labels are homeomorphic.
-/

noncomputable section

open scoped Classical

namespace Diagram.PD

open ClarkMorrisonWalker Function Sum Relation

variable {D D' D'' : PD} {o : D.Orientation} {o' : D'.Orientation} {o'' : D''.Orientation}
  {s : D.State} {s' : D'.State} {s'' : D''.State}

variable (D D' D'' o o' o'' s s' s'') in
/-- An end of a seam of one of two surfaces that are glued at the middle state. -/
abbrev GlueEnd : Type :=
  (D.StateMark o s ⊕ D'.StateMark o' s') ⊕ (D'.StateMark o' s' ⊕ D''.StateMark o'' s'')

variable {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
  {mate' : D'.StateMark o' s' ⊕ D''.StateMark o'' s'' →
    D'.StateMark o' s' ⊕ D''.StateMark o'' s''}
  {join : TwoPoint D D' → TwoPoint D D' → Prop}
  {join' : TwoPoint D' D'' → TwoPoint D' D'' → Prop} {R R' G Z : Type}

/-- A labelling of the seams of a glued surface: kept by mates and middle marks, and connected by
them. -/
structure SeamLabelling
    (mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s')
    (mate' : D'.StateMark o' s' ⊕ D''.StateMark o'' s'' →
      D'.StateMark o' s' ⊕ D''.StateMark o'' s'')
    (Z : Type) where
  /-- The label of an end. -/
  label : GlueEnd D D' D'' o o' o'' s s' s'' → Z
  step : ∀ f ∈ seamTwin mate mate', ∀ m, label (f m) = label m
  /-- An end with a given label. -/
  rep : Z → GlueEnd D D' D'' o o' o'' s s' s''
  label_rep : ∀ z, label (rep z) = z
  connected : ∀ m, EqvGen (fun a b => ∃ f ∈ seamTwin mate mate', f a = b) m (rep (label m))

variable {h : IsSeamPairing (stateMate mate)} {h' : IsSeamPairing (stateMate mate')}

/-- The glued seam at an end. -/
def endSeam (h : IsSeamPairing (stateMate mate)) (h' : IsSeamPairing (stateMate mate'))
    (join : TwoPoint D D' → TwoPoint D D' → Prop)
    (join' : TwoPoint D' D'' → TwoPoint D' D'' → Prop)
    (m : GlueEnd D D' D'' o o' o'' s s' s'') :
    Quot ((stateSurface h join).SeamJoined (stateSurface h' join')) :=
  Quot.mk _ (Sum.map (fun a => h.seamOf (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') a))
    (fun a => h'.seamOf (Sum.map (D'.markEquiv o' s') (D''.markEquiv o'' s'') a)) m)

/-- Mates and middle marks keep the glued seam. -/
theorem endSeam_step : ∀ f ∈ seamTwin mate mate', ∀ m,
    endSeam h h' join join' (f m) = endSeam h h' join join' m := by
  let kE : D.StateMark o s ⊕ D'.StateMark o' s' → _ :=
    Sum.map (D.markEquiv o s) (D'.markEquiv o' s')
  let kE' : D'.StateMark o' s' ⊕ D''.StateMark o'' s'' → _ :=
    Sum.map (D'.markEquiv o' s') (D''.markEquiv o'' s'')
  have hm : ∀ a, h.seamOf (kE (mate a)) = h.seamOf (kE a) := fun a => by
    refine (h.seamOf_eq_iff _ _).2 ?_
    have e : stateMate mate (kE a) = kE (mate a) := by simp [kE, stateMate, Sum.map_map]
    rcases (h.seamOf_eq_iff (kE a) _).1 rfl with ea | ea
    · exact .inr (e.symm.trans (congrArg _ ea))
    · exact .inl (e.symm.trans ((congrArg _ ea).trans (h.1 _)))
  have hm' : ∀ a, h'.seamOf (kE' (mate' a)) = h'.seamOf (kE' a) := fun a => by
    refine (h'.seamOf_eq_iff _ _).2 ?_
    have e : stateMate mate' (kE' a) = kE' (mate' a) := by simp [kE', stateMate, Sum.map_map]
    rcases (h'.seamOf_eq_iff (kE' a) _).1 rfl with ea | ea
    · exact .inr (e.symm.trans (congrArg _ ea))
    · exact .inl (e.symm.trans ((congrArg _ ea).trans (h'.1 _)))
  simp only [seamTwin, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_⟩
  · rintro (a | a)
    exacts [congrArg (fun z => Quot.mk _ (Sum.inl z)) (hm a),
      congrArg (fun z => Quot.mk _ (Sum.inr z)) (hm' a)]
  · rintro ((a | a) | (a | a))
    exacts [rfl, (Quot.sound ⟨_, rfl, rfl⟩).symm, Quot.sound ⟨_, rfl, rfl⟩, rfl]

/-- The label of a glued seam. -/
def SeamLabelling.toLabel (Λ : SeamLabelling mate mate' Z) :
    Quot ((stateSurface h join).SeamJoined (stateSurface h' join')) → Z :=
  Quot.lift (fun z => Λ.label (Sum.map (fun z => endKey z.1) (fun z => endKey z.1) z)) (by
    rintro _ _ ⟨x, rfl, rfl⟩
    have hmate : ∀ a, Λ.label (Sum.map mate mate' a) = Λ.label a :=
      fun a => Λ.step _ (List.mem_cons_self) a
    have key : ∀ e, Λ.label (.inl (endKey (h.seamOf e).1)) = Λ.label (.inl (endKey e))
        := fun e => by
      rcases (h.seamOf_eq_iff e _).1 rfl with ea | ea
      · rw [← ea]
      · conv_rhs => rw [ea]
        rw [show endKey (stateMate mate (h.seamOf e).1) = mate (endKey (h.seamOf e).1) by
          simp [endKey, stateMate, Sum.map_map]]
        exact (hmate (.inl _)).symm
    have key' : ∀ e, Λ.label (.inr (endKey (h'.seamOf e).1)) = Λ.label (.inr (endKey e)) :=
      fun e => by
      rcases (h'.seamOf_eq_iff e _).1 rfl with ea | ea
      · rw [← ea]
      · conv_rhs => rw [ea]
        rw [show endKey (stateMate mate' (h'.seamOf e).1) = mate' (endKey (h'.seamOf e).1) by
          simp [endKey, stateMate, Sum.map_map]]
        exact (hmate (.inr _)).symm
    show Λ.label (.inl (endKey (h.seamOf (.inr x)).1)) =
      Λ.label (.inr (endKey (h'.seamOf (.inl x)).1))
    rw [key, key']
    exact (Λ.step _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
      (.inl (endKey (.inr x)))).symm)

/-- The glued seam at an end has the label of the end. -/
theorem SeamLabelling.toLabel_endSeam (Λ : SeamLabelling mate mate' Z)
    (m : GlueEnd D D' D'' o o' o'' s s' s'') :
    Λ.toLabel (endSeam h h' join join' m) = Λ.label m := by
  have hmate : ∀ a, Λ.label (Sum.map mate mate' a) = Λ.label a :=
    fun a => Λ.step _ (List.mem_cons_self) a
  rcases m with a | a
  · show Λ.label (.inl (endKey (h.seamOf _).1)) = Λ.label (.inl a)
    rcases (h.seamOf_eq_iff (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') a) _).1 rfl with ea | ea
    · rw [← ea]
      simp [endKey, Sum.map_map]
    · have e : a = mate (endKey
          (h.seamOf (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') a)).1) := by
        have := congrArg endKey ea
        simpa [endKey, stateMate, Sum.map_map] using this
      exact (hmate (.inl _)).symm.trans (congrArg (fun b => Λ.label (.inl b)) e.symm)
  · show Λ.label (.inr (endKey (h'.seamOf _).1)) = Λ.label (.inr a)
    rcases (h'.seamOf_eq_iff (Sum.map (D'.markEquiv o' s') (D''.markEquiv o'' s'') a) _).1 rfl
      with ea | ea
    · rw [← ea]
      simp [endKey, Sum.map_map]
    · have e : a = mate' (endKey
          (h'.seamOf (Sum.map (D'.markEquiv o' s') (D''.markEquiv o'' s'') a)).1) := by
        have := congrArg endKey ea
        simpa [endKey, stateMate, Sum.map_map] using this
      exact (hmate (.inr _)).symm.trans (congrArg (fun b => Λ.label (.inr b)) e.symm)

/-- The glued seams are the labels. -/
def SeamLabelling.equiv (Λ : SeamLabelling mate mate' Z) :
    Quot ((stateSurface h join).SeamJoined (stateSurface h' join')) ≃ Z where
  toFun := Λ.toLabel
  invFun z := endSeam h h' join join' (Λ.rep z)
  left_inv := Quot.ind fun z => by
    have key : ∀ {a b}, EqvGen (fun a b => ∃ f ∈ seamTwin mate mate', f a = b) a b →
        endSeam h h' join join' a = endSeam h h' join join' b := by
      intro a b hab
      induction hab with
      | rel a b hf => obtain ⟨f, hf, rfl⟩ := hf; exact (endSeam_step f hf a).symm
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    refine (key (Λ.connected (Sum.map (fun z => endKey z.1) (fun z => endKey z.1) z))).symm.trans ?_
    rcases z with z | z
    · refine congrArg (fun w => Quot.mk _ (Sum.inl w)) ?_
      exact (h.seamOf_eq_iff _ z).2 (.inl (by simp [endKey, Sum.map_map]))
    · refine congrArg (fun w => Quot.mk _ (Sum.inr w)) ?_
      exact (h'.seamOf_eq_iff _ z).2 (.inl (by simp [endKey, Sum.map_map]))
  right_inv z := (Λ.toLabel_endSeam _).trans (Λ.label_rep z)

variable {L : PointLabelling mate join R} {L' : PointLabelling mate' join' R'}

/-- The glued label of the region at a side of a seam, read at an end. -/
def GlueLabelling.side (Γ : GlueLabelling L L' G) (m : GlueEnd D D' D'' o o' o'' s s' s'')
    (i : Bool) : G :=
  Sum.elim (fun a => Γ.glue (.inl (L.label (markPoint a i))))
    (fun a => Γ.glue (.inr (L'.label (markPoint a i)))) m

/-- The region at a side of the seam of an end has the glued label read there. -/
theorem GlueLabelling.toLabel_sideRegion (Γ : GlueLabelling L L' G)
    (m : GlueEnd D D' D'' o o' o'' s s' s'') (i : Bool) :
    Γ.toLabel ((stateSurface h join).sideRegion (stateSurface h' join') i
      (endSeam h h' join join' m)) = Γ.side m i := by
  rcases m with a | a
  · refine congrArg (fun r => Γ.glue (.inl r)) ((congrArg (L.equiv join)
      (mk_piecePoint_sidePiece h join _ i)).trans ?_)
    exact congrArg (fun x => L.label (markPoint x i)) (by simp [endKey, Sum.map_map])
  · refine congrArg (fun r => Γ.glue (.inr r)) ((congrArg (L'.equiv join')
      (mk_piecePoint_sidePiece h' join' _ i)).trans ?_)
    exact congrArg (fun x => L'.label (markPoint x i)) (by simp [endKey, Sum.map_map])

/-- **Two composites with the same labels of regions and seams are homeomorphic.** -/
theorem glue_isHomeomorphic_seams {E : PD} {oE : E.Orientation} {t : E.State}
    {mate₂ : D.StateMark o s ⊕ E.StateMark oE t → D.StateMark o s ⊕ E.StateMark oE t}
    {join₂ : TwoPoint D E → TwoPoint D E → Prop} {h₂ : IsSeamPairing (stateMate mate₂)}
    {mate₂' : E.StateMark oE t ⊕ D''.StateMark o'' s'' → E.StateMark oE t ⊕ D''.StateMark o'' s''}
    {join₂' : TwoPoint E D'' → TwoPoint E D'' → Prop} {h₂' : IsSeamPairing (stateMate mate₂')}
    {R₂ R₂' : Type} {L₂ : PointLabelling mate₂ join₂ R₂} {L₂' : PointLabelling mate₂' join₂' R₂'}
    (Γ : GlueLabelling L L' G) (Γ₂ : GlueLabelling L₂ L₂' G)
    (Λ : SeamLabelling mate mate' Z) (Λ₂ : SeamLabelling mate₂ mate₂' Z)
    (hbot : ∀ p, Γ.glue (.inl (L.label (inl p))) = Γ₂.glue (.inl (L₂.label (inl p))))
    (htop : ∀ p, Γ.glue (.inr (L'.label (inr p))) = Γ₂.glue (.inr (L₂'.label (inr p))))
    (hbotSeam : ∀ m, Λ.label (.inl (.inl m)) = Λ₂.label (.inl (.inl m)))
    (htopSeam : ∀ m, Λ.label (.inr (.inr m)) = Λ₂.label (.inr (.inr m)))
    (hside : ∀ z i, Γ.side (Λ.rep z) i = Γ₂.side (Λ₂.rep z) i)
    (heuler : ∀ C, ((stateSurface h₂ join₂).comp (stateSurface h₂' join₂')).euler
      (Γ₂.equiv.symm (Γ.equiv C)) = ((stateSurface h join).comp (stateSurface h' join')).euler C) :
    ((stateSurface h join).comp (stateSurface h' join')).IsHomeomorphic
      ((stateSurface h₂ join₂).comp (stateSurface h₂' join₂')) := by
  refine ⟨(Λ.equiv (h := h) (h' := h')).trans Λ₂.equiv.symm, Γ.equiv.trans Γ₂.equiv.symm,
    fun m => ?_, fun q => ?_, fun C => heuler C, fun C => ?_⟩
  · refine (Equiv.symm_apply_eq Λ₂.equiv).2 ?_
    rcases m with m | m
    · obtain ⟨mm, rfl⟩ := (D.markEquiv o s).surjective m
      exact (Λ.toLabel_endSeam (.inl (.inl mm))).trans
        ((hbotSeam mm).trans (Λ₂.toLabel_endSeam (.inl (.inl mm))).symm)
    · obtain ⟨mm, rfl⟩ := (D''.markEquiv o'' s'').surjective m
      exact (Λ.toLabel_endSeam (.inr (.inr mm))).trans
        ((htopSeam mm).trans (Λ₂.toLabel_endSeam (.inr (.inr mm))).symm)
  · refine (Equiv.symm_apply_eq Γ₂.equiv).2 ?_
    rcases q with c | c | ⟨z, i⟩
    · exact hbot (D.pieceRep o s (.inl c))
    · exact htop (D''.pieceRep o'' s'' (.inl c))
    · obtain ⟨y, rfl⟩ := (Λ.equiv (h := h) (h' := h') (join := join) (join'
        := join')).symm.surjective z
      show Γ.toLabel ((stateSurface h join).sideRegion (stateSurface h' join') i
          (endSeam h h' join join' (Λ.rep y))) =
        Γ₂.toLabel ((stateSurface h₂ join₂).sideRegion (stateSurface h₂' join₂') i
          (Λ₂.equiv.symm (Λ.equiv ((Λ.equiv (h := h) (h' := h') (join := join)
            (join' := join')).symm y))))
      rw [Equiv.apply_symm_apply]
      exact (Γ.toLabel_sideRegion _ i).trans ((hside y i).trans (Γ₂.toLabel_sideRegion _ i).symm)
  · show fiberSum (Sum.elim (fun _ => 0) fun _ => 0) _ _ =
      fiberSum (Sum.elim (fun _ => 0) fun _ => 0) _ _
    simp [fiberSum]

end Diagram.PD

end
