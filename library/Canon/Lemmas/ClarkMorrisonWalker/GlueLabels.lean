/-
Glued surfaces between states, compared by labels of points.
-/
import Canon.ClarkMorrisonWalker.Composition
import Canon.Lemmas.ClarkMorrisonWalker.PointClasses

/-!
# Glued surfaces between states read by labels

Two surfaces between states glued at a middle state have as regions the classes of the labels of
the two that the middle points join.  With labellings given by functions on the finitely many
points, two such composites with one seam are compared by finite checks.

## Main results

* `Diagram.PD.PointLabelling.ofReach`: a labelling from a function, checked by finitely many steps.
* `Diagram.PD.glue_isHomeomorphic`: two composites with the same labels and one seam are
  homeomorphic.
-/

noncomputable section

open scoped Classical

namespace Diagram.PD

open ClarkMorrisonWalker Function Sum Relation

section reach

variable {α : Type} [DecidableEq α]

/-- The elements that a number of steps by some maps reach from an element. -/
def reach (fs : List (α → α)) : ℕ → α → List α
  | 0, a => [a]
  | n + 1, a => (reach fs n a ++ fs.flatMap fun f => (reach fs n a).map f).dedup

/-- What the maps keep has one value on all that they reach. -/
theorem apply_eq_of_mem_reach {β : Type*} (g : α → β) (fs : List (α → α))
    (hg : ∀ f ∈ fs, ∀ x, g (f x) = g x) {n : ℕ} {a b : α} (h : b ∈ reach fs n a) : g b = g a := by
  induction n generalizing b with
  | zero => rw [List.mem_singleton.1 h]
  | succ n ih =>
    simp only [reach, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with h | ⟨f, hf, x, hx, rfl⟩
    exacts [ih h, (hg f hf x).trans (ih hx)]

end reach

variable {D D' D'' : PD} {o : D.Orientation} {o' : D'.Orientation} {o'' : D''.Orientation}
  {s : D.State} {s' : D'.State} {s'' : D''.State}
  {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
  {join : TwoPoint D D' → TwoPoint D D' → Prop} {R : Type}

/-- A labelling from a function on points: it is kept by every step, and from the representative
of each label the steps reach every point with that label. -/
def PointLabelling.ofReach [DecidableEq (TwoPoint D D')] (label : TwoPoint D D' → R)
    (rep : R → TwoPoint D D') (jump : TwoPoint D D' → TwoPoint D D') (n : ℕ)
    (hstep : ∀ p, label (D.pointEdge D' p) = label p ∧
      label (D.pointStop D' o o' s s' p) = label p ∧ label (pointSeam mate p) = label p)
    (hjoin : ∀ p q, join p q → label p = label q)
    (hjump : ∀ p, jump p = p ∨ join p (jump p) ∨ join (jump p) p)
    (hrep : ∀ r, label (rep r) = r)
    (hreach : ∀ p, p ∈ (reach [D.pointEdge D', D.pointStop D' o o' s s', pointSeam mate, jump] n
      (rep (label p))).toFinset) :
    PointLabelling mate join R where
  label := label
  step p q hpq := by
    rcases hpq with rfl | rfl | rfl | h
    exacts [(hstep p).1.symm, (hstep p).2.1.symm, (hstep p).2.2.symm, hjoin p q h]
  surjective r := ⟨rep r, hrep r⟩
  connected p q e := by
    have key : ∀ x, Quot.mk (PointStep mate join) x = Quot.mk _ (rep (label x)) := fun x => by
      refine apply_eq_of_mem_reach (Quot.mk (PointStep mate join)) _ ?_
        (List.mem_toFinset.1 (hreach x))
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨fun y => (Quot.sound (.inl rfl)).symm, fun y => (Quot.sound (.inr (.inl rfl))).symm,
        fun y => (Quot.sound (.inr (.inr (.inl rfl)))).symm, fun y => ?_⟩
      rcases hjump y with h | h | h
      exacts [congrArg _ h, (Quot.sound (.inr (.inr (.inr h)))).symm,
        Quot.sound (.inr (.inr (.inr h)))]
    exact Quot.eqvGen_exact ((key p).trans ((congrArg _ (congrArg rep e)).trans (key q).symm))

variable {mate' : D'.StateMark o' s' ⊕ D''.StateMark o'' s'' →
    D'.StateMark o' s' ⊕ D''.StateMark o'' s''}
  {join' : TwoPoint D' D'' → TwoPoint D' D'' → Prop} {R' G : Type}

/-- Labels of the two surfaces that a point of the middle diagram joins. -/
def MidStep (L : PointLabelling mate join R) (L' : PointLabelling mate' join' R')
    (a b : R ⊕ R') : Prop :=
  ∃ p, a = .inl (L.label (inr p)) ∧ b = .inr (L'.label (inl p))

/-- A map of the labels of two surfaces onto those of the glued surface: the classes that the
middle points generate. -/
structure GlueLabelling (L : PointLabelling mate join R) (L' : PointLabelling mate' join' R')
    (G : Type) where
  /-- The glued label. -/
  glue : R ⊕ R' → G
  middle : ∀ p, glue (.inl (L.label (inr p))) = glue (.inr (L'.label (inl p)))
  surjective : Surjective glue
  connected : ∀ a b, glue a = glue b → EqvGen (MidStep L L') a b

/-- A map of labels from finitely many checks: from the representative of each glued label the
middle points reach every label over it. -/
def GlueLabelling.ofReach [DecidableEq (R ⊕ R')] [Fintype (D'.Dart ⊕ Fin D'.loops)]
    (L : PointLabelling mate join R) (L' : PointLabelling mate' join' R')
    (glue : R ⊕ R' → G) (rep : G → R ⊕ R') (jumps : List (R ⊕ R' → R ⊕ R')) (n : ℕ)
    (middle : ∀ p, glue (.inl (L.label (inr p))) = glue (.inr (L'.label (inl p))))
    (hjumps : ∀ f ∈ jumps, ∀ a, f a = a ∨ ∃ p,
      (a = .inl (L.label (inr p)) ∧ f a = .inr (L'.label (inl p))) ∨
        (f a = .inl (L.label (inr p)) ∧ a = .inr (L'.label (inl p))))
    (hrep : ∀ g, glue (rep g) = g) (hreach : ∀ a, a ∈ (reach jumps n (rep (glue a))).toFinset) :
    GlueLabelling L L' G where
  glue := glue
  middle := middle
  surjective g := ⟨rep g, hrep g⟩
  connected a b e := by
    have key : ∀ x, Quot.mk (MidStep L L') x = Quot.mk _ (rep (glue x)) := fun x => by
      refine apply_eq_of_mem_reach (Quot.mk (MidStep L L')) jumps (fun f hf y => ?_)
        (List.mem_toFinset.1 (hreach x))
      rcases hjumps f hf y with h | ⟨p, h | h⟩
      exacts [congrArg _ h, (Quot.sound ⟨p, h.1, h.2⟩).symm, Quot.sound ⟨p, h.1, h.2⟩]
    exact Quot.eqvGen_exact ((key a).trans ((congrArg _ (congrArg rep e)).trans (key b).symm))

variable {h : IsSeamPairing (stateMate mate)} {h' : IsSeamPairing (stateMate mate')}
  {L : PointLabelling mate join R} {L' : PointLabelling mate' join' R'}

/-- The glued label of a glued region. -/
def GlueLabelling.toLabel (Γ : GlueLabelling L L' G) :
    Quot ((stateSurface h join).RegionJoined (stateSurface h' join')) → G :=
  Quot.lift (fun a => Γ.glue (Sum.map (regionLabelEquiv h join L) (regionLabelEquiv h' join' L') a))
    (by
      rintro a b (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      · exact Γ.middle (D'.pieceRep o' s' (.inl c))
      · show Γ.glue (.inl (L.label (piecePoint (sidePiece h.seamOf (.inr m) i)))) =
          Γ.glue (.inr (L'.label (piecePoint (sidePiece h'.seamOf (.inl m) i))))
        rw [show L.label (piecePoint (sidePiece h.seamOf (.inr m) i)) =
            L.label (markPoint (endKey (.inr m)) i) from
              congrArg (L.equiv join) (mk_piecePoint_sidePiece h join _ _),
          show L'.label (piecePoint (sidePiece h'.seamOf (.inl m) i)) =
            L'.label (markPoint (endKey (.inl m)) i) from
              congrArg (L'.equiv join') (mk_piecePoint_sidePiece h' join' _ _)]
        exact Γ.middle _)

/-- Labels joined by a middle point are glued regions joined. -/
theorem GlueLabelling.mk_eq_of_midStep {a b : R ⊕ R'} (hab : MidStep L L' a b) :
    Quot.mk ((stateSurface h join).RegionJoined (stateSurface h' join'))
        (Sum.map (regionLabelEquiv h join L).symm (regionLabelEquiv h' join' L').symm a) =
      Quot.mk _ (Sum.map (regionLabelEquiv h join L).symm (regionLabelEquiv h' join' L').symm b) := by
  obtain ⟨p, rfl, rfl⟩ := hab
  obtain ⟨x, hx⟩ := exists_liesOn (o := o') (s := s') p
  have e : (regionLabelEquiv h join L).symm (L.label (inr p)) =
      (stateSurface h join).regionOf (endPiece h.seamOf (.inr x)) :=
    (Equiv.symm_apply_eq _).2
      (congrArg (L.equiv join) (mk_piecePoint_endPiece h join (.inr hx))).symm
  have e' : (regionLabelEquiv h' join' L').symm (L'.label (inl p)) =
      (stateSurface h' join').regionOf (endPiece h'.seamOf (.inl x)) :=
    (Equiv.symm_apply_eq _).2
      (congrArg (L'.equiv join') (mk_piecePoint_endPiece h' join' (.inl hx))).symm
  rw [Sum.map_inl, Sum.map_inr, e, e']
  rcases x with c | x
  · exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
  · exact Quot.sound (.inr ⟨.inl x.1, x.2, rfl, rfl⟩)

/-- The regions of a glued surface are the glued labels. -/
def GlueLabelling.equiv (Γ : GlueLabelling L L' G) :
    Quot ((stateSurface h join).RegionJoined (stateSurface h' join')) ≃ G :=
  Equiv.ofBijective Γ.toLabel ⟨by
      rintro ⟨a⟩ ⟨b⟩ e
      have hr := Γ.connected _ _ e
      have : ∀ {u v}, EqvGen (MidStep L L') u v →
          Quot.mk ((stateSurface h join).RegionJoined (stateSurface h' join'))
            (Sum.map (regionLabelEquiv h join L).symm (regionLabelEquiv h' join' L').symm u) =
          Quot.mk _ (Sum.map (regionLabelEquiv h join L).symm
            (regionLabelEquiv h' join' L').symm v) := by
        intro u v huv
        induction huv with
        | rel u v huv => exact GlueLabelling.mk_eq_of_midStep huv
        | refl u => rfl
        | symm u v _ ih => exact ih.symm
        | trans u v w _ _ ih ih' => exact ih.trans ih'
      simpa [Sum.map_map] using this hr,
    fun g => by
      obtain ⟨a, ha⟩ := Γ.surjective g
      exact ⟨Quot.mk _ (Sum.map (regionLabelEquiv h join L).symm
        (regionLabelEquiv h' join' L').symm a), by simpa [toLabel, Sum.map_map] using ha⟩⟩

/-- The Euler characteristic of a glued label: two less the curves of each label over it, less one
for each middle interval in it. -/
def GlueLabelling.eulerValue [Fintype R] [Fintype R'] [DecidableEq R] [DecidableEq R']
    [DecidableEq G] (Γ : GlueLabelling L L' G) {K K' : Type} [Fintype K] [Fintype K'] (ρ : K → R)
    (ρ' : K' → R') (g : G) : ℤ :=
  (∑ r, if Γ.glue (.inl r) = g then 2 - ((Finset.univ.filter fun k => ρ k = r).card : ℤ) else 0) +
    (∑ r, if Γ.glue (.inr r) = g then 2 - ((Finset.univ.filter fun k => ρ' k = r).card : ℤ)
      else 0) -
      ((Finset.univ.filter fun x : {c : D'.Crossing // D'.IsDisorientedAt o' s' c} × Bool =>
        Γ.glue (.inl (L.label (inr (inl (D'.markDart o' s' ((x.1, false), x.2)).1)))) = g).card : ℤ)

/-- The Euler characteristics of a glued surface are those of its labels. -/
theorem GlueLabelling.euler_comp [Fintype R] [Fintype R'] [DecidableEq R] [DecidableEq R']
    [DecidableEq G] (Γ : GlueLabelling L L' G) {K K' : Type} [Fintype K] [Fintype K'] {ρ : K → R}
    {ρ' : K' → R'} (M : PointLabelling mate (fun _ _ => False) K)
    (M' : PointLabelling mate' (fun _ _ => False) K') (hρ : ∀ p, ρ (M.label p) = L.label p)
    (hρ' : ∀ p, ρ' (M'.label p) = L'.label p)
    (C : Quot ((stateSurface h join).RegionJoined (stateSurface h' join'))) :
    ((stateSurface h join).comp (stateSurface h' join')).euler C =
      Γ.eulerValue ρ ρ' (Γ.equiv C) := by
  show DisorientedSurface.glueEuler _ _ C = _
  have hC : ∀ a, Quot.mk ((stateSurface h join).RegionJoined (stateSurface h' join')) a = C ↔
      Γ.toLabel (Quot.mk _ a) = Γ.equiv C := fun a => (Γ.equiv.injective.eq_iff).symm
  have := Fintype.ofEquiv R (regionLabelEquiv h join L).symm
  have := Fintype.ofEquiv R' (regionLabelEquiv h' join' L').symm
  let _ : Fintype ((D'.disorientedSmoothing o' s').Source × Bool) :=
    inferInstanceAs (Fintype ({c : D'.Crossing // D'.IsDisorientedAt o' s' c} × Bool))
  unfold DisorientedSurface.glueEuler GlueLabelling.eulerValue fiberSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Fintype.sum_equiv (regionLabelEquiv h join L) _ _ fun r => ?_
    rw [Sum.elim_inl, euler_stateSurface h join L M ρ hρ, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact if_congr (hC _) rfl rfl
  · refine Fintype.sum_equiv (regionLabelEquiv h' join' L') _ _ fun r => ?_
    rw [Sum.elim_inr, euler_stateSurface h' join' L' M' ρ' hρ', ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact if_congr (hC _) rfl rfl
  · rw [← Finset.sum_boole]
    refine Fintype.sum_equiv (Equiv.refl _) _ _ fun x => ?_
    refine if_congr ((hC _).trans (iff_of_eq (congrArg (· = _) ?_))) rfl rfl
    exact congrArg (fun r => Γ.glue (.inl r))
      (congrArg (L.equiv join) (mk_piecePoint_sidePiece h join (.inr (.inl x.1)) x.2))

/-- **Two composites with the same glued labels and one seam are homeomorphic.** -/
theorem glue_isHomeomorphic {E : PD} {oE : E.Orientation} {t : E.State}
    {mate₂ : D.StateMark o s ⊕ E.StateMark oE t → D.StateMark o s ⊕ E.StateMark oE t}
    {join₂ : TwoPoint D E → TwoPoint D E → Prop} {h₂ : IsSeamPairing (stateMate mate₂)}
    {mate₂' : E.StateMark oE t ⊕ D''.StateMark o'' s'' → E.StateMark oE t ⊕ D''.StateMark o'' s''}
    {join₂' : TwoPoint E D'' → TwoPoint E D'' → Prop} {h₂' : IsSeamPairing (stateMate mate₂')}
    {R₂ R₂' : Type} {L₂ : PointLabelling mate₂ join₂ R₂} {L₂' : PointLabelling mate₂' join₂' R₂'}
    (Γ : GlueLabelling L L' G) (Γ₂ : GlueLabelling L₂ L₂' G)
    (hbot : ∀ p, Γ.glue (.inl (L.label (inl p))) = Γ₂.glue (.inl (L₂.label (inl p))))
    (htop : ∀ p, Γ.glue (.inr (L'.label (inr p))) = Γ₂.glue (.inr (L₂'.label (inr p))))
    (hseam : Subsingleton (Quot ((stateSurface h join).SeamJoined (stateSurface h' join'))))
    (hseam₂ : Subsingleton (Quot ((stateSurface h₂ join₂).SeamJoined (stateSurface h₂' join₂'))))
    (m₀ : (D''.disorientedSmoothing o'' s'').Mark)
    (heuler : ∀ C, ((stateSurface h₂ join₂).comp (stateSurface h₂' join₂')).euler
      (Γ₂.equiv.symm (Γ.equiv C)) = ((stateSurface h join).comp (stateSurface h' join')).euler C) :
    ((stateSurface h join).comp (stateSurface h' join')).IsHomeomorphic
      ((stateSurface h₂ join₂).comp (stateSurface h₂' join₂')) := by
  let f := stateSurface h join
  let g := stateSurface h' join'
  let f₂ := stateSurface h₂ join₂
  let g₂ := stateSurface h₂' join₂'
  let eZ : Quot (f.SeamJoined g) ≃ Quot (f₂.SeamJoined g₂) :=
    { toFun := fun _ => f₂.glueSeamOf g₂ (.inr m₀)
      invFun := fun _ => f.glueSeamOf g (.inr m₀)
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  refine ⟨eZ, Γ.equiv.trans Γ₂.equiv.symm, fun _ => hseam₂.elim _ _, fun q => ?_,
    fun C => heuler C, fun C => ?_⟩
  · refine (Equiv.symm_apply_eq Γ₂.equiv).2 ?_
    rcases q with c | c | ⟨z, i⟩
    · exact hbot (D.pieceRep o s (.inl c))
    · exact htop (D''.pieceRep o'' s'' (.inl c))
    · obtain rfl : z = f.glueSeamOf g (.inr m₀) := hseam.elim _ _
      show Γ.glue (.inr (L'.label (piecePoint (sidePiece h'.seamOf (.inr m₀) i)))) =
        Γ₂.glue (.inr (L₂'.label (piecePoint (sidePiece h₂'.seamOf (.inr m₀) i))))
      rw [show L'.label (piecePoint (sidePiece h'.seamOf (.inr m₀) i)) =
          L'.label (markPoint (endKey (.inr m₀)) i) from
            congrArg (L'.equiv join') (mk_piecePoint_sidePiece h' join' _ _),
        show L₂'.label (piecePoint (sidePiece h₂'.seamOf (.inr m₀) i)) =
          L₂'.label (markPoint (endKey (.inr m₀)) i) from
            congrArg (L₂'.equiv join₂') (mk_piecePoint_sidePiece h₂' join₂' _ _)]
      exact htop _
  · show fiberSum (Sum.elim (fun _ => 0) fun _ => 0) _ _ =
      fiberSum (Sum.elim (fun _ => 0) fun _ => 0) _ _
    simp [fiberSum]

/-- Ends of seams of two surfaces to be glued: the two marks of one seam, or one middle mark. -/
def seamTwin (mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s')
    (mate' : D'.StateMark o' s' ⊕ D''.StateMark o'' s'' →
      D'.StateMark o' s' ⊕ D''.StateMark o'' s'') :
    List ((D.StateMark o s ⊕ D'.StateMark o' s') ⊕ (D'.StateMark o' s' ⊕ D''.StateMark o'' s'') →
      (D.StateMark o s ⊕ D'.StateMark o' s') ⊕ (D'.StateMark o' s' ⊕ D''.StateMark o'' s'')) :=
  [Sum.map mate mate',
    Sum.elim (Sum.elim (fun m => .inl (.inl m)) fun m => .inr (.inl m))
      (Sum.elim (fun m => .inl (.inr m)) fun m => .inr (.inr m))]

/-- A glued surface has one seam if mates and middle marks reach every end from one end. -/
theorem subsingleton_glueSeam
    (m₀ : (D.StateMark o s ⊕ D'.StateMark o' s') ⊕ (D'.StateMark o' s' ⊕ D''.StateMark o'' s''))
    (n : ℕ) (hreach : ∀ m, m ∈ (reach (seamTwin mate mate') n m₀).toFinset) :
    Subsingleton (Quot ((stateSurface h join).SeamJoined (stateSurface h' join'))) := by
  let f := stateSurface h join
  let g := stateSurface h' join'
  let kE : D.StateMark o s ⊕ D'.StateMark o' s' → _ :=
    Sum.map (D.markEquiv o s) (D'.markEquiv o' s')
  let kE' : D'.StateMark o' s' ⊕ D''.StateMark o'' s'' → _ :=
    Sum.map (D'.markEquiv o' s') (D''.markEquiv o'' s'')
  let cls : (D.StateMark o s ⊕ D'.StateMark o' s') ⊕ (D'.StateMark o' s' ⊕ D''.StateMark o'' s'') →
      Quot (f.SeamJoined g) :=
    fun m => Quot.mk _ (Sum.map (fun a => h.seamOf (kE a)) (fun a => h'.seamOf (kE' a)) m)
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
  have all : ∀ m, cls m = cls m₀ := fun m => by
    refine apply_eq_of_mem_reach cls _ ?_ (List.mem_toFinset.1 (hreach m))
    simp only [seamTwin, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_⟩
    · rintro (a | a)
      exacts [congrArg (fun z => Quot.mk _ (Sum.inl z)) (hm a),
        congrArg (fun z => Quot.mk _ (Sum.inr z)) (hm' a)]
    · rintro ((a | a) | (a | a))
      exacts [rfl, (Quot.sound ⟨_, rfl, rfl⟩).symm, Quot.sound ⟨_, rfl, rfl⟩, rfl]
  refine ⟨fun z z' => ?_⟩
  have hz : ∀ z : Quot (f.SeamJoined g), z = cls m₀ := by
    refine Quot.ind fun z => ?_
    rcases z with z | z
    · refine (congrArg (fun w => Quot.mk _ (Sum.inl w)) ?_).trans (all (.inl (endKey z.1)))
      exact ((h.seamOf_eq_iff _ z).2 (.inl (by simp [kE, endKey, Sum.map_map]))).symm
    · refine (congrArg (fun w => Quot.mk _ (Sum.inr w)) ?_).trans (all (.inr (endKey z.1)))
      exact ((h'.seamOf_eq_iff _ z).2 (.inl (by simp [kE', endKey, Sum.map_map]))).symm
  exact (hz z).trans (hz z').symm

end Diagram.PD

end
