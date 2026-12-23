/-
Closed seams around discs in surfaces given by tables.
-/
import Canon.Lemmas.ClarkMorrisonWalker.FreeSphere
import Canon.Lemmas.ClarkMorrisonWalker.TableLabels

/-!
# Closed seams around discs in surfaces given by tables

A small closed seam around a disc with at most one dot may be removed, the dot passing to the
region around it, at the price of a power of `ω`.  For two surfaces between states given by tables
that glue to a surface with one seam, closed, around such a disc, the composite is that power times
the surface without that seam.

## Main results

* `ClarkMorrisonWalker.seamDiscUnit`: the power of `ω`.
* `ClarkMorrisonWalker.ofSurface_seamDisc`: the seam in a surface.
* `ClarkMorrisonWalker.TableLabels.ofSurface_comp_eq_seamDisc`: the composite of tables.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum Function LocalPicture DisorientedSurface

variable {S T : DisorientedSmoothing} {R : Type} [CommRing R] {ω : Rˣ}

/-- The factor of a closed seam around a disc with `k ≤ 1` dots whose dots pass to the region around
it: `ω` if the fringe points into a disc without a dot or out of one with a dot, else `ω⁻¹`. -/
def seamDiscUnit (ω : Rˣ) (b : Bool) (k : ℕ) : Rˣ := if b = (k == 0) then ω else ω⁻¹

/-- **A closed seam around a disc in a surface may be removed**, at most one dot of the disc passing
to the region around it, for a power of `ω`. -/
theorem ofSurface_seamDisc (X : DisorientedSurface S T) [Fintype X.Region] (ρ : Unit → X.Region)
    (b : Bool) (k : ℕ) (hk : k ≤ 1) :
    (DisCob.ofSurface ((X.puncture ρ).comp
        (((seamDisc b).withDots fun r : Bool => if r then k else 0).insertPicture T)) :
        (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      (seamDiscUnit ω b k : R) •
        DisCob.ofSurface (X.withDots fun x => X.dots x + if ρ () = x then k else 0) := by
  let _ : Fintype (seamDisc b).Region := (inferInstance : Fintype Bool)
  let outer : DisorientedSurface _ DisorientedSmoothing.empty :=
    (seamDisc b).withDots fun r : Bool => if r then 0 else k
  let u : Rˣ := if b then ω else ω⁻¹
  let v : Rˣ := if k = 0 then 1 else u⁻¹ * u⁻¹
  have hout : ∀ U, (DisCob.ofSurface
      (((seamDisc b).withDots fun r : Bool => if r then k else 0).insertPicture U) :
      (DisCob.of _ : DisCob R ω) ⟶ DisCob.of U) =
        (v : R) • DisCob.ofSurface (outer.insertPicture U) := by
    intro U
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · refine Eq.trans ?_ (one_smul R _).symm
      exact congrArg (fun d => DisCob.ofSurface (((seamDisc b).withDots d).insertPicture U))
        (funext fun r => by cases r <;> rfl)
    cases b
    · refine (one_smul R _).symm.trans ?_
      rw [show (1 : R) = (v : R) * ((ω⁻¹ : Rˣ) : R) ^ 2 by
          rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_one]
          exact congrArg Units.val (by simp [v, u, sq]), ← smul_smul]
      exact congrArg ((v : R) • ·) (SplitSlide.ofSurface_insertPicture_eq
        (a := ((ω⁻¹ : Rˣ) : R) ^ 2)
        (P := (seamDisc false).withDots fun r : Bool => if r then 0 else 1)
        (Q := (seamDisc false).withDots fun r : Bool => if r then 1 else 0)
        (by simp [localRelations]) U).symm
    · refine (SplitSlide.ofSurface_insertPicture_eq (a := (v : R))
        (P := (seamDisc true).withDots fun r : Bool => if r then 1 else 0)
        (Q := (seamDisc true).withDots fun r : Bool => if r then 0 else 1) ?_ U)
      simp [localRelations, v, u, sq]
  have hdisc : ∀ U, (DisCob.ofSurface ((seamDisc b).insertPicture U) :
      (DisCob.of _ : DisCob R ω) ⟶ DisCob.of U) =
        (u : R) • DisCob.ofSurface (disc.insertPicture U) := by
    intro U
    refine SplitSlide.ofSurface_insertPicture_eq (Q := disc) (a := (u : R)) ?_ U
    cases b <;> simp [localRelations, u]
  let X' := X.withDots fun x => X.dots x + if ρ () = x then k else 0
  let _ : Fintype X'.Region := (inferInstance : Fintype X.Region)
  have hmove : ((X.puncture ρ).comp (outer.insertPicture T)).IsHomeomorphic
      ((X'.puncture ρ).comp ((seamDisc b).insertPicture T)) := by
    let eR : ((X.puncture ρ).comp (outer.insertPicture T)).Region ≃
        ((X'.puncture ρ).comp ((seamDisc b).insertPicture T)).Region :=
      by set_option smartUnfolding false in exact Equiv.refl _
    refine ⟨Equiv.refl _, eR, fun _ => rfl, ?_, fun _ => ?_, ?_⟩
    · intro p
      set_option smartUnfolding false in rcases p with c | c | ⟨z, i⟩ <;> rfl
    · set_option smartUnfolding false in exact rfl
    intro r
    let _ : Fintype T.Circle := Fintype.ofFinite _
    let _ : Fintype T.Source := Fintype.ofFinite _
    have key : ∀ (Y : Type) (q : X.Region ⊕ ((T.Circle ⊕ T.Source × Bool) ⊕ Bool) → Y),
        q (inl (ρ ())) = q (inr (inr false)) → ∀ r : Y,
          fiberSum (Sum.elim (fun x => X.dots x + if ρ () = x then k else 0)
            (Sum.elim (fun _ => 0) fun _ => 0)) q r =
          fiberSum (Sum.elim X.dots
            (Sum.elim (fun _ => 0) fun i : Bool => if i then 0 else k)) q r := by
      intro Y q hq r
      simp only [fiberSum, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_bool]
      simp [Finset.sum_add_distrib, ite_add_zero, ← ite_and, ← hq]
      rw [Finset.sum_eq_single (ρ ()) (fun x _ hx => if_neg fun hh => hx hh.2.symm) (by simp)]
      exact if_congr (and_iff_left rfl) rfl rfl
    show fiberSum _ _ _ = fiberSum _ _ _
    set_option smartUnfolding false in
      exact key _ (Quot.mk ((X.puncture ρ).RegionJoined (outer.insertPicture T)))
        (Quot.sound (.inl ⟨inr (), rfl, rfl⟩)) r
  have hround : ((X'.puncture ρ).comp (disc.insertPicture T)).IsHomeomorphic X' := by
    let _ : IsEmpty disc.Seam := inferInstanceAs (IsEmpty PEmpty)
    let _ : Fintype disc.Region := (inferInstance : Fintype Unit)
    refine X'.puncture_comp_isHomeomorphic ρ _ (Equiv.refl _) (fun _ => rfl) id id ρ (fun _ => rfl)
      (fun p => by rcases p with c | c | z <;> rfl) (fun _ => rfl) (fun p => ⟨p, rfl⟩)
      (fun _ => rfl) (fun x => ?_) fun x => ?_
    · simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      show _ = _ - _ + ∑ p : Unit, _
      simp [disc, discs]
    · show (X.dots x + if ρ () = x then k else 0) = _ + ∑ _p : Unit, _
      simp only [id_eq, disc, discs, ite_self, Finset.sum_const_zero, add_zero]
      exact ((Finset.sum_ite_eq' Finset.univ x X'.dots).trans (if_pos (Finset.mem_univ x))).symm
  rw [← SplitSlide.ofSurface_comp (DisorientedSurface.IsHomeomorphic.rfl' _), hout,
    Linear.comp_smul, SplitSlide.ofSurface_comp hmove,
    ← SplitSlide.ofSurface_comp (DisorientedSurface.IsHomeomorphic.rfl' _), hdisc,
    Linear.comp_smul, SplitSlide.ofSurface_comp hround, smul_smul, ← Units.val_mul]
  congr 2
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals cases b <;> simp [v, u, seamDiscUnit]

namespace TableLabels

open Diagram Diagram.PD

variable {D D' D'' : PD} {o : D.Orientation} {o' : D'.Orientation} {o'' : D''.Orientation}
  {s : D.State} {s' : D'.State} {s'' : D''.State}
  {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
  {mate' : D'.StateMark o' s' ⊕ D''.StateMark o'' s'' →
    D'.StateMark o' s' ⊕ D''.StateMark o'' s''}
  {mate₀ : D.StateMark o s ⊕ D''.StateMark o'' s'' → D.StateMark o s ⊕ D''.StateMark o'' s''}
  {join : TwoPoint D D' → TwoPoint D D' → Prop}
  {join' : TwoPoint D' D'' → TwoPoint D' D'' → Prop}
  {join₀ : TwoPoint D D'' → TwoPoint D D'' → Prop}
  {h : IsSeamPairing (stateMate mate)} {h' : IsSeamPairing (stateMate mate')}
  {h₀ : IsSeamPairing (stateMate mate₀)}
  {n n' n₀ k k' k₀ G : ℕ}
  {L : PointLabelling mate join (Fin n)} {L' : PointLabelling mate' join' (Fin n')}
  {L₀ : PointLabelling mate₀ join₀ (Fin n₀)}

/-- Dots given by the labels of the regions. -/
abbrev dotted {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State} {s' : D'.State}
    {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
    {join : TwoPoint D D' → TwoPoint D D' → Prop} {n : ℕ} (h : IsSeamPairing (stateMate mate))
    (L : PointLabelling mate join (Fin n)) (d : Fin n → ℕ) :
    DisorientedSurface (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' s') :=
  (stateSurface h join).withDots fun r => d (regionLabelEquiv h join L r)

/-- **Neck cutting for tables**: a surface with joins between the regions labelled `l` and `r` of
a surface with fewer joins is the sum of the two with one dot on one of them. -/
theorem ofSurface_eq_neck {J J' : D.Dart → D'.Dart → Bool}
    (h : IsSeamPairing (stateMate mate)) (L : PointLabelling mate (dartJoin J) (Fin n))
    (l r : Fin n) (hne : l ≠ r) (hmono : ∀ u v, J u v = true → J' u v = true)
    (hnew : ∀ u v, J' u v = true →
      J u v = true ∨ L.label (inl (inl u)) = l ∧ L.label (inr (inl v)) = r)
    (hlr : ∃ u v, J' u v = true ∧ L.label (inl (inl u)) = l ∧ L.label (inr (inl v)) = r) :
    (DisCob.ofSurface (stateSurface h (dartJoin J')) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      DisCob.ofSurface (dotted h L (Pi.single l 1)) +
        DisCob.ofSurface (dotted h L (Pi.single r 1)) := by
  let A := regionLabelEquiv h (dartJoin J) L
  have key : ∀ {p a}, LiftRel (D.LiesOnPiece o s) (D'.LiesOnPiece o' s') p a →
      A ((stateSurface h (dartJoin J)).regionOf (endPiece h.seamOf a)) = L.label p := fun ha =>
    congrArg (L.equiv _) (mk_piecePoint_endPiece h _ ha)
  have hsingle : ∀ g : Fin n,
      (Pi.single (A.symm g) 1 : (stateSurface h (dartJoin J)).Region → ℕ) =
        fun x => (Pi.single g 1 : Fin n → ℕ) (A x) :=
    fun g => funext fun x => by
      simp only [Pi.single_apply]
      exact if_congr A.eq_symm_apply rfl rfl
  have hne' : A.symm l ≠ A.symm r := fun e => hne (A.symm.injective e)
  refine (ofSurface_ofJoins_neck h hne' ?_ ?_ ?_).trans ?_
  · rintro a b ⟨p, q, ⟨u, v, rfl, rfl, e⟩, ha, hb⟩
    exact ⟨_, _, ⟨u, v, rfl, rfl, hmono u v e⟩, ha, hb⟩
  · rintro a b ⟨p, q, ⟨u, v, rfl, rfl, e⟩, ha, hb⟩
    refine (hnew u v e).imp (fun e' => ⟨_, _, ⟨u, v, rfl, rfl, e'⟩, ha, hb⟩) fun e' => ?_
    exact ⟨(A.eq_symm_apply).2 ((key ha).trans e'.1), (A.eq_symm_apply).2 ((key hb).trans e'.2)⟩
  · obtain ⟨u, v, e, hu, hv⟩ := hlr
    obtain ⟨a, ha⟩ := exists_liftRel (o := o) (s := s) (o' := o') (s' := s') (inl (inl u))
    obtain ⟨b, hb⟩ := exists_liftRel (o := o) (s := s) (o' := o') (s' := s') (inr (inl v))
    exact ⟨a, b, ⟨_, _, ⟨u, v, rfl, rfl, e⟩, ha, hb⟩, (A.eq_symm_apply).2 ((key ha).trans hu),
      (A.eq_symm_apply).2 ((key hb).trans hv)⟩
  · exact congrArg₂ (fun f₁ f₂ => DisCob.ofSurface ((stateSurface h (dartJoin J)).withDots f₁) +
      DisCob.ofSurface ((stateSurface h (dartJoin J)).withDots f₂)) (hsingle l) (hsingle r)

/-- **A composite with a closed seam around a disc is a power of `ω` times the surface without the
seam**: the middle labels `e` are those of the regions other than the disc. -/
theorem ofSurface_comp_eq_seamDisc [IsEmpty (EndMark (D.disorientedSmoothing o s)
      (D''.disorientedSmoothing o'' s''))]
    (Γ : GlueLabelling L L' (Fin G)) (Λ : SeamLabelling mate mate' (Fin 1))
    (M : PointLabelling mate (fun _ _ => False) (Fin k))
    (M' : PointLabelling mate' (fun _ _ => False) (Fin k'))
    (M₀ : PointLabelling mate₀ (fun _ _ => False) (Fin k₀))
    (ρ : Fin k → Fin n) (ρ' : Fin k' → Fin n') (ρ₀ : Fin k₀ → Fin n₀)
    (hρ : ∀ p, ρ (M.label p) = L.label p) (hρ' : ∀ p, ρ' (M'.label p) = L'.label p)
    (hρ₀ : ∀ p, ρ₀ (M₀.label p) = L₀.label p)
    (d : Fin n → ℕ) (d' : Fin n' → ℕ) (d₀ : Fin n₀ → ℕ) (dot : ℕ) (hdot : dot ≤ 1)
    (e : Fin n₀ → Fin G) (e' : Fin G → Option (Fin n₀)) (inner : Fin G) (r₀ : Fin n₀) (b : Bool)
    (he : ∀ g, (e' g).elim inner e = g) (he' : ∀ r, e' (e r) = some r) (hinner : e' inner = none)
    (hin : Γ.side (Λ.rep 0) b = inner) (hout : Γ.side (Λ.rep 0) (!b) = e r₀)
    (hbot : ∀ p, Γ.glue (inl (L.label (inl p))) = e (L₀.label (inl p)))
    (htop : ∀ p, Γ.glue (inr (L'.label (inr p))) = e (L₀.label (inr p)))
    (heuler : ∀ g, Γ.eulerValue ρ ρ' g = (e' g).elim 1 fun r =>
      2 - ((Finset.univ.filter fun i => ρ₀ i = r).card : ℤ) - if r₀ = r then 1 else 0)
    (hdots : ∀ g, (∑ x, if Γ.glue (inl x) = g then d x else 0) +
      (∑ x, if Γ.glue (inr x) = g then d' x else 0) = (e' g).elim dot d₀) :
    (DisCob.ofSurface (dotted h L d) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (dotted h' L' d') =
      (seamDiscUnit ω b dot : R) •
        DisCob.ofSurface (dotted h₀ L₀ fun r => d₀ r + if r₀ = r then dot else 0) := by
  let X : DisorientedSurface (D.disorientedSmoothing o s) (D''.disorientedSmoothing o'' s'') :=
    dotted h₀ L₀ d₀
  let A := regionLabelEquiv h₀ join₀ L₀
  let _ : Fintype X.Region := Fintype.ofEquiv (Fin n₀) A.symm
  let _ : IsEmpty X.Seam := ⟨fun z => IsEmpty.false z.1⟩
  let ρX : Unit → X.Region := fun _ => A.symm r₀
  let P : DisorientedSurface _ DisorientedSmoothing.empty :=
    (seamDisc b).withDots fun r : Bool => if r then dot else 0
  let _ : Fintype P.Region := (inferInstance : Fintype Bool)
  let C := (dotted h L d).comp (dotted h' L' d')
  let E : Quot ((stateSurface h join).RegionJoined (stateSurface h' join')) ≃ Fin G := Γ.equiv
  let Z : Quot ((stateSurface h join).SeamJoined (stateSurface h' join')) ≃ Fin 1 :=
    Λ.equiv (h := h) (h' := h') (join := join) (join' := join')
  let π : Bool → Fin G := fun p => if p then inner else e r₀
  have he₂ : ∀ r : Bool ⊕ Fin n₀, e' (Sum.elim π e r) =
      Sum.elim (fun p => if p then none else some r₀) some r := by
    rintro (p | r)
    · cases p <;> simp [π, hinner, he']
    · exact he' r
  let κ' : C.Region → X.Region ⊕ P.Region := fun g =>
    (e' (E g)).elim (inr true) fun r => inl (A.symm r)
  have hside : ∀ y i, E (C.regionOf (inr (inr (Z.symm y, i)))) =
      if i = b then inner else e r₀ := fun y i => by
    obtain rfl : y = 0 := Subsingleton.elim _ _
    refine (Γ.toLabel_sideRegion (Λ.rep 0) i).trans ?_
    cases i <;> cases b <;> first | exact hin | exact hout
  have hz : ∀ z : C.Seam, z = Z.symm 0 := fun z =>
    Z.injective (Subsingleton.elim _ _)
  have hh : ((X.puncture ρX).comp (P.insertPicture _)).IsHomeomorphic C := by
    refine X.puncture_comp_picture ρX P (fun z => isEmptyElim z) (fun _ => Z.symm 0)
      (fun _ => inr ()) (fun r => E.symm (e (A r))) (fun p => E.symm (π p)) κ'
      (fun z => (hz z).symm) ?_ (fun m => isEmptyElim m) (fun g => ?_) (fun p => ?_)
      (fun u => ?_) (fun z i => ?_) (fun a => ?_) (fun g => ?_) fun g => ?_
    · rintro (z | z)
      exacts [isEmptyElim z, rfl]
    · apply E.injective
      have hg := he (E g)
      simp only [κ']
      rcases he₀ : e' (E g) with _ | r <;> rw [he₀] at hg
      · exact (E.apply_symm_apply _).trans hg
      · exact ((E.apply_symm_apply _).trans (congrArg e (A.apply_symm_apply r))).trans hg
    · apply E.injective
      rw [Equiv.apply_symm_apply]
      rcases p with c | c | ⟨z, i⟩
      · exact (hbot _).symm
      · exact (htop _).symm
      · exact isEmptyElim z
    · cases u
      simp [π, ρX]
      rfl
    · refine E.injective ?_
      rw [Equiv.apply_symm_apply]
      refine Eq.trans ?_ (hside 0 i).symm
      show π (i == b) = _
      cases i <;> cases b <;> rfl
    · rcases a with r | p
      · refine congrArg (Quot.mk _) (congrArg (Sum.map id inr) ?_)
        show inl r = κ' (E.symm (e (A r)))
        simp only [κ', Equiv.apply_symm_apply, he', Option.elim]
        exact congrArg inl (A.symm_apply_apply r).symm
      · have : ∀ q : Bool, Quot.mk ((X.puncture ρX).RegionJoined (P.insertPicture _))
            (Sum.map id inr (inr q : X.Region ⊕ P.Region)) =
              Quot.mk _ (Sum.map id inr (κ' (E.symm (π q)))) := fun q => by
          cases q
          · rw [show κ' (E.symm (π false)) = inl (A.symm r₀) by
              simp [κ', π, he']; rfl]
            exact (Quot.sound (.inl ⟨inr (), rfl, rfl⟩)).symm
          · rw [show κ' (E.symm (π true)) = inr true by
              simp [κ', π, hinner]; rfl]
            rfl
        exact this p
    · obtain ⟨g, rfl⟩ := E.symm.surjective g
      have hX : ∀ r, X.euler (A.symm r) = 2 - ((Finset.univ.filter fun i => ρ₀ i = r).card : ℤ) :=
        fun r => by
          refine (euler_stateSurface h₀ join₀ L₀ M₀ ρ₀ hρ₀ _).trans ?_
          rw [Equiv.apply_symm_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hn : ∀ r, (Nat.card {u : Unit // ρX u = A.symm r} : ℤ) = if r₀ = r then 1 else 0 :=
        fun r => by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
          simp [ρX]
          split_ifs with h₁ h₂ h₂
          exacts [rfl, absurd (A.symm.injective h₁) h₂, absurd (congrArg A.symm h₂) h₁, rfl]
      let _ : Fintype (stateSurface h₀ join₀).Region := inferInstanceAs (Fintype X.Region)
      refine ((Γ.euler_comp M M' hρ hρ' _).trans ((congrArg _ (E.apply_symm_apply g)).trans
        (heuler g))).trans ?_
      erw [Fintype.sum_equiv A _ (fun r => if e r = g then
        2 - ((Finset.univ.filter fun i => ρ₀ i = r).card : ℤ) - (if r₀ = r then 1 else 0) else 0)
        (fun x => by
          obtain ⟨r, rfl⟩ := A.symm.surjective x
          simp only [Equiv.apply_symm_apply]
          exact if_congr E.symm.injective.eq_iff (congrArg₂ (· - ·) (hX r) (hn r)) rfl)]
      erw [Fintype.sum_bool]
      simp only [π, P, withDots, seamDisc, if_true, Bool.false_eq_true,
        if_false, ite_self, add_zero]
      rcases hg : e' g with _ | r
      · have : inner = g := by simpa [hg] using he g
        erw [if_pos (congrArg E.symm this), Finset.sum_eq_zero fun r _ => if_neg fun hr => by
          simpa [hg] using (congrArg e' hr).symm.trans (he' r)]
        simp
      · have : e r = g := by simpa [hg] using he g
        subst this
        erw [if_neg fun hr => by simpa [hinner, he'] using congrArg e' (E.symm.injective hr),
            Finset.sum_eq_single r
          (fun x _ hx => if_neg fun hr => hx (by simpa [he'] using congrArg e' hr)) (by simp),
          if_pos rfl]
        simp
    · obtain ⟨g, rfl⟩ := E.symm.surjective g
      let _ : Fintype (stateSurface h join).Region :=
        Fintype.ofEquiv (Fin n) (regionLabelEquiv h join L).symm
      let _ : Fintype (stateSurface h' join').Region :=
        Fintype.ofEquiv (Fin n') (regionLabelEquiv h' join' L').symm
      let _ : Fintype (dotted h L d).Region := inferInstanceAs
          (Fintype (stateSurface h join).Region)
      let _ : Fintype (dotted h' L' d').Region :=
        inferInstanceAs (Fintype (stateSurface h' join').Region)
      let _ : Fintype (stateSurface h₀ join₀).Region := inferInstanceAs (Fintype X.Region)
      show (∑ᶠ _, _) = _
      rw [finsum_eq_sum_of_fintype]
      erw [Fintype.sum_sum_type]
      erw [Fintype.sum_equiv (regionLabelEquiv h join L) _
          (fun x => if Γ.glue (inl x) = g then d x else 0) (fun x => if_congr
            E.eq_symm_apply rfl rfl),
        Fintype.sum_equiv (regionLabelEquiv h' join' L') _
          (fun x => if Γ.glue (inr x) = g then d' x else 0) (fun x => if_congr
            E.eq_symm_apply rfl rfl)]
      refine (hdots g).trans ?_
      erw [Fintype.sum_equiv A _ (fun r => if e r = g then d₀ r else 0)
        (fun x => if_congr E.symm.injective.eq_iff rfl rfl)]
      erw [Fintype.sum_bool]
      simp only [π, P, withDots, seamDisc, if_true, Bool.false_eq_true,
        if_false, ite_self, add_zero]
      rcases hg : e' g with _ | r
      · have : inner = g := by simpa [hg] using he g
        erw [if_pos (congrArg E.symm this), Finset.sum_eq_zero fun r _ => if_neg fun hr => by
          simpa [hg] using (congrArg e' hr).symm.trans (he' r)]
        simp
      · have : e r = g := by simpa [hg] using he g
        subst this
        erw [if_neg fun hr => by simpa [hinner, he'] using congrArg e' (E.symm.injective hr),
            Finset.sum_eq_single r
          (fun x _ hx => if_neg fun hr => hx (by simpa [he'] using congrArg e' hr)) (by simp),
          if_pos rfl]
        simp
  refine (SplitSlide.ofSurface_comp hh.symm).trans ((ofSurface_seamDisc X ρX b dot hdot).trans ?_)
  refine congrArg (fun dd => (seamDiscUnit ω b dot : R) •
      DisCob.ofSurface ((stateSurface h₀ join₀).withDots dd))
      (funext fun x => ?_)
  refine congrArg (d₀ (A x) + ·) (if_congr ?_ rfl rfl)
  exact (Equiv.symm_apply_eq A)

end TableLabels

end ClarkMorrisonWalker

end
