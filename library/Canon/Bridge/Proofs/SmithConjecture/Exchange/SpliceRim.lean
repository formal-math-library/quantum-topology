/-
The rim of one of the splices at an innermost candidate stays essential.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.DiscClass
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Innermost
import Canon.Bridge.Proofs.SmithConjecture.Exchange.SelectionLabels

/-!
# The rim of a splice

Labels of the ends of a splice transported along its paths in the boundary triangles give values
to all their nodes. If both colours of a locus with crossings on the rim had such labels, the
ratios at these crossings would be equal and the labels would join to labels of the rim of the
first pattern.

## Main definitions

* `SmithConjecture.Exchange.IsEndLabel`: labels transported along the paths on the rim.

## Main results

* `SmithConjecture.Exchange.Splice.exists_walkValue`: values constant along paths.
* `SmithConjecture.Exchange.exists_no_endLabel`: some candidate gives a splice without labels.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {γ : Finset (ArcPair V)} {a b : Finset V × ℤ → ZMod 2} {F : Finset V}
  {G : Type*} [Group G] {g : V → V → G}

/-- Labels of the ends of a splice transported by a cocycle along the paths in the boundary
triangles. -/
def IsEndLabel (h : Splice P t Q s γ a b) (g : V → V → G) (L : End V → G) : Prop :=
  ∀ F (hF : F ∈ K.triangles), K.IsBoundaryTriangle F → ∀ e ∈ endsOf P a Q b, endEdge e ⊆ F →
    ∀ u v : V, IsLeast (↑(endEdge e) : Set V) u →
      IsLeast (↑(endEdge (h.farEnd hF e)) : Set V) v → L (h.farEnd hF e) = L e * g u v

/-- **Values along paths**: values alike at the two ends of every path extend to all darts, alike
along pieces and turns. -/
theorem Splice.exists_walkValue {M : Type*} [Nonempty M] (h : Splice P t Q s γ a b)
    (hF : F ∈ K.triangles) (val : End V → M)
    (hval : ∀ e ∈ endsOf P a Q b, endEdge e ⊆ F → val (h.farEnd hF e) = val e) :
    ∃ v : Dart V → M, (∀ e ∈ endsOf P a Q b, endEdge e ⊆ F → v (endDart e) = val e) ∧
      (∀ d : {d // d ∈ dartsIn P a Q b γ F}, v (h.piece hF d).1 = v d.1) ∧
      ∀ d ∈ dartsIn P a Q b γ F, v (turn d) = v d := by
  classical
  obtain ⟨hα, hne⟩ := h.piece_spec hF
  set T : {d // d ∈ dartsIn P a Q b γ F} → {d // d ∈ dartsIn P a Q b γ F} :=
    turnIn ∘ h.piece hF with hT
  have back : ∀ {m y z}, T^[m] y = z → ∃ k, T^[k] z = y := by
    intro m y z hm
    have hpos : 0 < Function.minimalPeriod T y := Function.minimalPeriod_pos_of_mem_periodicPts
      (mem_periodicPts_end hα turnIn_turnIn y)
    refine ⟨Function.minimalPeriod T y * m - m, ?_⟩
    rw [← hm, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hpos)]
    exact (Function.isPeriodicPt_minimalPeriod T y).mul_const m
  let Reach : End V → {d // d ∈ dartsIn P a Q b γ F} → Prop := fun e d =>
    ∃ (he : e ∈ endsOf P a Q b ∧ endEdge e ⊆ F) (k : ℕ), T^[k] (endIn he.1 he.2) = d
  have step : ∀ {e d}, Reach e d → Reach e (turnIn d) ∧ Reach e (h.piece hF d) := by
    rintro e d ⟨he, k, rfl⟩
    have hfix : turnIn (endIn (γ := γ) he.1 he.2) = endIn he.1 he.2 :=
      Subtype.ext (turn_eq_self.2 ⟨e, rfl⟩)
    exact ⟨⟨he, back (iterate_turn hα turnIn_turnIn hfix k).1⟩,
      ⟨he, back (iterate_turn hα turnIn_turnIn hfix k).2⟩⟩
  have same : ∀ {e e' d}, Reach e d → Reach e' d → val e' = val e := by
    rintro e e' d ⟨he, k, hk⟩ ⟨he', j, hj⟩
    have hfix : turnIn (endIn (γ := γ) he.1 he.2) = endIn he.1 he.2 :=
      Subtype.ext (turn_eq_self.2 ⟨e, rfl⟩)
    obtain ⟨m, hm⟩ := back hj
    have hm' : T^[m + k] (endIn he.1 he.2) = endIn he'.1 he'.2 := by
      rw [Function.iterate_add_apply, hk, hm]
    have hinj : Function.Injective (endDart (V := V)) :=
      Sum.inl_injective.sumMap Sum.inl_injective
    rcases eq_or_eq_otherEnd hα hne turnIn_turnIn hfix (k := m + k)
      (by
        rw [← hT, hm']
        exact Subtype.ext (turn_eq_self.2 ⟨e', rfl⟩)) with eq | eq <;>
      rw [← hT, hm'] at eq
    · rw [show e' = e from hinj (congrArg Subtype.val eq)]
    · rw [show e' = h.farEnd hF e from
        hinj ((congrArg Subtype.val eq).trans (h.endDart_farEnd hF he.1 he.2).symm),
        hval e he.1 he.2]
  let v : Dart V → M := fun d =>
    if hd : ∃ e hd', Reach e ⟨d, hd'⟩ then val hd.choose else Classical.arbitrary M
  have spec : ∀ {e} {d : {d // d ∈ dartsIn P a Q b γ F}}, Reach e d → v d.1 = val e := by
    intro e d hd
    have hex : ∃ e hd', Reach e ⟨d.1, hd'⟩ := ⟨e, d.2, hd⟩
    simp only [v, dif_pos hex]
    obtain ⟨_, hc⟩ := hex.choose_spec
    exact same hd hc
  have move : ∀ (σ : {d // d ∈ dartsIn P a Q b γ F} → {d // d ∈ dartsIn P a Q b γ F}),
      (∀ {e d}, Reach e d → Reach e (σ d)) → (∀ d, σ (σ d) = d) → ∀ d, v (σ d).1 = v d.1 := by
    intro σ hσ hσσ d
    by_cases hd : ∃ e, Reach e d
    · obtain ⟨e, he⟩ := hd
      rw [spec (hσ he), spec he]
    · have n₁ : ¬ ∃ e hd', Reach e ⟨d.1, hd'⟩ := fun ⟨e, _, he⟩ => hd ⟨e, he⟩
      have n₂ : ¬ ∃ e hd', Reach e ⟨(σ d).1, hd'⟩ := fun ⟨e, _, he⟩ => hd ⟨e, by
        have := hσ (d := σ d) he
        rwa [hσσ] at this⟩
      simp only [v, dif_neg n₁, dif_neg n₂]
  exact ⟨v, fun e he heF => spec (d := endIn he heF) ⟨⟨he, heF⟩, 0, rfl⟩,
    move _ (fun hd => (step hd).2) hα,
    fun d hd => move turnIn (fun h' => (step h').1) turnIn_turnIn ⟨d, hd⟩⟩

/-- The cocycle from the least vertex of an edge to that of a triangle. -/
def baseValue (g : V → V → G) (F e : Finset V) : G :=
  if h : e.Nonempty ∧ F.Nonempty then g (e.min' h.1) (F.min' h.2) else 1

/-- Transport between edges of a boundary triangle. -/
theorem baseValue_eq (hg : IsBoundaryCocycle K g) (hF : K.IsBoundaryTriangle F) {e e' : Finset V}
    (he : e ⊆ F) (he' : e' ⊆ F) {u v : V} (hu : IsLeast (↑e : Set V) u)
    (hv : IsLeast (↑e' : Set V) v) : baseValue g F e = g u v * baseValue g F e' := by
  have hne : e.Nonempty := ⟨u, hu.1⟩
  have hne' : e'.Nonempty := ⟨v, hv.1⟩
  have hFne : F.Nonempty := hne.mono he
  rw [baseValue, dif_pos ⟨hne, hFne⟩, baseValue, dif_pos ⟨hne', hFne⟩,
    (Finset.isLeast_min' e hne).unique hu, (Finset.isLeast_min' e' hne').unique hv]
  exact (hg F hF u (he hu.1) v (he' hv.1) _ (F.min'_mem hFne)).symm

/-- Labels read at the least vertex of a boundary triangle extend along paths. -/
theorem IsEndLabel.exists_value {h : Splice P t Q s γ a b} {L : End V → G}
    (hL : IsEndLabel h g L) (hg : IsBoundaryCocycle K g) (hF : F ∈ K.triangles)
    (hb : K.IsBoundaryTriangle F) :
    ∃ v : Dart V → G,
      (∀ e ∈ endsOf P a Q b, endEdge e ⊆ F → v (endDart e) = L e * baseValue g F (endEdge e)) ∧
      (∀ d : {d // d ∈ dartsIn P a Q b γ F}, v (h.piece hF d).1 = v d.1) ∧
      ∀ d ∈ dartsIn P a Q b γ F, v (turn d) = v d := by
  refine h.exists_walkValue hF (fun e => L e * baseValue g F (endEdge e)) fun e he heF => ?_
  obtain ⟨⟨hf, hfF⟩, -⟩ := h.farEnd_spec hF he heF
  have card : ∀ {e}, e ∈ endsOf P a Q b → (endEdge e).Nonempty := by
    rintro (x | x) hx <;>
      simp only [endsOf, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_filter] at hx
    · exact Finset.card_pos.1 (by simp [endEdge, P.card_fst hx.1])
    · exact Finset.card_pos.1 (by simp [endEdge, Q.card_fst hx.1])
  have hu := Finset.isLeast_min' _ (card he)
  have hv := Finset.isLeast_min' _ (card hf)
  rw [baseValue_eq hg hb heF hfF hu hv, hL F hF hb e he heF _ _ hu hv, mul_assoc]

/-- Values of the points that agree along the arcs of the rim are labels. -/
theorem isRimLabel_of_forall_arc (hg : IsBoundaryCocycle K g) {L : Finset V × ℤ → G}
    (hL : ∀ F y, (F, y) ∈ P.arcs → K.IsBoundaryTriangle F →
      L (P.partner F y) * baseValue g F (P.partner F y).1 = L y * baseValue g F y.1) :
    IsRimLabel P g L := by
  intro F x hi hb u v hu hv
  refine mul_right_cancel (b := baseValue g F (P.partner F x).1) ?_
  rw [mul_assoc, ← baseValue_eq hg hb hi.2.2 hi.partner.2.2 hu hv]
  by_cases hx : (F, x) ∈ P.arcs
  · exact hL F x hx hb
  · have := hL F _ ((Pattern.mem_arcs_partner_iff hi).2 hx) hb
    rw [hi.partner_partner] at this
    exact this.symm

/-- A step along the rim changes nothing in all. -/
theorem sum_boundary_arcs (hK : K.IsPseudoManifold) [DecidablePred K.IsBoundaryTriangle]
    (w : Finset V × ℤ → ZMod 2) :
    ∑ q ∈ P.arcs with K.IsBoundaryTriangle q.1, (w q.2 + w (P.partner q.1 q.2)) = 0 := by
  rw [Finset.sum_filter, Finset.sum_congr rfl fun q _ => show (if K.IsBoundaryTriangle q.1
        then w q.2 + w (P.partner q.1 q.2) else 0) = (if K.IsBoundaryTriangle q.1 then w q.2 else 0)
          + if K.IsBoundaryTriangle q.1 then w (P.partner q.1 q.2) else 0 by split_ifs <;> simp,
    ← sum_arc_ends fun F x => if K.IsBoundaryTriangle F then w x else 0]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul (ZMod 2),
    hK.even_boundary_trianglesAt (P.card_fst hx), zero_smul]

omit [LinearOrder V] in
/-- The weight one where a value is attained. -/
theorem indicator_eq_one {α : Type*} {p : α → Prop} [DecidablePred p] {x : α} :
    (if p x then (1 : ZMod 2) else 0) = 1 ↔ p x := by
  split_ifs with h <;> simp [h]

/-- **Some candidate gives a splice without labels**: the rim stays essential. -/
theorem exists_no_endLabel (hI : IsInnermost P t Q s γ b) (h : Setting P t Q s)
    (hg : IsBoundaryCocycle K g) (hE : IsEssentialRim P g) :
    ∃ f, ∃ hf : IsCandidate P t Q s γ f, ∀ L, ¬ IsEndLabel (hI.splice h hf.isColour) g L := by
  classical
  obtain ⟨f, hf⟩ := h.exists_candidate hI.isLocus
  have hγ := hI.isLocus.isMateClosed.subset
  by_cases hbd : ∀ c ∈ γ, ¬ K.IsBoundaryTriangle c.1
  · -- a circle: the rim of the splice contains the rim of the first pattern
    refine ⟨f, hf, fun L hL => hE (fun x => L (.inl x))
      (isRimLabel_of_forall_arc hg fun F y hy hb => ?_)⟩
    have hi := isIncidence_of_mem_arcs hy
    obtain ⟨v, hv, hpiece, -⟩ := hL.exists_value hg hi.1 hb
    have sel : ∀ {x}, P.IsIncidence F x → f x + 1 = 1 := fun hx => by
      rw [hf.rim hbd F _ hx hb, zero_add]
    have hval : ∀ {x}, P.IsIncidence F x →
        v (.inl (.inl x)) = L (.inl x) * baseValue g F x.1 := fun {x} hx =>
      hv (.inl x) (Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨hx.2.1, sel hx⟩)) hx.2.2
    let W : Node V → ZMod 2 := fun n => if v (.inl n) = v (.inl (.inl y)) then 1 else 0
    have e := ((hf.isColour.add_const 1).before_weight h hy (W := W) fun n hn => by
      refine if_congr (Eq.congr_left ?_) rfl rfl
      exact hpiece ⟨.inl n, Finset.inl_mem_disjSum.2
        ((mem_nodesIn_iff hγ).2 (by rw [nodeRep_eq hy hn]; exact ⟨hy, hn⟩)).1⟩).1
    simp only [weightEnd, sel hi, sel hi.partner, one_mul] at e
    rw [Finset.sum_eq_zero fun c hc => ?_, add_zero] at e
    · rw [← hval hi, ← hval hi.partner]
      exact indicator_eq_one.1 (e.trans (if_pos rfl))
    · have hcF := (mem_onChord.1 hc).2.1
      simp [weightJump, jumpOf, show c ∉ γ from fun hc' => hbd c hc' (hcF ▸ hb)]
  -- an arc: one of the two colours has no labels
  by_contra hno
  push Not at hno
  have hf' : IsCandidate P t Q s γ fun x => f x + 1 :=
    ⟨hI.isLocus, hf.isColour.add_const 1, fun h' => absurd h' hbd⟩
  obtain ⟨L₀, hL₀⟩ := hno f hf
  obtain ⟨L₁, hL₁⟩ := hno _ hf'
  choose v₀ hv₀ hp₀ ht₀ using fun F (hF : F ∈ K.triangles) (hb : K.IsBoundaryTriangle F) =>
    hL₀.exists_value hg hF hb
  choose v₁ hv₁ hp₁ ht₁ using fun F (hF : F ∈ K.triangles) (hb : K.IsBoundaryTriangle F) =>
    hL₁.exists_value hg hF hb
  -- the ratio at the crossings on the rim
  let ratio : ArcPair V → G := fun c =>
    if hc : c.1 ∈ K.triangles ∧ K.IsBoundaryTriangle c.1 then
      v₀ c.1 hc.1 hc.2 (.inl (.inr c)) * (v₁ c.1 hc.1 hc.2 (.inl (.inr c)))⁻¹
    else 1
  push Not at hbd
  obtain ⟨c₀, hc₀, hc₀b⟩ := hbd
  set k := ratio c₀ with hk
  have hγ' := (h.isMateClosed_flip hI.isLocus.isMateClosed).subset
  -- it is constant along the selected rim of the second pattern
  let W : Node V → ZMod 2 :=
    Sum.elim (fun x => if L₀ (.inr x) * (L₁ (.inr x))⁻¹ = k then 1 else 0)
      fun c => if ratio (flipPair c) = k then 1 else 0
  have hW : ∀ F z, (F, z) ∈ Q.arcs → K.IsBoundaryTriangle F →
      ∀ n ∈ arcNodes Q s P t (γ.image flipPair) b F z,
        W (pieceEnd Q s P t (γ.image flipPair) b F n) = W n := by
    intro F z hz hb n hn
    have hF := (isIncidence_of_mem_arcs hz).1
    have key : ∀ m ∈ nodesIn Q (γ.image flipPair) b F,
        W m = if v₀ F hF hb (.inr m) * (v₁ F hF hb (.inr m))⁻¹ = k then 1 else 0 := by
      rintro (x | c) hm
      · simp only [nodesIn, Finset.inl_mem_disjSum, Finset.mem_filter] at hm
        have e₀ := hv₀ F hF hb (.inr x)
          (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨hm.1, hm.2.2⟩)) hm.2.1
        have e₁ := hv₁ F hF hb (.inr x)
          (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨hm.1, hm.2.2⟩)) hm.2.1
        simp only [endDart, Sum.map_inr, endEdge, Sum.elim_inr] at e₀ e₁
        simp [W, e₀, e₁, mul_assoc]
      · obtain ⟨hc, hcF⟩ := Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hm)
        subst hcF
        have e₀ := ht₀ c.1 hF hb (.inr (.inr c)) (Finset.inr_mem_disjSum.2 hm)
        have e₁ := ht₁ c.1 hF hb (.inr (.inr c)) (Finset.inr_mem_disjSum.2 hm)
        simp only [turn] at e₀ e₁
        have hr : ratio (flipPair c) = v₀ c.1 hF hb (.inl (.inr (flipPair c))) *
            (v₁ c.1 hF hb (.inl (.inr (flipPair c))))⁻¹ := dif_pos ⟨hF, hb⟩
        simp [W, hr, e₀, e₁]
    have hmem := ((mem_nodesIn_iff hγ').2 (by rw [nodeRep_eq hz hn]; exact ⟨hz, hn⟩)).1
    have hspec := hI.isCandidate.isColour.pieceEnd_spec h.symm hγ' hF hmem
    rw [key _ hspec.1, key n hmem]
    refine if_congr (Eq.congr_left (congrArg₂ (fun p q : G => p * q⁻¹) ?_ ?_)) rfl rfl
    · exact hp₀ F hF hb ⟨.inr n, Finset.inr_mem_disjSum.2 hmem⟩
    · exact hp₁ F hF hb ⟨.inr n, Finset.inr_mem_disjSum.2 hmem⟩
  have hsum : ∑ d ∈ crossings Q s P t with K.IsBoundaryTriangle d.1,
      weightJump (γ.image flipPair) W d = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : ArcPair V => (d.1, d.2.1))
      (t := {q ∈ Q.arcs | K.IsBoundaryTriangle q.1}) fun d hd => by
        obtain ⟨hd, hdb⟩ := Finset.mem_filter.1 hd
        exact Finset.mem_filter.2 ⟨(mem_crossings.1 hd).2.2.1, hdb⟩]
    rw [← sum_boundary_arcs (P := Q) h.isPseudoManifold (weightEnd b W)]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq, hqb⟩ := Finset.mem_filter.1 hq
    have e := (hI.isCandidate.isColour.before_weight h.symm hq (W := W) (hW _ _ hq hqb)).1
    rw [e, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    refine Finset.sum_congr (Finset.ext fun d => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, mem_onChord, Prod.ext_iff]
    exact ⟨fun hd => ⟨hd.1.1, hd.2⟩, fun hd => ⟨⟨hd.1, hd.2.1.symm ▸ hqb⟩, hd.2⟩⟩
  have hW₀ : weightJump (γ.image flipPair) W (flipPair c₀) = 1 := by
    simp [weightJump, jumpOf, Finset.mem_image_of_mem flipPair hc₀, W, flipPair_flipPair, hk]
  obtain ⟨d, hdγ, hdb, hdne, hdk⟩ :
      ∃ d ∈ γ, K.IsBoundaryTriangle d.1 ∧ d ≠ c₀ ∧ ratio d = k := by
    have h₀mem : flipPair c₀ ∈ {d ∈ crossings Q s P t | K.IsBoundaryTriangle d.1} :=
      Finset.mem_filter.2 ⟨h.flipPair_mem_crossings.2 (hγ hc₀), hc₀b⟩
    rw [← Finset.add_sum_erase _ _ h₀mem, hW₀] at hsum
    obtain ⟨d', hd', hd1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (fun e => by
      rw [e, add_zero] at hsum
      exact one_ne_zero hsum)
    obtain ⟨hne, hd'⟩ := Finset.mem_erase.1 hd'
    have hj : jumpOf (γ.image flipPair) d' ≠ 0 := fun e => hd1 (by simp [weightJump, e])
    have hm : d' ∈ γ.image flipPair := by
      by_contra hn
      exact hj (if_neg hn)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hm
    refine ⟨d, hd, (Finset.mem_filter.1 hd').2, fun e => hne (congrArg flipPair e), ?_⟩
    by_contra hn
    exact hd1 (by simp [weightJump, W, flipPair_flipPair, hn])
  have hratio : ∀ c ∈ γ, K.IsBoundaryTriangle c.1 → ratio c = k := by
    intro c hc hcb
    rcases hI.isLocus.eq_or_eq_of_boundary h hc₀ hc₀b hdγ hdne hc hcb hdb with rfl | rfl
    exacts [rfl, hdk]
  -- the labels join to labels of the first pattern
  refine hE (fun x => if f x + 1 = 1 then L₀ (.inl x) else k * L₁ (.inl x))
    (isRimLabel_of_forall_arc hg fun F y hy hb => ?_)
  have hi := isIncidence_of_mem_arcs hy
  let val : Node V → G := Sum.elim
    (fun x => (if f x + 1 = 1 then L₀ (.inl x) else k * L₁ (.inl x)) * baseValue g F x.1)
    fun c => v₀ F hi.1 hb (.inl (.inr c))
  let U : Node V → ZMod 2 := fun n => if val n = val (.inl y) then 1 else 0
  have key₀ : ∀ m ∈ nodesIn P γ (fun x => f x + 1) F, val m = v₀ F hi.1 hb (.inl m) := by
    rintro (x | c) hm
    · simp only [nodesIn, Finset.inl_mem_disjSum, Finset.mem_filter] at hm
      have e₀ := hv₀ F hi.1 hb (.inl x)
        (Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨hm.1, hm.2.2⟩)) hm.2.1
      simp only [endDart, Sum.map_inl, endEdge, Sum.elim_inl] at e₀
      simp only [val, Sum.elim_inl, if_pos hm.2.2, e₀]
    · rfl
  have key₁ : ∀ m ∈ nodesIn P γ (fun x => f x + 1 + 1) F,
      val m = k * v₁ F hi.1 hb (.inl m) := by
    rintro (x | c) hm
    · simp only [nodesIn, Finset.inl_mem_disjSum, Finset.mem_filter] at hm
      have e₁ := hv₁ F hi.1 hb (.inl x)
        (Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨hm.1, hm.2.2⟩)) hm.2.1
      simp only [endDart, Sum.map_inl, endEdge, Sum.elim_inl] at e₁
      have solve : ∀ z : ZMod 2, z + 1 = 1 → z ≠ 1 := by decide
      simp only [val, Sum.elim_inl, if_neg (solve _ hm.2.2), e₁, mul_assoc]
    · obtain ⟨hc, hcF⟩ := Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hm)
      subst hcF
      have hr : ratio c = v₀ c.1 hi.1 hb (.inl (.inr c)) *
          (v₁ c.1 hi.1 hb (.inl (.inr c)))⁻¹ := dif_pos ⟨hi.1, hb⟩
      show v₀ c.1 hi.1 hb (.inl (.inr c)) = k * v₁ c.1 hi.1 hb (.inl (.inr c))
      rw [← hratio c hc hb, hr, inv_mul_cancel_right]
  have hU₀ : ∀ n ∈ arcNodes P t Q s γ (fun x => f x + 1) F y,
      U (pieceEnd P t Q s γ (fun x => f x + 1) F n) = U n := fun n hn => by
    have hmem := ((mem_nodesIn_iff hγ).2 (by rw [nodeRep_eq hy hn]; exact ⟨hy, hn⟩)).1
    have hspec := (hf.isColour.add_const 1).pieceEnd_spec h hγ hi.1 hmem
    simp only [U, key₀ _ hspec.1, key₀ n hmem]
    exact if_congr (Eq.congr_left (hp₀ F hi.1 hb ⟨.inl n, Finset.inl_mem_disjSum.2 hmem⟩)) rfl rfl
  have hU₁ : ∀ n ∈ arcNodes P t Q s γ (fun x => f x + 1 + 1) F y,
      U (pieceEnd P t Q s γ (fun x => f x + 1 + 1) F n) = U n := fun n hn => by
    have hmem := ((mem_nodesIn_iff hγ).2 (by rw [nodeRep_eq hy hn]; exact ⟨hy, hn⟩)).1
    have hspec := (hf'.isColour.add_const 1).pieceEnd_spec h hγ hi.1 hmem
    simp only [U, key₁ _ hspec.1, key₁ n hmem]
    exact if_congr (Eq.congr_left (congrArg (k * ·)
      (hp₁ F hi.1 hb ⟨.inl n, Finset.inl_mem_disjSum.2 hmem⟩))) rfl rfl
  have e₀ := ((hf.isColour.add_const 1).before_weight h hy hU₀).1
  have e₁ := ((hf'.isColour.add_const 1).before_weight h hy hU₁).1
  simp only [weightEnd] at e₀ e₁
  have solve : ∀ p p' u u' S : ZMod 2, (p' + 1) * u' = (p + 1) * u + S →
      (p' + 1 + 1) * u' = (p + 1 + 1) * u + S → u' = u := by decide
  exact indicator_eq_one.1 ((solve _ _ _ _ _ e₀ e₁).trans (if_pos rfl))

end SmithConjecture.Exchange
