/-
Rational tangle diagrams seen from the other side and reflected in a diagonal.
-/
import Canon.Diagram.Rational
import Canon.Lemmas.Diagram.DetachThread
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Diagram.TriangleSmoothings
import Canon.Lemmas.Diagram.TurnOver

/-!
# Numerator and denominator closures of rational tangles

A tangle diagram with four ends, seen from the other side of its plane and reflected in the
diagonal through the ends NE and SW, has its ends NW and SE exchanged; a horizontal twist becomes
a vertical twist of the other hand.  Hence the numerator closure of the rational tangle of a
continued fraction, turned over, is the denominator closure of the rational tangle of the
fraction with the entries negated and a zero put in front.

## Main results

* `Diagram.numerator_rationalTangle_turnOver_iso`
-/

namespace Diagram


/-- The exchange of the ends NW and SE of a tangle diagram with four ends. -/
def reflectEnd : Equiv.Perm (Fin 2 ⊕ Fin 2) := Equiv.swap endNW endSE

/-- The reflection of the slots of a crossing in the diagonal through the slots `1` and `3`. -/
def reflectSlot : Equiv.Perm (ZMod 4) := Equiv.subLeft 2

/-- The reflection of the darts of a tangle diagram with four ends in the diagonal through NE and
SW, along a bijection `f` of the crossings. -/
def reflectDart {n m : ℕ} (f : Fin n ≃ Fin m) :
    (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) ≃ (Fin m × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) :=
  Equiv.sumCongr (f.prodCongr reflectSlot) reflectEnd

/-- `IsReflection T T'`: the tangle diagram `T'` is `T` seen from the other side of the plane and
reflected in the diagonal through NE and SW, up to the numbering of the crossings. -/
def IsReflection (T T' : TangleB.PD 2 2) : Prop :=
  T.loops = T'.loops ∧ ∃ f : Fin T.numCrossings ≃ Fin T'.numCrossings,
    (∀ x, T'.edge (reflectDart f x) = reflectDart f (T.edge x)) ∧
      ∀ c, T'.oddOver (f c) = !T.oddOver c

/-- A bijection of the crossings extended to one more crossing, the last going to the last. -/
def succEquiv {n m : ℕ} (f : Fin n ≃ Fin m) : Fin (n + 1) ≃ Fin (m + 1) :=
  finSuccEquivLast.trans (f.optionCongr.trans finSuccEquivLast.symm)

/-- The extended bijection acts as the given one below the last index. -/
theorem succEquiv_castSucc {n m : ℕ} (f : Fin n ≃ Fin m) (c : Fin n) :
    succEquiv f c.castSucc = (f c).castSucc := by
  simp [succEquiv]

/-- The extended bijection sends the last index to the last index. -/
theorem succEquiv_last {n m : ℕ} (f : Fin n ≃ Fin m) :
    succEquiv f (Fin.last n) = Fin.last m := by
  simp [succEquiv]

/-- The extensions of two pairings intertwined by a reflection are intertwined by the extended
reflection. -/
theorem extendEdge_reflectDart {n m : ℕ} {f : Fin n ≃ Fin m}
    {σ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    {σ' : (Fin m × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin m × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    (hσ : ∀ x, σ' (reflectDart f x) = reflectDart f (σ x)) {κ κ' : ZMod 4 → ZMod 4}
    (hκ : ∀ i, κ' (2 - i) = 2 - κ i) (x : (Fin (n + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    extendEdge σ' κ' (reflectDart (succEquiv f) x) =
      reflectDart (succEquiv f) (extendEdge σ κ x) := by
  have hjoin : ∀ y, reflectDart (succEquiv f) (joinLastCrossing y) =
      joinLastCrossing (Sum.map (reflectDart f) reflectSlot y) := by
    rintro ((⟨c, i⟩ | b) | i) <;>
      simp [reflectDart, joinLastCrossing, succEquiv_castSucc, succEquiv_last]
  obtain ⟨y, rfl⟩ : ∃ y, joinLastCrossing y = x := ⟨_, joinLastCrossing_splitLastCrossing x⟩
  simp only [extendEdge, hjoin, splitLastCrossing_joinLastCrossing]
  rcases y with z | i
  · simp [hσ]
  · simp [reflectSlot, hκ]

/-- Cuts correspond along a bijection. -/
theorem detach_of_semiconj {α β : Type*} [DecidableEq α] [DecidableEq β] (φ : α ≃ β)
    {e : α → α} {e' : β → β} (h : ∀ x, e' (φ x) = φ (e x)) (a b x : α) :
    detach e' (φ a) (φ b) (φ x) = φ (detach e a b x) := by
  simp only [detach, h, φ.injective.swap_apply]

/-- A crossing added to two reflected diagrams at reflected places, with the pairs cut out in the
other order, keeps them reflected. -/
theorem IsReflection.addCrossing {T T' : TangleB.PD 2 2} (h : IsReflection T T') {κ κ' : ZMod 4 → ZMod 4}
    {hκ₁ : ∀ i, κ (κ i) = i} {hκ₂ : ∀ i, κ i ≠ i} {hκ₁' : ∀ i, κ' (κ' i) = i}
    {hκ₂' : ∀ i, κ' i ≠ i} {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4} {pos : Bool} {hP hP'}
    (hκ : ∀ i, κ' (2 - i) = 2 - κ i) (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) :
    IsReflection (addCrossing T κ hκ₁ hκ₂ b₁ b₂ i₁ i₂ pos hP)
      (addCrossing T' κ' hκ₁' hκ₂' (reflectEnd b₂) (reflectEnd b₁) (2 - i₂) (2 - i₁) (!pos)
        hP') := by
  obtain ⟨hl, f, hf, ho⟩ := h
  refine ⟨hl, succEquiv f, fun x => ?_, fun c => ?_⟩
  · have key : ∀ (b : Fin 2 ⊕ Fin 2) (i : ZMod 4),
        reflectDart (succEquiv f) (Sum.inr b) = Sum.inr (reflectEnd b) ∧
        reflectDart (succEquiv f) (Sum.inl (Fin.last T.numCrossings, i)) =
          Sum.inl (Fin.last T'.numCrossings, 2 - i) := fun b i => by
      simp [reflectDart, reflectSlot, succEquiv_last]
    show detach (detach (extendEdge T'.edge κ') (Sum.inr (reflectEnd b₂))
        (Sum.inl (Fin.last _, 2 - i₂))) (Sum.inr (reflectEnd b₁)) (Sum.inl (Fin.last _, 2 - i₁))
        (reflectDart (succEquiv f) x) = _
    rw [← (key b₂ i₂).1, ← (key b₂ i₂).2, ← (key b₁ i₁).1, ← (key b₁ i₁).2]
    refine (detach_of_semiconj (reflectDart (succEquiv f))
      (detach_of_semiconj (reflectDart (succEquiv f)) (extendEdge_reflectDart hf hκ) _ _)
      _ _ x).trans ?_
    rw [detach_detach_comm (extendEdge_extendEdge T.edge_edge hκ₁) (extendEdge_ne T.edge_ne hκ₂)
      (by simp) (by simp) (by simpa using hb.symm) (by simp) (by simp)
      (by simpa using hi.symm)]
    rfl
  · show (if h : (succEquiv f c).val < T'.numCrossings then T'.oddOver ⟨_, h⟩ else !pos) =
      !(if h : c.val < T.numCrossings then T.oddOver ⟨c.val, h⟩ else pos)
    revert c
    show ∀ c : Fin (T.numCrossings + 1), _
    refine Fin.lastCases ?_ fun c => ?_
    · simp [succEquiv_last]
    · simp [succEquiv_castSucc, ho]

/-- The reflection of a horizontal twist is a vertical twist of the other hand. -/
theorem IsReflection.hTwist {T T' : TangleB.PD 2 2} (h : IsReflection T T') (pos : Bool) :
    IsReflection (Diagram.hTwist pos T) (Diagram.vTwist (!pos) T') :=
  h.addCrossing (b₁ := endNE) (b₂ := endSE) (i₁ := 3) (i₂ := 2) (by decide) (by decide)
    (by decide)

/-- The reflection of a vertical twist is a horizontal twist of the other hand. -/
theorem IsReflection.vTwist {T T' : TangleB.PD 2 2} (h : IsReflection T T') (pos : Bool) :
    IsReflection (Diagram.vTwist pos T) (Diagram.hTwist (!pos) T') :=
  h.addCrossing (b₁ := endNW) (b₂ := endNE) (i₁ := 0) (i₂ := 3) (by decide) (by decide)
    (by decide)

/-- The reflection of an iterated twist. -/
theorem IsReflection.iterate {T T' : TangleB.PD 2 2} (h : IsReflection T T') {g g' : TangleB.PD 2 2 → TangleB.PD 2 2}
    (hg : ∀ U U', IsReflection U U' → IsReflection (g U) (g' U')) :
    ∀ n : ℕ, IsReflection (g^[n] T) (g'^[n] T')
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hg _ _ (IsReflection.iterate h hg n)

/-- The reflection of a rational tangle has its bands turned and its entries negated. -/
theorem isReflection_rationalAux : ∀ (b : Bool) (l : List ℤ),
    IsReflection (rationalAux b l) (rationalAux (!b) (l.map Neg.neg))
  | true, [] => ⟨rfl, Equiv.refl _, by decide, fun c => c.elim0⟩
  | false, [] => ⟨rfl, Equiv.refl _, by decide, fun c => c.elim0⟩
  | true, a :: l => by
    simp only [List.map_cons, Bool.not_true, rationalAux, Int.natAbs_neg]
    rcases eq_or_ne a 0 with rfl | ha
    · exact isReflection_rationalAux false l
    · have hd : decide (0 < -a) = !decide (0 < a) := by
        rcases lt_or_gt_of_ne ha with h | h <;> simp [h, not_lt.2 h.le]
      rw [hd]
      exact (isReflection_rationalAux false l).iterate (fun U U' h => h.hTwist _) _
  | false, a :: l => by
    simp only [List.map_cons, Bool.not_false, rationalAux, Int.natAbs_neg]
    rcases eq_or_ne a 0 with rfl | ha
    · exact isReflection_rationalAux true l
    · have hd : decide (0 < -a) = !decide (0 < a) := by
        rcases lt_or_gt_of_ne ha with h | h <;> simp [h, not_lt.2 h.le]
      rw [hd]
      exact (isReflection_rationalAux true l).iterate (fun U U' h => h.vTwist _) _

/-- Joining `a` to `b` and then `c` to `d` closes as many circles of a pairing as joining `d` to
`c` and then `b` to `a`. -/
theorem closingCount_eq {α : Type*} [DecidableEq α] {e : α → α} (he : ∀ x, e (e x) = x)
    (hne : ∀ x, e x ≠ x) {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    ((if e a = b then 1 else 0) + if detach e a b c = d then 1 else 0 : ℕ) =
      (if e d = c then 1 else 0) + if detach e d c b = a then 1 else 0 := by
  have ha := he a; have hb := he b; have hc := he c; have hd := he d
  have na := hne a; have nb := hne b; have nc := hne c; have nd := hne d
  simp only [detach, Equiv.swap_apply_def]
  grind

/-- A reflection of tangle diagrams carries the edges of the numerator closure of the one to
those of the denominator closure of the other. -/
theorem denominator_edge_reflect {T T' : TangleB.PD 2 2} {f : Fin T.numCrossings ≃ Fin T'.numCrossings}
    (hf : ∀ x, T'.edge (reflectDart f x) = reflectDart f (T.edge x))
    (d : Fin T.numCrossings × ZMod 4) : (denominator T').edge (f d.1, 2 - d.2) =
      (f ((numerator T).edge d).1, 2 - ((numerator T).edge d).2) := by
  revert d
  set ψ := reflectDart f
  have n₁ : [endNW, endNE, endSW, endSE].Nodup := by decide
  have n₂ : [endNW, endSW, endNE, endSE].Nodup := by decide
  have inv : ∀ a b, Function.Involutive (detach T.edge a b) := fun a b =>
    detach_detach T.edge_edge a b
  have nfp : ∀ a b x, detach T.edge a b x ≠ x := fun a b => detach_ne T.edge_ne a b
  -- the two cuts of the closure of `T'` are the images of the cuts of the closure of `T`,
  -- made in the other order
  have hcut : ∀ x, detach (detach T'.edge (Sum.inr endNW) (Sum.inr endSW)) (Sum.inr endNE)
      (Sum.inr endSE) (ψ x) = ψ (detach (detach T.edge (Sum.inr endNW) (Sum.inr endNE))
        (Sum.inr endSW) (Sum.inr endSE) x) := by
    intro x
    have h₂ := detach_of_semiconj ψ (detach_of_semiconj ψ hf (Sum.inr endSE) (Sum.inr endSW))
      (Sum.inr endNE) (Sum.inr endNW) x
    have hperm : detach (detach T.edge (Sum.inr endSE) (Sum.inr endSW)) (Sum.inr endNE)
        (Sum.inr endNW) = detach (detach T.edge (Sum.inr endNW) (Sum.inr endNE))
          (Sum.inr endSW) (Sum.inr endSE) := by
      rw [detach_comm T.edge_edge T.edge_ne (a := Sum.inr endSE) (by simp),
        detach_comm (inv _ _) (nfp _ _) (a := Sum.inr endNE) (by simp),
        detach_detach_comm T.edge_edge T.edge_ne (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)]
    rw [hperm] at h₂
    exact h₂
  intro d
  have h₁ := hcut (Sum.inl d)
  rw [detach_detach_inl T n₁ d] at h₁
  exact Sum.inl.inj ((detach_detach_inl T' n₂ (f d.1, 2 - d.2)).symm.trans h₁)

/-- The numerator closure of a tangle diagram, turned over, is the denominator closure of the
reflected one. -/
theorem IsReflection.numerator_turnOver_iso {T T' : TangleB.PD 2 2} (h : IsReflection T T') :
    (numerator T).turnOver.Iso (denominator T') := by
  obtain ⟨hl, f, hf, ho⟩ := h
  set ψ := reflectDart f
  have hedge := denominator_edge_reflect (T' := T') hf
  refine (PD.iso_iff _ _).2 ⟨f, fun _ => 2, ?_, fun c i => ?_, fun c i => ?_⟩
  · show T.loops + _ + _ = T'.loops + _ + _
    have hcond₁ : T'.edge (Sum.inr endNW) = Sum.inr endSW ↔
        T.edge (Sum.inr endSE) = Sum.inr endSW := by
      rw [show (Sum.inr endNW : Fin T'.numCrossings × ZMod 4 ⊕ _) = ψ (Sum.inr endSE) from rfl,
        show (Sum.inr endSW : Fin T'.numCrossings × ZMod 4 ⊕ _) = ψ (Sum.inr endSW) from rfl, hf,
        ψ.injective.eq_iff]
    have hcond₂ : detach T'.edge (Sum.inr endNW) (Sum.inr endSW) (Sum.inr endNE) =
        Sum.inr endSE ↔
        detach T.edge (Sum.inr endSE) (Sum.inr endSW) (Sum.inr endNE) = Sum.inr endNW := by
      rw [show (Sum.inr endNW : Fin T'.numCrossings × ZMod 4 ⊕ _) = ψ (Sum.inr endSE) from rfl,
        show (Sum.inr endSW : Fin T'.numCrossings × ZMod 4 ⊕ _) = ψ (Sum.inr endSW) from rfl,
        show (Sum.inr endNE : Fin T'.numCrossings × ZMod 4 ⊕ _) = ψ (Sum.inr endNE) from rfl,
        show (Sum.inr endSE : Fin T'.numCrossings × ZMod 4 ⊕ _) = ψ (Sum.inr endNW) from rfl,
        detach_of_semiconj ψ hf, ψ.injective.eq_iff]
    simp only [hcond₁, hcond₂, hl]
    rw [add_assoc, add_assoc, closingCount_eq T.edge_edge T.edge_ne (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]
  · have h₁ := hedge (c, -i)
    rw [show (2 : ZMod 4) - -i = i + 2 by ring] at h₁
    refine h₁.trans (Prod.ext rfl ?_)
    exact (sub_eq_add_neg _ _).trans (add_comm _ _)
  · show Diagram.PD.overOfOdd T'.oddOver (f c, i + 2) =
      !Diagram.PD.overOfOdd T.oddOver (c, -i)
    refine (congrArg (fun t => decide (i + 2 = 1 ∨ i + 2 = 3) == t) (ho c)).trans ?_
    have key : ∀ (t : Bool) (j : ZMod 4), (decide (j + 2 = 1 ∨ j + 2 = 3) == !t) =
        !(decide (-j = 1 ∨ -j = 3) == t) := by decide
    exact key _ i

/-- The numerator closure of the rational tangle of `l`, turned over, is the denominator closure
of the rational tangle of `0 :: -l`. -/
theorem numerator_rationalTangle_turnOver_iso (l : List ℤ) :
    (numerator (rationalTangle l)).turnOver.Iso
      (denominator (rationalTangle (0 :: l.map Neg.neg))) :=
  (isReflection_rationalAux true l).numerator_turnOver_iso

end Diagram
