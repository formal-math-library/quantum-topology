/-
Tangle diagrams whose darts carry the names of darts of a given pairing.
-/
import Canon.Lemmas.Checks.PlanarTangleCode.Beside
import Canon.Lemmas.Checks.PlanarTangleCode.Planar
import Canon.Lemmas.Khovanov.ArcAlgebra.StackIsotopy
import Canon.Lemmas.Tangle.ProductClass

/-!
# Pictures drawn with named darts

A picture of a part of a code is drawn as the plane diagram of a tangle whose darts carry the names
of the darts of the code.  Such pictures can be put side by side and on top of each other.

## Main definition and results

* `Checks.PlanarTangleCode.IsDrawn`: the crossings in a list, with given names of the end points on
  the bottom and on the top line, are drawn by some tangle.
* `Checks.PlanarTangleCode.IsDrawn.beside`, `Checks.PlanarTangleCode.IsDrawn.stack`: pictures side
  by side and on top of each other.
-/

open Set TangleB Sum

namespace Checks.PlanarTangleCode

variable {a b c k₁ l₁ k₂ l₂ : ℕ}

/-! ### Diagrams on top of each other -/

/-- The word on a face of a tangle, from a list of the end points there. -/
theorem faceWord_eq_ofFn (T : TangleB k₁ l₁) (top : Bool) {m : ℕ} (e : Fin m → Fin k₁ × Bool)
    (hf : ∀ i, T.IsTopEnd (e i) ↔ top = true) (hm : StrictMono fun i => (T.endPoint (e i)).1)
    (hs : ∀ x, (T.IsTopEnd x ↔ top = true) → ∃ i, T.endPoint (e i) = T.endPoint x) :
    T.faceWord top = List.ofFn fun i => T.endSign (e i) := by
  rw [T.faceWord_eq_map top (L := List.ofFn e), List.map_ofFn]
  · rfl
  · intro x
    rw [List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hf i, fun hx => (hs x hx).imp fun i hi => T.endPoint_injective hi⟩
  · rw [List.pairwise_ofFn]
    exact fun i j hij => hm hij

/-- If the directions of two codes agree, so do the words on the faces of their tangles. -/
theorem botWord_eq_topWord {P₂ : RawPD b c} {P₁ : RawPD a b} {o₂ : P₂.Orientation}
    {o₁ : P₁.Orientation} {T₂ : TangleB k₂ l₂} {T₁ : TangleB k₁ l₁} (h₂ : P₂.Presents o₂ T₂)
    (h₁ : P₁.Presents o₁ T₁) (h : ∀ j, o₂.out (inr (inl j)) = !o₁.out (inr (inr j))) :
    T₂.botWord = T₁.topWord := by
  obtain ⟨-, comp₂, par₂, -, -, -, -, -, -, e₂, m₂, s₂, -⟩ := h₂
  obtain ⟨-, comp₁, par₁, -, -, -, -, -, -, -, -, -, e₁, m₁, s₁, -⟩ := h₁
  choose e₂ c₂ p₂ u₂ z₂ using e₂
  choose e₁ c₁ p₁ u₁ z₁ using e₁
  have q₂ : ∀ i, T₂.curve (comp₂ (inr (inl i))) (par₂ (inr (inl i))) = T₂.endPoint (e₂ i) :=
    fun i => by rw [c₂, p₂]; rfl
  have q₁ : ∀ i, T₁.curve (comp₁ (inr (inr i))) (par₁ (inr (inr i))) = T₁.endPoint (e₁ i) :=
    fun i => by rw [c₁, p₁]; rfl
  simp only [q₂] at m₂ s₂
  simp only [q₁] at m₁ s₁
  have t₂ : ∀ i, ¬T₂.IsTopEnd (e₂ i) := fun i => (T₂.not_isTopEnd_iff _).2 (z₂ i)
  have t₁ : ∀ i, T₁.IsTopEnd (e₁ i) := z₁
  rw [botWord, topWord, faceWord_eq_ofFn T₂ false e₂ (by simpa using t₂) m₂ fun x hx =>
    s₂ x ((T₂.not_isTopEnd_iff x).1 (by simpa using hx)), faceWord_eq_ofFn T₁ true e₁
    (by simpa using t₁) m₁ fun x hx => s₁ x (hx.2 rfl)]
  refine congrArg _ (funext fun i => ?_)
  have e := h i
  rw [u₂, u₁] at e
  simp only [endSign, t₂, t₁]
  revert e
  cases (e₂ i).2 <;> cases (e₁ i).2 <;> simp

/-- **Diagrams whose directions agree can be put on top of each other.** -/
theorem exists_presents_stack {D₂ : PD b c} {D₁ : PD a b} {o₂ : D₂.Orientation}
    {o₁ : D₁.Orientation} {T₂ : TangleB k₂ l₂} {T₁ : TangleB k₁ l₁} (h₂ : D₂.Presents o₂ T₂)
    (h₁ : D₁.Presents o₁ T₁) (h : ∀ j, o₂.out (inr (inl j)) = !o₁.out (inr (inr j))) :
    ∃ (k l : ℕ) (S : TangleB k l), (D₂.stack D₁).Presents (o₂.stack o₁ h) S := by
  obtain ⟨S₂, S₁, k, l, T, i₂, i₁, hT⟩ := exists_isotopic_isProduct (botWord_eq_topWord
    ((PD.presents_toRaw _ _ _).2 h₂) ((PD.presents_toRaw _ _ _).2 h₁) h)
  obtain ⟨_, S, hS, -⟩ := PD.exists_presents_stack_isotopicB hT i₂.symm i₁.symm h₂ h₁
  exact ⟨k, l, S, hS⟩

/-- Names of points, the two ends of every arc being partners of each other, are kept by joining
pairs of points whose names are partners. -/
theorem name_foldl_joinStep {W X : Type*} [DecidableEq W] {f : W → X} {τ : X → X}
    (hτ : ∀ x, τ (τ x) = x) (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (D : Set W), TemperleyLiebB.IsPairing σ D →
      TemperleyLiebB.Joinable D L → (∀ w, σ w ≠ w → f (σ w) = τ (f w)) →
      (∀ y ∈ L, f y.2 = τ (f y.1)) → ∀ w, (L.foldl TemperleyLiebB.joinStep (σ, n)).1 w ≠ w →
        f ((L.foldl TemperleyLiebB.joinStep (σ, n)).1 w) = τ (f w) := by
  induction L with
  | nil => exact fun σ n D _ _ h _ => h
  | cons y L ih =>
    intro σ n D hσ hj h hL
    obtain ⟨h1, h2, h3, h4⟩ := hj
    rw [List.foldl_cons]
    refine ih _ _ _ (TemperleyLiebB.isPairing_splice hσ h1 h2 h3) h4 (fun w hw => ?_)
      fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have hy := hL y List.mem_cons_self
    have hy₁ := h y.1 fun e => h1 ((hσ.2 _).1 e)
    have hy₂ := h y.2 fun e => h2 ((hσ.2 _).1 e)
    simp only [TemperleyLiebB.splice] at hw ⊢
    split_ifs at hw ⊢ with e1 e2 e3
    · exact absurd rfl hw
    · have e := h w fun e => e1 (Or.inl (e.symm.trans e2))
      rw [hy₂, hy, hτ, ← e2, e]
    · have e := h w fun e => e1 (Or.inr (e.symm.trans e3))
      rw [hy₁, ← hy, ← e3, e]
    · exact h w hw

/-! ### Pictures with named darts -/

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {out front : Fin n × ZMod 4 → Bool}

/-- The names `ι` of the darts of an oriented code are compatible with the pairing `edge`, the
directions `out` and the turn about the crossings, and the strand in front is the one whose darts
have names with `front`. -/
structure IsNaming (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (out front : Fin n × ZMod 4 → Bool)
    {a b : ℕ} (P : RawPD a b) (o : P.Orientation) (ι : P.Dart → Fin n × ZMod 4) : Prop where
  /-- The names of the two ends of an arc are partners. -/
  edge_eq : ∀ d, ι (P.edge d) = edge (ι d)
  /-- The names tell the directions. -/
  out_eq : ∀ d, o.out d = out (ι d)
  /-- The names of the darts of a crossing follow each other about one crossing. -/
  turn : ∀ c i, ι (inl (c, i)) = ((ι (inl (c, 0))).1, (ι (inl (c, 0))).2 + i)
  /-- The names tell the strand in front. -/
  front_eq : ∀ c, P.oddOver c = front (ι (inl (c, 1)))

/-- Some tangle has a plane diagram with the crossings in the list `cs` and with names of the end
points, from left to right, in the list `B` on the bottom line and in `W` on the top line. -/
def IsDrawn (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (out front : Fin n × ZMod 4 → Bool)
    (cs : List (Fin n)) (B W : List (Fin n × ZMod 4)) : Prop :=
  ∃ (a b k l : ℕ) (P : RawPD a b) (o : P.Orientation) (ι : P.Dart → Fin n × ZMod 4)
    (T : TangleB k l), IsNaming edge out front P o ι ∧ P.Presents o T ∧
      List.ofFn (fun c => (ι (inl (c, 0))).1) = cs ∧ List.ofFn (fun i => ι (inr (inl i))) = B ∧
      List.ofFn (fun i => ι (inr (inr i))) = W

variable {cs cs₁ cs₂ : List (Fin n)} {B B₁ B₂ W W₁ W₂ : List (Fin n × ZMod 4)}

/-- **Pictures side by side.** -/
theorem IsDrawn.beside (h₁ : IsDrawn edge out front cs₁ B₁ W₁)
    (h₂ : IsDrawn edge out front cs₂ B₂ W₂) :
    IsDrawn edge out front (cs₁ ++ cs₂) (B₁ ++ B₂) (W₁ ++ W₂) := by
  obtain ⟨a₁, b₁, k₁, l₁, P₁, o₁, ι₁, T₁, n₁, p₁, rfl, rfl, rfl⟩ := h₁
  obtain ⟨a₂, b₂, k₂, l₂, P₂, o₂, ι₂, T₂, n₂, p₂, rfl, rfl, rfl⟩ := h₂
  obtain ⟨S₁, q₁, z₁, -⟩ := p₁.exists_integer_ends
  obtain ⟨S₂, q₂, z₂, -⟩ := p₂.exists_integer_ends
  refine ⟨_, _, _, _, PlanarTangleCode.beside P₁ P₂, besideOrientation o₁ o₂,
    fun d => Sum.elim ι₁ ι₂ (besidePlace P₁ P₂ d), _, ⟨?_, ?_, ?_, ?_⟩,
    presents_beside q₁ q₂ (z₁.trans z₂.symm), ?_, ?_, ?_⟩
  · intro d
    rw [besidePlace_edge]
    rcases besidePlace P₁ P₂ d with w | w
    exacts [n₁.edge_eq w, n₂.edge_eq w]
  · intro d
    show Sum.elim o₁.out o₂.out (besidePlace P₁ P₂ d) = _
    rcases besidePlace P₁ P₂ d with w | w
    exacts [n₁.out_eq w, n₂.out_eq w]
  · intro c i
    induction c using Fin.addCases with
    | left c =>
      rw [besidePlace_left, besidePlace_left]
      exact n₁.turn c i
    | right c =>
      rw [besidePlace_right, besidePlace_right]
      exact n₂.turn c i
  · intro c
    induction c using Fin.addCases with
    | left c =>
      rw [besidePlace_left]
      exact (Fin.append_left _ _ c).trans (n₁.front_eq c)
    | right c =>
      rw [besidePlace_right]
      exact (Fin.append_right _ _ c).trans (n₂.front_eq c)
  · exact List.ofFn_add.trans (congrArg₂ _
      (congrArg List.ofFn (funext fun c =>
        congrArg (fun w => (Sum.elim ι₁ ι₂ w).1) (besidePlace_left c 0)))
      (congrArg List.ofFn (funext fun c =>
        congrArg (fun w => (Sum.elim ι₁ ι₂ w).1) (besidePlace_right c 0))))
  · exact List.ofFn_add.trans (congrArg₂ _
      (congrArg List.ofFn (funext fun i => congrArg (Sum.elim ι₁ ι₂) (besidePlace_bot_left i)))
      (congrArg List.ofFn (funext fun i => congrArg (Sum.elim ι₁ ι₂) (besidePlace_bot_right i))))
  · exact List.ofFn_add.trans (congrArg₂ _
      (congrArg List.ofFn (funext fun i => congrArg (Sum.elim ι₁ ι₂) (besidePlace_top_left i)))
      (congrArg List.ofFn (funext fun i => congrArg (Sum.elim ι₁ ι₂) (besidePlace_top_right i))))

/-- **Pictures on top of each other.** -/
theorem IsDrawn.stack (hee : ∀ x, edge (edge x) = x) (hout : ∀ x, out (edge x) = !out x)
    (h₁ : IsDrawn edge out front cs₁ B W₁) (h₂ : IsDrawn edge out front cs₂ (W₁.map edge) W₂) :
    IsDrawn edge out front (cs₂ ++ cs₁) B W₂ := by
  obtain ⟨a, b, k₁, l₁, P₁, o₁, ι₁, T₁, n₁, p₁, rfl, rfl, rfl⟩ := h₁
  obtain ⟨b', c, k₂, l₂, P₂, o₂, ι₂, T₂, n₂, p₂, rfl, e, rfl⟩ := h₂
  have hb : b' = b := by simpa using congrArg List.length e
  subst hb
  rw [List.map_ofFn] at e
  have hmid : ∀ j, ι₂ (inr (inl j)) = edge (ι₁ (inr (inr j))) :=
    congrFun (List.ofFn_injective e)
  let D₂ := P₂.toPD (isPlanar_of_presents p₂)
  let D₁ := P₁.toPD (isPlanar_of_presents p₁)
  let q₂ : D₂.Orientation := ⟨o₂.out, o₂.out_edge, o₂.out_opp, o₂.loopDir⟩
  let q₁ : D₁.Orientation := ⟨o₁.out, o₁.out_edge, o₁.out_opp, o₁.loopDir⟩
  have hq : ∀ j, q₂.out (inr (inl j)) = !q₁.out (inr (inr j)) := fun j =>
    (n₂.out_eq _).trans ((congrArg out (hmid j)).trans
      ((hout _).trans (congrArg _ (n₁.out_eq _).symm)))
  obtain ⟨k, l, S, hS⟩ := exists_presents_stack (D₂ := D₂) (D₁ := D₁) (o₂ := q₂) (o₁ := q₁) p₂ p₁ hq
  refine ⟨a, c, k, l, (D₂.stack D₁).toRaw, (q₂.stack q₁ hq).toRaw,
    fun d => Sum.elim ι₁ ι₂ (PD.stackIncl D₂ D₁ d), S, ⟨fun d => ?_, fun d => ?_, ?_, ?_⟩, hS,
    ?_, rfl, rfl⟩
  · refine (congrArg (Sum.elim ι₁ ι₂) (PD.stackIncl_stackEdge D₂ D₁ d)).trans ?_
    refine name_foldl_joinStep hee _ _ _ ∅ (PD.isPairing_map_edge D₂ D₁)
      (PD.joinable_middle D₂ D₁ _ (List.nodup_finRange b') ∅ fun _ _ => ⟨id, id⟩) ?_ ?_ _ ?_
    · rintro (w | w) _
      exacts [n₁.edge_eq w, n₂.edge_eq w]
    · intro y hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact hmid j
    · exact fun e => PD.stackIncl_notMem D₂ D₁ d (((PD.isPairing_stackJoin D₂ D₁).2 _).1 e)
  · show Sum.elim o₁.out o₂.out (PD.stackIncl D₂ D₁ d) = _
    rcases PD.stackIncl D₂ D₁ d with w | w
    exacts [n₁.out_eq w, n₂.out_eq w]
  · intro c i
    induction c using Fin.addCases with
    | left c =>
      have e := fun i => congrArg (Sum.elim ι₁ ι₂) (PD.stackIncl_castAdd D₂ D₁ c i)
      exact (e i).trans ((n₂.turn c i).trans
        (congrArg (fun x : Fin n × ZMod 4 => (x.1, x.2 + i)) (e 0).symm))
    | right c =>
      have e := fun i => congrArg (Sum.elim ι₁ ι₂) (PD.stackIncl_natAdd D₂ D₁ c i)
      exact (e i).trans ((n₁.turn c i).trans
        (congrArg (fun x : Fin n × ZMod 4 => (x.1, x.2 + i)) (e 0).symm))
  · intro c
    induction c using Fin.addCases with
    | left c =>
      exact (Fin.append_left _ _ c).trans ((n₂.front_eq c).trans
        (congrArg (fun w => front (Sum.elim ι₁ ι₂ w)) (PD.stackIncl_castAdd D₂ D₁ c 1)).symm)
    | right c =>
      exact (Fin.append_right _ _ c).trans ((n₁.front_eq c).trans
        (congrArg (fun w => front (Sum.elim ι₁ ι₂ w)) (PD.stackIncl_natAdd D₂ D₁ c 1)).symm)
  · exact List.ofFn_add.trans (congrArg₂ _
      (congrArg List.ofFn (funext fun c =>
        congrArg (fun w => (Sum.elim ι₁ ι₂ w).1) (PD.stackIncl_castAdd D₂ D₁ c 0)))
      (congrArg List.ofFn (funext fun c =>
        congrArg (fun w => (Sum.elim ι₁ ι₂ w).1) (PD.stackIncl_natAdd D₂ D₁ c 0))))

end Checks.PlanarTangleCode
