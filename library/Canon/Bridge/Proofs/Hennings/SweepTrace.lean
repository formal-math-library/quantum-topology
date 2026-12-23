/-
The diagram of a sweep is a diagram of the link.
-/
import Canon.Bridge.Proofs.Hennings.SweepRuns
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourTrace
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelledNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedProjection

/-!
# The link of a sweep

When the events of a picture are points of a link whose projection has no other double points
than the crossings of the picture, the word of a sweep of all events is traced along the link, so
its code is a diagram of the link; its components are the curves of the picture.

## Main results

* `Canon.BeadCalculus.Sweep.Steps.numComponents_eq`: the sweep of all events draws `n` components.
* `Canon.BeadCalculus.Sweep.Steps.isProjectionOf`: the uncoloured word draws the link.
-/

noncomputable section

open Finset

namespace Canon.BeadCalculus.Sweep

open SlicedTangle

variable {n : ℕ} {N : Fin n → ℕ} {C : Type} [DecidableEq C] {P : Picture N C}
  {w : List (Slice (Fin n) (NoCoupon (Fin n)))} {L : List (Ev N)} {B : Finset (Ev N)}
  {D : Finset C}

/-- A curve with a swept event colours an end of the word. -/
theorem Steps.exists_colour (h : Steps P w L B D) {p : Ev N} (hp : p ∈ B) :
    ∃ x ∈ w, ∃ e ∈ x.src ++ x.tgt, e.1 = p.1 := by
  induction h generalizing p with
  | nil => simp at hp
  | @cross w A T B D a b a' b' c _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have new : ∀ q ∈ [a, b], (P.upper q = p) →
        ∃ x ∈ w ++ [⟨A.map P.ty, .crossing (P.ty a) (P.ty b) (P.leftOver c), T.map P.ty⟩],
          ∃ e ∈ x.src ++ x.tgt, e.1 = p.1 := fun q hq hqp => by
      refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), P.ty q, ?_,
        by rw [← hqp, Picture.upper_fst]; rfl⟩
      simp at hq
      rcases hq with rfl | rfl <;> simp [Slice.src, Generator.src]
    rcases mem_insert.1 hp with rfl | hp
    · exact new a (by simp) rfl
    rcases mem_insert.1 hp with rfl | hp
    · exact new b (by simp) rfl
    obtain ⟨x, hx, e, he, h1⟩ := ih hp
    exact ⟨x, List.mem_append_left _ hx, e, he, h1⟩
  | @cup w A T B D a b _ _ _ _ _ _ _ _ ih =>
    rcases mem_insert.1 hp with rfl | hp
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), P.ty a,
        by simp [Slice.tgt, Generator.tgt], by rw [Picture.lower_fst]; rfl⟩
    obtain ⟨x, hx, e, he, h1⟩ := ih hp
    exact ⟨x, List.mem_append_left _ hx, e, he, h1⟩
  | @cap w A T B D a b _ _ _ _ _ _ ih =>
    rcases mem_insert.1 hp with rfl | hp
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), P.ty a,
        by simp [Slice.src, Generator.src], by rw [Picture.upper_fst]; rfl⟩
    obtain ⟨x, hx, e, he, h1⟩ := ih hp
    exact ⟨x, List.mem_append_left _ hx, e, he, h1⟩

omit [DecidableEq C] in
/-- Both edges at an event have it as an end. -/
theorem Picture.ends_of_succEv {e p : Ev N} (he : succEv e = p) :
    (P.upper e = p ∨ P.lower e = p) ∧ (P.upper (succEv e) = p ∨ P.lower (succEv e) = p) := by
  subst he
  constructor
  · cases hu : P.up e <;> simp [Picture.upper, Picture.lower, hu]
  · cases hu : P.up (succEv e) <;> simp [Picture.upper, Picture.lower, hu]

/-- A trace of colours through a sweep gives the edges made so far colours that a swept event does
not change. -/
theorem Steps.exists_colouring (h : Steps P w L B D) {α : Type} [Nonempty α] {T C' : List α}
    (hT : Traces w [] T C') :
    ∃ γ : Ev N → α, T = L.map γ ∧
      (∀ e, succEv e ∈ B →
        P.lower e ∈ B ∧ P.lower (succEv e) ∈ B ∧ γ e = γ (succEv e)) ∧
      ∀ c ∈ C', ∃ e, P.lower e ∈ B ∧ γ e = c := by
  induction h generalizing T C' with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hT
    exact ⟨fun _ => Classical.arbitrary α, rfl, by simp, by simp⟩
  | @cross w A R B D a b a' b' c h hpB hqB hpq _ _ _ hla hlb _ _ _ _ ih =>
    obtain ⟨T₁, C₁, C₂, h1, h2, rfl⟩ := hT.exists_of_append
    obtain ⟨γ, rfl, hγ, hC⟩ := ih h1
    obtain ⟨-, h2, h3⟩ := h2
    obtain ⟨hnd, hiff⟩ := h.nodup_and_mem_line_iff
    have la := (hiff a).1 (by simp)
    have lb := (hiff b).1 (by simp)
    have hab : a' ≠ b' := fun e => hpq (by rw [← hla, ← hlb, e])
    have hne_a : a ≠ a' := fun e => hpB (by rw [← hla, ← e]; exact la.1)
    have hne_b : b ≠ b' := fun e => hqB (by rw [← hlb, ← e]; exact lb.1)
    set B' := insert (P.upper a) (insert (P.upper b) B)
    set γ' := Function.update (Function.update γ a' (γ a)) b' (γ b) with hγ'
    have hkeep : ∀ e, P.lower e ∈ B → γ' e = γ e := fun e he => by
      rw [hγ', Function.update_of_ne, Function.update_of_ne] <;> rintro rfl
      exacts [hpB (hla ▸ he), hqB (hlb ▸ he)]
    have hside : ∀ p x₀ x₁, x₀ ≠ x₁ → P.upper x₀ = p → P.lower x₁ = p → P.lower x₀ ∈ B →
        p ∈ B' → γ' x₁ = γ x₀ →
        ∀ e, succEv e = p →
          P.lower e ∈ B' ∧ P.lower (succEv e) ∈ B' ∧ γ' e = γ' (succEv e) := by
      intro p x₀ x₁ hne h0 h1 hB0 hp hval e he
      have key : ∀ x, (P.upper x = p ∨ P.lower x = p) → P.lower x ∈ B' ∧ γ' x = γ x₀
          := fun x hx => by
        rcases Picture.eq_or_eq_of_ends hne hx (.inl h0) (.inr h1) with rfl | rfl
        · exact ⟨by simp [B', hB0], hkeep _ hB0⟩
        · exact ⟨h1 ▸ hp, hval⟩
      have k1 := key e (Picture.ends_of_succEv he).1
      have k2 := key (succEv e) (Picture.ends_of_succEv he).2
      exact ⟨k1.1, k2.1, k1.2.trans k2.2.symm⟩
    refine ⟨γ', ?_, fun e he => ?_, ?_⟩
    · rw [← h2]
      simp only [List.length_map, List.map_append, List.map_cons]
      rw [List.take_left' (by simp), List.drop_left' (by simp)]
      simp only [List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append]
      rw [show (A.map γ ++ γ a :: γ b :: R.map γ).drop (A.length + 2) = R.map γ by
        rw [List.drop_append, List.drop_eq_nil_of_le (by simp)]; simp]
      simp [hγ', Function.update_of_ne hab]
      congr 1
      · exact List.map_congr_left fun e he => (hkeep e ((hiff e).1 (by simp [he])).1).symm
      · congr 2
        exact List.map_congr_left fun e he => (hkeep e ((hiff e).1 (by simp [he])).1).symm
    · simp only [B', mem_insert] at he
      rcases he with he | he | he
      · exact hside _ a a' hne_a rfl hla la.1 (by simp [B'])
          (by simp [hγ', Function.update_of_ne hab]) e he
      · exact hside _ b b' hne_b rfl hlb lb.1 (by simp [B']) (by simp [hγ']) e he
      · obtain ⟨k1, k2, k3⟩ := hγ e he
        exact ⟨by simp [B', k1], by simp [B', k2], by rw [hkeep _ k1, hkeep _ k2, k3]⟩
    · intro x hx
      subst h3
      rw [List.append_nil] at hx
      obtain ⟨e, he, rfl⟩ := hC x hx
      exact ⟨e, by simp [B', he], hkeep e he⟩
  | @cup w A R B D a b h hpB hb hu _ _ _ _ ih =>
    obtain ⟨T₁, C₁, C₂, h1, h2, rfl⟩ := hT.exists_of_append
    obtain ⟨γ, rfl, hγ, hC⟩ := ih h1
    obtain ⟨-, z, Z, rfl, h2, rfl⟩ := h2
    obtain ⟨hnd, hiff⟩ := h.nodup_and_mem_line_iff
    have hab : a ≠ b := fun e => by rw [e] at hu; cases hq : P.up b <;> simp [hq] at hu
    set γ' := Function.update (Function.update γ a z) b z with hγ'
    have hkeep : ∀ e, P.lower e ∈ B → γ' e = γ e := fun e he => by
      rw [hγ', Function.update_of_ne, Function.update_of_ne] <;> rintro rfl
      exacts [hpB he, hpB (hb ▸ he)]
    have hza : γ' a = z := by simp [hγ', Function.update_of_ne hab]
    have hzb : γ' b = z := by simp [hγ']
    refine ⟨γ', ?_, fun e he => ?_, ?_⟩
    · rw [← h2]
      simp only [List.length_map, List.map_append, List.map_cons, hza, hzb]
      rw [List.take_left' (by simp), List.drop_left' (by simp)]
      simp
      congr 1
      · exact List.map_congr_left fun e he => (hkeep e ((hiff e).1 (by simp [he])).1).symm
      · congr 2
        exact List.map_congr_left fun e he => (hkeep e ((hiff e).1 (by simp [he])).1).symm
    · rcases mem_insert.1 he with he | he
      · have key : ∀ x, (P.upper x = P.lower a ∨ P.lower x = P.lower a) →
            P.lower x ∈ insert (P.lower a) B ∧ γ' x = z := fun x hx => by
          rcases Picture.eq_or_eq_of_ends hab hx (.inr rfl) (.inr hb) with rfl | rfl
          · exact ⟨by simp, hza⟩
          · exact ⟨by simp [hb], hzb⟩
        have k1 := key e (Picture.ends_of_succEv he).1
        have k2 := key (succEv e) (Picture.ends_of_succEv he).2
        exact ⟨k1.1, k2.1, k1.2.trans k2.2.symm⟩
      · obtain ⟨k1, k2, k3⟩ := hγ e he
        exact ⟨by simp [k1], by simp [k2], by rw [hkeep _ k1, hkeep _ k2, k3]⟩
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl
      · obtain ⟨e, he, rfl⟩ := hC x hx
        exact ⟨e, by simp [he], hkeep e he⟩
      · exact ⟨a, by simp, hza⟩
  | @cap w A R B D a b h hpB hb hu _ _ ih =>
    obtain ⟨T₁, C₁, C₂, h1, h2, rfl⟩ := hT.exists_of_append
    obtain ⟨γ, rfl, hγ, hC⟩ := ih h1
    obtain ⟨-, z, hz, h2, rfl⟩ := h2
    obtain ⟨hnd, hiff⟩ := h.nodup_and_mem_line_iff
    have hab : a ≠ b := fun e => by rw [e] at hu; cases hq : P.up b <;> simp [hq] at hu
    simp only [List.length_map, List.map_append, List.map_cons] at hz h2
    rw [List.drop_left' (by simp)] at hz
    simp at hz
    refine ⟨γ, ?_, fun e he => ?_, ?_⟩
    · rw [← h2, List.take_left' (by simp), List.drop_append,
        List.drop_eq_nil_of_le (by simp)]
      simp
    · rcases mem_insert.1 he with he | he
      · have key : ∀ x, (P.upper x = P.upper a ∨ P.lower x = P.upper a) →
            P.lower x ∈ insert (P.upper a) B ∧ γ x = z := fun x hx => by
          rcases Picture.eq_or_eq_of_ends hab hx (.inl rfl) (.inl hb) with rfl | rfl
          · exact ⟨mem_insert_of_mem ((hiff x).1 (by simp)).1, hz.1⟩
          · exact ⟨mem_insert_of_mem ((hiff x).1 (by simp)).1, hz.2⟩
        have k1 := key e (Picture.ends_of_succEv he).1
        have k2 := key (succEv e) (Picture.ends_of_succEv he).2
        exact ⟨k1.1, k2.1, k1.2.trans k2.2.symm⟩
      · obtain ⟨k1, k2, k3⟩ := hγ e he
        exact ⟨by simp [k1], by simp [k2], k3⟩
    · intro x hx
      rw [List.append_nil] at hx
      obtain ⟨e, he, rfl⟩ := hC x hx
      exact ⟨e, by simp [he], rfl⟩

/-- The sweep of all events of `n` curves draws a link of `n` components. -/
theorem Steps.numComponents_eq [Fintype C] (h : Steps P w [] univ univ) (hN : ∀ i, 0 < N i) :
    (⟨w, h.isPath⟩ : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []).linkDiagram.numComponents =
      n := by
  refine (isComponentLabelled_of_traces _ (fun i => ?_) fun {α} _ {C'} hC => ?_).1
  · exact h.exists_colour (p := ⟨i, ⟨0, hN i⟩⟩) (mem_univ _)
  · obtain ⟨γ, -, hγ, hc⟩ := h.exists_colouring hC
    refine ⟨fun i => γ ⟨i, ⟨0, hN i⟩⟩, fun c hc' => ?_⟩
    obtain ⟨e, -, rfl⟩ := hc c hc'
    refine ⟨e.1, ?_⟩
    obtain ⟨j, -, -, hj⟩ := exists_iterate_succEv (⟨e.1, ⟨0, hN e.1⟩⟩ : Ev N) (e := e) rfl
    rw [← hj]
    clear hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine Eq.trans ?_ (hγ _ (mem_univ _)).2.2
      simpa [succEv, iterate_succEv_fst] using ih

variable {K : Link} {mid pt : Ev N → EuclideanSpace ℝ (Fin 3)}

/-- The word of a sweep is traced along a link whose points are the events and, between them,
the middles of the edges. -/
theorem Steps.exists_traced (h : Steps P w L B D)
    (hmid : ∀ e, K.IsSimplePoint (mid e))
    (hinj : Function.Injective mid)
    (hlead0 : ∀ e, P.kind (succEv e) = none → K.Leads (mid e) (mid (succEv e)))
    (hlead1 : ∀ e, P.kind (succEv e) ≠ none →
      K.Leads (mid e) (pt (succEv e)) ∧ K.Leads (pt (succEv e)) (mid (succEv e)))
    (hX : ∀ p q c, P.kind p = some (c, P.leftOver c) → P.kind q = some (c, !P.leftOver c) →
      groundPoint (pt p) = groundPoint (pt q) ∧
      (if P.leftOver c then pt q 2 < pt p 2 else pt p 2 < pt q 2) ∧
      K.TurnsLeft (P.up p) (P.up q) (pt p) (pt q))
    (hsep : ∀ p q c c' o o', P.kind p = some (c, o) → P.kind q = some (c', o') →
      groundPoint (pt p) = groundPoint (pt q) → c = c') :
    ∃ X : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
      Traced K w [] (L.map mid) X ∧ (X.map fun x => groundPoint x.1).Nodup ∧
        (∀ x ∈ X, ∃ p c, p ∈ B ∧ P.kind p = some (c, true) ∧ x.1 = pt p) ∧
        ∀ p ∈ B, P.kind p ≠ none → ∃ x ∈ X, pt p = x.1 ∨ pt p = x.2 := by
  have simplePQ : ∀ l : List (Ev N), ∀ y ∈ l.map mid, K.IsSimplePoint y := fun l y hy => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
    exact hmid e
  have stay : ∀ l : List (Ev N), TracedStrands K (l.map P.ty) (l.map mid) (l.map mid) := fun l =>
    TracedStrands.refl (by simp)
  induction h with
  | nil => exact ⟨[], .nil _, by simp, by simp, by simp⟩
  | @cross w A R B D a b a' b' c h hpB hqB hpq hc hka hkb hla hlb hua hub _ _ ih =>
    obtain ⟨X, hT, hnd, hfrom, hto⟩ := ih
    obtain ⟨hg, hz, hturn⟩ := hX _ _ c hka hkb
    have upa : P.up (P.upper a) = P.up a := by
      cases hu : P.up a
      · simp [Picture.upper, hu]
      · have h' := hua.trans hu
        simp only [Picture.lower, h', if_true] at hla
        rw [← hla, h']
    have upb : P.up (P.upper b) = P.up b := by
      cases hu : P.up b
      · simp [Picture.upper, hu]
      · have h' := hub.trans hu
        simp only [Picture.lower, h', if_true] at hlb
        rw [← hlb, h']
    have strand : ∀ e e', P.lower e' = P.upper e → P.up e' = P.up e →
        P.kind (P.upper e) ≠ none →
        K.DirLeads (P.up e) (mid e) (pt (P.upper e)) ∧
          K.DirLeads (P.up e) (pt (P.upper e)) (mid e') := by
      intro e e' hl hu hk
      cases hue : P.up e
      · have h' := hu.trans hue
        simp only [Picture.lower, Picture.upper, h', hue, if_false, Bool.false_eq_true] at hl hk ⊢
        have := hlead1 e' (hl ▸ hk)
        rw [hl] at this
        exact ⟨this.2, this.1⟩
      · have h' := hu.trans hue
        simp only [Picture.lower, Picture.upper, h', hue, if_true] at hl hk ⊢
        subst hl
        exact hlead1 e hk
    set x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
      if P.leftOver c then (pt (P.upper a), pt (P.upper b)) else (pt (P.upper b), pt (P.upper a))
      with hx
    have hx1 : groundPoint x.1 = groundPoint (pt (P.upper a)) := by
      cases ho : P.leftOver c <;> simp [hx, ho, hg]
    refine ⟨X ++ [x], hT.append (Traced.cons (X := [x]) (Y := []) ⟨?_, A.map mid,
      [mid a, mid b], R.map mid, A.map mid, [mid b', mid a'], R.map mid, by simp, rfl,
      stay A, stay R, mid a, mid b, mid a', mid b', pt (P.upper a), pt (P.upper b), rfl, rfl,
      rfl, strand a a' hla hua (by simp [hka]), strand b b' hlb hub (by simp [hkb]), hg, hz,
      ?_⟩ (by simpa using Traced.nil _)), ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact simplePQ _ y hy
      · refine simplePQ (A ++ b' :: a' :: R) y ?_
        simpa using hy
    · simpa [Picture.ty, upa, upb] using hturn
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hnd, by simp, fun y hy y' hy' => ?_⟩
      simp only [List.mem_singleton] at hy'
      subst hy'
      obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hy
      obtain ⟨p, c', hp, hk, hzp⟩ := hfrom z hz'
      intro e
      rw [hzp, hx1] at e
      exact hc ((hsep _ _ _ _ _ _ hk hka e) ▸ h.mem_of_kind hp hk)
    · intro z hz'
      rcases List.mem_append.1 hz' with hz' | hz'
      · obtain ⟨p, c', hp, hk, hzp⟩ := hfrom z hz'
        exact ⟨p, c', by simp [hp], hk, hzp⟩
      · simp only [List.mem_singleton] at hz'
        subst hz'
        cases ho : P.leftOver c
        · exact ⟨P.upper b, c, by simp, by simp [hkb, ho], by simp [hx, ho]⟩
        · exact ⟨P.upper a, c, by simp, by simp [hka, ho], by simp [hx, ho]⟩
    · intro p hp hk
      simp only [mem_insert] at hp
      rcases hp with rfl | rfl | hp
      · exact ⟨x, by simp, by cases ho : P.leftOver c <;> simp [hx, ho]⟩
      · exact ⟨x, by simp, by cases ho : P.leftOver c <;> simp [hx, ho]⟩
      · obtain ⟨z, hz', h'⟩ := hto p hp hk
        exact ⟨z, by simp [hz'], h'⟩
  | @cup w A R B D a b h hpB hb hu hk _ _ _ ih =>
    obtain ⟨X, hT, hnd, hfrom, hto⟩ := ih
    have hab : mid a ≠ mid b := fun e => by
      have e' := hinj e
      rw [e'] at hu
      cases hq : P.up b <;> simp [hq] at hu
    have hlead : K.DirLeads (P.up a) (mid b) (mid a) := by
      cases hua : P.up a <;> rw [hua] at hu <;>
        simp [Picture.lower, hu, hua] at hb hk <;>
        simp only [Link.DirLeads, if_true, if_false, Bool.false_eq_true]
      · subst hb; exact hlead0 a hk
      · rw [← hb] at hk ⊢; exact hlead0 b hk
    refine ⟨X, ?_, hnd, fun x hx => ?_, fun p hp hk' => ?_⟩
    · have := hT.append (Traced.cons (x := ⟨A.map P.ty, .cup (P.ty a), R.map P.ty⟩) (X := [])
        (Q := (A ++ a :: b :: R).map mid) ⟨?_, A.map mid, [], R.map mid, A.map mid,
          [mid a, mid b], R.map mid, by simp, by simp, stay A, stay R, mid a, mid b, rfl, rfl,
          rfl, hab, hlead⟩ (Traced.nil _))
      · simpa using this
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy <;> exact simplePQ _ y hy
    · obtain ⟨p, c', hp, h'⟩ := hfrom x hx
      exact ⟨p, c', by simp [hp], h'⟩
    · rcases mem_insert.1 hp with rfl | hp
      · exact absurd hk hk'
      · exact hto p hp hk'
  | @cap w A R B D a b h hpB hb hu hk _ ih =>
    obtain ⟨X, hT, hnd, hfrom, hto⟩ := ih
    have hab : mid a ≠ mid b := fun e => by
      have e' := hinj e
      rw [e'] at hu
      cases hq : P.up b <;> simp [hq] at hu
    have hlead : K.DirLeads (P.up a) (mid a) (mid b) := by
      cases hua : P.up a <;> rw [hua] at hu <;>
        simp [Picture.upper, hu, hua] at hb hk <;>
        simp only [Link.DirLeads, if_true, if_false, Bool.false_eq_true]
      · rw [← hb] at hk ⊢; exact hlead0 b hk
      · subst hb; exact hlead0 a hk
    refine ⟨X, ?_, hnd, fun x hx => ?_, fun p hp hk' => ?_⟩
    · have := hT.append (Traced.cons (x := ⟨A.map P.ty, .cap (P.ty a), R.map P.ty⟩) (X := [])
        (Q := (A ++ R).map mid) ⟨?_, A.map mid, [mid a, mid b], R.map mid, A.map mid, [],
          R.map mid, by simp, by simp, stay A, stay R, mid a, mid b, rfl, rfl, rfl, hab, hlead⟩
        (Traced.nil _))
      · simpa using this
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy <;> exact simplePQ _ y hy
    · obtain ⟨p, c', hp, h'⟩ := hfrom x hx
      exact ⟨p, c', by simp [hp], h'⟩
    · rcases mem_insert.1 hp with rfl | hp
      · exact absurd hk hk'
      · exact hto p hp hk'

/-- The uncoloured word of a sweep of all events is a diagram of the link whose double points are
the crossings of the picture. -/
theorem Steps.isProjectionOf [Fintype C] (h : Steps P w [] univ univ) (hN : ∀ i, 0 < N i)
    (hn : K.numComponents = n) (himm : ∀ i t, deriv (K.shadow i) t ≠ 0)
    (hmid : ∀ e, K.IsSimplePoint (mid e)) (hinj : Function.Injective mid)
    (hlead0 : ∀ e, P.kind (succEv e) = none → K.Leads (mid e) (mid (succEv e)))
    (hlead1 : ∀ e, P.kind (succEv e) ≠ none →
      K.Leads (mid e) (pt (succEv e)) ∧ K.Leads (pt (succEv e)) (mid (succEv e)))
    (hX : ∀ p q c, P.kind p = some (c, P.leftOver c) → P.kind q = some (c, !P.leftOver c) →
      groundPoint (pt p) = groundPoint (pt q) ∧
      (if P.leftOver c then pt q 2 < pt p 2 else pt p 2 < pt q 2) ∧
      K.TurnsLeft (P.up p) (P.up q) (pt p) (pt q))
    (hsep : ∀ p q c c' o o', P.kind p = some (c, o) → P.kind q = some (c', o') →
      groundPoint (pt p) = groundPoint (pt q) → c = c')
    (hcover : ∀ i u, K.IsDoublePoint (i, u) → ∃ p, P.kind p ≠ none ∧ K.curve i u = pt p) :
    ((⟨w, h.isPath⟩ : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []).colourStrands
      (fun _ => ()) : SlicedTangle Unit (NoCoupon Unit) [] []).linkDiagram.IsProjectionOf K := by
  obtain ⟨X, hT, hnd, -, hto⟩ := h.exists_traced hmid hinj hlead0 hlead1 hX hsep
  obtain ⟨hgen, strand, hV, -⟩ := Traced.exists_isProjectionVia
    (⟨w, h.isPath⟩ : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []) hT himm hnd
    (fun i u hd => by
      obtain ⟨p, hp, e⟩ := hcover i u hd
      obtain ⟨x, hx, h'⟩ := hto p (mem_univ _) hp
      exact ⟨x, hx, e ▸ h'⟩) (.inr ((h.numComponents_eq hN).trans hn.symm))
  exact LinkDiagram.IsProjectionOf.of_isIso ⟨hgen, strand, hV⟩
    (linkDiagram_colourStrands_isIso _ _)

end Canon.BeadCalculus.Sweep

end
