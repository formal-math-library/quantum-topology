import Canon.Lemmas.Diagram.Erase

/-!
# Circles of states near a bigon or two curls

A bigon and a pair of curls of a diagram `D` are found at two crossings.  This file compares the
closed curves of the smoothings of `D` that differ only there, among them the smoothing that
passes straight through these crossings, which by `Diagram.PD.ErasesVia.numCircles_eq` gives the
circles of the diagram with the crossings erased.  (A single curl is treated in
`Canon.Lemmas.Diagram.CurlCircles`.)

## Cutting arcs out of a smoothing

Setting of `Canon.Lemmas.StateCircles.Basic`: a set `H` of darts with two involutions without
fixed points, the arcs `α` and a pairing `τ` of the darts at every crossing; the closed curves are
the classes of `circleSetoid α τ`.  If `α p = q`, the arc `p q` can be cut out of the pairing `τ`:
in `Diagram.detach τ p q` the darts `p` and `q` are paired with each other, and so are their
former partners.  The arc becomes a closed curve of its own and nothing else changes
(`StateCircles.numCircles_detach_right`, the lemma `StateCircles.numCircles_detach` with the two
involutions exchanged).

Cutting out all arcs inside a local picture replaces a pairing by a normal form that only
remembers how the picture joins its boundary darts (`StateCircles.cutAll`, with the number
`StateCircles.cutCount` of closed curves split off).  Two pairings that agree outside the picture
and have the same normal form have the same number of closed curves up to the numbers of cuts
(`StateCircles.numCircles_add_eq_of_cutAll_eq`), and normal form and number of cuts are computed
inside the local picture (`StateCircles.cutAll_map`), where they can be evaluated.

## Local pictures of a diagram

The darts at some crossings of a diagram are the image of a local picture `Fin k × ZMod 4`
(`Diagram.PD.localDart`), on which a smoothing only depends on the flags telling whether it joins
each chosen dart to the next dart counterclockwise (`Diagram.PD.localSmooth`).

## Main statements

* `Diagram.PD.numCircles_smooth_of_bigon_pass`, `Diagram.PD.numCircles_smooth_of_bigon`: the four
  smoothings at a bigon.
* `Diagram.PD.numCircles_smooth_of_two_curls`: the four smoothings at two curls.
-/

namespace Diagram

variable {H : Type*} [DecidableEq H] {e : H → H} {L : Type*} [DecidableEq L]

/-- A cut inside the image of an injection `ι` is computed before applying `ι`. -/
theorem detach_map {ι : L → H} (hι : Function.Injective ι) {σ : L → L}
    (heσ : ∀ l, e (ι l) = ι (σ l)) (p q l : L) :
    detach e (ι p) (ι q) (ι l) = ι (detach σ p q l) := by
  unfold detach
  rw [heσ, hι.swap_apply, heσ, hι.swap_apply]

omit [DecidableEq L] in
/-- A cut inside the image of `ι` does not change the pairing outside that image. -/
theorem detach_apply_of_notMem_range (he : ∀ x, e (e x) = x) {ι : L → H} {σ : L → L}
    (heσ : ∀ l, e (ι l) = ι (σ l)) (p q : L) {h : H} (hh : h ∉ Set.range ι) :
    detach e (ι p) (ι q) h = e h := by
  apply detach_of_ne he
  · rintro rfl; exact hh ⟨p, rfl⟩
  · rintro rfl; exact hh ⟨q, rfl⟩
  · rintro rfl; exact hh ⟨σ p, (heσ p).symm⟩
  · rintro rfl; exact hh ⟨σ q, (heσ q).symm⟩

end Diagram

namespace StateCircles

open Diagram

variable {H : Type*} [DecidableEq H]

/-- **Cutting out an arc.**  Let `α` and `τ` be involutions on a finite set of darts, `τ` without
fixed points, and let `p q` be an arc (`α p = q`, `p ≠ q`).  Cutting the arc out of `τ` splits
off the closed curve that consists of `p` and `q` alone, so there is one closed curve more,
unless `τ` paired `p` with `q` already. -/
theorem numCircles_detach_right [Finite H] {α τ : H → H} (hα : ∀ x, α (α x) = x)
    (hτ : ∀ x, τ (τ x) = x) (hτf : ∀ x, τ x ≠ x) {p q : H} (hpq : p ≠ q) (hαp : α p = q) :
    numCircles α (detach τ p q) = numCircles α τ + if τ p = q then 0 else 1 := by
  rw [Contraction.numCircles_comm, numCircles_detach hτ hτf hα hpq hαp,
    Contraction.numCircles_comm]

/-- Cut out the arcs of a list one after the other. -/
def cutAll : (H → H) → List (H × H) → H → H
  | τ, [] => τ
  | τ, e :: es => cutAll (detach τ e.1 e.2) es

/-- The number of arcs of the list whose two ends are not already paired when the arc is cut
out: the number of closed curves that the cuts split off. -/
def cutCount : (H → H) → List (H × H) → ℕ
  | _, [] => 0
  | τ, e :: es => (if τ e.1 = e.2 then 0 else 1) + cutCount (detach τ e.1 e.2) es

/-- Cutting out a list of arcs of the diagram raises the number of closed curves by the number
of cuts that split off a closed curve. -/
theorem numCircles_cutAll [Finite H] (α : H → H) (hα : ∀ x, α (α x) = x)
    (hαf : ∀ x, α x ≠ x) (es : List (H × H)) (hes : ∀ e ∈ es, α e.1 = e.2) :
    ∀ τ : H → H, (∀ x, τ (τ x) = x) → (∀ x, τ x ≠ x) →
      numCircles α (cutAll τ es) = numCircles α τ + cutCount τ es := by
  induction es with
  | nil => intro τ _ _; rfl
  | cons e es ih =>
    intro τ hτ hτf
    have he : α e.1 = e.2 := hes e List.mem_cons_self
    have hes' : ∀ e' ∈ es, α e'.1 = e'.2 := fun e' h => hes e' (List.mem_cons_of_mem _ h)
    have hpq : e.1 ≠ e.2 := fun h' => hαf e.1 (by rw [he, ← h'])
    show numCircles α (cutAll (detach τ e.1 e.2) es) =
      numCircles α τ + ((if τ e.1 = e.2 then 0 else 1) + cutCount (detach τ e.1 e.2) es)
    rw [ih hes' _ (detach_detach hτ e.1 e.2) (detach_ne hτf e.1 e.2),
      numCircles_detach_right hα hτ hτf hpq he, Nat.add_assoc]

variable {L : Type*} [DecidableEq L]

/-- Cutting out arcs inside the image of an injection `ι` is computed before applying `ι`: the
resulting pairing is the local result on the image, the old pairing outside, and the numbers of
cuts agree. -/
theorem cutAll_map {ι : L → H} (hι : Function.Injective ι) (es : List (L × L)) :
    ∀ (σ : L → L) (τ : H → H), (∀ x, τ (τ x) = x) → (∀ l, τ (ι l) = ι (σ l)) →
      (∀ l, cutAll τ (es.map (Prod.map ι ι)) (ι l) = ι (cutAll σ es l)) ∧
      (∀ h, h ∉ Set.range ι → cutAll τ (es.map (Prod.map ι ι)) h = τ h) ∧
      cutCount τ (es.map (Prod.map ι ι)) = cutCount σ es := by
  induction es with
  | nil => intro σ τ _ hτσ; exact ⟨hτσ, fun _ _ => rfl, rfl⟩
  | cons e es ih =>
    intro σ τ hτ hτσ
    obtain ⟨i1, i2, i3⟩ := ih (detach σ e.1 e.2) (detach τ (ι e.1) (ι e.2))
      (detach_detach hτ _ _) (detach_map hι hτσ e.1 e.2)
    refine ⟨i1, fun x hx => ?_, ?_⟩
    · exact (i2 x hx).trans (detach_apply_of_notMem_range hτ hτσ e.1 e.2 hx)
    · show (if τ (ι e.1) = ι e.2 then 0 else 1) +
          cutCount (detach τ (ι e.1) (ι e.2)) (es.map (Prod.map ι ι)) =
        (if σ e.1 = e.2 then 0 else 1) + cutCount (detach σ e.1 e.2) es
      rw [i3, hτσ]
      by_cases h : σ e.1 = e.2
      · rw [if_pos h, if_pos (congrArg ι h)]
      · rw [if_neg h, if_neg fun h' => h (hι h')]

/-- **Local pictures.**  Let `ι` embed a set `L` of local darts into the darts of a diagram with
arc involution `α`, let `es` list arcs of the diagram that join local darts, and fix a pairing
`τ₀`.  There is a function `F` of local pairings such that, for every pairing `τ` that agrees
with `τ₀` outside the local darts and is given by `σ` on them, the number of closed curves of `τ`
plus the number of cuts is the value of `F` at the local pairing left after the arcs of `es` are
cut out of `σ`. -/
theorem exists_numCircles_add_eq [Finite H] (α : H → H) (hα : ∀ x, α (α x) = x)
    (hαf : ∀ x, α x ≠ x) {ι : L → H} (hι : Function.Injective ι) (es : List (L × L))
    (hes : ∀ e ∈ es, α (ι e.1) = ι e.2) (τ₀ : H → H) :
    ∃ F : (L → L) → ℕ, ∀ (τ : H → H) (σ : L → L), (∀ x, τ (τ x) = x) → (∀ x, τ x ≠ x) →
      (∀ l, τ (ι l) = ι (σ l)) → (∀ h, h ∉ Set.range ι → τ h = τ₀ h) →
      numCircles α τ + cutCount σ es = F (cutAll σ es) := by
  classical
  refine ⟨fun v => numCircles α fun h => if hh : h ∈ Set.range ι then ι (v hh.choose) else τ₀ h,
    fun τ σ hτ hτf hτσ hout => ?_⟩
  have hes' : ∀ e ∈ es.map (Prod.map ι ι), α e.1 = e.2 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact hes e' he'
  obtain ⟨i1, i2, i3⟩ := cutAll_map hι es σ τ hτ hτσ
  rw [← i3, ← numCircles_cutAll α hα hαf _ hes' τ hτ hτf]
  congr 1
  funext h
  by_cases hh : h ∈ Set.range ι
  · rw [dif_pos hh]
    have e := hh.choose_spec
    conv_lhs => rw [← e]
    rw [i1]
  · rw [dif_neg hh, i2 h hh, hout h hh]

/-- **Comparison of two local states.**  Two pairings that agree outside the local darts, and
whose local pairings coincide after the arcs of `es` are cut out, have the same number of closed
curves up to the numbers of cuts. -/
theorem numCircles_add_eq_of_cutAll_eq [Finite H] (α : H → H) (hα : ∀ x, α (α x) = x)
    (hαf : ∀ x, α x ≠ x) {ι : L → H} (hι : Function.Injective ι) (es : List (L × L))
    (hes : ∀ e ∈ es, α (ι e.1) = ι e.2) {τ₁ τ₂ : H → H} {σ₁ σ₂ : L → L}
    (hτ₁ : ∀ x, τ₁ (τ₁ x) = x) (hτ₁f : ∀ x, τ₁ x ≠ x)
    (hτ₂ : ∀ x, τ₂ (τ₂ x) = x) (hτ₂f : ∀ x, τ₂ x ≠ x)
    (h₁ : ∀ l, τ₁ (ι l) = ι (σ₁ l)) (h₂ : ∀ l, τ₂ (ι l) = ι (σ₂ l))
    (hout : ∀ h, h ∉ Set.range ι → τ₁ h = τ₂ h)
    (hcan : cutAll σ₁ es = cutAll σ₂ es) :
    numCircles α τ₁ + cutCount σ₁ es = numCircles α τ₂ + cutCount σ₂ es := by
  obtain ⟨F, hF⟩ := exists_numCircles_add_eq α hα hαf hι es hes τ₂
  rw [hF τ₁ σ₁ hτ₁ hτ₁f h₁ hout, hF τ₂ σ₂ hτ₂ hτ₂f h₂ (fun _ _ => rfl), hcan]

end StateCircles

namespace Diagram

namespace PD

open StateCircles

variable (D : PD) {k : ℕ} (d : Fin k → D.Dart)

/-! ### The local picture at some crossings -/

/-- The dart named by a point of the local picture at the darts `d 0, …, d (k - 1)`: the point
`(i, m)` names the dart reached from `d i` by `m` steps counterclockwise around its crossing. -/
def localDart (l : Fin k × ZMod 4) : D.Dart := ((d l.1).1, (d l.1).2 + l.2)

/-- The pairing of the local picture in which, at the `i`-th crossing, the chosen dart is paired
with the next dart counterclockwise if the flag `u i` is true, and with the previous one
otherwise. -/
def localSmooth (u : Fin k → Bool) (l : Fin k × ZMod 4) : Fin k × ZMod 4 :=
  (l.1, if (decide (l.2 = 0 ∨ l.2 = 2) == u l.1) = true then l.2 + 1 else l.2 - 1)

/-- The pairing of the local picture that joins opposite darts at every crossing. -/
def localPass (l : Fin k × ZMod 4) : Fin k × ZMod 4 := (l.1, l.2 + 2)

/-- The flags of a state at the darts `d i`: whether its smoothing joins `d i` to the next dart
counterclockwise. -/
def joinFlags (s : D.State) (i : Fin k) : Bool := decide (D.isOver (d i) = s (d i).1)

variable {D} {d}

/-- Darts at different crossings give an injective local picture. -/
theorem localDart_injective (hd : Function.Injective fun i => (d i).1) :
    Function.Injective (D.localDart d) := by
  rintro ⟨i, m⟩ ⟨i', m'⟩ h
  have h0 : (D.localDart d (i, m)).1 = (D.localDart d (i', m')).1 := congrArg Prod.fst h
  have h1 : i = i' := hd h0
  subst h1
  have h2 : (D.localDart d (i, m)).2 = (D.localDart d (i, m')).2 := congrArg Prod.snd h
  have h3 : (d i).2 + m = (d i).2 + m' := h2
  rw [add_left_cancel h3]

/-- A dart outside the local picture lies at another crossing. -/
theorem fst_ne_of_notMem_range {h : D.Dart} (hh : h ∉ Set.range (D.localDart d)) (i : Fin k) :
    (d i).1 ≠ h.1 := by
  intro hi
  refine hh ⟨(i, h.2 - (d i).2), ?_⟩
  show ((d i).1, (d i).2 + (h.2 - (d i).2)) = h
  rw [add_sub_cancel, hi]

/-- The smoothing of a state in the local picture. -/
theorem smooth_localDart (s : D.State) (l : Fin k × ZMod 4) :
    D.smooth s (D.localDart d l) = D.localDart d (localSmooth (D.joinFlags d s) l) := by
  have key : ∀ (i m : ZMod 4) (o t : Bool),
      (if (decide (i + m = 1 ∨ i + m = 3) == o) = t then i + m + 1 else i + m - 1) =
        i + (if (decide (m = 0 ∨ m = 2) == decide ((decide (i = 1 ∨ i = 3) == o) = t)) = true
          then m + 1 else m - 1) := by decide
  obtain ⟨i, m⟩ := l
  show D.smooth s ((d i).1, (d i).2 + m) = ((d i).1, (d i).2 +
    (if (decide (m = 0 ∨ m = 2) == decide (D.isOver (d i) = s (d i).1)) = true
      then m + 1 else m - 1))
  generalize d i = x
  obtain ⟨c, j⟩ := x
  show D.smooth s (c, j + m) = (c, j +
    (if (decide (m = 0 ∨ m = 2) == decide (D.isOver (c, j) = s c)) = true then m + 1 else m - 1))
  rw [smooth_apply, isOver_eq]
  exact congrArg (Prod.mk c) (key j m (D.oddOver c) (s c))

/-- Passing straight through the crossings of the local picture, in the local picture. -/
theorem passThrough_localDart {cs : List D.Crossing} (hcs : ∀ i, (d i).1 ∈ cs)
    (t : D.Dart → D.Dart) (l : Fin k × ZMod 4) :
    D.passThrough cs t (D.localDart d l) = D.localDart d (localPass l) := by
  rw [D.passThrough_of_mem t (show (D.localDart d l).1 ∈ cs from hcs l.1)]
  show ((d l.1).1, (d l.1).2 + l.2 + 2) = ((d l.1).1, (d l.1).2 + (l.2 + 2))
  rw [add_assoc]

/-- **Two states that differ in the local picture.**  If the local pairings of two states have
the same normal form after the inner arcs `es` are cut out, the two states have the same number
of closed curves up to the numbers of cuts. -/
theorem numCircles_smooth_add_cutCount (hd : Function.Injective fun i => (d i).1)
    (es : List ((Fin k × ZMod 4) × (Fin k × ZMod 4)))
    (hes : ∀ e ∈ es, D.edge (D.localDart d e.1) = D.localDart d e.2) (s₁ s₂ : D.State)
    (hs : ∀ c, (∀ i, (d i).1 ≠ c) → s₁ c = s₂ c)
    (hcan : cutAll (localSmooth (D.joinFlags d s₁)) es =
      cutAll (localSmooth (D.joinFlags d s₂)) es) :
    StateCircles.numCircles D.edge (D.smooth s₁) + cutCount (localSmooth (D.joinFlags d s₁)) es =
      StateCircles.numCircles D.edge (D.smooth s₂) +
        cutCount (localSmooth (D.joinFlags d s₂)) es := by
  refine numCircles_add_eq_of_cutAll_eq D.edge D.edge_edge D.edge_ne (localDart_injective hd) es
    hes (D.smooth_involutive s₁) (D.smooth_ne s₁) (D.smooth_involutive s₂) (D.smooth_ne s₂)
    (smooth_localDart s₁) (smooth_localDart s₂) (fun h hh => ?_) hcan
  unfold smooth
  rw [hs h.1 fun i => fst_ne_of_notMem_range hh i]

/-- **A state and the smoothing that passes straight through.**  If the local pairing of a state
and the pairing of opposite darts have the same normal form after the inner arcs `es` are cut
out, the smoothing of the state and its modification passing straight through the crossings of
the local picture have the same number of closed curves up to the numbers of cuts. -/
theorem numCircles_smooth_add_cutCount_pass (hd : Function.Injective fun i => (d i).1)
    (es : List ((Fin k × ZMod 4) × (Fin k × ZMod 4)))
    (hes : ∀ e ∈ es, D.edge (D.localDart d e.1) = D.localDart d e.2) {cs : List D.Crossing}
    (hcs : ∀ c, c ∈ cs ↔ ∃ i, (d i).1 = c) (s : D.State)
    (hcan : cutAll (localSmooth (D.joinFlags d s)) es = cutAll localPass es) :
    StateCircles.numCircles D.edge (D.smooth s) + cutCount (localSmooth (D.joinFlags d s)) es =
      StateCircles.numCircles D.edge (D.passThrough cs (D.smooth s)) + cutCount localPass es := by
  have hfix : ∀ x, D.passThrough cs (D.smooth s) x ≠ x := by
    intro x
    by_cases hx : x.1 ∈ cs
    · rw [D.passThrough_of_mem _ hx]
      exact D.opp_ne x
    · rw [D.passThrough_of_notMem _ hx]
      exact D.smooth_ne s x
  refine numCircles_add_eq_of_cutAll_eq D.edge D.edge_edge D.edge_ne (localDart_injective hd) es
    hes (D.smooth_involutive s) (D.smooth_ne s) (D.passThrough_passThrough cs s) hfix
    (smooth_localDart s) (passThrough_localDart (fun i => (hcs _).2 ⟨i, rfl⟩) _)
    (fun h hh => ?_) hcan
  have hh' : h.1 ∉ cs := fun hmem => by
    obtain ⟨i, hi⟩ := (hcs _).1 hmem
    exact fst_ne_of_notMem_range hh i hi
  rw [D.passThrough_of_notMem _ hh']

/-! ### A bigon -/

set_option maxRecDepth 100000 in
/-- The local computation at a bigon.  After the two arcs of the bigon are cut out, the pairing
left is that of the pairing of opposite darts if at neither crossing the smoothing joins the
chosen dart to the next one, and one and the same pairing in the three other cases; each cut
splits off a closed curve, except one of them when both flags are set. -/
theorem bigon_table : ∀ u : Fin 2 → Bool,
    cutAll (localSmooth u) [((0, 1), (1, 0)), ((1, 1), (0, 0))] =
      (if u 0 || u 1 then
        cutAll (localSmooth fun _ => true) [((0, 1), (1, 0)), ((1, 1), (0, 0))]
      else cutAll localPass [((0, 1), (1, 0)), ((1, 1), (0, 0))]) ∧
    cutCount (localSmooth u) [((0, 1), (1, 0)), ((1, 1), (0, 0))] =
      (if u 0 && u 1 then 1 else 2) ∧
    cutCount (localPass (k := 2)) [((0, 1), (1, 0)), ((1, 1), (0, 0))] = 2 := by
  decide

/-- Two darts at different crossings, as a family indexed by `Fin 2`, lie at different
crossings. -/
theorem pair_fst_injective {a b : D.Dart} (hab : a.1 ≠ b.1) :
    Function.Injective fun i : Fin 2 => ((![a, b] : Fin 2 → D.Dart) i).1 := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h hab
  · exact absurd h.symm hab
  · rfl

/-- The crossings of two darts, as a list and as a family indexed by `Fin 2`. -/
theorem mem_pair_iff (a b : D.Dart) (c : D.Crossing) :
    c ∈ [a.1, b.1] ↔ ∃ i : Fin 2, ((![a, b] : Fin 2 → D.Dart) i).1 = c := by
  rw [Fin.exists_fin_two]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

/-- The two arcs of a bigon in the local picture at its two corners. -/
theorem bigon_arcs {a b : D.Dart} (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a) :
    ∀ e ∈ [(((0 : Fin 2), (1 : ZMod 4)), ((1 : Fin 2), (0 : ZMod 4))), ((1, 1), (0, 0))],
      D.edge (D.localDart ![a, b] e.1) = D.localDart ![a, b] e.2 := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · show D.edge (a.1, a.2 + 1) = (b.1, b.2 + 0)
    rw [add_zero, Prod.mk.eta]
    exact h1
  · obtain rfl := List.mem_singleton.1 he
    show D.edge (b.1, b.2 + 1) = (a.1, a.2 + 0)
    rw [add_zero, Prod.mk.eta]
    exact h2

/-- **The smoothing at a bigon that passes between the strands.**  Let two arcs join the dart
after `a` to `b` and the dart after `b` to `a`, at two different crossings.  If the smoothing of
a state joins neither `a` nor `b` to the next dart, it has as many closed curves as its
modification passing straight through the two crossings. -/
theorem numCircles_smooth_of_bigon_pass {a b : D.Dart} (hab : a.1 ≠ b.1)
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a) (s : D.State)
    (ha : D.isOver a ≠ s a.1) (hb : D.isOver b ≠ s b.1) :
    StateCircles.numCircles D.edge (D.smooth s) =
      StateCircles.numCircles D.edge (D.passThrough [a.1, b.1] (D.smooth s)) := by
  have u0 : D.joinFlags ![a, b] s 0 = false := decide_eq_false ha
  have u1 : D.joinFlags ![a, b] s 1 = false := decide_eq_false hb
  obtain ⟨t1, t2, t3⟩ := bigon_table (D.joinFlags ![a, b] s)
  rw [u0, u1] at t1 t2
  have h := numCircles_smooth_add_cutCount_pass (pair_fst_injective hab) _ (bigon_arcs h1 h2)
    (mem_pair_iff a b) s t1
  have t2' : cutCount (localSmooth (D.joinFlags ![a, b] s))
      [((0, 1), (1, 0)), ((1, 1), (0, 0))] = 2 := t2
  omega

/-- **The other smoothings at a bigon.**  Let two arcs join the dart after `a` to `b` and the
dart after `b` to `a`, at two different crossings, and let two states agree at all other
crossings.  If each of the two smoothings joins `a` or `b` to the next dart, they have the same
number of closed curves, except that a smoothing joining both has one closed curve more, the
bigon itself. -/
theorem numCircles_smooth_of_bigon {a b : D.Dart} (hab : a.1 ≠ b.1)
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a) (s₁ s₂ : D.State)
    (hs : ∀ c, c ≠ a.1 → c ≠ b.1 → s₁ c = s₂ c)
    (hs₁ : D.isOver a = s₁ a.1 ∨ D.isOver b = s₁ b.1)
    (hs₂ : D.isOver a = s₂ a.1 ∨ D.isOver b = s₂ b.1) :
    StateCircles.numCircles D.edge (D.smooth s₁) +
        (if D.isOver a = s₁ a.1 ∧ D.isOver b = s₁ b.1 then 0 else 1) =
      StateCircles.numCircles D.edge (D.smooth s₂) +
        (if D.isOver a = s₂ a.1 ∧ D.isOver b = s₂ b.1 then 0 else 1) := by
  have key : ∀ s : D.State, (D.isOver a = s a.1 ∨ D.isOver b = s b.1) →
      cutAll (localSmooth (D.joinFlags ![a, b] s)) [((0, 1), (1, 0)), ((1, 1), (0, 0))] =
        cutAll (localSmooth fun _ => true) [((0, 1), (1, 0)), ((1, 1), (0, 0))] ∧
      cutCount (localSmooth (D.joinFlags ![a, b] s)) [((0, 1), (1, 0)), ((1, 1), (0, 0))] =
        (if D.isOver a = s a.1 ∧ D.isOver b = s b.1 then 0 else 1) + 1 := by
    intro s hs'
    obtain ⟨t1, t2, -⟩ := bigon_table (D.joinFlags ![a, b] s)
    have u0 : D.joinFlags ![a, b] s 0 = decide (D.isOver a = s a.1) := rfl
    have u1 : D.joinFlags ![a, b] s 1 = decide (D.isOver b = s b.1) := rfl
    have hor : (D.joinFlags ![a, b] s 0 || D.joinFlags ![a, b] s 1) = true := by
      rw [u0, u1, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact hs'
    rw [hor, if_pos rfl] at t1
    refine ⟨t1, ?_⟩
    rw [t2, u0, u1]
    by_cases h : D.isOver a = s a.1 ∧ D.isOver b = s b.1
    · rw [if_pos h, decide_eq_true h.1, decide_eq_true h.2]
      rfl
    · rw [if_neg h]
      have h' : (decide (D.isOver a = s a.1) && decide (D.isOver b = s b.1)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        exact not_and_or.1 h
      rw [h']
      rfl
  obtain ⟨k1, c1⟩ := key s₁ hs₁
  obtain ⟨k2, c2⟩ := key s₂ hs₂
  have h := numCircles_smooth_add_cutCount (pair_fst_injective hab) _ (bigon_arcs h1 h2) s₁ s₂
    (fun c hc => hs c (fun h => hc 0 h.symm) (fun h => hc 1 h.symm)) (k1.trans k2.symm)
  omega

/-! ### Two curls -/

set_option maxRecDepth 100000 in
/-- The local computation at two curls: whatever the smoothing, cutting out the arcs of the two
curls leaves the same pairing as for the pairing of opposite darts, and each cut splits off a
closed curve unless the smoothing joins the two ends of that curl. -/
theorem twoCurls_table : ∀ u : Fin 2 → Bool,
    cutAll (localSmooth u) [((0, 0), (0, 1)), ((1, 0), (1, 1))] =
      cutAll localPass [((0, 0), (0, 1)), ((1, 0), (1, 1))] ∧
    cutCount (localSmooth u) [((0, 0), (0, 1)), ((1, 0), (1, 1))] + (if u 0 then 1 else 0) +
      (if u 1 then 1 else 0) =
        cutCount (localPass (k := 2)) [((0, 0), (0, 1)), ((1, 0), (1, 1))] := by
  decide

/-- **Smoothings at two curls.**  Let two arcs join the darts `d₁` and `d₂`, at different
crossings, each to the next dart counterclockwise at its crossing.  The smoothing of a state has
as many closed curves as its modification passing straight through the two crossings, and one
more for each of the two curls whose ends it joins. -/
theorem numCircles_smooth_of_two_curls {d₁ d₂ : D.Dart} (hd : d₁.1 ≠ d₂.1)
    (h1 : D.edge d₁ = D.rot d₁) (h2 : D.edge d₂ = D.rot d₂) (s : D.State) :
    StateCircles.numCircles D.edge (D.smooth s) =
      StateCircles.numCircles D.edge (D.passThrough [d₁.1, d₂.1] (D.smooth s)) +
        (if D.isOver d₁ = s d₁.1 then 1 else 0) + (if D.isOver d₂ = s d₂.1 then 1 else 0) := by
  have hes : ∀ e ∈ [(((0 : Fin 2), (0 : ZMod 4)), ((0 : Fin 2), (1 : ZMod 4))), ((1, 0), (1, 1))],
      D.edge (D.localDart ![d₁, d₂] e.1) = D.localDart ![d₁, d₂] e.2 := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · show D.edge (d₁.1, d₁.2 + 0) = (d₁.1, d₁.2 + 1)
      rw [add_zero, Prod.mk.eta]
      exact h1
    · obtain rfl := List.mem_singleton.1 he
      show D.edge (d₂.1, d₂.2 + 0) = (d₂.1, d₂.2 + 1)
      rw [add_zero, Prod.mk.eta]
      exact h2
  obtain ⟨t1, t2⟩ := twoCurls_table (D.joinFlags ![d₁, d₂] s)
  have h := numCircles_smooth_add_cutCount_pass (pair_fst_injective hd) _ hes
    (mem_pair_iff d₁ d₂) s t1
  have u0 : (if D.joinFlags ![d₁, d₂] s 0 = true then 1 else 0) =
      if D.isOver d₁ = s d₁.1 then 1 else 0 := by
    show (if decide (D.isOver d₁ = s d₁.1) = true then 1 else 0) = _
    simp only [decide_eq_true_eq]
  have u1 : (if D.joinFlags ![d₁, d₂] s 1 = true then 1 else 0) =
      if D.isOver d₂ = s d₂.1 then 1 else 0 := by
    show (if decide (D.isOver d₂ = s d₂.1) = true then 1 else 0) = _
    simp only [decide_eq_true_eq]
  omega

end PD

end Diagram
