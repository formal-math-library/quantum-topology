/-
Values on pairs of vertices that decide when walks are joined by moves.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Pullback
import Canon.Lemmas.LowDimensionalTopology.Tower.MoveClasses

/-!
# Values of walks

For a face relation there are values in a group on the pairs of vertices, multiplicative on the
faces, such that two walks with the same ends move to one another exactly when their products
agree.

## Main definitions

* `LowDimensionalTopology.Tower.IsWalkValue`: such values.

## Main results

* `LowDimensionalTopology.Tower.exists_walkValue`: **they exist.**
-/

noncomputable section

namespace LowDimensionalTopology.Tower

variable {U : Type} {F : U → U → U → Prop}

/-- Values on pairs, multiplicative on faces, whose products tell walks apart up to moves. -/
structure IsWalkValue {G : Type} [Group G] (F : U → U → U → Prop) (σ : U → U → G) : Prop where
  isFaceRel : IsFaceRel F
  self : ∀ x, σ x x = 1
  inv : ∀ x y, σ y x = (σ x y)⁻¹
  face : ∀ x y z, F x y z → σ x y * σ y z = σ x z
  /-- Walks with the same ends and product are joined by moves. -/
  moves : ∀ {w w' : List U} {a b : U}, F a a a → w.head? = some a → w'.head? = some a →
    w.getLast? = some b → w'.getLast? = some b → w.IsChain (fun x y => F x x y) →
    w'.IsChain (fun x y => F x x y) → walkProd σ w = walkProd σ w' →
    ∃ n, MovesWithin F n w w'

/-- A walk continued by a walk from its end. -/
theorem isChain_join {U : Type*} {r : U → U → Prop} {u v : List U} {a : U}
    (hu : u.IsChain r) (hu₁ : u.getLast? = some a) (hv : v.IsChain r) (hv₀ : v.head? = some a) :
    (u ++ v.tail).IsChain r := by
  obtain ⟨v, rfl⟩ := exists_eq_cons hv₀
  refine hu.append (List.isChain_cons.1 hv).2 fun x hx y hy => ?_
  rw [hu₁, Option.mem_def, Option.some.injEq] at hx
  exact hx ▸ (List.isChain_cons.1 hv).1 y hy

/-- The end of a walk continued by a walk. -/
theorem getLast?_join {U : Type*} {u v : List U} {a b : U} (hu : u.getLast? = some a)
    (hv₀ : v.head? = some a) (hv : v.getLast? = some b) :
    (u ++ v.tail).getLast? = some b := by
  obtain ⟨v, rfl⟩ := exists_eq_cons hv₀
  rw [List.getLast?_append]
  cases v with
  | nil => simpa [hu] using hv
  | cons c v =>
    rw [List.getLast?_cons_cons] at hv
    simp [hv]

/-- The product of a walk continued by a walk. -/
theorem walkProd_join_tail {U G : Type*} [Group G] (σ : U → U → G) {u v : List U} {a : U}
    (hu : u.getLast? = some a) (hv₀ : v.head? = some a) :
    walkProd σ (u ++ v.tail) = walkProd σ u * walkProd σ v := by
  obtain ⟨v, rfl⟩ := exists_eq_cons hv₀
  exact walkProd_join σ v hu

/-- The product over two walks in a row, the second from the end of the first. -/
theorem IsWalkValue.walkProd_append {G : Type} [Group G] {σ : U → U → G} (hσ : IsWalkValue F σ)
    {u v : List U} {a : U} (hu : u.getLast? = some a) (hv : v.head? = some a) :
    walkProd σ (u ++ v) = walkProd σ u * walkProd σ v := by
  obtain ⟨v', rfl⟩ := exists_eq_cons hv
  rw [walkProd_join σ _ hu, walkProd_cons_cons, hσ.self, one_mul]

/-- The vertices of a walk from a vertex are vertices. -/
theorem IsFaceRel.self_of_mem (hF : IsFaceRel F) : ∀ {w : List U} {a : U}, w.head? = some a →
    F a a a → w.IsChain (fun x y => F x x y) → ∀ x ∈ w, F x x x
  | [], _, h, _, _ => by simp at h
  | z :: w, a, h, ha, hc => by
    obtain rfl : z = a := by simpa using h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    cases w with
    | nil => simp at hx
    | cons y w =>
      obtain ⟨hzy, hc'⟩ := List.isChain_cons_cons.1 hc
      exact hF.self_of_mem rfl (hF.dup (hF.dup (hF.swap (hF.rot hzy)))) hc' x hx

namespace IsWalkValue

variable {G : Type} [Group G] {σ : U → U → G} (h : IsWalkValue F σ)
include h

/-- Moves keep the product, on any lists. -/
theorem eq_of_moves {n : ℕ} {w w' : List U} (hm : MovesWithin F n w w') :
    walkProd σ w = walkProd σ w' := by
  have key : ∀ {p r : List U}, PathMove F p r → walkProd σ p = walkProd σ r := by
    rintro p r (⟨u, v, a, b, c, hF⟩ | ⟨u, v, a⟩)
    · have hsplit : ∀ t : List U, walkProd σ (u ++ a :: t) =
          walkProd σ (u ++ [a]) * walkProd σ (a :: t) := fun t => by
        rw [List.append_cons, walkProd_join σ (x := a) t (by simp)]
      rw [hsplit, hsplit (c :: v)]
      simp only [walkProd_cons_cons, ← mul_assoc]
      rw [mul_assoc _ (σ a b), h.face a b c hF]
    · have hsplit : ∀ t : List U, walkProd σ (u ++ a :: t) =
          walkProd σ (u ++ [a]) * walkProd σ (a :: t) := fun t => by
        rw [List.append_cons, walkProd_join σ (x := a) t (by simp)]
      rw [hsplit, hsplit v, walkProd_cons_cons, h.self, one_mul]
  induction hm with
  | refl => rfl
  | head hs _ ih =>
    rcases hs with hs | hs
    exacts [(key hs).trans ih, (key hs).symm.trans ih]

/-- A walk in a filled set has the value of its two ends. -/
theorem eq_filled {S : Set U} (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F a b c) {l : List U} {u v : U}
    (hl : ∀ x ∈ l, x ∈ S) (hu : l.head? = some u) (hv : l.getLast? = some v) :
    walkProd σ l = σ u v := by
  rw [h.eq_of_moves (MovesWithin.of_filled hS hl hu hv), walkProd_cons_cons, walkProd_singleton,
    mul_one]

end IsWalkValue

/-- **The values exist.** -/
theorem exists_walkValue (hF : IsFaceRel F) :
    ∃ (G : Type) (_ : Group G) (σ : U → U → G), IsWalkValue F σ := by
  classical
  have h := fun a => exists_faceValues hF a
  choose G inst σ hface hself hnull using h
  have hsymm : ∀ {x y}, F x x y → F y y x := fun h => hF.dup (hF.swap (hF.rot h))
  have hdiag : ∀ {x y}, F x x y → F x x x := fun h => hF.dup (hF.dup (hF.rot h))
  set τ : U → U → ∀ a, G a := fun x y a => if F x x y then σ a x y else 1 with hτ
  have hone : ∀ x, τ x x = 1 := fun x => funext fun a => by
    simp only [τ]
    split_ifs with h
    exacts [hself a x h, rfl]
  have hinv : ∀ x y, τ y x = (τ x y)⁻¹ := fun x y => funext fun a => by
    simp only [τ, Pi.inv_apply]
    by_cases h : F x x y
    · rw [if_pos h, if_pos (hsymm h)]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [hface a y x y (hF.rot (hsymm h)), hself a y (hdiag (hsymm h))]
    · rw [if_neg h, if_neg fun h' => h (hsymm h'), inv_one]
  have hprod : ∀ (a : U) (w : List U), w.IsChain (fun x y => F x x y) →
      walkProd τ w a = walkProd (σ a) w := by
    intro a w
    induction w with
    | nil => intro _; rfl
    | cons x w ih =>
      cases w with
      | nil => intro _; simp [walkProd_singleton]
      | cons y w =>
        intro hc
        obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.1 hc
        rw [walkProd_cons_cons, walkProd_cons_cons, Pi.mul_apply, ih hc']
        simp [τ, hxy]
  refine ⟨∀ a, G a, inferInstance, τ, hF, hone, hinv, fun x y z h => funext fun a => ?_, ?_⟩
  · simp only [τ, Pi.mul_apply, if_pos (hF.dup h), if_pos (hF.dup (hF.rot (hF.swap h))),
      if_pos (hF.dup (hF.rot h))]
    exact hface a x y z h
  intro w w' a b ha hw₀ hw₀' hw₁ hw₁' hc hc' he
  have hstep : ∀ {v : List U}, v.IsChain (fun x y => F x x y) →
      v.IsChain (fun x y => F x y x ∧ F y x y) := fun hv =>
    hv.imp fun x y h => IsWalkMap.track_step hF h
  have hrev : w'.reverse.IsChain (fun x y => F x x y) :=
    List.isChain_reverse.2 (hc'.imp fun _ _ h => hsymm h)
  have hb := hF.self_of_mem hw₀ ha hc b (List.mem_of_mem_getLast? hw₁)
  have hloop : (w ++ w'.reverse).IsChain fun x y => F x x y := hc.append hrev fun x hx y hy => by
    rw [hw₁, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_reverse, hw₁', Option.mem_def, Option.some.injEq] at hy
    exact hx ▸ hy ▸ hb
  obtain ⟨n, hn⟩ := hnull a (w ++ w'.reverse)
    (by rw [List.head?_append, hw₀]; rfl)
    (by rw [List.getLast?_append, List.getLast?_reverse, hw₀']; rfl) hloop (by
      obtain ⟨t, ht⟩ := exists_eq_cons (w := w'.reverse) (a := b)
        (by rw [List.head?_reverse, hw₁'])
      rw [← hprod a _ hloop, walkProd_join τ w'.reverse hw₁, ht, walkProd_cons_cons, hone, one_mul,
        ← ht, walkProd_reverse τ hinv, he, mul_inv_cancel, Pi.one_apply])
  have htrack : IsTrack F w'.length w' a b := ⟨hw₀', hw₁', hstep hc', le_rfl⟩
  have h₁ := (htrack.moves_reverse_append.append_left w).symm
  have h₂ := hn.append_right w'
  have h₃ : MovesWithin F 1 ([a] ++ w') w' := by
    obtain ⟨v, rfl⟩ := exists_eq_cons hw₀'
    exact .of_move (PathMove.repeated [] v a)
  have h₄ : MovesWithin F (n + 1) (w ++ (w'.reverse ++ w')) w' := by
    simpa [List.append_assoc] using h₂.trans h₃
  exact ⟨_, ((MovesWithin.repeat_last hw₁).trans h₁).trans h₄⟩

end LowDimensionalTopology.Tower
