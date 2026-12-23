import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.FixedPoints

/-!
# Based maps between finite-dimensional spaces as stable maps

A based map `A ∪ ∞ → B ∪ ∞` acts on the first coordinates, if `A` and `B` are split off from the
space of all coordinates. Every stable map arises in this way from a based map of finite-dimensional
spaces, and continuous families correspond to continuous families.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

namespace BasedMap

variable {A B C E : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace E]

/-- The map `k ∧ 1` on `E ∪ ∞`, where `E` is identified with `A × E` on the source and with `B × E`
on the target. -/
def act (c : A × E ≃ₜ E) (c' : B × E ≃ₜ E) (k : BasedMap A B) : BasedMap E E :=
  (ofFun c').comp ((k.smash 1).comp (ofFun c.symm))

variable {c : A × E ≃ₜ E} {c' : B × E ≃ₜ E} {c'' : C × E ≃ₜ E} {k : BasedMap A B} {a : A} {b : B}

lemma act_apply (p : A × E) : act c c' k (c p) = (ofFun c').extend (k.smash 1 p) := by
  simp [act, comp_apply]

lemma act_coe (h : k a = b) (e : E) : act c c' k (c (a, e)) = c' (b, e) := by
  rw [act_apply, smash_apply_coe h rfl]; rfl

lemma act_infty (h : k a = ∞) (e : E) : act c c' k (c (a, e)) = ∞ := by
  rw [act_apply, smash_apply_left _ _ h]; rfl

lemma act_mul_act (k' : BasedMap B C) (k : BasedMap A B) :
    act c' c'' k' * act c c' k = act c c'' (k'.comp k) := by
  refine ext_along c fun a e => ?_
  obtain h | ⟨b, h⟩ := k.eq_infty_or a
  · rw [mul_apply, act_infty h, act_infty (by rw [comp_apply, h]; rfl)]; rfl
  rw [mul_apply, act_coe h, extend_coe]
  obtain h' | ⟨b', h'⟩ := k'.eq_infty_or b
  · rw [act_infty h', act_infty (by rw [comp_apply, h, extend_coe, h'])]
  · rw [act_coe h', act_coe (by rw [comp_apply, h, extend_coe, h'])]

lemma act_mul_shift (k : BasedMap A B) (G : BasedMap E E) :
    act c c' k * shift c G = shift c' G * act c c' k := by
  refine ext_along c fun a e => ?_
  rw [mul_apply, mul_apply]
  obtain h | ⟨b, h⟩ := k.eq_infty_or a
  · rw [act_infty h]
    obtain h' | ⟨e', h'⟩ := G.eq_infty_or e
    · rw [shift_infty h']; rfl
    · rw [shift_coe h', extend_coe, act_infty h]; rfl
  · rw [act_coe h, extend_coe]
    obtain h' | ⟨e', h'⟩ := G.eq_infty_or e
    · rw [shift_infty h', shift_infty h']; rfl
    · rw [shift_coe h', extend_coe, act_coe h, shift_coe h']

lemma IsFamily.act {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T] [T2Space A]
    [T2Space B] [T2Space E] (c : A × E ≃ₜ E) (c' : B × E ≃ₜ E) {k : T → BasedMap A B}
    (hk : IsFamily k) : IsFamily fun t => act c c' (k t) :=
  (isFamily_const (continuous_extend_homeomorph c')).comp
    ((hk.smash isFamily_one).comp (isFamily_const (continuous_extend_homeomorph c.symm)))

end BasedMap

open BasedMap

/-- A sequence is the vector of its first `p` entries together with the sequence of the others. -/
def prepend (p : ℕ) : (Fin p → ℝ) × (ℕ → ℝ) ≃ₜ (ℕ → ℝ) where
  toFun v i := if h : i < p then v.1 ⟨i, h⟩ else v.2 (i - p)
  invFun x := (x ∘ Fin.val, fun i => x (i + p))
  left_inv v := by
    refine Prod.ext (funext fun i => dif_pos i.2) (funext fun i => ?_)
    simp
  right_inv x := by
    funext i
    by_cases h : i < p
    · simp [h]
    · simp [h, Nat.sub_add_cancel (not_lt.1 h)]
  continuous_toFun := continuous_pi fun i => by
    by_cases h : i < p
    · simp only [h, dif_pos]; fun_prop
    · simp only [h, dif_neg, not_false_eq_true]; fun_prop
  continuous_invFun := by fun_prop

lemma append_ofFn {p : ℕ} (a : Fin p → ℝ) (x : ℕ → ℝ) :
    append (List.ofFn a) x = prepend p (a, x) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.ofFn_succ]
    change cons (a 0, append (List.ofFn fun i => a i.succ) x) = _
    rw [ih]
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change (if h : n < p then a ⟨n + 1, _⟩ else x (n - p)) =
        if h : n + 1 < p + 1 then a ⟨n + 1, h⟩ else x (n + 1 - (p + 1))
      simp only [Nat.add_lt_add_iff_right, Nat.add_sub_add_right]

/-- Splitting off the first `p` coordinates with trivial action and the first `q` coordinates with
sign. -/
def front (p q : ℕ) : ((Fin p → ℝ) × (Fin q → ℝ)) × Coordinates ≃ₜ Coordinates :=
  (Homeomorph.prodProdProdComm _ _ _ _).trans ((prepend p).prodCongr (prepend q))

lemma coe_front {p q : ℕ} (v : (Fin p → ℝ) × (Fin q → ℝ)) (e : Coordinates) :
    ((front p q (v, e) : Coordinates) : OnePoint Coordinates) =
      places (List.ofFn v.1) (List.ofFn v.2) e := by
  obtain ⟨x, y⟩ := e
  rw [places_apply, append_ofFn, append_ofFn]
  rfl

lemma shift_front (p q : ℕ) (K : BasedMap Coordinates Coordinates) :
    shift (front p q) K = tail (p, q) K := by
  refine ext_along (front p q) fun v e => ?_
  have h := congrArg (fun G : BasedMap Coordinates Coordinates => G e)
    (tail_mul_places K (List.ofFn v.1) (List.ofFn v.2))
  simp only [List.length_ofFn, mul_apply, ← coe_front, extend_coe] at h
  rw [h]
  obtain h' | ⟨e', h'⟩ := K.eq_infty_or e
  · rw [shift_infty h', h']; rfl
  · rw [shift_coe h', h', coe_front]; rfl

section Lower

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  (c : A × Coordinates ≃ₜ Coordinates) (c' : B × Coordinates ≃ₜ Coordinates)

/-- The based map of the first coordinates that a map of a finite level defines. -/
def lower (F : BasedMap Coordinates Coordinates) : BasedMap A B :=
  ⟨fun a => (F (c (a, 0))).elim ∞ fun e => (c'.symm e).1⟩

variable {c c'}

lemma lower_act (k : BasedMap A B) : lower c c' (act c c' k) = k := BasedMap.ext fun a => by
  change (act c c' k (c (a, 0))).elim ∞ (fun e => ((c'.symm e).1 : OnePoint B)) = k a
  obtain h | ⟨b, h⟩ := k.eq_infty_or a
  · rw [act_infty h, h]; rfl
  · rw [act_coe h, h, OnePoint.elim_some, c'.symm_apply_apply]

/-- A map of a finite level acts on the first coordinates only. -/
lemma act_lower {F : BasedMap Coordinates Coordinates}
    (h : ∀ K, F * shift c K = shift c' K * F) : act c c' (lower c c' F) = F := by
  refine ext_along c fun a e => ?_
  have h1 := congrArg (fun G : BasedMap Coordinates Coordinates => G (c (a, 0)))
    (h (ofFun fun _ => e))
  simp only [mul_apply] at h1
  rw [shift_coe (G := ofFun fun _ => e) rfl, extend_coe] at h1
  rw [h1]
  obtain h2 | ⟨e', h2⟩ := F.eq_infty_or (c (a, 0))
  · rw [h2, act_infty (by change (F (c (a, 0))).elim _ _ = _; rw [h2]; rfl)]; rfl
  · obtain ⟨⟨b, e'⟩, rfl⟩ := c'.surjective e'
    have h3 : lower c c' F a = b := by
      change (F (c (a, 0))).elim _ _ = _
      rw [h2, OnePoint.elim_some, c'.symm_apply_apply]
    rw [h2, act_coe h3, extend_coe, shift_coe (G := ofFun fun _ => e) rfl]

lemma isFamily_lower {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T] [T2Space A]
    [T2Space B] {F : T → BasedMap Coordinates Coordinates} (hF : IsFamily F)
    (h : ∀ t K, F t * shift c K = shift c' K * F t) : IsFamily fun t => lower c c' (F t) := by
  have key (t : T) (a : A) : (lower c c' (F t) a = ∞ ∧ F t (c (a, 0)) = ∞) ∨
      ∃ b : B, lower c c' (F t) a = b ∧ F t (c (a, 0)) = c' (b, 0) := by
    have e := congrArg (fun G : BasedMap Coordinates Coordinates => G (c (a, 0))) (act_lower (h t))
    obtain h1 | ⟨b, h1⟩ := (lower c c' (F t)).eq_infty_or a
    · exact Or.inl ⟨h1, e.symm.trans (act_infty h1 0)⟩
    · exact Or.inr ⟨b, h1, e.symm.trans (act_coe h1 0)⟩
  have e (S : Set B) (Z : Set Coordinates) (hZ : 0 ∈ Z) :
      {p : T × A | lower c c' (F p.1) p.2 ∈ ((↑) '' S : Set (OnePoint B))} =
        (fun p : T × A => (p.1, c (p.2, 0))) ⁻¹' {p : T × Coordinates |
          F p.1 p.2 ∈ ((↑) '' (c' '' (S ×ˢ Z)) : Set (OnePoint Coordinates))} := by
    ext ⟨t, a⟩
    simp only [mem_ofPred_eq, mem_preimage]
    obtain ⟨h1, h2⟩ | ⟨b, h1, h2⟩ := key t a
    · rw [h1, h2]; simp
    · rw [h1, h2, coe_injective.mem_set_image, coe_injective.mem_set_image,
        c'.injective.mem_set_image]
      exact ⟨fun h => ⟨h, hZ⟩, fun h => h.1⟩
  rw [isFamily_iff] at hF ⊢
  refine ⟨fun U hU => ?_, fun K hK => ?_⟩
  · rw [e U univ trivial]
    exact (hF.1 _ (c'.isOpenMap _ (hU.prod isOpen_univ))).preimage (by fun_prop)
  · rw [e K {0} rfl]
    have hi : IsClosedEmbedding fun p : T × A => (p.1, c (p.2, 0)) :=
      Function.LeftInverse.isClosedEmbedding (f := fun p : T × Coordinates => (p.1, (c.symm p.2).1))
        (fun _ => by simp) (by fun_prop) (by fun_prop)
    exact hi.isCompact_preimage (hF.2 _ ((hK.prod isCompact_singleton).image c'.continuous))

end Lower

end ComplementaryLemmas.EquivariantStems
