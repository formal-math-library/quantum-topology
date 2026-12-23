import Canon.Lemmas.Coxeter.ArtinKPiOne.Dihedral

/-!
# Standard parabolic subgroups of Artin groups

For a set `T` of indices the Artin group of `M.restrict T` maps injectively to the one of `M`
(van der Lek).  The proof is an action of the Artin group on the product of the shortest
representatives `d` of the cosets `w W_T` with the Artin group of `T`: the generator `s` sends
`(d, g)` to `(s d, g)` when `s d` is again a shortest representative and to `(d, σ_a g)` when
`s d = d a`.  The braid relations hold since on a dihedral coset all the generators of `T` that
appear are one and the same, or the coset is a single representative.

* `CoxeterMatrix.cosetPerm`: the action of a generator.
* `CoxeterMatrix.cosetPerm_braidRelationsHold`: the braid relations.
* `CoxeterMatrix.restrictBraidHom_injective`: the map of Artin groups is injective.
-/

namespace CoxeterMatrix

open CoxeterSystem (alternatingWord)

variable {B : Type*} (M : CoxeterMatrix B) (T : Set B)

open Classical in
/-- One step on the pairs of a shortest representative and a group element: `s` moves the
representative, or multiplies the element by the value of `c` at the generator of `T`. -/
noncomputable def cosetStep (c : T → (M.restrict T).BraidGroup) (s : B)
    (z : M.minimalReps T × (M.restrict T).BraidGroup) :
    M.minimalReps T × (M.restrict T).BraidGroup :=
  if h : M.toCoxeterSystem.simple s * z.1 ∈ M.minimalReps T then (⟨_, h⟩, z.2)
  else (z.1, c ⟨(M.exists_eq_mul_simple z.1.2 h).choose,
    (M.exists_eq_mul_simple z.1.2 h).choose_spec.1⟩ * z.2)

/-- A step inside the shortest representatives. -/
theorem cosetStep_of_mem (c : T → (M.restrict T).BraidGroup) {s : B}
    {z : M.minimalReps T × (M.restrict T).BraidGroup}
    (h : M.toCoxeterSystem.simple s * z.1 ∈ M.minimalReps T) :
    M.cosetStep T c s z = (⟨_, h⟩, z.2) := dif_pos h

variable [Fintype B] [DecidableEq B]

/-- A step out of the shortest representatives. -/
theorem cosetStep_of_eq (c : T → (M.restrict T).BraidGroup) {s : B} {a : T}
    {z : M.minimalReps T × (M.restrict T).BraidGroup}
    (h : M.toCoxeterSystem.simple s * z.1 = z.1 * M.toCoxeterSystem.simple a) :
    M.cosetStep T c s z = (z.1, c a * z.2) := by
  have hn : M.toCoxeterSystem.simple s * z.1 ∉ M.minimalReps T :=
    h ▸ M.mul_simple_not_mem z.1.2 a.2
  rw [cosetStep, dif_neg hn]
  congr 3
  refine Subtype.ext (by_contra fun hne => M.simple_ne_of_ne hne ?_)
  exact mul_left_cancel ((M.exists_eq_mul_simple z.1.2 hn).choose_spec.2.symm.trans h)

/-- Steps with inverse values undo each other. -/
theorem cosetStep_cosetStep {c c' : T → (M.restrict T).BraidGroup} (hc : ∀ a, c' a * c a = 1)
    (s : B) (z : M.minimalReps T × (M.restrict T).BraidGroup) :
    M.cosetStep T c' s (M.cosetStep T c s z) = z := by
  by_cases h : M.toCoxeterSystem.simple s * z.1 ∈ M.minimalReps T
  · have h' : M.toCoxeterSystem.simple s * (M.toCoxeterSystem.simple s * z.1) = (z.1 : M.Group) :=
      M.toCoxeterSystem.simple_mul_simple_cancel_left s
    rw [M.cosetStep_of_mem T c h, M.cosetStep_of_mem T c' (by rw [h']; exact z.1.2)]
    exact Prod.ext (Subtype.ext h') rfl
  · obtain ⟨a, ha, he⟩ := M.exists_eq_mul_simple z.1.2 h
    rw [M.cosetStep_of_eq T c (a := ⟨a, ha⟩) he,
      M.cosetStep_of_eq T c' (a := ⟨a, ha⟩) (z := (z.1, c ⟨a, ha⟩ * z.2)) he,
      ← mul_assoc, hc, one_mul]

/-- The action of a generator of the Artin group. -/
noncomputable def cosetPerm (s : B) :
    Equiv.Perm (M.minimalReps T × (M.restrict T).BraidGroup) where
  toFun := M.cosetStep T (M.restrict T).braidGenerator s
  invFun := M.cosetStep T (fun a => ((M.restrict T).braidGenerator a)⁻¹) s
  left_inv := M.cosetStep_cosetStep T (fun _ => inv_mul_cancel _) s
  right_inv := M.cosetStep_cosetStep T (fun _ => mul_inv_cancel _) s

/-- The action of a generator inside the shortest representatives. -/
theorem cosetPerm_of_mem {s : B} {z : M.minimalReps T × (M.restrict T).BraidGroup} {e : M.Group}
    (he : M.toCoxeterSystem.simple s * z.1 = e) (h : e ∈ M.minimalReps T) :
    M.cosetPerm T s z = (⟨e, h⟩, z.2) := by
  subst he
  exact M.cosetStep_of_mem T _ h

/-- The action of a generator out of the shortest representatives. -/
theorem cosetPerm_of_eq {s : B} {a : T} {z : M.minimalReps T × (M.restrict T).BraidGroup}
    (h : M.toCoxeterSystem.simple s * z.1 = z.1 * M.toCoxeterSystem.simple a) :
    M.cosetPerm T s z = (z.1, (M.restrict T).braidGenerator a * z.2) :=
  M.cosetStep_of_eq T _ h

/-- The action of the alternating word of length `n` that ends with `y`. -/
noncomputable def cosetWalk (x y : B) (n : ℕ) :
    Equiv.Perm (M.minimalReps T × (M.restrict T).BraidGroup) :=
  ((alternatingWord x y n).map (M.cosetPerm T)).prod

/-- The empty word acts trivially. -/
theorem cosetWalk_zero (x y : B) : M.cosetWalk T x y 0 = 1 := rfl

/-- The last letter of a word acts first. -/
theorem cosetWalk_succ (x y : B) (n : ℕ) (z : M.minimalReps T × (M.restrict T).BraidGroup) :
    M.cosetWalk T x y (n + 1) z = M.cosetWalk T y x n (M.cosetPerm T y z) := by
  simp [cosetWalk, CoxeterSystem.alternatingWord_succ, List.prod_append]

/-- When the coset stays among the shortest representatives the words only move the
representative. -/
theorem prod_cosetPerm_apply {J : Set B} {d₀ : M.Group}
    (hJ : ∀ s ∈ J, ¬M.toCoxeterSystem.IsLeftDescent d₀ s) (hd₀ : d₀ ∈ M.minimalReps T)
    (hall : ∀ u ∈ J, M.toCoxeterSystem.simple u * d₀ ∈ M.minimalReps T) {v : List B}
    (hv : ∀ a ∈ v, a ∈ J) (g : (M.restrict T).BraidGroup) {ω : List B} (hω : ∀ a ∈ ω, a ∈ J) :
    (ω.map (M.cosetPerm T)).prod
        (⟨_, M.wordProd_mul_mem_minimalReps hJ hd₀ hall hv⟩, g) =
      (⟨_, M.wordProd_mul_mem_minimalReps (ω := ω ++ v) hJ hd₀ hall
        fun a ha => (List.mem_append.1 ha).elim (hω a) (hv a)⟩, g) := by
  induction ω with
  | nil => rfl
  | cons x ω ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      ih fun a ha => hω a (List.mem_cons_of_mem _ ha)]
    exact M.cosetPerm_of_mem T (by simp [CoxeterSystem.wordProd_cons, mul_assoc]) _

/-- When two generators fix the representative the words multiply by the alternating product. -/
theorem cosetWalk_apply_of_fixed {d : M.minimalReps T} {x y : B} {ax ay : T}
    (hx : M.toCoxeterSystem.simple x * d = d * M.toCoxeterSystem.simple ax)
    (hy : M.toCoxeterSystem.simple y * d = d * M.toCoxeterSystem.simple ay) (n : ℕ)
    (g : (M.restrict T).BraidGroup) :
    M.cosetWalk T x y n (d, g) =
        (d, ((alternatingWord ax ay n).map (M.restrict T).braidGenerator).prod * g) ∧
      M.toCoxeterSystem.wordProd (alternatingWord x y n) * d = d *
        M.toCoxeterSystem.restrictHom T
          ((M.restrict T).toCoxeterSystem.wordProd (alternatingWord ax ay n)) := by
  induction n generalizing x y ax ay g with
  | zero => simp [cosetWalk_zero, alternatingWord]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [cosetWalk_succ, M.cosetPerm_of_eq T hy, (ih hy hx _).1,
        CoxeterSystem.alternatingWord_succ ax]
      simp [mul_assoc]
    · rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ,
        List.concat_eq_append, List.concat_eq_append, CoxeterSystem.wordProd_append,
        CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton,
        CoxeterSystem.wordProd_singleton, mul_assoc, hy, ← mul_assoc, (ih hy hx g).2, map_mul,
        mul_assoc]
      congr 2

/-- The braid relation on a coset that is a single shortest representative. -/
theorem cosetWalk_eq_of_fixed {x y : B} (hxy : x ≠ y) (h0 : M x y ≠ 0) {d : M.minimalReps T}
    (hJ : ∀ u ∈ ({x, y} : Set B), ¬M.toCoxeterSystem.IsLeftDescent (d : M.Group) u) {ax ay : T}
    (hx : M.toCoxeterSystem.simple x * d = d * M.toCoxeterSystem.simple ax)
    (hy : M.toCoxeterSystem.simple y * d = d * M.toCoxeterSystem.simple ay)
    (g : (M.restrict T).BraidGroup) :
    M.cosetWalk T x y (M x y) (d, g) = M.cosetWalk T y x (M x y) (d, g) := by
  classical
  let := Fintype.ofFinite T
  have ha : ax ≠ ay := fun h => M.simple_ne_of_ne hxy <| by
    refine mul_right_cancel (b := (d : M.Group)) ?_
    rw [hx, hy, h]
  have hlen : ∀ n, M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd (alternatingWord x y n)) =
      (M.restrict T).toCoxeterSystem.length
        ((M.restrict T).toCoxeterSystem.wordProd (alternatingWord ax ay n)) := by
    intro n
    have h1 := M.length_mul_of_mem_parabolicSubgroup hJ (M.wordProd_mem_parabolicSubgroup
      fun a (ha : a ∈ alternatingWord x y n) => mem_pair_of_mem_alternatingWord ha)
    rw [(M.cosetWalk_apply_of_fixed T hx hy n g).2, M.length_mul_restrictHom d.2] at h1
    omega
  have hm : (M.restrict T) ax ay = M x y := by
    rcases lt_trichotomy ((M.restrict T) ax ay) (M x y) with hlt | he | hgt
    rotate_left
    · exact he
    · have h1 := (M.restrict T).length_alternatingWord_eq ha (n := M x y + 1) (Or.inr hgt)
      have h2 := M.toCoxeterSystem.not_isReduced_alternatingWord x y h0 (Nat.lt_succ_self _)
      rw [CoxeterSystem.IsReduced, hlen, CoxeterSystem.length_alternatingWord] at h2
      exact absurd h1 h2
    rcases Nat.eq_zero_or_pos ((M.restrict T) ax ay) with hz | hpos
    · have h1 := (M.restrict T).length_alternatingWord_eq ha (n := M x y + 1) (Or.inl hz)
      have h2 := M.toCoxeterSystem.not_isReduced_alternatingWord x y h0 (Nat.lt_succ_self _)
      rw [CoxeterSystem.IsReduced, hlen, CoxeterSystem.length_alternatingWord] at h2
      exact absurd h1 h2
    · have h1 := M.length_alternatingWord_eq hxy (n := (M.restrict T) ax ay + 1) (Or.inr hlt)
      have h2 := (M.restrict T).toCoxeterSystem.not_isReduced_alternatingWord ax ay hpos.ne'
        (Nat.lt_succ_self _)
      rw [CoxeterSystem.IsReduced, ← hlen, CoxeterSystem.length_alternatingWord] at h2
      exact absurd h1 h2
  rw [(M.cosetWalk_apply_of_fixed T hx hy _ g).1, (M.cosetWalk_apply_of_fixed T hy hx _ g).1]
  have hb := (M.restrict T).braidGenerator_braidWord ax ay
  simp only [CoxeterSystem.braidWord, (M.restrict T).symmetric ay ax, hm] at hb
  rw [hb]

/-- The braid relation on a coset of which one end leaves the shortest representatives. -/
theorem cosetWalk_eq_of_chain {q r : B} (hqr : q ≠ r) {d₀ : M.Group}
    (hJ : ∀ u ∈ ({q, r} : Set B), ¬M.toCoxeterSystem.IsLeftDescent d₀ u)
    (hd₀ : d₀ ∈ M.minimalReps T) (hr : M.toCoxeterSystem.simple r * d₀ ∈ M.minimalReps T)
    {a : T} (hq : M.toCoxeterSystem.simple q * d₀ = d₀ * M.toCoxeterSystem.simple a)
    {k : ℕ} (hk : k < M q r) (g : (M.restrict T).BraidGroup) :
    M.cosetWalk T q r (M q r)
        (⟨_, M.alternatingWord_mul_mem_minimalReps hqr hJ hd₀ hr hk⟩, g) =
      M.cosetWalk T r q (M q r)
        (⟨_, M.alternatingWord_mul_mem_minimalReps hqr hJ hd₀ hr hk⟩, g) := by
  let X : ℕ → B := fun j => if Even j then r else q
  have hX : ∀ j, X (j + 2) = X j := fun j => by simp [X, Nat.even_add_one]
  let pos : ∀ j, j < M q r → M.minimalReps T := fun j hj =>
    ⟨_, M.alternatingWord_mul_mem_minimalReps hqr hJ hd₀ hr hj⟩
  set σ := (M.restrict T).braidGenerator a
  have hstep : ∀ j, M.toCoxeterSystem.simple (X j) *
      (M.toCoxeterSystem.wordProd (alternatingWord q r j) * d₀) =
      M.toCoxeterSystem.wordProd (alternatingWord q r (j + 1)) * d₀ := fun j => by
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, mul_assoc]
  have up : ∀ j h₁ h₂ g, M.cosetPerm T (X j) (pos j h₁, g) = (pos (j + 1) h₂, g) :=
    fun j _ _ _ => M.cosetPerm_of_mem T (hstep j) _
  have down : ∀ j h₁ h₂ g, M.cosetPerm T (X j) (pos (j + 1) h₂, g) = (pos j h₁, g) :=
    fun j _ _ _ => M.cosetPerm_of_mem T
      (show M.toCoxeterSystem.simple (X j) *
          (M.toCoxeterSystem.wordProd (alternatingWord q r (j + 1)) * d₀) = _ by
        rw [← hstep j, M.toCoxeterSystem.simple_mul_simple_cancel_left]) _
  have top : ∀ j (h₁ : j < M q r), j + 1 = M q r → ∀ g,
      M.cosetPerm T (X j) (pos j h₁, g) = (pos j h₁, σ * g) := by
    intro j h₁ hj g
    refine M.cosetPerm_of_eq T ((hstep j).trans ?_)
    have hb := M.toCoxeterSystem.wordProd_braidWord_eq q r
    simp only [CoxeterSystem.braidWord, M.symmetric r q, ← hj] at hb
    rw [hb, CoxeterSystem.alternatingWord_succ, List.concat_eq_append,
      CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, mul_assoc, hq, ← mul_assoc]
  have bottom : ∀ h₁ g, M.cosetPerm T (X 1) (pos 0 h₁, g) = (pos 0 h₁, σ * g) := by
    intro h₁ g
    have hX1 : X 1 = q := by simp [X]
    refine M.cosetPerm_of_eq T ?_
    rw [hX1]
    simpa [pos, alternatingWord] using hq
  have rise : ∀ n j, ∀ h₁ : j < M q r, ∀ h₂ : j + n < M q r, ∀ g,
      M.cosetWalk T (X (j + 1)) (X j) n (pos j h₁, g) = (pos (j + n) h₂, g) := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro j h₁ h₂ g
      rw [cosetWalk_succ, up j h₁ (by omega), ← hX j, ih (j + 1) (by omega) (by omega)]
      simp only [Nat.add_assoc, Nat.add_comm 1 n]
  have fall : ∀ n j, ∀ h₁ : j + n < M q r, ∀ h₂ : j < M q r, ∀ g,
      M.cosetWalk T (X (j + n)) (X (j + n + 1)) n (pos (j + n) h₁, g) = (pos j h₂, g) := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro j h₁ h₂ g
      rw [show j + (n + 1) + 1 = (j + n) + 2 by omega, hX, cosetWalk_succ]
      simp only [← Nat.add_assoc]
      rw [down (j + n) (by omega) (by omega), ih j (by omega) h₂]
  have viaTop : ∀ n j i, ∀ h₁ : j < M q r, j + n + 1 = M q r → ∀ h₂ : M q r - 1 - i < M q r,
      i < M q r → ∀ g, M.cosetWalk T (X (j + 1)) (X j) (n + 1 + i) (pos j h₁, g) =
        (pos (M q r - 1 - i) h₂, σ * g) := by
    intro n
    induction n with
    | zero =>
      intro j i h₁ hj h₂ hi g
      rw [show 0 + 1 + i = i + 1 by omega, cosetWalk_succ, top j h₁ (by omega)]
      obtain ⟨l, rfl⟩ : ∃ l, j = l + i := ⟨j - i, by omega⟩
      simp only [show M q r - 1 - i = l by omega]
      exact fall i l h₁ (by omega) _
    | succ n ih =>
      intro j i h₁ hj h₂ hi g
      rw [show n + 1 + 1 + i = (n + 1 + i) + 1 by omega, cosetWalk_succ, up j h₁ (by omega),
        ← hX j, ih (j + 1) i (by omega) (by omega) h₂ hi]
  have viaBottom : ∀ j i, ∀ h₁ : j < M q r, ∀ h₂ : i < M q r, ∀ g,
      M.cosetWalk T (X j) (X (j + 1)) (j + 1 + i) (pos j h₁, g) = (pos i h₂, σ * g) := by
    intro j
    induction j with
    | zero =>
      intro i h₁ h₂ g
      rw [show 0 + 1 + i = i + 1 by omega, cosetWalk_succ, bottom h₁]
      have h := rise i 0 h₁ (by omega) (σ * g)
      simpa [Nat.zero_add] using h
    | succ j ih =>
      intro i h₁ h₂ g
      rw [hX, show j + 1 + 1 + i = (j + 1 + i) + 1 by omega, cosetWalk_succ,
        down j (by omega) h₁, ih i (by omega) h₂]
  have hA := viaTop (M q r - 1 - k) k k hk (by omega) (by omega) hk g
  have hB := viaBottom k (M q r - 1 - k) hk (by omega) g
  rw [show M q r - 1 - k + 1 + k = M q r by omega] at hA
  rw [show k + 1 + (M q r - 1 - k) = M q r by omega] at hB
  by_cases he : Even k <;> simp only [X, Nat.even_add_one, he] at hA hB
  · simpa [pos] using hA.trans hB.symm
  · simpa [pos] using hB.trans hA.symm

/-- **The braid relations hold for the action.** -/
theorem cosetPerm_braidRelationsHold : M.BraidRelationsHold (M.cosetPerm T) := by
  intro s t
  rcases eq_or_ne s t with rfl | hst
  · rfl
  rcases Nat.eq_zero_or_pos (M s t) with h0 | h0
  · simp [CoxeterSystem.braidWord, h0, M.symmetric t s, alternatingWord]
  simp only [CoxeterSystem.braidWord, M.symmetric t s]
  change M.cosetWalk T s t (M s t) = M.cosetWalk T t s (M s t)
  refine Equiv.ext fun ⟨⟨d, hd⟩, g⟩ => ?_
  obtain ⟨d₀, q, r, k, hqr, hk, hd₀, hJ, hr, rfl, -⟩ :=
    M.exists_alternatingWord_mul_eq hst h0.ne' hd
  suffices key : M.cosetWalk T q r (M q r) (⟨_, hd⟩, g) =
      M.cosetWalk T r q (M q r) (⟨_, hd⟩, g) by
    rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key
    · rw [M.symmetric r q]
      exact key.symm
  have hne : q ≠ r ∧ M q r = M s t := by
    rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hst, rfl⟩
    · exact ⟨hst.symm, M.symmetric _ _⟩
  clear hqr
  obtain ⟨hne, hm⟩ := hne
  by_cases hq : M.toCoxeterSystem.simple q * d₀ ∈ M.minimalReps T <;>
    by_cases hr' : M.toCoxeterSystem.simple r * d₀ ∈ M.minimalReps T
  · have hall : ∀ u ∈ ({q, r} : Set B), M.toCoxeterSystem.simple u * d₀ ∈ M.minimalReps T := by
      rintro u (rfl | rfl) <;> assumption
    have hw : ∀ x y : B, x ∈ ({q, r} : Set B) → y ∈ ({q, r} : Set B) → ∀ n a,
        a ∈ alternatingWord x y n → a ∈ ({q, r} : Set B) := fun x y hx hy n a ha => by
      rcases mem_pair_of_mem_alternatingWord ha with rfl | rfl <;> assumption
    have h1 := M.prod_cosetPerm_apply T hJ hd₀ hall (hw q r (by simp) (by simp) k) g
      (hw q r (by simp) (by simp) (M q r))
    have h2 := M.prod_cosetPerm_apply T hJ hd₀ hall (hw q r (by simp) (by simp) k) g
      (hw r q (by simp) (by simp) (M q r))
    refine h1.trans (Eq.trans ?_ h2.symm)
    have hb := M.toCoxeterSystem.wordProd_braidWord_eq q r
    simp only [CoxeterSystem.braidWord, M.symmetric r q] at hb
    simp [CoxeterSystem.wordProd_append, hb]
  · obtain rfl : k = 0 := by_contra fun h => hr' (hr h)
    obtain ⟨a, ha, hea⟩ := M.exists_eq_mul_simple hd₀ hr'
    have key := M.cosetWalk_eq_of_chain T hne.symm (Set.pair_comm q r ▸ hJ) hd₀ hq (a := ⟨a, ha⟩)
      hea (k := 0) (by rw [M.symmetric r q, hm]; exact h0) g
    have e := M.symmetric r q
    simp only [e] at key
    simpa [alternatingWord] using key.symm
  · obtain ⟨a, ha, hea⟩ := M.exists_eq_mul_simple hd₀ hq
    refine M.cosetWalk_eq_of_chain T hne hJ hd₀ hr' (a := ⟨a, ha⟩) hea
      (lt_of_le_of_ne (hm ▸ hk) fun hkm => ?_) g
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (hm ▸ h0.ne' : M q r ≠ 0)
    have hmem := M.alternatingWord_mul_mem_minimalReps hne hJ hd₀ hr'
      (hl.symm ▸ l.lt_succ_self : l < M q r)
    refine M.mul_simple_not_mem hmem ha ?_
    convert hd using 1
    have hb := M.toCoxeterSystem.wordProd_braidWord_eq q r
    simp only [CoxeterSystem.braidWord, M.symmetric r q] at hb
    rw [hkm, hb, hl, CoxeterSystem.alternatingWord_succ, List.concat_eq_append,
      CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, mul_assoc, mul_assoc, hea]
  · obtain rfl : k = 0 := by_contra fun h => hr' (hr h)
    obtain ⟨a, ha, hea⟩ := M.exists_eq_mul_simple hd₀ hq
    obtain ⟨b, hb, heb⟩ := M.exists_eq_mul_simple hd₀ hr'
    simpa [alternatingWord] using M.cosetWalk_eq_of_fixed T hne (hm ▸ h0.ne')
      (d := ⟨d₀, hd₀⟩) hJ (ax := ⟨a, ha⟩) (ay := ⟨b, hb⟩) hea heb g

/-- The action of the Artin group. -/
noncomputable def cosetAction :
    M.BraidGroup →* Equiv.Perm (M.minimalReps T × (M.restrict T).BraidGroup) :=
  BraidGroup.lift (M.cosetPerm T) fun i i' => M.cosetPerm_braidRelationsHold T i i'

/-- The subgroup of `T` translates the fibre over the identity. -/
theorem cosetAction_restrictBraidHom (h g : (M.restrict T).BraidGroup) :
    M.cosetAction T (M.restrictBraidHom T h) (⟨1, M.one_mem_minimalReps T⟩, g) =
      (⟨1, M.one_mem_minimalReps T⟩, h * g) := by
  have hgen : ∀ a : T, ∀ g, M.cosetAction T (M.restrictBraidHom T ((M.restrict T).braidGenerator a))
      (⟨1, M.one_mem_minimalReps T⟩, g) =
      (⟨1, M.one_mem_minimalReps T⟩, (M.restrict T).braidGenerator a * g) := fun a g => by
    rw [restrictBraidHom_braidGenerator, cosetAction, BraidGroup.lift_braidGenerator]
    exact M.cosetPerm_of_eq T (by simp)
  have hmem : h ∈ Subgroup.closure (Set.range (M.restrict T).braidGenerator) := by
    rw [closure_range_braidGenerator]
    exact Subgroup.mem_top h
  induction hmem using Subgroup.closure_induction generalizing g with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hgen a g
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hy, hx, mul_assoc]
  | inv x _ hx =>
    rw [map_inv, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hx, mul_inv_cancel_left]

/-- **Standard parabolic subgroups of Artin groups** are the Artin groups of their generators. -/
theorem restrictBraidHom_injective : Function.Injective (M.restrictBraidHom T) := by
  intro x y hxy
  have hx := M.cosetAction_restrictBraidHom T x 1
  rw [hxy, M.cosetAction_restrictBraidHom T y 1] at hx
  simpa using (congrArg Prod.snd hx).symm

end CoxeterMatrix
