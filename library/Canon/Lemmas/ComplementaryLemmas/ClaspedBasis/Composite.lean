import Canon.Lemmas.ComplementaryLemmas.ClaspedBasis.Arcs

/-!
# Composites of crossingless matchings in the Temperley–Lieb spider

The composite of two crossingless matchings, with its arcs; and the way to write a matching with an
arc between two neighbouring points as a composite along a shorter word.
-/

open Spider Spider.CrossinglessMatching

namespace ComplementaryLemmas.ClaspedBasis

/-- Reading a basis web as a web over an equal word. -/
theorem cast_single {R : Type*} [CommRing R] (δ : R) {s s' : FreeMonoid Unit} (hs : s = s')
    (m : CrossinglessMatching s.length) :
    _root_.cast (congrArg (fun s => ((a1Spider R δ).W s : Type _)) hs)
        (Finsupp.single m 1 : WebSpace R s.length) =
      (Finsupp.single (m.cast (congrArg _ hs)) 1 : WebSpace R s'.length) := by
  subst hs; rfl

/-- The join of two basis webs. -/
theorem join_single {R : Type*} [CommRing R] (δ : R) (a b : FreeMonoid Unit)
    (m₁ : CrossinglessMatching a.length) (m₂ : CrossinglessMatching b.length) :
    (a1Spider R δ).join a b (Finsupp.single m₁ 1) (Finsupp.single m₂ 1) =
      (Finsupp.single ((m₁.join m₂).cast (FreeMonoid.length_mul a b).symm) 1 :
        WebSpace R (a * b).length) := by
  erw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]

/-- The rotation of a basis web. -/
theorem rotate_single {R : Type*} [CommRing R] (δ : R) (a b : FreeMonoid Unit)
    (m : CrossinglessMatching (a * b).length) :
    (a1Spider R δ).rotate a b (Finsupp.single m 1) = (Finsupp.single ((rotate^[b.length] m).cast
      (by simp only [FreeMonoid.length_mul, add_comm])) 1 : WebSpace R (b * a).length) := by
  show castLin R _ (rotateLin R _ _ (Finsupp.single m 1)) = _
  rw [rotateLin_single, castLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The dual of a word has as many points as the word. -/
theorem length_star (b : FreeMonoid Unit) : (star b).length = b.length :=
  FreeMonoid.length_reverse

/-- Reading the number of points in another form twice. -/
theorem cast_cast' {n n' n'' : ℕ} (h : n = n') (h' : n' = n'') (m : CrossinglessMatching n) :
    (m.cast h).cast h' = m.cast (h.trans h') := by
  subst h h'; rfl

/-- The composite of two basis webs `x`, with points `a` and `b`, and `y`, with points `b*` and
`c`, is a power of the loop value times a basis web. There is no loop when no arc of `x` has both
ends in `b`. The arcs of the composite are those of `x` with both ends in `a`, those of `y` with
both ends in `c`, and those that run through the stitched points. -/
theorem exists_compose (R : Type*) [CommRing R] {a b c : FreeMonoid Unit}
    (x : CrossinglessMatching (a * b).length) (y : CrossinglessMatching (star b * c).length) :
    ∃ (e : ℕ) (w : CrossinglessMatching (a * c).length),
      (∀ δ : R, (a1Spider R δ).compose (Finsupp.single x 1 : WebSpace R _)
        (Finsupp.single y 1 : WebSpace R _) = (δ ^ e • Finsupp.single w 1 : WebSpace R _)) ∧
      ((∀ q v, Joins x (a.length + q) v → v < a.length) → e = 0) ∧
      (∀ u v, Joins x u v → u < a.length → v < a.length → Joins w u v) ∧
      (∀ u v, Joins y (b.length + u) (b.length + v) → Joins w (a.length + u) (a.length + v)) ∧
      (∀ u q v, Joins x u (a.length + q) → u < a.length →
        Joins y (b.length - 1 - q) (b.length + v) → Joins w u (a.length + v)) ∧
      ∀ u q q' v, Joins x u (a.length + q) → Joins y (b.length - 1 - q) (b.length - 1 - q') →
        Joins x (a.length + q') v → u < a.length → v < a.length → Joins w u v := by
  have hx : (a * b).length = a.length + b.length := FreeMonoid.length_mul a b
  have hy : (star b * c).length = b.length + c.length := by
    rw [FreeMonoid.length_mul, length_star]
  have hJ : (a * b).length + (star b * c).length = (a * (b * star b * c)).length := by
    simp only [FreeMonoid.length_mul, length_star, add_assoc]
  have hM : (b * star b * (c * a)).length = b.length + b.length + (c * a).length := by
    simp only [FreeMonoid.length_mul, length_star]
  have hR : (b * star b * c).length = b.length + b.length + c.length := by
    simp only [FreeMonoid.length_mul, length_star]
  have hN : (a * (b * star b * c)).length = b.length + b.length + (c * a).length := by
    simp only [FreeMonoid.length_mul, length_star]; omega
  obtain ⟨M, hM'⟩ : ∃ M, (rotate^[(b * star b * c).length] ((x.join y).cast hJ)).cast hN = M :=
    ⟨_, rfl⟩
  obtain ⟨e, w₀, hw, he, hs⟩ := exists_stitchLin R b.length M
  refine ⟨e, (rotate^[a.length] w₀).cast (by simp only [FreeMonoid.length_mul, add_comm]),
    fun δ => ?_, ?_⟩
  · simp only [LinearSpiderData.compose, SpiderData.midStitch, LinearSpiderData.toSpiderData]
    erw [join_single, cast_single _ (by simp only [mul_assoc])]
    simp only [rotate_single]
    erw [cast_single _ (by simp only [mul_assoc])]
    have hst (m : CrossinglessMatching (b * star b * (c * a)).length) (h : m.cast hM = M) :
        (a1Spider R δ).stitch b (c * a) (Finsupp.single m 1) =
          (δ ^ e • Finsupp.single w₀ 1 : WebSpace R _) := by
      show stitchLin R δ _ _ (castLin R _ (Finsupp.single m 1)) = _
      rw [castLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, h, hw]
    erw [hst, map_smul, rotate_single]
    · rfl
    · simp only [← hM', cast_cast']
  have hN' : (a * (b * star b * c)).length = a.length + (b.length + b.length + c.length) := by
    rw [FreeMonoid.length_mul, hR]
  have hca : (c * a).length = c.length + a.length := FreeMonoid.length_mul c a
  have toM {u v : ℕ} (h : Joins (x.join y) u v) :
      Joins M ((u + (b * star b * c).length) % (a * (b * star b * c)).length)
        ((v + (b * star b * c).length) % (a * (b * star b * c)).length) := by
    rw [← hM', joins_cast]
    exact ((joins_cast hJ _ u v).2 h).rotate_iterate _
  have low {u : ℕ} (hu : u < a.length) :
      (u + (b * star b * c).length) % (a * (b * star b * c)).length =
        2 * b.length + (c.length + u) := by
    rw [hR, hN', Nat.mod_eq_of_lt (by omega)]; omega
  have high {q : ℕ} (hq : q < b.length + b.length + c.length) :
      (a.length + q + (b * star b * c).length) % (a * (b * star b * c)).length = q := by
    rw [hR, hN', show a.length + q + (b.length + b.length + c.length) =
      q + (a.length + (b.length + b.length + c.length)) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have toM' {u v : ℕ} (h : Joins y u v) : Joins M (b.length + u) (b.length + v) := by
    have hu := h.lt_left
    have hv := h.lt_right
    have := toM (h.join_right x)
    rwa [hx, add_assoc a.length _ u, high (by omega), add_assoc a.length _ v, high (by omega)]
      at this
  have toW {u v : ℕ} (h : Joins w₀ u v) :
      Joins ((rotate^[a.length] w₀).cast (show (c * a).length = (a * c).length by
        simp only [FreeMonoid.length_mul, add_comm])) ((u + a.length) % (c.length + a.length))
          ((v + a.length) % (c.length + a.length)) := by
    rw [joins_cast, ← hca]
    exact h.rotate_iterate _
  have low' {u : ℕ} (hu : u < a.length) :
      (c.length + u + a.length) % (c.length + a.length) = u := by
    rw [show c.length + u + a.length = u + (c.length + a.length) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have high' {u : ℕ} (hu : u < c.length) :
      (u + a.length) % (c.length + a.length) = a.length + u := by
    rw [Nat.mod_eq_of_lt (by omega), add_comm]
  refine ⟨fun h => he fun q hq v hv => ?_, fun u v h hu hv => ?_, fun u v h => ?_,
    fun u q v h hu h' => ?_, fun u q q' v h h' h'' hu hv => ?_⟩
  · have h₁ := joins_partner x ⟨a.length + q, by omega⟩
    have h₂ := h _ _ h₁
    have h₃ := toM (h₁.join_left y)
    rw [high (by omega), low h₂] at h₃
    have := h₃.unique hv
    omega
  · have := toM (h.join_left y)
    rw [low hu, low hv] at this
    have := toW (hs _ _ (.last this (by omega)))
    rwa [low' hu, low' hv] at this
  · have hu := h.lt_left
    have hv := h.lt_right
    have := toM' h
    rw [show b.length + (b.length + u) = 2 * b.length + u by omega,
      show b.length + (b.length + v) = 2 * b.length + v by omega] at this
    have := toW (hs _ _ (.last this (by omega)))
    rwa [high' (by omega), high' (by omega)] at this
  · have hq := h.lt_right
    have hv := h'.lt_right
    have h₁ := toM (h.join_left y)
    rw [low hu, high (by omega)] at h₁
    have h₂ := toM' h'
    rw [show b.length + (b.length - 1 - q) = 2 * b.length - 1 - q by omega,
      show b.length + (b.length + v) = 2 * b.length + v by omega] at h₂
    have := toW (hs _ _ (.pass h₁ (by omega) (.last h₂ (by omega))))
    rwa [low' hu, high' (by omega)] at this
  · have hq := h.lt_right
    have hq' := h''.lt_left
    have h₁ := toM (h.join_left y)
    rw [low hu, high (by omega)] at h₁
    have h₂ := toM' h'
    rw [show b.length + (b.length - 1 - q) = 2 * b.length - 1 - q by omega] at h₂
    have h₃ := toM (h''.join_left y)
    rw [high (by omega), low hv] at h₃
    have := toW (hs _ _ (.pass h₁ (by omega) (.pass h₂ (by omega) (.last (by
      rwa [show 2 * b.length - 1 - (b.length + (b.length - 1 - q')) = q' by omega])
      (by omega)))))
    rwa [low' hu, low' hv] at this

/-- A matching with an arc between the neighbouring points `i` and `i + 1` of the word `s` is the
composite of two matchings along a word with two points fewer than `s`. -/
theorem exists_compose_eq (R : Type*) [CommRing R] {s c : FreeMonoid Unit} {i : ℕ}
    (hi : i + 1 < s.length) (m : CrossinglessMatching (s * c).length) (hm : Joins m i (i + 1)) :
    ∃ (t : FreeMonoid Unit) (y : CrossinglessMatching (s * star t).length)
      (z : CrossinglessMatching (star (star t) * c).length), t.length < s.length ∧ ∀ δ : R,
        (a1Spider R δ).compose (Finsupp.single y 1 : WebSpace R _)
          (Finsupp.single z 1 : WebSpace R _) = (Finsupp.single m 1 : WebSpace R _) := by
  obtain ⟨p, hp⟩ : ∃ p, s.length = p + 2 := ⟨s.length - 2, by omega⟩
  let t : FreeMonoid Unit := FreeMonoid.ofList (List.replicate p ())
  have ht : t.length = p := List.length_replicate
  have ht' : (star t).length = p := (length_star t).trans ht
  have hy : p + 2 + p = (s * star t).length := by rw [FreeMonoid.length_mul, hp, ht']
  have hz : p + c.length = (star (star t) * c).length := by
    rw [FreeMonoid.length_mul, length_star, ht']
  have hc : (s * c).length = p + c.length + 2 := by rw [FreeMonoid.length_mul, hp]; omega
  obtain ⟨y, hy₀, hy₁⟩ := exists_cup (p := p) (i := i) (by omega)
  obtain ⟨-, z, -, -, hz₁, -⟩ :=
    exists_capAt R (show i ≤ p + c.length by omega) (m.cast hc)
  obtain ⟨e, w, hw, he, h₁, h₂, h₃, h₄⟩ := exists_compose R (y.cast hy) (z.cast hz)
  simp only [joins_cast, ht', hp] at he h₁ h₂ h₃ h₄ hz₁
  refine ⟨t, y.cast hy, z.cast hz, by omega, fun δ => ?_⟩
  rw [hw, he ?_, pow_zero, one_smul]
  · refine congrArg (fun w => (Finsupp.single w 1 : WebSpace R _)) (ext_joins fun u v h => ?_).symm
    have hr (u : ℕ) (hu : u < p + 2) (h0 : u ≠ i) (h1 : u ≠ i + 1) :
        p - 1 - (p - 1 - renumber i u) = renumber i u := by
      rw [renumber]; split_ifs <;> omega
    have mixed (u v : ℕ) (h : Joins m u v) (hu : u ≠ i) (hu' : u ≠ i + 1) (hv : v ≠ i)
        (hv' : v ≠ i + 1) (hlt : u < p + 2) (hle : p + 2 ≤ v) : Joins w u v := by
      have := h₃ u (p - 1 - renumber i u) (v - (p + 2)) (hy₁ u hlt hu hu') hlt (by
        rw [hr u hlt hu hu', show p + (v - (p + 2)) = renumber i v by
          rw [renumber, if_neg (by omega)]; omega]
        exact hz₁ u v h hu hu' hv hv')
      rwa [show p + 2 + (v - (p + 2)) = v by omega] at this
    by_cases hu : u = i
    · subst hu
      rw [h.unique hm]
      exact h₁ _ _ hy₀ (by omega) (by omega)
    by_cases hu' : u = i + 1
    · subst hu'
      rw [h.unique hm.symm]
      exact h₁ _ _ hy₀.symm (by omega) (by omega)
    have hv : v ≠ i := fun e => hu' (h.symm.unique (e ▸ hm))
    have hv' : v ≠ i + 1 := fun e => hu (h.symm.unique (e ▸ hm.symm))
    rcases lt_or_ge u (p + 2) with hlt | hle <;> rcases lt_or_ge v (p + 2) with hlt' | hle'
    · refine h₄ u (p - 1 - renumber i u) (p - 1 - renumber i v) v (hy₁ u hlt hu hu') ?_
        (hy₁ v hlt' hv hv').symm hlt hlt'
      rw [hr u hlt hu hu', hr v hlt' hv hv']
      exact hz₁ u v h hu hu' hv hv'
    · exact mixed u v h hu hu' hv hv' hlt hle'
    · exact (mixed v u h.symm hv hv' hu hu' hlt' hle).symm
    · have := h₂ (u - (p + 2)) (v - (p + 2)) (by
        convert hz₁ u v h hu hu' hv hv' using 1 <;> rw [renumber, if_neg (by omega)] <;> omega)
      rwa [show p + 2 + (u - (p + 2)) = u by omega, show p + 2 + (v - (p + 2)) = v by omega] at this
  · intro q v h
    have hq := h.lt_left
    obtain ⟨u, hu, h0, h1, hu'⟩ : ∃ u < p + 2, u ≠ i ∧ u ≠ i + 1 ∧ p - 1 - renumber i u = q := by
      by_cases h : p - 1 - q < i
      · exact ⟨p - 1 - q, by omega, by omega, by omega, by rw [renumber, if_pos h]; omega⟩
      · exact ⟨p + 1 - q, by omega, by omega, by omega, by
          rw [renumber, if_neg (by omega)]; omega⟩
    have := hy₁ u hu h0 h1
    rw [hu'] at this
    rwa [← this.symm.unique h]

end ComplementaryLemmas.ClaspedBasis
