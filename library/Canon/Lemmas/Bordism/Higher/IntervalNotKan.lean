import Canon.Bordism.Higher.Interval
import Canon.Lemmas.Bordism.ExtendedSimplex
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The space of pairs of ordered intervals is not a Kan complex

The level `k ≥ 1` of the simplicial space `HigherBord.Int` has as simplices the smooth families,
over extended simplices, of ordered tuples of intervals; the order conditions `a_0 ≤ a_1 ≤ ⋯` are
closed conditions.  Smooth maps from extended simplices into a closed half-line do not form a Kan
complex: a horn `Λ[3, 0]` of non-negative functions whose second derivatives at the common vertex
do not fit together into a positive semidefinite form has no filler.
-/

universe v

open CategoryTheory Simplicial Opposite
open scoped ContDiff

namespace HigherBord

/-- The second derivative of a twice continuously differentiable function along the line
`s ↦ p + s • w`, at `s = 0`, is the second derivative of the function at `p` applied to
`(w, w)`. -/
theorem deriv_deriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ}
    (hG : ContDiff ℝ 2 G) (p w : E) :
    deriv (deriv fun s : ℝ => G (p + s • w)) 0 = fderiv ℝ (fderiv ℝ G) p w w := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => p + s • w) w s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const w).const_add p
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => G (p + s • w)) (fderiv ℝ G (p + s • w) w) s := by
    intro s
    have hd : DifferentiableAt ℝ G (p + s • w) :=
      (hG.differentiable (by norm_num)).differentiableAt
    exact hd.hasFDerivAt.comp_hasDerivAt s (hl s)
  have h2 : deriv (fun s : ℝ => G (p + s • w)) = fun s => fderiv ℝ G (p + s • w) w :=
    funext fun s => (h1 s).deriv
  rw [h2]
  have hd' : DifferentiableAt ℝ (fderiv ℝ G) (p + (0 : ℝ) • w) :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
  have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ G (p + s • w))
      (fderiv ℝ (fderiv ℝ G) (p + (0 : ℝ) • w) w) 0 :=
    hd'.hasFDerivAt.comp_hasDerivAt 0 (hl 0)
  have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) w)
  simpa using h4.deriv

/-- The quadratic form `x₁² + x₂² + x₃² + 2x₁x₂ + 2x₁x₃ - 2x₂x₃` in the barycentric coordinates
of the extended `3`-simplex.  It is a square on each of the three faces through the vertex `0`,
but it takes negative values. -/
def hornFn (x : Fin 4 → ℝ) : ℝ :=
  x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + 2 * x 1 * x 2 + 2 * x 1 * x 3 - 2 * x 2 * x 3

/-- The quadratic form `hornFn` is smooth. -/
theorem contDiff_hornFn : ContDiff ℝ ∞ hornFn := by
  unfold hornFn
  fun_prop

/-- The quadratic form `hornFn` is non-negative on the three faces through the vertex `0`. -/
theorem hornFn_nonneg {x : Fin 4 → ℝ} (h : x 1 = 0 ∨ x 2 = 0 ∨ x 3 = 0) : 0 ≤ hornFn x := by
  unfold hornFn
  rcases h with h | h | h <;> rw [h] <;>
    nlinarith [sq_nonneg (x 2 - x 3), sq_nonneg (x 1 + x 3), sq_nonneg (x 1 + x 2)]

/-- No smooth function on `ℝ⁴` is non-negative on the extended `3`-simplex and agrees with
`hornFn` on its three faces through the vertex `0`: its second derivative at that vertex would
be positive semidefinite on the directions of the simplex, and it is determined by the faces. -/
theorem not_exists_nonneg_extension :
    ¬ ∃ G : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ G ∧ (∀ x : Fin 4 → ℝ, ∑ i, x i = 1 → 0 ≤ G x) ∧
      ∀ x : Fin 4 → ℝ, ∑ i, x i = 1 → (x 1 = 0 ∨ x 2 = 0 ∨ x 3 = 0) → G x = hornFn x := by
  rintro ⟨G, hG, hpos, hG0⟩
  have hG2 : ContDiff ℝ 2 G := hG.of_le (WithTop.coe_le_coe.2 le_top)
  let p : Fin 4 → ℝ := ![1, 0, 0, 0]
  let u1 : Fin 4 → ℝ := ![-1, 1, 0, 0]
  let u2 : Fin 4 → ℝ := ![-1, 0, 1, 0]
  let u3 : Fin 4 → ℝ := ![-1, 0, 0, 1]
  let B := fderiv ℝ (fderiv ℝ G) p
  have key : ∀ (w : Fin 4 → ℝ) (c : ℝ), (∀ s : ℝ, G (p + s • w) = c * s ^ 2) →
      B w w = 2 * c := by
    intro w c h
    change fderiv ℝ (fderiv ℝ G) p w w = 2 * c
    rw [← deriv_deriv_line hG2 p w]
    have h0 : (fun s : ℝ => G (p + s • w)) = fun s => c * s ^ 2 := funext h
    rw [h0]
    have h1 : deriv (fun s : ℝ => c * s ^ 2) = fun s => 2 * c * s := by
      funext s
      simp
      ring
    rw [h1]
    simp
  have val : ∀ (w : Fin 4 → ℝ) (s : ℝ), ∑ i, w i = 0 →
      ((p + s • w) 1 = 0 ∨ (p + s • w) 2 = 0 ∨ (p + s • w) 3 = 0) →
      G (p + s • w) = hornFn (p + s • w) := by
    intro w s hw h
    refine hG0 _ ?_ h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw, mul_zero, add_zero]
    simp [p, Fin.sum_univ_succ]
  have q1 : B u1 u1 = 2 * 1 := key u1 1 fun s => by
    rw [val u1 s (by simp [u1, Fin.sum_univ_succ]) (Or.inr (Or.inl (by simp [p, u1])))]
    simp [hornFn, p, u1]
  have q2 : B u2 u2 = 2 * 1 := key u2 1 fun s => by
    rw [val u2 s (by simp [u2, Fin.sum_univ_succ]) (Or.inl (by simp [p, u2]))]
    simp [hornFn, p, u2]
  have q3 : B u3 u3 = 2 * 1 := key u3 1 fun s => by
    rw [val u3 s (by simp [u3, Fin.sum_univ_succ]) (Or.inl (by simp [p, u3]))]
    simp [hornFn, p, u3]
  have q12 : B (u1 + u2) (u1 + u2) = 2 * 4 := key (u1 + u2) 4 fun s => by
    rw [val (u1 + u2) s (by simp [u1, u2, Fin.sum_univ_succ])
      (Or.inr (Or.inr (by simp [p, u1, u2])))]
    simp [hornFn, p, u1, u2]
    ring
  have q13 : B (u1 + u3) (u1 + u3) = 2 * 4 := key (u1 + u3) 4 fun s => by
    rw [val (u1 + u3) s (by simp [u1, u3, Fin.sum_univ_succ])
      (Or.inr (Or.inl (by simp [p, u1, u3])))]
    simp [hornFn, p, u1, u3]
    ring
  have q23 : B (u2 + u3) (u2 + u3) = 2 * 0 := key (u2 + u3) 0 fun s => by
    rw [val (u2 + u3) s (by simp [u2, u3, Fin.sum_univ_succ])
      (Or.inl (by simp [p, u2, u3]))]
    simp [hornFn, p, u2, u3]
    ring
  have qw : B (u1 - u2 - u3) (u1 - u2 - u3) = -6 := by
    simp only [map_add, map_sub, add_apply, sub_apply] at q12 q13 q23 ⊢
    linarith
  let γ : ℝ → ℝ := fun s => G (p + s • (u1 - u2 - u3))
  have hsum : ∀ s : ℝ, ∑ i, (p + s • (u1 - u2 - u3)) i = 1 := fun s => by
    simp [p, u1, u2, u3, Fin.sum_univ_succ]
  have hγ0 : γ 0 = 0 := by
    change G (p + (0 : ℝ) • (u1 - u2 - u3)) = 0
    rw [hG0 _ (hsum 0) (Or.inl (by simp [p, u1, u2, u3]))]
    simp [hornFn, p, u1, u2, u3]
  have hγpos : ∀ s, 0 ≤ γ s := fun s => hpos _ (hsum s)
  have hmin : IsLocalMin γ 0 := Filter.Eventually.of_forall fun s => by
    rw [hγ0]
    exact hγpos s
  have hd0 : deriv γ 0 = 0 := hmin.deriv_eq_zero
  have hdd : deriv (deriv γ) 0 = -6 := (deriv_deriv_line hG2 p _).trans qw
  have hcont : ContinuousAt γ 0 :=
    (hG.continuous.comp (by fun_prop : Continuous fun s : ℝ => p + s • (u1 - u2 - u3))).continuousAt
  have hmax : IsLocalMax γ 0 :=
    isLocalMax_of_deriv_deriv_neg (by rw [hdd]; norm_num) hd0 hcont
  have hzero : γ =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
    filter_upwards [hmax] with s hs
    exact le_antisymm (by simpa [hγ0] using hs) (hγpos s)
  have h0 : deriv (deriv γ) 0 = 0 := by
    have h1 : deriv γ =ᶠ[nhds 0] deriv fun _ => (0 : ℝ) := hzero.deriv
    rw [h1.deriv_eq]
    simp
  linarith

/-- The pushforward along the `j`-th coface map of the restriction of `x` to the `j`-th face is
`x`, when the `j`-th coordinate of `x` vanishes. -/
theorem ExtSimplex.pushforward_succAbove {l : ℕ} (j : Fin (l + 2)) (x : Fin (l + 2) → ℝ)
    (hx : x j = 0) :
    ExtSimplex.pushforward (Fin.succAbove j) (fun i => x (Fin.succAbove j i)) = x := by
  funext i'
  rw [ExtSimplex.pushforward_apply]
  rcases eq_or_ne i' j with rfl | hne
  · rw [hx]
    apply Finset.sum_eq_zero
    intro i hi
    exact absurd (Finset.mem_filter.1 hi).2 (Fin.succAbove_ne i' i)
  · obtain ⟨i₀, rfl⟩ := Fin.exists_succAbove_eq hne
    rw [Finset.sum_eq_single i₀]
    · intro b hb hne'
      exact absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hb).2) hne'
    · intro h
      simp at h

/-- A point of the extended simplex whose `j`-th coordinate vanishes lies on the `j`-th face. -/
theorem ExtSimplex.exists_map_succAbove {l : ℕ} (j : Fin (l + 2)) (s : ExtSimplex (l + 1))
    (hs : s.1 j = 0) : ∃ t : ExtSimplex l, ExtSimplex.map (Fin.succAbove j) t = s := by
  refine ⟨⟨fun i => s.1 (Fin.succAbove j i), ?_⟩, ?_⟩
  · have h := Fin.sum_univ_succAbove s.1 j
    rw [s.2, hs, zero_add] at h
    exact h.symm
  · exact ExtSimplex.ext (ExtSimplex.pushforward_succAbove j s.1 hs)

/-- The function `hornFn` pulled back to the extended `m`-simplex along the map induced by a
map `φ` of vertex sets. -/
def hornPull {m : ℕ} (φ : Fin (m + 1) → Fin 4) (s : ExtSimplex m) : ℝ :=
  hornFn (ExtSimplex.map φ s).1

/-- The pulled back function `hornPull φ` is smooth. -/
theorem isSmooth_hornPull {m : ℕ} (φ : Fin (m + 1) → Fin 4) : ExtSimplex.IsSmooth (hornPull φ) :=
  ⟨fun x => hornFn (ExtSimplex.pushforward φ x),
    contDiff_hornFn.comp (ExtSimplex.pushforward φ).contDiff, fun _ => rfl⟩

/-- The pulled back function `hornPull φ` is non-negative when `φ` misses a vertex other
than `0`, that is, on the simplices of the horn `Λ[3, 0]`. -/
theorem hornPull_nonneg {m : ℕ} {φ : Fin (m + 1) → Fin 4}
    (hφ : ∃ j : Fin 4, j ≠ 0 ∧ j ∉ Set.range φ) (s : ExtSimplex m) : 0 ≤ hornPull φ s := by
  obtain ⟨j, hj0, hj⟩ := hφ
  have hz : (ExtSimplex.map φ s).1 j = 0 := by
    rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply]
    apply Finset.sum_eq_zero
    intro i hi
    exact absurd ⟨i, by simpa using hi⟩ hj
  apply hornFn_nonneg
  fin_cases j
  · exact absurd rfl hj0
  · exact Or.inl hz
  · exact Or.inr (Or.inl hz)
  · exact Or.inr (Or.inr hz)

/-- The family of `k + 1` ordered intervals `[0, 1] ≤ [h, 1 + h] ≤ ⋯ ≤ [h, 1 + h]` given by a
smooth non-negative function `h` on an extended simplex. -/
def badInt (k : ℕ) {l : ℕ} (h : ExtSimplex l → ℝ) (hs : ExtSimplex.IsSmooth h)
    (h0 : ∀ s, 0 ≤ h s) : IntSimplex k l where
  a j s := if j = 0 then 0 else h s
  b j s := if j = 0 then 1 else 1 + h s
  smooth_a j := by
    by_cases hj : j = 0
    · simp only [hj, if_true]
      exact ExtSimplex.isSmooth_const 0
    · simp only [hj, if_false]
      exact hs
  smooth_b j := by
    by_cases hj : j = 0
    · simp only [hj, if_true]
      exact ExtSimplex.isSmooth_const 1
    · simp only [hj, if_false]
      exact (ExtSimplex.isSmooth_const 1).add hs
  lt j s := by
    by_cases hj : j = 0 <;> simp [hj]
  a_mono i j hij s := by
    by_cases hi : i = 0
    · by_cases hj : j = 0 <;> simp [hi, hj, h0 s]
    · have hj : j ≠ 0 := fun hj => hi (by subst hj; exact Fin.le_zero_iff.mp hij)
      simp [hi, hj]
  b_mono i j hij s := by
    by_cases hi : i = 0
    · by_cases hj : j = 0 <;> simp [hi, hj, h0 s]
    · have hj : j ≠ 0 := fun hj => hi (by subst hj; exact Fin.le_zero_iff.mp hij)
      simp [hi, hj]

/-- No family `J` of `k + 1` ordered intervals over the extended `3`-simplex has, on the three
faces through the vertex `0`, the gap `hornFn` between the left end points of its first and
last intervals. -/
theorem IntSimplex.not_exists_filler {k : ℕ} :
    ¬ ∃ J : IntSimplex k 3, ∀ j : Fin 4, j ≠ 0 → ∀ s : ExtSimplex 2,
      J.a (Fin.last k) (ExtSimplex.map (Fin.succAbove j) s) -
        J.a 0 (ExtSimplex.map (Fin.succAbove j) s) =
          hornFn (ExtSimplex.map (Fin.succAbove j) s).1 := by
  rintro ⟨J, hJ⟩
  obtain ⟨G, hG, hGh⟩ := (J.smooth_a (Fin.last k)).sub (J.smooth_a 0)
  refine not_exists_nonneg_extension ⟨G, hG, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [hGh ⟨x, hx⟩]
    exact sub_nonneg.2 (J.a_mono 0 (Fin.last k) (Fin.zero_le _) _)
  · rw [hGh ⟨x, hx⟩]
    have key : ∀ j : Fin 4, j ≠ 0 → x j = 0 →
        J.a (Fin.last k) ⟨x, hx⟩ - J.a 0 ⟨x, hx⟩ = hornFn x := by
      intro j hj hxj
      obtain ⟨t, ht⟩ := ExtSimplex.exists_map_succAbove j ⟨x, hx⟩ hxj
      have := hJ j hj t
      rw [ht] at this
      exact this
    rcases h0 with h | h | h
    · exact key 1 (by decide) h
    · exact key 2 (by decide) h
    · exact key 3 (by decide) h

/-- A simplex of the horn `Λ[3, 0]` misses a vertex other than `0`. -/
theorem exists_notMem_range_of_mem_horn {m : SimplexCategoryᵒᵖ}
    (x : (Λ[3, 0] : SSet.{v}).obj m) :
    ∃ j : Fin 4, j ≠ 0 ∧ j ∉ Set.range (SSet.stdSimplex.asOrderHom x.1) := by
  have h := x.2
  rw [SSet.mem_horn_iff] at h
  by_contra hc
  push Not at hc
  apply h
  ext j
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  by_cases hj : j = 0
  · exact Or.inr hj
  · exact Or.inl (hc j hj)

/-- The family of `k + 1` ordered intervals over the extended `m`-simplex given by a simplex of
the horn `Λ[3, 0]`: the first interval is `[0, 1]` and the others are `[h, 1 + h]`, for `h` the
pullback of `hornFn`. -/
def hornInt (k : ℕ) {m : SimplexCategoryᵒᵖ} (x : (Λ[3, 0] : SSet.{v}).obj m) :
    IntSimplex k m.unop.len :=
  badInt k (hornPull (SSet.stdSimplex.asOrderHom x.1)) (isSmooth_hornPull _)
    (hornPull_nonneg (exists_notMem_range_of_mem_horn x))

/-- The families `hornInt` are compatible with the simplicial operators of the horn. -/
theorem hornInt_map (k : ℕ) {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (x : (Λ[3, 0] : SSet.{v}).obj m) :
    hornInt k ((Λ[3, 0] : SSet.{v}).map g x) = (hornInt k x).spatial g.unop.toOrderHom := by
  have key : ∀ s : ExtSimplex m'.unop.len,
      hornPull (SSet.stdSimplex.asOrderHom ((Λ[3, 0] : SSet.{v}).map g x).1) s =
        hornPull (SSet.stdSimplex.asOrderHom x.1) (ExtSimplex.map g.unop.toOrderHom s) := by
    intro s
    unfold hornPull
    rw [← ExtSimplex.map_comp]
    rfl
  apply IntSimplex.ext
  · funext j s
    change (if j = 0 then 0 else hornPull _ s) =
      if j = 0 then 0 else hornPull _ (ExtSimplex.map _ s)
    rw [key]
  · funext j s
    change (if j = 0 then 1 else 1 + hornPull _ s) =
      if j = 0 then 1 else 1 + hornPull _ (ExtSimplex.map _ s)
    rw [key]

/-- The horn `Λ[3, 0]` in the level `L` of the simplicial space of intervals whose simplices
are the families `hornInt`. -/
def Int.badHorn (L : SimplexCategory) : (Λ[3, 0] : SSet.{0}) ⟶ Int.obj (op L) where
  app m := TypeCat.ofHom fun x => hornInt L.len x
  naturality m m' g := by
    ext x
    exact hornInt_map L.len g x

/-- The horn `Int.badHorn L` has no filler when the level `L` has at least two intervals. -/
theorem Int.not_exists_filler (L : SimplexCategory) (hL : 0 < L.len) :
    ¬ ∃ σ : Δ[3] ⟶ Int.obj (op L), Int.badHorn L = Λ[3, 0].ι ≫ σ := by
  rintro ⟨σ, hσ⟩
  refine IntSimplex.not_exists_filler ⟨SSet.yonedaEquiv σ, fun j hj s => ?_⟩
  have h1 : SSet.horn.ι 0 j hj ≫ Int.badHorn L = SSet.stdSimplex.δ j ≫ σ := by
    rw [hσ, ← Category.assoc, SSet.horn.ι_ι]
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι] at h2
  have ha : ∀ i, ((Int.obj (op L)).δ j (SSet.yonedaEquiv σ) : IntSimplex L.len 2).a i s =
      (SSet.yonedaEquiv σ : IntSimplex L.len 3).a i (ExtSimplex.map (Fin.succAbove j) s) :=
    fun i => rfl
  rw [← ha, ← ha, ← h2]
  have hlast : Fin.last L.len ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hb : ∀ i, ((Int.badHorn L).app (op ⦋2⦌) (SSet.horn.face 0 j hj) : IntSimplex L.len 2).a i s =
      if i = 0 then 0 else hornPull (Fin.succAbove j) s := fun i => rfl
  rw [hb, hb, if_neg hlast, if_pos rfl, sub_zero]
  rfl

/-- The level `L` of the simplicial space of intervals is not a Kan complex when it has at
least two intervals. -/
theorem Int.not_kanComplex (L : SimplexCategory) (hL : 0 < L.len) :
    ¬ SSet.KanComplex (Int.obj (op L)) := by
  intro h
  exact Int.not_exists_filler L hL (SSet.KanComplex.hornFilling (Int.badHorn L))

/-- The horn `Int.badHorn L`, in any universe: a horn `Λ[3, 0]` in the level `L` of the
simplicial space of intervals lifted to the universe `v`. -/
def Int.badHornULift (L : SimplexCategory) :
    (Λ[3, 0] : SSet.{v}) ⟶ SSet.uliftFunctor.{v, 0}.obj (Int.obj (op L)) where
  app m := TypeCat.ofHom fun x => ULift.up (hornInt L.len x)
  naturality m m' g := by
    ext x
    exact congrArg ULift.up (hornInt_map L.len g x)

/-- The horn `Int.badHornULift L` has no filler when the level `L` has at least two
intervals. -/
theorem Int.not_exists_filler_ulift (L : SimplexCategory) (hL : 0 < L.len) :
    ¬ ∃ σ : Δ[3] ⟶ SSet.uliftFunctor.{v, 0}.obj (Int.obj (op L)),
      Int.badHornULift L = Λ[3, 0].ι ≫ σ := by
  rintro ⟨σ, hσ⟩
  refine IntSimplex.not_exists_filler ⟨(SSet.yonedaEquiv σ).down, fun j hj s => ?_⟩
  have h1 : SSet.horn.ι 0 j hj ≫ Int.badHornULift L = SSet.stdSimplex.δ j ≫ σ := by
    rw [hσ, ← Category.assoc, SSet.horn.ι_ι]
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι] at h2
  have ha : ∀ i, (((SSet.uliftFunctor.{v, 0}.obj (Int.obj (op L))).δ j
      (SSet.yonedaEquiv σ)).down : IntSimplex L.len 2).a i s =
      ((SSet.yonedaEquiv σ).down : IntSimplex L.len 3).a i (ExtSimplex.map (Fin.succAbove j) s) :=
    fun i => rfl
  rw [← ha, ← ha, ← h2]
  have hlast : Fin.last L.len ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hb : ∀ i, (((Int.badHornULift L).app (op ⦋2⦌) (SSet.horn.face 0 j hj)).down :
      IntSimplex L.len 2).a i s = if i = 0 then 0 else hornPull (Fin.succAbove j) s :=
    fun i => rfl
  rw [hb, hb, if_neg hlast, if_pos rfl, sub_zero]
  rfl

/-- The level `L` of the simplicial space of intervals, lifted to any universe, is not a Kan
complex when it has at least two intervals. -/
theorem Int.not_kanComplex_ulift (L : SimplexCategory) (hL : 0 < L.len) :
    ¬ SSet.KanComplex (SSet.uliftFunctor.{v, 0}.obj (Int.obj (op L))) := by
  intro h
  exact Int.not_exists_filler_ulift L hL (SSet.KanComplex.hornFilling (Int.badHornULift L))

end HigherBord
