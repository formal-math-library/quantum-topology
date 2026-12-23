import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.CobordismProgram.CalabiYau.RoundDiscs.Pairs

/-!
# The data of one round disc

The vectors and the tilt of a round disc are fixed by the frame it carries, all frames are over
one point, and turning vectors, tilt and frame by one orthogonal matrix gives the same disc.

## Main definitions

* `CobordismProgram.RoundDiscs.IsDiscAt G s v c x b`: these data give the disc of `G` over `s`.

## Main results

* `CobordismProgram.RoundDiscs.IsDiscAt.turn`: turned data give the same disc.
* `CobordismProgram.RoundDiscs.IsDiscAt.unique`: the frame fixes the vectors and the tilt.
* `CobordismProgram.RoundDiscs.IsDiscAt.exists_change`: all frames of the point occur.
-/

open CategoryTheory Simplicial Opposite Set Bundle HigherBord HigherCat
open scoped Matrix

noncomputable section

namespace CobordismProgram.RoundDiscs

variable {N : ℕ}

/-- Extension by zero respects combinations. -/
theorem turn_extendZero (T : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → Fin N → ℝ) :
    turn T (fun i => extendZero N (u i)) = fun i => extendZero N (turn T u i) := by
  funext i r
  by_cases hr : r < N <;> simp [turn, extendZero, hr]

/-- The products of `ℝ^∞` are the dot products of `ℝ^N`. -/
theorem finsum_extendZero_mul (u w : Fin N → ℝ) :
    ∑ᶠ r, extendZero N u r * extendZero N w r = u ⬝ᵥ w := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun r hr => ?_, Finset.sum_range]
  · exact Finset.sum_congr rfl fun r _ => by simp [extendZero]
  · by_contra h
    simp_all [extendZero]

/-- The products of an orthonormal pair of `ℝ^∞`. -/
theorem finsum_mul_of_isOrthonormalPair {v : Fin 2 → ℕ → ℝ} (hv : IsOrthonormalPair v)
    (i j : Fin 2) : ∑ᶠ r, v i r * v j r = if i = j then 1 else 0 := by
  obtain ⟨K, hK, hdot⟩ := hv
  rw [← hdot i j]
  refine finsum_eq_sum_of_support_subset (s := Finset.range K) _ fun r hr => ?_
  by_contra h
  simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
  exact hr (by simp [hK i r h])

/-- An orthonormal pair of `ℝ^∞` in `ℝ^N` is orthonormal there. -/
theorem isOrthPair_of_isOrthonormalPair {u : Fin 2 → Fin N → ℝ}
    (h : IsOrthonormalPair fun i => extendZero N (u i)) : IsOrthPair u := fun i j =>
  (finsum_extendZero_mul _ _).symm.trans (finsum_mul_of_isOrthonormalPair h i j)

/-- An orthonormal pair of `ℝ^N` is one of `ℝ^∞`. -/
theorem IsOrthPair.isOrthonormalPair {u : Fin 2 → Fin N → ℝ} (hu : IsOrthPair u) :
    IsOrthonormalPair fun i => extendZero N (u i) := by
  refine ⟨N, fun i r hr => dif_neg (not_lt.2 hr), fun i j => ?_⟩
  rw [Finset.sum_range, ← hu i j]
  exact Finset.sum_congr rfl fun r _ => by simp [extendZero]

/-- A turned orthonormal pair of `ℝ^∞` is orthonormal. -/
theorem isOrthonormalPair_turn {v : Fin 2 → ℕ → ℝ} (hv : IsOrthonormalPair v)
    {T : Fin 2 → Fin 2 → ℝ} (hT : IsOrthPair T) : IsOrthonormalPair (turn T v) := by
  obtain ⟨K, hK, -⟩ := id hv
  have e : v = fun i => extendZero K fun r : Fin K => v i r := by
    funext i r
    by_cases hr : r < K
    · simp [extendZero, hr]
    · simp [extendZero, hr, hK i r (not_lt.1 hr)]
  rw [e] at hv ⊢
  rw [turn_extendZero]
  exact ((isOrthPair_of_isOrthonormalPair hv).turn hT).isOrthonormalPair

/-- Turning back. -/
theorem turn_transpose_turn {M : Type*} [AddCommGroup M] [Module ℝ M] {T : Fin 2 → Fin 2 → ℝ}
    (hT : IsOrthPair T) (v : Fin 2 → M) : turn (fun i j => T j i) (turn T v) = v := by
  funext i
  show T 0 i • turn T v 0 + T 1 i • turn T v 1 = v i
  rw [combination_turn T v fun j => T j i]
  have h0 := hT.transpose i 0
  have h1 := hT.transpose i 1
  simp [dotProduct, Fin.sum_univ_two] at h0 h1 ⊢
  rw [h0, h1]
  fin_cases i <;> simp

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {l m : ℕ}

/-- The disc of `G` over `s` is the standard disc of the plane of `v`, tilted by `c`, with the
frame `b` over `x`. -/
def IsDiscAt (G : Set (GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l)) (s : ExtSimplex l)
    (v : Fin 2 → ℕ → ℝ) (c : Fin 2 → ℝ) (x : X) (b : Fin 2 → E x) : Prop :=
  IsOrthonormalPair v ∧ c 0 ^ 2 + c 1 ^ 2 ≤ 1 ∧ Orthonormal ℝ b ∧
    ∀ z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l, z.1.1.2.2 = s → (z ∈ G ↔
      ∃ w a : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 ∧ z = roundPoint E v c x b s w a)

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- A round point for turned data. -/
theorem roundPoint_turn {T : Fin 2 → Fin 2 → ℝ} (hT : IsOrthPair T) (v : Fin 2 → ℕ → ℝ)
    (c : Fin 2 → ℝ) (x : X) (b : Fin 2 → E x) (s : ExtSimplex l) (w a : Fin 2 → ℝ) :
    roundPoint E (turn T v) (turn T c) x (turn T b) s w a =
      roundPoint E v c x b s (w 0 • T 0 + w 1 • T 1) (a 0 • T 0 + a 1 • T 1) := by
  have hc : ∀ a : Fin 2 → ℝ, turn T c 0 * a 0 + turn T c 1 * a 1 =
      c 0 * (a 0 • T 0 + a 1 • T 1) 0 + c 1 * (a 0 • T 0 + a 1 • T 1) 1 := fun a => by
    simp [RoundDiscs.turn]
    ring
  have hd : ∀ w a : Fin 2 → ℝ, (w 0 • T 0 + w 1 • T 1) 0 * (a 0 • T 0 + a 1 • T 1) 0 +
      (w 0 • T 0 + w 1 • T 1) 1 * (a 0 • T 0 + a 1 • T 1) 1 = w 0 * a 0 + w 1 * a 1 := fun w a => by
    simpa [dotProduct, Fin.sum_univ_two] using hT.dot_combination w a
  simp only [roundPoint, combination_turn, hc, pow_two, hd]

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- An orthonormal pair of frames turned by one is orthonormal. -/
theorem orthonormal_turn {x : X} {b : Fin 2 → E x} (hb : Orthonormal ℝ b)
    {T : Fin 2 → Fin 2 → ℝ} (hT : IsOrthPair T) : Orthonormal ℝ (RoundDiscs.turn T b) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← hT i j]
  simp [RoundDiscs.turn, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.1 hb, hb.1, dotProduct, Fin.sum_univ_two]
  ring

namespace IsDiscAt

variable {G : Set (GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l)} {s : ExtSimplex l}
  {v v' : Fin 2 → ℕ → ℝ} {c c' : Fin 2 → ℝ} {x x' : X} {b : Fin 2 → E x} {b' : Fin 2 → E x'}

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- The points of the disc belong to it. -/
theorem mem (h : IsDiscAt G s v c x b) {w : Fin 2 → ℝ} (hw : w 0 ^ 2 + w 1 ^ 2 < 4)
    (a : Fin 2 → ℝ) : roundPoint E v c x b s w a ∈ G :=
  (h.2.2.2 _ rfl).2 ⟨w, a, hw, rfl⟩

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- All frames of a disc are over one point. -/
theorem point_eq (h : IsDiscAt G s v c x b) (h' : IsDiscAt G s v' c' x' b') : x = x' := by
  obtain ⟨w, a, -, e⟩ := (h'.2.2.2 _ rfl).1 (h.mem (w := 0) (by norm_num) 0)
  exact congrArg (fun z => z.2.proj) e

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- **The frame fixes the vectors and the tilt.** -/
theorem unique (h : IsDiscAt G s v c x b) (h' : IsDiscAt G s v' c' x b) : v = v' ∧ c = c' := by
  have key : ∀ j, v j = v' j ∧ c j = c' j := fun j => by
    obtain ⟨w, a, -, e⟩ := (h'.2.2.2 _ rfl).1 (h.mem (w := 0) (by norm_num) (Pi.single j 1))
    obtain ⟨e, eb⟩ := Prod.ext_iff.1 e
    obtain ⟨ep, eu⟩ := Prod.ext_iff.1 e
    have hb := (TotalSpace.mk_inj.1 eb :)
    have ha : a = Pi.single j 1 := funext fun i => by
      have := congrArg (inner ℝ (b i)) hb
      simp only [inner_add_right, inner_smul_right, orthonormal_iff_ite.1 h.2.2.1] at this
      fin_cases i <;> simpa using this.symm
    have e0 : (0 : ℕ → ℝ) = w 0 • v' 0 + w 1 • v' 1 := by
      simpa [roundPoint] using congrArg Prod.fst ep
    have hw : ∀ i, w i = 0 := fun i => by
      have h1 := finsum_mul_of_isOrthonormalPair h'.1
      obtain ⟨K, hK, hdot⟩ := h'.1
      have h2 : ∑ r ∈ Finset.range K, (w 0 * v' 0 r + w 1 * v' 1 r) * v' i r = 0 :=
        Finset.sum_eq_zero fun r _ => by
          have := congrFun e0 r
          simp at this
          rw [← this, zero_mul]
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hdot] at h2
      fin_cases i <;> simpa using h2
    obtain rfl : w = 0 := funext hw
    subst ha
    have hv := congrArg Prod.fst eu
    have hc := congrFun (congrArg Prod.snd eu) 0
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
      exact ⟨by simpa [roundPoint] using hv, by simpa [roundPoint] using hc⟩
  exact ⟨funext fun j => (key j).1, funext fun j => (key j).2⟩

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- **Turned data give the same disc.** -/
theorem turn (h : IsDiscAt G s v c x b) {T : Fin 2 → Fin 2 → ℝ} (hT : IsOrthPair T) :
    IsDiscAt G s (turn T v) (turn T c) x (turn T b) := by
  obtain ⟨hv, hc, hb, hiff⟩ := h
  have hnorm : ∀ w : Fin 2 → ℝ, (w 0 • T 0 + w 1 • T 1) 0 ^ 2 + (w 0 • T 0 + w 1 • T 1) 1 ^ 2 =
      w 0 ^ 2 + w 1 ^ 2 := fun w => by
    simpa [dotProduct, Fin.sum_univ_two, ← pow_two] using hT.dot_combination w w
  refine ⟨isOrthonormalPair_turn hv hT, ?_, ?_, fun z hz => (hiff z hz).trans ⟨?_, ?_⟩⟩
  · have h00 := hT.transpose 0 0
    have h01 := hT.transpose 0 1
    have h11 := hT.transpose 1 1
    simp [dotProduct, Fin.sum_univ_two] at h00 h01 h11
    refine le_of_eq_of_le ?_ hc
    simp [RoundDiscs.turn]
    linear_combination c 0 ^ 2 * h00 + 2 * c 0 * c 1 * h01 + c 1 ^ 2 * h11
  · exact orthonormal_turn hb hT
  · rintro ⟨w, a, hw, rfl⟩
    refine ⟨fun i => w ⬝ᵥ T i, fun i => a ⬝ᵥ T i, ?_, ?_⟩
    · have := hnorm fun i => w ⬝ᵥ T i
      simp only [hT.combination_transpose] at this
      linarith
    · rw [roundPoint_turn hT]
      simp only [hT.combination_transpose]
  · rintro ⟨w, a, hw, rfl⟩
    exact ⟨_, _, (hnorm w).symm ▸ hw, roundPoint_turn hT v c x b s w a⟩

end IsDiscAt

/-- The fibres are planes. -/
theorem finrank_fibre (x : X) : Module.finrank ℝ (E x) = 2 := by
  rw [((trivializationAt (EuclideanSpace ℝ (Fin 2)) E x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin 2)) E x)).toLinearEquiv.finrank_eq]
  simp

/-- An orthonormal pair of a fibre spans it. -/
theorem combination_inner {x : X} {b : Fin 2 → E x} (hb : Orthonormal ℝ b) (e : E x) :
    inner ℝ (b 0) e • b 0 + inner ℝ (b 1) e • b 1 = e := by
  have hs : ⊤ ≤ Submodule.span ℝ (range b) :=
    (hb.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [finrank_fibre])).ge
  simpa [Fin.sum_univ_two] using (OrthonormalBasis.mk hb hs).sum_repr' e

/-- Every frame of the point of a disc gives it. -/
theorem IsDiscAt.exists_change {G : Set (GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l)}
    {s : ExtSimplex l} {v : Fin 2 → ℕ → ℝ} {c : Fin 2 → ℝ} {x : X} {b b' : Fin 2 → E x}
    (h : IsDiscAt G s v c x b) (hb' : Orthonormal ℝ b') :
    ∃ T, IsOrthPair T ∧ RoundDiscs.turn T b = b' ∧
      IsDiscAt G s (RoundDiscs.turn T v) (RoundDiscs.turn T c) x b' := by
  let T : Fin 2 → Fin 2 → ℝ := fun j i => inner ℝ (b i) (b' j)
  have e : RoundDiscs.turn T b = b' := funext fun j => combination_inner h.2.2.1 (b' j)
  have hT : IsOrthPair T := fun i j => by
    refine Eq.trans ?_ (orthonormal_iff_ite.1 hb' i j)
    conv_rhs => rw [← e]
    simp [RoundDiscs.turn, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.1 h.2.2.1, h.2.2.1.1, dotProduct, Fin.sum_univ_two]
    ring
  exact ⟨T, hT, e, e ▸ h.turn hT⟩

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- The data of a pulled back family are those of the family. -/
theorem isDiscAt_preimage {G : Set (GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l)}
    (f : Fin (m + 1) → Fin (l + 1)) {s : ExtSimplex m} {v : Fin 2 → ℕ → ℝ} {c : Fin 2 → ℝ}
    {x : X} {b : Fin 2 → E x} :
    IsDiscAt (GraphInf.map f ⁻¹' G) s v c x b ↔ IsDiscAt G (ExtSimplex.map f s) v c x b := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · obtain ⟨⟨⟨y, t, s'⟩, u⟩, e⟩ := z
    obtain rfl : s' = ExtSimplex.map f s := hz
    refine (h (((y, t, s), u), e) rfl).trans (exists₂_congr fun w a => and_congr_right fun _ =>
      ⟨fun q => congrArg (GraphInf.map f) q, fun q => ?_⟩)
    exact Prod.ext (Prod.ext (Prod.ext (congrArg (·.1.1.1) q)
      (Prod.ext (congrArg (·.1.1.2.1) q) rfl)) (congrArg (·.1.2) q)) (congrArg (·.2) q)
  · subst hz
    refine (h (GraphInf.map f z) rfl).trans (exists₂_congr fun w a => and_congr_right fun _ =>
      ⟨fun q => ?_, fun q => congrArg (GraphInf.map f) q⟩)
    obtain ⟨⟨⟨y, t, s'⟩, u⟩, e⟩ := z
    exact Prod.ext (Prod.ext (Prod.ext (congrArg (·.1.1.1) q)
      (Prod.ext (congrArg (·.1.1.2.1) q) rfl)) (congrArg (·.1.2) q)) (congrArg (·.2) q)

/-- Families of round discs with the same data are equal. -/
theorem eq_of_isDiscAt {k : Fin 2 → ℕ}
    {p q : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l}
    (hp : IsRoundDiscFamily E p.1.1 (p.1.2 0)) (hq : IsRoundDiscFamily E q.1.1 (q.1.2 0))
    (h : ∀ s, ∃ v c x b, IsDiscAt (p.1.2 0) s v c x b ∧ IsDiscAt (q.1.2 0) s v c x b) : p = q := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.ext (funext fun j => funext fun s => ?_)
    (funext fun j => funext fun s => ?_)) (funext fun β => Set.ext fun z => ?_))
  · exact (hp.1 i j s).1.trans (hq.1 i j s).1.symm
  · exact (hp.1 i j s).2.trans (hq.1 i j s).2.symm
  · obtain rfl : β = 0 := Subsingleton.elim _ _
    obtain ⟨v, c, x, b, h₁, h₂⟩ := h z.1.1.2.2
    exact (h₁.2.2.2 z rfl).trans (h₂.2.2.2 z rfl).symm

end CobordismProgram.RoundDiscs

end
