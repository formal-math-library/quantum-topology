/-
The coloured HOMFLY-PT invariant at ranks with fewer letters than the colours have rows.
-/
import Canon.Lemmas.Hecke.Seminormal.MarkovFamily
import Canon.Lemmas.LMOV.Assembly.ColouredUnique
import Canon.Lemmas.QuantumInvariant.TypeACabling.VectorCharacter

/-!
# Colours with more rows than letters

The idempotent of a diagram with more than `N` rows acts by zero on the tensor powers of the vector
module of `gl_N`, as its trace is a Schur polynomial of `N` variables. So the value at `a = q ^ N`
of a word with such a colour is zero.

## Main results

* `Checks.ManyRows.value_eq_zero`: the values of a word.
* `Checks.ManyRows.hasValueAtRank_zero`: the coloured invariant at these ranks.
-/

noncomputable section

namespace Checks.ManyRows

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram QuantumInvariant JacobiTrudi
open QuantumInvariant.IsLinkValue
open LMOV.Configuration LMOV.Congruence
open LMOV.Cable (rankParam natWord natLab colouredBundled colourAt)
open QuantumGroup.CartanDatum (typeA isFiniteType_typeA)
open scoped Manifold

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} (t : Kˣ)
  (hybe : siteOp (n := 3) 0 (vectorCrossing t (n := n)) *
      siteOp (n := 3) 1 (vectorCrossing t) * siteOp (n := 3) 0 (vectorCrossing t) =
    siteOp (n := 3) 1 (vectorCrossing t) * siteOp (n := 3) 0 (vectorCrossing t) *
      siteOp (n := 3) 1 (vectorCrossing t))

/-- The diagonal matrix unit of a tableau with more rows than letters acts by zero. -/
theorem vectorAct_matUnit_eq_zero (ht : Admissible (hS t n * hS t n)) {m : ℕ} (U : Std m)
    (hU : n + 1 < U.shape.colLen 0) : vectorAct t hybe m (matUnit ht U U) = 0 := by
  set Z := vectorAct t hybe m (matUnit ht U U)
  have hZ : Z * Z = Z := by
    rw [← map_mul, matUnit_mul_matUnit ht rfl rfl, if_pos rfl]
  have htr : Matrix.trace Z = 0 := by
    have h := vectorWeightTrace_matUnit t hybe (fun _ => (1 : K)) ht U le_rfl
    rw [jtDet_completeHom_eq_zero _ _ (fun i => ?_) hU] at h
    · rw [vectorWeightTrace, wordWeightTrace_apply] at h
      simpa [Matrix.trace] using h
    · exact (YoungDiagram.mem_iff_lt_rowLen (μ := U.shape) (j := 0)).1
        (YoungDiagram.mem_iff_lt_colLen.2 i.isLt)
  have h0 : Matrix.toLin' Z = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero
    (by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hZ])
    (by rw [Matrix.trace_toLin'_eq, htr])
  exact Matrix.toLin'.injective (by rw [h0, map_zero])

include hybe in
/-- For a parameter `u = s * s` there are operators on words that send the idempotents of diagrams
with too many rows to zero, and the Markov trace at `v = s ^ (-(n + 1))` is a trace of them. -/
theorem exists_operators {u : Kˣ} (hu : u = hS t n * hS t n) (hs : ¬ IsOfFinOrder (hS t n))
    (ht : Admissible u) {δ p : K}
    (hδ : δ * (((hS t n : Kˣ) : K) - (((hS t n)⁻¹ : Kˣ) : K)) =
      ((hS t n ^ ((n + 1 : ℕ) : ℤ) : Kˣ) : K) - ((hS t n ^ (-((n + 1 : ℕ) : ℤ)) : Kˣ) : K))
    (hp : δ * p = ((hS t n ^ (((n + 1 : ℕ) : ℤ) + 1) : Kˣ) : K)) :
    ∃ act : ∀ m, HeckeAlgebraB K ((u : K) - 1) u m →ₐ[K]
        Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) K,
      (∀ m x, act m x = 0 → markovFamily u δ p m x = 0) ∧
      (∀ N o l (_ : o + l ≤ N) (e : HeckeAlgebraB K ((u : K) - 1) u l), act l e = 0 →
        act N (slot _ _ N o e) = 0) ∧
      ∀ m (U : Std m), n + 1 < U.shape.colLen 0 → act m (matUnit ht U U) = 0 := by
  subst hu
  refine ⟨fun m => vectorAct t hybe m, fun m x hx => ?_, fun N o l h e he => ?_,
    fun m U hU => vectorAct_matUnit_eq_zero t hybe ht U hU⟩
  · have hrow : rowValue (markovFamily (hS t n * hS t n) δ p) ht =
        completeHom fun a : Fin (n + 1) =>
          ((hS t n ^ (2 * (a : ℤ) + 1 - ((n + 1 : ℕ) : ℤ)) : Kˣ) : K) := by
      have key : ∀ {u : Kˣ} (_ : hS t n ^ 2 = u) (h : Admissible u),
          rowValue (markovFamily u δ p) h = completeHom fun a : Fin (n + 1) =>
            ((hS t n ^ (2 * (a : ℤ) + 1 - ((n + 1 : ℕ) : ℤ)) : Kˣ) : K) := by
        rintro _ rfl h
        exact rowValue_markovFamily (hS t n) hs h (n + 1) δ p hδ hp
      exact key (pow_two _) ht
    have hw := rowValue_vectorWeightTrace t hybe
      (fun a : Fin (n + 1) => ((hS t n ^ (2 * (a : ℤ) + 1 - ((n + 1 : ℕ) : ℤ)) : Kˣ) : K)) ht
    classical
    rw [(isTraceFamily_markovFamily δ p).apply_eq_sum_blockTrace ht, hrow, ← funext hw,
      ← (isTraceFamily_vectorWeightTrace t hybe _).apply_eq_sum_blockTrace ht]
    rw [vectorWeightTrace, wordWeightTrace_apply]
    exact Finset.sum_eq_zero fun g _ => by rw [hx, Matrix.zero_apply, zero_smul]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [slot_of_le _ _ h]
    refine (heckeAct_incl _ _ hybe _ _).trans ?_
    rw [heckeAct_shift, he]
    ext f g
    simp [juxtOp]

omit [CharZero K] in
/-- The value of a circle and of a curl at `v = s ^ (-N)`. -/
theorem circleValue_mul_of_eq_inv_pow {s v : Kˣ} {N : ℕ} (hN : N ≠ 0)
    (hs : ¬ IsOfFinOrder s) (hv : v = (s ^ N)⁻¹) :
    Homfly.circleValue v s * ((s : K) - ((s⁻¹ : Kˣ) : K)) =
        ((s ^ (N : ℤ) : Kˣ) : K) - ((s ^ (-(N : ℤ)) : Kˣ) : K) ∧
      Homfly.circleValue v s * Homfly.heckeParam v s = ((s ^ ((N : ℤ) + 1) : Kˣ) : K) := by
  have hne : ∀ k : ℕ, k ≠ 0 → (s : K) ^ k ≠ 1 := fun k hk h =>
    hs (isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero hk, Units.ext (by simpa using h)⟩)
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have hz : (s : K) - (s : K)⁻¹ ≠ 0 := fun h => hne 2 two_ne_zero (by
    rw [sq]
    nth_rewrite 2 [sub_eq_zero.1 h]
    exact mul_inv_cancel₀ hs0)
  have hw : 1 - (v : K) ^ 2 ≠ 0 := fun h => hne (N * 2) (by omega) (by
    rwa [hv, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow, sub_eq_zero,
      eq_comm, inv_eq_one, ← pow_mul] at h)
  have e : ((s ^ (N : ℤ) : Kˣ) : K) = (v : K)⁻¹ := by
    rw [hv, Units.val_inv_eq_inv_val, inv_inv, zpow_natCast]
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  constructor
  · rw [Homfly.circleValue, Units.val_inv_eq_inv_val, div_mul_cancel₀ _ hz, zpow_neg,
      Units.val_inv_eq_inv_val, e, inv_inv]
  · rw [zpow_add_one, Units.val_mul, e, Homfly.circleValue, Homfly.heckeParam]
    have h2 : (s : K) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hne 2 two_ne_zero)
    field_simp

/-- **The value of a word with a colour of too many rows is zero**, at the parameters of the vector
module. -/
theorem value_eq_zero (ht : Transcendental ℤ (t : K)) (B : Bundled) {S : Finset ℕ}
    (col : ℕ → YoungDiagram) (hcol : ∀ c, (col c).card = B.size c) {p₀ : ℕ} (hp : p₀ < B.k)
    (hS : B.lab p₀ ∈ S) (hrow : n + 1 < (col (B.lab p₀)).colLen 0)
    (hadm : Admissible (QuantumInvariant.hS t n ^ 2)) :
    B.value (QuantumInvariant.hS t n)
      (Homfly.circleValue (hV t n) (QuantumInvariant.hS t n))
      (Homfly.heckeParam (hV t n) (QuantumInvariant.hS t n)) (B.strands S)
      (fun c => shapeIdem hadm (B.size c) (col c)) S = 0 := by
  classical
  have ht0 := not_isOfFinOrder_of_transcendental t ht
  obtain ⟨ρ, hE, hF, hK⟩ := exists_chain_generators (n := n) (t ^ (typeA n).index)
    (pow_index_sub_inv_ne_zero (typeA n) t (isFiniteType_typeA n) ht0)
  have hybe := vectorCrossing_yangBaxter t ρ ht0 hE hF hK
  have hs : Transcendental ℤ ((QuantumInvariant.hS t n : Kˣ) : K) := by
    rw [QuantumInvariant.hS, Units.val_pow_eq_pow_val]
    exact ht.pow n.succ_pos
  have hs0 := not_isOfFinOrder_of_transcendental _ hs
  obtain ⟨hδ, hp'⟩ := circleValue_mul_of_eq_inv_pow n.succ_ne_zero hs0
    (v := hV t n) (by rw [hV, QuantumInvariant.hS, ← pow_mul, sq])
  obtain ⟨act, hzero, hslot, hunit⟩ := exists_operators t hybe (pow_two _) hs0 hadm hδ hp'
  rw [Bundled.value, ← markovFamily_apply]
  refine hzero _ _ ?_
  rw [map_mul]
  have hfirst : ∃ p, p < B.k ∧ B.lab p = B.lab p₀ := ⟨p₀, hp, rfl⟩
  obtain ⟨hq, hql⟩ := Nat.find_spec hfirst
  set q := Nat.find hfirst
  have h0 : act _ (B.decoProd (QuantumInvariant.hS t n) (B.strands S) S
      fun c => shapeIdem hadm (B.size c) (col c)) = 0 := by
    rw [Bundled.decoProd, map_list_prod]
    refine List.prod_eq_zero (List.mem_map.2 ⟨_, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩, ?_⟩)
    rw [if_pos ⟨hql ▸ hS, fun r hr e => Nat.find_min hfirst hr ⟨hr.trans hq, e.trans hql⟩⟩]
    refine hslot _ _ _ (Bundled.offset_add_size_le le_rfl hq (hql ▸ hS)) _ ?_
    obtain ⟨U, hU, e⟩ := exists_shapeIdem_eq hadm (hcol (B.lab q))
    rw [e]
    exact hunit _ U (by rw [hU, hql]; exact hrow)
  rw [h0, zero_mul]

/-- **At a rank `N` less than the number of rows of a colour the coloured invariant is `0`.** -/
theorem hasValueAtRank_zero {k : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {W : (Fin k → YoungDiagram) → Homfly.AQField} (hW : Homfly.IsColouredHomfly L W)
    {A : Fin k → YoungDiagram} {c : Fin k} (hA : n + 1 < (A c).colLen 0) :
    Homfly.HasValueAtRank (n + 1) (W A) 0 := by
  obtain ⟨m, w, e, hfc⟩ := Knot.IntFramedLink.exists_isFramedClosure ⟨L.toSphere, fun _ => 0⟩
  obtain ⟨lab, hlab, he, hsurj, hcyc⟩ := LMOV.Cable.exists_labels hfc
  have htr : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (rankParam : RatFunc ℚ) :=
    Homfly.SymColour.transcendental_t.1
  have ht : Admissible ((hS rankParam n : (RatFunc ℚ)ˣ) ^ 2) :=
    pow_two (hS rankParam n : (RatFunc ℚ)ˣ) ▸ (Homfly.admissible_and_injective_eval₂
      ((Homfly.transcendental_int_unit_pow htr).1 (n + 1) n.succ_pos)).1
  rw [LMOV.Assembly.isColouredHomfly_eq hW
    (LMOV.Cable.isColouredHomfly_colouredValue hfc hlab he hsurj hcyc)]
  refine LMOV.Cable.hasValueAtRank_of_specialises ?_
  obtain ⟨x, rfl⟩ := hsurj c
  have hc : colourAt A (natLab lab x) = A (lab x) := by
    rw [LMOV.Cable.natLab_val lab x, LMOV.Cable.colourAt_val]
  exact (congrArg (Homfly.SymColour.Specialises _ _) (value_eq_zero rankParam htr
    (colouredBundled m (natWord w) (natLab lab) A) (colourAt A) (fun _ => rfl) x.isLt
    (Finset.mem_image_of_mem _ (Finset.mem_range.2 x.isLt)) (hc ▸ hA) ht)).mp
      (LMOV.Cable.specialises_colouredValue m _ _ A n ht)

end Checks.ManyRows
