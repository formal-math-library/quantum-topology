/-
The surgery sum at an odd level vanishes on a sublink of even parities and twice odd form.
-/
import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Bridge.Proofs.WRT.Values
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.WRTValue
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadedKauffman
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadingHom
import Canon.Other.Proofs.Lemmas.Skein.Threading.SignTransparency
import Canon.Other.Proofs.Lemmas.Skein.Slide.KirbyValue

/-!
# The surgery sum at an odd level and a sublink

Let `A` be a primitive `4k`-th root of unity, `k` odd.  Threading `T_k` carries the bracket at
`ε = A ^ (k ^ 2)`, a square root of `-1`, to the bracket at `A`; so `T_k` on the components of a
set `s` alone has the value `2 ^ |s| ε ^ Q`, where `Q` is the value of the linking form on `s`.
Modulo the colour `k - 1` the factor `T_k` multiplies the Kirby colour by `2`.  If every
component links `s` evenly and `Q` is twice an odd number, the surgery sum is therefore its own
negative, hence zero.  So the invariant of a rational homology sphere is zero at an odd level as
soon as some class `t` with `2 t = 0` has linking `1/2` with itself.

## Main results

* `ConjectureProofs.GPPV.threadValue_chebyshev_set`: the value of `T_k` on a set of components.
* `ConjectureProofs.GPPV.threadValue_kirby_eq_zero`: the vanishing in space.
* `ConjectureProofs.GPPV.colouredSum_eq_zero`: the vanishing of the sum of a diagram.
* `ConjectureProofs.GPPV.value_eq_zero`: the vanishing of the invariant.
-/

noncomputable section

open Function Polynomial Metric
open scoped Manifold ContDiff Matrix

namespace ConjectureProofs.GPPV

open Canon Canon.Skein Canon.Skein.SpaceBracket Canon.Skein.WritheForm
open SkeinModule (threadEach IsThreading isThreading_iff_eq_threadEach)

/-- At a square root of `-1` parallel copies have the value given by the form of the linking
matrix. -/
theorem threadValue_X_pow_sq_neg_one {ι : ℂˣ} (hι : (ι : ℂ) ^ 2 = -1) (F : SpatialFramedLink)
    (m : Fin F.toFramedLink.numComponents → ℕ) :
    threadValue ι F.toFramedLink (fun c => X ^ m c) =
      2 ^ (∑ c, m c) * (ι : ℂ) ^ ∑ c, ∑ d, (m c : ℤ) * m d * F.linkingMatrix c d := by
  rw [← spaceBracket_threadEach,
    SkeinModule.threadEach_X_pow (F.toFramedLink.isParallelCopies_parallel m), spaceBracket_mk]
  have hI := F.spaceBracket_parallel_unitI m (F.toFramedLink.isParallelCopies_parallel m)
  rw [spaceBracket_mk] at hI
  have hval : (unitI : ℂ) = Complex.I := rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (ι : ℂ) ^ 2 = Complex.I ^ 2 by rw [hι, Complex.I_sq])
    with h | h
  · obtain rfl : ι = unitI := Units.ext (h.trans hval.symm)
    rw [hI, hval]
    rfl
  · obtain rfl : ι = Units.map (starRingEnd ℂ : ℂ →* ℂ) unitI := Units.ext (by
      rw [h, Units.coe_map]
      exact Complex.conj_I.symm)
    rw [linkValue_map, hI, map_mul, map_pow, map_zpow₀, Units.coe_map, map_ofNat, hval]
    rfl

variable {A : ℂˣ} {k : ℕ}

/-- The number `A ^ (k ^ 2)` squares to `-1`, and `A ^ (2 k)` is `-1`. -/
theorem pow_facts (hk : Odd k) (hA : IsPrimitiveRoot (A : ℂ) (4 * k)) :
    IsPrimitiveRoot ((A : ℂ) ^ 4) k ∧ (A : ℂ) ^ (2 * k) = -1 ∧
      ((A ^ k ^ 2 : ℂˣ) : ℂ) ^ 2 = -1 := by
  have h0 := hk.pos
  have h2 : (A : ℂ) ^ (2 * k) = -1 :=
    (hA.pow (by omega) (show 4 * k = 2 * k * 2 by ring)).eq_neg_one_of_two_right
  refine ⟨hA.pow (by omega) rfl, h2, ?_⟩
  rw [Units.val_pow_eq_pow_val, ← pow_mul, show k ^ 2 * 2 = 2 * k * k by ring, pow_mul, h2,
    hk.neg_one_pow]

/-- Threaded with `T_k` on all components a link has its bracket at `A ^ (k ^ 2)`. -/
theorem threadValue_chebyshev_all (hk : Odd k) (hA : IsPrimitiveRoot (A : ℂ) (4 * k))
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    threadValue A K (fun _ => Chebyshev.C ℂ (k : ℤ)) = linkValue (A ^ k ^ 2) K := by
  obtain ⟨h4, -, -⟩ := pow_facts hk hA
  obtain ⟨Ch, hCh⟩ := SkeinModule.exists_linearMap_isThreading (o := standardOrientation 3) hk.pos
    h4 fun L LA LB x xA xB => SkeinModule.threaded_kauffmanTriple hk.pos h4 L LA LB x xA xB
  set e₀ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := FramedLink.emptyLink _ _
  have hK : SkeinModule.mk (standardOrientation 3) ℂ (A ^ k ^ 2) K =
      linkValue (A ^ k ^ 2) K • SkeinModule.mk (standardOrientation 3) ℂ (A ^ k ^ 2) e₀ :=
    sub_eq_zero.1 (eq_zero_of_spaceBracket_eq_zero (by
      rw [map_sub, map_smul, spaceBracket_empty, spaceBracket_mk, smul_eq_mul, mul_one, sub_self]))
  have : IsEmpty (Fin e₀.numComponents) := Fin.isEmpty'
  have hempty : Ch (SkeinModule.mk _ ℂ (A ^ k ^ 2) e₀) = SkeinModule.mk _ ℂ A e₀ :=
    (hCh e₀).unique (SkeinModule.isThreading_of_numComponents_eq_zero rfl)
  rw [← spaceBracket_threadEach, ← isThreading_iff_eq_threadEach.1 (hCh K), hK, map_smul, hempty,
    map_smul, spaceBracket_empty, smul_eq_mul, mul_one]

open Classical in
/-- `T_k` on the components of a set alone has the value `2 ^ |s| ε ^ Q`. -/
theorem threadValue_chebyshev_set (hk : Odd k) (hA : IsPrimitiveRoot (A : ℂ) (4 * k))
    (F : SpatialFramedLink) (s : Finset (Fin F.toFramedLink.numComponents)) :
    threadValue A F.toFramedLink (fun c => if c ∈ s then Chebyshev.C ℂ (k : ℤ) else 1) =
      2 ^ s.card * ((A ^ k ^ 2 : ℂˣ) : ℂ) ^ ∑ c ∈ s, ∑ d ∈ s, F.linkingMatrix c d := by
  let ι : Fin s.card ↪ Fin F.toFramedLink.numComponents :=
    s.equivFin.symm.toEmbedding.trans (Embedding.subtype _)
  have hmem : ∀ c, c ∈ Set.range ι ↔ c ∈ s := fun c =>
    ⟨fun ⟨a, ha⟩ => ha ▸ (s.equivFin.symm a).2, fun h => ⟨s.equivFin ⟨c, h⟩, by simp [ι]⟩⟩
  have hsub : ∀ (B : ℂˣ) (T : ℂ[X]),
      threadValue B F.toFramedLink (fun c => if c ∈ s then T else 1) =
        threadValue B (F.toFramedLink.sublink ι) fun _ => T := fun B T => by
    rw [threadValue_sublink B _ ι _ fun c hc => if_neg fun h => hc ((hmem c).2 h)]
    exact congrArg (threadValue B _) (funext fun a => if_pos ((hmem _).1 ⟨a, rfl⟩))
  rw [hsub, threadValue_chebyshev_all hk hA, ← threadValue_X, ← hsub,
    show (fun c => if c ∈ s then (X : ℂ[X]) else 1) = fun c => X ^ (if c ∈ s then 1 else 0) from
      funext fun c => by split_ifs <;> simp,
    threadValue_X_pow_sq_neg_one (pow_facts hk hA).2.2]
  congr 2
  · rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.card_eq_sum_ones]
  · symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ s) (fun c hc => ?_) fun c hc => ?_
    · simp [(Finset.mem_sdiff.1 hc).2]
    · rw [← Finset.sum_subset (Finset.subset_univ s) fun d _ hd => by simp [hd]]
      exact Finset.sum_congr rfl fun d hd => by simp [hc, hd]

/-- The weights of the Kirby colour at an odd level change sign under the reflection. -/
theorem bracketEval_unknotColourValue_reflect (hk : Odd k)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * k))
    (hreg : ((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ) ≠ 0) {c : ℕ} (hc : c < k - 1) :
    bracketEval A (unknotColourValue (k - 2 - c)) =
      (-1) ^ k * bracketEval A (unknotColourValue c) := by
  refine mul_left_cancel₀ hreg ?_
  set w : ℕ → ℂ := fun c => bracketEval A (unknotColourValue c) with hw
  have hval : ∀ m : ℕ, (((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) * w m =
      (-1 : ℂ) ^ m * ((A : ℂ) ^ (2 * m + 2) - ((A : ℂ) ^ (2 * m + 2))⁻¹) := fun m => by
    have := ProductToSum.mul_eval_chebyshevS A (m : ℤ)
    simp only [hw, bracketEval_unknotColourValue, Units.val_zpow_eq_zpow_val] at this ⊢
    rw [this, zpow_neg, show (2 * (m : ℤ) + 2) = ((2 * m + 2 : ℕ) : ℤ) by push_cast; ring]
    simp only [zpow_natCast, Units.val_neg, Units.val_one]
  show _ * w _ = _ * (_ * w _)
  rw [mul_left_comm, hval, hval]
  have hpow : (A : ℂ) ^ (2 * (k - 2 - c) + 2) * (A : ℂ) ^ (2 * c + 2) = -1 := by
    rw [← pow_add, show 2 * (k - 2 - c) + 2 + (2 * c + 2) = 2 * k by omega,
      (pow_facts hk hA).2.1]
  rw [eq_neg_of_add_eq_zero_left (a := (A : ℂ) ^ (2 * (k - 2 - c) + 2))
    (b := ((A : ℂ) ^ (2 * c + 2))⁻¹) (by
      refine mul_right_cancel₀ (pow_ne_zero (2 * c + 2) A.ne_zero) ?_
      rw [add_mul, zero_mul, inv_mul_cancel₀ (pow_ne_zero _ A.ne_zero), hpow]
      ring), inv_neg, inv_inv]
  have hs : (-1 : ℂ) ^ (k - 2 - c) = (-1) ^ k * (-1) ^ c := by
    rw [← pow_add, show k + c = k - 2 - c + 2 * (c + 1) by omega, pow_add, pow_mul]
    norm_num
  rw [hs]
  ring

open Classical in
/-- **The vanishing in space.**  If every component links `s` evenly and the form of `s` is twice
an odd number, the bracket threaded with the Kirby colour of level `k` is zero. -/
theorem threadValue_kirby_eq_zero (hk : Odd k) (hk3 : 3 ≤ k)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * k)) (F : SpatialFramedLink)
    (s : Finset (Fin F.toFramedLink.numComponents))
    (heven : ∀ c, Even (∑ d ∈ s, F.linkingMatrix c d))
    {j : ℤ} (hQ : ∑ c ∈ s, ∑ d ∈ s, F.linkingMatrix c d = 2 * j) (hj : Odd j) :
    threadValue A F.toFramedLink (fun _ => ∑ i : Fin (k - 1),
      bracketEval A (unknotColourValue i) •
        Chebyshev.S ℂ ((i : ℕ) : ℤ)) = 0 := by
  obtain ⟨-, hA2, hε⟩ := pow_facts hk hA
  have hA4 : A ^ (4 * k) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one])
  have hreg : ((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ) ≠ 0 := fun h => by
    refine hA.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by omega) ?_
    simp [zpow_neg, zpow_ofNat] at h
    field_simp at h
    linear_combination h
  set Ω : ℂ[X] := ∑ i : Fin (k - 1),
    bracketEval A (unknotColourValue i) •
      Chebyshev.S ℂ ((i : ℕ) : ℤ) with hΩ
  have hΩr : Ω = ∑ c ∈ Finset.range (k - 1),
      bracketEval A (unknotColourValue c) •
        Chebyshev.S ℂ (c : ℤ) := by
    rw [hΩ, Finset.sum_range]
  have hdvd : Chebyshev.S ℂ ((k : ℤ) - 1) ∣ Chebyshev.C ℂ (k : ℤ) * Ω - (2 : ℂ) • Ω := by
    have := dvd_chebyshevC_mul_colourSum_sub k
      (fun c => bracketEval A (unknotColourValue c)) fun c hc =>
      bracketEval_unknotColourValue_reflect hk hA hreg hc
    rwa [← hΩr, show (-2 * (-1) ^ k : ℂ) = 2 by rw [hk.neg_one_pow]; norm_num] at this
  obtain ⟨τ, hτ⟩ := F.exists_threadValue_chebyshev_mul_set hA2 s
  have hsign : ∀ c, C ((-1 : ℂ) ^ (∑ i ∈ s, F.linkingMatrix c i)) * X = (X : ℂ[X]) := fun c => by
    rw [(heven c).neg_one_zpow, map_one, one_mul]
  -- the constant of the set
  have hone := threadValue_one A F.toFramedLink
  have hτ1 : τ = 2 ^ s.card * (-1) := by
    have h := hτ fun _ => 1
    simp only [mul_one, one_comp] at h
    rw [hone, mul_one, threadValue_chebyshev_set hk hA, hQ] at h
    rw [← h, zpow_mul, show (((A ^ k ^ 2 : ℂˣ) : ℂ)) ^ (2 : ℤ) = -1 from
      (zpow_natCast _ 2).trans hε, hj.neg_one_zpow]
  have key : (∏ c, if c ∈ s then (2 : ℂ) else 1) * threadValue A F.toFramedLink (fun _ => Ω) =
      τ * threadValue A F.toFramedLink (fun _ => Ω) := by
    rw [← threadValue_smul]
    refine (threadValue_eq_of_dvd_sub (r := k) (by omega) hA4 (sub_ne_zero.1 hreg) _
      fun c => ?_).trans ((hτ fun _ => Ω).trans ?_)
    · by_cases hc : c ∈ s
      · simpa [hc] using dvd_sub_comm.1 hdvd
      · simp [hc]
    · refine congrArg (τ * threadValue A F.toFramedLink ·) (funext fun c => ?_)
      show Ω.comp _ = Ω
      rw [hsign c, comp_X]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hτ1] at key
  have h2 : (2 * 2 ^ s.card : ℂ) * threadValue A F.toFramedLink (fun _ => Ω) = 0 := by
    linear_combination key
  exact (mul_eq_zero.1 h2).resolve_left (by simp)

/-- The set of the odd entries of a vector `w` whose image under a symmetric matrix `B` is even
links every index evenly, and has the value of `w` modulo four. -/
theorem exists_parity_set {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℤ}
    (hB : B.IsSymm) {w : ι → ℤ} (hw : ∀ c, Even ((B *ᵥ w) c)) :
    ∃ s : Finset ι, (∀ c, Even (∑ d ∈ s, B c d)) ∧
      (4 : ℤ) ∣ (∑ c ∈ s, ∑ d ∈ s, B c d) - w ⬝ᵥ B *ᵥ w := by
  classical
  set s := Finset.univ.filter fun c => Odd (w c)
  set x : ι → ℤ := fun c => if c ∈ s then 1 else 0
  have hx : ∀ c, ∃ v, x c = w c + 2 * v := fun c => by
    by_cases h : Odd (w c)
    · obtain ⟨v, hv⟩ := h
      refine ⟨-v, ?_⟩
      simp only [x, s, Finset.mem_filter, Finset.mem_univ, true_and, if_pos (show Odd (w c) from
        ⟨v, hv⟩), hv]
      ring
    · obtain ⟨v, hv⟩ := Int.not_odd_iff_even.1 h
      refine ⟨-v, ?_⟩
      simp only [x, s, Finset.mem_filter, Finset.mem_univ, true_and, if_neg h, hv]
      ring
  choose v hv using hx
  have hxv : x = w + (2 : ℤ) • v := funext hv
  have hrow : ∀ c, ∑ d ∈ s, B c d = (B *ᵥ x) c := fun c => by
    simp [Matrix.mulVec, dotProduct, x]
  have hBx : B *ᵥ x = B *ᵥ w + (2 : ℤ) • B *ᵥ v := by
    rw [hxv, Matrix.mulVec_add, Matrix.mulVec_smul]
  refine ⟨s, fun c => ?_, ?_⟩
  · rw [hrow, hBx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (hw c).add (even_two_mul _)
  · have hQ : ∑ c ∈ s, ∑ d ∈ s, B c d = x ⬝ᵥ B *ᵥ x := by
      simp only [hrow]
      simp [dotProduct, x]
    have hsym : w ⬝ᵥ B *ᵥ v = v ⬝ᵥ B *ᵥ w := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.eq, dotProduct_comm]
    refine ⟨v ⬝ᵥ B *ᵥ w + v ⬝ᵥ B *ᵥ v, ?_⟩
    rw [hQ, hBx, hxv, dotProduct_add, dotProduct_smul, add_dotProduct, add_dotProduct,
      smul_dotProduct, smul_dotProduct, hsym]
    simp only [smul_eq_mul]
    ring

/-- **The vanishing of the surgery sum of a diagram.**  At an odd level the sum is zero if the
linking matrix takes an integer vector to an even one and has a value on it that is two modulo
four. -/
theorem colouredSum_eq_zero (hk : Odd k) (hk3 : 3 ≤ k) (hA : IsPrimitiveRoot (A : ℂ) (4 * k))
    {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {P : Diagram.PD} {o : P.Orientation} {f : P.Component → ℤ}
    (hP : P.IsFramedDiagramOfSphere o f L) {w : Fin n → ℤ}
    (hw : ∀ c, Even ((L.toLink.linkingMatrix L.framing *ᵥ w) c))
    (hQ : (4 : ℤ) ∣ w ⬝ᵥ L.toLink.linkingMatrix L.framing *ᵥ w - 2) :
    WRT.colouredSum A (Finset.range (k - 1)) P o f = 0 := by
  classical
  obtain ⟨F, e, D, hiso, hfr, hD, hsum, -, -⟩ := WRT.exists_colouredSum_and_inertia_eq hP
  rw [hsum, hD.bracketEval_kirbyBracket_eq]
  obtain ⟨e', P', hP', hA'⟩ :=
    Knot.IntFramedLink.IsotopicB.exists_linkingMatrix_eq_mul_mul_transpose
    (Kirby.isotopicB_numbering (Knot.IntFramedLink.isotopicB_of_toLink (L := L)
      (L' := (Knot.IntFramedLink.ofPeriodOne F e).toSphere) hiso hfr) (Equiv.refl _))
  rw [Knot.IntFramedLink.linkingMatrix_toSphere_ofPeriodOne, Equiv.coe_refl,
    Matrix.submatrix_id_id] at hA'
  set B := L.toLink.linkingMatrix L.framing
  have hPT : IsUnit P'ᵀ.det := by rwa [Matrix.det_transpose]
  let w' : Fin F.numComponents → ℤ := P'ᵀ⁻¹ *ᵥ (w ∘ e')
  have hB : F.linkingMatrix *ᵥ w' = P' *ᵥ ((B *ᵥ w) ∘ e') := by
    rw [hA', ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ P'ᵀ P'ᵀ⁻¹,
      Matrix.mul_nonsing_inv _ hPT, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hval : w' ⬝ᵥ F.linkingMatrix *ᵥ w' = w ⬝ᵥ B *ᵥ w := by
    rw [hB, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hPT, Matrix.one_mulVec, comp_equiv_dotProduct_comp_equiv]
  have hw' : ∀ c, Even ((F.linkingMatrix *ᵥ w') c) := fun c => by
    rw [hB]
    exact Finset.even_sum (s := Finset.univ) (fun d => P' c d * (B *ᵥ w) (e' d))
      fun d _ => (hw (e' d)).mul_left _
  obtain ⟨s, heven, h4⟩ := exists_parity_set F.isSymm_linkingMatrix hw'
  rw [hval] at h4
  obtain ⟨t, ht⟩ : (4 : ℤ) ∣ (∑ c ∈ s, ∑ d ∈ s, F.linkingMatrix c d) - 2 := by
    simpa using dvd_add h4 hQ
  exact threadValue_kirby_eq_zero hk hk3 hA F s heven (j := 1 + 2 * t) (by
    exact (show (∑ c ∈ s, ∑ d ∈ s, F.linkingMatrix c d) = 2 * (1 + 2 * t) by linarith))
    ⟨t, by ring⟩

/-- **At an odd level the value is zero if some class of order two links itself by `1/2`.** -/
theorem value_eq_zero {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) (o : Manifold.Orientation (𝓡 3) M) {k : ℕ}
    (hk : 3 ≤ k) (hodd : Odd k) {u : ℂˣ}
    (hu : (u : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k))) {τ : ℂ}
    (h : WRT.IsValue k u M o τ) (t : H1 M) (ht : 2 • t = 0)
    (hq : Manifold.IsLinkingValue o t t ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) : τ = 0 := by
  classical
  obtain ⟨lk, hlk, -⟩ := exists_linkingForm hM o
  obtain ⟨n, L, hL, hv⟩ := h
  rcases hv with ⟨rfl, -⟩ | ⟨-, P, o', f, hP, rfl⟩
  · omega
  obtain ⟨T, heven, hQ⟩ := exists_sublink_of_lk_self_eq_half hM hL hlk
    ((two_nsmul t).symm.trans ht) ((hlk _ _ _).1 hq).symm
  let w : Fin n → ℤ := fun i => if i ∈ T then 1 else 0
  have hrow : ∀ c, (L.toLink.linkingMatrix L.framing *ᵥ w) c =
      ∑ d ∈ T, L.toLink.linkingMatrix L.framing c d := fun c => by
    simp [Matrix.mulVec, dotProduct, w]
  have h0 : WRT.colouredSum u (Finset.range (k - 1)) P o' f = 0 := by
    refine colouredSum_eq_zero hodd hk (root_facts (by omega) hu).2 hP (w := w)
      (fun c => hrow c ▸ heven c) ?_
    have hval : w ⬝ᵥ L.toLink.linkingMatrix L.framing *ᵥ w =
        ∑ c ∈ T, ∑ d ∈ T, L.toLink.linkingMatrix L.framing c d := by
      simp [dotProduct, hrow, w]
    omega
  rw [WRT.diagramInvariant, if_neg (by omega), h0, zero_div]

end ConjectureProofs.GPPV

end
