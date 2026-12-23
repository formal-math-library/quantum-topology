import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Inequality
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Transpose
import Canon.Lemmas.RingTheory.Filtered.Inequality
import Canon.Lemmas.RingTheory.Filtered.RegularDual

/-!
# Every component of the characteristic variety has dimension at least `n`

For a differential frame over an affine algebra in characteristic zero whose symbol algebra is
regular of equidimension `2 n`, every minimal prime of the support of the graded module of a good
filtration has dimension at least `n`. The weak inequality for the transposed frame bounds the
degrees of the duals of filtered free resolutions; this gives the inequality componentwise.
-/

noncomputable section

open MvPolynomial FilteredAlgebra

universe u v w

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

theorem natCast_le_iff_of_add_eq {a n : ℕ} {x : WithBot ℕ∞}
    (h : ((a : ℕ∞) : WithBot ℕ∞) + x = (n + n : ℕ)) : (n : WithBot ℕ∞) ≤ x ↔ a ≤ n := by
  induction x with
  | bot =>
    rw [WithBot.add_bot] at h
    exact absurd h.symm (WithBot.natCast_ne_bot _)
  | coe x =>
    induction x with
    | top =>
      rw [← WithBot.coe_add, add_top] at h
      exact absurd (WithBot.coe_eq_coe.1 (h.trans (by norm_cast : ((n + n : ℕ) : WithBot ℕ∞) =
        (((n + n : ℕ) : ℕ∞) : WithBot ℕ∞)))) (ENat.natCast_ne_top _).symm
    | coe x =>
      have hx : a + x = n + n := by exact_mod_cast h
      constructor
      · intro hn
        have : n ≤ x := by exact_mod_cast hn
        omega
      · intro hn
        have : n ≤ x := by omega
        exact_mod_cast this

theorem isCoordinate_transpose {k : Type*} [CommRing k] [Algebra k R] (hΦ : Φ.IsCoordinate k) :
    Φ.transpose.IsCoordinate k :=
  ⟨hΦ.der_algebraMap, hΦ.span_eq_top⟩

/-- A change of all shifts by one integer does not change the module of symbols. -/
theorem symbolSpan_add_const {ι : Type*} (d : ι → ℤ) (c : ℤ) (K : Submodule D (ι → D)) :
    Φ.symbolRing.symbolSpan (fun i => d i + c) K = Φ.symbolRing.symbolSpan d K := by
  unfold SymbolRing.symbolSpan
  congr 1
  ext v
  constructor
  · rintro ⟨p, x, hK, hx, rfl⟩
    refine ⟨p - c, x, hK, Φ.symbolRing.mem_piecePi.2 fun i => ?_, funext fun i => ?_⟩
    · simpa [sub_sub, add_comm c] using Φ.symbolRing.mem_piecePi.1 hx i
    · simp only [SymbolRing.symbolPi]
      congr 1
      ring
  · rintro ⟨p, x, hK, hx, rfl⟩
    refine ⟨p + c, x, hK, Φ.symbolRing.mem_piecePi.2 fun i => ?_, funext fun i => ?_⟩
    · simpa using Φ.symbolRing.mem_piecePi.1 hx i
    · simp [SymbolRing.symbolPi]

/-- The filtration of a quotient of a shifted free module. -/
def quotientFiltration {m : ℕ} (d : Fin m → ℕ) (K : Submodule D (Fin m → D)) :
    Φ.Filtration ((Fin m → D) ⧸ K) where
  level j := (Φ.symbolRing.piecePi (fun i => (d i : ℤ)) ((j : ℤ) - 1)).map K.mkQ.toAddMonoidHom
  level_zero := by
    rw [AddSubgroup.map_eq_bot_iff]
    intro x hx
    have hx0 : x = 0 := funext fun i => by
      have := Φ.symbolRing.mem_piecePi.1 hx i
      rwa [Φ.symbolRing.piece_neg _ (by omega), AddSubgroup.mem_bot] at this
    rw [hx0]
    exact zero_mem _
  mono' _ _ h := AddSubgroup.map_mono (Φ.symbolRing.piecePi_mono _ (by omega))
  exhaustive x := by
    obtain ⟨y, rfl⟩ := K.mkQ_surjective x
    obtain ⟨p, hp⟩ := Φ.symbolRing.exists_mem_piecePi (fun i => (d i : ℤ)) y
    exact ⟨(p + 1).toNat, y, Φ.symbolRing.piecePi_mono _ (by omega) hp, rfl⟩
  smul_mem' {a j P x} hP hx := by
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨P • y, ?_, map_smul K.mkQ P y⟩
    have := Φ.symbolRing.smul_mem_piecePi (q := (a : ℤ)) (show P ∈ Φ.symbolRing.piece a by
      rwa [symbolRing_piece, show ((a : ℤ) + 1).toNat = a + 1 by omega]) hy
    exact Φ.symbolRing.piecePi_mono _ (by push_cast; omega) this

/-- The graded module of the quotient filtration is finite and is killed by what kills the
symbols of the presentation. -/
theorem quotientFiltration_isGood_and_annihilator_le {m : ℕ} (d : Fin m → ℕ)
    (K : Submodule D (Fin m → D)) :
    (Φ.quotientFiltration d K).IsGood ∧
      Module.annihilator (MvPolynomial (Fin n) R) ((Fin m → MvPolynomial (Fin n) R) ⧸
          Φ.symbolRing.symbolSpan (fun i => (d i : ℤ)) K) ≤
        Module.annihilator (MvPolynomial (Fin n) R) (Φ.quotientFiltration d K).Gr := by
  classical
  set G := Φ.quotientFiltration d K
  have hgen : ∀ i, K.mkQ (Pi.single i 1) ∈ G.level (d i + 1) := fun i =>
    ⟨Pi.single i 1, Φ.symbolRing.mem_piecePi.2 fun l => by
      by_cases hl : l = i
      · subst hl
        rw [Pi.single_eq_same]
        refine Φ.symbolRing.mono ?_ Φ.symbolRing.one_mem
        push_cast
        omega
      · rw [Pi.single_eq_of_ne hl]
        exact zero_mem _, rfl⟩
  let g : Fin m → Σ j, G.level (j + 1) := fun i => ⟨d i, ⟨_, hgen i⟩⟩
  let φ : (Fin m → MvPolynomial (Fin n) R) →ₗ[MvPolynomial (Fin n) R] G.Gr :=
    Fintype.linearCombination (MvPolynomial (Fin n) R) fun i => G.cls (g i).1 (g i).2
  have hmk : ∀ y : Fin m → D, ∑ i, y i • ((g i).2 : (Fin m → D) ⧸ K) = K.mkQ y := fun y => by
    conv_rhs => rw [pi_eq_sum_univ' y, map_sum]
    simp [g]
  have hφ : ∀ (j : ℕ) {y : Fin m → D}, y ∈ Φ.symbolRing.piecePi (fun i => (d i : ℤ)) j →
      ∃ h, φ (Φ.symbolRing.symbolPi (fun i => (d i : ℤ)) j y) = G.cls j ⟨K.mkQ y, h⟩ := by
    intro j y hy
    obtain ⟨h, he⟩ := G.exists_sum_symbol_smul_cls g hy
    exact ⟨hmk y ▸ h,
      (Fintype.linearCombination_apply _ _ _).trans (he.trans (G.cls_congr rfl (hmk y)))⟩
  have hsurj : Function.Surjective φ := fun z => by
    induction z using G.gr_induction with
    | zero => exact ⟨0, map_zero φ⟩
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add φ a b⟩
    | cls j x =>
      obtain ⟨y, hy, hyx⟩ := x.2
      rw [Nat.cast_succ, add_sub_cancel_right] at hy
      obtain ⟨h, he⟩ := hφ j hy
      exact ⟨_, he.trans (G.cls_congr rfl hyx)⟩
  have hle : Φ.symbolRing.symbolSpan (fun i => (d i : ℤ)) K ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, y, hK, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    by_cases hp : p < 0
    · have hy0 : y = 0 := funext fun i => by
        have := Φ.symbolRing.mem_piecePi.1 hy i
        rwa [Φ.symbolRing.piece_neg _ (by omega), AddSubgroup.mem_bot] at this
      rw [hy0, Φ.symbolRing.symbolPi_zero, map_zero]
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = j := ⟨p.toNat, by omega⟩
    obtain ⟨h, he⟩ := hφ j hy
    rw [he, G.cls_eq_zero_iff]
    show K.mkQ y ∈ _
    rw [(Submodule.Quotient.mk_eq_zero K).2 hK |>.trans rfl |> fun h => (show K.mkQ y = 0 from h)]
    exact zero_mem _
  refine ⟨Module.Finite.of_surjective φ hsurj, fun s hs => Module.mem_annihilator.2 fun z => ?_⟩
  obtain ⟨v, rfl⟩ := hsurj z
  have := Module.mem_annihilator.1 hs (Submodule.Quotient.mk v)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
  rw [← map_smul]
  exact hle this

variable {k : Type u} [Field k] [CharZero k] [Algebra k R]

/-- Bernstein's inequality, read as a height bound on the opposite filtered ring. -/
theorem hasHeightBound_op [Algebra.FiniteType k R] (hΦ : Φ.IsCoordinate k)
    (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ)) :
    Φ.symbolRing.op.HasHeightBound n := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  intro m d K hK
  obtain ⟨c, hc⟩ := Finite.exists_le fun i => -d i
  let d' : Fin m → ℕ := fun i => (d i + c).toNat
  have hd' : (fun i => (d' i : ℤ)) = fun i => d i + c := funext fun i => by
    have := hc i
    simp only [d']
    omega
  have : Nontrivial ((Fin m → Dᵐᵒᵖ) ⧸ K) := Submodule.Quotient.nontrivial_iff.2 hK
  obtain ⟨hgood, hann⟩ := Φ.transpose.quotientFiltration_isGood_and_annihilator_le d' K
  obtain ⟨q, hq, hqle, hqdim⟩ :=
    Φ.transpose.exists_prime_annihilator_le_dim (Φ.isCoordinate_transpose hΦ) hgood
  rw [hd', symbolSpan_add_const] at hann
  refine ⟨q.comap (signFlip R n).toRingEquiv, Ideal.IsPrime.comap _,
    Φ.annihilator_op_le_comap_signFlip (hann.trans hqle), ?_⟩
  rw [RingEquiv.height_comap]
  have h := hdim q
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime (I := q))
  rw [← ha] at h ⊢
  exact_mod_cast (natCast_le_iff_of_add_eq h).1 hqdim

/-- **Componentwise Bernstein inequality.** If the symbol algebra of the frame is regular and
`height P + dim (S ⧸ P) = 2 n` at all its primes, every minimal prime of the support of the graded
module of a good filtration has dimension at least `n`. -/
theorem le_ringKrullDim_quotient_of_mem_minimalPrimes [Algebra.FiniteType k R]
    (hΦ : Φ.IsCoordinate k)
    (hreg : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P))
    (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ))
    {M : Type w} [AddCommGroup M] [Module D M] {G : Φ.Filtration M} (hG : G.IsGood)
    {P : Ideal (MvPolynomial (Fin n) R)}
    (hP : P ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).minimalPrimes) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) R ⧸ P) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hP' : P.IsPrime := hP.1.1
  obtain ⟨t, π, -, -, ⟨e⟩⟩ := hG.exists_stage
  rw [← e.annihilator_eq] at hP
  have hle : P.height ≤ n := by
    refine Φ.symbolRing.height_le_of_mem_minimalPrimes n ?_ ?_ ?_ t hP
    · exact Φ.hasHeightBound_op hΦ hdim
    · intro rk a ha q hq i hi
      have := hreg q
      exact isExactAtPrime_of_height_lt ha hi
    · intro rk a ha q hq
      have := hq.1.1
      have := hreg q
      exact isExactAtPrime_of_mem_minimalPrimes ha hq
  have h := hdim P
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime (I := P))
  rw [← ha] at h hle
  exact (natCast_le_iff_of_add_eq h).2 (by exact_mod_cast hle)

end DifferentialFrame
