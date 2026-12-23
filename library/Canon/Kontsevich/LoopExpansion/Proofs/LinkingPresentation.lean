/-
The loop expansion of a knot presented by rings with linking matrix.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.RationalLoops
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.GroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Propagator
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.StrutExponential
import Canon.Lemmas.SkeinStructure.LoopExpansion.OneLoop.Wheels
import Canon.Lemmas.Jacobi.SymmetrizationInjective

/-!
# Rationality from a presentation by rings

Let the open integral of a knot be the pairing over the rings, with the nonzero weights `a`, of
the wheels of the unknot beside a series `F` whose logarithm has in each degree a combination of
connected diagrams marked by Laurent polynomials in `e ^ x`, in degree one half the struts marked
by an equivariant linking matrix `W` that vanishes at `1`, and diagrams with vertices.  Then the
part with one loop is given by the closed chains of `W`, so that `det (W - (2 a)⁻¹)` is the
Alexander polynomial up to a factor, and the parts with more loops are rational over it.

## Main results

* `SkeinStructure.LoopExpansion.exists_rational_of_linkingPresentation`: rationality over the
  Alexander polynomial.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Kontsevich Jacobi Jacobi.TangleSpace Matrix
open scoped Manifold

section kinds

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ κ' : S → SiteKind}
  [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  [Fact (∀ s, κ' s = SiteKind.interval ∨ κ' s = SiteKind.asterisk)]

omit [CharZero k] [DecidableEq S] in
/-- A series read in equal kinds. -/
theorem exists_component_eq_castKinds (h : κ = κ') (x : GradedCompletion (degreePart k κ)) :
    ∃ x' : GradedCompletion (degreePart k κ'), ∀ d,
      GradedCompletion.component _ d x' = castKinds k h (GradedCompletion.component _ d x) := by
  subst h
  exact ⟨x, fun _ => rfl⟩

omit [CharZero k] [DecidableEq S] in
/-- The exponential in equal kinds. -/
theorem component_exp_castKinds [Algebra ℚ k] (h : κ = κ')
    {x : GradedCompletion (degreePart k κ)} {x' : GradedCompletion (degreePart k κ')}
    (hx : ∀ d, GradedCompletion.component _ d x' = castKinds k h (GradedCompletion.component _ d x))
    (d : ℕ) : GradedCompletion.component _ d (GradedCompletion.exp x') =
      castKinds k h (GradedCompletion.component _ d (GradedCompletion.exp x)) := by
  subst h
  obtain rfl : x' = x := GradedCompletion.ext hx
  rfl

omit [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  [Fact (∀ s, κ' s = SiteKind.interval ∨ κ' s = SiteKind.asterisk)] in
/-- The union at a plain colour in equal kinds. -/
theorem castKinds_union (h : κ = κ') (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hs' : κ' s = SiteKind.asterisk ∨ κ' s = SiteKind.circledAsterisk) (x : OpenSpace k)
    (y : TangleSpace k κ) :
    castKinds k h (TangleSpace.union k κ s hs x y) =
      TangleSpace.union k κ' s hs' x (castKinds k h y) := by
  subst h
  rfl

end kinds

/-- The exponential series of an integer is a Laurent polynomial in `e ^ x`. -/
theorem rescale_intCast_exp_mem_range (n : ℤ) :
    PowerSeries.rescale (n : ℚ) (PowerSeries.exp ℚ) ∈ Set.range expHom := by
  refine ⟨LaurentPolynomial.T n, ?_⟩
  rw [expHom, LaurentPolynomial.eval₂_T]
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one, Int.cast_zero, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp, map_one]
  | succ n ih =>
    rw [_root_.zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, Int.cast_add, Int.cast_one,
      ← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply]
  | pred n ih =>
    rw [_root_.zpow_sub_one, Units.val_mul, ih,
      show ((-(n : ℤ) - 1 : ℤ) : ℚ) = ((-(n : ℤ) : ℤ) : ℚ) + -1 by push_cast; ring,
      ← PowerSeries.exp_mul_exp_eq_exp_add]
    refine congrArg (_ * ·) (Units.inv_eq_of_mul_eq_one_right ?_)
    rw [IsUnit.unit_spec]
    conv_lhs => arg 1; rw [← RingHom.id_apply (PowerSeries.exp ℚ), ← PowerSeries.rescale_one]
    rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp, map_one]

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  (hK : K.IsMorse) {m : ℕ} {a : Fin m → ℚ} (ha : ∀ i, a i ≠ 0)
  {W : Matrix (Fin m) (Fin m) (LaurentPolynomial ℚ)}
  (hW : ∀ i j, LaurentPolynomial.invert (W i j) = W j i)
  (hW1 : ∀ i j, LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (W i j) = 0)
  {F : GradedCompletion (degreePart ℚ (Beads.withColour fun _ : Fin m => SiteKind.asterisk))}
  (hF : GradedCompletion.component _ 0 F = 1)
  {Y : ℕ → ℕ → TangleSpace ℚ (Beads.withColour fun _ : Fin m => SiteKind.asterisk)}
  (hY : ∀ j, Y j ∈ Beads.connectedMarkedSpan ℚ (fun _ : Fin m => SiteKind.asterisk)
    (Set.range expHom) j)
  (hlog : ∀ d, GradedCompletion.component _ d (GradedCompletion.log F) =
    ∑ j ∈ Finset.range (d + 1), Y j d)
  (hY1 : ∃ r ∈ vertexMarkedSpan ℚ (fun _ : Fin m => SiteKind.asterisk) (Set.range expHom) 1,
    Y 1 = (2⁻¹ : ℚ) • ∑ i, ∑ j, strutExpand ℚ i j (expHom (W i j)) + r)
  (hG : ∀ N d, d ≤ N → GradedCompletion.component _ d (openIntegral K) =
    baseChange (algebraMap ℚ ℂ) _ (ringPairing SiteKind.asterisk (Or.inl rfl) a N d fun e =>
      castKinds ℚ (ringKinds_asterisk (m := m) SiteKind.asterisk).symm
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, TangleSpace.union ℚ
          (Beads.withColour fun _ : Fin m => SiteKind.asterisk) none (Or.inl rfl)
            (GradedCompletion.component _ p.1 (wheelsElement ℚ))
            (GradedCompletion.component _ p.2 F))))

include hK ha hW hW1 hF hY hlog hY1 hG in
/-- **Rationality from a presentation by rings.** -/
theorem exists_rational_of_linkingPresentation {Δ : LaurentPolynomial ℤ}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement Δ) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ (r : ℕ) (M : Fin r → MarkedOpenDiagram ℂ),
      (∀ i, (M i).IsLoopGraph n) ∧
      (∀ i e, ∃ p : LaurentPolynomial ℚ,
        (M i).series e * LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit Δ =
          LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit p) ∧
      ∀ d, GradedCompletion.component _ d
          (loopPart ℂ n (GradedCompletion.log (openIntegral K))) =
        ∑ i, ((M i).expand.1 d : OpenSpace ℂ) := by
  set e := (ringKinds_asterisk (m := m) SiteKind.asterisk).symm
  set D : Matrix (Fin m) (Fin m) (PowerSeries ℚ) := W.map expHom with hDdef
  have hD0 : ∀ i j, PowerSeries.X ∣ D i j := fun i j => by
    rw [hDdef, Matrix.map_apply, PowerSeries.X_dvd_iff]
    exact (constantCoeff_expHom (W i j)).trans (hW1 i j)
  have hDs : ∀ i j, PowerSeries.rescale (-1) (D i j) = D j i := fun i j => by
    rw [hDdef, Matrix.map_apply, Matrix.map_apply]
    exact (rescale_expHom (W i j)).trans (by rw [hW])
  obtain ⟨r, hr, hY1⟩ := hY1
  have hsplit : ∀ j, ∃ x ∈ vertexSpan ℚ m (Set.range expHom) (max 1 (j - 1)),
      (j = 0 → x = 0) ∧ ∀ d, castKinds ℚ e (Y j d) =
        (if j = 1 then GradedCompletion.component _ d (strutSum D) else 0) +
          GradedCompletion.component _ d x := by
    intro j
    match j with
    | 0 =>
      refine ⟨0, zero_mem _, fun _ => rfl, fun d => ?_⟩
      have h := hY 0
      rw [Beads.connectedMarkedSpan_zero, Submodule.mem_bot] at h
      rw [h, Pi.zero_apply, map_zero, map_zero, if_neg zero_ne_one, add_zero]
    | 1 =>
      obtain ⟨x, hx, hx'⟩ := exists_mem_vertexSpan_of_mem_vertexMarkedSpan hr
      refine ⟨x, hx, fun h => absurd h one_ne_zero, fun d => ?_⟩
      rw [hY1, Pi.add_apply, map_add, hx', if_pos rfl, component_strutSum]
      rfl
    | j + 2 =>
      obtain ⟨x, hx, hx'⟩ := exists_mem_vertexSpan_of_mem_vertexMarkedSpan
        (connectedMarkedSpan_le_vertexMarkedSpan (by omega) (hY (j + 2)))
      exact ⟨x, hx, fun h => absurd h (by omega),
        fun d => by rw [hx', if_neg (by omega), zero_add]⟩
  choose R hR hR0 hRY using hsplit
  have hlow : ∀ j d, d < j → GradedCompletion.component _ d (R j) = 0 := fun j d hd => by
    have h := hRY j d
    rw [Beads.eq_zero_of_mem_connectedMarkedSpan (hY j) hd, map_zero] at h
    split_ifs at h with hj
    · subst hj
      obtain rfl : d = 0 := by omega
      rw [component_zero_strutSum, zero_add] at h
      exact h.symm
    · rw [zero_add] at h
      exact h.symm
  obtain ⟨L, hLc⟩ := exists_component_eq_castKinds e (GradedCompletion.log F)
  have hL : ∀ d, GradedCompletion.component _ d L = GradedCompletion.component _ d (strutSum D) +
      ∑ j ∈ Finset.range (d + 1), GradedCompletion.component _ d (R j) := fun d => by
    rw [hLc, hlog, map_sum, Finset.sum_congr rfl fun j _ => hRY j d, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    congr 1
    split_ifs with h
    · rfl
    · obtain rfl : d = 0 := by simpa using h
      exact component_zero_strutSum.symm
  have hexp : ∀ d, GradedCompletion.component _ d (GradedCompletion.exp L) =
      castKinds ℚ e (GradedCompletion.component _ d F) := fun d => by
    exact (component_exp_castKinds e hLc d).trans (by rw [GradedCompletion.exp_log hF])
  set G : ℕ → TangleSpace ℚ (ringKinds m SiteKind.asterisk SiteKind.asterisk) := fun d =>
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, TangleSpace.union ℚ
      (ringKinds m SiteKind.asterisk SiteKind.asterisk) none (Or.inl rfl)
        (GradedCompletion.component _ p.1 (wheelsElement ℚ))
        (GradedCompletion.component _ p.2 (GradedCompletion.exp L)) with hGdef
  have hG' : ∀ N d, d ≤ N → GradedCompletion.component _ d (openIntegral K) =
      baseChange (algebraMap ℚ ℂ) _ (ringPairing SiteKind.asterisk (Or.inl rfl) a N d G) := by
    intro N d hN
    refine (hG N d hN).trans (congrArg (fun H => baseChange (algebraMap ℚ ℂ) _
      (ringPairing SiteKind.asterisk (Or.inl rfl) a N d H)) (funext fun d => ?_))
    rw [hGdef, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hexp, castKinds_union e none (Or.inl rfl) (Or.inl rfl)]
  have h0 : GradedCompletion.component _ 0 (wheelsElement ℚ) = 1 :=
    component_zero_wheelsElement (k := ℚ)
  have hu : ∀ N d, ringPairing SiteKind.asterisk (Or.inl rfl) a N d G =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        GradedCompletion.component _ p.1 (wheelsElement ℚ) *
          ringPairing SiteKind.asterisk (Or.inl rfl) a N p.2
            (fun q => GradedCompletion.component _ q (GradedCompletion.exp L)) := fun N d =>
    ringPairing_union a N (fun p => GradedCompletion.component _ p (wheelsElement ℚ)) d
      (GradedCompletion.exp L)
  have hzero : ∀ N, ringPairing SiteKind.asterisk (Or.inl rfl) a N 0
      (fun d => GradedCompletion.component _ d (GradedCompletion.exp L)) = 1 := fun N => by
    refine baseChange_rat_injective (L := ℂ) _ ?_
    have h := hG' N 0 (Nat.zero_le N)
    rw [hu, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0,
      one_mul, (openIntegral_lowLoops K hK).1] at h
    rw [← h, OpenSpace.one_def, OpenSpace.one_def, baseChange_of]
  have hparts : ∀ ℓ N d, 0 < d → loopComponent ℚ ℓ
      (ringPairing SiteKind.asterisk (Or.inl rfl) a N d G) =
        (if ℓ = 1 then modifiedBernoulli d • wheel ℚ d else 0) +
          pairedLoop a N ℓ d (GradedCompletion.exp L) := fun ℓ N d hd => by
    refine (loopComponent_ringPairing_union a N ℓ hd (wheelsElement ℚ) h0 _ (hzero N)).trans ?_
    rw [loopComponent_component_wheelsElement ℚ ℓ hd]
    rfl
  have hsame : ∀ ℓ N d, ℓ ≠ 1 → loopComponent ℚ ℓ
      (ringPairing SiteKind.asterisk (Or.inl rfl) a N d G) =
        pairedLoop a N ℓ d (GradedCompletion.exp L) := fun ℓ N d hℓ => by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [hu, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0,
        one_mul]
      rfl
    · rw [hparts ℓ N d hd, if_neg hℓ, zero_add]
  obtain ⟨B, hB⟩ := exists_bound_pairedLoop_exp hD0 hR (hR0 0 rfl) hlow hL (M := Set.range expHom)
    ⟨1, map_one _⟩ (ℓ := n) (by omega) a
  refine exists_rational_of_rationalLoops hK hΔ
    (g := fun d => ringPairing SiteKind.asterisk (Or.inl rfl) a (d + B + 1) d G)
    (fun d => hG' _ d (by omega)) (W := covariantMatrix a W) (fun i j => ?_)
    (A := Matrix.diagonal fun i => 2 * a i) ?_ (D := D) (fun i j => ?_) (fun d hd => ?_)
    (P := rationalMarks (expHom (covariantMatrix a W).det)) (fun s hs => hs) ?_
  · rw [covariantMatrix, Matrix.sub_apply, Matrix.sub_apply, map_sub, hW]
    by_cases h : i = j
    · subst h
      rw [Matrix.diagonal_apply_eq, LaurentPolynomial.invert_C]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), map_zero]
  · ext i j
    rw [Matrix.diagonal_mul, Matrix.map_apply, covariantMatrix, Matrix.sub_apply, map_sub, hW1,
      Matrix.neg_apply, Matrix.one_apply, zero_sub, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      rw [LaurentPolynomial.eval₂_C, RingHom.id_apply, mul_neg,
        mul_inv_cancel₀ (mul_ne_zero two_ne_zero (ha i))]
    · simp
  · rw [hDdef, Matrix.map_apply, covariantMatrix, Matrix.sub_apply, map_sub, map_sub, hW1,
      zero_sub, map_neg, sub_neg_eq_add, Matrix.diagonal_apply]
    split_ifs
    · rw [LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C, PowerSeries.algebraMap_eq,
        RingHom.id_apply, sub_add_cancel]
    · simp
  · rw [hparts 1 _ d hd, if_pos rfl]
    refine (congrArg (_ + ·) (pairedLoop_exp_one hD0 hR (hR0 0 rfl) hlow hL hDs a
      (N := d + B + 1) (d := d) (by omega))).trans ?_
    rw [spokedWheel, if_neg hd.ne', ← add_smul]
  · rw [funext fun d => hsame n (d + B + 1) d (by omega)]
    have h := hB (fun d => d + B + 1) fun d => by omega
    refine Submodule.span_induction (p := fun f _ => f ∈ loopGraphSpan n
      (rationalMarks (expHom (covariantMatrix a W).det))) ?_ (zero_mem _)
      (fun _ _ _ _ hu hv => add_mem hu hv)
      (fun c f _ hf => by simpa using smul_mem_loopGraphSpan hn c hf) h
    rintro _ ⟨T, f, hT, hf, rfl⟩
    exact totalValue_mem_loopGraphSpan_rationalMarks hn ha hW hW1 T.graph T.site f hT
      fun x => by obtain ⟨p, hp⟩ := hf x; exact ⟨p, hp.symm⟩

end SkeinStructure.LoopExpansion

end
