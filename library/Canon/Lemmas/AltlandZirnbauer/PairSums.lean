import Canon.Lemmas.AltlandZirnbauer.DoubledSystem
import Canon.Lemmas.AltlandZirnbauer.HomotopyRelation

/-!
# Sums of gapped Hamiltonians

Two gapped Hamiltonians on momentum space have a sum on the orthogonal sum of their systems.  It is
associative and commutative up to isometry, and the sum of a Hamiltonian and its opposite is
homotopic to a constant one.

## Main results

* `AltlandZirnbauer.MomentumPair.isDirectSum_iff_isIsometric`: direct sums are the pairs isometric
  to the sum.
* `AltlandZirnbauer.MomentumPair.exists_isTrivial_homotopic`: the opposite of a pair.
-/

namespace AltlandZirnbauer

variable {L : CartanLabel} {d : ℕ}

namespace ClassSpace

/-- Anticommuting admissible families have admissible combinations. -/
lemma isAdmissible_add_smul {V : ClassSpace L} {K : Type} [Neg K]
    {F : K → V.carrier →L[ℂ] V.carrier} (hF : V.IsAdmissible F) {X : V.carrier →L[ℂ] V.carrier}
    (hX : V.IsAdmissible fun _ : K => X)
    (hFX : ∀ k v, F k (X v) = -X (F k v)) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    V.IsAdmissible fun k => (a : ℂ) • F k + (b : ℂ) • X := by
  have := V.finiteDimensional
  have real {τ τ' : ℂ →+* ℂ} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
      (hτ : ∀ r : ℝ, τ r = r) (f : V.carrier ≃ₛₗᵢ[τ] V.carrier) (v w : V.carrier) :
      f ((a : ℂ) • v + (b : ℂ) • w) = (a : ℂ) • f v + (b : ℂ) • f w := by
    rw [map_add, LinearIsometryEquiv.map_smulₛₗ, LinearIsometryEquiv.map_smulₛₗ, hτ, hτ]
  refine ⟨fun k => ⟨((hF.1 k).1.smul (Complex.conj_ofReal a)).add
      ((hX.1 k).1.smul (Complex.conj_ofReal b)), ?_⟩,
    fun ε h k v => ?_, fun ε h k v => ?_, fun h k v => ?_⟩
  · have inj : Function.Injective ((a : ℂ) • F k + (b : ℂ) • X) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have e : inner ℂ (F k v) (X v) = -inner ℂ (X v) (F k v) := ((hF.1 k).1 v (X v)).trans
        ((congrArg (inner ℂ v) (hFX k v)).trans ((inner_neg_right _ _).trans
          (congrArg Neg.neg ((hX.1 k).1 v (F k v)).symm)))
      have re : (inner ℂ (F k v) (X v)).re = 0 := by
        have := (congrArg Complex.re e).trans (congrArg Neg.neg (inner_re_symm (𝕜 := ℂ) (X v) _))
        exact self_eq_neg.1 this
      have sq := norm_add_sq (𝕜 := ℂ) ((a : ℂ) • F k v) ((b : ℂ) • X v)
      rw [show (a : ℂ) • F k v + (b : ℂ) • X v = 0 from hv, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        re, mul_zero, mul_zero, mul_zero, add_zero, norm_zero, zero_pow two_ne_zero, eq_comm,
        add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
        norm_eq_zero, norm_eq_zero] at sq
      obtain h | h := hab
      · exact (hF.1 k).2.1 (((smul_eq_zero.1 sq.1).resolve_left (by exact_mod_cast h)).trans
          (map_zero _).symm)
      · exact (hX.1 k).2.1 (((smul_eq_zero.1 sq.2).resolve_left (by exact_mod_cast h)).trans
          (map_zero _).symm)
    exact ⟨inj, LinearMap.surjective_of_injective (f := ((a : ℂ) • F k + (b : ℂ) • X).toLinearMap)
      inj⟩
  · exact (real Complex.conj_ofReal _ _ _).trans
      (congrArg₂ (fun v w => (a : ℂ) • v + (b : ℂ) • w) (hF.2.1 ε h k v) (hX.2.1 ε h k v))
  · refine (real Complex.conj_ofReal _ _ _).trans ((congrArg₂ (fun v w => (a : ℂ) • v + (b : ℂ) • w)
      (hF.2.2.1 ε h k v) (hX.2.2.1 ε h k v)).trans ?_)
    simp only [smul_neg, ← neg_add]
    rfl
  · refine (real (fun _ => rfl) _ _ _).trans ((congrArg₂ (fun v w => (a : ℂ) • v + (b : ℂ) • w)
      (hF.2.2.2 h k v) (hX.2.2.2 h k v)).trans ?_)
    simp only [smul_neg, ← neg_add]
    rfl

/-- The system with the opposite particle-hole conjugation and the opposite chiral symmetry. -/
noncomputable def opposite (V : ClassSpace L) : ClassSpace L where
  carrier := V.carrier
  finiteDimensional := V.finiteDimensional
  timeReversalOp := V.timeReversalOp
  particleHoleOp ε h := (V.particleHoleOp ε h).trans (.neg ℂ)
  chiralOp h := (V.chiralOp h).trans (.neg ℂ)
  timeReversalOp_sq := V.timeReversalOp_sq
  particleHoleOp_sq ε h v := (congrArg Neg.neg (map_neg (V.particleHoleOp ε h) _)).trans
    ((neg_neg _).trans (V.particleHoleOp_sq ε h v))
  commute_ops ε h η h' v := (map_neg (V.timeReversalOp ε h) _).trans
    (congrArg Neg.neg (V.commute_ops ε h η h' v))
  chiralOp_sq h v := (congrArg Neg.neg (map_neg (V.chiralOp h) _)).trans
    ((neg_neg _).trans (V.chiralOp_sq h v))

/-- The opposite family on the opposite system is admissible. -/
lemma isAdmissible_opposite {V : ClassSpace L} {K : Type} [Neg K]
    {F : K → V.carrier →L[ℂ] V.carrier} (hF : V.IsAdmissible F) :
    V.opposite.IsAdmissible fun k => (-F k : V.carrier →L[ℂ] V.carrier) := by
  refine ⟨fun k => ⟨fun x y => ?_, neg_bijective.comp (hF.1 k).2⟩,
    fun ε h k v => ?_, fun ε h k v => ?_, fun h k v => ?_⟩
  · exact (inner_neg_left _ _).trans ((congrArg Neg.neg ((hF.1 k).1 x y)).trans
      (inner_neg_right _ _).symm)
  · exact (map_neg (V.timeReversalOp ε h) _).trans (congrArg Neg.neg (hF.2.1 ε h k v))
  · show -V.particleHoleOp ε h (-F k v) = -(-F (-k) (-V.particleHoleOp ε h v))
    rw [map_neg, map_neg, neg_neg, neg_neg]
    exact hF.2.2.1 ε h k v
  · show -V.chiralOp h (-F k v) = -(-F k (-V.chiralOp h v))
    rw [map_neg, map_neg, neg_neg, neg_neg]
    exact hF.2.2.2 h k v

/-- The exchange of a system with its opposite. -/
noncomputable def exchange (V : ClassSpace L) :
    (V.sum V.opposite).carrier ≃ₗᵢ[ℂ] (V.sum V.opposite).carrier :=
  .withLpProdComm 2 ℂ V.carrier V.carrier

lemma isAdmissible_exchange (V : ClassSpace L) (K : Type) [Neg K] :
    (V.sum V.opposite).IsAdmissible fun _ : K =>
      (V.exchange.toContinuousLinearEquiv : _ →L[ℂ] (V.sum V.opposite).carrier) := by
  refine ⟨fun k => ⟨V.exchange.inner_map_eq_flip, V.exchange.bijective⟩, fun _ _ _ _ => rfl,
    fun ε h k v => ext_sum ?_ ?_, fun h k v => ext_sum ?_ ?_⟩
  · exact (neg_neg (V.particleHoleOp ε h (right (V := V) (W := V.opposite) v))).symm
  · rfl
  · exact (neg_neg (V.chiralOp h (right (V := V) (W := V.opposite) v))).symm
  · rfl

lemma diag_exchange {V : ClassSpace L} (A : V.carrier →L[ℂ] V.carrier)
    (v : (V.sum V.opposite).carrier) :
    diag (W := V.opposite) A (-A : V.carrier →L[ℂ] V.carrier) (V.exchange v) =
      -V.exchange (diag (W := V.opposite) A (-A : V.carrier →L[ℂ] V.carrier) v) := by
  let B : V.opposite.carrier →L[ℂ] V.opposite.carrier := (-A : V.carrier →L[ℂ] V.carrier)
  exact ext_sum ((left_diag A B (V.exchange v)).trans
      ((congrArg Neg.neg (right_diag A B v)).trans (neg_neg _)).symm)
    ((right_diag A B (V.exchange v)).trans (congrArg Neg.neg (left_diag A B v)).symm)

end ClassSpace

open ClassSpace unitInterval

namespace MomentumPair

/-- The direct sum of two pairs. -/
noncomputable def sum (P Q : MomentumPair L d) : MomentumPair L d where
  space := P.space.sum Q.space
  hamiltonian := ⟨fun k => diag (P.hamiltonian k) (Q.hamiltonian k), by
    have e := ClassSpace.continuous_diag.comp
      (P.hamiltonian.continuous.prodMk Q.hamiltonian.continuous)
    exact e⟩
  atInfinity := diag P.atInfinity Q.atInfinity
  isAdmissible := isAdmissible_diag P.isAdmissible Q.isAdmissible
  isAdmissible_atInfinity := isAdmissible_diag P.isAdmissible_atInfinity Q.isAdmissible_atInfinity
  eventually_eq := by
    obtain ⟨r, hr⟩ := P.eventually_eq
    obtain ⟨r', hr'⟩ := Q.eventually_eq
    exact ⟨max r r', fun k hk => congrArg₂ diag (hr k ((le_max_left _ _).trans_lt hk))
      (hr' k ((le_max_right _ _).trans_lt hk))⟩

section

variable (P Q : MomentumPair L d) (k : EuclideanSpace ℝ (Fin d)) (v : (P.sum Q).space.carrier)

lemma left_hamiltonian_sum :
    left (V := P.space) ((P.sum Q).hamiltonian k v) = P.hamiltonian k (left (V := P.space) v) :=
  left_diag ..

lemma right_hamiltonian_sum :
    right (V := P.space) ((P.sum Q).hamiltonian k v) = Q.hamiltonian k (right (V := P.space) v) :=
  right_diag ..

lemma left_atInfinity_sum :
    left (V := P.space) ((P.sum Q).atInfinity v) = P.atInfinity (left (V := P.space) v) :=
  left_diag ..

lemma right_atInfinity_sum :
    right (V := P.space) ((P.sum Q).atInfinity v) = Q.atInfinity (right (V := P.space) v) :=
  right_diag ..

end

/-- An isometry of the systems carries the one pair to the other. -/
def IsIsometric (P Q : MomentumPair L d) : Prop :=
  ∃ e : P.space.carrier ≃ₗᵢ[ℂ] Q.space.carrier,
    (∀ ε h v, e (P.space.timeReversalOp ε h v) = Q.space.timeReversalOp ε h (e v)) ∧
    (∀ ε h v, e (P.space.particleHoleOp ε h v) = Q.space.particleHoleOp ε h (e v)) ∧
    (∀ h v, e (P.space.chiralOp h v) = Q.space.chiralOp h (e v)) ∧
    (∀ k v, e (P.hamiltonian k v) = Q.hamiltonian k (e v)) ∧
    ∀ v, e (P.atInfinity v) = Q.atInfinity (e v)

lemma IsIsometric.refl (P : MomentumPair L d) : P.IsIsometric P :=
  ⟨.refl ℂ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

lemma IsIsometric.symm {P Q : MomentumPair L d} : P.IsIsometric Q → Q.IsIsometric P := by
  rintro ⟨e, hT, hC, hS, hH, hI⟩
  refine ⟨e.symm, fun ε h v => ?_, fun ε h v => ?_, fun h v => ?_, fun k v => ?_, fun v => ?_⟩ <;>
  rw [e.symm_apply_eq]
  · rw [hT, e.apply_symm_apply]
  · rw [hC, e.apply_symm_apply]
  · rw [hS, e.apply_symm_apply]
  · rw [hH, e.apply_symm_apply]
  · rw [hI, e.apply_symm_apply]

lemma IsIsometric.trans {P Q R : MomentumPair L d} :
    P.IsIsometric Q → Q.IsIsometric R → P.IsIsometric R := by
  rintro ⟨e, hT, hC, hS, hH, hI⟩ ⟨e', hT', hC', hS', hH', hI'⟩
  exact ⟨e.trans e', fun ε h v => (congrArg e' (hT ε h v)).trans (hT' ε h _),
    fun ε h v => (congrArg e' (hC ε h v)).trans (hC' ε h _),
    fun h v => (congrArg e' (hS h v)).trans (hS' h _),
    fun k v => (congrArg e' (hH k v)).trans (hH' k _),
    fun v => (congrArg e' (hI v)).trans (hI' _)⟩

/-- A pair is a direct sum of two others when it is isometric to their sum. -/
lemma isDirectSum_iff_isIsometric {S P Q : MomentumPair L d} :
    S.IsDirectSum P Q ↔ S.IsIsometric (P.sum Q) := by
  have key (A : P.space.carrier →L[ℂ] P.space.carrier) (B : Q.space.carrier →L[ℂ] Q.space.carrier)
      (v : (P.space.sum Q.space).carrier) : diag A B v = WithLp.toLp 2 (A (left v), B (right v)) :=
    ext_sum (left_diag ..) (right_diag ..)
  refine exists_congr fun e => and_congr_right' (and_congr_right' (and_congr_right'
    (and_congr (forall₂_congr fun k v => ?_) (forall_congr' fun v => ?_))))
  · exact (Eq.congr_right (key _ _ _)).symm
  · exact (Eq.congr_right (key _ _ _)).symm

lemma IsIsometric.sum {P P' Q Q' : MomentumPair L d} :
    P.IsIsometric P' → Q.IsIsometric Q' → (P.sum Q).IsIsometric (P'.sum Q') := by
  rintro ⟨e, hT, hC, hS, hH, hI⟩ ⟨e', hT', hC', hS', hH', hI'⟩
  let f : (P.sum Q).space.carrier ≃ₗᵢ[ℂ] (P'.sum Q').space.carrier := e.withLpProdCongr 2 e'
  refine ⟨f, fun ε h v => ext_sum (hT ε h _) (hT' ε h _),
    fun ε h v => ext_sum (hC ε h _) (hC' ε h _), fun h v => ext_sum (hS h _) (hS' h _),
    fun k v => ext_sum ?_ ?_, fun v => ext_sum ?_ ?_⟩
  · exact (congrArg e (left_hamiltonian_sum P Q k v)).trans
      ((hH k _).trans (left_hamiltonian_sum P' Q' k (f v)).symm)
  · exact (congrArg e' (right_hamiltonian_sum P Q k v)).trans
      ((hH' k _).trans (right_hamiltonian_sum P' Q' k (f v)).symm)
  · exact (congrArg e (left_atInfinity_sum P Q v)).trans
      ((hI _).trans (left_atInfinity_sum P' Q' (f v)).symm)
  · exact (congrArg e' (right_atInfinity_sum P Q v)).trans
      ((hI' _).trans (right_atInfinity_sum P' Q' (f v)).symm)

lemma isIsometric_sum_comm (P Q : MomentumPair L d) : (P.sum Q).IsIsometric (Q.sum P) := by
  let f : (P.sum Q).space.carrier ≃ₗᵢ[ℂ] (Q.sum P).space.carrier := .withLpProdComm 2 ℂ _ _
  exact ⟨f, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun k v => ext_sum
      ((right_hamiltonian_sum P Q k v).trans (left_hamiltonian_sum Q P k (f v)).symm)
      ((left_hamiltonian_sum P Q k v).trans (right_hamiltonian_sum Q P k (f v)).symm),
    fun v => ext_sum ((right_atInfinity_sum P Q v).trans (left_atInfinity_sum Q P (f v)).symm)
      ((left_atInfinity_sum P Q v).trans (right_atInfinity_sum Q P (f v)).symm)⟩

lemma isIsometric_sum_assoc (P Q R : MomentumPair L d) :
    ((P.sum Q).sum R).IsIsometric (P.sum (Q.sum R)) := by
  let f : ((P.sum Q).sum R).space.carrier ≃ₗᵢ[ℂ] (P.sum (Q.sum R)).space.carrier :=
    .withLpProdAssoc 2 ℂ _ _ _
  refine ⟨f, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun k v => ext_sum ?_ (ext_sum ?_ ?_), fun v => ext_sum ?_ (ext_sum ?_ ?_)⟩
  · exact (congrArg (left (V := P.space)) (left_hamiltonian_sum (P.sum Q) R k v)).trans
      ((left_hamiltonian_sum P Q k _).trans (left_hamiltonian_sum P (Q.sum R) k (f v)).symm)
  · exact (congrArg (right (V := P.space)) (left_hamiltonian_sum (P.sum Q) R k v)).trans
      ((right_hamiltonian_sum P Q k _).trans ((congrArg (left (V := Q.space))
        (right_hamiltonian_sum P (Q.sum R) k (f v))).trans (left_hamiltonian_sum Q R k _)).symm)
  · exact (right_hamiltonian_sum (P.sum Q) R k v).trans ((congrArg (right (V := Q.space))
      (right_hamiltonian_sum P (Q.sum R) k (f v))).trans (right_hamiltonian_sum Q R k _)).symm
  · exact (congrArg (left (V := P.space)) (left_atInfinity_sum (P.sum Q) R v)).trans
      ((left_atInfinity_sum P Q _).trans (left_atInfinity_sum P (Q.sum R) (f v)).symm)
  · exact (congrArg (right (V := P.space)) (left_atInfinity_sum (P.sum Q) R v)).trans
      ((right_atInfinity_sum P Q _).trans ((congrArg (left (V := Q.space))
        (right_atInfinity_sum P (Q.sum R) (f v))).trans (left_atInfinity_sum Q R _)).symm)
  · exact (right_atInfinity_sum (P.sum Q) R v).trans ((congrArg (right (V := Q.space))
      (right_atInfinity_sum P (Q.sum R) (f v))).trans (right_atInfinity_sum Q R _)).symm

/-- A homotopy is carried along by an isometry. -/
lemma Homotopic.exists_isIsometric {P Q P' : MomentumPair L d} (h : P.Homotopic Q)
    (h' : P.IsIsometric P') : ∃ Q', P'.Homotopic Q' ∧ Q.IsIsometric Q' := by
  obtain ⟨V, H, Hl, h, hl, R, hR, rfl, rfl⟩ := h
  obtain ⟨V', H', I', hH', hI', hR'⟩ := P'
  obtain ⟨e, hT, hC, hS, hH, hI⟩ := h'
  change V.carrier ≃ₗᵢ[ℂ] V'.carrier at e
  let c (A : V.carrier →L[ℂ] V.carrier) : V'.carrier →L[ℂ] V'.carrier :=
    (e.toContinuousLinearEquiv : V.carrier →L[ℂ] V'.carrier).comp
      (A.comp (e.symm.toContinuousLinearEquiv : V'.carrier →L[ℂ] V.carrier))
  have hc : Continuous c := by fun_prop
  have adm {K : Type} [Neg K] {F : K → V.carrier →L[ℂ] V.carrier} (hF : V.IsAdmissible F) :
      V'.IsAdmissible fun k => c (F k) := by
    refine ⟨fun k => ⟨fun x y => ?_, e.bijective.comp ((hF.1 k).2.comp e.symm.bijective)⟩,
      fun ε h k v => ?_, fun ε h k v => ?_, fun h k v => ?_⟩
    · exact (e.inner_map_eq_flip _ _).trans (((hF.1 k).1 _ _).trans
        (e.symm.inner_map_eq_flip _ _))
    · exact (hT ε h _).symm.trans (congrArg e ((hF.2.1 ε h k _).trans
        (congrArg (F (-k)) (e.eq_symm_apply.2 ((hT ε h _).trans
          (congrArg (V'.timeReversalOp ε h) (e.apply_symm_apply v)))))))
    · exact (hC ε h _).symm.trans ((congrArg e (hF.2.2.1 ε h k _)).trans ((map_neg e _).trans
        (congrArg (fun w => -e (F (-k) w)) (e.eq_symm_apply.2 ((hC ε h _).trans
          (congrArg (V'.particleHoleOp ε h) (e.apply_symm_apply v)))))))
    · exact (hS h _).symm.trans ((congrArg e (hF.2.2.2 h k _)).trans ((map_neg e _).trans
        (congrArg (fun w => -e (F k w)) (e.eq_symm_apply.2 ((hS h _).trans
          (congrArg (V'.chiralOp h) (e.apply_symm_apply v)))))))
  refine ⟨⟨V', ⟨fun k => c (H (1, k)), by fun_prop⟩, c (Hl 1), adm (h 1), adm (hl 1), R,
      fun k hk => congrArg c (hR 1 k hk)⟩,
    ⟨V', ⟨fun x => c (H x), by fun_prop⟩, ⟨fun t => c (Hl t), by fun_prop⟩, fun t => adm (h t),
      fun t => adm (hl t), R, fun t k hk => congrArg c (hR t k hk), ?_, rfl⟩,
    e, hT, hC, hS, fun k v => ?_, fun v => ?_⟩
  · congr 1
    · ext k v
      exact (congrArg (H' k) (e.apply_symm_apply v)).symm.trans (hH k _).symm
    · ext v
      exact (congrArg I' (e.apply_symm_apply v)).symm.trans (hI _).symm
  · exact congrArg (fun w => e (H (1, k) w)) (e.symm_apply_apply v).symm
  · exact congrArg (fun w => e (Hl 1 w)) (e.symm_apply_apply v).symm

lemma Homotopic.sum {P P' Q Q' : MomentumPair L d} (h : P.Homotopic P') (h' : Q.Homotopic Q') :
    (P.sum Q).Homotopic (P'.sum Q') := by
  obtain ⟨V, H, Hl, h, hl, R, hR, rfl, rfl⟩ := h
  obtain ⟨W, G, Gl, g, gl, R', hR', rfl, rfl⟩ := h'
  refine ⟨V.sum W, ⟨fun x => diag (H x) (G x), ?_⟩, ⟨fun t => diag (Hl t) (Gl t), ?_⟩,
    fun t => isAdmissible_diag (h t) (g t), fun t => isAdmissible_diag (hl t) (gl t), max R R',
    fun t k hk => congrArg₂ diag (hR t k ((le_max_left ..).trans_lt hk))
      (hR' t k ((le_max_right ..).trans_lt hk)), rfl, rfl⟩
  · have e := ClassSpace.continuous_diag.comp (H.continuous.prodMk G.continuous)
    exact e
  · have e := ClassSpace.continuous_diag.comp (Hl.continuous.prodMk Gl.continuous)
    exact e

/-- The opposite pair on the opposite system. -/
noncomputable def opposite (P : MomentumPair L d) : MomentumPair L d where
  space := P.space.opposite
  hamiltonian := (-P.hamiltonian : C(_, P.space.carrier →L[ℂ] P.space.carrier))
  atInfinity := (-P.atInfinity : P.space.carrier →L[ℂ] P.space.carrier)
  isAdmissible := isAdmissible_opposite P.isAdmissible
  isAdmissible_atInfinity := isAdmissible_opposite P.isAdmissible_atInfinity
  eventually_eq := P.eventually_eq.imp fun _ h k hk => congrArg Neg.neg (h k hk)

/-- A pair that anticommutes with a constant one is homotopic to it. -/
lemma homotopic_of_anticommute {P : MomentumPair L d} {X : P.space.carrier →L[ℂ] P.space.carrier}
    (hX : P.space.IsAdmissible fun _ : EuclideanSpace ℝ (Fin d) => X)
    (h : ∀ k v, P.hamiltonian k (X v) = -X (P.hamiltonian k v))
    (h' : ∀ v, P.atInfinity (X v) = -X (P.atInfinity v)) :
    P.Homotopic ⟨P.space, .const _ X, X, hX, hX, 0, fun _ _ => rfl⟩ := by
  obtain ⟨V, H, J, hH, hJ, r, hr⟩ := P
  have ne (t : I) : (σ t : ℝ) ≠ 0 ∨ (t : ℝ) ≠ 0 := by
    by_contra! e
    linarith [unitInterval.coe_symm_eq t]
  refine ⟨V, ⟨fun x => ((σ x.1 : ℝ) : ℂ) • H x.2 + ((x.1 : ℝ) : ℂ) • X, by fun_prop⟩,
    ⟨fun t => ((σ t : ℝ) : ℂ) • J + ((t : ℝ) : ℂ) • X, by fun_prop⟩,
    fun t => isAdmissible_add_smul hH hX h (ne t),
    fun t => isAdmissible_add_smul hJ hX (fun _ => h') (ne t), r, fun t k hk => ?_, ?_, ?_⟩
  · exact congrArg (fun A => ((σ t : ℝ) : ℂ) • A + ((t : ℝ) : ℂ) • X) (hr k hk)
  · congr 1
    · ext k v
      simp
    · simp
  · congr 1
    · ext k v
      simp
    · simp

/-- The sum of a pair and its opposite is homotopic to a trivial pair. -/
lemma exists_isTrivial_homotopic (P : MomentumPair L d) :
    ∃ N : MomentumPair L d, N.IsTrivial ∧ (P.sum P.opposite).Homotopic N :=
  ⟨_, fun _ => rfl, homotopic_of_anticommute (P := P.sum P.opposite)
    (isAdmissible_exchange P.space _) (fun k => diag_exchange (P.hamiltonian k))
    (diag_exchange P.atInfinity)⟩

lemma equivalence_exists_isIsometric :
    Equivalence fun P Q : MomentumPair L d => ∃ R, P.IsIsometric R ∧ R.Homotopic Q where
  refl P := ⟨P, .refl P, equivalence_homotopic.refl P⟩
  symm := fun ⟨_, h, h'⟩ =>
    have ⟨S, i, i'⟩ := h'.exists_isIsometric h.symm
    ⟨S, i', equivalence_homotopic.symm i⟩
  trans := fun ⟨_, h, h'⟩ ⟨_, i, i'⟩ =>
    have ⟨S, j, j'⟩ := (equivalence_homotopic.symm h').exists_isIsometric i
    ⟨S, h.trans j', equivalence_homotopic.trans (equivalence_homotopic.symm j) i'⟩

end MomentumPair

end AltlandZirnbauer
