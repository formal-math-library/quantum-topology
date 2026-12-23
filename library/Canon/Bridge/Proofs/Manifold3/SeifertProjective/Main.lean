/-
Seifert fibrations over the projective plane with at most one exceptional fibre.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertProjective.Band
import Canon.Bridge.Proofs.Manifold3.SeifertProjective.Fillings
import Canon.Lemmas.FundamentalGroup.SphereCircleQuotient
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Topology.CircleLog

/-!
# Seifert fibrations over the projective plane

An oriented closed 3-manifold with a Seifert fibration over the projective plane with at most one
irregular point is a Seifert manifold over the sphere with three slopes, by the second fibration of
the bundle over the Möbius band, or it is covered twice by `S² × S¹`.

## Main result

* `Manifold3.SeifertFibration.exists_isSeifertManifold_or_commute_of_projectivePlane`.
-/

open Set Function Metric Topology
open scoped Manifold
open Canon (RealProjectivePlane)
open SolidTorusExtension (circleToDisc)

noncomputable section

namespace Manifold3

/-- A band with a solid torus whose meridians are the circles `σ ↦ P ((σ, 1), v)` is the quotient
of `S² × S¹` by `(y, v) ↦ (-y, v⁻¹)`. -/
theorem exists_sphereCircle_quotient {M : Type*} [TopologicalSpace M] [T2Space M]
    {P : (Circle × ℝ) × Circle → M} (hPc : Continuous P)
    (hflip : ∀ σ t v, P ((-σ, -t), v⁻¹) = P ((σ, t), v))
    (hker : ∀ x y : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 → |y.1.2| ≤ 1 → P x = P y →
      y = x ∨ y = ((-x.1.1, -x.1.2), x.2⁻¹))
    {ψ : closedBall (0 : ℂ) 1 × Circle → M} (hψ : IsClosedEmbedding ψ)
    (hcov : ∀ m, m ∈ range ψ ∨ ∃ x : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 ∧ P x = m)
    (hmeet : ∀ a (x : (Circle × ℝ) × Circle), |x.1.2| ≤ 1 → ψ a = P x →
      ‖(a.1 : ℂ)‖ = 1 ∧ |x.1.2| = 1)
    (hmer : ∀ d v : Circle, ψ (circleToDisc d, v) = P ((d, 1), v)) :
    ∃ π : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → M, Continuous π ∧ Surjective π ∧
      ∀ a b, π a = π b ↔ b = a ∨ b = (-a.1, a.2⁻¹) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let z : S → ℝ := fun y => (y : EuclideanSpace ℝ (Fin 3)) 2
  let ξ : S → ℂ := fun y =>
    ⟨(y : EuclideanSpace ℝ (Fin 3)) 0, (y : EuclideanSpace ℝ (Fin 3)) 1⟩
  have hco : ∀ i, Continuous fun y : S => (y : EuclideanSpace ℝ (Fin 3)) i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  have hzc : Continuous z := hco 2
  have hξc : Continuous ξ := Complex.equivRealProdCLM.symm.continuous.comp ((hco 0).prodMk (hco 1))
  have hzn : ∀ y, z (-y) = -z y := fun y => rfl
  have hξn : ∀ y, ξ (-y) = -ξ y := fun y => by apply Complex.ext <;> rfl
  have hsum : ∀ y, ‖ξ y‖ ^ 2 + z y ^ 2 = 1 := fun y => by
    have := mem_sphere_zero_iff_norm.1 y.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  have hext : ∀ y y', z y = z y' → ξ y = ξ y' → y = y' := fun y y' h h' => by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact congrArg Complex.re h'
    · exact congrArg Complex.im h'
    · exact h
  set k : ℝ := √3 / 2 with hk
  have hk0 : 0 < k := by positivity
  have hk2 : k ^ 2 = 3 / 4 := by rw [hk, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hin : ∀ y, 1 / 2 ≤ |z y| → ‖ξ y‖ ≤ k := fun y h => by
    refine (sq_le_sq₀ (norm_nonneg _) hk0.le).1 ?_
    rw [hk2]
    nlinarith [hsum y, sq_abs (z y), abs_nonneg (z y)]
  have hne : ∀ y, |z y| ≤ 1 / 2 → ξ y ≠ 0 := fun y h h0 => by
    have := hsum y
    rw [h0, norm_zero] at this
    nlinarith [sq_abs (z y), abs_nonneg (z y)]
  have hedge : ∀ y, |z y| = 1 / 2 → ‖ξ y‖ = k := fun y h => by
    refine (sq_eq_sq₀ (norm_nonneg _) hk0.le).1 ?_
    rw [hk2]
    nlinarith [hsum y, sq_abs (z y)]
  -- the two pieces
  let disc : S → closedBall (0 : ℂ) 1 := fun y =>
    ⟨CircleLog.retract ((k⁻¹ : ℂ) * ξ y), CircleLog.retract_mem _⟩
  have hdisc : ∀ y, 1 / 2 ≤ |z y| → (disc y : ℂ) = (k⁻¹ : ℂ) * ξ y := fun y h => by
    refine CircleLog.retract_of_mem ?_
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hk0.le, inv_mul_le_iff₀ hk0, mul_one]
    exact hin y h
  let C : S × Circle → M := fun a => ψ (disc a.1, a.2)
  have hCc : Continuous C := hψ.continuous.comp
    ((((CircleLog.continuous_retract.comp (continuous_const.mul (hξc.comp continuous_fst))
      ).subtype_mk _)).prodMk continuous_snd)
  let B : S × Circle → M := fun a => P ((Jordan.dir (ξ a.1), 2 * z a.1), a.2)
  let T : S × Circle → S × Circle := fun a => (-a.1, a.2⁻¹)
  have hTc : Continuous T := continuous_fst.neg.prodMk continuous_snd.inv
  have hdir : ∀ y, |z y| ≤ 1 / 2 → Jordan.dir (ξ (-y)) = -Jordan.dir (ξ y) := fun y h => by
    refine Circle.ext ?_
    show (Jordan.dir (ξ (-y)) : ℂ) = -(Jordan.dir (ξ y) : ℂ)
    rw [hξn, Jordan.coe_dir (neg_ne_zero.2 (hne y h)), Jordan.coe_dir (hne y h), norm_neg, neg_div]
  have hBT : ∀ a : S × Circle, |z a.1| ≤ 1 / 2 → B (T a) = B a := fun a h => by
    show P ((Jordan.dir (ξ (-a.1)), 2 * z (-a.1)), a.2⁻¹) = _
    rw [hdir _ h, hzn, mul_neg, hflip]
  have hBC : ∀ a : S × Circle, z a.1 = 1 / 2 → B a = C a := fun a h => by
    have h' : |z a.1| = 1 / 2 := by rw [h]; norm_num
    have e : disc a.1 = circleToDisc (Jordan.dir (ξ a.1)) := by
      refine Subtype.ext ?_
      show (disc a.1 : ℂ) = (Jordan.dir (ξ a.1) : ℂ)
      rw [hdisc _ h'.ge, Jordan.coe_dir (hne _ h'.le), hedge _ h', mul_comm, div_eq_mul_inv]
    simp only [B, C, e, hmer, h]
    norm_num
  let π : S × Circle → M := fun a =>
    if 1 / 2 ≤ z a.1 then C a else if z a.1 ≤ -(1 / 2) then C (T a) else B a
  have hp : ∀ a : S × Circle, 1 / 2 ≤ z a.1 → π a = C a := fun a h => if_pos h
  have hm : ∀ a : S × Circle, z a.1 ≤ -(1 / 2) → π a = C (T a) := fun a h => by
    simp only [π, if_neg (show ¬1 / 2 ≤ z a.1 by linarith), if_pos h]
  have hb : ∀ a : S × Circle, |z a.1| ≤ 1 / 2 → π a = B a := fun a h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases eq_or_lt_of_le h2 with e | e
    · rw [hp a e.ge, hBC a e]
    rcases eq_or_lt_of_le h1 with e' | e'
    · rw [hm a e'.ge, ← hBC (T a) (by show z (-a.1) = _; rw [hzn, ← e', neg_neg]), hBT a h]
    · simp only [π, if_neg (not_le.2 e), if_neg (not_le.2 e')]
  have hπT : ∀ a, π (T a) = π a := fun a => by
    rcases le_or_gt (1 / 2) (z a.1) with h | h
    · rw [hp a h, hm (T a) (by show z (-a.1) ≤ _; rw [hzn]; linarith)]
      simp [T]
    rcases le_or_gt (z a.1) (-(1 / 2)) with h' | h'
    · rw [hm a h', hp (T a) (by show _ ≤ z (-a.1); rw [hzn]; linarith)]
    · have h'' : |z a.1| ≤ 1 / 2 := abs_le.2 ⟨h'.le, h.le⟩
      rw [hb a h'', hb (T a) (by show |z (-a.1)| ≤ _; rwa [hzn, abs_neg]), hBT a h'']
  refine ⟨π, ?_, fun m => ?_, fun a b => ⟨fun h => ?_, ?_⟩⟩
  · have hzc' : Continuous fun a : S × Circle => z a.1 := hzc.comp continuous_fst
    have hBc : ContinuousOn B {a | |z a.1| ≤ 1 / 2} := by
      refine hPc.comp_continuousOn (ContinuousOn.prodMk (ContinuousOn.prodMk ?_ ?_) ?_)
      · exact Jordan.continuousOn_dir.comp (hξc.comp continuous_fst).continuousOn
          fun a ha => hne _ ha
      · exact (continuous_const.mul hzc').continuousOn
      · exact continuousOn_snd
    rw [← continuousOn_univ, show (univ : Set (S × Circle)) =
      ({a | 1 / 2 ≤ z a.1} ∪ {a | z a.1 ≤ -(1 / 2)}) ∪ {a | |z a.1| ≤ 1 / 2} from
      (eq_univ_of_forall fun a => by
        rcases le_or_gt (1 / 2) (z a.1) with h | h
        · exact Or.inl (Or.inl h)
        rcases le_or_gt (z a.1) (-(1 / 2)) with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr (abs_le.2 ⟨h'.le, h.le⟩)).symm]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed
      (hCc.continuousOn.congr hp) ((hCc.comp hTc).continuousOn.congr hm)
      (isClosed_le continuous_const hzc') (isClosed_le hzc' continuous_const)) (hBc.congr hb)
      ((isClosed_le continuous_const hzc').union (isClosed_le hzc' continuous_const))
      (isClosed_le hzc'.abs continuous_const)
  · have key : ∀ (w : ℂ) (t : ℝ), ‖w‖ ^ 2 + t ^ 2 = 1 → ∃ y : S, ξ y = w ∧ z y = t :=
      fun w t h => ⟨⟨WithLp.toLp 2 ![w.re, w.im, t], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
        rw [Complex.sq_norm, Complex.normSq_apply] at h
        simp
        linarith⟩, by apply Complex.ext <;> simp [ξ], by simp [z]⟩
    rcases hcov m with ⟨⟨⟨d, hd⟩, v⟩, rfl⟩ | ⟨⟨⟨σ, t⟩, v⟩, ht, rfl⟩
    · have hd1 : ‖d‖ ≤ 1 := mem_closedBall_zero_iff.1 hd
      have h14 : 1 / 4 ≤ 1 - (k * ‖d‖) ^ 2 := by
        rw [mul_pow, hk2]; nlinarith [norm_nonneg d]
      obtain ⟨y, hy, hy'⟩ := key ((k : ℂ) * d) √(1 - (k * ‖d‖) ^ 2) (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le,
          Real.sq_sqrt (by linarith), add_sub_cancel])
      have hyz : 1 / 2 ≤ z y := by
        rw [hy', Real.le_sqrt (by norm_num) (by linarith)]; linarith
      refine ⟨(y, v), (hp (y, v) hyz).trans (congrArg (fun e => ψ (e, v)) (Subtype.ext ?_))⟩
      rw [hdisc y (hyz.trans (le_abs_self _)), hy, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hk0.ne'), one_mul]
    · have ht2 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
      have hs : 0 < √(1 - (t / 2) ^ 2) := Real.sqrt_pos.2 (by rw [div_pow]; linarith)
      obtain ⟨y, hy, hy'⟩ := key ((√(1 - (t / 2) ^ 2) : ℂ) * σ) (t / 2) (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Circle.norm_coe, mul_one,
          Real.sq_sqrt (Real.sqrt_pos.1 hs).le]
        ring)
      have hyz : |z y| ≤ 1 / 2 := by
        rw [hy', abs_div, abs_two]; linarith
      refine ⟨(y, v), (hb (y, v) hyz).trans ?_⟩
      have e : Jordan.dir (ξ y) = σ := by
        refine Circle.ext ?_
        rw [Jordan.coe_dir (hne y hyz), hy, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs.le, Circle.norm_coe, mul_one,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hs.ne')]
      simp only [B, e, hy', mul_div_cancel₀ t (two_ne_zero' ℝ)]
  · -- move both points to the upper half
    have up : ∀ a b : S × Circle, 0 ≤ z a.1 → 0 ≤ z b.1 → π a = π b → b = a ∨ b = T a := by
      intro a b ha hb' h
      rcases le_or_gt (z a.1) (1 / 2) with h1 | h1 <;> rcases le_or_gt (z b.1) (1 / 2) with h2 | h2
      · have ha' : |z a.1| ≤ 1 / 2 := by rwa [abs_of_nonneg ha]
        have hb'' : |z b.1| ≤ 1 / 2 := by rwa [abs_of_nonneg hb']
        rw [hb a ha', hb b hb''] at h
        have key : ∀ y y' : S, |z y| ≤ 1 / 2 → |z y'| ≤ 1 / 2 → z y = z y' →
            Jordan.dir (ξ y) = Jordan.dir (ξ y') → y = y' := fun y y' hy hy' hz hd => by
          have hn : ‖ξ y‖ = ‖ξ y'‖ := by
            refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
            have h1 := hsum y
            have h2 := hsum y'
            rw [← hz] at h2
            linarith
          have h3 := congrArg Subtype.val hd
          rw [Jordan.coe_dir (hne y hy), Jordan.coe_dir (hne y' hy'), hn,
            div_left_inj' (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne y' hy')))] at h3
          exact hext _ _ hz h3
        have hab : |2 * z a.1| ≤ 1 ∧ |2 * z b.1| ≤ 1 := by
          constructor <;> rw [abs_mul, abs_two] <;> linarith
        rcases hker _ _ hab.1 hab.2 h with e | e <;> simp only [Prod.mk.injEq] at e <;>
          obtain ⟨⟨e1, e2⟩, e3⟩ := e
        · exact Or.inl (Prod.ext (key _ _ hb'' ha' (by linarith) e1) e3)
        · refine Or.inr (Prod.ext (key _ _ hb'' ?_ ?_ ?_) e3)
          · show |z (-a.1)| ≤ 1 / 2
            rwa [hzn, abs_neg]
          · show z b.1 = z (-a.1)
            rw [hzn]; linarith
          · show _ = Jordan.dir (ξ (-a.1))
            rw [hdir _ ha']; exact e1
      · exfalso
        rw [hb a (by rwa [abs_of_nonneg ha]), hp b h2.le] at h
        have h3 := (hmeet _ _ (by rw [abs_mul, abs_two, abs_of_nonneg ha]; linarith) h.symm).1
        rw [hdisc _ (h2.le.trans (le_abs_self _)), norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hk0.le, inv_mul_eq_one₀ hk0.ne'] at h3
        nlinarith [hsum b.1]
      · exfalso
        rw [hp a h1.le, hb b (by rwa [abs_of_nonneg hb'])] at h
        have h3 := (hmeet _ _ (by rw [abs_mul, abs_two, abs_of_nonneg hb']; linarith) h).1
        rw [hdisc _ (h1.le.trans (le_abs_self _)), norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hk0.le, inv_mul_eq_one₀ hk0.ne'] at h3
        nlinarith [hsum a.1]
      · rw [hp a h1.le, hp b h2.le] at h
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hψ.injective h)
        have e3 := congrArg Subtype.val e1
        simp only [hdisc _ (h1.le.trans (le_abs_self _)),
          hdisc _ (h2.le.trans (le_abs_self _))] at e3
        have e4 := mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.2 hk0.ne')) e3
        refine Or.inl (Prod.ext (hext _ _ ?_ e4.symm) e2.symm)
        refine (sq_eq_sq₀ hb' ha).1 ?_
        have h3 := hsum a.1
        have h4 := hsum b.1
        rw [← e4] at h4
        linarith
    have hTT : ∀ a, T (T a) = a := fun a => by simp [T]
    have hTz : ∀ a : S × Circle, z a.1 < 0 → 0 ≤ z (T a).1 := fun a ha => by
      show 0 ≤ z (-a.1)
      rw [hzn]; linarith
    rcases le_or_gt 0 (z a.1) with ha | ha <;> rcases le_or_gt 0 (z b.1) with hb' | hb'
    · exact up a b ha hb' h
    · rcases up a (T b) ha (hTz b hb') (h.trans (hπT b).symm) with e | e
      · exact Or.inr ((hTT b).symm.trans (congrArg T e))
      · exact Or.inl ((hTT b).symm.trans ((congrArg T e).trans (hTT a)))
    · rcases up (T a) b (hTz a ha) hb' ((hπT a).trans h) with e | e
      · exact Or.inr e
      · exact Or.inl (e.trans (hTT a))
    · rcases up (T a) (T b) (hTz a ha) (hTz b hb') ((hπT a).trans (h.trans (hπT b).symm)) with e | e
      · exact Or.inl ((hTT b).symm.trans ((congrArg T e).trans (hTT a)))
      · exact Or.inr ((hTT b).symm.trans (congrArg T (e.trans (hTT a))))
  · rintro (rfl | rfl)
    · rfl
    · exact (hπT a).symm

/-- **The base a projective plane.**  An oriented closed 3-manifold with a Seifert fibration over
the projective plane with at most one irregular point is a Seifert manifold over the sphere with
three slopes, or a homomorphism of its fundamental group to a group in which every element of
square one is central has commutative range. -/
theorem SeifertFibration.exists_isSeifertManifold_or_commute_of_projectivePlane {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (S : SeifertFibration M) (o : Manifold.Orientation (𝓡 3) M)
    (hB : Nonempty (Quotient S.fibres ≃ₜ RealProjectivePlane))
    (hle : S.regularPartᶜ.encard ≤ 1) {G : Type*} [Group G]
    (hG : ∀ g : G, g * g = 1 → ∀ g', Commute g g') :
    (∃ r : List ℚ, r.length = 3 ∧ IsSeifertManifold 0 0 r M) ∨
      ∀ (x : M) (f : FundamentalGroup M x →* G) a b, Commute (f a) (f b) := by
  obtain ⟨p, q, φ, P, -, hpq, hφ, hPc, hflip, hker, hcov, hmeet, hbd, hcore⟩ :=
    S.exists_band_and_tube o hB hle
  rcases exists_isSeifertManifold_or_meridian hPc hflip hker hφ hpq hcov hmeet hbd hcore with
    ⟨r₀, r₁, r₂, -, -, h⟩ | ⟨ψ, hψ, hψr, hψmeet, hmer⟩
  · exact Or.inl ⟨[r₀, r₁, r₂], rfl, h⟩
  · refine Or.inr fun x f a b => ?_
    obtain ⟨π, hπ, hs, hπker⟩ := exists_sphereCircle_quotient hPc hflip hker hψ
      (by rwa [hψr]) hψmeet hmer
    exact FundamentalGroup.commute_map_of_sphereCircle_quotient hπ hs hπker hG f a b

end Manifold3

end
