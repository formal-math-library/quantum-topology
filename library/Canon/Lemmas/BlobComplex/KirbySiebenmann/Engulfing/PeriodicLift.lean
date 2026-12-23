/-
Periodic homeomorphisms from homeomorphisms of the compact quotient.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Lift
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.TorusQuotient

/-!
# Lifting homeomorphisms of the compact quotient of a torus manifold

A homeomorphism of the compact quotient that moves no point near the boundary comes from a periodic
homeomorphism of the torus manifold that moves no point far from the plane of the periodic
directions.

* `KirbySiebenmann.IsFlatOutside.isPreconnected_boxPart`: the part near the boundary is connected.
* `KirbySiebenmann.IsTorusManifold.exists_periodicLift`: the lift.
-/

open Function Set Topology PLBlob

namespace KirbySiebenmann

variable {V : Type*} [NormedAddCommGroup V] {W : Set ((Fin 5 → ℝ) × V)} {r R : ℝ}

/-- The part over the points of a cube that are far from the plane of the periodic directions is
connected. -/
theorem IsFlatOutside.isPreconnected_boxPart (hW : IsFlatOutside W) (hr : 1 ≤ r) :
    IsPreconnected {p : boxPart R W | IsFar r p.1.1} := by
  have h3 {y : Fin 3 → ℝ} {t : ℝ} (h : t ≤ ‖y‖) : t ≤ |y 0| ∨ t ≤ |y 1| ∨ t ≤ |y 2| := by
    by_contra! h'
    refine h.not_gt ((pi_norm_lt_iff ((abs_nonneg _).trans_lt h'.1)).2 fun i => ?_)
    fin_cases i
    exacts [h'.1, h'.2.1, h'.2.2]
  let f (z : (Fin 3 → ℝ) × ℝ × ℝ) : (Fin 5 → ℝ) × V := (![z.1 0, z.1 1, z.2.1, z.2.2, z.1 2], 0)
  let C : Set ((Fin 3 → ℝ) × ℝ × ℝ) := {y : Fin 3 → ℝ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R} ×ˢ univ
  have hC : IsPreconnected C := by
    refine .prod ?_ isPreconnected_univ
    have := (isPreconnected_sphere (E := Fin 3 → ℝ) (by simp) 0 1).prod
      (isPreconnected_Icc (a := r) (b := R))
    convert this.image (fun z => z.2 • z.1) (by fun_prop) using 1
    ext y
    refine ⟨fun h => ?_, ?_⟩
    · have h0 : 0 < ‖y‖ := by linarith [h.1]
      exact ⟨(‖y‖⁻¹ • y, ‖y‖), ⟨by simp [norm_smul, h0.ne'], h⟩, smul_inv_smul₀ h0.ne' y⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have h0 : 0 ≤ t := by linarith [ht.1]
      simpa [norm_smul, mem_sphere_zero_iff_norm.1 hy, abs_of_nonneg h0] using ht
  have hf (z) (hz : z ∈ C) : f z ∈ boxPart R W :=
    ⟨(hW.mem_iff (f z).1 _ (h3 (hr.trans hz.1.1))).2 rfl, (norm_le_pi_norm z.1 0).trans hz.1.2,
      (norm_le_pi_norm z.1 1).trans hz.1.2, (norm_le_pi_norm z.1 2).trans hz.1.2⟩
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
  convert isPreconnected_range (f := fun z : C => (⟨f z, hf z z.2⟩ : boxPart R W)) ?_
  · ext ⟨⟨x, v⟩, hp, h0, h1, h4⟩
    refine ⟨fun h => ?_, ?_⟩
    · have hv : v = 0 := (hW.mem_iff x v (h.imp hr.trans (.imp hr.trans hr.trans))).1 hp
      refine ⟨⟨(![x 0, x 1, x 4], x 2, x 3), ⟨?_, ?_⟩, trivial⟩, Subtype.ext (Prod.ext ?_ hv.symm)⟩
      · exact h.elim (fun h => h.trans (norm_le_pi_norm ![x 0, x 1, x 4] 0)) fun h => h.elim
          (fun h => h.trans (norm_le_pi_norm ![x 0, x 1, x 4] 1)) fun h =>
            h.trans (norm_le_pi_norm ![x 0, x 1, x 4] 2)
      · refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans h0)).2 fun i => ?_
        fin_cases i
        exacts [h0, h1, h4]
      · ext i
        fin_cases i <;> rfl
    · rintro ⟨z, hz⟩
      rw [← hz]
      exact h3 z.2.1.1
  · refine Continuous.subtype_mk (.prodMk (continuous_pi fun i => ?_) continuous_const) _
    fin_cases i <;> simp <;> fun_prop

variable [NormedSpace ℝ V]

/-- **Lifting.**  A homeomorphism of the compact quotient that is the identity off a compact set
without boundary points comes from a periodic homeomorphism of the torus manifold that is the
identity far out. -/
theorem IsTorusManifold.exists_periodicLift [FiniteDimensional ℝ V] (hW : IsTorusManifold W)
    [SimplyConnectedSpace W] (hR : 1 < R) {X : Manifold 5}
    (e : PLHomeo (toQuotient V '' boxPart R W) X.carrier)
    (he : ∀ p : boxPart R W, e (imageFactorization (toQuotient V) _ p) ∈ X.rim ↔ IsFar R p.1.1)
    (g : X.Homeo X) {Z : Set X} (hZ : IsCompact Z) (hZX : Disjoint Z X.rim)
    (hg : ∀ x ∉ Z, g x = x) :
    ∃ φ : PLHomeo W W, (∀ (p q : W) (i : Fin 5) (n : ℤ), i = 2 ∨ i = 3 →
      q.1 = p.1 + (Pi.single i (n : ℝ), 0) → (φ q).1 = (φ p).1 + (Pi.single i (n : ℝ), 0)) ∧
      (∀ p : W, IsFar R p.1.1 → φ p = p) ∧ ∀ p : boxPart R W,
        ∃ hp : (φ ⟨p, p.2.1⟩).1 ∈ boxPart R W, e (imageFactorization (toQuotient V) _ ⟨_, hp⟩) =
          g (e (imageFactorization (toQuotient V) _ p)) := by
  have := hW.simplyConnectedSpace_boxPart hR.le
  obtain ⟨r, hr1, hrR, hr⟩ : ∃ r, 1 ≤ r ∧ r < R ∧ ∀ p : boxPart R W, IsFar r p.1.1 →
      e (imageFactorization (toQuotient V) _ p) ∉ Z := by
    let ρ (y : X) : ℝ :=
      max |(e.symm y).1.1.1 0| (max |(e.symm y).1.1.1 1| |(e.symm y).1.1.1 4|)
    have hρ : Continuous ρ := by fun_prop
    have h0 (p : boxPart R W) (r : ℝ) :
        IsFar r p.1.1 ↔ r ≤ ρ (e (imageFactorization (toQuotient V) _ p)) := by
      simp [IsFar, ρ, imageFactorization, wrap]
    obtain rfl | hne := Z.eq_empty_or_nonempty
    · exact ⟨1, le_rfl, hR, fun _ _ => notMem_empty _⟩
    · obtain ⟨z, hz, hmax⟩ := hZ.exists_isMaxOn hne hρ.continuousOn
      have hzR : ρ z < R := by
        obtain ⟨p, hp⟩ := imageFactorization_surjective (e.symm z)
        have hp' : e (imageFactorization (toQuotient V) _ p) = z := by simp [hp]
        refine not_le.1 fun h => Set.disjoint_left.1 hZX hz ?_
        rw [← hp', he, h0, hp']
        exact h
      obtain ⟨r, hr, hrR⟩ := exists_between (max_lt hR hzR)
      exact ⟨r, ((le_max_left _ _).trans_lt hr).le, hrR, fun p hp hpZ =>
        (((h0 p r).1 hp).trans (hmax hpZ)).not_gt ((le_max_right _ _).trans_lt hr)⟩
  have hadd {p q : (Fin 5 → ℝ) × V} (h : q - p ∈ translations V) :
      q.1 0 = p.1 0 ∧ q.1 1 = p.1 1 ∧ q.1 4 = p.1 4 := by
    obtain ⟨m, n, h⟩ := mem_translations_iff.1 h
    rw [sub_eq_iff_eq_add'] at h
    simp [h]
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨φ, hφg, hφA, hφ⟩ := ((isWrapping_wrap _).prodMap_id V).exists_lift hW.isCocompact_boxPart
    (hW.isLocallyCube_boxPart hR) ((e.trans g).trans e.symm) (hW.isPreconnected_boxPart hr1)
    ⟨⟨(Pi.single 0 R, 0), (hW.mem_iff _ _ (Or.inl (by simp [abs_of_nonneg hR0, hR.le]))).2 rfl,
      by simp [abs_of_nonneg hR0, hR0]⟩, Or.inl (by simp [abs_of_nonneg hR0, hrR.le])⟩
    (fun x hx y hxy => by
      obtain ⟨h0, h1, h4⟩ := hadd hxy
      simpa [IsFar, h0, h1, h4] using hx) fun p hp => by
        rw [PLHomeo.trans_apply, PLHomeo.trans_apply, hg _ (hr p hp), e.symm_apply_apply]
  have hc (i : Fin 5) : Continuous fun p : (Fin 5 → ℝ) × V => |p.1 i| := by fun_prop
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_extension (W := W) (fun p hp => hp.1) φ fun p hp => by
    by_cases hpR : IsFar R p.1
    · right
      have h1 (i : Fin 5) (hi : R ≤ |p.1 i|) : ∀ᶠ y in 𝓝[W] p, r ≤ |y.1 i| :=
        ((hc i).continuousAt.continuousWithinAt.eventually (lt_mem_nhds (hrR.trans_le hi))).mono
          fun y hy => hy.le
      have h2 : ∀ᶠ y in 𝓝[W] p, IsFar r y.1 := hpR.elim (fun h => (h1 0 h).mono fun y => Or.inl)
        fun h => h.elim (fun h => (h1 1 h).mono fun y hy => Or.inr (Or.inl hy))
          fun h => (h1 4 h).mono fun y hy => Or.inr (Or.inr hy)
      exact h2.mono fun y hy hyP => hφA ⟨y, hyP⟩ hy
    · left
      simp only [IsFar, not_or, not_le] at hpR
      have h1 (i : Fin 5) (hi : |p.1 i| < R) : ∀ᶠ y in 𝓝[W] p, |y.1 i| ≤ R :=
        ((hc i).continuousAt.continuousWithinAt.eventually (gt_mem_nhds hi)).mono fun y hy => hy.le
      filter_upwards [self_mem_nhdsWithin, h1 0 hpR.1, h1 1 hpR.2.1, h1 4 hpR.2.2] with y h h0 h1 h4
      exact ⟨h, h0, h1, h4⟩
  refine ⟨Φ, fun p q i n hi hpq => ?_, fun p hp => ?_, fun p => ?_⟩
  · have hmem : (q : (Fin 5 → ℝ) × V) - p ∈ translations V := by
      rw [hpq, add_sub_cancel_left, mem_translations_iff]
      obtain rfl | rfl := hi
      exacts [⟨n, 0, by simp⟩, ⟨0, n, by simp⟩]
    have hbox : q.1 ∈ boxPart R W ↔ p.1 ∈ boxPart R W := by
      obtain ⟨h0, h1, h4⟩ := hadd hmem
      simp [boxPart, h0, h1, h4, p.2, q.2]
    by_cases hp : p.1 ∈ boxPart R W
    · have h1 := hφ ⟨q, hbox.2 hp⟩ ⟨p, hp⟩ hmem
      rw [hΦ ⟨q, hbox.2 hp⟩, hΦ ⟨p, hp⟩]
      rw [sub_eq_iff_eq_add'] at h1
      exact h1.trans (congrArg _ (sub_eq_iff_eq_add'.2 hpq))
    · rw [hΦ' p hp, hΦ' q fun h => hp (hbox.1 h), hpq]
  · by_cases hpR : p.1 ∈ boxPart R W
    · have h1 := congrArg Subtype.val (hφA ⟨p, hpR⟩ (hp.imp hrR.le.trans
        (.imp hrR.le.trans hrR.le.trans)))
      exact (hΦ ⟨p, hpR⟩).trans (Subtype.ext h1)
    · exact hΦ' p hpR
  · rw [hΦ p]
    exact ⟨(φ p).2, (congrArg e (hφg p)).trans (e.apply_symm_apply _)⟩

end KirbySiebenmann
