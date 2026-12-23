/-
The Maslov index of a disc with a constant crossing added.
-/
import Canon.Lemmas.FloerAnalysis.Stab.AppendFrame
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# The Maslov index of a glued disc

The determinants of the tangent lines of the new tori in the glued frame are those of the old
ones times the constant tangent vector of the new curve at `c`, and the corner angles change by
the same angle at both ends, so the glued disc and the glued class have the index of the old ones.

## Main results

* `FloerAnalysis.Stab.hasMaslovIndex_glueDisk`: the index of the glued disc.
* `FloerAnalysis.Stab.hasClassMaslovIndex_glueDisk_iff`: the index of its class.
-/

open Set Metric SymmetricProductSpace Filter Topology HeegaardFloer

open scoped Manifold ContDiff

namespace FloerAnalysis.Stab

/-- The angle between two lines is unchanged when both are turned by one complex factor. -/
theorem lineAngle_mul_left {α : ℂ} (hα : α ≠ 0) (v w : ℂ) :
    lineAngle (α * v) (α * w) = lineAngle v w := by
  simp only [lineAngle, mul_div_mul_left _ _ hα]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d : ℕ} {e : OpenPartialHomeomorph S S'} {W : Set S'} {c : S'}
  (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)

include he hes

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The derivative of a biholomorphism at a point is a factor that is not zero, and that of the
inverse undoes it. -/
theorem mfderiv_eq_mul {p : S} (hp : p ∈ e.source) :
    ∃ α : ℂ, α ≠ 0 ∧ (∀ τ : ℂ, (mfderiv 𝓘(ℂ) 𝓘(ℂ) e p τ : ℂ) = α * τ) ∧
      ∀ τ : ℂ, (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm (e p) (mfderiv 𝓘(ℂ) 𝓘(ℂ) e p τ) : ℂ) = τ := by
  have hd : e.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨he.mdifferentiableOn (by simp), hes.mdifferentiableOn (by simp)⟩
  have hinv : ∀ τ : ℂ,
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm (e p) (mfderiv 𝓘(ℂ) 𝓘(ℂ) e p τ) : ℂ) = τ :=
    fun τ => DFunLike.congr_fun (hd.symm_comp_deriv hp) τ
  set L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) e p with hL
  refine ⟨L 1, fun h0 => ?_, fun τ => ?_, hinv⟩
  · set L' : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm (e p) with hL'
    have h1 : L' (L 1) = 1 := hinv 1
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  · show L τ = _
    conv_lhs => rw [← mul_one τ, ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]

variable {hW : IsOpen W} {hd : Disjoint e.target W} {a b : Fin d → Set S} {A B : Set S'}
  {τA τB : ℂ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {x y : SymmetricProductSpace S d}

/-- An angle of an old torus along a glued disc is, up to a constant, an angle of the new one. -/
theorem exists_isBoundaryAngle_gluedFrame (hc : c ∈ W) (hca : c ∈ A)
    (hτ : IsTangentVector A c τA) (hτ0 : τA ≠ 0) (ha : ∀ k, a k ⊆ e.source)
    (hs : ∀ z, ∀ p ∈ points (u z), p ∈ e.source) {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ} (hϑ : IsBoundaryAngle mk a u Ψ t₀ t₁ ϑ) :
    IsBoundaryAngle mk (Fin.cons A fun k => e '' a k) (glueDisk e c u)
      (gluedFrame hW hd (diskExtension (glueDisk e c u)) Ψ) t₀ t₁
      fun t => ϑ t + 2 * τA.arg := by
  obtain ⟨hcont, P, τ, D, hD⟩ := hϑ
  refine ⟨hcont.add continuousOn_const, fun t => Fin.cons c fun k => e (P t k),
    fun t => Fin.cons τA fun k => (mfderiv 𝓘(ℂ) 𝓘(ℂ) e (P t k) (τ t k) : ℂ),
    fun t => τA * D t, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD t ht
  set z := Complex.exp (t * Complex.I) with hz
  have hP : ∀ k, P t k ∈ e.source := fun k => ha k (h2 k).1
  have hcur : mk (Fin.cons c fun k => e (P t k)) = diskExtension (glueDisk e c u) z := by
    rw [show (fun k => e (P t k)) = e ∘ P t from rfl, ← gluePoint_mk, h1]
    simp only [diskExtension]
    split_ifs <;> exact (glueDisk_apply hs _).symm
  refine ⟨hcur, fun k => ?_, ?_, mul_ne_zero hτ0 h4, ?_⟩
  · refine k.cases ⟨hca, hτ⟩ fun i => ?_
    have hm : MapsTo e (a i) (e '' a i) := mapsTo_image _ _
    exact ⟨hm (h2 i).1, isTangentVector_image hm
      ((he.contMDiffAt (e.open_source.mem_nhds (hP i))).mdifferentiableAt (by simp)) (h2 i).2⟩
  · set M := Matrix.of fun i k => (Ψ z) (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ))
      𝓘(ℂ, Fin d → ℂ) (mk : (Fin d → S) → SymmetricProductSpace S d) (P t)
      (Pi.single k (τ t k))) i with hM
    have hcol : ∀ v : Fin (d + 1) → ℂ,
        gluedFrame hW hd (diskExtension (glueDisk e c u)) Ψ z
          (mfderiv (ModelWithCorners.pi fun _ : Fin (d + 1) => 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
            (mk : (Fin (d + 1) → S') → SymmetricProductSpace S' (d + 1))
            (Fin.cons c fun k => e (P t k)) v) =
          Fin.cons (v 0) (Ψ z (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ))
            𝓘(ℂ, Fin d → ℂ) (mk : (Fin d → S) → SymmetricProductSpace S d) (P t)
            fun k => (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm (e (P t k)) (v k.succ) : ℂ))) := by
      intro v
      obtain ⟨ho, hn⟩ := mfderiv_parts_mk (hW := hW) (h := hd) he hes
        (P := Fin.cons c fun k => e (P t k)) (by simpa using hc)
        (fun k => by simpa using e.map_source (hP k)) v
      have hsimp : (fun k => e.symm ((Fin.cons c fun k => e (P t k) : Fin (d + 1) → S') k.succ)) =
          P t := funext fun k => by simp [e.left_inv (hP k)]
      rw [hsimp] at ho
      rw [gluedFrame, ← hcur]
      exact congrArg₂ (fun (r : ℂ) (w : Fin d → ℂ) => (Fin.cons r (Ψ z w) : Fin (d + 1) → ℂ)) hn ho
    set τ' : Fin (d + 1) → ℂ :=
      Fin.cons τA fun k => (mfderiv 𝓘(ℂ) 𝓘(ℂ) e (P t k) (τ t k) : ℂ) with hτ'
    set M' := Matrix.of fun i k => gluedFrame hW hd (diskExtension (glueDisk e c u)) Ψ z
      (mfderiv (ModelWithCorners.pi fun _ : Fin (d + 1) => 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
        (mk : (Fin (d + 1) → S') → SymmetricProductSpace S' (d + 1))
        (Fin.cons c fun k => e (P t k)) (Pi.single k (τ' k))) i with hM'
    show τA * D t = M'.det
    have e1 : M' 0 0 = τA :=
      (congrFun (hcol _) 0).trans ((Fin.cons_zero _ _).trans (Pi.single_eq_same _ _))
    have e2 : ∀ k : Fin d, M' 0 k.succ = 0 := fun k =>
      (congrFun (hcol _) 0).trans
        ((Fin.cons_zero _ _).trans (Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm _))
    have e3 : M'.submatrix Fin.succ Fin.succ = M := by
      funext i k
      refine (congrFun (hcol _) i.succ).trans ((Fin.cons_succ _ _ _).trans ?_)
      refine congrArg (fun w : Fin d → ℂ => Ψ z (mfderiv (ModelWithCorners.pi fun _ : Fin d =>
        𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) (mk : (Fin d → S) → SymmetricProductSpace S d) (P t) w) i)
        (funext fun j => ?_)
      rcases eq_or_ne j k with rfl | hj
      · rw [Pi.single_eq_same, Pi.single_eq_same]
        obtain ⟨α, -, -, hinv⟩ := mfderiv_eq_mul he hes (hP j)
        exact hinv _
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (fun h => hj (Fin.succ_injective _ h))]
        exact map_zero _
    rw [h3, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero,
      Fin.succAbove_zero, e1, e3, Fin.val_zero, pow_zero, one_mul]
    intro k _
    rw [e2, mul_zero, zero_mul]
  · have hτsq : τA ^ 2 = ((‖τA‖ ^ 2 : ℝ) : ℂ) * Complex.exp ((2 * τA.arg : ℝ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I τA]
      rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
      push_cast
      ring_nf
    show (τA * D t) ^ 2 = _
    rw [mul_pow, h5, hτsq, norm_mul, mul_pow, Complex.ofReal_mul, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    push_cast
    ring

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- A corner angle at an old point gives one at the glued point. -/
theorem isCornerAngle_gluePoint (hca : c ∈ A) (hτ : IsTangentVector A c τA)
    (hτ0 : τA ≠ 0) (hτ' : IsTangentVector B c τB) (hτ0' : τB ≠ 0) (ha : ∀ k, a k ⊆ e.source)
    {Θ : ℝ} (h : IsCornerAngle mk a b x Θ) :
    IsCornerAngle mk (Fin.cons A fun k => e '' a k) (Fin.cons B fun k => e '' b k)
      (gluePoint e (x, c)) (lineAngle τA τB + Θ) := by
  obtain ⟨p, ta, tb, hp, hk, hΘ⟩ := h
  choose α hα hmul _ using fun k => mfderiv_eq_mul he hes (ha k (hk k).1)
  refine ⟨Fin.cons c fun k => e (p k), Fin.cons τA fun k => α k * ta k,
    Fin.cons τB fun k => α k * tb k, ?_, fun k => ?_, ?_⟩
  · rw [show (fun k => e (p k)) = e ∘ p from rfl, ← gluePoint_mk, hp]
  · refine k.cases ?_ fun i => ?_
    · simp only [Fin.cons_zero]
      refine ⟨hca, hτ, hτ0, ?_, hτ0'⟩
      obtain ⟨γ, g1, g2, g3, g4⟩ := hτ'
      exact ⟨γ, g1, fun t => mem_iUnion.2 ⟨0, by simpa using g2 t⟩, g3, g4⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hk i
      have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (p i) :=
        (he.contMDiffAt (e.open_source.mem_nhds (ha i h1))).mdifferentiableAt (by simp)
      simp only [Fin.cons_succ, ← hmul]
      refine ⟨mem_image_of_mem _ h1, isTangentVector_image (mapsTo_image _ _) hmd h2,
        ?_, isTangentVector_image (fun q hq => ?_) hmd h4, ?_⟩
      · exact fun h0 => mul_ne_zero (hα i) h3 ((hmul i (ta i)).symm.trans h0)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
        exact mem_iUnion.2 ⟨j.succ, by simpa using mem_image_of_mem e hj⟩
      · exact fun h0 => mul_ne_zero (hα i) h5 ((hmul i (tb i)).symm.trans h0)
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, lineAngle_mul_left (hα _), hΘ]

/-- The glued disc has the Maslov index of the old one. -/
theorem hasMaslovIndex_glueDisk (hW : IsOpen W) (hd : Disjoint e.target W) (hA : A ⊆ W)
    (hca : c ∈ A) (hcb : c ∈ B) (hτ : IsTangentVector A c τA) (hτ0 : τA ≠ 0)
    (hτ' : IsTangentVector B c τB) (hτ0' : τB ≠ 0) (ha : ∀ k, a k ⊆ e.source)
    (hb : ∀ k, b k ⊆ e.source) (hs : ∀ z, ∀ p ∈ points (u z), p ∈ e.source) {μ : ℤ}
    (h : HasMaslovIndex mk a b x y u μ) :
    HasMaslovIndex mk (Fin.cons A fun k => e '' a k) (Fin.cons B fun k => e '' b k)
      (gluePoint e (x, c)) (gluePoint e (y, c)) (glueDisk e c u) μ := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hx, hy, hμ⟩ := h
  refine ⟨gluedFrame hW hd (diskExtension (glueDisk e c u)) Ψ, _, _, _, _,
    isTrivialization_gluedFrame he hes (hA hca) hs hΨ,
    exists_isBoundaryAngle_gluedFrame he hes (hA hca) hca hτ hτ0 ha hs hα,
    exists_isBoundaryAngle_gluedFrame he hes (hA hca) hcb hτ' hτ0' hb hs hβ,
    isCornerAngle_gluePoint he hes hca hτ hτ0 hτ' hτ0' ha hx,
    isCornerAngle_gluePoint he hes hca hτ hτ0 hτ' hτ0' ha hy, ?_⟩
  rw [hμ]
  ring

omit hes he [RiemannSurface S] [Nonempty S] [Nonempty S'] in
/-- Every point of a curve of a family carries a tangent vector of it that is not zero. -/
theorem exists_isTangentVector {α : Fin (d + 1) → Circle → S'} (hα : CurveFamily.IsCurveFamily α)
    {j : Fin (d + 1)} {p : S'} (hp : p ∈ range (α j)) :
    ∃ τ : ℂ, τ ≠ 0 ∧ IsTangentVector (range (α j)) p τ := by
  obtain ⟨s, rfl⟩ := hp
  exact ⟨_, by simpa using hα.velocity_ne_zero j s,
    CurveFamily.isTangentVector_range_real_mul (hα.contMDiff j) s 1⟩

/-- **The class of a glued disc has the Maslov indices of the class of the old disc**, when the
curves form crossing families and the new families are, with one renumbering `σ`, the images of
the old ones with the new pair of curves. -/
theorem hasClassMaslovIndex_glueDisk_iff (hW : IsOpen W) (hd : Disjoint e.target W)
    {α β : Fin d → Circle → S} (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    {α' β' : Fin (d + 1) → Circle → S'} (hα' : CurveFamily.IsCurveFamily α')
    (hβ' : CurveFamily.IsCurveFamily β') (hαβ' : CurveFamily.Crosses α' β')
    (σ : Equiv.Perm (Fin (d + 1))) (hA : A ⊆ W) (hca : c ∈ A) (hcb : c ∈ B)
    (hσa : ∀ i, range (α' i) = (Fin.cons A fun k => e '' range (α k) : _ → Set S') (σ i))
    (hσb : ∀ i, range (β' i) = (Fin.cons B fun k => e '' range (β k) : _ → Set S') (σ i))
    (ha : ∀ k, range (α k) ⊆ e.source) (hb : ∀ k, range (β k) ⊆ e.source)
    (hs : ∀ z, ∀ p ∈ points (u z), p ∈ e.source)
    (hu : IsWhitneyDisk (torus fun k => range (α k)) (torus fun k => range (β k)) x y u)
    (hu' : IsWhitneyDisk (torus fun i => range (α' i)) (torus fun i => range (β' i))
      (gluePoint e (x, c)) (gluePoint e (y, c)) (glueDisk e c u)) (μ : ℤ) :
    HasClassMaslovIndex mk (fun i => range (α' i)) (fun i => range (β' i))
        (Quot.mk _ ⟨_, hu'⟩ : WhitneyClass (torus fun i => range (α' i))
          (torus fun i => range (β' i)) (gluePoint e (x, c)) (gluePoint e (y, c))) μ ↔
      HasClassMaslovIndex mk (fun k => range (α k)) (fun k => range (β k))
        (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus fun k => range (α k))
          (torus fun k => range (β k)) x y) μ := by
  obtain ⟨τA, hτ0, hτ⟩ := exists_isTangentVector hα' (j := σ.symm 0) (p := c)
    (by rw [hσa, Equiv.apply_symm_apply]; exact hca)
  obtain ⟨τB, hτ0', hτ'⟩ := exists_isTangentVector hβ' (j := σ.symm 0) (p := c)
    (by rw [hσb, Equiv.apply_symm_apply]; exact hcb)
  rw [hσa, Equiv.apply_symm_apply] at hτ
  rw [hσb, Equiv.apply_symm_apply] at hτ'
  simp only [Fin.cons_zero] at hτ hτ'
  obtain ⟨ν, hν, -⟩ := ClassMaslov.exists_maslovIndex_family contMDiff_mk mk_eq_mk_iff
    (fun p hp => bijective_mfderiv_mk hp) hα hβ (ContinuousMap.HomotopicWith.refl u hu)
  have hν' := hasMaslovIndex_comp_perm σ
    (hasMaslovIndex_glueDisk he hes hW hd hA hca hcb hτ hτ0 hτ' hτ0' ha hb hs hν)
  rw [show (Fin.cons A fun k => e '' range (α k) : _ → Set S') ∘ σ = fun i => range (α' i) from
      funext fun i => (hσa i).symm,
    show (Fin.cons B fun k => e '' range (β k) : _ → Set S') ∘ σ = fun i => range (β' i) from
      funext fun i => (hσb i).symm] at hν'
  have hold := DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ
    (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus fun k => range (α k))
      (torus fun k => range (β k)) x y)
  have hnew := DiagramClasses.existsUnique_hasClassMaslovIndex hα' hβ' hαβ'
    (Quot.mk _ ⟨_, hu'⟩ : WhitneyClass (torus fun i => range (α' i))
      (torus fun i => range (β' i)) (gluePoint e (x, c)) (gluePoint e (y, c)))
  constructor
  · intro hμ
    rw [hnew.unique hμ ⟨_, hu', rfl, hν'⟩]
    exact ⟨u, hu, rfl, hν⟩
  · intro hμ
    rw [hold.unique hμ ⟨u, hu, rfl, hν⟩]
    exact ⟨_, hu', rfl, hν'⟩

end FloerAnalysis.Stab
