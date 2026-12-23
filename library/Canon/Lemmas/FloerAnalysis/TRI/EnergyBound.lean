/-
The domain of a holomorphic polygon is not negative and bounds its energy.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.EN.Bound
import Canon.Lemmas.FloerAnalysis.EN.DiscCount
import Canon.Lemmas.FloerAnalysis.EN.ZeroEnergy
import Canon.Lemmas.FloerAnalysis.TRI.DomainLocallyConstant
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnds

/-!
# The energy of a holomorphic polygon

For structures depending on the point of the disc the pointwise and measure theoretic steps of
the energy bound are those of strips.  A continuous family over a compact set of parameters is
tamed with one constant, and so is a family over the triangle, whose values outside a compact
part of the punctured triangle are those of the three paths at the vertices.  A holomorphic map
of the disc with the boundary on the curves has non-negative windings about every point off the
curves once every region has a marked point, and, if its energy is finite, an energy at most a
constant times the largest winding; windings zero force it to be constant.

## Main results

* `FloerAnalysis.IsTriangleFamily.exists_isTamedField`: one constant for a family over the
  triangle.
* `FloerAnalysis.discWinding_nonneg_and_le`: the domain of a polygon is non-negative and bounded
  by its values at the marked points.
* `FloerAnalysis.exists_energy_le_of_windings`: the energy bound.
* `FloerAnalysis.eq_of_energy_le_zero`: zero energy forces a constant map of the closed disc.
-/

open Complex Metric Set Filter Function HeegaardFloer MeasureTheory SymmetricProductSpace
open scoped Manifold ContDiff Topology ENNReal NNReal Real

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-! ### One constant for a family over the triangle -/

variable [CompactSpace S]
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- A vertex of the triangle is in the neighbourhood of its end. -/
theorem mem_ends_of_mem_vertices (T : ℝ) {z : ℂ} (hz : z ∈ ({-I, -1, I} : Set ℂ)) :
    z ∈ incomingEnd T ∨ I * z ∈ incomingEnd T ∨ z ∈ outgoingEnd T := by
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · refine Or.inl ?_
    simp [incomingEnd]
  · refine Or.inr (Or.inl ?_)
    simp [incomingEnd]
  · refine Or.inr (Or.inr ?_)
    simp [outgoingEnd]

/-- **A family over the triangle is tamed with one constant.** -/
theorem IsTriangleFamily.exists_isTamedField (hg : IsInvariantI g) {a b c : Fin d → Set S}
    {B : Set S} {V : Set (SymmetricProductSpace S d)}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hab : IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) V g Jab)
    (hbc : IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) V g Jbc)
    (hac : IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) V g Jac)
    (hV : IsOpen V) (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {T : ℝ} {J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (h : IsTriangleFamily a b c B V g Jab Jbc Jac T J) :
    ∃ C : ℝ≥0, ∀ z ∈ puncturedTriangle, IsTamedField g G V C (J z) := by
  obtain ⟨hsm, hns, h1, h2, h3⟩ := h
  have ho : ∀ F H : ℂ → ℝ, Continuous F → Continuous H → IsClosed {z : ℂ | ¬ F z < H z} :=
    fun F H hF hH => (isOpen_lt hF hH).isClosed_compl
  set K : Set ℂ := closedBall 0 1 ∩
    ({z | z ∉ incomingEnd T} ∩ {z | I * z ∉ incomingEnd T} ∩ {z | z ∉ outgoingEnd T}) with hKdef
  have hKc : IsCompact K := (isCompact_closedBall 0 1).inter_right
    (((ho _ _ (by fun_prop) (by fun_prop)).inter (ho _ _ (by fun_prop) (by fun_prop))).inter
      (ho _ _ (by fun_prop) (by fun_prop)))
  have hKsub : K ⊆ puncturedTriangle := fun z hz => ⟨hz.1, fun hv => by
    rcases mem_ends_of_mem_vertices T hv with e | e | e
    exacts [hz.2.1.1 e, hz.2.1.2 e, hz.2.2 e]⟩
  obtain ⟨C, hC0, hC⟩ := exists_isTamedField_of_isCompact g G hV hdiag hg hKc (J := J)
    (hsm.continuousOn.mono (prod_mono hKsub subset_rfl))
    (fun z hz => (hns z (hKsub hz)).1.2.2.1 0 (left_mem_Icc.2 zero_le_one))
    fun z hz => (hns z (hKsub hz)).1.2.2.2 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨Cab, hab0, hCab⟩ := exists_isTamedField_of_path g G hV hdiag hg hab
  obtain ⟨Cbc, hbc0, hCbc⟩ := exists_isTamedField_of_path g G hV hdiag hg hbc
  obtain ⟨Cac, hac0, hCac⟩ := exists_isTamedField_of_path g G hV hdiag hg hac
  have hsum : ((C + Cab + Cbc + Cac).toNNReal : ℝ) = C + Cab + Cbc + Cac :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨(C + Cab + Cbc + Cac).toNNReal, fun z hz => ?_⟩
  have hzn := mem_closedBall_zero_iff.1 hz.1
  have hzv := hz.2
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzv
  have hIz : ‖I * z‖ ≤ 1 := by simpa using hzn
  by_cases e1 : z ∈ incomingEnd T
  · rw [h1 z hz e1]
    exact (hCab _ (stripCoordinate_mem_Icc_of_norm_le hzn hzv.1 hzv.2.2)).mono
      (by linarith)
  by_cases e2 : I * z ∈ incomingEnd T
  · rw [h2 z hz e2]
    refine (hCbc _ (stripCoordinate_mem_Icc_of_norm_le hIz (fun e => hzv.2.1 ?_) fun e => ?_)).mono
      (by linarith)
    · exact mul_left_cancel₀ I_ne_zero (by simpa using e)
    · rw [e] at e2
      simp [incomingEnd] at e2
      exact absurd e2 (not_lt.2 (by positivity))
  by_cases e3 : z ∈ outgoingEnd T
  · rw [h3 z hz e3]
    exact (hCac _ (stripCoordinate_mem_Icc_of_norm_le hzn hzv.1 hzv.2.2)).mono
      (by linarith)
  exact (hC z ⟨hz.1, ⟨e1, e2⟩, e3⟩).mono (by linarith)

/-! ### The domain -/

omit [CompactSpace S] in
/-- **The domain of a holomorphic polygon.**  Let the boundary of a disc lie in tuples of points
of `N`, let the disc be holomorphic for structures that are the complex structure on an open set
containing the divisors of `B`, and let `B` meet every component of the complement of `N`.  Its
windings about the points off `N` are non-negative, and bounded by a bound at the points of
`B`. -/
theorem discWinding_nonneg_and_le {N B : Set S}
    (hB : ∀ p ∉ N, ∃ z ∈ B, z ∈ connectedComponentIn Nᶜ p)
    {O : Set (SymmetricProductSpace S d)} (hO : IsOpen O)
    (hBO : SymmetricProductSpace.mk '' {p : Fin d → S | ∃ k, p k ∈ B} ⊆ O)
    {J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ O, ∀ v : Fin d → ℂ, J z x v = I • v)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1, planeDeriv (diskExtension u) z I =
      J z (diskExtension u z) (planeDeriv (diskExtension u) z 1))
    (hbd : ∀ z ∈ sphere (0 : ℂ) 1, ∀ q, SymmetricProductSpace.mk q = diskExtension u z →
      ∀ k, q k ∈ N)
    {p : S} (hp : p ∉ N) {n : ℤ}
    (hn : HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) n) :
    0 ≤ n ∧ ∀ M : ℤ, (∀ z ∈ B, z ∉ N → ∀ m,
      HasDiscWinding SymmetricProductSpace.mk z (diskExtension u) m → m ≤ M) → n ≤ M := by
  obtain ⟨w, hwB, hwc⟩ := hB p hp
  have hwN : w ∉ N := connectedComponentIn_subset _ _ hwc
  have hnw : HasDiscWinding SymmetricProductSpace.mk w (diskExtension u) n :=
    hn.of_isPreconnected SymmetricProductSpace.isQuotientMap_mk
      (fun _ _ => SymmetricProductSpace.mk_eq_mk_iff _ _)
      (MultiplicityUnique.continuousOn_diskExtension u) isPreconnected_connectedComponentIn
      (fun x hx z hz q hq k e =>
        (show x ∉ N from connectedComponentIn_subset _ _ hx) (e ▸ hbd z hz q hq k))
      (mem_connectedComponentIn hp) hwc
  obtain ⟨H, hH, hHl, hHw⟩ := hnw
  refine ⟨(Polygon.nonneg_of_hasWinding hO (fun x hx => hBO ?_) hJ hsm
    (fun z hz _ => hhol z hz) ?_ hH hHl hHw).1, fun M hM => hM w hwB hwN n ⟨H, hH, hHl, hHw⟩⟩
  · obtain ⟨q, ⟨k, hk⟩, rfl⟩ := hx
    exact ⟨q, ⟨k, hk ▸ hwB⟩, rfl⟩
  · rintro z hz ⟨q, ⟨k, hk⟩, hq⟩
    refine hwN (hk ▸ hbd z (mem_sphere_zero_iff_norm.2 hz) q ?_ k)
    rw [hq, diskExtension, dif_pos z.2]

/-! ### The bound -/

/-- **The energy bound for polygons.**  A disc of finite energy with boundary on a null set `N`,
one of whose boundary values has distinct points, that solves the equation of fields tamed with
`C` has energy at most `C K M` when its windings about the points off `N` are at most `M`. -/
theorem exists_energy_le_of_windings (hg : IsInvariantI g) :
    ∃ K : ℝ≥0, ∀ (V : Set (SymmetricProductSpace S d)) (C : ℝ≥0)
      (F : ℂ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
      IsOpen V → SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, IsTamedField g G V C (F z) ∧
        ∀ x ∈ V, ∀ v : Fin d → ℂ, F z x v = I • v) →
      (∀ z ∈ ball (0 : ℂ) 1, planeDeriv (diskExtension u) z I =
        F z (diskExtension u z) (planeDeriv (diskExtension u) z 1)) →
      ∀ N : Set S, IsChartNull N →
      (∀ z ∈ sphere (0 : ℂ) 1, ∀ q, SymmetricProductSpace.mk q = diskExtension u z →
        ∀ k, q k ∈ N) →
      (∃ z ∈ sphere (0 : ℂ) 1, (points (diskExtension u z)).Nodup) →
      energy G (ball 0 1) (diskExtension u) ≠ ⊤ →
      ∀ M : ℕ, (∀ p ∉ N, ∀ n,
        HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) n → n ≤ M) →
      energy G (ball 0 1) (diskExtension u) ≤ C * K * M := by
  obtain ⟨K, hK⟩ := exists_energy_le_of_counts G hg
  refine ⟨K, fun V C F u hV hdiag hsm hF heq N hN hbd hne hfin M hM => ?_⟩
  have hc := MultiplicityUnique.continuousOn_diskExtension u
  have hoff : ∀ w ∉ N, ∀ z ∈ closedBall (0 : ℂ) 1,
      w ∈ points (diskExtension u z) → z ∈ ball (0 : ℂ) 1 := by
    intro w hw z hz hwz
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e => ?_)
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (diskExtension u z)
    obtain ⟨k, rfl⟩ := mem_points_mk.1 (hq.symm ▸ hwz : w ∈ points (SymmetricProductSpace.mk q))
    exact hw (hbd z (mem_sphere_zero_iff_norm.2 e) q hq k)
  have hne' : ∃ z ∈ ball (0 : ℂ) 1, (points (diskExtension u z)).Nodup := by
    obtain ⟨z, hz, hzn⟩ := hne
    obtain ⟨O, hO, hOeq⟩ := (continuousOn_iff'.1 hc) _
      (SymmetricProductSpace.isOpen_setOf_nodup (S := S) (d := d))
    have h1 := hOeq.le ⟨hzn, sphere_subset_closedBall hz⟩
    obtain ⟨y, hyO, hyb⟩ := mem_closure_iff_nhds.1
      (show z ∈ closure (ball (0 : ℂ) 1) by
        rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hz) O (hO.mem_nhds h1.1)
    exact ⟨y, hyb, (hOeq.ge ⟨hyO, ball_subset_closedBall hyb⟩).1⟩
  refine hK V C F (ball 0 1) _ isOpen_ball hsm hF heq
    (countable_diagonalPreimage hV hdiag isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hsm
      (fun z hz hzV => (heq z hz).trans ((hF z hz).2 _ hzV _)) hne') hfin N hN (fun w hw => ?_) M
    fun w hw T ε hT hε => ?_
  · have he : {z ∈ ball (0 : ℂ) 1 | w ∈ points (diskExtension u z)} =
        closedBall (0 : ℂ) 1 ∩ diskExtension u ⁻¹' {x | w ∈ points x} := by
      ext z
      exact ⟨fun h => ⟨ball_subset_closedBall h.1, h.2⟩, fun h => ⟨hoff w hw z h.1 h.2, h.2⟩⟩
    rw [he]
    exact (isCompact_closedBall _ _).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_closedBall (isClosed_setOf_mem_points w))
      inter_subset_left
  · exact hM w hw _ (hasDiscWinding_of_hasMultiplicity SymmetricProductSpace.isQuotientMap_mk
      (fun _ _ => SymmetricProductSpace.mk_eq_mk_iff _ _)
      (hasMultiplicity_of_crossings (hoff w hw) hT hε))

omit [CompactSpace S] in
/-- A disc of zero energy, smooth inside, is constant on the closed disc. -/
theorem eq_of_energy_le_zero
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (h : energy G (ball 0 1) (diskExtension u) ≤ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z = diskExtension u z₀ := by
  have hball : EqOn (diskExtension u) (fun _ => diskExtension u z₀) (ball 0 1) := fun z hz =>
    eq_of_energy_eq_zero isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      (hsm.of_le (by norm_cast)) (nonpos_iff_eq_zero.1 h) hz hz₀
  exact hball.of_subset_closure (MultiplicityUnique.continuousOn_diskExtension u)
    continuousOn_const ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])

end FloerAnalysis
