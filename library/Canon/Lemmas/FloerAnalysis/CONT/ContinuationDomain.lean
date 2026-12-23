/-
The domain and the energy of a disc for structures that vary with the point of the disc.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.EN.DiscBound
import Canon.Lemmas.FloerAnalysis.TRI.Positivity

/-!
# Discs for structures that vary with the point

Let a Whitney disc solve `du(i v) = F z (du v)` for structures `F z`, one for each point of the
open disc, that are the complex structure on the open set `V` of the data, as the solutions of a
continuation equation do.  Its class has a non-negative domain; if the fields are tamed with one
constant and the domain is zero, a disc of finite energy is constant and its ends coincide
(Ozsváth and Szabó, Lemmas 3.2 and 3.5, and p.48).

## Main results

* `FloerAnalysis.exists_nonneg_isDomain_of_field`: the domain is non-negative.
* `FloerAnalysis.eq_const_of_field_of_domain_eq_zero`: with domain zero the disc is constant.
-/

open Set Function Metric Filter SymmetricProductSpace HeegaardFloer MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {F : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {x y : SymmetricProductSpace S d} {φ : WhitneyClass (torus a) (torus b) x y}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **Positivity.**  The class of a disc that is holomorphic, where it enters `V`, for the
complex structure has a domain without negative coefficient. -/
theorem exists_nonneg_isDomain_of_field (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hB : MeetsEveryRegion a b B) (hV : IsOpen V)
    (hBV : SymmetricProductSpace.mk '' {p : Fin d → S | ∃ k, p k ∈ B} ⊆ V)
    (hF : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, F z x v = Complex.I • v)
    (hu : IsWhitneyDisk (torus a) (torus b) x y u) (hφ : Quot.mk _ ⟨u, hu⟩ = φ)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, diskExtension u z ∈ V →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
        F z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ))) :
    ∃ f, IsDomain a b φ f ∧ ∀ p ∈ offCurves a b, 0 ≤ f p := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  refine ⟨f, hf, fun p hp => ?_⟩
  rw [offCurves_eq] at hp
  obtain ⟨w, hwB, hw, ⟨v, hv, hvφ, hvn⟩⟩ := exists_mem_marked_hasClassMultiplicity ha hb hB hp
    ((hf p (by rwa [offCurves_eq]) _).2 rfl)
  refine (Polygon.nonneg_of_homotopicWith hV ?_ hF hsm heq
    (P := IsWhitneyDisk (torus a) (torus b) x y) (fun f hf z hz hmem => ?_)
    ((WhitneyClass.mk_eq_mk_iff ⟨v, hv⟩ ⟨u, hu⟩).1 (hvφ.trans hφ.symm)) hvn).1
  · rintro _ ⟨q, ⟨k, hk⟩, rfl⟩
    exact hBV ⟨q, ⟨k, hk ▸ hwB⟩, rfl⟩
  · obtain ⟨q, ⟨k, hk⟩, hq⟩ := hmem
    have hzb : (z : ℂ) ∈ closedBall (0 : ℂ) 1 := z.2
    have hb' : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_of_mem_points hf hw hzb (by
      rw [diskExtension, dif_pos hzb, ← hq]
      exact mem_points_mk.2 ⟨k, hk⟩)
    simp [hz] at hb'

omit [Nonempty S] in
/-- A Whitney disc of tori off `V` takes a tuple of distinct points in the open disc. -/
theorem exists_nodup_of_disjoint
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hT : Disjoint V (torus a ∪ torus b)) (hu : IsWhitneyDisk (torus a) (torus b) x y u) :
    ∃ z ∈ ball (0 : ℂ) 1, (points (diskExtension u z)).Nodup := by
  set f := diskExtension u with hf
  have h1 : (points (f 1)).Nodup := by
    have h1b : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have hmem : f 1 ∈ torus a ∪ torus b := by
      rw [hf, diskExtension, dif_pos h1b]
      exact Or.inl (hu.2.2.1 ⟨1, h1b⟩ (by simp) (by simp))
    obtain ⟨p, hp⟩ := mk_surjective (f 1)
    refine hp ▸ nodup_points_mk.2 (not_not.1 fun hinj => ?_)
    exact disjoint_left.1 hT (hdiag ⟨p, hinj, hp⟩) hmem
  have h1c : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by simp [closure_ball _ one_ne_zero]
  have := mem_closure_iff_nhdsWithin_neBot.1 h1c
  have hev : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] (1 : ℂ), (points (f z)).Nodup :=
    ((MultiplicityUnique.continuousOn_diskExtension u 1 (by simp)).mono
      ball_subset_closedBall).eventually (isOpen_setOf_nodup.eventually_mem h1)
  obtain ⟨z, hz, hzb⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨z, hzb, hz⟩

variable [CompactSpace S]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- **Zero domain.**  A disc of finite energy for fields tamed with one constant, whose class has
domain zero, is constant, and its two ends are one tuple. -/
theorem eq_const_of_field_of_domain_eq_zero (hN : IsChartNull (⋃ k, a k ∪ b k))
    (hV : IsOpen V) (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hT : Disjoint V (torus a ∪ torus b)) (hg : IsInvariantI g)
    (hF : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, F z x v = Complex.I • v)
    {C : ℝ≥0} (hC : ∀ z ∈ ball (0 : ℂ) 1, IsTamedField g G V C (F z))
    (hu : IsWhitneyDisk (torus a) (torus b) x y u) (hφ : Quot.mk _ ⟨u, hu⟩ = φ)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
        F z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (hfin : energy G (ball 0 1) (diskExtension u) ≠ ⊤)
    {f : S → ℤ} (hf : IsDomain a b φ f) (hf0 : ∀ p ∈ offCurves a b, f p = 0) :
    (∀ z, u z = x) ∧ y = x := by
  have hcount : {z ∈ ball (0 : ℂ) 1 | ¬ (points (diskExtension u z)).Nodup}.Countable :=
    countable_diagonalPreimage hV hdiag isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hsm
      (fun z hz hzV => (heq z hz).trans (hF z hz _ hzV _))
      (exists_nodup_of_disjoint hdiag hT hu)
  obtain ⟨K, hK⟩ := exists_energy_le_of_counts (g := g) G hg
  have hle := hK V C F (ball 0 1) (diskExtension u) isOpen_ball hsm
    (fun z hz => ⟨hC z hz, hF z hz⟩) heq hcount hfin _ hN
    (fun w hw => isCompact_setOf_mem_points hu hw) 0 fun w hw T ε hT' hε => by
      have hwo : w ∈ offCurves a b := by rwa [offCurves_eq]
      have h := (hf w hwo _).1 ⟨u, hu, hφ, hasMultiplicity_sum_sign hu hw hT' hε⟩
      rw [hf0 w hwo] at h
      simp [h]
  rw [Nat.cast_zero, mul_zero] at hle
  have hconst : ∀ w ∈ closedBall (0 : ℂ) 1, diskExtension u w = diskExtension u 0 :=
    (show EqOn (diskExtension u) (fun _ => diskExtension u 0) (ball 0 1) from fun w hw =>
      eq_of_energy_eq_zero isOpen_ball (convex_ball 0 1).isPreconnected (hsm.of_le (by simp))
        (nonpos_iff_eq_zero.1 hle) hw (mem_ball_self one_pos)).of_subset_closure
      (MultiplicityUnique.continuousOn_diskExtension u) continuousOn_const
      ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
  have hval : ∀ w : closedBall (0 : ℂ) 1, u w = diskExtension u 0 := fun w => by
    rw [← hconst w w.2, diskExtension, dif_pos w.2]
  have hx : ∀ w, u w = x := fun w => by
    rw [hval w, ← hval ⟨-Complex.I, by simp⟩, hu.1 _ rfl]
  exact ⟨hx, by rw [← hu.2.1 ⟨Complex.I, by simp⟩ rfl, hx]⟩

end FloerAnalysis
