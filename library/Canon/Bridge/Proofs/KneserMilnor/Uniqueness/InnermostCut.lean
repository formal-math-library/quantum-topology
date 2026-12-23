/-
Circles in which a sphere system meets other spheres, and the cut at an innermost one.
-/
import Canon.Bridge.Proofs.KneserMilnor.Basic
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneDiscs
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Transverse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Cutting a sphere system at an innermost circle

Collared spheres have levels that meet the zeros of a sphere system transversally.  They meet
them in finitely many circles, and an innermost one is the rim of a meridian chart over a level:
the system cut there meets the levels in one circle fewer.

* `KneserMilnor.IsTransverseLevels`, `KneserMilnor.levelTrace`, `KneserMilnor.HasCircleCover`.
* `KneserMilnor.exists_transverseLevels`, `KneserMilnor.exists_hasCircleCover`.
* `KneserMilnor.exists_innermost_cut`.
-/

open Set Metric Filter Topology Function Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

private instance : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

section Defs

variable {N : Type*} {m : ℕ}

/-- At the levels `t` of the collars `c` the zeros of `h` are met transversally. -/
def IsTransverseLevels (h : N → ℝ) (c : Fin m → S2 × ℝ → N) (t : Fin m → ℝ) : Prop :=
  ∀ j v, h (c j (v, t j)) = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun u ↦ h (c j (u, t j))) v ≠ 0

/-- The zeros of `h` on the levels `t` of the collars `c`. -/
def levelTrace (h : N → ℝ) (c : Fin m → S2 × ℝ → N) (t : Fin m → ℝ) : Set N :=
  {x | h x = 0} ∩ ⋃ j, range fun v ↦ c j (v, t j)

/-- The set is the disjoint union of `n` closed connected sets. -/
def HasCircleCover [TopologicalSpace N] (T : Set N) (n : ℕ) : Prop :=
  ∃ C : Fin n → Set N, (∀ k, IsClosed (C k) ∧ IsPreconnected (C k) ∧ (C k).Nonempty) ∧
    Pairwise (Disjoint on C) ∧ ⋃ k, C k = T

end Defs

/-- A non-zero multiple keeps a non-zero differential. -/
private theorem mfderiv_const_mul_ne_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hne : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y ↦ σ * f y) x ≠ 0 := by
  rw [show (fun y ↦ σ * f y) = σ • f from rfl, (hf.hasMFDerivAt.const_smul σ).mfderiv]
  exact smul_ne_zero hσ hne

/-- A map which near a point factors through a map at whose image the derivative vanishes has
derivative zero there. -/
private theorem mfderiv_eq_zero_of_comp {f : S2 → ℝ} {g : ℂ → ℝ} {Q : S2 → ℂ} {v : S2}
    (hg : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g (Q v) 0) (hQ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) Q v)
    (he : f =ᶠ[𝓝 v] g ∘ Q) : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f v = 0 := by
  rw [he.mfderiv_eq, mfderiv_comp v hg.mdifferentiableAt hQ, hg.mfderiv]
  exact ContinuousLinearMap.zero_comp _

/-- The sphere less a point is a plane, and a regular zero set on it is made of circles. -/
private theorem exists_planeCircles {f : S2 → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ v, f v = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f v ≠ 0) :
    ∃ (q : S2) (P : ℂ → S2) (Q : S2 → ℂ) (n : ℕ) (ψ : Fin n → ℂ ≃ₘ[ℝ] ℂ), f q ≠ 0 ∧
      ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ P ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ Q {q}ᶜ ∧
      (∀ w, P w ≠ q) ∧ (∀ w, Q (P w) = w) ∧ (∀ v, v ≠ q → P (Q v) = v) ∧
      Pairwise (Disjoint on fun i ↦ ψ i '' sphere 0 1) ∧
      ⋃ i, ψ i '' sphere 0 1 = {w | f (P w) = 0} := by
  classical
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ 0 := by
    by_contra! hall
    obtain ⟨v⟩ : Nonempty S2 := inferInstance
    refine hreg v (hall v) ?_
    rw [show f = fun _ ↦ (0 : ℝ) from funext hall]
    exact mfderiv_const
  set χ := chartAt (EuclideanSpace ℝ (Fin 2)) (-q)
  have hχ : χ = stereographic' 2 q := by
    show stereographic' 2 (- -q) = _
    rw [neg_neg]
  have hs : χ.source = {q}ᶜ := by rw [hχ, stereographic'_source]
  have ht : χ.target = univ := by rw [hχ, stereographic'_target]
  let L := Complex.orthonormalBasisOneI.repr
  let P : ℂ → S2 := fun w ↦ χ.symm (L w)
  let Q : S2 → ℂ := fun v ↦ L.symm (χ v)
  have hP : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ P := by
    have h1 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ χ.symm univ :=
      ht ▸ contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    exact (contMDiffOn_univ.1 h1).comp L.toContinuousLinearEquiv.contDiff.contMDiff
  have hQ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ Q {q}ᶜ :=
    hs ▸ L.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _))
  have hPq : ∀ w, P w ≠ q := fun w ↦ hs.subset (χ.map_target (ht.symm ▸ mem_univ (L w)))
  have hQP : ∀ w, Q (P w) = w := fun w ↦ by
    simp [P, Q, χ.right_inv (ht.symm ▸ mem_univ (L w))]
  have hPQ : ∀ v, v ≠ q → P (Q v) = v := fun v hv ↦ by
    simp [P, Q, χ.left_inv (hs.symm.subset hv)]
  have hfP : ContDiff ℝ ∞ (f ∘ P) := contMDiff_iff_contDiff.1 (hf.comp hP)
  have hK : IsCompact {w | f (P w) = 0} := by
    have hZ : {v : S2 | f v = 0} ⊆ {q}ᶜ := fun v hv h0 ↦ hq (mem_singleton_iff.1 h0 ▸ hv)
    have heq : {w | f (P w) = 0} = Q '' {v | f v = 0} := by
      ext w
      refine ⟨fun hw ↦ ⟨P w, hw, hQP w⟩, ?_⟩
      rintro ⟨v, hv, rfl⟩
      show f (P (Q v)) = 0
      rw [hPQ v (hZ hv)]
      exact hv
    rw [heq]
    exact (isClosed_eq hf.continuous continuous_const).isCompact.image_of_continuousOn
      (hQ.continuousOn.mono hZ)
  obtain ⟨n, ψ, hψd, hψ⟩ := Canon.Alexander.exists_circles isOpen_univ hK (subset_univ _)
    hfP.contDiffOn (fun _ _ ↦ Iff.rfl) fun w hw hd ↦ by
      refine hreg (P w) hw ?_
      have h1 : f =ᶠ[𝓝 (P w)] (f ∘ P) ∘ Q :=
        eventually_of_mem (isOpen_compl_singleton.mem_nhds (hPq w)) fun v hv ↦ by
          simp [hPQ v hv]
      have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (f ∘ P) (Q (P w)) 0 := by
        rw [hQP, hasMFDerivAt_iff_hasFDerivAt]
        exact hd ▸ (hfP.differentiable (by simp) w).hasFDerivAt
      exact mfderiv_eq_zero_of_comp h2
        ((hQ.contMDiffAt (isOpen_compl_singleton.mem_nhds (hPq w))).mdifferentiableAt (by simp)) h1
  exact ⟨q, P, Q, n, ψ, hq, hP, hQ, hPq, hQP, hPQ, hψd, hψ⟩

/-- Of finitely many disjoint circles in the plane one has none of them inside. -/
private theorem exists_innermost {n : ℕ} (hn : n ≠ 0) {ψ : Fin n → ℂ ≃ₘ[ℝ] ℂ}
    (hd : Pairwise (Disjoint on fun i ↦ ψ i '' sphere 0 1)) :
    ∃ j, Disjoint (ψ j '' ball 0 1) (⋃ i, ψ i '' sphere 0 1) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let inside : Fin n → Finset (Fin n) := fun j ↦
    Finset.univ.filter fun k ↦ ψ k '' sphere 0 1 ⊆ ψ j '' ball 0 1
  obtain ⟨j, -, hmin⟩ := Finset.univ.exists_min_image (fun j ↦ (inside j).card)
    Finset.univ_nonempty
  have hinner : ∀ k, ¬ψ k '' sphere 0 1 ⊆ ψ j '' ball 0 1 := fun k hkj ↦ by
    refine (hmin k (Finset.mem_univ k)).not_gt
      (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨k, ?_, ?_⟩))
    · intro l hl
      simp only [inside, Finset.mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans ((image_mono ball_subset_closedBall).trans
        (Canon.Alexander.closedDisc_subset_disc hkj))⟩
    · simp only [inside, Finset.mem_filter]
      exact ⟨Finset.mem_univ k, hkj⟩
    · simp only [inside, Finset.mem_filter, not_and]
      exact fun _ h ↦ Canon.Alexander.not_subset_disc_both h h
  refine ⟨j, disjoint_iUnion_right.2 fun k ↦ ?_⟩
  by_cases hkj : k = j
  · rw [hkj]
    exact (disjoint_image_iff (ψ j).injective).2
      (disjoint_left.2 fun z h h' ↦ (mem_ball_zero_iff.1 h).ne (mem_sphere_zero_iff_norm.1 h'))
  rcases Canon.Alexander.subset_disc_or_compl (ψ j)
    ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image (ψ k)
      (ψ k).continuous.continuousOn) (hd hkj) with h | h
  · exact absurd h (hinner k)
  · exact ((disjoint_image_iff (ψ j).injective).2
      (disjoint_compl_right.mono_left ball_subset_closedBall)).mono_right h

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]

/-- The inverse of a collar is smooth where the collar is a local diffeomorphism. -/
private theorem contMDiffAt_symm {c : S2 × ℝ → N} (hc : IsOpenEmbedding c) {p : S2 × ℝ}
    (hd : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c p) :
    ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (hc.toOpenPartialHomeomorph c).symm (c p) := by
  refine hd.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
  conv_lhs => rw [← show c (hd.localInverse y) = y from hy]
  exact hc.toOpenPartialHomeomorph_left_inv

variable {m : ℕ} {c : Fin m → S2 × ℝ → N} {t : Fin m → ℝ} {h : N → ℝ}

/-- The function is smooth on each level. -/
private theorem contMDiff_comp_level (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hcd : ∀ j p, |p.2| ≤ 2 → IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (c j) p)
    (ht : ∀ j, |t j| < 1) (j : Fin m) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun u ↦ h (c j (u, t j)) := fun v ↦
  hh.contMDiffAt.comp v (((hcd j (v, t j) ((ht j).le.trans one_le_two)).contMDiffAt).comp v
    (contMDiffAt_id.prodMk contMDiffAt_const))

/-- Transversal levels meet the zeros in finitely many disjoint closed connected sets. -/
theorem exists_hasCircleCover [T2Space N] (hh : IsSphereSystem h)
    (hc : ∀ j, IsOpenEmbedding (c j))
    (hdis : Pairwise fun i j ↦ Disjoint (range (c i)) (range (c j)))
    (hcd : ∀ j p, |p.2| ≤ 2 → IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (c j) p)
    (ht : ∀ j, |t j| < 1) (htr : IsTransverseLevels h c t) :
    ∃ n, HasCircleCover (levelTrace h c t) n := by
  choose q P Q n ψ hq hP hQ hPq hQP hPQ hψd hψ using fun j ↦
    exists_planeCircles (contMDiff_comp_level hh.contMDiff hcd ht j) (htr j)
  let A := Σ j, Fin (n j)
  let g : ∀ j, ℂ → N := fun j w ↦ c j (P j w, t j)
  have hg : ∀ j, Continuous (g j) := fun j ↦
    (hc j).continuous.comp ((hP j).continuous.prodMk continuous_const)
  let D : A → Set N := fun a ↦ g a.1 '' (ψ a.1 a.2 '' sphere 0 1)
  have hD : ∀ a, IsClosed (D a) ∧ IsPreconnected (D a) ∧ (D a).Nonempty := fun ⟨j, i⟩ ↦
    ⟨(((isCompact_sphere _ _).image (ψ j i).continuous).image (hg j)).isClosed,
      ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image _
        (ψ j i).continuous.continuousOn).image _ (hg j).continuousOn,
      ((NormedSpace.sphere_nonempty.2 zero_le_one).image _).image _⟩
  have hDd : Pairwise (Disjoint on D) := by
    rintro ⟨j, i⟩ ⟨k, l⟩ hne
    by_cases hjk : j = k
    · subst hjk
      refine (disjoint_image_iff fun w w' h ↦ ?_).2 (hψd j fun (hil : i = l) ↦ hne (hil ▸ rfl))
      have hww : P j w = P j w' := (Prod.ext_iff.1 ((hc j).injective h)).1
      rw [← hQP j w, hww, hQP j w']
    · exact (hdis hjk).mono
        (image_subset_iff.2 fun w _ ↦ mem_range_self _)
        (image_subset_iff.2 fun w _ ↦ mem_range_self _)
  refine ⟨Fintype.card A, D ∘ (Fintype.equivFin A).symm, fun k ↦ hD _,
    fun k l hkl ↦ hDd ((Fintype.equivFin A).symm.injective.ne hkl), ?_⟩
  rw [show (⋃ k, (D ∘ (Fintype.equivFin A).symm) k) = ⋃ a, D a from
    (Fintype.equivFin A).symm.surjective.iUnion_comp D]
  refine subset_antisymm (iUnion_subset fun ⟨j, i⟩ ↦ ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hψ j).subset (mem_iUnion.2 ⟨i, hw⟩), mem_iUnion.2 ⟨j, P j w, rfl⟩⟩
  · rintro x ⟨hx, hxt⟩
    obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hxt
    have hv : v ≠ q j := fun h0 ↦ hq j (h0 ▸ hx)
    obtain ⟨i, hi⟩ := mem_iUnion.1
      ((hψ j).superset (show h (c j (P j (Q j v), t j)) = 0 by rw [hPQ j v hv]; exact hx))
    exact mem_iUnion.2 ⟨⟨j, i⟩, Q j v, hi, by simp [g, hPQ j v hv]⟩

omit [ChartedSpace E3 N] in
/-- A closed connected set open in a cover is one of its members. -/
private theorem exists_eq_of_cover {n : ℕ} {C : Fin n → Set N}
    (hC : ∀ k, IsClosed (C k) ∧ IsPreconnected (C k) ∧ (C k).Nonempty)
    (hd : Pairwise (Disjoint on C)) {R U : Set N} (hU : IsOpen U) (hR : IsPreconnected R)
    (hRc : IsClosed R) (hRne : R.Nonempty) (hRU : R = U ∩ ⋃ k, C k) : ∃ k, C k = R := by
  obtain ⟨x, hx⟩ := hRne
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hRU.subset hx).2
  refine ⟨k, subset_antisymm ?_ fun y hy ↦ ?_⟩
  · by_contra hCR
    obtain ⟨y, hy, hyR⟩ := not_subset.1 hCR
    obtain ⟨z, hz, hzU, hzR⟩ := (hC k).2.1 U Rᶜ hU hRc.isOpen_compl
      (fun z _ ↦ (em (z ∈ R)).imp (fun h0 ↦ (hRU.subset h0).1) id)
      ⟨x, hk, (hRU.subset hx).1⟩ ⟨y, hy, hyR⟩
    exact hzR (hRU.superset ⟨hzU, mem_iUnion.2 ⟨k, hz⟩⟩)
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (hRU.subset hy).2
    by_contra hyk
    obtain ⟨z, hzR, hzk, hzl⟩ := isPreconnected_closed_iff.1 hR (C k)
      (⋃ l, ⋃ (_ : l ≠ k), C l) (hC k).1
      (isClosed_iUnion_of_finite fun l ↦ isClosed_iUnion_of_finite fun _ ↦ (hC l).1)
      (fun z hz ↦ by
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hRU.subset hz).2
        by_cases hlk : l = k
        exacts [.inl (hlk ▸ hl), .inr (mem_iUnion₂.2 ⟨l, hlk, hl⟩)])
      ⟨x, hx, hk⟩ ⟨y, hy, mem_iUnion₂.2 ⟨l, fun h0 ↦ hyk (h0 ▸ hl), hl⟩⟩
    obtain ⟨l', hl', hzl'⟩ := mem_iUnion₂.1 hzl
    exact disjoint_left.1 (hd hl') hzl' hzk

/-- An innermost circle on the levels is the rim of a meridian chart over a level, and the cut
there meets the levels in fewer circles, still transversally. -/
theorem exists_innermost_cut [T2Space N] [IsManifold (𝓡 3) ∞ N] (hh : IsSphereSystem h)
    (hc : ∀ j, IsOpenEmbedding (c j))
    (hdis : Pairwise fun i j ↦ Disjoint (range (c i)) (range (c j)))
    (hcd : ∀ j p, |p.2| ≤ 2 → IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (c j) p)
    (ht : ∀ j, |t j| < 1) (htr : IsTransverseLevels h c t) {n : ℕ}
    (hcov : HasCircleCover (levelTrace h c t) n) (hn : n ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∃ (e : OpenPartialHomeomorph (ℂ × ℝ) N) (τ : ℝ) (h₁ : N → ℝ),
        IsMeridianChart (fun x ↦ σ * h x) e ∧ IsHandleCut (fun x ↦ σ * h x) e τ h₁ ∧
        (∀ x ∉ e.target, h₁ =ᶠ[𝓝 x] fun y ↦ σ * h y) ∧ IsTransverseLevels h₁ c t ∧
        ∃ n' < n, HasCircleCover (levelTrace h₁ c t) n' := by
  classical
  obtain ⟨C, hC, hCd, hCu⟩ := hcov
  obtain ⟨x₀, hx₀⟩ := (hC ⟨0, Nat.pos_of_ne_zero hn⟩).2.2
  obtain ⟨hx₀0, hx₀l⟩ := hCu.subset (mem_iUnion.2 ⟨_, hx₀⟩)
  obtain ⟨j, v₀, rfl⟩ := mem_iUnion.1 hx₀l
  have hf := contMDiff_comp_level hh.contMDiff hcd ht j
  obtain ⟨q, P, Q, k, ψ, hq, hP, hQ, hPq, hQP, hPQ, hψd, hψ⟩ := exists_planeCircles hf (htr j)
  have hv₀ : v₀ ≠ q := fun h0 ↦ hq (h0 ▸ hx₀0)
  obtain ⟨i₀, -⟩ := mem_iUnion.1 (hψ.superset
    (show h (c j (P (Q v₀), t j)) = 0 by rw [hPQ v₀ hv₀]; exact hx₀0))
  obtain ⟨i, hi⟩ := exists_innermost (fun h0 : k = 0 ↦ (h0 ▸ i₀).elim0) hψd
  -- the disc of the circle, as a parametrised piece of the level
  let P' : ℂ → S2 := P ∘ ψ i
  let Q' : S2 → ℂ := (ψ i).symm ∘ Q
  have hP' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ P' := hP.comp (ψ i).contMDiff
  have hQ' : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ Q' {q}ᶜ := (ψ i).symm.contMDiff.comp_contMDiffOn hQ
  have hQP' : ∀ z, Q' (P' z) = z := fun z ↦ by simp [P', Q', hQP]
  have hPQ' : ∀ v, v ≠ q → P' (Q' v) = v := fun v hv ↦ by simp [P', Q', hPQ v hv]
  let f : ℂ → ℝ := fun z ↦ h (c j (P' z, t j))
  have hfd : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 (hf.comp hP')
  have hrim : ∀ z, ‖z‖ = 1 → f z = 0 := fun z hz ↦ hψ.subset
    (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)⟩)
  have hin : ∀ z, ‖z‖ < 1 → f z ≠ 0 := fun z hz h0 ↦ disjoint_left.1 hi
    (mem_image_of_mem _ (mem_ball_zero_iff.2 hz))
    (hψ.superset (show h (c j (P (ψ i z), t j)) = 0 from h0))
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z : ℂ, ‖z‖ < 1 → 0 < σ * f z := by
    rcases (hin 0 (by simp)).lt_or_gt with hs | hs
    · refine ⟨-1, .inr rfl, fun z hz ↦ ?_⟩
      by_contra hle
      obtain ⟨y, hy, hy0⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value
        (mem_ball_self one_pos) (mem_ball_zero_iff.2 hz) hfd.continuous.continuousOn
        ⟨hs.le, by linarith⟩
      exact hin y (mem_ball_zero_iff.1 hy) hy0
    · refine ⟨1, .inl rfl, fun z hz ↦ ?_⟩
      by_contra hle
      obtain ⟨y, hy, hy0⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value
        (mem_ball_zero_iff.2 hz) (mem_ball_self one_pos) hfd.continuous.continuousOn
        ⟨by linarith, hs.le⟩
      exact hin y (mem_ball_zero_iff.1 hy) hy0
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  -- the chart over the disc
  let S : OpenPartialHomeomorph (ℂ × ℝ) (S2 × ℝ) :=
    { toFun := fun p ↦ (P' p.1, t j + p.2)
      invFun := fun p ↦ (Q' p.1, p.2 - t j)
      source := univ ×ˢ Ioo (-1) 1
      target := {q}ᶜ ×ˢ Ioo (t j - 1) (t j + 1)
      map_source' := fun p hp ↦ ⟨hPq _, by
        obtain ⟨-, h1, h2⟩ := hp
        constructor <;> linarith⟩
      map_target' := fun p hp ↦ ⟨mem_univ _, by
        obtain ⟨-, h1, h2⟩ := hp
        constructor <;> linarith⟩
      left_inv' := fun p _ ↦ by simp [hQP']
      right_inv' := fun p hp ↦ by simp [hPQ' p.1 hp.1]
      open_source := isOpen_univ.prod isOpen_Ioo
      open_target := isOpen_compl_singleton.prod isOpen_Ioo
      continuousOn_toFun := ((hP'.continuous.comp continuous_fst).prodMk
        (continuous_const.add continuous_snd)).continuousOn
      continuousOn_invFun := (hQ'.continuousOn.comp continuousOn_fst fun p hp ↦ hp.1).prodMk
        (continuousOn_snd.sub continuousOn_const) }
  let κ := (hc j).toOpenPartialHomeomorph (c j)
  let e₁ := S.trans κ
  have he₁ : ∀ p, e₁ p = c j (P' p.1, t j + p.2) := fun p ↦ rfl
  have he₁s : ∀ y, e₁.symm y = (Q' (κ.symm y).1, (κ.symm y).2 - t j) := fun y ↦ rfl
  have he₁t : e₁.target ⊆ range (c j) := fun y hy ↦ by
    rw [← e₁.right_inv hy, he₁]
    exact mem_range_self _
  have hshell : ∀ p ∈ e₁.source, |t j + p.2| ≤ 2 := fun p hp ↦ by
    obtain ⟨⟨-, h1, h2⟩, -⟩ := hp
    have := abs_le.1 (ht j).le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have he₁d : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e₁ e₁.source := fun p hp ↦
    (((hcd j _ (hshell p hp)).contMDiffAt).comp p
      ((hP'.contMDiffAt.comp p contDiff_fst.contMDiff.contMDiffAt).prodMk
        (contDiff_const.add contDiff_snd).contMDiff.contMDiffAt)).contMDiffWithinAt
  have he₁d' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e₁.symm e₁.target := fun y hy ↦ by
    have hp := e₁.map_target hy
    have hy' : c j (S (e₁.symm y)) = y := e₁.right_inv hy
    have h1 := contMDiffAt_symm (hc j) (hcd j (S (e₁.symm y)) (hshell _ hp))
    rw [hy'] at h1
    have hk : κ.symm y = S (e₁.symm y) := by
      conv_lhs => rw [← hy']
      exact (hc j).toOpenPartialHomeomorph_left_inv
    have hne : (κ.symm y).1 ≠ q := by
      rw [hk]
      exact hPq _
    exact (((hQ'.contMDiffAt (isOpen_compl_singleton.mem_nhds hne)).comp y
      (contMDiffAt_fst.comp y h1)).prodMk_space
        ((contMDiffAt_snd.comp y h1).sub contMDiffAt_const)).contMDiffWithinAt
  have hσh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x ↦ σ * h x := contMDiff_const.mul hh.contMDiff
  have hlev : ∀ v, c j (v, t j) ∈ e₁.target → (e₁.symm (c j (v, t j))).2 = 0 := fun v _ ↦ by
    rw [he₁s, (hc j).toOpenPartialHomeomorph_left_inv]
    simp
  have hplane : ∀ z, e₁ (z, 0) = c j (P' z, t j) := fun z ↦ by simp [he₁]
  obtain ⟨e, hed, hed', hes, hsign, hlev', -, -⟩ :=
    exists_straightened_chart hσh he₁d he₁d'
      (fun p hp ↦ ⟨⟨mem_univ _, by
        rw [mem_singleton_iff.1 hp.2]
        norm_num⟩, mem_univ _⟩)
      (fun z hz ↦ by rw [hplane]; exact hpos z hz)
      (fun z hz ↦ by
        show σ * h (e₁ (z, 0)) = 0
        rw [hplane, show h (c j (P' z, t j)) = 0 from hrim z hz, mul_zero])
      fun z hz hd ↦ by
        have h0 : HasFDerivAt (fun w ↦ σ * f w) (0 : ℂ →L[ℝ] ℝ) z := by
          rw [← hd]
          simp only [hplane]
          exact ((contDiff_const.mul hfd).differentiable (by simp) z).hasFDerivAt
        refine mfderiv_const_mul_ne_zero (hf.mdifferentiableAt (by simp))
          (htr j (P' z) (hrim z hz)) hσ0 ?_
        have h1 : (fun v ↦ σ * h (c j (v, t j))) =ᶠ[𝓝 (P' z)] (fun w ↦ σ * f w) ∘ Q' :=
          eventually_of_mem (isOpen_compl_singleton.mem_nhds (hPq (ψ i z))) fun v hv ↦ by
            simp [f, hPQ' v hv]
        have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun w ↦ σ * f w) (Q' (P' z)) 0 := by
          rw [hQP', hasMFDerivAt_iff_hasFDerivAt]
          exact h0
        have h3 := ((hQ'.contMDiffAt (isOpen_compl_singleton.mem_nhds
          (hPq (ψ i z)))).mdifferentiableAt (by simp)).hasMFDerivAt
        refine ((h2.comp (P' z) h3).congr_of_eventuallyEq h1).mfderiv.trans ?_
        exact ContinuousLinearMap.zero_comp _
  have he : IsMeridianChart (fun x ↦ σ * h x) e :=
    ⟨hed, hed', hes, fun p hp ↦ (hsign p hp).1, fun p hp ↦ (hsign p hp).2⟩
  obtain ⟨τ₀, hτ₀, hslab⟩ := exists_slab_subset e.open_source hes
  obtain ⟨h₁, hs₁, hchart, hoff, hev, hreg⟩ := he.exists_cutFunction
    hσh hτ₀ (hslab τ₀ le_rfl)
  -- the levels meet the chart in its middle plane
  have het : e.target ⊆ range (c j) := fun y hy ↦ by
    rw [← e.right_inv hy]
    exact he₁t (hlev' _ (e.map_target hy)).1
  have hmid : ∀ l v, c l (v, t l) ∈ e.target → (e.symm (c l (v, t l))).2 = 0 := fun l v hy ↦ by
    obtain rfl : l = j := by_contra fun hlj ↦
      disjoint_left.1 (hdis hlj) (mem_range_self _) (het hy)
    obtain ⟨h1, h2⟩ := hlev' _ (e.map_target hy)
    rw [e.right_inv hy] at h1 h2
    exact h2.1 (hlev v h1)
  have hzero : ∀ l v, h₁ (c l (v, t l)) = 0 →
      c l (v, t l) ∉ e.target ∧ h₁ =ᶠ[𝓝 (c l (v, t l))] fun y ↦ σ * h y := fun l v h0 ↦ by
    suffices c l (v, t l) ∉ e.target from ⟨this, hev _ this⟩
    intro hy
    have h1 := (hchart _ (e.map_target hy)).2
    rw [e.right_inv hy] at h1
    have h2 := h1.1 h0
    rw [← Prod.mk.eta (p := e.symm (c l (v, t l))), hmid l v hy] at h2
    exact (handleModel_neg _).ne h2
  set R := (fun z ↦ e (z, 0)) '' sphere (0 : ℂ) 1
  have hsrc0 : ∀ z ∈ sphere (0 : ℂ) 1, ((z, 0) : ℂ × ℝ) ∈ e.source := fun z hz ↦
    hes ⟨sphere_subset_closedBall hz, rfl⟩
  have hRc : IsCompact R := (isCompact_sphere _ _).image_of_continuousOn
    (e.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsrc0)
  have hRp : IsPreconnected R :=
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image _
      (e.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsrc0)
  have hRt : R = e.target ∩ ⋃ k, C k := by
    rw [hCu]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hp := hsrc0 z hz
      refine ⟨e.map_source hp, ?_, ?_⟩
      · simpa [hσ0] using (he.eq_zero_iff _ hp).2 (mem_sphere_zero_iff_norm.1 hz)
      · obtain ⟨h1, h2⟩ := hlev' _ hp
        refine mem_iUnion.2 ⟨j, P' (e₁.symm (e (z, 0))).1, ?_⟩
        show _ = e (z, 0)
        conv_rhs => rw [← e₁.right_inv h1, he₁, h2.2 rfl, add_zero]
    · rintro ⟨hy, hy0, hyl⟩
      obtain ⟨l, v, rfl⟩ := mem_iUnion.1 hyl
      refine ⟨(e.symm (c l (v, t l))).1, mem_sphere_zero_iff_norm.2 ?_, ?_⟩
      · refine (he.eq_zero_iff _ (e.map_target hy)).1 ?_
        rw [e.right_inv hy, show h (c l (v, t l)) = 0 from hy0, mul_zero]
      · have h1 : ((e.symm (c l (v, t l))).1, (0 : ℝ)) = e.symm (c l (v, t l)) :=
          Prod.ext rfl (hmid l v hy).symm
        simp only [h1, e.right_inv hy]
  obtain ⟨k₀, hk₀⟩ := exists_eq_of_cover hC hCd e.open_target hRp hRc.isClosed
    ((NormedSpace.sphere_nonempty.2 zero_le_one).image _) hRt
  have htrace : levelTrace h₁ c t = levelTrace h c t \ C k₀ := by
    rw [hk₀, hRt, hCu]
    ext y
    constructor
    · rintro ⟨hy0, hyl⟩
      obtain ⟨l, v, rfl⟩ := mem_iUnion.1 hyl
      obtain ⟨h1, h2⟩ := hzero l v hy0
      refine ⟨⟨?_, hyl⟩, fun h3 ↦ h1 h3.1⟩
      simpa [hσ0] using h2.eq_of_nhds.symm.trans hy0
    · rintro ⟨⟨hy0, hyl⟩, hy⟩
      refine ⟨?_, hyl⟩
      show h₁ y = 0
      rw [(hev y fun h0 ↦ hy ⟨h0, hy0, hyl⟩).eq_of_nhds, show h y = 0 from hy0, mul_zero]
  refine ⟨σ, hσ, e, τ₀, h₁, he, ⟨hτ₀, hslab τ₀ le_rfl, hs₁, fun x hx ↦ hreg x (fun h0 ↦ ?_) hx,
    fun p hp ↦ (hchart p hp).1, fun p hp ↦ (hchart p hp).2, fun x hx ↦ (hoff x hx).1,
    fun x hx ↦ (hoff x hx).2⟩, hev, fun l v h0 ↦ ?_, n - 1, by omega, ?_⟩
  · exact mfderiv_const_mul_ne_zero (hh.contMDiff.mdifferentiableAt (by simp))
      (hh.regular x (by simpa [hσ0] using h0)) hσ0
  · obtain ⟨-, h1⟩ := hzero l v h0
    have h2 : (fun u ↦ h₁ (c l (u, t l))) =ᶠ[𝓝 v] fun u ↦ σ * h (c l (u, t l)) :=
      ((hc l).continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually h1
    rw [h2.mfderiv_eq]
    refine mfderiv_const_mul_ne_zero
      ((contMDiff_comp_level hh.contMDiff hcd ht l).mdifferentiableAt (by simp)) (htr l v ?_) hσ0
    simpa [hσ0] using h1.eq_of_nhds.symm.trans h0
  · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    refine ⟨C ∘ k₀.succAbove, fun _ ↦ hC _,
      fun a b hab ↦ hCd ((Fin.succAbove_right_injective).ne hab), ?_⟩
    rw [htrace, ← hCu]
    refine subset_antisymm (iUnion_subset fun a y hy ↦ ⟨mem_iUnion.2 ⟨_, hy⟩,
      disjoint_left.1 (hCd (Fin.succAbove_ne k₀ a)) hy⟩) ?_
    rintro y ⟨hy, hyk⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (show b ≠ k₀ from fun h0 ↦ hyk (h0 ▸ hb))
    exact mem_iUnion.2 ⟨a, hb⟩

/-- A collar has a smooth function on the whole manifold equal to the height on its middle
shell. -/
private theorem exists_heightFunction [T2Space N] {c : S2 × ℝ → N} (hc : IsOpenEmbedding c)
    (hcd : ∀ p, |p.2| ≤ 2 → IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c p) :
    ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ v s, |s| < 1 → g (c (v, s)) = s := by
  classical
  let b : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  let κ := hc.toOpenPartialHomeomorph c
  let g : N → ℝ := fun x ↦ if x ∈ range c then b (κ.symm x).2 * (κ.symm x).2 else 0
  have hval : ∀ p, g (c p) = b p.2 * p.2 := fun p ↦ by
    simp only [g, if_pos (mem_range_self p), κ, hc.toOpenPartialHomeomorph_left_inv]
  refine ⟨g, fun x ↦ ?_, fun v s hs ↦ ?_⟩
  · by_cases hx : x ∈ c '' (univ ×ˢ Ioo (-2 : ℝ) 2)
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
      have h2 := contMDiffAt_snd.comp _
        (contMDiffAt_symm hc (hcd p (abs_le.2 ⟨hp.1.le, hp.2.le⟩)))
      refine (((b.contDiff.mul contDiff_id).contMDiff.contMDiffAt).comp _ h2).congr_of_eventuallyEq
        (eventually_of_mem (hc.isOpen_range.mem_nhds (mem_range_self p)) fun y hy ↦ ?_)
      simp only [g, if_pos hy, Function.comp_apply]
      rfl
    · have hK : IsClosed (c '' (univ ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2))) :=
        ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
      have hxK : x ∉ c '' (univ ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2)) := by
        rintro ⟨p, ⟨-, h1, h2⟩, hp⟩
        exact hx ⟨p, ⟨mem_univ _, by linarith, by linarith⟩, hp⟩
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hK.isOpen_compl.mem_nhds hxK) fun y hy ↦ ?_)
      by_cases hyr : y ∈ range c
      · obtain ⟨p, rfl⟩ := hyr
        have h1 : p.2 ∉ Icc (-(3 / 2) : ℝ) (3 / 2) := fun h0 ↦
          hy (mem_image_of_mem c ⟨mem_univ _, h0⟩)
        rw [hval, b.zero_of_le_dist, zero_mul]
        rw [Real.dist_eq, sub_zero]
        exact (not_le.1 fun h0 ↦ h1 (abs_le.1 h0)).le
      · exact if_neg hyr
  · rw [hval, b.one_of_mem_closedBall, one_mul]
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    exact hs.le

/-- Collars have levels in their middle shells transversal to the zeros of a sphere system. -/
theorem exists_transverseLevels {N : Type} [TopologicalSpace N] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {h : N → ℝ} (hh : IsSphereSystem h)
    {c : Fin m → S2 × ℝ → N} (hc : ∀ j, IsOpenEmbedding (c j))
    (hcd : ∀ j p, |p.2| ≤ 2 → IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (c j) p) :
    ∃ t : Fin m → ℝ, (∀ j, |t j| < 1) ∧ IsTransverseLevels h c t := by
  choose g hg hgc using fun j ↦ exists_heightFunction (hc j) (hcd j)
  choose t ht htreg using fun j ↦ Canon.Sutured.exists_small_regularValue
    ((hc j).isOpenMap _ (isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))))
    hh.contMDiff (fun x _ ↦ hh.regular x) (hg j) zero_lt_one
  have habs : ∀ j, |t j| < 1 := fun j ↦ abs_lt.2 ⟨by linarith [(ht j).1], (ht j).2⟩
  refine ⟨t, habs, fun j v h0 hd ↦ ?_⟩
  have hd1 := hcd j (v, t j) ((habs j).le.trans one_le_two)
  have hs := htreg j _ (mem_image_of_mem _ ⟨mem_univ v, abs_lt.1 (habs j)⟩) h0 (hgc j v _ (habs j))
  obtain ⟨w, hw⟩ := hs (1, 0)
  obtain ⟨a, rfl⟩ := (hd1.mfderivToContinuousLinearEquiv (by simp)).surjective w
  have hpair : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y ↦ (h y, g j y) :=
    hh.contMDiff.prodMk_space (hg j)
  have hF := (hpair.mdifferentiableAt (by simp) (x := c j (v, t j))).hasMFDerivAt
  have hcD := (hd1.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt).comp _ hF).comp _ hcD
  have h2 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt).comp _ hF).comp _ hcD
  have hsnd : ((ContinuousLinearMap.snd ℝ ℝ ℝ : ℝ × ℝ → ℝ) ∘ fun y ↦ (h y, g j y)) ∘ c j
      =ᶠ[𝓝 (v, t j)] Prod.snd :=
    eventually_of_mem ((isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))).mem_nhds
      ⟨mem_univ v, abs_lt.1 (habs j)⟩) fun p hp ↦ hgc j p.1 p.2 (abs_lt.2 hp.2)
  have ha : a.2 = 0 := by
    have h3 := (h2.congr_of_eventuallyEq hsnd.symm).mfderiv
    rw [mfderiv_snd] at h3
    exact (DFunLike.congr_fun h3 a).trans (congrArg Prod.snd hw)
  have h4 := h1.comp v (((hasMFDerivAt_id (I := 𝓡 2) v)).prodMk
    (hasMFDerivAt_const (I' := 𝓘(ℝ, ℝ)) (t j) v))
  have h5 := DFunLike.congr_fun (h4.mfderiv.symm.trans hd) a.1
  have h6 : a = (a.1, 0) := Prod.ext rfl ha
  have h7 := congrArg Prod.fst hw
  rw [h6] at h7
  exact (one_ne_zero (α := ℝ)) (h7.symm.trans h5)

end KneserMilnor
