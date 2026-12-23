/-
Straightening a capped exterior along a surgery on the three-sphere.
-/
import Canon.Bridge.Proofs.CGP.SurgeryGluingCurves
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.InfinityChart
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.OuterSqueeze
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.TubeSqueeze
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedSubdivisionLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation

/-!
# Straightening

A closed manifold that contains a copy of a neighbourhood of the outside of the cube and of the
standard tubes is surgery on a link inside the cube, by a gluing that reads, up to a homeomorphism
of the manifold, the copy as the identity outside the cube.

## Main results

* `FiniteTypeFoundations.exists_straightGluing`, and `exists_straightGluing_of_gluing` from a
  given gluing.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

private theorem endPoint_notMem_openCube (i : ArcIndex g f) (b : Bool) :
    (endPoint i b 0 : Space) ∉ openCube :=
  (mem_modelSurface_zero.1 (endPoint i b 0).2).2

/-- A diffeomorphism of the sphere supported in an open set is carried to a homeomorphism of the
target of an open embedding of that set. -/
private theorem exists_homeomorph_carried {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] {P C : Set Canon.SphereThree} {a : Canon.SphereThree → M} (hP : IsOpen P)
    (hinj : InjOn a P) (ha : ContinuousOn a P) (hopen : ∀ W ⊆ P, IsOpen W → IsOpen (a '' W))
    (s : Canon.SphereThree ≃ₜ Canon.SphereThree) (hC : IsCompact C) (hCP : C ⊆ P)
    (hs : ∀ q ∉ C, s q = q) : ∃ t : M ≃ₜ M, ∀ q ∈ P, t (a q) = a (s q) := by
  classical
  have : Nonempty Canon.SphereThree := ⟨Canon.SphereThree.northPole⟩
  have hsP : ∀ (s : Canon.SphereThree ≃ₜ Canon.SphereThree), (∀ q ∉ C, s q = q) →
      ∀ q ∈ P, s q ∈ P := fun s hs q hq => by
    by_contra hn
    have e := s.injective (hs (s q) fun h => hn (hCP h))
    exact hn (e.symm ▸ hq)
  have hs' : ∀ q ∉ C, s.symm q = q := fun q hq =>
    s.injective (by rw [s.apply_symm_apply, hs q hq])
  let T : (Canon.SphereThree ≃ₜ Canon.SphereThree) → M → M := fun s y =>
    if y ∈ a '' P then a (s (invFunOn a P y)) else y
  have hT : ∀ s q, q ∈ P → T s (a q) = a (s q) := fun s q hq => by
    simp only [T, if_pos (mem_image_of_mem a hq), hinj.leftInvOn_invFunOn hq]
  have hfix : ∀ s, (∀ q ∉ C, s q = q) → ∀ y ∉ a '' C, T s y = y := fun s hs y hy => by
    by_cases h : y ∈ a '' P
    · obtain ⟨q, hq, rfl⟩ := h
      rw [hT s q hq, hs q fun h => hy ⟨q, h, rfl⟩]
    · exact if_neg h
  have hcont : ∀ s, (∀ q ∉ C, s q = q) → Continuous (T s) := fun s hs => by
    have hinv : ContinuousOn (invFunOn a P) (a '' P) :=
      (continuousOn_open_iff (hopen P subset_rfl hP)).2 fun W hW => by
        convert hopen (P ∩ W) inter_subset_left (hP.inter hW) using 1
        ext y
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨q, hq, rfl⟩, hy⟩
          rw [mem_preimage, hinj.leftInvOn_invFunOn hq] at hy
          exact ⟨q, ⟨hq, hy⟩, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨mem_image_of_mem a hq.1, by
            rw [mem_preimage, hinj.leftInvOn_invFunOn hq.1]; exact hq.2⟩
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ a '' P
    · have h1 : ContinuousOn (fun y => a (s (invFunOn a P y))) (a '' P) :=
        ha.comp (s.continuous.comp_continuousOn hinv) fun y hy => by
          obtain ⟨q, hq, rfl⟩ := hy
          rw [hinj.leftInvOn_invFunOn hq]
          exact hsP s hs q hq
      exact (h1.congr fun z hz => by simp only [T, if_pos hz]).continuousAt
        ((hopen P subset_rfl hP).mem_nhds hy)
    · exact continuousAt_id.congr (Filter.eventuallyEq_of_mem
        ((hC.image_of_continuousOn (ha.mono hCP)).isClosed.isOpen_compl.mem_nhds
          fun h => hy (image_mono hCP h)) fun z hz => (hfix s hs z hz).symm)
  have hinv : ∀ (s s' : Canon.SphereThree ≃ₜ Canon.SphereThree), (∀ q ∉ C, s q = q) →
      (∀ q, s' (s q) = q) → ∀ y, T s' (T s y) = y := fun s s' hs h y => by
    by_cases hy : y ∈ a '' P
    · obtain ⟨q, hq, rfl⟩ := hy
      rw [hT s q hq, hT s' _ (hsP s hs q hq), h]
    · simp only [T, if_neg hy]
  exact ⟨{ toFun := T s, invFun := T s.symm, left_inv := hinv s _ hs s.symm_apply_apply,
           right_inv := hinv s.symm _ hs' s.apply_symm_apply,
           continuous_toFun := hcont s hs, continuous_invFun := hcont s.symm hs' }, hT s⟩

/-- A local diffeomorphism maps open sets to open sets. -/
private theorem isOpen_image_of_isLocalDiffeomorphAt {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {a : Canon.SphereThree → M}
    {W : Set Canon.SphereThree} (hW : IsOpen W)
    (ha : ∀ q ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a q) : IsOpen (a '' W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨Φ, hqs, hqe⟩ := ha q hq
  have hopen := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (hW.inter Φ.open_source) inter_subset_right
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨q, ⟨hq, hqs⟩, (hqe hqs).symm⟩) (by
    rintro _ ⟨z, ⟨hz, hzs⟩, rfl⟩
    exact ⟨z, hz, hqe hzs⟩)

/-- A surgery gluing is moved along an orientation-preserving diffeomorphism of the sphere which
keeps the tubes off the point at infinity. -/
private theorem exists_gluing_moved {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Canon.ManifoldOrientation (𝓡 3) M} {L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → Space} {ψ : Canon.SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (hL : L.IsSurgeryGluing o τ ψ σ)
    (Φ : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree)
    (hΦ : ∀ q, Canon.PreservesOrientationAt (Canon.ManifoldOrientation.sphere 3)
      (Canon.ManifoldOrientation.sphere 3) Φ q)
    (hN : ∀ i p, Φ (Canon.toSphereThree (τ i p)) ≠ Canon.SphereThree.northPole) :
    ∃ (L' : Canon.Link) (τ' : Fin L'.numComponents → ℝ × ℂ → Space)
      (σ' : Fin L'.numComponents → ℝ × ℂ → M),
      L'.IsSurgeryGluing o τ' (ψ ∘ Φ.symm) σ' ∧ L'.sphereImage = Φ '' L.sphereImage ∧
      L'.numComponents = L.numComponents ∧
      ∀ j p, ∃ i q, Canon.toSphereThree (τ' j p) = Φ (Canon.toSphereThree (τ i q)) := by
  have hT : Canon.IsTubeSystem fun i p => Φ (Canon.toSphereThree (τ i p)) :=
    { isLocalDiffeomorph := fun i p => by
        exact (((hL.tubes.isLocalDiffeomorphAt i p).comp (K := 𝓡 3) (P := Canon.SphereThree)
          (Canon.isLocalDiffeomorphAt_toSphereThree _))).comp (K := 𝓡 3)
          (P := Canon.SphereThree) (Φ.isLocalDiffeomorph _)
      periodic := fun i t z => by simp only [hL.tubes.periodic]
      eq_imp := fun i j p q e => hL.tubes.eq_imp i j p q
        (Canon.toSphereThree_injective (Φ.injective e)) }
  have hT' := hT.ofSphereThree hN
  have hback : ∀ i p, Canon.toSphereThree (Canon.ofSphereThree (Φ (Canon.toSphereThree (τ i p)))) =
      Φ (Canon.toSphereThree (τ i p)) := fun i p => Canon.toSphereThree_ofSphereThree (hN i p)
  have himg : hT'.coreLink.sphereImage = Φ '' L.sphereImage := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨Canon.toSphereThree (L.curve i t), ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩,
        (congrArg (fun x => Φ (Canon.toSphereThree x)) (hL.tubes.core i t).symm).trans
          (hback i (t, 0)).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, by rw [← hL.tubes.core]; exact hback i (t, 0)⟩
  have hoff : ∀ q, q ∉ hT'.coreLink.sphereImage ↔ Φ.symm q ∉ L.sphereImage := fun q => by
    rw [himg]
    refine not_congr ⟨?_, fun h => ⟨_, h, Φ.apply_symm_apply q⟩⟩
    rintro ⟨y, hy, rfl⟩
    rwa [Φ.symm_apply_apply]
  have hext : (ψ ∘ Φ.symm) '' hT'.coreLink.sphereImageᶜ = ψ '' L.sphereImageᶜ := by
    rw [image_comp]
    congr 1
    refine Subset.antisymm ?_ fun y hy => ⟨Φ y, (hoff _).2 ?_, Φ.symm_apply_apply y⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact (hoff q).1 hq
    · rwa [Φ.symm_apply_apply]
  refine ⟨hT'.coreLink, fun i p => Canon.ofSphereThree (Φ (Canon.toSphereThree (τ i p))), σ,
    ?_, himg, rfl, fun j p => ⟨j, p, hback j p⟩⟩
  refine
    { tubes := hT'.isOpenTubeFamily
      exterior_localDiffeomorph := fun q hq => (Φ.symm.isLocalDiffeomorph q).comp
        (K := 𝓡 3) (P := M) (hL.exterior_localDiffeomorph _ ((hoff q).1 hq))
      exterior_injective := fun q hq q' hq' e =>
        Φ.symm.injective (hL.exterior_injective ((hoff q).1 hq) ((hoff q').1 hq') e)
      exterior_oriented := fun x hx => ?_
      solid_localDiffeomorph := hL.solid_localDiffeomorph
      solid_periodic := hL.solid_periodic
      gluing := fun i t u r hr => ?_
      core_eq_imp := hL.core_eq_imp
      core_notMem := fun i t => hext ▸ hL.core_notMem i t
      cover := fun x => hext ▸ hL.cover x }
  · have hx' : Canon.toSphereThree x ∉ hT'.coreLink.sphereImage := fun h =>
      hx (Canon.toSphereThree_injective.mem_set_image.1 h)
    have hΦs : Canon.PreservesOrientationAt (Canon.ManifoldOrientation.sphere 3)
        (Canon.ManifoldOrientation.sphere 3) Φ.symm (Canon.toSphereThree x) := by
      have h := hΦ (Φ.symm (Canon.toSphereThree x))
      have e := h.of_comp_right (g := Φ.symm) (o'' := Canon.ManifoldOrientation.sphere 3)
        (by
          rw [show (⇑Φ.symm ∘ ⇑Φ) = id from funext Φ.symm_apply_apply]
          exact Canon.preservesOrientationAt_id _)
        (Φ.symm.contMDiff.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp))
      rwa [Φ.apply_symm_apply] at e
    exact Canon.isPositiveFrame_differential_single
      (((hL.preservesOrientationAt_exterior ((hoff _).1 hx') L.isClosed_sphereImage).comp hΦs
        ((hL.exterior_localDiffeomorph _ ((hoff _).1 hx')).mdifferentiableAt (by simp))
        (Φ.symm.contMDiff.mdifferentiableAt (by simp))).comp
        (Canon.preservesOrientationAt_toSphereThree x)
        (((Φ.symm.isLocalDiffeomorph _).comp (K := 𝓡 3) (P := M)
          (hL.exterior_localDiffeomorph _ ((hoff _).1 hx'))).mdifferentiableAt (by simp))
        ((Canon.isLocalDiffeomorphAt_toSphereThree x).mdifferentiableAt (by simp)))
  · exact (hL.gluing i t u r hr).trans (congrArg ψ ((congrArg Φ.symm (hback i _)).trans
      (Φ.symm_apply_apply _)).symm)

/-- An isotopy takes the core of a capped exterior off the new cores of a surgery on a link; the
open set of points which land off them is read in the sphere. -/
private theorem exists_readBack (N : Canon.ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    {P : Set Canon.SphereThree} {a : Canon.SphereThree → N.carrier} (hP : IsOpen P)
    (hout : (Canon.toSphereThree '' openCube)ᶜ ⊆ P)
    (harc : ∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
      Canon.toSphereThree (standardArc i (t, w)) ∈ P)
    (hinj : InjOn a P) (hloc : ∀ q ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a q)
    (hor : ∀ x, Canon.toSphereThree x ∈ P →
      Canon.IsPositiveFrame (N.orientation.orient (a (Canon.toSphereThree x)))
        fun i => Canon.differential 𝓘(ℝ, Space) (𝓡 3) (a ∘ Canon.toSphereThree) x
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1))
    {L : Canon.Link} {τ₀ : Fin L.numComponents → ℝ × ℂ → Space}
    {ψ : Canon.SphereThree → N.carrier} {σ₀ : Fin L.numComponents → ℝ × ℂ → N.carrier}
    (g₀ : L.IsSurgeryGluing N.orientation τ₀ ψ σ₀)
    {k : Fin L.numComponents ⊕ Unit → ℝ → N.carrier} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j))
    (hclosed : IsClosed (⋃ j, range (k j))) (hkσ : ∀ i t, k (.inl i) t = σ₀ i (t, 0)) :
    ∃ (H : N.carrier ≃ₜ N.carrier) (U : Set Canon.SphereThree)
      (e : Canon.SphereThree → Canon.SphereThree),
      IsOpen U ∧ U ⊆ P ∧
      Canon.SphereThree.northPole ∈ U ∧
      (∀ (i : ArcIndex g f), ∀ t ∈ Icc (0 : ℝ) 1,
        Canon.toSphereThree (standardArc i (t, 0)) ∈ U) ∧
      (∀ (i : ArcIndex g f) (b : Bool), ∀ μ ∈ Icc (0 : ℝ) 1,
        -Canon.toSphereThree
          (μ • -((‖(endPoint i b 0 : Space)‖ ^ 2)⁻¹ • (endPoint i b 0 : Space))) ∈ U) ∧
      (∀ q ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e q) ∧ InjOn e U ∧
      (∀ q ∈ U, e q ∉ L.sphereImage) ∧ (∀ q ∈ U, ψ (e q) = H (a q)) ∧
      ∀ x, Canon.toSphereThree x ∈ U → Canon.PreservesOrientationAt
        (Canon.ManifoldOrientation.sphere 3) (Canon.ManifoldOrientation.sphere 3) e
        (Canon.toSphereThree x) := by
  classical
  have hNO : Canon.SphereThree.northPole ∈ (Canon.toSphereThree '' openCube)ᶜ :=
    fun ⟨x, _, e⟩ => Canon.toSphereThree_ne_northPole x e
  have hac : ContinuousOn a P := fun q hq =>
    (hloc q hq).contMDiffAt.continuousAt.continuousWithinAt
  let x₀ : ArcIndex g f → Bool → Space := fun i b => (endPoint i b 0 : Space)
  let path : (ArcIndex g f × Option Bool) ⊕ Unit → ℝ → Canon.SphereThree :=
    Sum.elim (fun j t => match j.2 with
      | none => Canon.toSphereThree (standardArc j.1 (t, 0))
      | some b => -Canon.toSphereThree (t • -((‖x₀ j.1 b‖ ^ 2)⁻¹ • x₀ j.1 b)))
      fun _ _ => Canon.SphereThree.northPole
  have hpathP : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, path j t ∈ P := by
    rintro (⟨i, _ | b⟩ | _) t ht
    · exact harc i t 0 ht (norm_zero.trans_le zero_le_one)
    · exact hout (neg_toSphereThree_smul_mem (endPoint_notMem_openCube i b) ht)
    · exact hout hNO
  have hpath : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (path j) := by
    rintro (⟨i, _ | b⟩ | _)
    · exact Canon.contMDiff_toSphereThree.comp
        ((contDiff_standardArc i).comp (contDiff_id.prodMk contDiff_const)).contMDiff
    · exact isLocalDiffeomorph_neg_toSphereThree.contMDiff.comp
        (contDiff_id.smul contDiff_const).contMDiff
    · exact contMDiff_const
  obtain ⟨h, hh, hd⟩ := Canon.exists_isIsotopicToIdIn_disjoint_curves hk hclosed subset_rfl
    (γ := fun j t => a (path j t)) (S := fun _ => Icc (0 : ℝ) 1) (fun _ => isCompact_Icc)
    (fun _ => convex_Icc 0 1)
    (fun j t ht => ((hloc _ (hpathP j t ht)).contMDiffAt.comp t (hpath j t)).contMDiffWithinAt)
    (B := ∅) isCompact_empty (empty_disjoint _) isOpen_univ fun _ => subset_univ _
  obtain ⟨H, rfl⟩ := hh.exists_diffeomorph
  have hHo := hh.isCompactlyIsotopicToId.isOrientationPreserving (o := N.orientation)
  set U : Set Canon.SphereThree := P ∩ (fun q => H (a q)) ⁻¹' (⋃ j, range (k j))ᶜ with hU
  have hpathU : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, path j t ∈ U := fun j t ht =>
    ⟨hpathP j t ht, fun hm => disjoint_left.1 hd
      ⟨a (path j t), Or.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩), rfl⟩ hm⟩
  obtain ⟨φ, -, hφ⟩ := g₀.exists_exteriorInverse
  have hcores : ∀ q ∈ U, H (a q) ∉ Canon.tubeCores σ₀ := fun q hq hm => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
    exact hq.2 (mem_iUnion.2 ⟨.inl i, t, (hkσ i t).trans ht⟩)
  refine ⟨H.toHomeomorph, U, fun q => φ (H (a q)),
    (H.continuous.comp_continuousOn hac).isOpen_inter_preimage hP hclosed.isOpen_compl,
    inter_subset_left, hpathU (Sum.inr ()) 0 (left_mem_Icc.2 zero_le_one),
    fun i t ht => hpathU (.inl (i, none)) t ht, fun i b μ hμ => hpathU (.inl (i, some b)) μ hμ,
    fun q hq => ((hloc q hq.1).comp (K := 𝓡 3) (P := N.carrier) (H.isLocalDiffeomorph _)).comp
      (K := 𝓡 3) (P := Canon.SphereThree) (hφ _ (hcores q hq)).2.2.1,
    fun q hq q' hq' e => hinj hq.1 hq'.1 (H.injective ((hφ _ (hcores q hq)).2.1.symm.trans
      ((congrArg ψ e).trans (hφ _ (hcores q' hq')).2.1))),
    fun q hq => (hφ _ (hcores q hq)).1, fun q hq => (hφ _ (hcores q hq)).2.1, fun x hx => ?_⟩
  have h1 : Canon.PreservesOrientationAt (Canon.standardOrientation 3) N.orientation
      (a ∘ Canon.toSphereThree) x :=
    Canon.preservesOrientationAt_of_isPositiveFrame_single (hor x hx.1)
  have h2 : Canon.PreservesOrientationAt (Canon.ManifoldOrientation.sphere 3) N.orientation a
      (Canon.toSphereThree x) :=
    (Canon.preservesOrientationAt_toSphereThree x).of_comp_right h1
      ((hloc _ hx.1).mdifferentiableAt (by simp))
      ((Canon.isLocalDiffeomorphAt_toSphereThree x).mdifferentiableAt (by simp))
  exact (hφ _ (hcores _ hx)).2.2.2.comp (f := H ∘ a)
    (Canon.PreservesOrientationAt.comp (hHo _) h2 (H.contMDiff.mdifferentiableAt (by simp))
      ((hloc _ hx.1).mdifferentiableAt (by simp)))
    ((hφ _ (hcores _ hx)).2.2.1.mdifferentiableAt (by simp))
    (((hloc _ hx.1).comp (K := 𝓡 3) (P := N.carrier)
      (H.isLocalDiffeomorph _)).mdifferentiableAt (by simp))

/-- An orientation-preserving open embedding of a neighbourhood of a ball around infinity is
undone on a smaller ball by a diffeomorphism of the sphere. -/
private theorem exists_ballUndo {U : Set Canon.SphereThree}
    {e : Canon.SphereThree → Canon.SphereThree}
    (he : ∀ q ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e q) (heinj : InjOn e U)
    (hor : ∀ x, Canon.toSphereThree x ∈ U → Canon.PreservesOrientationAt
      (Canon.ManifoldOrientation.sphere 3) (Canon.ManifoldOrientation.sphere 3) e
      (Canon.toSphereThree x))
    {ε : ℝ} (hε : 0 < ε)
    (hU : ∀ y ∈ ball (0 : Space) (4 * ε), -Canon.toSphereThree y ∈ U) :
    ∃ Φ : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree,
      (∀ o : Manifold.Orientation (𝓡 3) Canon.SphereThree, o.Preserves o Φ) ∧
      ∀ y ∈ closedBall (0 : Space) ε, Φ (e (-Canon.toSphereThree y)) = -Canon.toSphereThree y := by
  let o := Canon.ManifoldOrientation.sphere 3
  let b := OpenPartialHomeomorph.univBall (0 : Space) (4 * ε)
  have hbt : b.target = ball (0 : Space) (4 * ε) :=
    OpenPartialHomeomorph.univBall_target _ (by linarith)
  let ι : Space → Canon.SphereThree := fun v => -Canon.toSphereThree (b v)
  have hι : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι := fun v =>
    (Canon.isLocalDiffeomorphAt_univBall (by linarith) v).comp (K := 𝓡 3)
      (P := Canon.SphereThree) (isLocalDiffeomorph_neg_toSphereThree _)
  have hιinj : Injective ι := fun v w h =>
    b.injOn (by simp [b]) (by simp [b]) (injective_neg_toSphereThree h)
  have hιU : ∀ v, ι v ∈ U := fun v => hU _ (hbt ▸ b.map_source (by simp [b]))
  have hιe : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ ι) := fun v =>
    (hι v).comp (K := 𝓡 3) (P := Canon.SphereThree) (he _ (hιU v))
  set v₁ : Space := EuclideanSpace.single 0 1 with hv₁
  have hv₁N : ι v₁ ≠ Canon.SphereThree.northPole := fun h => by
    rw [← neg_toSphereThree_zero] at h
    have h' : b v₁ = b 0 :=
      (injective_neg_toSphereThree h).trans (OpenPartialHomeomorph.univBall_apply_zero _ _).symm
    exact one_ne_zero (α := ℝ) (by
      simpa [hv₁] using congrArg (fun x : Space => x 0) (b.injOn (by simp [b]) (by simp [b]) h'))
  obtain ⟨o', ho', hoo'⟩ : ∃ o' : Canon.ManifoldOrientation (𝓡 3) Canon.SphereThree,
      Canon.PreservesOrientationAt (Canon.standardOrientation 3) o' ι v₁ ∧
        (o' = o ∨ o' = -o) := by
    rcases Canon.preservesOrientationAt_or_neg (o := Canon.standardOrientation 3) (o' := o)
      (Canon.bijective_differential (hι v₁) (by simp)) with h | h
    exacts [⟨o, h, Or.inl rfl⟩, ⟨-o, h, Or.inr rfl⟩]
  have hιeor : Canon.PreservesOrientationAt (Canon.standardOrientation 3) o' (e ∘ ι) v₁ := by
    have h1 := hor (Canon.ofSphereThree (ι v₁))
      (by rw [Canon.toSphereThree_ofSphereThree hv₁N]; exact hιU _)
    rw [Canon.toSphereThree_ofSphereThree hv₁N] at h1
    refine Canon.PreservesOrientationAt.comp ?_ ho' ((he _ (hιU _)).mdifferentiableAt (by simp))
      ((hι _).mdifferentiableAt (by simp))
    rcases hoo' with rfl | rfl
    exacts [h1, Canon.preservesOrientationAt_neg_neg_iff.2 h1]
  have hpres : ∀ i : Space → Canon.SphereThree, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i →
      Canon.PreservesOrientationAt (Canon.standardOrientation 3) o' i v₁ →
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.ofOther o') i :=
    fun i hi h => ((Manifold.Orientation.euclidean 3).preserves_toOther_iff _ i).1 (by
      rw [Manifold.Orientation.toOther_euclidean, Manifold.Orientation.toOther_ofOther]
      exact fun v => Canon.PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => (hi y).contMDiffAt.of_le (by simp))
        (fun y _ => Canon.bijective_differential (hi y) (by simp)) (mem_univ _) h (mem_univ v))
  have : PreconnectedSpace Canon.SphereThree := Subtype.preconnectedSpace
    (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
  obtain ⟨Φ, hΦo, -, hΦ⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (Manifold.Orientation.ofOther o') isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    hιe (fun v w h => hιinj (heinj (hιU v) (hιU w) h)) (hpres _ hιe hιeor)
    (fun _ => mem_univ _) hι hιinj (hpres _ hι ho') fun _ => mem_univ _
  refine ⟨Φ, hΦo, fun y hy => ?_⟩
  rw [mem_closedBall_zero_iff] at hy
  have hyt : y ∈ b.target := by
    rw [hbt, mem_ball_zero_iff]
    linarith
  have hv : b.symm y ∈ closedBall (0 : Space) 1 := by
    rw [mem_closedBall_zero_iff]
    by_contra! hlt
    have hsq : ‖b (b.symm y)‖ = 4 * ε * (√(1 + ‖b.symm y‖ ^ 2))⁻¹ * ‖b.symm y‖ := by
      have hb : ∀ v, b v = (4 * ε) • ((√(1 + ‖v‖ ^ 2))⁻¹ • v) +ᵥ (0 : Space) := fun v => by
        simp only [b, OpenPartialHomeomorph.univBall, dif_pos (show 0 < 4 * ε by linarith)]
        rfl
      rw [hb (b.symm y), vadd_eq_add, add_zero, norm_smul, norm_smul, norm_inv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by linarith)]
      ring
    rw [b.right_inv hyt] at hsq
    have hs : √(1 + ‖b.symm y‖ ^ 2) ≤ 2 * ‖b.symm y‖ :=
      (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
    have hs0 : 0 < √(1 + ‖b.symm y‖ ^ 2) := by positivity
    rw [mul_right_comm, ← div_eq_mul_inv, eq_div_iff hs0.ne'] at hsq
    nlinarith
  have h := hΦ _ hv
  simp only [Function.comp_apply, ι, b.right_inv hyt] at h
  exact h

/-- **Straightening a gluing.** A surgery gluing of a closed manifold that contains a copy of an
open set around the outside of the cube and the standard tubes gives one on as many components in
the cube, which reads that copy, up to a homeomorphism, through a map of the sphere which is the
identity near the outside of the cube. -/
theorem exists_straightGluing_of_gluing (N : Canon.ClosedOrientedManifold 3)
    [ConnectedSpace N.carrier]
    {P : Set Canon.SphereThree} {a : Canon.SphereThree → N.carrier}
    (hP : IsOpen P) (hout : (Canon.toSphereThree '' openCube)ᶜ ⊆ P)
    (harc : ∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
      Canon.toSphereThree (standardArc i (t, w)) ∈ P)
    (hinj : InjOn a P) (hloc : ∀ q ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a q)
    (hor : ∀ x, Canon.toSphereThree x ∈ P →
      Canon.IsPositiveFrame (N.orientation.orient (a (Canon.toSphereThree x)))
        fun i => Canon.differential 𝓘(ℝ, Space) (𝓡 3) (a ∘ Canon.toSphereThree) x
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1))
    {L₀ : Canon.Link} {τ₀ : Fin L₀.numComponents → ℝ × ℂ → Space}
    {ψ₀ : Canon.SphereThree → N.carrier} {σ₀ : Fin L₀.numComponents → ℝ × ℂ → N.carrier}
    (g₀ : L₀.IsSurgeryGluing N.orientation τ₀ ψ₀ σ₀)
    {k : Fin L₀.numComponents ⊕ Unit → ℝ → N.carrier} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j))
    (hclosed : IsClosed (⋃ j, range (k j))) (hkσ : ∀ i t, k (.inl i) t = σ₀ i (t, 0)) :
    ∃ (L : Canon.Link) (τ : Fin L.numComponents → ℝ × ℂ → Space)
      (ψ : Canon.SphereThree → N.carrier) (σ : Fin L.numComponents → ℝ × ℂ → N.carrier)
      (D : N.carrier ≃ₜ N.carrier) (V W : Set Canon.SphereThree)
      (e : Canon.SphereThree → Canon.SphereThree),
      L.numComponents = L₀.numComponents ∧
      L.IsSurgeryGluing N.orientation τ ψ σ ∧ (∀ j p, τ j p ∈ openCube) ∧
      IsOpen V ∧ V ⊆ P ∧ (Canon.toSphereThree '' openCube)ᶜ ⊆ V ∧
      (∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
        Canon.toSphereThree (standardArc i (t, w)) ∈ V) ∧
      (∀ q ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e q) ∧ InjOn e V ∧
      (IsOpen W ∧ (Canon.toSphereThree '' openCube)ᶜ ⊆ W ∧ W ⊆ V ∧ EqOn e id W) ∧
      (∀ q ∈ V, e q ∉ L.sphereImage) ∧
      ∀ q ∈ V, D (ψ (e q)) = a q := by
  classical
  obtain ⟨H, U, e₀, hUo, hUP, hNU, hcoreU, hspineU, he₀, he₀inj, he₀L, he₀ψ, he₀or⟩ :=
    exists_readBack (g := g) (f := f) N hP hout harc hinj hloc hor g₀ hk hclosed hkσ
  set Out : Set Canon.SphereThree := (Canon.toSphereThree '' openCube)ᶜ with hOut
  have hcube : IsOpen openCube := by
    rw [openCube, ← interior_standardCube]
    exact isOpen_interior
  have hOutc : IsClosed Out :=
    (Canon.isOpenEmbedding_toSphereThree.isOpenMap _ hcube).isClosed_compl
  have hNO : Canon.SphereThree.northPole ∈ Out := fun ⟨x, _, e⟩ =>
    Canon.toSphereThree_ne_northPole x e
  have hac : ContinuousOn a P := fun q hq =>
    (hloc q hq).contMDiffAt.continuousAt.continuousWithinAt
  -- the squeeze
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1
    (hUo.preimage isLocalDiffeomorph_neg_toSphereThree.contMDiff.continuous) 0 (by
      show -Canon.toSphereThree 0 ∈ U
      rw [neg_toSphereThree_zero]
      exact hNU)
  set ε := min (r / 8) 1 with hεd
  have hεr : ε ≤ r / 8 := min_le_left _ _
  have hε : 0 < ε := lt_min (by linarith) one_pos
  obtain ⟨s₁, C₁, hC₁, hC₁P, hs₁, hs₁o, hs₁Out, hs₁core⟩ := exists_outerSqueeze (g := g) (f := f)
    hP hUo hout hcoreU hspineU hε (min_le_right _ _)
  obtain ⟨s₂, C₂, hC₂, hC₂P, hs₂, hs₂o, hs₂Out, hs₂tube⟩ := exists_tubeSqueeze (g := g) (f := f)
    hP (hUo.preimage s₁.continuous) harc hs₁core
  let s : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree := s₂.trans s₁
  have hsfix : ∀ q ∉ C₁ ∪ C₂, s q = q := fun q hq => by
    show s₁ (s₂ q) = q
    rw [hs₂ q fun h => hq (Or.inr h), hs₁ q fun h => hq (Or.inl h)]
  have hso : ∀ o : Manifold.Orientation (𝓡 3) Canon.SphereThree, o.Preserves o s := fun o =>
    (hs₁o o).comp (hs₂o o) (s₁.contMDiff.mdifferentiable (by simp))
      (s₂.contMDiff.mdifferentiable (by simp))
  obtain ⟨sN, hsN⟩ := exists_homeomorph_carried hP hinj hac
    (fun W hW hWo => isOpen_image_of_isLocalDiffeomorphAt hWo fun q hq => hloc q (hW hq))
    s.toHomeomorph (hC₁.union hC₂) (union_subset hC₁P hC₂P) hsfix
  obtain ⟨Φ₀, hΦ₀o, hΦ₀⟩ := exists_ballUndo he₀ he₀inj he₀or (mul_pos two_pos hε)
    fun y hy => hrU (ball_subset_ball (by linarith) hy)
  -- straightened
  let Φ : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree := Φ₀.trans s.symm
  let e : Canon.SphereThree → Canon.SphereThree := fun q => Φ (e₀ (s q))
  set V : Set Canon.SphereThree := s ⁻¹' U with hV
  have hVP : V ⊆ P := fun q hq => by
    by_cases h : q ∈ C₁ ∪ C₂
    · exact union_subset hC₁P hC₂P h
    · exact hsfix q h ▸ hUP hq
  set W : Set Canon.SphereThree :=
    s ⁻¹' ((fun y => -Canon.toSphereThree y) '' ball (0 : Space) (2 * ε)) with hW
  have hWo : IsOpen W :=
    (isLocalDiffeomorph_neg_toSphereThree.isLocalHomeomorph.isOpenMap _ isOpen_ball).preimage
      s.continuous
  have hOutW : Out ⊆ W := fun q hq => by
    obtain ⟨y, hy, hyq⟩ := hs₁Out (hs₂Out hq)
    exact ⟨y, closedBall_subset_ball (by linarith) hy, hyq⟩
  have hWV : W ⊆ V := fun q hq => by
    obtain ⟨y, hy, hyq⟩ := hq
    show s q ∈ U
    rw [← hyq]
    exact hrU (ball_subset_ball (by linarith) hy)
  have hOutV : Out ⊆ V := hOutW.trans hWV
  have heid : EqOn e id W := fun q hq => by
    obtain ⟨y, hy, hyq⟩ := hq
    have h1 : Φ₀ (e₀ (s q)) = s q :=
      (congrArg (fun z => Φ₀ (e₀ z)) hyq.symm).trans
        ((hΦ₀ y (ball_subset_closedBall hy)).trans hyq)
    exact (congrArg s.symm h1).trans (s.symm_apply_apply q)
  have heinj : InjOn e V := fun q hq q' hq' h =>
    s.injective (he₀inj hq hq' (Φ.injective h))
  have hLout : ∀ i t, Φ (Canon.toSphereThree (τ₀ i (t, 0))) ∉ Out := fun i t hm => by
    refine he₀L _ (hOutV hm) ?_
    have h1 : e₀ (s (Φ (Canon.toSphereThree (τ₀ i (t, 0))))) =
        Canon.toSphereThree (τ₀ i (t, 0)) := Φ.injective (heid (hOutW hm))
    rw [h1, g₀.tubes.core]
    exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩
  choose δ hδ hδout using fun i => Canon.exists_radius_notMem
    (f := fun p => Φ (Canon.toSphereThree (τ₀ i p)))
    (Φ.continuous.comp (Canon.continuous_toSphereThree.comp (g₀.tubes.smooth i).continuous))
    (fun t z => by simp only [g₀.tubes.periodic]) hOutc (hLout i)
  have g₁ := g₀.shrink hδ
  have hΦor : ∀ q, Canon.PreservesOrientationAt (Canon.ManifoldOrientation.sphere 3)
      (Canon.ManifoldOrientation.sphere 3) Φ q :=
    (Manifold.Orientation.preserves_ofOther_iff _ _ _).1 (((hso _).of_inverse s.apply_symm_apply
      (s.contMDiff.mdifferentiable (by simp)) (s.symm.contMDiff.mdifferentiable (by simp))).comp
        (hΦ₀o _) (s.symm.contMDiff.mdifferentiable (by simp))
        (Φ₀.contMDiff.mdifferentiable (by simp)))
  obtain ⟨L, τ, σ, hL, himg, hn, hτ⟩ := exists_gluing_moved g₁ Φ hΦor fun i p h =>
    hδout i p.1 _ (Canon.norm_squeeze_lt (hδ i) p.2) (h ▸ hNO)
  refine ⟨L, τ, ψ₀ ∘ Φ.symm, σ, H.symm.trans sN.symm, V, W, e, hn, hL, fun j p => ?_,
    hUo.preimage s.continuous, hVP, hOutV, fun i t w ht hw => hs₂tube i t w ht hw, fun q hq => ?_,
    heinj, ⟨hWo, hOutW, hWV, heid⟩, fun q hq hm => ?_, fun q hq => ?_⟩
  · obtain ⟨i, p', hp⟩ := hτ j p
    have h1 : Canon.toSphereThree (τ j p) ∉ Out := hp ▸ hδout i p'.1 _
      (Canon.norm_squeeze_lt (hδ i) p'.2)
    obtain ⟨x, hx, hxe⟩ := not_not.1 h1
    rwa [← Canon.toSphereThree_injective hxe]
  · exact ((s.isLocalDiffeomorph q).comp (K := 𝓡 3) (P := Canon.SphereThree) (he₀ _ hq)).comp
      (K := 𝓡 3) (P := Canon.SphereThree) (Φ.isLocalDiffeomorph _)
  · rw [himg] at hm
    obtain ⟨z, hz, hze⟩ := hm
    exact he₀L _ hq (Φ.injective hze ▸ hz)
  · show sN.symm (H.symm (ψ₀ (Φ.symm (Φ (e₀ (s q)))))) = a q
    have h1 : H.symm (ψ₀ (Φ.symm (Φ (e₀ (s q))))) = a (s q) := by
      rw [Φ.symm_apply_apply, he₀ψ _ hq, H.symm_apply_apply]
    rw [h1]
    refine sN.injective ((sN.apply_symm_apply _).trans ?_)
    exact (hsN q (hVP hq)).symm

/-- **Straightening.** A closed manifold that contains a copy of an open set around the outside
of the cube and the standard tubes is surgery on a link in the cube, whose gluing reads that copy,
up to a homeomorphism, through a map of the sphere which is the identity near the outside of the
cube. -/
theorem exists_straightGluing (N : Canon.ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    {P : Set Canon.SphereThree} {a : Canon.SphereThree → N.carrier}
    (hP : IsOpen P) (hout : (Canon.toSphereThree '' openCube)ᶜ ⊆ P)
    (harc : ∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
      Canon.toSphereThree (standardArc i (t, w)) ∈ P)
    (hinj : InjOn a P) (hloc : ∀ q ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a q)
    (hor : ∀ x, Canon.toSphereThree x ∈ P →
      Canon.IsPositiveFrame (N.orientation.orient (a (Canon.toSphereThree x)))
        fun i => Canon.differential 𝓘(ℝ, Space) (𝓡 3) (a ∘ Canon.toSphereThree) x
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) :
    ∃ (L : Canon.Link) (τ : Fin L.numComponents → ℝ × ℂ → Space)
      (ψ : Canon.SphereThree → N.carrier) (σ : Fin L.numComponents → ℝ × ℂ → N.carrier)
      (D : N.carrier ≃ₜ N.carrier) (V W : Set Canon.SphereThree)
      (e : Canon.SphereThree → Canon.SphereThree),
      L.IsSurgeryGluing N.orientation τ ψ σ ∧ (∀ j p, τ j p ∈ openCube) ∧
      IsOpen V ∧ V ⊆ P ∧ (Canon.toSphereThree '' openCube)ᶜ ⊆ V ∧
      (∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
        Canon.toSphereThree (standardArc i (t, w)) ∈ V) ∧
      (∀ q ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e q) ∧ InjOn e V ∧
      (IsOpen W ∧ (Canon.toSphereThree '' openCube)ᶜ ⊆ W ∧ W ⊆ V ∧ EqOn e id W) ∧
      (∀ q ∈ V, e q ∉ L.sphereImage) ∧
      ∀ q ∈ V, D (ψ (e q)) = a q := by
  obtain ⟨L₀, τ₀, ψ₀, σ₀, k, -, g₀, hk, hclosed, hkσ, -⟩ := CGP.exists_surgeryGluing_curves N
  obtain ⟨L, τ, ψ, σ, D, V, W, e, -, h⟩ :=
    exists_straightGluing_of_gluing (g := g) (f := f) N hP hout harc hinj hloc hor g₀ hk hclosed hkσ
  exact ⟨L, τ, ψ, σ, D, V, W, e, h⟩

end FiniteTypeFoundations

end
