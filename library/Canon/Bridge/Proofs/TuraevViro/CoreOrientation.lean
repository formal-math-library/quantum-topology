/-
Orientations of a 3-manifold from orientations of the complement of finitely many cores of tubes.
-/
import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Manifold.LensSpace.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Orientations across the cores of tubes

The punctured open solid torus is connected, so an orientation of the complement of the cores of
disjoint smooth tubes in a 3-manifold goes on over the cores.

## Main results

* `Canon.ManifoldOrientation.nonempty_of_compl_cores`
* `Canon.exists_isFramedLinkTubes_of_isLocalDiffeomorph`
-/

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Canon

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {k : ℕ} {τ : Fin k → Circle × ℂ → X}

/-- The open solid torus without its core. -/
private def puncturedTorus : Opens (Circle × ℂ) :=
  ⟨{p | p.2 ≠ 0}, isOpen_compl_singleton.preimage continuous_snd⟩

private theorem preconnectedSpace_puncturedTorus :
    PreconnectedSpace ↥puncturedTorus := by
  refine isPreconnected_iff_preconnectedSpace.1 ?_
  have h : ((puncturedTorus : Opens (Circle × ℂ)) : Set (Circle × ℂ)) = univ ×ˢ {(0 : ℂ)}ᶜ := by
    ext p; simp only [mem_prod, mem_univ, true_and]; rfl
  rw [h]
  exact isPreconnected_univ.prod
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; norm_num) 0).isPreconnected

/-- **An orientation of the complement of cores.**  A 3-manifold with disjoint smooth tubes, the
complement of whose cores is orientable, is orientable. -/
theorem ManifoldOrientation.nonempty_of_compl_cores (he : ∀ i, IsOpenEmbedding (τ i))
    (hl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i))
    (hd : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))) (U : Opens X)
    (hU : (U : Set X) = (⋃ i, τ i '' {p | p.2 = 0})ᶜ) (o : ManifoldOrientation (𝓡 3) U) :
    Nonempty (ManifoldOrientation (𝓡 3) X) := by
  classical
  -- an orientation of the open solid torus
  let s₀ := SolidTorus.orientation
  have hmem : ∀ i q, τ i q ∈ U ↔ q.2 ≠ 0 := fun i q => by
    rw [← SetLike.mem_coe, hU, mem_compl_iff, mem_iUnion]
    refine ⟨fun h h0 => h ⟨i, q, h0, rfl⟩, fun h ⟨j, q', hq', e⟩ => ?_⟩
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨q', rfl⟩ ⟨q, e.symm⟩
    exact h ((he j).injective e ▸ hq')
  -- the tubes off their cores, into the complement
  let ρ : ∀ i, puncturedTorus → U := fun i q => ⟨τ i q.1, (hmem i q.1).2 q.2⟩
  have hρ : ∀ i q, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (ρ i) q := fun i q => by
    refine (U.isLocalDiffeomorph_val (ρ i q)).of_comp (g := ρ i)
      (((he i).continuous.comp continuous_subtype_val).subtype_mk _).continuousAt ?_
    exact (puncturedTorus.isLocalDiffeomorph_val q).comp _ _ (hl i _)
  -- on each tube the sign of the orientation is constant
  have hsign : ∀ i, ∃ s : ManifoldOrientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      ∀ q, PreservesOrientationAt (s.restrict puncturedTorus) o (ρ i) q := by
    intro i
    have := preconnectedSpace_puncturedTorus
    let q₀ : puncturedTorus := ⟨(1, 1), one_ne_zero⟩
    have hall : ∀ (s : ManifoldOrientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) puncturedTorus),
        PreservesOrientationAt s o (ρ i) q₀ → ∀ q, PreservesOrientationAt s o (ρ i) q :=
      fun s h q => h.of_isPreconnected isPreconnected_univ
        (fun y _ => (hρ i y).contMDiffAt.of_le (by simp))
        (fun y _ => bijective_differential (hρ i y) (by simp)) (mem_univ _) (mem_univ q)
    have hb := bijective_differential (hρ i q₀) (n := ∞) (by simp)
    rcases preservesOrientation_or_neg hb ((s₀.restrict puncturedTorus).orient q₀)
      (o.orient (ρ i q₀)) with h | h
    · exact ⟨s₀, hall _ h⟩
    refine ⟨-s₀, hall _ ?_⟩
    have h' : PreservesOrientationAt (-(s₀.restrict puncturedTorus)) o (ρ i) q₀ :=
      preservesOrientationAt_neg_left_iff.2 h
    unfold PreservesOrientationAt at h' ⊢
    convert h' using 1
    by_contra hne
    rw [← ne_eq, Orientation.ne_iff_eq_neg _ _ (by simp)] at hne
    have h1 := (-s₀).isOrientationPreserving_restrict puncturedTorus q₀
    rw [hne] at h1
    exact (preservesOrientation_neg_iff.1 h1).not_neg (preservesOrientation_neg_iff.2
      (s₀.isOrientationPreserving_restrict puncturedTorus q₀))
  choose s hs using hsign
  -- the orientation at every point
  have hval : ∀ z : U, Bijective (differential (𝓡 3) (𝓡 3) (Subtype.val : U → X) z) :=
    bijective_differential_val U
  have hcore : ∀ z, z ∉ U → ∃ i q, τ i q = z := fun z hz => by
    rw [← SetLike.mem_coe, hU, mem_compl_iff, not_not, mem_iUnion] at hz
    obtain ⟨i, q, -, e⟩ := hz
    exact ⟨i, q, e⟩
  choose I Q hQ using hcore
  let p : X → Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := fun z =>
    if h : z ∈ U then
      pushOrientation (LinearEquiv.ofBijective
        (differential (𝓡 3) (𝓡 3) (Subtype.val : U → X) ⟨z, h⟩).toLinearMap (hval _))
        (o.orient ⟨z, h⟩)
    else
      pushOrientation (LinearEquiv.ofBijective
        (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (τ (I z h)) (Q z h)).toLinearMap
        (bijective_differential (hl _ _) (by simp))) ((s (I z h)).orient (Q z h))
  have hpU : ∀ z : U, PreservesOrientation
      (differential (𝓡 3) (𝓡 3) (Subtype.val : U → X) z).toLinearMap (o.orient z) (p z) :=
    fun z => by
      simp only [p, dif_pos z.2]
      exact preservesOrientation_push _ _
  have hpτ : ∀ i q, PreservesOrientation
      (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (τ i) q).toLinearMap ((s i).orient q)
      (p (τ i q)) := by
    intro i q
    by_cases h : τ i q ∈ U
    · let q' : puncturedTorus := ⟨q, (hmem i q).1 h⟩
      have hcomp := PreservesOrientation.comp (hs i q') (hpU (ρ i q'))
      have e₁ := differential_comp (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) (J := 𝓡 3) (K := 𝓡 3)
        (f := ρ i) (g := (Subtype.val : U → X)) (x := q')
        ((U.isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt (by simp))
        ((hρ i q').mdifferentiableAt (by simp))
      have e₂ := differential_comp (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) (J := (𝓡 1).prod 𝓘(ℝ, ℂ))
        (K := 𝓡 3) (f := (Subtype.val : puncturedTorus → Circle × ℂ)) (g := τ i) (x := q')
        ((hl i _).mdifferentiableAt (by simp))
        ((puncturedTorus.isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt (by simp))
      replace hcomp : PreservesOrientation
          ((differential (𝓡 3) (𝓡 3) (Subtype.val : U → X) (ρ i q')).comp
            (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (ρ i) q')).toLinearMap
          (((s i).restrict puncturedTorus).orient q') (p (τ i q)) := hcomp
      rw [← e₁, show Subtype.val ∘ ρ i = τ i ∘ Subtype.val from rfl, e₂] at hcomp
      exact ((s i).isOrientationPreserving_restrict puncturedTorus q').of_comp_right hcomp
    · have key : ∀ i' q', i' = i → q' = q →
          ∀ hb : Bijective (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (τ i') q'),
          PreservesOrientation (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (τ i) q).toLinearMap
            ((s i).orient q)
            (pushOrientation (LinearEquiv.ofBijective _ hb) ((s i').orient q')) := by
        rintro _ _ rfl rfl hb
        exact preservesOrientation_push _ _
      have hi : I _ h = i := by
        by_contra hne
        exact disjoint_left.1 (hd hne) ⟨_, hQ _ h⟩ ⟨q, rfl⟩
      have hq : Q _ h = q := (he i).injective (by
        have := hQ _ h
        rwa [hi] at this)
      simp only [p]
      rw [dif_neg h]
      exact key _ _ hi hq _
  refine ⟨⟨p, fun z => ?_⟩⟩
  by_cases hz : z ∈ U
  · exact o.eventually_preserves_of_map (f := (Subtype.val : U → X)) (x := ⟨z, hz⟩) p
      (contMDiff_subtype_val (n := 1)).contMDiffAt
      (U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq _).ge
      (Eventually.of_forall hpU)
  · obtain ⟨i, q, rfl⟩ : ∃ i q, τ i q = z := ⟨_, _, hQ z hz⟩
    exact (s i).eventually_preserves_of_map p ((hl i q).contMDiffAt.of_le (by simp))
      ((he i).map_nhds_eq q).ge (Eventually.of_forall (hpτ i))

/-- Disjoint smooth tubes become framed tubes of an oriented 3-manifold after conjugating some of
their disc factors, which keeps their images of all discs about zero. -/
theorem exists_isFramedLinkTubes_of_isLocalDiffeomorph (o : ManifoldOrientation (𝓡 3) X)
    (he : ∀ i, IsOpenEmbedding (τ i))
    (hl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i))
    (hd : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))) :
    ∃ t : Fin k → Circle × ℂ → X, IsFramedLinkTubes o t ∧
      ∀ i (P : ℝ → Prop), t i '' {p | P ‖p.2‖} = τ i '' {p | P ‖p.2‖} := by
  have hchoose : ∀ i, ∃ t : Circle × ℂ → X, IsOrientedTube o (coreCircle t) t ∧
      range t = range (τ i) ∧ ∀ P : ℝ → Prop, t '' {p | P ‖p.2‖} = τ i '' {p | P ‖p.2‖} := by
    intro i
    rcases isOrientedTube_or_discConj (o := o) (K := coreCircle (τ i)) (he i) (hl i) rfl
      with h | h
    · exact ⟨τ i, h, rfl, fun _ => rfl⟩
    refine ⟨τ i ∘ discConj, ?_, discConj.surjective.range_comp _, fun P => ?_⟩
    · rwa [show coreCircle (τ i ∘ discConj) = coreCircle (τ i) from
        congrArg range (funext fun z => congrArg (τ i) (Prod.ext rfl (map_zero Complex.conjCLE)))]
    · rw [image_comp]
      refine congrArg (τ i '' ·) (Set.ext fun p => ⟨?_, fun hp => ?_⟩)
      · rintro ⟨p', hp', rfl⟩
        show P ‖Complex.conjCLE p'.2‖
        simpa using hp'
      · exact ⟨discConj p, show P ‖Complex.conjCLE p.2‖ by simpa using hp,
          discConj.left_inv p⟩
  choose t ht hr himg using hchoose
  refine ⟨t, ⟨ht, fun i j hij => ?_, inferInstance⟩, himg⟩
  show Disjoint (range (t i)) (range (t j))
  rw [hr, hr]
  exact hd hij

end Canon

end
