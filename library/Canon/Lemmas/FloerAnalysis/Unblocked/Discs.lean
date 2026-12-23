/-
Counted discs of two diagrams that agree away from the regions of the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs
import Canon.Lemmas.FloerAnalysis.Unblocked.Basic

/-!
# Counted discs away from the regions of the basepoints

The discs counted by the hat differential avoid the regions of the basepoints.  So let a
biholomorphism of open pieces of two surfaces match the unblocked parts of two diagrams.  If it
intertwines two structures on the tuples of points of the pieces, and these are the complex
structures near the tuples with another point, then the orbits of counted discs correspond and the
hat differentials have the same coefficients.

## Main definitions and results

* `FloerAnalysis.Correspond`: the structures correspond.
* `FloerAnalysis.IsHolomorphicMatch.bijOn_image_pushDisk`: the orbits correspond.
* `FloerAnalysis.IsHolomorphicMatch.single_apply_eq`: the coefficients agree.
-/

noncomputable section

open Set Metric Topology Function SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

open Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d k k' : ℕ}

variable [Nonempty S] [Nonempty S']

/-- The structures `J`, `J'` on the tuples of points of two surfaces *correspond* under the
biholomorphism `e` of open pieces: its action intertwines them, and they are the complex structures
near the tuples with a point outside the source, or outside the target. -/
structure Correspond (e : OpenPartialHomeomorph S S')
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) : Prop where
  isAlmostComplexPath : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J
  isAlmostComplexPath' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J'
  mdifferentiable : (mapPoints d e).MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
  standard : ∀ p ∉ e.source, IsStandardNear J p
  standard' : ∀ p ∉ e.target, IsStandardNear J' p
  mfderiv_apply : ∀ s, ∀ x ∈ (mapPoints d e).source, ∀ v : Fin d → ℂ,
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (mapPoints d e) x (J s x v) =
      J' s (mapPoints d e x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (mapPoints d e) x v)

namespace Correspond

variable {e : OpenPartialHomeomorph S S'}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}

/-- The structures correspond backwards under the inverse. -/
theorem symm (h : Correspond e J J') : Correspond e.symm J' J where
  isAlmostComplexPath := h.isAlmostComplexPath'
  isAlmostComplexPath' := h.isAlmostComplexPath
  mdifferentiable := h.mdifferentiable.symm
  standard := h.standard'
  standard' := h.standard
  mfderiv_apply s y hy v := by
    have hy' : y ∈ (mapPoints d e).target := hy
    have h1 := h.mfderiv_apply s _ ((mapPoints d e).map_target hy')
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (mapPoints d e).symm y v)
    have h2 := h.mdifferentiable.comp_symm_deriv hy'
    have h3 := h.mdifferentiable.symm_comp_deriv ((mapPoints d e).map_target hy')
    rw [(mapPoints d e).right_inv hy'] at h1 h3
    refine (congrArg _ (h1.trans (congrArg _ (ContinuousLinearMap.ext_iff.1 h2 v))).symm).trans ?_
    exact ContinuousLinearMap.ext_iff.1 h3 _

end Correspond

namespace IsHolomorphicMatch

variable {e : OpenPartialHomeomorph S S'} {α β : Fin d → Circle → S} {w : Fin k → S}
  {α' β' : Fin d → Circle → S'} {w' : Fin k' → S'} {x y : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **The classes of a disc in the source and of its image have the same Maslov indices.** -/
theorem hasClassMaslovIndex_pushDisk_iff (h : IsHolomorphicMatch e α β w α' β' w')
    {c : SymmetricProductSpace S' d} (hus : ∀ z, u z ∈ (mapPoints d e).source)
    (hu : IsWhitneyDisk (torus (range ∘ α)) (torus (range ∘ β)) x y u)
    (hu' : IsWhitneyDisk (torus (range ∘ α')) (torus (range ∘ β')) (mapPoints d e x)
      (mapPoints d e y) (pushDisk e c u)) (μ : ℤ) :
    HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ α') (range ∘ β')
        (Quot.mk _ ⟨_, hu'⟩ : WhitneyClass (torus (range ∘ α')) (torus (range ∘ β'))
          (mapPoints d e x) (mapPoints d e y)) μ ↔
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ α) (range ∘ β)
        (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y) μ := by
  obtain ⟨⟨π, hπ⟩, ρ, hρ⟩ := h.exists_perm
  obtain ⟨ν, hν, -⟩ := ClassMaslov.exists_maslovIndex_family contMDiff_mk mk_eq_mk_iff
    (fun p hp => bijective_mfderiv_mk hp) h.lower h.upper (ContinuousMap.HomotopicWith.refl u hu)
  have h1 := OneHandle.hasMaslovIndex_mapped h.contMDiffOn h.contMDiffOn_symm hus
    (fun z => pushDisk_apply (c := c) hus z) h.lower_subset h.upper_subset
    (a' := (range ∘ α') ∘ π) (b' := (range ∘ β') ∘ ρ)
    (fun k x hx => (hπ k).superset (mem_image_of_mem e hx))
    (fun k x hx => (hρ k).superset (mem_image_of_mem e hx)) hν
  have h2 := hasMaslovIndex_comp_perm π.symm ((hasMaslovIndex_comp_perm_iff ρ).1 h1)
  rw [comp_assoc, Equiv.self_comp_symm, comp_id, hasMaslovIndex_comp_perm_iff] at h2
  have hold := DiagramClasses.existsUnique_hasClassMaslovIndex h.lower h.upper h.crosses
    (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y)
  have hnew := DiagramClasses.existsUnique_hasClassMaslovIndex h.lower' h.upper' h.crosses'
    (Quot.mk _ ⟨_, hu'⟩ : WhitneyClass (torus (range ∘ α')) (torus (range ∘ β'))
      (mapPoints d e x) (mapPoints d e y))
  constructor
  · intro hμ
    rw [hnew.unique hμ ⟨_, hu', rfl, h2⟩]
    exact ⟨u, hu, rfl, hν⟩
  · intro hμ
    rw [hold.unique hμ ⟨u, hu, rfl, hν⟩]
    exact ⟨_, hu', rfl, h2⟩

omit [RiemannSurface S'] [Nonempty S'] in
/-- A disc with values in the source has multiplicity zero at the basepoints, and only this one. -/
theorem hasClassMultiplicity_iff (h : IsHolomorphicMatch e α β w α' β' w')
    (hus : ∀ z, u z ∈ (mapPoints d e).source)
    (hu : IsWhitneyDisk (torus (range ∘ α)) (torus (range ∘ β)) x y u) (i : Fin k) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) (w i)
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y) n ↔ n = 0 := by
  obtain ⟨p, hp, hpw⟩ := h.exists_notMem i
  have hpU := connectedComponentIn_subset _ _ hpw
  have hwU : w i ∈ (⋃ j, range (α j) ∪ range (β j))ᶜ := connectedComponentIn_nonempty_iff.1 ⟨p, hpw⟩
  have hz := CLS.hasClassMultiplicity_of_mem_connectedComponentIn
    (fun k => (isCompact_range (h.lower.continuous k)).isClosed)
    (fun k => (isCompact_range (h.upper.continuous k)).isClosed) hpU
    (connectedComponentIn_eq hpw ▸ mem_connectedComponentIn hwU)
    (hasClassMultiplicity_zero_of_notMem_points hu fun z hz => hp (hus z _ hz))
  simp only [mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] at hwU
  exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique (fun k => (hwU k).1)
    (fun k => (hwU k).2) hn hz, fun hn => hn ▸ hz⟩

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
  {x' y' : SymmetricProductSpace S' d}

/-- The holomorphic discs of multiplicity zero at the basepoints stay in the source. -/
theorem forall_mem_source (h : IsHolomorphicMatch e α β w α' β' w') (hJ : Correspond e J J')
    (hu : IsWhitneyDisk (torus (range ∘ α)) (torus (range ∘ β)) x y u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (h0 : ∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) (w i)
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y) 0)
    (z : closedBall (0 : ℂ) 1) : u z ∈ (mapPoints d e).source :=
  forall_mem_of_multiplicity_zero (fun k => (isCompact_range (h.lower.continuous k)).isClosed)
    (fun k => (isCompact_range (h.upper.continuous k)).isClosed)
    (fun p hp => ⟨h.region p hp, hJ.standard p hp⟩) hu hol h0 z

/-- The orbits of counted discs go to such orbits. -/
theorem mapsTo_image_pushDisk (h : IsHolomorphicMatch e α β w α' β' w') (hJ : Correspond e J J')
    (hx : mapPoints d e x = x') (hy : mapPoints d e y = y') (c : SymmetricProductSpace S' d) :
    MapsTo (fun O => pushDisk e c '' O)
      {O | ∃ φ, IsCounted (range ∘ α) (range ∘ β) w φ ∧
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ α)) (torus (range ∘ β)) x y φ}
      {O | ∃ φ, IsCounted (range ∘ α') (range ∘ β') w' φ ∧
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J' (torus (range ∘ α')) (torus (range ∘ β'))
          x' y' φ} := by
  subst hx hy
  rintro - ⟨φ, hφ, u, ⟨-, hu, rfl, hol⟩, rfl⟩
  have hus := h.forall_mem_source hJ hu hol fun i => (hφ.2.2 i 0).2 rfl
  have hval := pushDisk_apply (c := c) hus
  have hu' : IsWhitneyDisk (torus (range ∘ α')) (torus (range ∘ β')) (mapPoints d e x)
      (mapPoints d e y) (pushDisk e c u) := by
    obtain ⟨h1, h2, h3, h4⟩ := hu
    exact ⟨fun z hz => (hval z).trans (congrArg _ (h1 z hz)),
      fun z hz => (hval z).trans (congrArg _ (h2 z hz)),
      fun z hz hre => hval z ▸ h.mapsTo_torus.1.1 (h3 z hz hre),
      fun z hz hre => hval z ▸ h.mapsTo_torus.2.1 (h4 z hz hre)⟩
  have hindex := h.hasClassMaslovIndex_pushDisk_iff hus hu hu'
  exact ⟨_, ⟨(hindex 1).2 hφ.1, fun μ hμ => hφ.2.1 μ ((hindex μ).1 hμ),
    h.symm.hasClassMultiplicity_iff (fun z => hval z ▸ (mapPoints d e).map_source (hus z)) hu'⟩, _,
    ⟨hJ.isAlmostComplexPath', hu', rfl, isHolomorphicDisk_of_intertwinesOn
      (contMDiffOn_mapPoints_real h.contMDiffOn h.contMDiffOn_symm) hJ.mfderiv_apply hus hval hol⟩,
    image_pushDisk_orbit hus⟩

/-- Pushing back undoes pushing on the orbits of counted discs. -/
theorem leftInvOn_image_pushDisk (h : IsHolomorphicMatch e α β w α' β' w') (hJ : Correspond e J J')
    (c : SymmetricProductSpace S' d) (c' : SymmetricProductSpace S d) :
    LeftInvOn (fun O => pushDisk e.symm c' '' O) (fun O => pushDisk e c '' O)
      {O | ∃ φ, IsCounted (range ∘ α) (range ∘ β) w φ ∧
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ α)) (torus (range ∘ β)) x y
          φ} := by
  rintro - ⟨φ, hφ, u, ⟨-, hu, rfl, hol⟩, rfl⟩
  have hus := h.forall_mem_source hJ hu hol fun i => (hφ.2.2 i 0).2 rfl
  refine (image_image _ _ _).trans ((image_congr fun f hf => ContinuousMap.ext fun z => ?_).trans
    (image_id' _))
  have hf' : ∀ z, f z ∈ (mapPoints d e).source := forall_mem_of_isTranslate (U := e.source) hus hf
  have hval := pushDisk_apply (c := c) hf'
  rw [pushDisk_apply fun z => hval z ▸ (mapPoints d e).map_source (hf' z), hval]
  exact (mapPoints d e).left_inv (hf' z)

/-- **The orbits of the counted discs correspond.** -/
theorem bijOn_image_pushDisk (h : IsHolomorphicMatch e α β w α' β' w') (hJ : Correspond e J J')
    (hx : x ∈ torus (range ∘ α)) (hy : y ∈ torus (range ∘ α)) :
    BijOn (fun O => pushDisk e (mapPoints d e x) '' O)
      {O | ∃ φ, IsCounted (range ∘ α) (range ∘ β) w φ ∧
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ α)) (torus (range ∘ β)) x y φ}
      {O | ∃ φ, IsCounted (range ∘ α') (range ∘ β') w' φ ∧
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J' (torus (range ∘ α')) (torus (range ∘ β'))
          (mapPoints d e x) (mapPoints d e y) φ} :=
  InvOn.bijOn ⟨h.leftInvOn_image_pushDisk hJ _ x, h.symm.leftInvOn_image_pushDisk hJ.symm x _⟩
    (h.mapsTo_image_pushDisk hJ rfl rfl _)
    (h.symm.mapsTo_image_pushDisk hJ.symm ((mapPoints d e).left_inv (h.mapsTo_torus.1.2 hx))
      ((mapPoints d e).left_inv (h.mapsTo_torus.1.2 hy)) x)

/-- The generators of the two diagrams correspond. -/
def generatorEquiv (h : IsHolomorphicMatch e α β w α' β' w') :
    ↥(torus (range ∘ α) ∩ torus (range ∘ β)) ≃ ↥(torus (range ∘ α') ∩ torus (range ∘ β')) where
  toFun x := ⟨mapPoints d e x.1, h.mapsTo_torus.1.1 x.2.1, h.mapsTo_torus.2.1 x.2.2⟩
  invFun y := ⟨(mapPoints d e).symm y.1, h.symm.mapsTo_torus.1.1 y.2.1,
    h.symm.mapsTo_torus.2.1 y.2.2⟩
  left_inv x := Subtype.ext ((mapPoints d e).left_inv (h.mapsTo_torus.1.2 x.2.1))
  right_inv y := Subtype.ext ((mapPoints d e).right_inv (h.symm.mapsTo_torus.1.2 y.2.1))

/-- **The hat differentials have the same coefficients** at corresponding generators, when the
counted discs are finite in number. -/
theorem single_apply_eq [Finite ↥(torus (range ∘ α) ∩ torus (range ∘ β))]
    [Finite ↥(torus (range ∘ α') ∩ torus (range ∘ β'))]
    (h : IsHolomorphicMatch e α β w α' β' w') (hJ : Correspond e J J')
    (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
    (hfin : Finite (Σ φ : {φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1 //
        IsCounted (range ∘ α) (range ∘ β) w φ},
      unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1
        φ.1)) :
    hatFloerDifferential SymmetricProductSpace.mk (range ∘ α') (range ∘ β') w' w' J'
        (Finsupp.single (h.generatorEquiv x) 1) (h.generatorEquiv y) =
      hatFloerDifferential SymmetricProductSpace.mk (range ∘ α) (range ∘ β) w w J
        (Finsupp.single x 1) y := by
  obtain ⟨f⟩ := nonempty_sigma_equiv (J := J) (IsCounted (range ∘ α) (range ∘ β) w :
    WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1 → Prop)
  obtain ⟨g⟩ := nonempty_sigma_equiv (J := J') (IsCounted (range ∘ α') (range ∘ β') w' :
    WhitneyClass (torus (range ∘ α')) (torus (range ∘ β')) (mapPoints d e x.1)
      (mapPoints d e y.1) → Prop)
  have F := f.trans ((h.bijOn_image_pushDisk hJ x.2.1 y.2.1).equiv.trans g.symm)
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ α) ∩
      torus.model SymmetricProductSpace.mk (range ∘ β)) :=
    ‹Finite ↥(torus (range ∘ α) ∩ torus (range ∘ β))›
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ α') ∩
      torus.model SymmetricProductSpace.mk (range ∘ β')) :=
    ‹Finite ↥(torus (range ∘ α') ∩ torus (range ∘ β'))›
  refine (HatDifferential.single_apply (q := SymmetricProductSpace.mk) (a := range ∘ α')
    (b := range ∘ β') (w := w') (J := J') (h.generatorEquiv x) (h.generatorEquiv y)).trans ?_
  refine Eq.trans ?_ (HatDifferential.single_apply (q := SymmetricProductSpace.mk) (a := range ∘ α)
    (b := range ∘ β) (w := w) (J := J) x y).symm
  exact (HatDifferential.diskCount_eq_natCard (Finite.of_equiv _ F)).trans
    ((congrArg Nat.cast (Nat.card_congr F.symm)).trans
      (HatDifferential.diskCount_eq_natCard hfin).symm)

end IsHolomorphicMatch

end FloerAnalysis
