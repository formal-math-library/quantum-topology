/-
A side embeds in the sphere if its components do.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ConnectedEdges
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Joining
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates

/-!
# Embedding a side component by component

A proper compact subset of the sphere lies in a copy of space, so it is carried into any open set
by a map of either orientation.  So components embedded one by one are embedded together, in
disjoint open sets.

## Main results

* `FarFloer.Sutured.TautFlow.EmbedsInSphereThree.exists_into`
* `FarFloer.Sutured.TautFlow.embedsInSphereThree_of_components`
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon Canon.Chartwise
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The chart at a point of the sphere is a local diffeomorphism where it is defined. -/
theorem isLocalDiffeomorphAt_chartAt_sphereThree {p q : SphereThree}
    (hq : q ∈ (chartAt E3 p).source) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (chartAt E3 p) q :=
  ⟨{ toPartialEquiv := (chartAt E3 p).toPartialEquiv
     open_source := (chartAt E3 p).open_source
     open_target := (chartAt E3 p).open_target
     contMDiffOn_toFun := contMDiffOn_chart
     contMDiffOn_invFun := contMDiffOn_chart_symm }, hq, fun _ _ => rfl⟩

/-- The chart at a point of the sphere misses only the opposite point. -/
theorem chartAt_source_sphereThree (p : SphereThree) :
    (chartAt E3 p).source = {-p}ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact stereographic'_source (-p)

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) N}

omit [T2Space N] in
/-- An embedded compact connected set, with points outside arbitrarily near it, embeds in any
non-empty open set, preserving any given orientation. -/
theorem EmbedsInSphereThree.exists_into {C : Set N} (H : EmbedsInSphereThree o C)
    (hC : IsPreconnected C) {x : N} (hx : x ∈ C) (hxout : x ∈ closure Cᶜ)
    {V : Set SphereThree} (hV : IsOpen V) (hne : V.Nonempty)
    (σ : ManifoldOrientation (𝓡 3) SphereThree) :
    ∃ G : N → SphereThree, InjOn G C ∧ MapsTo G C V ∧ ∀ y ∈ C,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G y ∧ PreservesOrientationAt o σ G y := by
  obtain ⟨o', F, U, hU, hCU, hF, hd⟩ := H
  obtain ⟨z, hzU, hzC⟩ := mem_closure_iff.1 hxout U hU (hCU hx)
  set φ := chartAt E3 (-F z)
  have hsrc : ∀ y ∈ C, F y ∈ φ.source := fun y hy => by
    rw [chartAt_source_sphereThree, neg_neg]
    exact fun h => hzC (hF (hCU hy) hzU h ▸ hy)
  set f : N → E3 := φ ∘ F
  have hfd : ∀ y ∈ C, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y := fun y hy =>
    (hd y (hCU hy)).1.comp (g := φ) (hg := isLocalDiffeomorphAt_chartAt_sphereThree (hsrc y hy))
  have hfi : InjOn f C := fun u hu v hv h => hF (hCU hu) (hCU hv)
    (φ.injOn (hsrc u hu) (hsrc v hv) h)
  have key : ∀ o₁ : ManifoldOrientation (𝓡 3) E3, PreservesOrientationAt o o₁ f x →
      ∀ ι : E3 → SphereThree, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι → Injective ι → range ι ⊆ V →
        (∀ u, PreservesOrientationAt o₁ σ ι u) → ∃ G : N → SphereThree, InjOn G C ∧ MapsTo G C V ∧
          ∀ y ∈ C, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G y ∧ PreservesOrientationAt o σ G y :=
    fun o₁ h ι hι hιi hιV hιo => ⟨ι ∘ f, fun u hu v hv he => hfi hu hv (hιi he),
      fun y _ => hιV ⟨_, rfl⟩, fun y hy => ⟨(hfd y hy).comp (g := ι) (hg := hι _),
        (hιo _).comp (PreservesOrientationAt.of_isPreconnected (f := f) hC
          (fun w hw => (hfd w hw).contMDiffAt.of_le (by simp))
          (fun w hw => bijective_differential (hfd w hw) (by simp)) hx h hy)
          ((hι _).contMDiffAt.mdifferentiableAt (by simp))
          ((hfd y hy).contMDiffAt.mdifferentiableAt (by simp))⟩⟩
  rcases preservesOrientationAt_or_neg (o := o) (o' := standardOrientation 3)
      (bijective_differential (hfd x hx) (by simp)) with h | h
  · obtain ⟨ι, hι, hιi, hιV, hιo⟩ := exists_positive_copy hV hne σ
    exact key _ h ι hι hιi hιV hιo
  · obtain ⟨ι, hι, hιi, hιV, hιo⟩ := exists_positive_copy hV hne (-σ)
    exact key _ h ι hι hιi hιV fun u => preservesOrientationAt_neg_left_iff.2 (hιo u)

variable [PreconnectedSpace N] {h : N → ℝ}

/-- A proper compact side embeds in the three-sphere if each of its components does. -/
theorem embedsInSphereThree_of_components (hh : IsCompactSide h) (hne : {y | 0 ≤ h y} ≠ univ)
    (H : ∀ x, 0 ≤ h x → EmbedsInSphereThree o (connectedComponentIn {y | 0 ≤ h y} x)) :
    EmbedsInSphereThree o {y | 0 ≤ h y} := by
  classical
  set X := {y | 0 ≤ h y}
  set 𝒞 := connectedComponentIn X '' X
  have : Finite 𝒞 := finite_components hh
  obtain ⟨n, ⟨idx⟩⟩ := Finite.exists_equiv_fin 𝒞
  set σ : ManifoldOrientation (𝓡 3) SphereThree := ManifoldOrientation.sphere 3
  let V : 𝒞 → Set SphereThree := fun c => toSphereThree '' ball (axisPoint (3 * (idx c : ℕ))) 1
  have hG : ∀ c : 𝒞, ∃ G : N → SphereThree, InjOn G c ∧ MapsTo G c (V c) ∧ ∀ y ∈ (c : Set N),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G y ∧ PreservesOrientationAt o σ G y := by
    intro c
    obtain ⟨y, hy, hyc⟩ := c.2
    have hyC := mem_connectedComponentIn (show y ∈ X from hy)
    -- a proper component has points outside it near it
    obtain ⟨z, hz, hzout⟩ : ∃ z ∈ connectedComponentIn X y,
        z ∈ closure (connectedComponentIn X y)ᶜ := by
      by_contra! hno
      have hclosed : IsClosed (connectedComponentIn X y) := closure_subset_iff_isClosed.1
        (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure hyC) (closure_minimal (connectedComponentIn_subset _ _)
            hh.isCompact.isClosed))
      have hopen : IsOpen (connectedComponentIn X y) := isOpen_iff_mem_nhds.2 fun z hz => by
        have := hno z hz
        rwa [closure_compl, mem_compl_iff, not_not, mem_interior_iff_mem_nhds] at this
      exact hne (univ_subset_iff.1
        (((IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨y, hyC⟩).ge).trans (connectedComponentIn_subset _ _)))
    rw [← hyc]
    exact (H y hy).exists_into isPreconnected_connectedComponentIn hz hzout
      (isOpenEmbedding_toSphereThree.isOpenMap _ isOpen_ball) ((nonempty_ball.2 one_pos).image _) σ
  choose G hGi hGV hGd using hG
  have hmem : ∀ y ∈ X, ∃ c : 𝒞, y ∈ (c : Set N) := fun y hy =>
    ⟨⟨_, y, hy, rfl⟩, mem_connectedComponentIn hy⟩
  -- off the side each piece is continued by its own map
  have hext : ∃ F : N → SphereThree, ∀ (c : 𝒞), ∀ y ∈ (c : Set N), F =ᶠ[𝓝 y] G c := by
    have hcl : ∀ c : 𝒞, IsClosed (c : Set N) := by
      rintro ⟨_, x, hx, rfl⟩
      exact closure_subset_iff_isClosed.1
        (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure (mem_connectedComponentIn hx))
          (closure_minimal (connectedComponentIn_subset _ _) hh.isCompact.isClosed))
    obtain ⟨O, hsub, hdis⟩ : ∃ O : 𝒞 → Set N,
        (∀ c, IsOpen (O c) ∧ (c : Set N) ⊆ O c) ∧ Pairwise (Disjoint on O) := by
      have hd : Pairwise (Disjoint on fun c : 𝒞 => (c : Set N)) := fun c c' hne =>
        disjoint_left.2 fun z hz hz' => by
          obtain ⟨u, -, hu⟩ := c.2
          obtain ⟨u', -, hu'⟩ := c'.2
          refine hne (Subtype.ext ?_)
          have e₁ : connectedComponentIn X u = connectedComponentIn X z :=
            connectedComponentIn_eq (hu.ge hz)
          have e₂ : connectedComponentIn X u' = connectedComponentIn X z :=
            connectedComponentIn_eq (hu'.ge hz')
          rw [← hu, ← hu', e₁, e₂]
      have hk : ∀ c : 𝒞, IsCompact (c : Set N) := fun c => hh.isCompact.of_isClosed_subset (hcl c)
        (by obtain ⟨u, -, hu⟩ := c.2; rw [← hu]; exact connectedComponentIn_subset _ _)
      choose A B hA hB hcA hcB hAB using fun (c : 𝒞) (c' : {c' : 𝒞 // c' ≠ c}) =>
        SeparatedNhds.of_isCompact_isCompact (hk c) (hk c'.1) (hd c'.2.symm)
      refine ⟨fun c => (⋂ c', A c c') ∩ ⋂ c' : {c' : 𝒞 // c' ≠ c}, B c'.1 ⟨c, c'.2.symm⟩,
        fun c => ⟨(isOpen_iInter_of_finite fun c' => hA c c').inter
          (isOpen_iInter_of_finite fun c' => hB _ _), subset_inter
            (subset_iInter fun c' => hcA c c')
            (subset_iInter fun c' => hcB _ ⟨c, c'.2.symm⟩)⟩, fun c c' hne => ?_⟩
      exact (hAB c ⟨c', hne.symm⟩).mono
        (inter_subset_left.trans (iInter_subset _ _))
        (inter_subset_right.trans (iInter_subset
          (fun d : {d : 𝒞 // d ≠ c'} => B d.1 ⟨c', d.2.symm⟩) ⟨c, hne⟩))
    refine ⟨fun y => if hy : ∃ c, y ∈ O c then G hy.choose y else SphereThree.northPole,
      fun c y hy => eventually_of_mem ((hsub c).1.mem_nhds ((hsub c).2 hy)) fun z hz => ?_⟩
    have he : ∃ d, z ∈ O d := ⟨c, hz⟩
    simp only [dif_pos he]
    rw [show he.choose = c from by_contra fun hne =>
      disjoint_left.1 (hdis hne) he.choose_spec hz]
  obtain ⟨F, hFc⟩ := hext
  refine embedsInSphereThree_of_forall (o' := σ) (F := F) hh.isCompact (fun u hu v hv he => ?_)
    (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨c, hc⟩ := hmem u hu
    obtain ⟨c', hc'⟩ := hmem v hv
    rw [(hFc c u hc).self_of_nhds, (hFc c' v hc').self_of_nhds] at he
    obtain rfl : c = c' := by
      obtain ⟨p, hp, hpe⟩ := hGV c hc
      obtain ⟨p', hp', hpe'⟩ := hGV c' hc'
      obtain rfl := toSphereThree_injective (hpe.trans (he.trans hpe'.symm))
      have h2 := (dist_triangle_left (axisPoint (3 * (idx c : ℕ)))
        (axisPoint (3 * (idx c' : ℕ))) p).trans_lt (add_lt_add hp hp')
      rw [dist_eq_norm, norm_axisPoint_sub, ← mul_sub, abs_mul, abs_of_pos
        (by norm_num : (0 : ℝ) < 3)]
        at h2
      by_contra hne
      have h3 : ((idx c : ℕ) : ℤ) ≠ (idx c' : ℕ) := fun h =>
        hne (idx.injective (Fin.ext (Int.ofNat_inj.1 h)))
      have h4 : (1 : ℝ) ≤ |((idx c : ℕ) : ℝ) - (idx c' : ℕ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h3)
      linarith
    exact hGi c hc hc' he
  · obtain ⟨c, hc⟩ := hmem y hy
    exact IsLocalDiffeomorphAt.congr_of_eventuallyEq (hGd c y hc).1 (hFc c y hc)
  · obtain ⟨c, hc⟩ := hmem y hy
    exact (hGd c y hc).2.congr (hFc c y hc)

end FarFloer.Sutured.TautFlow

end
