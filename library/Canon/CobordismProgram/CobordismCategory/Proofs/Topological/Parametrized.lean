import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.FibreComp
import Canon.CobordismSingularities.Structured.Proofs.Collar.SubmersedImage
import Canon.CobordismSingularities.Structured.Proofs.Extend.FibreDiffeo

/-!
# Sets parametrised by fibrewise immersions

Near a point let a family of sets be the image of a map which is smooth along the fibres, has an
injective derivative at the point and takes small neighbourhoods onto neighbourhoods in the sets.
By the inverse function theorem with a parameter the sets are graphs there.

## Main definitions

* `CobordismProgram.Topological.IsParametrization`

## Main results

* `CobordismProgram.Topological.IsParametrization.hasSectionAt`: the graph and its tangent space.
-/

open Set Filter Canon.Bordism CobordismSingularities.Extend
open FurtherTheorems.TopologicalCobordism (isSmoothAlongFibres_comp)
open CobordismSingularities.Collar (isFibrewiseSubmanifold_of_graph HasSectionAt)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Topological

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Type*} [TopologicalSpace P]
  {d : ℕ} {S : Set (E × P)}

/-- The map `f` parametrises the set `S` near the image of `z`: it is smooth along fibres, has an
injective derivative at `z` and maps small neighbourhoods of `z` onto neighbourhoods in `S`. -/
structure IsParametrization (S : Set (E × P)) (f : F × P → E) (O : Set (F × P)) (z : F × P) :
    Prop where
  isOpen : IsOpen O
  mem : z ∈ O
  isSmooth : IsSmoothAlongFibres f O
  injective : Function.Injective (fibreDeriv f z)
  mapsTo : ∀ x ∈ O, (f x, x.2) ∈ S
  eventually : ∀ O' ∈ 𝓝 z, ∀ᶠ q in 𝓝 (f z, z.2), q ∈ S → ∃ x ∈ O', (f x, x.2) = q

/-- Near the image of a parametrisation the set is the graph of a section, and its tangent space
is the range of the derivative. -/
theorem IsParametrization.hasSectionAt {f : F × P → E} {O : Set (F × P)} {z : F × P}
    (h : IsParametrization S f O z) (hF : Module.finrank ℝ F = d) :
    HasSectionAt d S (f z, z.2) ∧ Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.2) ∈ S} (f z)) =
      (fibreDeriv f z).range := by
  obtain ⟨π, hπ⟩ := exists_projection (fibreDeriv f z).range
  have hT : Module.finrank ℝ (fibreDeriv f z).range = d :=
    (LinearMap.finrank_range_of_inj h.injective).trans hF
  have hfd : HasFDerivAt (fun u ↦ f (u, z.2)) (fibreDeriv f z) z.1 :=
    ((h.isSmooth.1 z h.mem).differentiableAt (by simp)).hasFDerivAt
  have hπf : IsSmoothAlongFibres (fun x ↦ π (f x)) O :=
    isSmoothAlongFibres_comp (isSmoothAlongFibres_linear π) h.isSmooth fun _ _ ↦ mem_univ _
  have hπd : fibreDeriv (fun x ↦ π (f x)) z = π.comp (fibreDeriv f z) :=
    (π.hasFDerivAt.comp z.1 hfd).fderiv
  have hO : IsFibrewiseSubmanifold d O := fun q hq ↦
    ⟨.ofSet O h.isOpen, ⊤, hq, (finrank_top ℝ F).trans hF, fun _ _ ↦ rfl,
      isSmoothAlongFibres_linear (ContinuousLinearMap.id ℝ F),
      isSmoothAlongFibres_linear (ContinuousLinearMap.id ℝ F), fun q hq ↦ iff_of_true hq trivial⟩
  have hu : IsFibrewiseSubmanifold d (univ : Set ((fibreDeriv f z).range × P)) := fun q _ ↦
    ⟨.refl _, ⊤, mem_univ _, (finrank_top ℝ _).trans hT, fun _ _ ↦ rfl,
      isSmoothAlongFibres_linear (ContinuousLinearMap.id ℝ _),
      isSmoothAlongFibres_linear (ContinuousLinearMap.id ℝ _), fun _ _ ↦ by simp⟩
  obtain ⟨N, N', g, hN, hN', hzN, hg, h₁, h₂, h₃⟩ := exists_local_inverse hO hu h.isOpen hπf
    subset_rfl (fun _ _ ↦ mem_univ _) h.mem (by
      rw [hπd]
      exact fun u _ u' _ huu ↦ h.injective (congrArg Subtype.val
        ((hπ ⟨_, u, rfl⟩).symm.trans (huu.trans (hπ ⟨_, u', rfl⟩)))))
  have hσ : IsSmoothAlongFibres (fun y ↦ f (g y, y.2)) N' :=
    isSmoothAlongFibres_comp h.isSmooth hg fun y hy ↦ (h₁ y hy).1
  obtain ⟨W, hW, hWo, hzW⟩ := eventually_nhds_iff.1
    (h.eventually _ ((h.isOpen.inter hN).mem_nhds ⟨h.mem, hzN⟩))
  have huniq : ∀ q ∈ W, q ∈ S → (π q.1, q.2) ∈ N' ∧ f (g (π q.1, q.2), q.2) = q.1 := by
    intro q hq hqS
    obtain ⟨x, hx, rfl⟩ := hW q hq hqS
    exact ⟨(h₃ x hx).1, by rw [(h₃ x hx).2]⟩
  refine ⟨⟨_, π, N', W, fun y ↦ f (g y, y.2), hT, hπ, hN', hWo, hzW, hσ, fun y hy ↦
    ⟨h.mapsTo (g y, y.2) (h₁ y hy).1, h₂ y ⟨mem_univ _, hy⟩⟩, huniq⟩, le_antisymm ?_ ?_⟩
  · obtain ⟨hyN, hgz⟩ := h₃ z ⟨h.mem, hzN⟩
    have hgd : HasFDerivAt (fun t ↦ g (t, z.2)) (fibreDeriv g (π (f z), z.2)) (π (f z)) :=
      ((hg.1 _ hyN).differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivWithinAt (fun e ↦ e) ((fibreDeriv f z).comp
        ((fibreDeriv g (π (f z), z.2)).comp π)) {e | (e, z.2) ∈ S} (f z) := by
      refine (HasFDerivAt.comp (f z) (g := fun u ↦ f (u, z.2)) (f := fun e ↦ g (π e, z.2)) ?_
        (hgd.comp (f z) π.hasFDerivAt)).hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · rwa [hgz]
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((hWo.preimage (Continuous.prodMk_left z.2)).mem_nhds hzW)] with e he heW
        exact (huniq (e, z.2) heW he).2.symm
      · exact (huniq (f z, z.2) hzW (h.mapsTo z h.mem)).2.symm
    refine Submodule.span_le.2 fun u hu ↦ ?_
    exact ⟨_, hd.unique_on (hasFDerivWithinAt_id (f z) _) hu⟩
  · rintro _ ⟨u, rfl⟩
    have hO' : {u | (u, z.2) ∈ O} ∈ 𝓝 z.1 :=
      (h.isOpen.preimage (Continuous.prodMk_left z.2)).mem_nhds h.mem
    have hu : fibreDeriv f z u ∈
        tangentConeAt ℝ ((fun u ↦ f (u, z.2)) '' {u | (u, z.2) ∈ O}) (f z) := by
      refine hfd.hasFDerivWithinAt.mapsTo_tangent_cone ?_
      rw [tangentConeAt_of_mem_nhds hO']
      trivial
    refine Submodule.subset_span (tangentConeAt_mono ?_ hu)
    rintro _ ⟨u, hu, rfl⟩
    exact h.mapsTo _ hu

end CobordismProgram.Topological
