/-
Clean regular curves persist when the almost complex structure changes.
-/
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.CleanPart
import Canon.Lemmas.BareCurves.Linear.NearSign
import Canon.Lemmas.BareCurves.NearCurveMaps
import Canon.Lemmas.BareCurves.NearCurves
import Canon.Lemmas.BareCurves.PlaneCurve

/-!
# Clean regular curves persist

A clean holomorphic curve with a sign lies in a smooth family of surfaces whose tangent planes are
complex for the nearby almost complex structures.  The holomorphic curves near the given one are in
this family, up to a change of parameters; they are clean and have the same sign.

## Main result

* `BareCurves.exists_cleanFamily`
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A small part of each component of a compact surface, away from the boundary. -/
theorem exists_isOpen_closure_subset_interior {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] :
    ∃ W : Set S, IsOpen W ∧ (∀ p, ∃ q ∈ connectedComponent p, q ∈ W) ∧
      closure W ⊆ (𝓡∂ 2).interior S := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have h1 (p : S) : ∃ q ∈ connectedComponent p, q ∈ (𝓡∂ 2).interior S :=
    (𝓡∂ 2).dense_interior.inter_open_nonempty _ isOpen_connectedComponent
      ⟨p, mem_connectedComponent⟩
  choose f hf hfi using h1
  obtain ⟨P, hP⟩ := exists_finset_connectedComponent (S := S)
  obtain ⟨W, hW, hPW, hWi⟩ := normal_exists_closure_subset (P.finite_toSet.image f).isClosed
    ((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp)) (by
      rintro _ ⟨p, -, rfl⟩
      exact hfi p)
  refine ⟨W, hW, fun p => ?_, hWi⟩
  obtain ⟨q, hq, hqP⟩ := hP p
  exact ⟨f q, connectedComponent_eq hq ▸ hf q, hPW ⟨q, hqP, rfl⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {u : BareMap (range i)} {s : ℤˣ}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X} {e₀ : P}

/-- **Clean regular curves persist**, with their sign, and there are no other curves near them. -/
theorem exists_cleanFamily [CompleteSpace P] (hcl : IsSpinTest closes)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hJ : IsSmoothFamily J' e₀)
    (hσ : σ.IsTamed (J' e₀)) (hu : IsClean E u) {Ω : u.carrier → E [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : IsRealVolume (J' e₀) i u.toFun Ω) (hs : HasSignFor (J' e₀) i closes u.toFun s) :
    ∃ (O : Set P) (w : P → u.carrier → X), IsOpen O ∧ e₀ ∈ O ∧ w e₀ = u.toFun ∧
      ContMDiffOn (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × u.carrier => w q.1 q.2)
        (O ×ˢ univ) ∧
      (∀ e ∈ O, (∀ p, HasComplexPlaneAt (J' e) (w e) p) ∧
        MapsTo (w e) ((𝓡∂ 2).boundary u.carrier) (range i) ∧
        ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary u.carrier), ∀ v, curveDeriv (E := E) (w e) p (turn v) =
          structureAt (J' e) (w e p) (curveDeriv (w e) p v)) ∧
      ∀ Q, ∀ᶠ q in 𝓝 e₀ ×ˢ u.exactApproach Q, q.2.1.IsHolomorphic (fun _ => J' q.1) →
        IsClean E q.2.1 ∧ HasSignFor (J' q.1) i closes q.2.1.toFun s ∧
          ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.1.carrier, q.2.1.toFun ∘ e = w q.1 := by
  obtain ⟨W, hW, hW', hWi⟩ := exists_isOpen_closure_subset_interior (S := u.carrier)
  have hWb : (closure W)ᶜ ∈ 𝓝ˢ ((𝓡∂ 2).boundary u.carrier) :=
    isClosed_closure.isOpen_compl.mem_nhdsSet.2 fun p hp h =>
      ((𝓡∂ 2).compl_boundary.symm.le (hWi h)) hp
  obtain ⟨O, hO, w, hw0, hw, hwO, hwu⟩ := exists_persistence hi hu.2.2.1 hJ hσ hs hW hW'
  obtain ⟨O', hO', hJO, -⟩ := id hJ
  set U := interior (O ∩ O') with hU
  have hUO : U ⊆ O := interior_subset.trans inter_subset_left
  have hU0 : U ∈ 𝓝 e₀ := interior_mem_nhds.2 (inter_mem hO hO')
  have hws {e} (he : e ∈ U) (p : u.carrier) : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : P × u.carrier => w q.1 q.2) (e, p) :=
    hw.contMDiffAt (prod_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds he) hUO) univ_mem)
  have hedge {e} (he : e ∈ U) : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary u.carrier), ∀ v,
      curveDeriv (E := E) (w e) p (turn v) = structureAt (J' e) (w e p) (curveDeriv (w e) p v) :=
    mem_of_superset hWb fun p hp => (hwO e (hUO he)).2.2 p fun h => hp (subset_closure h)
  have hu' : IsBorderedCurve (J' e₀) i (w e₀) :=
    { isAlmostComplexStructure := hJO e₀ (mem_of_mem_nhds hO')
      finrank_eq := by rw [hi.2.1, finrank_euclideanSpace_fin]
      isSmoothEmbedding := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
      isTotallyReal := fun _ _ _ h => eq_zero_of_threefoldDeriv_eq hi hσ h
      contMDiff := hw0 ▸ hs.contMDiff
      isHolomorphic := hw0 ▸ hs.1
      injective := hw0 ▸ hu.2.2.1
      mapsTo := hw0 ▸ u.mapsTo_boundary }
  have hsign := eventually_hasSignFor (y := w) hcl hJ hu' (hw0 ▸ hΩ)
    (fun p => ((continuousAt_fst (p := (e₀, p))).eventually (hU0 : ∀ᶠ e in 𝓝 e₀, e ∈ U)).mono
      fun r hr => hws hr r.2)
    (by
      filter_upwards [hU0] with e he
      obtain ⟨v, φ, hv, hφ⟩ := exists_bareMap_of_hasComplexPlaneAt
        (hJO e (interior_subset he).2) (w := w e) (fun p =>
          (hws he p).comp p (contMDiffAt_const.prodMk contMDiffAt_id)) (hwO e (hUO he)).1
            (hwO e (hUO he)).2.1 (hedge he)
      exact ⟨v, hv, φ, hφ⟩)
    (hw0 ▸ hs)
  refine ⟨U, w, isOpen_interior, mem_of_mem_nhds hU0, hw0, hw.mono (prod_mono_left hUO),
    fun e he => ⟨(hwO e (hUO he)).1, (hwO e (hUO he)).2.1, hedge he⟩, fun Q => ?_⟩
  obtain ⟨t, ht, 𝒰, h𝒰, hsub⟩ := mem_prod_iff.1 ((hwu.and (eventually_hasComplexPlaneAt_comp hJ
    hs.contMDiff hu.2.2.1 hs.1 (L := range i))).and (tendsto_snd.eventually
      (eventually_injOn_and_mem_boundary hi hc hu'.isAlmostComplexStructure hσ hs.contMDiff
        (fun p _ => hs.isHolomorphic.2 p) hu.2.2.1 isClosed_univ hu.2.1.injOn fun p _ hp =>
          not_not.1 fun h => hu.2.2.2 p ((𝓡∂ 2).compl_boundary.le h) hp)))
  let l : Filter (P × Σ v : BareMap (range i), u.carrier → v.carrier) :=
    (𝓝 e₀ ×ˢ u.exactApproach Q) ⊓ 𝓟 {q | q.2.1.IsHolomorphic fun _ => J' q.1}
  have hl : Tendsto Prod.fst l (𝓝 e₀) := tendsto_fst.mono_left inf_le_left
  have hlh : ∀ᶠ q in l, q.2.1.IsHolomorphic fun _ => J' q.1 :=
    mem_inf_of_right (mem_principal_self _)
  have key := exists_diffeomorph_of_approach (l := l) (J' := fun q => J' q.1) (v := Prod.snd)
    hi hc hu'.isAlmostComplexStructure hσ hs.isHolomorphic hu
    (hl.eventually (mem_of_superset hO' hJO)) (hJ.tendsto_structureAt hl)
    (hJ.exists_lipschitzOnWith hl) (tendsto_snd.mono_left inf_le_left) hlh h𝒰
  refine eventually_inf_principal.1 ?_
  filter_upwards [key, hlh, hl.eventually ht, hl.eventually hsign] with q ⟨e, he⟩ hq hqt hqs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hsub (mk_mem_prod hqt he)
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (q.2.1.toFun ∘ e) := hq.1.comp e.contMDiff
  have hfb : MapsTo (q.2.1.toFun ∘ e) ((𝓡∂ 2).boundary u.carrier) (range i) := fun p hp =>
    q.2.1.mapsTo_boundary ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)
  obtain ⟨θ, hθ⟩ := h1 hf (h2 q.2.1 e hq rfl) hfb
  obtain ⟨h4, h5, h6⟩ := h3 hf hfb
  have hθe : q.2.1.toFun ∘ θ.symm.trans e = w q.1 := funext fun p =>
    (congrFun hθ (θ.symm p)).symm.trans (congrArg (w q.1) (θ.apply_symm_apply p))
  refine ⟨⟨hq.1, fun x y hxy => ?_, e.surjective.forall.2 fun a => ?_,
    e.surjective.forall.2 fun a ha haL => ?_⟩, hqs q.2.1 hq _ hθe, _, hθe⟩
  · obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    exact congrArg e (h4 trivial trivial hxy)
  · have h7 : Injective (curveDeriv (E := E) (q.2.1.toFun ∘ e) a) := h5 a
    rw [curveDeriv_comp] at h7
    exact Injective.of_comp_right (g := surfaceDeriv e a) h7
      (e.mfderivToContinuousLinearEquiv (by simp) a).surjective
  · exact (𝓡∂ 2).compl_boundary.symm.le ((BorderedRiemannSurface.apply_mem_interior_iff e a).1 ha)
      (h6 a trivial haL)

end BareCurves
