/-
Reducible classes have powers with a representative that keeps a smooth curve.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.PlaneReading
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.NielsenThurston
import Canon.Bridge.Proofs.Surface.BorderedFamily
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Skein.RogerYang.Independence.AmbientIsotopy
import Canon.Lemmas.Surface.NielsenThurston
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.Isotopy

/-!
# Curves kept by powers of reducible classes

On a closed surface with finitely many marked points, smooth curves that are freely homotopic off
the marked points are carried to each other by a diffeomorphism of the trivial class.  So a
reducible class has a power of which some representative keeps one smooth essential curve.

## Main results

* `Checks.KeptCurve.exists_trivial_image_eq`: the diffeomorphism of the trivial class;
* `Checks.KeptCurve.exists_pow_image_eq`: the kept curve.
-/

noncomputable section

open Set Function Topology Surface
open scoped Manifold ContDiff

universe u

namespace Checks.KeptCurve

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- Smooth curves that are freely homotopic off finitely many marked points, and not contractible
there, are carried to each other by a diffeomorphism of the trivial class. -/
theorem exists_trivial_image_eq (o : Manifold.Orientation (𝓡 2) M) {Q : Set M} (hQ : Q.Finite)
    {x y : Canon.SimpleClosedCurve (𝓡 2) M} (hxQ : x.range ⊆ Qᶜ) (hyQ : y.range ⊆ Qᶜ)
    (hnull : ¬ IsContractibleCurve ((↑) ⁻¹' x.range : Set ↥Qᶜ))
    (h : CurveHomotopic ((↑) ⁻¹' x.range : Set ↥Qᶜ) ((↑) ⁻¹' y.range)) :
    ∃ k : Canon.markedDiffeomorphismGroup o.toOther Q,
      Canon.MappingClassGroup.mk o.toOther Q k = 1 ∧ (k : M ≃ₜ M) '' x.range = y.range := by
  obtain ⟨M', _, _, _, _, _, o', Φ, U, e, he⟩ := exists_model_compl o hQ
  obtain ⟨cx, hcx, hcxr, hcxt⟩ := exists_circleParam_preimage x hxQ
  obtain ⟨cy, hcy, hcyr, hcyt⟩ := exists_circleParam_preimage y hyQ
  obtain ⟨ε, hε, hH⟩ := exists_loopHomotopic_of_curveHomotopic h hcx hcxr hcy hcyr
  set γ : Fin 1 → ℝ → U := fun _ t => e (cx (Circle.exp (2 * Real.pi * t))) with hγdef
  set γ' : Fin 1 → ℝ → U := fun _ t => e (cy (Circle.exp (2 * Real.pi * (ε * t)))) with hγ'def
  have hγ : IsCurveSystem γ := by
    refine IsCurveSystem.of_coe_opens ?_
    have := isCurveSystem_diffeomorph_comp Φ (z := fun _ : Fin 1 => x) (δ := fun _ => 1)
      (fun _ => .inl rfl) fun i j hij => absurd (Subsingleton.elim i j) hij
    simpa [hγdef, he, hcxt] using this
  have hγ' : IsCurveSystem γ' := by
    refine IsCurveSystem.of_coe_opens ?_
    have := isCurveSystem_diffeomorph_comp Φ (z := fun _ : Fin 1 => y) (δ := fun _ => ε)
      (fun _ => hε) fun i j hij => absurd (Subsingleton.elim i j) hij
    simpa [hγ'def, he, hcyt] using this
  have hnull' : ∀ i p, ¬ LoopHomotopic (γ i) fun _ => p := by
    intro i p hp
    refine hnull ⟨cx, hcx, hcxr, e.symm p, ?_⟩
    have := hp.comp e.symm.continuous
    refine LoopHomotopic.homotopic ?_ (fun s => rfl) fun s => rfl
    simpa [hγdef, Function.comp_def] using this
  obtain ⟨-, hiso⟩ := FurtherProofs.CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic
    (o'.restrictOpens U) hγ hγ' hnull' fun i => by
      simpa [hγdef, hγ'def, Function.comp_def] using hH.comp e.continuous
  have hU : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val : U → M') :=
    Manifold.isLocalDiffeomorph_subtype_val U
  set ι : U → M := fun u => Φ.symm (u : M') with hι
  obtain ⟨D, hD, hD0, hDQ, hDx⟩ := Skein.RogerYang.ArcDetermined.exists_ambient_of_smoothIsotopic
    (ι₀ := ι) (C := fun i => range (γ i))
    (Φ.symm.toHomeomorph.isOpenEmbedding.comp U.isOpen.isOpenEmbedding_subtypeVal)
    (Φ.symm.contMDiff.comp hU.contMDiff) (fun u => by
      rw [hι, show (fun u : U => Φ.symm (u : M')) = Φ.symm ∘ Subtype.val from rfl,
        mfderiv_comp u (Φ.symm.mdifferentiable (by simp) _) (hU.mdifferentiable (by simp) u)]
      exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
        (hU.mfderivToContinuousLinearEquiv (by simp) u).injective)
    (fun i => FurtherProofs.CurveIsotopy.isSmoothSimpleClosedCurve hγ i)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) hiso
  have h1 : ∀ δ : Fin 1 → ℝ → U, (⋃ i, range (δ i)) = range (δ 0) := fun δ =>
    iSup_unique (f := fun i => range (δ i))
  have hx : ι '' (⋃ i, range (γ i)) = x.range := by
    rw [h1, ← range_comp]
    exact congrArg range (funext fun t => by simp [hι, hγdef, he, hcxt])
  have hy : ι '' (⋃ i, range (γ' i)) = y.range := by
    have := iUnion_range_comp_mul (S := M) id (z := fun _ : Fin 1 => y) (δ := fun _ => ε)
      fun _ => hε
    rw [iUnion_const, iUnion_const, image_id] at this
    rw [h1, ← range_comp, ← this]
    exact congrArg range (funext fun t => by simp [hι, hγ'def, he, hcyt])
  obtain ⟨k, hk, hkD⟩ := Export.SphereFour.exists_trivial_of_family o.toOther (P := Q) D hD hD0
    fun t q hq => hDQ t q (by
      rintro ⟨u, rfl⟩
      refine (e.symm u).2 ?_
      rwa [show ι u = (e.symm u : M) by
        rw [← Φ.symm_apply_apply (e.symm u : M), ← he, e.apply_symm_apply]] at hq)
  exact ⟨k, hk, by rw [← hx, ← hy, ← hDx, funext hkD]⟩

/-- A reducible class has a power with a representative that keeps a smooth essential curve. -/
theorem exists_pow_image_eq (o : Manifold.Orientation (𝓡 2) M) {P : Set M} (hP : P.Finite)
    {φ : Mod o P} (h : Mod.IsReducible φ) :
    ∃ (m : ℕ) (g : diffeoGroup o P) (x : Canon.SimpleClosedCurve (𝓡 2) M), 0 < m ∧
      (QuotientGroup.mk g : Mod o P) = φ ^ m ∧ IsEssentialCurveSystem (𝓡 2) P x.range ∧
      (g : M ≃ₜ M) '' x.range = x.range := by
  obtain ⟨f, rfl, C, hC, hfC⟩ := h
  obtain ⟨m, hm, c, hc, hnc, hnp, hmc⟩ :=
    QuantumRep.exists_iterate_image_eq_of_isEssentialCurveSystem hC (f : M ≃ₜ M) hfC
  have hint : (𝓡 2).interior M \ P = Pᶜ := by
    rw [ModelWithCorners.interior_eq_univ, compl_eq_univ_sdiff]
  let e : ↥((𝓡 2).interior M \ P) ≃ₜ ↥Pᶜ := Homeomorph.setCongr hint
  set S : Set M := Subtype.val '' c with hS
  have hSP : S ⊆ Pᶜ := by
    rintro _ ⟨z, -, rfl⟩
    exact hint ▸ z.2
  have he : ∀ A : Set M, ((↑) ⁻¹' A : Set ↥Pᶜ) = e '' ((↑) ⁻¹' A) := fun A => by
    ext z
    exact ⟨fun hz => ⟨e.symm z, hz, e.apply_symm_apply z⟩, fun ⟨w, hw, hwz⟩ => hwz ▸ hw⟩
  have hSc : IsSimpleClosedCurve S := hc.image IsEmbedding.subtypeVal
  obtain ⟨x, F, hF, f0, fP, hx⟩ := exists_isotopy_image_eq_smooth hP.isClosed hSc
    (subset_compl_iff_disjoint_right.1 hSP)
  obtain ⟨R, hR, r0, hRC⟩ := exists_restrict_isotopy hF f0 fP
  obtain ⟨hxP, hRx⟩ := hRC S hSP
  rw [hx] at hxP hRx
  have hcS : ((↑) ⁻¹' S : Set ↥((𝓡 2).interior M \ P)) = c :=
    preimage_image_eq _ Subtype.val_injective
  -- the smooth curve is essential
  have hess : IsEssentialCurveSystem (𝓡 2) P x.range := by
    let r := (e.trans (R 1)).trans e.symm
    have hr : ((↑) ⁻¹' x.range : Set ↥((𝓡 2).interior M \ P)) = r '' c := by
      have h1 := he x.range
      rw [← hRx, he S, hcS] at h1
      rw [← image_id ((↑) ⁻¹' x.range : Set ↥((𝓡 2).interior M \ P)), ← e.symm_comp_self,
        image_comp, ← h1, ← image_comp, ← image_comp]
      rfl
    refine isEssentialCurveSystem_of_essential (hint ▸ hxP) ?_
    rw [hr]
    exact ⟨CurveSystem.isSimpleClosedCurve_image_homeomorph hc r,
      fun h => hnc ((CurveSystem.isContractibleCurve_image_homeomorph_iff r c).1 h),
      fun h => hnp ((EssentialCurve.isPeripheralLoop_image_homeomorph_iff r c).1 h)⟩
  -- the power keeps its free homotopy class
  set g : diffeoGroup o P := f ^ m with hgdef
  have hg : (g : M ≃ₜ M) '' S = S := by
    have hpow : ∀ k : ℕ, (((f ^ k : diffeoGroup o P) : M ≃ₜ M) : M → M) =
        (⇑(f : M ≃ₜ M))^[k] := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, iterate_succ, ← ih]; rfl
    rw [hgdef, hpow, hS, hmc]
  have hgP : ∀ z, z ∈ Pᶜ ↔ (g : M ≃ₜ M) z ∈ Pᶜ := fun z => not_congr
    ⟨fun hz => g.2.2.subset (mem_image_of_mem _ hz), fun hz => by
      obtain ⟨w, hw, hwz⟩ := g.2.2.superset hz
      exact (g : M ≃ₜ M).injective hwz ▸ hw⟩
  let r : ↥Pᶜ ≃ₜ ↥Pᶜ := (g : M ≃ₜ M).subtype hgP
  have hr : ∀ A : Set M, ((↑) ⁻¹' ((g : M ≃ₜ M) '' A) : Set ↥Pᶜ) = r '' ((↑) ⁻¹' A) := fun A => by
    ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      exact ⟨⟨w, (hgP w).2 (hwz ▸ z.2)⟩, hw, Subtype.ext hwz⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
  have hSx : CurveHomotopic ((↑) ⁻¹' S : Set ↥Pᶜ) ((↑) ⁻¹' x.range) :=
    hRx ▸ CurveHomotopic.of_isotopy hR r0 (hSc.preimage_val hSP)
  have hSg : CurveHomotopic ((↑) ⁻¹' S : Set ↥Pᶜ) ((↑) ⁻¹' ((g : M ≃ₜ M) '' x.range)) := by
    have := hSx.image r.isEmbedding
    rwa [← hr, ← hr, hg] at this
  let G : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M :=
    { toEquiv := (g : M ≃ₜ M).toEquiv
      contMDiff_toFun := contMDiff_of_mem_diffeoGroup g.2
      contMDiff_invFun := contMDiff_symm_of_mem_diffeoGroup g.2 }
  have hG : (x.mapDiffeomorph G).range = (g : M ≃ₜ M) '' x.range := x.range_mapDiffeomorph G
  obtain ⟨k, hk, hkx⟩ := exists_trivial_image_eq o hP (x := x.mapDiffeomorph G) (y := x) (by
      rw [hG]
      rintro _ ⟨z, hz, rfl⟩
      exact (hgP z).1 (hxP hz)) hxP (fun h => hnc (by
      rw [hG] at h
      have h1 := hSg.symm.isContractibleCurve h
      rwa [he, hcS, CurveSystem.isContractibleCurve_image_homeomorph_iff] at h1))
    (hG ▸ hSg.symm.trans hSx)
  refine ⟨m, (diffeoGroupEquivOther o P).symm (k * diffeoGroupEquivOther o P g), x, hm,
    Export.SphereFour.mk_eq_mk_of_other_eq (g := g) (by
      rw [MulEquiv.apply_symm_apply, map_mul, hk, one_mul]), hess, ?_⟩
  rw [hG, ← image_comp] at hkx
  exact hkx

end Checks.KeptCurve
