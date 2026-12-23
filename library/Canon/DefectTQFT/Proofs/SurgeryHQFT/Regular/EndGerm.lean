/-
Free faces that are only differentiable made smooth near their barycentres by an isotopy.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Collar
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.GermIsotopy
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse

/-!
# Smooth germs at the ends

Finitely many germs of continuously differentiable parametrisations in the ends of a bordism, at
different points, become smooth after an isotopy which keeps the boundary and is the identity
outside small sets: it moves each germ along the line to its linear part in a chart.  So the
isotopy depends only on the germs.  Carried by it, a system with differentiable free faces has
smooth ones, with the same points and derivatives at the barycentres.

## Main definitions

* `DefectTQFT.IsEndIsotopy`: isotopies of the identity that keep the boundary.

## Main results

* `DefectTQFT.exists_endIsotopy_smoothing`: the germs made smooth.
* `DefectTQFT.TetraSystem.exists_smooth_free_faces`: the form for systems.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff unitInterval
open BordismB

noncomputable section

namespace DefectTQFT

/-- An isotopy of the identity of a bordism that keeps the boundary. -/
structure IsEndIsotopy {P Q : ClosedOrientedManifold 2} (V : BordismB P Q)
    (G : I × V.carrier ≃ₜ I × V.carrier) : Prop where
  fst_apply : ∀ q, (G q).1 = q.1
  apply_zero : ∀ x, G (0, x) = (0, x)
  mem_boundary_iff : ∀ q, (G q).2 ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
    q.2 ∈ (𝓡∂ (2 + 1)).boundary V.carrier

section Chart

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A differentiable parametrisation is, near a point, a smooth one after a change of the
parameters tangent to the identity. -/
theorem exists_smooth_tangent_germ {g₀ : ℝ × ℝ → F}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0)
    (hb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0)) :
    ∃ (g : ℝ × ℝ → F) (φ ψ : ℝ × ℝ → ℝ × ℝ), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      φ 0 = 0 ∧ ψ 0 = 0 ∧ ContDiffAt ℝ 1 φ 0 ∧
      HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 ∧
      HasStrictFDerivAt ψ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 ∧
      ∀ᶠ z in 𝓝 0, g (φ z) = g₀ z ∧ ψ (φ z) = z := by
  have hint : (𝓡 2).IsInteriorPoint (g₀ 0) := BoundarylessManifold.isInteriorPoint
  have hχ := Canon.isLocalDiffeomorphAt_extChartAt hint
  set χ := extChartAt (𝓡 2) (g₀ 0) with hχdef
  set f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := χ ∘ g₀ with hf
  have hfd : ContDiffAt ℝ 1 f 0 :=
    ((hχ.contMDiffAt.of_le (by simp)).comp (0 : ℝ × ℝ) hg).contDiffAt
  have hderiv : fderiv ℝ f 0 = (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) χ (g₀ 0)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp _ (hχ.mdifferentiableAt (by simp)) (hg.mdifferentiableAt one_ne_zero)
  have hA : Bijective (fderiv ℝ f 0) := by
    rw [hderiv]
    exact (hχ.mfderivToContinuousLinearEquiv (by simp)).bijective.comp hb
  let A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective (fderiv ℝ f 0 : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      hA).toContinuousLinearEquiv
  set φ : ℝ × ℝ → ℝ × ℝ := fun z => A.symm (f z - f 0)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ : HasStrictFDerivAt φ
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) : ℝ × ℝ →L[ℝ] ℝ × ℝ) 0 := by
    refine ((A.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).hasStrictFDerivAt.comp (0 : ℝ × ℝ)
      ((hfd.hasStrictFDerivAt one_ne_zero).sub_const (f 0))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => A.symm_apply_apply v
  let Ψ := hχ.localInverse
  have haff : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z => f 0 + A z) 0 := by
    refine Canon.isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint univ_mem
      ((contDiff_const.add A.contDiff).contMDiff.contMDiffOn) ?_
    rw [mfderiv_eq_fderiv, (A.hasFDerivAt.const_add (f 0)).fderiv]
    exact A.bijective
  refine ⟨fun z => Ψ (f 0 + A z), φ, hφ.localInverse φ _ 0, ?_, hφ0, ?_,
    A.symm.contDiff.contDiffAt.comp _ (hfd.sub contDiffAt_const), hφ, ?_, ?_⟩
  · refine IsLocalDiffeomorphAt.comp _ _ haff ?_
    simp only [map_zero, add_zero]
    exact hχ.localInverse_isLocalDiffeomorphAt
  · have := hφ.localInverse_apply_image
    rwa [hφ0] at this
  · have := hφ.to_localInverse
    rwa [hφ0] at this
  · filter_upwards [hφ.eventually_left_inverse,
      hg.continuousAt.eventually hχ.localInverse_eventuallyEq_left] with z h₁ h₂
    refine ⟨?_, h₁⟩
    have e : f 0 + A (φ z) = f z := by simp [φ]
    simp only [e]
    exact h₂

end Chart

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}

namespace IsEndIsotopy

variable {G G' : I × V.carrier ≃ₜ I × V.carrier}

theorem refl : IsEndIsotopy V (Homeomorph.refl _) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩

theorem trans (h : IsEndIsotopy V G) (h' : IsEndIsotopy V G') : IsEndIsotopy V (G.trans G') :=
  ⟨fun q => (h'.fst_apply _).trans (h.fst_apply q),
    fun x => (congrArg G' (h.apply_zero x)).trans (h'.apply_zero x),
    fun q => (h'.mem_boundary_iff _).trans (h.mem_boundary_iff q)⟩

/-- The end of the isotopy, with a homotopy from the identity through maps of the boundary into
itself. -/
theorem exists_end (h : IsEndIsotopy V G) : ∃ e : V.carrier ≃ₜ V.carrier,
    (∀ x, G (1, x) = (1, e x)) ∧
      e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier ∧
      ∃ K : (ContinuousMap.id V.carrier).Homotopy (e : C(V.carrier, V.carrier)),
        ∀ t, ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier,
          K (t, x) ∈ (𝓡∂ (2 + 1)).boundary V.carrier := by
  have hs : ∀ q, (G.symm q).1 = q.1 := fun q => by
    rw [← h.fst_apply (G.symm q), G.apply_symm_apply]
  let e : V.carrier ≃ₜ V.carrier :=
    { toFun := fun x => (G (1, x)).2
      invFun := fun x => (G.symm (1, x)).2
      left_inv := fun x => by
        show (G.symm (1, (G (1, x)).2)).2 = x
        rw [show ((1 : I), (G (1, x)).2) = G (1, x) from Prod.ext (h.fst_apply (1, x)).symm rfl,
          G.symm_apply_apply]
      right_inv := fun x => by
        show (G (1, (G.symm (1, x)).2)).2 = x
        rw [show ((1 : I), (G.symm (1, x)).2) = G.symm (1, x) from Prod.ext (hs (1, x)).symm rfl,
          G.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (G.continuous.comp (Continuous.prodMk_right _))
      continuous_invFun := continuous_snd.comp
        (G.symm.continuous.comp (Continuous.prodMk_right _)) }
  refine ⟨e, fun x => Prod.ext (h.fst_apply _) rfl, Set.ext fun x => ⟨?_, fun hx => ?_⟩,
    ⟨⟨fun p => (G p).2, continuous_snd.comp G.continuous⟩, fun x => congrArg Prod.snd
      (h.apply_zero x), fun x => rfl⟩, fun t x hx => (h.mem_boundary_iff (t, x)).2 hx⟩
  · rintro ⟨y, hy, rfl⟩
    exact (h.mem_boundary_iff (1, y)).2 hy
  · refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    have := (h.mem_boundary_iff (1, e.symm x)).1
    exact this (show e (e.symm x) ∈ _ by rwa [e.apply_symm_apply])

end IsEndIsotopy

/-- One germ in an end is moved along the line to a smooth one, inside a given set. -/
theorem exists_end_germ_step {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    {c : EuclideanHalfSpace 1 × F → V.carrier} (hc : IsOpenEmbedding c)
    (hcB : ∀ q, c q ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔ q.1.1 0 = 0) {g₀ : ℝ × ℝ → F}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0)
    (hb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0)) {O : Set V.carrier}
    (hO : O ∈ 𝓝 (c (Manifold.halfLineMk 0, g₀ 0))) :
    ∃ G : I × V.carrier ≃ₜ I × V.carrier, IsEndIsotopy V G ∧
      (∀ τ x, x ∉ O → G (τ, x) = (τ, x)) ∧
      ∃ (g : ℝ × ℝ → F) (φ : ℝ × ℝ → ℝ × ℝ), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        φ 0 = 0 ∧ (ContDiffAt ℝ 1 φ 0 ∧
          HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0) ∧
        ∀ᶠ z in 𝓝 0, c (Manifold.halfLineMk 0, g₀ z) = c (Manifold.halfLineMk 0, g (φ z)) ∧
          ∀ τ : I, G (τ, c (Manifold.halfLineMk 0, g₀ z)) =
            (τ, c (Manifold.halfLineMk 0, g (φ z + (τ : ℝ) • (z - φ z)))) := by
  obtain ⟨g, φ, ψ, hgd, hφ0, hψ0, hφ1, hφ, hψ, hev⟩ := exists_smooth_tangent_germ hg hb
  obtain ⟨N, hN, hN0, hj⟩ := exists_isOpenEmbedding_collarChart hc hgd
  have hx : collarChart c g 0 = c (Manifold.halfLineMk 0, g₀ 0) := by
    show c (Manifold.halfLineMk 0, g 0) = _
    rw [← hev.self_of_nhds.1, hφ0]
  set R := range fun p : {p : ℝ × ℝ × ℝ // p ∈ N ∧ 0 ≤ p.2.2} => collarChart c g p
  have hR : R ∈ 𝓝 (collarChart c g 0) :=
    hj.isOpen_range.mem_nhds ⟨⟨0, hN0, le_rfl⟩, rfl⟩
  obtain ⟨G, hfst, h0, hout, hplane, hline⟩ := exists_isotopy_germ_embedded hN hN0 hj hψ0 hψ
    (inter_mem (hx.symm ▸ hO) hR)
  have hB : ∀ x ∈ O ∩ R, x ∈ (𝓡∂ (2 + 1)).boundary V.carrier →
      x ∈ collarChart c g '' (N ∩ {p | p.2.2 = 0}) := by
    rintro _ ⟨-, p, rfl⟩ hp
    refine ⟨p, ⟨p.2.1, ?_⟩, rfl⟩
    have := (hcB _).1 hp
    rwa [show (Manifold.halfLineMk p.1.2.2).1 0 = p.1.2.2 from
      Manifold.halfLineCoord_mk_of_nonneg p.2.2] at this
  have hP : ∀ x ∈ collarChart c g '' (N ∩ {p | p.2.2 = 0}),
      x ∈ (𝓡∂ (2 + 1)).boundary V.carrier := by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    refine (hcB _).2 ?_
    rw [show p.2.2 = 0 from hp]
    exact Manifold.halfLineCoord_mk_of_nonneg le_rfl
  refine ⟨G, ⟨hfst, h0, Prod.forall.2 fun τ x => ⟨fun hy => ?_, fun hx' => ?_⟩⟩,
    fun τ x hx' => hout τ x fun h => hx' h.1, g, φ, hgd, hφ0, ⟨hφ1, hφ⟩, ?_⟩
  · set y := (G (τ, x)).2 with hy'
    have hG : G (τ, x) = (τ, y) := Prod.ext (hfst _) rfl
    by_cases h : y ∈ O ∩ R
    · obtain ⟨-, h₂⟩ := hplane τ y (hB y h hy)
      rw [← hG, G.symm_apply_apply] at h₂
      exact hP _ h₂
    · have e : y = x := congrArg Prod.snd (G.injective ((hout τ y h).trans hG.symm))
      exact e ▸ hy
  · by_cases h : x ∈ O ∩ R
    · exact hP _ (hplane τ x (hB x h hx')).1
    · show (G (τ, x)).2 ∈ _
      rwa [hout τ x h]
  · have hφc : Tendsto φ (𝓝 0) (𝓝 0) := by simpa [hφ0] using hφ.continuousAt.tendsto
    filter_upwards [hev, hφc.eventually hline] with z hz hl
    refine ⟨by rw [hz.1], fun τ => ?_⟩
    have h := hl τ
    rw [show collarChart c g ((φ z).1, (φ z).2, 0) = c (Manifold.halfLineMk 0, g₀ z) by
      rw [← hz.1]; rfl, hz.2] at h
    exact h

/-- **Germs in the ends made smooth.**  The isotopy keeps the boundary and depends only on the
germs. -/
theorem exists_endIsotopy_smoothing {ι : Type} [Finite ι] (f : ι → ℝ × ℝ → V.carrier)
    (hinj : Injective fun i => f i 0)
    (hf : ∀ i, (∃ g₀ : ℝ × ℝ → P.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧ ∀ᶠ z in 𝓝 0, f i z = V.inEnd (g₀ z)) ∨
      ∃ g₀ : ℝ × ℝ → Q.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧ ∀ᶠ z in 𝓝 0, f i z = V.outEnd (g₀ z)) :
    ∃ G : I × V.carrier ≃ₜ I × V.carrier, IsEndIsotopy V G ∧ ∀ i,
      (∃ (g : ℝ × ℝ → P.carrier) (φ : ℝ × ℝ → ℝ × ℝ),
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        φ 0 = 0 ∧ (ContDiffAt ℝ 1 φ 0 ∧
          HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0) ∧
        ∀ᶠ z in 𝓝 0, f i z = V.inEnd (g (φ z)) ∧
          ∀ τ : I, G (τ, f i z) = (τ, V.inEnd (g (φ z + (τ : ℝ) • (z - φ z))))) ∨
      ∃ (g : ℝ × ℝ → Q.carrier) (φ : ℝ × ℝ → ℝ × ℝ),
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        φ 0 = 0 ∧ (ContDiffAt ℝ 1 φ 0 ∧
          HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0) ∧
        ∀ᶠ z in 𝓝 0, f i z = V.outEnd (g (φ z)) ∧
          ∀ τ : I, G (τ, f i z) = (τ, V.outEnd (g (φ z + (τ : ℝ) • (z - φ z)))) := by
  classical
  obtain ⟨O, hO, hOd⟩ : ∃ O : ι → Set V.carrier, (∀ i, IsOpen (O i) ∧ f i 0 ∈ O i) ∧
      Pairwise (Disjoint on O) := by
    obtain ⟨U, hU, hUd⟩ := (Set.finite_range fun i => f i 0).t2_separation
    exact ⟨fun i => U (f i 0), fun i => ⟨(hU _).2, (hU _).1⟩,
      fun i j hij => hUd ⟨i, rfl⟩ ⟨j, rfl⟩ fun h => hij (hinj h)⟩
  let Good (G : I × V.carrier ≃ₜ I × V.carrier) (i : ι) : Prop :=
    (∃ (g : ℝ × ℝ → P.carrier) (φ : ℝ × ℝ → ℝ × ℝ),
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        φ 0 = 0 ∧ (ContDiffAt ℝ 1 φ 0 ∧
          HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0) ∧
        ∀ᶠ z in 𝓝 0, f i z = V.inEnd (g (φ z)) ∧
          ∀ τ : I, G (τ, f i z) = (τ, V.inEnd (g (φ z + (τ : ℝ) • (z - φ z))))) ∨
      ∃ (g : ℝ × ℝ → Q.carrier) (φ : ℝ × ℝ → ℝ × ℝ),
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        φ 0 = 0 ∧ (ContDiffAt ℝ 1 φ 0 ∧
          HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0) ∧
        ∀ᶠ z in 𝓝 0, f i z = V.outEnd (g (φ z)) ∧
          ∀ τ : I, G (τ, f i z) = (τ, V.outEnd (g (φ z + (τ : ℝ) • (z - φ z))))
  suffices key : ∀ s : Finset ι, ∃ G : I × V.carrier ≃ₜ I × V.carrier, IsEndIsotopy V G ∧
      (∀ τ x, (∀ i ∈ s, x ∉ O i) → G (τ, x) = (τ, x)) ∧ ∀ i ∈ s, Good G i by
    have := Fintype.ofFinite ι
    obtain ⟨G, hG, -, hgood⟩ := key Finset.univ
    exact ⟨G, hG, fun i => hgood i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨_, .refl, fun _ _ _ => rfl, by simp⟩
  | insert a s has ih =>
    obtain ⟨G, hG, hGout, hgood⟩ := ih
    have hGa : ∀ τ, ∀ x ∈ O a, G (τ, x) = (τ, x) := fun τ x hx => hGout τ x fun i hi hxi =>
      disjoint_left.1 (hOd fun (h : i = a) => has (h ▸ hi)) hxi hx
    suffices key : ∃ G' : I × V.carrier ≃ₜ I × V.carrier, IsEndIsotopy V G' ∧
        (∀ τ x, x ∉ O a → G' (τ, x) = (τ, x)) ∧ Good G' a by
      obtain ⟨G', hG', hG'out, hgood'⟩ := key
      have hfa : ContinuousAt (f a) 0 := by
        rcases hf a with ⟨g₀, hg₀, -, he⟩ | ⟨g₀, hg₀, -, he⟩
        · exact (V.inEnd.continuous.continuousAt.comp hg₀.continuousAt).congr
            (EventuallyEq.symm he)
        · exact (V.outEnd.continuous.continuousAt.comp hg₀.continuousAt).congr
            (EventuallyEq.symm he)
      refine ⟨G.trans G', hG.trans hG', fun τ x hx => ?_, fun i hi => ?_⟩
      · rw [Homeomorph.trans_apply, hGout τ x fun i hi => hx i (Finset.mem_insert_of_mem hi),
          hG'out τ x (hx a (Finset.mem_insert_self a s))]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · have hin : ∀ᶠ z in 𝓝 0, f i z ∈ O i := hfa.preimage_mem_nhds ((hO i).1.mem_nhds (hO i).2)
        rcases hgood' with ⟨g, φ, hg, h0, hd, he⟩ | ⟨g, φ, hg, h0, hd, he⟩
        · refine Or.inl ⟨g, φ, hg, h0, hd, ?_⟩
          filter_upwards [hin, he] with z h₁ h₂
          exact ⟨h₂.1, fun τ => by rw [Homeomorph.trans_apply, hGa τ _ h₁, h₂.2 τ]⟩
        · refine Or.inr ⟨g, φ, hg, h0, hd, ?_⟩
          filter_upwards [hin, he] with z h₁ h₂
          exact ⟨h₂.1, fun τ => by rw [Homeomorph.trans_apply, hGa τ _ h₁, h₂.2 τ]⟩
      · have hia : Disjoint (O i) (O a) := hOd fun h => has (h ▸ hi)
        have hline : ∀ (φ : ℝ × ℝ → ℝ × ℝ), φ 0 = 0 → ContinuousAt φ 0 →
            ∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∀ᶠ z in 𝓝 0, ∀ τ : I, φ z + (τ : ℝ) • (z - φ z) ∈ W := by
          intro φ h0 hc W hW
          obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hW
          have hc0 : Tendsto φ (𝓝 0) (𝓝 0) := by simpa [h0] using hc.tendsto
          filter_upwards [Metric.ball_mem_nhds 0 hε,
            hc0.eventually (Metric.ball_mem_nhds 0 hε)] with z h₁ h₂ τ
          refine hsub ?_
          rw [show φ z + (τ : ℝ) • (z - φ z) = (1 - (τ : ℝ)) • φ z + (τ : ℝ) • z by module]
          exact convex_ball 0 ε h₂ h₁ (sub_nonneg.2 τ.2.2) τ.2.1 (sub_add_cancel 1 _)
        rcases hgood i hi with ⟨g, φ, hg, h0, hd, he⟩ | ⟨g, φ, hg, h0, hd, he⟩
        · refine Or.inl ⟨g, φ, hg, h0, hd, ?_⟩
          have hW : (fun w => V.inEnd (g w)) ⁻¹' O i ∈ 𝓝 (0 : ℝ × ℝ) :=
            (V.inEnd.continuous.continuousAt.comp hg.contMDiffAt.continuousAt).preimage_mem_nhds
              ((hO i).1.mem_nhds (by
                have := he.self_of_nhds.1
                rw [h0] at this
                show V.inEnd (g 0) ∈ O i
                rw [← this]
                exact (hO i).2))
          filter_upwards [he, hline φ h0 hd.1.continuousAt _ hW] with z h₂ h₃
          exact ⟨h₂.1, fun τ => by
            rw [Homeomorph.trans_apply, h₂.2 τ,
              hG'out τ _ fun hx => disjoint_left.1 hia (h₃ τ) hx]⟩
        · refine Or.inr ⟨g, φ, hg, h0, hd, ?_⟩
          have hW : (fun w => V.outEnd (g w)) ⁻¹' O i ∈ 𝓝 (0 : ℝ × ℝ) :=
            (V.outEnd.continuous.continuousAt.comp hg.contMDiffAt.continuousAt).preimage_mem_nhds
              ((hO i).1.mem_nhds (by
                have := he.self_of_nhds.1
                rw [h0] at this
                show V.outEnd (g 0) ∈ O i
                rw [← this]
                exact (hO i).2))
          filter_upwards [he, hline φ h0 hd.1.continuousAt _ hW] with z h₂ h₃
          exact ⟨h₂.1, fun τ => by
            rw [Homeomorph.trans_apply, h₂.2 τ,
              hG'out τ _ fun hx => disjoint_left.1 hia (h₃ τ) hx]⟩
    rcases hf a with ⟨g₀, hg₀, hb, he⟩ | ⟨g₀, hg₀, hb, he⟩
    · obtain ⟨G', hG', hout, g, φ, hg, h0, hd, hev⟩ := exists_end_germ_step
        V.isOpenEmbedding_inCollar (fun q => ⟨fun hq => by
            rcases V.boundary_eq ▸ hq with ⟨r, hr, e⟩ | ⟨r, -, e⟩
            · exact V.injective_inCollar e ▸ hr
            · exact absurd e.symm (V.inCollar_ne_outCollar q r),
          fun hq => V.boundary_eq ▸ Or.inl ⟨q, hq, rfl⟩⟩)
        hg₀ hb ((hO a).1.mem_nhds ((he.self_of_nhds).symm ▸ (hO a).2 : V.inEnd (g₀ 0) ∈ O a))
      refine ⟨G', hG', hout, Or.inl ⟨g, φ, hg, h0, hd, ?_⟩⟩
      filter_upwards [he, hev] with z h₁ h₂
      exact ⟨h₁.trans h₂.1, fun τ => by rw [h₁]; exact h₂.2 τ⟩
    · obtain ⟨G', hG', hout, g, φ, hg, h0, hd, hev⟩ := exists_end_germ_step
        V.isOpenEmbedding_outCollar (fun q => ⟨fun hq => by
            rcases V.boundary_eq ▸ hq with ⟨r, -, e⟩ | ⟨r, hr, e⟩
            · exact absurd e (V.inCollar_ne_outCollar r q)
            · exact V.injective_outCollar e ▸ hr,
          fun hq => V.boundary_eq ▸ Or.inr ⟨q, hq, rfl⟩⟩)
        hg₀ hb ((hO a).1.mem_nhds ((he.self_of_nhds).symm ▸ (hO a).2 : V.outEnd (g₀ 0) ∈ O a))
      refine ⟨G', hG', hout, Or.inr ⟨g, φ, hg, h0, hd, ?_⟩⟩
      filter_upwards [he, hev] with z h₁ h₂
      exact ⟨h₁.trans h₂.1, fun τ => by rw [h₁]; exact h₂.2 τ⟩

namespace TetraSystem

variable {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- **Differentiable free faces made smooth.**  The system carried by the end of the isotopy has
smooth free faces in the ends, is still oriented and has the same frames at their barycentres.
On each free face the isotopy runs along the line from the given germ to the smooth one. -/
theorem exists_smooth_free_faces (hT : T.IsOriented V.orientation)
    (hfree : ∀ a, T.mate a = none →
      (∃ g₀ : ℝ × ℝ → P.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g₀ z)) ∨
      ∃ g₀ : ℝ × ℝ → Q.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g₀ z)) :
    ∃ (G : I × V.carrier ≃ₜ I × V.carrier) (h : V.carrier ≃ₜ V.carrier)
      (hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
      IsEndIsotopy V G ∧ (∀ x, G (1, x) = (1, h x)) ∧
      (T.map h hB).IsOriented V.orientation ∧
      (∀ a, T.mate a = none → (T.map h hB).legFrame a 1 = T.legFrame a 1) ∧
      (∀ a, T.mate a = none →
        (∃ (g : ℝ × ℝ → P.carrier) (φ : ℝ × ℝ → ℝ × ℝ),
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          φ 0 = 0 ∧ (ContDiffAt ℝ 1 φ 0 ∧
            HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0) ∧
          ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g (φ z)) ∧
            ∀ τ : I, G (τ, T.chart a.1 (inward a.2 z.1 z.2 0)) =
              (τ, V.inEnd (g (φ z + (τ : ℝ) • (z - φ z))))) ∨
        ∃ (g : ℝ × ℝ → Q.carrier) (φ : ℝ × ℝ → ℝ × ℝ),
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          φ 0 = 0 ∧ (ContDiffAt ℝ 1 φ 0 ∧
            HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0) ∧
          ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g (φ z)) ∧
            ∀ τ : I, G (τ, T.chart a.1 (inward a.2 z.1 z.2 0)) =
              (τ, V.outEnd (g (φ z + (τ : ℝ) • (z - φ z))))) ∧
      ∀ a, T.mate a = none →
        (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          ∀ᶠ z : ℝ × ℝ in 𝓝 0,
            (T.map h hB).chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
        ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          ∀ᶠ z : ℝ × ℝ in 𝓝 0,
            (T.map h hB).chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z) := by
  obtain ⟨G, hG, hgerm⟩ := exists_endIsotopy_smoothing
    (ι := {a : Fin T.card × Fin 4 // T.mate a = none})
    (fun a z => T.chart a.1.1 (inward a.1.2 z.1 z.2 0))
    (fun a b he => Subtype.ext <| by
      rcases T.eq_of_faceMap_eq (a := a.1) (b := b.1) (w := 0) (w' := 0)
        (mem_ball_self (by norm_num)) le_rfl (mem_ball_self (by norm_num)) le_rfl he with
        ⟨e₁, e₂⟩ | ⟨e, -⟩
      · have := congrArg (fun p => DualModel.bary p a.1.2) e₂
        rw [bary_faceDiffeo_self] at this
        exact Prod.ext e₁ (eq_of_bary_faceDiffeo_eq_zero (mem_ball_self (by norm_num))
          (this.symm.trans (by simp))).1
      · simp [a.2] at e)
    fun a => hfree a.1 a.2
  obtain ⟨h, h1, hB, K, hK⟩ := hG.exists_end
  refine ⟨G, h, hB, hG, h1, hT.map_of_homotopy h hB K hK, fun a ha => ?_,
    fun a ha => hgerm ⟨a, ha⟩, fun a ha => ?_⟩
  · have key : ∀ {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
        (E : F → V.carrier) (g : ℝ × ℝ → F) (φ : ℝ × ℝ → ℝ × ℝ),
        ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ E → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 →
        φ 0 = 0 → HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 →
        (∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = E (g (φ z))) →
        (∀ᶠ z : ℝ × ℝ in 𝓝 0, h (T.chart a.1 (inward a.2 z.1 z.2 0)) = E (g z)) →
        (T.map h hB).legFrame a 1 = T.legFrame a 1 := by
      intro F _ _ E g φ hE hg h0 hφ he₀ he₁
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (fun z => E (g z)) (φ 0) := by
        rw [h0]
        exact (hE.mdifferentiableAt (by simp)).comp _ (hg.mdifferentiableAt (by simp))
      refine (legFrame_one (f := fun z => E (g z))
        (he₁.mono fun z hz => (T.chart_map h hB a.1 _).trans hz)).trans (Eq.trans ?_
          (legFrame_one (f := (fun z => E (g z)) ∘ φ) he₀).symm)
      rw [tangentMap_comp_at _ hd hφ.hasFDerivAt.hasMFDerivAt.mdifferentiableAt]
      refine congrArg _ (Manifold.tangentBundle_ext h0.symm ?_)
      exact (DFunLike.congr_fun hφ.hasFDerivAt.hasMFDerivAt.mfderiv _).symm
    rcases hgerm ⟨a, ha⟩ with ⟨g, φ, hg, h0, hd, he⟩ | ⟨g, φ, hg, h0, hd, he⟩
    · refine key V.inEnd g φ ?_ hg h0 hd.2 (he.mono fun z hz => hz.1) (he.mono fun z hz => ?_)
      · exact V.isLocalDiffeomorph_inCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
      · simpa using congrArg Prod.snd ((h1 _).symm.trans (hz.2 1))
    · refine key V.outEnd g φ ?_ hg h0 hd.2 (he.mono fun z hz => hz.1) (he.mono fun z hz => ?_)
      · exact V.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
      · simpa using congrArg Prod.snd ((h1 _).symm.trans (hz.2 1))
  · rcases hgerm ⟨a, ha⟩ with ⟨g, φ, hg, -, -, he⟩ | ⟨g, φ, hg, -, -, he⟩
    · refine Or.inl ⟨g, hg, he.mono fun z hz => (T.chart_map h hB a.1 _).trans ?_⟩
      simpa using congrArg Prod.snd ((h1 _).symm.trans (hz.2 1))
    · refine Or.inr ⟨g, hg, he.mono fun z hz => (T.chart_map h hB a.1 _).trans ?_⟩
      simpa using congrArg Prod.snd ((h1 _).symm.trans (hz.2 1))

end TetraSystem

end DefectTQFT
