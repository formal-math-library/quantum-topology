/-
Compressing discs of punctured surfaces in their sides.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.RimCurve
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.Side
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# Discs of punctured surfaces

A closed curve of a punctured surface that is null in the side, and not null after a map of the
surface, gives a disc of the side as a collared set that meets the surface in a simple closed
curve with the same property.

## Main results

* `CyclicSurgery.LevelSide.exists_disc`
-/

noncomputable section

open Set Metric Function Topology Canon
open scoped Manifold ContDiff Real

namespace CyclicSurgery.LevelSide

variable {S : ClosedOrientedManifold 2} {P : Set S.carrier} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] (L : LevelSide S P N)

/-- A curve of the punctured surface that is null in the side and not null after a map of the
surface gives a collared disc of the side whose rim is an injective curve with the same
property. -/
theorem exists_disc {Y : Type*} [TopologicalSpace Y] (ρ : C((Pᶜ : Set S.carrier), Y))
    {γ : C(Circle, (Pᶜ : Set S.carrier))} (hγ : (L.inclusion.comp γ).Nullhomotopic)
    (hρ : ¬ (ρ.comp γ).Nullhomotopic) :
    ∃ (C : TwoSidedCut L.side) (D : TwoSidedCut (Pᶜ : Set S.carrier))
      (hD : MapsTo L.inclusion D.surface C.surface) (σ : SimpleClosedCurve (𝓡 2) S.carrier)
      (c : C(Circle, (Pᶜ : Set S.carrier))),
      SimplyConnectedSpace C.surface ∧ D.surface = L.inclusion ⁻¹' C.surface ∧
        (∀ (s : D.surface) t,
          L.inclusion (D.collar (s, t)) = C.collar (⟨L.inclusion s, hD s.2⟩, t)) ∧
        (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : S.carrier) = σ t) ∧ Injective c ∧
        range c = D.surface ∧ σ.range = Subtype.val '' D.surface ∧
        ¬ (ρ.comp c).Nullhomotopic := by
  classical
  let ι := Complex.orthonormalBasisOneI.repr
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic hγ
  let f : EuclideanSpace ℝ (Fin 2) → N := fun p =>
    if hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then (F ⟨p, hp⟩ : N)
    else L.incl (γ 1)
  have hf : ∀ p (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), f p = F ⟨p, hp⟩ :=
    fun p hp => dif_pos hp
  let r : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun p => ⟨ι.symm p, mem_sphere_zero_iff_norm.2 (by simp)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  let r' : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => ⟨ι z, mem_sphere_zero_iff_norm.2 ((ι.norm_map _).trans (Circle.norm_coe z))⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  have hrr : ∀ z, r (r' z) = z := fun z => Subtype.ext (ι.symm_apply_apply _)
  let h := L.homeoLevel
  have hs : ∀ y : {y : N // y ∈ L.domain ∧ L.height y = 0}, L.incl (h.symm y) = y := fun y => by
    rw [← L.homeoLevel_apply, h.apply_symm_apply]
  let γ₀ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      {y : N // y ∈ L.domain ∧ L.height y = 0}) := (h : C(_, _)).comp (γ.comp r)
  have hnull : ¬ ((ρ.comp (h.symm : C(_, _))).comp γ₀).Nullhomotopic := fun hn => hρ <| by
    convert hn.comp_left r' using 1
    exact ContinuousMap.ext fun z => by simp [γ₀, hrr]
  obtain ⟨C, φ, δ, hcol, hrim, hδ, hδn, O, G, hO, hG, hzero, hind⟩ :=
    exists_discCut L.isOpen_domain L.contMDiffOn_height L.regular (f := f)
      (continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp F.continuous).congr fun p => (hf p p.2).symm))
      (fun p hp => by rw [hf p hp]; exact (F ⟨p, hp⟩).2) γ₀
      (fun p => by
        have hp := sphere_subset_closedBall p.2
        have hz : ι (r p : ℂ) = p := ι.apply_symm_apply p
        rw [hf _ hp, show F ⟨(p : EuclideanSpace ℝ (Fin 2)), hp⟩ = L.inclusion (γ (r p)) from
          (congrArg F (Subtype.ext hz.symm)).trans (hF (r p) (hz.symm ▸ hp))]
        rfl)
      (ρ.comp (h.symm : C(_, _))) hnull
  obtain ⟨D, hD, hDs, hDc⟩ := exists_restrict C L.isClosedEmbedding_inclusion fun s t => by
    simp only [L.range_inclusion, mem_ofPred_eq]
    exact hcol s t
  let ε : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (Pᶜ : Set S.carrier)) :=
    (h.symm : C(_, _)).comp δ
  have hε : ∀ z, L.incl (ε z) = δ z := fun z => hs (δ z)
  have hinj : InjOn L.incl Pᶜ := fun a ha b hb hab =>
    congrArg Subtype.val (L.isEmbedding.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  have hεr : range ε = D.surface := by
    rw [hDs]
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, rfl⟩
      have : L.inclusion (ε z) = φ ⟨z, sphere_subset_closedBall z.2⟩ :=
        Subtype.ext ((hε z).trans (hδ z))
      rw [mem_preimage, this]
      exact (φ _).2
    · obtain ⟨p, hp⟩ := φ.surjective ⟨L.inclusion x, hx⟩
      have hp1 : ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
        (hrim p).1 (by rw [hp]; exact (L.mem_level x).2)
      refine ⟨⟨p, mem_sphere_zero_iff_norm.2 hp1⟩, Subtype.ext (hinj (ε _).2 x.2 ?_)⟩
      rw [hε, hδ, show φ ⟨(p : EuclideanSpace ℝ (Fin 2)), _⟩ = φ p from rfl, hp]
      rfl
  -- the rim as a regular zero set in the surface
  have hcts : ContinuousOn L.incl Pᶜ := L.contMDiffOn_incl.continuousOn
  have hO' : IsOpen (Pᶜ ∩ L.incl ⁻¹' O) :=
    hcts.isOpen_inter_preimage L.finite.isClosed.isOpen_compl hO
  have hG' : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (G ∘ L.incl) (Pᶜ ∩ L.incl ⁻¹' O) :=
    hG.comp (L.contMDiffOn_incl.mono inter_subset_left) inter_subset_right
  have hK : {x | x ∈ Pᶜ ∩ L.incl ⁻¹' O ∧ (G ∘ L.incl) x = 0} = Subtype.val '' range ε := by
    refine Subset.antisymm (fun x ⟨⟨hxP, hxO⟩, hx0⟩ => ?_) ?_
    · obtain ⟨z, hz⟩ := (hzero (L.incl x)).1 ⟨hxO, hx0, (L.mem_level ⟨x, hxP⟩).2⟩
      exact ⟨ε z, mem_range_self z, hinj (ε z).2 hxP ((hε z).trans hz)⟩
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      have hz := (hzero (δ z)).2 ⟨z, rfl⟩
      rw [← hε z] at hz
      exact ⟨⟨(ε z).2, hz.1⟩, hz.2.1⟩
  have hval : Continuous fun z => (ε z : S.carrier) := continuous_subtype_val.comp ε.continuous
  have hval' : range (fun z => (ε z : S.carrier)) = Subtype.val '' range ε := range_comp _ _
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨σ, c₀, hc₀, hc₀i, hσr, hc₀r⟩ := exists_curve_of_zeroSet S hO' hG'
    (hK ▸ hval' ▸ isCompact_range hval) (hK ▸ hval' ▸ isConnected_range hval)
    fun x hx hx0 h0 => by
      obtain ⟨z, hz⟩ := (hzero (L.incl x)).1 ⟨hx.2, hx0, (L.mem_level ⟨x, hx.1⟩).2⟩
      obtain ⟨v, hHv, hGv⟩ := hind z
      rw [hz] at hHv hGv
      have hP : Pᶜ ∈ 𝓝 x := L.finite.isClosed.isOpen_compl.mem_nhds hx.1
      have hi : MDifferentiableAt (𝓡 2) (𝓡 3) L.incl x :=
        (L.contMDiffOn_incl.contMDiffAt hP).mdifferentiableAt (by simp)
      have hdH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) L.height (L.incl x) :=
        (L.contMDiffOn_height.contMDiffAt (L.isOpen_domain.mem_nhds
          (L.mem_level ⟨x, hx.1⟩).1)).mdifferentiableAt (by simp)
      have hdG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (L.incl x) :=
        (hG.contMDiffAt (hO.mem_nhds hx.2)).mdifferentiableAt (by simp)
      let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 2) (𝓡 3) L.incl x
      let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L.height (L.incl x)
      have hev : L.height ∘ L.incl =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hP] with y hy using (L.mem_level ⟨y, hy⟩).2
      have hBA : B.comp A = 0 :=
        (mfderiv_comp x hdH hi).symm.trans (hev.mfderiv_eq.trans mfderiv_const)
      have hle : A.toLinearMap.range ≤ B.toLinearMap.ker := by
        rintro _ ⟨w, rfl⟩
        exact DFunLike.congr_fun hBA w
      have hne : B.toLinearMap.ker ≠ ⊤ := fun ht => L.regular _ (L.mem_level ⟨x, hx.1⟩).1
        (L.mem_level ⟨x, hx.1⟩).2 (ContinuousLinearMap.ext fun (u : EuclideanSpace ℝ (Fin 3)) =>
          (show u ∈ B.toLinearMap.ker from ht ▸ Submodule.mem_top : B u = 0))
      have hlt := Submodule.finrank_lt hne
      have hA : Module.finrank ℝ A.toLinearMap.range = 2 := by
        rw [LinearMap.finrank_range_of_inj (f := A.toLinearMap) (L.injective_mfderiv x hx.1),
          finrank_euclideanSpace_fin]
      have heq := Submodule.eq_of_le_of_finrank_le hle (by
        rw [finrank_euclideanSpace_fin] at hlt; omega)
      obtain ⟨w, rfl⟩ : v ∈ A.toLinearMap.range := heq ▸ hHv
      exact hGv ((DFunLike.congr_fun (mfderiv_comp x hdG hi) w).symm.trans
        (DFunLike.congr_fun h0 w))
  have hcP : ∀ u, c₀ u ∈ (Pᶜ : Set S.carrier) := fun u => by
    have hu : c₀ u ∈ range c₀ := mem_range_self u
    rw [hc₀r] at hu
    exact hu.1.1
  let c : C(Circle, (Pᶜ : Set S.carrier)) :=
    ⟨fun u => ⟨c₀ u, hcP u⟩, c₀.continuous.subtype_mk _⟩
  have hci : Injective c := fun a b hab => hc₀i (congrArg Subtype.val hab)
  have hcr : range c = range ε := Subtype.val_injective.image_injective <| by
    rw [← range_comp, ← hK, ← hc₀r]
    rfl
  refine ⟨C, D, hD, σ, c, ?_, hDs, hDc, hc₀, hci, hcr.trans hεr, ?_, fun hn => hδn ?_⟩
  · have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    exact φ.symm.toHomotopyEquiv.simplyConnectedSpace
  · rw [hσr, hK, hεr]
  · let e := (c.continuous.isClosedEmbedding hci).isEmbedding.toHomeomorph
    let q : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
      (e.symm : C(range c, Circle)).comp
        ⟨fun z => (⟨ε z, hcr.superset (mem_range_self z)⟩ : range c),
          ε.continuous.subtype_mk _⟩
    convert hn.comp_left q using 1
    refine ContinuousMap.ext fun z => congrArg ρ ?_
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨ε z, hcr.superset (mem_range_self z)⟩)).symm

end CyclicSurgery.LevelSide

end
