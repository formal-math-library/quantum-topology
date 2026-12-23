/-
Two markings at one base point differ by an automorphism that keeps the word of the surface.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingGenerators
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingSlide

/-!
# Comparison of markings

An isotopy of the Heegaard surface carries the centre of the disc of one marking to that of the
other. It preserves the sense, so it carries the boundary loop to one homotopic to the other in
the complement of the centre; hence the two bases, seen in the surface, differ by an automorphism
of the free group that fixes the product of the commutators and a conjugation.

## Main results

* `Bridge.exists_relatorEquiv_of_isMarking`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff ComplexConjugate unitInterval
open FundamentalGroup (RepresentsLoop fundamentalGroupMulEquivOfPath fromPath)
open Casson.IsCassonOrientation (puncturedSurface IsMarking)

namespace Bridge

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {g : ℕ}
  [T2Space M] {x₀ : M} {hx₀ : x₀ ∈ H₁ ∩ H₂} {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}
  {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ} {hψ' : x₀ ∈ puncturedSurface H₁ H₂ ψ'}
  {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))} {ℓ' : C(Circle, ↥(puncturedSurface H₁ H₂ ψ'))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
  {c' : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ') ⟨x₀, hψ'⟩)}
  {x₁ x₁' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
  {x₂ x₂' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)}

/-- Two markings at one base point differ in the group of the surface by an automorphism of the
free group that fixes the word of the surface, followed by a conjugation. -/
theorem exists_relatorEquiv_of_isMarking (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    (hm' : IsMarking o H₁ H₂ x₀ hx₀ ψ' hψ' ℓ' c' x₁' x₂') :
    ∃ (s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2))
      (a : FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩),
      s (Canon.SurfaceWord.orientableWord g) = Canon.SurfaceWord.orientableWord g ∧
      ∀ j, FundamentalGroup.map
          (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
            C(↥(puncturedSurface H₁ H₂ ψ'), ↥(H₁ ∩ H₂))) ⟨x₀, hψ'⟩ (c' ((pairIdx g).symm j)) =
        a * FreeGroup.lift (fun k => FundamentalGroup.map
          (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
            C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩ (c ((pairIdx g).symm k)))
          (s (FreeGroup.of j)) * a⁻¹ := by
  have := hs.connectedSpace
  have hs' : Canon.IsHeegaardSplitting g H₁ H₂ := isHeegaardSplitting_iff_other.1 hs
  have hr := hm.representsLoop_commutatorWord
  have hr' := hm'.representsLoop_commutatorWord
  obtain ⟨hd, hℓ, -, -⟩ := hm
  obtain ⟨hd', hℓ', -, -⟩ := hm'
  have h := isSideChart_of_isDiscChart hd
  have h' := isSideChart_of_isDiscChart hd'
  set y := boundaryPlane h 0
  set x1 := puncturedToCompl h ⟨x₀, hψ⟩
  set x1' := puncturedToCompl h' ⟨x₀, hψ'⟩
  obtain ⟨x2, S, τ, hS, -, hS'⟩ := exists_slide hs' h' h (y := boundaryPlane h' 0) (y' := y)
    (by simp [boundaryPlane]) (by simp [y, boundaryPlane]) rfl rfl x1'
  set θ' := (complEquiv h' c').trans S
  have hu : RepresentsLoop (θ' (Canon.SurfaceWord.orientableWord g))
      (planeCircle (isOpenEmbedding_boundaryPlane h) rfl) :=
    hS' _ ((complEquiv_orientableWord h' c').symm ▸
      (representsLoop_puncturedToCompl_iff h' hs' ℓ' hℓ').2 hr')
  have := (pathConnectedSpace_compl hs' o y).1
  let q : Path x1 x2 := PathConnectedSpace.somePath _ _
  set E := fundamentalGroupMulEquivOfPath q
  have hv : RepresentsLoop (E.symm (θ' (Canon.SurfaceWord.orientableWord g)))
      (planeCircle (isOpenEmbedding_boundaryPlane h) rfl) :=
    (FundamentalGroup.representsLoop_mulEquivOfPath_iff q).1
      (by rw [MulEquiv.apply_symm_apply]; exact hu)
  have hw : RepresentsLoop (complEquiv h c (Canon.SurfaceWord.orientableWord g))
      (planeCircle (isOpenEmbedding_boundaryPlane h) rfl) := by
    rw [complEquiv_orientableWord]
    exact (representsLoop_puncturedToCompl_iff h hs' ℓ hℓ).2 hr
  obtain ⟨b, hb⟩ := isConj_iff.1 (hv.isConj hw)
  set s := ((θ'.trans E.symm).trans (MulAut.conj b)).trans (complEquiv h c).symm
  have hs_apply : ∀ z, complEquiv h c (s z) = b * E.symm (θ' z) * b⁻¹ := fun z =>
    ((complEquiv h c).apply_symm_apply _).trans (MulAut.conj_apply b _)
  set ι : C(({y}ᶜ : Set ↥(H₁ ∩ H₂)), ↥(H₁ ∩ H₂)) := ⟨Subtype.val, continuous_subtype_val⟩
  set J : C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂)) :=
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
  set J' : C(↥(puncturedSurface H₁ H₂ ψ'), ↥(H₁ ∩ H₂)) :=
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
  set Y : Fin g × Fin 2 → FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩ :=
    fun k => FundamentalGroup.map J ⟨x₀, hψ⟩ (c ((pairIdx g).symm k))
  have hI : ∀ z, FundamentalGroup.map ι x1 (complEquiv h c z) = FreeGroup.lift Y z :=
    DFunLike.congr_fun (FreeGroup.ext_hom
      ((FundamentalGroup.map ι x1).comp (complEquiv h c).toMonoidHom) (FreeGroup.lift Y) fun k => by
        refine Eq.trans ?_ (FreeGroup.lift_apply_of (f := Y)).symm
        show FundamentalGroup.map ι x1 (complEquiv h c (FreeGroup.of k)) = _
        rw [complEquiv_of]
        exact (Canon.fundamentalGroup_map_comp ι (puncturedToCompl h) _).symm)
  -- the track of the base point, closed up
  let L : Path (⟨x₀, hx₀⟩ : ↥(H₁ ∩ H₂)) ⟨x₀, hx₀⟩ := τ.trans (q.map ι.continuous).symm
  set t₀ : FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩ := fromPath ⟦L⟧
  let β : FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩ := FundamentalGroup.map ι x1 b
  refine ⟨s, (β * t₀)⁻¹, ?_, fun j => ?_⟩
  · exact (MulEquiv.symm_apply_eq _).2 ((MulAut.conj_apply b _).trans hb)
  have key : FreeGroup.lift Y (s (FreeGroup.of j)) = β *
      (t₀ * FundamentalGroup.map J' ⟨x₀, hψ'⟩ (c' ((pairIdx g).symm j)) * t₀⁻¹) * β⁻¹ := by
    rw [← hI, hs_apply, map_mul, map_mul, map_inv]
    congr 2
    refine Eq.trans ?_ (Canon.equivOfPath_loop L _)
    refine Eq.trans ?_ (Canon.equivOfPath_trans τ _ _).symm
    refine Eq.trans ?_ (Canon.equivOfPath_symm (q.map ι.continuous) _).symm
    refine (MulEquiv.eq_symm_apply _).2 ?_
    refine (Canon.map_equivOfPath ι q _).symm.trans ?_
    rw [MulEquiv.apply_symm_apply]
    refine (hS _).trans (congrArg (fundamentalGroupMulEquivOfPath τ) ?_)
    refine (congrArg _ (complEquiv_of h' c' j)).trans ?_
    exact (Canon.fundamentalGroup_map_comp _ (puncturedToCompl h') _).symm
  change _ = _ * FreeGroup.lift Y (s (FreeGroup.of j)) * _
  rw [key]
  group
  rfl

end Bridge
