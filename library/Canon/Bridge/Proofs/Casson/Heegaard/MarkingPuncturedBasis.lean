/-
A free basis of a surface less a point that lifts given standard generators.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingPuncture
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# Lifting standard generators to a punctured surface

Standard generators of a closed orientable surface of positive genus lift, after a change of base
point, to a free basis of the group of the surface less a point in which the word of the surface
is the circle of a plane at that point: one such basis exists, and a homeomorphism of the surface
induces any isomorphism of its group.

## Main results

* `Bridge.representsLoop_centre`
* `Bridge.exists_puncturedBasis`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic.Quotient (mk)
open FundamentalGroup (RepresentsLoop fromPath fundamentalGroupMulEquivOfPath)
open Canon.SurfaceWord (orientableWord)

namespace Bridge

variable {S : Type} [TopologicalSpace S]

/-- A loop round the circle of a plane, tied to a base point, represents that circle. -/
theorem representsLoop_centre {φ : ℂ → S} (hφ : IsOpenEmbedding φ) {y : S} (h0 : φ 0 = y)
    {x b : ({y}ᶜ : Set S)} (w : Path x b) (ℓ : Path b b)
    (hℓ : ∀ t : I, (ℓ t : S) = φ (Circle.exp (2 * Real.pi * t))) :
    RepresentsLoop (fromPath (mk ((w.trans ℓ).trans w.symm))) (planeCircle hφ h0) := by
  have h : fromPath (mk ((w.trans ℓ).trans w.symm)) =
      fundamentalGroupMulEquivOfPath w.symm (fromPath (mk ℓ)) := by
    show mk ((w.trans ℓ).trans w.symm) = (mk w.symm).symm.trans ((mk ℓ).trans (mk w.symm))
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [h, FundamentalGroup.representsLoop_mulEquivOfPath_iff]
  exact FundamentalGroup.representsLoop_fromPath ℓ _ fun t => Subtype.ext (hℓ t).symm

/-- In positive genus, standard generators lift to a free basis of the surface less a point in
which the word of the surface represents the circle of a plane at the point. -/
theorem exists_puncturedBasis [ConnectedSpace S] (hS : Canon.IsClosedTopologicalManifold 2 S)
    (hSo : Canon.IsOrientableManifold 2 S) {g : ℕ} (hg : 0 < g) {x : S}
    {a b : Fin g → FundamentalGroup S x}
    (hab : Canon.CharacterVariety.IsStandardSurfaceGenerators a b) :
    ∃ (y : S) (φ : ℂ → S) (hφ : IsOpenEmbedding φ) (h0 : φ 0 = y) (x' : ({y}ᶜ : Set S))
      (θ : FreeGroup (Fin g × Fin 2) ≃* FundamentalGroup ({y}ᶜ : Set S) x')
      (c : Path x (x' : S)), RepresentsLoop (θ (orientableWord g)) (planeCircle hφ h0) ∧
      ∀ j, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({y}ᶜ : Set S), S)) x'
          (θ (FreeGroup.of j)) =
        fundamentalGroupMulEquivOfPath c (![a j.1, b j.1] j.2) := by
  have := hS.t2Space
  have hY := Canon.hasPlaneCharts_of_manifoldInterior_eq_univ hS.interior_eq_univ
  have := hY.locallyPathConnectedSpace
  have : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
  have := hab.nontrivial hg
  have hπ : ∀ z : S, Nontrivial (FundamentalGroup S z) := fun z =>
    (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x z)).toEquiv.symm.nontrivial
  obtain ⟨n, y, φ, x₀, b₀, θ₀, w₀, ℓ₀, hφ, h0, hb₀, hℓ₀, hθ₀⟩ :=
    Canon.CassonHeegaard.exists_centreMarking hS hSo hπ
  have hR : RepresentsLoop (θ₀ (orientableWord n)) (planeCircle hφ h0) :=
    hθ₀ ▸ representsLoop_centre hφ h0 w₀ ℓ₀ hℓ₀
  obtain ⟨hUc, hsurj⟩ := Canon.isPathConnected_compl_point_and_surjective
    (hS.interior_eq_univ ▸ mem_univ y : y ∈ Canon.manifoldInterior 2 S)
  have := isPathConnected_iff_pathConnectedSpace.1 hUc
  set val : C(({y}ᶜ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩
  set Φ : FreeGroup (Fin n × Fin 2) →* FundamentalGroup S (x₀ : S) :=
    (FundamentalGroup.map val x₀).comp θ₀.toMonoidHom with hΦ
  set A : Fin n → FundamentalGroup S (x₀ : S) := fun k => Φ (FreeGroup.of (k, 0))
  set B : Fin n → FundamentalGroup S (x₀ : S) := fun k => Φ (FreeGroup.of (k, 1))
  have hlift : (FreeGroup.lift fun p : Fin n × Fin 2 => ![A p.1, B p.1] p.2) = Φ :=
    FreeGroup.ext_hom _ _ fun ⟨k, l⟩ => by
      rw [FreeGroup.lift_apply_of]
      fin_cases l <;> rfl
  have hAB : Canon.CharacterVariety.IsStandardSurfaceGenerators A B := by
    refine ⟨?_, ?_⟩
    · rw [hlift, hΦ, MonoidHom.coe_comp]
      exact (hsurj x₀).comp θ₀.surjective
    · rw [hlift, hΦ, ← MonoidHom.comap_ker, ker_map_compl_eq_normalClosure hY hφ h0 hR]
      refine Subgroup.map_injective (f := θ₀.toMonoidHom) θ₀.injective ?_
      rw [Subgroup.map_comap_eq_self_of_surjective θ₀.surjective,
        Subgroup.map_normalClosure _ θ₀.toMonoidHom θ₀.surjective, image_singleton]
      rfl
  obtain ⟨eA, heA⟩ := hAB.exists_mulEquiv_presentedGroup
  obtain ⟨ea, hea⟩ := hab.exists_mulEquiv_presentedGroup
  obtain rfl : n = g := hAB.genus_eq hab
    (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (x₀ : S) x))
  have := hπ (x₀ : S)
  obtain ⟨f, q, hq⟩ := Canon.exists_homeomorph_inducing hS hS hSo hSo (eA.symm.trans ea)
  let K : ({y}ᶜ : Set S) ≃ₜ ({f y}ᶜ : Set S) := f.subtype fun z => by simp
  let Kc : C(({y}ᶜ : Set S), ({f y}ᶜ : Set S)) := ⟨K, K.continuous⟩
  refine ⟨f y, f ∘ φ, f.isOpenEmbedding.comp hφ, congrArg f h0, K x₀,
    θ₀.trans (MulEquiv.ofBijective (FundamentalGroup.map Kc x₀)
      (Canon.fundamentalGroup_map_bijective_of_homeomorph K x₀)), q.symm, ?_, fun j => ?_⟩
  · exact hR.map Kc
  · refine ((MulEquiv.eq_symm_apply _).2 ?_).trans (Canon.equivOfPath_symm q _).symm
    refine (congrArg _ ?_).trans ((hq (Φ (FreeGroup.of j))).trans ?_)
    · exact (Canon.fundamentalGroup_map_comp _ Kc _).symm.trans
        (Canon.fundamentalGroup_map_comp (f : C(S, S)) val (θ₀ (FreeGroup.of j)))
    · show ea (eA.symm (Φ (FreeGroup.of j))) = _
      rw [← DFunLike.congr_fun hlift (FreeGroup.of j), FreeGroup.lift_apply_of, ← heA,
        MulEquiv.symm_apply_apply, hea]

end Bridge
