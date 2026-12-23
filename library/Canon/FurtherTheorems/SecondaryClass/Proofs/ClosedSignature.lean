/-
Meyer's signature of a capped surface in a marking of the piece.
-/
import Canon.Casson.Morita.Proofs.Core.CappedSurface
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.CappingModel
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.TwistSign
import Canon.Lemmas.Surface.Proofs.PieceIntersectionForm
import Canon.FurtherTheorems.CassonCore.Proofs.SignatureBridge

/-!
# Meyer's signature of a capped surface

Let a disc be glued to a surface with one boundary circle, whose mapping classes are marked by the
stabiliser of the surface word.  Meyer's signature of the closed surface is, on extended classes,
that of the automorphisms times the power by which the left boundary twist conjugates: both signs
are that of the intersection form in the marking.

## Main results

* `StableMappingClass.homologySignature_extension`: the signature.
-/

open Set Topology Function AlgebraicTopology
open CategoryTheory hiding Aut
open FiniteTypeFoundations.MoritaCore
open FundamentalGroup (circleLoop fromPath)
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type} [TopologicalSpace S'] [T2Space S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) S'} {e : S → S'} {g : ℕ}

/-- **Meyer's signature after gluing a disc.** -/
theorem homologySignature_extension (hS : Surface.IsOfType S g 1 0)
    (hS' : Surface.IsOfType S' g 0 0) (hg : 2 ≤ g) (hge : IsGluingOn o o' e 0 1)
    {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S')} (hφ : IsExtensionHom o o' e φ)
    {c : C(Circle, S)} (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
    (hx : c 1 ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
    (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (hE : ∀ φ, (E φ : MulAut _) = markedAction hx μ φ)
    {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) {ε : ℤˣ}
    (hεt : markedAction hx μ t = MulAut.conj (surfaceRelator g ^ (ε : ℤ)))
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S'))} (hb : Surface.IsSymplecticBasis o' b)
    (α β : Surface.Mod o (∅ : Set S)) :
    Surface.HomeoMod.homologySignature o' b
      (Surface.Mod.toHomeoMod o' ∅ (φ α), Surface.Mod.toHomeoMod o' ∅ (φ β)) =
        (ε : ℤ) * sigma (E α) (E β) := by
  have := hS'.compactSpace
  have := hS'.connectedSpace
  have := hS'.pathConnectedSpace
  have := hS.pathConnectedSpace
  let ι : C(S, S') := ⟨e, hge.1.continuous⟩
  let η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S' (e (c 1)) :=
    (FundamentalGroup.map ι (c 1)).comp μ.symm.toMonoidHom
  obtain ⟨μ₀, hμ₀⟩ := exists_closedMarking hS hge hci hcr μ hμ
  have hη : Surjective η := fun y => by
    obtain ⟨z, hz⟩ := PresentedGroup.mk_surjective _ (μ₀ y)
    refine ⟨z, μ₀.injective ((hμ₀ _).trans ?_)⟩
    rw [← hz]
    exact congrArg _ (μ.apply_symm_apply z)
  have hind : ∀ α : wordStabilizer g, ∃ f : Surface.diffeoGroup o' (∅ : Set S'),
      (φ.comp E.symm.toMonoidHom) α = QuotientGroup.mk f ∧
        (f : S' ≃ₜ S').Induces η (α : Aut g) := fun α => by
    obtain ⟨k, hk⟩ := exists_mem_nearFixing_mk_eq (E.symm α)
    refine ⟨_, (congrArg φ hk.symm).trans (hφ.apply_mk hge.2.1 hge.1.injective hge.preserves k),
      Homeomorph.Induces.push (k := ι) (f := (k : S ≃ₜ S))
        (fun p => extendMap_apply hge.1.injective (k : S ≃ₜ S) p)
        ⟨(Path.refl (c 1)).cast ((nearFixing_le k.2).1.2 _ hx) rfl, fun z => ?_⟩⟩
    rw [← mapOfEq_eq_cast_refl ((k : S ≃ₜ S) : C(S, S)) ((nearFixing_le k.2).1.2 _ hx)]
    refine μ.symm_apply_eq.2 ((DFunLike.congr_fun ((congrArg Subtype.val
      (E.apply_symm_apply α)).symm.trans (hE _)) z).trans ?_)
    rw [← hk]
    refine (congrArg _ (μ.apply_symm_apply z).symm).trans
      (markedAction_mk_apply hx μ ⟨k, nearFixing_le k.2⟩ _)
  obtain ⟨c₀, -, hsig, hform⟩ := FurtherTheorems.CassonCore.exists_homologySignature_eq
    (by omega) hη hind hb
  suffices h : (ε : ℤ) = c₀ by
    rw [h, ← hsig]
    simp
  -- both signs are that of the intersection form in the marking
  obtain ⟨Q, hQ, -, k₀, hk₀, hQg⟩ := hS.exists_isHomologyIntersectionForm_of_boundaryWord o c hci
    hcr rfl μ (by simpa using hμ)
  rw [leftTwist_eq_intersection hS hg hci hcr hx μ hμ ht hεt hQ hk₀ (form_frameVec μ hQg)]
  obtain ⟨Q', hQ', -⟩ := id hb
  have : ContractibleSpace ↥(closure (range e)ᶜ) := by
    obtain ⟨ψ⟩ := hge.isOfType.nonempty_homeomorph_closedBall
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      (Metric.nonempty_closedBall.2 zero_le_one)
    exact ψ.contractibleSpace
  obtain ⟨x₀, hx₀⟩ := ((𝓡∂ 2).dense_interior (M := S)).nonempty
  have hD := apply_mem_closure_compl_iff (e := e) hge.1
  have hmap : ∀ z, ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι) (frameVec μ (cl z)) =
      Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (e (c 1)) (Additive.ofMul (η z)) :=
    fun z => by
      rw [frameVec_cl]
      exact Hurewicz.loopClass_map _ ι (c 1) _
  obtain ⟨L, hL⟩ := FurtherTheorems.CassonCore.exists_classEquiv hη b
  have h := Surface.intersectionForm_push (e := ι) hge.1.injective hge.2.1 hge.preserves
    (D := closure (range e)ᶜ) (fun p hp => (hD p).2 hp) hx₀
    (fun h => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hx₀, (hD x₀).1 h⟩)
    ((injective_iff_map_eq_zero _).2 fun y hy => by
      obtain ⟨q, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (c 1) y
      obtain ⟨z, hz⟩ := μ.symm.surjective q.toMul
      have hq : Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (c 1) q =
          frameVec μ (cl z) := by
        rw [frameVec_cl, frameClass, hz, ofMul_toMul]
      rw [hq] at hy ⊢
      rw [← hL, ← hmap, hy, map_zero, map_zero]) hQ hQ'
    (frameVec μ (cl (FreeGroup.of (.inl ⟨0, by omega⟩))))
    (frameVec μ (cl (FreeGroup.of (.inr ⟨0, by omega⟩))))
  rw [hmap, hmap, hform Q' hQ', form_frameVec μ hQg] at h
  simpa [cl_of] using h.symm

end StableMappingClass
