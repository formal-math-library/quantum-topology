/-
Proof that the chains on homeomorphisms act on the blob complex.
-/
import Canon.BlobComplex.Action.Statements
import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.BlobActionData
import Canon.Lemmas.FurtherProofs.BlobAction.RegionTop

/-!
# Chains on homeomorphisms act on the blob complex: proof

* `PLBlob.exists_homeoChains_action_proved`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open StatementNotions.SimplicialMonoid FurtherProofs.BlobAction
open scoped TensorProduct MonObj

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)

/-- **Chains on homeomorphisms act on the blob complex.**

Route: as in the source, the chains act strictly on an equivalent complex, and the action is
transferred (`ActionData.exists_isAction`).  The source takes the complex of topological families of
blob diagrams; here it is another one.  The blob complex is the homotopy colimit of the complexes of
the diagrams in unions of disjoint balls (`contractsBelow_regionChains`).  Modulo degenerate
diagrams the homeomorphisms inside such a region act trivially on its complex
(`push_of_mem_supportedIn`), and families of homeomorphisms do not matter up to homotopy
(`homotopy_strictModel_regionClasses`).  So the blob complex is equivalent to a strict module
(`ActionData.exists_isComparison`), which takes the place of the source's comparison with families
of diagrams. -/
theorem exists_homeoChains_action_proved :
    ∃ e : ∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        homeoChains K X X 1 ⊗ U.blobComplex C ⟶ U.blobComplex C,
      (∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary))
          (f : fixingSubgroup (PLHomeo X.carrier X.carrier)
            (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier))
          (m : ℕ) (b : (U.blobComplex C).X m),
        (e X C).f m ((HomologicalComplex.ιTensorObj (homeoChains K X X 1) (U.blobComplex C) 0 m m
            (zero_add m)).hom
          (homeoChains.single K f.1 (Manifold.apply_incl_of_fixes f.2) ⊗ₜ[K] b)) =
            HomologicalComplex.Hom.f (U.homeoAction C f) m b) ∧
      (∀ (X Z : Manifold (n + 1)) (g : Gluing X Z) (C : Set (S.Field X.boundary))
          (C' : Set (S.Field Z.boundary)) (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c'),
        Nonempty (Homotopy ((g.isCompatible_one.homeoChainsMap K ⊗ₘ U.glue g h) ≫ e Z C')
          (e X C ≫ U.glue g h))) ∧
      (∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        Nonempty (Homotopy (μ ▷ U.blobComplex C ≫ e X C)
          ((α_ _ _ _).hom ≫ _ ◁ e X C ≫ e X C))) ∧
      ∀ (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)),
        IsCoherentAction (A := .mk (homeoChains K X X 1)) (e X C) := by
  have hv (X : Manifold (n + 1)) (C : Set (S.Field X.boundary)) (f : (homeoGroup X) _⦋0⦌) :
      (show U.blobComplex C ⟶ U.blobComplex C from U.homeoAction C (homeoGroup.vertexEquiv X f)) ≫
        (regionTopIso U C).inv = (regionTopIso U C).inv ≫ (actionData U C).value f := by
    ext m x
    rfl
  choose e he hev using fun X C => (actionData U C).exists_isAction
    (HomotopyEquiv.ofIso (regionTopIso U C).symm)
    (fun f => U.homeoAction C (homeoGroup.vertexEquiv X f)) fun f => ⟨Homotopy.ofEq (hv X C f)⟩
  refine ⟨e, fun X C f m b => ?_,
    fun X Z g C C' h => ?_, fun X C => (he X C).exists_aInfinityModule.1,
    fun X C => (he X C).exists_aInfinityModule.2⟩
  · exact congr(HomologicalComplex.Hom.f $(hev X C ((homeoGroup.vertexEquiv X).symm f)) m b)
  have hC (x : S.Field X) (hx : S.bd x ∈ C) :
      ∃ z, S.Splits (.glue g (.homeo (.refl _))) z x ∧ S.bd z ∈ C' := by
    obtain ⟨_, hc', h⟩ := h _ hx
    obtain ⟨z, hz, rfl⟩ := h.exists_splits x rfl
    exact ⟨z, hz, hc'⟩
  refine (he X C).naturality (actionDataHom U g hC) (he Z C') _ ⟨Homotopy.ofEq ?_⟩
  ext m x
  rfl

end PLBlob

end
