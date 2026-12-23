import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.Invariant
import Canon.Bridge.Proofs.CraneYetter.Invariant
import Canon.Bridge.Proofs.CraneYetter.TriangulationIndependence
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.Bridge.Proofs.StateSum.FourManifold.VertexLinks
import Canon.DouglasReutter.Statements
import Canon.Lemmas.DouglasReutter.Strictification.Delooping
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.Lemmas.Triangulation.TopSimplices
import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality

/-!
# The Crane–Yetter invariant is a state sum of Douglas and Reutter

On a delooping of a pre-modular category the state sum of Douglas and Reutter of a triangulation
is the invariant of Crane, Yetter and Kauffman of its combinatorial manifold, and the latter does
not depend on the triangulation of class `C¹`.

## Main results

* `DouglasReutter.isStateSum_eq_craneYetter_proved`
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal
open CraneYetter.Bridge (combinatorialFourManifold)
open scoped Manifold ContDiff

/- The statement is read with the arrows of a bicategory itself, as they are found in
`Canon.DouglasReutter.Statements`; the imports here would give those of its category of strict
cells, equal by definition but not in form. -/
attribute [local instance 2000] CategoryStruct.toQuiver Bicategory.toCategoryStruct

/-- The Crane–Yetter–Kauffman invariant is a state sum of Douglas and Reutter.

Route: the direct comparison of the two state sums, `Delooping.isStateSum_iff`, on the delooping
given by `exists_isRibbonDelooping` (Constructions 1.2.12 and 2.1.19, and Example 2.3.5 for its
spherical structure). Departures: the Cui invariant and Theorem 3.3.13 are not used; independence
of the triangulation is proved for the Crane–Yetter sum itself, by Whitehead's uniqueness of `C¹`
triangulations and edge starrings (`CraneYetter.Bridge.craneYetterSum_eq_of_isFundamental`), and
triangulations exist by `TriangulationB.exists_isOfClass_one`. -/
theorem isStateSum_eq_craneYetter_proved (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : TensorCat.IsPremodular k θ) :
    (∃ (B : Type 1) (_ : Bicategory.{0, 1} B) (_ : Bicategory.Strict B)
        (_ : ∀ a b : B, Preadditive (a ⟶ b)) (_ : ∀ a b : B, Linear k (a ⟶ b))
        (M : SemistrictMonoidal B) (P : M.PlanarPivotal) (S : Pivotal P),
        M.IsPrefusion k ∧ S.IsSpherical ∧ IsRibbonDelooping k θ S) ∧
      ∀ (B : Type 1) [Bicategory.{0, 1} B] [Bicategory.Strict B]
        [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
        (M : SemistrictMonoidal B) (P : M.PlanarPivotal) (S : Pivotal P)
        (h : M.IsPrefusion k), S.IsSpherical → IsRibbonDelooping k θ S →
        Nonempty (Skeleton M) ∧
          ∀ (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
            [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
            [CompactSpace W] [BoundarylessManifold (𝓡∂ 4) W]
            (o : Manifold.Orientation (𝓡∂ 4) W),
            (∃ T : TriangulationB W, T.IsOfClass (𝓡∂ 4) 1) ∧
              ∀ T : TriangulationB W, T.IsOfClass (𝓡∂ 4) 1 →
                (∃ oT : T.Orientation 4, oT.IsFundamental o) ∧
                  ∀ oT : T.Orientation 4, oT.IsFundamental o → ∀ Ω : Skeleton M,
                    (∃ z : k, IsStateSum h S Ω oT z) ∧
                      ∀ T' : TriangulationB W, T'.IsOfClass (𝓡∂ 4) 1 →
                        (∃ z' : k, CraneYetter.IsStateSum k θ W o T' z') ∧
                          ∀ z z' : k, IsStateSum h S Ω oT z →
                            CraneYetter.IsStateSum k θ W o T' z' → z = z' := by
  classical
  refine ⟨exists_isRibbonDelooping k θ hθ, fun B _ _ _ _ M P S h hS hd => ?_⟩
  have : Subsingleton B := hd.2.1
  refine ⟨nonempty_skeleton M, fun W _ _ _ _ _ _ _ o =>
    ⟨TriangulationB.exists_isOfClass_one, fun T hT => ?_⟩⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  refine ⟨hT.exists_orientation_isFundamental o hdim, fun oT hoT Ω => ?_⟩
  have : TensorCat.IsFusion k C := hθ.1
  obtain ⟨a, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨R, rfl⟩ := CraneYetter.Bridge.exists_rigidCategory
    (TensorCat.IsMultitensor.rigid (k := k) (C := C))
  have : Canon.IsFusionCategory k C := TensorCat.IsFusion.toOtherFusionCategory k C
  have : Finite (Canon.SimpleClass C) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (TensorCat.IsLocallyFinite.bijective_algebraMap_end k s.rep)
  let _ := TensorCat.toOtherRibbonCategory θ hθ.2
  have : NeZero (Canon.sphericalDim k C) := ⟨Canon.sphericalDim_ne_zero⟩
  have hfund {T : TriangulationB W} {oT : T.Orientation 4} :
      oT.IsFundamental o ↔ Manifold.IsFundamentalCycle o oT.singularChain :=
    oT.isFundamentalCycle_singularChain_iff.symm
  have hM := hT.isCombinatorialFourManifold hdim
  have hiff := fun z => Delooping.isStateSum_iff hθ.2 h hd hM hS
    (oT.natCard_cofaces_le_two (hfund.1 hoT)) Ω oT z
  refine ⟨⟨_, (hiff _).2 rfl⟩, fun T' hT' => ?_⟩
  have hM' := hT'.isCombinatorialFourManifold hdim
  obtain ⟨oT', hoT'⟩ := hT'.exists_orientation_isFundamental o hdim
  refine ⟨⟨_, CraneYetter.Bridge.isStateSum_craneYetterInvariant hM' hθ oT' (hfund.1 hoT')⟩,
    fun z z' hz hz' => ?_⟩
  obtain ⟨oT'', hoT'', rfl⟩ :=
    CraneYetter.Bridge.exists_eq_craneYetterInvariant hθ.2 hM' hz'
  rw [(hiff z).1 hz]
  let _ := Fintype.ofFinite (Canon.SimpleClass C)
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have : Nonempty (Canon.SimpleClass C) := ⟨Canon.unitClass k C⟩
  exact CraneYetter.Bridge.craneYetterSum_eq_of_isFundamental
    (Canon.isCompleteSimpleFamily_rep k) (NeZero.ne (Canon.sphericalDim k C)) hT hT' hM hM' hoT
    (hfund.2 hoT'') _

end DouglasReutter
