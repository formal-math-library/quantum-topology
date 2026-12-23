import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.StateSum
import Canon.DouglasReutter.Delooping
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Other.Proofs.QuantumInvariant.StateSum.CraneYetter

/-!
# The state sum of Douglas and Reutter of a delooping and the invariant of Crane and Yetter

For a delooping of a pre-modular category with non-zero dimension the state sum of Douglas and
Reutter of an oriented triangulated combinatorial 4-manifold is the invariant of Crane, Yetter
and Kauffman of its ordered oriented combinatorial 4-manifold.

## Main results

* `DouglasReutter.Delooping.stateSum_eq_craneYetterInvariant`: the value of the state sum.
* `DouglasReutter.Delooping.isStateSum_iff`: the values of the state sum.
-/

universe w' w v u v₁ u₁ u₂

namespace DouglasReutter.Delooping

open CategoryTheory Bicategory SemistrictMonoidal MonoidalCategory
open CraneYetter.Bridge (combinatorialFourManifold)

variable {k : Type w'} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u₁} [Category.{v₁} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [Canon.IsFusionCategory k C]
  [Finite (Canon.SimpleClass C)] [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep]
  [TensorCat.IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (hr : TensorCat.IsRibbon θ)
  {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] {M : SemistrictMonoidal B} (h : M.IsPrefusion k)
  {P : M.PlanarPivotal} {S : Pivotal P} (hd : IsRibbonDelooping k θ S)
  {X : Type u₂} [TopologicalSpace X] {T : TriangulationB X}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)

include hd in
open Classical in
/-- The state sum of a delooping is the invariant of the combinatorial manifold. -/
theorem stateSum_eq_craneYetterInvariant (hS : S.IsSpherical)
    (hT' : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) (Ω : Skeleton M)
    (oT : T.Orientation 4) :
    letI := TensorCat.toOtherRibbonCategory θ hr
    ∀ [NeZero (Canon.sphericalDim k C)], stateSum h S hS hT' Ω oT =
      Canon.craneYetterInvariant k C (combinatorialFourManifold T hT oT) := by
  let _ := TensorCat.toOtherRibbonCategory θ hr
  intro hN
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let _ := Fintype.ofFinite (Canon.SimpleClass C)
  obtain ⟨-, hB, hi, he, hC, hD, -, F, hF, hFe, -, hadd, hsmul, hτ⟩ := hd
  have hJ : Canon.IsCompleteSimpleFamily k (fun s : Canon.SimpleClass C => s.rep) :=
    Canon.isCompleteSimpleFamily_rep k
  have hdim : Canon.StateSum.familyDimension k (fun s : Canon.SimpleClass C => s.rep) =
      Canon.sphericalDim k C :=
    Finset.sum_congr (Finset.ext fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
      fun _ _ => rfl
  have hP : Canon.sphericalDim k C = TensorCat.premodularDimAux k θ := by
    rw [TensorCat.premodularDimAux, ← finsum_comp_equiv TensorCat.otherSimpleClassEquiv,
      finsum_eq_sum_of_fintype, Canon.sphericalDim]
    refine Finset.sum_congr (Finset.ext fun _ => by simp) fun s _ => ?_
    rw [CraneYetter.Bridge.qdim_eq_ribbonScalarDim (θ := θ) fun _ => rfl]
    rfl
  refine (stateSum_eq_douglasReutterSum (fun _ => rfl) h S hi he hC hD hadd hsmul hτ hT oT _ hr
    (fun s => inferInstance) (fun a b hab => ?_) (fun W hW => ?_) (hdim.trans hP) hS hT'
    Ω).trans ?_
  · rw [← Canon.SimpleClass.mk_rep a, ← Canon.SimpleClass.mk_rep b]
    exact Canon.SimpleClass.mk_eq_mk_iff.2 hab
  · exact ⟨Canon.SimpleClass.mk W, ⟨(Canon.SimpleClass.rep_mk W).some.symm⟩⟩
  · unfold Canon.craneYetterInvariant
    convert! Canon.StateSum.douglasReutterSum_eq_craneYetterSum hJ (hdim.trans_ne hN.out) _

include hd in
/-- The values of the state sum of a delooping of a triangulated combinatorial 4-manifold are the
invariant of its combinatorial manifold. -/
theorem isStateSum_iff (hS : S.IsSpherical)
    (hT' : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) (Ω : Skeleton M)
    (oT : T.Orientation 4) (z : k) :
    letI := TensorCat.toOtherRibbonCategory θ hr
    ∀ [NeZero (Canon.sphericalDim k C)], IsStateSum h S Ω oT z ↔
      z = Canon.craneYetterInvariant k C (combinatorialFourManifold T hT oT) := by
  let _ := TensorCat.toOtherRibbonCategory θ hr
  intro _
  rw [← stateSum_eq_craneYetterInvariant hr h hd hT hS hT' Ω oT]
  exact ⟨fun ⟨_, _, hz⟩ => hz, fun hz => ⟨hS, hT', hz⟩⟩

end DouglasReutter.Delooping
