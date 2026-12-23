/-
Families of open disks are cofinal in the families of disks over a family of manifolds.
-/
import Canon.Bridge.Proofs.InfinityCat.SliceCoCartesian
import Canon.HomologyTheories.Proofs.Model.DisjointUnion
import Canon.HomologyTheories.Proofs.Monoidal.FamilyDiscs
import Canon.HomologyTheories.Proofs.Monoidal.OperadicMonoidal
import Canon.HomologyTheories.Proofs.Monoidal.PushDiscs
import Canon.Lemmas.InfinityCat.OperadicNerveKan
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Cofinal families of open disks

In the operadic nerve of finitary manifolds every map of pointed finite sets lifts at a family of
disks to a coCartesian edge that ends at a family of disks, so in the disks over a family those
over the identity of its index set are right anodyne.  Hence an ordered set of families of open
disks in the members of a family is a cofinal diagram as soon as the open disks are cofinal in
the disks over each member and the ordered set is cofinal in the product of their ordered sets.

See more: Lurie, *Higher algebra*, the proof of Theorem 5.5.2.5.

## Main definitions and results

* `HomologyTheories.IsDiskFamilyVertex`
* `HomologyTheories.rightAnodyne_fibre_diskFamilySlice`
* `HomologyTheories.discsChainsMap`
* `HomologyTheories.isCofinalDiagram_discsFamilyDiagram`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat InfinityCat.OperadicNerve
open SSet.overVertex (idVertex)

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

/-- The vertices of the families of disjoint unions of disks in the operadic nerve of finitary
manifolds. -/
abbrev IsDiskFamilyVertex (n : ℕ) :
    (OperadicNerve (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}) _⦋0⦌ → Prop :=
  OperadPart.IsPartVertex MfldCat.IsDiskUnion

/-- A map of pointed finite sets has, at a family of disks, a coCartesian lift that ends at a
family of disks. -/
theorem exists_diskFamily_lift
    (v : (OperadicNerve (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}) _⦋0⦌)
    (f : NFin.{u + 1} _⦋1⦌)
    (hf : NFin.δ 1 f = (proj (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}).app _ v)
    (hv : IsDiskFamilyVertex n v) :
    ∃ e : (OperadicNerve (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}) _⦋1⦌,
      (OperadicNerve (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}).δ 1 e = v ∧
      (proj (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}).app _ e = f ∧
      IsCoCartesianEdge (proj (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}) e ∧
        IsDiskFamilyVertex n
          ((OperadicNerve (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}).δ 0 e) := by
  have hf' : NFin.δ 1 f = NFin.pt (family v).1 := by
    rw [hf]
    exact (congrArg _ (vertex_family v).symm).trans (proj_app_vertex (family v))
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  obtain ⟨Y, e, hY, he, hcc⟩ := exists_isCoCartesianEdge_edge (MfldCat.forget.{u} n)
    MfldCat.continuous_comp.{u} MfldCat.IsDiskUnion
    (MfldCat.exists_empty.{u} n)
    (fun A B hA hB => MfldCat.exists_sum_of_isDiskUnion A B hA hB) (family v) hv α
  refine ⟨edge e, (δ_one_edge e).trans (vertex_family v), (proj_app_edge e).trans (by rw [he]),
    hcc, ?_⟩
  rw [δ_zero_edge]
  exact fun i => hY i

/-- The structure map of the operadic nerve of finitary manifolds is a coCartesian fibration. -/
theorem isCoCartesianFibration_proj_mfldCat (n : ℕ) :
    IsCoCartesianFibration (proj (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}) :=
  isCoCartesianFibration_proj _ _
    (let ⟨S, _, he, hu⟩ := MfldCat.exists_empty.{u} n; ⟨S, he, hu⟩)
    fun A B => MfldCat.exists_sum A B

/-- In the disks over a family of manifolds those over the identity of its index set are right
anodyne. -/
theorem rightAnodyne_fibre_diskFamilySlice
    (x : (OperadicNerve (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}) _⦋0⦌) :
    SSet.rightAnodyne (fibre
      (slicePart (proj (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}) x
        (IsDiskFamilyVertex n))
      (idVertex ((proj (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}).app _ x))).ι :=
  have := OperadicNerve.quasicategory (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u}
  rightAnodyne_fibre_slicePart (x := x) (isCoCartesianFibration_proj_mfldCat n)
    (fun v => isCoCartesianEdge_σ_zero (isCoCartesianFibration_proj_mfldCat n).1 v)
    exists_diskFamily_lift

/-- The open disks of a manifold, as disks over it in the operadic nerve of finitary
manifolds. -/
def discsChainsMap (M : MfldCat.{u} n) :
    nerve (DiscOpens M) ⟶
      (OperadPart.memberSlice (U := MfldCat.forget.{u} n) (hC := MfldCat.continuous_comp.{u})
        MfldCat.IsDiskUnion M : SSet.{u + 1}) :=
  OperadPart.chainsMap (fun _ _ f => MfldCat.injective_forget_map f) MfldCat.IsDiskUnion
    (discsFunctor M ⋙ MfldCat.ofMfld n) fun V => exists_homeomorph_discMfld V

/-- Ordered families of open disks in the members of a family form a cofinal diagram when the
open disks are cofinal in the disks over each member and the ordered set is cofinal in the product
of the ordered sets of the open disks of the members. -/
theorem isCofinalDiagram_discsFamilyDiagram
    (X : Fam (MfldCat.forget.{u} n) MfldCat.continuous_comp.{u})
    (hd : ∀ i, SSet.IsCofinal (discsChainsMap (X.2 i)))
    {T : Type (u + 1)} [Preorder T] (φ : ∀ i, T →o DiscOpens (X.2 i))
    (hφ : SSet.IsCofinal (Pi.lift fun i => CategoryTheory.nerveMap (φ i).monotone.functor)) :
    IsCofinalDiagram (IsDiskFamilyVertex n) (discsFamilyDiagram X φ) :=
  ⟨fun t i => exists_homeomorph_discMfld (φ i t),
    OperadPart.familyChainsMap (fun _ _ f => MfldCat.injective_forget_map f) MfldCat.IsDiskUnion
      (fun i => discsDiagram (X.2 i) (φ i)) (fun i t => exists_homeomorph_discMfld (φ i t)),
    OperadPart.isCofinal_familyChainsMap_reindex (fun _ _ f => MfldCat.injective_forget_map f)
      MfldCat.IsDiskUnion (fun i => discsFunctor (X.2 i) ⋙ MfldCat.ofMfld n)
      (fun _ V => exists_homeomorph_discMfld V) φ (rightAnodyne_fibre_diskFamilySlice _) hd hφ,
    fun _ _ => rfl⟩

end HomologyTheories
