/-
The disks over a family of manifolds as a product of the disks over its members.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomFibre
import Canon.Bridge.Proofs.InfinityCat.SliceProducts
import Canon.FactorizationHomology.Basic
import Canon.FactorizationHomology.Models.DiskEdges
import Canon.FactorizationHomology.Models.Segal
import Canon.HomologyTheories.Proofs.Model.Category

/-!
# The disks over the members of a family of manifolds

The fibre of the finite families of finitary manifolds over `⟨k⟩` is the product of `k` copies of
the underlying infinity-category, by the members.  So in the disks over a family those over the
identity of the index set are the product of the disks over the members.

## Main definitions and results

* `HomologyTheories.memberSlice`: the disks over one manifold.
* `HomologyTheories.memberMap`: the member of a given index.
* `HomologyTheories.nonempty_disksFibreIso`: the product decomposition.
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat FactorizationHomology
open SSet.overVertex (forget idVertex)

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

/-- The disks in the underlying infinity-category of the finitary manifolds. -/
abbrev disksPart (n : ℕ) : (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}).Subcomplex :=
  (DiskOp n).preimage (underlying (MfldOp.proj n)).ι

/-- The slice of disks over a manifold in the underlying infinity-category. -/
abbrev memberSlice (M : Mfld.{u} n) :
    (SSet.overVertex (IsFactorizationHomology.mfldVertex n M)).Subcomplex :=
  (disksPart n).preimage (forget (IsFactorizationHomology.mfldVertex n M))

/-- The member of index `i` of the families with `k` members. -/
def memberMap (n : ℕ) {k : ℕ} (i : Fin k) :
    (fibre (MfldOp.proj.{u} n) (NFin.pt k) : SSet.{u + 1}) ⟶
      (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (SSet.ι₁ ≫ MfldOp.memberTransformation k i)
    (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans
      ((congrArg (SSet.ι₁ ≫ ·) (MfldOp.memberTransformation_comp_proj k i)).trans
        ((ι₁_snd_yonedaEquiv_symm _).trans (congrArg SSet.const (NFin.rho k i).tgt_eq)))))

/-- A simplex over `⟨k⟩` is given by its simplices of members. -/
theorem isIso_pi_lift_memberMap (k : ℕ) :
    IsIso (Pi.lift fun i : Fin k => memberMap.{u} n i) := by
  refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) (fun d z => ?_)
  · refine Subtype.ext (MfldOp.eq_of_memberSimplex_eq (MfldOp.isOver_of_mem_ofSimplex x.2)
      (MfldOp.isOver_of_mem_ofSimplex y.2) fun i => ?_)
    exact congrArg Subtype.val (h i)
  · obtain ⟨σ, hσ, hτ⟩ := MfldOp.exists_memberSimplex_eq (fun i => (z i).1)
      (fun i => MfldOp.isOver_of_mem_ofSimplex (z i).2)
    exact ⟨⟨σ, MfldOp.mem_ofSimplex_of_isOver hσ⟩, fun i => Subtype.ext (hτ i)⟩

/-- A simplex of families consists of disks exactly when its simplices of members do. -/
theorem mem_disks_iff_memberMap {k : ℕ} {m : SimplexCategoryᵒᵖ}
    (σ : (fibre (MfldOp.proj.{u} n) (NFin.pt k) : SSet.{u + 1}).obj m) :
    σ ∈ (((MfldOp.{u} n).fullSubcomplex_o (IsDiskVertex n)).preimage
        (fibre (MfldOp.proj.{u} n) (NFin.pt k)).ι).obj m ↔
      ∀ i, (memberMap n i).app m σ ∈ (disksPart n).obj m := by
  have hc := (MfldOp.isOver_of_mem_ofSimplex σ.2).card
  refine ⟨fun h i v => fun _ => h (v.toOrderHom 0) _, fun h a j => ?_⟩
  exact h (Fin.cast (hc ⟨a⟩) j) (SimplexCategory.const ⦋0⦌ m.unop a) (0 : Fin 1)

variable (x : (MfldOp.{u} n) _⦋0⦌)

/-- A vertex in the fibre over its index set. -/
abbrev inFibre :
    (fibre (MfldOp.proj.{u} n) (NFin.pt (MfldOp.family x).1) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨x, (vertex_mem_fibre_iff _ _ _).2 (MfldOp.proj_app_vertex x)⟩

/-- The members of a vertex. -/
theorem memberMap_inFibre (i : Fin (MfldOp.family x).1) :
    (memberMap n i).app _ (inFibre x) =
      IsFactorizationHomology.mfldVertex n ((MfldOp.family x).2 i) :=
  Subtype.ext (SSet.coneSlice.vertex_ext rfl)

/-- In the disks over a family those over the identity of the index set are the product of the
disks over the members. -/
theorem nonempty_disksFibreIso :
    Nonempty ((∏ᶜ fun i : Fin (MfldOp.family x).1 =>
        (memberSlice ((MfldOp.family x).2 i) : SSet.{u + 1})) ≅
      (fibre (slicePart (MfldOp.proj.{u} n) x (IsDiskVertex n))
        (idVertex ((MfldOp.proj.{u} n).app _ x)) : SSet.{u + 1})) := by
  have := isIso_pi_lift_memberMap.{u} (n := n) (MfldOp.family x).1
  let G := fun i : Fin (MfldOp.family x).1 => memberMap.{u} n i
  let D := ((MfldOp.{u} n).fullSubcomplex_o (IsDiskVertex n)).preimage
    (fibre (MfldOp.proj.{u} n) (NFin.pt (MfldOp.family x).1)).ι
  have := isIso_pi_lift_sliceProj G (inFibre x) D (fun _ => disksPart n) mem_disks_iff_memberMap
  let e : ∀ i, ((disksPart n).preimage (forget ((G i).app _ (inFibre x))) : SSet.{u + 1}) ≅
      (memberSlice ((MfldOp.family x).2 i) : SSet.{u + 1}) := fun i =>
    eqToIso (congrArg (fun v => ((disksPart n).preimage (forget v) : SSet.{u + 1}))
      (memberMap_inFibre x i))
  exact ⟨(Pi.mapIso e).symm ≪≫
    (asIso (Pi.lift (sliceProj G (inFibre x) D (fun _ => disksPart n)
      mem_disks_iff_memberMap))).symm ≪≫
    fibreSlicePartIso (MfldOp.proj n) (IsDiskVertex n) (inFibre x) (MfldOp.proj_app_vertex x)⟩

end HomologyTheories
