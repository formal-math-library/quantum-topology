/-
The disks over a family of surfaces as a product of the disks over its members.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.Setup
import Canon.Bridge.Proofs.InfinityCat.SiftedShapes
import Canon.Bridge.Proofs.InfinityCat.SliceProducts
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.InfinityCat.OperadicNerveSegal

/-!
# The disks over the members of a family

The fibre of the surfaces over `⟨n⟩` is the product of `n` copies of the underlying
infinity-category, by the members.  So in the disks over a family those over the identity of the
index set are the product of the disks over the members, and they are sifted when these are.

## Main definitions and results

* `FactorizationHomology.Mfld2Op.memberSlice`
* `FactorizationHomology.Mfld2Op.memberMap`
* `FactorizationHomology.Mfld2Op.nonempty_disksFibreIso`
* `FactorizationHomology.Mfld2Op.isSifted_disksFibre`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat InfinityCat.OperadicNerve
open SSet.overVertex (forget idVertex)

noncomputable section

namespace FactorizationHomology.Mfld2Op

variable {s : Bool}

/-- The disks in the underlying infinity-category of the surfaces. -/
abbrev disksPart (s : Bool) : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}).Subcomplex :=
  (Disk2Op s false).preimage (underlying (Mfld2Op.{u} s).2).ι

/-- The slice of disks over a surface in the underlying infinity-category. -/
abbrev memberSlice (M : Surface.{u} s) :
    (SSet.overVertex (Mfld2Op.vertex M)).Subcomplex :=
  (disksPart s).preimage (forget (Mfld2Op.vertex M))

/-- The member of index `i` of the families with `n` members. -/
def memberMap (s : Bool) {n : ℕ} (i : Fin n) :
    (fibre (Mfld2Op.{u} s).2 (NFin.pt n) : SSet.{u + 1}) ⟶
      (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (SSet.ι₁ ≫ memberTransformation (Surface.forget s) _ n i)
    (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans
      ((congrArg (SSet.ι₁ ≫ ·) (memberTransformation_comp_proj _ _ n i)).trans
        ((ι₁_snd_yonedaEquiv_symm _).trans (congrArg SSet.const (NFin.rho n i).tgt_eq)))))

theorem isIso_pi_lift_memberMap (n : ℕ) :
    IsIso (Pi.lift fun i : Fin n => memberMap.{u} s i) := by
  refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) (fun d z => ?_)
  · refine Subtype.ext (eq_of_memberSimplex_eq (isOver_of_mem_ofSimplex x.2)
      (isOver_of_mem_ofSimplex y.2) fun i => ?_)
    exact congrArg Subtype.val (h i)
  · obtain ⟨σ, hσ, hτ⟩ := exists_memberSimplex_eq (fun i => (z i).1)
      (fun i => isOver_of_mem_ofSimplex (z i).2)
    exact ⟨⟨σ, mem_ofSimplex_of_isOver hσ⟩, fun i => Subtype.ext (hτ i)⟩

/-- A simplex of families consists of disks exactly when its simplices of members do. -/
theorem mem_disks_iff_memberMap {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (σ : (fibre (Mfld2Op.{u} s).2 (NFin.pt n) : SSet.{u + 1}).obj m) :
    σ ∈ (((Mfld2Op.{u} s).1.fullSubcomplex_o (IsDisksVertex s)).preimage
        (fibre (Mfld2Op.{u} s).2 (NFin.pt n)).ι).obj m ↔
      ∀ i, (memberMap s i).app m σ ∈ (disksPart s).obj m := by
  have hc := (isOver_of_mem_ofSimplex σ.2).card
  refine ⟨fun h i v => fun _ => h (v.toOrderHom 0) _, fun h a j => ?_⟩
  exact h (Fin.cast (hc ⟨a⟩) j) (SimplexCategory.const ⦋0⦌ m.unop a) (0 : Fin 1)

variable (x : (Mfld2Op.{u} s).1 _⦋0⦌)

/-- The index set of a vertex is that of its family. -/
theorem proj_app_eq : (Mfld2Op.{u} s).2.app _ x = NFin.pt (family x).1 :=
  (congrArg _ (vertex_family x).symm).trans (proj_app_vertex (family x))

/-- A vertex in the fibre over its index set. -/
abbrev inFibre : (fibre (Mfld2Op.{u} s).2 (NFin.pt (family x).1) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨x, (vertex_mem_fibre_iff _ _ _).2 (proj_app_eq x)⟩

/-- The members of a vertex. -/
theorem memberMap_inFibre (i : Fin (family x).1) :
    (memberMap s i).app _ (inFibre x) = Mfld2Op.vertex ((family x).2 i) :=
  Subtype.ext (CoherentNerve.vertex_ext rfl)

/-- In the disks over a family those over the identity of the index set are the product of the
disks over the members. -/
theorem nonempty_disksFibreIso :
    Nonempty ((∏ᶜ fun i : Fin (family x).1 => (memberSlice ((family x).2 i) : SSet.{u + 1})) ≅
      (fibre (slicePart (Mfld2Op.{u} s).2 x (IsDisksVertex s))
        (idVertex ((Mfld2Op.{u} s).2.app _ x)) : SSet.{u + 1})) := by
  have := isIso_pi_lift_memberMap.{u} (s := s) (family x).1
  let G := fun i : Fin (family x).1 => memberMap.{u} s i
  let D := ((Mfld2Op.{u} s).1.fullSubcomplex_o (IsDisksVertex s)).preimage
    (fibre (Mfld2Op.{u} s).2 (NFin.pt (family x).1)).ι
  have := isIso_pi_lift_sliceProj G (inFibre x) D (fun _ => disksPart s) mem_disks_iff_memberMap
  let e : ∀ i, ((disksPart s).preimage (forget ((G i).app _ (inFibre x))) : SSet.{u + 1}) ≅
      (memberSlice ((family x).2 i) : SSet.{u + 1}) := fun i =>
    eqToIso (congrArg (fun v => ((disksPart s).preimage (forget v) : SSet.{u + 1}))
      (memberMap_inFibre x i))
  exact ⟨(Pi.mapIso e).symm ≪≫
    (asIso (Pi.lift (sliceProj G (inFibre x) D (fun _ => disksPart s)
      mem_disks_iff_memberMap))).symm ≪≫
    fibreSlicePartIso (Mfld2Op.{u} s).2 (IsDisksVertex s) (inFibre x) (proj_app_eq x)⟩

/-- If the disks over every surface are sifted, so are those over the identity of the index set of
every family. -/
theorem isSifted_disksFibre
    (hS : ∀ M : Surface.{u} s, SSet.IsSifted_o (memberSlice M : SSet.{u + 1})) :
    SSet.IsSifted_o (fibre (slicePart (Mfld2Op.{u} s).2 x (IsDisksVertex s))
      (idVertex ((Mfld2Op.{u} s).2.app _ x)) : SSet.{u + 1}) := by
  obtain ⟨e⟩ := nonempty_disksFibreIso x
  exact (SSet.IsSifted_o.pi _ fun i => hS ((family x).2 i)).of_isIso e.hom

end FactorizationHomology.Mfld2Op
