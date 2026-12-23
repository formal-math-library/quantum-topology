/-
Ordered families of open disks in the members of a family of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.DiscFinal
import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.SmallSlices
import Canon.Bridge.Proofs.InfinityCat.FamilyFunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.VertexSlices

/-!
# Families of open disks in the members of a family of surfaces

An ordered set with a monotone map to the open disks of every member of a family of surfaces
indexes families of disks over the family.  The map of its nerve to the disks over the family is
cofinal when the map to the product of the nerves of the open disks of the members is.

## Main definitions and results

* `FactorizationHomology.Mfld2Op.discsFamilyFunctor`
* `FactorizationHomology.Mfld2Op.discsFamilyNerve`
* `FactorizationHomology.Mfld2Op.discsFamilyMap`
* `FactorizationHomology.Mfld2Op.isCofinal_discsFamilyMap`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat InfinityCat.OperadicNerve
open SSet.overVertex (forget mapTo)

noncomputable section

namespace InfinityCat

variable {I : Type} {Y : SSet.{u}} {Z : I → SSet.{u}} (G : ∀ i, Y ⟶ Z i) {y : Y _⦋0⦌}
  {D : Y.Subcomplex} (E : ∀ i, (Z i).Subcomplex)
  (hDE : ∀ {m : SimplexCategoryᵒᵖ} (σ : Y.obj m),
    σ ∈ D.obj m ↔ ∀ i, (G i).app m σ ∈ (E i).obj m)

/-- Maps to a part of a slice given by the same simplices are equal. -/
theorem slicePart_hom_ext {A B : SSet.{u}} {y : B _⦋0⦌} {D : B.Subcomplex}
    {χ χ' : A ⟶ (D.preimage (forget y) : SSet.{u})}
    (h : ∀ (m : SimplexCategoryᵒᵖ) (a : A.obj m), (χ.app m a).1.1 = (χ'.app m a).1.1) :
    χ = χ' :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ Subtype.ext (Subtype.ext (h m a))

/-- A map into the part of a slice in a product is cofinal when the map into the product of the
parts of the slices with the same coordinates is. -/
theorem isCofinal_of_sliceProj [Finite I] [IsIso (Pi.lift (sliceProj G y D E hDE))]
    {A : SSet.{u}} (χ : A ⟶ (D.preimage (forget y) : SSet.{u}))
    (v : ∀ i, (Z i) _⦋0⦌) (hv : ∀ i, (G i).app _ y = v i)
    (d : ∀ i, A ⟶ ((E i).preimage (forget (v i)) : SSet.{u}))
    (hd : ∀ i (m : SimplexCategoryᵒᵖ) (a : A.obj m),
      (G i).app (op ⦋m.unop.len + 1⦌) (χ.app m a).1.1 = ((d i).app m a).1.1)
    (hc : SSet.IsCofinal (Pi.lift d)) : SSet.IsCofinal χ := by
  obtain rfl : v = fun i => (G i).app _ y := funext fun i => (hv i).symm
  have h : χ ≫ Pi.lift (sliceProj G y D E hDE) = Pi.lift d := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    exact slicePart_hom_ext (hd i)
  have := hc.comp (SSet.isCofinal_of_rightAnodyne
    (SSet.rightAnodyne.of_isIso (inv (Pi.lift (sliceProj G y D E hDE)))))
  rw [← h] at this
  simpa using this

end InfinityCat

namespace FactorizationHomology.Mfld2Op

variable {s : Bool} (X : Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s))
  {T : Type (u + 1)} [Preorder T] (φ : ∀ i, T →o DiscOpens (X.2 i))

/-- The diagrams of the members of families of open disks. -/
abbrev discsDiagram (i : Fin X.1) : WithTop T ⥤ Surface.{u} s :=
  (φ i).monotone.withTop_map.functor ⋙ discsFunctor (X.2 i)

/-- Families of open disks followed by the family itself, as a diagram of families. -/
def discsFamilyFunctor :
    WithTop T ⥤ Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) :=
  memberwiseFunctor injective_map_forget (discsDiagram X φ)

/-- Families of open disks followed by the family itself, in the surfaces. -/
def discsFamilyNerve : nerve (WithTop T) ⟶ (Mfld2Op.{u} s).1 :=
  memberwiseNerve injective_map_forget (discsDiagram X φ)

theorem discsFamilyNerve_top :
    (discsFamilyNerve X φ).app (op ⦋0⦌) (ComposableArrows.mk₀ ⊤) = OperadicNerve.vertex X :=
  memberwiseNerve_app_mk₀ _ _ _

/-- Families of open disks lie over the identity of the index set. -/
def discsFamilyFibre :
    nerve (WithTop T) ⟶ (fibre (Mfld2Op.{u} s).2 (NFin.pt X.1) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (discsFamilyNerve X φ)
    (range_le_fibre _ _ _ (memberwiseNerve_comp_proj _ _))

/-- The members of families of open disks are open disks of the members. -/
theorem discsFamilyFibre_memberMap (i : Fin X.1) :
    discsFamilyFibre X φ ≫ memberMap s i =
      nerveMap (φ i).monotone.withTop_map.functor ≫ discsNerve (X.2 i) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun c ↦
    Subtype.ext (memberSimplex_memberwiseNerve _ _ i c _)

/-- A family of surfaces in the fibre over its index set. -/
abbrev familyInFibre : (fibre (Mfld2Op.{u} s).2 (NFin.pt X.1) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨OperadicNerve.vertex X, (vertex_mem_fibre_iff _ _ _).2 (proj_app_vertex X)⟩

theorem discsFamilyFibre_top :
    (discsFamilyFibre X φ).app (op ⦋0⦌) (ComposableArrows.mk₀ ⊤) = familyInFibre X :=
  Subtype.ext (discsFamilyNerve_top X φ)

/-- The members of a family in the fibre over its index set. -/
theorem memberMap_familyInFibre (i : Fin X.1) :
    (memberMap s i).app _ (familyInFibre X) = Mfld2Op.vertex (X.2 i) :=
  Subtype.ext (CoherentNerve.vertex_ext rfl)

/-- A chain continued by the greatest element under the extension of a monotone map. -/
theorem nerveMap_withTop_app_topChain (i : Fin X.1) {m : SimplexCategoryᵒᵖ}
    (t : (nerve T).obj m) :
    (nerveMap (φ i).monotone.withTop_map.functor).app (op ⦋m.unop.len + 1⦌) (SSet.topChain t) =
      SSet.topChain ((nerveMap (φ i).monotone.functor).app m t) := by
  refine SSet.preorderChain_ext fun j ↦ ?_
  show WithTop.map (φ i) ((SSet.topChain t).obj j) = _
  induction j using Fin.lastCases with
  | last =>
    exact (congrArg (WithTop.map (φ i)) (SSet.topChain_obj_last t)).trans
      (SSet.topChain_obj_last _).symm
  | cast j =>
    exact (congrArg (WithTop.map (φ i)) (SSet.topChain_obj_castSucc t j)).trans
      (SSet.topChain_obj_castSucc ((nerveMap (φ i).monotone.functor).app m t) j).symm

/-- The members of a family of open disks continued by the family. -/
theorem mapTo_memberMap_discsFamily (i : Fin X.1) {m : SimplexCategoryᵒᵖ}
    (t : (nerve T).obj m) :
    (memberMap s i).app (op ⦋m.unop.len + 1⦌)
        ((discsFamilyFibre X φ).app (op ⦋m.unop.len + 1⦌) (SSet.topChain t)) =
      ((discsMap (X.2 i)).app m ((nerveMap (φ i).monotone.functor).app m t)).1.1 := by
  rw [discsMap_app_val]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (discsFamilyFibre_memberMap X φ i)
    (op ⦋m.unop.len + 1⦌)) (SSet.topChain t)
  refine Eq.trans ?_ (h.trans ?_)
  · exact (CategoryTheory.comp_apply _ _ _).symm
  refine (CategoryTheory.comp_apply _ _ _).trans ?_
  exact congrArg ((discsNerve (X.2 i)).app _) (nerveMap_withTop_app_topChain X φ i t)

/-- The part of the fibre over the index set on the families of disks. -/
abbrev disksFibrePart (n : ℕ) : (fibre (Mfld2Op.{u} s).2 (NFin.pt n) : SSet.{u + 1}).Subcomplex :=
  ((Mfld2Op.{u} s).1.fullSubcomplex_o (IsDisksVertex s)).preimage
    (fibre (Mfld2Op.{u} s).2 (NFin.pt n)).ι

/-- Families of open disks in the disks over the family in its fibre. -/
def discsFamilyFibreMap :
    nerve T ⟶ ((disksFibrePart X.1).preimage (forget (familyInFibre X)) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (SSet.overVertex.ofTopChains _ (discsFamilyFibre_top X φ)) (by
    rintro m - ⟨t, rfl⟩
    refine (mem_disks_iff_memberMap _).2 fun i ↦ ?_
    refine (congrArg (· ∈ (disksPart s).obj m) ?_).mpr
      ((discsMap (X.2 i)).app m ((nerveMap (φ i).monotone.functor).app m t)).2
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.overVertex.mapTo_forget
      (memberMap s i) (familyInFibre X)) m) _).symm.trans ?_
    exact congrArg ((underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}).map
      (SSet.overVertex.initialFace m.unop).op) (mapTo_memberMap_discsFamily X φ i t))

/-- Families of open disks in the disks over the family. -/
def discsFamilyMap : nerve T ⟶
    (Canon.RelativeExtension.slice (IsDisksVertex s) (OperadicNerve.vertex X) : SSet.{u + 1}) :=
  discsFamilyFibreMap X φ ≫ fibreSliceIncl (Mfld2Op.{u} s).2 (IsDisksVertex s) (familyInFibre X)

/-- Families of open disks are cofinal in the disks over the family when they are cofinal in the
product of the open disks of the members. -/
theorem isCofinal_discsFamilyMap
    (hφ : SSet.IsCofinal (Pi.lift fun i ↦ nerveMap (φ i).monotone.functor)) :
    SSet.IsCofinal (discsFamilyMap X φ) := by
  have := isIso_pi_lift_memberMap.{u} (s := s) X.1
  have := isIso_pi_lift_sliceProj (fun i : Fin X.1 => memberMap.{u} s i) (familyInFibre X) _
    (fun _ => disksPart s) mem_disks_iff_memberMap
  have hc : SSet.IsCofinal (discsFamilyFibreMap X φ) := by
    refine isCofinal_of_sliceProj (fun i : Fin X.1 => memberMap.{u} s i)
      (fun _ => disksPart s) mem_disks_iff_memberMap _ (fun i => Mfld2Op.vertex (X.2 i))
      (memberMap_familyInFibre X) (fun i => nerveMap (φ i).monotone.functor ≫ discsMap (X.2 i))
      (fun i m t => mapTo_memberMap_discsFamily X φ i t) ?_
    have h : (Pi.lift fun i => nerveMap (φ i).monotone.functor ≫ discsMap (X.2 i)) =
        (Pi.lift fun i => nerveMap (φ i).monotone.functor) ≫
          Limits.Pi.map fun i => discsMap (X.2 i) :=
      Pi.hom_ext _ _ fun i => by simp
    rw [h]
    exact hφ.comp (SSet.IsCofinal.piMap _ fun i => isCofinal_discsMap (X.2 i))
  have hx := proj_app_vertex X
  have := isIso_fibreSlicePartMap (Mfld2Op.{u} s).2 (IsDisksVertex s) (familyInFibre X) hx
  have hmap : SSet.IsCofinal
      (fibreSlicePartMap (Mfld2Op.{u} s).2 (IsDisksVertex s) (familyInFibre X) hx) :=
    SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso _)
  have hfac : fibreSlicePartMap (Mfld2Op.{u} s).2 (IsDisksVertex s) (familyInFibre X) hx ≫
      (fibre (slicePart (Mfld2Op.{u} s).2 (familyInFibre X).1 (IsDisksVertex s))
        (SSet.overVertex.idVertex ((Mfld2Op.{u} s).2.app _ (familyInFibre X).1))).ι =
      fibreSliceIncl (Mfld2Op.{u} s).2 (IsDisksVertex s) (familyInFibre X) :=
    Subfunctor.lift_ι _ _
  rw [discsFamilyMap, ← hfac, ← Category.assoc]
  exact (hc.comp hmap).comp
    (SSet.isCofinal_of_rightAnodyne (rightAnodyne_fibre_disksSlice s (familyInFibre X).1))

end FactorizationHomology.Mfld2Op
