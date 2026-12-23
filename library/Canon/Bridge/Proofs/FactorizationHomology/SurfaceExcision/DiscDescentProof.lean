import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence
import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiskSifted
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.DiscFinality
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap

/-!
# Left Kan extensions from disks have descent along discs

A functor that is left Kan extended from the disks has, at a surface and at each of its open
subsets, the value that is the colimit over the discs lying in the members of any family of open
subsets with a member around each finite set of points in planes.

## Main results

* `FactorizationHomology.Bridge.hasDiscDescent_of_isLeftKanExtendedFromDisk2`

See more: Lurie, *Higher algebra*, Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set TopologicalSpace
open InfinityCat.OperadicNerve (Objects single singleHom)
open InfinityCat (underlying altSliceOver subcomplexOver subcomplexOverCocone underlyingMap)
open SSet.coneSlice (simplex_ext)

universe u

noncomputable section

namespace FactorizationHomology

namespace Mfld2Op

variable {s : Bool} (M : Surface.{u} s)

/-- The coherent nerve carries a chain of open subsets to its simplex among surfaces. -/
theorem nerveToUnderlying_ofNerve {m : SimplexCategoryᵒᵖ}
    (c : (CategoryTheory.nerve M.OpensOver).obj m) :
    (nerveToUnderlying s).app m
        ((CoherentNerve.ofNerve (Surface.Cat.{u} s)).app m (c ⋙ Surface.opensCat M)) =
      (opensMap M).app m c := by
  refine Subtype.ext ?_
  refine simplex_ext (m := m) (fun _ ↦ rfl) fun a b L p ↦ heq_of_eq ?_
  exact InfinityCat.OperadicNerve.single_map_constSimplex (U := Surface.forget.{u} s)
    (fun f ↦ Surface.injective_forget_map f) _ L

theorem quasicategory_underlying (s : Bool) :
    SSet.Quasicategory (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) :=
  InfinityCat.quasicategory_of_iso
    (@asIso _ _ _ _ (nerveToUnderlying.{u} s) (InfinityCat.OperadicNerve.isIso_toUnderlying _ _))

theorem preimage_disksPart (s : Bool) :
    (disksPart.{u} s).preimage (nerveToUnderlying.{u} s) =
      (SimplicialNerve (Surface.Cat.{u} s)).fullSubcomplex_o Surface.IsDiskVertex :=
  Subfunctor.ext (funext fun _ ↦ Set.ext nerveToUnderlying_mem_disksPart_iff)

theorem quasicategory_disksPart (s : Bool) :
    SSet.Quasicategory (disksPart.{u} s : SSet.{u + 1}) := by
  have : IsIso (nerveToUnderlying.{u} s) := InfinityCat.OperadicNerve.isIso_toUnderlying _ _
  have : SSet.Quasicategory
      ((disksPart.{u} s).preimage (asIso (nerveToUnderlying.{u} s)).hom : SSet.{u + 1}) := by
    rw [asIso_hom, preimage_disksPart]
    exact SSet.quasicategory_fullSubcomplex _
  exact InfinityCat.quasicategory_of_iso
    (SSet.preimageSubcomplexIso (asIso (nerveToUnderlying.{u} s)) (disksPart s))

end Mfld2Op

namespace Surface

variable {s : Bool} {M : Surface.{u} s} (a : M.OpensOver) (𝒰 : Set (Opens M))
  (hle : ∀ b ∈ Bridge.discOpensIn (IsDiscOpen M) 𝒰, b ≤ a)

/-- The discs in the slice, collapsed onto the surface at `a`, are the cone of the discs. -/
theorem discsSlim_sliceMap_slimCocone :
    discsSlim a 𝒰 hle ▷ Δ[1] ≫ SSet.overVertex.sliceMap (Mfld2Op.nerveToUnderlying s) _ ▷ Δ[1] ≫
        InfinityCat.altSliceOver.slimCocone _ =
      SSet.coneChain (SSet.partIncl (Bridge.discOpensIn (IsDiscOpen M) 𝒰)) a
        (fun b ↦ hle b.1 b.2) ≫ Mfld2Op.opensMap M := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨t, e⟩ ↦ ?_
  let U : SSet.{u + 1} := underlying (Mfld2Op.{u} s).2
  let g : m.unop ⟶ ⦋m.unop.len + 1⦌ := SSet.overVertex.initialFace m.unop ≫
    SSet.overVertex.collapseExtend (SSet.stdSimplex.objEquiv e)
  show U.map _ (U.map _ ((Mfld2Op.nerveToUnderlying s).app _
    ((CoherentNerve.ofNerve (Surface.Cat.{u} s)).app (op ⦋m.unop.len + 1⦌)
      (chainUnder a 𝒰 hle t ⋙ opensCat M)))) = (Mfld2Op.opensMap M).app m _
  refine (congrArg (fun z ↦ U.map _ (U.map _ z))
    (Mfld2Op.nerveToUnderlying_ofNerve M (m := op ⦋m.unop.len + 1⦌)
      (chainUnder a 𝒰 hle t))).trans ?_
  refine (U.map_comp_apply _ _ _).symm.trans ?_
  refine (NatTrans.naturality_apply (Mfld2Op.opensMap M) g.op _).symm.trans ?_
  refine congrArg ((Mfld2Op.opensMap M).app m) (SSet.chain_ext fun i ↦ ?_)
  show (chainUnder a 𝒰 hle t).obj ((SSet.overVertex.collapseExtend
      (SSet.stdSimplex.objEquiv e)).toOrderHom i.castSucc) =
    if (SSet.stdSimplex.objEquiv e).toOrderHom i = 0 then (t.obj i).1 else a
  rw [SSet.overVertex.collapseExtend_castSucc]
  split_ifs
  exacts [chainUnder_castSucc a 𝒰 hle t i, chainUnder_last a 𝒰 hle t]

end Surface

namespace Bridge

open Mfld2Op (nerveToUnderlying disksPart)
open InfinityCat.altSliceOver (slimCocone ι₁_slimCocone ofSlimOn mapOn_ι)

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ InfinityCat.NFin.{u + 1}}
  {F : (Mfld2Op.{u} s).1 ⟶ V}

theorem whisker_eq_whisker {A B C D W : SSet.{u + 1}} {a : A ⟶ B} {b : B ⟶ C} {a' : A ⟶ D}
    {b' : D ⟶ C} (e : a ≫ b = a' ≫ b') (k : C ⊗ Δ[1] ⟶ W) :
    a ▷ Δ[1] ≫ b ▷ Δ[1] ≫ k = a' ▷ Δ[1] ≫ b' ▷ Δ[1] ≫ k := by
  rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc]

/-- Colimit cylinders on a part restrict along an isomorphism to the preimage of the part. -/
theorem isColimitCylinder_preimage_of_isIso {A B W : SSet.{u + 1}} [SSet.Quasicategory W]
    (φ : A ⟶ B) [IsIso φ] {S : B.Subcomplex} {S' : A.Subcomplex} (hS : S.preimage φ = S')
    {k : B ⊗ Δ[1] ⟶ W} {z : W _⦋0⦌} (h : SSet.IsColimitCylinder (S.ι ▷ Δ[1] ≫ k) z) :
    SSet.IsColimitCylinder (S'.ι ▷ Δ[1] ≫ φ ▷ Δ[1] ≫ k) z := by
  subst hS
  let e := SSet.preimageSubcomplexIso (asIso φ) S
  have he := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso e.hom h
  exact (congrArg (fun j ↦ SSet.IsColimitCylinder j z)
    (whisker_eq_whisker (show e.hom ≫ S.ι = (S.preimage φ).ι ≫ φ from rfl) k)).mp he

/-- The cocone of a left Kan extension from the disks on the disks in the slim slice. -/
theorem isColimitCylinder_slimCocone_disks [SSet.Quasicategory (underlying q : SSet.{u + 1})]
    (hF : F ≫ q = (Mfld2Op.{u} s).2)
    (hlan : IsLeftKanExtendedFromDisk2.{u, u} s false q F) (N : Surface.{u} s)
    (v : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋0⦌) (hv : v = Mfld2Op.vertex N) :
    SSet.IsColimitCylinder (((disksPart s).preimage (SSet.overVertex.forget v)).ι ▷ Δ[1] ≫
        slimCocone v ≫ underlyingMap F hF)
      ((underlyingMap F hF).app _ v) := by
  have := Mfld2Op.quasicategory_underlying.{u} s
  have := Mfld2Op.quasicategory_disksPart.{u} s
  subst hv
  let v := Mfld2Op.vertex N
  let G := underlyingMap F hF
  have hcol := InfinityCat.isColimitCocone_iff_isColimitCylinder.1
    ((InfinityCat.isColimitCocone_subcomplexOverCocone_underlyingMap_iff v F hF).2
      (hlan N inferInstance))
  have hk : SSet.ι₁ ≫ subcomplexOverCocone (Mfld2Op.{u} s).2 (Disk2Op.{u} s false) v ≫ G =
      SSet.const (G.app _ v) := by
    rw [← Category.assoc, InfinityCat.ι₁_subcomplexOverCocone, SSet.const_comp]
  have h₀ : SSet.ι₀ ≫ subcomplexOverCocone (Mfld2Op.{u} s).2 (Disk2Op.{u} s false) v ≫ G =
      (disksPart s).fromPreimage (altSliceOver.forget (SSet.yonedaEquiv.symm v)) ≫
        (disksPart s).ι ≫ G :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G)
      (InfinityCat.ι₀_subcomplexOverCocone _ _ v)).trans (Category.assoc _ _ _))
  have h := (InfinityCat.altSliceOver.isColimitCylinder_preimage_iff v (disksPart s) hk
    ((disksPart s).ι ≫ G) h₀).2 hcol
  have e : ofSlimOn v (disksPart s) ≫
      (subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s false) v).ι =
        ((disksPart s).preimage (SSet.overVertex.forget v)).ι ≫
          InfinityCat.altSliceOver.ofSlim v := mapOn_ι _ _ _
  have e' : ofSlimOn v (disksPart s) ▷ Δ[1] ≫
      subcomplexOverCocone (Mfld2Op.{u} s).2 (Disk2Op.{u} s false) v ≫ G =
      ((disksPart s).preimage (SSet.overVertex.forget v)).ι ▷ Δ[1] ≫ slimCocone v ≫ G :=
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (whisker_eq_whisker e _)).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ G) (InfinityCat.altSliceOver.ofSlim_cocone v))))
  exact e' ▸ h

/-- The disks over a surface correspond to the disks in the slice of the coherent nerve. -/
theorem preimage_sliceMap_disks (N : Surface.{u} s) :
    ((disksPart s).preimage (SSet.overVertex.forget
      ((nerveToUnderlying s).app _ (Surface.nerveVertex N)))).preimage
        (SSet.overVertex.sliceMap (nerveToUnderlying s) (Surface.nerveVertex N)) =
      SSet.overVertex.fullSlice (Surface.nerveVertex N) Surface.IsDiskVertex := by
  let f := nerveToUnderlying.{u} s
  let x := Surface.nerveVertex N
  refine Subfunctor.ext (funext fun m => Set.ext fun σ => ?_)
  have hn : (SSet.overVertex.forget (f.app _ x)).app m
      ((SSet.overVertex.sliceMap f x).app m σ) = f.app m ((SSet.overVertex.forget x).app m σ) :=
    (NatTrans.naturality_apply f _ σ.1).symm
  refine Iff.trans (Iff.of_eq (congrArg (· ∈ (disksPart s).obj m) hn))
    ((Mfld2Op.nerveToUnderlying_mem_disksPart_iff _).trans ?_)
  exact ⟨SSet.coneSlice.mem_fullSlice_of_forget_mem, SSet.coneSlice.forget_mem_fullSubcomplex⟩

/-- The cocone of a left Kan extension from the disks on the disks in the slice of the coherent
nerve of surfaces. -/
theorem isColimitCylinder_fullSlice_disks [SSet.Quasicategory (underlying q : SSet.{u + 1})]
    (hF : F ≫ q = (Mfld2Op.{u} s).2)
    (hlan : IsLeftKanExtendedFromDisk2.{u, u} s false q F) (N : Surface.{u} s) :
    SSet.IsColimitCylinder
      ((SSet.overVertex.fullSlice (Surface.nerveVertex N) Surface.IsDiskVertex).ι ▷ Δ[1] ≫
        SSet.overVertex.sliceMap (nerveToUnderlying s) (Surface.nerveVertex N) ▷ Δ[1] ≫
          slimCocone _ ≫ underlyingMap F hF)
      ((underlyingMap F hF).app _
        ((nerveToUnderlying s).app _ (Surface.nerveVertex N))) := by
  let f := nerveToUnderlying.{u} s
  have : IsIso f := InfinityCat.OperadicNerve.isIso_toUnderlying _ _
  let x := Surface.nerveVertex N
  let S := (disksPart s).preimage (SSet.overVertex.forget (f.app _ x))
  have hcol := isColimitCylinder_slimCocone_disks hF hlan N (f.app _ x)
    (Mfld2Op.nerveToUnderlying_nerveVertex _)
  exact isColimitCylinder_preimage_of_isIso (SSet.overVertex.sliceMap f x)
    (preimage_sliceMap_disks N) hcol

/-- **Descent along discs.** A functor left Kan extended from the disks has descent along the
discs in families of open subsets with a member around each finite set of points in planes. -/
theorem hasDiscDescent_of_isLeftKanExtendedFromDisk2
    [SSet.Quasicategory (underlying q : SSet.{u + 1})] (hF : F ≫ q = (Mfld2Op.{u} s).2)
    (hlan : IsLeftKanExtendedFromDisk2.{u, u} s false q F) (M : Surface.{u} s) :
    HasDiscDescent (underlyingMap F hF) M (Surface.IsDiscOpen M) (M.planePoints : Set M) := by
  intro a 𝒰 hU hcover
  have hle : ∀ b ∈ discOpensIn (Surface.IsDiscOpen M) 𝒰, b ≤ a := by
    rintro b ⟨W, rfl, -, U, hmem, hWU⟩
    exact le_trans (WithTop.coe_le_coe.2 hWU) (hU U hmem)
  let G := underlyingMap F hF
  let v := (nerveToUnderlying s).app _ (Surface.nerveVertex (M.opensSurface a))
  have hκ : SSet.ι₁ ≫ SSet.overVertex.sliceMap (nerveToUnderlying s)
      (Surface.nerveVertex (M.opensSurface a)) ▷ Δ[1] ≫ slimCocone v ≫ G =
      SSet.const (G.app _ v) := by
    rw [SSet.ι₁_comp_assoc, reassoc_of% (ι₁_slimCocone v), SSet.const_comp, SSet.comp_const]
  have h := Surface.isColimitCylinder_discsSlim a 𝒰 hle hcover hκ
    (isColimitCylinder_fullSlice_disks hF hlan (M.opensSurface a))
  have hc := reassoc_of% (Surface.discsSlim_sliceMap_slimCocone a 𝒰 hle)
  have hv : (Mfld2Op.opensMap M).app _ (SSet.elementVertex a) = v :=
    (Mfld2Op.opensMap_app M a).trans (Mfld2Op.nerveToUnderlying_nerveVertex _).symm
  rw [hc] at h
  exact (congrArg (G.app _) hv).symm ▸ h

end Bridge

end FactorizationHomology

end
