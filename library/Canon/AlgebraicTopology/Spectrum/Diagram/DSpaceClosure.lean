import Canon.AlgebraicTopology.Spectrum.Diagram.DSpace
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.CompactOpen

/-!
# Closure properties of `D`-spaces

Colimits of connected shape, formed objectwise, and objectwise quotients of products with a compact
space, of `D`-spaces are `D`-spaces.
-/

universe u u₁ w v

open CategoryTheory Limits Topology TopologicalSpace

namespace HomotopicalAlgebra.DiagramSpace

variable {D : Type u₁} [Category.{u} D] [HasZeroMorphisms D]
  [∀ a b : D, TopologicalSpace (a ⟶ b)]

/-- Continuity of a map out of the product of a compactly generated space and a compact Hausdorff
space is tested on compact Hausdorff spaces mapping to the first factor. -/
theorem continuous_prod_of_probes {A : Type u} [TopologicalSpace A]
    [UCompactlyGeneratedSpace.{u} A] {Z : Type w} [TopologicalSpace Z] {S : Type v}
    [TopologicalSpace S] [LocallyCompactSpace S] {F : A × S → Z}
    (hF : ∀ (L : CompHaus.{u}) (g : C(L, A)), Continuous fun p : L × S => F (g p.1, p.2)) :
    Continuous F := by
  have hs : ∀ a, Continuous fun s => F (a, s) := fun a =>
    (hF (CompHaus.of PUnit) (ContinuousMap.const _ a)).comp
      (Continuous.prodMk (continuous_const (y := PUnit.unit)) continuous_id)
  have hΦ : Continuous fun a => (⟨fun s => F (a, s), hs a⟩ : C(S, Z)) :=
    continuous_from_uCompactlyGeneratedSpace _ fun L g =>
      ContinuousMap.continuous_of_continuous_uncurry _ (hF L g)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨_, hΦ⟩

namespace IsBasedContinuous

/-- Along a family of morphisms indexed by a compact Hausdorff space, a `D`-space acts
continuously on the ordinary product. -/
theorem continuous_map_family {X : D ⥤ PointedTopCat.{u}} (hX : IsBasedContinuous X) {a b : D}
    (S : CompHaus.{u}) (α : C(S, a ⟶ b)) :
    Continuous fun p : (X.obj a).right × S => (X.map (α p.2)).right.hom p.1 := by
  have := hX.compactlyGenerated_obj a
  refine continuous_prod_of_probes fun L g => ?_
  let h : C(CompHaus.of (L × S), (a ⟶ b) × (X.obj a).right) :=
    ⟨fun p => (α p.2, g p.1),
      (α.continuous.comp continuous_snd).prodMk (g.continuous.comp continuous_fst)⟩
  exact (continuous_coinduced_dom.1 (hX.continuous_action a b)).comp
    (continuous_sigmaMk (i := ⟨CompHaus.of (L × S), h⟩))

/-- A functor with compactly generated values that acts continuously along families indexed by
compact Hausdorff spaces, and sends zero morphisms to base maps, is based and continuous. -/
theorem mk' {X : D ⥤ PointedTopCat.{u}}
    (h0 : ∀ (a b : D) (x : (X.obj a).right), (X.map (0 : a ⟶ b)).right.hom x = (X.obj b).pt)
    (hk : ∀ a : D, UCompactlyGeneratedSpace.{u} (X.obj a).right)
    (h : ∀ (a b : D) (S : CompHaus.{u}) (α : C(S, a ⟶ b)),
      Continuous fun p : (X.obj a).right × S => (X.map (α p.2)).right.hom p.1) :
    IsBasedContinuous X :=
  ⟨h0, hk, fun a b => continuous_from_compactlyGenerated _ fun S g =>
    (h a b S ⟨fun s => (g s).1, continuous_fst.comp g.continuous⟩).comp
      ((continuous_snd.comp g.continuous).prodMk continuous_id)⟩

/-- A functor that is objectwise a quotient of `X × K`, for a `D`-space `X` and a compact
Hausdorff space `K`, by maps natural in the object and constant on the base point of `X`, is a
`D`-space. -/
theorem of_quotient {X Z : D ⥤ PointedTopCat.{u}} (hX : IsBasedContinuous X) {K : Type}
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (q : ∀ a : D, (X.obj a).right × K → (Z.obj a).right) (hq : ∀ a, IsQuotientMap (q a))
    (hn : ∀ {a b : D} (φ : a ⟶ b) (x : (X.obj a).right) (t : K),
      (Z.map φ).right.hom (q a (x, t)) = q b ((X.map φ).right.hom x, t))
    (hb : ∀ (a : D) (t : K), q a ((X.obj a).pt, t) = (Z.obj a).pt) : IsBasedContinuous Z := by
  refine mk' (fun a b z => ?_) (fun a => ?_) fun a b S α => ?_
  · obtain ⟨⟨x, t⟩, rfl⟩ := (hq a).surjective z
    rw [hn, hX.map_zero, hb]
  · refine uCompactlyGeneratedSpace_of_continuous_maps fun {Y} _ f hf =>
      (hq a).continuous_iff.2 ?_
    have := hX.compactlyGenerated_obj a
    refine continuous_prod_of_probes fun L g => ?_
    let h : C(CompHaus.of (L × ULift.{u} K), (Z.obj a).right) :=
      ⟨fun p => q a (g p.1, p.2.down), (hq a).continuous.comp
        ((g.continuous.comp continuous_fst).prodMk (continuous_uliftDown.comp continuous_snd))⟩
    exact (hf _ h).comp (continuous_fst.prodMk (continuous_uliftUp.comp continuous_snd))
  · let G : C(((X.obj a).right × K) × S, (Z.obj b).right) :=
      ⟨fun p => q b ((X.map (α p.2)).right.hom p.1.1, p.1.2), (hq b).continuous.comp
        (((hX.continuous_map_family S α).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst))⟩
    have hz : ∀ z, Continuous fun s => (Z.map (α s)).right.hom z := fun z => by
      obtain ⟨⟨x, t⟩, rfl⟩ := (hq a).surjective z
      exact (G.continuous.comp (Continuous.prodMk_right (x, t))).congr fun s => (hn _ _ _).symm
    have hΦ : Continuous fun z => (⟨fun s => (Z.map (α s)).right.hom z, hz z⟩ : C(S, _)) :=
      (hq a).continuous_iff.2 (ContinuousMap.continuous_of_continuous_uncurry _
        (G.continuous.congr fun p => (hn (α p.2) p.1.1 p.1.2).symm))
    exact ContinuousMap.continuous_uncurry_of_continuous ⟨_, hΦ⟩

/-- An objectwise colimit of connected shape of `D`-spaces is a `D`-space. -/
theorem of_isColimit {J : Type} [SmallCategory J] [IsConnected J]
    {F : J ⥤ D ⥤ PointedTopCat.{u}} (hF : ∀ j, IsBasedContinuous (F.obj j)) {c : Cocone F}
    (hc : IsColimit c) : IsBasedContinuous c.pt := by
  have hw : ∀ (j : J) {a b : D} (φ : a ⟶ b) (y : ((F.obj j).obj a).right),
      (c.pt.map φ).right.hom (((c.ι.app j).app a).right.hom y) =
        ((c.ι.app j).app b).right.hom (((F.obj j).map φ).right.hom y) := fun j a b φ y =>
    (congrArg (fun g => g.right.hom y) ((c.ι.app j).naturality φ)).symm
  have hl : ∀ a : D, IsColimit (((evaluation D PointedTopCat.{u}).obj a ⋙
      Under.forget _).mapCocone c) := fun a => isColimitOfPreserves _ hc
  refine mk' (fun a b z => ?_) (fun a => ?_) fun a b S α => ?_
  · let k : c.pt.obj a ⟶ c.pt.obj b :=
      Under.homMk (TopCat.ofHom (ContinuousMap.const _ (c.pt.obj b).pt)) (by ext ⟨⟩; rfl)
    have e : c.pt.map 0 = k :=
      (isColimitOfPreserves ((evaluation D PointedTopCat.{u}).obj a) hc).hom_ext fun j => by
        ext y
        exact (hw j 0 y).trans ((congrArg _ ((hF j).map_zero a b y)).trans
          (ConcreteCategory.congr_hom (Under.w ((c.ι.app j).app b)) PUnit.unit))
    exact congrArg (fun g : c.pt.obj a ⟶ c.pt.obj b => g.right.hom z) e
  · refine uCompactlyGeneratedSpace_of_continuous_maps fun {Y} _ f hf =>
      (TopCat.continuous_iff_of_isColimit _ (hl a) f).2 fun j => ?_
    have := (hF j).compactlyGenerated_obj a
    exact continuous_from_uCompactlyGeneratedSpace (X := ((F.obj j).obj a).right) _ fun L g =>
      hf L ⟨fun x => ((c.ι.app j).app a).right.hom (g x),
        ((c.ι.app j).app a).right.hom.continuous.comp g.continuous⟩
  · let G : ∀ j, C(((F.obj j).obj a).right × S, (c.pt.obj b).right) := fun j =>
      ⟨fun p => ((c.ι.app j).app b).right.hom (((F.obj j).map (α p.2)).right.hom p.1),
        ((c.ι.app j).app b).right.hom.continuous.comp ((hF j).continuous_map_family S α)⟩
    have hz : ∀ z, Continuous fun s => (c.pt.map (α s)).right.hom z := fun z => by
      obtain ⟨j, (y : ((F.obj j).obj a).right), rfl⟩ := Concrete.isColimit_exists_rep _ (hl a) z
      exact ((G j).continuous.comp (Continuous.prodMk_right y)).congr fun s => (hw j (α s) y).symm
    have hΦ : Continuous fun z => (⟨fun s => (c.pt.map (α s)).right.hom z, hz z⟩ : C(S, _)) :=
      (TopCat.continuous_iff_of_isColimit _ (hl a) _).2 fun j =>
        ContinuousMap.continuous_of_continuous_uncurry _
          ((G j).continuous.congr fun p => (hw j (α p.2) p.1).symm)
    exact ContinuousMap.continuous_uncurry_of_continuous ⟨_, hΦ⟩

/-- A pushout of `D`-spaces in the category of functors is a `D`-space. -/
theorem pushout {A B C : D ⥤ PointedTopCat.{u}} (hA : IsBasedContinuous A)
    (hB : IsBasedContinuous B) (hC : IsBasedContinuous C) (g : A ⟶ B) (h : A ⟶ C) :
    IsBasedContinuous (Limits.pushout g h) :=
  of_isColimit (F := span g h) (fun j => by rcases j with _ | _ | _ <;> assumption)
    (colimit.isColimit _)

end IsBasedContinuous

end HomotopicalAlgebra.DiagramSpace
