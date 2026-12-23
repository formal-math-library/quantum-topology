import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ModuleDescent
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.StackCoherence
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiWhisker
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.Descent.Precoverage

/-!
# Zariski descent of line bundles

Let `F` be a functor to schemes that preserves fibre products. Line bundles along `F` and their
isomorphisms descend along families that `F` takes to Zariski covers.

## Main results

* `AlgebraicGeometry.LineBundleStack.isStackFor_ofArrows`: line bundles descend along a family.
* `AlgebraicGeometry.isStack_lineBundleStack_id`, `AlgebraicGeometry.isStack_classifyingStackGm`,
  `AlgebraicGeometry.isStack_picardStack`: line bundles, the classifying stack of the multiplicative
  group and the Picard stack are stacks for the Zariski topology.
-/

universe w v t u

open CategoryTheory Limits Opposite
open AlgebraicGeometry.Scheme.Modules (pullbackCompCongrIso)
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.Bicategory

noncomputable section

/-- A stack is one for every coarser topology. -/
theorem CategoryTheory.Pseudofunctor.IsStack.of_topology_le {C : Type w} [Category.{v} C]
    (Φ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, t}) {J J' : GrothendieckTopology C} (h : J ≤ J')
    [Φ.IsStack J'] : Φ.IsStack J :=
  .of_isStackFor fun S R hR ↦ Φ.isStackFor' R (h S hR)

namespace AlgebraicGeometry

namespace LineBundleStack

variable {C : Type w} [Category.{v} C] {F : C ⥤ Scheme.{u}} {S : C} {ι : Type t} {X : ι → C}
  {f : ∀ i, X i ⟶ S}

section DescentData

variable (D : (lineBundleStack F).DescentData f)

theorem moduleHom_hom_comp_left {Y' Y : C} (g : Y' ⟶ Y) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (w : a ≫ f i = b ≫ f j) (w' : (g ≫ a) ≫ f i = (g ≫ b) ≫ f j) :
    moduleHom (D.hom ((g ≫ a) ≫ f i) (g ≫ a) (g ≫ b) rfl w'.symm) =
      (pullbackCompCongrIso (F.map_comp g a).symm (D.obj i).of.obj).inv ≫
        (Scheme.Modules.pullback (F.map g)).map (moduleHom (D.hom (a ≫ f i) a b rfl w.symm) :) ≫
          (pullbackCompCongrIso (F.map_comp g b).symm (D.obj j).of.obj).hom := by
  rw [← D.pullHom_hom g (a ≫ f i) ((g ≫ a) ≫ f i) (Category.assoc _ _ _).symm a b rfl w.symm
    (g ≫ a) (g ≫ b) rfl rfl]
  exact moduleHom_pullHom _ g _ _ _ _ _ _

theorem moduleHom_hom_self {Y : C} {i : ι} (a : Y ⟶ X i) :
    moduleHom (D.hom (a ≫ f i) a a rfl rfl) = 𝟙 _ := by
  rw [D.hom_self (a ≫ f i) a rfl, moduleHom_id]

theorem moduleHom_hom_comp {Y : C} {i j l : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (c : Y ⟶ X l)
    (w : a ≫ f i = b ≫ f j) (w' : b ≫ f j = c ≫ f l) :
    moduleHom (D.hom (a ≫ f i) a b rfl w.symm) ≫ moduleHom (D.hom (b ≫ f j) b c rfl w'.symm) =
      moduleHom (D.hom (a ≫ f i) a c rfl (w.trans w').symm) := by
  have e : ∀ (q : Y ⟶ S) (h : b ≫ f j = q) (h' : c ≫ f l = q),
      D.hom (b ≫ f j) b c rfl w'.symm = D.hom q b c h h' := by
    rintro _ rfl h'
    rfl
  rw [e (a ≫ f i) w.symm (w.trans w').symm, ← moduleHom_comp, D.hom_comp]

/-- The maps of modules of a descent datum of line bundles. -/
theorem exists_descentMaps :
    ∃ E : Scheme.Modules.DescentMaps F f fun i ↦ (D.obj i).of.obj,
      ∀ {Y : C} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (w : a ≫ f i = b ≫ f j),
        E.hom a b w = moduleHom (D.hom (a ≫ f i) a b rfl w.symm) :=
  ⟨{  hom := fun a b w ↦ moduleHom (D.hom (a ≫ f _) a b rfl w.symm)
      pullHom_hom := moduleHom_hom_comp_left D
      hom_self := moduleHom_hom_self D
      hom_comp := moduleHom_hom_comp D }, fun _ _ _ ↦ rfl⟩

end DescentData

/-- The descent datum of a line bundle identifies its inverse images. -/
theorem moduleHom_toDescentData_hom (x : (lineBundleStack F).obj ⟨op S⟩) {Y : C} {i j : ι}
    (q : Y ⟶ S) (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (ea : F.map a ≫ F.map (f i) = F.map q) (eb : F.map b ≫ F.map (f j) = F.map q) :
    moduleHom ((((lineBundleStack F).toDescentData f).obj x).hom q a b ha hb) =
      ((pullbackCompCongrIso ea x.of.obj).hom ≫ (pullbackCompCongrIso eb x.of.obj).inv :) :=
  (moduleHom_comp _ _).trans (congrArg₂ (· ≫ ·) (moduleHom_mapComp'_inv _ ea x)
    (moduleHom_mapComp'_hom _ eb x))

/-- **Line bundles descend** along Zariski covers. -/
theorem exists_toDescentData_iso {ι : Type u} {X : ι → C} {f : ∀ i, X i ⟶ S} [HasPullbacks C]
    [PreservesLimitsOfShape WalkingCospan F] [∀ i, IsOpenImmersion (F.map (f i))]
    (hcov : ⨆ i, (F.map (f i)).opensRange = ⊤) (D : (lineBundleStack F).DescentData f) :
    ∃ x : (lineBundleStack F).obj ⟨op S⟩,
      Nonempty (((lineBundleStack F).toDescentData f).obj x ≅ D) := by
  obtain ⟨E, hE⟩ := exists_descentMaps D
  obtain ⟨G, hG, e, he⟩ := E.exists_descended hcov fun i ↦ (D.obj i).of.property
  obtain ⟨x, rfl⟩ : ∃ x : (lineBundleStack F).obj ⟨op S⟩, x.of.obj = G := ⟨⟨⟨G, hG⟩⟩, rfl⟩
  obtain ⟨e', he'⟩ :
      ∃ e' : ∀ i, ((lineBundleStack F).map (f i).op.toLoc).toFunctor.obj x ≅ D.obj i,
        ∀ i, moduleHom (e' i).hom = (e i).hom :=
    ⟨fun i ↦ Core.isoMk (ObjectProperty.isoMk _ (e i)), fun i ↦ rfl⟩
  refine ⟨x, ⟨Pseudofunctor.DescentData.isoMk e' fun Y q i j a b ha hb ↦ hom_ext ?_⟩⟩
  subst ha
  have ea := (F.map_comp a (f i)).symm
  have eb := (F.map_comp b (f j)).symm.trans (congrArg F.map hb)
  have h := he a b hb.symm ea eb
  rw [hE, ← he', ← he'] at h
  refine (moduleHom_comp _ _).trans (Eq.trans ?_ (moduleHom_comp _ _).symm)
  refine (congrArg (· ≫ _) (moduleHom_map a (e' i).hom)).trans (h.trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg₂ (· ≫ ·) ?_ ?_
  · exact (moduleHom_toDescentData_hom x _ a b _ _ ea eb).symm
  · exact (moduleHom_map b (e' j).hom).symm

theorem isIso_moduleHom {c : C} {x y : (lineBundleStack F).obj ⟨op c⟩} (φ : x ⟶ y) :
    IsIso (moduleHom φ) :=
  ⟨⟨φ.iso.inv.hom, congrArg (fun χ ↦ χ.hom) φ.iso.hom_inv_id,
    congrArg (fun χ ↦ χ.hom) φ.iso.inv_hom_id⟩⟩

theorem exists_moduleHom_eq {c : C} {x y : (lineBundleStack F).obj ⟨op c⟩}
    (e : Iso (C := (F.obj c).Modules) x.of.obj y.of.obj) : ∃ φ : x ⟶ y, moduleHom φ = e.hom :=
  ⟨⟨ObjectProperty.isoMk _ e⟩, rfl⟩

/-- Morphisms of line bundles descend along Zariski covers. -/
theorem bijective_toDescentData_map [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F]
    [∀ i, IsOpenImmersion (F.map (f i))] (hcov : ⨆ i, (F.map (f i)).opensRange = ⊤)
    (x y : (lineBundleStack F).obj ⟨op S⟩) :
    Function.Bijective (((lineBundleStack F).toDescentData f).map : (x ⟶ y) → _) := by
  refine ⟨fun φ ψ h ↦ hom_ext ?_, fun φ ↦ ?_⟩
  · refine Scheme.Modules.hom_ext_of_forall_pullback _ hcov fun i ↦ ?_
    have h' := congrArg moduleHom (congrArg (fun χ ↦ Pseudofunctor.DescentData.Hom.hom χ i) h)
    exact (moduleHom_map (f i) φ).symm.trans (h'.trans (moduleHom_map (f i) ψ))
  · obtain ⟨ψ, hψ⟩ := Scheme.Modules.exists_hom_descended (M := x.of.obj) (N := y.of.obj) hcov
      (fun i ↦ moduleHom (φ.hom i))
      fun {Y i j} a b k ha hb w ↦ by
        obtain rfl : F.map (a ≫ f i) = k := (F.map_comp _ _).trans ha
        have h := (moduleHom_comp _ _).symm.trans
          ((congrArg moduleHom (φ.comm (a ≫ f i) a b rfl w.symm)).trans (moduleHom_comp _ _))
        refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_)
          (h.trans ((congrArg₂ (· ≫ ·) ?_ ?_).trans (Category.assoc _ _ _)))
        · exact (moduleHom_map a (φ.hom i)).symm
        · exact (moduleHom_toDescentData_hom y _ a b _ _ ha hb).symm
        · exact moduleHom_toDescentData_hom x _ a b _ _ ha hb
        · exact moduleHom_map b (φ.hom j)
    have hi := Scheme.Modules.isIso_of_forall_pullback _ hcov ψ fun i ↦ by
      rw [hψ]
      exact isIso_moduleHom _
    obtain ⟨χ, hχ⟩ := exists_moduleHom_eq (@asIso _ _ _ _ ψ hi)
    refine ⟨χ, Pseudofunctor.DescentData.hom_ext fun i ↦ hom_ext ?_⟩
    exact (moduleHom_map (f i) χ).trans ((congrArg _ hχ).trans (hψ i))

/-- The ranges of a jointly surjective family of open immersions are covering. -/
theorem iSup_opensRange_eq_top {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    [∀ i, IsOpenImmersion (F.map (f i))] (h : ∀ x, ∃ i, x ∈ Set.range (F.map (f i))) :
    ⨆ i, (F.map (f i)).opensRange = ⊤ :=
  top_le_iff.1 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 (h x)

section Stack

variable [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F]

theorem isPrestackFor_ofArrows [∀ i, IsOpenImmersion (F.map (f i))]
    (hcov : ⨆ i, (F.map (f i)).opensRange = ⊤) :
    (lineBundleStack F).IsPrestackFor (Presieve.ofArrows X f) := by
  rw [Pseudofunctor.isPrestackFor_ofArrows_iff, Functor.FullyFaithful.nonempty_iff_map_bijective]
  exact bijective_toDescentData_map hcov

theorem isStackFor_ofArrows {ι : Type u} {X : ι → C} {f : ∀ i, X i ⟶ S}
    [∀ i, IsOpenImmersion (F.map (f i))] (hcov : ⨆ i, (F.map (f i)).opensRange = ⊤) :
    (lineBundleStack F).IsStackFor (Presieve.ofArrows X f) := by
  rw [Pseudofunctor.isStackFor_ofArrows_iff]
  exact
    { faithful := ⟨fun h ↦ (bijective_toDescentData_map hcov _ _).1 h⟩
      full := ⟨(bijective_toDescentData_map hcov _ _).2⟩
      essSurj := ⟨exists_toDescentData_iso hcov⟩ }

variable (F)

/-- **Line bundles along `F` form a stack** for the topology of the families that `F` takes to
Zariski covers. -/
theorem isStack_comap :
    (lineBundleStack F).IsStack (Scheme.zariskiPrecoverage.comap F).toGrothendieck := by
  have : (lineBundleStack F).IsPrestack (Scheme.zariskiPrecoverage.comap F).toGrothendieck := by
    refine Pseudofunctor.IsPrestack.of_precoverage fun S R hR ↦ ?_
    obtain ⟨ι, X, f, rfl⟩ := R.exists_eq_ofArrows
    rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Scheme.ofArrows_mem_precoverage_iff] at hR
    have := hR.2
    exact isPrestackFor_ofArrows (iSup_opensRange_eq_top hR.1)
  refine Pseudofunctor.IsStack.of_precoverage fun S R hR ↦ ?_
  obtain ⟨ι, X, f, rfl⟩ := R.exists_eq_ofArrows
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Scheme.ofArrows_mem_precoverage_iff] at hR
  choose i hi using hR.1
  have := fun x ↦ hR.2 (i x)
  have hcov : ⨆ x, (F.map (f (i x))).opensRange = ⊤ := iSup_opensRange_eq_top fun x ↦ ⟨x, hi x⟩
  refine (isStackFor_ofArrows hcov).of_le _
    (J := (Scheme.zariskiPrecoverage.comap F).toGrothendieck)
    (Precoverage.generate_mem_toGrothendieck ?_) ?_
  · rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun x ↦ ⟨x, hi x⟩, this⟩
  · rintro _ _ ⟨x⟩
    exact ⟨i x⟩

end Stack

end LineBundleStack

/-- Line bundles form a stack for the Zariski topology. -/
theorem isStack_lineBundleStack_id :
    (lineBundleStack (𝟭 Scheme.{u})).IsStack Scheme.zariskiTopology := by
  have := LineBundleStack.isStack_comap (𝟭 Scheme.{u})
  rwa [Precoverage.comap_id] at this

/-- The classifying stack of the multiplicative group is a stack for the Zariski topology. -/
theorem isStack_classifyingStackGm (B : Scheme.{u}) :
    (classifyingStackGm B).IsStack (Scheme.zariskiTopology.over B) := by
  rw [over_toGrothendieck_eq_toGrothendieck_comap_forget]
  exact LineBundleStack.isStack_comap (Over.forget B)

open MonoidalCategory in
/-- The Picard stack is a stack for the Zariski topology. -/
theorem isStack_picardStack {B : Scheme.{u}} (X : Over B) :
    (picardStack X).IsStack (Scheme.zariskiTopology.over B) := by
  let e := ULiftHomULiftCategory.equiv.{u, u} WalkingCospan
  have : IsConnected (ULiftHom.{u} (ULift.{u} WalkingCospan)) := isConnected_of_equivalent e
  have := prod_preservesConnectedLimits (J := ULiftHom.{u} (ULift.{u} WalkingCospan)) X
  have := preservesLimitsOfShape_of_equiv e.symm (prod.functor.obj X)
  have : PreservesLimitsOfShape WalkingCospan (tensorLeft X) :=
    preservesLimitsOfShape_of_natIso (CartesianMonoidalCategory.tensorLeftIsoProd X).symm
  have : (picardStack X).IsStack
      (Scheme.zariskiPrecoverage.comap (tensorLeft X ⋙ Over.forget B)).toGrothendieck :=
    LineBundleStack.isStack_comap _
  refine .of_topology_le _ ?_ (J' :=
    (Scheme.zariskiPrecoverage.comap (tensorLeft X ⋙ Over.forget B)).toGrothendieck)
  rw [over_toGrothendieck_eq_toGrothendieck_comap_forget]
  refine Precoverage.toGrothendieck_mono fun S R hR ↦ ?_
  obtain ⟨ι, Y, f, rfl⟩ := R.exists_eq_ofArrows
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Scheme.ofArrows_mem_precoverage_iff]
    at hR ⊢
  have (i : ι) : IsOpenImmersion (f i).left := hR.2 i
  refine ⟨fun x ↦ ?_, fun i ↦ inferInstanceAs (IsOpenImmersion (X ◁ f i).left)⟩
  obtain ⟨i, hi⟩ := hR.1 ((CartesianMonoidalCategory.snd X S).left x)
  have h : x ∈ (X ◁ f i).left.opensRange := by
    rw [opensRange_whiskerLeft_left]
    exact hi
  exact ⟨i, h⟩

end AlgebraicGeometry
