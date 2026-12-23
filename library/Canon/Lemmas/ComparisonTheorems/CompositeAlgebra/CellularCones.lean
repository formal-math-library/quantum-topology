import Canon.InfinityCat.CompositeAlgebra.OperadicExtension
import Canon.Lemmas.InfinityCat.BarResolution.Lift
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.StructuredArrowDescent
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra
import Canon.Lemmas.InfinityCat.UnderObjectsOpposite

/-!
# Cellular objects with an active morphism

An active morphism from a morphism `ξ` to a cellular object over `I` is the same as a factorisation
of `ξ` into an active and a cellular morphism.  So the slice of the active morphisms over `ξ` that
start at cellular objects is the nerve of the category of these factorisations.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_eq_corollaVertex`
* `ComparisonTheorems.CompositeAlgebra.exists_sliceIso`
* `ComparisonTheorems.CompositeAlgebra.exists_activeMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {I : Fin n → SimplexCategory} (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I)

/-- A factorisation of `ξ` as a morphism to `ξ` in the opposite of the objects over `I`. -/
def ofFactorisation : (DeltaN.ActCell ξ)ᵒᵖ ⥤ Over (op (Over.mk ξ)) where
  obj a := Over.mk ((DeltaN.ActCell.cocone ξ).ι.app a)
  map g := Over.homMk ((DeltaN.ActCell.toOver ξ).op.map g) ((DeltaN.ActCell.cocone ξ).w g)

/-- The morphisms to `ξ` that are active and start at a cellular object. -/
def activeCellular : ObjectProperty (Over (op (Over.mk ξ))) :=
  fun o => DeltaN.IsActive o.hom.unop.left ∧ DeltaN.IsCellular o.left.unop.hom

/-- The factorisation of `ξ` given by an active morphism to a cellular object. -/
def toFactorisation : (activeCellular ξ).FullSubcategory ⥤ (DeltaN.ActCell ξ)ᵒᵖ where
  obj o := op ⟨⟨o.obj.left.unop.left, o.obj.hom.unop.left, o.obj.left.unop.hom⟩,
    o.property.1, o.property.2, Over.w o.obj.hom.unop⟩
  map g := Quiver.Hom.op ⟨g.hom.left.unop.left,
    congrArg (fun f => f.unop.left) (Over.w g.hom), Over.w g.hom.left.unop⟩

/-- The cone of the factorisations of `ξ` is a restriction of that of all morphisms to `ξ`. -/
theorem ofFactorisation_nerveCocone : nerveMap (ofFactorisation ξ) ▷ Δ[1] ≫
    nerveCocone (Over.forgetCocone (op (Over.mk ξ))) = nerveCocone (DeltaN.ActCell.cocone ξ) := by
  have key : (𝟭 (Fin 2)).prod (ofFactorisation ξ) ⋙
      transformationFunctor (Over.forgetCocone (op (Over.mk ξ))).ι =
        transformationFunctor (DeltaN.ActCell.cocone ξ).ι := by
    refine CategoryTheory.Functor.hext (fun ⟨i, _⟩ => ?_) fun ⟨i, _⟩ ⟨j, _⟩ ⟨f, _⟩ => ?_
    · fin_cases i <;> rfl
    · match i, j with
      | 0, 0 => rfl
      | 0, 1 => rfl
      | 1, 1 => rfl
      | 1, 0 => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => congrArg
    (((SimplexCategory.toCat.map (stdSimplex.objEquiv x.2)).toFunctor.prod' x.1) ⋙ ·) key

/-- A cylinder whose legs are active morphisms to `ξ` from cellular objects is given by a map to
the factorisations of `ξ`. -/
theorem exists_factorisation {K : SSet.{u}} (κ : K ⊗ Δ[1] ⟶ NDelta.over.{u} I)
    (h₁ : ι₁ ≫ κ = const (nerveEquiv.symm (op (Over.mk ξ)) : (NDelta.over.{u} I) _⦋0⦌))
    (hact : ∀ k : K _⦋0⦌, NDelta.IsActiveEdge ((NDelta.overProj I).app _
      (κ.app (op ⦋1⦌) ((K.σ 0 k, yonedaEquiv (𝟙 Δ[1])) : (K ⊗ Δ[1]) _⦋1⦌))))
    (hcell : Subcomplex.range (ι₀ ≫ κ) ≤
      Subcomplex.range (nerveMap (DeltaN.cellular.{u} I).ι.op)) :
    ∃ f : K ⟶ nerve (DeltaN.ActCell ξ)ᵒᵖ,
      f ▷ Δ[1] ≫ nerveCocone (DeltaN.ActCell.cocone ξ) = κ := by
  obtain ⟨a, α, ha, hα, hcomp⟩ := exists_legs_of_cocone.{0, u} κ rfl _ h₁
  obtain rfl : op (Over.mk ξ) = a := nerveEquiv.symm.injective ha
  let L := altSlice.overLift.{0, u} (ι₀ ≫ κ) (op (Over.mk ξ)) α hcomp
  have hL₀ : ∀ k, L.app _ k = nerveEquiv.symm (Over.mk (α k)) :=
    altSlice.overLift_app_zero.{0, u} _ _ α hcomp
  have hL : L ▷ Δ[1] ≫ nerveCocone (Over.forgetCocone (op (Over.mk ξ))) = κ := by
    refine cylinder_hom_ext ?_ ?_ fun k => ?_
    · rw [ι₀_comp_assoc, ι₀_nerveCocone]
      exact altSlice.overLift_comp_nerveMap_forget.{0, u} _ _ α hcomp
    · rw [ι₁_comp_assoc, ι₁_nerveCocone, h₁]
      exact comp_const _ _
    · refine Eq.trans ?_ (((component_eq_app_σ (nerveCocone (Over.forgetCocone _)) _).symm.trans
        (component_nerveHomotopy (Over.forgetCocone _).ι (Over.mk (α k)))).trans (hα k).symm)
      refine congrArg ((nerveCocone (Over.forgetCocone _)).app _) (Prod.ext ?_ rfl)
      exact (σ_naturality_apply L (n := 0) 0 k).trans (congrArg _ (hL₀ k))
  have hLP : Subcomplex.range L ≤ Subcomplex.range (nerveMap (activeCellular ξ).ι) := by
    rintro m _ ⟨z, rfl⟩
    refine (mem_range_nerveMap_ι.{0, u} (activeCellular ξ) _).2 fun i => ?_
    change activeCellular ξ (Over.mk (α (vertexOf z i)))
    have h := hact (vertexOf z i)
    rw [hα] at h
    obtain ⟨d, hd⟩ := hcell _ ⟨vertexOf z i, rfl⟩
    exact ⟨h, (congrArg (fun y : NDelta.over.{u} I _⦋0⦌ => DeltaN.cellular I (y.obj 0).unop) hd).mp
      (d.obj 0).unop.property⟩
  have := mono_nerveMap_ι.{0, u} (activeCellular ξ)
  refine ⟨Subcomplex.lift L hLP ≫ inv (Subcomplex.toRange (nerveMap (activeCellular ξ).ι)) ≫
    nerveMap (toFactorisation ξ), ?_⟩
  have h : nerveMap (toFactorisation ξ) ≫ nerveMap (ofFactorisation ξ) =
      Subcomplex.toRange (nerveMap (activeCellular ξ).ι) ≫ Subcomplex.ι _ :=
    (Subcomplex.toRange_ι _).symm
  rw [← ofFactorisation_nerveCocone, ← comp_whiskerRight_assoc, Category.assoc, Category.assoc, h,
    IsIso.inv_hom_id_assoc, Subcomplex.lift_ι, hL]

/-- All the morphisms in the cone of the factorisations of `ξ` are active. -/
theorem isActive_cocone_map {x y : Fin 2 × (DeltaN.ActCell ξ)ᵒᵖ} (f : x ⟶ y) :
    DeltaN.IsActive ((transformationFunctor (DeltaN.ActCell.cocone ξ).ι).map f).unop.left := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  obtain ⟨f, g⟩ := f
  match i, j with
  | 0, 0 => exact DeltaN.isActive_of_comp b.unop.2.1 (g.unop.2.1.symm ▸ a.unop.2.1)
  | 0, 1 => exact a.unop.2.1
  | 1, 1 => exact fun k => ⟨rfl, rfl⟩
  | 1, 0 => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)

/-- The object `ξ` over `I` as a vertex of the active part of the objects over `I`. -/
def corollaVertex : (activePart (NDelta.overProj.{u} I) : SSet.{u}) _⦋0⦌ :=
  ⟨nerveEquiv.symm (op (Over.mk ξ)), fun _ _ => ⟨rfl, rfl⟩⟩

/-- The vertices over the corolla are those of the morphisms from the corolla to `I`. -/
theorem exists_eq_corollaVertex (b : (activePart (NDelta.overProj.{u} I) : SSet.{u}) _⦋0⦌)
    (hb : (NDelta.overProj I).app _ b.1 = NDelta.corolla n) :
    ∃ ξ, b = corollaVertex (I := I) ξ := by
  obtain ⟨b, hb'⟩ := b
  obtain ⟨⟨X⟩, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨X, ⟨⟨⟩⟩, ξ⟩ := X
  obtain rfl : X = DeltaN.corolla n := congrArg (fun y => (nerveEquiv y).unop) hb
  exact ⟨ξ, rfl⟩

/-- The slice of the active morphisms from cellular objects to `ξ`. -/
noncomputable abbrev cellularSlice :
    (altSliceOver (SSet.yonedaEquiv.symm (corollaVertex ξ))).Subcomplex :=
  activeOver (NDelta.overProj I) (Subcomplex.range (nerveMap (DeltaN.cellular.{u} I).ι.op))
    (corollaVertex ξ)

/-- The cone with cone point `ξ` on the slice of the active morphisms from cellular objects. -/
noncomputable abbrev cellularCocone : (cellularSlice ξ : SSet.{u}) ⊗ Δ[1] ⟶ NDelta.over.{u} I :=
  (cellularSlice ξ).ι ▷ Δ[1] ≫ altSliceOver.cocone (corollaVertex ξ) ≫ (activePart _).ι

/-- The cellular object over `I` of a factorisation of `ξ`. -/
def cellularPart : (DeltaN.ActCell ξ)ᵒᵖ ⥤ (DeltaN.CellOver.{u} I)ᵒᵖ :=
  ((DeltaN.cellular.{u} I).lift (DeltaN.ActCell.toOver ξ) fun a => a.2.2.1).op

/-- The factorisations of `ξ` as active morphisms from cellular objects to `ξ`. -/
theorem exists_toSlice : ∃ f : nerve (DeltaN.ActCell ξ)ᵒᵖ ⟶ (cellularSlice ξ : SSet.{u}),
    f ▷ Δ[1] ≫ cellularCocone ξ = nerveCocone (DeltaN.ActCell.cocone ξ) := by
  have hc : Subcomplex.range (nerveCocone (DeltaN.ActCell.cocone ξ)) ≤
      activePart (NDelta.overProj.{u} I) := by
    rintro m _ ⟨x, rfl⟩ e
    exact isActive_cocone_map ξ _
  have h₁ : ι₁ ≫ Subcomplex.lift _ hc = const (corollaVertex ξ) := by
    refine (cancel_mono (activePart _).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι]
    exact ι₁_nerveCocone _
  have hf := altSliceOver.ofCocone_cocone _ h₁
  have hf' := congrArg (ι₀ ≫ ·) hf
  simp only [ι₀_comp_assoc, altSliceOver.ι₀_cocone] at hf'
  have hr : altSliceOver.ofCocone _ h₁ ≫ altSliceOver.forget _ ≫ (activePart _).ι =
      nerveMap (cellularPart ξ) ≫ nerveMap (DeltaN.cellular.{u} I).ι.op := by
    rw [reassoc_of% hf', Subcomplex.lift_ι]
    exact ι₀_nerveCocone _
  have hA : Subcomplex.range (altSliceOver.ofCocone _ h₁) ≤ cellularSlice ξ := by
    rintro m _ ⟨x, rfl⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hr m) x
    exact ⟨(nerveMap (cellularPart ξ)).app m x, h.symm⟩
  have h := congrArg (· ▷ Δ[1] ≫ altSliceOver.cocone _ ≫ (activePart _).ι)
    (Subcomplex.lift_ι _ hA)
  exact ⟨Subcomplex.lift _ hA, (comp_whiskerRight_assoc _ _ _ _).symm.trans
    (h.trans (by rw [reassoc_of% hf, Subcomplex.lift_ι]))⟩

/-- **The slice over `ξ`.** The slice of the active morphisms from cellular objects to `ξ` is the
nerve of the factorisations of `ξ` into an active and a cellular morphism, with the same cone. -/
theorem exists_sliceIso : ∃ e : (cellularSlice ξ : SSet.{u}) ≅ nerve (DeltaN.ActCell ξ)ᵒᵖ,
    e.hom ▷ Δ[1] ≫ nerveCocone (DeltaN.ActCell.cocone ξ) = cellularCocone ξ := by
  obtain ⟨f, hf⟩ := exists_toSlice ξ
  have h₁ : ι₁ ≫ cellularCocone ξ = const (corollaVertex ξ).1 := by
    rw [ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_cocone (corollaVertex ξ)]
    rfl
  have hcell : Subcomplex.range (ι₀ ≫ cellularCocone ξ) ≤
      Subcomplex.range (nerveMap (DeltaN.cellular.{u} I).ι.op) := by
    rw [ι₀_comp_assoc, reassoc_of% altSliceOver.ι₀_cocone (corollaVertex ξ)]
    rintro m _ ⟨x, rfl⟩
    exact x.2
  have hact : ∀ w : ((cellularSlice ξ : SSet.{u}) ⊗ Δ[1]) _⦋1⦌,
      NDelta.IsActiveEdge ((NDelta.overProj I).app _ ((cellularCocone ξ).app _ w)) := fun w => by
    have h := ((altSliceOver.cocone (corollaVertex ξ)).app (op ⦋1⦌)
      (((cellularSlice ξ).ι ▷ Δ[1]).app _ w)).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h
    exact h
  obtain ⟨g, hg⟩ := exists_factorisation ξ (cellularCocone ξ) h₁ (fun k => hact _) hcell
  refine ⟨⟨g, f, ?_, ?_⟩, hg⟩
  · refine (cancel_mono (cellularSlice ξ).ι).1 (altSliceOver.hom_ext_cocone
      ((cancel_mono (activePart _).ι).1 ?_))
    have h : (g ≫ f) ▷ Δ[1] ≫ cellularCocone ξ = cellularCocone ξ := by
      rw [comp_whiskerRight_assoc, hf, hg]
    rw [Category.id_comp]
    simpa only [comp_whiskerRight_assoc, Category.assoc] using h
  · have : Mono (nerveMap (DeltaN.ActCell.toOver ξ).op) := by
      have : (DeltaN.ActCell.toOver ξ).Faithful :=
        ⟨fun h => Subtype.ext (congrArg CommaMorphism.left h)⟩
      refine mono_nerveMap_of_faithful _ fun a b h => ?_
      obtain ⟨⟨⟨X, f, g⟩, hf, hg, hfg⟩⟩ := a
      obtain ⟨⟨⟨Y, f', g'⟩, hf', hg', hfg'⟩⟩ := b
      obtain rfl : X = Y := congrArg (fun o => o.unop.left) h
      obtain rfl : g = g' := by
        have h := Opposite.op_injective h
        injection h
      obtain rfl : f = f' := by
        funext k
        ext i
        fin_cases i
        · exact congrArg Fin.val ((hf k).1.trans (hf' k).1.symm)
        · exact congrArg Fin.val ((hf k).2.trans (hf' k).2.symm)
      rfl
    have h : (f ≫ g) ▷ Δ[1] ≫ nerveCocone (DeltaN.ActCell.cocone ξ) =
      nerveCocone (DeltaN.ActCell.cocone ξ) := by rw [comp_whiskerRight_assoc, hg, hf]
    have h' := congrArg (ι₀ ≫ ·) h
    simp only [ι₀_comp_assoc, ι₀_nerveCocone] at h'
    exact (cancel_mono (nerveMap (DeltaN.ActCell.toOver ξ).op)).1
      (h'.trans (Category.id_comp _).symm)

/-- The cone with cone point `ξ` in the form of a cylinder. -/
theorem inl_activeCone : pushout.inl _ _ ≫ activeCone _ _ (corollaVertex ξ) ≫ (activePart _).ι =
    cellularCocone ξ := by
  rw [activeCone, coneDesc, pushout.inl_desc_assoc, Category.assoc]

/-- A map over the base carries active morphisms to active morphisms. -/
theorem exists_activeMap {B C : SSet.{u}} {π : B ⟶ NDelta.{u} n} {p : C ⟶ NDelta.{u} n} {F : B ⟶ C}
    (hF : F ≫ p = π) : ∃ F' : (activePart π : SSet.{u}) ⟶ activePart p,
      F' ≫ (activePart p).ι = (activePart π).ι ≫ F := by
  subst hF
  refine ⟨Subcomplex.lift ((activePart _).ι ≫ F) ?_, Subcomplex.lift_ι _ _⟩
  rintro m _ ⟨x, rfl⟩ e
  have h := x.2 e
  exact Eq.subst (motive := fun y => NDelta.IsActiveEdge (p.app _ y))
    (NatTrans.naturality_apply F e.op x.1) h

end ComparisonTheorems.CompositeAlgebra
