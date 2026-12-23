/-
Active morphisms in the ordered elements of a functor.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ActiveMaps
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.ActiveCones
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.ActiveValues
import Canon.Lemmas.InfinityCat.OrderedElementsLift

/-!
# Active morphisms of ordered elements

For a functor `F` from the opposite of `Δⁿ` to partial orders, the objects of the nerve of the
ordered elements of `F` have values in the partial order at the corolla: the images of the elements
under the active morphisms from the corolla.  These values determine the active morphisms to objects
over the corolla.

## Main results

* `ComparisonTheorems.CompositeAlgebra.corollaValue`
* `ComparisonTheorems.CompositeAlgebra.hasActiveValues_orderedProj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {F : (DeltaN.{u} n)ᵒᵖ ⥤ PartOrd.{u}}

/-- The image of an ordered element under the active morphism from the corolla. -/
def corollaValue (x : OrderedElements F) : F.obj (op (DeltaN.corolla.{u} n)) :=
  F.map (activeHom x.base.unop).op x.val

/-- Along an active morphism the image over the corolla increases. -/
theorem corollaValue_le {x y : OrderedElements F} (f : x ⟶ y) (hf : DeltaN.IsActive f.1.unop) :
    corollaValue x ≤ corollaValue y := by
  have h := (F.map (activeHom y.base.unop).op).hom.monotone f.2
  refine le_trans (le_of_eq ?_) h
  refine Eq.trans ?_ (OrderedElements.map_map_apply F f.1 (activeHom y.base.unop).op x.val).symm
  exact congrArg (fun φ => F.map φ x.val) (Quiver.Hom.unop_inj (eq_of_isActive
    (isActive_activeHom _) (isActive_comp (isActive_activeHom _) hf)))

variable (F) in
/-- An ordered element with an element over the corolla above its image. -/
structure ActivePair : Type u where
  /-- The ordered element. -/
  src : OrderedElements F
  /-- The element over the corolla. -/
  tgt : F.obj (op (DeltaN.corolla.{u} n))
  le : corollaValue src ≤ tgt

namespace ActivePair

instance : Category.{0} (ActivePair F) where
  Hom x y := {f : x.src ⟶ y.src // DeltaN.IsActive f.1.unop ∧ x.tgt ≤ y.tgt}
  id x := ⟨𝟙 _, fun _ => ⟨rfl, rfl⟩, le_rfl⟩
  comp f g := ⟨f.1 ≫ g.1, isActive_comp g.2.1 f.2.1, f.2.2.trans g.2.2⟩

variable (F) in
/-- The ordered element of a pair. -/
def source : ActivePair F ⥤ OrderedElements F where
  obj x := x.src
  map f := f.1

variable (F) in
/-- The element over the corolla of a pair. -/
def target : ActivePair F ⥤ OrderedElements.Fibre F (op (DeltaN.corolla.{u} n)) where
  obj x := ⟨x.tgt⟩
  map f := ⟨f.2.2⟩

variable (F) in
/-- The active morphism of a pair. -/
def arrow : source F ⟶ target F ⋙ OrderedElements.fibreIncl F _ where
  app x := ⟨(activeHom x.src.base.unop).op, x.le⟩
  naturality _ _ f := Subtype.ext (Quiver.Hom.unop_inj (eq_of_isActive
    (isActive_comp (isActive_activeHom _) f.2.1)
    (isActive_comp (fun _ => ⟨rfl, rfl⟩) (isActive_activeHom _))))

/-- The edges of the homotopy of the active morphisms are active. -/
theorem isActive_transformationFunctor {x y : Fin 2 × ActivePair F} (g : x ⟶ y) :
    active n ((transformationFunctor (arrow F)).map g).1 := by
  obtain ⟨i, X⟩ := x
  obtain ⟨j, X'⟩ := y
  obtain ⟨h, f⟩ := g
  refine (active.{u} n).comp_mem _ _ ?_ ?_
  · fin_cases i <;> fin_cases j
    · exact (active.{u} n).id_mem _
    · exact isActive_activeHom _
    · exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    · exact (active.{u} n).id_mem _
  · fin_cases j
    · exact f.2.1
    · exact (active.{u} n).id_mem _

instance : (source F).Faithful where
  map_injective h := Subtype.ext h

/-- Two functors to pairs are equal if their ordered elements and their elements over the corolla
agree. -/
theorem functor_ext {J : Type*} [Category* J] {G G' : J ⥤ ActivePair F}
    (h₁ : G ⋙ source F = G' ⋙ source F) (h₂ : G ⋙ target F = G' ⋙ target F) : G = G' := by
  have hobj : ∀ j, G.obj j = G'.obj j := fun j => by
    have e₁ : (G.obj j).src = (G'.obj j).src := Functor.congr_obj h₁ j
    have e₂ : (G.obj j).tgt = (G'.obj j).tgt := congrArg OrderedElements.Fibre.val
      (Functor.congr_obj h₂ j)
    generalize G.obj j = x at e₁ e₂ ⊢
    generalize G'.obj j = y at e₁ e₂ ⊢
    obtain ⟨x, a, hx⟩ := x
    obtain ⟨y, b, hy⟩ := y
    obtain rfl : x = y := e₁
    obtain rfl : a = b := e₂
    rfl
  refine CategoryTheory.Functor.ext hobj fun j j' f => (source F).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h₁ f

variable {Y : SSet.{u}}

/-- A family of ordered elements with active edges and a family of elements over the corolla above
their images form a family of pairs. -/
theorem exists_toPairs (f : Y ⟶ nerve (OrderedElements F))
    (hf : ∀ e, NDelta.IsActiveEdge ((nerveMap (OrderedElements.π F)).app _ (f.app _ e)))
    (g : Y ⟶ nerve (OrderedElements.Fibre F (op (DeltaN.corolla.{u} n))))
    (hfg : ∀ y : Y _⦋0⦌, corollaValue (nerveEquiv (f.app _ y)) ≤ (nerveEquiv (g.app _ y)).val) :
    ∃ k : Y ⟶ nerve (ActivePair F), k ≫ nerveMap (source F) = f ∧ k ≫ nerveMap (target F) = g := by
  have hle : ∀ {m : SimplexCategoryᵒᵖ} (y : Y.obj m) (i : Fin (m.unop.len + 1)),
      corollaValue ((f.app m y).obj i) ≤ ((g.app m y).obj i).val := fun {m} y i => by
    have := hfg (Y.map (SimplexCategory.const ⦋0⦌ m.unop i).op y)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at this
    exact this
  have hact : ∀ {m : SimplexCategoryᵒᵖ} (y : Y.obj m) {i j : Fin (m.unop.len + 1)} (h : i ⟶ j),
      DeltaN.IsActive ((f.app m y).map h).1.unop := fun y _ _ h =>
    active_map (f := f ≫ nerveMap (OrderedElements.π F)) hf y h
  refine ⟨{ app := fun m => ↾fun y =>
              { obj := fun i => ⟨(f.app m y).obj i, ((g.app m y).obj i).val, hle y i⟩
                map := fun h => ⟨(f.app m y).map h, hact y h, ((g.app m y).map h).down⟩
                map_id := fun i => Subtype.ext ((f.app m y).map_id i)
                map_comp := fun h h' => Subtype.ext ((f.app m y).map_comp h h') }
            naturality := fun m m' θ => ?_ }, rfl, rfl⟩
  refine ConcreteCategory.hom_ext _ _ fun y => functor_ext ?_ ?_
  · exact NatTrans.naturality_apply f θ y
  · exact NatTrans.naturality_apply g θ y

end ActivePair

/-- Over the corolla the value of an element is the element. -/
theorem corollaValue_mk (a : F.obj (op (DeltaN.corolla.{u} n))) :
    corollaValue (⟨op (DeltaN.corolla.{u} n), a⟩ : OrderedElements F) = a := by
  have h : activeHom (DeltaN.corolla.{u} n) = 𝟙 _ :=
    eq_of_isActive (isActive_activeHom _) fun _ => ⟨rfl, rfl⟩
  change F.map (activeHom (DeltaN.corolla.{u} n)).op a = a
  rw [h, op_id, F.map_id]
  rfl

variable (F) in
/-- The nerve of the elements over an object. -/
theorem isPosetNerve_fibre (b : (DeltaN.{u} n)ᵒᵖ) :
    IsPosetNerve (nerve (OrderedElements.Fibre F b)) (fun z => (nerveEquiv z).val)
      (Set.univ : Set (F.obj b)) where
  mem _ := trivial
  mono e := by
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact f.down
  ext h := by
    have : Quiver.IsThin (OrderedElements.Fibre F b) := fun _ _ => inferInstance
    exact nerve_hom_ext_of_isThin fun v => nerveEquiv.injective (OrderedElements.Fibre.ext (h v))
  exists_map X φ _ hφ := by
    obtain ⟨f, hf⟩ :=
      (isPosetNerve_nerve (Set.univ : Set (F.obj b))).exists_map X φ (fun _ => trivial) hφ
    let T : (Set.univ : Set (F.obj b)) ⥤ OrderedElements.Fibre F b :=
      { obj := fun x => ⟨x.1⟩, map := fun h => ⟨leOfHom h⟩ }
    exact ⟨f ≫ { app := fun m => ↾fun σ => σ ⋙ T, naturality := fun _ _ _ => rfl }, hf⟩

variable (F) in
/-- The projection of the ordered elements to the opposite of `Δⁿ`, on nerves. -/
abbrev orderedProj : nerve (OrderedElements F) ⟶ NDelta.{u} n :=
  nerveMap (OrderedElements.π F)

variable (F) in
/-- The fibre of the ordered elements over the corolla is the nerve of the elements over it. -/
noncomputable def corollaFibreIso : nerve (OrderedElements.Fibre F (op (DeltaN.corolla.{u} n))) ≅
    (deltaUnderlying n (orderedProj F) : SSet.{u}) :=
  OrderedElements.fibreIso F _

/-- The identification of the fibre over the corolla is compatible with the inclusions. -/
theorem corollaFibreIso_inv_comp : (corollaFibreIso F).inv ≫
    nerveMap (OrderedElements.fibreIncl F _) = (deltaUnderlying n (orderedProj F)).ι :=
  (Iso.inv_comp_eq _).2 (OrderedElements.fibreIso_hom_ι F _).symm

/-- The value of an object over the corolla is its element. -/
theorem corollaValue_eq (z : (deltaUnderlying n (orderedProj F) : SSet.{u}) _⦋0⦌) :
    corollaValue (nerveEquiv z.1) = (nerveEquiv ((corollaFibreIso F).inv.app _ z)).val :=
  (congrArg (fun x => corollaValue (nerveEquiv x)) (OrderedElements.eq_mk_fibreVal F z)).trans
    (corollaValue_mk _)

variable (F) in
/-- The fibre of the ordered elements over the corolla is the nerve of the elements over it. -/
theorem isPosetNerve_deltaUnderlying : IsPosetNerve (deltaUnderlying n (orderedProj F) : SSet.{u})
    (fun z => corollaValue (nerveEquiv z.1)) Set.univ := by
  have hF := isPosetNerve_fibre F (op (DeltaN.corolla.{u} n))
  refine ⟨fun _ => trivial, fun e' => ?_, fun {X f g} h => ?_, fun X φ _ hφ => ?_⟩
  · have := hF.mono ((corollaFibreIso F).inv.app _ e')
    rw [← δ_naturality_apply, ← δ_naturality_apply] at this
    rwa [corollaValue_eq, corollaValue_eq]
  · refine (cancel_mono (corollaFibreIso F).inv).1 (hF.ext fun x => ?_)
    exact (corollaValue_eq _).symm.trans ((h x).trans (corollaValue_eq _))
  · obtain ⟨f, hf⟩ := hF.exists_map X φ (fun _ => trivial) hφ
    have hf' : (f ≫ (corollaFibreIso F).hom) ≫ (corollaFibreIso F).inv = f := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact ⟨f ≫ (corollaFibreIso F).hom, fun x => (corollaValue_eq _).trans
      ((congrArg (fun ψ : X ⟶ nerve (OrderedElements.Fibre F (op (DeltaN.corolla.{u} n))) =>
        (nerveEquiv (ψ.app (op ⦋0⦌) x)).val) hf').trans (hf x))⟩

variable (F) in
/-- The values over the corolla determine the active morphisms of ordered elements to objects over
the corolla. -/
theorem hasActiveValues_orderedProj : HasActiveValues (orderedProj F)
    fun x => corollaValue (nerveEquiv x) where
  underlying := isPosetNerve_deltaUnderlying F
  mono e he := by
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact corollaValue_le f he
  ext {Y G G'} hG hG' h₀ h₁ hp := by
    have hc : ∀ k, (ι₁ ≫ G ≫ orderedProj F).app _ k = NDelta.corolla n := fun k =>
      (congrArg (fun φ : Y ⟶ NDelta.{u} n => φ.app _ k) hp).trans (SSet.const_app_vertex _ k)
    refine OrderedElements.nerve_hom_ext F (cylinder_ext_of_isActiveEdge (f := G ≫ orderedProj F)
      (g := G' ≫ orderedProj F) hG hG' ?_ hc ?_) fun w => ?_
    · rw [← Category.assoc, h₀, Category.assoc]
    · rw [← Category.assoc, ← h₁, Category.assoc]
      exact hc
    · rcases cylinder_vertex_cases w with hw | hw
      · rw [hw]
        exact congrArg (fun φ : Y ⟶ nerve (OrderedElements F) => φ.app _ w.1) h₀
      · rw [hw]
        exact congrArg (fun φ : Y ⟶ nerve (OrderedElements F) => φ.app _ w.1) h₁
  exists_cylinder {Y f} hf g hfg := by
    obtain ⟨k, hk₁, hk₂⟩ := ActivePair.exists_toPairs f hf (g ≫ (corollaFibreIso F).inv)
      fun y => (hfg y).trans_eq (corollaValue_eq _)
    refine ⟨k ▷ Δ[1] ≫ nerveHomotopy (ActivePair.arrow F), ?_, ?_, fun e => ?_⟩
    · rw [ι₀_comp_assoc, ι₀_nerveHomotopy, hk₁]
    · rw [ι₁_comp_assoc, ι₁_nerveHomotopy, nerveMap_comp', ← Category.assoc, hk₂, Category.assoc,
        corollaFibreIso_inv_comp]
    · exact ActivePair.isActive_transformationFunctor _

end ComparisonTheorems.CompositeAlgebra
