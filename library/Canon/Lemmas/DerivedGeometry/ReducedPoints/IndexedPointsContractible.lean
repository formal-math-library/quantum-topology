import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexCocone
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.Filtered.DiscreteColimit
import Canon.Lemmas.InfinityCat.NerveLift
import Canon.Lemmas.SSet.FilteredContractible
import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Contractible paths in categories of points over a reduced algebra

Let `P : X ⥤ CommAlgCat k` be a functor and `y` an object over a reduced algebra `A`.  The
objects with a morphism to `y` over a reduced algebra of finite type over `A` form a category,
and every finite family of paths in `nerve X` over the indices that ends at `y` comes from it.
So the paths are weakly contractible as soon as this category is filtered, that is when every
point over `A` descends and descended points and morphisms with one image agree over a larger
index.

## Main results

* `ReducedPoints.isContractible_conePoints_of_isFiltered`: the criterion.
* `ReducedPoints.isContractible_conePoints_pointsProjection`: prestacks in groupoids.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open InfinityCat

noncomputable section

namespace SSet

/-- A finite diagram in the nerve of a filtered category has a homotopy to a constant one. -/
theorem exists_homotopy_const_vertex_of_isFiltered {C : Type (u + 1)} [Category.{u} C]
    [IsFiltered C] {T : SSet.{u + 1}} [T.Finite] (w : T ⟶ nerve C) :
    ∃ (t : C) (H : T ⊗ Δ[1] ⟶ nerve C), ι₀ ≫ H = w ∧ ι₁ ≫ H = const (nerveEquiv.symm t) := by
  classical
  have := Fintype.ofFinite (T _⦋0⦌)
  have := Fintype.ofFinite (T _⦋1⦌)
  let v : T _⦋0⦌ → C := fun x => nerveEquiv (w.app _ x)
  let O : Finset C := Finset.univ.image v
  have hO : ∀ x, v x ∈ O := fun x => Finset.mem_image_of_mem v (Finset.mem_univ x)
  obtain ⟨t, leg, hleg⟩ := IsFiltered.sup_exists O ((Finset.univ : Finset (T _⦋1⦌)).image fun z =>
    ⟨v (T.δ 1 z), v (T.δ 0 z), hO _, hO _, nerve.homEquiv ((Edge.mk z rfl rfl :
      Edge (T.δ 1 z) (T.δ 0 z)).map w)⟩)
  let obj : T _⦋0⦌ → Over t := fun x => Over.mk (leg (hO x))
  let mor : ∀ {x x' : T _⦋0⦌}, Edge x x' → (obj x ⟶ obj x') := fun {x x'} e =>
    Over.homMk (nerve.homEquiv (e.map w)) (by
      obtain ⟨z, rfl, rfl⟩ := e
      exact hleg (hO _) (hO _) (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩))
  have hid : ∀ x, mor (Edge.id x) = 𝟙 (obj x) := fun x =>
    Over.OverMorphism.ext ((congrArg nerve.homEquiv (Edge.map_id x _)).trans (nerve.homEquiv_id _))
  have hcomp : ∀ {x₀ x₁ x₂ : T _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂},
      Edge.CompStruct e₀₁ e₁₂ e₀₂ → mor e₀₁ ≫ mor e₁₂ = mor e₀₂ := fun h =>
    Over.OverMorphism.ext (nerve.homEquiv_comp (h.map _))
  have hw : nerveLift obj mor hid hcomp ≫ nerveMap (Over.forget t) = w := by
    refine hom_ext_of_app_one fun z => ?_
    refine (congrArg ((nerveMap _).app _)
      (nerveLift_app_edge obj mor hid hcomp (Edge.mk z rfl rfl))).trans ?_
    refine Eq.trans ?_ (((nerve.mk₁_homEquiv_apply
      ((Edge.mk z rfl rfl : Edge (T.δ 1 z) (T.δ 0 z)).map w))).trans
        (ComposableArrows.mk₁_hom _))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let α : Over.forget t ⟶ (Functor.const (Over t)).obj t :=
    { app := fun a => a.hom
      naturality := fun _ _ f => (Over.w f).trans (Category.comp_id _).symm }
  refine ⟨t, nerveLift obj mor hid hcomp ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α, ?_, ?_⟩
  · rw [ι₀_comp_assoc, InfinityCat.ι₀_nerveHomotopy, hw]
  · rw [ι₁_comp_assoc, InfinityCat.ι₁_nerveHomotopy, InfinityCat.nerveMap_const]
    exact comp_const _ _

end SSet

namespace ReducedPoints

variable {k : Type u} [CommRing k] {X : Type (u + 1)} [Category.{u} X]
  (P : X ⥤ CommAlgCat.{u} k) (y : X)

/-- The objects with a morphism to `y` over a reduced algebra of finite type over `P y`. -/
abbrev IndexedOver : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun φ : Over y => isIndex (P.obj y) ((Over.post P).obj φ)

/-- The index of a descended object. -/
def indexedOverIndex : IndexedOver P y ⥤ Index (P.obj y) :=
  (isIndex (P.obj y)).lift (ObjectProperty.ι _ ⋙ Over.post P) fun φ => φ.property

/-- The cocone of the descended objects, with apex `y`. -/
def indexedOverCocone : Cocone (ObjectProperty.ι _ ⋙ Over.forget y : IndexedOver P y ⥤ X) where
  pt := y
  ι :=
    { app := fun φ => φ.obj.hom
      naturality := fun _ _ f => (Over.w f.hom).trans (Category.comp_id _).symm }

/-- The component of the nerve of a cocone at a vertex is its leg. -/
theorem nerveCocone_app_component {J D : Type (u + 1)} [Category.{u} J] [Category.{u} D]
    {G : J ⥤ D} (c : Cocone G) (x : (nerve J : SSet.{u + 1}) _⦋0⦌) :
    (nerveCocone c).app _ ((nerve J : SSet.{u + 1}).σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) =
      ComposableArrows.mk₁ (c.ι.app (nerveEquiv x)) := by
  conv_lhs => rw [← nerveEquiv.symm_apply_apply x]
  exact (component_eq_app_σ _ _).symm.trans (component_nerveHomotopy c.ι (nerveEquiv x))

/-- The nerve of the cocone of descended objects lies over the cocone of the index. -/
theorem nerveCocone_indexedOver_comp :
    nerveCocone (indexedOverCocone P y) ≫ nerveMap P =
      nerveMap (indexedOverIndex P y) ▷ Δ[1] ≫
        nerveCocone (indexForgetCocone (P.obj y)) := by
  refine cylinder_hom_ext ?_ ?_ fun φ => ?_
  · rw [ι₀_nerveCocone_assoc, ι₀_comp_assoc, ι₀_nerveCocone]
    rfl
  · rw [ι₁_nerveCocone_assoc, ι₁_comp_assoc, ι₁_nerveCocone]
    refine Eq.trans ?_ (SSet.comp_const _ _).symm
    exact (SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ (rfl : P.obj y = P.obj y)))
  · refine (congrArg ((nerveMap P).app _) (nerveCocone_app_component _ φ)).trans ?_
    refine Eq.trans ?_ (Eq.symm (nerveCocone_app_component (indexForgetCocone (P.obj y))
      ((nerveMap (indexedOverIndex P y)).app _ φ)))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Edges of a constant map are identities. -/
theorem homEquiv_map_eq_eqToHom {Z : SSet.{u + 1}} {f : Z ⟶ nerve X} {d : X}
    (hf : f = SSet.const (nerveEquiv.symm d)) {a b : Z _⦋0⦌} (e : Edge a b)
    (ha : nerveEquiv (f.app _ a) = d) (hb : nerveEquiv (f.app _ b) = d) :
    nerve.homEquiv (e.map f) = eqToHom ha ≫ eqToHom hb.symm := by
  subst hf
  change eqToHom _ ≫ 𝟙 d ≫ eqToHom _ = _
  erw [Category.id_comp]
  exact (Category.id_comp _).trans (eqToHom_trans _ _).symm

/-- Maps into a nerve that agree after a faithful functor and on vertices are equal. -/
theorem nerve_hom_ext_of_faithful {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {F : C ⥤ D} [F.Faithful] {T : SSet.{u + 1}} {f g : T ⟶ nerve C}
    (h : f ≫ nerveMap F = g ≫ nerveMap F)
    (h₀ : ∀ x : T _⦋0⦌, nerveEquiv (f.app _ x) = nerveEquiv (g.app _ x)) : f = g := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => ?_
  have hobj : ∀ i : Fin (n.unop.len + 1), (f.app n σ).obj i = (g.app n σ).obj i := fun i => by
    have e := h₀ (T.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at e
    exact e
  refine CategoryTheory.Functor.ext hobj fun i j m => F.map_injective ?_
  have hm := Functor.congr_hom (ConcreteCategory.congr_hom (NatTrans.congr_app h n) σ) m
  rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
  exact hm

/-- A morphism to an object, as an object over it, from the edge it gives. -/
theorem over_mk_eq_of_mk₁ {D : Type (u + 1)} [Category.{u} D] {A a a' a'' : D} (f : a ⟶ a'')
    (g : a' ⟶ A) (h : a'' = A) (e : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) :
    Over.mk (f ≫ eqToHom h) = Over.mk g := by
  subst h
  obtain rfl : a = a' := congrArg (fun z : ComposableArrows D 1 => z.obj 0) e
  have := Functor.congr_hom e (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  obtain rfl : f = g := this.trans ((Category.id_comp _).trans (Category.comp_id _))
  simp

/-- The descended object at a vertex of a family of paths lies over the index there. -/
theorem post_over_mk_homotopyEdge {T : SSet.{u + 1}} {H : T ⊗ Δ[1] ⟶ nerve X}
    {b : T ⟶ nerve (Index (P.obj y))}
    (hHP : H ≫ nerveMap P = (b ▷ Δ[1]) ≫ nerveCocone (indexForgetCocone (P.obj y)))
    (x : T _⦋0⦌) (hd : nerveEquiv ((ι₁ ≫ H).app _ x) = y) :
    (Over.post P).obj (Over.mk (nerve.homEquiv (homotopyEdge H x) ≫ eqToHom hd)) =
      (nerveEquiv (b.app _ x)).obj := by
  have hedge : ∀ x : T _⦋0⦌, H.app _ (T.σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) =
      ComposableArrows.mk₁ (nerve.homEquiv (homotopyEdge H x)) := fun x =>
    ((nerve.mk₁_homEquiv_apply (homotopyEdge H x)).trans (ComposableArrows.mk₁_hom _)).symm
  refine Eq.trans (congrArg Over.mk ((P.map_comp _ _).trans
    (congrArg (_ ≫ ·) (eqToHom_map P hd)))) ?_
  refine over_mk_eq_of_mk₁ _ (nerveEquiv (b.app _ x)).obj.hom _ ?_
  refine Eq.trans ?_ (nerveCocone_app_component (indexForgetCocone (P.obj y)) (b.app _ x))
  refine Eq.trans ?_ (congrArg (fun z => (nerveCocone (indexForgetCocone (P.obj y))).app _
    (z, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))) (σ_naturality_apply b 0 x))
  refine Eq.trans ?_ (congrArg
    (fun F : T ⊗ Δ[1] ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) => F.app (op ⦋1⦌)
      ((T.σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) :
        (T ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌)) hHP)
  refine Eq.trans ?_ (congrArg ((nerveMap P).app _) (hedge x)).symm
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The object of an index at a vertex satisfies the index property. -/
theorem isIndex_post_over_mk_homotopyEdge {T : SSet.{u + 1}} {H : T ⊗ Δ[1] ⟶ nerve X}
    {b : T ⟶ nerve (Index (P.obj y))}
    (hHP : H ≫ nerveMap P = (b ▷ Δ[1]) ≫ nerveCocone (indexForgetCocone (P.obj y)))
    (x : T _⦋0⦌) (hd : nerveEquiv ((ι₁ ≫ H).app _ x) = y) :
    isIndex (P.obj y)
      ((Over.post P).obj (Over.mk (nerve.homEquiv (homotopyEdge H x) ≫ eqToHom hd))) :=
  (post_over_mk_homotopyEdge P y hHP x hd).symm ▸ (nerveEquiv (b.app _ x)).property

/-- A family of paths over the indices ending at `y` comes from the descended objects. -/
theorem exists_lift_indexedOver {T : SSet.{u + 1}}
    (u' : T ⟶ Eventual.conePoints (nerveMap P) (nerveCocone (indexForgetCocone (P.obj y)))
      (nerveEquiv.symm y)) :
    ∃ w : T ⟶ nerve (IndexedOver P y),
      (w ▷ Δ[1]) ≫ nerveCocone (indexedOverCocone P y) = Eventual.conePointsEval u' ∧
      w ≫ nerveMap (indexedOverIndex P y) = u' ≫ Eventual.conePointsBase _ _ _ := by
  let H := Eventual.conePointsEval u'
  let b := u' ≫ Eventual.conePointsBase _ _ _
  have hH₁ : ι₁ ≫ H = SSet.const (nerveEquiv.symm y) := Eventual.ι₁_conePointsEval u'
  have hd : ∀ x : T _⦋0⦌, nerveEquiv ((ι₁ ≫ H).app _ x) = y := fun x => by
    rw [hH₁]
    exact Equiv.apply_symm_apply nerveEquiv y
  let φ : T _⦋0⦌ → Over y := fun x =>
    Over.mk (nerve.homEquiv (homotopyEdge H x) ≫ eqToHom (hd x))
  have hedge : ∀ x : T _⦋0⦌, H.app _ (T.σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) =
      ComposableArrows.mk₁ (nerve.homEquiv (homotopyEdge H x)) := fun x =>
    ((nerve.mk₁_homEquiv_apply (homotopyEdge H x)).trans (ComposableArrows.mk₁_hom _)).symm
  have hHP : H ≫ nerveMap P =
      (b ▷ Δ[1]) ≫ nerveCocone (indexForgetCocone (P.obj y)) := Eventual.conePointsEval_comp u'
  have hφ : ∀ x : T _⦋0⦌, (Over.post P).obj (φ x) = (nerveEquiv (b.app _ x)).obj := fun x =>
    post_over_mk_homotopyEdge P y hHP x (hd x)
  let obj : T _⦋0⦌ → IndexedOver P y := fun x =>
    ⟨φ x, isIndex_post_over_mk_homotopyEdge P y hHP x (hd x)⟩
  let mor : ∀ {x x' : T _⦋0⦌}, Edge x x' → (obj x ⟶ obj x') := fun {x x'} e =>
    ObjectProperty.homMk (Over.homMk (nerve.homEquiv (e.map (ι₀ ≫ H))) (by
      change nerve.homEquiv (e.map (ι₀ ≫ H)) ≫ nerve.homEquiv (homotopyEdge H x') ≫ _ = _
      rw [reassoc_of% homEquiv_map_comp_homotopyEdge H e,
        homEquiv_map_eq_eqToHom hH₁ e (hd x) (hd x'), Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
      rfl))
  have hid : ∀ x, mor (Edge.id x) = 𝟙 (obj x) := fun x => ObjectProperty.hom_ext _
    (Over.OverMorphism.ext
      ((congrArg nerve.homEquiv (Edge.map_id x _)).trans (nerve.homEquiv_id _)))
  have hcomp : ∀ {x₀ x₁ x₂ : T _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂},
      Edge.CompStruct e₀₁ e₁₂ e₀₂ → mor e₀₁ ≫ mor e₁₂ = mor e₀₂ := fun h =>
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (nerve.homEquiv_comp (h.map _)))
  let w := nerveLift obj mor hid hcomp
  have hw₀ : w ≫ nerveMap (ObjectProperty.ι _ ⋙ Over.forget y) = ι₀ ≫ H := by
    refine hom_ext_of_app_one fun z => ?_
    refine Eq.trans ?_ (((nerve.mk₁_homEquiv_apply
      ((Edge.mk z rfl rfl : Edge (T.δ 1 z) (T.δ 0 z)).map (ι₀ ≫ H)))).trans
        (ComposableArrows.mk₁_hom _))
    refine (congrArg ((nerveMap _).app _)
      (nerveLift_app_edge obj mor hid hcomp (Edge.mk z rfl rfl))).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨w, cylinder_hom_ext ?_ ?_ fun x => ?_, ?_⟩
  · rw [ι₀_comp_assoc, ι₀_nerveCocone, hw₀]
  · rw [ι₁_comp_assoc, ι₁_nerveCocone]
    exact (SSet.comp_const _ _).trans hH₁.symm
  · change (nerveCocone (indexedOverCocone P y)).app _
      (w.app _ (T.σ 0 x), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) = _
    rw [σ_naturality_apply]
    refine (nerveCocone_app_component _ _).trans ?_
    refine Eq.trans ?_ (hedge x).symm
    have hx : nerveEquiv (w.app _ x) = obj x :=
      (congrArg nerveEquiv (nerveLift_app_zero obj mor hid hcomp x)).trans
        (Equiv.apply_symm_apply _ _)
    rw [hx]
    exact ComposableArrows.mk₁_comp_eqToHom _ _
  · refine nerve_hom_ext_of_faithful (F := (isIndex (P.obj y)).ι ⋙ Over.forget (P.obj y)) ?_
      fun x => ?_
    · change w ≫ nerveMap ((ObjectProperty.ι _ ⋙ Over.forget y) ⋙ P) = _
      rw [show nerveMap ((ObjectProperty.ι (fun φ : Over y =>
          isIndex (P.obj y) ((Over.post P).obj φ)) ⋙ Over.forget y) ⋙ P) =
        nerveMap (ObjectProperty.ι _ ⋙ Over.forget y) ≫ nerveMap P from rfl,
        reassoc_of% hw₀, hHP, ι₀_comp_assoc, ι₀_nerveCocone]
    · refine (congrArg (indexedOverIndex P y).obj
        ((congrArg nerveEquiv (nerveLift_app_zero obj mor hid hcomp x)).trans
          (Equiv.apply_symm_apply _ _))).trans ?_
      exact ObjectProperty.FullSubcategory.ext (hφ x)

/-- **The paths over the indices of a reduced algebra that end at `y` are weakly contractible**
when the descended objects form a filtered category. -/
theorem isContractible_conePoints_of_isFiltered [IsFiltered (IndexedOver P y)] :
    IsContractible (Eventual.conePoints (nerveMap P)
      (nerveCocone (indexForgetCocone (P.obj y))) (nerveEquiv.symm y)) := by
  refine isContractible_of_finite_eqvGen_homotopy fun T _ u' => ?_
  obtain ⟨w, hw, hwb⟩ := exists_lift_indexedOver P y u'
  obtain ⟨t, K, hK₀, hK₁⟩ := exists_homotopy_const_vertex_of_isFiltered w
  let Φ : nerve (IndexedOver P y) ⟶ Eventual.conePoints (nerveMap P)
      (nerveCocone (indexForgetCocone (P.obj y))) (nerveEquiv.symm y) :=
    Eventual.conePointsMk (nerveCocone (indexedOverCocone P y)) (nerveMap (indexedOverIndex P y))
      (nerveCocone_indexedOver_comp P y) (ι₁_nerveCocone _)
  have hΦ : w ≫ Φ = u' := by
    refine Eventual.conePoints_hom_ext ?_ ?_
    · exact (Eventual.conePointsEval_naturality w Φ).symm.trans
        ((congrArg (w ▷ Δ[1] ≫ ·) (Eventual.conePointsEval_mk _ _ _ _)).trans hw)
    · exact (Category.assoc _ _ _).trans
        ((congrArg (w ≫ ·) (Eventual.conePointsMk_base _ _ _ _)).trans hwb)
  refine ⟨Φ.app _ (nerveEquiv.symm t), .rel _ _ ⟨RelativeMorphism.Homotopy.mk (K ≫ Φ) ?_ ?_
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)⟩⟩
  · rw [← Category.assoc, hK₀, hΦ]
    rfl
  · rw [← Category.assoc, hK₁]
    exact SSet.const_comp _ _

omit [Category.{u} X] in
/-- The paths in a prestack in groupoids over the indices of a reduced algebra are weakly
contractible when the points with a morphism to a given one form a filtered category. -/
theorem isContractible_conePoints_pointsProjection (N : DerivedGeometry.ClassicalPrestack k)
    (h : ∀ y : N.obj, IsReduced (N.p.obj y) → IsFiltered (IndexedOver N.p y))
    (A : CommAlgCat.{u} k) [IsReduced A] {y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌}
    (hy : N.pointsProjection.app _ y = nerveEquiv.symm A) :
    IsContractible (Eventual.conePoints N.pointsProjection
      (nerveCocone (indexForgetCocone A)) y) := by
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain rfl : N.p.obj y = A :=
    congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0) hy
  have := h y inferInstance
  exact isContractible_conePoints_of_isFiltered N.p y

end ReducedPoints
