import Canon.InfinityCat.PresentableFibration
import Canon.Lemmas.FurtherTheory.RelativeTensor.OrderedSetting
import Canon.Lemmas.FurtherTheory.RelativeTensor.ZeroFactor
import Canon.Lemmas.InfinityCat.FamilyColimitOrdered
import Canon.Lemmas.SatakeTheory.NerveCartesian

/-!
# Families of finite ordered sets

Cartesian edges in the family of a diagram of ordered sets, and the values of functors that invert
them and preserve colimits on the members.
-/

namespace ComplementaryLemmas.OrderedCocone

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat InfinityCat.OrderedElements

attribute [local instance 2000] Preorder.smallCategory

variable {B : Type} [SmallCategory B] {F : B ⥤ PartOrd.{0}}

/-- A morphism is Cartesian if its source is the greatest element that its base morphism carries
below its target. -/
theorem isCartesianEdge_of_forall_le {x y : OrderedElements F} (φ : x ⟶ y)
    (h : ∀ a, F.map φ.1 a ≤ y.val → a ≤ x.val) :
    SSet.IsCartesianEdge (nerveMap (π F)) (ComposableArrows.mk₁ φ) := by
  rw [SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff]
  intro z g w hw
  exact ⟨⟨w, h _ (le_trans (le_of_eq
    ((map_map_apply F w φ.1 z.val).trans (congrArg (fun ψ => F.map ψ z.val) hw))) g.2)⟩,
      ⟨rfl, Subtype.ext hw⟩, fun k hk => Subtype.ext hk.1⟩

/-- The family is a Cartesian fibration if such greatest elements exist. -/
theorem isCartesianFibration_of_exists
    (h : ∀ ⦃b c : B⦄ (w : b ⟶ c) (a : F.obj c), ∃ x, F.map w x ≤ a ∧ ∀ y, F.map w y ≤ a → y ≤ x) :
    InfinityCat.IsCartesianFibration (nerveMap (π F)) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨b, c, w, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨⟨c', a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = c' := congrArg (fun s : ComposableArrows B 0 => s.obj 0) hxf
  subst hc
  obtain ⟨x, hx, h⟩ := h w a
  let φ : (⟨b, x⟩ : OrderedElements F) ⟶ ⟨c, a⟩ := ⟨w, hx⟩
  exact ⟨ComposableArrows.mk₁ φ, ComposableArrows.ext₀ rfl,
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm,
    (isCartesianEdge_iff_isCoCartesianEdge_op _).1 (isCartesianEdge_of_forall_le φ h)⟩

/-- The elements over an object of the shape are the value of the diagram. -/
def valueIso (F : B ⥤ PartOrd.{0}) (b : B) : nerve (Fibre F b) ≅ nerve (F.obj b) where
  hom := nerveMap { obj := Fibre.val, map := fun h => homOfLE h.down }
  inv := nerveMap { obj := Fibre.mk, map := fun h => ⟨leOfHom h⟩ }

/-- In a finite chain the supremum of a nonempty set lies in it. -/
theorem isLUB_mem {P : Type} [PartialOrder P] [Finite P] (h : ∀ x y : P, x ≤ y ∨ y ≤ x) {U : Set P}
    {a : P} (ha : IsLUB U a) (hU : U.Nonempty) : a ∈ U := by
  obtain ⟨m, hm, hmax⟩ := U.toFinite.exists_maximal hU
  have : IsLUB U m := ⟨fun x hx => (h x m).elim id fun h' => hmax hx h', fun z hz => hz hm⟩
  exact ha.unique this ▸ hm

/-- A finite chain with a least element is presentable. -/
theorem isPresentable_nerve_of_finite {P : Type} [PartialOrder P] [Finite P]
    (h : ∀ x y : P, x ≤ y ∨ y ≤ x) {o : P} (ho : ∀ x, o ≤ x) :
    InfinityCat.IsPresentable.{1} (nerve P) :=
  isPresentable_nerve_of_forall_exists_le.{1, 0} (fun U => by
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨o, fun _ h => h.elim, fun z _ => ho z⟩
    · obtain ⟨m, hm, hmax⟩ := U.toFinite.exists_maximal hU
      exact ⟨m, fun x hx => (h x m).elim id fun h' => hmax hx h', fun z hz => hz hm⟩)
    fun _ U b hU hb hx => ⟨b, isLUB_mem h hb hU, hx⟩

/-- **The colimit of a diagram of finite chains** whose maps preserve the least elements and whose
shape has a terminal object. -/
theorem isFamilyColimit_toTerminal_of_finite [∀ b, Finite (F.obj b)]
    (h : ∀ (b : B) (x y : F.obj b), x ≤ y ∨ y ≤ x) (o : ∀ b, F.obj b) (ho : ∀ b x, o b ≤ x)
    (hmap : ∀ ⦃b c : B⦄ (w : b ⟶ c), F.map w (o b) = o c) {t : B} (ht : IsTerminal t) :
    IsFamilyColimit.{1} (nerveMap (π F)) (nerveMap (toTerminal F ht)) := by
  have hi : ∀ {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f], SSet.PreservesSmallColimits.{1} f :=
    fun f _ _ _ _ _ hc => mapsToColimit_of_isIso f hc
  refine isFamilyColimit_toTerminal F _ (fun b =>
    (IsEquivalence.isPresentable_iff (isEquivalence_of_isIso (valueIso F b).hom)).2
      (isPresentable_nerve_of_finite (h b) (ho b))) fun b c w => ?_
  have hw : ∀ U a, IsLUB U a → IsLUB (F.map w '' U) (F.map w a) := fun U a ha => by
    rcases U.eq_empty_or_nonempty with rfl | hU
    · obtain rfl : a = o b := ha.unique ⟨fun _ h => h.elim, fun z _ => ho b z⟩
      rw [Set.image_empty, hmap w]
      exact ⟨fun _ h => h.elim, fun z _ => ho c z⟩
    · exact ⟨Set.forall_mem_image.2 fun x hx => (F.map w).hom.monotone (ha.1 hx),
        fun z hz => hz ⟨a, isLUB_mem (h b) ha hU, rfl⟩⟩
  have e : nerveMap (pushFunctor F w) = (valueIso F b).hom ≫
      nerveMap (F.map w).hom.monotone.functor ≫ (valueIso F c).inv :=
    nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ rfl
  rw [e]
  exact PresentableObj.preservesSmallColimits_comp (hi _)
    (PresentableObj.preservesSmallColimits_comp
      (FurtherTheory.OrderedSetting.preservesSmallColimits_nerveMap.{1} _ hw) (hi _))

variable {E : SSet.{0}} {G : nerve (OrderedElements F) ⟶ E}

/-- A functor that preserves colimits on a member carries its least element to an initial object. -/
theorem isHomInitial_app_of_forall_le {b : B} (hG : SSet.PreservesSmallColimits.{1}
    ((fibre (nerveMap (π F)) (nerveEquiv.symm b)).ι ≫ G)) {a : F.obj b} (ha : ∀ x, a ≤ x) :
    IsHomInitial E (G.app _ (nerveEquiv.symm ⟨b, a⟩)) := by
  have hi : SSet.PreservesSmallColimits.{1} (fibreIso F b).hom :=
    fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc
  have hb := PresentableObj.preservesSmallColimits_comp hi hG
  rw [← Category.assoc, fibreIso_hom_ι] at hb
  have h := isHomInitial_app_of_preservesSmallColimits hb
    ((isHomInitial_nerve_iff_isInitial (⟨a⟩ : Fibre F b)).2
      ⟨IsInitial.ofUniqueHom (fun y => ⟨ha y.val⟩) fun _ _ => Subsingleton.elim _ _⟩)
  have e : (nerveMap (fibreIncl F b)).app (op ⦋0⦌) (nerveEquiv.symm ⟨a⟩) =
    nerveEquiv.symm ⟨b, a⟩ := ComposableArrows.ext₀ rfl
  exact (congrArg (fun x => IsHomInitial E (G.app _ x)) e).mp h

/-- The source of a morphism whose value is invertible has an initial value if the target has. -/
theorem isHomInitial_app_of_isInvertibleEdge [Quasicategory E] {x y : OrderedElements F}
    (φ : x ⟶ y) (hφ : InfinityCat.IsInvertibleEdge
      (Edge.mk' (G.app (op ⦋1⦌) (ComposableArrows.mk₁ φ))))
    (hy : IsHomInitial E (G.app _ (nerveEquiv.symm y))) :
    IsHomInitial E (G.app _ (nerveEquiv.symm x)) :=
  FurtherTheory.isHomInitial_of_isInvertibleEdge
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' (G.app _ (ComposableArrows.mk₁ φ))) rfl hφ :
      InfinityCat.IsInvertibleEdge ((nerve.edgeMk φ).map G)) hy

end ComplementaryLemmas.OrderedCocone
