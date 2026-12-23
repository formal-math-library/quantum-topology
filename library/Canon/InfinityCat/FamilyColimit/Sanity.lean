import Canon.InfinityCat.FamilyColimit
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.Lemmas.FurtherTheory.RelativeTensor.OrderedSetting
import Canon.Lemmas.FurtherTheory.RelativeTensor.PointTarget
import Canon.Lemmas.InfinityCat.FamilyColimitOrdered
import Canon.Lemmas.InfinityCat.FamilyColimitUnique
import Canon.Lemmas.InfinityCat.InitialValuedFunctors
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.InfinityCat.ZeroStableCategory

/-!
# Tests for colimits of families of presentable infinity-categories

* Two colimits of a family are equivalent, compatibly with the cocones.
* A single presentable infinity-category is its own colimit, and the colimit of the empty family is
  the point.
* Over a base with a final object every colimit is equivalent to the fibre there, by the cocone.
* In a diagram of complete lattices whose shape has a terminal object the value there is the
  colimit, with the maps of the diagram as the cocone.  So the colimit of an arrow is its target,
  and not its source.  A diagram whose maps do not preserve colimits has no colimit.
* The colimit of the constant family at a complete lattice along an interval is that lattice, with
  the projection as the cocone, and not the point.
* A map of the family into a lattice that moves along coCartesian edges is not a cocone, and
  neither is a map that does not preserve the empty colimit on the fibres.
-/

namespace InfinityCat.FamilyColimitSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  OrderedElements

/-- **Uniqueness**: two colimits of a family are equivalent by a functor that preserves colimits and
carries the one cocone to the other. -/
theorem exists_isEquivalence {R S C C' : SSet.{u}} [R.Quasicategory] {p : R ⟶ S} {j : R ⟶ C}
    {j' : R ⟶ C'} (hj : IsFamilyColimit.{w} p j) (hj' : IsFamilyColimit.{w} p j') :
    ∃ f : C ⟶ C', SSet.PreservesSmallColimits.{w} f ∧ IsEquivalence f ∧
      AreNaturallyEquivalent (j ≫ f) j' :=
  hj.exists_isEquivalence hj'

/-- **A single presentable infinity-category**, as a family over the point, is its own colimit. -/
theorem isFamilyColimit_toPoint {C : SSet.{u}} [C.Quasicategory] (hC : IsPresentable.{w} C) :
    IsFamilyColimit.{w} (stdSimplex.isTerminalObj₀.from C) (𝟙 C) :=
  InfinityCat.isFamilyColimit_toPoint hC

/-- **The last member**: if the base has a final object, a colimit of the family is equivalent to
the fibre over that object, by the cocone. -/
theorem isEquivalence_of_isStronglyFinal {R S C : SSet.{u}} [S.Quasicategory] {p : R ⟶ S}
    {j : R ⟶ C} (hj : IsFamilyColimit.{w} p j) {t : S _⦋0⦌} (ht : IsStronglyFinal t) :
    IsEquivalence ((fibre p t).ι ≫ j) := by
  have := hj.1.1
  have := quasicategory_of_innerFibration p
  obtain ⟨c, hιc, hc⟩ := exists_isFamilyColimit_of_isStronglyFinal ht hj.1 hj.2.1 hj.2.2.1
  obtain ⟨f, -, hf, e⟩ := hc.exists_isEquivalence hj
  have e' := e.comp_left (fibre p t).ι
  rw [← Category.assoc, hιc, Category.id_comp] at e'
  exact hf.of_areNaturallyEquivalent e'

attribute [local instance 2000] Preorder.smallCategory

/-- **The empty family** has the point as its colimit. -/
theorem isFamilyColimit_empty {R : SSet.{u}} (hR : IsInitial R) :
    IsFamilyColimit.{w} (𝟙 R) (hR.to (nerve PUnit.{u + 1})) := by
  have h₀ : ∀ n, IsEmpty (R.obj n) := fun n =>
    ⟨fun x => ((hR.to ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).app n x).2⟩
  refine ⟨isCoCartesianFibration_id R, fun s => (h₀ _).elim s, fun s => (h₀ _).elim s,
    ⟨inferInstance, ZeroCategory.isPresentable⟩,
    ⟨fun s => (h₀ _).elim s, fun e => (h₀ _).elim e⟩, fun E _ hE => ?_⟩
  have hr : Subcomplex.range ((colimitPreservingMaps.{w} (nerve PUnit.{u + 1}) E).ι ≫
      (MonoidalClosed.pre (hR.to (nerve PUnit.{u + 1}))).app E) ≤ familyCocones.{w} (𝟙 R) E :=
    range_le_fullSubcomplex _ fun v => ⟨fun s => (h₀ _).elim s, fun e => (h₀ _).elim e⟩
  obtain ⟨z, hz⟩ := FurtherTheory.exists_isHomInitial_of_hasSmallColimits hE.1
  refine ⟨Subcomplex.lift _ hr, Subcomplex.lift_ι _ _, isEquivalence_of_initialValued ?_ ?_
    (fun F hF a => ?_) (fun F hF b => (h₀ _).elim b) _⟩
  · exact ⟨homVertexEquiv _ E (SSet.const z), show SSet.PreservesSmallColimits.{w} _ by
      rw [Equiv.symm_apply_apply]
      exact preservesSmallColimits_const_of_isHomInitial hz⟩
  · exact ⟨homVertexEquiv R E (hR.to E), fun s => (h₀ _).elim s, fun e => (h₀ _).elim e⟩
  · exact isHomInitial_app_of_preservesSmallColimits hF
      (isZeroVertex_of_isTerminal ZeroCategory.isTerminalPoint a).1

/-- An isomorphism preserves small colimits. -/
theorem preservesSmallColimits_of_isIso {X Y : SSet.{0}} (F : X ⟶ Y) [IsIso F] :
    SSet.PreservesSmallColimits.{1} F :=
  fun _ _ _ _ hc => mapsToColimit_of_isIso F hc

/-- An equivalence of partial orders is surjective. -/
theorem surjective_of_isEquivalence {P Q : Type} [Category.{0} P] [Category.{0} Q] [Quiver.IsThin Q]
    (hQ : ∀ x y : Q, (x ≅ y) → x = y) {g : nerve P ⟶ nerve Q} (hg : IsEquivalence g) :
    Function.Surjective (g.app (op ⦋0⦌)) := by
  obtain ⟨-, -, G, -, hG⟩ := hg
  exact fun y => ⟨G.app _ y,
    congrArg (fun φ => φ.app _ y) (eq_of_areNaturallyEquivalent_nerve hQ hG)⟩

section Diagrams

variable {B : Type} [Category.{0} B] (F : B ⥤ PartOrd.{0})

/-- The elements over an object of the shape are the value of the diagram. -/
def valueIso (b : B) : nerve (Fibre F b) ≅ nerve (F.obj b) where
  hom := nerveMap { obj := Fibre.val, map := fun h => homOfLE h.down }
  inv := nerveMap { obj := Fibre.mk, map := fun h => ⟨leOfHom h⟩ }

/-- **Diagrams of complete lattices.**  If the shape has a terminal object, the value there is the
colimit, with the maps of the diagram as the cocone. -/
theorem isFamilyColimit_toTerminal (hF : ∀ b (U : Set (F.obj b)), ∃ a, IsLUB U a)
    (hf : ∀ ⦃b b' : B⦄ (f : b ⟶ b') U a, IsLUB U a → IsLUB (F.map f '' U) (F.map f a)) {t : B}
    (ht : IsTerminal t) : IsFamilyColimit.{1} (nerveMap (π F)) (nerveMap (toTerminal F ht)) := by
  refine OrderedElements.isFamilyColimit_toTerminal F ht (fun b => ?_) fun b b' f => ?_
  · exact (IsEquivalence.isPresentable_iff (isEquivalence_of_isIso (valueIso F b).hom)).2
      ((PresentableCategorySanity.isPresentable_succ_nerve_iff _).2 (hF b))
  · have h := FurtherTheory.OrderedSetting.preservesSmallColimits_nerveMap.{1}
      (F.map f).hom.monotone (hf f)
    have e : nerveMap (pushFunctor F f) = (valueIso F b).hom ≫
        nerveMap (F.map f).hom.monotone.functor ≫ (valueIso F b').inv :=
      nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ rfl
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_of_isIso _)
      (PresentableObj.preservesSmallColimits_comp h (preservesSmallColimits_of_isIso _))

end Diagrams

/-- The diagram of a monotone map. -/
abbrev arrow {L M : Type} [PartialOrder L] [PartialOrder M] (f : L →o M) : Fin 2 ⥤ PartOrd.{0} :=
  ComposableArrows.mk₁ (PartOrd.ofHom f)

/-- **The colimit of an arrow** `f : L ⟶ M` of complete lattices is its target, with `f` and the
identity as the cocone. -/
theorem isFamilyColimit_arrow {L M : Type} [CompleteLattice L] [CompleteLattice M] (f : L →o M)
    (hf : ∀ U, f (sSup U) = sSup (f '' U)) : IsFamilyColimit.{1} (nerveMap (π (arrow f)))
      (nerveMap (toTerminal (arrow f) (isTerminalTop : IsTerminal (⊤ : Fin 2)))) := by
  refine isFamilyColimit_toTerminal _ (fun b U => ?_) (fun b b' g U a ha => ?_) _
  · match b with
    | 0 => exact ⟨sSup (α := L) U, isLUB_sSup (α := L) U⟩
    | 1 => exact ⟨sSup (α := M) U, isLUB_sSup (α := M) U⟩
  · have hid : ∀ b (g : b ⟶ b) (U : Set ((arrow f).obj b)) a, IsLUB U a →
        IsLUB ((arrow f).map g '' U) ((arrow f).map g a) := fun b g U a ha => by
      rw [Subsingleton.elim g (𝟙 b), CategoryTheory.Functor.map_id]
      simpa using ha
    match b, b' with
    | 0, 0 => exact hid 0 g U a ha
    | 1, 1 => exact hid 1 g U a ha
    | 0, 1 =>
      obtain rfl : a = sSup (α := L) U := IsLUB.unique (α := L) ha (isLUB_sSup (α := L) U)
      exact show IsLUB (f '' U) (f (sSup U)) from (hf U).symm ▸ isLUB_sSup _
    | 1, 0 => exact absurd (leOfHom g) (by decide)

/-- **It is not its source** `L` if `L` is the point and `M` is the lattice of truth values. -/
theorem not_isFamilyColimit_source
    (j : nerve (OrderedElements (arrow (⟨fun _ => ⊥, fun _ _ _ => le_rfl⟩ : PUnit.{1} →o Bool))) ⟶
      nerve PUnit.{1}) : ¬ IsFamilyColimit.{1} (nerveMap (π (arrow _))) j := fun h => by
  obtain ⟨g, -, hg, -⟩ := h.exists_isEquivalence (isFamilyColimit_arrow _ fun U =>
    (sSup_eq_bot.2 (by rintro _ ⟨_, _, rfl⟩; rfl)).symm)
  have hs := surjective_of_isEquivalence
    (fun x y e => Fibre.ext (le_antisymm e.hom.down e.inv.down)) hg
  obtain ⟨x, hx⟩ := hs (nerveEquiv.symm ⟨(false : Bool)⟩)
  obtain ⟨y, hy⟩ := hs (nerveEquiv.symm ⟨(true : Bool)⟩)
  have hxy : x = y := ComposableArrows.ext₀ rfl
  have e := congrArg (fun z => Fibre.val (nerveEquiv z)) (hx.symm.trans (hxy ▸ hy))
  exact Bool.false_ne_true e

/-- **The maps of a diagram have to preserve colimits.**  Otherwise there is no colimit. -/
theorem not_isFamilyColimit_top {C : SSet.{0}}
    (j : nerve (OrderedElements (arrow (⟨fun _ => ⊤, fun _ _ _ => le_rfl⟩ : PUnit.{1} →o Bool))) ⟶
      C) : ¬ IsFamilyColimit.{1} (nerveMap (π (arrow _))) j := fun h => by
  let F := arrow (⟨fun _ => ⊤, fun _ _ _ => le_rfl⟩ : PUnit.{1} →o Bool)
  let g : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have hT := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_of_isIso (fibreIso F 0).hom) (PresentableObj.preservesSmallColimits_comp
      (h.2.2.1 _ _ _ _ (isAssociatedFunctor_pushMap F g))
        (preservesSmallColimits_of_isIso (fibreIso F 1).inv))
  have e : (fibreIso F 0).hom ≫ pushMap F g ≫ (fibreIso F 1).inv = nerveMap (pushFunctor F g) := by
    simp [pushMap]
  rw [e] at hT
  have hi := isHomInitial_app_of_preservesSmallColimits hT
    ((isHomInitial_nerve_iff_isInitial (⟨PUnit.unit⟩ : Fibre F 0)).2
      ⟨IsInitial.ofUniqueHom (fun _ => ⟨le_rfl⟩) fun _ _ => rfl⟩)
  obtain ⟨hi⟩ := (isHomInitial_nerve_iff_isInitial (⟨(⊤ : Bool)⟩ : Fibre F 1)).1 hi
  exact absurd (show (⊤ : Bool) ≤ ⊥ from (hi.to ⟨(⊥ : Bool)⟩).down) (by decide)

section Constant

variable (L : Type) [CompleteLattice L]

/-- The vertex of the nerve of a preorder at an element. -/
abbrev pt {P : Type} [Preorder P] (x : P) : (nerve P) _⦋0⦌ := nerveEquiv.symm x

/-- The projection of the product with the interval to the interval. -/
def proj : nerve (L × Fin 2) ⟶ nerve (Fin 2) :=
  nerveMap (Monotone.functor (f := fun x : L × Fin 2 => x.2) fun _ _ h => h.2)

/-- The projection of the product with the interval to the lattice. -/
def collapse : nerve (L × Fin 2) ⟶ nerve L :=
  nerveMap (Monotone.functor (f := fun x : L × Fin 2 => x.1) fun _ _ h => h.1)

variable {L}

/-- The copy of the lattice over an end of the interval. -/
def incl (i : Fin 2) : nerve L ⟶ nerve (L × Fin 2) :=
  nerveMap (Monotone.functor (f := fun x : L => (x, i)) fun _ _ h => ⟨h, le_rfl⟩)

/-- The lattice is the fibre over an end of the interval. -/
noncomputable def fibreIso (i : Fin 2) : nerve L ≅ (fibre (proj L) (pt i) : SSet.{0}) where
  hom := Subcomplex.lift (incl i) (range_le_fibre _ _ _
    (SSet.nerve_hom_ext_of_vertices fun _ => ComposableArrows.ext₀ rfl))
  inv := (fibre (proj L) (pt i)).ι ≫ collapse L
  hom_inv_id := SSet.nerve_hom_ext_of_vertices fun _ => ComposableArrows.ext₀ rfl
  inv_hom_id := by
    rw [← cancel_mono (fibre (proj L) (pt i)).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp]
    exact SSet.nerve_hom_ext_of_vertices fun k => ComposableArrows.ext₀ (Prod.ext rfl
      (congrArg (fun z : (nerve (Fin 2)) _⦋0⦌ => (nerveEquiv z : Fin 2))
        ((vertex_mem_fibre_iff _ _ _).1 k.2)).symm)

/-- An edge of the product is coCartesian exactly when its lattice coordinate does not move. -/
theorem isCoCartesianEdge_proj_iff {x y : L × Fin 2} (φ : x ⟶ y) :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ φ) ↔ y.1 ≤ x.1 := by
  rw [proj, isCoCartesianEdge_nerveMap_mk₁_iff]
  constructor
  · intro h
    obtain ⟨k, -, -⟩ := h (z := (x.1, y.2)) (homOfLE ⟨le_rfl, (leOfHom φ).2⟩) (𝟙 y.2)
      (Subsingleton.elim _ _)
    exact (leOfHom k).1
  · intro h z g w _
    exact ⟨homOfLE ⟨h.trans (leOfHom g).1, leOfHom w⟩,
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩

/-- A coCartesian edge keeps its lattice coordinate. -/
theorem fst_eq_of_isCoCartesianEdge {e : (nerve (L × Fin 2)) _⦋1⦌}
    (he : IsCoCartesianEdge (proj L) e) : (e.obj 0).1 = (e.obj 1).1 := by
  have h : e = ComposableArrows.mk₁ e.hom :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  rw [h] at he
  exact le_antisymm (leOfHom e.hom).1 ((isCoCartesianEdge_proj_iff _).1 he)

/-- Every element of the product is below the one over the end of the interval. -/
def slide : 𝟭 (L × Fin 2) ⟶ Monotone.functor (f := fun x : L × Fin 2 => (x.1, (1 : Fin 2)))
    fun _ _ h => ⟨h.1, le_rfl⟩ where
  app x := homOfLE ⟨le_rfl, Fin.le_last x.2⟩

/-- **The constant family** at a complete lattice along the interval has this lattice as its
colimit. -/
theorem isFamilyColimit_collapse : IsFamilyColimit.{1} (proj L) (collapse L) := by
  have hL := PresentableCategorySanity.isPresentable_succ_nerve_of_completeLattice L
  have hp : IsCoCartesianFibration (proj L) := by
    refine ⟨innerFibration_nerveMap _, fun x f hf => ?_⟩
    have h₁ : f.obj 0 = (nerveEquiv x : L × Fin 2).2 :=
      congrArg (fun z : (nerve (Fin 2)) _⦋0⦌ => (nerveEquiv z : Fin 2)) hf
    refine ⟨ComposableArrows.mk₁ (homOfLE (show (nerveEquiv x : L × Fin 2) ≤
      ((nerveEquiv x : L × Fin 2).1, f.obj 1) from ⟨le_rfl, h₁ ▸ leOfHom f.hom⟩)),
      ComposableArrows.ext₀ rfl, ?_, (isCoCartesianEdge_proj_iff _).2 le_rfl⟩
    exact ComposableArrows.ext₁ h₁.symm rfl (Subsingleton.elim _ _)
  refine isFamilyColimit_of_homotopy hp (fun s => ?_) (fun s t f T hT => ?_) ⟨inferInstance, hL⟩
    (preservesSmallColimits_of_isIso (fibreIso (L := L) 1).hom) (h := nerveHomotopy slide)
    (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _) (fun x => ?_) ?_ ⟨fun s => ?_, fun e he => ?_⟩
  · obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective s
    have := quasicategory_of_iso (fibreIso (L := L) i)
    exact ⟨this, (IsEquivalence.isPresentable_iff (isEquivalence_of_isIso (fibreIso i).hom)).1 hL⟩
  · obtain ⟨h, ⟨-, hh⟩, h₀, h₁⟩ := hT
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective s
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective t
    have e : T ≫ (fibreIso j).inv = (fibreIso i).inv := by
      refine SSet.nerve_hom_ext_of_vertices fun k => ?_
      have a := δ_one_component h k
      have b := δ_zero_component h k
      rw [h₀] at a
      rw [h₁] at b
      refine ((congrArg ((collapse L).app _) b).symm.trans ?_).trans
        (congrArg ((collapse L).app _) a)
      exact ComposableArrows.ext₀ (fst_eq_of_isCoCartesianEdge (hh k)).symm
    rw [(Iso.comp_inv_eq _).1 e]
    exact preservesSmallColimits_of_isIso _
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    rw [component_nerveHomotopy]
    exact (isCoCartesianEdge_proj_iff _).2 le_rfl
  · exact SSet.nerve_hom_ext_of_vertices fun _ => ComposableArrows.ext₀ rfl
  · obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective s
    exact preservesSmallColimits_of_isIso (fibreIso i).inv
  · have : (collapse L).app _ e = ComposableArrows.mk₁ (𝟙 (e.obj 0).1) :=
      ComposableArrows.ext₁ rfl (fst_eq_of_isCoCartesianEdge he).symm (Subsingleton.elim _ _)
    obtain ⟨I⟩ := this ▸ isInvertibleEdge_nerve_mk₁ (𝟙 (e.obj 0).1)
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- The point is not the colimit of the constant family at the lattice of truth values. -/
theorem not_isFamilyColimit_point (j : nerve (Bool × Fin 2) ⟶ nerve PUnit.{1}) :
    ¬ IsFamilyColimit.{1} (proj Bool) j := fun h => by
  obtain ⟨g, -, hg, -⟩ := h.exists_isEquivalence isFamilyColimit_collapse
  have hs := surjective_of_isEquivalence (fun x y e => le_antisymm (leOfHom e.hom) (leOfHom e.inv))
    hg
  obtain ⟨x, hx⟩ := hs (pt false)
  obtain ⟨y, hy⟩ := hs (pt true)
  have hxy : x = y := ComposableArrows.ext₀ rfl
  exact Bool.false_ne_true (nerveEquiv.symm.injective (hx.symm.trans (hxy ▸ hy)))

variable (L)

/-- The map that is the bottom element over `0` and the projection over `1`. -/
def twist : nerve (L × Fin 2) ⟶ nerve L :=
  nerveMap (Monotone.functor (f := fun x : L × Fin 2 => if x.2 = 0 then ⊥ else x.1) fun x y h => by
    by_cases hx : x.2 = 0
    · simp [hx]
    · have hy : y.2 ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h.2) (Fin.zero_le _))
      simpa [hx, hy] using h.1)

/-- A map that moves along a coCartesian edge is not a cocone. -/
theorem not_isFamilyCocone_twist : ¬ IsFamilyCocone.{1} (proj Bool) (twist Bool) := fun h => by
  obtain ⟨g, -, -, -⟩ := h.2 (ComposableArrows.mk₁ (homOfLE
    (show ((true, 0) : Bool × Fin 2) ≤ (true, 1) from ⟨le_rfl, Fin.zero_le _⟩)))
    ((isCoCartesianEdge_proj_iff _).2 le_rfl)
  exact absurd (leOfHom (nerve.homEquiv g)) (by decide)

/-- The map constant at the top element is not a cocone: it does not preserve the empty
colimit. -/
theorem not_isFamilyCocone_top :
    ¬ IsFamilyCocone.{1} (proj Bool) (SSet.const (pt (⊤ : Bool))) := fun h => by
  have h' := isHomInitial_app_of_preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_of_isIso (fibreIso (L := Bool) 0).hom) (h.1 (pt (0 : Fin 2))))
    ((isHomInitial_nerve_iff_isInitial (⊥ : Bool)).2 ⟨isInitialBot⟩)
  obtain ⟨hi⟩ := (isHomInitial_nerve_iff_isInitial (⊤ : Bool)).1
    ((SSet.const_app_vertex (pt ⊤) (pt ⊥) : (SSet.const _ : nerve Bool ⟶ nerve Bool).app _ _ = _) ▸
      h')
  exact absurd (leOfHom (hi.to (⊥ : Bool))) (by decide)

end Constant

end InfinityCat.FamilyColimitSanity
