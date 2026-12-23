import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.OperadicNerveSegal

/-!
# The families of unions of cubes form a symmetric monoidal ∞-category

The map from the families of unions of cubes to pointed finite sets is a coCartesian fibration,
and it satisfies the Segal condition: the families of unions of cubes are the operadic nerve of
the topological category of unions of cubes and rectilinear embeddings.

## Main definitions and results

* `FactorizationHomology.isCoCartesianFibration_cubeFamilies`.
* `FactorizationHomology.CubeObj n`: the topological category of unions of cubes.
* `FactorizationHomology.CubeObj.nerveIso`: its operadic nerve is the nerve of the families.
* `FactorizationHomology.isSymmetricMonoidal_cubeFamilies`.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The families of unions of cubes are a quasicategory. -/
theorem quasicategory_cubeFamilies (n : ℕ) : Quasicategory (cubeFamilies.{w} n : SSet.{w}) := by
  have : ∀ a b : RectFam.{w} n, KanComplex (SimplicialCategory.sHom a b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  exact quasicategory_of_iso RectFam.nerveIso

/-- Every map of pointed finite sets lifts to a coCartesian edge of families of unions of cubes
from every family over its source. -/
theorem isCoCartesianFibration_cubeFamilies (n : ℕ) :
    IsCoCartesianFibration (cubeFamilies.proj.{w} n) := by
  have := quasicategory_cubeFamilies.{w} n
  refine ⟨innerFibration_of_quasicategory_nerve (D := FinPtd.{w}) _, fun x f hf => ?_⟩
  obtain ⟨v, hv⟩ := x
  obtain ⟨X, rfl⟩ : ∃ X : FrFam.{w} n, v = FrOp.vertex X := ⟨_, (FrOp.vertex_family v).symm⟩
  obtain ⟨⟨m⟩, P⟩ := X
  obtain ⟨k, rfl⟩ : ∃ k : Fin m → ℕ, P = fun i => Sum.inl (k i) := by
    choose k hk using (vertex_mem_cubeFamilies_iff _).1 hv
    exact ⟨k, funext hk⟩
  have hf' : NFin.δ 1 f = NFin.pt m := hf.trans (FrOp.proj_vertex _)
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  obtain ⟨N, g, hg, -, hi, hc⟩ := exists_isCoCartesianEdge_cubeFamilies.{w} (n := n) k α
  refine ⟨⟨_, hg⟩, Subtype.ext (FrOp.δ_one_ofNerve_app_mk₁ g), ?_, hc⟩
  refine (FrOp.proj_app_edge g).trans ?_
  exact congrArg (fun φ : FinPtd.of.{w} m ⟶ FinPtd.of l => ComposableArrows.mk₁ φ) hi

/-- A union of cubes, as an object of the category of unions of cubes and rectilinear
embeddings: the number of its cubes. -/
def CubeObj (_n : ℕ) : Type 1 := ULift.{1} ℕ

namespace CubeObj

instance instCategory : Category.{0} (CubeObj n) where
  Hom a b := {ε : Emb1 (Sum.inl a.down : Piece n) (Sum.inl b.down) // ε.IsRect}
  id _ := ⟨Emb1.id _, IsRectPair.id _⟩
  comp f g := ⟨g.1.comp f.1, (EmbClass.rect n).comp_mem (e := f.1) (e' := g.1) f.2 g.2⟩
  id_comp f := Subtype.ext (Emb1.comp_id f.1)
  comp_id f := Subtype.ext (Emb1.id_comp f.1)
  assoc f g h := Subtype.ext (Emb1.comp_assoc h.1 g.1 f.1).symm

instance instTopologicalSpaceHom (a b : CubeObj n) : TopologicalSpace (a ⟶ b) :=
  inferInstanceAs (TopologicalSpace {ε : Emb1 (Sum.inl a.down : Piece n) (Sum.inl b.down) //
    ε.IsRect})

/-- Composition of rectilinear embeddings is continuous. -/
theorem continuous_comp (a b c : CubeObj n) :
    Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2 :=
  Continuous.subtype_mk ((Emb1.continuous_comp _ _ _).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))) _

/-- The points of a union of cubes. -/
def points (n : ℕ) : CubeObj n ⥤ Type where
  obj a := Fin a.down × Cube n
  map f := ↾fun p => f.1.map p
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The category of finite families of unions of cubes. -/
abbrev Families (n : ℕ) : Type 1 :=
  OperadicNerve.Fam (points n) (continuous_comp (n := n))

/-- The families of unions of cubes of a family in the category of unions of cubes. -/
def toRect (X : Families n) : RectFam.{1} n :=
  RectFam.cubes fun i => (X.2 i).down

/-- The slot of a component. -/
def toSlot {X Y : Families n} {i : Fin X.1} (c : OperadicNerve.Fam.Component X Y i) :
    FrFam.Slot (Sum.inl (X.2 i).down : Piece n) (toRect Y).1 :=
  Sum.map id (fun p => ⟨p.1, p.2.1⟩) c

/-- The component of a rectilinear slot. -/
def ofSlot {X Y : Families n} {i : Fin X.1}
    (s : {s : FrFam.Slot (Sum.inl (X.2 i).down : Piece n) (toRect Y).1 // s.IsRect}) :
    OperadicNerve.Fam.Component X Y i :=
  match s with
  | ⟨Sum.inl _, _⟩ => Sum.inl PUnit.unit
  | ⟨Sum.inr p, h⟩ => Sum.inr ⟨p.1, ⟨p.2, h⟩⟩

/-- Rectilinear slots and components are the same space. -/
def slotHomeomorph {X Y : Families n} (i : Fin X.1) :
    OperadicNerve.Fam.Component X Y i ≃ₜ
      {s : FrFam.Slot (Sum.inl (X.2 i).down : Piece n) (toRect Y).1 // s.IsRect} where
  toFun c := ⟨toSlot c, by rcases c with u | ⟨j, f⟩; exacts [trivial, f.2]⟩
  invFun := ofSlot
  left_inv c := by rcases c with u | ⟨j, f⟩ <;> rfl
  right_inv := by
    rintro ⟨u | ⟨j, e⟩, h⟩
    · rfl
    · rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_sum_dom.2
      ⟨continuous_inl.congr fun _ => rfl, continuous_sigma fun j => ?_⟩) _
    exact ((continuous_inr (X := PUnit.{1})).comp ((continuous_sigmaMk
      (σ := fun j' => Emb1 (Sum.inl (X.2 i).down : Piece n) ((toRect Y).1.piece j')) (i := j)).comp
        continuous_subtype_val)).congr fun _ => rfl
  continuous_invFun := by
    have hI : Topology.IsInducing (toSlot (X := X) (Y := Y) (i := i)) :=
      (SumMapEmbedding.isEmbedding_sumMap (Topology.IsEmbedding.id (X := PUnit.{1}))
        ((Topology.isEmbedding_sigmaMap (f₁ := (_root_.id : Fin Y.1 → Fin Y.1))
          (σ := fun j => X.2 i ⟶ Y.2 j)
          (τ := fun j => Emb1 (Sum.inl (X.2 i).down : Piece n) (Sum.inl (Y.2 j).down))
          (f₂ := fun _ f => f.1) Function.injective_id).2
            fun _ => Topology.IsEmbedding.subtypeVal)).isInducing
    refine hI.continuous_iff.2 (continuous_subtype_val.congr ?_)
    rintro ⟨u | ⟨j, e⟩, h⟩ <;> rfl

/-- A morphism of families of unions of cubes as a rectilinear morphism. -/
def toRectHom {X Y : Families n} (F : X ⟶ Y) : toRect X ⟶ toRect Y :=
  ⟨⟨fun i => toSlot (F.1 i), fun i i' j e e' hne h h' => by
      replace h : toSlot (F.1 i) = Sum.inr ⟨j, e⟩ := h
      replace h' : toSlot (F.1 i') = Sum.inr ⟨j, e'⟩ := h'
      rcases hF : F.1 i with u | ⟨a, f⟩
      · rw [hF] at h
        exact (Sum.inl_ne_inr h).elim
      rcases hF' : F.1 i' with u | ⟨a', f'⟩
      · rw [hF'] at h'
        exact (Sum.inl_ne_inr h').elim
      rw [hF] at h
      rw [hF'] at h'
      obtain ⟨rfl, he⟩ := Sigma.mk.inj (Sum.inr.inj h)
      obtain ⟨rfl, he'⟩ := Sigma.mk.inj (Sum.inr.inj h')
      obtain rfl := eq_of_heq he
      obtain rfl := eq_of_heq he'
      exact F.2.2 i i' a' f f' hne hF hF'⟩,
    fun i => ((slotHomeomorph i) (F.1 i)).2⟩

/-- A rectilinear morphism as a morphism of families of unions of cubes. -/
def ofRectHom {X Y : Families n} (f : toRect X ⟶ toRect Y) : X ⟶ Y :=
  ⟨fun i => ofSlot ⟨f.1.1 i, f.2 i⟩, by
    have key : ∀ i j g, ofSlot ⟨f.1.1 i, f.2 i⟩ = (Sum.inr ⟨j, g⟩ :
        OperadicNerve.Fam.Component X Y i) → f.1.1 i = Sum.inr ⟨j, g.1⟩ := fun i j g h =>
      (congrArg Subtype.val ((slotHomeomorph i).apply_symm_apply ⟨f.1.1 i, f.2 i⟩)).symm.trans
        (congrArg toSlot h)
    exact ⟨fun i j g _ => g.1.injective_map,
      fun i i' j g g' hne h h' => f.1.2 i i' j g.1 g'.1 hne (key i j g h) (key i' j g' h')⟩⟩

/-- Morphisms of families of unions of cubes and rectilinear morphisms are the same space. -/
def homHomeomorph (X Y : Families n) : (X ⟶ Y) ≃ₜ (toRect X ⟶ toRect Y) where
  toFun := toRectHom
  invFun := ofRectHom
  left_inv F := Subtype.ext (funext fun i => (slotHomeomorph i).symm_apply_apply (F.1 i))
  right_inv f := Subtype.ext (Subtype.ext (funext fun i =>
    congrArg Subtype.val ((slotHomeomorph i).apply_symm_apply ⟨f.1.1 i, f.2 i⟩)))
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i =>
      continuous_subtype_val.comp ((slotHomeomorph i).continuous.comp
        ((continuous_apply i).comp continuous_subtype_val))) _) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_pi fun i => (slotHomeomorph i).symm.continuous.comp
      ((RectFam.continuous_slot (a := toRect X) (b := toRect Y) i).subtype_mk _)) _

theorem toRectHom_comp {X Y Z : Families n} (F : X ⟶ Y) (G : Y ⟶ Z) :
    toRectHom (F ≫ G) = toRectHom F ≫ toRectHom G := by
  refine Subtype.ext (Subtype.ext (funext fun i => ?_))
  change toSlot (OperadicNerve.Fam.compComponent (F.1 i) G.1) =
    FrFam.Slot.comp (fun j => toSlot (G.1 j)) (toSlot (F.1 i))
  rcases F.1 i with u | ⟨j, f⟩
  · rfl
  rcases hG : G.1 j with u | ⟨m, g⟩
  · rw [OperadicNerve.Fam.compComponent_inr_of_eq_inl f hG]
    exact (FrFam.Slot.comp_inr_inl (Y := (toRect Y).1) (Z := (toRect Z).1)
      (fun j => toSlot (G.1 j)) j f.1 (u := u) (congrArg toSlot hG)).symm
  · rw [OperadicNerve.Fam.compComponent_inr_of_eq_inr f hG]
    exact (FrFam.Slot.comp_inr_inr (Y := (toRect Y).1) (Z := (toRect Z).1)
      (fun j => toSlot (G.1 j)) j f.1 (congrArg toSlot hG)).symm

/-- The passage to rectilinear morphisms as a simplicial functor. -/
def functor (n : ℕ) : EnrichedFunctor SSet.{0} (Families n) (RectFam.{1} n) where
  obj := toRect
  map X Y := TopCat.toSSet.map (TopCat.isoOfHomeo (X := TopCat.of (X ⟶ Y))
    (Y := TopCat.of (toRect X ⟶ toRect Y)) (homHomeomorph X Y)).hom
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    rfl
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact toRectHom_comp p.1 p.2

/-- A family of unions of cubes as a family in the category of unions of cubes. -/
theorem exists_toRect_eq (a : RectFam.{1} n) : ∃ X : Families n, toRect X = a := by
  obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes a
  exact ⟨⟨m, fun i => ⟨k i⟩⟩, rfl⟩

theorem toRect_injective : Function.Injective (toRect (n := n)) := by
  rintro ⟨m, X⟩ ⟨m', X'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj (congrArg Subtype.val h)
  obtain rfl : m = m' := congrArg ULift.down h1
  refine congrArg (Sigma.mk m) (funext fun i => ULift.ext _ _ ?_)
  exact Sum.inl.inj (congrFun (eq_of_heq h2) i)

instance isIso_functor_map (X Y : Families n) : IsIso ((functor n).map X Y) :=
  inferInstanceAs (IsIso (TopCat.toSSet.mapIso (TopCat.isoOfHomeo (X := TopCat.of (X ⟶ Y))
    (Y := TopCat.of (toRect X ⟶ toRect Y)) (homHomeomorph X Y))).hom)

/-- Maps into a space of rectilinear morphisms lift to the space of morphisms of families. -/
theorem exists_comp_functor_map (X Y : Families n) {A : SSet.{0}}
    (g : A ⟶ ((functor n).obj X ⟶[SSet] (functor n).obj Y)) :
    ∃ l, l ≫ (functor n).map X Y = g :=
  ⟨g ≫ inv ((functor n).map X Y), by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

/-- The map of nerves given by the passage to rectilinear morphisms. -/
def nerveMap (n : ℕ) :
    OperadicNerve (points n) (continuous_comp (n := n)) ⟶ SimplicialNerve (RectFam.{1} n) where
  app d := ↾fun S => EnrichedFunctor.comp SSet S (functor n)
  naturality d d' f := by
    ext S
    rfl

theorem nerveMap_app_bijective (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((nerveMap n).app d) := by
  constructor
  · rintro ⟨o₁, m₁, _, _⟩ ⟨o₂, m₂, _, _⟩ h
    have ho : o₁ = o₂ := funext fun i =>
      toRect_injective (congrFun (congrArg EnrichedFunctor.obj h) i)
    subst ho
    have hm : m₁ = m₂ := funext fun i => funext fun j =>
      (cancel_mono ((functor n).map (o₁ i) (o₁ j))).1
        (congrFun (congrFun (eq_of_heq (EnrichedFunctor.mk.inj h).2) i) j)
    subst hm
    rfl
  · rintro ⟨a, m, hid, hcomp⟩
    choose o ho using fun i => exists_toRect_eq (a i)
    obtain rfl : (fun i => toRect (o i)) = a := funext ho
    choose l hl using fun i j => exists_comp_functor_map (o i) (o j) (m i j)
    refine ⟨⟨o, l, fun i => ?_, fun i j k => ?_⟩, ?_⟩
    · refine (cancel_mono ((functor n).map (o i) (o i))).1 ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (eId SSet i ≫ ·) (hl i i)).trans
        ((hid i).trans ((functor n).map_id (o i)).symm)
    · refine (cancel_mono ((functor n).map (o i) (o k))).1 ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (eComp SSet i j k ≫ ·) (hl i k)).trans ((hcomp i j k).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg ((l i j ⊗ₘ l j k) ≫ ·)
        ((functor n).map_comp (o i) (o j) (o k))).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ eComp SSet _ _ _)
        (((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) (hl i j) (hl j k))).symm)
    · exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans (hl i j)

theorem underlying_functor_map {X Y : Families n} (F : X ⟶ Y) :
    (CoherentNerve.underlying (functor n)).map F = toRectHom F := by
  rw [CoherentNerve.underlying_map, OperadicNerve.Fam.homEquiv'_eq]
  exact (RectFam.homEquiv'_symm_eq _).trans rfl

/-- The operadic nerve of unions of cubes is the nerve of the families of unions of cubes. -/
def nerveIso (n : ℕ) :
    OperadicNerve (points n) (continuous_comp (n := n)) ≅ SimplicialNerve (RectFam.{1} n) :=
  have : ∀ d, IsIso ((nerveMap n).app d) := fun d =>
    (isIso_iff_bijective _).2 (nerveMap_app_bijective d)
  have : IsIso (nerveMap n) := NatIso.isIso_of_isIso_app _
  asIso (nerveMap n)

theorem index_toRectHom {X Y : Families n} (F : X ⟶ Y) :
    FrFam.Hom.index (toRectHom F).1 = OperadicNerve.Fam.Hom.index F := by
  funext i
  change (toSlot (F.1 i)).index = Sum.elim (fun _ => none) (fun p => some p.1) (F.1 i)
  rcases F.1 i with u | ⟨j, f⟩ <;> rfl

theorem nerveIso_hom_comp_proj :
    (nerveIso n).hom ≫ RectFam.proj = OperadicNerve.proj (points n) continuous_comp := by
  ext d T
  change CoherentNerve.toNerveApp RectFam.isConstantOnEdges_index d.unop.len
    (EnrichedFunctor.comp SSet T (functor n)) =
      CoherentNerve.toNerveApp
        (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) d.unop.len T
  unfold CoherentNerve.toNerveApp
  refine congrArg (CoherentNerve.up d.unop.len ⋙ ·)
    (CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_)
  refine (congrArg (RectFam.index n).map
    ((CoherentNerve.underlying_comp_map T (functor n) _).trans (underlying_functor_map _))).trans ?_
  exact index_toRectHom _

end CubeObj

/-- The families of unions of cubes satisfy the Segal condition. -/
theorem segal_cubeFamilies (n m : ℕ) :
    ∃ F : Fin m → ((fibre (cubeFamilies.proj.{1} n) (NFin.pt m) : SSet.{1}) ⟶
        fibre (cubeFamilies.proj n) (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor (cubeFamilies.proj n) (NFin.rho m i) (F i)) ∧
        IsEquivalence (Limits.Pi.lift F) := by
  obtain ⟨F, hF, hE⟩ :=
    OperadicNerve.segal_proj (CubeObj.points n) (CubeObj.continuous_comp (n := n)) m
  have sq : IsPullback (RectFam.nerveIso.inv ≫ (CubeObj.nerveIso n).inv)
      (cubeFamilies.proj.{1} n)
      (OperadicNerve.proj (CubeObj.points n) CubeObj.continuous_comp) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Category.comp_id, ← CubeObj.nerveIso_hom_comp_proj,
        ← RectFam.nerveIso_hom_comp_proj]
      simp⟩
  exact exists_isAssociatedFunctor_of_isPullback_of_eq sq (fun i => NFin.rho m i)
    (fun i => NFin.rho m i) (fun _ => rfl) rfl (fun _ => rfl) F hF hE

/-- The families of unions of cubes form a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_cubeFamilies (n : ℕ) :
    IsSymmetricMonoidal (cubeFamilies.proj.{1} n) :=
  ⟨isCoCartesianFibration_cubeFamilies n, segal_cubeFamilies n⟩

end FactorizationHomology
