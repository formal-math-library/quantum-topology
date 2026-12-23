/-
Families split over a map of index sets, and their simplicial functors to families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.UnderlyingNerve
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Selections

/-!
# Splittings along a map of index sets

For a map `τ` from `n` to `m` indices a splitting is `n` objects, `m` objects, and morphisms
exhibiting each of the latter as disjoint union of the former over it.  A morphism of splittings is
morphisms of all objects that commute with the inclusions.  The parts and the targets are
simplicial functors to families over `⟨n⟩` and `⟨m⟩`.

See more: Lurie, *Higher algebra*, proof of Theorem 3.1.2.3.

## Main definitions

* `FieldTheoryResults.DefectTriple.Splitting U τ`: the topological category.
* `FieldTheoryResults.DefectTriple.memberwiseFunctor`: functors to families member by member.
* `FieldTheoryResults.DefectTriple.partsFunctor`, `targetsFunctor`.
-/

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite InfinityCat Topology

noncomputable section

namespace FieldTheoryResults.DefectTriple

open OperadicNerve

variable {C : Type 1} [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

/-- Objects split over a map of index sets. -/
structure Splitting (U : C ⥤ Type) {n m : ℕ} (τ : Fin n → Fin m) : Type 1 where
  /-- The parts. -/
  part : Fin n → C
  /-- The targets. -/
  tgt : Fin m → C
  /-- The inclusions. -/
  inc : ∀ (b : Fin m) (j : {j : Fin n // τ j = b}), part j.1 ⟶ tgt b
  /-- Each target is the disjoint union of the parts over it. -/
  isUnion : ∀ b, IsDisjointUnion U (fun j : {j : Fin n // τ j = b} => part j.1) (tgt b) (inc b)

namespace Splitting

variable {U : C ⥤ Type} {n m : ℕ} {τ : Fin n → Fin m}

/-- The morphisms of parts and targets. -/
abbrev Data (s s' : Splitting U τ) : Type :=
  (∀ j, s.part j ⟶ s'.part j) × (∀ b, s.tgt b ⟶ s'.tgt b)

/-- The morphisms commute with the inclusions. -/
def IsCompatible {s s' : Splitting U τ} (p : Data s s') : Prop :=
  ∀ b j, s.inc b j ≫ p.2 b = p.1 j.1 ≫ s'.inc b j

instance instCategory : Category.{0} (Splitting U τ) where
  Hom s s' := {p : Data s s' // IsCompatible p}
  id s := ⟨(fun _ => 𝟙 _, fun _ => 𝟙 _), fun _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩
  comp p q := ⟨(fun j => p.1.1 j ≫ q.1.1 j, fun b => p.1.2 b ≫ q.1.2 b), fun b j => by
    rw [reassoc_of% (p.2 b j), q.2 b j, ← Category.assoc]⟩
  id_comp p := Subtype.ext (Prod.ext (funext fun _ => Category.id_comp _)
    (funext fun _ => Category.id_comp _))
  comp_id p := Subtype.ext (Prod.ext (funext fun _ => Category.comp_id _)
    (funext fun _ => Category.comp_id _))
  assoc p q r := Subtype.ext (Prod.ext (funext fun _ => Category.assoc _ _ _)
    (funext fun _ => Category.assoc _ _ _))

instance instTopologicalSpaceHom (s s' : Splitting U τ) : TopologicalSpace (s ⟶ s') :=
  inferInstanceAs (TopologicalSpace {p : Data s s' // IsCompatible p})

variable (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

include hC in
/-- Composition is continuous. -/
theorem continuous_comp (s s' s'' : Splitting U τ) :
    Continuous fun p : (s ⟶ s') × (s' ⟶ s'') => p.1 ≫ p.2 := by
  refine Continuous.subtype_mk ((continuous_pi fun j => ?_).prodMk (continuous_pi fun b => ?_)) _
  · exact (hC (s.part j) (s'.part j) (s''.part j)).comp
      (f := fun p : (s ⟶ s') × (s' ⟶ s'') => (p.1.1.1 j, p.2.1.1 j))
      (((continuous_apply j).comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_fst))).prodMk
        ((continuous_apply j).comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_snd))))
  · exact (hC (s.tgt b) (s'.tgt b) (s''.tgt b)).comp
      (f := fun p : (s ⟶ s') × (s' ⟶ s'') => (p.1.1.2 b, p.2.1.2 b))
      (((continuous_apply b).comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_fst))).prodMk
        ((continuous_apply b).comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_snd))))

end Splitting

/-! ### Functors member by member -/

variable {U : C ⥤ Type} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The morphism of families given member by member. -/
def memberwiseHom (hinj : ∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f)) {k : ℕ}
    {X Y : Fin k → C} (f : ∀ i, X i ⟶ Y i) : Fam.ofFn U hC X ⟶ Fam.ofFn U hC Y :=
  ⟨fun i => Sum.inr ⟨i, f i⟩, fun _ _ g _ => hinj g, fun _ _ _ _ _ hne h h' =>
    absurd ((congrArg Sigma.fst (Sum.inr.inj h)).trans
      (congrArg Sigma.fst (Sum.inr.inj h')).symm) hne⟩

variable {D : Type 1} [Category.{0} D] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
  (hinj : ∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f))
  {hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {k : ℕ} (Φ : D ⥤ (Fin k → C))
  (hΦ : ∀ (s t : D) (i : Fin k), Continuous fun g : s ⟶ t => Φ.map g i)

omit [∀ X Y : D, TopologicalSpace (X ⟶ Y)] in
/-- The identity member by member. -/
theorem memberwiseHom_map_id (s : D) :
    memberwiseHom (hC := hC) hinj (Φ.map (𝟙 s)) = 𝟙 (Fam.ofFn U hC (Φ.obj s)) := by
  rw [Φ.map_id]
  rfl

omit [∀ X Y : D, TopologicalSpace (X ⟶ Y)] in
/-- The composite member by member. -/
theorem memberwiseHom_map_comp {s t r : D} (g : s ⟶ t) (g' : t ⟶ r) :
    memberwiseHom (hC := hC) hinj (Φ.map (g ≫ g')) =
      memberwiseHom hinj (Φ.map g) ≫ memberwiseHom hinj (Φ.map g') := by
  rw [Φ.map_comp]
  exact Subtype.ext (funext fun i => (Fam.compComponent_inr_of_eq_inr
    (X := Fam.ofFn U hC (Φ.obj s)) (Y := Fam.ofFn U hC (Φ.obj t)) (i := i) (j := i)
    (Φ.map g i) (G := (memberwiseHom (hC := hC) hinj (Φ.map g')).1) rfl).symm)

include hΦ in
/-- Member by member is continuous. -/
theorem continuous_memberwiseHom (s t : D) :
    Continuous fun g : s ⟶ t => memberwiseHom (hC := hC) hinj (Φ.map g) :=
  (continuous_pi fun i => (continuous_inr (X := PUnit.{1})).comp ((continuous_sigmaMk
    (σ := fun j : Fin k => (Φ.obj s i ⟶ Φ.obj t j)) (i := i)).comp (hΦ s t i))).subtype_mk _

/-- The simplicial functor to families given member by member. -/
def memberwiseFunctor : EnrichedFunctor SSet.{0} (OperadicNerve.Objects hD) (Fam U hC) where
  obj s := Fam.ofFn U hC (Φ.obj (s : D))
  map s t := TopCat.toSSet.map
    (TopCat.ofHom ⟨_, continuous_memberwiseHom hinj Φ hΦ (s : D) (t : D)⟩)
  map_id s := by
    show (Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat s)) ≫ _ =
      Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat _)
    rw [Category.assoc, ← Functor.map_comp]
    congr 2
    ext
    exact memberwiseHom_map_id hinj Φ (s : D)
  map_comp s t r := by
    show (Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map (eComp TopCat s t r)) ≫ _ =
      _ ≫ Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map (eComp TopCat _ _ _)
    rw [Category.assoc, ← Functor.map_comp, Functor.LaxMonoidal.μ_natural_assoc,
      ← Functor.map_comp]
    congr 2
    ext p
    exact memberwiseHom_map_comp hinj Φ p.1 p.2

/-- The values of a simplex under the functor are member by member. -/
theorem simplexMap_memberwiseFunctor {s t : OperadicNerve.Objects hD} {L : SimplexCategoryᵒᵖ}
    (f : (sHom s t).obj L) (x : stdSimplex ℝ (Fin (L.unop.len + 1))) :
    Fam.simplexMap (((memberwiseFunctor (hC := hC) hinj Φ hΦ).map s t).app L f) x =
      memberwiseHom hinj (Φ.map (Objects.simplexMap f x)) :=
  rfl

/-- The underlying functor is member by member. -/
theorem underlying_memberwiseFunctor_map {s t : OperadicNerve.Objects hD} (g : s ⟶ t) :
    (CoherentNerve.underlying (memberwiseFunctor (hC := hC) hinj Φ hΦ)).map g =
      memberwiseHom hinj (Φ.map g) := by
  rw [CoherentNerve.underlying_map, Fam.homEquiv'_symm_eq, Objects.homEquiv'_eq]
  rfl

/-- The functor is injective on simplices of mapping objects when it is on morphisms. -/
theorem memberwiseFunctor_map_injective
    (h : ∀ s t : D, Function.Injective (Φ.map : (s ⟶ t) → _)) (s t : OperadicNerve.Objects hD)
    (L : SimplexCategoryᵒᵖ) :
    Function.Injective (((memberwiseFunctor (hC := hC) hinj Φ hΦ).map s t).app L) := by
  intro f g e
  refine (TopCat.toSSetObjEquiv _ L).injective (ContinuousMap.ext fun x => h _ _ ?_)
  refine funext fun i => ?_
  have hx := congrArg (fun z : Fam.ofFn U hC (Φ.obj (s : D)) ⟶ Fam.ofFn U hC (Φ.obj (t : D)) =>
    z.1 i) (congrArg (fun z => Fam.simplexMap z x) e)
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj hx)).2

include hinj hΦ in
/-- The functor lies over `⟨k⟩`. -/
theorem range_memberwiseFunctor_le :
    SSet.Subcomplex.range (CoherentNerve.mapOfEnriched
      (memberwiseFunctor (hC := hC) (hD := hD) hinj Φ hΦ)) ≤
        fibre (proj U hC) (NFin.pt.{1} k) := by
  rintro d - ⟨σ, rfl⟩
  exact mem_ofSimplex_of_isOver ⟨fun _ => rfl, fun _ _ _ _ _ _ => congrArg some (Fin.ext rfl)⟩

/-! ### Parts and targets -/

variable {n m : ℕ} {τ : Fin n → Fin m}

variable (U τ) in
/-- The parts. -/
def Splitting.parts : Splitting U τ ⥤ (Fin n → C) where
  obj s := s.part
  map p := p.1.1

variable (U τ) in
/-- The targets. -/
def Splitting.targets : Splitting U τ ⥤ (Fin m → C) where
  obj s := s.tgt
  map p := p.1.2

/-- The parts depend continuously on morphisms. -/
theorem Splitting.continuous_parts (s t : Splitting U τ) (i : Fin n) :
    Continuous fun g : s ⟶ t => (Splitting.parts U τ).map g i :=
  (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)

/-- The targets depend continuously on morphisms. -/
theorem Splitting.continuous_targets (s t : Splitting U τ) (b : Fin m) :
    Continuous fun g : s ⟶ t => (Splitting.targets U τ).map g b :=
  (continuous_apply b).comp (continuous_snd.comp continuous_subtype_val)

variable (hC) (τ) (hsel : HasSelections U)

/-- The splittings with their enrichments. -/
abbrev Splitting.Model : Type 1 :=
  OperadicNerve.Objects (Splitting.continuous_comp (U := U) (τ := τ) hC)

/-- The simplicial functor of parts. -/
abbrev partsFunctor : EnrichedFunctor SSet.{0} (Splitting.Model (U := U) hC τ) (Fam U hC) :=
  memberwiseFunctor hsel.injective_map (Splitting.parts U τ) Splitting.continuous_parts

/-- The simplicial functor of targets. -/
abbrev targetsFunctor : EnrichedFunctor SSet.{0} (Splitting.Model (U := U) hC τ) (Fam U hC) :=
  memberwiseFunctor hsel.injective_map (Splitting.targets U τ) Splitting.continuous_targets

variable {hC τ}

omit hsel in
/-- A morphism of splittings is determined by its parts. -/
theorem Splitting.parts_map_injective (s t : Splitting U τ) :
    Function.Injective ((Splitting.parts U τ).map : (s ⟶ t) → _) := fun p q h =>
  Subtype.ext (Prod.ext h (funext fun b => (s.isUnion b).hom_ext fun j =>
    (p.2 b j).trans ((congrArg (fun f : ∀ j, s.part j ⟶ t.part j => f j.1 ≫ t.inc b j) h).trans
      (q.2 b j).symm)))

include hsel in
/-- A morphism of splittings is determined by its targets. -/
theorem Splitting.targets_map_injective (s t : Splitting U τ) :
    Function.Injective ((Splitting.targets U τ).map : (s ⟶ t) → _) := fun p q h =>
  Subtype.ext (Prod.ext (funext fun j => (hsel.isEmbedding_comp (t.isUnion (τ j)) ⟨j, rfl⟩
    (s.part j)).injective ((p.2 (τ j) ⟨j, rfl⟩).symm.trans
      ((congrArg (fun f : ∀ b, s.tgt b ⟶ t.tgt b => s.inc (τ j) ⟨j, rfl⟩ ≫ f (τ j)) h).trans
        (q.2 (τ j) ⟨j, rfl⟩)))) h)

end FieldTheoryResults.DefectTriple

end
