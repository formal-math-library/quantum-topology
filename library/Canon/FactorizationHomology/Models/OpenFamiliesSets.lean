import Canon.FactorizationHomology.OpenFamilies
import Canon.InfinityCat.OperadAlgebra
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.FactorizationHomology.OpenFamiliesSum
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Algebras over the operad of opens with values in sets under the cartesian product

To a monotone assignment `E` of sets of labels to the opens of a space and a property `P` of sets
of labels that holds of `∅` and passes to subsets and to unions of two sets, we attach the
algebra whose value at `U` is the type of sets of labels in `E U` with the property `P`, and
whose multiplication is the union.  For the points of the opens and the finite sets this is the
algebra of finite subsets; for all sets, that of all subsets.  The target is sets with the
cartesian product, so multiplicativity and codescent are bijections.

## Main definitions and results

* `FactorizationHomology.LabelSets`: the data `E`, `P`.
* `FactorizationHomology.LabelSets.algebra`: the map of nerves.
* `FactorizationHomology.LabelSets.isOperadMap_algebra`: it is a map of ∞-operads.
* `FactorizationHomology.LabelSets.isCoCartesianEdge_algebra_iff`,
  `FactorizationHomology.LabelSets.exists_colimitCocone_algebra_iff`,
  `FactorizationHomology.LabelSets.isInvertibleEdge_algebra_iff`: the conditions on it.
-/

open CategoryTheory SSet Simplicial MonoidalCategory TopologicalSpace InfinityCat Opposite Limits

namespace FactorizationHomology

/-- A monotone assignment of sets of labels to the opens of `X` and a property of sets of labels
that holds of the empty set and passes to subsets and to binary unions. -/
structure LabelSets (X : Type 1) [TopologicalSpace X] (α : Type) where
  /-- The labels allowed in an open. -/
  labels : Opens X → Set α
  mono : Monotone labels
  /-- The sets of labels that are kept. -/
  kept : Set α → Prop
  kept_empty : kept ∅
  kept_subset : ∀ ⦃s t : Set α⦄, s ⊆ t → kept t → kept s
  kept_union : ∀ ⦃s t : Set α⦄, kept s → kept t → kept (s ∪ t)

/-- Sets with the cartesian product, as a symmetric monoidal ∞-category. -/
noncomputable abbrev setsCategory : SymmetricMonoidalInfinityCategory.{1} :=
  ⟨_, TypeProd.proj, inferInstance⟩

/-- The finite sets of points of the opens, each point named by a label. -/
def finitePoints {X : Type 1} [TopologicalSpace X] {α : Type} (π : α → X) : LabelSets X α where
  labels U := {a | π a ∈ U}
  mono _ _ h _ ha := h ha
  kept := Set.Finite
  kept_empty := Set.finite_empty
  kept_subset _ _ h ht := ht.subset h
  kept_union _ _ hs ht := hs.union ht

/-- All sets of points of the opens, each point named by a label. -/
def allPoints {X : Type 1} [TopologicalSpace X] {α : Type} (π : α → X) : LabelSets X α where
  labels U := {a | π a ∈ U}
  mono _ _ h _ ha := h ha
  kept _ := True
  kept_empty := trivial
  kept_subset _ _ _ _ := trivial
  kept_union _ _ _ _ := trivial

namespace LabelSets

variable {X : Type 1} [TopologicalSpace X] {α : Type} (L : LabelSets X α)

/-- A finite union of kept sets is kept. -/
theorem kept_iUnion {k : ℕ} (t : Fin k → Set α) (h : ∀ a, L.kept (t a)) :
    L.kept (⋃ a, t a) := by
  induction k with
  | zero => simpa using L.kept_empty
  | succ k ih =>
    have e : (⋃ a, t a) = t 0 ∪ ⋃ a : Fin k, t a.succ := by
      ext x
      simp [Fin.exists_fin_succ]
    rw [e]
    exact L.kept_union (h 0) (ih _ fun a => h a.succ)

/-- The kept sets of labels of an open. -/
def Value (U : Opens X) : Type :=
  {t : Set α // L.kept t ∧ t ⊆ L.labels U}

/-- The union of the sets at the members of a family sent to one member of the target. -/
def unionOver {U V : OpenFam X} (f : U ⟶ V) (b : Fin V.card)
    (x : ∀ a, f.1 a = some b → L.Value (U.mem a)) : L.Value (V.mem b) :=
  ⟨⋃ a, ⋃ h : f.1 a = some b, (x a h).1, L.kept_iUnion _ fun a => by
      by_cases h : f.1 a = some b
      · simpa [h] using (x a h).2.1
      · simpa [h] using L.kept_empty,
    Set.iUnion₂_subset fun a h => (x a h).2.2.trans (L.mono (f.2.1 a b h))⟩

/-- A label is in a union over a fibre when it is in one of the sets. -/
theorem mem_unionOver {U V : OpenFam X} {f : U ⟶ V} {b : Fin V.card}
    {x : ∀ a, f.1 a = some b → L.Value (U.mem a)} {p : α} :
    p ∈ (L.unionOver f b x).1 ↔ ∃ a h, p ∈ (x a h).1 :=
  Set.mem_iUnion₂

/-- The functor to finite families of types that takes the kept sets of labels of every
member, with the union as multiplication. -/
def setFunctor : OpenFam X ⥤ TypeProd where
  obj U := ⟨U.card, fun a => L.Value (U.mem a)⟩
  map f := ⟨f.1, L.unionOver f⟩
  map_id U := TypeProd.hom_ext rfl fun j x => Subtype.ext (Set.ext fun p => by
    refine L.mem_unionOver.trans ⟨?_, fun h => ⟨j, rfl, h⟩⟩
    rintro ⟨a, h, hp⟩
    obtain rfl := Option.some.inj h
    exact hp)
  map_comp f g := TypeProd.hom_ext rfl fun k x => Subtype.ext (Set.ext fun p => by
    refine L.mem_unionOver.trans ⟨?_, ?_⟩
    · rintro ⟨a, h, hp⟩
      obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 h
      exact L.mem_unionOver.2 ⟨b, hc, L.mem_unionOver.2 ⟨a, hb, hp⟩⟩
    · intro h
      obtain ⟨b, hb, h'⟩ := L.mem_unionOver.1 h
      obtain ⟨a, ha, hp⟩ := L.mem_unionOver.1 h'
      exact ⟨a, _, hp⟩)

/-- A morphism between families with one member acts on a set by keeping it. -/
theorem setFunctor_map_single {A B : Opens X} (g : OpenFam.single.obj A ⟶ OpenFam.single.obj B)
    (hg : g.1 = some) (φ : L.Value A ⟶ L.Value B) (hφ : ∀ t : L.Value A, (φ t).1 = t.1) :
    L.setFunctor.map g = TypeProd.single.map φ := by
  obtain ⟨g, hg'⟩ := g
  obtain rfl : g = some := hg
  refine TypeProd.hom_ext rfl fun (j : Fin 1) x => Subtype.ext (Set.ext fun p => ?_)
  refine L.mem_unionOver.trans ⟨?_, fun hp => ⟨j, rfl, (hφ _).subset hp⟩⟩
  rintro ⟨a, ha, hp⟩
  obtain rfl := Option.some.inj ha
  exact (hφ _).symm.subset hp

/-- The algebra over the opens given by the kept sets of labels. -/
def algebra : nerve (OpenFam X) ⟶ nerve TypeProd :=
  nerveMap L.setFunctor

/-- The algebra of kept sets is a map of ∞-operads. -/
theorem isOperadMap_algebra : IsOperadMap (OpenFam.proj X) TypeProd.proj L.algebra := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨U, V, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨hinert, hco⟩ := he
  have hu : ∀ b : Fin V.card, ∃! a, f.1 a = some b := hinert
  refine ⟨hinert, ?_⟩
  unfold algebra
  rw [nerveMap_app_mk₁]
  refine (TypeProd.isCoCartesianEdge_mk₁_iff _).2 fun (b : Fin V.card) => ?_
  obtain ⟨a, ha, hua⟩ := hu b
  let Z : OpenFam X := ⟨V.card, fun b => U.mem (hu b).exists.choose⟩
  have hg : OpenFam.IsHom U Z f.1 :=
    ⟨fun a b h => le_of_eq (congrArg U.mem ((hu b).unique h (hu b).exists.choose_spec)),
      fun a a' b h h' hne => absurd ((hu b).unique h h') hne⟩
  obtain ⟨h, ⟨hh, -⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (OpenFam.index X) f).1 hco
    (z := Z) ⟨f.1, hg⟩ (𝟙 _) (Category.comp_id _)
  have hVb : V.mem b ≤ U.mem a :=
    (h.2.1 b b (congrFun hh b)).trans (le_of_eq (congrArg U.mem (hua _ (hu b).exists.choose_spec)))
  refine ⟨fun (x : ∀ a, f.1 a = some b → L.Value (U.mem a)) y hxy => ?_, fun y => ?_⟩
  · funext a' ha'
    obtain rfl := hua a' ha'
    have e : ∀ z : ∀ a'', f.1 a'' = some b → L.Value (U.mem a''),
        (L.unionOver f b z).1 = (z a' ha').1 := fun z => Set.ext fun p => by
      refine L.mem_unionOver.trans ⟨?_, fun hp => ⟨a', ha', hp⟩⟩
      rintro ⟨a'', h'', hp⟩
      obtain rfl := hua a'' h''
      exact hp
    exact Subtype.ext (((e x).symm.trans (congrArg Subtype.val hxy)).trans (e y))
  · refine ⟨fun a' ha' => ⟨y.1, y.2.1, y.2.2.trans (L.mono (hVb.trans (le_of_eq
      (congrArg U.mem (hua a' ha').symm))))⟩, Subtype.ext (Set.ext fun p => ?_)⟩
    exact L.mem_unionOver.trans ⟨fun ⟨_, _, hp⟩ => hp, fun hp => ⟨a, ha, hp⟩⟩

/-- Disjoint opens go to a coCartesian edge exactly when a kept set at their union is, in one
way only, the union of kept sets at the members. -/
theorem isCoCartesianEdge_algebra_iff (U : OpenFam X)
    (hU : Pairwise fun a a' => Disjoint (U.mem a : Set X) (U.mem a')) :
    IsCoCartesianEdge TypeProd.proj (L.algebra.app _ (ComposableArrows.mk₁ (U.toUnion hU))) ↔
      ∀ t : L.Value (⨆ a, U.mem a), ∃! x : ∀ a, L.Value (U.mem a), ⋃ a, (x a).1 = t.1 := by
  unfold algebra
  rw [nerveMap_app_mk₁, TypeProd.isCoCartesianEdge_mk₁_iff]
  have e : ∀ (x : ∀ a, L.Value (U.mem a)),
      (L.unionOver (U.toUnion hU) (0 : Fin 1) fun a _ => x a).1 = ⋃ a, (x a).1 := fun x =>
    Set.ext fun p => L.mem_unionOver.trans
      ⟨fun ⟨a, _, hp⟩ => Set.mem_iUnion.2 ⟨a, hp⟩, fun hp => by
        obtain ⟨a, hp⟩ := Set.mem_iUnion.1 hp
        exact ⟨a, rfl, hp⟩⟩
  constructor
  · intro h t
    obtain ⟨x, hx, hx'⟩ := (h (0 : Fin 1)).existsUnique t
    refine ⟨fun a => x a rfl, ((e _).symm.trans (congrArg Subtype.val hx)), fun y hy => ?_⟩
    have := hx' (fun a _ => y a) (Subtype.ext ((e y).trans hy))
    exact funext fun a => congrFun (congrFun this a) rfl
  · intro h (b : Fin 1)
    obtain rfl : b = 0 := Subsingleton.elim _ _
    refine Function.bijective_iff_existsUnique _ |>.2 fun t => ?_
    obtain ⟨x, hx, hx'⟩ := h t
    refine ⟨fun a _ => x a, Subtype.ext ((e x).trans hx), fun y hy => ?_⟩
    have := hx' (fun a => y a rfl) ((e fun a => y a rfl).symm.trans (congrArg Subtype.val hy))
    exact funext fun a => funext fun _ => congrFun this a

/-- An inclusion of opens goes to an invertible edge exactly when every kept set of the larger
open lies in the labels of the smaller one. -/
theorem isInvertibleEdge_algebra_iff {U W : Opens X} (h : U ≤ W) :
    IsInvertibleEdge (Edge.mk'
        (L.algebra.app _ (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h))))) ↔
      ∀ t, L.kept t → t ⊆ L.labels W → t ⊆ L.labels U := by
  unfold algebra
  rw [nerveMap_app_mk₁, isInvertibleEdge_nerve_mk_iff]
  let f : TypeProd.single.obj (L.Value U) ⟶ TypeProd.single.obj (L.Value W) :=
    TypeProd.single.map (↾fun t : L.Value U => (⟨t.1, t.2.1, t.2.2.trans (L.mono h)⟩ : L.Value W))
  have e : L.setFunctor.map (OpenFam.single.map (homOfLE h)) = f :=
    L.setFunctor_map_single _ rfl _ fun _ => rfl
  rw [e]
  constructor
  · intro (hi : IsIso f) t ht htW
    have : IsIso (↾fun t : L.Value U => (⟨t.1, t.2.1, t.2.2.trans (L.mono h)⟩ : L.Value W)) := by
      refine (isIso_iff_bijective _).2 ⟨fun s s' hs => Subtype.ext (congrArg (·.1) hs), fun w => ?_⟩
      have hco := (TypeProd.isCoCartesianEdge_mk₁_iff f).1
        ((isCoCartesianEdge_nerveMap_mk₁_iff TypeProd.index f).2 fun _ g u hu =>
          ⟨inv f ≫ g, ⟨by
            rw [Functor.map_comp, ← hu, ← Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id,
              CategoryTheory.Functor.map_id, Category.id_comp], by simp⟩,
            fun y hy => by rw [← hy.2]; simp⟩)
      obtain ⟨x, hx⟩ := (hco (0 : Fin 1)).surjective w
      exact ⟨x (0 : Fin 1) rfl, hx⟩
    obtain ⟨s, hs⟩ := ((isIso_iff_bijective _).1 this).surjective ⟨t, ht, htW⟩
    exact (congrArg Subtype.val hs).symm.subset.trans s.2.2
  · intro h'
    have : IsIso (↾fun t : L.Value U => (⟨t.1, t.2.1, t.2.2.trans (L.mono h)⟩ : L.Value W)) :=
      (isIso_iff_bijective _).2 ⟨fun s s' hs => Subtype.ext (congrArg (·.1) hs),
        fun w => ⟨⟨w.1, w.2.1, h' _ w.2.1 w.2.2⟩, rfl⟩⟩
    exact @Functor.map_isIso _ _ _ _ _ _ TypeProd.single _ this

/-- The sets of the opens of a sieve, with those of an open that contains them, as a cocone. -/
def sieveCocone {S : Set (Opens X)} {U : Opens X} (hS : ∀ W ∈ S, W ≤ U) : Cocone ({
      obj := fun W => L.Value W.open'
      map := fun f => ↾fun t => ⟨t.1, t.2.1, t.2.2.trans (L.mono f.down)⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl } : OpenFam.Sieve S ⥤ Type) where
  pt := L.Value U
  ι :=
    { app := fun W => ↾fun t => ⟨t.1, t.2.1,
        t.2.2.trans (L.mono (W.exists_le.elim fun W' h => h.2.trans (hS W' h.1)))⟩
      naturality := fun _ _ _ => rfl }

/-- The cocone that the algebra makes on the opens of a sieve is that of the kept sets, in the
underlying ∞-category of sets. -/
theorem nerveHomotopy_toTop_comp {S : Set (Opens X)} {U : Opens X} (hS : ∀ W ∈ S, W ≤ U) :
    nerveHomotopy (OpenFam.toTop hS) ≫ L.algebra =
      (nerveCocone (L.sieveCocone hS) ≫ TypeProd.underlyingIso.hom) ≫
        (underlying TypeProd.proj).ι := by
  rw [Category.assoc, TypeProd.underlyingIso_hom_ι]
  have h : transformationFunctor (OpenFam.toTop hS) ⋙ L.setFunctor =
      transformationFunctor (L.sieveCocone hS).ι ⋙ TypeProd.single := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨i, W⟩
      fin_cases i <;> rfl
    · rintro ⟨i, W⟩ ⟨j, W'⟩ ⟨f, g⟩
      fin_cases i <;> fin_cases j
      · exact heq_of_eq (L.setFunctor_map_single
          ((transformationFunctor (OpenFam.toTop hS)).map (f, g)) (funext fun _ => rfl)
          ((transformationFunctor (L.sieveCocone hS).ι).map (f, g)) fun _ => rfl)
      · exact heq_of_eq (L.setFunctor_map_single
          ((transformationFunctor (OpenFam.toTop hS)).map (f, g)) (funext fun _ => rfl)
          ((transformationFunctor (L.sieveCocone hS).ι).map (f, g)) fun _ => rfl)
      · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
      · exact heq_of_eq (L.setFunctor_map_single
          ((transformationFunctor (OpenFam.toTop hS)).map (f, g)) (funext fun _ => rfl)
          ((transformationFunctor (L.sieveCocone hS).ι).map (f, g)) fun _ => rfl)
  exact congrArg (fun G => prismMap (OpenFam.Sieve S) 1 ≫ nerveMap G) h

/-- The cocone that the algebra makes on a sieve of `U` is a colimit cocone exactly when every
kept set at `U` lies in the labels of a member of the sieve, provided that two sets of labels of
members meet in those of their intersection. -/
theorem exists_colimitCocone_algebra_iff {S : Set (Opens X)} {U : Opens X}
    (hS : ∀ W ∈ S, W ≤ U) (hinf : ∀ W W', L.labels W ∩ L.labels W' ⊆ L.labels (W ⊓ W')) :
    (∃ (h : nerve (OpenFam.Sieve S) ⊗ Δ[1] ⟶ (underlying TypeProd.proj : SSet.{1}))
      (c : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌),
      h ≫ (underlying TypeProd.proj).ι = nerveHomotopy (OpenFam.toTop hS) ≫ L.algebra ∧
        c.1 = L.algebra.app (op ⦋0⦌) (ComposableArrows.mk₀ (OpenFam.single.obj U)) ∧
        IsColimitCocone h c) ↔
      ∀ t, L.kept t → t ⊆ L.labels U → ∃ W : OpenFam.Sieve S, t ⊆ L.labels W.open' := by
  have key := L.nerveHomotopy_toTop_comp hS
  have hpt : (TypeProd.underlyingIso.hom.app (op ⦋0⦌)
        (nerveEquiv.symm (L.sieveCocone hS).pt)).1 =
      L.algebra.app (op ⦋0⦌) (ComposableArrows.mk₀ (OpenFam.single.obj U)) :=
    ComposableArrows.ext₀ rfl
  have hcol : Nonempty (IsColimit (L.sieveCocone hS)) ↔
      ∀ t, L.kept t → t ⊆ L.labels U → ∃ W : OpenFam.Sieve S, t ⊆ L.labels W.open' := by
    refine ⟨fun ⟨hc⟩ t ht htU => ?_, fun hy => ?_⟩
    · obtain ⟨W, s, hs⟩ := Types.jointly_surjective_of_isColimit hc
        (⟨t, ht, htU⟩ : L.Value U)
      exact ⟨W, (congrArg Subtype.val hs).symm.subset.trans s.2.2⟩
    · have hy' : ∀ t : L.Value U, ∃ W : OpenFam.Sieve S, t.1 ⊆ L.labels W.open' :=
        fun t => hy t.1 t.2.1 t.2.2
      choose W hW using hy'
      refine ⟨IsColimit.ofExistsUnique fun s => ⟨↾fun t : L.Value U =>
        s.ι.app (W t) ⟨t.1, t.2.1, hW t⟩, fun V => ?_, fun g hg => ?_⟩⟩
      · refine ConcreteCategory.hom_ext _ _ fun (v : L.Value V.open') => ?_
        let t : L.Value U := (L.sieveCocone hS).ι.app V v
        let M : OpenFam.Sieve S := ⟨V.open' ⊓ (W t).open',
          V.exists_le.elim fun W' h => ⟨W', h.1, inf_le_left.trans h.2⟩⟩
        let m : L.Value M.open' :=
          ⟨v.1, v.2.1, (Set.subset_inter v.2.2 (hW t)).trans (hinf _ _)⟩
        exact (ConcreteCategory.congr_hom (s.w (show M ⟶ W t from ⟨inf_le_right⟩)) m).trans
          (ConcreteCategory.congr_hom (s.w (show M ⟶ V from ⟨inf_le_left⟩)) m).symm
      · refine ConcreteCategory.hom_ext _ _ fun (t : L.Value U) => ?_
        exact ConcreteCategory.congr_hom (hg (W t)) ⟨t.1, t.2.1, hW t⟩
  constructor
  · rintro ⟨h, c, hh, hc, hcc⟩
    obtain rfl : h = nerveCocone (L.sieveCocone hS) ≫ TypeProd.underlyingIso.hom :=
      (cancel_mono (underlying TypeProd.proj).ι).1 (hh.trans key)
    obtain rfl : c = TypeProd.underlyingIso.hom.app (op ⦋0⦌)
        (nerveEquiv.symm (L.sieveCocone hS).pt) := Subtype.ext (hc.trans hpt.symm)
    exact hcol.1 ((isColimitCocone_nerveCocone_iff _).1
      ((isColimitCocone_comp_iso_iff _ _ _).1 hcc))
  · intro hy
    exact ⟨_, _, key.symm, hpt,
      ((isColimitCocone_nerveCocone_iff _).2 (hcol.2 hy)).comp_iso TypeProd.underlyingIso⟩

end LabelSets

end FactorizationHomology
