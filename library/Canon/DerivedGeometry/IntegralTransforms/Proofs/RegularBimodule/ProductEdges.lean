import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.ForwardCorrespondences
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.Descent
import Canon.Lemmas.InfinityCat.SymmetricMonoidalCoCartesianCriterion

/-!
# Maps of tuples to products go to coCartesian edges

A map of tuples of perfect stacks over `S` every entry of whose target is the only entry over it
or the product over `S` of the two entries over it goes to a coCartesian edge of modules over the
sheaves on `S`, as soon as the folds of two entries do.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main definitions and results

* `FurtherNotions.BimoduleTuples.toEntries`: the projection of a tuple to some of its entries.
* `FurtherNotions.BimoduleTuples.isCoCartesianEdge_tupleModules_of_products`.
-/

universe v w u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.BimoduleTuples

section Entries

variable {C : Type w} [Category.{v} C]

/-- The tuple of some entries of a tuple. -/
abbrev entries (Y : PointedTuple C) {m : ℕ} (s : Fin m → Fin Y.index.card) : PointedTuple C :=
  ⟨FinPtd.of m, fun k => Y.obj (s k)⟩

open Classical in
/-- The projection of a tuple to some of its entries. -/
def toEntries (Y : PointedTuple C) {m : ℕ} (s : Fin m → Fin Y.index.card) : Y ⟶ entries Y s where
  index i := if h : ∃ k, s k = i then some h.choose else none
  map i k h := eqToHom (congrArg Y.obj (show s k = i by
    by_cases hi : ∃ k, s k = i
    · rw [dif_pos hi] at h
      exact (congrArg s (Option.some.inj h).symm).trans hi.choose_spec
    · rw [dif_neg hi] at h
      exact absurd h nofun))

variable {Y : PointedTuple C} {m : ℕ} {s : Fin m → Fin Y.index.card}

/-- The projection keeps the chosen entries. -/
theorem toEntries_index (hs : Function.Injective s) (k : Fin m) :
    (toEntries Y s).index (s k) = some k := by
  have h : ∃ k', s k' = s k := ⟨k, rfl⟩
  exact (dif_pos h).trans (congrArg some (hs h.choose_spec))

/-- The projection forgets the other entries. -/
theorem toEntries_index_eq_none {i : Fin Y.index.card} (h : ∀ k, s k ≠ i) :
    (toEntries Y s).index i = none :=
  dif_neg fun ⟨k, hk⟩ => h k hk

/-- An entry that is kept is a chosen one. -/
theorem eq_of_toEntries_index {i : Fin Y.index.card} {k : Fin m}
    (h : (toEntries Y s).index i = some k) : s k = i := by
  by_cases hi : ∃ k, s k = i
  · exact (congrArg s (Option.some.inj ((dif_pos hi).symm.trans h)).symm).trans hi.choose_spec
  · exact absurd ((dif_neg hi).symm.trans h) nofun

/-- The projection to distinct entries is inert. -/
theorem isInert_toEntries (hs : Function.Injective s) :
    FinPtd.IsInert (toFinPtd.map (toEntries Y s)) := fun k =>
  ⟨s k, toEntries_index hs k, fun _ h => (eq_of_toEntries_index h).symm⟩

/-- The projection moves entries by equalities. -/
theorem isIso_toEntries (i : Fin Y.index.card) (k : Fin m)
    (h : (toEntries Y s).index i = some k) : IsIso ((toEntries Y s).map i k h) := by
  dsimp only [toEntries]
  infer_instance

end Entries

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)
  (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))

/-- The map from tuples of perfect stacks over `S` to modules over the sheaves on `S`. -/
abbrev tupleModules : nerve (PointedTuple (PerfectOver S)) ⟶
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
      SSet.{u + 2}) :=
  spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)) ≫
    moduleMap hS Φ hΦ hpure

/-- On a chain of tuples the projection of the modules is the chain of positions. -/
theorem baseProj_tupleModules {n : ℕ} (c : ComposableArrows (PointedTuple (PerfectOver S)) n) :
    (baseProj hS Φ hΦ hpure).app (op ⦋n⦌) ((tupleModules hS Φ hΦ hpure).app (op ⦋n⦌) c) =
      c ⋙ PointedTuple.toFinPtd :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (spanDiagramsOver.toModules_proj (isTerminalBasePoint hS) (isAdmissible_units hS)
      (isAdmissible_pushDiagram hS) Φ hΦ
      (spanDiagramsOver.isCoCartesianEdge_push_degenerate (isTerminalBasePoint hS) Φ hpure
        (isAdmissible_pushDiagram hS)) (isOperadMap_unitsValue hS Φ hΦ hpure)) (op ⦋n⦌)) _

/-- Every entry of the target of a map of tuples is the only entry over it or the product over `S`
of the two entries over it. -/
def IsProductMap {Y Z : PointedTuple (PerfectOver S)} (g : Y ⟶ Z) : Prop :=
  ∀ j : Fin Z.index.card,
    (∃ (i : Fin Y.index.card) (h : g.index i = some j), IsIso (g.map i j h) ∧
      ∀ i', g.index i' = some j → i' = i) ∨
    ∃ (i₁ i₂ : Fin Y.index.card) (h₁ : g.index i₁ = some j) (h₂ : g.index i₂ = some j),
      i₁ ≠ i₂ ∧ IsProductOver (g.map i₁ j h₁).hom (g.map i₂ j h₂).hom ∧
        ∀ i', g.index i' = some j → i' = i₁ ∨ i' = i₂

variable (htr : commutativeModules.HasTransports PrLTensor.proj.{u, u + 1})

include hpure in
/-- Projections of tuples that move entries by isomorphisms go to coCartesian edges. -/
theorem isCoCartesianEdge_tupleModules_of_pure {Y Z : PointedTuple (PerfectOver S)} (g : Y ⟶ Z)
    (hg : FinPtd.IsInert (toFinPtd.map g))
    (hm : ∀ i j (h : g.index i = some j), IsIso (g.map i j h)) :
    IsCoCartesianEdge (baseProj hS Φ hΦ hpure)
      ((tupleModules hS Φ hΦ hpure).app _ (nerve.edgeMk g).edge) :=
  spanDiagramsOver.isCoCartesianEdge_toModules_forward_of_pure (isTerminalBasePoint hS)
    (PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1}
      hasUniversalObject.{u}).isCoCartesianFibration.1 Φ hpure hΦ _ _ _ _ isAdmissible_forward g
      hg hm

include htr in
/-- Maps of tuples that go to coCartesian edges compose. -/
theorem isCoCartesianEdge_tupleModules_comp {Y Z W : PointedTuple (PerfectOver S)} {g : Y ⟶ Z}
    {h : Z ⟶ W}
    (hg : IsCoCartesianEdge (baseProj hS Φ hΦ hpure)
      ((tupleModules hS Φ hΦ hpure).app _ (nerve.edgeMk g).edge))
    (hh : IsCoCartesianEdge (baseProj hS Φ hΦ hpure)
      ((tupleModules hS Φ hΦ hpure).app _ (nerve.edgeMk h).edge)) :
    IsCoCartesianEdge (baseProj hS Φ hΦ hpure)
      ((tupleModules hS Φ hΦ hpure).app _ (nerve.edgeMk (g ≫ h)).edge) := by
  have hin := (isSymmetricMonoidal_baseProj hS Φ hΦ hpure htr).isCoCartesianFibration.1
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff g h (g ≫ h)).2 rfl
  let t' := t.map (tupleModules hS Φ hΦ hpure)
  have key := IsCoCartesianEdge.comp_triangle hin t'.simplex (t'.d₂.symm ▸ hg) (t'.d₀.symm ▸ hh)
  rwa [t'.d₁] at key

include htr in
/-- **Maps to products go to coCartesian edges.** -/
theorem isCoCartesianEdge_tupleModules_of_products
    (hfold : SendsProductsToCoCartesian hS Φ hΦ hpure) {Y Z : PointedTuple (PerfectOver S)}
    (g : Y ⟶ Z) (hg : IsProductMap g) :
    IsCoCartesianEdge (baseProj hS Φ hΦ hpure)
      ((tupleModules hS Φ hΦ hpure).app _ (nerve.edgeMk g).edge) := by
  have hq := isSymmetricMonoidal_baseProj hS Φ hΦ hpure htr
  have hin := hq.isCoCartesianFibration.1
  obtain ⟨⟨n⟩, Z⟩ := Z
  refine hq.isCoCartesianEdge_of_rho ((nerve.edgeMk g).map (tupleModules hS Φ hΦ hpure)) (n := n)
    ((baseProj_tupleModules hS Φ hΦ hpure (ComposableArrows.mk₀ _)).trans
      (ComposableArrows.ext₀ rfl)) fun j => ?_
  let s : Fin 1 → Fin n := fun _ => j
  have hs : Function.Injective s := Function.injective_of_subsingleton s
  let r := toEntries (⟨FinPtd.of n, Z⟩ : PointedTuple (PerfectOver S)) s
  refine ⟨_, (nerve.edgeMk r).map (tupleModules hS Φ hΦ hpure),
    (nerve.edgeMk (g ≫ r)).map (tupleModules hS Φ hΦ hpure),
    isCoCartesianEdge_tupleModules_of_pure hS Φ hΦ hpure r (isInert_toEntries hs)
      isIso_toEntries, ?_, ⟨?_⟩, ?_⟩
  · have key : toFinPtd.map r = FinPtd.rho.{u + 2} n j := funext fun (i : Fin n) => by
      by_cases h : i = j
      · subst h
        exact (toEntries_index (Y := ⟨FinPtd.of n, Z⟩) hs 0).trans (if_pos rfl).symm
      · exact (toEntries_index_eq_none (Y := ⟨FinPtd.of n, Z⟩) (s := s)
          fun _ e => h e.symm).trans (if_neg h).symm
    exact (baseProj_tupleModules hS Φ hΦ hpure (ComposableArrows.mk₁ r)).trans
      (ComposableArrows.ext₁ rfl rfl (key.trans
        ((Category.id_comp (FinPtd.rho.{u + 2} n j ≫ 𝟙 _)).trans (Category.comp_id _)).symm))
  · exact ((nerve.nonempty_compStruct_iff g r (g ≫ r)).2 rfl).some.map _
  · rcases hg j with ⟨i, hi, hiso, hu⟩ | ⟨i₁, i₂, h₁, h₂, hne, hprod, hall⟩
    · refine isCoCartesianEdge_tupleModules_of_pure hS Φ hΦ hpure (g ≫ r)
        (fun k => ⟨i, ?_, fun i' h => ?_⟩) fun i' k h => ?_
      · exact (congrArg (fun o => Option.bind o r.index) hi).trans ((toEntries_index
          (Y := ⟨FinPtd.of n, Z⟩) hs k))
      · obtain ⟨j', hj', hr⟩ := Option.bind_eq_some_iff.1 h
        obtain rfl : j = j' := eq_of_toEntries_index hr
        exact hu i' hj'
      · obtain ⟨j', hj', hr⟩ := Option.bind_eq_some_iff.1 h
        obtain rfl : j = j' := eq_of_toEntries_index hr
        obtain rfl := hu i' hj'
        have := isIso_toEntries (Y := ⟨FinPtd.of n, Z⟩) (s := s) j k hr
        exact (congrArg IsIso (Hom.comp_map g r hj' hr h)).mpr inferInstance
    · let t : Fin 2 → Fin Y.index.card := ![i₁, i₂]
      have ht : Function.Injective t := by
        intro a b hab
        fin_cases a <;> fin_cases b
        exacts [rfl, absurd hab hne, absurd hab.symm hne, rfl]
      have htj : ∀ a, g.index (t a) = some j := by
        intro a
        fin_cases a
        exacts [h₁, h₂]
      let f : entries Y t ⟶ entries (⟨FinPtd.of n, Z⟩ : PointedTuple (PerfectOver S)) s :=
        { index := fun _ => some (0 : Fin 1)
          map := fun a _ _ => g.map (t a) j (htj a) }
      have hgr : g ≫ r = toEntries Y t ≫ f := by
        refine Hom.ext' (funext fun i => ?_) fun i k hl hr => ?_
        · change (g.index i).bind r.index = ((toEntries Y t).index i).bind f.index
          by_cases hi : g.index i = some j
          · obtain ⟨a, rfl⟩ : ∃ a, t a = i := (hall i hi).elim (fun e => ⟨0, e.symm⟩)
              fun e => ⟨1, e.symm⟩
            rw [hi, toEntries_index ht]
            exact toEntries_index (Y := ⟨FinPtd.of n, Z⟩) hs 0
          · rw [toEntries_index_eq_none fun a (e : t a = i) => hi (e ▸ htj a)]
            cases hi' : g.index i with
            | none => rfl
            | some j' =>
              exact toEntries_index_eq_none (Y := ⟨FinPtd.of n, Z⟩) (s := s)
                fun _ (e : j = j') => hi (e ▸ hi')
        · obtain ⟨a, ha, hf⟩ := Option.bind_eq_some_iff.1 hr
          obtain rfl := eq_of_toEntries_index ha
          have hk : r.index j = some k := (toEntries_index (Y := ⟨FinPtd.of n, Z⟩) hs 0).trans
            (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
          refine (Hom.comp_map g r (htj a) hk hl).trans (Eq.trans ?_
            (Hom.comp_map (toEntries Y t) f ha hf hr).symm)
          exact (Category.id_comp _).trans (Category.comp_id _).symm
      rw [hgr]
      refine isCoCartesianEdge_tupleModules_comp hS Φ hΦ hpure htr
        (isCoCartesianEdge_tupleModules_of_pure hS Φ hΦ hpure _ (isInert_toEntries ht)
          isIso_toEntries) ?_
      exact hfold f (0 : Fin 2) (1 : Fin 2) (0 : Fin 1) rfl rfl Fin.zero_ne_one
        (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1)
        (fun j' => Subsingleton.elim (α := Fin 1) _ _) hprod

end FurtherNotions.BimoduleTuples

end
