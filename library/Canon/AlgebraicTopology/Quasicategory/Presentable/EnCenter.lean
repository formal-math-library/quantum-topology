import Canon.AlgebraicTopology.Quasicategory.Presentable.EnCenter.Operad
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.FactorizationHomology.Finitary
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.LocallyConstant.Basic

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

/-- The objects of the category `Fin₊`: the pointed sets `⟨n⟩ = {∗, 1, …, n}` with an optional
second base point `+ ≠ ∗`. -/
def CategoryTheory.FinDoublyBased : Type :=
  Σ n : ℕ, Option (Fin n)

namespace CategoryTheory.FinDoublyBased
/-- The number of elements beside the base point. -/
abbrev card (X : FinDoublyBased) : ℕ := X.1

/-- The second base point, if there is one. -/
abbrev plus (X : FinDoublyBased) : Option (Fin X.card) := X.2

/-- The morphisms of the category `Fin₊` of doubly based sets: the maps `α` of pointed sets with
`α(+) ∈ {+, ∗}`, and with `+ ∈ α⁻¹(+)` if the target has a `+`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, §5.3, unnumbered. -/
@[ext]
structure Hom (X Y : FinDoublyBased) where
  /-- The map of pointed sets. -/
  toHom : FinPointed.of X.card ⟶ FinPointed.of Y.card
  map_plus : ∀ p ∈ X.plus, toHom.hom.toFun (some p) = none ∨ toHom.hom.toFun (some p) = Y.plus
  plus_mem : ∀ q ∈ Y.plus, ∃ p ∈ X.plus, toHom.hom.toFun (some p) = some q

/-- The category `Fin₊` of doubly based sets.  Its objects are the finite pointed sets with or
without a second base point `+`.  Its morphisms are the maps of pointed sets that send `+` to `+` or
to `∗`; if the target has a `+`, then so has the source, and the map sends it there.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, §5.3, unnumbered.
See more: ben-zvi-francis-nadler-integral-transforms p.41 -/
instance instCategory : Category FinDoublyBased where
  Hom := Hom
  id X := ⟨𝟙 _, fun _ hp => Or.inr hp.symm, fun q hq => ⟨q, hq, rfl⟩⟩
  comp {X Y Z} f g := ⟨f.toHom ≫ g.toHom, fun p hp => by
      change g.toHom.hom.toFun (f.toHom.hom.toFun (some p)) = none ∨
        g.toHom.hom.toFun (f.toHom.hom.toFun (some p)) = Z.plus
      rcases f.map_plus p hp with h | h <;> rw [h]
      · exact Or.inl g.toHom.hom.map_point
      · cases hY : Y.plus with
        | none => exact Or.inl g.toHom.hom.map_point
        | some q => exact g.map_plus q hY,
    fun r hr => by
      obtain ⟨q, hq, hg⟩ := g.plus_mem r hr
      obtain ⟨p, hp, hf⟩ := f.plus_mem q hq
      exact ⟨p, hp, by change g.toHom.hom.toFun (f.toHom.hom.toFun (some p)) = _; rw [hf, hg]⟩⟩
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

/-- The functor `Fin₊ → Fin∗` forgetting the second base point.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, §5.3, unnumbered.
Catalogue: rt-def-categories-doubly-based-sets-fin-f. -/
def forget : FinDoublyBased ⥤ FinPointed where
  obj X := FinPointed.of X.card
  map f := f.toHom

/-- `F₊ = F ×_{N(Fin∗)} N(Fin₊)` for an ∞-category `p : F → N(Fin∗)` over `Fin∗`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, §5.3, unnumbered.
Catalogue: rt-def-categories-doubly-based-sets-fin-f. -/
noncomputable def fiberProduct {X : SSet.{0}} (p : X ⟶ nerve FinPointed) : SSet.{0} :=
  pullback p (nerveMap forget)
end CategoryTheory.FinDoublyBased

namespace TopCat.OperadData
variable (F : OperadData)

theorem operatorId_comp {m n : ℕ} (x : F.Operators m n) :
    F.operatorComp (F.operatorId m) x = x := by
  refine congrArg (Sigma.mk x.1) (funext fun k => ?_)
  refine Eq.trans (F.comp_congr fun i => ?_) (F.comp_one (x.2 k))
  exact (F.relabel_trans _ _ _).symm.trans
    (congrArg (fun e => F.relabel e F.one) (Subsingleton.elim _ _))

theorem operatorComp_id {m n : ℕ} (x : F.Operators m n) :
    F.operatorComp x (F.operatorId n) = x := by
  refine congrArg (Sigma.mk x.1) (funext fun k => ?_)
  have h := F.relabel_comp (φ := fun _ : {j // x.1.hom.toFun j = k.1} => ())
    (φ' := fun j => (⟨x.1.hom.toFun j.1, j.2⟩ : {j // j = k.1})) (Equiv.refl _)
    (Equiv.ofUnique Unit {j // j = k.1}) (fun _ => Subsingleton.elim _ _) F.one
    fun _ => F.relabel (Equiv.subtypeUnivEquiv fun _ => rfl).symm (x.2 k)
  rw [F.one_comp, F.relabel_refl] at h
  refine Eq.trans (F.comp_congr fun i => ?_) h.symm
  obtain ⟨i, hi⟩ := i
  obtain ⟨k, hk⟩ := k
  obtain rfl : i = k := hi
  rw [← F.relabel_trans]
  rfl

theorem operatorComp_assoc {l m n p : ℕ} (x : F.Operators l m) (y : F.Operators m n)
    (z : F.Operators n p) :
    F.operatorComp (F.operatorComp x y) z = F.operatorComp x (F.operatorComp y z) := by
  refine congrArg (Sigma.mk (x.1 ≫ y.1 ≫ z.1)) (funext fun k => ?_)
  have h := F.comp_assoc
    (fun j : {j // z.1.hom.toFun (y.1.hom.toFun (x.1.hom.toFun j)) = k.1} =>
      (⟨x.1.hom.toFun j.1, j.2⟩ : {j // z.1.hom.toFun (y.1.hom.toFun j) = k.1}))
    (fun j => (⟨y.1.hom.toFun j.1, j.2⟩ : {j // z.1.hom.toFun j = k.1})) (z.2 k)
    (fun i => F.relabel (fiberEquiv y.1.hom.toFun z.1.hom.toFun i)
      (y.2 ⟨i.1, fun h => k.2 (by rw [← i.2, h]; exact z.1.hom.map_point)⟩))
    (fun i => F.relabel (fiberEquiv x.1.hom.toFun (fun j => z.1.hom.toFun (y.1.hom.toFun j)) i)
      (x.2 ⟨i.1, fun h => k.2 (by rw [← i.2, h]; exact (y.1 ≫ z.1).hom.map_point)⟩))
  refine Eq.trans (F.comp_congr fun i => ?_) h.symm
  refine Eq.trans (F.relabel_comp (S := {j // y.1.hom.toFun (x.1.hom.toFun j) = i.1})
    (T := {j // y.1.hom.toFun j = i.1}) (φ := fun j => ⟨x.1.hom.toFun j.1, j.2⟩)
    (φ' := fun j => ⟨⟨x.1.hom.toFun j.1.1, j.1.2⟩, j.2⟩)
    (fiberEquiv (fun j => y.1.hom.toFun (x.1.hom.toFun j)) z.1.hom.toFun i)
    (fiberEquiv y.1.hom.toFun z.1.hom.toFun i) (fun _ => rfl) _ _) (F.comp_congr fun t => ?_)
  rw [← F.relabel_trans, ← F.relabel_trans]
  rfl

theorem continuous_operatorComp (l m n : ℕ) :
    Continuous fun p : F.Operators l m × F.Operators m n => F.operatorComp p.1 p.2 := by
  refine ProdSumDom.continuous_prod_sigma fun g => Continuous.comp (g := fun p :
    (∀ i : {i : Option (Fin n) // i ≠ none}, F.ops {j // g.hom.toFun j = i.1}) × F.Operators l m =>
      F.operatorComp p.2 ⟨g, p.1⟩) (ProdSumDom.continuous_prod_sigma fun f => ?_) continuous_swap
  refine Continuous.comp (g := Sigma.mk (f ≫ g)) continuous_sigmaMk (continuous_pi fun k => ?_)
  have hi (i : {i // g.hom.toFun i = k.1}) : i.1 ≠ none := fun h =>
    k.2 (by rw [← i.2, h]; exact g.hom.map_point)
  exact (F.continuous_comp (S := {j // g.hom.toFun (f.hom.toFun j) = k.1})
    (T := {i // g.hom.toFun i = k.1}) fun j => ⟨f.hom.toFun j.1, j.2⟩).comp
      (f := fun q : (∀ i : {i : Option (Fin n) // i ≠ none}, F.ops {j // g.hom.toFun j = i.1}) ×
          (∀ i : {i : Option (Fin m) // i ≠ none}, F.ops {j // f.hom.toFun j = i.1}) =>
        (q.1 k, fun i => F.relabel (fiberEquiv _ _ i) (q.2 ⟨i.1, hi i⟩))) (by fun_prop)

/-- The objects of the category of operators of `F`: the natural numbers, `n` standing for the
pointed set `⟨n⟩ = {∗, 1, …, n}`. -/
def OperatorCategory (_F : OperadData) : Type := ℕ

namespace OperatorCategory
variable {F}

/-- The category of operators of `F`. -/
instance instCategory : Category.{0} F.OperatorCategory where
  Hom m n := F.Operators m n
  id n := F.operatorId n
  comp x y := F.operatorComp x y
  id_comp := F.operatorId_comp
  comp_id := F.operatorComp_id
  assoc := F.operatorComp_assoc

instance (m n : F.OperatorCategory) : TopologicalSpace (m ⟶ n) :=
  inferInstanceAs (TopologicalSpace (F.Operators m n))

/-- The category of operators is enriched in topological spaces. -/
instance instEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory TopCat.{0} F.OperatorCategory where
  Hom m n := TopCat.of (m ⟶ n)
  id n := TopCat.ofHom ⟨fun _ => 𝟙 n, continuous_const⟩
  comp l m n := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, F.continuous_operatorComp l m n⟩
  id_comp m n := by ext f; exact Category.id_comp (f : m ⟶ n)
  comp_id m n := by ext f; exact Category.comp_id (f : m ⟶ n)
  assoc l m n p := by ext f; exact Category.assoc (f.1 : l ⟶ m) f.2.1 f.2.2
  homEquiv {m n} :=
    { toFun := fun f => TopCat.ofHom ⟨fun _ => f, continuous_const⟩
      invFun := fun g => g PUnit.unit
      left_inv := fun f => rfl
      right_inv := fun g => by ext; rfl }
  homEquiv_id n := rfl
  homEquiv_comp f g := rfl

/-- The simplicial category of operators: the singular simplicial sets of the mapping spaces. -/
noncomputable instance instSimplicialCategory : SimplicialCategory F.OperatorCategory :=
  TransportEnrichment.enrichedOrdinaryCategory (C := F.OperatorCategory) TopCat.toSSet
    SingularUnit.unitHomEquiv (fun _ _ => rfl)

theorem homEquiv'_eq {m n : F.OperatorCategory} (x : m ⟶ n) :
    SimplicialCategory.homEquiv' m n x = TopCat.toSSetObj₀Equiv.symm x := by
  have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
      TopCat.toSSetObj₀Equiv.symm PUnit.unit :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
  change (TopCat.toSSet.map (eHomEquiv TopCat x)).app _
    ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit) = _
  rw [hs]
  rfl

theorem homEquiv'_symm_eq {m n : F.OperatorCategory} (s : (SimplicialCategory.sHom m n) _⦋0⦌) :
    (SimplicialCategory.homEquiv' m n).symm s = TopCat.toSSetObj₀Equiv s :=
  (SimplicialCategory.homEquiv' m n).symm_apply_eq.2
    (by rw [homEquiv'_eq, Equiv.symm_apply_apply])

/-- The functor to finite pointed sets that forgets the operations. -/
def forget (F : OperadData) : F.OperatorCategory ⥤ FinPointed where
  obj n := FinPointed.of n
  map x := x.1

theorem isConstantOnEdges_forget : CoherentNerve.IsConstantOnEdges (forget F) := by
  intro m n e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq]
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have h : IsLocallyConstant fun x : F.Operators m n => x.1 :=
    fun s => isOpen_sigma_fst_preimage s
  exact (h.comp_continuous (TopCat.toSSetObjEquiv (TopCat.of (F.Operators m n))
    (Opposite.op ⦋1⦌) e).continuous).apply_eq_of_preconnectedSpace _ _

end OperatorCategory

/-- The ∞-category of a topological operad: the simplicial nerve of its category of operators, whose
objects are the finite pointed sets and whose mapping spaces are `∐_{f : J_∗ → I_∗} ∏_I F(f⁻¹{i})`.

See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, §5.3, unnumbered.
See more: ben-zvi-francis-nadler-integral-transforms p.41 -/
noncomputable def nerve : SSet.{0} :=
  SimplicialNerve F.OperatorCategory

/-- The map from the ∞-category of `F` to the nerve of the category of finite pointed sets. -/
noncomputable def toNerveFinPointed : F.nerve ⟶ CategoryTheory.nerve FinPointed where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp (OperatorCategory.isConstantOnEdges_forget (F := F)) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality
      (OperatorCategory.isConstantOnEdges_forget (F := F)) g.unop S

/-- `F₊ = F ×_{N(Fin∗)} N(Fin₊)` for the ∞-category `F` of a topological operad.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, §5.3, unnumbered.
See more: ben-zvi-francis-nadler-integral-transforms p.41 -/
noncomputable def plus : SSet.{0} :=
  FinDoublyBased.fiberProduct F.toNerveFinPointed

end TopCat.OperadData

namespace SSet
/-- An *object* `M ∈ 𝐌` of `𝐌` in a pointed ∞-category `(C, 1_C)`: a morphism `1_C → 𝐌`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, p. 415, prose.
Catalogue: rt-def-object-functional-pointed-higher-category. -/
abbrev ObjectOf.{u} {C : SSet.{u}} (one M : C _⦋0⦌) : Type u := Edge one M

/-- A *functional* `M̌` on `𝐌` in a pointed ∞-category `(C, 1_C)`: a morphism `𝐌 → 1_C`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, p. 415, prose.
Catalogue: rt-def-object-functional-pointed-higher-category. -/
abbrev Functional.{u} {C : SSet.{u}} (one M : C _⦋0⦌) : Type u := Edge M one
end SSet
