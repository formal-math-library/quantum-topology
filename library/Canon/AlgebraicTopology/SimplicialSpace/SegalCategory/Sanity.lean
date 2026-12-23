import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory
import Canon.Lemmas.ComplementaryLemmas.SegalSuspension
import Canon.Lemmas.ComplementaryLemmas.SegalSuspension.Connected
import Canon.Lemmas.FoundationalLemmas.KLocal.ChainModel
import Canon.Lemmas.Topology.CubeLifts
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.ModelCategory.Injective
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

universe w v u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace SegalCategoryEnrichedSanity

/-- The vertex `(0)` maps to the edge `(0, 1)` of `Δ_{Fin 2}` by the face `δ 1` (the source). -/
theorem exists_vertex_to_edge_source :
    ∃ g : OverSet.mk 0 (fun _ => (0 : Fin 2)) ⟶ OverSet.mk 1 ![0, 1],
      g.left = SimplexCategory.δ 1 :=
  ⟨CostructuredArrow.homMk (SimplexCategory.δ 1)
    (ConcreteCategory.hom_ext _ _ fun ⟨i⟩ => by fin_cases i; rfl), rfl⟩

/-- Non-instance: no morphism of `Δ_{Fin 3}` from the vertex `(2)` to the edge `(0, 1)`. -/
theorem isEmpty_vertex_to_edge :
    IsEmpty (OverSet.mk 0 (fun _ => (2 : Fin 3)) ⟶ OverSet.mk 1 ![0, 1]) :=
  ⟨fun g => by
    have h := ConcreteCategory.congr_hom (CostructuredArrow.w g) ⟨(0 : Fin 1)⟩
    change ![(0 : Fin 3), 1] (g.left.toOrderHom 0) = 2 at h
    revert h
    generalize g.left.toOrderHom 0 = k
    revert k
    decide⟩

/-- `X(φ)` is a one-point set over a vertex `φ`, after applying `π₀`. -/
theorem nonempty_uniqueFibre {M : Type u} [Category.{v} M] {W : MorphismProperty M}
    (S : SegalicRelativeCategory.{w} W) (A : EnrichedPrecategory.{w} M)
    (φ : (forget SimplexCategory ⋙ uliftFunctor.{w}).obj ⦋0⦌ ⟶ A.Obj) :
    Nonempty (Unique (S.π₀.obj (A.X.obj (op (CostructuredArrow.mk φ))))) := by
  have hφ : φ = TypeCat.ofHom (fun _ => φ ⟨(0 : Fin 1)⟩) := ConcreteCategory.hom_ext _ _
    fun ⟨i⟩ => congrArg (fun j : Fin 1 => φ ⟨j⟩) (Subsingleton.elim (α := Fin 1) i 0)
  rw [hφ]
  have := S.preservesFiniteProducts
  exact ⟨Types.isTerminalEquivUnique _
    (IsTerminal.isTerminalObj S.π₀ _ (A.isTerminal (φ ⟨(0 : Fin 1)⟩)).some)⟩

/-- `(Set, Isom, id)` is a Segalic relative category. -/
def typesSegalic : SegalicRelativeCategory.{0} (MorphismProperty.isomorphisms (Type)) where
  prod_map_id_mem _ _ f Z hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (prod.mapIso (asIso f) (Iso.refl Z)).hom)
  π₀ := 𝟭 _
  isInvertedBy _ _ _ hf := hf
  preservesFiniteProducts := inferInstance

/-- Test (Example 5.9): the vertices of the simplicial set of a `(Set, Isom)`-precategory
`(S, X)` are the elements of `S`. -/
theorem nerve_vertex_bijective (A : EnrichedPrecategory.{0} (Type)) :
    Function.Bijective (fun x : (EnrichedPrecategory.nerve (𝟭 (Type))).obj A _⦋0⦌ =>
      x.1 ⟨(0 : Fin 1)⟩) := by
  refine ⟨fun ⟨φ, x⟩ ⟨ψ, y⟩ h => ?_, fun s => ?_⟩
  · have hφψ : φ = ψ := ConcreteCategory.hom_ext _ _ fun ⟨i⟩ =>
      (congrArg (fun j : Fin 1 => φ ⟨j⟩) (Subsingleton.elim (α := Fin 1) i 0)).trans
        (h.trans (congrArg (fun j : Fin 1 => ψ ⟨j⟩) (Subsingleton.elim (α := Fin 1) 0 i)))
    subst hφψ
    have hu := (nonempty_uniqueFibre typesSegalic A φ).some
    exact Sigma.ext rfl (heq_of_eq ((hu.uniq x).trans (hu.uniq y).symm))
  · obtain ⟨ht⟩ := A.isTerminal s
    exact ⟨⟨TypeCat.ofHom fun _ => s, (Types.isTerminalEquivUnique _ ht).toInhabited.default⟩,
      rfl⟩

/-- Non-instance: in a `(Set, Isom)`-precategory, `X(s)` is never a two-element set. -/
theorem isEmpty_vertex_equiv_bool (A : EnrichedPrecategory.{0} (Type)) (s : A.Obj) :
    IsEmpty (A.X.obj (op (OverSet.mk 0 fun _ => s)) ≃ Bool) :=
  ⟨fun e => by
    obtain ⟨h⟩ := A.isTerminal s
    have hu := Types.isTerminalEquivUnique _ h
    exact Bool.false_ne_true (e.symm.injective ((hu.uniq _).trans (hu.uniq _).symm))⟩

/-- Two elements of `PLift P` are equal. -/
theorem plift_eq {P : Prop} (a b : PLift P) : a = b := by
  cases a; cases b; rfl

/-- The chaotic `(Set, Isom)`-precategory on `S`, `X ≡ PUnit`. -/
def chaotic (S : Type) : EnrichedPrecategory.{0} (Type) where
  Obj := S
  X := (Functor.const _).obj PUnit
  isTerminal _ := ⟨Types.isTerminalPUnit⟩

/-- The precategory on `S` whose simplices are labellings taking at most two values. -/
def twoValued (S : Type) : EnrichedPrecategory.{0} (Type) where
  Obj := S
  X :=
    { obj x := PLift (∃ a b : S, ∀ i, x.unop.hom i = a ∨ x.unop.hom i = b)
      map g := TypeCat.ofHom fun p => ⟨by
        obtain ⟨a, b, h⟩ := p.down
        refine ⟨a, b, fun i => ?_⟩
        rw [← ConcreteCategory.congr_hom (CostructuredArrow.w g.unop) i]
        exact h _⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  isTerminal s := ⟨(Types.isTerminalEquivUnique _).symm
    { default := ⟨⟨s, s, fun _ => Or.inl rfl⟩⟩, uniq := fun _ => plift_eq _ _ }⟩

/-- The discrete `(Set, Isom)`-precategory on `S`: only constant labellings. -/
def discrete (S : Type) : EnrichedPrecategory.{0} (Type) where
  Obj := S
  X :=
    { obj x := PLift (∀ i j, x.unop.hom i = x.unop.hom j)
      map g := TypeCat.ofHom fun p => ⟨fun i j => by
        rw [← ConcreteCategory.congr_hom (CostructuredArrow.w g.unop) i,
          ← ConcreteCategory.congr_hom (CostructuredArrow.w g.unop) j]
        exact p.down _ _⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  isTerminal _ := ⟨(Types.isTerminalEquivUnique _).symm
    { default := ⟨fun _ _ => rfl⟩, uniq := fun _ => plift_eq _ _ }⟩

/-- The chaotic precategory satisfies the Segal condition. -/
theorem isSegal_chaotic (S : Type) :
    (chaotic S).IsSegal (MorphismProperty.isomorphisms (Type)) := fun _ _ =>
  isIso_of_isTerminal Types.isTerminalPUnit
    (IsTerminal.ofIso ((Types.isTerminalEquivUnique _).symm
      { default := fun _ => PUnit.unit, uniq := fun _ => funext fun _ => rfl })
      (Types.productIso _).symm) _

/-- Non-instance: labellings of `{0, 1, 2}` with at most two values fail the Segal condition at
`n = 2`: the triangle `(0, 1, 2)` is missing while its edges `(0, 1)`, `(1, 2)` are present. -/
theorem not_isSegal_twoValued :
    ¬ (twoValued (Fin 3)).IsSegal (MorphismProperty.isomorphisms (Type)) := by
  intro h
  have hiso : IsIso ((twoValued (Fin 3)).segalMap (OverSet.mk (S := Fin 3) 2 ![0, 1, 2])) :=
    h _ le_rfl
  have two : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  obtain ⟨p, -⟩ := ((isIso_iff_bijective _).1 hiso).2 ((Types.productIso _).inv fun i =>
    ⟨⟨_, _, fun ⟨j⟩ => (two j).elim
      (fun hj => Or.inl (congrArg (fun k : Fin 2 => ((forget SimplexCategory ⋙
        uliftFunctor).map (mkOfSucc i) ≫ (OverSet.mk 2 ![(0 : Fin 3), 1, 2]).hom) ⟨k⟩) hj))
      (fun hj => Or.inr (congrArg (fun k : Fin 2 => ((forget SimplexCategory ⋙
        uliftFunctor).map (mkOfSucc i) ≫ (OverSet.mk 2 ![(0 : Fin 3), 1, 2]).hom) ⟨k⟩) hj))⟩⟩)
  obtain ⟨a, b, hab⟩ := p.down
  have key : ∀ a b : Fin 3, ¬ ((0 = a ∨ 0 = b) ∧ (1 = a ∨ 1 = b) ∧ (2 = a ∨ 2 = b)) := by
    decide
  exact key a b ⟨hab ⟨(0 : Fin 3)⟩, hab ⟨(1 : Fin 3)⟩, hab ⟨(2 : Fin 3)⟩⟩

/-- The discrete precategory satisfies the Segal condition. -/
theorem isSegal_discrete (S : Type) :
    (discrete S).IsSegal (MorphismProperty.isomorphisms (Type)) := by
  intro x _
  refine (isIso_iff_bijective _).2 ⟨fun p q _ => plift_eq p q, fun y => ?_⟩
  have hy := fun i => ((Types.productIso _).hom y i).down
  have h0 : ∀ i : Fin (x.left.len + 1),
      x.hom ⟨i⟩ = x.hom ⟨(0 : Fin (x.left.len + 1))⟩ := fun i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hy i ⟨(1 : Fin 2)⟩ ⟨(0 : Fin 2)⟩).trans ih
  exact ⟨⟨fun ⟨i⟩ ⟨j⟩ => (h0 i).trans (h0 j).symm⟩,
    (Types.productIso _).toEquiv.injective (funext fun _ => plift_eq _ _)⟩

/-- The objects of `hX` are the objects of `X` (any Segalic `(M, W, π₀)`). -/
theorem nonempty_homotopyCategory_obj_equiv {M : Type u} [Category.{v} M] [HasFiniteProducts M]
    {W : MorphismProperty M} (S : SegalicRelativeCategory.{w} W)
    (A : EnrichedSegalCategory.{w} W) :
    Nonempty ((EnrichedSegalCategory.homotopyCategoryFunctor S).obj A ≃ A.obj.Obj) :=
  ⟨(SSet.hoFunctor.obj.equiv _).trans
    ((@Equiv.sigmaUnique _ _ fun φ => (nonempty_uniqueFibre S A.obj φ).some).trans
    { toFun := fun φ => φ ⟨(0 : Fin 1)⟩
      invFun := fun s => TypeCat.ofHom fun _ => s
      left_inv := fun φ => ConcreteCategory.hom_ext _ _ fun ⟨i⟩ =>
        congrArg (fun j : Fin 1 => φ ⟨j⟩) (Subsingleton.elim (α := Fin 1) 0 i)
      right_inv := fun _ => rfl })⟩

/-- The discrete Segal category on `{0, 1}`. -/
def discreteSeg : EnrichedSegalCategory.{0} (MorphismProperty.isomorphisms (Type)) :=
  ⟨discrete (Fin 2), isSegal_discrete _⟩

/-- The vertex `i` of the simplicial set of `discrete (Fin 2)`. -/
def discreteVertex (i : Fin 2) :
    ((EnrichedPrecategory.nerve (𝟭 (Type))).obj (discrete (Fin 2))) _⦋0⦌ :=
  ⟨TypeCat.ofHom fun _ => i, ⟨fun _ _ => rfl⟩⟩

/-- In `h` of the discrete Segal category on `{0, 1}` there is no morphism `0 → 1`. -/
theorem isEmpty_hom_discrete :
    IsEmpty ((SSet.Truncated.HomotopyCategory.mk (discreteVertex 0) :
        (EnrichedSegalCategory.homotopyCategoryFunctor typesSegalic).obj discreteSeg) ⟶
      SSet.Truncated.HomotopyCategory.mk (discreteVertex 1)) :=
  ⟨fun f => by
    let G := SSet.Truncated.HomotopyCategory.lift (D := Discrete (Fin 2))
      (V := (SSet.truncation 2).obj ((EnrichedPrecategory.nerve (𝟭 (Type))).obj (discrete (Fin 2))))
      (fun v => ⟨v.1 ⟨(0 : Fin 1)⟩⟩)
      (fun e => eqToHom (congrArg Discrete.mk
        ((congrArg (fun v => v.1 ⟨(0 : Fin 1)⟩) e.src_eq).symm.trans ((e.edge.2.down _ _).trans
          (congrArg (fun v => v.1 ⟨(0 : Fin 1)⟩) e.tgt_eq)))))
      (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    exact (by decide : (0 : Fin 2) ≠ 1) (Discrete.eq_of_hom (G.map f))⟩

/-- Identities are weak equivalences. -/
theorem weakEquivalences_id {M : Type u} [Category.{v} M] [HasFiniteProducts M]
    {W : MorphismProperty M} (S : SegalicRelativeCategory.{w} W)
    (A : EnrichedSegalCategory.{w} W) : EnrichedSegalCategory.weakEquivalences S (𝟙 A) := by
  have := S.isMultiplicative
  refine ⟨?_, fun _ _ => W.id_mem _⟩
  rw [CategoryTheory.Functor.map_id]
  exact (CategoryTheory.Equivalence.refl
    (C := (EnrichedSegalCategory.homotopyCategoryFunctor S).obj A)).isEquivalence_functor

/-- The inclusion of the empty Segal category into the point. -/
def emptyToPoint :
    (⟨chaotic PEmpty, isSegal_chaotic _⟩ : EnrichedSegalCategory.{0}
      (MorphismProperty.isomorphisms (Type))) ⟶ ⟨chaotic PUnit, isSegal_chaotic _⟩ :=
  ObjectProperty.homMk ⟨PEmpty.elim, { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }⟩

/-- Non-instance: `∅ → ∗` satisfies condition (2) vacuously but `h` of it is not an equivalence. -/
theorem not_weakEquivalences_emptyToPoint :
    ¬ EnrichedSegalCategory.weakEquivalences typesSegalic emptyToPoint := by
  rintro ⟨h, -⟩
  let y := (SSet.hoFunctor.obj.equiv ((EnrichedPrecategory.nerve (𝟭 (Type))).obj
    (chaotic PUnit))).symm ⟨TypeCat.ofHom fun _ => PUnit.unit, PUnit.unit⟩
  exact ((SSet.hoFunctor.obj.equiv ((EnrichedPrecategory.nerve (𝟭 (Type))).obj (chaotic PEmpty))
    (((EnrichedSegalCategory.homotopyCategoryFunctor
    typesSegalic).map emptyToPoint).toFunctor.objPreimage y)).1 ⟨(0 : Fin 1)⟩).elim

/-- The π₀ of the empty Segal category is empty. -/
theorem isEmpty_π₀_empty :
    IsEmpty ((EnrichedSegalCategory.π₀ typesSegalic).obj
      (⟨chaotic PEmpty, isSegal_chaotic _⟩ : EnrichedSegalCategory.{0}
        (MorphismProperty.isomorphisms (Type)))) :=
  ⟨fun q => Quotient.inductionOn q fun x =>
    ((nonempty_homotopyCategory_obj_equiv typesSegalic _).some x).elim⟩

/-- The π₀ of the discrete Segal category on `{0, 1}` has two elements. -/
theorem card_π₀_discreteSeg :
    Nat.card ((EnrichedSegalCategory.π₀ typesSegalic).obj discreteSeg) = 2 := by
  let v : Fin 2 → (EnrichedSegalCategory.homotopyCategoryFunctor typesSegalic).obj discreteSeg :=
    fun i => SSet.Truncated.HomotopyCategory.mk (discreteVertex i)
  have e : (EnrichedSegalCategory.homotopyCategoryFunctor typesSegalic).obj discreteSeg ≃ Fin 2 :=
    (nonempty_homotopyCategory_obj_equiv typesSegalic discreteSeg).some
  have : Finite ((EnrichedSegalCategory.homotopyCategoryFunctor typesSegalic).obj discreteSeg) :=
    Finite.of_equiv _ e.symm
  have hsurj : Function.Surjective (Quotient.mk (isIsomorphicSetoid
      ((EnrichedSegalCategory.homotopyCategoryFunctor typesSegalic).obj discreteSeg))) :=
    Quotient.mk_surjective
  have : Finite ((EnrichedSegalCategory.π₀ typesSegalic).obj discreteSeg) :=
    Finite.of_surjective _ hsurj
  refine le_antisymm ?_ ?_
  · exact (Nat.card_le_card_of_surjective _ hsurj).trans_eq
      ((Nat.card_congr e).trans (Nat.card_fin 2))
  · have hinj : Function.Injective (fun i : Fin 2 =>
        (Quotient.mk (isIsomorphicSetoid _) (v i) :
          (EnrichedSegalCategory.π₀ typesSegalic).obj discreteSeg)) := by
      intro i j h
      obtain ⟨f⟩ := Quotient.exact h
      have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
      rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
      · rfl
      · exact (isEmpty_hom_discrete.false f.hom).elim
      · exact (isEmpty_hom_discrete.false f.inv).elim
      · rfl
    exact (Nat.card_fin 2).symm.le.trans (Nat.card_le_card_of_injective _ hinj)

section

open HomotopicalAlgebra

/-- The precategory on `S` with every `X(s₀, …, sₙ)` terminal. -/
noncomputable def terminalPrecategory (M : Type u) [Category.{v} M] [ModelCategory M]
    (S : Type) : EnrichedPrecategory.{0} M where
  Obj := S
  X := (Functor.const _).obj (⊤_ M)
  isTerminal _ := ⟨terminalIsTerminal⟩

/-- The map identifying the two objects of `terminalPrecategory M (Fin 2)`. -/
noncomputable def fold (M : Type u) [Category.{v} M] [ModelCategory M] :
    terminalPrecategory M (Fin 2) ⟶ terminalPrecategory M PUnit :=
  ⟨fun _ => PUnit.unit, { app := fun _ => 𝟙 _ }⟩

/-- Identities are cofibrations of both `Seg^inj_M` and `Seg^proj_M`. -/
theorem id_mem_injectiveCofibrations_projectiveCofibrations (M : Type u) [Category.{v} M]
    [ModelCategory M] (A : EnrichedPrecategory.{w} M) :
    EnrichedPrecategory.injectiveCofibrations M (𝟙 A) ∧
      EnrichedPrecategory.projectiveCofibrations M (𝟙 A) :=
  ⟨⟨Function.injective_id, fun _ => (cofibrations M).id_mem _,
    fun _ t ⟨i, hi⟩ => (hi ⟨t i, rfl⟩).elim, fun t ht => (ht ⟨t, rfl⟩).elim⟩,
    MorphismProperty.llp_of_isIso _ _⟩

/-- Injective cofibrations are closed under composition. -/
theorem injectiveCofibrations_comp {M : Type u} [Category.{v} M] [ModelCategory M]
    {A B C : EnrichedPrecategory.{w} M} {f : A ⟶ B} {g : B ⟶ C}
    (hf : EnrichedPrecategory.injectiveCofibrations M f)
    (hg : EnrichedPrecategory.injectiveCofibrations M g) :
    EnrichedPrecategory.injectiveCofibrations M (f ≫ g) := by
  obtain ⟨hf₀, hf₁, hf₂, hf₃⟩ := hf
  obtain ⟨hg₀, hg₁, hg₂, hg₃⟩ := hg
  refine ⟨hg₀.comp hf₀, fun x => (cofibrations M).comp_mem _ _ (hf₁ x) (hg₁ _), ?_, ?_⟩
  · intro n t ⟨i, hi⟩ ⟨j, hj⟩
    by_cases h : ∀ k, t k ∈ Set.range g.onObj
    · choose s hs using h
      obtain rfl : g.onObj ∘ s = t := funext hs
      exact @isCofibrant_of_cofibration _ _ _ _ _ _ _ (g.app.app (op (.mk n s)))
        ((cofibration_iff _).2 (hg₁ _)) (hf₂ n s ⟨i, fun ⟨a, ha⟩ => hi ⟨a, congrArg g.onObj ha⟩⟩
          ⟨j, fun h => hj (congrArg g.onObj h)⟩)
    · exact hg₂ n t (not_forall.1 h) ⟨j, hj⟩
  · intro t ht n
    by_cases h : t ∈ Set.range g.onObj
    · obtain ⟨s, rfl⟩ := h
      have h₁ := (cofibrations M).comp_mem _ _
        (hf₃ s (fun ⟨a, ha⟩ => ht ⟨a, congrArg g.onObj ha⟩) n) (hg₁ (op (.mk n fun _ => s)))
      rw [g.app.naturality] at h₁
      have := isIso_of_isTerminal (B.isTerminal s).some (C.isTerminal (g.onObj s)).some
        (g.app.app (op (.mk 0 fun _ => s)))
      exact (@MorphismProperty.cancel_left_of_respectsIso _ _ (cofibrations M) _ _ _ _
        (g.app.app (op (.mk 0 fun _ => s))) _ this).1 h₁
    · exact hg₃ t h n

/-- The mapping objects of a cofibrant precategory are cofibrant: if the map from a precategory
without objects to `B` is an injective cofibration, then `B(a, b)` is cofibrant for `a ≠ b`. Catches
injective cofibrations that are tested only over tuples of the source. -/
theorem isCofibrant_of_injectiveCofibrations {M : Type u} [Category.{v} M] [ModelCategory M]
    {A B : EnrichedPrecategory.{w} M} {f : A ⟶ B} (hA : IsEmpty A.Obj)
    (hf : EnrichedPrecategory.injectiveCofibrations M f) {a b : B.Obj} (h : a ≠ b) :
    IsCofibrant (B.X.obj (op (.mk 1 ![a, b]))) :=
  hf.2.2.1 1 _ ⟨0, fun ⟨a, _⟩ => hA.false a⟩ ⟨1, h.symm⟩

/-- A tuple that is a part of a constant tuple is constant. -/
theorem eq_of_hom {S : Type w} {x y : (OverSet S)ᵒᵖ} (g : x ⟶ y)
    (hx : ∀ i j, x.unop.hom i = x.unop.hom j) : ∀ i j, y.unop.hom i = y.unop.hom j := fun i j => by
  rw [← ConcreteCategory.congr_hom (CostructuredArrow.w g.unop) i,
    ← ConcreteCategory.congr_hom (CostructuredArrow.w g.unop) j]
  exact hx _ _

/-- The precategory on `S` in which `X(s₀, …, sₙ)` is `m` if the `sᵢ` are not all equal. -/
noncomputable def constantMapping {M : Type u} [Category.{v} M] [ModelCategory M] (S : Type w)
    (m : M) : EnrichedPrecategory.{w} M where
  Obj := S
  X :=
    { obj x := ∏ᶜ fun _ : PLift (¬ ∀ i j, x.unop.hom i = x.unop.hom j) => m
      map g := Pi.lift fun h => Pi.π (fun _ => m) ⟨fun hx => h.down (eq_of_hom g hx)⟩
      map_id _ := Pi.hom_ext _ _ fun _ => (Pi.lift_π _ _).trans (Category.id_comp _).symm
      map_comp _ _ := Pi.hom_ext _ _ fun _ => by simp }
  isTerminal _ := ⟨IsTerminal.ofUniqueHom (fun _ => Pi.lift fun h => (h.down fun _ _ => rfl).elim)
    fun _ _ => Pi.hom_ext _ _ fun h => (h.down fun _ _ => rfl).elim⟩

/-- Non-instance: if some object of `M` is not cofibrant, then some precategory is not cofibrant
for the injective cofibrations. -/
theorem exists_not_injectiveCofibrations {M : Type u} [Category.{v} M] [ModelCategory M] {m : M}
    (hm : ¬ IsCofibrant m) : ∃ (A B : EnrichedPrecategory.{0} M) (f : A ⟶ B), IsEmpty A.Obj ∧
      ¬ EnrichedPrecategory.injectiveCofibrations M f := by
  refine ⟨constantMapping PEmpty m, constantMapping Bool m,
    ⟨PEmpty.elim, { app := fun x => (x.unop.hom ⟨0⟩).elim,
                    naturality := fun x => (x.unop.hom ⟨0⟩).elim }⟩,
    inferInstanceAs (IsEmpty PEmpty), fun hf => hm ?_⟩
  have h := isCofibrant_of_injectiveCofibrations (inferInstanceAs (IsEmpty PEmpty)) hf
    (a := false) (b := true) Bool.false_ne_true
  let e : (constantMapping Bool m).X.obj (op (.mk 1 ![false, true])) ≅ m :=
    @productUniqueIso _ _ _ ⟨⟨⟨fun h => Bool.false_ne_true (h ⟨0⟩ ⟨1⟩)⟩⟩, fun _ => rfl⟩ fun _ => m
  exact isCofibrant_of_cofibration e.hom

/-- Non-instance, in the model category `Chain` of four points. -/
theorem exists_not_injectiveCofibrations_chain :
    ∃ (A B : EnrichedPrecategory.{0} FoundationalLemmas.KLocal.Chain) (f : A ⟶ B),
      IsEmpty A.Obj ∧ ¬ EnrichedPrecategory.injectiveCofibrations _ f :=
  exists_not_injectiveCofibrations FoundationalLemmas.KLocal.Chain.not_isCofibrant_one

/-- If every monomorphism of `M` is a cofibration, as in the theorems of the source, then a map is
an injective cofibration as soon as it is injective on objects and a cofibration over every tuple
of objects of its source. -/
theorem injectiveCofibrations_iff_of_monomorphisms_le {M : Type u} [Category.{v} M]
    [ModelCategory M] [InitialMonoClass M] (hM : MorphismProperty.monomorphisms M ≤ cofibrations M)
    {A B : EnrichedPrecategory.{w} M} (f : A ⟶ B) :
    EnrichedPrecategory.injectiveCofibrations M f ↔
      Function.Injective f.onObj ∧ ∀ x, cofibrations M (f.app.app x) :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ _ _ _ => (cofibration_iff _).2
    (hM _ (MorphismProperty.monomorphisms.infer_property _)),
    fun t _ _ => hM _ ((B.isTerminal t).some.mono_from _)⟩⟩

/-- Non-instance: a map identifying two objects is not an injective cofibration. -/
theorem not_injectiveCofibrations_fold (M : Type u) [Category.{v} M] [ModelCategory M] :
    ¬ EnrichedPrecategory.injectiveCofibrations M (fold M) := by
  rintro ⟨h, -⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (@h (0 : Fin 2) (1 : Fin 2) rfl)

/-- Non-instance: a map identifying two objects is not a projective cofibration (it is a
projective trivial fibration without a retraction). -/
theorem not_projectiveCofibrations_fold (M : Type u) [Category.{v} M] [ModelCategory M] :
    ¬ EnrichedPrecategory.projectiveCofibrations M (fold M) := by
  intro h
  have hT : EnrichedPrecategory.projectiveTrivialFibrations M (fold M) :=
    ⟨fun _ => ⟨(0 : Fin 2), rfl⟩, fun _ => (trivialFibrations M).id_mem _⟩
  have := h _ hT
  have sq : CommSq (𝟙 _) (fold M) (fold M) (𝟙 _) := ⟨rfl⟩
  have h0 := congrArg (fun g : terminalPrecategory M (Fin 2) ⟶ _ => g.onObj (0 : Fin 2))
    sq.fac_left
  have h1 := congrArg (fun g : terminalPrecategory M (Fin 2) ⟶ _ => g.onObj (1 : Fin 2))
    sq.fac_left
  exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans h1)

end

/-- The identity of any simplicial space is a DK-equivalence. -/
theorem isDKEquivalence_id (X : SimplicialObject DeltaGenerated.{u}) :
    SimplicialObject.IsDKEquivalence (𝟙 X) := by
  have hp : SimplicialObject.pathComponentsMap (𝟙 X) = 𝟙 _ :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ (Quot.ind fun _ => rfl))
  refine ⟨?_, fun a b => DeltaGeneratedQuillen.p1_weq_iso _
    (inferInstanceAs (IsIso (TopCat.toDeltaGenerated.map (𝟙 (TopCat.of (X.homFiber a b))))))⟩
  rw [hp, CategoryTheory.Functor.map_id]
  exact (CategoryTheory.Equivalence.refl
    (C := SSet.hoFunctor.obj X.pathComponents)).isEquivalence_functor

/-- Joined points of a discrete space are equal. -/
theorem eq_of_joined {A : Type*} [TopologicalSpace A] [DiscreteTopology A] {x y : A}
    (h : Joined x y) : x = y :=
  h.somePath.source.symm.trans ((PreconnectedSpace.constant inferInstance
    h.somePath.continuous).trans h.somePath.target)

/-- A weak homotopy equivalence restricts to one over a union of path components. -/
theorem isPiBijective_restrict {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {f : C(A, B)} (hf : DeltaGeneratedQuillen.IsPiBijective f) {S : Set A} {T : Set B}
    (hS : f ⁻¹' T = S) (hT : ∀ b ∈ T, ∀ b', Joined b b' → b' ∈ T) (g : C(S, T))
    (hg : ∀ s, (g s).1 = f s.1) : DeltaGeneratedQuillen.IsPiBijective g := by
  subst hS
  obtain rfl : g = f.restrictPreimage T := ContinuousMap.ext fun s => Subtype.ext (hg s)
  exact DeltaGeneratedQuillen.isPiBijective_restrictPreimage hf hT

/-- A map of simplicial spaces with discrete spaces of objects that is a weak homotopy equivalence
in every degree is a DK-equivalence. Catches mapping spaces compared up to homotopy equivalence. -/
theorem isDKEquivalence_of_weakHomotopyEquivalences {X Y : SimplicialObject DeltaGenerated.{u}}
    [DiscreteTopology (X _⦋0⦌)] [DiscreteTopology (Y _⦋0⦌)] (f : X ⟶ Y)
    (hf : ∀ n, DeltaGenerated.weakHomotopyEquivalences (f.app n)) :
    SimplicialObject.IsDKEquivalence f := by
  have h₀ : Function.Injective (f.app (op ⦋0⦌)).hom.hom := fun x y h => eq_of_joined
    (Quotient.exact ((hf (op ⦋0⦌)).1.1 (a₁ := ZerothHomotopy.mk x) (a₂ := ZerothHomotopy.mk y)
      (congrArg ZerothHomotopy.mk h)))
  have hn (i : Fin 2) (e : X _⦋1⦌) : (Y.δ i).hom.hom ((f.app (op ⦋1⦌)).hom.hom e) =
      (f.app (op ⦋0⦌)).hom.hom ((X.δ i).hom.hom e) :=
    (congrArg (fun h => h.hom.hom e) (f.naturality (SimplexCategory.δ i).op)).symm
  refine ⟨?_, fun a b => ?_⟩
  · have : ∀ n, IsIso ((SimplicialObject.pathComponentsMap f).app n) := fun n =>
      (isIso_iff_bijective _).2 (hf n).1
    have : IsIso (SimplicialObject.pathComponentsMap f) := NatIso.isIso_of_isIso_app _
    exact (Cat.equivOfIso (asIso (SSet.hoFunctor.map
      (SimplicialObject.pathComponentsMap f)))).isEquivalence_functor
  · rw [DeltaGeneratedQuillen.weakHomotopyEquivalences_toDeltaGenerated_map_iff]
    refine isPiBijective_restrict (f := (f.app (op ⦋1⦌)).hom.hom) (hf (op ⦋1⦌)) ?_ ?_
      (SimplicialObject.homFiberMap f a b) fun _ => rfl
    · ext e
      exact and_congr ⟨fun h => h₀ ((hn 1 e).symm.trans h), fun h => (hn 1 e).trans (congrArg _ h)⟩
        ⟨fun h => h₀ ((hn 0 e).symm.trans h), fun h => (hn 0 e).trans (congrArg _ h)⟩
    · exact fun e he e' h => ⟨(eq_of_joined (h.map (Y.δ 1).hom.hom.continuous)).symm.trans he.1,
        (eq_of_joined (h.map (Y.δ 0).hom.hom.continuous)).symm.trans he.2⟩

/-- A DK-equivalence one of whose mapping spaces is not homotopy equivalent to its image: in the
source and the target of the map they are the realisation of the singular complex of a finite circle
and that finite circle. -/
theorem exists_isDKEquivalence_isEmpty_homotopyEquiv :
    ∃ (X Y : SimplicialObject DeltaGenerated.{0}) (f : X ⟶ Y) (a b : X _⦋0⦌),
      SimplicialObject.IsDKEquivalence f ∧ IsEmpty (ContinuousMap.HomotopyEquiv (X.homFiber a b)
        (Y.homFiber ((f.app _).hom.hom a) ((f.app _).hom.hom b))) := by
  obtain ⟨X, Y, f, a, b, _, _, hf, h⟩ := ComplementaryLemmas.exists_weakEquivalence_not_homotopyEquiv
  exact ⟨X, Y, f, a, b, isDKEquivalence_of_weakHomotopyEquivalences f hf, h⟩

/-- A map of Segal categories that is an equivalence of homotopy categories, but no DK-equivalence:
the maps from one object to the other form a circle in the source and a point in the target. -/
theorem exists_isEquivalence_not_isDKEquivalence :
    ∃ (X Y : SimplicialObject DeltaGenerated.{0}) (f : X ⟶ Y),
      X.IsSegalCategory ∧ Y.IsSegalCategory ∧
        (SSet.hoFunctor.map (SimplicialObject.pathComponentsMap f)).toFunctor.IsEquivalence ∧
          ¬SimplicialObject.IsDKEquivalence f := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let f := ComplementaryLemmas.suspensionMap (.const Circle PUnit.unit.{1})
  refine ⟨_, _, f, ComplementaryLemmas.isSegalCategory_suspension, ComplementaryLemmas.isSegalCategory_suspension,
    ?_, fun h => ?_⟩
  · have : ∀ n, IsIso ((SimplicialObject.pathComponentsMap f).app n) := fun n =>
      (isIso_iff_bijective _).2 (ComplementaryLemmas.bijective_pi0Map_suspensionMap Circle n)
    have : IsIso (SimplicialObject.pathComponentsMap f) := NatIso.isIso_of_isIso_app _
    exact (Cat.equivOfIso (asIso (SSet.hoFunctor.map
      (SimplicialObject.pathComponentsMap f)))).isEquivalence_functor
  · have (i : Fin 2) := ComplementaryLemmas.suspensionMap_suspensionObj (.const Circle PUnit.unit.{1}) i
    have : Subsingleton ((ComplementaryLemmas.suspension PUnit.{1}).homFiber
        ((f.app _).hom.hom (ComplementaryLemmas.suspensionObj Circle 0))
        ((f.app _).hom.hom (ComplementaryLemmas.suspensionObj Circle 1))) := by
      rw [this, this]
      exact ComplementaryLemmas.ofHomFiber_injective.subsingleton
    exact ComplementaryLemmas.not_isPiBijective_homFiber_circle _
      ((DeltaGeneratedQuillen.weakHomotopyEquivalences_toDeltaGenerated_map_iff _).1 (h.2 _ _))

/-- The map from the constant empty simplicial space to the constant point. -/
def emptyToPointSpace :
    (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.toDeltaGenerated.obj (TopCat.of PEmpty.{1})) ⟶
    (Functor.const _).obj (DeltaGenerated.of PUnit.{1}) :=
  (Functor.const _).map (ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)))

/-- Non-instance: `∅ → ∗` has bijective (vacuous) mapping spaces but is not a DK-equivalence. -/
theorem not_isDKEquivalence_emptyToPointSpace :
    ¬ SimplicialObject.IsDKEquivalence emptyToPointSpace := by
  rintro ⟨h, -⟩
  let y := (SSet.hoFunctor.obj.equiv (SimplicialObject.pathComponents
    ((Functor.const SimplexCategoryᵒᵖ).obj (DeltaGenerated.of PUnit.{1})))).symm
      (ZerothHomotopy.mk PUnit.unit)
  exact Quot.ind (β := fun _ => False) (fun a => (a : PEmpty.{1}).elim)
    (SSet.hoFunctor.obj.equiv (SimplicialObject.pathComponents
      ((Functor.const SimplexCategoryᵒᵖ).obj
        (TopCat.toDeltaGenerated.obj (TopCat.of PEmpty.{1})))) ((SSet.hoFunctor.map
      (SimplicialObject.pathComponentsMap emptyToPointSpace)).toFunctor.objPreimage y))

/-- `X₁` classifies arrows; the non-invertible arrow `0 → 1` of `Fin 2` is a point of
`X₁` of the classification diagram of `(Fin 2, Isom)`. -/
theorem exists_arrow_classificationDiagram :
    ∃ F : ((MorphismProperty.isomorphisms (Fin 2)).classificationDiagram _⦋1⦌) _⦋0⦌,
      (F.1.obj 0).obj 0 = 0 ∧ (F.1.obj 0).obj 1 = 1 :=
  ⟨⟨(Functor.const _).obj (𝟭 (Fin 2)), fun _ _ _ _ => IsIso.id _⟩, rfl, rfl⟩

/-- Non-instance: only weak equivalences give paths in `X₀`; there is no path from `0` to `1`. -/
theorem not_exists_path_classificationDiagram :
    ¬ ∃ F : ((MorphismProperty.isomorphisms (Fin 2)).classificationDiagram _⦋0⦌) _⦋1⦌,
      (F.1.obj 0).obj 0 = 0 ∧ (F.1.obj 1).obj 0 = 1 := by
  rintro ⟨⟨F, hF⟩, h0, h1⟩
  have : IsIso ((F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).app 0) := hF _ 0
  have hle := leOfHom (inv ((F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).app 0))
  rw [h0, h1] at hle
  exact absurd hle (by decide)

/-- The nerve of a preorder `P` as a `(Set, Isom)`-precategory on `P`: the simplex over
`(s₀, …, sₙ)` exists iff `s₀ ≤ s₁ ≤ ⋯ ≤ sₙ` (Example 5.10 with `C = Set`, the poset category). -/
def ofPreorder (P : Type) [Preorder P] : EnrichedPrecategory.{0} (Type) where
  Obj := P
  X :=
    { obj x := PLift (∀ i j, i.down ≤ j.down → x.unop.hom i ≤ x.unop.hom j)
      map g := TypeCat.ofHom fun p => ⟨fun i j h => by
        rw [← ConcreteCategory.congr_hom (CostructuredArrow.w g.unop) i,
          ← ConcreteCategory.congr_hom (CostructuredArrow.w g.unop) j]
        have hm := p.down ⟨g.unop.left.toOrderHom i.down⟩ ⟨g.unop.left.toOrderHom j.down⟩
          (g.unop.left.toOrderHom.monotone h)
        exact hm⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  isTerminal _ := ⟨(Types.isTerminalEquivUnique _).symm
    { default := ⟨fun _ _ _ => le_rfl⟩, uniq := fun _ => plift_eq _ _ }⟩

/-- Model (Example 5.9 / 5.10): the nerve of the poset `(ℕ, ≤)` as a `(Set, Isom)`-enriched
precategory with object set `ℕ`. -/
def natPoset : EnrichedPrecategory.{0} (Type) := ofPreorder ℕ

/-- The nerve of a preorder satisfies the Segal condition: a chain of edges `sᵢ ≤ sᵢ₊₁` is the
same as a monotone labelling `s₀ ≤ ⋯ ≤ sₙ`. -/
theorem isSegal_ofPreorder (P : Type) [Preorder P] :
    (ofPreorder P).IsSegal (MorphismProperty.isomorphisms (Type)) := by
  intro x _
  refine (isIso_iff_bijective _).2 ⟨fun p q _ => plift_eq p q, fun y => ?_⟩
  have hy := fun i => ((Types.productIso _).hom y i).down
  have hsucc : ∀ i : Fin x.left.len,
      @id P (x.hom ⟨i.castSucc⟩) ≤ @id P (x.hom ⟨i.succ⟩) := fun i =>
    hy i ⟨(0 : Fin 2)⟩ ⟨(1 : Fin 2)⟩ (Fin.zero_le _)
  have hmono : Monotone fun i : Fin (x.left.len + 1) => @id P (x.hom ⟨i⟩) :=
    Fin.monotone_iff_le_succ.2 hsucc
  exact ⟨⟨fun ⟨i⟩ ⟨j⟩ h => hmono h⟩,
    (Types.productIso _).toEquiv.injective (funext fun _ => plift_eq _ _)⟩

/-- The nerve of `(ℕ, ≤)` is a `(Set, Isom)`-enriched Segal category. -/
def natPosetSeg : EnrichedSegalCategory.{0} (MorphismProperty.isomorphisms (Type)) :=
  ⟨natPoset, isSegal_ofPreorder ℕ⟩

/-- The model is not chaotic: there is no simplex of `natPoset` over the edge `(1, 0)`. -/
theorem isEmpty_natPoset_edge_reverse :
    IsEmpty (natPoset.X.obj (op (OverSet.mk (S := ℕ) 1 ![1, 0]))) :=
  ⟨fun p => Nat.not_succ_le_zero 0 (p.down ⟨(0 : Fin 2)⟩ ⟨(1 : Fin 2)⟩ (Fin.zero_le _))⟩

/-- A monotone labelling `φ : [n] → P` is a simplex of `ofPreorder P` over `φ`. -/
def ofPreorder.simplex {P : Type} [Preorder P] {n : ℕ} (φ : Fin (n + 1) → P) (hφ : Monotone φ) :
    (ofPreorder P).X.obj (op (OverSet.mk n φ)) :=
  ⟨fun _ _ h => hφ h⟩

/-- The model is not discrete: the edge `(0, 1)` of `natPoset` is present. -/
theorem nonempty_natPoset_edge :
    Nonempty (natPoset.X.obj (op (OverSet.mk (S := ℕ) 1 ![0, 1]))) :=
  ⟨ofPreorder.simplex ![(0 : ℕ), 1] (Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i; exact Nat.zero_le _)⟩

/-- The morphism of `(Set, Isom)`-precategories induced by a monotone map, the enriched
functor between the poset categories (Example 5.10). -/
def ofMonotone {P Q : Type} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f) :
    EnrichedPrecategory.Hom (ofPreorder P) (ofPreorder Q) where
  onObj := f
  app :=
    { app := fun _ => TypeCat.ofHom fun p => ⟨fun i j h => hf (p.down i j h)⟩
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => plift_eq _ _ }

/-- Model: the morphism `natPoset → natPoset` induced by the monotone map `n ↦ n + 1`. -/
def succHom : EnrichedPrecategory.Hom natPoset natPoset :=
  ofMonotone Nat.succ fun _ _ h => Nat.succ_le_succ h

/-- `succHom` is `n ↦ n + 1` on objects: it is not the identity. -/
theorem succHom_onObj_ne_id : succHom.onObj ≠ id := fun h =>
  Nat.succ_ne_self 0 (congrFun h (0 : ℕ))

section

open HomotopicalAlgebra

/-- The terminal precategories on `{0, 1}` and on a point differ: their object sets have two
and one elements. -/
theorem terminalPrecategory_fin_two_ne_punit (M : Type u) [Category.{v} M] [ModelCategory M] :
    terminalPrecategory M (Fin 2) ≠ terminalPrecategory M PUnit := fun h => by
  have h' : Fin 2 = PUnit := congrArg EnrichedPrecategory.Obj h
  have := Nat.card_congr (Equiv.cast h')
  simp at this

/-- Every terminal precategory satisfies the Segal condition for the weak equivalences of `M`:
its Segal maps go between terminal objects, so they are isomorphisms. -/
theorem isSegal_terminalPrecategory (M : Type u) [Category.{v} M] [ModelCategory M]
    (S : Type) : (terminalPrecategory M S).IsSegal (weakEquivalences M) := fun x _ => by
  have : IsIso ((terminalPrecategory M S).segalMap x) :=
    isIso_of_isTerminal terminalIsTerminal
      (IsTerminal.ofUniqueHom (fun Y => Pi.lift fun _ => terminal.from Y)
        (fun _ _ => Pi.hom_ext _ _ fun _ => terminal.hom_ext _ _)) _
  exact mem_weakEquivalences _

/-- The terminal precategory on `{0, 1}`, as an object of `Seg^inj_M`. -/
noncomputable def injTwo (M : Type u) [Category.{v} M] [ModelCategory M] :
    EnrichedPrecategory.Inj.{0} M :=
  terminalPrecategory M (Fin 2)

/-- The terminal precategory on a point, as an object of `Seg^inj_M`. -/
noncomputable def injOne (M : Type u) [Category.{v} M] [ModelCategory M] :
    EnrichedPrecategory.Inj.{0} M :=
  terminalPrecategory M PUnit

/-- The map identifying the two objects, as a morphism of `Seg^inj_M`. -/
noncomputable def injFold (M : Type u) [Category.{v} M] [ModelCategory M] :
    injTwo M ⟶ injOne M :=
  fold M

/-- The terminal precategory on `{0, 1}`, as an object of `Seg^proj_M`. -/
noncomputable def projTwo (M : Type u) [Category.{v} M] [ModelCategory M] :
    EnrichedPrecategory.Proj.{0} M :=
  terminalPrecategory M (Fin 2)

/-- The terminal precategory on a point, as an object of `Seg^proj_M`. -/
noncomputable def projOne (M : Type u) [Category.{v} M] [ModelCategory M] :
    EnrichedPrecategory.Proj.{0} M :=
  terminalPrecategory M PUnit

/-- The map identifying the two objects, as a morphism of `Seg^proj_M`. -/
noncomputable def projFold (M : Type u) [Category.{v} M] [ModelCategory M] :
    projTwo M ⟶ projOne M :=
  fold M

/-- The terminal precategory on `{0, 1}`, as a Segal category enriched in `M`. -/
noncomputable def segTwo (M : Type u) [Category.{v} M] [ModelCategory M] :
    ModelEnrichedSegalCategory.{0} M :=
  ⟨terminalPrecategory M (Fin 2), isSegal_terminalPrecategory M _⟩

/-- The terminal precategory on a point, as a Segal category enriched in `M`. -/
noncomputable def segOne (M : Type u) [Category.{v} M] [ModelCategory M] :
    ModelEnrichedSegalCategory.{0} M :=
  ⟨terminalPrecategory M PUnit, isSegal_terminalPrecategory M _⟩

open scoped CochainComplex.Plus.modelCategoryQuillen

/-- A cofibration of `Seg^inj_M` with a new object: over Quillen's model category of bounded-below
`ℤ`-complexes, the inclusion of the terminal precategory on a point into that on `{0, 1}`. -/
theorem cofibrations_injPoint :
    cofibrations (EnrichedPrecategory.Inj.{0} (CochainComplex.Plus (ModuleCat.{0} ℤ)))
      (X := injOne _) (Y := injTwo _)
      (⟨fun _ => (0 : Fin 2), { app := fun _ => 𝟙 _ }⟩ :
        terminalPrecategory _ PUnit ⟶ terminalPrecategory _ (Fin 2)) :=
  (injectiveCofibrations_iff_of_monomorphisms_le (fun _ _ f hf => (cofibration_iff f).1
    ((CochainComplex.Plus.modelCategoryQuillen.cofibration_iff f).2 hf)) _).2
      ⟨fun _ _ _ => rfl, fun _ => (cofibrations _).id_mem _⟩

/-- `Seg^inj_M` over Quillen's model category of bounded-below `ℤ`-complexes has two
distinct objects (it is neither empty nor a point), its identities are cofibrations and the
fold `{0, 1} → ∗` is not (its cofibrations are neither everything nor nothing).
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
theorem inj_test :
    injTwo (CochainComplex.Plus (ModuleCat.{0} ℤ)) ≠ injOne _ ∧
      cofibrations (EnrichedPrecategory.Inj.{0} (CochainComplex.Plus (ModuleCat.{0} ℤ)))
        (𝟙 (injTwo _)) ∧
      ¬ cofibrations (EnrichedPrecategory.Inj.{0} (CochainComplex.Plus (ModuleCat.{0} ℤ)))
        (injFold _) :=
  ⟨terminalPrecategory_fin_two_ne_punit _,
    (id_mem_injectiveCofibrations_projectiveCofibrations _ _).1,
    not_injectiveCofibrations_fold _⟩

/-- `Seg^proj_M` over Quillen's model category of bounded-below `ℤ`-complexes has two
distinct objects (it is neither empty nor a point), its identities are cofibrations and the
fold `{0, 1} → ∗` is not (its cofibrations are neither everything nor nothing).
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
theorem proj_test :
    projTwo (CochainComplex.Plus (ModuleCat.{0} ℤ)) ≠ projOne _ ∧
      cofibrations (EnrichedPrecategory.Proj.{0} (CochainComplex.Plus (ModuleCat.{0} ℤ)))
        (𝟙 (projTwo _)) ∧
      ¬ cofibrations (EnrichedPrecategory.Proj.{0} (CochainComplex.Plus (ModuleCat.{0} ℤ)))
        (projFold _) :=
  ⟨terminalPrecategory_fin_two_ne_punit _,
    (id_mem_injectiveCofibrations_projectiveCofibrations _ _).2,
    not_projectiveCofibrations_fold _⟩

/-- `Seg(M)` for Quillen's model category of bounded-below `ℤ`-complexes has two
distinct objects, the terminal Segal categories on `{0, 1}` and on a point: it is neither the
empty nor the one-point type.
Catalogue: qt-def-segal-category-enriched-in-a-model-category. -/
theorem modelEnrichedSegalCategory_test :
    (segTwo _ : ModelEnrichedSegalCategory.{0} (CochainComplex.Plus (ModuleCat.{0} ℤ))) ≠
      segOne _ := fun h =>
  terminalPrecategory_fin_two_ne_punit _ (congrArg (·.obj) h)

end

/-- The vertex at the object `i` of `N(we (Fin 2))`, degree `0` of the classification
diagram of `(Fin 2, Isom)`. -/
def classVertex (i : Fin 2) :
    ((MorphismProperty.isomorphisms (Fin 2)).classificationDiagram _⦋0⦌) _⦋0⦌ :=
  ⟨(Functor.const _).obj ((Functor.const _).obj i), fun _ _ _ _ => IsIso.id _⟩

/-- In a simplex of `N(we (Fin 2))` all vertices are the same object: the weak equivalences of
`(Fin 2, Isom)` are identities. -/
theorem classificationDiagram_zero_obj_eq {m : SimplexCategoryᵒᵖ}
    (F : ((MorphismProperty.isomorphisms (Fin 2)).classificationDiagram _⦋0⦌).obj m)
    (i : Fin (m.unop.len + 1)) : (F.1.obj i).obj 0 = (F.1.obj 0).obj 0 := by
  have : IsIso ((F.1.map (homOfLE (Fin.zero_le i))).app 0) := F.2 (Fin.zero_le i) 0
  exact le_antisymm (leOfHom (inv ((F.1.map (homOfLE (Fin.zero_le i))).app 0)))
    (leOfHom ((F.1.map (homOfLE (Fin.zero_le i))).app 0))

/-- The map from `N(we (Fin 2))` to the constant simplicial set on `Bool` recording
whether the (common) object of a simplex is `1`. -/
def classLabel : (MorphismProperty.isomorphisms (Fin 2)).classificationDiagram _⦋0⦌ ⟶
    (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of Bool : Type) where
  app _ := TypeCat.ofHom fun F => ((F.1.obj 0).obj 0 : ℕ) == 1
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun F =>
    congrArg (fun i : Fin 2 => (i : ℕ) == 1)
      (classificationDiagram_zero_obj_eq F (g.unop.toOrderHom 0))

/-- The continuous map `|N(we (Fin 2))| → Bool` adjoint to `classLabel`. -/
noncomputable def classRealLabel :
    SSet.toTop.obj ((MorphismProperty.isomorphisms (Fin 2)).classificationDiagram _⦋0⦌) ⟶
      TopCat.of Bool :=
  (sSetTopAdj.homEquiv _ _).symm (classLabel ≫ (TopCat.toSSetIsoConst (TopCat.of Bool)).inv)

/-- The point of `|N(we (Fin 2))|` given by the vertex at the object `i`. -/
noncomputable def classPoint (i : Fin 2) :
    (MorphismProperty.classificationSimplicialSpace (MorphismProperty.isomorphisms (Fin 2)))
      _⦋0⦌ :=
  SSet.toTop.map (SSet.yonedaEquiv.symm (classVertex i)) default

/-- The continuous label of `|N(we (Fin 2))|` takes the value of `classLabel` at the point
of a vertex. -/
theorem classRealLabel_classPoint (i : Fin 2) :
    classRealLabel (classPoint i) = ((i : ℕ) == 1) := by
  have h1 : sSetTopAdj.homEquiv _ _
      (SSet.toTop.map (SSet.yonedaEquiv.symm (classVertex i)) ≫ classRealLabel) =
      SSet.yonedaEquiv.symm (classVertex i) ≫ classLabel ≫
        (TopCat.toSSetIsoConst (TopCat.of Bool)).inv := by
    rw [Adjunction.homEquiv_naturality_left, classRealLabel, Equiv.apply_symm_apply]
  rw [sSetTopAdj_homEquiv_stdSimplex_zero] at h1
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
  exact TopCat.toSSetObj₀Equiv.symm.injective h2

/-- Degree `0` of Rezk's classifying simplicial space of `(Fin 2, Isom)` has two distinct
points, the realized vertices at the objects `0` and `1` (two weak-equivalence classes), told
apart by a continuous map to `Bool`: the space is neither empty nor a point.
Catalogue: qt-con-rezk-s-classifying-simplicial-space-and-model-category-of-si. -/
theorem classSpace_test :
    Nontrivial ((MorphismProperty.classificationSimplicialSpace
      (MorphismProperty.isomorphisms (Fin 2))) _⦋0⦌) :=
  ⟨⟨classPoint 0, classPoint 1, fun h => by
    have := congrArg (fun x => classRealLabel x) h
    exact Bool.false_ne_true ((classRealLabel_classPoint 0).symm.trans
      (this.trans (classRealLabel_classPoint 1)))⟩⟩

/-- On the constant point simplicial space the identity is a DK-equivalence, and the map
`∅ → ∗` of constant simplicial spaces is not (neither always-True nor always-False). -/
theorem isDKEquivalence_test :
    SimplicialObject.IsDKEquivalence
        (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj (DeltaGenerated.of PUnit.{1}))) ∧
      ¬ SimplicialObject.IsDKEquivalence emptyToPointSpace := by
  exact ⟨isDKEquivalence_id _, not_isDKEquivalence_emptyToPointSpace⟩

/-- In the classification diagram of `(Fin 2, Isom)` the arrow `0 → 1` is a point of
`X₁`, while `X₀` has no path from `0` to `1` (neither empty nor all functors). -/
theorem classDiagram_test :
    (∃ F : ((MorphismProperty.isomorphisms (Fin 2)).classificationDiagram _⦋1⦌) _⦋0⦌,
      (F.1.obj 0).obj 0 = 0 ∧ (F.1.obj 0).obj 1 = 1) ∧
    ¬ ∃ F : ((MorphismProperty.isomorphisms (Fin 2)).classificationDiagram _⦋0⦌) _⦋1⦌,
      (F.1.obj 0).obj 0 = 0 ∧ (F.1.obj 1).obj 0 = 1 := by
  exact ⟨exists_arrow_classificationDiagram, not_exists_path_classificationDiagram⟩

end SegalCategoryEnrichedSanity
