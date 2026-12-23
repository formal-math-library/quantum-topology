import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal.Sanity

noncomputable section

namespace GammaSegalExample

open CategoryTheory Limits Opposite Simplicial CategoryTheory.FinPointed GammaSegalSanity

/-- The pushforward `f_* : ℕ^m → ℕ^n` along a pointed map `f : ⟨m⟩ → ⟨n⟩`:
`(f_* x)_j` is the sum of the `x_i` with `f(i) = j`; the points sent to the basepoint are
forgotten. -/
def push {a b : FinPointed} (f : a ⟶ b) (x : Fin a → ℕ) : Fin b → ℕ :=
  fun j => ∑ i, if f.hom.toFun (some i) = some j then x i else 0

/-- The pushforward along the identity is the identity. -/
theorem push_id (a : FinPointed) (x : Fin a → ℕ) : push (𝟙 a) x = x := by
  funext j
  change (∑ i, if some i = some j then x i else 0) = x j
  simp only [Option.some.injEq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The pushforward is functorial: `(g ∘ f)_* = g_* ∘ f_*`. -/
theorem push_comp {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c) (x : Fin a → ℕ) :
    push (f ≫ g) x = push g (push f x) := by
  funext k
  change (∑ i, if g.hom.toFun (f.hom.toFun (some i)) = some k then x i else 0) =
    ∑ j, if g.hom.toFun (some j) = some k then
      (∑ i, if f.hom.toFun (some i) = some j then x i else 0) else 0
  have h1 : ∀ j : Fin b, (if g.hom.toFun (some j) = some k then
      (∑ i, if f.hom.toFun (some i) = some j then x i else 0) else 0) =
      ∑ i, (if g.hom.toFun (some j) = some k then
        (if f.hom.toFun (some i) = some j then x i else 0) else 0) := by
    intro j
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hf : f.hom.toFun (some i) with _ | j0
  · have hg : g.hom.toFun none = none := g.hom.map_point
    simp [hg]
  · rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

/-- The Γ-set of the commutative monoid `ℕ`: `⟨n⟩ ↦ ℕⁿ`, a pointed map acting by `push`. -/
def natGammaSet : GammaObject Type where
  obj n := Fin n → ℕ
  map f := ↾(push f)
  map_id a := by
    ext x : 3
    exact push_id a x
  map_comp f g := by
    ext x : 3
    exact push_comp f g x

/-- The Γ-space of the commutative monoid `ℕ`: `⟨n⟩ ↦ ℕⁿ`, levelwise discrete. -/
def natGammaSpace : GammaObject SSet.{0} := natGammaSet ⋙ Functor.const SimplexCategoryᵒᵖ

/-- Keeping the first `k` points: `(collapseLeft k l)_* x = x ∘ castAdd`. -/
theorem push_collapseLeft (k l : ℕ) (x : Fin (k + l) → ℕ) :
    push (collapseLeft k l) x = fun j => x (Fin.castAdd l j) := by
  funext j
  simp [push, collapseLeft, ofPartial, Fin.sum_univ_add]

/-- Keeping the last `l` points: `(collapseRight k l)_* x = x ∘ natAdd`. -/
theorem push_collapseRight (k l : ℕ) (x : Fin (k + l) → ℕ) :
    push (collapseRight k l) x = fun j => x (Fin.natAdd k j) := by
  funext j
  simp [push, collapseRight, ofPartial, Fin.sum_univ_add]

/-- `ℕ^{k+l} → ℕ^k × ℕ^l` is a bijection. -/
theorem bijective_push_collapse (k l : ℕ) :
    Function.Bijective fun x : Fin (k + l) → ℕ =>
      (push (collapseLeft k l) x, push (collapseRight k l) x) := by
  simp only [push_collapseLeft, push_collapseRight]
  refine ⟨fun x y h => ?_, fun p => ⟨Fin.append p.1 p.2, ?_⟩⟩
  · simp only [Prod.mk.injEq] at h
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun h.1 j
    · exact congrFun h.2 j
  · ext j
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- A map of discrete simplicial sets that is bijective onto a product is a weak equivalence. -/
theorem weakEquivalences_prodLift_const {A B C : Type} (u : A → B) (v : A → C)
    (h : Function.Bijective fun a => (u a, v a)) :
    SSet.weakEquivalences (prod.lift ((Functor.const SimplexCategoryᵒᵖ).map (↾u))
      ((Functor.const SimplexCategoryᵒᵖ).map (↾v))) := by
  let e := Equiv.ofBijective _ h
  let P := (Functor.const SimplexCategoryᵒᵖ).obj B ⨯ (Functor.const SimplexCategoryᵒᵖ).obj C
  let inv : P ⟶ (Functor.const SimplexCategoryᵒᵖ).obj A :=
    { app n := ↾fun p => e.symm ((prod.fst : P ⟶ _).app n p, (prod.snd : P ⟶ _).app n p)
      naturality n m θ := by
        ext p
        exact congrArg e.symm (Prod.ext (app_map_const _ θ p) (app_map_const _ θ p)) }
  have : IsIso (prod.lift ((Functor.const SimplexCategoryᵒᵖ).map (↾u))
      ((Functor.const SimplexCategoryᵒᵖ).map (↾v))) := by
    refine ⟨⟨inv, ?_, ?_⟩⟩
    · ext n a
      have h₁ := congrArg (fun φ => φ.app n a)
        (prod.lift_fst ((Functor.const SimplexCategoryᵒᵖ).map (↾u))
          ((Functor.const SimplexCategoryᵒᵖ).map (↾v)))
      have h₂ := congrArg (fun φ => φ.app n a)
        (prod.lift_snd ((Functor.const SimplexCategoryᵒᵖ).map (↾u))
          ((Functor.const SimplexCategoryᵒᵖ).map (↾v)))
      change e.symm (_, _) = a
      simp only [NatTrans.comp_app] at h₁ h₂
      rw [show ((prod.fst : P ⟶ _).app n _, (prod.snd : P ⟶ _).app n _) = (u a, v a) from
        Prod.ext h₁ h₂]
      exact e.symm_apply_apply a
    · refine prod.hom_ext ?_ ?_
      · rw [Category.assoc, prod.lift_fst, Category.id_comp]
        ext n p
        change u (e.symm _) = _
        exact congrArg Prod.fst (e.apply_symm_apply _)
      · rw [Category.assoc, prod.lift_snd, Category.id_comp]
        ext n p
        change v (e.symm _) = _
        exact congrArg Prod.snd (e.apply_symm_apply _)
  exact weakEquivalences_of_isIso _

/-- The discrete simplicial set on a one-point type is weakly contractible. -/
theorem weakEquivalences_from_const_unique (T : Type) [Unique T] :
    SSet.weakEquivalences (SSet.stdSimplex.isTerminalObj₀.from
      ((Functor.const SimplexCategoryᵒᵖ).obj T)) := by
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from ((Functor.const SimplexCategoryᵒᵖ).obj T)) :=
    ⟨⟨{ app _ := ↾fun _ => (default : T) }, by ext n a; exact Subsingleton.elim (α := T) _ _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  exact weakEquivalences_of_isIso _

/-- The Γ-space of `ℕ` satisfies Segal's special Γ-condition.
Catalogue: qt-def-segal-condition-for-objects. -/
theorem isSpecial_natGammaSpace : GammaObject.IsSpecial natGammaSpace :=
  ⟨fun k l => weakEquivalences_prodLift_const _ _ (bijective_push_collapse k l),
    weakEquivalences_from_const_unique (Fin 0 → ℕ)⟩

/-- The Γ-space of `ℕ` is not the point: its multiplication `ℕ² → ℕ` sends `(1, 1)` to `2`.
Catalogue: qt-def-segal-condition-for-objects. -/
theorem natGammaSpace_multiplication_one_one :
    (natGammaSpace.multiplication 2).app (op ⦋0⦌) (![1, 1] : Fin 2 → ℕ) = (![2] : Fin 1 → ℕ) := by
  funext j
  fin_cases j
  change push (fold 2) ![1, 1] 0 = 2
  simp [push, fold, ofPartial, Fin.sum_univ_two]

/-- A map `⟨1⟩ → ⟨2⟩` is not sent to a non-basepoint map by both collapses `⟨2⟩ → ⟨1⟩`. -/
theorem not_both_collapse (o : Option (Fin 2)) :
    ¬ ((collapseLeft 1 1).hom.toFun o ≠ none ∧ (collapseRight 1 1).hom.toFun o ≠ none) := by
  rintro ⟨h₁, h₂⟩
  rcases o with _ | j
  · exact h₁ (collapseLeft 1 1).hom.map_point
  · fin_cases j
    · exact h₂ rfl
    · exact h₁ rfl

/-- A near miss for Segal's special Γ-condition: the representable Γ-space at `⟨1⟩`
(`⟨n⟩ ↦ ⟨n⟩`, as a discrete set of `n + 1` points). Its value at `⟨0⟩` is a point, but
`X⟨2⟩ → X⟨1⟩ × X⟨1⟩` is not a weak equivalence: three points against four, the pair `(1, 1)` is not
hit.
Catalogue: qt-def-segal-condition-for-objects. -/
theorem not_isSpecial_representable_one :
    SSet.weakEquivalences (SSet.stdSimplex.isTerminalObj₀.from
        ((GammaObject.representable.obj (op (of 1))).obj (of 0))) ∧
      ¬ GammaObject.IsSpecial (GammaObject.representable.obj (op (of 1))) := by
  have h0 : ∀ o o' : Option (Fin 0), o = o' := by
    rintro (_ | ⟨⟨_, ⟨⟩⟩⟩) (_ | ⟨⟨_, ⟨⟩⟩⟩); rfl
  refine ⟨?_, fun ⟨h, _⟩ => ?_⟩
  · have : Unique (of 1 ⟶ of 0) :=
      ⟨⟨ofPartial fun _ => none⟩, fun φ => hom_ext' fun _ => h0 _ _⟩
    exact weakEquivalences_from_const_unique (of 1 ⟶ of 0)
  let X1 := (GammaObject.representable.obj (op (of 1))).obj (of 1)
  let P := X1 ⨯ X1
  let isHit : (of 1 ⟶ of 1) → Prop := fun a => a.hom.toFun (some 0) ≠ none
  let hit : P ⟶ constSSet Prop :=
    { app n := ↾fun p => isHit ((prod.fst : P ⟶ X1).app n p) ∧
        isHit ((prod.snd : P ⟶ X1).app n p)
      naturality n m θ := by
        ext p
        exact congrArg₂ (fun a b => isHit a ∧ isHit b)
          (app_map_const (T := (of 1 ⟶ of 1)) (prod.fst : P ⟶ X1) θ p)
          (app_map_const (T := (of 1 ⟶ of 1)) (prod.snd : P ⟶ X1) θ p) }
  let never : P ⟶ constSSet Prop := { app _ := ↾fun _ => False }
  have w := h 1 1
  have key : prod.lift ((GammaObject.representable.obj (op (of 1))).map (collapseLeft 1 1))
      ((GammaObject.representable.obj (op (of 1))).map (collapseRight 1 1)) ≫ hit =
      prod.lift ((GammaObject.representable.obj (op (of 1))).map (collapseLeft 1 1))
      ((GammaObject.representable.obj (op (of 1))).map (collapseRight 1 1)) ≫ never := by
    ext n φ
    have h₁ : (prod.fst : P ⟶ X1).app n ((prod.lift
        ((GammaObject.representable.obj (op (of 1))).map (collapseLeft 1 1))
        ((GammaObject.representable.obj (op (of 1))).map (collapseRight 1 1))).app n φ) =
        φ ≫ collapseLeft 1 1 := congrArg (fun ψ => ψ.app n φ)
      (prod.lift_fst ((GammaObject.representable.obj (op (of 1))).map (collapseLeft 1 1))
        ((GammaObject.representable.obj (op (of 1))).map (collapseRight 1 1)))
    have h₂ : (prod.snd : P ⟶ X1).app n ((prod.lift
        ((GammaObject.representable.obj (op (of 1))).map (collapseLeft 1 1))
        ((GammaObject.representable.obj (op (of 1))).map (collapseRight 1 1))).app n φ) =
        φ ≫ collapseRight 1 1 := congrArg (fun ψ => ψ.app n φ)
      (prod.lift_snd ((GammaObject.representable.obj (op (of 1))).map (collapseLeft 1 1))
        ((GammaObject.representable.obj (op (of 1))).map (collapseRight 1 1)))
    change (isHit ((prod.fst : P ⟶ X1).app n ((prod.lift
        ((GammaObject.representable.obj (op (of 1))).map (collapseLeft 1 1))
        ((GammaObject.representable.obj (op (of 1))).map (collapseRight 1 1))).app n φ)) ∧
      isHit ((prod.snd : P ⟶ X1).app n ((prod.lift
        ((GammaObject.representable.obj (op (of 1))).map (collapseLeft 1 1))
        ((GammaObject.representable.obj (op (of 1))).map (collapseRight 1 1))).app n φ))) = False
    rw [h₁, h₂]
    exact propext ⟨not_both_collapse _, False.elim⟩
  have e := weakEquivalences_cancel_const w key
  let p : Δ[0] ⟶ P := prod.lift (SSet.yonedaEquiv.symm (show X1 _⦋0⦌ from 𝟙 (of 1)))
    (SSet.yonedaEquiv.symm (show X1 _⦋0⦌ from 𝟙 (of 1)))
  have hp₁ : (prod.fst : P ⟶ X1).app _ (SSet.yonedaEquiv p) = 𝟙 (of 1) := by
    rw [← SSet.yonedaEquiv_comp, prod.lift_fst, Equiv.apply_symm_apply]
  have hp₂ : (prod.snd : P ⟶ X1).app _ (SSet.yonedaEquiv p) = 𝟙 (of 1) := by
    rw [← SSet.yonedaEquiv_comp, prod.lift_snd, Equiv.apply_symm_apply]
  refine (congrArg (fun φ : P ⟶ constSSet Prop => φ.app (op ⦋0⦌) (SSet.yonedaEquiv p)) e).mp
    ⟨?_, ?_⟩
  · change isHit ((prod.fst : P ⟶ X1).app _ (SSet.yonedaEquiv p))
    rw [hp₁]
    exact Option.some_ne_none (0 : Fin 1)
  · change isHit ((prod.snd : P ⟶ X1).app _ (SSet.yonedaEquiv p))
    rw [hp₂]
    exact Option.some_ne_none (0 : Fin 1)

/-- A levelwise discrete Δ-space is injectively fibrant: a lift against a levelwise trivial
cofibration is found degree by degree, since a map into a discrete simplicial set extends, and
uniquely, along a weak equivalence. -/
theorem injectiveFibrations_discrete (K : SSet.{0}) :
    SimplicialPresheaf.injectiveFibrations _
      (terminal.from (SimplicialPresheaf.discrete.obj K)) := by
  intro A B i hi
  refine ⟨fun {f g} sq => ?_⟩
  have hw : ∀ n, SSet.weakEquivalences (i.app n) := hi.2
  choose l₀ hl₀ using fun n => weakEquivalences_extend_const (hw n) (T := K.obj n) (f.app n)
  let l : ∀ n, B.obj n ⟶ (SimplicialPresheaf.discrete.obj K).obj n := l₀
  have hl : ∀ n, i.app n ≫ l n = f.app n := hl₀
  let L : B ⟶ SimplicialPresheaf.discrete.obj K :=
    { app := l
      naturality n m θ := by
        have key : i.app n ≫ B.map θ ≫ l m =
            i.app n ≫ l n ≫ (SimplicialPresheaf.discrete.obj K).map θ := by
          rw [← Category.assoc, ← i.naturality, Category.assoc, hl m, f.naturality,
            ← Category.assoc, hl n]
        exact weakEquivalences_cancel_const (hw n) (T := K.obj m) key }
  exact ⟨⟨{ l := L, fac_left := NatTrans.ext (funext hl), fac_right := terminal.hom_ext _ _ }⟩⟩

/-- Every structure map of the nerve of a discrete category is an isomorphism. -/
theorem isIso_discrete_const_map (T : Type) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    IsIso ((SimplicialPresheaf.discrete.obj ((Functor.const SimplexCategoryᵒᵖ).obj T)).map θ) :=
  ⟨⟨𝟙 _, by ext; rfl, by ext; rfl⟩⟩

/-- The nerve of the discrete category on a type `T`, as a levelwise discrete Δ-space, satisfies
Segal's special Δ-condition.
Catalogue: qt-def-segal-condition. -/
theorem isSegalSpecial_discrete_const (T : Type) :
    SimplicialPresheaf.IsSegalSpecial
      (SimplicialPresheaf.discrete.obj ((Functor.const SimplexCategoryᵒᵖ).obj T)) := by
  refine SimplicialPresheaf.isSegalSpecial_of_fibrant _ (injectiveFibrations_discrete _)
    fun a b => ?_
  have := isIso_discrete_const_map T (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op
  have : IsIso (SimplicialPresheaf.deltaSegalMap
      (SimplicialPresheaf.discrete.obj ((Functor.const SimplexCategoryᵒᵖ).obj T)) a b ≫
        pullback.fst _ _) := by
    rw [SimplicialPresheaf.deltaSegalMap, pullback.lift_fst]
    exact isIso_discrete_const_map T _
  have := IsIso.of_isIso_comp_right (SimplicialPresheaf.deltaSegalMap
      (SimplicialPresheaf.discrete.obj ((Functor.const SimplexCategoryᵒᵖ).obj T)) a b)
    (pullback.fst _ _)
  exact weakEquivalences_of_isIso _

/-- The nerve of the discrete category on `Bool` is a Segal Δ-space with two distinct objects:
its degree-`0` space has two distinct vertices, so it is not the terminal Δ-space.
Catalogue: qt-def-segal-condition. -/
theorem isSegalSpecial_discrete_bool :
    SimplicialPresheaf.IsSegalSpecial
        (SimplicialPresheaf.discrete.obj ((Functor.const SimplexCategoryᵒᵖ).obj Bool)) ∧
      ∃ x y : ((SimplicialPresheaf.discrete.obj
        ((Functor.const SimplexCategoryᵒᵖ).obj Bool)).obj (op ⦋0⦌)) _⦋0⦌, x ≠ y :=
  ⟨isSegalSpecial_discrete_const Bool, ⟨(true : Bool), (false : Bool), fun h => Bool.noConfusion h⟩⟩

end GammaSegalExample
