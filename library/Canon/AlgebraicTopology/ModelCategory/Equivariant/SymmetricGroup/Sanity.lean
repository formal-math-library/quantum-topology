import Canon.AlgebraicTopology.ModelCategory.Equivariant.SymmetricGroup

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen PointedSSet.modelCategoryQuillen

namespace PointedSSet.SymmetricGroupSanity

/-- The discrete simplicial set on a type. -/
abbrev discreteSSet (T : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj T

private theorem app_map_discrete {Y : SSet.{u}} {T : Type u} (φ : Y ⟶ discreteSSet T)
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (y : Y.obj m) : φ.app n (Y.map θ y) = φ.app m y :=
  NatTrans.naturality_apply φ θ y

private theorem app_stdSimplex_discrete {m : ℕ} {T : Type u} (φ : Δ[m] ⟶ discreteSSet T)
    {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k) : φ.app k y = SSet.yonedaEquiv φ := by
  have hy : y = Δ[m].map (SSet.stdSimplex.objEquiv y).op (SSet.yonedaEquiv (𝟙 Δ[m])) := by
    rw [SSet.stdSimplex.map_objEquiv_op_apply, Equiv.symm_apply_apply]; rfl
  rw [hy, app_map_discrete, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- Discrete simplicial sets are Kan complexes. -/
instance kanComplex_discrete (T : Type u) : SSet.KanComplex (discreteSSet T) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨j, hj⟩ := exists_ne i
  have key : ∀ k (hk : k ≠ i), SSet.yonedaEquiv (f k hk) = SSet.yonedaEquiv (f j hj) := by
    intro k hk
    cases n with
    | zero => obtain rfl : k = j := by omega
              rfl
    | succ n =>
      have hδ : ∀ (a : Fin (n + 2)) (g : Δ[n + 1] ⟶ discreteSSet T),
          SSet.yonedaEquiv (SSet.stdSimplex.δ a ≫ g) = SSet.yonedaEquiv g := fun a g => by
        rw [SSet.yonedaEquiv_comp, app_stdSimplex_discrete]
      rcases lt_trichotomy k j with h | rfl | h
      · rw [← hδ (j.pred (Fin.ne_zero_of_lt h)) (f k hk),
          ← hδ (k.castPred (Fin.ne_last_of_lt h)) (f j hj), hf k j hk hj h]
      · rfl
      · rw [← hδ (j.castPred (Fin.ne_last_of_lt h)) (f k hk),
          ← hδ (k.pred (Fin.ne_zero_of_lt h)) (f j hj), hf j k hj hk h]
  refine ⟨SSet.yonedaEquiv.symm (show T from SSet.yonedaEquiv (f j hj)), fun k hk => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, app_stdSimplex_discrete, Equiv.apply_symm_apply, key k hk]

/-- Homotopic maps into a discrete simplicial set are equal. -/
private theorem eq_of_homotopy_discrete {A : SSet.{u}} {T : Type u} {f g : A ⟶ discreteSSet T}
    (H : SSet.Homotopy f g) : f = g := by
  have h0 : ∀ a : A _⦋0⦌, f.app _ a = g.app _ a := by
    intro a
    let z : (A ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
      (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, SSet.yonedaEquiv (𝟙 Δ[1]))
    have e0 : SSet.ι₀.app _ a = (A ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.δ 1).op z := by
      refine Prod.ext ?_ ?_
      · change a = A.map _ (A.map _ a)
        rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
          Functor.map_id_apply]
      · ext j; fin_cases j; rfl
    have e1 : SSet.ι₁.app _ a = (A ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.δ 0).op z := by
      refine Prod.ext ?_ ?_
      · change a = A.map _ (A.map _ a)
        rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
          Functor.map_id_apply]
      · ext j; fin_cases j; rfl
    have hf := congrArg (fun φ : A ⟶ discreteSSet T => φ.app (op ⦋0⦌) a) H.h₀
    have hg := congrArg (fun φ : A ⟶ discreteSSet T => φ.app (op ⦋0⦌) a) H.h₁
    refine hf.symm.trans (Eq.trans ?_ hg)
    change H.h.app _ (SSet.ι₀.app _ a) = H.h.app _ (SSet.ι₁.app _ a)
    rw [e0, e1, app_map_discrete, app_map_discrete]
  ext n a
  exact (app_map_discrete f (SimplexCategory.const ⦋0⦌ n.unop 0).op a).symm.trans
    ((h0 _).trans (app_map_discrete g _ a))

/-- Maps into a discrete simplicial set related by chains of homotopies are equal. -/
private theorem eq_of_eqvGen_discrete {A : SSet.{u}} {T : Type u} {f g : A ⟶ discreteSSet T}
    (h : Relation.EqvGen (fun a b : A ⟶ discreteSSet T ↦ Nonempty (SSet.Homotopy a b)) f g) :
    f = g := by
  induction h with
  | rel _ _ H => exact eq_of_homotopy_discrete H.some
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The constant map with value `v` into a discrete simplicial set. -/
def constTo (A : SSet.{u}) {T : Type u} (v : T) : A ⟶ discreteSSet T where
  app _ := ↾fun _ => v

/-- Identities of simplicial sets are weak equivalences. -/
theorem isWeakEquivalence_id (X : SSet.{u}) : SSet.IsWeakEquivalence (𝟙 X) := by
  intro K _
  exact ⟨fun a => ⟨a, by rw [Category.id_comp]; exact .refl _⟩,
    fun h h' hh => by rwa [Category.id_comp, Category.id_comp] at hh⟩

/-- `Δ[1]` is not a Kan complex: the horn `Λ[2, 0]` with faces `0 → 1` and `0 → 0` has
no filler. -/
theorem not_kanComplex_stdSimplex_one : ¬ SSet.KanComplex (Δ[1] : SSet.{u}) := by
  intro h
  rw [SSet.KanComplex.iff] at h
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ Δ[1]) := fun j _ =>
    if j = 1 then SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) else 𝟙 _
  have key : SSet.stdSimplex.δ (1 : Fin 2) ≫
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) = SSet.stdSimplex.δ 1 ≫ 𝟙
          Δ[1] := by
    rw [Category.comp_id]
    refine (SSet.stdSimplex.map_comp _ _).symm.trans (congrArg _ ?_)
    ext i
    fin_cases i
    rfl
  have hf : SSet.horn.IsCompatible f := by
    refine (SSet.horn.isCompatible_iff (n := 0) f).2 ?_
    intro j k hj hk hjk
    have e : j = 1 ∧ k = 2 := by revert j k; decide
    obtain ⟨rfl, rfl⟩ := e
    exact key
  obtain ⟨φ, hφ⟩ := h f hf
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.map_surjective φ
  have h1 : SimplexCategory.δ 1 ≫ g = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 1 (by decide)).trans rfl))
  have h2 : SimplexCategory.δ 2 ≫ g = 𝟙 _ :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 2 (by decide)).trans (SSet.stdSimplex.map_id _).symm))
  have a : g.toOrderHom 1 = 1 := congrArg (fun h => h.toOrderHom 1) h2
  have b : g.toOrderHom 2 = 0 := congrArg (fun h => h.toOrderHom 1) h1
  have := g.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [a, b] at this
  exact absurd this (by decide)

/-- The comparison `⊤_ SSet ⟶ 𝟙_ SSet` of the two terminal objects is an isomorphism. -/
instance isIso_toUnit_terminal : IsIso (toUnit (⊤_ SSet.{u})) :=
  isIso_of_isTerminal terminalIsTerminal isTerminalTensorUnit _

/-- The pointed point `∗`. -/
abbrev point : PointedSSet.{u} := Under.mk (𝟙 (𝟙_ SSet.{u}))

/-- `S⁰`, the discrete simplicial set on two vertices, pointed at `false`. -/
abbrev sphereZero : PointedSSet.{u} := Under.mk (constTo (𝟙_ SSet.{u}) (⟨false⟩ : ULift.{u} Bool))

/-- `Δ[1]`, pointed at the vertex `0`. -/
abbrev interval : PointedSSet.{u} :=
  Under.mk ((SSet.unitHomEquiv Δ[1]).symm (SSet.stdSimplex.obj₀Equiv.symm 0))

/-- The collapse `X ⟶ ∗` of a pointed simplicial set. -/
def toPoint (X : PointedSSet.{u}) : X ⟶ point := Under.homMk (toUnit X.right) (toUnit_unique _ _)

/-- The collapse `X ⟶ ∗` as a map of pointed simplicial sets with the trivial
`Σₙ`-action. -/
def trivToPoint (n : ℕ) (X : PointedSSet.{u}) :
    Action.trivial (Equiv.Perm (Fin n)) X ⟶ Action.trivial (Equiv.Perm (Fin n)) point :=
  ⟨toPoint X, fun _ => by
    show 𝟙 _ ≫ toPoint X = toPoint X ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]⟩

/-- Non-instance: for every `n`, the collapse `S⁰ ⟶ ∗` (trivial `Σₙ`-action) is not a weak
equivalence of the `Σₙ`-model: the discrete Kan complex `S⁰` receives the identity of `S⁰`, which
is not homotopic to any map factoring through the point.
Catalogue: ht-def-n-cofibration-n-fibration-and-weak-equivalence-of-pointed-n. -/
theorem not_weakEquivalence_collapse_sphereZero (n : ℕ) :
    ¬ weakEquivalences (Action.WeakModel PointedSSet.{u} (Equiv.Perm (Fin n)))
      (trivToPoint n sphereZero) := by
  intro h
  have h' : SSet.IsWeakEquivalence (toUnit (discreteSSet (ULift.{u} Bool))) := h
  obtain ⟨k, hk⟩ := (h' (discreteSSet (ULift.{u} Bool))).1 (𝟙 _)
  have e := eq_of_eqvGen_discrete hk
  have key : ∀ v : ULift.{u} Bool, constTo (𝟙_ SSet.{u}) v = toUnit (𝟙_ SSet.{u}) ≫ k :=
    fun v => calc
      constTo (𝟙_ SSet.{u}) v = constTo _ v ≫ toUnit _ ≫ k := by rw [e, Category.comp_id]
      _ = toUnit (𝟙_ SSet.{u}) ≫ k := by
        rw [← Category.assoc, toUnit_unique (constTo _ v ≫ toUnit _) (toUnit _)]
  have e1 := (key ⟨true⟩).trans (key ⟨false⟩).symm
  exact Bool.noConfusion
    (congrArg ULift.down (congrArg (SSet.unitHomEquiv _) e1) : true = false)

/-- Positive case: for every `n`, identities of the `Σₙ`-model are weak equivalences.
Catalogue: ht-def-n-cofibration-n-fibration-and-weak-equivalence-of-pointed-n. -/
theorem weakEquivalence_id (n : ℕ) (X : Action PointedSSet.{u} (Equiv.Perm (Fin n))) :
    weakEquivalences (Action.WeakModel PointedSSet.{u} (Equiv.Perm (Fin n))) (𝟙 X) := by
  show SSet.IsWeakEquivalence (𝟙 X.V.right)
  exact isWeakEquivalence_id _

/-- Positive case: for every `n`, the collapse `S⁰ ⟶ ∗` (trivial `Σₙ`-action) is a fibration of
the `Σₙ`-model, since `S⁰` is discrete and so a Kan complex.
Catalogue: ht-def-n-cofibration-n-fibration-and-weak-equivalence-of-pointed-n. -/
theorem fibration_collapse_sphereZero (n : ℕ) :
    fibrations (Action.WeakModel PointedSSet.{u} (Equiv.Perm (Fin n)))
      (trivToPoint n sphereZero) := by
  have hf : Fibration (toUnit (discreteSSet (ULift.{u} Bool))) := by
    rw [toUnit_unique (toUnit (discreteSSet (ULift.{u} Bool)))
      (terminal.from (discreteSSet (ULift.{u} Bool)) ≫ toUnit (⊤_ SSet.{u}))]
    infer_instance
  exact hf.mem

/-- Non-instance: for every `n`, the collapse `Δ[1] ⟶ ∗` (trivial `Σₙ`-action) is not a fibration
of the `Σₙ`-model: `Δ[1]` is not a Kan complex. It is a quasi-category, so the collapse is an inner
fibration.
Catalogue: ht-def-n-cofibration-n-fibration-and-weak-equivalence-of-pointed-n. -/
theorem not_fibration_collapse_interval (n : ℕ) :
    ¬ fibrations (Action.WeakModel PointedSSet.{u} (Equiv.Perm (Fin n)))
      (trivToPoint n interval) := by
  intro h
  have hf : Fibration (toUnit (Δ[1] : SSet.{u})) := ⟨h⟩
  have e : terminal.from (Δ[1] : SSet.{u}) = toUnit Δ[1] ≫ inv (toUnit (⊤_ SSet.{u})) :=
    terminal.hom_ext _ _
  have hk : SSet.KanComplex (Δ[1] : SSet.{u}) := by
    show Fibration (terminal.from (Δ[1] : SSet.{u}))
    rw [e]
    infer_instance
  exact not_kanComplex_stdSimplex_one hk

end PointedSSet.SymmetricGroupSanity
