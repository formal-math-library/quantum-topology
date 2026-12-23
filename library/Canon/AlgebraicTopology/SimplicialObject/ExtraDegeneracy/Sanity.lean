import Canon.AlgebraicTopology.SimplicialObject.ExtraDegeneracy
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

universe v u

open CategoryTheory Limits Opposite Simplicial

namespace ExtraDegeneracySanity

/-- Simplicial sets are exactly the simplicial objects in the category of sets. -/
theorem sSet_eq_simplicialObject_type : SSet.{u} = SimplicialObject (Type u) := rfl

section Rev

variable {C : Type u} [Category.{v} C]

open SimplicialObject.Augmented

/-- The face `dᵢ` of the reversed augmented simplicial object is the face `d_{n+1-i}` of `X`. -/
theorem rev_left_δ (X : SimplicialObject.Augmented C) {n : ℕ} (i : Fin (n + 2)) :
    X.rev.left.δ i = X.left.δ i.rev := by
  simp only [rev_left, SimplicialObject.opFunctor_obj_δ]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The degeneracy `sᵢ` of the reversed augmented simplicial object is the degeneracy `s_{n-i}`
of `X`. -/
theorem rev_left_σ (X : SimplicialObject.Augmented C) {n : ℕ} (i : Fin (n + 1)) :
    X.rev.left.σ i = X.left.σ i.rev := by
  simp only [rev_left, SimplicialObject.opFunctor_obj_σ]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Dugger's sinklike contracting homotopies of `X` are the same data as Riehl's forwards
contracting homotopies (extra degeneracies of the reversed object), with the same maps. -/
def sinklikeEquivForwards (X : SimplicialObject.Augmented C) :
    X.SinklikeContractingHomotopy ≃ X.ForwardsExtraDegeneracy where
  toFun h :=
    { s' := h.s'
      s := h.s
      s'_comp_ε := h.s'_comp_ε
      s₀_comp_δ₁ := by rw [rev_left_δ]; exact h.s₀_comp_δ₀
      s_comp_δ₀ n := by
        simp only [rev_left_δ, Fin.rev_zero]; exact h.s_comp_δ_last n
      s_comp_δ n i := by
        simp only [rev_left_δ, Fin.rev_succ]; exact h.s_comp_δ n i.rev
      s_comp_σ n i := by
        simp only [rev_left_σ, Fin.rev_succ]; exact h.s_comp_σ n i.rev }
  invFun e :=
    { s' := e.s'
      s := e.s
      s'_comp_ε := e.s'_comp_ε
      s₀_comp_δ₀ := by have := e.s₀_comp_δ₁; rw [rev_left_δ] at this; exact this
      s_comp_δ_last n := by
        have := e.s_comp_δ₀ n
        simp only [rev_left_δ, Fin.rev_zero] at this
        exact this
      s_comp_δ n i := by
        have := e.s_comp_δ n i.rev
        simp only [rev_left_δ, Fin.rev_succ, Fin.rev_rev] at this
        exact this
      s_comp_σ n i := by
        have := e.s_comp_σ n i.rev
        simp only [rev_left_σ, Fin.rev_succ, Fin.rev_rev] at this
        exact this }
  left_inv _ := rfl
  right_inv _ := rfl

/-- An augmented simplicial object admits a sinklike contracting homotopy if and only if it
admits a forwards contracting homotopy. -/
theorem nonempty_sinklike_iff (X : SimplicialObject.Augmented C) :
    Nonempty X.SinklikeContractingHomotopy ↔ Nonempty X.ForwardsExtraDegeneracy :=
  (sinklikeEquivForwards X).nonempty_congr

end Rev

/-- An augmented simplicial set with no vertices over a nonempty base has no sinklike
contracting homotopy (the degree `-1` map `X₋₁ → X₀` cannot exist). -/
theorem isEmpty_sinklike (X : SimplicialObject.Augmented (Type u))
    (h₀ : IsEmpty (X.left _⦋0⦌)) (y : X.right) :
    IsEmpty X.SinklikeContractingHomotopy :=
  ⟨fun h => h₀.elim (h.s' y)⟩

/-- An augmented simplicial set with no vertices over a nonempty base has no forwards
contracting homotopy. -/
theorem isEmpty_forwards (X : SimplicialObject.Augmented (Type u))
    (h₀ : IsEmpty (X.left _⦋0⦌)) (y : X.right) :
    IsEmpty X.ForwardsExtraDegeneracy :=
  ⟨fun e => h₀.elim (e.s' y)⟩

section Cech

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The augmentation of `Č(f)` in degree `0` is `f` (after the identification
`Č(f)₀ = X` by the unique projection). -/
theorem cechComplex_hom_zero :
    (TopCat.cechComplex f).hom.app (op ⦋0⦌) =
      WidePullback.π (fun _ : Fin 1 => (Arrow.mk f).hom) 0 ≫ f := by
  rw [Arrow.augmentedCechNerve_hom_app]
  exact (WidePullback.π_arrow _ _).symm

/-- The face `dᵢ : Č(f)ₙ₊₁ → Č(f)ₙ` omits the `i`-th coordinate: its `j`-th coordinate is the
`(succAbove i j)`-th coordinate of the input. -/
theorem cechComplex_δ_π (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (TopCat.cechComplex f).left.δ i ≫ WidePullback.π (fun _ : Fin (n + 1) => (Arrow.mk f).hom) j =
      WidePullback.π (fun _ : Fin (n + 2) => (Arrow.mk f).hom) (i.succAbove j) := by
  exact WidePullback.lift_π ..

/-- The degeneracy `sⱼ : Č(f)ₙ → Č(f)ₙ₊₁` repeats the `j`-th coordinate. -/
theorem cechComplex_σ_π (n : ℕ) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    (TopCat.cechComplex f).left.σ j ≫ WidePullback.π (fun _ : Fin (n + 2) => (Arrow.mk f).hom) k =
      WidePullback.π (fun _ : Fin (n + 1) => (Arrow.mk f).hom) (j.predAbove k) := by
  exact WidePullback.lift_π ..

end Cech

/-- The points of `Č(f)ₙ` are exactly the `(n+1)`-tuples of points of `X` with a common image
in `Y` (a fibre product over `Y`, not the product `Xⁿ⁺¹`). -/
theorem cechComplex_points {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (x : Fin (n + 1) → X)
    (hx : ∀ i j, f (x i) = f (x j)) :
    ∃! z : (TopCat.cechComplex f).left _⦋n⦌,
      ∀ i, WidePullback.π (fun _ : Fin (n + 1) => (Arrow.mk f).hom) i z = x i := by
  have w : ∀ i, TopCat.ofHom (ContinuousMap.const PUnit.{1} (x i)) ≫ f =
      TopCat.ofHom (ContinuousMap.const PUnit.{1} (f (x 0))) := fun i => by
    ext
    exact hx i 0
  refine ⟨ConcreteCategory.hom
    (WidePullback.lift (arrows := fun _ : Fin (n + 1) => (Arrow.mk f).hom)
      (TopCat.ofHom (ContinuousMap.const PUnit.{1} (f (x 0))))
      (fun i => TopCat.ofHom (ContinuousMap.const PUnit.{1} (x i))) w) PUnit.unit,
    fun i => ?_, fun z hz => ?_⟩
  · rw [← ConcreteCategory.comp_apply, WidePullback.lift_π]
    rfl
  · apply Concrete.widePullback_ext' _ _ _ (fun i => ?_)
    rw [hz i, ← ConcreteCategory.comp_apply, WidePullback.lift_π]
    rfl

/-- Conversely, the coordinates of a point of `Č(f)ₙ` all have the same image in `Y`. -/
theorem cechComplex_points_fibre {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (z : (TopCat.cechComplex f).left _⦋n⦌) (i j : Fin (n + 1)) :
    f (WidePullback.π (fun _ : Fin (n + 1) => (Arrow.mk f).hom) i z) =
      f (WidePullback.π (fun _ : Fin (n + 1) => (Arrow.mk f).hom) j z) := by
  exact congrArg (fun g : (TopCat.cechComplex f).left _⦋n⦌ ⟶ Y => g z)
    ((WidePullback.π_arrow _ i).trans (WidePullback.π_arrow _ j).symm)

section Agreement

variable {C : Type u} [Category.{v} C]

/-- Mathlib's simplicial objects are the source's: functors `Δᵒᵖ → C`.
Catalogue: ht-def-simplicial-object. -/
theorem simplicialObject_mathlib_agreement :
    SimplicialObject C = (SimplexCategoryᵒᵖ ⥤ C) :=
  rfl

/-- Mathlib's augmented simplicial objects are the source's third description: a simplicial
object `X`, an object `X₋₁` and a map of simplicial objects `X ⟶ const X₋₁`.
Catalogue: ht-def-augmented-simplicial-object. -/
theorem augmented_mathlib_agreement :
    SimplicialObject.Augmented C =
      Comma (𝟭 (SimplicialObject C)) (SimplicialObject.const C) :=
  rfl

/-- The source's second description of an augmentation: a map `X ⟶ const W` of simplicial
objects with degree-`0` component `d₀` exists if and only if `d₀ d₀ = d₀ d₁ : X₁ ⟶ W`.
Catalogue: ht-def-augmented-simplicial-object. -/
theorem exists_augmentation_iff (X : SimplicialObject C) (W : C) (d : X _⦋0⦌ ⟶ W) :
    (∃ φ : X ⟶ (SimplicialObject.const C).obj W, φ.app (op ⦋0⦌) = d) ↔
      X.δ 0 ≫ d = X.δ 1 ≫ d := by
  constructor
  · rintro ⟨φ, rfl⟩
    have h₀ := φ.naturality (SimplexCategory.δ (0 : Fin 2)).op
    have h₁ := φ.naturality (SimplexCategory.δ (1 : Fin 2)).op
    simp only [Functor.const_obj_map] at h₀ h₁
    exact h₀.trans h₁.symm
  · intro h
    have key : ∀ {n : SimplexCategory} (g : ⦋0⦌ ⟶ n),
        X.map g.op ≫ d = X.map (SimplexCategory.const ⦋0⦌ n 0).op ≫ d := by
      intro n g
      obtain ⟨a, rfl⟩ := SimplexCategory.exists_eq_const_of_zero g
      have e₁ : SimplexCategory.const ⦋0⦌ n a = (SimplexCategory.δ 0 ≫
          SimplexCategory.mkOfLe (n := n.len) 0 a (Fin.zero_le _) : ⦋0⦌ ⟶ n) :=
        SimplexCategory.Hom.ext_zero_left _ _
      have e₂ : SimplexCategory.const ⦋0⦌ n 0 = (SimplexCategory.δ 1 ≫
          SimplexCategory.mkOfLe (n := n.len) 0 a (Fin.zero_le _) : ⦋0⦌ ⟶ n) :=
        SimplexCategory.Hom.ext_zero_left _ _
      rw [e₁, e₂, op_comp, op_comp, X.map_comp, X.map_comp, Category.assoc, Category.assoc]
      exact congrArg (X.map _ ≫ ·) h
    exact ⟨(X.augment W d fun _ g₁ g₂ => (key g₁).trans (key g₂).symm).hom,
      X.augment_hom_zero W d _⟩

end Agreement

section SinklikeMk

variable {C : Type u} [Category.{v} C]

/-- Any maps `S : Xₙ → Xₙ₊₁` (`n ≥ -1`) satisfying exactly Dugger's five sinklike laws — the
degree `-1` section law, `d₀ S = S d₀` in degree `0`, `d_{n+1} S = id`, `dᵢ S = S dᵢ` and
`S sᵢ = sᵢ S` — form a sinklike contracting homotopy with these maps. Catches a definition that
drops, adds or re-indexes one of the laws (the constructor then no longer takes these proofs).
Catalogue: ht-def-contracting-homotopy. -/
theorem sinklike_mk_maps (X : SimplicialObject.Augmented C)
    (s' : X.right ⟶ X.left _⦋0⦌) (s : ∀ n : ℕ, X.left _⦋n⦌ ⟶ X.left _⦋n + 1⦌)
    (h₁ : s' ≫ X.hom.app (op ⦋0⦌) = 𝟙 X.right)
    (h₂ : s 0 ≫ X.left.δ 0 = X.hom.app (op ⦋0⦌) ≫ s')
    (h₃ : ∀ n : ℕ, s n ≫ X.left.δ (Fin.last (n + 1)) = 𝟙 _)
    (h₄ : ∀ (n : ℕ) (i : Fin (n + 2)), s (n + 1) ≫ X.left.δ i.castSucc = X.left.δ i ≫ s n)
    (h₅ : ∀ (n : ℕ) (i : Fin (n + 1)), s n ≫ X.left.σ i.castSucc = X.left.σ i ≫ s (n + 1)) :
    (⟨s', s, h₁, h₂, h₃, h₄, h₅⟩ : X.SinklikeContractingHomotopy).s' = s' ∧
      (⟨s', s, h₁, h₂, h₃, h₄, h₅⟩ : X.SinklikeContractingHomotopy).s = s :=
  ⟨rfl, rfl⟩

end SinklikeMk

/-- In the reversal of `Δ^1`, the face `d₀` of the edge `0 → 1` is the vertex `0` (it is the
face `d₁` of `Δ^1`). Catches a reversal that does not reverse (it would give the vertex `1`).
Catalogue: ht-def-extra-degeneracy-contracting-homotopy. -/
theorem rev_stdSimplex_one_δ_zero :
    (show Δ[1] _⦋0⦌ from (SSet.Augmented.stdSimplex.{0}.obj ⦋1⦌).rev.left.δ 0
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : Δ[1] _⦋1⦌)) 0 = 0 := by
  decide

namespace StdSimplexSinklike

/-- Appending the value `N` to a sequence `a₀ ⋯ aₙ` in `{0, …, N}`. -/
def appendLastFun {N n : ℕ} (x : Fin (n + 1) → Fin (N + 1)) : Fin (n + 2) → Fin (N + 1) :=
  Fin.lastCases (Fin.last N) x

@[simp]
lemma appendLastFun_last {N n : ℕ} (x : Fin (n + 1) → Fin (N + 1)) :
    appendLastFun x (Fin.last _) = Fin.last N := by
  simp [appendLastFun]

@[simp]
lemma appendLastFun_castSucc {N n : ℕ} (x : Fin (n + 1) → Fin (N + 1)) (k : Fin (n + 1)) :
    appendLastFun x k.castSucc = x k := by
  simp [appendLastFun]

lemma appendLastFun_monotone {N n : ℕ} {x : Fin (n + 1) → Fin (N + 1)} (hx : Monotone x) :
    Monotone (appendLastFun x) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last => simpa using Fin.le_last _
  | cast l =>
    induction i using Fin.lastCases with
    | last =>
      exact absurd hij (not_le.mpr (Fin.castSucc_lt_last l))
    | cast k => simpa using hx (Fin.castSucc_le_castSucc_iff.mp hij)

/-- The `(n+1)`-simplex `a₀ ⋯ aₙ N` of `Δ^N` obtained from the `n`-simplex `a₀ ⋯ aₙ`. -/
noncomputable def appendLast {N n : ℕ} (x : Δ[N] _⦋n⦌) : Δ[N] _⦋n + 1⦌ :=
  SSet.stdSimplex.objMk (n := ⦋N⦌) (m := op ⦋n + 1⦌)
    ⟨appendLastFun (fun j => x j),
      appendLastFun_monotone (SSet.stdSimplex.monotone_apply x)⟩

@[simp]
lemma appendLast_apply {N n : ℕ} (x : Δ[N] _⦋n⦌) (i : Fin (n + 2)) :
    appendLast x i = appendLastFun (fun j => x j) i :=
  rfl

lemma appendLast_δ_last {N n : ℕ} (x : Δ[N] _⦋n⦌) :
    Δ[N].δ (Fin.last (n + 1)) (appendLast x) = x := by
  ext j
  simp [SSet.stdSimplex.δ_apply, Fin.succAbove_last_apply]

lemma appendLast_δ_castSucc {N n : ℕ} (x : Δ[N] _⦋n + 1⦌) (i : Fin (n + 2)) :
    Δ[N].δ i.castSucc (appendLast x) = appendLast (Δ[N].δ i x) := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [SSet.stdSimplex.δ_apply]
  | cast k => simp [SSet.stdSimplex.δ_apply]

lemma appendLast_σ_castSucc {N n : ℕ} (x : Δ[N] _⦋n⦌) (i : Fin (n + 1)) :
    Δ[N].σ i.castSucc (appendLast x) = appendLast (Δ[N].σ i x) := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [SSet.stdSimplex.σ_apply]
  | cast k => simp [SSet.stdSimplex.σ_apply]

end StdSimplexSinklike

open StdSimplexSinklike in
/-- Dugger's sinklike contracting homotopy of the standard simplex `Δ^N` augmented over a
point: `S` sends `a₀ ⋯ aₙ` to `a₀ ⋯ aₙ N`, and the point to the vertex `N`.
See more: Dugger, A primer on homotopy colimits, Example 3.13.
Catalogue: ht-def-contracting-homotopy. -/
noncomputable def stdSimplexSinklike_prep (N : ℕ) :
    SimplicialObject.Augmented.SinklikeContractingHomotopy
      (SSet.Augmented.stdSimplex.{u}.obj ⦋N⦌) where
  s' := ↾fun _ => SSet.stdSimplex.objMk (n := ⦋N⦌) (m := op ⦋0⦌)
    (OrderHom.const _ (Fin.last N))
  s _ := ↾fun x => appendLast (N := N) x
  s'_comp_ε := terminal.hom_ext _ _
  s₀_comp_δ₀ := by
    ext x
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j
    rfl
  s_comp_δ_last n := by
    ext x
    exact appendLast_δ_last x
  s_comp_δ n i := by
    ext x
    exact appendLast_δ_castSucc x i
  s_comp_σ n i := by
    ext x
    exact appendLast_σ_castSucc x i

/-- The sinklike contracting homotopy of the standard `2`-simplex `Δ^2` augmented over a point:
append the vertex `2` to every monotone sequence.
See more: Dugger, A primer on homotopy colimits, Example 3.13.
Catalogue: ht-def-contracting-homotopy. -/
noncomputable def deltaTwo_prepWitness :
    SimplicialObject.Augmented.SinklikeContractingHomotopy
      (SSet.Augmented.stdSimplex.{0}.obj ⦋2⦌) :=
  stdSimplexSinklike_prep 2

end ExtraDegeneracySanity
