import Canon.AlgebraicTopology.Quasicategory.Operad.Basic

universe u

noncomputable section

namespace OperadMultimorphismWidening

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SSet

/-- The simplices of `largestWith X n R` at level `n` satisfy `R`. -/
theorem of_mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {s : X _⦋n⦌}
    (h : s ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R s := by
  rw [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at h
  obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := h
  exact hA s hs

/-- A simplex all of whose `n`-dimensional faces and degeneracies satisfy `R` lies in
`largestWith X n R`. -/
theorem mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {m : SimplexCategoryᵒᵖ}
    {s : X.obj m} (h : ∀ g : ⦋n⦌ ⟶ m.unop, R (X.map g.op s)) :
    s ∈ (Subcomplex.largestWith X n R).obj m := by
  let A : X.Subcomplex :=
    { obj := fun U => {t | ∀ g : ⦋n⦌ ⟶ U.unop, R (X.map g.op t)}
      map := fun {U V} f t ht g => by
        have := ht (g ≫ f.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this }
  have hA : A ∈ Set.ofPred fun B : X.Subcomplex => ∀ t ∈ B.obj (op ⦋n⦌), R t := fun t ht => by
    simpa using ht (𝟙 _)
  exact (le_sSup hA : A ≤ Subcomplex.largestWith X n R) m h

/-- `N(Fin∗)_{>0}`: the full simplicial subset of `N(Fin∗)` on the vertices `⟨n⟩`, `n ≥ 1`. -/
def positive : Subcomplex finPointedNerve.{u} :=
  Subcomplex.largestWith finPointedNerve.{u} 0 fun v => v.down.obj 0 ≠ FinPointed.of 0

/-- Every vertex of `N(Fin∗)_{>0}` is some `⟨n⟩` with `n ≥ 1`. -/
theorem ne_zero_of_mem_positive (v : (positive.{u} : SSet.{u}) _⦋0⦌) :
    v.1.down.obj 0 ≠ FinPointed.of 0 :=
  of_mem_largestWith v.2

/-- `N(Fin∗)_{>0} ⟶ N(Fin∗)` is not an ∞-operad: nothing lies over `⟨0⟩`, so the Segal
condition fails at `n = 0`. -/
theorem not_isInfinityOperad_positive : ¬ IsInfinityOperad (positive.{u}).ι := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨x, -, hx, -⟩ := h 0 Fin.elim0 fun i => i.elim0
  exact ne_zero_of_mem_positive x
    (congrArg (fun a : finPointedNerve.{u} _⦋0⦌ => a.down.obj 0) hx)

/-- The edge of `N(Fin∗)_{>0}` named by a based map `f : ⟨m⟩ → ⟨n⟩`, `m, n ≥ 1`. -/
def positiveEdge {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (f : FinPointed.of m ⟶ FinPointed.of n) :
    (positive.{u} : SSet.{u}) _⦋1⦌ :=
  ⟨finStarEdge f, mem_largestWith fun g => by
    change (ComposableArrows.mk₁ f).obj (g.toOrderHom 0) ≠ FinPointed.of 0
    generalize g.toOrderHom 0 = i
    fin_cases i
    exacts [hm, hn]⟩

/-- The fold map `⟨2⟩ → ⟨1⟩` is active. -/
theorem active_fold : FinPointed.IsActive (FinPointed.fold 2) := by
  rintro (_ | x) hx
  · rfl
  · change some _ = none at hx; cases hx

/-- Outside the source's case: over `N(Fin∗)_{>0} ⟶ N(Fin∗)`, which is not an ∞-operad
(`not_isInfinityOperad_positive`), the fold edge `⟨2⟩ → ⟨1⟩` is a multimorphism. -/
theorem isMultimorphism_positive_fold :
    IsMultimorphism (positive.{u}).ι (positiveEdge two_ne_zero one_ne_zero (FinPointed.fold 2)) :=
  ⟨active_fold, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-- Over `N(Fin∗)_{>0} ⟶ N(Fin∗)` the identity of `⟨2⟩` is active and is not a multimorphism: its
target lies over `⟨2⟩`. -/
theorem isActiveOver_not_isMultimorphism_positive_id :
    IsActiveOver (positive.{u}).ι (positiveEdge two_ne_zero two_ne_zero (𝟙 (FinPointed.of 2))) ∧
      ¬ IsMultimorphism (positive.{u}).ι
        (positiveEdge two_ne_zero two_ne_zero (𝟙 (FinPointed.of 2))) :=
  ⟨fun _ hx => hx, fun h => by
    have := congrArg (fun a : finPointedNerve.{u} _⦋0⦌ => (a.down.obj 0 : FinPointed)) h.2
    exact absurd this (by decide : (2 : ℕ) ≠ 1)⟩

/-- Every edge is `𝟙`-coCartesian. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- The commutative ∞-operad: `𝟙 : N(Fin∗) ⟶ N(Fin∗)` is an ∞-operad. -/
theorem isInfinityOperad_id : IsInfinityOperad (𝟙 finPointedNerve.{u}) := by
  refine ⟨MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩, ?_, ?_⟩
  · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
    exact ⟨τ₀, by simpa using h₀, by simp, fun i => ⟨τ i, by simpa using hσ i, by simp, hτ i⟩⟩
  · intro n c hc
    exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
      ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
        Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (hc i).symm, rfl,
        isCocartesianEdge_id _⟩⟩

/-- The printed case: in the commutative ∞-operad the fold edge `⟨2⟩ → ⟨1⟩` is a
multimorphism. -/
theorem isMultimorphism_id_fold :
    IsMultimorphism (𝟙 finPointedNerve.{u}) (finStarEdge (FinPointed.fold 2)) :=
  ⟨active_fold, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

end OperadMultimorphismWidening
