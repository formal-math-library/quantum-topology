import Canon.AlgebraicTopology.Quasicategory.Algebra.Cut
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice

universe u

noncomputable section

namespace SSet.CutAlgebraExample

open CategoryTheory Limits Simplicial Opposite SimplexCategory MonoidalClosed
  CartesianMonoidalCategory

/-- For the inclusion `α : [l] → [n]`, `x ↦ x + j`, of a subinterval, the map `Cut(α) : ⟨n⟩ → ⟨l⟩`
sends `k` to `i` exactly when `k = j + i`: it is the inert map that keeps the block
`j, …, j + l - 1` and sends everything else to the base point. -/
theorem cutMap_subinterval_eq_some_iff {n j l : ℕ} (h : j + l ≤ n) (k : Fin n) (i : Fin l) :
    cutMap (subinterval j l h).toOrderHom k = some i ↔ k.val = j + i.val := by
  have hα : ∀ y : Fin (l + 1), ((subinterval j l h).toOrderHom y).val = y.val + j :=
    fun _ => rfl
  have key : ∀ x : ℕ, x ≤ l →
      (x < cutThreshold (subinterval j l h).toOrderHom (k.val + 1) ↔ x + j < k.val + 1) := by
    intro x hx
    constructor
    · intro hxT
      by_contra hc
      have e : (Finset.Iio (⟨x, by omega⟩ : Fin (l + 1))).card = x := by simp
      have hle : cutThreshold (subinterval j l h).toOrderHom (k.val + 1) ≤ x := by
        rw [cutThreshold, ← e]
        refine Finset.card_le_card fun y hy => ?_
        rw [Finset.mem_filter, hα] at hy
        simp only [Finset.mem_Iio, Fin.lt_def]
        omega
      omega
    · intro hxk
      have e : (Finset.Iic (⟨x, by omega⟩ : Fin (l + 1))).card = x + 1 := by simp
      have hle : x + 1 ≤ cutThreshold (subinterval j l h).toOrderHom (k.val + 1) := by
        rw [cutThreshold, ← e]
        refine Finset.card_le_card fun y hy => ?_
        simp only [Finset.mem_Iic, Fin.le_def] at hy
        rw [Finset.mem_filter, hα]
        exact ⟨Finset.mem_univ _, by omega⟩
      omega
  have spec : cutMap (subinterval j l h).toOrderHom k = some i ↔
      cutThreshold (subinterval j l h).toOrderHom (k.val + 1) = i.val + 1 := by
    have hl : (⦋l⦌ : SimplexCategory).len = l := rfl
    unfold cutMap
    split_ifs with hc
    · rw [Option.some.injEq, Fin.ext_iff]
      show cutThreshold _ _ - 1 = _ ↔ _
      omega
    · have := i.isLt
      simp only [false_iff]
      omega
  rw [spec]
  generalize cutThreshold (subinterval j l h).toOrderHom (k.val + 1) = T at key ⊢
  have hi := i.isLt
  have a := key i.val (by omega)
  have b := key (i.val + 1) (by omega)
  constructor
  · intro hT
    have h1 : i.val + j < k.val + 1 := a.1 (by omega)
    have h2 : ¬ (i.val + 1 + j < k.val + 1) := fun hc => absurd (b.2 hc) (by omega)
    omega
  · intro hk
    have h1 : i.val < T := a.2 (by omega)
    have h2 : ¬ (i.val + 1 < T) := fun hc => absurd (b.1 hc) (by omega)
    omega

/-- `Cut : Δᵒᵖ → Assoc⊗` carries every inert morphism of `Δᵒᵖ` (the opposite of the inclusion of
a subinterval) to a map whose underlying map of `Fin∗` is inert: every `i ∈ ⟨l⟩°` has exactly one
preimage. -/
theorem cutFunctor_map_inert {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (hf : SimplexCategory.IsInert f.unop) :
    FinPointed.inert (Ass.toFinPointed.map (cutFunctor.map f)) := by
  obtain ⟨j, h, hfj⟩ := hf
  intro i
  have hi : i.val < b.unop.len := i.isLt
  refine ⟨some ⟨j + i.val, show j + i.val < a.unop.len by omega⟩, ?_, ?_⟩
  · show cutMap f.unop.toOrderHom ⟨j + i.val, _⟩ = some i
    rw [hfj]
    exact (cutMap_subinterval_eq_some_iff (n := a.unop.len) h _ i).2 rfl
  · rintro (_ | k) hk
    · exact absurd (hk.symm : some i = none) (Option.some_ne_none _)
    · change cutMap f.unop.toOrderHom k = some i at hk
      rw [hfj] at hk
      have hk' := (cutMap_subinterval_eq_some_iff (n := a.unop.len) h k i).1 hk
      exact congrArg some (Fin.ext hk')

/-- The positive example: `Cut : N(Δᵒᵖ) → Assoc⊗` is an A∞-algebra object of the fibration
`𝟙 : Assoc⊗ → Assoc⊗` (the planar ∞-operad `N(Δᵒᵖ)` itself): it lies over `Cut`, and it carries
every inert edge of `N(Δᵒᵖ)` to an edge that is inert over `Fin∗` and coCartesian for
`Assoc⊗ → N(Fin∗)`.
Catalogue: ht-def-a-algebra-objects-of-the-planar-operad-associated-to-a-fibra. -/
theorem isFibrationAInfinityAlgebra_cutNerve :
    IsFibrationAInfinityAlgebra (𝟙 assNerve.{u}) cutNerve.{u} := by
  refine ⟨Category.comp_id _, fun e he => ?_⟩
  rw [Category.id_comp]
  have hinert : FinPointed.inert (assProj.{u}.app _ (cutNerve.{u}.app _ e)).down.hom := by
    obtain ⟨e⟩ := e
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact cutFunctor_map_inert f he
  exact ⟨hinert, AssCocartesian.isCocartesianEdge_assProj _ hinert⟩

/-- The edge `[2] → [1]` of `N(Δᵒᵖ)` given by the coface `δ⁰ : [1] → [2]` (image `{1, 2}`). -/
def deltaZeroEdge : deltaOpNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) 0).op)

/-- The inert clause is exercised at a non-identity edge: `δ⁰ : [1] → [2]` is the inclusion of the
subinterval `{1, 2}`, so its edge is inert in `N(Δᵒᵖ)`; the algebra `Cut` sends it to an edge of
`Assoc⊗` that is inert over `Fin∗` (and coCartesian), yet not active: it sends `1 ∈ ⟨2⟩` to the
base point. -/
theorem deltaZeroEdge_inert_not_active :
    IsInertDeltaOpEdge deltaZeroEdge.{u} ∧
      IsInertOver (𝟙 assNerve.{u} ≫ assProj.{u}) (cutNerve.{u}.app _ deltaZeroEdge.{u}) ∧
      ¬ FinPointed.IsActive
        (assProj.{u}.app _ (cutNerve.{u}.app _ deltaZeroEdge.{u})).down.hom := by
  have hδ : IsInertDeltaOpEdge deltaZeroEdge.{u} :=
    ⟨1, le_refl _, by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
      change (Fin.succAbove (0 : Fin 3) x : ℕ) = x.val + 1
      rw [Fin.succAbove_zero]
      rfl⟩
  refine ⟨hδ, isFibrationAInfinityAlgebra_cutNerve.2 _ hδ, fun hact => ?_⟩
  have h0 : cutMap (SimplexCategory.δ (n := 1) 0).toOrderHom 0 = none := by decide
  exact Option.some_ne_none _ (hact (some (0 : Fin 2)) h0)

/-- The algebra is not constant: it takes the vertex `[2]` of `N(Δᵒᵖ)` to `⟨2⟩` and the vertex
`[1]` to `⟨1⟩`, two different objects of `Assoc⊗`. -/
theorem cutNerve_vertex_two_ne_one :
    cutNerve.{u}.app _ (deltaOpVertex 2) ≠ cutNerve.{u}.app _ (deltaOpVertex 1) := by
  intro h
  have h' := congrArg (fun v : assNerve.{u} _⦋0⦌ => (v.down.obj 0 : ℕ)) h
  change (2 : ℕ) = 1 at h'
  exact absurd h' (by decide)

/-- The vertex of `Fun_{Assoc⊗}(N(Δᵒᵖ), Assoc⊗)` (functors over `Cut`, for `q = 𝟙`) named by the
functor `Cut` itself. -/
def cutVertex : (relativeFunctorSpace cutNerve.{u} (𝟙 assNerve.{u})) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst deltaOpNerve.{u} Δ[0] ≫ cutNerve.{u})) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, Category.comp_id]))

/-- The vertex `cutVertex` names the functor `Cut`. -/
theorem toHom_cutVertex : relativeFunctorSpace.toHom cutVertex.{u} = cutNerve.{u} := by
  rw [relativeFunctorSpace.toHom, homOfVertex, cutVertex, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- `Cut` is a vertex of `Alg_{A∞}(Assoc)`, the full subcomplex `fibrationAInfinityAlgebras` of
`Fun_{Assoc⊗}(N(Δᵒᵖ), Assoc⊗)` for the fibration `𝟙 : Assoc⊗ → Assoc⊗`.
Catalogue: ht-def-a-algebra-objects-of-the-planar-operad-associated-to-a-fibra. -/
theorem cutVertex_mem_fibrationAInfinityAlgebras :
    cutVertex.{u} ∈ (fibrationAInfinityAlgebras (𝟙 assNerve.{u})).obj (op ⦋0⦌) := by
  intro f
  rw [Subsingleton.elim f (𝟙 _)]
  simpa [toHom_cutVertex] using isFibrationAInfinityAlgebra_cutNerve.{u}

end SSet.CutAlgebraExample
