import Canon.AlgebraicTopology.FactorizationHomology.OpenCover
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.GDelta.MetrizableSpace
import Canon.AlgebraicTopology.Quasicategory.SimplicialTools


noncomputable section

namespace OpenCoverSanity

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace SSet

/-- In `ℝ` every open set is an open Fσ set. -/
theorem openFσ_real_surjective : Function.Surjective (fun U : OpenFσ ℝ => U.1) :=
  fun U => ⟨⟨U, U.isOpen.isClosed_compl.isGδ⟩, rfl⟩

/-- In `ℝ` with the cofinite topology the complement of a point is open but not Fσ. -/
theorem not_openFσ_cofinite_compl_point :
    ¬ ∃ U : OpenFσ (CofiniteTopology ℝ),
      (U.1 : Set (CofiniteTopology ℝ)) = {CofiniteTopology.of 0}ᶜ := by
  rintro ⟨U, hU⟩
  have h := U.2
  rw [hU, compl_compl] at h
  obtain ⟨f, hf, hfeq⟩ := isGδ_iff_eq_iInter_nat.1 h
  have hfin : ∀ n, (f n)ᶜ.Finite := fun n => CofiniteTopology.isOpen_iff.1 (hf n)
    ⟨CofiniteTopology.of 0, Set.mem_iInter.1 (hfeq ▸ Set.mem_singleton _) n⟩
  have hc : ({CofiniteTopology.of (0 : ℝ)} : Set (CofiniteTopology ℝ))ᶜ.Countable := by
    rw [hfeq, Set.compl_iInter]; exact Set.countable_iUnion fun n => (hfin n).countable
  have hu := (Set.countable_singleton (CofiniteTopology.of (0 : ℝ))).union hc
  rw [Set.union_compl_self] at hu
  have := Set.countable_univ_iff.1 hu
  have : Countable ℝ := CofiniteTopology.of.injective.countable
  exact Cardinal.not_countable_real Set.countable_univ

/-- The empty set is the least element of `B(ℝ)`: the order is inclusion. -/
theorem empty_le_openFσ (U : OpenFσ ℝ) : (⟨⊥, by simp⟩ : OpenFσ ℝ) ≤ U :=
  (bot_le : (⊥ : Opens ℝ) ≤ U.1)

/-- On the point, `X₀ = pt, X₁ = X₂ = ⋯ = ∅` is not a sequential union (not increasing). -/
theorem not_sequentialUnion_top_then_bot :
    ¬ ∃ V : SequentialUnion Unit, V.toFun = fun n => if n = 0 then ⊤ else ⊥ := by
  rintro ⟨V, hV⟩
  have h := V.monotone (Nat.zero_le 1)
  rw [hV] at h
  exact (h (Opens.mem_top ()) : () ∈ (⊥ : Opens Unit))

/-- On the point, the constant empty sequence is not a sequential union (no exhaustion). -/
theorem not_sequentialUnion_const_bot :
    ¬ ∃ V : SequentialUnion Unit, V.toFun = fun _ => ⊥ := by
  rintro ⟨V, hV⟩
  have h := V.iSup_eq_top
  simp only [hV, iSup_const] at h
  exact (show () ∈ (⊥ : Opens Unit) by rw [h]; exact Opens.mem_top ())

/-- On the empty space, the constant empty sequence is a sequential union. -/
theorem sequentialUnion_empty : ∃ V : SequentialUnion Empty, V.toFun = fun _ => ⊥ :=
  ⟨⟨fun _ => ⊥, monotone_const, SetLike.ext fun x => x.elim⟩, rfl⟩

/-- The exhaustion of `ℝ` by the open intervals `Xₙ = (-n, n)`.
-/
def realBallExhaustion : SequentialUnion ℝ where
  toFun n := ⟨Metric.ball 0 n, Metric.isOpen_ball⟩
  monotone _ _ h := Metric.ball_subset_ball (Nat.cast_le.2 h)
  iSup_eq_top := SetLike.coe_injective <| by
    simp only [Opens.coe_iSup, Opens.coe_top]
    exact Metric.iUnion_ball_nat 0

/-- No stage of `realBallExhaustion` is all of `ℝ`: `n ∉ (-n, n)`. -/
theorem realBallExhaustion_ne_top (n : ℕ) : realBallExhaustion.toFun n ≠ ⊤ := fun h => by
  have : (n : ℝ) ∈ realBallExhaustion.toFun n := h ▸ Opens.mem_top _
  simp [realBallExhaustion] at this

/-- The last vertex of the support of `t` is the `i` with `tᵢ ≠ 0 = tᵢ₊₁ = ⋯ = tₙ`. -/
theorem lastSupport_eq {n : ℕ} (t : _root_.stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1))
    (hi : t.1 i ≠ 0) (hj : ∀ j, i < j → t.1 j = 0) : stdSimplex.lastSupport t = i :=
  le_antisymm (Finset.max'_le _ _ _ fun j hj' =>
      not_lt.1 fun h => (Finset.mem_filter.1 hj').2 (hj j h))
    (Finset.le_max' (Finset.univ.filter fun j => t j ≠ 0) i
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))

/-- The last vertex of the support of the vertex `eᵢ` is `i`. -/
theorem lastSupport_vertex {n : ℕ} (i : Fin (n + 1)) :
    stdSimplex.lastSupport (_root_.stdSimplex.vertex (S := ℝ) i) = i :=
  lastSupport_eq _ i (by simp) fun j hj => by simp [hj.ne']

/-- `Fun_S(A, Y)` is a point when `A` is empty (so `θ(∅, Y)` is a point). -/
theorem overFun_subsingleton_nonempty_of_isEmpty {S : SSet.{0}} (A Y : Over S)
    (hA : ∀ m, IsEmpty (A.left.obj m)) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((overFun A Y).obj n) ∧ Nonempty ((overFun A Y).obj n) := by
  refine ⟨⟨fun g g' => Subtype.ext ?_⟩, ⟨⟨
    { app m := ↾fun x => ((hA m).false x.1).elim
      naturality _ _ _ := by
        ext x
        exact ((hA _).false x.1).elim }, ?_⟩⟩⟩
  · ext m x
    exact ((hA m).false x.1).elim
  · ext m x
    exact ((hA m).false x.1).elim

/-- Evaluating a curried map at a vertex of `J`. -/
theorem curry_comp_isoPathEval {W R : SSet.{0}} (g : coherentIso ⊗ W ⟶ R)
    (x : coherentIso.{0} _⦋0⦌) :
    MonoidalClosed.curry g ≫ isoPathEval R x = lift (const x) (𝟙 W) ≫ g := by
  rw [isoPathEval, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    show lift (const x : W ⟶ coherentIso) (MonoidalClosed.curry g) =
      lift (const x) (𝟙 W) ≫ (coherentIso ◁ MonoidalClosed.curry g) by simp,
    Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

/-- The two vertices of `J` are distinct but isomorphic, so their homotopy fibre product over `J`
has a vertex (the strict fibre product is empty). -/
theorem joyalFiberProduct_walkingIso_nonempty :
    Nonempty ((joyalFiberProduct (const coherentIso.x₀ : Δ[0] ⟶ coherentIso.{0})
      (const coherentIso.x₁ : Δ[0] ⟶ coherentIso.{0})) _⦋0⦌) := by
  let γ : Δ[0] ⟶ (ihom coherentIso).obj coherentIso.{0} := MonoidalClosed.curry (fst _ _)
  refine ⟨yonedaEquiv (pullback.lift (pullback.lift (𝟙 _) γ ?_) (𝟙 _) ?_)⟩
  · rw [curry_comp_isoPathEval, lift_fst, Category.id_comp]
  · rw [pullback.lift_snd_assoc, curry_comp_isoPathEval, lift_fst, Category.id_comp]

/-- The comparison functor of a commuting square has the square's legs as its projections. -/
theorem joyalFiberProduct_lift_proj {P Q R W : SSet.{0}} {p : P ⟶ R} {q : Q ⟶ R} (a : W ⟶ P)
    (b : W ⟶ Q) (w : a ≫ p = b ≫ q) :
    joyalFiberProduct.lift a b w ≫ joyalFiberProduct.fst p q = a ∧
      joyalFiberProduct.lift a b w ≫ joyalFiberProduct.snd p q = b :=
  ⟨(Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst _ _) (pullback.lift_fst _ _ _)).trans
    (pullback.lift_fst _ _ _)), pullback.lift_snd _ _ _⟩

/-- Degenerate case: over the point, the homotopy fibre product is the product,
`P ×ʰ_pt Q ≅ P × Q`, compatibly with the projections. -/
theorem joyalFiberProduct_toUnit_iso (P Q : SSet.{0}) :
    ∃ e : joyalFiberProduct (toUnit P) (toUnit Q) ≅ P ⊗ Q,
      e.hom ≫ fst P Q = joyalFiberProduct.fst _ _ ∧
        e.hom ≫ snd P Q = joyalFiberProduct.snd _ _ := by
  obtain ⟨h1, h2⟩ := joyalFiberProduct_lift_proj (p := toUnit P) (q := toUnit Q) (fst P Q)
    (snd P Q) (toUnit_unique _ _)
  refine ⟨{ hom := lift (joyalFiberProduct.fst _ _) (joyalFiberProduct.snd _ _)
            inv := joyalFiberProduct.lift (fst P Q) (snd P Q) (toUnit_unique _ _)
            hom_inv_id := ?_
            inv_hom_id := ?_ }, lift_fst _ _, lift_snd _ _⟩
  · refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · have := congrArg (lift (joyalFiberProduct.fst (toUnit P) (toUnit Q))
        (joyalFiberProduct.snd (toUnit P) (toUnit Q)) ≫ ·) h1 |>.trans (lift_fst _ _)
      exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (this.trans (congrArg (· ≫ _) (Category.id_comp _).symm)))
    · exact MonoidalClosed.uncurry_injective (toUnit_unique _ _)
    · have := congrArg (lift (joyalFiberProduct.fst (toUnit P) (toUnit Q))
        (joyalFiberProduct.snd (toUnit P) (toUnit Q)) ≫ ·) h2 |>.trans (lift_snd _ _)
      exact (Category.assoc _ _ _).trans (this.trans (Category.id_comp _).symm)
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, h1, Category.id_comp]
    · rw [Category.assoc, lift_snd, h2, Category.id_comp]

end OpenCoverSanity
