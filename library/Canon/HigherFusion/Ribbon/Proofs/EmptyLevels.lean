import Canon.HigherFusion.Ribbon.Proofs.ColumnComparisons
import Canon.HigherFusion.Ribbon.Proofs.EndsMotion

/-!
# Levels without gaps

With a single interval in one of the two horizontal directions a family of tangles is empty, so
its words are empty and its classes are identities.  The degenerate vertices of the levels thus
give the units of the two products.

## Main definitions

* `HigherFusion.Ribbon.columnTensorUnit`, `HigherFusion.Ribbon.columnStackUnit`: the units at
  vertices.

## Main results

* `HigherFusion.Ribbon.M_eq_empty_of_level_zero`.
* `HigherFusion.Ribbon.IsPlaceHom.eqToHom_comp_of_empty`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherCat

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {k k' : Fin 3 → ℕ} {l m n : ℕ}

/-- With one interval in a horizontal direction there are no points. -/
theorem M_eq_empty_of_level_zero (σ : OrientedTangSimplex k l) {i : Fin 3} (hi : i ≠ 2)
    (hk : k i = 0) : σ.M = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨h1, h2⟩ := σ.subset_box _ hx i
  have e : (Fin.last (k i)) = 0 := Fin.ext (by simp [hk])
  rw [e] at h2
  exact not_mem_slab_of_ne_two σ.toPBordSimplex hi hx 0 ⟨h1.le, h2.le⟩

/-- A selection from an empty family is empty. -/
theorem M_reindex_eq_empty {σ : OrientedTangSimplex k l}
    (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) (h : σ.M = ∅) : (σ.reindex g).M = ∅ :=
  subset_empty_iff.1 fun _ hx => h.subset hx.1

/-- The configurations of an empty family have no points. -/
theorem IsEndOf.eq_zero_of_empty {σ : OrientedTangSimplex k l} (hσ : σ.M = ∅)
    {D : PathChart l} {p : ℝ × ℝ} {P : PointConfig m} (hP : IsEndOf σ D p P) : m = 0 := by
  by_contra hm
  have hy := (hP.1 (P.above ⟨0, Nat.pos_of_ne_zero hm⟩ (1 / 2), 0)
    (by simp [PointConfig.above, ← toBox_snd_snd]; norm_num)).2
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, by simp [PointConfig.above, ← toBox_snd_snd]⟩
  exact hσ.subset hy.1

/-- No points have the empty word. -/
theorem Straightening.word_eq_nil {P : PointConfig m} (S : Straightening P) (hm : m = 0) :
    S.word = [] := by
  subst hm
  simp [Straightening.word]

/-- Without points and curves the class is that of no strands. -/
theorem IsEndsClass.heq_strands_of_empty {P : PointConfig m} {Q : PointConfig n}
    {M : Set (EuclideanThree × ℝ)} {v ν : EuclideanThree × ℝ → EuclideanThree}
    {S : Straightening P} {T : Straightening Q} {u : ℝ} {f : FramedHom S.word T.word}
    (hf : IsEndsClass M v ν S T u f) (hm : m = 0) (hn : n = 0) (hM : M = ∅) :
    HEq f (FramedHom.strands ([] : List Bool)) := by
  subst hm hn
  obtain rfl : P = Q := by
    cases P
    cases Q
    congr <;> exact funext fun i => i.elim0
  have h := IsEndsClass.eq_strands_of_deformation (Θ := S.moves) (S₀ := S) (S₁ := T)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    hf ⟨fun y _ => ⟨fun hy => (hM.subset hy).elim, fun ⟨i, _⟩ => i.elim0⟩,
      fun _ hy => (hM.subset hy).elim⟩
  exact h.trans (congr_arg_heq FramedHom.strands (S.word_eq_nil rfl))

variable {a b c : SimplexCategory}

/-- The word of an empty vertex is empty. -/
theorem endWord_eq_unit {x : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0} (hx : x.M = ∅) :
    𝟙_ TangleB.FT = endWord x :=
  ((endData x).straightening.word_eq_nil ((endData x).hasConfig.eq_zero_of_empty hx)).symm

/-- The classes of an empty family are identities. -/
theorem IsPlaceHom.eqToHom_comp_of_empty {σ : OrientedTangSimplex (columnLevel a b c) l}
    (hσ : σ.M = ∅) {v w : Fin (l + 1)} {i j : Fin (c.len + 1)}
    {x y : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0} {f : endWord x ⟶ endWord y}
    (hf : IsPlaceHom σ v w i j x y f) (hx : x.M = ∅) (hy : y.M = ∅) :
    eqToHom (endWord_eq_unit hx) ≫ f = eqToHom (endWord_eq_unit hy) := by
  have h := hf.2.2.2.2.heq_strands_of_empty ((endData x).hasConfig.eq_zero_of_empty hx)
    ((endData y).hasConfig.eq_zero_of_empty hy)
    (eq_empty_of_forall_notMem fun _ hz => hσ.subset hz.1)
  have key : ∀ {A B : TangleB.FT} (ha : 𝟙_ TangleB.FT = A) (hb : 𝟙_ TangleB.FT = B) (g : A ⟶ B),
      HEq g (𝟙 (𝟙_ TangleB.FT)) → eqToHom ha ≫ g = eqToHom hb := by
    rintro _ _ rfl rfl g hg
    rw [eqToHom_refl, Category.id_comp]
    exact eq_of_heq hg
  exact key _ _ f h

/-- The degenerate vertices in the first direction have no points. -/
theorem M_tensorDegen (x : OrientedTangSimplex (columnLevel ⦋0⦌ ⦋1⦌ ⦋0⦌) 0) :
    (tensorDegen x).M = ∅ :=
  M_reindex_eq_empty _ (M_eq_empty_of_level_zero x (i := 0) (by decide) rfl)

/-- The degenerate vertices in the second direction have no points. -/
theorem M_stackDegen (x : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋0⦌ ⦋0⦌) 0) :
    (stackDegen x).M = ∅ :=
  M_reindex_eq_empty _ (M_eq_empty_of_level_zero x (i := 1) (by decide) rfl)

/-- **The unit of the tensor product** at vertices: the empty word. -/
def columnTensorUnit : VertexUnit tensorData :=
  tensorUnitOfPlaces (fun x => eqToIso (endWord_eq_unit (M_tensorDegen x)))
    fun σ _ _ _ _ _ _ _ _ _ hf => hf.eqToHom_comp_of_empty
      (M_reindex_eq_empty _ (M_eq_empty_of_level_zero σ (i := 0) (by decide) rfl))
      (M_tensorDegen _) (M_tensorDegen _)

/-- **The unit of stacking** at vertices: the empty word. -/
def columnStackUnit : VertexUnit stackData :=
  stackUnitOfPlaces (fun x => eqToIso (endWord_eq_unit (M_stackDegen x)))
    fun σ _ _ _ _ _ _ _ _ _ hf => hf.eqToHom_comp_of_empty
      (M_reindex_eq_empty _ (M_eq_empty_of_level_zero σ (i := 1) (by decide) rfl))
      (M_stackDegen _) (M_stackDegen _)

end HigherFusion.Ribbon

end
