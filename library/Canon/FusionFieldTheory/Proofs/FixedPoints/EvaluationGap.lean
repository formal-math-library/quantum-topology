/-
Fillers along maps of families of objects.
-/
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.FusionFieldTheory.Proofs.FixedPoints.GapFillers
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Wedge
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex

/-!
# Maps of families over connected parameters

Let every vertex of `D` be joined to `v`, and let a map of spaces of families over `D` be induced
by a map `ω : O ⟶ O'` whose homotopy fibres fill the boundaries of dimension at least `N + 2`.
Between spaces which evaluation at `v` identifies with the objects, boundaries of dimension at
least `N` in a homotopy fibre product over the families fill as soon as their images fill.

## Main results

* `FusionFieldTheory.isPullback_evalVertex`: evaluation at the only vertex of the base vertex.
* `FusionFieldTheory.exists_filler_hoPullback_of_families`: **the fillers.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra HigherCat MonoidalClosed

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {D : SSet.{0}} (v : D _⦋0⦌)

/-- The base vertex, as a vertex of the subcomplex of its degeneracies. -/
abbrev basePoint : (vertexSubcomplex v : SSet.{0}) _⦋0⦌ := ⟨v, map_const_zero_self v⟩

/-- Evaluation at the only vertex identifies the families over it with the simplices. -/
theorem isIso_evalVertex_basePoint (S : SSet.{0}) :
    IsIso (Canon.evalVertex (basePoint v) S) := by
  refine ⟨Canon.constantFamilyMaps _ S, ?_, Canon.constantFamilyMaps_evalVertex _ S⟩
  refine uncurry_injective ?_
  rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_id_eq_ev, Canon.evalVertex,
    ← Category.assoc]
  have : snd (vertexSubcomplex v : SSet.{0})
      ((ihom (vertexSubcomplex v : SSet.{0})).obj S) ≫
      lift (SSet.const (basePoint v)) (𝟙 _) = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    ext n z
    exact Subtype.ext z.1.2
  rw [this, Category.id_comp]

/-- Evaluation at `v` factors through the restriction to its subcomplex. -/
theorem pre_evalVertex_basePoint (S : SSet.{0}) :
    (MonoidalClosed.pre (vertexSubcomplex v).ι).app S ≫ Canon.evalVertex (basePoint v) S =
      Canon.evalVertex v S :=
  Canon.pre_evalVertex _ _ _

/-- The fibre product of restriction to `v` is that of evaluation at `v`. -/
theorem isPullback_evalVertex {E B : SSet.{0}} (q : E ⟶ B) :
    IsPullback (restrictSquare (vertexSubcomplex v) q).snd
      ((restrictSquare (vertexSubcomplex v) q).fst ≫ Canon.evalVertex (basePoint v) E)
      (Canon.evalVertex v B) q := by
  let eE := @asIso _ _ _ _ (Canon.evalVertex (basePoint v) E) (isIso_evalVertex_basePoint v E)
  let eB := @asIso _ _ _ _ (Canon.evalVertex (basePoint v) B) (isIso_evalVertex_basePoint v B)
  exact (restrictSquare (vertexSubcomplex v) q).isPullback.flip.of_iso (Iso.refl _) (Iso.refl _)
    eE eB (by simp) (by simp [eE])
    ((pre_evalVertex_basePoint v B).trans (Category.id_comp _).symm)
    (Canon.ihom_map_evalVertex q (basePoint v))

variable {O O' T T' R₀ R₀' B B' : SSet.{0}} {N m : ℕ}

/-- **Fillers along a map of families.** A boundary of dimension at least `N` in a homotopy fibre
product over families fills over a simplex of the other factor as soon as its image fills, when
evaluation at `v` makes the theories those of the objects and the homotopy fibres of the map of
objects fill the boundaries of dimension at least `N + 2`. -/
theorem exists_filler_hoPullback_of_families [SSet.KanComplex O] [SSet.KanComplex O']
    [SSet.KanComplex T] [SSet.KanComplex T'] [SSet.KanComplex R₀] [SSet.KanComplex B] (ω : O ⟶ O')
    (hω : LiftsFrom (hoPullback.snd ω (𝟙 O')) (N + 2))
    (hv : ∀ x : D _⦋0⦌, ∃ e : D _⦋1⦌, D.δ 1 e = v ∧ D.δ 0 e = x)
    {f₀ : T ⟶ R₀} {f₀' : T' ⟶ R₀'} {k : R₀ ⟶ (ihom D).obj O} {k' : R₀' ⟶ (ihom D).obj O'}
    {a : T ⟶ T'} {b₀ : R₀ ⟶ R₀'} (hk : HigherCat.IsWeakEquivalence k)
    (w₀ : f₀ ≫ b₀ = a ≫ f₀') (wk : k ≫ (ihom D).map ω = b₀ ≫ k')
    (hf : HigherCat.IsWeakEquivalence (f₀ ≫ k ≫ Canon.evalVertex v O))
    (hf' : HigherCat.IsWeakEquivalence (f₀' ≫ k' ≫ Canon.evalVertex v O'))
    (hm : N ≤ m) {φ : B ⟶ R₀} {φ' : B' ⟶ R₀'} {Q : B ⟶ B'} (wφ : φ ≫ b₀ = Q ≫ φ')
    (c : (∂Δ[m] : SSet.{0}) ⟶ hoPullback f₀ φ) (g : Δ[m] ⟶ B)
    (hc : c ≫ hoPullback.snd f₀ φ = ∂Δ[m].ι ≫ g) (σ : Δ[m] ⟶ hoPullback f₀' φ')
    (hσ : ∂Δ[m].ι ≫ σ = c ≫ hoPullback.map a Q b₀ w₀ wφ)
    (hσg : σ ≫ hoPullback.snd f₀' φ' = g ≫ Q) :
    ∃ τ : Δ[m] ⟶ hoPullback f₀ φ, ∂Δ[m].ι ≫ τ = c ∧ τ ≫ hoPullback.snd f₀ φ = g := by
  let P := hoPullback ω (𝟙 O')
  let q : P ⟶ O' := hoPullback.snd ω (𝟙 O')
  let l : O ⟶ P := hoPullback.lift (a := 𝟙 O) (b := ω) (f := ω) (g := 𝟙 O') (by simp)
  have : SSet.KanComplex P := kanComplex_hoPullback _ _
  have : Fibration q := fibration_hoPullback_snd _ _
  have hl : HigherCat.IsWeakEquivalence l := isWeakEquivalence_hoPullback_lift_id ω
  have hlq : l ≫ q = ω := hoPullback.lift_snd _
  have hl' : HigherCat.IsWeakEquivalence ((ihom D).map l) := (Bridge.isWeakEquivalence_iff _).1
    (CobordismLow.Local.isWeakEquivalence_ihom_map D ((Bridge.isWeakEquivalence_iff _).2 hl))
  let sq := restrictSquare (vertexSubcomplex v) q
  have wk' : (k ≫ (ihom D).map l) ≫ (ihom D).map q = b₀ ≫ k' := by
    rw [Category.assoc, ← Functor.map_comp, hlq, wk]
  refine exists_filler_hoPullback_of_gap_of_isWeakEquivalence (hk.comp hl') w₀ wk' ?_ hm wφ
    c g hc σ hσ hσg
  let lam : (ihom D).obj P ⟶ sq.pt := restrictFib (vertexSubcomplex v) q
  have : Fibration lam := fibration_restrictFib _ q
  have hlam : LiftsFrom (restrictFib (vertexSubcomplex v) q) (N + 1) :=
    LiftsFrom.restrictFib_vertex v hv hω
  refine liftsFrom_hoPullback_snd_gap _ (g' := Canon.evalVertex v O') (d := q)
    (g := Canon.evalVertex v P) (isPullback_evalVertex v q)
    (lam := lam) sq.π_snd ?_ hlam ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Canon.evalVertex (basePoint v) P) sq.π_fst).trans
        (pre_evalVertex_basePoint v P))
  · rw [Category.assoc, Category.assoc, Canon.ihom_map_evalVertex, ← Category.assoc k,
      ← Category.assoc]
    exact hf.comp hl
  · rw [Category.assoc]
    exact hf'

end FusionFieldTheory
