import Canon.Lemmas.ComplementaryLemmas.TwoCategory.Corner
import Canon.Lemmas.ComplementaryLemmas.TwoCategory.GridSquares

/-!
# The sides and the 2-morphism of a square

A square in an (∞,2)-category has an upper, a right, a left and a lower side, and a 2-morphism from
the composite of the first two to the composite of the last two.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.TwoCategory

/-- The 1-morphism `h` is a composite of `f` and then `g`. -/
def IsComposite (R : SimplicialObject SSet.{u}) (f g h : (R _⦋1⦌) _⦋0⦌) : Prop :=
  ∃ σ : (R _⦋2⦌) _⦋0⦌,
    (R.δ 2).app _ σ = f ∧ (R.δ 0).app _ σ = g ∧ (R.δ 1).app _ σ = h

/-- There is a 2-morphism from `f` to `g`. -/
def HasCell (R : SimplicialObject SSet.{u}) (f g : (R _⦋1⦌) _⦋0⦌) : Prop :=
  ∃ e : (R _⦋1⦌) _⦋1⦌, (R _⦋1⦌).δ 1 e = f ∧ (R _⦋1⦌).δ 0 e = g

variable {R : SimplicialObject SSet.{u}} {m n p : SimplexCategory}

/-- The square that two monotone maps cut out of a square. -/
noncomputable def subsquare {m' n' : SimplexCategory}
    (τ : ((squares.obj R).obj (op m, op n)) _⦋0⦌) (α : m' ⟶ m) (β : n' ⟶ n) :
    ((squares.obj R).obj (op m', op n')) _⦋0⦌ :=
  ((squares.obj R).map (X := (op m, op n)) (Y := (op m', op n')) (α.op, β.op)).app (op ⦋0⦌) τ

theorem squareValue_subsquare {m' n' : SimplexCategory}
    (τ : ((squares.obj R).obj (op m, op n)) _⦋0⦌) (α : m' ⟶ m) (β : n' ⟶ n)
    (s : GraySimplex m' n' p ⦋0⦌) :
    (squareValue R s).app (op ⦋0⦌) (subsquare τ α β) =
      (squareValue R (s.map α β)).app (op ⦋0⦌) τ := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (map_squareValue R α β s) (op ⦋0⦌)) τ
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact h

theorem map_squareValue_apply (τ : ((squares.obj R).obj (op m, op n)) _⦋0⦌)
    (s : GraySimplex m n p ⦋0⦌) {p' : SimplexCategory} (θ : p' ⟶ p) :
    (R.map θ.op).app (op ⦋0⦌) ((squareValue R s).app (op ⦋0⦌) τ) =
      (squareValue R (s.restrict θ)).app (op ⦋0⦌) τ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (squareValue_map R s θ) (op ⦋0⦌)) τ

theorem GraySimplex.reindex_const (s : GraySimplex m n p ⦋0⦌) :
    s.reindex (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = s :=
  GraySimplex.ext rfl rfl (funext fun _ => congrArg s.height (Subsingleton.elim (α := Fin 1) _ _))

/-- The values of a square on 2-morphisms. -/
theorem hasCell_squareValue (τ : ((squares.obj R).obj (op m, op n)) _⦋0⦌)
    (s : GraySimplex m n ⦋1⦌ ⦋1⦌) :
    HasCell R ((squareValue R (s.reindex (SimplexCategory.δ 1))).app (op ⦋0⦌) τ)
      ((squareValue R (s.reindex (SimplexCategory.δ 0))).app (op ⦋0⦌) τ) := by
  let A := gray.obj (m, n)
  have key (i : Fin 2) : (R _⦋1⦌).δ i ((innerValue A R (op ⦋1⦌)).app (op ⦋1⦌)
      (⟨s⟩, (SimplicialObject.strictMaps A R).σ 0 τ.1)) =
        (squareValue R (s.reindex (SimplexCategory.δ i))).app (op ⦋0⦌) τ := by
    have h₁ : (SimplicialObject.strictMaps A R).δ i
        ((SimplicialObject.strictMaps A R).σ 0 τ.1) = τ.1 := by
      fin_cases i
      · exact ConcreteCategory.congr_hom
          ((SimplicialObject.strictMaps A R).δ_comp_σ_self (i := (0 : Fin 1))) τ.1
      · exact ConcreteCategory.congr_hom
          ((SimplicialObject.strictMaps A R).δ_comp_σ_succ (i := (0 : Fin 1))) τ.1
    refine (ConcreteCategory.congr_hom ((innerValue A R (op ⦋1⦌)).naturality
      (SimplexCategory.δ i).op) ((⟨s⟩, (SimplicialObject.strictMaps A R).σ 0 τ.1) :
        ((A.obj (op ⦋1⦌)).obj (op ⦋1⦌)) × _)).symm.trans ?_
    refine (congrArg (fun t => (innerValue A R (op ⦋1⦌)).app (op ⦋0⦌)
      ((⟨s.reindex (SimplexCategory.δ i)⟩ : (A.obj (op ⦋1⦌)).obj (op ⦋0⦌)), t)) h₁).trans ?_
    exact congrArg (fun t => (innerValue A R (op ⦋1⦌)).app (op ⦋0⦌)
      ((⟨t⟩ : (A.obj (op ⦋1⦌)).obj (op ⦋0⦌)), τ.1)) (GraySimplex.reindex_const _).symm
  exact ⟨_, key 1, key 0⟩

/-- A square has four sides and a 2-morphism from the composite of the upper and the right side to
the composite of the left and the lower side. -/
theorem exists_hasCell (τ : ((squares.obj R).obj (op ⦋1⦌, op ⦋1⦌)) _⦋0⦌) :
    ∃ h h' : (R _⦋1⦌) _⦋0⦌,
      IsComposite R
        ((squareValue R ((GraySimplex.chain ⦋0⦌ ⦋1⦌).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _))).app (op ⦋0⦌) τ)
        ((squareValue R ((GraySimplex.vertical ⦋1⦌ ⦋0⦌ 1 0).map (𝟙 _)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).app (op ⦋0⦌) τ) h ∧
      IsComposite R
        ((squareValue R ((GraySimplex.vertical ⦋1⦌ ⦋0⦌ 1 0).map (𝟙 _)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌) τ)
        ((squareValue R ((GraySimplex.chain ⦋0⦌ ⦋1⦌).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _))).app (op ⦋0⦌) τ) h' ∧
      HasCell R h h' := by
  have h := hasCell_squareValue τ GraySimplex.corner
  rw [GraySimplex.corner_reindex_one, GraySimplex.corner_reindex_zero] at h
  refine ⟨_, _, ⟨(squareValue R GraySimplex.rightDown).app (op ⦋0⦌) τ, ?_, ?_,
    map_squareValue_apply τ _ _⟩, ⟨(squareValue R GraySimplex.downRight).app (op ⦋0⦌) τ, ?_, ?_,
    map_squareValue_apply τ _ _⟩, h⟩
  · rw [← GraySimplex.rightDown_restrict_two]
    exact map_squareValue_apply τ _ _
  · rw [← GraySimplex.rightDown_restrict_zero]
    exact map_squareValue_apply τ _ _
  · rw [← GraySimplex.downRight_restrict_two]
    exact map_squareValue_apply τ _ _
  · rw [← GraySimplex.downRight_restrict_zero]
    exact map_squareValue_apply τ _ _

end ComplementaryLemmas.TwoCategory
