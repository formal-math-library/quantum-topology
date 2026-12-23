import Canon.Lemmas.Checks.PointedMorita.ChainFaces
import Canon.Lemmas.Checks.PointedMorita.LineFaces
import Canon.Lemmas.Checks.Proofs.PointedMorita.ParallelHyperplanes

/-!
# Faces of grids with parallel marked hyperplanes

Strictly increasing maps of the line, one for every coordinate, send flag grids of boxes with one
marked hyperplane to grids with two parallel ones, over a monotone map from `[1]` to `[2]`.

## Main results

* `FactorizationHomology.exists_parallelFace`: the functor on grids, with its shapes and boxes.
-/

open CategoryTheory SSet Simplicial TopologicalSpace InfinityCat Opposite Topology
open Checks.PointedMorita

namespace FactorizationHomology

variable {k : ℕ}

/-- Morphisms of families with equal members and the same map of indices are equal. -/
theorem OpenFam.heq_hom {X : Type*} [TopologicalSpace X] {a b : ℕ} {U U' : Fin a → Opens X}
    {V V' : Fin b → Opens X} (hU : U = U') (hV : V = V') {f : (⟨a, U⟩ : OpenFam X) ⟶ ⟨b, V⟩}
    {f' : (⟨a, U'⟩ : OpenFam X) ⟶ ⟨b, V'⟩} (h : f.1 = f'.1) : HEq f f' := by
  subst hU hV
  exact heq_of_eq (Subtype.ext h)

/-- The shape of a 1-morphism has sides only in the first direction. -/
theorem flagIndex_one_of_pos {a : ℕ} (d : Fin a) (hd : 0 < (d : ℕ)) : flagIndex a 1 d = ⦋0⦌ :=
  if_neg (Nat.not_lt.2 hd)

/-- **Faces of grids with parallel marked hyperplanes.**  Let `e` be strictly increasing maps of the
line, one for every coordinate.  In the first direction `e` takes the intervals between the marked
points for one hyperplane to those for two hyperplanes, over `φ`, and in the other directions the
values lie in `(-1, 1)`.  Then `e` sends flag grids with one marked hyperplane to grids with two,
over `φ`.  The boxes of the new grid are the images of the old ones under `Q` if `Q` applies `e` to
the ends of a box. -/
theorem exists_parallelFace (φ : ⦋1⦌ ⟶ ⦋2⦌) {e : Fin (k + 1) → ℝ → ℝ} (he : ∀ d, StrictMono (e d))
    (hφ : ∀ (j : Fin 2) (s : ℝ), (j : ℝ) - 1 < s → s < j →
      ((φ.toOrderHom j : ℕ) : ℝ) - 1 < e 0 s ∧ e 0 s < ((φ.toOrderHom j : ℕ) : ℝ))
    (h₁ : ∀ (d : Fin k) t, -1 < e d.succ t ∧ e d.succ t < 1)
    (Q : Opens (ULift.{0} (Fin (k + 1) → ℝ)) →o Opens (ULift.{0} (Fin (k + 1) → ℝ)))
    (hQ : ∀ U V : Opens (ULift.{0} (Fin (k + 1) → ℝ)),
      Disjoint (U : Set (ULift.{0} (Fin (k + 1) → ℝ))) V →
        Disjoint (Q U : Set (ULift.{0} (Fin (k + 1) → ℝ))) (Q V))
    (hbox : ∀ (lo hi : Fin (k + 1) → ℝ) (U : Opens (ULift.{0} (Fin (k + 1) → ℝ))),
      lo 0 ≠ 0 → hi 0 ≠ 0 → (∀ x, x ∈ U ↔ ∀ d, lo d < x.down d ∧ x.down d < hi d) →
        ∀ x, x ∈ Q U ↔ ∀ d, e d (lo d) < x.down d ∧ x.down d < e d (hi d)) :
    ∃ T : CubeFlagGrid.{0} (k + 1) 1 ⥤ ParallelGrid k,
      nerveMap T ≫ nerveMap Grid.toOver =
          nerveMap FlagGrid.toBase ≫ nerveMap (ofGlobular flagIndex_one_of_pos) ≫
            (NDelta.overFunctor.{0} (k + 1)).map (edgeIndex φ (k + 1)) ∧
        nerveMap T ≫ nerveMap Grid.toFam =
          nerveMap FlagGrid.toFam ≫ nerveMap (OpenFam.mapOpens Q hQ) := by
  have hfirst (r : CubeFlagGrid.{0} (k + 1) 1) (l : Fin (r.base.1.unop.shape 0).len) :
      ∃ i j : Fin 2,
        (globularHom flagIndex_one_of_pos r.base.2 0).toOrderHom l.castSucc = i ∧
        (globularHom flagIndex_one_of_pos r.base.2 0).toOrderHom l.succ = j ∧
        ((i : ℝ) - 1 < r.lo 0 l ∧ r.lo 0 l < i) ∧ (j : ℝ) - 1 < r.hi 0 l ∧ r.hi 0 l < j := by
    obtain ⟨f, hf, h⟩ := r.fits
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h 0 (fun e he => absurd he (Fin.not_lt_zero e)) l
    rw [← hf]
    exact ⟨_, _, rfl, rfl, ⟨h₁, h₂⟩, h₃, h₄⟩
  have hne (j : Fin 2) {s : ℝ} (h₁ : (j : ℝ) - 1 < s) (h₂ : s < j) : s ≠ 0 := by
    rintro rfl
    have h₁ : (j : ℝ) < 1 := by linarith
    have h₁ : (j : ℕ) < 1 := by exact_mod_cast h₁
    have h₂ : 0 < (j : ℕ) := by exact_mod_cast h₂
    omega
  let F := ofGlobular.{0} (flagIndex_one_of_pos (a := k + 1)) ⋙
    (Over.map ((DeltaN.lift.{0} (k + 1)).map (edgeIndex φ (k + 1)))).op
  have hval (d : Fin k) (j : Fin ((chainIndex 2 (k + 1) d.succ).len + 1)) : (j : ℕ) = 0 :=
    Nat.le_zero.1 (Nat.le_of_lt_succ j.is_lt)
  let T : CubeFlagGrid.{0} (k + 1) 1 ⥤ ParallelGrid k :=
    { obj := fun r => ⟨⟨(F.obj r.base).unop, fun d l => e d (r.lo d l), fun d l => e d (r.hi d l)⟩,
        fun d l => by
          cases d using Fin.cases with
          | zero =>
            obtain ⟨i, j, rfl, rfl, h₂, h₃⟩ := hfirst r l
            have h₄ := hφ _ _ h₂.1 h₂.2
            have h₅ := hφ _ _ h₃.1 h₃.2
            exact ⟨h₄.1, h₄.2.trans_eq (if_pos rfl).symm, h₅.1, h₅.2.trans_eq (if_pos rfl).symm,
              he 0 (r.lo_lt_hi 0 l)⟩
          | succ d =>
            rw [parallelLower, parallelLower, parallelUpper, parallelUpper, hval, hval,
              if_neg d.succ_ne_zero, Nat.cast_zero, zero_sub]
            exact ⟨(h₁ d _).1, (h₁ d _).2, (h₁ d _).1, (h₁ d _).2, he _ (r.lo_lt_hi _ l)⟩,
        fun d l l' h => he d (r.hi_lt_lo d l l' h)⟩
      map := fun f => ⟨(F.map f.1).unop, fun d l l' h =>
        ⟨(he d).monotone (f.2 d l l' h).1, (he d).monotone (f.2 d l l' h).2⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have hmem (r : CubeFlagGrid.{0} (k + 1) 1) (i : Fin (FlagGrid.toFam.obj r).card) :
      (Grid.toFam.obj (T.obj r)).mem i = Q ((FlagGrid.toFam.obj r).mem i) := by
    let c := (DeltaN.cellEquiv r.base.1.unop.shape).symm i
    obtain ⟨i, j, -, -, h₂, h₃⟩ := hfirst r (c 0)
    exact Opens.ext (Set.ext fun x => (hbox (fun d => r.lo d (c d)) (fun d => r.hi d (c d)) _
      (hne i h₂.1 h₂.2) (hne j h₃.1 h₃.2) (fun _ => Set.mem_univ_pi) x).symm)
  have hT : T ⋙ Grid.toFam = FlagGrid.toFam ⋙ OpenFam.mapOpens Q hQ :=
    CategoryTheory.Functor.hext (fun r => congrArg (OpenFam.mk _) (funext (hmem r)))
      fun r s _ => OpenFam.heq_hom (funext (hmem r)) (funext (hmem s)) rfl
  exact ⟨T, rfl, congrArg nerveMap hT⟩

end FactorizationHomology
