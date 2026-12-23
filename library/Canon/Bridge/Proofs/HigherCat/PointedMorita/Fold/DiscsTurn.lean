import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsRows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsDiagonal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsMix
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsRestrict

/-!
# Grids turned by a right angle

The grids and the grids turned by a right angle each share with the diagonal configurations a
convex rule, that of thirds with one third. So an algebra over little discs in the plane reads
along turned grids as the iterated algebra to which it restricts.

## Main definitions

* `Canon.LittleDiscs.mirrorFor`, `Canon.LittleDiscs.gridTurn`

## Main results

* `Canon.DiscAlgebra.isEquivalentTo_of_restrictsTo_turn`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace LittleDiscs

/-- The reflection of the first coordinate for the direction `0`, and the identity for `1`. -/
noncomputable def mirrorFor (d : Fin 2) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i ↦
    if d = 0 ∧ i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem mirrorFor_apply (d i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    mirrorFor d v i = if d = 0 ∧ i = 0 then -v i else v i := by
  show (if d = 0 ∧ i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (v i) = _
  split_ifs <;> rfl

/-- The isometry under which configurations turn to grids in the rule of thirds of a direction. -/
noncomputable def gridTurn (d : Fin 2) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (mirrorFor d).trans (coordSwap d).symm

theorem gridTurn_trans_coordSwap (d : Fin 2) : (gridTurn d).trans (coordSwap d) = mirrorFor d :=
  LinearIsometryEquiv.ext fun v ↦ (coordSwap d).apply_symm_apply (mirrorFor d v)

theorem gridTurn_one : gridTurn 1 = LinearIsometryEquiv.refl ℝ _ :=
  LinearIsometryEquiv.ext fun v ↦ (coordSwap 1).injective (by
    rw [show coordSwap 1 (gridTurn 1 v) = mirrorFor 1 v from
      (coordSwap 1).apply_symm_apply (mirrorFor 1 v)]
    ext i
    rw [mirrorFor_apply, if_neg (by simp)]
    match i with
    | 0 => exact (coordSwap_apply_zero 1 v).symm
    | 1 => exact (coordSwap_apply_one 1 v).symm)

/-- All rows of the pairs of simplices in the lower third. -/
def lowerCut (d : Fin 2) : RowCut (𝟭 (MultiSimplex 2)ᵒᵖ) d where
  middle a := (a.unop d).len
  le_middle := fun {_ _} _ {i} {_} _ _ ↦ i.isLt.le
  middle_le := fun {_ _} _ {_} {j} _ h ↦ absurd h (not_le.2 j.isLt)

theorem third_lowerCut (d : Fin 2) (a : (MultiSimplex 2)ᵒᵖ)
    (β : Fin ((lowerCut d).functor.obj a).card) : ((lowerCut d).functor.obj a).third β = 0 :=
  if_pos (finPiFinEquiv.symm β d).isLt

/-- The rule of thirds with one third, in a direction. -/
noncomputable def turnRule (d : Fin 2) : DiscRule 2 (SegalGamma.ofSimplices 2) :=
  (ThirdsGrid.thirds.move (mirrorFor d)).comap (lowerCut d).functor
    (eqToIso (lowerCut d).functor_comp_cells.symm)

theorem turnRule_allowed {d : Fin 2} {a b : (MultiSimplex 2)ᵒᵖ} {f : a ⟶ b}
    {φ : RectilinearFamily 2 ((SegalGamma.ofSimplices 2).obj a)
      ((SegalGamma.ofSimplices 2).obj b) 0}
    (h : ThirdsGrid.IsThirds ((lowerCut d).functor.map f) (φ.moveCentre (mirrorFor d))) :
    (turnRule d).Allowed f φ := by
  show ThirdsGrid.IsThirds _ ((φ.relabel _ _).moveCentre (mirrorFor d))
  simp only [eqToIso.hom, eqToHom_app, Iso.app, eqToIso.inv]
  erw [RectilinearFamily.relabel_refl]
  exact h

/-- Turned grids obey the rule of thirds with one third. -/
theorem turnRule_allowed_of_isGrid {d : Fin 2} {a b : (MultiSimplex 2)ᵒᵖ} {f : a ⟶ b}
    {φ : RectilinearFamily 2 ((SegalGamma.ofSimplices 2).obj a)
      ((SegalGamma.ofSimplices 2).obj b) 0} (h : (φ.moveCentre (gridTurn d)).IsGrid f) :
    (turnRule d).Allowed f φ := by
  have h' : ThirdsGrid.IsThirds ((lowerCut d).functor.map f)
      ((φ.moveCentre (gridTurn d)).moveCentre (coordSwap d)) :=
    (lowerCut d).isThirds_moveCentre_of_isGrid f h
  have e : (φ.moveCentre (gridTurn d)).moveCentre (coordSwap d) = φ.moveCentre (mirrorFor d) := by
    rw [RectilinearFamily.moveCentre_moveCentre, gridTurn_trans_coordSwap]
  exact turnRule_allowed
    ((congrArg (ThirdsGrid.IsThirds ((lowerCut d).functor.map f)) e).mp h')

/-- A diagonal configuration obeys the rules of thirds with one third in both directions. -/
theorem exists_turnRule_mem (d : Fin 2) {a b : (MultiSimplex 2)ᵒᵖ} (f : a ⟶ b) :
    ∃ φ, (turnRule 1).Allowed f φ ∧ (turnRule d).Allowed f φ := by
  let m := (a.unop 0).len + (a.unop 1).len
  let δ : ℝ := 1 / (4 * ((m : ℝ) + 2))
  have hδ : 0 < δ := by positivity
  let β₀ : Fin ((SegalGamma.ofSimplices 2).obj a).card → ℕ := fun β ↦ finPiFinEquiv.symm β 0
  let β₁ : Fin ((SegalGamma.ofSimplices 2).obj a).card → ℕ := fun β ↦ finPiFinEquiv.symm β 1
  have hm : ∀ β, β₀ β + β₁ β + 1 ≤ m + 1 := fun β ↦ by
    have := (finPiFinEquiv.symm β 0).isLt
    have := (finPiFinEquiv.symm β 1).isLt
    simp only [β₀, β₁, m]
    omega
  let c : Fin ((SegalGamma.ofSimplices 2).obj a).card → EuclideanSpace ℝ (Fin 2) := fun β ↦
    WithLp.toLp 2 ![δ * ((β₀ β : ℝ) - β₁ β), δ * ((β₀ β : ℝ) + β₁ β - ((m + 1 : ℕ) : ℝ))]
  have key : ∀ e : Fin 2, ThirdsGrid.Rules ((lowerCut e).functor.map f)
      (fun β ↦ mirrorFor e (c β)) (δ / 4) := fun e ↦ by
    refine ThirdsGrid.rules_of_diagonal _ (fun β ↦ ((lowerCut e).functor.obj a).y β) (δ := δ)
      (N := m + 1) (by positivity) (by linarith) (fun β ↦ ?_) (fun _ _ _ _ h ↦ h)
      (fun q q' h ↦ absurd h (by rw [third_lowerCut]; omega)) (fun _ _ _ _ h ↦ h)
      (fun q q' h ↦ absurd h (by rw [third_lowerCut]; omega)) _ (fun β ↦ ?_) (fun β _ ↦ ?_)
      (fun q h ↦ absurd h (by rw [third_lowerCut]; omega))
      (fun q h ↦ absurd h (by rw [third_lowerCut]; omega))
    · show (finPiFinEquiv.symm β e.rev : ℕ) + _ + 1 ≤ _
      have := hm β
      match e with
      | 0 => exact (show β₁ β + β₀ β + 1 ≤ m + 1 by omega)
      | 1 => exact this
    · rw [mirrorFor_apply]
      match e with
      | 0 =>
        rw [if_pos ⟨rfl, rfl⟩]
        show -(δ * ((β₀ β : ℝ) - β₁ β)) = δ * ((β₁ β : ℝ) - β₀ β)
        ring
      | 1 => exact if_neg (fun h ↦ absurd h.1 (by decide))
    · rw [mirrorFor_apply, if_neg (fun h ↦ absurd h.2 (by decide))]
      match e with
      | 0 =>
        show δ * ((β₀ β : ℝ) + β₁ β - ((m + 1 : ℕ) : ℝ)) =
          δ * ((β₁ β : ℝ) + β₀ β - ((m + 1 : ℕ) : ℝ))
        ring
      | 1 => rfl
  obtain ⟨φ, hφ, e⟩ := RectilinearFamily.exists_ofValues ((SegalGamma.ofSimplices 2).map f) c
    (r := δ / 4) (by positivity) (fun β _ ↦ by
      have h : (β₀ β : ℝ) + β₁ β + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm β
      have h₁ : δ * (4 * ((m : ℝ) + 2)) = 1 := one_div_mul_cancel (by positivity)
      have h₂ : (0 : ℝ) ≤ (β₀ β : ℝ) := Nat.cast_nonneg _
      have h₃ : (0 : ℝ) ≤ (β₁ β : ℝ) := Nat.cast_nonneg _
      push_cast at h
      refine (add_le_add_left SmallGrid.norm_le_sum _).trans ?_
      simp only [Fin.sum_univ_two, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      push_cast
      have a₀ : |δ * ((β₀ β : ℝ) - β₁ β)| ≤ δ * ((m : ℝ) + 1) := by
        rw [abs_le]; constructor <;> nlinarith
      have a₁ : |δ * ((β₀ β : ℝ) + β₁ β - ((m : ℝ) + 1))| ≤ δ * ((m : ℝ) + 1) := by
        rw [abs_le]; constructor <;> nlinarith
      nlinarith)
    (fun β β' hne h e ↦ by
      obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 h
      rcases (key 1).two_mul_le_abs hne hγ (e.symm.trans hγ) with h₀ | h₁
      all_goals simp only [PiLp.sub_apply, mirrorFor_apply, one_ne_zero, false_and, if_false] at *
      · exact ⟨0, (le_abs'.1 h₀).imp (fun h ↦ by linarith) (fun h ↦ by linarith)⟩
      · exact ⟨1, (le_abs'.1 h₁).imp (fun h ↦ by linarith) (fun h ↦ by linarith)⟩)
  have mem : ∀ e' : Fin 2, (turnRule e').Allowed f φ := fun e' ↦ by
    refine turnRule_allowed ⟨hφ, fun s ↦ ⟨δ / 4, fun q hq ↦ (e q s hq).2, ?_⟩⟩
    exact (key e').congr fun q t hq ↦
      congrArg (mirrorFor e') (e q s (ne_of_eq_of_ne hq (Option.some_ne_none t))).1
  exact ⟨φ, mem 1, mem d⟩

end LittleDiscs

namespace DiscAlgebra

open LittleDiscs

variable {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra 2 S)
  {A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))}

/-- **An algebra over little discs reads along turned grids as the iterated algebra to which it
restricts.** -/
theorem isEquivalentTo_of_restrictsTo_turn (d : Fin 2) {K : SSet.{0}}
    {b : K ⟶ CategoryTheory.nerve (MultiSimplex 2)ᵒᵖ}
    (s : K ⟶ (((DiscRule.grid 2).move (gridTurn d)).part : SSet.{0}))
    (hs : s ≫ ((DiscRule.grid 2).move (gridTurn d)).partBase = b)
    (a : NerveSection (b ≫ nerveMap (SegalGamma.ofSimplices 2)) S.diagram)
    (ha : ∀ {m : SimplexCategoryᵒᵖ} (x : K.obj m),
      a.app x ≍ D.toSection.app ((s ≫ ((DiscRule.grid 2).move (gridTurn d)).partDiscs).app m x))
    (hA : D.RestrictsTo A) :
    a.IsEquivalentTo fun {m} x ↦
      (S.diagram.map (SegalGamma.oneSmash _)).app m (A.1.app (m := m) (b.app m x)) := by
  let R := (turnRule 1).inter (turnRule d) fun f ↦ exists_turnRule_mem d f
  obtain ⟨sx, hsx⟩ := R.exists_lift b
  obtain ⟨ax, hax⟩ := D.exists_ruleSection b sx hsx
  obtain ⟨s₀, hs₀⟩ := (DiscRule.grid 2).exists_lift b
  obtain ⟨a₀, ha₀⟩ := D.exists_ruleSection b s₀ hs₀
  let i₁ := (turnRule d).partMap R (𝟭 _) (fun _ ↦ rfl) fun f φ ψ e h ↦ by
    obtain rfl := eq_of_heq e
    exact h.2
  let i₂ := (turnRule 1).partMap R (𝟭 _) (fun _ ↦ rfl) fun f φ ψ e h ↦ by
    obtain rfl := eq_of_heq e
    exact h.1
  let j₁ := (turnRule d).partMap ((DiscRule.grid 2).move (gridTurn d)) (𝟭 _) (fun _ ↦ rfl)
    fun f φ ψ e h ↦ by
      obtain rfl := eq_of_heq e
      exact turnRule_allowed_of_isGrid h
  let j₂ := (turnRule 1).partMap (DiscRule.grid 2) (𝟭 _) (fun _ ↦ rfl)
    fun f φ ψ e h ↦ by
      obtain rfl := eq_of_heq e
      refine turnRule_allowed_of_isGrid ?_
      rw [gridTurn_one]
      exact h
  refine NerveSection.IsEquivalentTo.trans S.isQuasicategory (t := ax) ?_
    (NerveSection.IsEquivalentTo.trans S.isQuasicategory (t := a₀) ?_
      (D.isEquivalentTo_of_restrictsTo_grid s₀ hs₀ a₀ ha₀ hA))
  · exact D.isEquivalentTo_of_lifts (R := turnRule d) (b := b) (s ≫ j₁) (sx ≫ i₁) hs hsx
      a ax ha hax
  · exact D.isEquivalentTo_of_lifts (R := turnRule 1) (b := b) (sx ≫ i₂) (s₀ ≫ j₂) hsx hs₀
      ax a₀ hax ha₀

end DiscAlgebra

end Canon
