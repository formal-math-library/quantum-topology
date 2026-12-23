import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.Lemmas.Topology.OnePointRatio
import Canon.Lemmas.Topology.SmashClass
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-!
# The mapping cone of a morphism of spectra

For a morphism `f : X → Y` of spectra with symmetries, the mapping cone `C(f)` is formed
levelwise: its level `n` is the reduced mapping cone `([0, 1] ∧ Xₙ) ∪_f Yₙ` of `fₙ`. It comes
with the inclusion `i : Y → C(f)` and the projection `p : C(f) → S¹ ∧ X` to the levelwise
suspension of `X`.

The spectra are those of `MatrixGroupSpectrum ℝ G`, for a family `G` of monoids of matrices:
the permutation matrices give the symmetric spectra and the trivial monoids the sequential
spectra.

## Main definitions

* `MatrixGroupSpectrum.suspension X`: the levelwise suspension `S¹ ∧ X`.
* `MatrixGroupSpectrum.cone f`: the spectrum `C(f)`.
* `MatrixGroupSpectrum.mappingCone f`: the spectrum `C(f)` with the morphisms `i` and `p`.
-/

open CategoryTheory OnePoint

universe u

namespace MatrixGroupSpectrum

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- The identifications that make the reduced mapping cone of `fₙ : Xₙ → Yₙ` out of
`[0, 1] × Xₙ ⊔ Yₙ`: the point `(1, x)` is glued to `fₙ x`, and the points `(0, x)` and `(t, x₀)`,
for the base point `x₀` of `Xₙ`, to the base point of `Yₙ`. -/
def coneRel {X Y : MatrixGroupSpectrum.{u} ℝ G} (f : X ⟶ Y) (n : ℕ)
    (a b : unitInterval × X.X n ⊕ Y.X n) : Prop :=
  ∃ t x, a = Sum.inl (t, x) ∧
    (t = 1 ∧ b = Sum.inr (f.f n x) ∨ (t = 0 ∨ x = X.base n) ∧ b = Sum.inr (Y.base n))

/-- The map `t : [0, 1] → S¹ = ℝ ∪ {∞}` with `t(x) = (2x - 1) / (x(1 - x))` for `0 < x < 1` and
`t(0) = t(1) = ∞`. -/
noncomputable def circleParam (x : unitInterval) : OnePoint ℝ :=
  if (x : ℝ) * (1 - x) = 0 then ∞ else (((2 * x - 1) / (x * (1 - x)) : ℝ) : OnePoint ℝ)

theorem circleParam_zero : circleParam 0 = ∞ :=
  if_pos (by simp)

theorem circleParam_one : circleParam 1 = ∞ :=
  if_pos (by simp)

theorem continuous_circleParam : Continuous circleParam :=
  continuous_ite_div (A := unitInterval) (by fun_prop) (by fun_prop) fun x hx => by
    rcases mul_eq_zero.1 hx with h | h
    · rw [h]
      norm_num
    · rw [show (x : ℝ) = 1 by linarith]
      norm_num

/-- The relation `coneRel` relates points of `[0, 1] × Xₙ` to points of `Yₙ`. -/
theorem coneRel.exists_eq {X Y : MatrixGroupSpectrum.{u} ℝ G} {f : X ⟶ Y} {n : ℕ}
    {a b : unitInterval × X.X n ⊕ Y.X n} (h : coneRel f n a b) :
    ∃ q y, a = Sum.inl q ∧ b = Sum.inr y := by
  obtain ⟨t, x, rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := h
  exacts [⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩]

/-- A point `(t, x)` that `coneRel` relates to a point of `Yₙ` has `t(t) = ∞` or `x = x₀`. -/
theorem coneRel.collapsed {X Y : MatrixGroupSpectrum.{u} ℝ G} {f : X ⟶ Y} {n : ℕ}
    {q : unitInterval × X.X n} {b : unitInterval × X.X n ⊕ Y.X n}
    (h : coneRel f n (Sum.inl q) b) : circleParam q.1 = ∞ ∨ q.2 = X.base n := by
  obtain ⟨t, x, e, h⟩ := h
  cases e
  rcases h with ⟨rfl, -⟩ | ⟨h0, -⟩
  · exact Or.inl circleParam_one
  · exact h0.imp_left fun e => (congrArg circleParam e).trans circleParam_zero

/-- The class of `(t, x₀)` is the base point. -/
theorem coneRel.inl_base {X Y : MatrixGroupSpectrum.{u} ℝ G} (f : X ⟶ Y) (n : ℕ)
    (t : unitInterval) : coneRel f n (Sum.inl (t, X.base n)) (Sum.inr (Y.base n)) :=
  ⟨t, X.base n, rfl, Or.inr ⟨Or.inr rfl, rfl⟩⟩

/-- Maps `φ : Xₙ → Xₘ` and `ψ : Yₙ → Yₘ` that keep the base points and commute with `f` carry
`coneRel` at level `n` to `coneRel` at level `m`. -/
theorem coneRel.map {X Y : MatrixGroupSpectrum.{u} ℝ G} {f : X ⟶ Y} {n m : ℕ}
    {φ : X.X n → X.X m} {ψ : Y.X n → Y.X m} (hφ : φ (X.base n) = X.base m)
    (hψ : ψ (Y.base n) = Y.base m) (hf : ∀ x, ψ (f.f n x) = f.f m (φ x))
    {a b : unitInterval × X.X n ⊕ Y.X n} (h : coneRel f n a b) :
    coneRel f m (Sum.map (Prod.map id φ) ψ a) (Sum.map (Prod.map id φ) ψ b) := by
  obtain ⟨t, x, rfl, h⟩ := h
  refine ⟨t, φ x, rfl, ?_⟩
  rcases h with ⟨ht, rfl⟩ | ⟨h0, rfl⟩
  · exact Or.inl ⟨ht, congrArg Sum.inr (hf x)⟩
  · exact Or.inr ⟨h0.imp_right fun e => (congrArg φ e).trans hφ, congrArg Sum.inr hψ⟩

variable [∀ n, LocallyCompactSpace (G n)]

/-- The suspension `S¹ ∧ X` of a spectrum `X`, formed levelwise: its level `n` is the smash
product `S¹ ∧ Xₙ`, where `S¹ = ℝ ∪ {∞}` is based at `∞`, and the monoids of matrices and the
structure maps act on the factor `Xₙ` alone: `A (s ∧ x) = s ∧ A x` and
`σ(s ∧ x, v) = s ∧ σ(x, v)`. -/
def suspension (X : MatrixGroupSpectrum.{u} ℝ G) : MatrixGroupSpectrum.{u} ℝ G where
  X n := SmashProduct (∞ : OnePoint ℝ) (X.base n)
  base _ := SmashProduct.base _ _
  act n B := Quot.map (Prod.map id (X.act n B)) fun _ _ h =>
    ⟨h.1.imp_right fun e => (congrArg (X.act n B) e).trans (X.act_base n B),
      h.2.imp_right fun e => (congrArg (X.act n B) e).trans (X.act_base n B)⟩
  σ n p k h w v := Quot.map (Prod.map id (X.σ n p k h · v)) (fun _ _ h' =>
    ⟨h'.1.imp_right fun e => (congrArg (X.σ n p k h · v) e).trans (X.σ_base n p k h v),
      h'.2.imp_right fun e => (congrArg (X.σ n p k h · v) e).trans (X.σ_base n p k h v)⟩) w
  act_one n := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext rfl (X.act_one n q.2))
  act_mul n B C := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext rfl (X.act_mul n B C q.2))
  act_base n B := congrArg (Quot.mk _) (Prod.ext rfl (X.act_base n B))
  continuous_act n := isQuotientMap_quot_mk.continuous_lift_prod_right
    (continuous_quot_mk.comp ((continuous_fst.comp continuous_snd).prodMk
      ((X.continuous_act n).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  continuous_σ n p k h := isQuotientMap_quot_mk.continuous_lift_prod_left
    (continuous_quot_mk.comp ((continuous_fst.comp continuous_fst).prodMk
      ((X.continuous_σ n p k h).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  σ_base n p k h v := congrArg (Quot.mk _) (Prod.ext rfl (X.σ_base n p k h v))
  σ_infty n p k h := Quot.ind fun q =>
    SmashProduct.mk_eq_base_iff.2 (Or.inr (X.σ_infty n p k h q.2))
  σ_zero n := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext rfl (X.σ_zero n q.2))
  σ_assoc n m p k l h₁ h₂ := Quot.ind fun q a b =>
    congrArg (Quot.mk _) (Prod.ext rfl (X.σ_assoc n m p k l h₁ h₂ q.2 a b))
  σ_equivariant n m k h B B' C hC := Quot.ind fun q v =>
    congrArg (Quot.mk _) (Prod.ext rfl (X.σ_equivariant n m k h B B' C hC q.2 v))

/-- The spectrum `C(f)` of a morphism `f : X → Y` of spectra: its level `n` is the reduced
mapping cone `([0, 1] ∧ Xₙ) ∪_f Yₙ` of `fₙ`, the quotient of `[0, 1] × Xₙ ⊔ Yₙ` by `coneRel`,
based at the class of the base point of `Yₙ`. The monoids of matrices and the structure maps act
through `Xₙ` and `Yₙ` and not on the interval: `A [t, x] = [t, A x]`, `A [y] = [A y]`,
`σ([t, x], v) = [t, σ(x, v)]` and `σ([y], v) = [σ(y, v)]`. -/
def cone {X Y : MatrixGroupSpectrum.{u} ℝ G} (f : X ⟶ Y) : MatrixGroupSpectrum.{u} ℝ G where
  X n := Quot (coneRel f n)
  base n := Quot.mk _ (Sum.inr (Y.base n))
  act n B := Quot.map (Sum.map (Prod.map id (X.act n B)) (Y.act n B)) fun _ _ =>
    coneRel.map (X.act_base n B) (Y.act_base n B) fun x => (f.f_act n B x).symm
  σ n p k h w v := Quot.map (Sum.map (Prod.map id (X.σ n p k h · v)) (Y.σ n p k h · v))
    (fun _ _ => coneRel.map (X.σ_base n p k h v) (Y.σ_base n p k h v)
      fun x => (f.f_σ n p k h x v).symm) w
  act_one n := Quot.ind fun a => congrArg (Quot.mk _) (by
    rcases a with q | y
    · exact congrArg Sum.inl (Prod.ext rfl (X.act_one n q.2))
    · exact congrArg Sum.inr (Y.act_one n y))
  act_mul n B C := Quot.ind fun a => congrArg (Quot.mk _) (by
    rcases a with q | y
    · exact congrArg Sum.inl (Prod.ext rfl (X.act_mul n B C q.2))
    · exact congrArg Sum.inr (Y.act_mul n B C y))
  act_base n B := congrArg (Quot.mk _) (congrArg Sum.inr (Y.act_base n B))
  continuous_act n := isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_prod_sum_dom
    (continuous_quot_mk.comp (continuous_inl.comp ((continuous_fst.comp continuous_snd).prodMk
      ((X.continuous_act n).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))))
    (continuous_quot_mk.comp (continuous_inr.comp (Y.continuous_act n))))
  continuous_σ n p k h := isQuotientMap_quot_mk.continuous_lift_prod_left (continuous_sum_prod_dom
    (continuous_quot_mk.comp (continuous_inl.comp ((continuous_fst.comp continuous_fst).prodMk
      ((X.continuous_σ n p k h).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))))
    (continuous_quot_mk.comp (continuous_inr.comp (Y.continuous_σ n p k h))))
  σ_base n p k h v := congrArg (Quot.mk _) (congrArg Sum.inr (Y.σ_base n p k h v))
  σ_infty n p k h := Quot.ind fun a => by
    rcases a with q | y
    · exact (congrArg (fun x => Quot.mk (coneRel f k) (Sum.inl (q.1, x)))
        (X.σ_infty n p k h q.2)).trans (Quot.sound (coneRel.inl_base f k q.1))
    · exact congrArg (Quot.mk _) (congrArg Sum.inr (Y.σ_infty n p k h y))
  σ_zero n := Quot.ind fun a => congrArg (Quot.mk _) (by
    rcases a with q | y
    · exact congrArg Sum.inl (Prod.ext rfl (X.σ_zero n q.2))
    · exact congrArg Sum.inr (Y.σ_zero n y))
  σ_assoc n m p k l h₁ h₂ := Quot.ind fun a c d => congrArg (Quot.mk _) (by
    rcases a with q | y
    · exact congrArg Sum.inl (Prod.ext rfl (X.σ_assoc n m p k l h₁ h₂ q.2 c d))
    · exact congrArg Sum.inr (Y.σ_assoc n m p k l h₁ h₂ y c d))
  σ_equivariant n m k h B B' C hC := Quot.ind fun a v => congrArg (Quot.mk _) (by
    rcases a with q | y
    · exact congrArg Sum.inl (Prod.ext rfl (X.σ_equivariant n m k h B B' C hC q.2 v))
    · exact congrArg Sum.inr (Y.σ_equivariant n m k h B B' C hC y v))

/-- The mapping cone of a morphism `f : X → Y` of spectra, with its inclusion and its projection:
the spectrum `C(f)` whose level `n` is the reduced mapping cone
`C(fₙ) = ([0, 1] ∧ Xₙ) ∪_f Yₙ`, the morphism `i : Y → C(f)` whose level `n` is the inclusion
`y ↦ [y]` of `Yₙ`, and the morphism `p : C(f) → S¹ ∧ X` to the levelwise suspension of `X` whose
level `n` is the projection `[s, x] ↦ t(s) ∧ x`, `[y] ↦ *`, of `C(fₙ)` onto `S¹ ∧ Xₙ`. The
symmetries act on `C(f)ₙ` through their actions on `Xₙ` and `Yₙ`, and trivially on the interval.

See more: schwede-symmetric-spectra p.28
Convention: spectra with symmetries in a family `G` of locally compact monoids of real matrices (permutation matrices: symmetric spectra; trivial monoids: sequential spectra); the interval is based at `0` and glued to `Y` at `1`; `S¹ = ℝ ∪ {∞}`, `t(x) = (2x - 1) / (x(1 - x))`; value: the triple `(C(f), i, p)`. -/
noncomputable def mappingCone {X Y : MatrixGroupSpectrum.{u} ℝ G} (f : X ⟶ Y) :
    (C : MatrixGroupSpectrum.{u} ℝ G) × (Y ⟶ C) × (C ⟶ suspension X) :=
  ⟨cone f,
    ⟨fun _ y => Quot.mk _ (Sum.inr y), fun _ => continuous_quot_mk.comp continuous_inr,
      fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩,
    ⟨fun n => Quot.lift
        (Sum.elim (fun q => SmashProduct.mk _ _ (circleParam q.1) q.2)
          fun _ => SmashProduct.base _ _) (fun a b h => by
        obtain ⟨q, y, rfl, rfl⟩ := h.exists_eq
        exact SmashProduct.mk_eq_base_iff.2 h.collapsed),
      fun n => continuous_quot_lift _ (continuous_sum_dom.2
        ⟨continuous_quot_mk.comp ((continuous_circleParam.comp continuous_fst).prodMk
          continuous_snd), continuous_const⟩),
      fun _ => rfl,
      fun n B => Quot.ind fun a => by
        rcases a with q | y
        · rfl
        · exact ((suspension X).act_base n B).symm,
      fun n m k h => Quot.ind fun a v => by
        rcases a with q | y
        · rfl
        · exact ((suspension X).σ_base n m k h v).symm⟩⟩

end MatrixGroupSpectrum
