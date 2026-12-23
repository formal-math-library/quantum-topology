/-
Power series with coefficients in power series.
-/
import Canon.Lemmas.ComplementaryLemmas.KoszulLine.Evaluation

/-!
# Power series with coefficients in power series

Multiplication of power series shows that a module of power series is complete: for its tensor
product with `k`, polynomials and power series are quasi-isomorphic.

## Main statements

* `ComplementaryLemmas.KoszulLine.quasiIsomorphisms_polynomialInclusion`: the inclusion of the polynomials
  with coefficients in `N[[x]] ⊗ k` in the power series is a quasi-isomorphism.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.KoszulLine

variable {k : Type u} [Field k]

attribute [local instance] scalarModule

variable {N : DGModule (exteriorAlgebra k)}

variable (N) in
/-- The coefficient of `x ^ l` of the series `f` for an element `f + ε g`. -/
def coefficient (l : ℕ) : (tensorObj (series N False)).carrier →+ N.carrier :=
  ((Pi.evalAddMonoidHom (fun _ : ℕ => N.carrier) l).comp
    (seriesCarrier N False).subtype.toAddMonoidHom).comp (fstPart (series N False))

theorem coefficient_smul (c : k) (l : ℕ) (q : (tensorObj (series N False)).carrier) :
    coefficient N l (c • q) = c • coefficient N l q :=
  (congrArg (fun f : seriesCarrier N False => f.1 l) (fstPart_smul c q)).trans
    (congrFun (coe_smul c (fstPart (series N False) q)) l)

theorem coefficient_d_zero (q : (tensorObj (series N False)).carrier) :
    coefficient N 0 ((tensorObj (series N False)).d q) = N.d (coefficient N 0 q) := by
  refine (congrArg (N.d (coefficient N 0 q) - y k • (0 : N.carrier) + ·)
    (congrFun (coe_x_smul (sndPart (series N False) q)) 0)).trans ?_
  rw [smul_zero, sub_zero]
  exact add_zero _

theorem coefficient_d_succ (l : ℕ) (q : (tensorObj (series N False)).carrier) :
    coefficient N (l + 1) ((tensorObj (series N False)).d q) =
      N.d (coefficient N (l + 1) q) - y k • coefficient N l q + coefficient N l (y k • q) :=
  congrArg (N.d (coefficient N (l + 1) q) - y k • coefficient N l q + ·)
    ((congrFun (coe_x_smul (sndPart (series N False) q)) (l + 1)).trans
      (congrArg (fun f : seriesCarrier N False => f.1 l) (fstPart_y_smul q).symm))

variable (N) in
/-- The sums of the coefficients of `x ^ i * x ^ j` with `i + j = l` of the first components of a
power series with coefficients in `N[[x]] ⊕ ε N[[x]]`. -/
def diagonalSum : ℕ → (ℕ → (tensorObj (series N False)).carrier) →+ N.carrier
  | 0 => (coefficient N 0).comp (Pi.evalAddMonoidHom _ 0)
  | l + 1 => (coefficient N (l + 1)).comp (Pi.evalAddMonoidHom _ 0) +
      (diagonalSum l).comp (AddMonoidHom.pi fun i => Pi.evalAddMonoidHom _ (i + 1))

theorem diagonalSum_zero (f : ℕ → (tensorObj (series N False)).carrier) :
    diagonalSum N 0 f = coefficient N 0 (f 0) := rfl

theorem diagonalSum_succ (l : ℕ) (f : ℕ → (tensorObj (series N False)).carrier) :
    diagonalSum N (l + 1) f = coefficient N (l + 1) (f 0) + diagonalSum N l fun i => f (i + 1) :=
  rfl

theorem diagonalSum_smul (c : k) (l : ℕ) (f : ℕ → (tensorObj (series N False)).carrier) :
    diagonalSum N l (c • f) = c • diagonalSum N l f := by
  induction l generalizing f with
  | zero => exact coefficient_smul c 0 (f 0)
  | succ l ih =>
    rw [diagonalSum_succ, diagonalSum_succ, smul_add]
    exact congrArg₂ (· + ·) (coefficient_smul c _ (f 0)) (ih fun i => f (i + 1))

theorem diagonalSum_constantSeries (l : ℕ) (q : (tensorObj (series N False)).carrier) :
    diagonalSum N l (constantSeries q) = coefficient N l q := by
  cases l with
  | zero => rfl
  | succ l =>
    refine (diagonalSum_succ l _).trans ((congrArg (coefficient N (l + 1) q + ·) ?_).trans
      (add_zero _))
    exact map_zero (diagonalSum N l)

theorem diagonalSum_shiftMap (f : ℕ → (tensorObj (series N False)).carrier) :
    (fun l => diagonalSum N l (shiftMap k _ f)) =
      shiftMap k N.carrier fun l => diagonalSum N l f := by
  funext l
  cases l with
  | zero => exact map_zero (coefficient N 0)
  | succ l =>
    exact (congrArg (· + diagonalSum N l f) (map_zero (coefficient N (l + 1)))).trans (zero_add _)

theorem diagonalSum_eq_add (f : ℕ → (tensorObj (series N False)).carrier) (l : ℕ) :
    diagonalSum N l f = coefficient N l (f 0) +
      shiftMap k N.carrier (fun l => diagonalSum N l fun i => f (i + 1)) l := by
  cases l with
  | zero => exact (add_zero _).symm
  | succ l => rfl

theorem diagonalSum_seriesD (f : ℕ → (tensorObj (series N False)).carrier) (l : ℕ) :
    diagonalSum N l (seriesD (tensorObj (series N False)) f) =
      seriesD N (fun l => diagonalSum N l f) l := by
  have h₀ (f : ℕ → (tensorObj (series N False)).carrier) (l : ℕ) :
      coefficient N l (seriesD (tensorObj (series N False)) f 0) =
        coefficient N l ((tensorObj (series N False)).d (f 0)) :=
    congrArg (coefficient N l) ((congrArg _ (smul_zero (y k))).trans (sub_zero _))
  induction l generalizing f with
  | zero =>
    rw [diagonalSum_zero, h₀, coefficient_d_zero]
    exact ((congrArg _ (smul_zero (y k))).trans (sub_zero _)).symm
  | succ l ih =>
    rw [diagonalSum_succ, h₀, seriesD_succ, map_sub, ih, diagonalSum_constantSeries,
      coefficient_d_succ]
    change _ = N.d (diagonalSum N (l + 1) f) - y k • diagonalSum N l f
    rw [diagonalSum_succ, diagonalSum_eq_add f l, map_add, smul_add]
    change _ + (N.d (diagonalSum N l fun i => f (i + 1)) - _ - _) = _
    abel

theorem diagonalSum_mem (l : ℕ) {n : ℤ} {f : ℕ → (tensorObj (series N False)).carrier}
    (hf : f ∈ seriesDegree (tensorObj (series N False)) False n) :
    diagonalSum N l f ∈ N.deg (n + 2 * l) := by
  have h₀ {n : ℤ} {f : ℕ → (tensorObj (series N False)).carrier}
      (hf : f ∈ seriesDegree (tensorObj (series N False)) False n) (l : ℕ) :
      coefficient N l (f 0) ∈ N.deg (n + 2 * l) := by
    have h : coefficient N l (f 0) ∈ N.deg (n + 2 * ((0 : ℕ) : ℤ) + 2 * l) := (hf.1 0).1.1 l
    rwa [Nat.cast_zero, mul_zero, add_zero] at h
  induction l generalizing f n with
  | zero => exact h₀ hf 0
  | succ l ih =>
    refine add_mem (h₀ hf _) ?_
    have h := ih (tail_mem hf)
    rwa [show n + 1 + 1 + 2 * (l : ℤ) = n + 2 * ((l + 1 : ℕ) : ℤ) by push_cast; ring] at h

variable (N) in
/-- The product of power series, as a map to the module of power series. -/
def diagonal : series (tensorObj (series N False)) False ⟶ series N False :=
  seriesHom
    { toFun := fun f l => diagonalSum N l f
      map_add' := fun f g => funext fun l => map_add (diagonalSum N l) f g
      map_smul' := fun c f => funext fun l => diagonalSum_smul c l f }
    (fun _ _ hf => ⟨fun l => diagonalSum_mem l hf, False.elim⟩) diagonalSum_shiftMap
    fun f => funext (diagonalSum_seriesD f)

theorem evaluate_apply_eq_add (l : ℕ) {f : ℕ → (tensorObj (series N False)).carrier}
    (hf : ∃ L, ∀ i, L ≤ i → f i = 0) :
    (evaluate (M := series N False) f : seriesCarrier N False).1 l =
      coefficient N l (f 0) + shiftMap k N.carrier
        (evaluate (M := series N False) fun i => f (i + 1) : seriesCarrier N False).1 l := by
  rw [← coe_x_smul, evaluate_eq_add hf]
  rfl

theorem evaluate_apply (l : ℕ) {f : ℕ → (tensorObj (series N False)).carrier}
    (hf : ∃ L, ∀ i, L ≤ i → f i = 0) :
    (evaluate (M := series N False) f : seriesCarrier N False).1 l = diagonalSum N l f := by
  induction l generalizing f with
  | zero => exact (evaluate_apply_eq_add 0 hf).trans (add_zero _)
  | succ l ih =>
    exact (evaluate_apply_eq_add (l + 1) hf).trans (congrArg (coefficient N (l + 1) (f 0) + ·)
      (ih (hf.imp fun L hL i hi => hL _ (Nat.le_succ_of_le hi))))

theorem polynomialInclusion_diagonal :
    polynomialInclusion.app (tensorObj (series N False)) ≫ diagonal N =
      (evaluation k).app (series N False) :=
  DGModule.hom_ext fun f => Subtype.ext (funext fun l =>
    (evaluate_apply l (exists_forall_eq_zero f.2)).symm)

theorem map_counitInverse_diagonal :
    (seriesFunctor k False).map ((counitInverse k).app N) ≫ diagonal N = 𝟙 (series N False) := by
  have h (l : ℕ) (f : ℕ → N.carrier) : diagonalSum N l (fun i => constantPair N (f i)) = f l := by
    induction l generalizing f with
    | zero => rfl
    | succ l ih => exact (congrArg (0 + ·) (ih fun i => f (i + 1))).trans (zero_add _)
  exact DGModule.hom_ext fun f => Subtype.ext (funext fun l => h l f.1)

variable (N) in
/-- For the tensor product with `k` of power series, polynomials are quasi-isomorphic to power
series. -/
theorem quasiIsomorphisms_polynomialInclusion :
    DGModule.quasiIsomorphisms _ (polynomialInclusion.app (tensorObj (series N False))) := by
  have e {X Y : DGModule (polynomialAlgebra k)} {f g : X ⟶ Y} (h : f = g)
      (hg : DGModule.quasiIsomorphisms _ g) : DGModule.quasiIsomorphisms _ f := by
    subst h
    exact hg
  have h : DGModule.quasiIsomorphisms _ (diagonal N) :=
    MorphismProperty.of_precomp _ _ _
      (quasiIsomorphisms_seriesFunctor_map quasiIsomorphisms_counitInverse)
      (e map_counitInverse_diagonal (DGModule.quasiIsomorphisms_of_bijective
        Function.bijective_id fun _ f hf => ⟨f, hf, rfl⟩))
  exact MorphismProperty.of_postcomp _ _ _ h
    (e polynomialInclusion_diagonal quasiIsomorphisms_evaluation)

end ComplementaryLemmas.KoszulLine
