/-
The normalised LMO invariant, after Cheptea–Habiro–Massuyeau, A functorial LMO invariant for
Lagrangian cobordisms, §4.4.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial
import Canon.FiniteTypeFoundations.LMOFunctor.BCH
import Canon.FiniteTypeFoundations.LMOFunctor.Invariant
import Canon.Kontsevich.Combinatorial.Associator

/-!
# The normalised LMO invariant

The unnormalised invariant is made functorial by composing it with the series `T_g`, the disjoint
union of `g` copies of a series `T(x₊, x₋)` computed from the clasp `T₁` of a top and a bottom arc
and the series `λ(x, y; r)`.

## Main definitions

* `FiniteTypeFoundations.bchPair`: the series `λ(x₊, y₊; r₊) ⊔ λ(x₋, y₋; r₋)`.
* `FiniteTypeFoundations.tSeries Φ`: the series `T(x₊, x₋)`.
* `FiniteTypeFoundations.tGenus Φ g`: the series `T_g`.
* `FiniteTypeFoundations.IsLMOValue Φ w v c z`: `z` is the normalised LMO invariant `Z̃(M)` of the
  Lagrangian q-cobordism `M` with class `c` and words `w`, `v`.
-/

open StrandChord

noncomputable section

namespace FiniteTypeFoundations

/-- The series `λ(x, y; r)` among the series that may have components without legs. -/
def bchOpen : JacobiSeries ℚ (Jacobi.Colour 3) :=
  ofOpenSeries (Jacobi.Colour 3)
    ⟨fun d => GradedCompletion.component
        (Jacobi.TangleSpace.degreePart ℚ (Jacobi.colourKinds 3)) d bchSeries,
      fun d => GradedCompletion.component_mem (𝒜 := Jacobi.TangleSpace.degreePart ℚ
        (Jacobi.colourKinds 3)) d bchSeries⟩

/-- The series `λ(x₊, y₊; r₊) ⊔ λ(x₋, y₋; r₋)` that `T(x₊, x₋)` glues to the clasp along `y±`.

See more: chm-functorial-lmo-invariant p.25
Convention: the colours `x±` and `r±` come first and `y±` after; in `x` the left summand is `+`, and in `r` and in `y` the index `0` is. -/
def bchPair : JacobiSeries ℚ (((Fin 1 ⊕ Fin 1) ⊕ Fin 2) ⊕ Fin 2) :=
  JacobiSeries.recolour ℚ
      ![Sum.inl (Sum.inl (Sum.inl 0)), Sum.inr 0, Sum.inl (Sum.inr 0)]
      bchOpen *
    JacobiSeries.recolour ℚ
      ![Sum.inl (Sum.inl (Sum.inr 0)), Sum.inr 1, Sum.inl (Sum.inr 1)]
      bchOpen

/-- The series `χ⁻¹ Z(T₁^ν)` of the clasp, with one more `ν` on both arcs, on the colours `y±`. -/
def claspSeries (Φ : CompletedChordAlgebra ℚ (Fin 3)) : JacobiSeries ℚ (Empty ⊕ Fin 2) :=
  JacobiSeries.recolour ℚ Sum.inr (openSeries (QTangleDecomposition.tangleT.integralNu Φ fun _ => true))

/-- The series
`T(x₊, x₋) = U₊⁻¹ ⊔ U₋⁻¹ ⊔ ∫_r ⟨λ(x₋, y₋; r₋) ⊔ λ(x₊, y₊; r₊), χ⁻¹ Z(T₁^ν)⟩_y`.

See more: chm-functorial-lmo-invariant p.25
Convention: `x₊` is the left summand of the colours and `x₋` the right one; the Gaussian in `r₊, r₋` has the linking matrix of the clasp, off-diagonal `-1`; `Φ` is any series, the source's being an associator; `U±⁻¹` is `Ring.inverse`, `0` for non-units, which no associator gives. -/
def tSeries (Φ : CompletedChordAlgebra ℚ (Fin 3)) : JacobiSeries ℚ (Fin 1 ⊕ Fin 1) :=
  JacobiSeries.recolour ℚ Empty.elim
      (Ring.inverse (unknotFactor Φ 1) * Ring.inverse (unknotFactor Φ (-1))) *
    gaussianIntegralAlong (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ)
      (JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
        (JacobiSeries.pairing ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) Empty (Fin 2) bchPair (claspSeries Φ)))

/-- The series `T_g = T(1⁺, 1⁻) ⊔ ⋯ ⊔ T(g⁺, g⁻)`.

See more: chm-functorial-lmo-invariant p.25
Convention: `Sum.inl i` is the colour `(i+1)⁺` and `Sum.inr i` the colour `(i+1)⁻`; `Φ` is any series, as for `tSeries`. -/
def tGenus (Φ : CompletedChordAlgebra ℚ (Fin 3)) (g : ℕ) : JacobiSeries ℚ (Fin g ⊕ Fin g) :=
  ∏ i : Fin g, JacobiSeries.recolour ℚ (Sum.map (fun _ => i) (fun _ => i)) (tSeries Φ)

variable {g f : ℕ}

/-- For a Drinfeld associator `Φ`, the top-substantial series `z` is a value of the **normalised LMO
invariant** `Z̃(M) = χ⁻¹ Z(M) ∘ T_g` of the Lagrangian q-cobordism `M` from `F_g` to `F_f`: its
class `c` is Lagrangian, and its words, `w` at the top and `v` at the bottom, have the lengths `g`
and `f`.

See more: chm-functorial-lmo-invariant p.27
Convention: a relation, existence and uniqueness being theorems; `IsUnnormalizedLMOValue` already gives `χ⁻¹ Z(M)`, asked top-substantial as is `T_g`; no value unless `Φ` is an associator with rational coefficients, group-like as Drinfeld's are, the class is Lagrangian and the words have lengths `g` and `f`. -/
def IsLMOValue (Φ : CompletedChordAlgebra ℚ (Fin 3)) (w v : NonAssocWord Unit)
    (c : CobordismClass g f) (z : TsA ℚ g f) : Prop :=
  (IsAssociator ℚ Φ ∧ StrandChord.IsGroupLike Φ ∧ w.length = g ∧ v.length = f ∧
    ∃ N : Cobordism g f, Quot.mk _ N = c ∧ N.IsLagrangian) ∧
  ∃ (M : Cobordism g f) (u : TsA ℚ g f) (t : TsA ℚ g g),
    Quot.mk _ M = c ∧ IsUnnormalizedLMOValue Φ w v M u.1 ∧ t.1 = tGenus Φ g ∧
      z = TsA.comp u t

end FiniteTypeFoundations

end
