/-
Minors of frames of sections of torsors with a trivialisation over a chart.
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.DescentGenerators
import Canon.Lemmas.FurtherProofs.BundleQuotient.ValuativeSections

/-!
# Minors of frames of sections

Let a torsor on a curve be trivialised over the first of two charts. Then the sections of an
associated bundle are rows of functions on the chart, and linear forms on these rows have minors on
a frame of the sections. A change of the frame multiplies them by its determinant. So the products
of the minors with the generators of a line bundle that change by the inverse of the determinant do
not depend on the frame.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {n a : ℕ} {c : Fin n → Fin n → H}

/-- A linear form on a vector space over a ring of parameters. -/
def formOver (R : Type u) [CommRing R] [Algebra k R] {M : Type u} [AddCommGroup M] [Module k M]
    (f : M →ₗ[k] k) : R ⊗[k] M →ₗ[R] R :=
  (AlgebraTensorModule.rid k R R).toLinearMap ∘ₗ f.baseChange R

theorem formOver_tmul {M : Type u} [AddCommGroup M] [Module k M] (f : M →ₗ[k] k) (r : R) (x : M) :
    formOver R f (r ⊗ₜ x) = f x • r := by
  simp [formOver]

theorem formOver_map (f : C.A₀ →ₗ[k] k) (g : R →ₐ[k] R') (x : R ⊗[k] C.A₀) :
    formOver R' f (Algebra.TensorProduct.map g (AlgHom.id k C.A₀) x) = g (formOver R f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x => simp [formOver_tmul]

variable {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- The values of linear forms on the members of a family of sections, in a trivialisation of the
torsor over the first chart. -/
def minorMatrix (f : Fin a → Fin n → C.A₀ →ₗ[k] k) (τ : T.P₀ →ₐ[R ⊗[k] C.A₀] R ⊗[k] C.A₀)
    (w : Fin a → T.P₀.rows c × T.P₁.rows c) : Matrix (Fin a) (Fin a) R :=
  .of fun i j => ∑ l, formOver R (f i l) (τ (((w j).1 : Fin n → T.P₀) l))

variable (f : Fin a → Fin n → C.A₀ →ₗ[k] k) (τ : T.P₀ →ₐ[R ⊗[k] C.A₀] R ⊗[k] C.A₀)
  {w w' : Fin a → T.P₀.rows c × T.P₁.rows c}

/-- A change of the family of sections multiplies the matrix of values. -/
theorem minorMatrix_changeFrame {g : Matrix (Fin a) (Fin a) R}
    (h : ∀ j, ∑ i, T.baseSMul c (g i j) (w i) = w' j) :
    minorMatrix f τ w' = minorMatrix f τ w * g := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [minorMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← h j, Prod.fst_sum, Submodule.coe_sum, Finset.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change formOver R (f i l) (τ ((g x j ⊗ₜ[k] (1 : C.A₀)) • ((w x).1 : Fin n → T.P₀) l)) = _
  rw [map_smul, show ∀ y : R ⊗[k] C.A₀, (g x j ⊗ₜ[k] (1 : C.A₀)) • y = g x j • y from
    algebraMap_smul (R ⊗[k] C.A₀) (g x j), map_smul, smul_eq_mul, mul_comm]

/-- Maps of families that carry one trivialisation to the other map the matrices of values. -/
theorem minorMatrix_mapPair {φ : R →ₐ[k] R'} (h : Hom φ T T')
    {τ' : T'.P₀ →ₐ[R' ⊗[k] C.A₀] R' ⊗[k] C.A₀}
    (hτ : ∀ x, τ' (h.map₀ x) = Algebra.TensorProduct.map φ (AlgHom.id k C.A₀) (τ x))
    (w : Fin a → T.P₀.rows c × T.P₁.rows c) :
    minorMatrix f τ' (fun j => h.mapPair (w j)) = (minorMatrix f τ w).map φ := by
  ext i j
  simp only [minorMatrix, Matrix.of_apply, Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← formOver_map, ← hτ]
  rfl

end ClassicalLanglands.BunG.TwoChartTorsor

namespace Supplements

open CategoryTheory AlgebraicGeometry StackModule ClassicalLanglands StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.BunG.TwoChartTorsor
open BundleQuotient.Setting.FrameGenerators (baseFunction)
open ComplementaryLemmas.SemistableModuli (RowGenerators)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n a : ℕ} {c : Fin n → Fin n → H}
  {m : ℤ} {G : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
  (F : RowGenerators C c m a G) {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {T : TwoChartTorsor H C.toTwoChartCurve R}
  {T' : TwoChartTorsor H C.toTwoChartCurve R'} (M : Model T) (M' : Model T')
  (f : Fin a → Fin n → C.toTwoChartCurve.A₀ →ₗ[k] k)
  (τ : T.P₀ →ₐ[R ⊗[k] C.toTwoChartCurve.A₀] R ⊗[k] C.toTwoChartCurve.A₀)

/-- The multiple of the generator of a frame by a minor of the frame. -/
def minorSection (w : Fin a → T.P₀.rows c × T.P₁.rows c) : Γ(G.obj M.obj, ⊤) :=
  baseFunction M (minorMatrix f τ w).det • F.gen M w

variable {w w' : Fin a → T.P₀.rows c × T.P₁.rows c}

/-- The section does not depend on the frame. -/
theorem minorSection_eq (h : Function.Surjective (T.cech c m)) (hw : T.IsFrame c m w)
    (hw' : T.IsFrame c m w') : minorSection F M f τ w = minorSection F M f τ w' := by
  obtain ⟨g, hg, hgw⟩ := hw.exists_isUnit_matrix hw'
  have h₁ : F.gen M w = baseFunction M g.det • F.gen M w' := F.gen_eq_smul M h hw hg hgw
  rw [minorSection, minorSection, h₁, smul_smul, ← map_mul, ← Matrix.det_mul,
    minorMatrix_changeFrame f τ hgw]

/-- **Maps of families that carry one trivialisation to the other** take the sections to each
other. -/
theorem restrictSection_minorSection {φ : R →ₐ[k] R'} (h : TwoChartTorsor.Hom φ T T')
    (hc : FDComod.IsComatrix (k := k) c)
    {τ' : T'.P₀ →ₐ[R' ⊗[k] C.toTwoChartCurve.A₀] R' ⊗[k] C.toTwoChartCurve.A₀}
    (hτ : ∀ x, τ' (h.map₀ x) = Algebra.TensorProduct.map φ (AlgHom.id k _) (τ x))
    (hT : Function.Surjective (T.cech c m)) (hw : T.IsFrame c m w)
    {w' : Fin a → T'.P₀.rows c × T'.P₁.rows c} (hw' : T'.IsFrame c m w') :
    restrictSection G (M.map M' h) (minorSection F M f τ w) = minorSection F M' f τ' w' := by
  rw [minorSection, BundleQuotient.Setting.restrictSection_baseFunction_smul,
    F.restrictSection_gen M M' h hT hw, ← minorSection_eq F M' f τ' (h.surjective_cech hc hT)
      (h.isFrame hc hT hw) hw', minorSection]
  congr 2
  exact (φ.map_det _).trans (congrArg Matrix.det (minorMatrix_mapPair f τ h hτ w).symm)

end Supplements
