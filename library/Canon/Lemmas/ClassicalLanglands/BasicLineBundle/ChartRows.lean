/-
Sections of torsors as rows of functions on a chart.
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.FrameMinors
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TrivialisedSections
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount

/-!
# Sections as rows of functions on a chart

For a torsor on a curve over the ground field with a trivialisation over the first of two charts the
sections of an associated bundle are rows of functions on the chart. The rows of a frame are
linearly independent, and linear forms on the rows give the minors of the frame.
-/

noncomputable section

universe u

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

/-- There are linear maps with given values on linearly independent vectors. -/
theorem LinearIndependent.exists_linearMap_apply_eq {k M N ι : Type*} [Field k] [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] {v : ι → M} (hv : LinearIndependent k v)
    (t : ι → N) : ∃ f : M →ₗ[k] N, ∀ i, f (v i) = t i := by
  obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Module.Basis.span hv).constr k t)
  refine ⟨f, fun i => ?_⟩
  rw [← Module.Basis.constr_basis (Module.Basis.span hv) k t i, ← hf, Module.Basis.span_apply hv i]
  rfl

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n a : ℕ}
  {c : Fin n → Fin n → H} {m : ℤ} {T T' : TwoChartTorsor H C k}

/-- The row of functions on the first chart of a pair of sections of one torsor, in a trivialisation
over the chart. -/
def chartRow (τ : T.P₀ →ₐ[k ⊗[k] C.A₀] k ⊗[k] C.A₀) :
    T.P₀.rows c × T.P₁.rows c →ₗ[k] Fin n → C.A₀ where
  toFun x l := TensorProduct.lid k C.A₀ (τ ((x.1 : Fin n → T.P₀) l))
  map_add' x y := funext fun l => by
    simp
  map_smul' r x := funext fun l =>
    (congrArg (TensorProduct.lid k C.A₀) (τ.map_smul_of_tower r _)).trans (map_smul _ r _)

variable (τ : T.P₀ →ₐ[k ⊗[k] C.A₀] k ⊗[k] C.A₀) {w : Fin a → T.P₀.rows c × T.P₁.rows c}

/-- The coordinates of a linear map on the rows give minors. -/
theorem exists_forall_minorMatrix_eq (F : (Fin n → C.A₀) →ₗ[k] Fin a → k) :
    ∃ f : Fin a → Fin n → C.A₀ →ₗ[k] k, ∀ (T : TwoChartTorsor H C k) (τ)
      (w : Fin a → T.P₀.rows c × T.P₁.rows c),
        minorMatrix f τ w = .of fun i j => F (chartRow τ (w j)) i := by
  refine ⟨fun i l => LinearMap.proj i ∘ₗ F ∘ₗ LinearMap.single k (fun _ => C.A₀) l,
    fun T τ w => Matrix.ext fun i j => ?_⟩
  have h (g : C.A₀ →ₗ[k] k) (y : k ⊗[k] C.A₀) :
      formOver k g y = g (TensorProduct.lid k C.A₀ y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add, hy, hz, map_add, map_add]
    | tmul r y => simp [formOver_tmul, mul_comm]
  simp only [minorMatrix, Matrix.of_apply, h, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [← Finset.sum_apply, ← map_sum]
  exact congrFun (congrArg F (Finset.univ_sum_single _)) i

/-- A global section is determined by its row. -/
theorem eq_of_chartRow_eq {x y : T.P₀.rows c × T.P₁.rows c} (hx : x ∈ T.sections c m)
    (hy : y ∈ T.sections c m) (h : chartRow τ x = chartRow τ y) : x = y := by
  have h₁ : x.1 = y.1 := HopfAlgebra.AffineTorsor.rows_ext_of_point τ fun l =>
    (TensorProduct.lid k C.A₀).injective (congrFun h l)
  have hx' := sub_eq_zero.1 (LinearMap.mem_ker.1 hx)
  have hy' := sub_eq_zero.1 (LinearMap.mem_ker.1 hy)
  have h₂ : T.ι₁.mapRows x.2 = T.ι₁.mapRows y.2 := smul_left_cancel (C.coord k ^ m)
    (hx'.symm.trans ((congrArg T.ι₀.mapRows h₁).trans hy'))
  exact Prod.ext h₁ (Subtype.ext (funext fun l => T.ι₁.injective (C.res₁_injective k)
    (congrFun (congrArg Subtype.val h₂) l)))

/-- The rows of the members of a frame are linearly independent. -/
theorem IsFrame.linearIndependent_chartRow (hw : T.IsFrame c m w) :
    LinearIndependent k fun j => chartRow τ (w j) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  simp only [← map_smul, ← map_sum] at hg
  have h0 : ∑ i, g i • w i = 0 := eq_of_chartRow_eq τ
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hw.mem i)) (Submodule.zero_mem _)
    (hg.trans (map_zero _).symm)
  exact congrFun ((hw.existsUnique 0 (Submodule.zero_mem _)).unique
    ((Finset.sum_congr rfl fun i _ => T.baseSMul_eq_smul _ _).trans h0)
    ((Finset.sum_congr rfl fun i _ => T.baseSMul_eq_smul _ _).trans (by simp)) : g = 0)

/-- Some minors of a frame are not zero. -/
theorem IsFrame.exists_det_eq_one (hw : T.IsFrame c m w) :
    ∃ f : Fin a → Fin n → C.A₀ →ₗ[k] k, (minorMatrix f τ w).det = 1 := by
  obtain ⟨F, hF⟩ := (hw.linearIndependent_chartRow τ).exists_linearMap_apply_eq
    (1 : Matrix (Fin a) (Fin a) k).col
  obtain ⟨f, hf⟩ := exists_forall_minorMatrix_eq (c := c) F
  refine ⟨f, ?_⟩
  rw [hf, ← Matrix.det_one (n := Fin a)]
  exact congrArg Matrix.det (Matrix.ext fun i j => congrFun (hF j) i)

/-- **Minors separate frames of different spaces of rows.** -/
theorem IsFrame.exists_det_eq_zero {w' : Fin a → T'.P₀.rows c × T'.P₁.rows c}
    (hw' : T'.IsFrame c m w') (τ' : T'.P₀ →ₐ[k ⊗[k] C.A₀] k ⊗[k] C.A₀) {j : Fin a}
    (hj : chartRow τ (w j) ∉ Submodule.span k (Set.range fun j => chartRow τ' (w' j))) :
    ∃ f : Fin a → Fin n → C.A₀ →ₗ[k] k,
      (minorMatrix f τ w).det = 0 ∧ (minorMatrix f τ' w').det = 1 := by
  obtain ⟨F, hF⟩ := ((hw'.linearIndependent_chartRow τ').option hj).exists_linearMap_apply_eq
    fun o => o.elim 0 (1 : Matrix (Fin a) (Fin a) k).col
  obtain ⟨f, hf⟩ := exists_forall_minorMatrix_eq (c := c) F
  refine ⟨f, ?_, ?_⟩
  · rw [hf]
    exact Matrix.det_eq_zero_of_column_eq_zero j (congrFun (hF none))
  · rw [hf, ← Matrix.det_one (n := Fin a)]
    exact congrArg Matrix.det (Matrix.ext fun i j => congrFun (hF (some j)) i)

/-- Torsors whose frames have the same span of rows are isomorphic. -/
theorem IsFrame.exists_hom_of_forall_mem_span (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (hT : Function.Surjective (T.cech c (m - 1))) (hw : T.IsFrame c m w)
    {w' : Fin a → T'.P₀.rows c × T'.P₁.rows c} (hw' : T'.IsFrame c m w')
    (τ' : T'.P₀ →ₐ[k ⊗[k] C.A₀] k ⊗[k] C.A₀)
    (h : ∀ j, chartRow τ (w j) ∈ Submodule.span k (Set.range fun j => chartRow τ' (w' j))) :
    ∃ φ : TwoChartTorsor.Hom (AlgHom.id k k) T T', ∀ x, τ' (φ.map₀ x) = τ x := by
  refine exists_hom_of_sections hc htop τ τ' hT hw fun j => ?_
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (h j)
  refine ⟨∑ i, g i • w' i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hw'.mem i),
    fun l => (TensorProduct.lid k C.A₀).injective ?_⟩
  have h' : chartRow τ' (∑ i, g i • w' i) = chartRow τ (w j) := by simpa using hg
  exact congrFun h' l

end ClassicalLanglands.BunG.TwoChartTorsor
