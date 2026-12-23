/-
Two complex coframes on a four-manifold with equal determinants.
-/
import Canon.Lemmas.Bordism.P1.IntegralForms
import Canon.Lemmas.Manifold.Pontryagin.Coframe

/-!
# Pairs of complex coframes with equal determinants

A trivialisation of the complexified tangent bundle of a four-manifold near a closed set continues
to two complex coframes, one of which is a trivialisation at every point.  Where both are, they have
the same determinant: three of the four forms are in general position, and the fourth is chosen such
that the determinant is a given density without zeros.

## Main definitions

* `Manifold.coframeDet`: the determinant of a complex coframe in a basis.
* `Manifold.IsSmoothDensityAt`: smooth densities.

## Main results

* `Manifold.exists_coframe_pair`: the two coframes.
-/

open scoped Manifold ContDiff Topology
open Filter Module Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (b : Basis (Fin 4) ℝ E)

/-- The determinant in a basis of a real-linear map to `ℂ⁴`. -/
def coframeDet (T : E →L[ℝ] (Fin 4 → ℂ)) : ℂ := (Matrix.of fun i j => T (b j) i).det

theorem coframeDet_comp (T : E →L[ℝ] (Fin 4 → ℂ)) (L : E →L[ℝ] E) :
    coframeDet b (T.comp L) = coframeDet b T * (L.det : ℂ) := by
  have h : (Matrix.of fun i j => T.comp L (b j) i) = (Matrix.of fun i j => T (b j) i) *
      (LinearMap.toMatrix b b L.toLinearMap).map Complex.ofRealHom := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← b.sum_repr (L (b j)), map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Pi.smul_apply, Matrix.of_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
      Complex.real_smul, mul_comm]
    rfl
  rw [coframeDet, h, Matrix.det_mul, coframeDet, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    LinearMap.det_toMatrix]
  rfl

theorem contDiff_coframeDet : ContDiff ℝ ∞ (coframeDet b) := by
  unfold coframeDet
  simp only [Matrix.det_apply, Matrix.of_apply]
  refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
  exact (contDiff_apply ℝ ℂ (σ i)).comp (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) (b i)).contDiff

/-- A function with complex values which is transformed by the determinant under changes of
coordinates is smooth at a point when its reading in the chart is. -/
def IsSmoothDensityAt (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (f : M → ℂ) (x : M) : Prop :=
  ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => f y * ((tangentCoordChange I x y y).det : ℂ)) x

variable {b}

theorem IsSmoothCoframeAt.isSmoothDensityAt {T : M → E →L[ℝ] (Fin 4 → ℂ)} {x : M}
    (h : IsSmoothCoframeAt I T x) : IsSmoothDensityAt I (fun y => coframeDet b (T y)) x := by
  unfold IsSmoothDensityAt
  simp only [← coframeDet_comp]
  exact (contDiff_coframeDet b).contDiffAt.comp_contMDiffAt h

/-- The determinant of the change of coordinates is not zero. -/
theorem det_tangentCoordChange_ne_zero {x y : M} (hy : y ∈ (extChartAt I x).source) :
    (tangentCoordChange I x y y).det ≠ 0 := by
  obtain ⟨e, he, -⟩ := exists_coordChange_equiv (I := I) hy
  rw [← he]
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

theorem IsSmoothDensityAt.eventually_ne {f : M → ℂ} {x : M} (hf : IsSmoothDensityAt I f x)
    (hx : f x ≠ 0) : ∀ᶠ y in 𝓝 x, f y ≠ 0 := by
  have h := ContMDiffAt.continuousAt hf
  have hx' : f x * ((tangentCoordChange I x x x).det : ℂ) ≠ 0 :=
    mul_ne_zero hx (Complex.ofReal_ne_zero.2
      (det_tangentCoordChange_ne_zero (mem_extChartAt_source x)))
  exact (h.eventually_ne hx').mono fun y hy => left_ne_zero_of_mul hy

/-- The quotient of two densities is a smooth function. -/
theorem IsSmoothDensityAt.div {f g : M → ℂ} {x : M} (hf : IsSmoothDensityAt I f x)
    (hg : IsSmoothDensityAt I g x) (hx : g x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => f y / g y) x := by
  have hx' : g x * ((tangentCoordChange I x x x).det : ℂ) ≠ 0 :=
    mul_ne_zero hx (Complex.ofReal_ne_zero.2
      (det_tangentCoordChange_ne_zero (mem_extChartAt_source x)))
  have h1 := (contDiffAt_inv ℝ hx' (n := ∞)).comp_contMDiffAt
    (f := fun y => g y * ((tangentCoordChange I x y y).det : ℂ)) hg
  have h2 := (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt
    (ContMDiffAt.prodMk_space hf h1)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  exact (mul_div_mul_right _ _ (Complex.ofReal_ne_zero.2 (det_tangentCoordChange_ne_zero hy))).symm

variable (b) in
/-- A complex coframe with non-zero determinant consists of independent forms. -/
theorem linearIndependent_of_coframeDet_ne_zero {T : E →L[ℝ] (Fin 4 → ℂ)}
    (h : coframeDet b T ≠ 0) : LinearIndependent ℂ fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).comp T := by
  have h1 := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of fun i j => T (b j) i)).2
    ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit)
  let f : (E →L[ℝ] ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun φ j => φ (b j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp f h1

namespace TangentData

variable (D : TangentData I M F)

/-- The complex coframe made of one form and three others. -/
def consCoframe (x : M) (r : F →L[ℝ] ℂ) (B : Fin 3 → F →L[ℝ] ℂ) : E →L[ℝ] (Fin 4 → ℂ) :=
  (∑ i, (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℂ) i).comp
    ((Fin.cons r B : Fin 4 → F →L[ℝ] ℂ) i)).comp (D.incl x)

theorem consCoframe_apply (x : M) (r : F →L[ℝ] ℂ) (B : Fin 3 → F →L[ℝ] ℂ) (v : E) (i : Fin 4) :
    D.consCoframe x r B v i = (Fin.cons r B : Fin 4 → F →L[ℝ] ℂ) i (D.incl x v) := by
  simp [consCoframe, Finset.sum_apply, Pi.single_apply]

/-- The determinant is linear in the first form. -/
theorem coframeDet_consCoframe (x : M) (r r' : F →L[ℝ] ℂ) (a a' : ℂ) (B : Fin 3 → F →L[ℝ] ℂ) :
    coframeDet b (D.consCoframe x (a • r + a' • r') B) =
      a * coframeDet b (D.consCoframe x r B) + a' * coframeDet b (D.consCoframe x r' B) := by
  have h : ∀ r, coframeDet b (D.consCoframe x r B) = ∑ j : Fin 4, (-1) ^ (j : ℕ) *
      r (D.incl x (b j)) * ((Matrix.of fun i j => B i (D.incl x (b j))).submatrix id
        j.succAbove).det := fun r => by
    rw [coframeDet, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.of_apply, consCoframe_apply]
    congr 2
    ext i k
    simp [consCoframe_apply]
  rw [h, h, h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

variable {D}

/-- Smooth forms give smooth coframes. -/
theorem isSmoothCoframeAt_consCoframe {r : M → F →L[ℝ] ℂ} {B : M → Fin 3 → F →L[ℝ] ℂ} {x : M}
    (hr : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] ℂ) ∞ r x)
    (hB : ContMDiffAt I 𝓘(ℝ, Fin 3 → F →L[ℝ] ℂ) ∞ B x) :
    IsSmoothCoframeAt I (fun y => D.consCoframe y (r y) (B y)) x := by
  have h1 : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] (Fin 4 → ℂ)) ∞ (fun y =>
      ∑ i, (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℂ) i).comp
        ((Fin.cons (r y) (B y) : Fin 4 → F →L[ℝ] ℂ) i)) x := by
    refine ContMDiffAt.sum fun i _ => contMDiffAt_const.clm_comp ?_
    refine Fin.cases hr (fun i => ?_) i
    exact contMDiffAt_pi_space.1 hB i
  exact h1.clm_comp (D.smooth_incl x)

/-- Three independent forms are completed by a fourth one. -/
theorem exists_coframeDet_ne_zero {x : M} {B : Fin 3 → F →L[ℝ] ℂ}
    (hB : LinearIndependent ℂ fun i => (B i).comp (D.incl x)) :
    ∃ m, coframeDet b (D.consCoframe x m B) ≠ 0 := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let f : (E →L[ℝ] ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun φ j => φ (b j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : LinearMap.ker f = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun φ hφ => ContinuousLinearMap.ext fun v => ?_
    rw [← b.sum_repr v, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_smul, show φ (b j) = 0 from congrFun hφ j, smul_zero]
  obtain ⟨v, hv⟩ := exists_linearIndependent_cons_of_lt_finrank (hB.map' f hf) (by simp)
  refine ⟨(LinearMap.toContinuousLinearMap (b.constr ℝ v)).comp (D.proj x), ?_⟩
  have h1 : (Matrix.of fun i j => D.consCoframe x
      ((LinearMap.toContinuousLinearMap (b.constr ℝ v)).comp (D.proj x)) B (b j) i) =
      (Fin.cons v fun i => f ((B i).comp (D.incl x)) : Fin 4 → Fin 4 → ℂ) := by
    ext i j
    rw [Matrix.of_apply, consCoframe_apply]
    refine Fin.cases ?_ (fun i => rfl) i
    simp [D.proj_incl, b.constr_basis]
  rw [coframeDet, h1]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hv)).ne_zero

/-- **The fourth form.**  Three forms, independent on a closed set `K`, are completed there by a
fourth one to a coframe whose determinant is a given density, and near a closed set `C` by a given
form. -/
theorem exists_fourth_form [CompactSpace M] [T2Space M] {ν : M → ℂ}
    (hν : ∀ x, IsSmoothDensityAt I ν x) {B : M → Fin 3 → F →L[ℝ] ℂ}
    (hB : ContMDiff I 𝓘(ℝ, Fin 3 → F →L[ℝ] ℂ) ∞ B) {K C N : Set M} (hK : IsClosed K)
    (hKB : ∀ x ∈ K, LinearIndependent ℂ fun i => (B x i).comp (D.incl x)) (hC : IsClosed C)
    (hN : IsOpen N) (hCN : C ⊆ N) {r₀ : M → F →L[ℝ] ℂ} (hr₀ : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] ℂ) ∞ r₀ N)
    (h₀ : ∀ x ∈ N, coframeDet b (D.consCoframe x (r₀ x) (B x)) = ν x) :
    ∃ r : M → F →L[ℝ] ℂ, ContMDiff I 𝓘(ℝ, F →L[ℝ] ℂ) ∞ r ∧
      (∀ x ∈ K, coframeDet b (D.consCoframe x (r x) (B x)) = ν x) ∧ ∀ x ∈ C, r x = r₀ x := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let t : M → Set (F →L[ℝ] ℂ) := fun x =>
    {r | (x ∈ K → coframeDet b (D.consCoframe x r (B x)) = ν x) ∧ (x ∈ C → r = r₀ x)}
  have ht : ∀ x, Convex ℝ (t x) := fun x r hr r' hr' s s' _ _ hs => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h := D.coframeDet_consCoframe (b := b) x r r' s s' (B x)
      rw [hr.1 hx, hr'.1 hx, ← add_mul, ← Complex.ofReal_add, hs, Complex.ofReal_one, one_mul] at h
      exact h
    · rw [hr.2 hx, hr'.2 hx]
      exact Convex.combo_self hs _
  obtain ⟨r, hr⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) I ht fun x => by
    by_cases hxN : x ∈ N
    · exact ⟨N, hN.mem_nhds hxN, r₀, hr₀, fun y hy => ⟨fun _ => h₀ y hy, fun _ => rfl⟩⟩
    have hxC : x ∉ C := fun h => hxN (hCN h)
    by_cases hxK : x ∈ K
    · obtain ⟨m, hm⟩ := exists_coframeDet_ne_zero (b := b) (hKB x hxK)
      have hs : ∀ y, IsSmoothDensityAt I (fun y => coframeDet b (D.consCoframe y m (B y))) y :=
        fun y => (isSmoothCoframeAt_consCoframe contMDiffAt_const (hB y)).isSmoothDensityAt
      refine ⟨Cᶜ ∩ {y | coframeDet b (D.consCoframe y m (B y)) ≠ 0},
        inter_mem (hC.isOpen_compl.mem_nhds hxC) ((hs x).eventually_ne hm),
        fun y => (ν y / coframeDet b (D.consCoframe y m (B y))) • m, fun y hy => ?_, fun y hy =>
          ⟨fun _ => ?_, fun h => (hy.1 h).elim⟩⟩
      · have h1 : ContDiff ℝ ∞ fun c : ℂ => c • m :=
          ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] (F →L[ℝ] ℂ) →L[ℝ] F →L[ℝ] ℂ).flip m).contDiff
        exact (h1.contDiffAt.comp_contMDiffAt ((hν y).div (hs y) hy.2)).contMDiffWithinAt
      · have h := D.coframeDet_consCoframe (b := b) y m 0
          (ν y / coframeDet b (D.consCoframe y m (B y))) 0 (B y)
        rw [zero_mul, add_zero, div_mul_cancel₀ _ hy.2] at h
        rw [← h]
        exact congrArg (fun r => coframeDet b (D.consCoframe y r (B y)))
          ((congrArg (_ + ·) (smul_zero (0 : ℂ))).trans (add_zero _)).symm
    · exact ⟨(K ∪ C)ᶜ, (hK.union hC).isOpen_compl.mem_nhds fun h => h.elim hxK hxC, fun _ => 0,
        contMDiffOn_const, fun y hy => ⟨fun h => (hy (.inl h)).elim, fun h => (hy (.inr h)).elim⟩⟩
  exact ⟨r, r.contMDiff, fun x hx => (hr x).1 hx, fun x hx => (hr x).2 hx⟩

/-- Forms are independent at an open set of points. -/
theorem isOpen_setOf_linearIndependent (b : Basis (Fin 4) ℝ E) {B : M → Fin 3 → F →L[ℝ] ℂ}
    (hB : ContMDiff I 𝓘(ℝ, Fin 3 → F →L[ℝ] ℂ) ∞ B) :
    IsOpen {x | LinearIndependent ℂ fun i => (B x i).comp (D.incl x)} := by
  refine isOpen_iff_eventually.2 fun x hx => ?_
  obtain ⟨m, hm⟩ := exists_coframeDet_ne_zero (b := b) hx
  filter_upwards [(isSmoothCoframeAt_consCoframe (D := D) (contMDiffAt_const (c := m))
    (hB x)).isSmoothDensityAt.eventually_ne hm] with y hy
  convert (linearIndependent_of_coframeDet_ne_zero b hy).comp _ (Fin.succ_injective 3) using 1
  ext i v
  exact (D.consCoframe_apply y m (B y) v i.succ).symm

end TangentData

/-- A coframe composed with a frame is a smooth function. -/
theorem IsSmoothCoframeAt.comp_frame {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : M → E →L[ℝ] P} {Ψ : M → F →L[ℝ] E} {x : M} (hΦ : IsSmoothCoframeAt I Φ x)
    (hΨ : IsSmoothFrameAt I Ψ x) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] P) ∞ (fun y => (Φ y).comp (Ψ y)) x := by
  refine (ContMDiffAt.clm_comp hΦ hΨ).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  obtain ⟨e, he, he'⟩ := exists_coordChange_equiv (I := I) hy
  rw [← he, ← he']
  ext w
  exact congrArg (Φ y) (e.apply_symm_apply _).symm

/-- **Two coframes with equal determinants.**  A complex coframe near a closed set `C` whose
determinant is a density without zeros continues to a coframe `T`, which has this determinant on an
open set `U`, and there is a second one with this determinant on an open set `U'` such that `U` and
`U'` cover the manifold. -/
theorem exists_coframe_pair [CompactSpace M] [T2Space M] {ν : M → ℂ}
    (hν : ∀ x, IsSmoothDensityAt I ν x) (hν0 : ∀ x, ν x ≠ 0) {T₀ : M → E →L[ℝ] (Fin 4 → ℂ)}
    {C N : Set M} (hC : IsClosed C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hT₀ : ∀ x ∈ N, IsSmoothCoframeAt I T₀ x) (h₀ : ∀ x ∈ N, coframeDet b (T₀ x) = ν x) :
    ∃ (T T' : M → E →L[ℝ] (Fin 4 → ℂ)) (U U' : Set M) (l : M → ℝ), IsOpen U ∧ IsOpen U' ∧
      U ∪ U' = univ ∧ (∀ x, IsSmoothCoframeAt I T x) ∧ (∀ x, IsSmoothCoframeAt I T' x) ∧
      (∀ x ∈ U, coframeDet b (T x) = ν x) ∧ (∀ x ∈ U', coframeDet b (T' x) = ν x) ∧
      ContMDiff I 𝓘(ℝ) ∞ l ∧ tsupport (1 - l) ⊆ U ∧ tsupport l ⊆ U' ∧
      ∀ x ∈ C, T x = T₀ x ∧ ∀ᶠ y in 𝓝 x, l y = 0 := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hE : finrank ℝ E = 4 := by simp [finrank_eq_card_basis b]
  obtain ⟨n, ⟨D⟩⟩ := nonempty_tangentData I M
  -- the given forms, extended to the trivial bundle
  let A : Fin 4 → M → (ℝ × (Fin n → E)) →L[ℝ] ℂ := fun i x =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).comp (T₀ x)).comp (D.proj x)
  have hA : ∀ i, ContMDiffOn I 𝓘(ℝ, (ℝ × (Fin n → E)) →L[ℝ] ℂ) ∞ (A i) N := fun i x hx =>
    (((hT₀ x hx).clm_comp _).comp_frame (D.smooth_proj x)).contMDiffWithinAt
  have hAD : ∀ i x, (A i x).comp (D.incl x) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).comp (T₀ x) := fun i x => by
    ext v
    exact congrArg (fun v => T₀ x v i) (D.proj_incl x v)
  have hcons : ∀ x, D.consCoframe x (A 0 x) (fun i => A i.succ x) = T₀ x := fun x => by
    ext v i
    rw [D.consCoframe_apply]
    have h := fun i => DFunLike.congr_fun (hAD i x) v
    exact Fin.cases (h 0) (fun i => h i.succ) i
  obtain ⟨B, B', hB, hB', hBA, hor⟩ := D.exists_linearIndependent_or hE
    (A := fun x i => A i.succ x) hN hC hCN (contMDiffOn_pi_space.2 fun i => hA i.succ)
    fun x hx => by
      simp only [hAD]
      exact (linearIndependent_of_coframeDet_ne_zero b (h₀ x hx ▸ hν0 x)).comp _
        (Fin.succ_injective 3)
  obtain ⟨N', hN', hCN', hBA⟩ := eventually_nhdsSet_iff_exists.1
    (hBA.and (hN.mem_nhdsSet.2 hCN))
  have hS := TangentData.isOpen_setOf_linearIndependent (D := D) b hB
  have hS' := TangentData.isOpen_setOf_linearIndependent (D := D) b hB'
  set S := {x | LinearIndependent ℂ fun i => (B x i).comp (D.incl x)}
  set S' := {x | LinearIndependent ℂ fun i => (B' x i).comp (D.incl x)}
  have hCS : C ⊆ S := fun x hx => by
    obtain ⟨⟨h1, -⟩, h2⟩ := hBA x (hCN' hx)
    show LinearIndependent ℂ fun i => (B x i).comp (D.incl x)
    simp only [h1, hAD]
    exact (linearIndependent_of_coframeDet_ne_zero b (h₀ x h2 ▸ hν0 x)).comp _
      (Fin.succ_injective 3)
  obtain ⟨U, hU, hSU, hUS⟩ := normal_exists_closure_subset (hS'.isClosed_compl.union hC) hS
    (union_subset (fun x hx => (hor x).resolve_right hx) hCS)
  obtain ⟨U', hU', hSU', hUS'⟩ := normal_exists_closure_subset hU.isClosed_compl hS'
    fun x hx => not_not.1 fun h => hx (hSU (.inl h))
  have hr₀ : ∀ x ∈ N', D.consCoframe x (A 0 x) (B x) = T₀ x ∧
      D.consCoframe x (A 0 x) (B' x) = T₀ x := fun x hx => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hBA x hx
    rw [h1, h2, hcons]
    exact ⟨rfl, rfl⟩
  have hN'N : N' ⊆ N := fun x hx => (hBA x hx).2
  obtain ⟨r, hr, hrU, hrC⟩ := TangentData.exists_fourth_form (D := D) (b := b) hν hB
    (K := closure U) isClosed_closure (fun x hx => hUS hx) hC hN' hCN' ((hA 0).mono hN'N)
    fun x hx => by rw [(hr₀ x hx).1, h₀ x (hN'N hx)]
  obtain ⟨r', hr', hrU', -⟩ := TangentData.exists_fourth_form (D := D) (b := b) hν hB'
    (K := closure U') isClosed_closure (fun x hx => hUS' hx) hC hN' hCN' ((hA 0).mono hN'N)
    fun x hx => by rw [(hr₀ x hx).2, h₀ x (hN'N hx)]
  obtain ⟨l, hl0, hl1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) I
    (hU'.isClosed_compl.union hC) hU.isClosed_compl (disjoint_compl_right_iff_subset.2
      (union_subset (fun x hx => not_not.1 fun h => hx (hSU' h)) fun x hx => hSU (.inr hx)))
  refine ⟨fun x => D.consCoframe x (r x) (B x), fun x => D.consCoframe x (r' x) (B' x), U, U', l,
    hU, hU', eq_univ_of_forall fun x => ?_, fun x =>
      TangentData.isSmoothCoframeAt_consCoframe (hr x) (hB x), fun x =>
      TangentData.isSmoothCoframeAt_consCoframe (hr' x) (hB' x), fun x hx =>
      hrU x (subset_closure hx), fun x hx => hrU' x (subset_closure hx), l.contMDiff,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · exact (em (x ∈ U)).imp id fun h => hSU' h
  · refine not_not.1 fun hxU => notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    exact (hl1.filter_mono (nhds_le_nhdsSet hxU)).mono fun y hy => by simp [hy]
  · refine not_not.1 fun hxU => notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    exact hl0.filter_mono (nhds_le_nhdsSet (subset_union_left hxU))
  · exact (congrArg (fun r => D.consCoframe x r (B x)) (hrC x hx)).trans (hr₀ x (hCN' hx)).1
  · exact hl0.filter_mono (nhds_le_nhdsSet (subset_union_right hx))

end Manifold

end
