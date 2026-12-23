import Canon.LanglandsSatake.GraphAmbient
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WindowSpan
import Canon.Lemmas.LanglandsStatement.Satake.ArcWindow
import Canon.LanglandsStatement.Satake.LoopPoint.Sanity

/-!
# Tests of the graphs of bounded loops

The open set consists of the subspaces mapping onto the first window and injectively to the
second; the graph of a loop carries the window of `h` to the window of the product; two loops have
one graph exactly when they differ by a loop congruent to one; in
the multiplicative group the graphs are lower triangular in powers of `t`, so an upper triangular
graph is off the locus.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement
open scoped Matrix

namespace LanglandsSatake.GraphAmbientTests

section Opens

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {ι κ : Type u} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
/-- A basic open contains the point of a frame exactly when the minor is invertible. -/
theorem chartPoint_mem_basicOpen_iff {d : ℕ} (F : Matrix (Fin d) (ι ⊕ κ) K)
    {J₀ : Fin d → ι ⊕ κ} (h₀ : IsUnit (F.submatrix id J₀).det) (J : Fin d → ι ⊕ κ)
    (x : PrimeSpectrum K) :
    Grassmannian.chartPoint (k := k) F J₀ h₀ x ∈
        Proj.basicOpen (Grassmannian.grading k _ _) (Grassmannian.coordinate J) ↔
      IsUnit (F.submatrix id J).det := by
  have e := Grassmannian.chartPoint_preimage_basicOpen (k := k) F h₀ J
  have e' : Grassmannian.chartPoint (k := k) F J₀ h₀ x ∈
      Proj.basicOpen (Grassmannian.grading k _ _) (Grassmannian.coordinate J) ↔
      x ∈ PrimeSpectrum.basicOpen (F.submatrix id J).det := by
    rw [← e]
    exact Iff.rfl
  rw [e']
  refine ⟨fun hx => isUnit_iff_ne_zero.2 fun h => hx (by rw [h]; exact zero_mem _),
    fun h hx => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx h)⟩

/-- A frame gives a graph exactly when its span maps onto the first summand and injectively to
the second. -/
theorem chartPoint_mem_graphOpensOfDim_iff {d : ℕ} (F : Matrix (Fin d) (ι ⊕ κ) K)
    {J₀ : Fin d → ι ⊕ κ} (h₀ : IsUnit (F.submatrix id J₀).det) (x : PrimeSpectrum K) :
    Grassmannian.chartPoint (k := k) F J₀ h₀ x ∈ graphOpensOfDim k ι κ d ↔
      (∀ f : ι → K, ∃ v ∈ Submodule.span K (Set.range F.row), v ∘ Sum.inl = f) ∧
        ∀ v ∈ Submodule.span K (Set.range F.row), v ∘ Sum.inr = 0 → v = 0 := by
  classical
  have hli : LinearIndependent K F.row := by
    have h1 := (Matrix.linearIndependent_rows_iff_isUnit (A := F.submatrix id J₀)).2
      ((Matrix.isUnit_iff_isUnit_det _).2 h₀)
    exact LinearIndependent.of_comp (LinearMap.funLeft K K J₀) h1
  have hspan : ∀ v ∈ Submodule.span K (Set.range F.row), ∃ c : Fin d → K, c ᵥ* F = v := by
    intro v hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hv
    exact ⟨c, (Matrix.vecMul_eq_sum _ _).trans hc⟩
  constructor
  · rintro ⟨hr, hl⟩
    obtain ⟨J, hJ⟩ := TopologicalSpace.Opens.mem_iSup.1 hr
    obtain ⟨⟨J', hsub⟩, hJ'⟩ := TopologicalSpace.Opens.mem_iSup.1 hl
    have hJu := (chartPoint_mem_basicOpen_iff F h₀ _ x).1 hJ
    have hJ'u := (chartPoint_mem_basicOpen_iff F h₀ _ x).1 hJ'
    refine ⟨fun f => ?_, fun v hv hv0 => ?_⟩
    · let g : Fin d → K := fun i => Sum.elim f 0 (J' i)
      let c : Fin d → K := g ᵥ* (F.submatrix id J')⁻¹
      refine ⟨c ᵥ* F, (Submodule.mem_span_range_iff_exists_fun K).2 ⟨c, (Matrix.vecMul_eq_sum _ _).symm⟩, funext fun a => ?_⟩
      obtain ⟨i, hi⟩ := hsub a
      have hc : c ᵥ* F.submatrix id J' = g := by
        simp [c, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hJ'u]
      have h2 : (c ᵥ* F) (J' i) = g i := congr_fun hc i
      dsimp only [g] at h2
      rw [hi] at h2
      exact h2
    · obtain ⟨c, rfl⟩ := hspan v hv
      have hc : c ᵥ* F.submatrix id (Sum.inr ∘ J) = 0 := funext fun i => congr_fun hv0 (J i)
      have h3 : c = 0 := Matrix.vecMul_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).2 hJu) (hc.trans (Matrix.zero_vecMul _).symm)
      rw [h3, Matrix.zero_vecMul]
  · rintro ⟨hl, hr⟩
    obtain ⟨J, hJ⟩ := exists_minor_inr hli hr
    obtain ⟨J', hsub, hJ'⟩ := exists_minor_inl hli hl
    exact ⟨TopologicalSpace.Opens.mem_iSup.2 ⟨J, (chartPoint_mem_basicOpen_iff F h₀ _ x).2 hJ⟩,
      TopologicalSpace.Opens.mem_iSup.2
        ⟨⟨J', hsub⟩, (chartPoint_mem_basicOpen_iff F h₀ _ x).2 hJ'⟩⟩

/-- A point of one Grassmannian is in the open set of all exactly when it is in its own. -/
theorem latticeFactorι_mem_graphOpens_iff (d : Fin (Fintype.card (ι ⊕ κ) + 1))
    (z : Grassmannian.scheme k (ι ⊕ κ) d) :
    latticeFactorι k (ι ⊕ κ) d z ∈ graphOpens k ι κ ↔ z ∈ graphOpensOfDim k ι κ d := by
  refine ⟨fun hmem => ?_, fun hz => TopologicalSpace.Opens.mem_iSup.2 ⟨d, z, hz, rfl⟩⟩
  obtain ⟨d', z', hz', he⟩ := TopologicalSpace.Opens.mem_iSup.1 hmem
  have he' : latticeFactorι k (ι ⊕ κ) d' z' = latticeFactorι k (ι ⊕ κ) d z := he
  obtain rfl : d' = d := latticeFactorι_eq k (ι ⊕ κ) he'
  obtain rfl : z' = z := (latticeFactorι k (ι ⊕ κ) d').isOpenEmbedding.injective he'
  exact hz'

/-- The point of a frame of a subspace is a graph exactly when the subspace maps onto the first
summand and injectively to the second. -/
theorem chartPoint_mem_graphOpens_iff (W : Submodule K (ι ⊕ κ → K)) {d : ℕ}
    (hd : d < Fintype.card (ι ⊕ κ) + 1) (F : Matrix (Fin d) (ι ⊕ κ) K) {J₀ : Fin d → ι ⊕ κ}
    (h₀ : IsUnit (F.submatrix id J₀).det) (hF : Submodule.span K (Set.range F.row) = W)
    (x : PrimeSpectrum K) :
    latticeFactorι k (ι ⊕ κ) ⟨d, hd⟩ (Grassmannian.chartPoint (k := k) F J₀ h₀ x) ∈
        graphOpens k ι κ ↔
      (∀ f : ι → K, ∃ v ∈ W, v ∘ Sum.inl = f) ∧ ∀ v ∈ W, v ∘ Sum.inr = 0 → v = 0 := by
  subst hF
  exact (latticeFactorι_mem_graphOpens_iff ⟨d, hd⟩ _).trans
    (chartPoint_mem_graphOpensOfDim_iff F h₀ x)

/-- The point of a subspace is a graph exactly when the subspace maps onto the first summand and
injectively to the second. -/
theorem subspacePoint_mem_graphOpens_iff (W : Submodule K (ι ⊕ κ → K))
    (h : Module.finrank K W < Fintype.card (ι ⊕ κ) + 1) (x : PrimeSpectrum K) :
    (MatrixRealisation.subspacePoint (k := k) W h).left.base x ∈ graphOpens k ι κ ↔
      (∀ f : ι → K, ∃ v ∈ W, v ∘ Sum.inl = f) ∧ ∀ v ∈ W, v ∘ Sum.inr = 0 → v = 0 :=
  chartPoint_mem_graphOpens_iff W h _
    (Grassmannian.exists_frame W).choose_spec.choose_spec.1
    (Grassmannian.exists_frame W).choose_spec.choose_spec.2 x

/-- Any frame gives the point of a subspace. -/
theorem subspacePoint_left_eq (W : Submodule K (ι ⊕ κ → K))
    (h : Module.finrank K W < Fintype.card (ι ⊕ κ) + 1) {d : ℕ}
    (hd : d < Fintype.card (ι ⊕ κ) + 1) (e : Module.finrank K W = d)
    (F : Matrix (Fin d) (ι ⊕ κ) K) {J : Fin d → ι ⊕ κ} (hJ : IsUnit (F.submatrix id J).det)
    (hF : Submodule.span K (Set.range F.row) = W) :
    (MatrixRealisation.subspacePoint (k := k) W h).left =
      Grassmannian.chartPoint (k := k) F J hJ ≫ latticeFactorι k (ι ⊕ κ) ⟨d, hd⟩ := by
  subst e
  refine congrArg (· ≫ _) (Grassmannian.chartPoint_eq_of_span_eq _ _ ?_)
  rw [(Grassmannian.exists_frame _).choose_spec.choose_spec.2, hF]

/-- The zero subspace is no graph from a non-zero space. -/
theorem zero_not_mem_graphOpens [Nonempty ι]
    (h : Module.finrank K (⊥ : Submodule K (ι ⊕ κ → K)) < Fintype.card (ι ⊕ κ) + 1)
    (x : PrimeSpectrum K) :
    (MatrixRealisation.subspacePoint (k := k) (⊥ : Submodule K (ι ⊕ κ → K)) h).left.base x ∉
      graphOpens k ι κ := by
  rw [subspacePoint_mem_graphOpens_iff]
  rintro ⟨hl, -⟩
  obtain ⟨v, hv, he⟩ := hl fun _ => 1
  rw [(Submodule.mem_bot K).1 hv] at he
  obtain ⟨a⟩ := ‹Nonempty ι›
  exact zero_ne_one (α := K) (congr_fun he a)

/-- The whole space is no graph from a non-zero space. -/
theorem top_not_mem_graphOpens [Nonempty ι]
    (h : Module.finrank K (⊤ : Submodule K (ι ⊕ κ → K)) < Fintype.card (ι ⊕ κ) + 1)
    (x : PrimeSpectrum K) :
    (MatrixRealisation.subspacePoint (k := k) (⊤ : Submodule K (ι ⊕ κ → K)) h).left.base x ∉
      graphOpens k ι κ := by
  rw [subspacePoint_mem_graphOpens_iff]
  rintro ⟨-, hr⟩
  obtain ⟨a⟩ := ‹Nonempty ι›
  exact zero_ne_one (α := K)
    (congr_fun (hr (Sum.elim (fun _ => 1) 0) trivial rfl) (Sum.inl a)).symm

end Opens

section Graph

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  [Field K] [Algebra k K] {M N : ℕ} {g g' h : LoopGroup k H K}

/-- The matrix of a loop times that of its inverse. -/
theorem matrix_mul_matrix_inv (g : LoopGroup k H K) (j : Fin ρ.count) :
    ρ.matrix g j * ρ.matrix g⁻¹ j = 1 := by
  rw [← ρ.matrix_mul, mul_inv_cancel]
  exact HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)

/-- The window of a loop of level `N` consists of the vectors that the inverse carries to
power series. -/
theorem mem_window_iff (hg : ρ.IsBounded N g) (j : Fin ρ.count) (y : ρ.Slots j N → K) :
    y ∈ ρ.window N g j ↔
      ρ.matrix g⁻¹ j *ᵥ LaurentSeries.windowVec N (fun p => y ⟨p⟩) ∈ LaurentSeries.bound 0 := by
  have hb := (ρ.isBounded_iff N).1 hg j
  have h2 : ρ.matrix g⁻¹ j * ρ.matrix g j = 1 := by
    simpa using matrix_mul_matrix_inv ρ g⁻¹ j
  rw [← LaurentSeries.mem_span_truncatedColumns_iff (matrix_mul_matrix_inv ρ g j) h2 hb.1 hb.2]
  let e : (Fin (ρ.size j) × Fin (2 * N) → K) ≃ₗ[K] (ρ.Slots j N → K) :=
    LinearEquiv.funCongrLeft K K Equiv.ulift
  have hw : ρ.window N g j = (Submodule.span K
      (Set.range (LaurentSeries.truncatedColumn N (ρ.matrix g j)))).map e.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hw, Submodule.mem_map_equiv]
  rfl

/-- Levels add under products. -/
theorem isBounded_mul (hg : ρ.IsBounded N g) (hh : ρ.IsBounded M h) :
    ρ.IsBounded (M + N) (g * h) := by
  rw [MatrixRealisation.isBounded_iff] at hg hh ⊢
  refine fun j => ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [ρ.matrix_mul, Matrix.mul_apply]
    refine LaurentSeries.mem_degreeGE.1 (sum_mem fun c _ => ?_)
    exact LaurentSeries.degreeGE_anti (by omega)
      (LaurentSeries.mul_mem_degreeGE ((hg j).1 a c) ((hh j).1 c b))
  · rw [mul_inv_rev, ρ.matrix_mul, Matrix.mul_apply]
    refine LaurentSeries.mem_degreeGE.1 (sum_mem fun c _ => ?_)
    exact LaurentSeries.degreeGE_anti (by omega)
      (LaurentSeries.mul_mem_degreeGE ((hh j).2 a c) ((hg j).2 c b))

/-- The graph of `g` carries the window of `h` exactly to the window of `g * h`. -/
theorem exists_mem_window_iff (hg : ρ.IsBounded N g) (hh : ρ.IsBounded M h) (j : Fin ρ.count)
    (w : ρ.Slots j (M + N) → K) :
    (∃ v ∈ ρ.window M h j, Sum.elim v w ∈ graphWindow ρ M (M + N) g j) ↔
      w ∈ ρ.window (M + N) (g * h) j := by
  have hgb := (ρ.isBounded_iff N).1 hg j
  have hhb := (ρ.isBounded_iff M).1 hh j
  have hghb := (ρ.isBounded_iff (M + N)).1 (isBounded_mul ρ hg hh) j
  constructor
  · rintro ⟨v, hv, hvw⟩
    obtain ⟨P, hP, he⟩ := Submodule.mem_map.1 hvw
    have hv' : LaurentSeries.truncate M P = fun p => v ⟨p⟩ :=
      funext fun p => congr_fun he (Sum.inl ⟨p⟩)
    have hw' : LaurentSeries.truncate (M + N) (ρ.matrix g j *ᵥ P) = fun p => w ⟨p⟩ :=
      funext fun p => congr_fun he (Sum.inr ⟨p⟩)
    rw [mem_window_iff ρ hh, ← hv'] at hv
    have h1 : ρ.matrix h⁻¹ j *ᵥ P ∈ LaurentSeries.bound 0 := by
      have := add_mem (LaurentSeries.mulVec_mem_bound hhb.2 (q := 0) (by omega)
        (LaurentSeries.sub_windowVec_truncate_mem hP)) hv
      rwa [← Matrix.mulVec_add, sub_add_cancel] at this
    have hgP : ρ.matrix g j *ᵥ P ∈ LaurentSeries.bound (-(M + N : ℕ) : ℤ) :=
      LaurentSeries.mulVec_mem_bound hgb.1 (by omega) hP
    rw [mem_window_iff ρ (isBounded_mul ρ hg hh), ← hw']
    have h2 : ρ.matrix (g * h)⁻¹ j *ᵥ (ρ.matrix g j *ᵥ P) ∈ LaurentSeries.bound 0 := by
      rwa [Matrix.mulVec_mulVec, ← ρ.matrix_mul, mul_inv_rev, inv_mul_cancel_right]
    have := sub_mem h2 (LaurentSeries.mulVec_mem_bound hghb.2 (q := 0) (by omega)
      (LaurentSeries.sub_windowVec_truncate_mem hgP))
    rwa [← Matrix.mulVec_sub, sub_sub_cancel] at this
  · intro hw
    rw [mem_window_iff ρ (isBounded_mul ρ hg hh)] at hw
    set W := LaurentSeries.windowVec (M + N) (fun p => w ⟨p⟩) with hW
    let P := ρ.matrix g⁻¹ j *ᵥ W
    have h1 : ρ.matrix h⁻¹ j *ᵥ P ∈ LaurentSeries.bound 0 := by
      rwa [mul_inv_rev, ρ.matrix_mul, ← Matrix.mulVec_mulVec] at hw
    have hP : P ∈ LaurentSeries.bound (-M : ℤ) := by
      have := LaurentSeries.mulVec_mem_bound hhb.1 (q := -(M : ℤ)) (by omega) h1
      rwa [Matrix.mulVec_mulVec, matrix_mul_matrix_inv, Matrix.one_mulVec] at this
    refine ⟨fun p => LaurentSeries.truncate M P p.down, ?_, P, hP, ?_⟩
    · rw [mem_window_iff ρ hh]
      have := sub_mem h1 (LaurentSeries.mulVec_mem_bound hhb.2 (q := 0) (by omega)
        (LaurentSeries.sub_windowVec_truncate_mem hP))
      rwa [← Matrix.mulVec_sub, sub_sub_cancel] at this
    · refine funext fun p => ?_
      rcases p with p | p
      · rfl
      · have : ρ.matrix g j *ᵥ P = W := by
          rw [Matrix.mulVec_mulVec, matrix_mul_matrix_inv, Matrix.one_mulVec]
        exact (congrArg (fun v => LaurentSeries.truncate (M + N) v p.down) this).trans
          (congr_fun (LaurentSeries.truncate_windowVec _) p.down)

/-- A loop congruent to one modulo `t^{2M}` in a representation. -/
def IsCongruentOne (M : ℕ) (u : LoopGroup k H K) (j : Fin ρ.count) : Prop :=
  ∀ a b, ρ.matrix u j a b - (1 : Matrix _ _ (LaurentSeries K)) a b ∈
    LaurentSeries.degreeGE (2 * M : ℤ)

/-- A graph inside another: the loops differ by one congruent to one. -/
theorem graphWindow_le_iff (hg : ρ.IsBounded N g) (hg' : ρ.IsBounded N g') (j : Fin ρ.count) :
    graphWindow ρ M (M + N) g' j ≤ graphWindow ρ M (M + N) g j ↔
      IsCongruentOne ρ M (g⁻¹ * g') j := by
  have hgb := (ρ.isBounded_iff N).1 hg j
  have hg'b := (ρ.isBounded_iff N).1 hg' j
  set u := ρ.matrix (g⁻¹ * g') j with hu
  constructor
  · intro hle a b
    let P : Fin (ρ.size j) → LaurentSeries K := Pi.single b (HahnSeries.single (-M : ℤ) 1)
    have hP : P ∈ LaurentSeries.bound (-M : ℤ) := fun i => by
      rcases eq_or_ne i b with rfl | hi
      · simpa [P] using LaurentSeries.single_mem_degreeGE (-M : ℤ) (1 : K)
      · simp [P, Pi.single_eq_of_ne hi]
    obtain ⟨P', hP', he⟩ := Submodule.mem_map.1 (hle (Submodule.mem_map_of_mem hP))
    have hd : P' - P ∈ LaurentSeries.bound (M : ℤ) := fun i m hm => by
      rcases lt_or_ge m (-M : ℤ) with h' | h'
      · exact sub_mem hP' hP i m h'
      · have := congr_fun he (Sum.inl ⟨i, ⟨(m + M).toNat, by omega⟩⟩)
        simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl] at this
        rw [show (((m + M).toNat : ℕ) : ℤ) - M = m by omega] at this
        simp [this]
    have hQ : ρ.matrix g j *ᵥ P' - ρ.matrix g' j *ᵥ P ∈ LaurentSeries.bound ((M + N : ℕ) : ℤ) :=
      fun i m hm => by
        rcases lt_or_ge m (-((M + N : ℕ) : ℤ)) with h' | h'
        · exact sub_mem (LaurentSeries.mulVec_mem_bound hgb.1 (by omega) hP')
            (LaurentSeries.mulVec_mem_bound hg'b.1 (by omega) hP) i m h'
        · have := congr_fun he (Sum.inr ⟨i, ⟨(m + (M + N : ℕ)).toNat, by omega⟩⟩)
          simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr,
            LaurentSeries.mulVecLinear_apply] at this
          rw [show (((m + (M + N : ℕ)).toNat : ℕ) : ℤ) - (M + N : ℕ) = m by omega] at this
          simp [this]
    have h1 : P' - u *ᵥ P ∈ LaurentSeries.bound (M : ℤ) := by
      have := LaurentSeries.mulVec_mem_bound hgb.2 (q := (M : ℤ)) (by omega) hQ
      rwa [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← ρ.matrix_mul,
        ← ρ.matrix_mul, inv_mul_cancel, ← hu,
        show ρ.matrix (1 : LoopGroup k H K) j = 1 from
          HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j), Matrix.one_mulVec] at this
    have h2 : (u - 1) *ᵥ P ∈ LaurentSeries.bound (M : ℤ) := by
      have := sub_mem hd h1
      rwa [sub_sub_sub_cancel_left,
        show u *ᵥ P - P = (u - 1) *ᵥ P by rw [Matrix.sub_mulVec, Matrix.one_mulVec]] at this
    intro m hm
    have := h2 a (m - M) (by omega)
    rw [show m - M = m + (-M : ℤ) by ring, Matrix.mulVec_single] at this
    simpa [HahnSeries.coeff_mul_single_add] using this
  · intro hc
    rintro _ ⟨P, hP, rfl⟩
    have hd : (u - 1) *ᵥ P ∈ LaurentSeries.bound (M : ℤ) :=
      LaurentSeries.mulVec_mem_bound (fun a b => hc a b) (by omega) hP
    refine ⟨u *ᵥ P, ?_, funext fun p => ?_⟩
    · have := add_mem (LaurentSeries.bound_anti (m := (-M : ℤ)) (by omega) hd) hP
      rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel] at this
    · rcases p with p | p
      · have := hd p.down.1 ((p.down.2.1 : ℤ) - M) (by omega)
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, HahnSeries.coeff_sub,
          sub_eq_zero] at this
        exact this
      · have : ρ.matrix g j *ᵥ (u *ᵥ P) = ρ.matrix g' j *ᵥ P := by
          rw [Matrix.mulVec_mulVec, hu, ← ρ.matrix_mul, mul_inv_cancel_left]
        exact congrArg (fun v => (v p.down.1).coeff ((p.down.2.1 : ℤ) - (M + N : ℕ))) this

/-- Two loops have one graph exactly when they differ, either way, by one congruent to one. -/
theorem graphWindow_eq_iff (hg : ρ.IsBounded N g) (hg' : ρ.IsBounded N g') (j : Fin ρ.count) :
    graphWindow ρ M (M + N) g j = graphWindow ρ M (M + N) g' j ↔
      IsCongruentOne ρ M (g⁻¹ * g') j ∧ IsCongruentOne ρ M (g'⁻¹ * g) j := by
  rw [← graphWindow_le_iff ρ hg hg', ← graphWindow_le_iff ρ hg' hg]
  exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

end Graph

section Locus

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The points of loops of the level lie in the locus. -/
theorem graphPoint_mem_loopGraphLocus (M N : ℕ) (g : LoopGroup k H k) (hg : ρ.IsBounded N g) :
    (graphPoint ρ M N g hg).left.base (IsLocalRing.closedPoint k) ∈ loopGraphLocus ρ M N :=
  subset_closure ⟨⟨g, hg⟩, rfl⟩

/-- The identity has every level, so the locus is not empty. -/
theorem loopGraphLocus_nonempty (M N : ℕ) : (loopGraphLocus ρ M N).Nonempty := by
  have h : ρ.IsBounded N (1 : LoopGroup k H k) := by
    simpa using LanglandsStatement.Satake.LoopPointTests.isBounded_arc ρ N (1 : ArcGroup k H k)
  exact ⟨_, graphPoint_mem_loopGraphLocus ρ M N 1 h⟩

end Locus

section Properties

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The graph ambient is smooth. -/
theorem smooth_graphAmbient_hom (M L : ℕ) : Smooth (graphAmbient ρ M L).hom :=
  smooth_graphAmbient ρ M L

/-- **The points of the graph ambient**: a family of subspaces gives a point exactly when each
maps onto `W_M` and meets `W_M × 0` only in zero. -/
theorem exists_graphAmbient_point_iff {K : Type u} [Field K] [Algebra k K] (M L : ℕ)
    (S : ∀ j, Submodule K (ρ.Slots j M ⊕ ρ.Slots j L → K))
    (hS : ∀ j, Module.finrank K (S j) < Fintype.card (ρ.Slots j M ⊕ ρ.Slots j L) + 1) :
    (∃ p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ graphAmbient ρ M L, ∀ j,
        p ≫ Pi.π _ j ≫ graphFactorι k (ρ.Slots j M) (ρ.Slots j L) =
          MatrixRealisation.subspacePoint (k := k) (S j) (hS j)) ↔
      ∀ j, (∀ f, ∃ v ∈ S j, v ∘ Sum.inl = f) ∧ ∀ v ∈ S j, v ∘ Sum.inr = 0 → v = 0 := by
  refine ⟨fun ⟨p, hp⟩ j => ?_, fun h => ⟨Pi.lift fun j => liftGraphFactor
    (MatrixRealisation.subspacePoint (k := k) (S j) (hS j))
    (fun x => (subspacePoint_mem_graphOpens_iff _ (hS j) x).2 (h j)), fun j => ?_⟩⟩
  · refine (subspacePoint_mem_graphOpens_iff (k := k) _ (hS j) (IsLocalRing.closedPoint K)).1 ?_
    rw [← hp j]
    exact (Scheme.Opens.range_ι _).le ⟨(p ≫ Pi.π _ j).left.base (IsLocalRing.closedPoint K), rfl⟩
  · simp only [graphAmbient, limit.lift_π_assoc, Fan.mk_π_app]
    exact liftGraphFactor_comp _ _

end Properties

section MultiplicativeGroup

open LanglandsStatement.Satake.LoopPointTests

variable (k : Type) [Field k]

/-- The standard realisation of the multiplicative group, with visible size. -/
@[reducible]
def gm : MatrixRealisation k (LaurentPolynomial k) :=
  ⟨1, fun _ => 1, fun _ _ _ => LaurentPolynomial.T 1, (standard k).isComatrix,
    (standard k).generates⟩

/-- The loops `1` and `t` have different graphs at level one. -/
theorem graphWindow_loopT_ne :
    graphWindow (gm k) 1 (1 + 1) (loopT k) (0 : Fin 1) ≠
      graphWindow (gm k) 1 (1 + 1) (1 : LoopGroup k (LaurentPolynomial k) k) (0 : Fin 1) := by
  intro h
  have h1 : (gm k).IsBounded 1 (1 : LoopGroup k (LaurentPolynomial k) k) := by
    simpa using isBounded_arc (gm k) 1 (1 : ArcGroup k (LaurentPolynomial k) k)
  have hc := ((graphWindow_eq_iff (gm k) h1 (isBounded_one_loopT k) (0 : Fin 1)).1 h.symm).1
  rw [inv_one, one_mul] at hc
  have h0 : ((loopT k).val.ofConv (LaurentPolynomial.T 1) -
      (1 : Matrix (Fin 1) (Fin 1) (LaurentSeries k)) 0 0).coeff 0 = 0 := hc 0 0 0 (by norm_num)
  simp [loopT_T] at h0

/-- The two vectors spanning an upper triangular graph: the image of `t⁰` has a part in degree
`-1`. -/
def upperVector (s : Fin 2) :
    (gm k).Slots (0 : Fin 1) 1 ⊕ (gm k).Slots (0 : Fin 1) (1 + 0) → k :=
  Sum.elim (fun p => if p.down.2.1 = s.1 then 1 else 0)
    (fun p => if p.down.2.1 ≤ s.1 then 1 else 0)

/-- The upper triangular graph. -/
def upperWindow :
    Submodule k ((gm k).Slots (0 : Fin 1) 1 ⊕ (gm k).Slots (0 : Fin 1) (1 + 0) → k) :=
  Submodule.span k (Set.range (upperVector k))

/-- The column of the first summand in degree `-1` and of the second in degree `-1`. -/
def corner : Fin 2 → (gm k).Slots (0 : Fin 1) 1 ⊕ (gm k).Slots (0 : Fin 1) (1 + 0) :=
  ![Sum.inl ⟨((0 : Fin 1), (0 : Fin 2))⟩, Sum.inr ⟨((0 : Fin 1), (0 : Fin 2))⟩]

/-- The corner minor of the upper triangular graph is one. -/
theorem det_upperVector : ((Matrix.of (upperVector k)).submatrix id (corner k)).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [upperVector, corner]

theorem upperWindow_isGraph :
    (∀ f, ∃ v ∈ upperWindow k, v ∘ Sum.inl = f) ∧
      ∀ v ∈ upperWindow k, v ∘ Sum.inr = 0 → v = 0 := by
  refine ⟨fun f => ⟨∑ s : Fin 2, f ⟨((0 : Fin 1), s)⟩ • upperVector k s,
    Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩),
    funext fun p => ?_⟩, fun v hv h => ?_⟩
  · obtain ⟨(a : Fin 1), (s : Fin 2)⟩ := p
    fin_cases a
    fin_cases s <;> simp [upperVector]
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hv
    have e1 := congr_fun h ⟨((0 : Fin 1), (1 : Fin 2))⟩
    have e0 := congr_fun h ⟨((0 : Fin 1), (0 : Fin 2))⟩
    simp [Fin.sum_univ_two, upperVector] at e0 e1
    rw [e1, add_zero] at e0
    simp [Fin.sum_univ_two, e0, e1]

/-- For the multiplicative group the upper triangular space is a point of the graph ambient of
`W_1 × W_1`. -/
theorem exists_graphAmbient_gm_point :
    ∃ p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
      graphAmbient (gm k) 1 (1 + 0),
        p ≫ Pi.π _ (0 : Fin 1) ≫ graphFactorι k _ _ =
          MatrixRealisation.subspacePoint (k := k) (upperWindow k)
            (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans (by simp))) := by
  obtain ⟨p, hp⟩ := (exists_graphAmbient_point_iff (gm k) 1 (1 + 0)
    (fun j => match j with | ⟨0, _⟩ => upperWindow k)
    (fun j => Nat.lt_succ_of_le ((Submodule.finrank_le _).trans (by simp)))).2
    (fun j => match j with | ⟨0, _⟩ => upperWindow_isGraph k)
  exact ⟨p, hp (0 : Fin 1)⟩

/-- The zero space of `W_1 × W_1` is no point of it: it does not map onto the first window. -/
theorem not_exists_graphAmbient_gm_bot :
    ¬ ∃ p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
      graphAmbient (gm k) 1 (1 + 0), ∀ j, p ≫ Pi.π _ j ≫ graphFactorι k _ _ =
        MatrixRealisation.subspacePoint (k := k)
          (⊥ : Submodule k ((gm k).Slots j 1 ⊕ (gm k).Slots j (1 + 0) → k)) (by simp) := fun h => by
  obtain ⟨hl, -⟩ := (exists_graphAmbient_point_iff (gm k) 1 (1 + 0) _ _).1 h (0 : Fin 1)
  obtain ⟨v, hv, hf⟩ := hl fun _ => 1
  rw [(Submodule.mem_bot k).1 hv] at hf
  exact zero_ne_one (α := k) (congr_fun hf ⟨((0 : Fin 1), (0 : Fin 2))⟩)

/-- The whole space is no point of it: it meets the first window outside zero. -/
theorem not_exists_graphAmbient_gm_top :
    ¬ ∃ p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
      graphAmbient (gm k) 1 (1 + 0), ∀ j, p ≫ Pi.π _ j ≫ graphFactorι k _ _ =
        MatrixRealisation.subspacePoint (k := k)
          (⊤ : Submodule k ((gm k).Slots j 1 ⊕ (gm k).Slots j (1 + 0) → k)) (by simp) := fun h => by
  obtain ⟨-, hr⟩ := (exists_graphAmbient_point_iff (gm k) 1 (1 + 0) _ _).1 h (0 : Fin 1)
  exact zero_ne_one (α := k) (congr_fun (hr (Sum.elim (fun _ => 1) 0) trivial rfl)
    (Sum.inl ⟨((0 : Fin 1), (0 : Fin 2))⟩)).symm

/-- The open set of the graphs whose corner minor does not vanish. -/
def cornerOpens : (graphAmbient (gm k) 1 (1 + 0)).left.Opens :=
  (Pi.π (fun j => graphFactor k ((gm k).Slots j 1) ((gm k).Slots j (1 + 0))) (0 : Fin 1) ≫
      graphFactorι k ((gm k).Slots (0 : Fin 1) 1) ((gm k).Slots (0 : Fin 1) (1 + 0))).left ⁻¹ᵁ
    (latticeFactorι k _ ⟨2, by simp⟩ ''ᵁ
      Proj.basicOpen (Grassmannian.grading k _ 2) (Grassmannian.coordinate (corner k)))

/-- The corner minor vanishes on the graph of every loop of level zero. -/
theorem not_corner (g : LoopGroup k (LaurentPolynomial k) k) (hg : (gm k).IsBounded 0 g)
    (z : Grassmannian.scheme k ((gm k).Slots (0 : Fin 1) 1 ⊕
      (gm k).Slots (0 : Fin 1) (1 + 0)) 2)
    (hz : z ∈ Proj.basicOpen (Grassmannian.grading k _ 2) (Grassmannian.coordinate (corner k)))
    (he : latticeFactorι k _ ⟨2, by simp⟩ z =
      (MatrixRealisation.subspacePoint (k := k) (graphWindow (gm k) 1 (1 + 0) g (0 : Fin 1))
        (finrank_graphWindow_lt _ _ _ _ _)).left.base (IsLocalRing.closedPoint k)) : False := by
  set W := graphWindow (gm k) 1 (1 + 0) g (0 : Fin 1) with hW
  have h2 : Module.finrank k W = 2 := (congrArg Fin.val (latticeFactorι_eq k _ he)).symm
  have hframe := Grassmannian.exists_frame W
  rw [h2] at hframe
  obtain ⟨F, J, hJ, hF⟩ := hframe
  rw [subspacePoint_left_eq (k := k) W _ (by simp) h2 F hJ hF] at he
  have hzF := (latticeFactorι k _ _).isOpenEmbedding.injective he
  rw [hzF] at hz
  have hu := (chartPoint_mem_basicOpen_iff F hJ (corner k) _).1 hz
  let P : Fin 1 → LaurentSeries k := Pi.single 0 (HahnSeries.single 0 1)
  let v := graphMap (gm k) 1 (1 + 0) g (0 : Fin 1) P
  have hv : v ∈ W := Submodule.mem_map_of_mem fun i => by
    fin_cases i
    intro m hm
    simp only [P]
    exact HahnSeries.coeff_single_of_ne (by omega)
  rw [← hF] at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hv
  have hc' : c ᵥ* F = v := (Matrix.vecMul_eq_sum _ _).trans hc
  have hzero : c ᵥ* F.submatrix id (corner k) = 0 := funext fun i => by
    change (c ᵥ* F) (corner k i) = 0
    rw [hc']
    fin_cases i
    · simp [v, graphMap, P, corner]
    · have hg0 := (hg (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) (-1) (by simp)).1
      simpa [v, graphMap, P, corner, LaurentSeries.mulVecLinear_apply, Matrix.mulVec_single,
        MatrixRealisation.matrix, HahnSeries.coeff_mul_single_zero] using hg0
  have h0 : c = 0 := Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 hu) (hzero.trans (Matrix.zero_vecMul _).symm)
  rw [h0, Matrix.zero_vecMul] at hc'
  have h1 := congr_fun hc' (Sum.inl ⟨((0 : Fin 1), (1 : Fin 2))⟩)
  simp [v, graphMap, P] at h1

/-- The point of the upper triangular graph. -/
def upperPoint : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
    graphAmbient (gm k) 1 (1 + 0) :=
  Pi.lift fun j =>
    match j with
    | ⟨0, _⟩ => liftGraphFactor
        (MatrixRealisation.subspacePoint (k := k) (upperWindow k)
          (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans (by simp))))
        fun x => (subspacePoint_mem_graphOpens_iff _ _ x).2 (upperWindow_isGraph k)

/-- The open set at a point with values in the field. -/
theorem cornerOpens_mem (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
    graphAmbient (gm k) 1 (1 + 0)) {x : PrimeSpectrum k} :
    p.left.base x ∈ cornerOpens k ↔
      (p ≫ Pi.π (fun j => graphFactor k ((gm k).Slots j 1) ((gm k).Slots j (1 + 0))) (0 : Fin 1) ≫
        graphFactorι k ((gm k).Slots (0 : Fin 1) 1) ((gm k).Slots (0 : Fin 1) (1 + 0))).left.base x ∈
        latticeFactorι k _ ⟨2, by simp⟩ ''ᵁ
          Proj.basicOpen (Grassmannian.grading k _ 2) (Grassmannian.coordinate (corner k)) :=
  Iff.rfl

/-- Not every graph is in the locus: the loops of level zero have lower triangular graphs. -/
theorem loopGraphLocus_ne_univ : loopGraphLocus (gm k) 1 0 ≠ Set.univ := by
  intro huniv
  set x := IsLocalRing.closedPoint k
  let f : ∀ (T : Over (Spec (CommRingCat.of k))), (T ⟶ graphAmbient (gm k) 1 (1 + 0)) →
      (T ⟶ latticeFactor k _) := fun T p => p ≫ Pi.π _ (0 : Fin 1) ≫
    graphFactorι k ((gm k).Slots (0 : Fin 1) 1) ((gm k).Slots (0 : Fin 1) (1 + 0))
  have hspanU : Submodule.span k (Set.range (Matrix.of (upperVector k)).row) = upperWindow k := rfl
  have hliU : LinearIndependent k (upperVector k) := by
    have h1 := (Matrix.linearIndependent_rows_iff_isUnit
      (A := (Matrix.of (upperVector k)).submatrix id (corner k))).2
      ((Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_upperVector]; exact isUnit_one))
    exact LinearIndependent.of_comp (LinearMap.funLeft k k (corner k)) h1
  have hmem : (upperPoint k).left.base x ∈ cornerOpens k := by
    have he : (f _ (upperPoint k)).left = Grassmannian.chartPoint (k := k)
        (Matrix.of (upperVector k)) (corner k) (by rw [det_upperVector]; exact isUnit_one) ≫
          latticeFactorι k _ ⟨2, by simp⟩ := by
      have hfin : Module.finrank k (upperWindow k) = 2 :=
        (finrank_span_eq_card hliU).trans (Fintype.card_fin 2)
      simp only [f, upperPoint, graphAmbient, limit.lift_π_assoc, Fan.mk_π_app]
      erw [liftGraphFactor_comp]
      exact subspacePoint_left_eq (k := k) (upperWindow k) _ (by simp) hfin
        (Matrix.of (upperVector k)) (J := corner k) (by rw [det_upperVector]; exact isUnit_one)
        hspanU
    refine (cornerOpens_mem k _).2 ?_
    rw [he]
    refine ⟨Grassmannian.chartPoint (k := k) (Matrix.of (upperVector k)) (corner k)
      (by rw [det_upperVector]; exact isUnit_one) x, ?_, rfl⟩
    exact (chartPoint_mem_basicOpen_iff _ _ _ x).2 (by rw [det_upperVector]; exact isUnit_one)
  have hx : (upperPoint k).left.base x ∈ loopGraphLocus (gm k) 1 0 :=
    huniv.symm ▸ Set.mem_univ _
  obtain ⟨_, hV, ⟨g, hg⟩, rfl⟩ :=
    mem_closure_iff.1 hx _ (cornerOpens k).isOpen hmem
  replace hV := (cornerOpens_mem k _).1 hV
  obtain ⟨z, hz, he⟩ := hV
  have hp : (f _ (graphPoint (gm k) 1 0 g hg)).left =
      (MatrixRealisation.subspacePoint (k := k) (graphWindow (gm k) 1 (1 + 0) g (0 : Fin 1))
        (finrank_graphWindow_lt _ _ _ _ _)).left := by
    simp only [f, graphPoint, graphAmbient, limit.lift_π_assoc, Fan.mk_π_app]
    erw [liftGraphFactor_comp]
  exact not_corner k g hg z hz (he.trans (congrArg (fun m => m.base x) hp))

/-- The graph of `t` from level zero to level one lies in the locus of level one. -/
theorem graphPoint_loopT_mem :
    (graphPoint (standard k) 0 1 (loopT k) (isBounded_one_loopT k)).left.base
        (IsLocalRing.closedPoint k) ∈ loopGraphLocus (standard k) 0 1 :=
  graphPoint_mem_loopGraphLocus (standard k) 0 1 _ _

/-- In the conjugate of `diag(t, t²)` the graph of `t` at levels `0`, `2` is the lattice spanned
by the columns: it contains `t e₀`. -/
theorem single_mem_graphWindow_skew :
    (Sum.elim 0 (Pi.single ⟨((0 : Fin 2), (3 : Fin (2 * (0 + 2))))⟩ 1) :
        (skew k).Slots (0 : Fin 1) 0 ⊕ (skew k).Slots (0 : Fin 1) (0 + 2) → k) ∈
      graphWindow (skew k) 0 (0 + 2) (loopT k) (0 : Fin 1) := by
  refine ⟨Pi.single (0 : Fin 2) 1, fun i m hm => ?_, funext fun p => ?_⟩
  · fin_cases i
    · simp [show m ≠ 0 by omega]
    · simp
  · obtain ⟨(_ : Fin 2), s⟩ | ⟨(a : Fin 2), (s : Fin 4)⟩ := p
    · exact s.elim0
    · fin_cases a
      · change (((skew k).matrix (loopT k) (0 : Fin 1) *ᵥ Pi.single (0 : Fin 2) 1) 0).coeff _ = _
        rw [Matrix.mulVec_single_one]
        change ((loopT k).val.ofConv (LaurentPolynomial.T 1)).coeff _ = _
        rw [loopT_T]
        fin_cases s <;> simp [ULift.ext_iff, Prod.ext_iff]
      · change (((skew k).matrix (loopT k) (0 : Fin 1) *ᵥ Pi.single (0 : Fin 2) 1) 1).coeff _ = _
        rw [Matrix.mulVec_single_one]
        change ((loopT k).val.ofConv (0 : LaurentPolynomial k)).coeff _ = _
        rw [map_zero]
        simp [ULift.ext_iff, Prod.ext_iff]

end MultiplicativeGroup

end LanglandsSatake.GraphAmbientTests

end
