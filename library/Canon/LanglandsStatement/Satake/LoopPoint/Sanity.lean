import Canon.LanglandsStatement.Satake.LoopPoint
import Canon.LanglandsStatement.Satake.Realisation
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.Descent
import Canon.Lemmas.LanglandsStatement.GLTwoSchubertBoundary
import Canon.Lemmas.LanglandsStatement.Satake.ArcWindow
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests of bounded loops and their points

Levels: arcs have every level, levels increase and every loop has one, inversion keeps them,
and level `N` means that the lattice lies between `tᴺ Λ₀` and `t⁻ᴺ Λ₀`; `tᵐ` has level `N`
exactly for `|m| ≤ N`.

Points: two bounded loops give one point exactly when they differ by an arc, and the subspace of
a point is stable under `t`; the points of the identity, of the powers of `t`, of `t` in a
conjugate of `diag(t, t²)` and of the unipotent loops `[[1, c t⁻¹], [0, 1]]` of `GL₂` are
computed.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped Matrix

namespace LanglandsStatement.Satake.LoopPointTests

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {K : Type u} [Field K] [Algebra k K]

/-- The value of an arc as a loop. -/
theorem toLoopGroup_apply (g : ArcGroup k H K) (x : H) :
    (ArcGroup.toLoopGroup k H K g).val.ofConv x =
      HahnSeries.ofPowerSeries ℤ K (g.val.ofConv x) :=
  rfl

/-- Arcs have every level. -/
theorem isBounded_arc (N : ℕ) (g : ArcGroup k H K) :
    ρ.IsBounded N (ArcGroup.toLoopGroup k H K g) := by
  intro j a b n hn
  have : n < 0 := by omega
  constructor <;> rw [toLoopGroup_apply, PowerSeries.coeff_coe, if_pos this]

/-- A vector `tⁱ ρ(g) e_b` of the window. -/
theorem vector_mem_window (N : ℕ) (g : LoopGroup k H K) (j : Fin ρ.count)
    (b : Fin (ρ.size j)) (i : ℕ) :
    (fun p : ρ.Slots j N => (ρ.matrix g j p.down.1 b).coeff ((p.down.2.1 : ℤ) - N - i)) ∈
      ρ.window N g j :=
  Submodule.subset_span ⟨(b, i), rfl⟩

/-- A loop of level `N` times an arc has its window inside that of the loop. -/
theorem window_mul_arc_le (N : ℕ) (g : LoopGroup k H K) (hg : ρ.IsBounded N g)
    (h : ArcGroup k H K) (j : Fin ρ.count) :
    ρ.window N (g * ArcGroup.toLoopGroup k H K h) j ≤ ρ.window N g j := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨b, i⟩, rfl⟩
  have key : (fun p : ρ.Slots j N => (ρ.matrix (g * ArcGroup.toLoopGroup k H K h) j p.down.1 b).coeff
        ((p.down.2.1 : ℤ) - N - i)) =
      ∑ c, ∑ m ∈ Finset.range (2 * N), PowerSeries.coeff m (h.val.ofConv (ρ.coeff j c b)) •
        fun p : ρ.Slots j N => (ρ.matrix g j p.down.1 c).coeff
          ((p.down.2.1 : ℤ) - N - ((i + m : ℕ) : ℤ)) := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hm : ρ.matrix (g * ArcGroup.toLoopGroup k H K h) j =
        ρ.matrix g j * ρ.matrix (ArcGroup.toLoopGroup k H K h) j :=
      HopfAlgebra.map_comatrix_convMul (ρ.isComatrix j) g.val _
    rw [hm, Matrix.mul_apply, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hh : ρ.matrix (ArcGroup.toLoopGroup k H K h) j c b =
        HahnSeries.ofPowerSeries ℤ K (h.val.ofConv (ρ.coeff j c b)) := rfl
    rw [hh]
    set x := ρ.matrix g j p.down.1 c with hx
    set f := h.val.ofConv (ρ.coeff j c b) with hf
    have hlow : ∀ e : ℤ, e < -N → x.coeff e = 0 := fun e he => (hg j p.down.1 c e he).1
    obtain ⟨q, hq⟩ : ∃ q : PowerSeries K,
        f = ((PowerSeries.trunc (2 * N) f : Polynomial K) : PowerSeries K) +
          PowerSeries.X ^ (2 * N) * q := by
      obtain ⟨q, hq⟩ := (PowerSeries.X_pow_dvd_iff (n := 2 * N) (φ := f -
        ((PowerSeries.trunc (2 * N) f : Polynomial K) : PowerSeries K))).2
        fun m hm => by simp [PowerSeries.coeff_trunc, hm]
      exact ⟨q, by rw [← hq]; abel⟩
    have htail : ∀ e : ℤ, e < N →
        (x * HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ (2 * N) * q)).coeff e = 0 := by
      intro e he
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv => ?_
      obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 huv
      by_cases hu : uv.1 < -(N : ℤ)
      · exact absurd (hlow _ hu) h1
      · have hv : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ (2 * N) * q)).coeff uv.2 = 0 := by
          rw [PowerSeries.coeff_coe]
          split_ifs with hneg
          · rfl
          · rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
        exact absurd hv h2
    have hps : ((PowerSeries.trunc (2 * N) f : Polynomial K) : PowerSeries K) =
        ∑ m ∈ Finset.range (2 * N),
          PowerSeries.C (PowerSeries.coeff m f) * PowerSeries.X ^ m := by
      ext n
      simp [PowerSeries.coeff_trunc]
    conv_lhs => rw [hq]
    rw [map_add, mul_add, HahnSeries.coeff_add, htail _ (by have := p.down.2.2; omega), add_zero,
      hps, map_sum, Finset.mul_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow, mul_left_comm,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      show ((p.down.2.1 : ℤ) - N - (i : ℤ)) =
        ((p.down.2.1 : ℤ) - N - ((i + m : ℕ) : ℤ)) + (m : ℤ) by push_cast; ring,
      HahnSeries.coeff_mul_single_add, mul_one, smul_eq_mul]
  rw [SetLike.mem_coe]
  dsimp only
  rw [key]
  exact Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun m _ =>
    Submodule.smul_mem _ _ (vector_mem_window ρ N g j c (i + m))

/-- The window of the identity is spanned by the coordinate vectors of non-negative degree. -/
theorem window_one (N : ℕ) (j : Fin ρ.count) :
    ρ.window N (1 : LoopGroup k H K) j = Submodule.span K
      ((fun p : ρ.Slots j N => (Pi.single p 1 : ρ.Slots j N → K)) '' {p | N ≤ p.down.2.1}) := by
  classical
  have hvec : ∀ b i, (fun p : ρ.Slots j N => (ρ.matrix (1 : LoopGroup k H K) j p.down.1 b).coeff
      ((p.down.2.1 : ℤ) - N - i)) =
      fun p => if p.down.1 = b ∧ p.down.2.1 = N + i then 1 else 0 := by
    intro b i
    funext p
    rw [show ρ.matrix (1 : LoopGroup k H K) j = 1 from
      HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j), Matrix.one_apply]
    by_cases hb : p.down.1 = b
    · simp only [hb, true_and, if_true, HahnSeries.coeff_one]
      split_ifs <;> first | rfl | omega
    · simp [hb]
  apply le_antisymm <;> refine Submodule.span_le.2 ?_
  · rintro _ ⟨⟨b, i⟩, rfl⟩
    dsimp only
    rw [hvec]
    by_cases hi : N + i < 2 * N
    · refine Submodule.subset_span ⟨⟨(b, ⟨N + i, hi⟩)⟩, by simp, ?_⟩
      funext p
      dsimp only
      rw [Pi.single_apply]
      refine if_congr ?_ rfl rfl
      rcases p with ⟨a, s⟩
      simp [Fin.ext_iff]
      intro
      omega
    · rw [show (fun p : ρ.Slots j N => if p.down.1 = b ∧ (p.down.2.1 : ℤ) = N + i then (1 : K)
          else 0) = 0 from funext fun p => if_neg fun h => by
            have := p.down.2.2
            omega]
      exact Submodule.zero_mem _
  · rintro _ ⟨p, hp, rfl⟩
    simp only [Set.mem_ofPred_eq] at hp
    refine Submodule.subset_span ⟨(p.down.1, p.down.2.1 - N), ?_⟩
    dsimp only
    rw [hvec]
    funext q
    rw [Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rcases p with ⟨a, s⟩
    rcases q with ⟨a', s'⟩
    simp [Fin.ext_iff] at hp ⊢
    intro
    omega

/-- Any frame of the window gives the point of the loop. -/
theorem loopPoint_eq_of_frame (N : ℕ) (g : LoopGroup k H K) (j : Fin ρ.count)
    (M : Matrix (Fin (Module.finrank K (ρ.window N g j))) (ρ.Slots j N) K)
    (J : Fin (Module.finrank K (ρ.window N g j)) → ρ.Slots j N)
    (hJ : IsUnit (M.submatrix id J).det)
    (hM : Submodule.span K (Set.range M.row) = ρ.window N g j) :
    (ρ.loopPoint N g ≫ Pi.π _ j).left = Grassmannian.chartPoint (k := k) M J hJ ≫
      Sigma.ι (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) =>
        (grassmannianScheme k (ρ.Slots j N) d).left) ⟨_, ρ.finrank_window_lt N g j⟩ := by
  have h : ρ.loopPoint N g ≫ Pi.π _ j =
      MatrixRealisation.subspacePoint (ρ.window N g j) (ρ.finrank_window_lt N g j) := by
    simp [MatrixRealisation.loopPoint, MatrixRealisation.latticeAmbient]
  rw [h]
  refine congrArg (· ≫ _) (Grassmannian.chartPoint_eq_of_span_eq _ _ ?_)
  rw [(Grassmannian.exists_frame _).choose_spec.choose_spec.2, hM]

section Levels

/-- Levels increase. -/
theorem isBounded_mono {M N : ℕ} (h : M ≤ N) (g : LoopGroup k H K) (hg : ρ.IsBounded M g) :
    ρ.IsBounded N g :=
  fun j a b n hn => hg j a b n (by omega)

/-- Every loop has some level. -/
theorem exists_isBounded (g : LoopGroup k H K) : ∃ N : ℕ, ρ.IsBounded N g := by
  let f : (Σ j : Fin ρ.count, Fin (ρ.size j) × Fin (ρ.size j)) → ℕ := fun q =>
    max (-(g.val.ofConv (ρ.coeff q.1 q.2.1 q.2.2)).order).toNat
      (-(g.val.ofConv (HopfAlgebra.antipode k (ρ.coeff q.1 q.2.1 q.2.2))).order).toNat
  refine ⟨Finset.univ.sup f, fun j a b n hn => ?_⟩
  have h := Finset.le_sup (f := f) (Finset.mem_univ ⟨j, a, b⟩)
  simp only [f] at h hn
  constructor <;> refine HahnSeries.coeff_eq_zero_of_lt_order ?_ <;> omega

/-- A loop and its inverse have the same levels. -/
theorem isBounded_inv_iff (N : ℕ) (g : LoopGroup k H K) :
    ρ.IsBounded N g⁻¹ ↔ ρ.IsBounded N g := by
  simp only [MatrixRealisation.isBounded_iff, inv_inv]
  exact forall_congr' fun j => and_comm

/-- The matrices of a loop and of its inverse are inverse. -/
theorem matrix_inv_mul (g : LoopGroup k H K) (j : Fin ρ.count) :
    ρ.matrix g⁻¹ j * ρ.matrix g j = 1 ∧ ρ.matrix g j * ρ.matrix g⁻¹ j = 1 := by
  have h1 : ρ.matrix (1 : LoopGroup k H K) j = 1 :=
    HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)
  exact ⟨by rw [← MatrixRealisation.matrix_mul, inv_mul_cancel, h1],
    by rw [← MatrixRealisation.matrix_mul, mul_inv_cancel, h1]⟩

/-- Level `N` means that in every representation the lattice `ρ(g) Λ₀` lies between `tᴺ Λ₀` and
`t⁻ᴺ Λ₀`. -/
theorem isBounded_iff_lattice (N : ℕ) (g : LoopGroup k H K) :
    ρ.IsBounded N g ↔ ∀ j,
      LaurentSeries.bound (N : ℤ) ≤
          (LaurentSeries.bound 0).map (LaurentSeries.mulVecLinear (ρ.matrix g j)) ∧
        (LaurentSeries.bound 0).map (LaurentSeries.mulVecLinear (ρ.matrix g j)) ≤
          LaurentSeries.bound (-N : ℤ) := by
  classical
  rw [MatrixRealisation.isBounded_iff]
  refine forall_congr' fun j => ⟨fun ⟨hA, hB⟩ => ⟨fun v hv =>
    ⟨ρ.matrix g⁻¹ j *ᵥ v, LaurentSeries.mulVec_mem_bound hB (by omega) hv, ?_⟩, ?_⟩, ?_⟩
  · rw [LaurentSeries.mulVecLinear_apply, Matrix.mulVec_mulVec, (matrix_inv_mul ρ g j).2,
      Matrix.one_mulVec]
  · rintro _ ⟨w, hw, rfl⟩
    exact LaurentSeries.mulVec_mem_bound hA (by omega) hw
  rintro ⟨hB, hA⟩
  have hsingle : ∀ (m : ℤ) (b : Fin (ρ.size j)),
      (Pi.single b (HahnSeries.single m (1 : K)) : Fin (ρ.size j) → LaurentSeries K) ∈
        LaurentSeries.bound m := fun m b i e he => by
    rcases eq_or_ne i b with rfl | hi
    · rw [Pi.single_eq_same]
      exact HahnSeries.coeff_single_of_ne (by omega)
    · simp [Pi.single_eq_of_ne hi]
  constructor
  · intro a b e he
    have h := hA ⟨_, hsingle 0 b, rfl⟩ a e he
    simpa [LaurentSeries.mulVecLinear_apply, Matrix.mulVec_single] using h
  · intro a b e he
    obtain ⟨w, hw, hwv⟩ := hB (hsingle N b)
    rw [LaurentSeries.mulVecLinear_apply] at hwv
    have h := congrArg (ρ.matrix g⁻¹ j *ᵥ ·) hwv
    simp only [Matrix.mulVec_mulVec, (matrix_inv_mul ρ g j).1, Matrix.one_mulVec] at h
    have h0 : (w a).coeff (e + N) = 0 := hw a _ (by omega)
    rw [h] at h0
    simpa [Matrix.mulVec_single, HahnSeries.coeff_mul_single_add] using h0

end Levels

section Points

/-- The point of a coordinate subspace, spanned by the unit vectors of the slots `e`. -/
def coordinatePoint (k : Type u) [Field k] {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (e : Fin d → ι) (he : Function.Injective e) :
    Spec (CommRingCat.of k) ⟶ (latticeFactor k ι).left :=
  Grassmannian.chartPoint (k := k) (Matrix.of fun a => Pi.single (e a) (1 : k)) e
      (by
        rw [show (Matrix.of fun a => Pi.single (e a) (1 : k)).submatrix id e = 1 from
          Matrix.ext fun a b => by simp [Pi.single_apply, Matrix.one_apply, he.eq_iff, eq_comm],
          Matrix.det_one]
        exact isUnit_one) ≫
    Sigma.ι (fun d : Fin (Fintype.card ι + 1) => (grassmannianScheme k ι d).left)
      ⟨d, Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_injective e he)⟩

/-- One component of the point is the point of its window. -/
theorem loopPoint_component (N : ℕ) (g : LoopGroup k H K) (j : Fin ρ.count) :
    ρ.loopPoint N g ≫ Pi.π _ j =
      MatrixRealisation.subspacePoint (ρ.window N g j) (ρ.finrank_window_lt N g j) := by
  simp [MatrixRealisation.loopPoint, MatrixRealisation.latticeAmbient]

/-- A window spanned by unit vectors gives the point of their coordinate subspace. -/
theorem loopPoint_eq_coordinatePoint {N : ℕ} {g : LoopGroup k H k} {j : Fin ρ.count} {d : ℕ}
    {e : Fin d → ρ.Slots j N} {he : Function.Injective e}
    (hW : ρ.window N g j = Submodule.span k
      (Set.range fun a => (Pi.single (e a) 1 : ρ.Slots j N → k))) :
    (ρ.loopPoint N g ≫ Pi.π _ j).left = coordinatePoint k e he := by
  have hdet : IsUnit ((Matrix.of fun a => Pi.single (e a) (1 : k)).submatrix id e).det := by
    rw [show (Matrix.of fun a => Pi.single (e a) (1 : k)).submatrix id e = 1 from
      Matrix.ext fun a b => by simp [Pi.single_apply, Matrix.one_apply, he.eq_iff, eq_comm],
      Matrix.det_one]
    exact isUnit_one
  rw [loopPoint_component]
  exact MatrixRealisation.subspacePoint_left_eq
    (d := ⟨d, Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_injective e he)⟩)
    (M := Matrix.of fun a => Pi.single (e a) (1 : k)) (J := e) hdet _ _ hW

/-- The point of the identity at any level is the standard lattice: the coordinate subspace of the
slots of degree `≥ 0`. -/
theorem loopPoint_one (N : ℕ) (j : Fin ρ.count) {d : ℕ}
    (e : Fin d ≃ {p : ρ.Slots j N // N ≤ p.down.2.1}) :
    (ρ.loopPoint N (1 : LoopGroup k H k) ≫ Pi.π _ j).left =
      coordinatePoint k (fun a => (e a).1) (Subtype.val_injective.comp e.injective) := by
  refine loopPoint_eq_coordinatePoint ρ ?_
  rw [window_one]
  congr 1
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨e.symm ⟨p, hp⟩, by simp⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(e a).1, (e a).2, rfl⟩

/-- Subspaces over the ground field with one point are equal. -/
theorem subspacePoint_injective {ι : Type u} [Fintype ι] {W W' : Submodule k (ι → k)}
    {h : Module.finrank k W < Fintype.card ι + 1} {h' : Module.finrank k W' < Fintype.card ι + 1}
    (he : MatrixRealisation.subspacePoint (k := k) W h =
      MatrixRealisation.subspacePoint (k := k) W' h') : W = W' := by
  have key : ∀ (d d' : Fin (Fintype.card ι + 1)) (M : Matrix (Fin d) ι k) (J : Fin d → ι)
      (hJ : IsUnit (M.submatrix id J).det) (M' : Matrix (Fin d') ι k) (J' : Fin d' → ι)
      (hJ' : IsUnit (M'.submatrix id J').det),
      Grassmannian.chartPoint (k := k) M J hJ ≫ latticeFactorι k ι d =
          Grassmannian.chartPoint (k := k) M' J' hJ' ≫ latticeFactorι k ι d' →
        Submodule.span k (Set.range M.row) = Submodule.span k (Set.range M'.row) := by
    intro d d' M J hJ M' J' hJ' he
    obtain rfl : d = d' := latticeFactorι_eq k ι
      (z := (Grassmannian.chartPoint (k := k) M J hJ).base (IsLocalRing.closedPoint k))
      (z' := (Grassmannian.chartPoint (k := k) M' J' hJ').base (IsLocalRing.closedPoint k))
      (congrArg (fun f => f.base (IsLocalRing.closedPoint k)) he)
    exact Grassmannian.span_row_eq_of_chartPoint_eq
      ((cancel_mono (latticeFactorι k ι d)).1 he)
  obtain ⟨M, J, hJ, hM⟩ := Grassmannian.exists_frame W
  obtain ⟨M', J', hJ', hM'⟩ := Grassmannian.exists_frame W'
  rw [← hM, ← hM']
  refine key ⟨_, h⟩ ⟨_, h'⟩ M J hJ M' J' hJ' ?_
  rw [← MatrixRealisation.subspacePoint_left_eq (d := ⟨_, h⟩) hJ W h hM.symm,
    ← MatrixRealisation.subspacePoint_left_eq (d := ⟨_, h'⟩) hJ' W' h' hM'.symm, he]

/-- Two loops give one point exactly when they have the same windows. -/
theorem loopPoint_eq_iff_window_eq (N : ℕ) (g g' : LoopGroup k H k) :
    ρ.loopPoint N g = ρ.loopPoint N g' ↔ ∀ j, ρ.window N g j = ρ.window N g' j := by
  refine ⟨fun h j => ?_, fun h => Pi.hom_ext _ _ fun j => ?_⟩
  · refine subspacePoint_injective (h := ρ.finrank_window_lt N g j)
      (h' := ρ.finrank_window_lt N g' j) ?_
    rw [← loopPoint_component, ← loopPoint_component, h]
  · refine (loopPoint_component ρ N g j).trans (Eq.trans ?_ (loopPoint_component ρ N g' j).symm)
    generalize ρ.finrank_window_lt N g j = p
    generalize ρ.finrank_window_lt N g' j = q
    revert p q
    rw [h j]
    exact fun _ _ => rfl

/-- Two loops of level `N` give one point exactly when they have one class in the affine
Grassmannian. -/
theorem loopPoint_eq_iff_mem_range (N : ℕ) (g g' : LoopGroup k H k) (hg : ρ.IsBounded N g)
    (hg' : ρ.IsBounded N g') :
    ρ.loopPoint N g = ρ.loopPoint N g' ↔ g⁻¹ * g' ∈ (ArcGroup.toLoopGroup k H k).range := by
  rw [loopPoint_eq_iff_window_eq]
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ j => ?_⟩
  swap
  · rw [show g' = g * ArcGroup.toLoopGroup k H k a by rw [ha, mul_inv_cancel_left]]
    exact (ρ.window_mul_arc N j ((ρ.isBounded_iff N).1 hg j).1 a).symm
  have key : ∀ x y : LoopGroup k H k, ρ.IsBounded N x → ρ.IsBounded N y →
      (∀ j, ρ.window N x j = ρ.window N y j) → ∀ j a b (e : ℤ), e < 0 →
        (ρ.matrix (x⁻¹ * y) j a b).coeff e = 0 := by
    intro x y hx hy hxy j a b e he
    obtain ⟨hxA, hxB⟩ := (ρ.isBounded_iff N).1 hx j
    obtain ⟨hyA, hyB⟩ := (ρ.isBounded_iff N).1 hy j
    let v : Fin (ρ.size j) → LaurentSeries k := fun c => ρ.matrix y j c b
    have hv : v ∈ LaurentSeries.bound (-N : ℤ) := fun c => hyA c b
    have h1 : (fun p : ρ.Slots j N => LaurentSeries.truncate N v p.down) ∈ ρ.window N x j := by
      rw [hxy]
      refine Submodule.subset_span ⟨(b, 0), ?_⟩
      funext p
      simp [LaurentSeries.truncate, v]
    have hwin : ρ.window N x j = (Submodule.span k (Set.range
        (LaurentSeries.truncatedColumn N (ρ.matrix x j)))).map
          (LinearEquiv.funCongrLeft k k Equiv.ulift).toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hwin, Submodule.mem_map_equiv] at h1
    have h2 := (LaurentSeries.mem_span_truncatedColumns_iff (matrix_inv_mul ρ x j).2
      (matrix_inv_mul ρ x j).1 hxA hxB).1 h1
    have h3 := LaurentSeries.mulVec_mem_bound hxB (q := 0) (by omega)
      (LaurentSeries.sub_windowVec_truncate_mem hv)
    have h4 := add_mem h2 h3
    rw [← Matrix.mulVec_add] at h4
    have h5 : ρ.matrix x⁻¹ j *ᵥ v ∈ LaurentSeries.bound 0 := by
      convert h4 using 2
      exact (add_sub_cancel _ _).symm
    rw [MatrixRealisation.matrix_mul, Matrix.mul_apply]
    exact h5 a e he
  let f := (g⁻¹ * g').val.ofConv
  let ι := LaurentSeries.ofPowerSeriesAlgHom k k
  have hrange : ∀ z : LaurentSeries k, (∀ e : ℤ, e < 0 → z.coeff e = 0) → z ∈ ι.range :=
    fun z hz => ⟨PowerSeries.mk fun n => z.coeff n, HahnSeries.ext (funext fun n => by
      change (HahnSeries.ofPowerSeries ℤ k _).coeff n = _
      rw [PowerSeries.coeff_coe]
      split_ifs with hn
      · exact (hz n hn).symm
      · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hn)])⟩
  refine mem_range_toLoopGroup_of_coeff (R := CommAlgCat.of k k) fun z e he => ?_
  have hz : z ∈ ι.range.comap f := by
    refine Algebra.adjoin_le ?_ (ρ.generates ▸ Algebra.mem_top)
    intro y hy
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    obtain ⟨j, a, b, rfl | rfl⟩ := hy
    · exact hrange _ (key g g' hg hg' h j a b)
    · refine hrange _ fun e he => ?_
      have h' := key g' g hg' hg (fun i => (h i).symm) j a b e he
      rwa [show g'⁻¹ * g = (g⁻¹ * g')⁻¹ by rw [mul_inv_rev, inv_inv],
        MatrixRealisation.matrix, Matrix.of_apply, MatrixRealisation.inv_apply] at h'
  obtain ⟨q, hq⟩ := hz
  change (f z).coeff e = 0
  rw [show f z = ι q from hq.symm]
  change (HahnSeries.ofPowerSeries ℤ k q).coeff e = 0
  rw [PowerSeries.coeff_coe, if_pos he]

/-- Multiplication by `t` on the slots: `t^i e_a` goes to `t^(i + 1) e_a`. -/
def slotShift (N : ℕ) (j : Fin ρ.count) : (ρ.Slots j N → k) →ₗ[k] (ρ.Slots j N → k) where
  toFun v p := if p.down.2.1 = 0 then 0 else v ⟨p.down.1, ⟨p.down.2.1 - 1, by omega⟩⟩
  map_add' v w := funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := funext fun p => by simp only [Pi.smul_apply]; split_ifs <;> simp

/-- The subspace of the point of a loop of level `N` is stable under `t`. -/
theorem loopPoint_stable (N : ℕ) (g : LoopGroup k H k) (hg : ρ.IsBounded N g) (j : Fin ρ.count)
    (W : Submodule k (ρ.Slots j N → k))
    (h : Module.finrank k W < Fintype.card (ρ.Slots j N) + 1)
    (hW : ρ.loopPoint N g ≫ Pi.π _ j = MatrixRealisation.subspacePoint W h) :
    W ≤ W.comap (slotShift ρ N j) := by
  rw [loopPoint_component] at hW
  obtain rfl := subspacePoint_injective hW
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨b, i⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  convert vector_mem_window ρ N g j b (i + 1) using 1
  funext p
  simp only [slotShift, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hs : p.down.2.1 = 0
  · rw [if_pos hs]
    exact ((hg j p.down.1 b _ (by omega)).1).symm
  · rw [if_neg hs]
    congr 1
    push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hs)]
    omega

end Points

section MultiplicativeGroup

variable (k : Type) [Field k]

theorem antipode_T {k : Type} [Field k] (n : ℤ) :
    HopfAlgebra.antipode k (LaurentPolynomial.T n : LaurentPolynomial k) =
      LaurentPolynomial.T (-n) := by
  simp [LaurentPolynomial.T, AddMonoidAlgebra.antipode_single,
    -LaurentPolynomial.single_eq_C_mul_T]

/-- The standard realisation of the multiplicative group. -/
def standard : MatrixRealisation k (LaurentPolynomial k) :=
  ⟨1, fun _ => 1, fun _ _ _ => LaurentPolynomial.T 1,
    fun _ => ⟨fun i j => by
        rw [Fin.sum_univ_one]
        simp [LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T],
      fun i j => by
        simp [LaurentPolynomial.T, Subsingleton.elim i j, -LaurentPolynomial.single_eq_C_mul_T]⟩,
    eq_top_iff.2 fun f _ => by
      induction f using LaurentPolynomial.induction_on' with
      | add p q hp hq => exact Subalgebra.add_mem _ (hp trivial) (hq trivial)
      | C_mul_T n a =>
        refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) ?_
        have hpow : ∀ (e : ℤ) (x : LaurentPolynomial k), LaurentPolynomial.T e = x →
            (x = LaurentPolynomial.T 1 ∨
              x = HopfAlgebra.antipode k (LaurentPolynomial.T 1 : LaurentPolynomial k)) →
            ∀ m : ℕ, LaurentPolynomial.T ((m : ℤ) * e) ∈ Algebra.adjoin k (⋃ _ : Fin 1,
              ⋃ _ : Fin 1, ⋃ _ : Fin 1, ({LaurentPolynomial.T 1, HopfAlgebra.antipode k
                (LaurentPolynomial.T 1 : LaurentPolynomial k)} : Set (LaurentPolynomial k))) := by
          intro e x hx h m
          rw [← LaurentPolynomial.T_pow, hx]
          refine Subalgebra.pow_mem _ (Algebra.subset_adjoin ?_) _
          simpa [Set.mem_iUnion] using h
        rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
        · simpa using hpow 1 _ rfl (Or.inl rfl) m
        · simpa using hpow (-1) _ (antipode_T (1 : ℤ)).symm (Or.inr rfl) m⟩

/-- The loop `t`. -/
def loopT : LoopGroup k (LaurentPolynomial k) k :=
  AffineGrassmannian.tPow k (LaurentPolynomial k) (BialgHom.id k _)

theorem loopT_T (n : ℤ) :
    (loopT k).val.ofConv (LaurentPolynomial.T n) = HahnSeries.single n (1 : k) := by
  simp [loopT, AffineGrassmannian.tPow, HopfAlgebra.Points.ofAlgHom, HopfAlgebra.universalPoint,
    HopfAlgebra.pointsMap, LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T,
    -LaurentPolynomial.single_eq_C_mul_T]
  rw [Algebra.smul_def]
  simp

/-- `t` has level one. -/
theorem isBounded_one_loopT : (standard k).IsBounded 1 (loopT k) := by
  intro j a b n hn
  constructor
  · change ((loopT k).val.ofConv (LaurentPolynomial.T 1)).coeff n = 0
    rw [loopT_T, HahnSeries.coeff_single_of_ne (by omega)]
  · change ((loopT k).val.ofConv (HopfAlgebra.antipode k (LaurentPolynomial.T 1))).coeff n = 0
    rw [antipode_T, loopT_T,
      HahnSeries.coeff_single_of_ne (by omega)]

/-- `t` does not have level zero. -/
theorem not_isBounded_zero_loopT : ¬ (standard k).IsBounded 0 (loopT k) := by
  intro h
  have := (h (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) (-1) (by simp)).2
  change ((loopT k).val.ofConv (HopfAlgebra.antipode k (LaurentPolynomial.T 1))).coeff _ = 0 at this
  rw [antipode_T, loopT_T] at this
  simp at this

/-- The window of `t` at level one is zero. -/
theorem window_one_loopT : (standard k).window 1 (loopT k) (0 : Fin 1) = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨⟨b, i⟩, rfl⟩
  funext p
  change ((loopT k).val.ofConv (LaurentPolynomial.T 1)).coeff _ = 0
  rw [loopT_T, HahnSeries.coeff_single_of_ne]
  have := p.down.2.2
  omega

/-- The realisation of the multiplicative group by `[[t, t² - t], [0, t²]]`, a conjugate of
`diag(t, t²)`. -/
@[reducible]
def skew : MatrixRealisation k (LaurentPolynomial k) :=
  ⟨1, fun _ => 2, fun _ a b => !![LaurentPolynomial.T 1,
      LaurentPolynomial.T 2 - LaurentPolynomial.T 1; 0, LaurentPolynomial.T 2] a b,
    fun _ => ⟨fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [LaurentPolynomial.T, Fin.sum_univ_two, TensorProduct.sub_tmul,
            TensorProduct.tmul_sub, -LaurentPolynomial.single_eq_C_mul_T],
      fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]⟩,
    eq_top_iff.2 ((standard k).generates.ge.trans (Algebra.adjoin_mono (by
      intro x hx
      simp only [standard, Set.mem_iUnion] at hx
      obtain ⟨-, -, -, hx⟩ := hx
      simp only [Set.mem_iUnion]
      exact ⟨0, 0, 0, by simpa using hx⟩)))⟩

/-- The lattice of `t` in the skew realisation is spanned by the columns of its matrix: at level
two its window contains `t e₀`. -/
theorem single_mem_window_skew :
    (Pi.single ⟨((0 : Fin 2), (3 : Fin 4))⟩ 1 : (skew k).Slots (0 : Fin 1) 2 → k) ∈
      (skew k).window 2 (loopT k) (0 : Fin 1) := by
  refine Submodule.subset_span ⟨((0 : Fin 2), 0), ?_⟩
  funext p
  obtain ⟨(a : Fin 2), (s : Fin 4)⟩ := p
  fin_cases a
  · change ((loopT k).val.ofConv (LaurentPolynomial.T 1)).coeff _ = _
    rw [loopT_T]
    fin_cases s <;> simp [ULift.ext_iff, Prod.ext_iff]
  · change ((loopT k).val.ofConv (0 : LaurentPolynomial k)).coeff _ = _
    rw [map_zero]
    simp [ULift.ext_iff, Prod.ext_iff]

/-- The loop `tᵐ`. -/
def loopPow (m : ℤ) : LoopGroup k (LaurentPolynomial k) k :=
  AffineGrassmannian.tPow k (LaurentPolynomial k)
    (AddMonoidAlgebra.mapDomainBialgHom k (m • AddMonoidHom.id ℤ))

theorem loopPow_T (m n : ℤ) :
    (loopPow k m).val.ofConv (LaurentPolynomial.T n) = HahnSeries.single (m * n) (1 : k) := by
  simp [loopPow, AffineGrassmannian.tPow, HopfAlgebra.Points.ofAlgHom, HopfAlgebra.universalPoint,
    HopfAlgebra.pointsMap, LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T,
    -LaurentPolynomial.single_eq_C_mul_T]
  rw [Algebra.smul_def]
  simp

/-- `tᵐ` has level `N` exactly when `|m| ≤ N`. -/
theorem isBounded_loopPow_iff (N : ℕ) (m : ℤ) :
    (standard k).IsBounded N (loopPow k m) ↔ |m| ≤ N := by
  rw [abs_le]
  constructor
  · intro h
    by_contra hc
    rcases lt_or_ge m (-N : ℤ) with hm | hm
    · have h' := (h (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) m hm).1
      change ((loopPow k m).val.ofConv (LaurentPolynomial.T 1)).coeff m = 0 at h'
      simp [loopPow_T] at h'
    · have h' := (h (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) (-m) (by omega)).2
      change ((loopPow k m).val.ofConv
        (HopfAlgebra.antipode k (LaurentPolynomial.T 1))).coeff (-m) = 0 at h'
      simp [loopPow_T] at h'
  · intro h j a b n hn
    constructor
    · change ((loopPow k m).val.ofConv (LaurentPolynomial.T 1)).coeff n = 0
      rw [loopPow_T, HahnSeries.coeff_single_of_ne (by omega)]
    · change ((loopPow k m).val.ofConv
        (HopfAlgebra.antipode k (LaurentPolynomial.T 1))).coeff n = 0
      rw [antipode_T, loopPow_T, HahnSeries.coeff_single_of_ne (by omega)]

/-- The slots of degree `≥ m` of the standard character. -/
def slotsFrom (N : ℕ) (m : ℤ) (h : -(N : ℤ) ≤ m) (a : Fin ((N : ℤ) - m).toNat) :
    (standard k).Slots (0 : Fin 1) N :=
  ⟨((0 : Fin 1), ⟨(m + N).toNat + a.1, by omega⟩)⟩

theorem slotsFrom_injective (N : ℕ) (m : ℤ) (h : -(N : ℤ) ≤ m) :
    Function.Injective (slotsFrom k N m h) := fun a b hab => by
  have := congrArg (fun p : (standard k).Slots (0 : Fin 1) N => p.down.2.1) hab
  simp only [slotsFrom] at this
  exact Fin.ext (by omega)

/-- The point of `tᵐ` at a level `N ≥ |m|` is `tᵐ Λ₀`: the coordinate subspace of the slots of
degree `≥ m`, of dimension `N - m`. -/
theorem loopPoint_loopPow (N : ℕ) (m : ℤ) (h : -(N : ℤ) ≤ m) (h' : m ≤ N) :
    ((standard k).loopPoint N (loopPow k m) ≫ Pi.π _ (0 : Fin 1)).left =
      coordinatePoint k (slotsFrom k N m h) (slotsFrom_injective k N m h) := by
  classical
  refine loopPoint_eq_coordinatePoint _ ?_
  have hvec : ∀ (b : Fin 1) (i : ℕ),
      (fun p : (standard k).Slots (0 : Fin 1) N => ((standard k).matrix (loopPow k m) (0 : Fin 1)
        p.down.1 b).coeff ((p.down.2.1 : ℤ) - N - i)) =
      fun p => if (p.down.2.1 : ℤ) = m + N + i then 1 else 0 := fun b i => funext fun p => by
    change ((loopPow k m).val.ofConv (LaurentPolynomial.T 1)).coeff _ = _
    rw [loopPow_T, mul_one, HahnSeries.coeff_single]
    split_ifs <;> first | rfl | omega
  have hsingle : ∀ (a : Fin ((N : ℤ) - m).toNat),
      (Pi.single (slotsFrom k N m h a) 1 : (standard k).Slots (0 : Fin 1) N → k) =
        fun p => if (p.down.2.1 : ℤ) = m + N + a.1 then 1 else 0 := fun a => funext fun p => by
    rw [Pi.single_apply]
    refine if_congr ⟨fun hp => ?_, fun hs => ?_⟩ rfl rfl
    · rw [hp]
      simp only [slotsFrom]
      omega
    · refine ULift.ext _ _ (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Fin.ext ?_))
      simp only [slotsFrom]
      omega
  apply le_antisymm <;> refine Submodule.span_le.2 ?_
  · rintro _ ⟨⟨b, i⟩, rfl⟩
    rw [SetLike.mem_coe]
    dsimp only
    rw [hvec b i]
    by_cases hi : i < ((N : ℤ) - m).toNat
    · exact Submodule.subset_span ⟨⟨i, hi⟩, hsingle ⟨i, hi⟩⟩
    · convert Submodule.zero_mem _ using 1
      funext p
      have := p.down.2.2
      exact if_neg (by omega)
  · rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨((0 : Fin 1), a.1), (hvec _ _).trans (hsingle a).symm⟩

/-- In the skew realisation `t` has exactly the levels `N ≥ 2`, for its inverse has a pole of
order two. -/
theorem isBounded_skew_loopT_iff (N : ℕ) : (skew k).IsBounded N (loopT k) ↔ 2 ≤ N := by
  constructor
  · intro h
    by_contra hc
    have h' := (h (0 : Fin 1) (1 : Fin 2) (1 : Fin 2) (-2) (by omega)).2
    change ((loopT k).val.ofConv
      (HopfAlgebra.antipode k (LaurentPolynomial.T 2))).coeff (-2) = 0 at h'
    simp [loopT_T] at h'
  · intro h j a b n hn
    have h1 : ∀ e : ℤ, -(N : ℤ) ≤ e → (HahnSeries.single e (1 : k)).coeff n = 0 :=
      fun e he => HahnSeries.coeff_single_of_ne (by omega)
    change Fin 2 at a b
    fin_cases a <;> fin_cases b <;>
      simp [loopT_T, map_sub, h1 1 (by omega), h1 2 (by omega), h1 (-1) (by omega),
        h1 (-2) (by omega)]

/-- In the skew realisation the lattice of `t` is spanned by the columns, so is
`t k⟦t⟧ e₀ ⊕ t² k⟦t⟧ e₁`: its point at level two is the line of `t e₀`. -/
theorem loopPoint_skew :
    ((skew k).loopPoint 2 (loopT k) ≫ Pi.π _ (0 : Fin 1)).left =
      coordinatePoint k
        (fun _ : Fin 1 => (⟨((0 : Fin 2), (3 : Fin 4))⟩ : (skew k).Slots (0 : Fin 1) 2))
        (Function.injective_of_subsingleton _) := by
  classical
  refine loopPoint_eq_coordinatePoint _ (le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_le.2 ?_))
  · rintro _ ⟨⟨(b : Fin 2), i⟩, rfl⟩
    rw [SetLike.mem_coe]
    refine Submodule.mem_span_range_iff_exists_fun k |>.2
      ⟨fun _ => if i = 0 then (if b = 0 then 1 else -1) else 0, funext fun p => ?_⟩
    obtain ⟨(a : Fin 2), (s : Fin 4)⟩ := p
    rw [Fin.sum_univ_one]
    change _ = ((loopT k).val.ofConv ((skew k).coeff (0 : Fin 1) a b)).coeff _
    rcases i with _ | i <;> fin_cases a <;> fin_cases b <;> fin_cases s <;>
      simp [map_sub, loopT_T, ULift.ext_iff, Prod.ext_iff, HahnSeries.coeff_single] <;>
      first | omega | ((repeat rw [if_neg (by omega)]) <;> simp)
  · rintro _ ⟨_, rfl⟩
    exact single_mem_window_skew k

end MultiplicativeGroup

section GeneralLinearTwo

variable (k : Type) [Field k]

open GLTwoSchubert in
/-- The point of `[[1, c t⁻¹], [0, 1]]` at level one is the plane of `e₀` and `c t⁻¹ e₀ + e₁`. -/
theorem loopPoint_line (c : k) :
    ((GLTwoSchubert.standard k).loopPoint 1 (line k k c) ≫ Pi.π _ (0 : Fin 1)).left =
      Grassmannian.chartPoint (k := k) (frame c) minor (isUnit_minor c) ≫
        Sigma.ι (fun d : Fin (Fintype.card Slot + 1) => (grassmannianScheme k Slot d).left)
          ⟨2, two_lt⟩ := by
  rw [loopPoint_component]
  exact subspacePoint_left k _ _ (frame c) minor (isUnit_minor c) (span_frame k c) two_lt

open GLTwoSchubert in
/-- Distinct `c` give distinct points, so the point is not constant on the bounded loops. -/
theorem loopPoint_line_injective :
    Function.Injective fun c : k => (GLTwoSchubert.standard k).loopPoint 1 (line k k c) := by
  intro c c' h
  have hw := ((loopPoint_eq_iff_window_eq _ 1 _ _).1 h) (0 : Fin 1)
  rw [← span_frame, ← span_frame] at hw
  have hmem : frame c 1 ∈ Submodule.span k (Set.range (frame c').row) :=
    hw ▸ Submodule.subset_span ⟨1, rfl⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
  have h1 := congrFun hr (slot 1 1)
  have h0 := congrFun hr (slot 0 0)
  simp [frame, slot, Fin.sum_univ_two, ULift.ext_iff, Prod.ext_iff] at h0 h1
  simp [h1] at h0
  exact h0.symm

end GeneralLinearTwo

end LanglandsStatement.Satake.LoopPointTests

end
