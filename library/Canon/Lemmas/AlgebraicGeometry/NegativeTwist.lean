import Canon.Lemmas.LanglandsStatement.Whittaker.LineFrames
import Canon.Lemmas.SatakeTheory.CohomologyNotions.ProjectiveLineTwist

/-!
# The negative twisting sheaves

On a scheme with projective charts, `𝒪(-m) ⊗ 𝒪(-n)` is `𝒪(-m - n)`.  On the projective line over a
field `𝒪(-m)` has no global section but zero for `m > 0`: a polynomial in `x` is not a polynomial in
`1 / x` times a positive power of `1 / x`.

## Main results

* `AlgebraicGeometry.ProjectiveChartData.nonempty_tensorObj_dual_twist_iso`
* `AlgebraicGeometry.eq_zero_of_dual_twist_projectiveLine`
-/

universe u

open CategoryTheory Opposite Polynomial TopologicalSpace
open AlgebraicGeometry.Scheme.Modules LanglandsStatement SatakeTheory

/-- No nonzero polynomial in `x` is a polynomial in `y = 1 / x` times a positive power of `y`. -/
theorem Polynomial.eq_zero_of_aeval_eq_aeval_mul_pow {k B : Type*} [CommRing k] [CommRing B]
    [Algebra k B] {x y : B} (hxy : x * y = 1) (hx : Function.Injective (aeval (R := k) x))
    {m : ℕ} (hm : m ≠ 0) {p q : k[X]} (h : aeval x p = aeval y q * y ^ m) : p = 0 := by
  let _ : Invertible y := ⟨x, hxy, (mul_comm _ _).trans hxy⟩
  have hr : aeval x q.reverse * y ^ q.natDegree = aeval y q :=
    eval₂_reverse_mul_pow (algebraMap k B) y q
  have hp : p * X ^ (q.natDegree + m) = q.reverse := hx (by
    have hpow : ∀ n, y ^ n * x ^ n = 1 := fun n ↦ by rw [← mul_pow, mul_comm, hxy, one_pow]
    rw [map_mul, map_pow, aeval_X, h, ← hr, pow_add]
    calc _ = aeval x q.reverse * (y ^ q.natDegree * x ^ q.natDegree) * (y ^ m * x ^ m) := by ring
      _ = _ := by rw [hpow, hpow, mul_one, mul_one])
  by_contra h0
  have : Nontrivial k := ⟨⟨0, 1, fun h ↦ h0 (by rw [← one_smul k p, ← h, zero_smul])⟩⟩
  have h1 := congrArg natDegree hp
  rw [natDegree_mul_X_pow _ h0] at h1
  have h2 := reverse_natDegree_le q
  omega

namespace AlgebraicGeometry

namespace ProjectiveChartData

variable {A : Type u} [CommRing A] {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
  (D : ProjectiveChartData f)

/-- The two ratios of two coordinates are inverse to each other. -/
theorem resRing_ratio_mul (i j : D.index) :
    resRing (inf_le_left : D.chart i ⊓ D.chart j ≤ _) (D.ratio i j) *
      resRing (inf_le_right : D.chart i ⊓ D.chart j ≤ _) (D.ratio j i) = 1 :=
  (D.ratio_mul i j i).trans (by rw [D.ratio_self, map_one])

/-- The frames of `𝒪(-m)` change by the `m`-th powers of the ratios of the coordinates. -/
theorem exists_dual_twist_frames (m : ℕ) :
    ∃ t : ∀ i, Γ(dual (D.twist m), D.chart i),
      (∀ i, (dual (D.twist m)).IsTrivializingSection (t i)) ∧
        ∀ i j, sectionRes _ inf_le_right (t j) =
          resRing (inf_le_right : D.chart i ⊓ D.chart j ≤ _) (D.ratio j i) ^ m •
            sectionRes _ inf_le_left (t i) := by
  obtain ⟨t, ht, hu⟩ := exists_dual_frames (M := D.twist m) (U := D.chart) (e := D.twistGenerator m)
    (u := fun i j ↦ (Units.mkOfMulEqOne _ _ (D.resRing_ratio_mul i j)) ^ m)
    (fun i _ h ↦ D.bijective_smul_twistGenerator m h) fun i j ↦ by
      refine (D.res_twistGenerator m inf_le_left inf_le_right).trans ?_
      rw [map_pow]
      rfl
  exact ⟨t, ht, fun i j ↦ by rw [hu, ← inv_pow]; rfl⟩

/-- `𝒪(-m) ⊗ 𝒪(-n) ≅ 𝒪(-m - n)`. -/
theorem nonempty_tensorObj_dual_twist_iso (m n : ℕ) :
    Nonempty (tensorObj (dual (D.twist m)) (dual (D.twist n)) ≅ dual (D.twist (m + n))) := by
  obtain ⟨s, hs, hsu⟩ := D.exists_dual_twist_frames m
  obtain ⟨t, ht, htu⟩ := D.exists_dual_twist_frames n
  obtain ⟨r, hr, hru⟩ := D.exists_dual_twist_frames (m + n)
  obtain ⟨φ, -⟩ := exists_iso_of_trivializingSections
    (fun x ↦ Opens.mem_iSup.1 (D.iSup_chart.ge (show x ∈ (⊤ : X.Opens) from trivial)))
    (fun i ↦ isTrivializingSection_tmul (hs i) (ht i)) hr
    fun i j ↦ ⟨_, by
      rw [res_tmul, res_tmul, hsu, htu, smul_tmul_left, tmul_smul_right, ← mul_smul, ← pow_add],
      hru i j⟩
  exact ⟨φ⟩

end ProjectiveChartData

section ProjectiveLine

variable (k : Type u) [Field k]

attribute [local instance] DerivedGeometry.sectionsAlgebra

/-- The functions on a chart of the projective line restrict injectively to the overlap. -/
theorem injective_resRing_chart_projectiveLine (i : Fin 2) :
    Function.Injective (resRing (inf_le_left :
      (projectiveLineCharts k).chart i ⊓ (projectiveLineCharts k).chart (i + 1) ≤ _)) := by
  let D := projectiveLineCharts k
  let j : D.index := (i + 1 : Fin 2)
  have := (chartFunctions k i).symm.injective.noZeroDivisors _ (map_zero _) (map_mul _)
  have hx : D.ratio i j ≠ 0 := (chartFunctions_X k i).symm.trans_ne
    ((map_ne_zero_iff _ (chartFunctions k i).injective).2 X_ne_zero)
  have := (D.isAffineOpen_chart i).isLocalization_basicOpen (D.ratio i j)
  have h := IsLocalization.injective Γ((projectiveLine k).left,
    (projectiveLine k).left.basicOpen (D.ratio i j))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  have key : ∀ W (_ : (projectiveLine k).left.basicOpen (D.ratio i j) = W) (hW : W ≤ D.chart i),
      Function.Injective (resRing hW) := by
    rintro W rfl hW
    exact h
  exact key _ (D.basicOpen_ratio i j) _

/-- The function on a chart of the projective line given by a polynomial, on a smaller open. -/
theorem aeval_ratio_projectiveLine {i j : Fin 2} (hij : j = i + 1)
    {W : (projectiveLine k).left.Opens} (hW : W ≤ (projectiveLineCharts k).chart i) (p : k[X]) :
    aeval (resRing hW ((projectiveLineCharts k).ratio i j)) p =
      resRing hW (chartFunctions k i p) := by
  subst hij
  refine congrArg (fun φ : k[X] →ₐ[k] Γ((projectiveLine k).left, W) ↦ φ p) (?_ : _ =
    (DerivedGeometry.restrictSections (projectiveLine k) hW).comp (chartFunctions k i).toAlgHom)
  exact Polynomial.algHom_ext
    ((aeval_X _).trans (congrArg (resRing hW) (chartFunctions_X k i).symm))

/-- **The sheaves `𝒪(-m)` with `m > 0` on the projective line have no global sections.** -/
theorem eq_zero_of_dual_twist_projectiveLine {m : ℕ} (hm : m ≠ 0)
    (s : Γ(dual ((projectiveLineCharts k).twist m), ⊤)) : s = 0 := by
  let D := projectiveLineCharts k
  obtain ⟨t, ht, htu⟩ := D.exists_dual_twist_frames m
  have res (i : D.index) {W : (projectiveLine k).left.Opens} (hW : W ≤ D.chart i)
      {a : Γ((projectiveLine k).left, D.chart i)}
      (ha : a • sectionRes _ le_rfl (t i) = sectionRes _ le_top s) :
      resRing hW a • sectionRes _ hW (t i) = sectionRes _ le_top s := by
    have h := congrArg (sectionRes _ hW) ha
    rwa [sectionRes_smul, sectionRes_sectionRes, sectionRes_sectionRes] at h
  have key : ∀ i : Fin 2, sectionRes _ (le_top : D.chart i ≤ ⊤) s = 0 := fun i ↦ by
    let j : D.index := (i + 1 : Fin 2)
    let hi : D.chart i ⊓ D.chart j ≤ D.chart i := inf_le_left
    let hj : D.chart i ⊓ D.chart j ≤ D.chart j := inf_le_right
    obtain ⟨a, ha⟩ := (ht i (D.chart i) le_rfl).2 (sectionRes _ le_top s)
    obtain ⟨b, hb⟩ := (ht j (D.chart j) le_rfl).2 (sectionRes _ le_top s)
    obtain ⟨p, rfl⟩ := (chartFunctions k i).surjective a
    obtain ⟨q, rfl⟩ := (chartFunctions k (i + 1)).surjective b
    have hab : resRing hi (chartFunctions k i p) =
        resRing hj (chartFunctions k (i + 1) q) * resRing hj (D.ratio j i) ^ m :=
      (ht i _ hi).1 ((res i hi ha).trans ((res j hj hb).symm.trans
        ((congrArg (_ • ·) (htu i j)).trans (mul_smul _ _ _).symm)))
    have hp : p = 0 := by
      refine Polynomial.eq_zero_of_aeval_eq_aeval_mul_pow (k := k) (D.resRing_ratio_mul i j) ?_ hm
        (q := q) ?_
      · exact (funext (aeval_ratio_projectiveLine k rfl hi)).symm ▸
          (injective_resRing_chart_projectiveLine k i).comp (chartFunctions k i).injective
      · exact (aeval_ratio_projectiveLine k rfl hi p).trans (hab.trans (congrArg (· * _)
          (aeval_ratio_projectiveLine k ((by decide : ∀ i : Fin 2, i = i + 1 + 1) i) hj q).symm))
    rw [← ha, hp, map_zero]
    exact zero_smul _ _
  let S : TopCat.Sheaf Ab (projectiveLine k).left := ⟨_, (dual (D.twist m)).isSheaf⟩
  exact S.eq_of_locally_eq' D.chart ⊤ (fun _ ↦ homOfLE le_top) D.iSup_chart.ge s 0
    fun i ↦ (key i).trans (map_zero _).symm

end ProjectiveLine

end AlgebraicGeometry
