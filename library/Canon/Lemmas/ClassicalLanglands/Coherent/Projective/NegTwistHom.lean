import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Twist

/-!
# Extending sections from a chart after a negative twist

For projective chart data, a section of a quasi-coherent module over a chart becomes, for all
large `m`, the value on the generator of that chart of a map out of `𝒪(-m)`: the module is
globally generated after a large twist.

## Main results

* `AlgebraicGeometry.ProjectiveChartData.exists_forall_hom_negTwist`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

open Scheme.Modules

namespace ProjectiveChartData

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} {t : Y ⟶ Spec (.of A)}
  (D : ProjectiveChartData t) {M : Y.Modules} [M.IsQuasicoherent]

/-- The intersection of two charts is affine. -/
theorem isAffineOpen_chart_inf (j l : D.index) : IsAffineOpen (D.chart j ⊓ D.chart l) :=
  D.basicOpen_ratio j l ▸ (D.isAffineOpen_chart j).basicOpen _

/-- Over the charts a section on the chart `i` extends after multiplication by a power of the
ratio to `i`. -/
theorem exists_forall_lift (i : D.index) (x : Γ(M, D.chart i)) :
    ∃ N : ℕ, ∀ j, ∃ s : Γ(M, D.chart j),
      M.res (inf_le_left : D.chart j ⊓ D.chart i ≤ D.chart j) s =
        Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart i ≤ _)).op
          (D.ratio j i ^ N) •
          M.res (inf_le_right : D.chart j ⊓ D.chart i ≤ D.chart i) x := by
  have h (j : D.index) : ∃ (n : ℕ) (s : Γ(M, D.chart j)),
      M.res (inf_le_left : D.chart j ⊓ D.chart i ≤ D.chart j) s =
        Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart i ≤ _)).op
          (D.ratio j i ^ n) •
          M.res (inf_le_right : D.chart j ⊓ D.chart i ≤ D.chart i) x := by
    have hb : Y.basicOpen (D.ratio j i) ≤ D.chart i := (D.basicOpen_ratio j i).le.trans inf_le_right
    obtain ⟨n, s, hs⟩ := (isLocalizingOn_of_isAffineOpen (M := M)
      (D.isAffineOpen_chart j)).exists_lift (D.ratio j i) (M.res hb x)
    refine ⟨n, s, ?_⟩
    have h' := congrArg (M.res (D.basicOpen_ratio j i).ge) hs
    simpa only [res_smul, res_res, map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp, homOfLE_comp] using h'
  choose n s hs using h
  have := Fintype.ofFinite D.index
  refine ⟨Finset.univ.sup n, fun j ↦ ⟨D.ratio j i ^ (Finset.univ.sup n - n j) • s j, ?_⟩⟩
  rw [res_smul, hs, smul_smul, ← map_mul, ← pow_add,
    Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ j))]

/-- A section over a chart is, for all large `m`, the value on the generator of that chart of a map
out of `𝒪(-m)`. -/
theorem exists_forall_hom_negTwist (i : D.index) (x : Γ(M, D.chart i)) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∃ φ : D.negTwist m ⟶ M,
      φ.app (D.chart i) ((D.negTwistCocycle m).generator i) = x := by
  obtain ⟨N, hN⟩ := D.exists_forall_lift i x
  choose s hs using hN
  -- the defect on an overlap of two charts is killed by a power of the ratio to `i`
  let d (p : D.index × D.index) : Γ(M, D.chart p.1 ⊓ D.chart p.2) :=
    M.res inf_le_right (s p.2) -
      Y.presheaf.map (homOfLE (inf_le_right : D.chart p.1 ⊓ D.chart p.2 ≤ _)).op
      (D.ratio p.2 p.1 ^ N) •
      M.res inf_le_left (s p.1)
  have hd (p : D.index × D.index) :
      ∃ n : ℕ, Y.presheaf.map (homOfLE (inf_le_right : D.chart p.1 ⊓ D.chart p.2 ≤ _)).op
        (D.ratio p.2 i) ^ n • d p = 0 := by
    obtain ⟨j, l⟩ := p
    let g := Y.presheaf.map (homOfLE (inf_le_right : D.chart j ⊓ D.chart l ≤ _)).op (D.ratio l i)
    have hg : Y.basicOpen g = D.chart j ⊓ D.chart l ⊓ (D.chart l ⊓ D.chart i) := by
      rw [Scheme.basicOpen_res, D.basicOpen_ratio]
    refine (isLocalizingOn_of_isAffineOpen (M := M) (D.isAffineOpen_chart_inf j l)).exists_torsion
      g _ ?_
    have hj : Y.basicOpen g ≤ D.chart j :=
      hg.le.trans (inf_le_left.trans inf_le_left)
    have hl : Y.basicOpen g ≤ D.chart l :=
      hg.le.trans (inf_le_left.trans inf_le_right)
    have hi : Y.basicOpen g ≤ D.chart i :=
      hg.le.trans (inf_le_right.trans inf_le_right)
    have hsj := congrArg (M.res (le_inf hj hi)) (hs j)
    have hsl := congrArg (M.res (le_inf hl hi)) (hs l)
    simp only [res_smul, map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp] at hsj hsl
    show M.res _ (M.res _ (s l) - _) = 0
    simp only [map_sub, res_smul, map_pow, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp, homOfLE_comp]
    rw [hsj, hsl, smul_smul, ← mul_pow, D.ratio_mul_res hl hj i, sub_self]
  choose n hn using hd
  have := Fintype.ofFinite D.index
  let N' := Finset.univ.sup n
  refine ⟨N + N', fun m hm ↦ ?_⟩
  have ht (j l : D.index) :
      M.res (inf_le_right : D.chart j ⊓ D.chart l ≤ _) (D.ratio l i ^ (m - N) • s l) =
        (D.negTwistCocycle m).g j l •
          M.res (inf_le_left : D.chart j ⊓ D.chart l ≤ _) (D.ratio j i ^ (m - N) • s j) := by
    have hle : n (j, l) ≤ m - N := by
      have : n (j, l) ≤ N' := Finset.le_sup (Finset.mem_univ _)
      omega
    have h0 := congrArg (fun z ↦ Y.presheaf.map (homOfLE (inf_le_right :
      D.chart j ⊓ D.chart l ≤ _)).op (D.ratio l i) ^ (m - N - n (j, l)) • z) (hn (j, l))
    simp only [smul_zero, d, smul_sub, sub_eq_zero, smul_smul, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hle] at h0
    rw [res_smul, res_smul, map_pow, map_pow, h0, smul_smul]
    congr 1
    simp only [negTwistCocycle, map_pow]
    rw [← D.ratio_mul_res (inf_le_right : D.chart j ⊓ D.chart l ≤ _) inf_le_left i, mul_pow,
      mul_right_comm, ← pow_add, Nat.sub_add_cancel (show N ≤ m by omega)]
  obtain ⟨φ, hφ⟩ :=
    (D.negTwistCocycle m).exists_hom D.iSup_chart (fun j ↦ D.ratio j i ^ (m - N) • s j) ht
  refine ⟨φ, (hφ i).trans ?_⟩
  have hi := congrArg (M.res (le_inf le_rfl le_rfl)) (hs i)
  simpa [res_smul, res_res, D.ratio_self] using hi

end ProjectiveChartData

end AlgebraicGeometry
