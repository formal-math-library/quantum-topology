import Canon.KnotContact.DGA.Sanity
import Canon.Lemmas.Checks.KnotContact.ModifiedAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# The framed knot DGA on its first generators

Ng first defines the framed knot DGA of a braid on the generators `a i j` in degree `0`, `b i j`,
`c i j` in degree `1` and `d i j`, `e i` in degree `2`, with other signs.  It is stably equivalent
to the algebra on the six families of `KnotContact.Generator`, so up to stable tame isomorphism it
depends only on the closure of the braid and on its exponent sum.  Its homology in degree `0` is the
cord algebra of the braid.

## Main results

* `Checks.FramedKnot.framedKnotGen`: the differential on the generators.
* `Checks.FramedKnot.stableEquiv_framedKnotGen`: the comparison.
* `Checks.FramedKnot.stableEquiv_framedKnotGen_of_isClosure`: the invariance.
* `Checks.FramedKnot.cordClass_spec`: the homology in degree `0`.
-/

noncomputable section

namespace Checks.FramedKnot

open FreeAlgebra NgDGA KnotContact FurtherTheory.BraidConvention Checks.ModifiedKnotAlgebra
open scoped Manifold

variable {R : Type*} [CommRing R]

/-- The differential of Ng's framed knot DGA of a braid word on the generators `a`, `b`, `c`, `d`,
`e`, in his first signs: in matrices `∂A = 0`, `∂B = (1 - Λ Φ^L) A`, `∂C = A (1 - Φ^R Λ⁻¹)`,
`∂D = B (1 - Φ^R Λ⁻¹) - (1 - Λ Φ^L) C` and `∂e i = (B + Λ Φ^L C) i i`.  Here `A` has the entries
`μ a i j` above and `a i j` below the diagonal and `-1 - μ` on it, and `Λ` is `λ` followed by
ones. -/
def framedKnotGen (n : ℕ) (lam μ : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    SmallGenerator (Fin n) → FreeAlgebra R (SmallGenerator (Fin n)) :=
  let S := FreeAlgebra R (SmallGenerator (Fin n))
  let A : Matrix (Fin n) (Fin n) S := triangleMatrix (μ : R) 1 (-1 - μ) fun p => ι R (.a p)
  let B : Matrix (Fin n) (Fin n) S := fun i j => ι R (.b i j)
  let C : Matrix (Fin n) (Fin n) S := fun i j => ι R (.c i j)
  let Λ : Fin n → Rˣ := fun i => if (i : ℕ) = 0 then lam else 1
  let L : Matrix (Fin n) (Fin n) S := fun i j => (Λ i : R) • smallCord (ngLeftMatrix R n w i j)
  let R' : Matrix (Fin n) (Fin n) S := fun i j =>
    ((Λ j)⁻¹ : Rˣ).1 • smallCord (ngRightMatrix R n w i j)
  fun
  | .a _ => 0
  | .b i j => ((1 - L) * A : Matrix (Fin n) (Fin n) S) i j
  | .c i j => (A * (1 - R') : Matrix (Fin n) (Fin n) S) i j
  | .d i j => (B * (1 - R') - (1 - L) * C : Matrix (Fin n) (Fin n) S) i j
  | .e i => (B + L * C : Matrix (Fin n) (Fin n) S) i i

omit [CommRing R] in
/-- Signs carried along a word are permuted. -/
theorem exists_pushSigns {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃ π : Equiv.Perm (Fin n), ∀ (s : Fin n → R) i, pushSigns w s i = s (π i) := by
  induction w with
  | nil => exact ⟨1, fun _ _ => rfl⟩
  | cons g w ih =>
    obtain ⟨π, h⟩ := ih
    exact ⟨Equiv.swap (letterFst g.1) (letterSnd g.1) * π, fun s i => h _ i⟩

/-- The signs of the strands of a braid word are units with the product `(-1) ^ e`. -/
theorem exists_signUnits {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃ ε : Fin n → Rˣ, (∀ i, wordSigns R n w i = ε i ∧ (ε i)⁻¹ = ε i) ∧
      ∏ i, ε i = (-1) ^ Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  induction w with
  | nil => exact ⟨1, by simp [wordSigns], by simp [← FreeGroup.one_eq_mk]⟩
  | cons g w ih =>
    obtain ⟨ε, h, hp⟩ := ih
    obtain ⟨π, hπ⟩ := exists_pushSigns (R := R) w
    let c : Fin n := if g.2 then letterFst g.1 else letterSnd g.1
    refine ⟨fun i => (if π i = c then -1 else 1) * ε i, fun i => ⟨?_, ?_⟩, ?_⟩
    · rw [wordSigns, Pi.mul_apply, (h i).1, hπ]
      change (if π i = c then (-1 : R) else 1) * _ = _
      by_cases h' : π i = c <;> simp [h']
    · by_cases h' : π i = c <;> simp [h', (h i).2]
    · rw [Finset.prod_mul_distrib, hp, Equiv.prod_comp π fun i => if i = c then (-1 : Rˣ) else 1,
        Finset.prod_ite_eq' Finset.univ c fun _ => (-1 : Rˣ), if_pos (Finset.mem_univ _),
        Braid.BraidGroup.toAdd_exponentSum_mk, Braid.BraidGroup.toAdd_exponentSum_mk]
      obtain ⟨k, b⟩ := g
      cases b <;> simp [zpow_add, zpow_sub, add_sub_right_comm, ← sub_sub]

/-- The framed knot DGA of a word is the algebra of its braid with the strands scaled by `Λ` and by
the signs, after a change of signs of the cords. -/
theorem chainEquiv_framedKnotGen (n : ℕ) (lam μ : Rˣ) (w : List (Fin (n - 1) × Bool))
    {ε : Fin n → Rˣ} (hε : ∀ i, wordSigns R n w i = ε i ∧ (ε i)⁻¹ = ε i) :
    ChainEquiv SmallGenerator.degree
      (smallGen (singleWeight (fun i j : Fin n => if i < j then (1 : Rˣ) else μ⁻¹)
          (1 + (μ⁻¹ : Rˣ).1))
        ((braidTwist R n (Braid.BraidGroup.mk n (FreeGroup.mk w)) : Twist R (Fin n)) *
          scaleTwist fun i : Fin n => (if (i : ℕ) = 0 then lam else 1) * ε i))
      SmallGenerator.degree (framedKnotGen n lam μ w) := by
  set W := singleWeight (fun i j : Fin n => if i < j then (1 : Rˣ) else μ⁻¹) (1 + (μ⁻¹ : Rˣ).1)
    with hW
  set t := (braidTwist R n (Braid.BraidGroup.mk n (FreeGroup.mk w)) : Twist R (Fin n)) *
    scaleTwist fun i : Fin n => (if (i : ℕ) = 0 then lam else 1) * ε i with ht
  let s : Rˣ := -μ
  let F : FreeAlgebra R (SmallGenerator (Fin n)) →ₐ[R] FreeAlgebra R (SmallGenerator (Fin n)) :=
    FreeAlgebra.lift R fun
      | .a p => -ι R (.a p)
      | g => (s : R) • ι R g
  have hF : ∀ g, ∃ u : Rˣ, F (ι R g) = (u : R) • ι R g := fun g => by
    cases g with
    | a p => exact ⟨-1, by simp [F]⟩
    | _ => exact ⟨s, by simp [F]⟩
  have hFd : ∀ g, F (ι R g) ∈ homog R SmallGenerator.degree g.degree := fun g => by
    obtain ⟨u, hu⟩ := hF g
    rw [hu]
    exact Submodule.smul_mem _ _ (ι_mem_homog _ _)
  have hcord : ∀ x, F (smallCord x) = smallCord (negCords R n x) := fun x =>
    AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun p => by simp [F, smallCord, negCords]) :
      F.comp smallCord = smallCord.comp (negCords R n)) x
  refine ChainEquiv.of_tame (F := F) (mem_tame_of_triangular (fun _ => 0) hFd fun g => ?_)
    (intertwine hFd fun g => ?_)
  · obtain ⟨u, hu⟩ := hF g
    exact ⟨u, by rw [hu, sub_self]; exact zero_mem _⟩
  · have hL : ∀ i j : Fin n, F (((if (i : ℕ) = 0 then lam else 1 : Rˣ) : R) •
        smallCord (ngLeftMatrix R n w i j)) = smallCord (t.L i j) := fun i j => by
      rw [map_smul, hcord, (oldMatrices_eq w i j).1, map_smul, negCords_negCords, (hε i).1, ht,
        Twist.mul_L, braidTwist_mk, scaleTwist, Matrix.diagonal_map (map_zero _),
        Matrix.diagonal_mul]
      simp only [AlgHom.commutes, ← Algebra.smul_def, map_smul, smul_smul, Units.val_mul]
    have hR : ∀ i j : Fin n, F ((((if (j : ℕ) = 0 then lam else 1 : Rˣ)⁻¹ : Rˣ) : R) •
        smallCord (ngRightMatrix R n w i j)) = smallCord (t.R' i j) := fun i j => by
      rw [map_smul, hcord, (oldMatrices_eq w i j).2, map_smul, negCords_negCords, (hε j).1, ht,
        Twist.mul_R', braidTwist_mk, scaleTwist, Matrix.diagonal_map (map_zero _),
        Matrix.mul_diagonal]
      simp only [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_smul,
        mul_inv, (hε j).2, Units.val_mul]
    have hA : ∀ i j : Fin n, F (triangleMatrix (μ : R) 1 (-1 - μ) (fun p => ι R (.a p)) i j) =
        (s : R) • smallA W i j := fun i j => by
      have hμ : (μ : R) * (μ⁻¹ : Rˣ) = 1 := μ.mul_inv
      by_cases h : i = j
      · subst h
        simp only [triangleMatrix, dif_pos, smallA, Weight.mA, Matrix.map_apply, weighted_self, W,
          singleWeight, s, Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_smul]
        congr 1
        rw [Units.val_neg]
        linear_combination hμ
      · simp only [triangleMatrix, h, dif_neg, not_false_eq_true, map_smul, smallA, Weight.mA,
          Matrix.map_apply, weighted_ne _ _ _ h, W, singleWeight, s, smallCord,
          FreeAlgebra.lift_ι_apply, F, smul_smul]
        split_ifs <;> simp [hμ]
    have hmap : ∀ M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (SmallGenerator (Fin n))),
        ((1 - M) * N).map F = (1 - M.map F) * N.map F ∧
          (N * (1 - M)).map F = N.map F * (1 - M.map F) := fun M N => by
      simp only [Matrix.map_mul, Matrix.map_sub _ (map_sub _),
        Matrix.map_one _ (map_zero _) (map_one _), and_self]
    have hLm : Matrix.map (fun i j : Fin n => ((if (i : ℕ) = 0 then lam else 1 : Rˣ) : R) •
        smallCord (ngLeftMatrix R n w i j)) F = t.L.map smallCord := funext₂ hL
    have hRm : Matrix.map (fun i j : Fin n =>
        (((if (j : ℕ) = 0 then lam else 1 : Rˣ)⁻¹ : Rˣ) : R) •
          smallCord (ngRightMatrix R n w i j)) F = t.R'.map smallCord := funext₂ hR
    have hAm : (triangleMatrix (μ : R) 1 (-1 - μ) fun p => ι R (SmallGenerator.a p)).map F =
        (s : R) • smallA W := funext₂ hA
    have hBm : Matrix.map (fun i j : Fin n => ι R (SmallGenerator.b i j)) F =
        (s : R) • smallB := funext₂ fun i j => FreeAlgebra.lift_ι_apply _ _
    have hCm : Matrix.map (fun i j : Fin n => ι R (SmallGenerator.c i j)) F =
        (s : R) • smallC := funext₂ fun i j => FreeAlgebra.lift_ι_apply _ _
    cases g with
    | a p => simp [F, smallGen, framedKnotGen]
    | b i j =>
      have h := (hmap _ _).1.trans (congrArg₂ (fun M N => (1 - M) * N) hLm hAm)
      refine Eq.trans ?_ (congrFun₂ h i j).symm
      simp [F, smallGen, map_sub_one]
    | c i j =>
      have h := (hmap _ _).2.trans (congrArg₂ (fun M N => N * (1 - M)) hRm hAm)
      refine Eq.trans ?_ (congrFun₂ h i j).symm
      simp [F, smallGen, map_sub_one]
    | d i j =>
      have h := congrArg₂ (fun M N : Matrix (Fin n) (Fin n) _ => M - N)
        ((hmap _ _).2.trans (congrArg₂ (fun M N => N * (1 - M)) hRm hBm))
        ((hmap _ _).1.trans (congrArg₂ (fun M N => (1 - M) * N) hLm hCm))
      refine Eq.trans ?_ ((map_sub F _ _).trans (congrFun₂ h i j)).symm
      simp [F, smallGen, map_sub_one, smul_sub]
    | e i =>
      have h := congrArg₂ (fun M N : Matrix (Fin n) (Fin n) _ => M + N) hBm
        (Matrix.map_mul.trans (congrArg₂ (fun M N => M * N) hLm hCm))
      refine Eq.trans ?_ ((map_add F _ _).trans (congrFun₂ h i i)).symm
      simp [F, smallGen]

/-- Ng's framed knot DGA of a braid word that closes to a knot is the one here at `-μ⁻¹`, the
framing moved into `λ`. -/
theorem stableEquiv_framedKnotGen (lam μ : Rˣ) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) {f : ℤ} (hf : Braid.BraidGroup.exponentSum n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)) = Multiplicative.ofAdd f) :
    StableEquiv SmallGenerator.degree (framedKnotGen n lam μ w) Generator.degree
      (differentialGen n (lam * μ ^ f) (-μ⁻¹) 1 1 w) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hw.1
  obtain ⟨ε, hε, hp⟩ := exists_signUnits (R := R) w
  let v : Fin (m + 1) → Rˣ := fun i => (if (i : ℕ) = 0 then lam else 1) * ε i
  have hv : ∏ i, v i = longitudeUnit (lam * μ ^ f) (-μ⁻¹) 1 1 (m + 1) f := by
    have h : (-μ⁻¹) ^ f = (-1) ^ f * (μ ^ f)⁻¹ := by
      rw [neg_eq_neg_one_mul, mul_zpow, inv_zpow]
    rw [Finset.prod_mul_distrib, hp, hf, Fin.prod_univ_succ, longitudeUnit, h, mul_assoc lam,
      mul_left_comm (μ ^ f), mul_inv_cancel]
    simp
  have hW : singleWeight (fun i j : Fin (m + 1) => if i < j then (1 : Rˣ) else μ⁻¹)
      (1 + (μ⁻¹ : Rˣ).1) = braidWeight (1 : Rˣ).1 (-(1 * -μ⁻¹) : Rˣ).1 (1 : Rˣ).1
        (-(-μ⁻¹) : Rˣ).1 (m + 1) := by
    simp [singleWeight, braidWeight, apply_ite Units.val]
  have h1 := chainEquiv_framedKnotGen (m + 1) lam μ w hε
  have h2 := stableEquiv_smallGen (fun i j : Fin (m + 1) => if i < j then (1 : Rˣ) else μ⁻¹)
    (1 + (μ⁻¹ : Rˣ).1) (t := (braidTwist R (m + 1) (Braid.BraidGroup.mk _ (FreeGroup.mk w)) :
      Twist R (Fin (m + 1))) * scaleTwist v) (by
        rw [hW]
        exact (braidTwist_isValid _ _ _ _ _).mul (scaleTwist_isValid _ _))
  rw [hW] at h1 h2
  have h3 := chainEquiv_differentialGen (m + 1) (lam * μ ^ f) (-μ⁻¹) 1 1 w
  rw [knotGen, hf] at h3
  exact h1.symm.stableEquiv.trans (h2.symm.trans
    ((chainEquiv_braidGen_prod hw.2 (hv.trans (prod_firstScale _).symm)).trans h3).stableEquiv)

/-- The framed knot DGA does not depend on the braid: `λ` is to be replaced by `λ μ ^ (f' - f)`. -/
theorem stableEquiv_framedKnotGen_of_isClosure (lam μ : Rˣ) {n n' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)} {f f' : ℤ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K)
    (hf : Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      Multiplicative.ofAdd f)
    (hf' : Braid.BraidGroup.exponentSum n' (Braid.BraidGroup.mk n' (FreeGroup.mk w')) =
      Multiplicative.ofAdd f') :
    StableEquiv SmallGenerator.degree (framedKnotGen n' lam μ w')
      SmallGenerator.degree (framedKnotGen n (lam * μ ^ (f' - f)) μ w) := by
  have h := stableEquiv_framedKnotGen (lam * μ ^ (f' - f)) μ
    ⟨one_le_of_isClosure hK, Braid.IsClosure.sameCycle_toPerm hK⟩ hf
  rw [mul_assoc, ← zpow_add, sub_add_cancel] at h
  exact ((stableEquiv_framedKnotGen lam μ
    ⟨one_le_of_isClosure hK', Braid.IsClosure.sameCycle_toPerm hK'⟩ hf').trans
      (stableEquiv_differentialGen _ _ 1 1 w' w hK' hK (.refl K))).trans h.symm

/-- The weights of the matrix `A` of the framed knot DGA. -/
def framedWeight (n : ℕ) (μ : Rˣ) : Weight R (Fin n) :=
  ⟨fun i j => if i < j then (μ : R) else 1, 0, -1 - μ, 0⟩

/-- The matrices `Λ Φ^L` and `Φ^R Λ⁻¹` of the framed knot DGA. -/
def framedTwist (n : ℕ) (lam : Rˣ) (w : List (Fin (n - 1) × Bool)) : Twist R (Fin n) :=
  ⟨AlgHom.id R _,
    fun i j => ((if (i : ℕ) = 0 then lam else 1 : Rˣ) : R) • ngLeftMatrix R n w i j,
    fun i j => (((if (j : ℕ) = 0 then lam else 1 : Rˣ)⁻¹ : Rˣ) : R) • ngRightMatrix R n w i j⟩

theorem framedKnotGen_eq_smallGen (n : ℕ) (lam μ : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    framedKnotGen n lam μ w = smallGen (framedWeight n μ) (framedTwist n lam w) := by
  have hA : (triangleMatrix (μ : R) 1 (-1 - μ) fun p => ι R (SmallGenerator.a p)) =
      smallA (framedWeight n μ) := by
    ext i j
    by_cases h : i = j
    · simp [triangleMatrix, smallA, Weight.mA, weighted, h, framedWeight]
    · simp only [triangleMatrix, smallA, Weight.mA, weighted, h, framedWeight, dif_neg,
        not_false_eq_true, Matrix.map_apply, map_smul, smallCord, FreeAlgebra.lift_ι_apply]
  have hL : (fun i j : Fin n => ((if (i : ℕ) = 0 then lam else 1 : Rˣ) : R) •
      smallCord (ngLeftMatrix R n w i j)) = (framedTwist n lam w).L.map smallCord :=
    funext₂ fun i j => (map_smul smallCord _ _).symm
  have hR : (fun i j : Fin n => (((if (j : ℕ) = 0 then lam else 1 : Rˣ)⁻¹ : Rˣ) : R) •
      smallCord (ngRightMatrix R n w i j)) = (framedTwist n lam w).R'.map smallCord :=
    funext₂ fun i j => (map_smul smallCord _ _).symm
  funext g
  cases g <;> simp only [framedKnotGen, smallGen, hA, hL, hR, map_sub_one] <;> rfl

/-- The differential of the framed knot DGA lowers the degree by one. -/
theorem framedKnotGen_mem_homog (n : ℕ) (lam μ : Rˣ) (w : List (Fin (n - 1) × Bool))
    (g : SmallGenerator (Fin n)) :
    framedKnotGen n lam μ w g ∈ homog R SmallGenerator.degree (g.degree - 1) := by
  rw [framedKnotGen_eq_smallGen]
  exact smallGen_mem_homog _ _ g

/-- Stably equivalent algebras, one of them a framed knot DGA, have isomorphic graded homology. -/
theorem homologyEquiv_framedKnotGen {n : ℕ} {lam μ : Rˣ} {w : List (Fin (n - 1) × Bool)}
    {X : Type*} {deg : X → ℕ} {d : X → FreeAlgebra R X}
    (h : StableEquiv SmallGenerator.degree (framedKnotGen n lam μ w) deg d)
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0) :
    HomologyEquiv SmallGenerator.degree (framedKnotGen n lam μ w) deg d :=
  h.homologyEquiv (framedKnotGen_mem_homog n lam μ w)
    (fun g hg => by cases g <;> simp_all [SmallGenerator.degree, framedKnotGen]) hd hd0

section Cords

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (W : Weight R ι) (t : Twist R ι)

/-- The class of a cord. -/
def cordClass : CordAlg R ι →ₐ[R] Homology SmallGenerator.degree (smallGen W t) :=
  (Homology.mk _ _).comp (smallCord.codRestrict _ (signedDer_smallCord W t))

omit [DecidableEq ι] [Fintype ι] in
/-- The elements of degree zero are the cords. -/
theorem mem_range_smallCord {x : FreeAlgebra R (SmallGenerator ι)}
    (hx : x ∈ homog R SmallGenerator.degree 0) : x ∈ (smallCord (R := R) (ι := ι)).range := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    induction w with
    | nil => exact one_mem _
    | cons g l ih =>
      simp only [List.map_cons, List.sum_cons, add_eq_zero] at hw
      rw [List.map_cons, List.prod_cons]
      refine mul_mem ?_ (ih hw.2)
      cases g with
      | a p => exact ⟨FreeAlgebra.ι R p, by simp [smallCord]⟩
      | _ => simp [SmallGenerator.degree] at hw
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact Subalgebra.smul_mem _ ha c

/-- The homology of degree zero is the algebra of cords modulo the entries of the two matrices. -/
theorem cordClass_spec :
    LinearMap.range (cordClass W t).toLinearMap =
        homologyDegree SmallGenerator.degree (smallGen W t) 0 ∧
      ∀ x, cordClass W t x = 0 ↔ x ∈ TwoSidedIdeal.span
        (Set.range (fun p : ι × ι => ((1 - t.L) * W.mA : Matrix ι ι _) p.1 p.2) ∪
          Set.range fun p : ι × ι => (W.mA * (1 - t.R') : Matrix ι ι _) p.1 p.2) := by
  refine ⟨le_antisymm ?_ ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, smallCord_mem_homog x, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx⟩ := mem_range_smallCord hz
    exact ⟨x, congrArg (Homology.mk _ _) (Subtype.ext hx)⟩
  · set I := TwoSidedIdeal.span
      (Set.range (fun p : ι × ι => ((1 - t.L) * W.mA : Matrix ι ι _) p.1 p.2) ∪
        Set.range fun p : ι × ι => (W.mA * (1 - t.R') : Matrix ι ι _) p.1 p.2)
    let q : CordAlg R ι →ₐ[R] I.ringCon.Quotient := I.ringCon.mkₐ R
    have hq : ∀ y, q y = 0 ↔ y ∈ I := fun y => by
      change I.ringCon.mk' y = 0 ↔ _
      rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']
    let ε : FreeAlgebra R (SmallGenerator ι) →ₐ[R] I.ringCon.Quotient := FreeAlgebra.lift R fun
      | .a p => q (FreeAlgebra.ι R p)
      | _ => 0
    have hε : ∀ y, ε (smallCord y) = q y := fun y =>
      AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun p => by simp [ε, smallCord]) :
        ε.comp smallCord = q) y
    have hB : (smallB (R := R) (ι := ι)).map ε = 0 := by ext i j; simp [smallB, ε]
    have hC : (smallC (R := R) (ι := ι)).map ε = 0 := by ext i j; simp [smallC, ε]
    have hgen : ∀ g, ε (smallGen W t g) = 0 := fun g => by
      cases g with
      | a p => simp [smallGen]
      | b i j =>
        have h : ((1 - t.L).map smallCord * smallA W) = ((1 - t.L) * W.mA).map smallCord := by
          rw [Matrix.map_mul, smallA]
        rw [smallGen, h, Matrix.map_apply, hε, hq]
        exact TwoSidedIdeal.subset_span (.inl ⟨(i, j), rfl⟩)
      | c i j =>
        have h : (smallA W * (1 - t.R').map smallCord) = (W.mA * (1 - t.R')).map smallCord := by
          rw [Matrix.map_mul, smallA]
        rw [smallGen, h, Matrix.map_apply, hε, hq]
        exact TwoSidedIdeal.subset_span (.inr ⟨(i, j), rfl⟩)
      | d i j =>
        rw [smallGen, ← Matrix.map_apply (f := ε), Matrix.map_sub _ (map_sub _), Matrix.map_mul,
          Matrix.map_mul, hB, hC]
        simp
      | e i =>
        rw [smallGen, ← Matrix.map_apply (f := ε), Matrix.map_add _ (map_add _), Matrix.map_mul,
          hB, hC]
        simp
    have hb : ∀ y, ε (smallDiff W t y) = 0 := fun y => by
      induction y using FreeAlgebra.induction with
      | grade0 s => simp
      | grade1 g => simpa using hgen g
      | mul a b ha hb => simp [signedDer_mul, ha, hb]
      | add a b ha hb => simp [ha, hb]
    let f : Homology SmallGenerator.degree (smallGen W t) →ₐ[R] I.ringCon.Quotient :=
      RingQuot.liftAlgHom R ⟨ε.comp (cycles SmallGenerator.degree _).val, fun a b ⟨y, hy⟩ => by
        have := hb y
        rw [hy, map_sub, sub_eq_zero] at this
        exact this⟩
    rw [← hq, ← hε, ← map_zero f, ← h]
    exact (RingQuot.liftAlgHom_mkAlgHom_apply R (ε.comp (cycles SmallGenerator.degree _).val) _
      (smallCord.codRestrict _ (signedDer_smallCord W t) x)).symm
  · rw [← TwoSidedIdeal.mem_ker]
    refine TwoSidedIdeal.span_le.2 ?_ h
    have hz : ∀ y g, smallGen W t g = smallCord y → cordClass W t y = 0 := fun y g hg =>
      (RingQuot.mkAlgHom_rel R (s := Homologous SmallGenerator.degree (smallGen W t))
        ⟨FreeAlgebra.ι R g, by rw [signedDer_ι, hg]; exact (sub_zero _).symm⟩).trans (map_zero _)
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · refine (TwoSidedIdeal.mem_ker _).2 (hz _ (.b p.1 p.2) ?_)
      rw [smallGen, smallA, ← Matrix.map_mul, Matrix.map_apply]
    · refine (TwoSidedIdeal.mem_ker _).2 (hz _ (.c p.1 p.2) ?_)
      rw [smallGen, smallA, ← Matrix.map_mul, Matrix.map_apply]

end Cords

section Polynomials

open Polynomial

/-- If the images of the cords are polynomials in one of them, then the cord algebra is the
polynomial ring modulo the relations. -/
theorem exists_algHom_of_polynomial {R A H : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring H]
    [Algebra R H] {g : A →ₐ[R] H} {S : Set A} (hg : ∀ x, g x = 0 ↔ x ∈ TwoSidedIdeal.span S)
    {ρ : A →ₐ[R] R[X]} {a : A} (ha : ρ a = X) (hρ : ∀ x, g x = g (aeval a (ρ x))) {J : Ideal R[X]}
    (hJ : J = Ideal.span (ρ '' S)) :
    ∃ f : (R[X] ⧸ J) →ₐ[R] H, Function.Injective f ∧
      LinearMap.range f.toLinearMap = LinearMap.range g.toLinearMap := by
  have h0 : ∀ p ∈ J, (g.comp (aeval a)) p = 0 := fun p hp => by
    have h : J ≤ RingHom.ker (g.comp (aeval a)) := hJ.trans_le (Ideal.span_le.2 (by
      rintro _ ⟨s, hs, rfl⟩
      exact (hρ s).symm.trans ((hg s).2 (TwoSidedIdeal.subset_span hs))))
    exact h hp
  have hS : ∀ x, g x = 0 → ρ x ∈ J := fun x hx => Ideal.Quotient.eq_zero_iff_mem.1
    ((TwoSidedIdeal.mem_ker ((Ideal.Quotient.mk J).comp ρ.toRingHom)).1 (TwoSidedIdeal.span_le.2
      (fun s hs => (TwoSidedIdeal.mem_ker _).2 (Ideal.Quotient.eq_zero_iff_mem.2
        (hJ.symm.le (Ideal.subset_span ⟨s, hs, rfl⟩)))) ((hg x).1 hx)))
  refine ⟨Ideal.Quotient.liftₐ J _ h0, (injective_iff_map_eq_zero _).2 fun p hp => ?_,
    le_antisymm ?_ ?_⟩
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    have h : ρ (aeval a p) = p := AlgHom.congr_fun
      (Polynomial.algHom_ext (by simp [ha]) : ρ.comp (aeval a) = AlgHom.id R R[X]) p
    exact Ideal.Quotient.eq_zero_iff_mem.2 (h ▸ hS _ hp)
  · rintro _ ⟨p, rfl⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    exact ⟨aeval a p, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨Ideal.Quotient.mk J (ρ x), (hρ x).symm⟩

/-- Ideals are equal if the same maps vanish on their generators. -/
theorem span_eq_span_of_forall {A : Type*} [CommRing A] {S T : Set A}
    (h : ∀ J : Ideal A, (∀ s ∈ S, Ideal.Quotient.mk J s = 0) ↔ ∀ t ∈ T, Ideal.Quotient.mk J t = 0) :
    Ideal.span S = Ideal.span T :=
  le_antisymm (Ideal.span_le.2 fun s hs => Ideal.Quotient.eq_zero_iff_mem.1 <| (h _).2
      (fun _ ht => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ht)) s hs)
    (Ideal.span_le.2 fun t ht => Ideal.Quotient.eq_zero_iff_mem.1 <| (h _).1
      (fun _ hs => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hs)) t ht)

end Polynomials

end Checks.FramedKnot
