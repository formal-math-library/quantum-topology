/-
Tests for the closures of braids in the skein of the annulus.
-/
import Canon.Homfly.AnnulusClosure
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Core
import Canon.Lemmas.Homfly.AugmentationForm
import Canon.Lemmas.Homfly.Annulus.CoreCircle
import Canon.Lemmas.Homfly.Annulus.MulClosure
import Canon.Lemmas.Homfly.EmptinessForm
import Canon.Lemmas.Homfly.PlaneValue.ClosedBraid
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.Writhe.ClosedBraid
import Canon.Lemmas.FurtherProofs.SkeinCount.LoopWinding
import Canon.Lemmas.FurtherProofs.SkeinCount.WindingGrading

/-!
# Tests for closures of braids in the annulus

The closure of a braid has the exponent sum as writhe and a closure of the braid in space as its
link, depends on the conjugacy class only, turns juxtaposition into the product, takes the braid
without strands to the empty diagram and the strand alone to the core circle.  In the plane the
closed cycles `A_m` and `Ā_m` of Morton and Manchón are circles with `m - 1` curls, the closure of
`σ²` is the Hopf link, and the relation between `A_(i,j)` and `A_(i-1,j+1)` holds.  The closure of
a braid on `n` strands winds `n` times counterclockwise around the core, so `C^(m)` and `C^(n)`
meet in zero for `m ≠ n`.
-/

namespace Homfly.AnnulusClosureSanity

noncomputable section

open Set Annulus Braid
open scoped Manifold

/-- The class of the closure has a link with writhe the exponent sum whose underlying link is a
closure of the braid in space. -/
theorem class_is_closure : ∀ {n : ℕ} (β : BraidGroup n), ∃ D : ClosedLink region,
    Quot.mk _ D = closureClass β ∧
      D.1.writhe = Multiplicative.toAdd (BraidGroup.exponentSum n β) ∧
      ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) D.1.2.1,
        IsClosure β K ∧ D.2.link.Equivalent K := by
  intro n β
  obtain ⟨w, hw⟩ := AnnulusLoop.exists_word β
  have hT : IsSurfaceTangle region ∅ ∅ (AnnulusLoop.curves (strandPerm w)
      (fun k θ => (ClosedBraid.strandPos w k θ).1) (fun k θ => (ClosedBraid.strandPos w k θ).2)
      (ClosedBraid.cycleMin (strandPerm w))) :=
    AnnulusLoop.isSurfaceTangle_curves (fun _ h₁ h₂ => mem_interior_region.2 ⟨h₁, h₂⟩)
      (ClosedBraid.isConfLoop_strandPos _) (ClosedBraid.existsUnique_sameCycle_cycleMin _)
  obtain ⟨K, hK, he⟩ := AnnulusLoop.exists_isClosure_link w hT
  rw [hw] at hK
  refine ⟨⟨_, hT⟩, hw ▸ rfl, ?_, K, hK, he⟩
  rw [← hw]
  exact AnnulusLoop.writhe_curves_strandPos w

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- The closure is the class of any closed braid of any word of the braid. -/
theorem any_word {n : ℕ} (w : List (Fin (n - 1) × Bool)) {D : ClosedLink region}
    (hD : Quot.mk _ D = AnnulusLoop.wordClass (F := region)
      (fun _ h₁ h₂ => mem_interior_region.2 ⟨h₁, h₂⟩) w) :
    braidClosure x v z (BraidGroup.mk n (FreeGroup.mk w)) = ClosedSkein.mk x v z D :=
  (mk_eq_braidClosure x v z (hD.trans (AnnulusLoop.braidClass_mk _ w).symm)).symm

/-- Conjugate braids have one closure. -/
theorem conjugation {n : ℕ} (α β : BraidGroup n) :
    braidClosure x v z (α * β * α⁻¹) = braidClosure x v z β := by
  rw [braidClosure_mul_comm, inv_mul_cancel_left]

/-- In the plane the closure has the framed HOMFLY value of the braid: `δ ^ n x ^ e` times its
Ocneanu trace, so the two signs of a crossing differ. -/
theorem plane_value : ∀ {K : Type} [Field K] (x v s : Kˣ) (hz : IsUnit ((s : K) - (s : K)⁻¹)),
    (v : K) ^ 2 ≠ 1 → ∀ {n : ℕ} (β : BraidGroup n),
      planeValue x v hz (braidClosure x v ((s : K) - (s : K)⁻¹) β) =
        skeinTrace x v s n (SkeinAlgebra.ofBraid (x : K)⁻¹ ((s : K) - (s : K)⁻¹) β) := by
  intro K _ x v s hz hv n β
  obtain ⟨D, hD⟩ := Quot.exists_rep (AnnulusLoop.braidClass (F := region)
    AnnulusLoop.mem_interior_region_of β)
  rw [← mk_eq_braidClosure x v _ hD, planeValue_mk]
  exact planeInvariant_of_mk_eq_braidClass x v s hz hv AnnulusLoop.mem_interior_region_of β hD

/-- Stabilisation by a positive crossing multiplies the value by a positive curl. -/
theorem skeinTrace_stabilise {K : Type} [Field K] (x v s : Kˣ)
    (hz : IsUnit ((s : K) - (s : K)⁻¹)) (hv : (v : K) ^ 2 ≠ 1) (n : ℕ) (β : BraidGroup (n + 1)) :
    skeinTrace x v s (n + 2) (SkeinAlgebra.ofBraid _ _
        (BraidGroup.inclSucc (n + 1) β * BraidGroup.σ (n := n + 2) (Fin.last n))) =
      (x : K) * (v : K)⁻¹ * skeinTrace x v s (n + 1) (SkeinAlgebra.ofBraid _ _ β) := by
  rw [skeinTrace_apply, skeinTrace_apply, skeinToHecke_ofBraid, skeinToHecke_ofBraid, map_mul,
    Units.val_mul, skeinBraidHom_inclSucc, skeinBraidHom_σ, mul_smul_comm, map_smul, smul_eq_mul]
  have h := HeckeAlgebraB.Induced.family_mid (heckeParam v s) n
    (skeinBraidHom x s (n + 1) β : SqHecke s (n + 1)) 1
  rw [map_one, mul_one, mul_one] at h
  rw [h]
  have hδ : circleValue v s * heckeParam v s * ((x * s⁻¹ : Kˣ) : K) = (x : K) * (v : K)⁻¹ := by
    have h1 : (1 : K) - (v : K) ^ 2 ≠ 0 := sub_ne_zero.2 hv.symm
    have h3 : (s : K) ^ 2 - 1 ≠ 0 := fun h => hz.ne_zero (by
      field_simp
      linear_combination h)
    simp only [circleValue, heckeParam, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  rw [← hδ]
  ring

/-- A crossing switched between two blocks of strands changes the closure by the product of the
closures of the blocks: for a cycle on each block, the relation between `A_(i,j)` and
`A_(i-1,j+1)`. -/
theorem switched_crossing {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {m n : ℕ}
    (a : BraidGroup (m + 1)) (b : BraidGroup (n + 1)) :
    (↑x⁻¹ : R) • braidClosure x v z (BraidGroup.shiftHom 0
          (show 0 + (m + 1) ≤ m + 1 + (n + 1) by omega) a *
        BraidGroup.σ (⟨m, by omega⟩ : Fin (m + 1 + (n + 1) - 1)) *
        BraidGroup.shiftHom (m + 1) (le_refl (m + 1 + (n + 1))) b) -
      (x : R) • braidClosure x v z (BraidGroup.shiftHom 0
          (show 0 + (m + 1) ≤ m + 1 + (n + 1) by omega) a *
        (BraidGroup.σ (⟨m, by omega⟩ : Fin (m + 1 + (n + 1) - 1)))⁻¹ *
        BraidGroup.shiftHom (m + 1) (le_refl (m + 1 + (n + 1))) b) =
      z • mul x v z (braidClosure x v z a) (braidClosure x v z b) := by
  rw [closure_crossing, mul_braidClosure]

/-- The first case of that relation: `x⁻¹ A₂ - x Ā₂ = z A₁ A₁`. -/
theorem switched_two {R : Type*} [CommRing R] (x v : Rˣ) (z : R) :
    (↑x⁻¹ : R) • braidClosure x v z (BraidGroup.σ (0 : Fin (2 - 1))) -
        (x : R) • braidClosure x v z (BraidGroup.σ (0 : Fin (2 - 1)))⁻¹ =
      z • mul x v z (braidClosure x v z (1 : BraidGroup 1))
        (braidClosure x v z (1 : BraidGroup 1)) := by
  have h := switched_crossing x v z (1 : BraidGroup 1) (1 : BraidGroup 1)
  simpa using h

/-- The value in the plane of `A_(m+1)`, the closure of `σ_m ⋯ σ_1`: a circle with `m` positive
curls, `δ (x v⁻¹) ^ m`. -/
theorem value_cycle : ∀ {K : Type} [Field K] (x v s : Kˣ) (hz : IsUnit ((s : K) - (s : K)⁻¹)),
    (v : K) ^ 2 ≠ 1 → ∀ m : ℕ,
      planeValue x v hz (braidClosure x v ((s : K) - (s : K)⁻¹)
          (((List.finRange m).map (BraidGroup.σ (n := m + 1))).reverse.prod)) =
        (((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹)) * ((x : K) * (v : K)⁻¹) ^ m := by
  intro K _ x v s hz hv m
  induction m with
  | zero =>
    rw [plane_value x v s hz hv]
    simp [skeinTrace_apply, HeckeAlgebraB.Induced.family_one, circleValue]
  | succ m ih =>
    have e : ((List.finRange (m + 1)).map (BraidGroup.σ (n := m + 2))).reverse.prod =
        BraidGroup.σ (n := m + 2) (Fin.last m) * BraidGroup.inclSucc (m + 1)
          (((List.finRange m).map (BraidGroup.σ (n := m + 1))).reverse.prod) := by
      rw [List.finRange_succ_last, List.map_append, List.map_map, List.reverse_append]
      simp only [List.map_cons, List.map_nil, List.reverse_singleton, List.singleton_append,
        List.prod_cons, map_list_prod, List.map_reverse, List.map_map]
      congr 3
    rw [e, braidClosure_mul_comm, plane_value x v s hz hv, skeinTrace_stabilise x v s hz hv,
      ← plane_value x v s hz hv, ih, pow_succ]
    ring

/-- The value of one strand is that of the trivial circle, `δ`. -/
theorem value_strand : ∀ {K : Type} [Field K] (x v s : Kˣ) (hz : IsUnit ((s : K) - (s : K)⁻¹)),
    (v : K) ^ 2 ≠ 1 →
      planeValue x v hz (braidClosure x v ((s : K) - (s : K)⁻¹) (1 : BraidGroup 1)) =
        ((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹) := by
  intro K _ x v s hz hv
  simpa using value_cycle x v s hz hv 0

/-- The value of `A₂`: a circle with one positive curl. -/
theorem value_two : ∀ {K : Type} [Field K] (x v s : Kˣ) (hz : IsUnit ((s : K) - (s : K)⁻¹)),
    (v : K) ^ 2 ≠ 1 →
      planeValue x v hz (braidClosure x v ((s : K) - (s : K)⁻¹) (BraidGroup.σ (0 : Fin (2 - 1)))) =
        (x : K) * (v : K)⁻¹ * (((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹)) := by
  intro K _ x v s hz hv
  have h := value_cycle x v s hz hv 1
  simpa [List.finRange_succ, mul_comm] using h

/-- The value of two parallel strands is `δ ^ 2`. -/
theorem value_parallel : ∀ {K : Type} [Field K] (x v s : Kˣ) (hz : IsUnit ((s : K) - (s : K)⁻¹)),
    (v : K) ^ 2 ≠ 1 →
      planeValue x v hz (braidClosure x v ((s : K) - (s : K)⁻¹) (1 : BraidGroup 2)) =
        (((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹)) ^ 2 := by
  intro K _ x v s hz hv
  rw [plane_value x v s hz hv, map_one, skeinTrace_apply, map_one,
    HeckeAlgebraB.Induced.family_one, mul_one, circleValue]

/-- The value of `Ā₂`: a circle with one negative curl. -/
theorem value_two_inv : ∀ {K : Type} [Field K] (x v s : Kˣ) (hz : IsUnit ((s : K) - (s : K)⁻¹)),
    (v : K) ^ 2 ≠ 1 →
      planeValue x v hz
          (braidClosure x v ((s : K) - (s : K)⁻¹) (BraidGroup.σ (0 : Fin (2 - 1)))⁻¹) =
        (x : K)⁻¹ * (v : K) * (((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹)) := by
  intro K _ x v s hz hv
  have e : mul x v ((s : K) - (s : K)⁻¹)
      (braidClosure x v _ (1 : BraidGroup 1)) (braidClosure x v _ (1 : BraidGroup 1)) =
      braidClosure x v _ (1 : BraidGroup 2) := by
    rw [mul_braidClosure, map_one, map_one, one_mul]
  have h1 := congrArg (planeValue x v hz) (switched_two x v ((s : K) - (s : K)⁻¹))
  rw [e, map_sub, map_smul, map_smul, map_smul, value_two x v s hz hv,
    value_parallel x v s hz hv] at h1
  simp only [smul_eq_mul, Units.val_inv_eq_inv_val] at h1
  generalize planeValue x v hz _ = T at h1 ⊢
  have hδ := div_mul_cancel₀ ((v : K)⁻¹ - v) hz.ne_zero
  generalize ((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹) = δ at h1 hδ ⊢
  have hx : (x : K) * (x : K)⁻¹ = 1 := mul_inv_cancel₀ x.ne_zero
  linear_combination (-(x : K)⁻¹) * h1 - (x : K)⁻¹ * δ * hδ +
    ((v : K)⁻¹ * δ * (x : K)⁻¹ - T) * hx

/-- The closure of `σ²` is the framed Hopf link: `x² δ (δ + z v⁻¹)`. -/
theorem value_hopf : ∀ {K : Type} [Field K] (x v s : Kˣ) (hz : IsUnit ((s : K) - (s : K)⁻¹)),
    (v : K) ^ 2 ≠ 1 →
      planeValue x v hz (braidClosure x v ((s : K) - (s : K)⁻¹)
          (BraidGroup.σ (0 : Fin (2 - 1)) ^ 2)) =
        (x : K) ^ 2 * (((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹)) *
          (((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹) + ((s : K) - (s : K)⁻¹) * (v : K)⁻¹) := by
  intro K _ x v s hz hv
  have h1 := congrArg (planeValue x v hz) (closure_crossing x v ((s : K) - (s : K)⁻¹) 2
    (0 : Fin (2 - 1)) (BraidGroup.σ (0 : Fin (2 - 1))) 1)
  simp only [mul_one, mul_inv_cancel] at h1
  rw [← pow_two] at h1
  rw [map_sub, map_smul, map_smul, map_smul, value_two x v s hz hv,
    value_parallel x v s hz hv] at h1
  simp only [smul_eq_mul, Units.val_inv_eq_inv_val] at h1
  generalize planeValue x v hz _ = T at h1 ⊢
  have hδ := div_mul_cancel₀ ((v : K)⁻¹ - v) hz.ne_zero
  generalize ((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹) = δ at h1 hδ ⊢
  have hx : (x : K) * (x : K)⁻¹ = 1 := mul_inv_cancel₀ x.ne_zero
  linear_combination (x : K) * h1 - T * hx

/-- The braid without strands closes to the empty diagram. -/
theorem no_strands :
    braidClosure x v z (1 : BraidGroup 0) = ClosedSkein.mk x v z (ClosedLink.empty region) :=
  braidClosure_zero x v z

/-- One strand closes to the core circle with the vertical field. -/
theorem one_strand :
    braidClosure x v z (1 : BraidGroup 1) = ClosedSkein.mk x v z coreCircle := by
  have h1 : (1 : BraidGroup 1) = BraidGroup.mk 1 (FreeGroup.mk []) := (map_one _).symm
  rw [h1]
  refine any_word x v z [] (AnnulusLoop.mk_eq_loopClass (ClosedBraid.isConfLoop_strandPos _) ?_)
  have hl : AnnulusLoop.loopPoints
      (fun (k : Fin 1) θ => (ClosedBraid.strandPos ([] : List (Fin (1 - 1) × Bool)) k θ).1)
      (fun k θ => (ClosedBraid.strandPos [] k θ).2) =
      framedPointsOn (fun θ => ClosedBraid.cyl (3 / 2, 0) θ) (fun _ => vertical) univ := by
    have hp : ∀ (k : Fin 1) θ, AnnulusLoop.squashPos
        (fun (k : Fin 1) θ => (ClosedBraid.strandPos ([] : List (Fin (1 - 1) × Bool)) k θ).1)
        (fun k θ => (ClosedBraid.strandPos [] k θ).2) k θ = (3 / 2, 0) := fun k θ => by
      fin_cases k
      simp [AnnulusLoop.squashPos, AnnulusLoop.squash, ClosedBraid.strandPos, ClosedBraid.pagePos,
        strand]
      norm_num
    simp only [AnnulusLoop.loopPoints, hp]
    exact iUnion_const _
  rw [hl]
  have : coreCircle.1.points = framedPointsOn (fun t => ClosedBraid.cyl (3 / 2, 0) (2 * Real.pi * t))
      (fun _ => vertical) univ := by
    ext q
    simp [FramedCurves.points, coreCircle]
  exact this.trans (AnnulusLoop.framedPointsOn_comp_mul
    (fun θ => ClosedBraid.cyl (3 / 2, 0) θ) (fun _ => vertical) Real.two_pi_pos)

/-- Braids side by side close to the product of their closures. -/
theorem side_by_side {m n : ℕ} (a : BraidGroup m) (b : BraidGroup n) :
    mul x v z (braidClosure x v z a) (braidClosure x v z b) =
      braidClosure x v z (BraidGroup.shiftHom 0 (show 0 + m ≤ m + n by omega) a *
        BraidGroup.shiftHom m (le_refl (m + n)) b) :=
  mul_braidClosure x v z a b

/-- For `v = x` and `z = x⁻¹ - x` no closure vanishes. -/
theorem nonzero [Nontrivial R] (hv : v = x) (hz : z = (↑x⁻¹ : R) - x) {n : ℕ} (β : BraidGroup n) :
    braidClosure x v z β ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_augmentationForm x v z region hv hz
  obtain ⟨D, hD, -⟩ := class_is_closure β
  intro h
  have h1 : ClosedSkein.mk x v z D = 0 := (mk_eq_braidClosure x v z (hD.trans (closureClass_eq_braidClass β))).trans h
  have := congrArg φ h1
  rw [hφ, map_zero] at this
  exact one_ne_zero this

/-- For `v⁻¹ = v` the empty diagram is no multiple of a closure with a strand. -/
theorem strand_ne_empty [Nontrivial R] (hv : v⁻¹ = v) (c : R) :
    ClosedSkein.mk x v z (ClosedLink.empty region) ≠ c • braidClosure x v z (1 : BraidGroup 1) := by
  obtain ⟨φ, hφ⟩ := exists_emptinessForm x v z region hv
  intro h
  have h2 := congrArg φ h
  rw [map_smul, one_strand, hφ, hφ, if_neg coreCircle_points_nonempty.ne_empty] at h2
  simp [FramedCurves.points, ClosedLink.empty] at h2

/-- The closures on `n` strands lie in `C^(n)` and span it; `C^(0)` is spanned by the empty
diagram. -/
theorem span_zero :
    (∀ {n : ℕ} (β : BraidGroup n), braidClosure x v z β ∈ closureSpan x v z n) ∧
      closureSpan x v z 0 =
        Submodule.span R {ClosedSkein.mk x v z (ClosedLink.empty region)} := by
  refine ⟨fun β => Submodule.subset_span ⟨β, rfl⟩, ?_⟩
  have h : ∀ β : BraidGroup 0, β = 1 := fun β => by
    obtain ⟨w, rfl⟩ := AnnulusLoop.exists_word β
    obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun q _ => q.1.elim0
    exact map_one _
  rw [closureSpan, ← no_strands]
  congr 1
  ext a
  constructor
  · rintro ⟨β, rfl⟩
    rw [h β]
    exact rfl
  · rintro rfl
    exact ⟨1, rfl⟩

/-- For `x = v = v⁻¹` and `z = x⁻¹ - x` the closure of one strand lies in `C^(1)` and not in
`C^(0)`. -/
theorem span_graded [Nontrivial R] (hv : v⁻¹ = v) (hx : v = x) (hz : z = (↑x⁻¹ : R) - x) :
    braidClosure x v z (1 : BraidGroup 1) ∈ closureSpan x v z 1 ∧
      braidClosure x v z (1 : BraidGroup 1) ∉ closureSpan x v z 0 := by
  refine ⟨Submodule.subset_span ⟨1, rfl⟩, fun h => ?_⟩
  rw [(span_zero x v z).2, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨φ, hφ⟩ := exists_emptinessForm x v z region hv
  have h2 := congrArg φ hc
  rw [map_smul, one_strand, hφ, hφ, if_neg coreCircle_points_nonempty.ne_empty] at h2
  simp [FramedCurves.points, ClosedLink.empty] at h2
  rw [h2, zero_smul] at hc
  exact nonzero x v z hx hz _ hc.symm

/-- For `v⁻¹ = v` the empty diagram is in no `C^(n + 1)`: every closure of braids with strands
has a component. -/
theorem empty_notMem_closureSpan [Nontrivial R] (hv : v⁻¹ = v) (n : ℕ) :
    ClosedSkein.mk x v z (ClosedLink.empty region) ∉ closureSpan x v z (n + 1) := by
  obtain ⟨φ, hφ⟩ := exists_emptinessForm x v z region hv
  have hle : closureSpan x v z (n + 1) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨β, rfl⟩
    obtain ⟨w, rfl⟩ := AnnulusLoop.exists_word β
    have hT : IsSurfaceTangle region ∅ ∅ (AnnulusLoop.curves (strandPerm w)
        (fun k θ => (ClosedBraid.strandPos w k θ).1) (fun k θ => (ClosedBraid.strandPos w k θ).2)
        (ClosedBraid.cycleMin (strandPerm w))) :=
      AnnulusLoop.isSurfaceTangle_curves (fun _ h₁ h₂ => mem_interior_region.2 ⟨h₁, h₂⟩)
        (ClosedBraid.isConfLoop_strandPos _) (ClosedBraid.existsUnique_sameCycle_cycleMin _)
    have hb : braidClosure x v z (BraidGroup.mk (n + 1) (FreeGroup.mk w)) =
        ClosedSkein.mk x v z ⟨_, hT⟩ := rfl
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    show φ (braidClosure x v z _) = 0
    rw [hb, hφ, if_neg]
    intro h
    obtain ⟨-, hm⟩ := (AxisStrands.points_eq_empty_iff _).1 h
    obtain ⟨c, -, -⟩ := ClosedBraid.existsUnique_sameCycle_cycleMin (strandPerm w) 0
    exact (Fin.cast hm c).elim0
  intro h
  have h1 := hle h
  rw [LinearMap.mem_ker, hφ, if_pos (by simp [FramedCurves.points, ClosedLink.empty])] at h1
  exact one_ne_zero h1

/-- The product adds the degrees. -/
theorem span_mul {m n : ℕ} {a b : ClosedSkein region x v z} (ha : a ∈ closureSpan x v z m)
    (hb : b ∈ closureSpan x v z n) : mul x v z a b ∈ closureSpan x v z (m + n) := by
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨α, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨β, rfl⟩ := hy
      rw [side_by_side]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simpa only [map_add] using Submodule.add_mem _ h₁ h₂
    | smul r _ _ h => simpa only [map_smul] using Submodule.smul_mem _ r h
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ h₁ h₂
  | smul r _ _ h => simpa only [map_smul, LinearMap.smul_apply] using Submodule.smul_mem _ r h

/-- The strands run counterclockwise: the links in the class of the closure of a braid on `n`
strands wind `n` times around the core. -/
theorem winds_counterclockwise {n : ℕ} (β : BraidGroup n) {D : ClosedLink region}
    (hD : Quot.mk _ D = closureClass β) (k : ℤ) : SkeinCount.HasWinding D k ↔ k = n := by
  obtain ⟨w, rfl⟩ := AnnulusLoop.exists_word β
  have h := SkeinCount.hasWinding_curves (ClosedBraid.isConfLoop_strandPos w)
    (ClosedBraid.existsUnique_sameCycle_cycleMin _)
    (AnnulusLoop.isSurfaceTangle_curves (fun _ h₁ h₂ => mem_interior_region.2 ⟨h₁, h₂⟩)
      (ClosedBraid.isConfLoop_strandPos w) (ClosedBraid.existsUnique_sameCycle_cycleMin _))
  rw [SkeinCount.hasWinding_iff_of_mk_eq hD]
  exact ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

/-- The part of the winding number `k` of the closure of a braid on `n` strands is the closure
itself for `k = n`, and zero otherwise. -/
theorem windingProj_braidClosure : ∀ {R : Type} [CommRing R] (x v : Rˣ) (z : R) {n : ℕ}
    (β : BraidGroup n) (k : ℤ), SkeinCount.windingProj x v z k (braidClosure x v z β) =
      if k = n then braidClosure x v z β else 0 := by
  intro R _ x v z n β k
  obtain ⟨D, hD⟩ := Quot.exists_rep (closureClass β)
  have e : braidClosure x v z β = ClosedSkein.mk x v z D := by rw [braidClosure, ← hD]; rfl
  rw [e]
  split_ifs with h
  · exact SkeinCount.windingProj_mk x v z ((winds_counterclockwise β hD k).2 h)
  · exact SkeinCount.windingProj_mk_of_ne x v z ((winds_counterclockwise β hD n).2 rfl) (Ne.symm h)

/-- The sum of the `C^(n)` is direct: for `m ≠ n` only zero lies in both `C^(m)` and `C^(n)`. -/
theorem disjoint_closureSpan {R : Type} [CommRing R] (x v : Rˣ) (z : R) {m n : ℕ} (h : m ≠ n) :
    Disjoint (closureSpan x v z m) (closureSpan x v z n) := by
  have key : ∀ {n : ℕ} (k : ℤ), ∀ y ∈ closureSpan x v z n,
      SkeinCount.windingProj x v z k y = if k = n then y else 0 := by
    intro n k y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨β, rfl⟩ := hy; exact windingProj_braidClosure x v z β k
    | zero => simp
    | add y y' _ _ h h' => rw [map_add, h, h']; split_ifs <;> simp
    | smul c y _ h => rw [map_smul, h]; split_ifs <;> simp
  refine Submodule.disjoint_def.2 fun y hy hy' => ?_
  have h1 := key (m : ℤ) y hy
  rw [key (m : ℤ) y hy', if_pos rfl, if_neg (by exact_mod_cast h)] at h1
  exact h1.symm

/-- For `v = x` and `z = x⁻¹ - x` one strand does not close to the core circle run clockwise. -/
theorem one_strand_ne_clockwise {R : Type} [CommRing R] [Nontrivial R] (x v : Rˣ) (z : R)
    (hv : v = x) (hz : z = (↑x⁻¹ : R) - x) (h : ℝ) :
    braidClosure x v z (1 : BraidGroup 1) ≠
      ClosedSkein.mk x v z (ComparisonTheorems.AnnulusClosure.clockwiseCore h) := by
  intro e
  have h1 := windingProj_braidClosure x v z (1 : BraidGroup 1) (-1)
  rw [e, SkeinCount.windingProj_mk x v z
    (ComparisonTheorems.AnnulusClosure.hasWinding_clockwiseCore h), if_neg (by norm_num)] at h1
  obtain ⟨φ, hφ⟩ := exists_augmentationForm x v z region hv hz
  have := congrArg φ h1
  rw [hφ, map_zero] at this
  exact one_ne_zero this

end

end Homfly.AnnulusClosureSanity
