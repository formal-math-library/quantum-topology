/-
The cycles of the cusps in the truncated triangulation.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.CuspTriangles
import Canon.Lemmas.SpineCalculus.OneLoop.SpineTorsion

/-!
# The discs at a cusp and the truncation surface

The discs of the ends at a cusp, tensored with their null vectors, and the signed triangles of the
truncation surface at that cusp, tensored with the null vectors of their vertices, add up to the
boundary of the prism between them: its walls cancel in pairs of flags that differ by an odd
renumbering or by crossing a face.

## Main definitions

* `SpineCalculus.OneLoop.Truncated.cuspSum`: the signed sum of a shape over the flags at a cusp.
* `SpineCalculus.OneLoop.Truncated.signedSurface`: the signed triangles at a cusp.

## Main results

* `SpineCalculus.OneLoop.Truncated.edgeHom_topCycles_add_signedSurface`: their sum is a boundary.
* `SpineCalculus.OneLoop.Truncated.exists_boundary_topCycles`: the discs at a cusp are its torus.
-/

noncomputable section

open Finset Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop.Truncated

/-! ### The shapes of the prism -/

/-- The first tetrahedron of the prism over a triangle. -/
def prismLow (σ : Perm (Fin 3)) : Shape 3 :=
  ⟨![withZero allDims, allDims, firstTwo σ, firstDim σ], by
    intro i j hij
    revert σ i j
    decide +kernel⟩

/-- The middle tetrahedron of the prism over a triangle. -/
def prismMid (σ : Perm (Fin 3)) : Shape 3 :=
  ⟨![withZero allDims, withZero (firstTwo σ), firstTwo σ, firstDim σ], by
    intro i j hij
    revert σ i j
    decide +kernel⟩

/-- The last tetrahedron of the prism over a triangle. -/
def prismHigh (σ : Perm (Fin 3)) : Shape 3 :=
  ⟨![withZero allDims, withZero (firstTwo σ), withZero (firstDim σ), firstDim σ], by
    intro i j hij
    revert σ i j
    decide +kernel⟩

/-- A side of a tetrahedron of the prism. -/
abbrev side3 (c : Shape 3) (i : Fin 4) : Shape 2 :=
  c.select i.succAbove (Fin.strictMono_succAbove i)

/-- The sides that meet, vanish or repeat. -/
theorem side3_prism (σ : Perm (Fin 3)) :
    side3 (prismLow σ) 0 = triShape σ ∧ side3 (prismMid σ) 1 = side3 (prismLow σ) 1 ∧
      side3 (prismHigh σ) 2 = side3 (prismMid σ) 2 ∧ side3 (prismHigh σ) 3 = cuspTri σ ∧
      (∃ m : Fin 4, m ≠ 0 ∧ m ∉ ((side3 (prismMid σ) 0).1 0).1) ∧
      (∃ m : Fin 4, m ≠ 0 ∧ m ∉ ((side3 (prismHigh σ) 0).1 0).1) := by
  revert σ
  decide +kernel

/-- The sides that only depend on part of the order. -/
theorem side3_prism_mul (σ : Perm (Fin 3)) :
    side3 (prismLow (σ * swap 1 2)) 2 = side3 (prismLow σ) 2 ∧
      side3 (prismLow (σ * swap 0 1)) 3 = side3 (prismLow σ) 3 ∧
      side3 (prismMid (σ * swap 0 1)) 3 = side3 (prismMid σ) 3 ∧
      side3 (prismHigh (σ * swap 1 2)) 1 = side3 (prismHigh σ) 1 := by
  revert σ
  decide +kernel

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)
  {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  (V : VertexLift T) (k : T.Cusp)

/-- The flags whose first vertex is at a cusp. -/
abbrev CuspFlag : Type := {x : Flag T // T.cuspAt x.1 (x.2 0) = k}

instance : Fintype (CuspFlag k) := Fintype.ofFinite _

/-- The simplices of a shape at the flags at a cusp, signed by the orders and tensored with the
null vectors of the first vertices. -/
def cuspSum {n : ℕ} (c : Shape n) : Chains hI n :=
  ∑ x : CuspFlag k, ((Perm.sign x.1.2 : ℤ) : ℂ) •
    chainHom hI γ ρ c x.1 (flagVec V x.1)

/-- The signed triangles of the truncation surface at a cusp. -/
def signedSurface : Chains hI 2 :=
  ∑ σ, ((Perm.sign σ : ℤ) : ℂ) • cuspSum hI γ ρ V k (cuspTri σ)

/-- The boundary of a sum over the flags at a cusp. -/
theorem boundaryHom_cuspSum {n : ℕ} (c : Shape (n + 1)) :
    boundaryHom hI γ ρ n (cuspSum hI γ ρ V k c) = ∑ i : Fin (n + 2), (-1 : ℂ) ^ (i : ℕ) •
      cuspSum hI γ ρ V k (c.select i.succAbove (Fin.strictMono_succAbove i)) := by
  simp only [cuspSum, map_sum, map_smul, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [show boundaryHom hI γ ρ n (chainHom hI γ ρ c x.1 (flagVec V x.1)) = _ from
    twistedBoundary_mulVec_chainAt hI γ ρ c x.1 _, smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

variable {V}
  (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))

include hρ in
/-- **The walls cancel**: a shape without one of the positive dimensions has sum zero at every
cusp. -/
theorem cuspSum_eq_zero (h : T.IsOrientedIdeal) {n : ℕ} (c : Shape n) {m : Fin 4} (hm0 : m ≠ 0)
    (hm : m ∉ (c.1 0).1) : cuspSum hI γ ρ V k c = 0 := by
  -- an involution of the flags at the cusp that keeps the terms and changes the signs
  suffices H : ∃ P : Perm (CuspFlag k), ∀ x : CuspFlag k,
      ((Perm.sign (P x).1.2 : ℤ) : ℂ) = -((Perm.sign x.1.2 : ℤ) : ℂ) ∧
        chainHom hI γ ρ c (P x).1 (flagVec V (P x).1) =
          chainHom hI γ ρ c x.1 (flagVec V x.1) by
    obtain ⟨P, hP⟩ := H
    have e := Equiv.sum_comp P fun x : CuspFlag k => ((Perm.sign x.1.2 : ℤ) : ℂ) •
      chainHom hI γ ρ c x.1 (flagVec V x.1)
    simp only [hP, neg_smul, sum_neg_distrib] at e
    have h2 : (2 : ℂ) • cuspSum hI γ ρ V k c = 0 := by
      rw [two_smul]
      conv_lhs => arg 1; rw [cuspSum, ← e]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  by_cases h3 : m = 3
  · subst h3
    have hne : ∀ x : Flag T, x.2 0 ≠ x.2 3 := fun x => x.2.injective.ne (by decide)
    have hk : ∀ x : Flag T, T.cuspAt (crossFlag x).1 ((crossFlag x).2 0) = T.cuspAt x.1 (x.2 0) :=
      fun x => T.cuspAt_neighbourSide (hne x)
    let F : CuspFlag k → CuspFlag k := fun x => ⟨crossFlag x.1, (hk x.1).trans x.2⟩
    have hF : Function.Involutive F := fun x => Subtype.ext (crossFlag_crossFlag x.1)
    refine ⟨Function.Involutive.toPerm F hF, fun x => ⟨?_, ?_⟩⟩
    · simp [F, crossFlag, Perm.sign_mul, h.sign_gluingPerm]
    · refine ((chainAt_crossFlag hI γ ρ hρ c hm x.1 _).trans (congrArg _ ?_)).symm
      exact adjointMatrixHom_mulVec_flagVec V x.1
  · set τ : Perm (Fin 4) := swap m (m + 1)
    have key : ∀ m : Fin 4, m ≠ 0 → m ≠ 3 → swap m (m + 1) 0 = 0 ∧
        Perm.sign (swap m (m + 1)) = -1 ∧ swap m (m + 1) * swap m (m + 1) = 1 ∧
        ∀ d, d ≠ m → ∀ i, swap m (m + 1) i ≤ d ↔ i ≤ d := by decide +kernel
    obtain ⟨hτ0, hτs, hττ, hτd⟩ := key m hm0 h3
    let F : CuspFlag k → CuspFlag k := fun x =>
      ⟨(x.1.1, x.1.2 * τ), by simpa [Perm.mul_apply, τ, hτ0] using x.2⟩
    have hF : Function.Involutive F := fun x =>
      Subtype.ext (Prod.ext rfl (by simp [F, τ, mul_assoc, hττ]))
    refine ⟨Function.Involutive.toPerm F hF, fun x => ⟨?_, ?_⟩⟩
    · simp [F, τ, Perm.sign_mul, hτs]
    · simp only [Function.Involutive.coe_toPerm, F, flagVec, Perm.mul_apply, τ, hτ0]
      exact chainAt_sameTet hI γ ρ c (fun d hd i => by
        simpa [Perm.mul_apply] using hτd d (fun e => hm (e ▸ hd)) i) _

include hρ in
/-- **The prism**: the signed triangles over a cusp and their projections on the positive
dimensions differ by a boundary. -/
theorem boundaryHom_prism (h : T.IsOrientedIdeal) :
    boundaryHom hI γ ρ 2 (∑ σ, ((Perm.sign σ : ℤ) : ℂ) • (cuspSum hI γ ρ V k (prismLow σ) -
        cuspSum hI γ ρ V k (prismMid σ) + cuspSum hI γ ρ V k (prismHigh σ))) =
      ∑ σ, ((Perm.sign σ : ℤ) : ℂ) • cuspSum hI γ ρ V k (triShape σ) -
        signedSurface hI γ ρ V k := by
  have hb : ∀ c : Shape 3, boundaryHom hI γ ρ 2 (cuspSum hI γ ρ V k c) =
      cuspSum hI γ ρ V k (side3 c 0) - cuspSum hI γ ρ V k (side3 c 1) +
        cuspSum hI γ ρ V k (side3 c 2) - cuspSum hI γ ρ V k (side3 c 3) := fun c => by
    refine (boundaryHom_cuspSum hI γ ρ V k c).trans ((Fin.sum_univ_four _).trans ?_)
    norm_num [side3, sub_eq_add_neg, pow_succ]
  have hone : ∀ σ, boundaryHom hI γ ρ 2 (cuspSum hI γ ρ V k (prismLow σ) -
        cuspSum hI γ ρ V k (prismMid σ) + cuspSum hI γ ρ V k (prismHigh σ)) =
      cuspSum hI γ ρ V k (triShape σ) + cuspSum hI γ ρ V k (side3 (prismLow σ) 2) -
        cuspSum hI γ ρ V k (side3 (prismLow σ) 3) + cuspSum hI γ ρ V k (side3 (prismMid σ) 3) -
        cuspSum hI γ ρ V k (side3 (prismHigh σ) 1) - cuspSum hI γ ρ V k (cuspTri σ) := fun σ => by
    obtain ⟨h0, h1, h2, h3, ⟨m, hm0, hm⟩, m', hm0', hm'⟩ := side3_prism σ
    simp only [map_add, map_sub, hb, h0, h1, h2, h3,
      cuspSum_eq_zero hI γ ρ k hρ h (side3 (prismMid σ) 0) hm0 hm,
      cuspSum_eq_zero hI γ ρ k hρ h (side3 (prismHigh σ) 0) hm0' hm']
    abel
  simp only [map_sum, map_smul, hone]
  simp only [smul_add, smul_sub, sum_add_distrib, sum_sub_distrib]
  rw [sum_sign_smul_eq_zero (fun σ => cuspSum hI γ ρ V k (side3 (prismLow σ) 2)) (swap 1 2)
      (by decide) fun σ => by rw [(side3_prism_mul σ).1],
    sum_sign_smul_eq_zero (fun σ => cuspSum hI γ ρ V k (side3 (prismLow σ) 3)) (swap 0 1)
      (by decide) fun σ => by rw [(side3_prism_mul σ).2.1],
    sum_sign_smul_eq_zero (fun σ => cuspSum hI γ ρ V k (side3 (prismMid σ) 3)) (swap 0 1)
      (by decide) fun σ => by rw [(side3_prism_mul σ).2.2.1],
    sum_sign_smul_eq_zero (fun σ => cuspSum hI γ ρ V k (side3 (prismHigh σ) 1)) (swap 1 2)
      (by decide) fun σ => by rw [(side3_prism_mul σ).2.2.2]]
  simp [signedSurface]

/-- A chamber only sees the first two and the first three vertices as sets. -/
theorem chamber_eq_of_sameTet {t : T.Tet} {π π' : Perm (Fin 4)}
    (hπ : ∀ d : Fin 4, d ≠ 0 → ∀ i, π.symm (π' i) ≤ d ↔ i ≤ d) (u : Fin 3 → ℂ) :
    chamber hI γ ρ (t, π') u = chamber hI γ ρ (t, π) u := by
  simp only [chamber, LinearMap.sum_apply, LinearMap.smul_apply]
  refine sum_congr rfl fun σ _ => congrArg _ (chainAt_sameTet hI γ ρ _ (fun d hd => hπ d ?_) u)
  have key : ∀ σ, (0 : Fin 4) ∉ ((triShape σ).1 0).1 := by decide +kernel
  rintro rfl
  exact key σ hd

open Classical in
/-- The discs at a cusp, wedge by wedge: the two chambers at each wedge that starts there. -/
theorem edgeHom_topCycles (h : T.IsOrientedIdeal) {n : ℕ} (c : Fin n ≃ T.Cusp) (j : Fin n) :
    edgeHom hI γ ρ V (V.topCycles c j) =
      ∑ s : T.Wedge, (if T.cuspAt s.1 (s.2.1 0) = c j then (1 : ℂ) else 0) •
        (chamber hI γ ρ (s.1, s.2.1 * swap 2 3) - chamber hI γ ρ (s.1, s.2.1))
          (flagVec V (s.1, s.2.1)) := by
  let f : T.Wedge → Chains hI 2 := fun s =>
    (if T.cuspAt s.1 (s.2.1 0) = c j then (1 : ℂ) else 0) •
      (chamber hI γ ρ (s.1, s.2.1 * swap 2 3) - chamber hI γ ρ (s.1, s.2.1))
        (flagVec V (s.1, s.2.1))
  have hinv : ∀ v : T.CuspVertex, CuspVertex.opposite T (CuspVertex.opposite T v) = v := fun v => by
    obtain ⟨⟨⟨u, i, j⟩, hij⟩, rfl⟩ := Quot.mk_surjective v
    rfl
  have hopp : ∀ v : T.CuspVertex,
      ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = CuspVertex.opposite T v, f s =
        ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = v, f (Wedge.reverse T s) := fun v =>
    Finset.sum_bij' (fun s _ => Wedge.reverse T s) (fun s _ => Wedge.reverse T s)
      (fun s hs => by
        simp only [mem_filter, mem_univ, true_and] at hs ⊢
        rw [vertexAt_corner_reverse, hs, hinv])
      (fun s hs => by
        simp only [mem_filter, mem_univ, true_and] at hs ⊢
        rw [vertexAt_corner_reverse, hs])
      (fun s _ => Wedge.reverse_reverse T s) (fun s _ => Wedge.reverse_reverse T s)
      fun s _ => by rw [Wedge.reverse_reverse]
  have hsum : ∑ s, f s = ∑ e : T.Edge,
      ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = edgeVertex e,
        (f s + f (Wedge.reverse T s)) := by
    rw [← Finset.sum_fiberwise univ (fun s : T.Wedge => T.vertexAt (Wedge.corner T s)) f,
      ← Finset.sum_fiberwise univ (CuspVertex.edge T)]
    refine sum_congr rfl fun e _ => ?_
    conv_lhs => rw [← edge_edgeVertex e]
    rw [CuspVertex.filter_edge, sum_pair (CuspVertex.opposite_ne h _).symm, hopp, sum_add_distrib]
  show _ = ∑ s, f s
  rw [hsum]
  simp only [edgeHom, LinearMap.sum_apply, LinearMap.comp_apply, mulVecLin_apply]
  refine sum_congr rfl fun e _ => sum_congr rfl fun s hs => ?_
  have hv := (mem_filter.1 hs).2
  have h0 : T.cuspAt s.1 (s.2.1 0) = CuspVertex.cusp T (edgeVertex e) := by rw [← hv]; rfl
  have h1 : T.cuspAt s.1 (s.2.1 1) =
      CuspVertex.cusp T (CuspVertex.opposite T (edgeVertex e)) := by rw [← hv]; rfl
  have hy : LinearMap.funLeft ℂ ℂ (fun i => (e, i)) (V.topCycles c j) =
      V.wedgeFrame (baseWedge e) *ᵥ ![if T.cuspAt s.1 (s.2.1 0) = c j then 1 else 0,
        -(if T.cuspAt s.1 (s.2.1 1) = c j then 1 else 0), 0] := by
    funext i
    rw [VertexLift.wedgeFrame, frameMatrix_mulVec, h0, h1]
    simp only [VertexLift.topCycles, VertexLift.vertexVec, LinearMap.funLeft_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      cons_val_zero, cons_val_one, Matrix.cons_val, smul_eq_mul, zero_mul, add_zero, neg_mul]
    ring
  have hne := fun (w : T.Wedge) => w.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 1)
  have hunit : IsUnit (V.wedgeFrame (baseWedge e)).det := by
    rw [VertexLift.wedgeFrame, det_frameMatrix (V.brk_ne_zero _ _ _ (hne _)), isUnit_iff_ne_zero]
    exact neg_ne_zero.2 (pow_ne_zero 2 (V.brk_ne_zero _ _ _ (hne _)))
  obtain ⟨r0, r1, r2, r3⟩ := Wedge.reverse_apply s
  have hrev : (Wedge.reverse T s).2.1 = s.2.1 * (swap 2 3 * swap 0 1) :=
    Equiv.ext fun i => by fin_cases i <;> simp [Perm.mul_apply, r0, r1, r2, r3, swap_apply_def]
  have hd : ∀ π : Perm (Fin 4), ∀ d : Fin 4, d ≠ 0 → ∀ i,
      π.symm ((π * swap (0 : Fin 4) 1 : Perm (Fin 4)) i) ≤ d ↔ i ≤ d := fun π d hd i => by
    have key : ∀ d : Fin 4, d ≠ 0 → ∀ i, swap (0 : Fin 4) 1 i ≤ d ↔ i ≤ d := by decide +kernel
    simpa [Perm.mul_apply] using key d hd i
  have c1 : ∀ u, chamber hI γ ρ (s.1, (Wedge.reverse T s).2.1 * swap 2 3) u =
      chamber hI γ ρ (s.1, s.2.1) u := fun u => by
    rw [hrev, show s.2.1 * (swap 2 3 * swap 0 1) * swap 2 3 = s.2.1 * swap (0 : Fin 4) 1 by
      rw [mul_assoc]; congr 1; decide]
    exact chamber_eq_of_sameTet hI γ ρ (hd s.2.1) u
  have c2 : ∀ u, chamber hI γ ρ (s.1, (Wedge.reverse T s).2.1) u =
      chamber hI γ ρ (s.1, s.2.1 * swap 2 3) u := fun u => by
    rw [hrev, ← mul_assoc]
    exact chamber_eq_of_sameTet hI γ ρ (hd _) u
  rw [hy, mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul _ hunit, mul_one,
    VertexLift.wedgeFrame, frameMatrix_mulVec]
  simp only [f, flagVec, show (Wedge.reverse T s).1 = s.1 from rfl, r0, LinearMap.sub_apply, c1, c2,
    map_add, map_smul, cons_val_zero, cons_val_one, Matrix.cons_val, zero_smul, add_zero]
  rcases eq_or_ne (T.cuspAt s.1 (s.2.1 0)) (c j) with g0 | g0 <;>
    rcases eq_or_ne (T.cuspAt s.1 (s.2.1 1)) (c j) with g1 | g1 <;> simp [g0, g1]

include hρ in
/-- **The cycle of a cusp**: the image of the discs at a cusp and the signed triangles of the
surface there add up to a boundary. -/
theorem edgeHom_topCycles_add_signedSurface (h : T.IsOrientedIdeal) {n : ℕ} (c : Fin n ≃ T.Cusp)
    (j : Fin n) :
    ∃ w, boundaryHom hI γ ρ 2 w =
      edgeHom hI γ ρ V (V.topCycles c j) + signedSurface hI γ ρ V (c j) := by
  classical
  have key : edgeHom hI γ ρ V (V.topCycles c j) =
      -∑ σ, ((Perm.sign σ : ℤ) : ℂ) • cuspSum hI γ ρ V (c j) (triShape σ) := by
    have hflag : ∑ σ, ((Perm.sign σ : ℤ) : ℂ) • cuspSum hI γ ρ V (c j) (triShape σ) =
        ∑ x : CuspFlag (c j), ((Perm.sign x.1.2 : ℤ) : ℂ) •
          chamber hI γ ρ x.1 (flagVec V x.1) := by
      simp only [cuspSum, chamber, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun σ _ => smul_comm _ _ _
    let g : Flag T → Chains hI 2 := fun x =>
      (if T.cuspAt x.1 (x.2 0) = c j then (1 : ℂ) else 0) •
        ((Perm.sign x.2 : ℤ) : ℂ) • chamber hI γ ρ x (flagVec V x)
    have hall : ∑ x : CuspFlag (c j), ((Perm.sign x.1.2 : ℤ) : ℂ) •
        chamber hI γ ρ x.1 (flagVec V x.1) = ∑ x, g x := by
      simp only [g, ite_smul, one_smul, zero_smul, ← sum_filter]
      exact (Finset.sum_subtype _ (by simp) fun x : Flag T => ((Perm.sign x.2 : ℤ) : ℂ) •
        chamber hI γ ρ x (flagVec V x)).symm
    let pairs : T.Wedge ⊕ T.Wedge ≃ Flag T := Equiv.ofBijective
      (Sum.elim (fun s => (s.1, s.2.1)) fun s => (s.1, s.2.1 * swap 2 3)) <| by
      have hs : ∀ π : Perm (Fin 4), Perm.sign (π * swap 2 3) = -Perm.sign π := fun π => by
        rw [Perm.sign_mul, Perm.sign_swap (by decide), mul_neg, mul_one]
      constructor
      · refine Function.Injective.sumElim (fun a b e => ?_) (fun a b e => ?_) fun a b e => ?_
        · simp only [Prod.mk.injEq] at e
          exact Prod.ext e.1 (Subtype.ext e.2)
        · simp only [Prod.mk.injEq, mul_left_inj] at e
          exact Prod.ext e.1 (Subtype.ext e.2)
        · simp only [Prod.mk.injEq] at e
          have := congrArg Perm.sign e.2
          rw [a.2.2, hs, b.2.2] at this
          exact absurd this (by decide)
      · rintro ⟨t, π⟩
        rcases Int.units_eq_one_or (Perm.sign π) with hp | hp
        · exact ⟨Sum.inl (t, ⟨π, hp⟩), rfl⟩
        · exact ⟨Sum.inr (t, ⟨π * swap 2 3, by rw [hs, hp, neg_neg]⟩),
            by simp [mul_assoc]⟩
    rw [hflag, hall, edgeHom_topCycles hI γ ρ h c j, ← pairs.sum_comp, Fintype.sum_sum_type,
      ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    have el : pairs (Sum.inl s) = (s.1, s.2.1) := rfl
    have er : pairs (Sum.inr s) = (s.1, s.2.1 * swap 2 3) := rfl
    simp only [g, el, er, flagVec, Perm.mul_apply,
      Perm.sign_mul, Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide), s.2.2,
      show swap (2 : Fin 4) 3 0 = 0 by decide, LinearMap.sub_apply, one_mul, Units.val_one,
      Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul, smul_sub, smul_neg]
    abel
  refine ⟨-∑ σ, ((Perm.sign σ : ℤ) : ℂ) • (cuspSum hI γ ρ V (c j) (prismLow σ) -
    cuspSum hI γ ρ V (c j) (prismMid σ) + cuspSum hI γ ρ V (c j) (prismHigh σ)), ?_⟩
  rw [map_neg, boundaryHom_prism hI γ ρ (c j) hρ h, key]
  abel

include hρ in
/-- The signed triangles at a cusp are minus its signs times the parallel section. -/
theorem signedSurface_apply (h : T.Cusp) (q : (triangulation hI).Simplex 2 × Fin 3) :
    signedSurface hI γ ρ V h q =
      -((cuspSigning hI h q.1 : ℂ) * cuspSection hI γ ρ V (q.1.vertex 0) q.2) := by
  classical
  have hone : ∀ σ x, ((Perm.sign σ : ℤ) : ℂ) * (if T.cuspAt x.1 (x.2 0) = h then
        ((Perm.sign x.2 : ℤ) : ℂ) * chainHom hI γ ρ (cuspTri σ) x (flagVec V x) q else 0) =
      ((if q.1.1 = (cellAt (cuspTri σ) x).support then (Perm.sign σ : ℤ) * flagSign h x else 0 :
        ℤ) : ℂ) * cuspSection hI γ ρ V (q.1.vertex 0) q.2 := by
    intro σ x
    by_cases hq : q.1.1 = (cellAt (cuspTri σ) x).support
    · have hv : q.1.vertex 0 = number T ((cellAt (cuspTri σ) x).vertex 0) := by
        rw [← orderEmbOfFin_support]
        simp only [TriangulationB.Simplex.vertex, hq]
      rw [hv, vertex_cellAt, cuspSection_number hI γ ρ hρ (zero_mem_cuspTri σ 0) x, if_pos hq,
        chainHom]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, chainAt, if_pos hq, flagSign]
      split_ifs <;> push_cast <;> ring
    · simp [chainHom, chainAt, hq]
  simp only [signedSurface, cuspSum, cuspSigning, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_neg, Int.cast_sum, sum_mul, neg_mul, neg_neg]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_congr rfl fun x _ => hone σ x, ← mul_sum, ← sum_filter,
    Finset.sum_subtype _ (p := fun x : Flag T => T.cuspAt x.1 (x.2 0) = h) (by simp)]

include hρ in
/-- **The discs at a cusp are its torus**: their image and the triangles of the torus, signed and
tensored with the parallel section, differ by a boundary. -/
theorem exists_boundary_topCycles (h : T.IsOrientedIdeal) {n : ℕ} (c : Fin n ≃ T.Cusp)
    (j : Fin n) :
    ∃ w, inclMatrix hI γ ρ V 2 *ᵥ V.topCycles c j -
        (fun q => (cuspSigning hI (c j) q.1 : ℂ) * cuspSection hI γ ρ V (q.1.vertex 0) q.2) =
      (triangulation hI).twistedBoundary (Hyperbolic.adjointPSL.comp ρ) (lifts γ) 2 *ᵥ w := by
  obtain ⟨w, hw⟩ := edgeHom_topCycles_add_signedSurface hI γ ρ hρ h c j
  refine ⟨w, ?_⟩
  have hs : signedSurface hI γ ρ V (c j) =
      -fun q => (cuspSigning hI (c j) q.1 : ℂ) * cuspSection hI γ ρ V (q.1.vertex 0) q.2 :=
    funext (signedSurface_apply hI γ ρ (hρ := hρ) (c j))
  rw [inclMatrix_two_mulVec, sub_eq_add_neg, ← hs]
  exact hw.symm

end SpineCalculus.OneLoop.Truncated

end
