/-
An irreducible representation of a surface group and the Hamiltonian cocycle of a trace function.
-/
import Canon.CharacterVariety.GoldmanBracket.Adjoint
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Duality
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.TraceForm
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle
import Canon.Lemmas.WittenVolume.CycleSign
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Twists along a handle

A vector fixed by a standard generator `aᵢ` of a surface group gives a cocycle that moves the other
generator `bᵢ` of the handle alone.  For an irreducible representation in `SL₂(ℂ)` it is the
Hamiltonian cocycle of the trace function of `aᵢ`.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_twistCocycle`: the cocycle.
* `ComparisonTheorems.GoldmanBracket.exists_irreducible_twist`: an irreducible representation of the group
  of a closed surface of genus at least two with such a cocycle.
-/

open Goldman LieAlgebra.SpecialLinear Matrix groupCohomology
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

attribute [local instance 100] LieRing.ofAssociativeRing

section Twist

variable {g : ℕ} {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : Representation k (SurfaceGroup g) V} {B : LinearMap.BilinForm k V}

/-- **The twist along a standard generator.**  A vector `F` fixed by `aᵢ` gives the cocycle that
moves `bᵢ` alone, and its cup product with a cocycle `v` on the chain of the relator is
`-B F (v aᵢ)`. -/
theorem exists_twistCocycle (hB : ∀ (w : SurfaceGroup g) (x y : V), B (ρ w x) (ρ w y) = B x y)
    (i : Fin g) {F : V} (hF : ρ (surfaceA g i) F = F) :
    ∃ w : SurfaceGroup g → V, (∀ x y, w (x * y) = w x + ρ x (w y)) ∧
      w (surfaceB g i) = ρ (surfaceB g i) F ∧
      ∀ v : SurfaceGroup g → V, (∀ x y, v (x * y) = v x + ρ x (v y)) →
        handleSum (surfaceA g) (surfaceB g) (fun x y => B (w x) (ρ x (v y))) =
          -B F (v (surfaceA g i)) := by
  have hF' : ρ (surfaceA g i)⁻¹ F = F := by
    conv_lhs => rw [← hF]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hb : ∀ (b : SurfaceGroup g) (x : V), ρ b⁻¹ (ρ b x) = x := fun b x => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  obtain ⟨w, hw, hval⟩ := exists_surfaceCocycle (ρ := ρ)
    (0, Pi.single i (ρ (surfaceB g i) F)) (by
      simp only [relatorDifferential, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases eq_or_ne j i with rfl | hj
      · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, LinearMap.proj_apply, map_zero, zero_add,
          Pi.single_eq_same, LinearMap.sub_apply, map_mul, Module.End.mul_apply,
          commutatorElement_def, hb, hF', sub_self]
      · simp [Pi.single_eq_of_ne hj])
  have ha : ∀ j, w (surfaceA g j) = 0 := fun j => (hval j).1
  have hbi : w (surfaceB g i) = ρ (surfaceB g i) F := (hval i).2.trans (Pi.single_eq_same i _)
  have hbj : ∀ j, j ≠ i → w (surfaceB g j) = 0 := fun j hj =>
    (hval j).2.trans (Pi.single_eq_of_ne hj _)
  have hinv : ∀ x, w x = 0 → w x⁻¹ = 0 := fun x hx => by rw [cocycle_inv hw, hx, map_zero, neg_zero]
  have hc : ∀ j, w ⁅surfaceA g j, surfaceB g j⁆ = 0 := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [commutatorElement_def, hw, hw, hw, ha, hinv _ (ha _), hbi, cocycle_inv hw, hbi, hb]
      simp only [map_mul, Module.End.mul_apply, map_neg, hF', map_zero]
      abel
    · rw [commutatorElement_def, hw, hw, hw, ha, hinv _ (ha _), hbj j hj, hinv _ (hbj j hj)]
      simp
  have hP : ∀ n, n ≤ g → w (commutatorPrefix (surfaceA g) (surfaceB g) n) = 0 := by
    intro n hn
    induction n with
    | zero => rw [commutatorPrefix_zero, cocycle_one hw]
    | succ n ih =>
      rw [commutatorPrefix_succ (surfaceA g) (surfaceB g) ⟨n, hn⟩, hw, hc, map_zero, add_zero]
      exact ih (Nat.le_of_succ_le hn)
  have hL : ∀ x, w x = 0 → leftTranslated ρ w x = 0 := fun x hx => by
    rw [leftTranslated, hx, map_zero]
  have hshift : ∀ (j : Fin g) x,
      leftTranslated ρ w (commutatorPrefix (surfaceA g) (surfaceB g) j * x) =
        leftTranslated ρ w x := fun j x => by
    rw [leftTranslated_mul hw, hL _ (hP j j.2.le), map_zero, zero_add]
  refine ⟨w, hw, hbi, fun v hv => ?_⟩
  rw [handleSum_cup hB hw hv, Finset.sum_eq_single i]
  · rw [hL _ (hP i i.2.le), hshift, hshift, hshift, hL _ (ha i), hL _ (hc i), sub_self, map_zero,
      LinearMap.zero_apply, add_zero, zero_sub, map_neg, LinearMap.neg_apply]
    congr 3
    rw [leftTranslated, hw, hw, ha, hinv _ (ha _), hbi, map_zero, add_zero, zero_add]
    simp only [_root_.mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply, hb, hF]
  · intro j _ hj
    rw [hL _ (hP j j.2.le), hshift, hshift, hshift, hL _ (ha j), hL _ (hc j), hL, sub_self,
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply, add_zero]
    rw [hw, hw, ha, hinv _ (ha _), hbj j hj]
    simp
  · exact fun h => absurd (Finset.mem_univ i) h

end Twist

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}

/-- Up to a sign the fundamental class is the chain of the relator, for complex values. -/
theorem exists_sign_linearCombination_complex (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ z, IsFundamentalGroupCycle o x z →
      ∀ f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℂ,
        (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
        Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) z =
          s * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b) := by
  obtain ⟨s, hs, hval⟩ := exists_sign_linearCombination_eq_handleSum o hS hg e
  refine ⟨s, hs.imp (fun h => by simp [h]) fun h => by simp [h], fun z hz f hf h1 => ?_⟩
  have key : ∀ κ : ℂ →+ ℝ, κ (Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) z) =
      s * κ (handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b)) := fun κ => by
    refine Eq.trans ?_ ((hval z hz (fun a b => κ (f a b))
      (fun a b d => by rw [← map_add, hf, map_add]) (by rw [h1, map_zero])).trans ?_)
    · rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
      exact Finsupp.sum_congr fun p _ => map_zsmul κ _ _
    · simp only [handleSum, map_sum, map_sub, map_add]
  exact Complex.ext ((key Complex.reAddGroupHom).trans (by simp))
    ((key Complex.imAddGroupHom).trans (by simp))

/-- The matrix `diag (2, 1/2)`. -/
def matA : SpecialLinearGroup (Fin 2) ℂ := ⟨!![2, 0; 0, 2⁻¹], by simp⟩

/-- The matrix with the rows `(1, 1)` and `(1, 2)`. -/
def matB : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 1; 1, 2], by rw [det_fin_two]; norm_num⟩

/-- The representation of the group of a surface of genus `n + 2` that sends `a₀` and `b₁` to the
first matrix, `b₀` and `a₁` to the second and the other generators to `1`. -/
def handleRep (n : ℕ) : SurfaceGroup (n + 2) →* SpecialLinearGroup (Fin 2) ℂ :=
  PresentedGroup.toGroup
    (f := Sum.elim (Fin.cons matA (Fin.cons matB fun _ => 1))
      (Fin.cons matB (Fin.cons matA fun _ => 1))) (by
    rintro r rfl
    simp only [SurfaceGroup.relator, map_list_prod, List.map_ofFn]
    rw [List.ofFn_succ, List.ofFn_succ]
    simp [commutatorElement_def]
    group)

/-- The values of the representation at the generators of the first handle. -/
theorem handleRep_surface (n : ℕ) : handleRep n (surfaceA (n + 2) 0) = matA ∧
    handleRep n (surfaceB (n + 2) 0) = matB :=
  ⟨PresentedGroup.toGroup.of _, PresentedGroup.toGroup.of _⟩

/-- The two matrices have no common eigenvector. -/
theorem not_exists_eigenvector {v : Fin 2 → ℂ} {s t : ℂ} (hA : matA.1 *ᵥ v = s • v)
    (hB : matB.1 *ᵥ v = t • v) : v = 0 := by
  have h0 := congrFun hA 0
  have h1 := congrFun hA 1
  have h2 := congrFun hB 0
  have h3 := congrFun hB 1
  simp only [matA, matB, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, Pi.smul_apply, smul_eq_mul, zero_mul, one_mul, add_zero,
    zero_add] at h0 h1 h2 h3
  have h4 : v 0 * v 1 = 0 := by linear_combination (2 / 3) * (v 1 * h0 - v 0 * h1)
  rcases mul_eq_zero.1 h4 with h | h
  · rw [h, zero_add, mul_zero] at h2
    exact funext fun i => by fin_cases i <;> assumption
  · rw [h, mul_zero, mul_zero, add_zero] at h3
    exact funext fun i => by fin_cases i <;> assumption

/-- **The twist on a closed surface.**  Let `F` be fixed by the value `φ(aᵢ)` of a representation of
the surface group.  Some cocycle has the value `φ(bᵢ) F φ(bᵢ)⁻¹` at `bᵢ`, and up to a sign, which
depends on the orientation alone, its cup product with a cocycle `v` is `c tr (F v(aᵢ))`. -/
theorem exists_surface_twist (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (c : ℂ)
    (e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g)
    {ε : FundamentalGroup S x ≃* SurfaceGroup g} (hε : ∀ γ, ε γ = e (.op γ⁻¹)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ (φ : SurfaceGroup g →* SpecialLinearGroup (Fin 2) ℂ) (i : Fin g)
      (F : sl (Fin 2) ℂ), adjoint (φ (surfaceA g i)) F = F →
      ∃ w : cocycles₁ (Rep.of (adjoint.comp (φ.comp ε.toMonoidHom))),
        w (ε.symm (surfaceB g i)) = adjoint (φ (surfaceB g i)) F ∧
        ∀ z, IsFundamentalGroupCycle o x z →
          ∀ v : cocycles₁ (Rep.of (adjoint.comp (φ.comp ε.toMonoidHom))),
            (z.sum fun ab n => n • (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ))
              (w ab.1.unop⁻¹) (adjoint (φ (ε ab.1.unop⁻¹)) (v ab.2.unop⁻¹))) =
              -(s * (c * Matrix.trace (F.1 * (v (ε.symm (surfaceA g i))).1))) := by
  obtain ⟨s, hs, hval⟩ := exists_sign_linearCombination_complex o hS hg e
  refine ⟨s, hs, fun φ i F hF => ?_⟩
  obtain ⟨w, hw, hwb, hdual⟩ := exists_twistCocycle (ρ := adjoint.comp φ)
    (B := c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ))
    (fun y X Y => smul_traceForm_adjoint c (φ y) X Y) i hF
  refine ⟨⟨fun γ => w (ε γ), (mem_cocycles₁_iff _).2 fun a b => ?_⟩, ?_, fun z hz v => ?_⟩
  · exact (congrArg w (map_mul ε a b)).trans ((hw _ _).trans (add_comm _ _))
  · exact (congrArg w (ε.apply_symm_apply _)).trans hwb
  · have he : ∀ a : (FundamentalGroup S x)ᵐᵒᵖ, ε a.unop⁻¹ = e a := fun a => by
      rw [hε, inv_inv, MulOpposite.op_unop]
    have hv : ∀ a b : (FundamentalGroup S x)ᵐᵒᵖ,
        v (a * b).unop⁻¹ = v a.unop⁻¹ + adjoint (φ (e a)) (v b.unop⁻¹) := fun a b => by
      rw [MulOpposite.unop_mul, _root_.mul_inv_rev, ← he, add_comm]
      exact (mem_cocycles₁_iff _).1 v.2 _ _
    have hw' : ∀ a b, w (e (a * b)) = w (e a) + adjoint (φ (e a)) (w (e b)) := fun a b => by
      rw [map_mul]
      exact hw _ _
    have h := hval z hz (fun a b => (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ))
        (w (e a)) (adjoint (φ (e a)) (v b.unop⁻¹)))
      (cup_isCocycle (ρ := (adjoint.comp φ).comp e.toMonoidHom)
        (fun a X Y => smul_traceForm_adjoint c (φ (e a)) X Y) hw' hv) (by
          rw [map_one, cocycle_one hw, map_zero, LinearMap.zero_apply])
    simp only [e.apply_symm_apply] at h
    have hs : ∀ y, (e.symm y).unop⁻¹ = ε.symm y := fun y =>
      (ε.symm_apply_eq.2 ((he _).trans (e.apply_symm_apply y)).symm).symm
    have h1 := hdual (fun y => v (ε.symm y)) fun a b => by
      have h2 := (mem_cocycles₁_iff _).1 v.2 (ε.symm a) (ε.symm b)
      rw [← map_mul] at h2
      refine h2.trans ((add_comm _ _).trans (congrArg (v (ε.symm a) + ·) ?_))
      exact congrArg (fun y => adjoint (φ y) (v (ε.symm b))) (ε.apply_symm_apply a)
    simp only [hs] at h
    refine Eq.trans (Finsupp.sum_congr fun ab _ => ?_) (h.trans ((congrArg (s * ·) h1).trans ?_))
    · show z ab • (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) (w (ε ab.1.unop⁻¹))
        (adjoint (φ (ε ab.1.unop⁻¹)) (v ab.2.unop⁻¹)) = _
      rw [he]
      rfl
    · rw [smul_traceForm_apply, mul_neg]

/-- The diagonal matrices of trace zero are fixed by the first matrix. -/
theorem adjoint_matA {r : ℂ} {F : sl (Fin 2) ℂ} (hF : F.1 = !![-r, 0; 0, r]) :
    adjoint matA F = F := by
  have h : matA.1 * F.1 = F.1 * matA.1 := by
    rw [hF]
    simp [matA, mul_comm]
  have h1 : matA.1 * matA⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel matA)
  refine Subtype.ext ?_
  show matA.1 * F.1 * matA⁻¹.1 = F.1
  rw [h, mul_assoc, h1, mul_one]

/-- The derivative of the trace at the second matrix in the direction of a diagonal matrix. -/
theorem trace_adjoint_matB {r : ℂ} {F : sl (Fin 2) ℂ} (hF : F.1 = !![-r, 0; 0, r]) :
    Matrix.trace ((adjoint matB F).1 * matB.1) = r := by
  have h1 : matB⁻¹.1 * matB.1 = 1 := congrArg Subtype.val (inv_mul_cancel matB)
  show Matrix.trace (matB.1 * F.1 * matB⁻¹.1 * matB.1) = r
  rw [mul_assoc, h1, mul_one, hF, trace_fin_two]
  simp [matB]
  ring

/-- The matrix dual to the derivative of the trace at the first matrix. -/
theorem trace_mul_matA {c s : ℂ} (hc : c ≠ 0) (hs : s * s = 1) (X : sl (Fin 2) ℂ) :
    -(s * (c * Matrix.trace (!![-(s * (c⁻¹ * (3 / 4))), 0; 0, s * (c⁻¹ * (3 / 4))] * X.1))) =
      Matrix.trace (X.1 * matA.1) := by
  have h : X.1 0 0 + X.1 1 1 = 0 := (trace_fin_two _).symm.trans X.2
  rw [eta_fin_two X.1, eq_neg_of_add_eq_zero_right h]
  simp only [matA, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one]
  field_simp
  linear_combination (12 * X.1 0 0) * hs

/-- **An irreducible representation and a Hamiltonian cocycle.**  The group of a closed surface of
genus at least two has an irreducible representation in `SL₂(ℂ)` and two elements `α` and `β` such
that a cocycle `w` is dual to the derivative of the trace of `α` for the cup product, and the
derivative of the trace of `β` along `w` is `3 / 4c` or `-3 / 4c`. -/
theorem exists_irreducible_twist (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) {c : ℂ}
    (hc : c ≠ 0) : ∃ (ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ)
      (α β : FundamentalGroup S x) (w : cocycles₁ (Rep.of (adjoint.comp ρ))) (s : ℂ),
      (¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (ρ γ).1 *ᵥ v = t • v) ∧ (s = 1 ∨ s = -1) ∧
      (∀ z, IsFundamentalGroupCycle o x z → ∀ v : cocycles₁ (Rep.of (adjoint.comp ρ)),
        (z.sum fun ab n => n • (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ))
          (w ab.1.unop⁻¹) (adjoint (ρ ab.1.unop⁻¹) (v ab.2.unop⁻¹))) =
            Matrix.trace ((v α).1 * (ρ α).1)) ∧
      Matrix.trace ((w β).1 * (ρ β).1) = s * (c⁻¹ * (3 / 4)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨ε, hε⟩ : ∃ ε : FundamentalGroup S x ≃* SurfaceGroup (n + 2), ∀ γ, ε γ = e (.op γ⁻¹) :=
    ⟨(MulEquiv.inv' _).trans e, fun γ => rfl⟩
  obtain ⟨s, hs, htw⟩ := exists_surface_twist o hS (by omega) c e hε
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨hA, hB⟩ := handleRep_surface n
  obtain ⟨F, hF⟩ : ∃ F : sl (Fin 2) ℂ,
      F.1 = !![-(s * (c⁻¹ * (3 / 4))), 0; 0, s * (c⁻¹ * (3 / 4))] :=
    ⟨⟨_, by simp [LieAlgebra.SpecialLinear.sl, trace_fin_two]⟩, rfl⟩
  obtain ⟨w, hwb, hdual⟩ := htw (handleRep n) 0 F (by rw [hA, adjoint_matA hF])
  have hρA : (handleRep n).comp ε.toMonoidHom (ε.symm (surfaceA (n + 2) 0)) = matA :=
    (congrArg (handleRep n) (ε.apply_symm_apply _)).trans hA
  have hρB : (handleRep n).comp ε.toMonoidHom (ε.symm (surfaceB (n + 2) 0)) = matB :=
    (congrArg (handleRep n) (ε.apply_symm_apply _)).trans hB
  rw [hB] at hwb
  rw [hF] at hdual
  refine ⟨(handleRep n).comp ε.toMonoidHom, ε.symm (surfaceA (n + 2) 0),
    ε.symm (surfaceB (n + 2) 0), w, s, ?_, hs, fun z hz v => (hdual z hz v).trans ?_, ?_⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨t, ht⟩ := h (ε.symm (surfaceA (n + 2) 0))
    obtain ⟨r, hr⟩ := h (ε.symm (surfaceB (n + 2) 0))
    rw [hρA] at ht
    rw [hρB] at hr
    exact hv (not_exists_eigenvector ht hr)
  · exact (trace_mul_matA hc hss _).trans (congrArg
      (fun Y : SpecialLinearGroup (Fin 2) ℂ => Matrix.trace (Subtype.val _ * Y.1)) hρA.symm)
  · exact (congrArg₂ (fun (X : sl (Fin 2) ℂ) (Y : SpecialLinearGroup (Fin 2) ℂ) =>
      Matrix.trace (X.1 * Y.1)) hwb hρB).trans (trace_adjoint_matB hF)

end Surface

end ComparisonTheorems.GoldmanBracket

end
