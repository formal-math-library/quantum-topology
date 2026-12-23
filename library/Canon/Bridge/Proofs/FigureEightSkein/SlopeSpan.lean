/-
Reduction of the handlebody module by two slope curves of different heights.
-/
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Reduction
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Triangle

/-!
# Reduction by two slope curves

A curve of height `b` reached from the base triangle that acts, modulo a subspace, as a
combination of the identity and of the next curve of its triangle reduces the module to the powers
below `b`, provided the next curve has height less than `b`.

## Main results

* `Canon.Skein.span_pow_apply_sup_eq_top_of_height_lt`
* `Canon.PlatModel.span_pow_sup_eq_top_of_height_lt`
-/

noncomputable section

open Polynomial MulOpposite
open scoped Manifold ContDiff

namespace Canon.Skein

open SlopeTriangle

variable {R : Type*} [CommRing R] {K : Type*} [CommRing K] [Algebra R K] {𝒜 : Type*} [Ring 𝒜]
  [Algebra R 𝒜] {S : Type*} [AddCommGroup S] [Module K S] [Module R S] [IsScalarTower R K S]
  {T₀ T : SlopeTriangle 𝒜} {q : Rˣ} {c₀ c β : K}

/-- The reached triangles of a base triangle lift to reached triangles of the model: the lifts
have the same forms and act as the curves do through a map of the polynomials. -/
theorem exists_reaches_slopeModel (act : 𝒜 →ₐ[R] Module.End K S) (v₀ : S)
    (hT₀ : IsTriangle q T₀) (hform₀ : T₀.1.form = (1, 0, 0)) (hform₁ : T₀.2.1.form = (0, 0, 1))
    (hform₂ : T₀.2.2.form = (1, 1, 1))
    (hG : act T₀.1.elem v₀ = algebraMap R K (-((q : R) + ↑q⁻¹)) • v₀)
    (hZ : act T₀.2.2.elem v₀ = algebraMap R K (-(q : R) ^ 2) • act T₀.2.1.elem v₀ + β • v₀)
    (hc₀ : ∀ s, act T₀.1.const s = c₀ • s) (hc₁ : ∀ s, act T₀.2.1.const s = c • s)
    (hc₂ : ∀ s, act T₀.2.2.const s = c • s) (π : K[X] →ₗ[K] S)
    (hπ : ∀ n, π (X ^ n) = (act T₀.2.1.elem ^ n) v₀) (hT : Reaches q T₀ T) :
    ∃ T' : SlopeTriangle (Module.End K K[X]), Reaches q (slopeModel q c₀ c β) T' ∧
      (T'.1.form = T.1.form ∧ (∀ p, π (T'.1.elem p) = act T.1.elem (π p)) ∧
        ∀ p, π (T'.1.const p) = act T.1.const (π p)) ∧
      (T'.2.1.form = T.2.1.form ∧ (∀ p, π (T'.2.1.elem p) = act T.2.1.elem (π p)) ∧
        ∀ p, π (T'.2.1.const p) = act T.2.1.const (π p)) ∧
      (T'.2.2.form = T.2.2.form ∧ (∀ p, π (T'.2.2.elem p) = act T.2.2.elem (π p)) ∧
        ∀ p, π (T'.2.2.const p) = act T.2.2.const (π p)) := by
  set Y := act T₀.2.1.elem
  have hπR : ∀ (t : R) (p : K[X]), π (t • p) = t • π p := fun t p => π.map_smul_of_tower t p
  set M := slopeModel q c₀ c β
  have hX : ∀ p, π (X * p) = Y (π p) := LinearMap.congr_fun
    (end_ext_pow (f := π.comp (LinearMap.mulLeft K X)) (g := Y.comp π) fun n => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_succ', hπ]
      rw [pow_succ', Module.End.mul_apply])
  have hbase : ∀ n, π (M.1.elem (X ^ n)) = act T₀.1.elem (π (X ^ n)) ∧
      π (M.2.2.elem (X ^ n)) = act T₀.2.2.elem (π (X ^ n)) := fun n => by
    rw [(slopeModel_apply_pow n).1, (slopeModel_apply_pow n).2]
    exact map_slopeValues act v₀ hT₀ hG hZ hc₀ hc₂ π hπ n
  induction hT with
  | refl =>
    refine ⟨M, .refl, ⟨hform₀.symm, LinearMap.congr_fun (end_ext_pow
        (f := π.comp M.1.elem) (g := (act T₀.1.elem).comp π) fun n => (hbase n).1),
      fun p => ?_⟩, ⟨hform₁.symm, hX, fun p => ?_⟩,
      ⟨hform₂.symm, LinearMap.congr_fun (end_ext_pow (f := π.comp M.2.2.elem)
        (g := (act T₀.2.2.elem).comp π) fun n => (hbase n).2), fun p => ?_⟩⟩
    · rw [hc₀]; exact map_smul π c₀ p
    · rw [hc₁]; exact map_smul π c p
    · rw [hc₂]; exact map_smul π c p
  | rotate _ ih =>
    obtain ⟨T', h, h₁, h₂, h₃⟩ := ih
    exact ⟨_, h.rotate, h₂, h₃, h₁⟩
  | flip _ ih =>
    obtain ⟨T', h, h₁, h₂, h₃⟩ := ih
    refine ⟨_, h.flip, h₂, h₁, ?_, fun p => ?_, h₃.2.2⟩
    · simp only [SlopeTriangle.flip, h₁.1, h₂.1, h₃.1]
    · simp only [SlopeTriangle.flip, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, hπR,
        map_smul, map_mul, Module.End.mul_apply, h₁.2.1, h₂.2.1, h₃.2.1, h₃.2.2]

/-- **Reduction by two slope curves.** If the base curves act on a module generated from `v₀` by
`Y` as in the model and a curve of height `b` reached from them acts modulo `N` as a combination
of the identity and of the next curve of its triangle, of height `b' < b`, then the powers of `Y`
below `b` span the module modulo `N`. -/
theorem span_pow_apply_sup_eq_top_of_height_lt (act : 𝒜 →ₐ[R] Module.End K S) (v₀ : S)
    (hT₀ : IsTriangle q T₀) (hform₀ : T₀.1.form = (1, 0, 0)) (hform₁ : T₀.2.1.form = (0, 0, 1))
    (hform₂ : T₀.2.2.form = (1, 1, 1))
    (hG : act T₀.1.elem v₀ = algebraMap R K (-((q : R) + ↑q⁻¹)) • v₀)
    (hZ : act T₀.2.2.elem v₀ = algebraMap R K (-(q : R) ^ 2) • act T₀.2.1.elem v₀ + β • v₀)
    (hc₀ : ∀ s, act T₀.1.const s = c₀ • s) (hc₁ : ∀ s, act T₀.2.1.const s = c • s)
    (hc₂ : ∀ s, act T₀.2.2.const s = c • s)
    (hgen : Submodule.span K (Set.range fun n : ℕ => (act T₀.2.1.elem ^ n) v₀) = ⊤)
    (hT : Reaches q T₀ T) {b b' : ℕ} (hb' : 0 < b') (hlt : b' < b)
    (hform : T.1.form.2.2 = (b : ℤ) ^ 2) (hform' : T.2.1.form.2.2 = (b' : ℤ) ^ 2) (r r' : K)
    (N : Submodule K S) (hN : ∀ s, act T.1.elem s - (r • act T.2.1.elem s + r' • s) ∈ N) :
    Submodule.span K ((fun j => (act T₀.2.1.elem ^ j) v₀) '' Set.Iio b) ⊔ N = ⊤ := by
  set π : K[X] →ₗ[K] S := (basisMonomials K).constr K fun n => (act T₀.2.1.elem ^ n) v₀
  have hπ : ∀ n, π (X ^ n) = (act T₀.2.1.elem ^ n) v₀ := fun n => by
    rw [← monomial_one_right_eq_X_pow, ← congrFun (coe_basisMonomials K) n]
    exact Module.Basis.constr_basis ..
  have hsurj : LinearMap.range π = ⊤ := eq_top_iff.2 <| hgen.ge.trans <| Submodule.span_le.2 <| by
    rintro _ ⟨n, rfl⟩
    exact ⟨X ^ n, hπ n⟩
  obtain ⟨T', hT', ⟨hf₁, he₁, -⟩, ⟨hf₂, he₂, -⟩, -⟩ := exists_reaches_slopeModel act v₀ hT₀
    hform₀ hform₁ hform₂ hG hZ hc₀ hc₁ hc₂ π hπ hT
  obtain ⟨⟨hd₁, hu₁⟩, -⟩ := exists_raises_of_reaches isBase_slopeModel hT' (by omega)
    (hf₁ ▸ hform)
  obtain ⟨⟨hd₂, -⟩, -⟩ := exists_raises_of_reaches isBase_slopeModel hT'.rotate hb'
    (show T'.2.1.form.2.2 = _ from hf₂ ▸ hform')
  replace hd₂ : DegLE T'.2.1.elem b' := hd₂
  replace hd₁ : DegLE T'.1.elem b := hd₁
  set g : Module.End K K[X] := r • T'.2.1.elem + r' • LinearMap.id
  have hg : ∀ n, (g (X ^ n)).natDegree ≤ n + b' := fun n =>
    (natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans (hd₂ n))
      ((natDegree_smul_le _ _).trans ((natDegree_X_pow_le n).trans (n.le_add_right b'))))
  have hraise : Raises (T'.1.elem - g) b := by
    refine ⟨hd₁.sub fun n => (hg n).trans (by omega), fun n => ?_⟩
    rw [topCoeff_sub, show topCoeff g b n = 0 from
      coeff_eq_zero_of_natDegree_lt ((hg n).trans_lt (by omega)), sub_zero]
    exact hu₁ n
  have h := span_pow_sup_eq_top hraise
    (g := 0) (fun n => by simp) (by omega) (N.comap π) fun k => by
      rw [Submodule.mem_comap, LinearMap.zero_apply, sub_zero, LinearMap.sub_apply, map_sub, he₁]
      simp only [g, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
        map_smul, he₂]
      exact hN _
  have h' := congrArg (Submodule.map π) h
  rw [Submodule.map_sup, Submodule.map_span, Submodule.map_top, hsurj, ← Set.image_comp,
    show π ∘ (fun j => X ^ j) = fun j => (act T₀.2.1.elem ^ j) v₀ from funext hπ] at h'
  exact eq_top_iff.2 (h'.ge.trans (sup_le_sup_left (Submodule.map_comap_le _ _) _))

/-- Reduction by two slope curves in a module over the opposite algebra. -/
theorem span_pow_apply_sup_eq_top_of_height_lt_of_opposite
    (act : 𝒜ᵐᵒᵖ →ₐ[R] Module.End K S) (v₀ : S)
    (hT₀ : IsTriangle q T₀) (hform₀ : T₀.1.form = (1, 0, 0)) (hform₁ : T₀.2.1.form = (0, 0, 1))
    (hform₂ : T₀.2.2.form = (1, 1, 1)) {g a b : R} {k : K}
    (hg : g = -((q : R) + ↑q⁻¹)) (ha : a = -(↑q⁻¹ : R) ^ 2)
    (hG : act (op T₀.1.elem) v₀ = g • v₀)
    (hZ : act (op T₀.2.2.elem) v₀ = a • act (op T₀.2.1.elem) v₀ + b • k • v₀)
    (hc₀ : ∀ s, act (op T₀.1.const) s = c₀ • s) (hc₁ : ∀ s, act (op T₀.2.1.const) s = c • s)
    (hc₂ : ∀ s, act (op T₀.2.2.const) s = c • s)
    (hgen : Submodule.span K (Set.range fun n : ℕ => (act (op T₀.2.1.elem) ^ n) v₀) = ⊤)
    (hT : Reaches q T₀ T) {n n' : ℕ} (hn' : 0 < n') (hlt : n' < n)
    (hform : T.1.form.2.2 = (n : ℤ) ^ 2) (hform' : T.2.1.form.2.2 = (n' : ℤ) ^ 2) (r r' : K)
    (N : Submodule K S)
    (hN : ∀ s, act (op T.1.elem) s - (r • act (op T.2.1.elem) s + r' • s) ∈ N) :
    Submodule.span K ((fun j => (act (op T₀.2.1.elem) ^ j) v₀) '' Set.Iio n) ⊔ N = ⊤ := by
  refine span_pow_apply_sup_eq_top_of_height_lt act v₀ hT₀.opposite hform₀ hform₁ hform₂
    (β := algebraMap R K b * k) ?_ ?_ hc₀ hc₁ hc₂ hgen (hT.opposite hT₀) hn' hlt hform hform'
    r r' N hN
  · rw [algebraMap_smul, inv_inv, add_comm, ← hg]
    exact hG
  · rw [algebraMap_smul, mul_smul, algebraMap_smul, ← ha]
    exact hZ

end Canon.Skein

namespace Canon.PlatModel

open Canon.Skein (SlopeTriangle Reaches)
open Canon.Skein.FourPuncturedSphere (holeLoop pairLoop baseTriangle isTriangle_baseTriangle
  diagonalLoop)
open Canon.Skein.Closure (sn cn)

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The diagonal loop is a curve of the four-punctured plane. -/
theorem exists_diagonalCurve : ∃ g : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane,
    ∀ t, (g t : ℝ × ℝ) = (diagonalLoop t : ℝ × ℝ) := by
  have hd := isPlaneLoop_coe diagonalLoop
  refine ⟨(⟨hd.smooth, fun t => markedPlane_le (hd.mem t), hd.periodic, hd.injective,
    hd.immersion⟩ : IsPlaneLoop fourPuncturedPlane
      fun t => (diagonalLoop t : ℝ × ℝ)).curve, fun t => ?_⟩
  rfl

/-- **Reduction by two slope curves.** A curve of height `b` reached from the base triangle that
acts modulo `N` as a combination of the identity and of the next curve of its triangle, of height
`b' < b`, leaves the powers below `b` of the loop around `(1, -1)` and `(1, 1)` on the empty
skein to span modulo `N`. -/
theorem span_pow_sup_eq_top_of_height_lt
    {T : SlopeTriangle (SkeinAlgebra Skein.FourPuncturedSphere.orientation R A)}
    (hT : Reaches (A ^ 2) (baseTriangle R A) T) {b b' : ℕ} (hb' : 0 < b') (hlt : b' < b)
    (hform : T.1.form.2.2 = (b : ℤ) ^ 2) (hform' : T.2.1.form.2.2 = (b' : ℤ) ^ 2)
    (r r' : meridianAlgebra R A)
    (N : Submodule (meridianAlgebra R A) (SkeinModule upperOrientation R A))
    (hN : ∀ s, markedAction R A (op T.1.elem) s -
      (r • markedAction R A (op T.2.1.elem) s + r' • s) ∈ N) :
    Submodule.span (meridianAlgebra R A) ((fun j =>
      (meridianAction R A (op ((pairLoop 1).skein _ R A)) ^ j) (handlebodyVacuum R A)) ''
        Set.Iio b) ⊔ N = ⊤ := by
  have hh : markedAction R A (op ((holeLoop 0).skein _ R A)) = (meridianOne R A).1 :=
    markedAction_holeLoop R A
  have ho : markedAction R A (op (Skein.FourPuncturedSphere.outerLoop.skein _ R A)) =
      (meridianTwo R A).1 := markedAction_outerLoop R A
  have h₁ : markedAction R A (op ((holeLoop 1).skein _ R A)) = (meridianOne R A).1 := rfl
  have h₂ : markedAction R A (op ((holeLoop 2).skein _ R A)) = (meridianTwo R A).1 := rfl
  have hT₀ : SlopeTriangle.IsTriangle (A ^ 2) (baseTriangle R A) := isTriangle_baseTriangle
  have hq : ((((A ^ 2)⁻¹ : Rˣ) : R)) = (↑A⁻¹ : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  refine Skein.span_pow_apply_sup_eq_top_of_height_lt_of_opposite (meridianAction R A)
    (handlebodyVacuum R A) hT₀ rfl rfl rfl (k := meridianOne R A * meridianTwo R A)
    (g := -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) (a := -(↑A⁻¹ : R) ^ 4) (b := -(↑A⁻¹ : R) ^ 2) ?_ ?_
    (markedAction_pairLoop_empty R A) ?_
    (fun s => meridianAction_op_add_mul ho h₂ hh h₁ s)
    (fun s => meridianAction_op_add_mul ho hh h₁ h₂ s)
    (fun s => meridianAction_op_add_mul ho h₁ hh h₂ s)
    (span_pow_vacuum R A) hT hb' hlt hform hform' r r' N hN
  · rw [hq, Units.val_pow_eq_pow_val]
  · rw [hq, ← pow_mul]
  · refine exists_diagonalCurve.elim fun g hg => ?_
    refine (meridianAction_apply R A _ _).trans (markedAction_diagonal_vacuum (g := g) (fun t => ?_)
      (inclusionHom_skein diagonalLoop g (congrArg Set.range (funext fun t => (hg t).symm))))
    rw [hg]
    simp [diagonalLoop, Skein.FourPuncturedSphere.planeCurve,
      Skein.FourPuncturedSphere.ellipsePoint, sn, cn, mul_comm]

end Canon.PlatModel

end
