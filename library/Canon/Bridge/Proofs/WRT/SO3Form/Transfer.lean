/-
Positive Hermitian forms of splittings from one form on the standard state space.
-/
import Canon.Bridge.Proofs.Skein.ChainGraph.Generation
import Canon.Bridge.Proofs.WRT.SO3Form.Form
import Canon.Bridge.Proofs.WRT.SO3Form.StandardIntertwiner
import Canon.Bridge.Proofs.WRT.SO3Form.Meridians
import Canon.Bridge.Proofs.WRT.SO3Form.StandardSystem
import Canon.Lemmas.Skein.MirrorConj
import Canon.WRT.SkeinHermitianForm

/-!
# The form of a splitting from a form on the standard state space

Let a positive Hermitian form on the state space of the standard handlebody make the operators of
the curves of the standard Humphries system self-adjoint.  The standard identification carries it
to the space of any splitting of the genus.  As the images of the curves generate the skein
algebra and the reflection of the height with conjugated coefficients fixes each of them and
reverses products, mirror images of links are adjoint to each other.  A positive multiple gives
the vector of the empty link its norm, and these laws give the form of the theory.

## Main results

* `WRT.adjoint_mirrorConj_of_adjoin_eq_top`: adjoints on generators give adjoints of all skeins;
* `WRT.exists_positive_form_of_standard`: the form of a splitting;
* `WRT.exists_positive_form`: at the root with loop value `2 cos (π / r)` every form is positive.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace WRT

open Skein QuantumRep

section Adjoint

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F] [T2Space F]
  {o : Manifold.Orientation J F} {A : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If the members of a generating set are fixed by the mirror with conjugation and act by
self-adjoint operators, then every skein acts with the adjoint of its mirror. -/
theorem adjoint_mirrorConj_of_adjoin_eq_top (hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ))
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) (B : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ)
    {G : Set (SkeinAlgebra o ℂ A)} (hG : Algebra.adjoin ℂ G = ⊤)
    (hfix : ∀ x ∈ G, mirrorConj o hc x = x) (hself : ∀ x ∈ G, ∀ v w, B (ρ x v) w = B v (ρ x w))
    (x : SkeinAlgebra o ℂ A) (v w : V) : B (ρ x v) w = B v (ρ (mirrorConj o hc x) w) := by
  have hx : x ∈ Algebra.adjoin ℂ G := hG ▸ Algebra.mem_top
  revert v w
  induction hx using Algebra.adjoin_induction with
  | mem x hx => intro v w; rw [hfix x hx]; exact hself x hx v w
  | algebraMap r =>
    intro v w
    rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ (mirrorConj o hc), mirrorConj_one o hc]
    simp
  | add x y _ _ hx hy => intro v w; simp [map_add, hx v w, hy v w]
  | mul x y _ _ hx hy =>
    intro v w
    rw [mirrorConj_mul o hc, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      hx, hy]

end Adjoint

/-- **The form of a splitting from the standard one.**  A positive Hermitian form on the state
space of genus `g`, for which the operators of the curves across a hole, between neighbouring
holes and round one hole are self-adjoint, gives every splitting of genus `g` a positive Hermitian
form of the theory. -/
theorem exists_positive_form_of_standard {p g : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (hg : 1 ≤ g)
    {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hstd : ∃ B₀ : Canon.bhmvStateSpace ℂ A [g] →ₗ[ℂ]
        Canon.bhmvStateSpace ℂ A [g] →ₛₗ[starRingEnd ℂ] ℂ,
      (∀ v w, B₀ w v = starRingEnd ℂ (B₀ v w)) ∧ (∀ v, v ≠ 0 → 0 < (B₀ v v).re) ∧
      ∀ γ : Canon.SimpleClosedCurve (𝓡 2) (Canon.HandlebodyProfile.Surface g),
        ((∃ k, ∃ hk : k < g, γ = Canon.StandardSurface.arcCurve g true hk) ∨
          (∃ k, k + 1 < g ∧ γ.range = Canon.StandardSurface.gapSet g k) ∨
          ∃ k, k < g ∧ γ.range =
            {p | 0 < Canon.RegularFunction.incl p 2 ∧
              Canon.StandardSurface.sqDist k (k + 1) (Canon.StandardSurface.plane p) =
                Canon.StandardSurface.innerRadius k (k + 1) ^ 2}) →
        let T := Canon.bhmvRepresentation ℂ A (Canon.StandardCollar.isBoundaryCollar g)
          (Canon.SkeinAlgebra.mk _ ℂ A γ.flatLift)
        ∀ v w, B₀ (T v) w = B₀ v (T w))
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (Sg : _root_.Surface.ClosedOriented S g)
    (s : HeegaardSplitting Sg.orientation g) :
    ∃ B, IsBHMVHermitianForm s p A B ∧ ∀ v, v ≠ 0 → 0 < (B v v).re := by
  have : CompactSpace S := Sg.isOfType.compactSpace
  obtain ⟨B₀, hherm, hpos, hself⟩ := hstd
  obtain ⟨φ, Θ, -, hΘ⟩ := s.exists_standardIntertwiner hp hA
  obtain ⟨c, hc, hcγ⟩ := exists_standardHumphriesSystem hg
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  -- the numbers of the root
  have hconj : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val,
      Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hA.pow_eq_one (by omega))]
  have h4 : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := fun h => by
    refine hA.pow_ne_one_of_pos_of_lt (show (4 : ℕ) ≠ 0 by norm_num) (by omega) ?_
    have h' : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv A
    linear_combination (A : ℂ) ^ 2 * h + ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * h'
  have hD : 0 < (Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖) ^ ((g : ℤ) - 1) :=
    zpow_pos (div_pos (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < p)))
      (norm_pos_iff.2 h4)) _
  -- the transported form and its multiple
  let B₁ : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ :=
    (B₀.comp Θ.symm.toLinearMap).compl₂ Θ.symm.toLinearMap
  have hB₁ : ∀ v w, B₁ v w = B₀ (Θ.symm v) (Θ.symm w) := fun _ _ => rfl
  let e := BHMVSpace.ofLink s ℂ A ∅
  have he : 0 < (B₁ e e).re := by
    rw [hB₁]
    refine hpos _ fun h => s.mk_mk_empty_ne_zero ℂ A ?_
    exact Θ.symm.map_eq_zero_iff.1 h
  let t : ℝ := (Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖) ^ ((g : ℤ) - 1) / (B₁ e e).re
  have ht : 0 < t := div_pos hD he
  refine ⟨(t : ℂ) • B₁, s.isBHMVHermitianForm_of_adjoint hodd hp
    (IsPrimitiveRoot.coe_units_iff.1 hA) (fun v w => ?_) (fun L L' hL v w => ?_) ?_,
    fun v hv => ?_⟩
  · simp only [LinearMap.smul_apply, hB₁, smul_eq_mul, map_mul, Complex.conj_ofReal]
    rw [hherm]
  · -- the images of the curves generate
    have hgen := Skein.adjoin_humphriesSystem_eq_top hg Sg (A := A) (isUnit_iff_ne_zero.2 h4)
      (hc.image φ.toHomeomorph) fun i hi => by
        obtain ⟨γ, -, hsm, -⟩ := hcγ i hi
        exact hsm.image_diffeomorph φ
    have hadj := adjoint_mirrorConj_of_adjoin_eq_top hconj ρ B₁ hgen ?_ ?_
      (SkeinModule.mk (thickenedOrientation Sg.orientation) ℂ A L) v w
    · rw [mirrorConj_mk _ hconj hL, hρ, hρ] at hadj
      simp only [LinearMap.smul_apply, hadj]
    · rintro _ ⟨i, hi, rfl⟩
      obtain ⟨γ, hγ, -, -⟩ := hcγ i hi
      obtain ⟨K, hK⟩ := exists_framedLink_curve (γ.mapDiffeomorph φ)
      rw [show (γ.mapDiffeomorph φ).range = φ '' c i from hγ ▸ range_comp φ γ] at hK
      show mirrorConj _ hconj (curveClass Sg.orientation ℂ A (φ '' c i)) =
        curveClass Sg.orientation ℂ A (φ '' c i)
      rw [curveClass_eq_mk_of_coe_eq _ ℂ A hK]
      refine mirrorConj_mk _ hconj ?_
      rw [hK, heightMirror, prodMap_image_prod, image_id, image_neg_Icc, neg_neg]
    · rintro _ ⟨i, hi, rfl⟩ v w
      obtain ⟨γ₀, hγ₀, -, hkind⟩ := hcγ i hi
      obtain ⟨γ, hγ, hkind⟩ : ∃ γ : Canon.SimpleClosedCurve (𝓡 2)
          (Canon.HandlebodyProfile.Surface g), γ.range = c i ∧
            ((∃ k, ∃ hk : k < g, γ = Canon.StandardSurface.arcCurve g true hk) ∨
              (∃ k, k + 1 < g ∧ γ.range = Canon.StandardSurface.gapSet g k) ∨
              ∃ k, k < g ∧ γ.range =
                {p | 0 < Canon.RegularFunction.incl p 2 ∧
                  Canon.StandardSurface.sqDist k (k + 1) (Canon.StandardSurface.plane p) =
                    Canon.StandardSurface.innerRadius k (k + 1) ^ 2}) := by
        rcases hkind with ⟨k, hk, h⟩ | h
        exacts [⟨_, h.symm.trans hγ₀, .inl ⟨k, hk, rfl⟩⟩, ⟨γ₀, hγ₀, .inr h⟩]
      have h := hΘ γ
      rw [hγ] at h
      rw [hρ]
      show B₁ (skeinOperator s ℂ A (curveClass Sg.orientation ℂ A (φ '' c i)) v) w =
        B₁ v (skeinOperator s ℂ A (curveClass Sg.orientation ℂ A (φ '' c i)) w)
      obtain ⟨x, rfl⟩ := Θ.surjective v
      obtain ⟨y, rfl⟩ := Θ.surjective w
      simp only [h, hB₁, LinearEquiv.symm_apply_apply]
      exact hself γ hkind x y
  · show (t : ℂ) * B₁ e e = _
    rw [show B₁ e e = ((B₁ e e).re : ℂ) from
        (Complex.conj_eq_iff_re.1 (by rw [hB₁]; exact (hherm _ _).symm)).symm,
      ← Complex.ofReal_mul, div_mul_cancel₀ _ he.ne']
  · show 0 < ((t : ℂ) * B₁ v v).re
    rw [Complex.re_ofReal_mul, hB₁]
    exact mul_pos ht (hpos _ fun h => hv (Θ.symm.map_eq_zero_iff.1 h))

/-- **The positive theory.**  At the primitive `2 (2 m + 1)`-th root with loop value
`2 cos (π / (2 m + 1))` the Hermitian form of every splitting is positive. -/
theorem exists_positive_form {m g : ℕ} (hm : 2 ≤ m) (hg : 2 ≤ g) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hδ : -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) =
      ((2 * Real.cos (Real.pi / (2 * m + 1)) : ℝ) : ℂ))
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (Sg : _root_.Surface.ClosedOriented S g)
    (s : HeegaardSplitting Sg.orientation g) :
    ∃ B, IsBHMVHermitianForm s (2 * m + 1) A B ∧ ∀ v, v ≠ 0 → 0 < (B v v).re :=
  exists_positive_form_of_standard (odd_two_mul_add_one m) (by omega) (by omega) hA
    (exists_standardForm (by omega) hA hδ) Sg s

end WRT

end
