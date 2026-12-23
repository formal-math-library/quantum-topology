/-
The dimension of the space of finitely many tori.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Dimension
import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.FirstCohomology
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.GenusOneCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Union
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Tori
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction.Proofs

/-!
# The dimension of the space of finitely many tori

A torus bounds the standard handlebody of genus one with either orientation, so its space has
dimension at most the number of colours; the space of a disjoint union is the tensor product.

## Main results

* `Canon.TubeExterior.exists_finrank_bhmvSpace_tori_le`: at `p = 2 m + 1` the space of `k` tori has
  dimension at most `m ^ k`.
-/

noncomputable section

open Set Module Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace Skein.Torus

/-- The exchange of the circles of the torus. -/
def swapCircles : Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus :=
  Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞

/-- The exchange of the circles takes the orientation to the opposite one. -/
theorem isOrientationPreserving_swapCircles :
    IsOrientationPreserving (-orientation) orientation swapCircles := by
  intro z
  obtain ⟨y, rfl⟩ : ∃ y, angleMap 1 y = z := ⟨(Complex.arg z.1, Complex.arg z.2),
    Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩
  have hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (angleMap 1) := contMDiff_angleMap 1
  let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  have hdet : LinearMap.det L.toLinearMap = -1 := by
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [L, LinearMap.toMatrix_apply]
  have hL : IsOrientationPreserving (-planeManifoldOrientation) planeManifoldOrientation L :=
    fun x => by
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L x).toLinearMap
      (-planeOrientation) planeOrientation
    rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L x = L from
      (mfderiv_eq_fderiv (𝕜 := ℝ)).trans L.fderiv]
    have hb : Function.Bijective L.toLinearMap :=
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).bijective
    rcases preservesOrientation_or_neg hb (-planeOrientation) planeOrientation with h | h
    · exact h
    · rw [preservesOrientation_self_iff_det_pos, hdet] at h
      linarith
  have hcomp := isOrientationPreserving_angleMap.comp hL (hA.mdifferentiable (by simp))
    (L.contDiff.contMDiff.mdifferentiable one_ne_zero)
  exact PreservesOrientationAt.of_comp_right (f := angleMap 1) (o := -planeManifoldOrientation)
    (preservesOrientation_neg_iff.2 (isOrientationPreserving_angleMap y))
    (by rw [show swapCircles ∘ angleMap 1 = angleMap 1 ∘ L from
      funext fun v => by simp [swapCircles, angleMap, L]]; exact hcomp y)
    (swapCircles.contMDiff.mdifferentiableAt (by simp))
    (hA.mdifferentiableAt (by simp))

end Skein.Torus

namespace FlatTorus

/-- The flat torus is connected. -/
theorem connectedSpace_space : ConnectedSpace (Space 2) :=
  isOpenQuotientMap_quot.surjective.connectedSpace isOpenQuotientMap_quot.continuous

/-- The flat torus with the opposite orientation is diffeomorphic to the standard torus. -/
theorem exists_diffeomorph_reverse_surface :
    ∃ e : surface.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ orientedTorus.carrier,
      IsOrientationPreserving surface.reverse.orientation orientedTorus.orientation e := by
  have := connectedSpace_space
  suffices ∃ g : Space 2 ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Torus,
      IsOrientationPreserving (-orientation 2) Skein.Torus.orientation g by
    obtain ⟨g, hg⟩ := this
    refine ⟨g.trans torusDiffeomorph.symm, ?_⟩
    exact isOrientationPreserving_torusDiffeomorph_symm.comp hg
      (torusDiffeomorph.symm.contMDiff.mdifferentiable (by simp))
      (g.contMDiff.mdifferentiable (by simp))
  obtain ⟨x⟩ : Nonempty (Space 2) := inferInstance
  have main : ∀ o' : ManifoldOrientation ((𝓡 1).prod (𝓡 1)) Torus,
      PreservesOrientationAt (-orientation 2) o' torusDiffeomorph x →
        IsOrientationPreserving (-orientation 2) o' torusDiffeomorph := fun o' h y =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun z _ => torusDiffeomorph.contMDiff.contMDiffAt.of_le (by simp))
      (fun z _ => bijective_differential_torusDiffeomorph z) (mem_univ x) h (mem_univ y)
  rcases preservesOrientationAt_or_neg (o := -orientation 2) (o' := Skein.Torus.orientation)
    (bijective_differential_torusDiffeomorph x) with h | h
  · exact ⟨torusDiffeomorph, main _ h⟩
  · exact ⟨torusDiffeomorph.trans Skein.Torus.swapCircles,
      Skein.Torus.isOrientationPreserving_swapCircles.comp (main _ h)
        (Skein.Torus.swapCircles.contMDiff.mdifferentiable (by simp))
        (torusDiffeomorph.contMDiff.mdifferentiable (by simp))⟩

end FlatTorus

namespace GenusOneSpace

variable {K : Type*} [Field K] {A : Kˣ} {m : ℕ}

/-- At level `2 m + 1` the two middle colours agree. -/
theorem colour_natCast_eq (hq : ((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K) ≠ 0)
    (hA : A ^ (2 * (2 * m + 1)) = 1) : colour A m = colour A (m - 1) := by
  have hz : ∀ n : ℤ, A ^ (2 * (n * (m + 1))) = A ^ (-(2 * (n * m))) := fun n => by
    rw [zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add, ← one_zpow n, ← hA, ← zpow_natCast,
      ← zpow_mul]
    congr 1
    push_cast
    ring
  have hsum : ∀ n : ℤ, qInt (A ^ 2) (n * (m + 1)) = -qInt (A ^ 2) (n * m) := fun n =>
    mul_left_cancel₀ hq <| by
      rw [mul_neg, sub_mul_qInt_sq, sub_mul_qInt_sq, zpow_neg, hz, zpow_neg, inv_inv, neg_sub]
  rw [← sub_eq_zero, colour, colour, ← LinearMap.sub_apply, ← map_sub, ← map_sub]
  refine apply_eq_zero (funext fun n => ?_)
  have e : sequence A (Chebyshev.S K m - Chebyshev.S K (m - 1)) n =
      sequence A (Chebyshev.S K m) n - sequence A (Chebyshev.S K (m - 1)) n := by
    simp [sequence]
  rw [e, sequence_chebyshevS hq, sequence_chebyshevS hq, hsum, sub_add_cancel, zpow_sub_one]
  simp

/-- At level `2 m + 1` the state space of the torus has dimension at most `m`. -/
theorem finrank_le (hq : ((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K) ≠ 0)
    (hA : A ^ (2 * (2 * m + 1)) = 1) (hm : 1 ≤ m) :
    finrank K (bhmvStateSpace K A [1]) ≤ m := by
  let c : Fin m → bhmvStateSpace K A [1] := fun i => colour A i
  have hc : ∀ i : Fin m, c i ∈ Submodule.span K (range c) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hkeep : ∀ T : End K (bhmvStateSpace K A [1]), (∀ i, T (c i) ∈ Submodule.span K (range c)) →
      ∀ w ∈ Submodule.span K (range c), T w ∈ Submodule.span K (range c) := fun T hT w hw =>
    (Submodule.map_span_le T _ _).2 (forall_mem_range.2 hT) (Submodule.mem_map_of_mem hw)
  have hspan : Submodule.span K (range c) = ⊤ := by
    refine eq_top_of_invariant hq ?_ (hkeep _ fun i => ?_) (hkeep _ fun i => ?_)
    · convert hc ⟨0, hm⟩
      simp [c, colour]
    · rw [longitude_colour]
      refine add_mem ?_ ?_
      · rcases (Nat.succ_le_of_lt i.2).lt_or_eq with h | h
        · exact_mod_cast hc ⟨i + 1, h⟩
        · rw [show ((i : ℕ) : ℤ) + 1 = m by exact_mod_cast h, colour_natCast_eq hq hA,
            show (m : ℤ) - 1 = ((i : ℕ) : ℤ) by omega]
          exact hc i
      · obtain ⟨_ | i, hi⟩ := i
        · simp [colour]
        · simpa using hc ⟨i, by omega⟩
    · rw [meridian_colour hq]
      exact Submodule.smul_mem _ _ (hc i)
  rw [← finrank_top, ← hspan]
  exact (finrank_range_le_card c).trans_eq (Fintype.card_fin m)

end GenusOneSpace
variable {m : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- The space of the flat torus with any Lagrangian has dimension at most `m`. -/
theorem bhmvSpace.finrank_flatTorus_le (hm : 1 ≤ m)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)))
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W))
    {l : Submodule ℝ (RealFirstCohomology FlatTorus.surface.carrier)}
    (hl : IsLagrangian FlatTorus.surface.cupForm l) :
    finrank ℂ (bhmvSpace θ ⟨FlatTorus.surface, l, hl⟩) ≤ m := by
  have := FlatTorus.connectedSpace_space
  obtain ⟨e, he⟩ := FlatTorus.exists_diffeomorph_reverse_surface
  have ha' := IsPrimitiveRoot.coe_units_iff.1 ha
  have h4 : ((a ^ (2 : ℤ) : ℂˣ) : ℂ) - ((a ^ (-2 : ℤ) : ℂˣ) : ℂ) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (ha'.dvd_of_pow_eq_one 4 (by
      rw [show 4 = 2 + 2 from rfl, pow_add, ← zpow_ofNat a 2]
      nth_rw 1 [Units.ext (sub_eq_zero.1 h)]
      rw [zpow_neg, inv_mul_cancel]))
    omega
  exact (finrank_eq_of_collar (by omega) ha hθ (S := ⟨FlatTorus.surface, l, hl⟩)
    (GenusOneCollar.isBoundaryCollar_collar.comp_diffeomorph e he)).trans_le
    (GenusOneSpace.finrank_le h4 ha'.pow_eq_one hm)

namespace TubeExterior

/-- **The space of the tori.**  For some Lagrangian the space of `k` tori has dimension at most
`m ^ k`. -/
theorem exists_finrank_bhmvSpace_tori_le (hm : 1 ≤ m)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)))
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W)) (k : ℕ) :
    ∃ (l : Submodule ℝ (RealFirstCohomology (tori k).carrier))
      (hl : IsLagrangian (tori k).cupForm l),
      Module.Finite ℂ (bhmvSpace θ ⟨tori k, l, hl⟩) ∧
        finrank ℂ (bhmvSpace θ ⟨tori k, l, hl⟩) ≤ m ^ k := by
  obtain ⟨hfin, ⟨F, -⟩, -⟩ := (exists_bhmv_tqft_proved (2 * m + 1) (by omega) a ha).2 θ hθ
  induction k with
  | zero =>
    exact ⟨ExtendedSurface.empty.lagrangian, ExtendedSurface.empty.isLagrangian, hfin _,
      (F.unit.finrank_eq.trans (finrank_self ℂ)).trans (pow_zero m).symm |>.le⟩
  | succ k ih =>
    obtain ⟨l, hl, -, hle⟩ := ih
    obtain ⟨l₀, hl₀⟩ := (⟨_, FlatTorus.isLagrangian_span (a := 1) (b := 0) (.inl one_ne_zero)⟩ :
      ∃ l, IsLagrangian FlatTorus.surface.cupForm l)
    let S₀ : ExtendedSurface := ⟨FlatTorus.surface, l₀, hl₀⟩
    let S : ExtendedSurface := ⟨tori k, l, hl⟩
    refine ⟨(S₀.disjointUnion S).lagrangian, (S₀.disjointUnion S).isLagrangian, hfin _, ?_⟩
    have := hfin S₀
    have := hfin S
    calc finrank ℂ (bhmvSpace θ (S₀.disjointUnion S))
        = finrank ℂ (bhmvSpace θ S₀) * finrank ℂ (bhmvSpace θ S) :=
          (F.tensor S₀ S).finrank_eq.symm.trans finrank_tensorProduct
      _ ≤ m * m ^ k := Nat.mul_le_mul (bhmvSpace.finrank_flatTorus_le hm ha hθ hl₀) hle
      _ = m ^ (k + 1) := (pow_succ' m k).symm

end TubeExterior

end Canon

end
