/-
Oriented Dehn surgery on a knot as a smooth open gluing.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Other.Proofs.Knot.SmoothRationalSurgery

/-!
# Oriented Dehn surgery in the two parts of the library

An oriented Dehn surgery along a tube of a knot is an open gluing in the sense of the other
part of the library: the complement of the knot is carried onto the complement of the core of a new open solid
torus, and the punctured tubes correspond by a matrix of determinant one.

## Main results

* `Manifold3.IsOrientedDehnSurgery.exists_openGluing`: the gluing, in any oriented 3-manifold.
* `Manifold3.IsOrientedDehnSurgery.isSmoothRationalSurgery`: along a zero-framed tube of a knot
  of the 3-sphere the surgery is a `Canon.IsSmoothRationalSurgery`.
-/

open Set Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L}
  {p q : ℤ} {oM : Manifold.Orientation (𝓡 3) M}

/-- An oriented surgery on a knot with coefficient `p / q` is an open gluing: a map `ψ` carries
the complement of the knot diffeomorphically, preserving orientation, onto the complement of the
core of an open solid torus `σ`, and punctured tubes correspond by a matrix of determinant one
whose second column is `(q, p)`. -/
theorem IsOrientedDehnSurgery.exists_openGluing (h : IsOrientedDehnSurgery oY T ![p] ![q] oM) :
    ∃ (σ : Circle × ℂ → M) (ψ : Y → M), IsOpenEmbedding σ ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ (range (L 0))ᶜ ∧ InjOn ψ (range (L 0))ᶜ ∧
      ψ '' (range (L 0))ᶜ = (range fun z : Circle => σ (z, 0))ᶜ ∧
      (∀ x ∉ range (L 0), Canon.PreservesOrientation
        (Canon.differential (𝓡 3) (𝓡 3) ψ x).toLinearMap (oY.toFun x) (oM.toFun (ψ x))) ∧
      ∃ e f : ℤ, e * p - q * f = 1 ∧ ∀ (z u : Circle) (r : ℝ), 0 < r →
        σ (z, (r : ℂ) * u) =
          ψ (T.circleTube 0 (z ^ e * u ^ q, (r : ℂ) * (z ^ f * u ^ p : Circle))) := by
  obtain ⟨g, hT2, -, h', r, s, hemb, hsm, ⟨oU, hUY, hUM⟩, hhs, hho, hcov, hdet, hglue, heq,
    hcore⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap oY T ![p] ![q] oM).1 h
  obtain ⟨K', T', hT'⟩ := SurgeryData.exists_tube hemb.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
  have hK : (L.complement : Set Y) = (range (L 0))ᶜ := by
    ext x
    simp [Knot.Link.mem_complement, Fin.forall_fin_one]
  refine ⟨T'.circleTube 0, g, T'.isOpenEmbedding_circleTube 0, T'.isLocalDiffeomorph_circleTube 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hK]
    exact fun x hx =>
      (contMDiffAt_subtype_iff.1 (hsm ⟨x, hx⟩)).contMDiffWithinAt
  · rw [← hK]
    exact fun x hx y hy hxy =>
      congrArg Subtype.val (hemb.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  · rw [← hK]
    refine Subset.antisymm ?_ fun m hm => ?_
    · rintro _ ⟨x, hx, rfl⟩ ⟨z, hz⟩
      exact hcore 0 (Complex.arg (z : ℂ)) ⟨⟨x, hx⟩, ((hT' 0 _).symm.trans hz).symm⟩
    · rcases (hcov ▸ mem_univ m : m ∈ _ ∪ _) with ⟨y, rfl⟩ | h
      · exact mem_image_of_mem g y.2
      · obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 h
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rcases eq_or_ne w 0 with rfl | hw
        · exact absurd ⟨Circle.exp t, (T'.circleTube_exp 0 t 0).trans (hT' 0 _)⟩ hm
        · obtain ⟨y, -, -, hy, -⟩ := SurgeryData.exists_tube_eq hglue 0 (x := (t, w)) hw
          exact ⟨y, y.2, hy.symm⟩
  · intro x hx
    have hx' : x ∈ L.complement := by rw [← SetLike.mem_coe, hK]; exact hx
    refine (oY.preservesAt_iff_other oM g x).1 ?_
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val) (ψ := g)
      (w := (⟨x, hx'⟩ : L.complement)) (hUY _) (hUM _)
      ((contMDiffAt_subtype_iff.1 (hsm ⟨x, hx'⟩)).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
  · refine ⟨s 0, r 0, by simpa using hdet 0, fun z u a ha => ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
    obtain ⟨v, rfl⟩ : ∃ v : ℝ, Real.exp v = a := ⟨_, Real.exp_log ha⟩
    have hpow : ∀ (m : ℤ) (x : ℝ), Circle.exp x ^ m = Circle.exp (m * x) := fun m x =>
      Circle.ext (by
        rw [Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul]
        push_cast
        ring_nf)
    have hpolar : ∀ x : ℝ, ((Real.exp v : ℂ) * (Circle.exp x : ℂ)) =
        Complex.exp ((v : ℂ) + (x : ℂ) * Complex.I) := fun x => by
      rw [Complex.exp_add, Circle.coe_exp, Complex.ofReal_exp]
    rw [hpow, hpow, hpow, hpow, ← Circle.exp_add, ← Circle.exp_add, T'.circleTube_exp,
      T.circleTube_exp, hT', hpolar, hpolar]
    set y₀ := T 0 ((s 0 : ℝ) * t + (q : ℝ) * θ,
      Complex.exp ((v : ℂ) + (((r 0 : ℝ) * t + (p : ℝ) * θ : ℝ) : ℂ) * Complex.I)) with hy₀
    have hy : y₀ ∈ L.complement := by
      rw [← SetLike.mem_coe, hK]
      rintro ⟨t', ht'⟩
      rw [hy₀, ← T.core] at ht'
      exact Complex.exp_ne_zero _ (T.injective ht').2.1.symm
    exact (hglue 0 ⟨y₀, hy⟩ t v θ (by
      show y₀ = _
      rw [hy₀]
      simp only [Matrix.cons_val_fin_one]
      rw [add_comm ((s 0 : ℝ) * t), add_comm ((r 0 : ℝ) * t)])).symm

/-- Oriented surgery with coefficient `p / q` along a zero-framed tube of a knot of the 3-sphere
is smooth rational surgery on the image of the knot. -/
theorem IsOrientedDehnSurgery.isSmoothRationalSurgery
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (h0 : T.IsZeroFramed)
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    Canon.IsSmoothRationalSurgery oM.toOther K.carrier p q := by
  obtain ⟨σ, ψ, h1, h2, h3, h4, h5, h6, h7⟩ := h.exists_openGluing
  have hK : range (K 0) = K.carrier := Set.ext fun x => by
    simp [Knot.Link.carrier, Fin.exists_fin_one]
  refine hK ▸ ⟨T.circleTube 0, σ, ψ, ?_, h1, h2, h3, h4, h5, fun x hx => ?_, h7⟩
  · rw [← Manifold.toOther_sphereOrientation]
    exact T.isSeifertFramedTube_circleTube h.2.1 h0 0
  · rw [← Manifold.toOther_sphereOrientation]
    exact h6 x hx

end Manifold3
