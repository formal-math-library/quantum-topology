/-
Dehn twists on the classes of curves disjoint from the curve or crossing it once.
-/
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Bridge.Proofs.Skein.GenusTwo.CrossingPair
import Canon.Bridge.Proofs.Skein.GenusTwo.TwistStable
import Canon.Bridge.Proofs.Skein.SkeinAlgebraSurjection
import Canon.Bridge.Proofs.Skein.Triple
import Canon.Bridge.Proofs.Surface.SmoothLoop

/-!
# The twist in the skein algebra

A right-handed Dehn twist about `a` fixes the classes of `a` and of the curves off `a`, and
carries `(A² - A⁻²) b`, for a curve `b` crossing `a` once, to `A a b - A⁻¹ b a`; the same
holds for the deformed commutator in the other direction.

## Main results

* `Skein.diffeoAct_twist_eq_self`: the fixed classes.
* `Skein.diffeoAct_twist_crossOnce`: the class of a curve crossing once.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein.OtherBridge

noncomputable section

namespace Skein

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]
  {o : Manifold.Orientation (𝓡 2) S} {R : Type*} [CommRing R] {A : Rˣ}
  {a b : Canon.SimpleClosedCurve (𝓡 2) S} {φ : Surface.Mod o (∅ : Set S)}
  {g : Surface.diffeoGroup o (∅ : Set S)}

/-- **A twist fixes its curve and the curves off it.** -/
theorem diffeoAct_twist_eq_self (hab : a.range = b.range ∨ Disjoint a.range b.range)
    (hφ : Surface.IsDehnTwist o ∅ a.range φ)
    (hg : (QuotientGroup.mk g : Surface.Mod o (∅ : Set S)) = φ) :
    diffeoAct (R := R) (A := A) g (curveClass o R A b.range) = curveClass o R A b.range := by
  suffices h : ∃ f : Surface.diffeoGroup o (∅ : Set S),
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = φ ∧ (f : S ≃ₜ S) '' b.range = b.range by
    obtain ⟨f, hf, him⟩ := h
    rw [diffeoAct_eq_of_mk_eq (hg.trans hf.symm), diffeoAct_curveClass, him]
  rcases hab with heq | hd
  · obtain ⟨e, he, -, -, -, hcore, f, hf, hfφ⟩ :=
      Surface.exists_band_of_isDehnTwist hφ isOpen_univ (subset_univ _)
    refine ⟨f, hfφ, ?_⟩
    rw [← heq, ← hcore, ← range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨(Canon.Band.shear 1 (x, 0)).1, by
        simp only [comp_apply, hf, Canon.Band.twist_apply he]; rfl⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨x - ((1 : ℤ) : ℝ) * Canon.Band.step 0, ?_⟩
      simp only [comp_apply, hf, Canon.Band.twist_apply he, Canon.Band.shear, sub_add_cancel]
  · obtain ⟨e, he, -, heU, -, -, f, hf, hfφ⟩ := Surface.exists_band_of_isDehnTwist hφ
      b.isCompact_range.isClosed.isOpen_compl (subset_compl_iff_disjoint_right.2 hd)
    refine ⟨f, hfφ, (image_congr fun x hx => ?_).trans (image_id _)⟩
    rw [hf]
    exact Canon.Band.twist_of_notMem (fun h => heU h hx) 1

variable [CompactSpace S]

/-- **A twist on a curve crossing once.**  The twist about `a` carries `(A² - A⁻²) b` to
`A a b - A⁻¹ b a`, and its image `z` gives `b` back as `A z a - A⁻¹ a z`. -/
theorem diffeoAct_twist_crossOnce (h1 : Surface.CrossOnce a.range b.range)
    (hd : IsUnit ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2))
    (hφ : Surface.IsDehnTwist o ∅ a.range φ)
    (hg : (QuotientGroup.mk g : Surface.Mod o (∅ : Set S)) = φ) :
    let x := curveClass o R A a.range
    let y := curveClass o R A b.range
    let z := diffeoAct (R := R) (A := A) g y
    ((A : R) • (x * y) - ((A⁻¹ : Rˣ) : R) • (y * x) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • z) ∧
      (A : R) • (z * x) - ((A⁻¹ : Rˣ) : R) • (x * z) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • y := by
  intro x y z
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have hloop (c : Canon.SimpleClosedCurve (𝓡 2) S) : Surface.IsSmoothLoop (𝓡 2) c.range :=
    let ⟨δ, hδ, hs, hi, hd⟩ := Published3.Links.SmoothDiagram.exists_circle c
    ⟨δ, hs, hi, hd, Published3.Links.SmoothDiagram.range_eq hδ⟩
  obtain ⟨a', b', k, hk, ha', hb', ht, h0, h00⟩ := h1.exists_transverse o (hloop a) (hloop b)
  have hbb : curveClass o R A b'.range = y := by
    obtain ⟨Φ, hΦ, -, hΦ0, rfl, -⟩ := hk
    rw [hb']
    exact (curveClass_image_of_family o R A (exists_framedLink_curve b) Φ hΦ
      (Diffeomorph.ext hΦ0)).2
  have hcard : (a'.range ∩ b'.range).ncard = 1 := by
    refine ncard_eq_one.2 ⟨a' 0, subset_antisymm ?_ (singleton_subset_iff.2
      ⟨⟨0, rfl⟩, ⟨0, h0.symm⟩⟩)⟩
    rintro p ⟨⟨s, rfl⟩, t, ht'⟩
    obtain ⟨m, rfl⟩ := (h00 s t ht'.symm).1
    exact (by simpa using a'.periodic.int_mul m 0 : a' (m : ℝ) = a' 0)
  obtain ⟨e, he, hp, -, -, hcore, f, hf, hfφ⟩ :=
    Surface.exists_band_of_isDehnTwist hφ isOpen_univ (subset_univ _)
  rw [← ha'] at hcore
  obtain ⟨π, -, hπ⟩ := exists_algHom_surjective_of_triple o R A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  have hπc : ∀ γ : Canon.SimpleClosedCurve (𝓡 2) S,
      π (Canon.SkeinAlgebra.mk o.toOther R A γ.flatLift) = curveClass o R A γ.range := fun γ =>
    (hπ γ.flatLift _ (thickeningClass_flatLift γ)).trans
      (curveClass_of_boundaryless _ R A γ.range).symm
  let G : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S := ⟨(f : S ≃ₜ S).toEquiv,
    Surface.contMDiff_of_mem_diffeoGroup f.2, Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩
  have hG : (b'.mapDiffeomorph G).range = (f : S ≃ₜ S) '' b'.range := b'.range_mapDiffeomorph G
  have hmove := (Canon.SimpleClosedCurve.inducedMap_twist_of_crossing o.toOther R A ht hcard he hp
    hcore (n := 1) (.inl rfl)).2
  erw [Canon.SkeinAlgebra.map_mk_flatLift_of_range_eq A (Canon.Band.contMDiff_twist he 1)
    (Canon.Band.twistHomeomorph he 1).injective
    (Canon.Band.isOrientationPreserving_twist o.toOther he 1) b' (b'.mapDiffeomorph G)
    ((image_congr fun p _ => (hf p).symm).trans hG.symm), if_pos rfl] at hmove
  have hq := Canon.SimpleClosedCurve.qSerre_of_crossing o.toOther R A ht hcard
  have hz : curveClass o R A (b'.mapDiffeomorph G).range = z := by
    rw [hG, ← diffeoAct_curveClass, hbb]
    exact congrArg (fun h : SkeinAlgebra o R A →ₐ[R] SkeinAlgebra o R A => h y)
      (diffeoAct_eq_of_mk_eq (hfφ.trans hg.symm))
  have e₁ := congrArg π hmove
  have e₂ := congrArg π hq
  simp only [map_smul, map_sub, map_add, map_mul, hπc, hz, hbb, ha'] at e₁ e₂
  rw [show curveClass o R A a.range = x from rfl] at e₁ e₂
  refine ⟨e₁.symm, ?_⟩
  set d := (A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2
  refine hd.smul_left_cancel.1 ?_
  calc d • ((A : R) • (z * x) - ((A⁻¹ : Rˣ) : R) • (x * z))
      = (A : R) • ((d • z) * x) - ((A⁻¹ : Rˣ) : R) • (x * (d • z)) := by
        rw [smul_sub, smul_comm d, smul_comm d, smul_mul_assoc, mul_smul_comm]
    _ = -(x * x * y - ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • (x * y * x) + y * x * x) := by
        rw [e₁]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
          ← mul_assoc, Units.mul_inv, Units.inv_mul, one_smul, pow_two, add_smul]
        abel
    _ = d • d • y := by rw [e₂, neg_smul, neg_neg, smul_smul, sq]

end Skein

end
