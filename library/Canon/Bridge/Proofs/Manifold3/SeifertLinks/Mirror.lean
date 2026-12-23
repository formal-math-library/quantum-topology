import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Lemmas.Knot.CliffordCurves
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.OrientedSphereHomeomorph
import Canon.Other.Proofs.Lemmas.Knot.TorusKnotGroup
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.SeifertFibration
import Canon.Knot.SeifertLink
import Canon.Lemmas.Knot.ConjPow

/-!
# Seifert links and key-chain links up to homeomorphism and up to ambient isotopy

A homeomorphism of the three-sphere is isotopic to the identity or to the mirror, and the mirror
carries `S(p, q | X)` to `S(p, -q | X)` and every key-chain link to itself.  So a set that is
carried to one of these links by a homeomorphism is ambient isotopic to one of them.

## Main results

* `Knot.ambientIsotopic_or_sphereMirror_of_coarseEquivalent`.
* `Knot.isSeifertLinkClass_of_coarseEquivalent`.
-/

noncomputable section

open Set Topology Metric
open Canon Canon.SphereThree

namespace Knot

/-- The half turn of the second coordinate carries the flip to the mirror. -/
private theorem areIsotopic_refl_flip_trans_mirror :
    AreIsotopic (Homeomorph.refl SphereThree) (sphereFlip.trans sphereMirror) := by
  let rot : Circle → SphereThree → SphereThree := fun u x =>
    ofCoords (firstCoord x) (u * secondCoord x) (by
      rw [Complex.normSq_mul, Circle.normSq_coe, one_mul, normSq_firstCoord_add])
  have hrot : ∀ u v x, rot u (rot v x) = rot (u * v) x := fun u v x =>
    ext_coord (by simp [rot]) (by simp [rot, mul_assoc])
  have hone : ∀ x, rot 1 x = x := fun x => ext_coord (by simp [rot]) (by simp [rot])
  have hcont : Continuous fun p : Circle × SphereThree => rot p.1 p.2 :=
    continuous_ofCoords (continuous_firstCoord.comp continuous_snd)
      (g := fun p : Circle × SphereThree => (p.1 : ℂ) * secondCoord p.2)
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_secondCoord.comp continuous_snd))
      fun p => by rw [Complex.normSq_mul, Circle.normSq_coe, one_mul]
                  exact normSq_firstCoord_add p.2
  let e : Circle → SphereThree ≃ₜ SphereThree := fun u =>
    { toFun := rot u
      invFun := rot u⁻¹
      left_inv := fun x => by rw [hrot, inv_mul_cancel, hone]
      right_inv := fun x => by rw [hrot, mul_inv_cancel, hone]
      continuous_toFun := hcont.comp (Continuous.prodMk_right u)
      continuous_invFun := hcont.comp (Continuous.prodMk_right u⁻¹) }
  have hexp : Continuous fun t : unitInterval => Circle.exp (t * Real.pi) := by fun_prop
  refine areIsotopic_of_family (fun t => e (Circle.exp (t * Real.pi)))
    (hcont.comp (Continuous.prodMap hexp continuous_id))
    (hcont.comp (Continuous.prodMap hexp.inv continuous_id)) (fun x => by simp [e, hone])
    fun x => ext_coord ?_ ?_
  · show firstCoord (rot _ x) = firstCoord (sphereMirror (sphereFlip x))
    rw [show rot _ x = ofCoords _ _ _ from rfl, firstCoord_ofCoords]
    apply Complex.ext <;> simp [firstCoord, sphereFlip, sphereMirror_apply, mk']
  · show secondCoord (rot _ x) = secondCoord (sphereMirror (sphereFlip x))
    rw [show rot _ x = ofCoords _ _ _ from rfl, secondCoord_ofCoords]
    apply Complex.ext <;>
      simp [secondCoord, sphereFlip, sphereMirror_apply, mk', Circle.coe_exp]

/-- Sets related by a homeomorphism of the sphere are ambient isotopic, or become so when one of
them is mirrored. -/
theorem ambientIsotopic_or_sphereMirror_of_coarseEquivalent {A B : Set SphereThree}
    (h : CoarseEquivalent A B) :
    AmbientIsotopic A B ∨ AmbientIsotopic A (sphereMirror '' B) := by
  obtain ⟨H, hH⟩ := h
  rcases areIsotopic_refl_or_trans_sphereFlip H with hi | hi
  · exact Or.inl (AreAmbientIsotopic.ambientIsotopic ⟨H, hi, hH⟩)
  · right
    refine AreAmbientIsotopic.ambientIsotopic ⟨H.trans sphereMirror, ?_, ?_⟩
    · have h' := hi.trans_congr areIsotopic_refl_flip_trans_mirror
      rwa [show (Homeomorph.refl SphereThree).trans (Homeomorph.refl _) = Homeomorph.refl _
          from rfl, show (H.trans sphereFlip).trans (sphereFlip.trans sphereMirror) =
          H.trans sphereMirror from Homeomorph.ext fun x => by
            show sphereMirror (sphereFlip (sphereFlip (H x))) = sphereMirror (H x)
            exact congrArg sphereMirror (sphereFlip.left_inv (H x))] at h'
    · rw [← hH, ← image_comp]
      rfl

/-- The mirror carries `S(p, q | X)` to `S(p, -q | X)`. -/
theorem sphereMirror_image_seifertLink (p q : ℤ) (X : Set (Fin 2)) :
    sphereMirror '' seifertLink p q X = seifertLink p (-q) X := by
  have hc : ∀ (a b : ℝ) (n : ℤ), conjPow (⟨a, -b⟩ : ℂ) n = conjPow ⟨a, b⟩ (-n) := by
    intro a b n
    have hab : starRingEnd ℂ (⟨a, b⟩ : ℂ) = ⟨a, -b⟩ := rfl
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [conjPow, conjPow, if_neg (by omega), if_pos (by omega), ← hab, Complex.conj_conj]
    · simp [conjPow]
    · rw [conjPow, conjPow, if_pos (by omega), if_neg (by omega), neg_neg, hab]
  ext x
  have hx : x ∈ sphereMirror '' seifertLink p q X ↔ sphereMirror x ∈ seifertLink p q X :=
    ⟨fun ⟨y, hy, hyx⟩ => by
      rwa [← hyx, show sphereMirror (sphereMirror y) = y from sphereMirror.left_inv y],
      fun h => ⟨_, h, sphereMirror.left_inv x⟩⟩
  rw [hx]
  obtain ⟨e0, e1, e2, e3⟩ := sphereMirror_apply x
  simp only [seifertLink_eq_conjPow, mem_union, mem_ofPred_eq, e0, e1, e2, e3, hc, neg_eq_zero]

/-- The mirror carries every key-chain link to itself. -/
theorem sphereMirror_image_keyChainLink (k : ℕ) :
    sphereMirror '' keyChainLink k = keyChainLink k := by
  ext x
  have hx : x ∈ sphereMirror '' keyChainLink k ↔ sphereMirror x ∈ keyChainLink k :=
    ⟨fun ⟨y, hy, hyx⟩ => by
      rwa [← hyx, show sphereMirror (sphereMirror y) = y from sphereMirror.left_inv y],
      fun h => ⟨_, h, sphereMirror.left_inv x⟩⟩
  rw [hx]
  obtain ⟨e0, e1, e2, e3⟩ := sphereMirror_apply x
  simp only [keyChainLink, mem_union, mem_ofPred_eq, e0, e1, e2, e3, neg_eq_zero]

/-- A set that some homeomorphism of the sphere carries to a link `S(p, q | X)` or to a key-chain
link is ambient isotopic to a link of one of the two kinds. -/
theorem isSeifertLinkClass_of_coarseEquivalent {A B : Set SphereThree}
    (hAB : CoarseEquivalent A B)
    (hB : (∃ (p q : ℤ) (X : Set (Fin 2)), p ≠ 0 ∧ q ≠ 0 ∧
      AmbientIsotopic B (seifertLink p q X)) ∨ ∃ k : ℕ, AmbientIsotopic B (keyChainLink k)) :
    (∃ (p q : ℤ) (X : Set (Fin 2)), p ≠ 0 ∧ q ≠ 0 ∧ AmbientIsotopic A (seifertLink p q X)) ∨
      ∃ k : ℕ, AmbientIsotopic A (keyChainLink k) := by
  have key : ∀ C, AmbientIsotopic B C →
      AmbientIsotopic A C ∨ AmbientIsotopic A (sphereMirror '' C) := fun C hC =>
    (ambientIsotopic_or_sphereMirror_of_coarseEquivalent hAB).imp (fun h => h.trans hC)
      fun h => h.trans (hC.image sphereMirror)
  rcases hB with ⟨p, q, X, hp, hq, h⟩ | ⟨k, h⟩
  · rcases key _ h with h' | h'
    · exact Or.inl ⟨p, q, X, hp, hq, h'⟩
    · exact Or.inl ⟨p, -q, X, hp, neg_ne_zero.2 hq, sphereMirror_image_seifertLink p q X ▸ h'⟩
  · rcases key _ h with h' | h'
    · exact Or.inr ⟨k, h'⟩
    · exact Or.inr ⟨k, sphereMirror_image_keyChainLink k ▸ h'⟩

end Knot

end
