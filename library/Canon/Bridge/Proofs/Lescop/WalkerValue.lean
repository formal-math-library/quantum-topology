/-
Lescop's invariant of a rational homology sphere, divided by half the order of its homology.
-/
import Canon.Aarhus.Proofs.SurgerySide
import Canon.Bridge.Proofs.Lescop.WellDefined
import Canon.Lemmas.Inertia.DetSign
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The candidate for Walker's invariant

On a presentation `L` with linking matrix `E` the first homology has `|det E|` elements, and
`(-1)^(b₋)` is the sign of `det E`.  So `2 / |H₁| · λ_L` is `2 F(L) / det E`.

## Main results

* `Kirby.IsSurgery.isRationalHomologySphere_iff_det_ne_zero`,
  `Kirby.IsSurgery.firstHomologyOrder_eq`: the homology of a surgery on a framed link of the
  sphere.
* `Lescop.walkerValue`: twice Lescop's invariant over the order of the first homology.
* `Lescop.isLescopInvariant_iff_walkerValue`, `Lescop.walkerValue_eq`,
  `Lescop.walkerValue_diffeomorphic`, `Lescop.walkerValue_sphere`.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Kirby

variable {m n : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Isotopy and Fenn–Rourke moves keep the absolute value of the linking determinant. -/
theorem FennRourkeEquivalent.natAbs_det_linkingMatrix_eq (h : FennRourkeEquivalent L L') :
    (L'.toLink.linkingMatrix L'.framing).det.natAbs =
      (L.toLink.linkingMatrix L.framing).det.natAbs := by
  suffices H : ∀ b : Σ k, Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k,
      Relation.ReflTransGen
        (fun a b : Σ k, Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k =>
        a.2.IsotopicB b.2 ∨ IsFennRourkeMove a.2 b.2) ⟨m, L⟩ b →
      (b.2.toLink.linkingMatrix b.2.framing).det.natAbs =
        (L.toLink.linkingMatrix L.framing).det.natAbs from H _ h
  have hB : ∀ {a b : ℕ} (A : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) a)
      (B : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) b),
      IsFennRourkeBlowDown A B → (A.toLink.linkingMatrix A.framing).det.natAbs =
        (B.toLink.linkingMatrix B.framing).det.natAbs := fun A B hd => by
    obtain ⟨k, f, hf, hε, hM⟩ := Lescop.exists_blowDown_linkingMatrix hd
    rw [Lescop.det_of_blowDown (Knot.Link.linkingMatrix_isSymm _ _) hf hε
      (Knot.Link.linkingMatrix_apply_self _ _ _) hM, Int.natAbs_mul]
    rcases hε with e | e <;> simp [e]
  intro b hb
  induction hb with
  | refl => rfl
  | @tail b c _ hbc ih =>
    refine Eq.trans ?_ ih
    rcases hbc with hi | hd | hu
    · exact hi.natAbs_det_linkingMatrix_eq
    · exact (hB _ _ hd).symm
    · exact hB _ _ hu

variable {M : BordismB.ClosedOrientedManifold 3}

/-- A presentation of a manifold has the linking determinant, up to sign, of some presentation
by a framed link of space. -/
theorem IsSurgery.exists_space_presentation (h : IsSurgery L M.carrier M.orientation) :
    ∃ (k : ℕ) (L₁ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      IsSurgery L₁.toSphere M.carrier M.orientation ∧
        (L₁.toSphere.toLink.linkingMatrix L₁.framing).det.natAbs =
          (L.toLink.linkingMatrix L.framing).det.natAbs := by
  have : ConnectedSpace M.carrier := h.connectedSpace
  obtain ⟨k, L₁, h₁⟩ := Aarhus.exists_isSurgery M
  exact ⟨k, L₁, h₁,
    (fennRourkeEquivalent_of_diffeomorphic h h₁
      (Lescop.diffeomorphic_self M)).natAbs_det_linkingMatrix_eq⟩

/-- **Surgery on a framed link gives a rational homology sphere exactly when the linking matrix
is invertible over the rationals.** -/
theorem IsSurgery.isRationalHomologySphere_iff_det_ne_zero
    (h : IsSurgery L M.carrier M.orientation) :
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ↔
      (L.toLink.linkingMatrix L.framing).det ≠ 0 := by
  obtain ⟨k, L₁, h₁, e⟩ := h.exists_space_presentation
  constructor
  · exact fun hM h0 => (Aarhus.natAbs_det_linkingMatrix hM h₁).2
      (Int.natAbs_eq_zero.1 (e.trans (Int.natAbs_eq_zero.2 h0)))
  · exact fun h0 => Aarhus.isRationalHomologySphere_of_isSurgery
      (fun h1 => h0 (Int.natAbs_eq_zero.1 (e.symm.trans (Int.natAbs_eq_zero.2 h1)))) h₁

/-- **The order of the first homology is the absolute linking determinant.** -/
theorem IsSurgery.firstHomologyOrder_eq (h : IsSurgery L M.carrier M.orientation)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    Manifold3.firstHomologyOrder M.carrier = (L.toLink.linkingMatrix L.framing).det.natAbs := by
  obtain ⟨k, L₁, h₁, e⟩ := h.exists_space_presentation
  exact (Aarhus.natAbs_det_linkingMatrix hM h₁).1.symm.trans e

end Kirby

namespace Lescop

/-- Twice Lescop's invariant of a rational homology sphere over the number of elements of its
first homology. -/
def walkerValue (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) : ℚ :=
  2 * (wellDefined.2.2 M hM.2.2.2.2.1).1.exists.choose /
    (Manifold3.firstHomologyOrder M.carrier : ℚ)

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- The first homology of a rational homology sphere has at least one element. -/
theorem firstHomologyOrder_cast_ne_zero
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (Manifold3.firstHomologyOrder M.carrier : ℚ) ≠ 0 := by
  have := hM.2.2.2.2.2
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-- Lescop's invariant is half the order of the first homology times the candidate. -/
theorem isLescopInvariant_iff_walkerValue
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) (z : ℚ) :
    IsLescopInvariant M z ↔
      z = (Manifold3.firstHomologyOrder M.carrier : ℚ) / 2 * walkerValue M hM := by
  have h := (wellDefined.2.2 M hM.2.2.2.2.1).1
  have e : (Manifold3.firstHomologyOrder M.carrier : ℚ) / 2 * walkerValue M hM =
      h.exists.choose := by
    rw [walkerValue]
    have := firstHomologyOrder_cast_ne_zero hM
    field_simp
  rw [e]
  exact ⟨fun hz => h.unique hz h.exists.choose_spec, fun hz => hz ▸ h.exists.choose_spec⟩

/-- **The candidate on a presentation**: twice the value of the formula over the linking
determinant. -/
theorem walkerValue_eq {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {x : ℚ}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hL : Kirby.IsSurgery L M.carrier M.orientation) (hx : IsFormulaValue L x) :
    walkerValue M hM = 2 * x / ((L.toLink.linkingMatrix L.framing).det : ℚ) := by
  have h := (isLescopInvariant_iff_walkerValue hM _).1 ⟨n, L, x, hL, hx, rfl⟩
  have hD : ((L.toLink.linkingMatrix L.framing).det : ℚ) ≠ 0 :=
    Int.cast_ne_zero.2 (hL.isRationalHomologySphere_iff_det_ne_zero.1 hM)
  have hs := congrArg (Int.cast : ℤ → ℚ) (Matrix.det_eq_neg_one_pow_negInertia_mul_natAbs
    (Knot.Link.linkingMatrix_isSymm L.toLink L.framing))
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at hs
  rw [IsLescopInvariant.ofFormulaValue, hL.firstHomologyOrder_eq hM] at h
  set d : ℚ := ((L.toLink.linkingMatrix L.framing).det.natAbs : ℚ) with hd
  have hd0 : d ≠ 0 := fun h0 => hD (by rw [hs, h0, mul_zero])
  rcases neg_one_pow_eq_or ℚ
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia with e | e <;>
    rw [e] at h hs <;> rw [hs] <;> field_simp <;> linarith

/-- The candidate is an invariant of oriented manifolds up to orientation-preserving
diffeomorphism. -/
theorem walkerValue_diffeomorphic (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hd : M.orientation.Diffeomorphic N.orientation) : walkerValue M hM = walkerValue N hN := by
  have := hM.2.2.2.2.1
  obtain ⟨k, L, hL⟩ := Aarhus.exists_isSurgery M
  obtain ⟨x, hx⟩ := (wellDefined.1 k L.toSphere).exists
  rw [walkerValue_eq hM hL hx, walkerValue_eq hN (hL.of_diffeomorphic hd) hx]

/-- The candidate vanishes on the 3-sphere, with either orientation. -/
theorem walkerValue_sphere
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (h) :
    walkerValue { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o } h = 0 := by
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
    ⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩
  have hd : (Manifold.sphereOrientation 3).Diffeomorphic o := by
    rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) o with rfl | rfl
    · exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _⟩
    · exact ⟨Braid.reflectDiffeomorph, Braid.reflectDiffeomorph_reverses⟩
  obtain ⟨x, hx⟩ := (wellDefined.1 0 L).exists
  rw [walkerValue_eq h ((Kirby.isSurgery_sphere_of_fin_zero L).of_diffeomorphic hd) hx]
  obtain ⟨ζ, -, rfl⟩ := (isFormulaValue_iff_formulaSum L x).1 hx
  simp [formulaSum, Finset.eq_empty_of_isEmpty, Matrix.signature, Matrix.posInertia,
    Matrix.negInertia, Matrix.charpoly, Matrix.det_isEmpty]

end Lescop
