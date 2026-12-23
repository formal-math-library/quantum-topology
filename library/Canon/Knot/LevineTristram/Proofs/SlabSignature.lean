/-
From levels in a slab to the signatures of Seifert matrices of knots.
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.Signature.Curves
import Canon.Lemmas.Knot.Signature.PushCollar
import Canon.Knot.LevineTristram.Proofs.SlabInequality

/-!
# The signatures at the ends of a slab

A level whose ends are Seifert surfaces of two knots, co-oriented either way, bounds the
difference of the Levine-Tristram signatures of any Seifert matrices of the knots: the two
co-orientations give transposed matrices, which have one signature, and any two Seifert matrices
of a knot have one.

## Main results

* `Knot.abs_hermitianSignature_sub_le_of_slabLevel`: two knots.
* `Knot.abs_hermitianSignature_le_of_slabLevel`: one knot, the other end being empty.
-/

open scoped Manifold ContDiff Topology Matrix LaurentPolynomial
open Set Metric

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Transposition keeps the signature of the form. -/
theorem hermitianSignature_levineTristramForm_transpose (z : ℂ) (V : Matrix n n ℤ) :
    (levineTristramForm z Vᵀ).hermitianSignature = (levineTristramForm z V).hermitianSignature ∧
      ((levineTristramForm z Vᵀ).det = 0 ↔ (levineTristramForm z V).det = 0) := by
  have hT : levineTristramForm z Vᵀ = (levineTristramForm z V).map (starRingEnd ℂ) := by
    ext i j
    simp [levineTristramForm]
    ring
  have hH := isHermitian_ltForm z V
  have hc : (levineTristramForm z V).map (starRingEnd ℂ) = (levineTristramForm z V)ᵀ := by
    ext i j
    exact hH.apply j i
  rw [hT, hc, Matrix.det_transpose]
  exact ⟨by rw [Matrix.hermitianSignature, Matrix.hermitianSignature, Matrix.charpoly_transpose],
    Iff.rfl⟩

end Matrix

namespace Knot

variable {K₀ K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- Curves off the knot on a Seifert surface with either co-orientation: their linking matrix is a
Seifert matrix or the transpose of one. -/
theorem exists_curves_of_coorientation {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface K F ν) {g : ℕ} (hg : Surface.IsOfType F g 1 0) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    ∃ (a : Fin (2 * g) → C(Circle, EuclideanSpace ℝ (Fin 3)))
      (S S' : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
      (∀ i z, a i z ∈ F \ K.carrier) ∧ (∀ i, ContDiff ℝ ∞ fun t => a i (Circle.exp t)) ∧
      IsSeifertMatrix.OfCurves (fun x => s • ν x) (fun i t => a i (Circle.exp t)) S ∧
      IsSphereSeifertMatrix K.toSphere S' ∧ (S = S' ∨ S = S'ᵀ) := by
  obtain ⟨-, hint, hedge, hν, hunit, ho⟩ := id h
  have ho' := fun γ w h1 h2 => (ho γ w h1 h2).1
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hg.compactSpace
  have hplanar : ∀ p : F, Surface.IsPlanarAt p ↔ (p : EuclideanSpace ℝ (Fin 3)) ∉ K.carrier :=
    fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
      fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩
  obtain ⟨x, a, b, hsm, hb⟩ := exists_basis_smooth_loops K.isClosed_carrier hF hint hedge hν hunit
    ho' hg hplanar
  obtain ⟨S₀, hS₀⟩ := exists_isSeifertMatrixOfCurves hF hint hedge hν hunit ho'
    (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm
    (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a i (Circle.exp t)).2)
  obtain ⟨x', a', γ, b', S', hsm', haK, hrep, hb', hS', -, -⟩ :=
    IsSeifertMatrix.exists_curves_off_knot h ⟨x, a, b, hsm, hb, hS₀⟩
  have hM : IsSphereSeifertMatrix K.toSphere S' := by
    obtain ⟨F', ν', d, hF', hν', hunit', hor, hd, hbd, hdS⟩ := IsSeifertMatrix.exists_curves one_pos
      (S := S') ⟨F, ν, h, x', a', b', hsm', fun i => ⟨γ i, hrep i, hb' i⟩, hS'⟩
    exact ⟨K, F', ν', Link.IsotopicB.refl _, ⟨hF', hν', hunit', hor⟩, d, S', 1, hd, hbd, hdS,
      by rw [Matrix.det_one]; exact isUnit_one, by simp⟩
  let c : Fin (2 * g) → C(Circle, EuclideanSpace ℝ (Fin 3)) := fun i =>
    (ContinuousMap.mk Subtype.val continuous_subtype_val).comp (a' i)
  rcases hs with rfl | rfl
  · refine ⟨c, S', S', fun i z => ⟨(a' i z).2, haK i z⟩, hsm', ?_, hM, Or.inl rfl⟩
    simp only [one_smul]
    exact hS'
  · refine ⟨c, S'ᵀ, S', fun i z => ⟨(a' i z).2, haK i z⟩, hsm', ?_, hM, Or.inr rfl⟩
    filter_upwards [eventually_curveLinkingNumber_sub_smul hF hint hedge hν hunit ho'
      (c := fun i t => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm'
      (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a' i (Circle.exp t)).2) hS']
      with ε hε i j
    rw [Matrix.transpose_apply, hε i j]
    unfold IsSeifertMatrix.pushOff
    simp [c, sub_eq_add_neg]

/-- The form of the curves on an end and that of any Seifert matrix of the knot. -/
theorem hermitianSignature_eq_of_end {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hk : K.IsotopicB k.toSphere) {r s : ℕ}
    {V : Matrix (Fin r) (Fin r) ℤ} {S S' : Matrix (Fin s) (Fin s) ℤ}
    (hV : IsSphereSeifertMatrix K V) (hS' : IsSphereSeifertMatrix k.toSphere S')
    (hS : S = S' ∨ S = S'ᵀ) {z : Circle} (hz : z ≠ 1)
    (hne : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits z) V.seifertAlexander ≠ 0) :
    (Matrix.levineTristramForm (z : ℂ) S).det ≠ 0 ∧
      (Matrix.levineTristramForm (z : ℂ) S).hermitianSignature =
        (Matrix.levineTristramForm (z : ℂ) V).hermitianSignature := by
  obtain ⟨hdet, hsig⟩ := levineTristram_well_defined hz ⟨r, V, hV, hne⟩
  have hK : IsSphereSeifertMatrix K S' := by
    obtain ⟨k', F, ν, hk', hrest⟩ := hS'
    exact ⟨k', F, ν, hk.trans hk', hrest⟩
  rcases hS with rfl | rfl
  · exact ⟨hdet _ _ hK, hsig _ _ _ _ hK hV⟩
  · obtain ⟨h1, h2⟩ := Matrix.hermitianSignature_levineTristramForm_transpose (z : ℂ) S'
    exact ⟨fun h => hdet _ _ hK (h2.1 h), h1.trans (hsig _ _ _ _ hK hV)⟩

/-- **The bound at a level between two knots.** -/
theorem abs_hermitianSignature_sub_le_of_slabLevel
    {F₀ F₁ : Set (EuclideanSpace ℝ (Fin 3))}
    {ν₀ ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {s₀ s₁ : ℝ} {g g₀ g₁ N : ℕ}
    (h₀ : IsSeifertMatrix.IsOrientedSurface K₀ F₀ ν₀)
    (h₁ : IsSeifertMatrix.IsOrientedSurface K₁ F₁ ν₁)
    (hg₀ : Surface.IsOfType F₀ g₀ 1 0) (hg₁ : Surface.IsOfType F₁ g₁ 1 0)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hN : N ≤ 2 * g₀ + 2 * g₁ + 2 * g + 1)
    (Λ : SlabLevel K₀ K₁ F₀ F₁ (fun x => s₀ • ν₀ x) (fun x => s₁ • ν₁ x) N)
    {J₀ J₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hJ₀ : J₀.IsotopicB K₀.toSphere) (hJ₁ : J₁.IsotopicB K₁.toSphere) {r₀ r₁ : ℕ}
    {V₀ : Matrix (Fin r₀) (Fin r₀) ℤ} {V₁ : Matrix (Fin r₁) (Fin r₁) ℤ}
    (hV₀ : IsSphereSeifertMatrix J₀ V₀) (hV₁ : IsSphereSeifertMatrix J₁ V₁) {z : Circle}
    (hz : z ≠ 1)
    (hne₀ : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits z) V₀.seifertAlexander ≠ 0)
    (hne₁ : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits z) V₁.seifertAlexander ≠ 0) :
    |(Matrix.levineTristramForm (z : ℂ) V₁).hermitianSignature -
      (Matrix.levineTristramForm (z : ℂ) V₀).hermitianSignature| ≤ 2 * (g : ℤ) := by
  obtain ⟨a₀, S₀, S₀', ha₀, hsm₀, hS₀, hM₀, he₀⟩ := exists_curves_of_coorientation h₀ hg₀ hs₀
  obtain ⟨a₁, S₁, S₁', ha₁, hsm₁, hS₁, hM₁, he₁⟩ := exists_curves_of_coorientation h₁ hg₁ hs₁
  obtain ⟨hd₀, hq₀⟩ := hermitianSignature_eq_of_end hJ₀ hV₀ hM₀ he₀ hz hne₀
  obtain ⟨hd₁, hq₁⟩ := hermitianSignature_eq_of_end hJ₁ hV₁ hM₁ he₁ hz hne₁
  obtain ⟨-, -, -, hν₀, -, -⟩ := h₀
  obtain ⟨-, -, -, hν₁, -, -⟩ := h₁
  have h := Λ.abs_signature_sub_le a₀ a₁ ha₀ ha₁ (hν₀.const_smul s₀) (hν₁.const_smul s₁) hsm₀ hsm₁
    hS₀ hS₁ hd₀ hd₁
  rw [hq₀, hq₁] at h
  omega

/-- **The bound at a level with an empty bottom end.** -/
theorem abs_hermitianSignature_le_of_slabLevel
    {E₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0}
    {F₁ : Set (EuclideanSpace ℝ (Fin 3))}
    {ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {s₁ : ℝ} {g g₁ N : ℕ}
    (h₁ : IsSeifertMatrix.IsOrientedSurface K₁ F₁ ν₁) (hg₁ : Surface.IsOfType F₁ g₁ 1 0)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hN : N ≤ 2 * g₁ + 2 * g + 1)
    (Λ : SlabLevel E₀ K₁ ∅ F₁ 0 (fun x => s₁ • ν₁ x) N)
    {J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hJ : J.IsotopicB K₁.toSphere) {r : ℕ} {V : Matrix (Fin r) (Fin r) ℤ}
    (hV : IsSphereSeifertMatrix J V) {z : Circle} (hz : z ≠ 1)
    (hne : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits z) V.seifertAlexander ≠ 0) :
    |(Matrix.levineTristramForm (z : ℂ) V).hermitianSignature| ≤ 2 * (g : ℤ) := by
  obtain ⟨a₁, S₁, S₁', ha₁, hsm₁, hS₁, hM₁, he₁⟩ := exists_curves_of_coorientation h₁ hg₁ hs₁
  obtain ⟨hd₁, hq₁⟩ := hermitianSignature_eq_of_end hJ hV hM₁ he₁ hz hne
  obtain ⟨-, -, -, hν₁, -, -⟩ := h₁
  have hd₀ : (Matrix.levineTristramForm (z : ℂ) (0 : Matrix (Fin 0) (Fin 0) ℤ)).det ≠ 0 := by
    simp
  have h := Λ.abs_signature_sub_le (r₀ := 0) (fun i => i.elim0) a₁ (fun i => i.elim0) ha₁
    contDiff_const (hν₁.const_smul s₁) (fun i => i.elim0) hsm₁
    (S₀ := 0) (Filter.Eventually.of_forall fun ε i => i.elim0) hS₁ hd₀ hd₁
  have h0 : (Matrix.levineTristramForm (z : ℂ) (0 : Matrix (Fin 0) (Fin 0) ℤ)).hermitianSignature =
      0 := by
    simp [Matrix.hermitianSignature, Matrix.charpoly]
  rw [hq₁, h0, sub_zero] at h
  omega

end Knot
