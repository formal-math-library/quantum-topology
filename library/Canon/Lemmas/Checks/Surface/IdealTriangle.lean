/-
Ideal triangles are the oriented smooth surfaces diffeomorphic to a triangle without its vertices.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Surface.IdealTriangle

/-!
# An ideal triangle is a triangle without its vertices

On p. 2 of Lê's paper an ideal triangle is a triangle without vertices.  The library asks instead
for an ideal triangulation with one face, no two sides of which are glued.  The two agree: an
oriented smooth surface is an ideal triangle exactly if it is the image of the plane triangle with
the vertices `(0, 0)`, `(1, 0)`, `(0, 1)`, these vertices removed, under a homeomorphism that is
smooth up to the sides and whose differential is invertible and keeps the orientation.

## Main statements

* `Checks.IdealTriangle.exists_isIdealTriangle_iff`: this equivalence.
-/

open Module Surface
open scoped Manifold ContDiff

namespace Checks.IdealTriangle

/-- The closed triangle of the plane with the vertices `(0, 0)`, `(1, 0)`, `(0, 1)`, without these
vertices. -/
def triangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1} \ {!₂[0, 0], !₂[1, 0], !₂[0, 1]}

/-- In barycentric coordinates the triangle without its vertices is the library's model. -/
theorem preimage_planeToTriangle : planeToTriangle ⁻¹' idealTriangle = triangle := by
  have h (p q : EuclideanSpace ℝ (Fin 2)) : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 :=
    ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h => by ext i; fin_cases i; exacts [h.1, h.2]⟩
  ext p
  change ((∀ i, 0 ≤ planeToTriangle p i) ∧ ∑ i, planeToTriangle p i = 1) ∧
      (∀ i, planeToTriangle p i ≠ 1) ↔
    (0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1) ∧ ¬(p = !₂[0, 0] ∨ p = !₂[1, 0] ∨ p = !₂[0, 1])
  simp only [Fin.forall_fin_succ, Fin.sum_univ_three, h]
  simp only [planeToTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, ne_eq, not_or, not_and]
  constructor
  · rintro ⟨⟨⟨h0, h1, h2⟩, -⟩, k0, k1, k2⟩
    exact ⟨⟨h1, h2, by linarith⟩, fun a b => k0 (by linarith), fun a _ => k1 a, fun _ b => k2 b⟩
  · rintro ⟨⟨h0, h1, h2⟩, k0, k1, k2⟩
    exact ⟨⟨⟨by linarith, h0, h1⟩, by ring⟩, fun a => k0 (by linarith) (by linarith),
      fun a => k1 a (by linarith), fun b => k2 (by linarith) b⟩

/-- The barycentric coordinates of the point with two given ones. -/
theorem planeToTriangle_coordinates {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    planeToTriangle !₂[x 1, x 2] = x := by
  have h := hx.1.2
  rw [Fin.sum_univ_three] at h
  funext i
  fin_cases i
  · simp [planeToTriangle]
    linarith
  · rfl
  · rfl

/-- The plane triangle without its vertices, read in barycentric coordinates. -/
noncomputable def toModel : triangle ≃ₜ idealTriangle where
  toFun p := ⟨planeToTriangle p, preimage_planeToTriangle.ge p.2⟩
  invFun x := ⟨!₂[x.1 1, x.1 2], preimage_planeToTriangle.le (by
    rw [Set.mem_preimage, planeToTriangle_coordinates x.2]
    exact x.2)⟩
  left_inv p := by
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> rfl
  right_inv x := Subtype.ext (planeToTriangle_coordinates x.2)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · change Continuous fun p : triangle => 1 - p.1 0 - p.1 1
      fun_prop
    · change Continuous fun p : triangle => p.1 0
      fun_prop
    · change Continuous fun p : triangle => p.1 1
      fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact (continuous_apply 1).comp continuous_subtype_val
    · exact (continuous_apply 2).comp continuous_subtype_val

/-- One triangle, no two sides of which are glued, is the triangle. -/
def unglued : IdealRealization (fun (_ : Unit) (k : Fin 3) => k) ≃ₜ idealTriangle where
  toFun := Quot.lift (fun p => p.2) fun p q ⟨k, l, h, h', _⟩ => (h (Prod.ext rfl h')).elim
  invFun x := IdealRealization.mk _ () x
  left_inv := by rintro ⟨⟨⟩, x⟩; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun _ => continuous_id)
  continuous_invFun := continuous_quot_mk.comp continuous_sigmaMk

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {D : Type*} [TopologicalSpace D] [ChartedSpace H D]
  [IsManifold I ∞ D]

/-- **An ideal triangle is a triangle without its vertices**: the oriented smooth surface `D` has a
parametrisation as in `Surface.IsIdealTriangle` exactly if there is a homeomorphism onto `D` from
the plane triangle without its vertices that is smooth up to the sides, with an invertible
differential that keeps the orientation. -/
theorem exists_isIdealTriangle_iff (o : Manifold.Orientation I D) :
    (∃ (F E : Type) (τ : IdealTriangulation D F E), IsIdealTriangle o τ) ↔
      ∃ (h : finrank ℝ E' = 2) (φ : triangle ≃ₜ D) (g : EuclideanSpace ℝ (Fin 2) → D),
        (∀ p : triangle, g p = φ p) ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g triangle ∧
        ∀ p ∈ triangle, ∃ b : Basis (Fin 2) ℝ (TangentSpace I (g p)),
          (∀ i, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g triangle p
            (EuclideanSpace.single i (1 : ℝ))) ∧
          (b.reindex (finCongr h.symm)).orientation = o.toFun (g p) := by
  constructor
  · rintro ⟨F, E, τ, hF, hτ, h, hs⟩
    obtain ⟨hsub, ⟨f⟩⟩ := Nat.card_eq_one_iff_unique.1 hF
    obtain ⟨g, hg, hsm⟩ := hs f
    rw [preimage_planeToTriangle] at hsm
    have hinj : Function.Injective (τ.faceMap f) :=
      (τ.faceMap_injective_iff f).2 fun k l hkl =>
        (Prod.mk.inj (@hτ (f, k) (f, l) hkl)).2
    have hsurj : Function.Surjective (τ.faceMap f) := fun s => by
      obtain ⟨f', x, hx⟩ := τ.exists_faceMap_eq s
      exact ⟨x, by rwa [Subsingleton.elim f f']⟩
    refine ⟨h, toModel.trans ((Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
      (τ.continuous_faceMap f) fun U hU => τ.isOpen_iff_faceMap.2 fun f' => ?_), g,
      fun p => hg p (preimage_planeToTriangle.ge p.2), hsm⟩
    obtain rfl : f = f' := Subsingleton.elim _ _
    convert hU
    exact hinj.preimage_image U
  · rintro ⟨h, φ, g, hg, hsm, hb⟩
    refine ⟨Unit, Fin 3, ⟨fun _ k => k, inferInstance, fun k => ⟨(), k, rfl⟩,
      fun p q r hp _ => Or.inl (Prod.ext rfl hp), unglued.trans (toModel.symm.trans φ)⟩,
      Nat.card_unique, fun p q hpq => Prod.ext rfl hpq, h, fun f => ⟨g, fun p hp => ?_, ?_⟩⟩
    · have hp' := preimage_planeToTriangle.le hp
      refine (hg ⟨p, hp'⟩).trans (congrArg φ ?_)
      exact (toModel.symm_apply_apply ⟨p, hp'⟩).symm
    · rw [preimage_planeToTriangle]
      exact ⟨hsm, hb⟩

end Checks.IdealTriangle
