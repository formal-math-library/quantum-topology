/-
Tests of coordinate-free orthogonal spectra.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.CoordinateFree
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge

/-!
# Tests for coordinate-free orthogonal spectra

The sphere spectrum is an example, with an isometric embedding and a complementary vector `(φ, u)`
acting by `w ↦ φ w + u`. In every orthogonal spectrum isometries act bijectively, morphisms to a
space of smaller dimension act by the base point, and the action is continuous in the morphism;
morphisms of spectra are determined on generators. Restriction to the spaces `ℝⁿ` gives a
coordinatized orthogonal spectrum with the same action.
-/

noncomputable section

open CategoryTheory Module OrthogonalEmbeddingSpace
open scoped OnePoint

namespace CoordinateFreeOrthogonalSpectrum.Sanity

variable (X : CoordinateFreeOrthogonalSpectrum.{0})

/-- The point of `O(V, W)` of an isometry `V ≅ W`, with complementary vector `0`. -/
def isometryPt {V W : LinearIsometryEquivCat.{0}} (e : V.carrier ≃ₗᵢ[ℝ] W.carrier) :
    OrthogonalEmbeddingSpace V.carrier W.carrier :=
  OnePoint.some ⟨(e.toContinuousLinearEquiv.toContinuousLinearMap, 0), e.norm_map,
    fun _ => inner_zero_right _⟩

/-- An isometry followed by its inverse is the identity of `O`. -/
theorem isometryPt_comp_symm {V W : LinearIsometryEquivCat.{0}}
    (e : V.carrier ≃ₗᵢ[ℝ] W.carrier) :
    (isometryPt e).comp (isometryPt e.symm) = OrthogonalEmbeddingSpace.id V.carrier :=
  congrArg OnePoint.some (Subtype.ext (Prod.ext
    (ContinuousLinearMap.ext fun v => e.symm_apply_apply v) (by simp)))

/-- Isometries act by bijections. -/
theorem bijective_act_isometry (V W : LinearIsometryEquivCat.{0})
    (e : V.carrier ≃ₗᵢ[ℝ] W.carrier) :
    Function.Bijective fun x => X.act V W x (isometryPt e) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun y => X.act W V y (isometryPt e.symm), fun x => ?_, fun y => ?_⟩
  · change X.act W V (X.act V W x _) _ = x
    rw [X.act_comp, isometryPt_comp_symm, X.act_id]
  · change X.act V W (X.act W V y _) _ = y
    rw [X.act_comp]
    conv_lhs => rw [show (isometryPt e.symm).comp (isometryPt e) =
      OrthogonalEmbeddingSpace.id W.carrier from by simpa using isometryPt_comp_symm e.symm]
    exact X.act_id W y

/-- `O(V, V)` is the orthogonal group with a point added: complementary vectors vanish. -/
theorem endomorphism_vector_eq_zero (V : LinearIsometryEquivCat.{0})
    (p : OrthogonalComplementBundle V.carrier V.carrier) : p.1.2 = 0 := by
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective
    (⟨p.1.1.toLinearMap, p.2.1⟩ : V.carrier →ₗᵢ[ℝ] V.carrier).injective p.1.2
  exact inner_self_eq_zero.1 ((congrArg (inner ℝ · p.1.2) hu).symm.trans (p.2.2 u))

/-- `O(ℝ, ℝ)` is finite: its points are `±1` and `∞`. -/
theorem finite_endomorphisms_line : Finite (OrthogonalEmbeddingSpace ℝ ℝ) := by
  have : Finite {x : ℝ // x = 1 ∨ x = -1} := (Set.toFinite ({1, -1} : Set ℝ)).to_subtype
  have : Finite (OrthogonalComplementBundle ℝ ℝ) := by
    refine Finite.of_injective
      (fun p => (⟨p.1.1 1, abs_eq zero_le_one |>.1 ((p.2.1 1).trans norm_one)⟩ :
        {x : ℝ // x = 1 ∨ x = -1})) fun p q h => ?_
    refine Subtype.ext (Prod.ext (ContinuousLinearMap.ext_ring (congrArg Subtype.val h)) ?_)
    rw [endomorphism_vector_eq_zero ⟨ℝ⟩ p, endomorphism_vector_eq_zero ⟨ℝ⟩ q]
  exact inferInstanceAs (Finite (Option (OrthogonalComplementBundle ℝ ℝ)))

/-- A vector of `V` as a point of `O(0, V)`. -/
def vectorPt (V : LinearIsometryEquivCat.{0}) (v : V.carrier) :
    OrthogonalEmbeddingSpace PUnit.{1} V.carrier :=
  OnePoint.some ⟨(0, v), fun x => by simp [Subsingleton.elim x 0], fun _ => by simp⟩

/-- Composition with an isometry rotates the points of `O(0, V)`, which form the sphere `S^V`. -/
theorem vectorPt_comp_isometryPt {V W : LinearIsometryEquivCat.{0}}
    (e : V.carrier ≃ₗᵢ[ℝ] W.carrier) (v : V.carrier) :
    (vectorPt V v).comp (isometryPt e) = vectorPt W (e v) :=
  congrArg OnePoint.some (Subtype.ext (Prod.ext
    (ContinuousLinearMap.ext fun _ => by simp) (add_zero _)))

/-- With no isometric embedding `V → W`, all of `O(V, W)` acts by the base point. -/
theorem act_eq_base_of_finrank_lt (V W : LinearIsometryEquivCat.{0})
    (h : finrank ℝ W.carrier < finrank ℝ V.carrier) (x : X.X V)
    (f : OrthogonalEmbeddingSpace V.carrier W.carrier) : X.act V W x f = X.base W := by
  induction f using OnePoint.rec with
  | infty => exact X.act_infty V W x
  | coe p =>
    have hi : Function.Injective p.1.1.toLinearMap :=
      (⟨p.1.1.toLinearMap, p.2.1⟩ : V.carrier →ₗᵢ[ℝ] W.carrier).injective
    exact absurd (LinearMap.finrank_le_finrank_of_injective hi) (not_le.2 h)

/-- The action is continuous in the morphism. -/
theorem continuous_act_morphism (V W : LinearIsometryEquivCat.{0}) (x : X.X V) :
    Continuous fun f => X.act V W x f :=
  (X.continuous_act V W).comp (continuous_const.prodMk continuous_id)

/-- Two morphisms that agree on a generator are equal. -/
theorem hom_eq_of_generated (Y : CoordinateFreeOrthogonalSpectrum.{0})
    (V : LinearIsometryEquivCat.{0}) (x : X.X V) (hx : ∀ W y, ∃ f, X.act V W x f = y)
    (φ ψ : CoordinateFreeOrthogonalSpectrum.Hom X Y) (h : φ.f V x = ψ.f V x) : φ.f = ψ.f := by
  funext W y
  obtain ⟨f, rfl⟩ := hx W y
  rw [φ.f_act, ψ.f_act, h]

/-- The components of a morphism carry a closed point to a set with closed preimage. -/
theorem isClosed_preimage_component (Y : CoordinateFreeOrthogonalSpectrum.{0})
    (φ : CoordinateFreeOrthogonalSpectrum.Hom X Y) (V : LinearIsometryEquivCat.{0}) (y : Y.X V)
    (hy : IsClosed ({y} : Set (Y.X V))) : IsClosed (φ.f V ⁻¹' {y}) :=
  hy.preimage (φ.continuous_f V)

/-- A non-trivial level is not acted on trivially by `O(V, V)`, which contains `∞`. -/
theorem not_act_trivial (V : LinearIsometryEquivCat.{0}) (x : X.X V) (hx : x ≠ X.base V) :
    ¬ ∀ f, X.act V V x f = x := fun h => hx ((h ∞).symm.trans (X.act_infty V V x))

/-- The zero inner product space. -/
abbrev zero : LinearIsometryEquivCat.{0} := ⟨PUnit.{1}⟩

/-- The sphere spectrum: level `W` is the one-point compactification of `W`. -/
def sphere : CoordinateFreeOrthogonalSpectrum.{0} :=
  semifreeLevelSpectrum (V := zero) (G := Unit) 1

/-- The vector `w` as a point of level `W` of the sphere spectrum. -/
def vector (W : LinearIsometryEquivCat.{0}) (w : W.carrier) : sphere.X W :=
  Quot.mk _ (OnePoint.some ⟨(0, w), fun x => by simp [Subsingleton.elim x 0], fun x => by simp⟩)

/-- On the sphere spectrum the point `(φ, u)` of `O(V, W)` sends `v` to `φ v + u`. -/
theorem sphere_act (V W : LinearIsometryEquivCat.{0})
    (q : OrthogonalComplementBundle V.carrier W.carrier) (v : V.carrier) :
    sphere.act V W (vector V v) (OnePoint.some q) = vector W (q.1.1 v + q.1.2) :=
  congrArg (Quot.mk _) (congrArg OnePoint.some (Subtype.ext
    (Prod.ext (ContinuousLinearMap.ext fun x => by simp [Subsingleton.elim x 0]) rfl)))

/-- The vectors are not the base point: the sphere spectrum is not trivial. -/
theorem vector_ne_base (W : LinearIsometryEquivCat.{0}) (w : W.carrier) :
    vector W w ≠ sphere.base W := fun h => by
  have hl := congrArg (Quot.lift (OnePoint.map
    fun p : OrthogonalComplementBundle PUnit.{1} W.carrier => p.1.2) (by
      rintro a b ⟨g, hg⟩
      subst hg
      induction a using OnePoint.rec <;> rfl)) h
  exact OnePoint.coe_ne_infty w hl

/-- The identity of the sphere spectrum is not the map to the base points. -/
theorem exists_nonconstant_hom :
    ∃ φ : sphere ⟶ sphere, φ.f zero (vector zero 0) ≠ sphere.base zero :=
  ⟨𝟙 sphere, vector_ne_base zero 0⟩

/-- Every point of level `0` of a spectrum is the value of a morphism from the sphere spectrum:
this spectrum corepresents level `0`. -/
theorem exists_hom_of_point (x : X.X zero) :
    ∃ φ : CoordinateFreeOrthogonalSpectrum.Hom sphere X, φ.f zero (vector zero 0) = x := by
  have hid : ∀ e : zero ⟶ zero,
      LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map e = OrthogonalEmbeddingSpace.id _ :=
    fun e => congrArg OnePoint.some (Subtype.ext
      (Prod.ext (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _) rfl))
  refine ⟨SemifreeLevel.liftHom X x fun g => (congrArg (X.act zero zero x)
    (hid _)).trans (X.act_id zero x), ?_⟩
  refine Eq.trans (congrArg (X.act zero zero x) (congrArg OnePoint.some (Subtype.ext
    (Prod.ext (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _) rfl)))) (X.act_id zero x)

/-- The line with its usual inner product. -/
abbrev line : LinearIsometryEquivCat.{0} := ⟨ℝ⟩

/-- Negating the vectors in every level gives based maps that are not natural. -/
theorem not_exists_hom_neg : ¬ ∃ φ : CoordinateFreeOrthogonalSpectrum.Hom sphere sphere,
    ∀ W w, φ.f W (vector W w) = vector W (-w) := by
  rintro ⟨φ, hφ⟩
  let q : OrthogonalComplementBundle zero.carrier line.carrier :=
    ⟨(0, (1 : ℝ)), fun v => by simp [Subsingleton.elim v 0], fun _ => by simp⟩
  have h := φ.f_act zero line (vector zero 0) (OnePoint.some q)
  rw [sphere_act, hφ, hφ, sphere_act] at h
  have hl := congrArg (Quot.lift (OnePoint.map
    fun p : OrthogonalComplementBundle PUnit.{1} line.carrier => p.1.2) (by
      rintro a b ⟨g, hg⟩
      subst hg
      induction a using OnePoint.rec <;> rfl)) h
  have he : -((q.1.1 0 : ℝ) + 1) = q.1.1 (-0) + 1 := OnePoint.coe_injective hl
  simp [q] at he
  norm_num at he

/-- At `ℝⁿ` the coordinatized spectrum has the same action of orthogonal matrices. -/
theorem toOrthogonalSpectrum_act (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : X.X (euclid n)) :
    (toOrthogonalSpectrum.obj X).act n A x = X.act (euclid n) (euclid n) x (matrixPt A) := rfl

end CoordinateFreeOrthogonalSpectrum.Sanity

end
