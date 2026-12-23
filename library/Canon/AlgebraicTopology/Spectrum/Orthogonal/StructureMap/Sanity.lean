/-
Tests of the structure maps of coordinate-free orthogonal spectra.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.StructureMap
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge
import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum

/-!
# Tests for structure maps of orthogonal spectra

On the sphere spectrum, with level `S^W` at `W`, both structure maps join the two vectors to the
pair `(v, w)`; both send the axes to the base point; at `V = ℝᵐ`, `W = ℝⁿ` the structure map is
the one of the coordinatized spectrum up to the isometry `ℝᵐ ⊕ ℝⁿ ≅ ℝ^{m+n}`.
-/

noncomputable section

open CategoryTheory MonoidalCategory OrthogonalEmbeddingSpace
open scoped OnePoint Matrix

namespace CoordinateFreeOrthogonalSpectrum.StructureMapSanity

/-- The sphere spectrum: level `W` is `O(0, W)`, the one-point compactification of `W`. -/
def sphere : CoordinateFreeOrthogonalSpectrum.{0} :=
  semifreeLevelSpectrum (V := (⟨PUnit.{1}⟩ : LinearIsometryEquivCat.{0})) (G := Unit) 1

/-- The vector `w` as a point of the level `W` of the sphere spectrum. -/
def vector (W : LinearIsometryEquivCat.{0}) (w : W.carrier) : sphere.X W :=
  Quot.mk _ (OnePoint.some ⟨(0, w), fun x => by simp [Subsingleton.elim x 0],
    fun x => by simp⟩)

/-- The vector of a point of the level `W` of the sphere spectrum, in `S^W`. -/
def value (W : LinearIsometryEquivCat.{0}) : sphere.X W → OnePoint W.carrier :=
  Quot.lift (OnePoint.map fun p : OrthogonalComplementBundle PUnit.{1} W.carrier => p.1.2) <| by
    rintro a b ⟨g, hg⟩
    subst hg
    induction a using OnePoint.rec <;> rfl

/-- The level `W` of the sphere spectrum sees every vector of `W`, and its base point is `∞`. -/
theorem value_vector (W : LinearIsometryEquivCat.{0}) (w : W.carrier) :
    value W (vector W w) = (w : OnePoint W.carrier) ∧ value W (sphere.base W) = ∞ :=
  ⟨rfl, rfl⟩

/-- Two vectors with the same class in the sphere spectrum are equal. -/
theorem vector_injective (W : LinearIsometryEquivCat.{0}) : Function.Injective (vector W) :=
  fun w w' h => OnePoint.coe_injective
    ((value_vector W w).1.symm.trans ((congrArg (value W) h).trans (value_vector W w').1))

/-- A vector and the base point are different points of the sphere spectrum. -/
theorem vector_ne_base (W : LinearIsometryEquivCat.{0}) (w : W.carrier) :
    vector W w ≠ sphere.base W := fun h =>
  OnePoint.coe_ne_infty w
    ((value_vector W w).1.symm.trans ((congrArg (value W) h).trans (value_vector W w).2))

/-- On the sphere spectrum `σ_{V,W}(v ∧ w)` is the pair `(v, w)`. -/
theorem structureMap_vector (V W : LinearIsometryEquivCat.{0}) (v : V.carrier) (w : W.carrier) :
    structureMap V W sphere ((v : OnePoint V.carrier), vector W w) =
      vector (V ⊗ W) (WithLp.toLp 2 (v, w)) := by
  refine congrArg (Quot.mk _) (congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_)))
  · exact ContinuousLinearMap.ext fun x => by simp [Subsingleton.elim x 0]
  · change WithLp.toLp 2 ((0 : V.carrier), w) + WithLp.toLp 2 (v, (0 : W.carrier)) = _
    rw [← WithLp.toLp_add, Prod.mk_add_mk, zero_add, add_zero]

/-- On the sphere spectrum `σ^op_{V,W}(v ∧ w)` is the same pair `(v, w)`. -/
theorem oppositeStructureMap_vector (V W : LinearIsometryEquivCat.{0}) (v : V.carrier)
    (w : W.carrier) :
    oppositeStructureMap V W sphere (vector V v, (w : OnePoint W.carrier)) =
      vector (V ⊗ W) (WithLp.toLp 2 (v, w)) := by
  refine (congrArg (fun z => sphere.act (W ⊗ V) (V ⊗ W) z
    (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map (β_ W V).hom))
      (structureMap_vector W V w v)).trans ?_
  refine congrArg (Quot.mk _) (congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_)))
  · exact ContinuousLinearMap.ext fun x => by simp [Subsingleton.elim x 0]
  · exact add_zero _

/-- Different vectors have different images: the structure map is not constant. -/
theorem structureMap_vector_injective (V W : LinearIsometryEquivCat.{0}) {v v' : V.carrier}
    {w w' : W.carrier}
    (h : structureMap V W sphere ((v : OnePoint V.carrier), vector W w) =
      structureMap V W sphere ((v' : OnePoint V.carrier), vector W w')) : v = v' ∧ w = w' := by
  rw [structureMap_vector, structureMap_vector] at h
  have := congrArg WithLp.ofLp (vector_injective _ h)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The opposite structure map sends both axes to the base point. -/
theorem oppositeStructureMap_base (X : CoordinateFreeOrthogonalSpectrum.{0})
    (V W : LinearIsometryEquivCat.{0}) (x : X.X V) (w : OnePoint W.carrier) :
    oppositeStructureMap V W X (x, ∞) = X.base (V ⊗ W) ∧
      oppositeStructureMap V W X (X.base V, w) = X.base (V ⊗ W) :=
  ⟨(congrArg (fun z => X.act (W ⊗ V) (V ⊗ W) z _)
      (structureMap_infty W V X x)).trans (X.act_base _ _ _),
   (congrArg (fun z => X.act (W ⊗ V) (V ⊗ W) z _)
      (structureMap_base W V X w)).trans (X.act_base _ _ _)⟩

open CategoryTheory.PermutationCategory in
/-- In coordinates: at `V = ℝᵐ`, `W = ℝⁿ`, followed by `ℝᵐ ⊕ ℝⁿ ≅ ℝ^{m+n}`, the structure map is
that of the coordinatized spectrum (the block swap after the action `σ` on the last coordinates).
-/
theorem blockStructureMap_eq (X : CoordinateFreeOrthogonalSpectrum.{0}) (m n : ℕ) (v : Fin m → ℝ)
    (x : X.X (euclid n)) :
    OrthogonalSpectrum.blockStructureMap (toOrthogonalSpectrumObj X) m n (m + n) rfl
        (v : OnePoint (Fin m → ℝ)) x =
      X.act (euclid m ⊗ euclid n) (euclid (m + n))
        (structureMap (euclid m) (euclid n) X
          (((WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m)) : OnePoint _), x))
        (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map
          (show euclid m ⊗ euclid n ⟶ euclid (m + n) from finAddIsometry m n)) := by
  have hswap : ∀ (a : Fin n → ℝ) (b : Fin m → ℝ),
      ((OrthogonalSpectrum.blockSwap m n (m + n) rfl :
        Matrix.orthogonalGroup (Fin (m + n)) ℝ) : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *ᵥ
        blockVec (show n + m = m + n by omega) a b = Fin.append b a := by
    intro a b
    change Equiv.Perm.permMatrix ℝ _ *ᵥ _ = _
    rw [Matrix.permMatrix_mulVec]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [blockVec, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd, Fin.cast_cast]
  have hadd : ∀ (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)),
      WithLp.ofLp (finAddIsometry m n (WithLp.toLp 2 (a, b))) =
        Fin.append (WithLp.ofLp a) (WithLp.ofLp b) := by
    intro a b
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [finAddIsometry, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  refine ((X.act_comp (euclid n) (euclid (m + n)) (euclid (m + n)) x
    (structurePt _ _) (matrixPt _)).trans ?_).trans
    (X.act_comp (euclid n) (euclid m ⊗ euclid n) (euclid (m + n)) x
      (secondSummandMap (euclid m) (euclid n) _) _).symm
  refine congrArg (fun z => X.act (euclid n) (euclid (m + n)) x z)
    (congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun y => ?_) ?_)))
  · apply WithLp.ofLp_injective
    change WithLp.ofLp (orthogonalIsometry _ _ (inclCLM _ y)) =
      WithLp.ofLp (finAddIsometry m n (WithLp.toLp 2 (0, y)))
    rw [orthogonalIsometry_apply, inclCLM_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, hswap, hadd]
    rfl
  · apply WithLp.ofLp_injective
    change WithLp.ofLp (orthogonalIsometry _ _ (WithLp.toLp 2 (blockVec _ 0 v)) + 0) =
      WithLp.ofLp (finAddIsometry m n (WithLp.toLp 2 (WithLp.toLp 2 v, 0)) + 0)
    rw [add_zero, add_zero, orthogonalIsometry_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, hswap,
      hadd]
    rfl

end CoordinateFreeOrthogonalSpectrum.StructureMapSanity

end
