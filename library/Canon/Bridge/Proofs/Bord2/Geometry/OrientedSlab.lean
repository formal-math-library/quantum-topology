/-
Moore bordisms of signed points as oriented collared bordisms.
-/
import Canon.Bordism.Basic
import Canon.Bridge.Proofs.Bord2.Geometry.Slab
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Oriented slabs

For signs in `ℤˣ` the slab of a Moore bordism is oriented by the signs of the curve: it is then an
oriented bordism from the signed points of the source to those of the target.

## Main definitions

* `Bridge.Bord2.orientedPoints X`: signed points as a closed oriented manifold of dimension `0`.
* `Bridge.Bord2.slabOrientation M`, `Bridge.Bord2.orientedSlab M`: the oriented slab.
-/

open Set Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold

variable {X Y : BordismPoints ℤˣ} {M : MooreBordism X Y}

/-- A set of points with signs `±1` as a closed oriented manifold of dimension `0`. -/
@[reducible]
def orientedPoints (X : BordismPoints ℤˣ) : BordismB.ClosedOrientedManifold 0 where
  carrier := X.toSubmanifold.Space
  topologicalSpace := inferInstance
  t2Space := inferInstance
  compactSpace := isCompact_iff_compactSpace.1 X.isCompact
  chartedSpace := inferInstance
  isManifold := inferInstance
  orientation := Manifold.Orientation.ofOther X.toSubmanifold.orientation

/-- The map of a slab into the normalised curve is smooth. -/
theorem contMDiff_slabPoint : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ (slabPoint (M := M)) :=
  (normalise M).toSubmanifold.contMDiff_of_incl isSmoothDomain_slabVal.contMDiff

/-- The map of a slab into the normalised curve is a local isomorphism on tangent spaces. -/
theorem bijective_mfderiv_slabPoint (z : Slab M) :
    Function.Bijective (mfderiv (𝓡∂ 1) (𝓡 1) (slabPoint (M := M)) z) :=
  bijective_mfderiv_of_incl ((contMDiff_slabPoint z).mdifferentiableAt (by simp))
    finrank_euclideanSpace_fin (DomainChart.injective_mfderiv_val (exists_slabChart M) z)

/-- The orientation of a slab by the signs of the curve. -/
def slabOrientation (M : MooreBordism X Y) : Manifold.Orientation (𝓡∂ 1) (Slab M) :=
  (Manifold.Orientation.ofOther (normalise M).toSubmanifold.orientation).comap slabPoint
    (contMDiff_slabPoint.of_le (by simp)) bijective_mfderiv_slabPoint

/-- A map into a slab preserves orientations as soon as its composite into the curve does. -/
theorem preservesAt_slab {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Q : Type} [TopologicalSpace Q]
    [ChartedSpace H Q] [IsManifold I 1 Q] {o : Manifold.Orientation I Q} {f : Q → Slab M} {q : Q}
    (hf : MDifferentiableAt I (𝓡∂ 1) f q)
    (h : o.PreservesAt (Manifold.Orientation.ofOther (normalise M).toSubmanifold.orientation)
      (slabPoint ∘ f) q) :
    o.PreservesAt (slabOrientation M) f q :=
  Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_comap _ _ (contMDiff_slabPoint.of_le (by simp)) bijective_mfderiv_slabPoint (f q))
    h ((contMDiff_slabPoint _).mdifferentiableAt (by simp)) hf

/-- The collar of the source preserves orientations. -/
theorem preserves_slabInCollar (M : MooreBordism X Y) :
    (BordismB.halfLine.prod (orientedPoints X).orientation).Preserves (slabOrientation M)
      (slabInCollar M) := fun p => by
  have hs := (isCollarProfile_slab M).mem _ (halfLineCoord_nonneg p.1)
  refine preservesAt_slab (((slabInCollar_spec M).1.contMDiff p).mdifferentiableAt (by simp))
    (preservesAt_collar (g := slabPoint ∘ slabInCollar M) (Homeomorph.refl _) contDiff_id
      (isCollarProfile_slab M) X.toSubmanifold.contMDiff_incl (fun _ => rfl) p
      finrank_euclideanSpace_fin (EuclideanSpace.basisFun (Fin 0) ℝ)
      (X.toSubmanifold.isPositiveFrame_orientation p.2) ?_)
  have hsign := ((agreeOn_slab_left M (slabProfile M (halfLineCoord p.1),
    X.toSubmanifold.incl p.2) ⟨hs.2, trivial⟩).2 _ _).2
      (X.toSubmanifold.hasSign_cylinderFrame (X.toSubmanifold.hasSign_stdFrame p.2) _)
  rw [show ⇑(Homeomorph.refl (ℝ × BordismAmbient)) = id from rfl, fderiv_id]
  exact hsign

/-- Reflecting a cylinder frame in the line reverses its sign. -/
theorem hasSign_reflect {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ε : Type*}
    [InvolutiveNeg ε] {d : ℕ} (P : SignedSubmanifold ε (d + 1) (ℝ × V)) {q : ℝ × V}
    {v : Fin d → V} {a : ε} (h : P.HasSign q (cylinderFrame v) a) (t : ℝ) (x : V) :
    P.HasSign q (fun i => fderiv ℝ (reflectLine V) (t, x) (cylinderFrame v i)) (-a) := by
  have hfd : HasFDerivAt (reflectLine V)
      ((-ContinuousLinearMap.fst ℝ ℝ V).prod (ContinuousLinearMap.snd ℝ ℝ V)) (t, x) :=
    ((hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd)
  set A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal (Fin.cons (-1) 1)
  have hA : A.det < 0 := by simp [A, Fin.prod_univ_succ]
  have he : (fun i => fderiv ℝ (reflectLine V) (t, x) (cylinderFrame v i)) =
      frameComb A (cylinderFrame v) := by
    rw [hfd.fderiv]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [A, frameComb, cylinderFrame, Matrix.diagonal_apply, ite_smul]
  rw [he]
  exact P.hasSign_of_det_neg h hA

/-- The collar of the target reverses orientations. -/
theorem reverses_slabOutCollar (M : MooreBordism X Y) :
    (BordismB.halfLine.prod (orientedPoints Y).orientation).Reverses (slabOrientation M)
      (slabOutCollar M) := by
  rw [← Manifold.Orientation.neg_preserves_iff, ← Manifold.Orientation.prod_neg]
  intro p
  have hs := (isCollarProfile_slab M).mem _ (halfLineCoord_nonneg p.1)
  refine preservesAt_slab (((slabOutCollar_spec M).1.contMDiff p).mdifferentiableAt (by simp))
    (preservesAt_collar (g := slabPoint ∘ slabOutCollar M) (reflectLine _) (contDiff_reflectLine _)
      (isCollarProfile_slab M) Y.toSubmanifold.contMDiff_incl (fun _ => rfl) p
      finrank_euclideanSpace_fin (EuclideanSpace.basisFun (Fin 0) ℝ)
      (s := -Y.toSubmanifold.frameSign p.2) ?_ ?_)
  · have h := Y.toSubmanifold.isPositiveFrame_orientation p.2
    rcases Int.units_eq_one_or (Y.toSubmanifold.frameSign p.2) with hf | hf <;> rw [hf] at h ⊢
    · rw [orientationOfSign, if_pos rfl] at h
      rw [orientationOfSign, if_neg (by decide)]
      have e : ∀ o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))), -(-o) = o := fun o => neg_neg o
      exact (congrArg (fun o => IsPositiveFrame o (fun i => EuclideanSpace.basisFun (Fin 0) ℝ
        (Fin.cast finrank_euclideanSpace_fin i))) (e _)).mpr h
    · rw [orientationOfSign, if_neg (by decide)] at h
      rw [orientationOfSign, if_pos (neg_neg (1 : ℤˣ))]
      exact h
  · refine hasSign_reflect _ ?_ _ _
    exact ((agreeOn_slab_right M (1 - slabProfile M (halfLineCoord p.1),
      Y.toSubmanifold.incl p.2) ⟨show 1 - slabWidth M < 1 - slabProfile M _ by linarith [hs.2],
        trivial⟩).2 _ _).2
      (Y.toSubmanifold.hasSign_cylinderFrame (Y.toSubmanifold.hasSign_stdFrame p.2) _)

/-- A Moore bordism of signed points as an oriented bordism. -/
def orientedSlab (M : MooreBordism X Y) : BordismB (orientedPoints X) (orientedPoints Y) where
  carrier := Slab M
  chartedSpace := inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Slab M))
  isManifold := inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Slab M))
  orientation := slabOrientation M
  inCollar := slabInCollar M
  outCollar := slabOutCollar M
  isLocalDiffeomorph_inCollar := (slabInCollar_spec M).1
  injective_inCollar := (slabInCollar_spec M).2.1
  preserves_inCollar := preserves_slabInCollar M
  isLocalDiffeomorph_outCollar := (slabOutCollar_spec M).1
  injective_outCollar := (slabOutCollar_spec M).2.1
  reverses_outCollar := reverses_slabOutCollar M
  disjoint_range := (slab M).disjoint_range
  boundary_eq := by
    show (𝓡∂ 1).boundary (Slab M) = _
    exact boundary_slab M

end Bridge.Bord2
