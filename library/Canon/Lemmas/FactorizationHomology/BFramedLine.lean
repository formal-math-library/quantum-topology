import Canon.Lemmas.FactorizationHomology.BFramedUnion
import Canon.Lemmas.Manifold.EuclideanEmbeddings

/-!
# Euclidean spaces with tangential structures

For a space `B` and the trivial bundle of rank `n` on it:

* `FactorizationHomology.BFrMfld.line f A`: `ℝ^n` with the map `f` to `B` and the constant
  isomorphism `A`.
* `FactorizationHomology.BFrMfld.translateHom`, `linearIso`, `halfLineHom`, `constHom`:
  translations, linear changes of framing, the embeddings onto half lines with their homotopies
  of framings, and morphisms that only move the map to `B`.
* `FactorizationHomology.BFrMfld.ofEmbedding`: the framing of an open piece of `ℝ^n`.
-/

open CategoryTheory Bundle Manifold Topology Set
open scoped ContDiff NNReal

noncomputable section

namespace FactorizationHomology.BFrMfld

variable {n : ℕ} {B : Type} [TopologicalSpace B]

/-- The coordinates of a tangent vector of a Euclidean space depend continuously on it. -/
theorem continuous_tangent_snd :
    Continuous fun v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) =>
      (v.2 : EuclideanSpace ℝ (Fin n)) :=
  ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).continuous).snd

/-- A pair of a point of `B` and a vector, as a point of the trivial bundle. -/
theorem continuous_trivial_mk {X : Type*} [TopologicalSpace X] {b : X → B}
    {w : X → EuclideanSpace ℝ (Fin n)} (hb : Continuous b) (hw : Continuous w) :
    Continuous fun x => (⟨b x, w x⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))) :=
  (Bundle.Trivial.homeomorphProd B (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hb.prodMk hw)

/-- `ℝ^n` with the map `f` to `B` and the constant family of isomorphisms `A`. -/
@[reducible] def line (f : C(EuclideanSpace ℝ (Fin n), B))
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    BFrMfld n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))) where
  toSmoothMfld := SmoothMfld.euclidean n
  framing := framingOfLift (SmoothMfld.euclidean n) f (fun _ => A)
    (continuous_trivial_mk (f.continuous.comp (FiberBundle.continuous_proj _ _))
      (A.continuous.comp continuous_tangent_snd))

/-- The bundle map of `ℝ^n` with a constant family of isomorphisms. -/
theorem lift_line (f : C(EuclideanSpace ℝ (Fin n), B))
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    (line f A).lift v = ⟨f v.proj, A v.2⟩ :=
  rfl

/-- A point of `B` with a frame, as a framing of `ℝ^n`. -/
@[reducible] def pointLine (b : B) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    BFrMfld n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))) :=
  line (ContinuousMap.const _ b) A

/-- A translation keeps a constant framing. -/
def translateHom (b : B) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) : pointLine b A ⟶ pointLine b A :=
  strictHom (SmoothMfld.translation c) fun v => by
    change (pointLine b A).lift (tangentMap _ _ (fun x => x + c) v) = _
    rw [SmoothMfld.tangentMap_eq_fderiv, lift_line, lift_line, fderiv_add_const, fderiv_fun_id]
    rfl

/-- The tangent map of a translation. -/
theorem tangent_translation (c : EuclideanSpace ℝ (Fin n))
    (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    tangent (SmoothMfld.translation c) v = ⟨v.proj + c, v.2⟩ := by
  change tangentMap _ _ (fun x => x + c) v = _
  rw [SmoothMfld.tangentMap_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  rfl

/-- The translations form a continuous family of morphisms. -/
theorem continuous_translateHom (b : B)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (translateHom b A) := by
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ (continuous_const.prodMk continuous_const))
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Continuous fun q : EuclideanSpace ℝ (Fin n) ×
      TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).symm
          (q.2.proj + q.1, q.2.2) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((((FiberBundle.continuous_proj _ _).comp continuous_snd).add continuous_fst).prodMk
        (continuous_tangent_snd.comp continuous_snd))
  exact h.congr fun q => (tangent_translation q.1 q.2).symm

/-- A linear change of coordinates is a morphism between the framings that correspond. -/
def linearHom (b : B) (A R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    pointLine b (R.trans A) ⟶ pointLine b A :=
  strictHom (SmoothMfld.linearHom R) fun v => by
    change (pointLine b A).lift (tangentMap _ _ R v) = _
    rw [SmoothMfld.tangentMap_eq_fderiv, lift_line, lift_line, ContinuousLinearEquiv.fderiv]
    rfl

/-- A morphism between framings that differ by a path in `B`. -/
def constHom (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) {b b' : B}
    (γ : Path b b') : pointLine b A ⟶ pointLine b' A :=
  Hom.mk
    (emb := 𝟙 _)
    (length := ContinuousMap.const _ 1)
    (path := ⟨fun p => ⟨γ.extend (p.1 : ℝ), A p.2.2⟩, continuous_trivial_mk
      (γ.continuous_extend.comp (NNReal.continuous_coe.comp continuous_fst))
      (A.continuous.comp (continuous_tangent_snd.comp continuous_snd))⟩)
    (isFibrewiseIso := fun t _ => ⟨γ.extend (t : ℝ), A, fun _ => rfl⟩)
    (path_zero := fun v => by
      change (⟨γ.extend ((0 : ℝ≥0) : ℝ), A v.2⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))) = _
      rw [NNReal.coe_zero, γ.extend_zero]
      rfl)
    (path_of_le := fun t v ht => by
      rw [tangent_id]
      change (⟨γ.extend (t : ℝ), A v.2⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))) = _
      rw [γ.extend_of_one_le (show (1 : ℝ) ≤ t by exact_mod_cast ht)]
      rfl)

/-- The matrices along the homotopy of framings of an embedding onto a half line. -/
def halfLineScale (σ : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (min (t : ℝ) 1 * (σ * x 0))

/-- The embedding of the line onto a half line, with the linear homotopy of its logarithmic
derivative to zero. -/
def halfLineHom (b : B) (σ : ℝ) (hσ : σ * σ = 1) :
    pointLine b (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))) ⟶
      pointLine b (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))) :=
  Hom.mk
    (emb := SmoothMfld.halfLine σ hσ)
    (length := ContinuousMap.const _ 1)
    (path := ⟨fun p => ⟨b, halfLineScale σ p.1 p.2.proj • (show EuclideanSpace ℝ (Fin 1) from p.2.2)⟩,
      continuous_trivial_mk continuous_const <| Continuous.smul
        (Real.continuous_exp.comp ((((NNReal.continuous_coe.comp continuous_fst).min
          continuous_const)).mul (continuous_const.mul ((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
            ((FiberBundle.continuous_proj _ _).comp continuous_snd)))))
        (continuous_tangent_snd.comp continuous_snd)⟩)
    (isFibrewiseIso := fun t x => ⟨b,
      ContinuousLinearEquiv.smulLeft
        (Units.mk0 (halfLineScale σ t x) (Real.exp_pos _).ne'), fun _ => rfl⟩)
    (path_zero := fun v => by
      refine congrArg (TotalSpace.mk b) ?_
      change halfLineScale σ 0 v.proj • (show EuclideanSpace ℝ (Fin 1) from v.2) = v.2
      simp only [halfLineScale, NNReal.coe_zero, min_eq_left zero_le_one, zero_mul, Real.exp_zero]
      exact one_smul ℝ _)
    (path_of_le := fun t v ht => by
      have h1 : (1 : ℝ) ≤ t := by exact_mod_cast (ht : (1 : ℝ≥0) ≤ t)
      change _ = (pointLine b _).lift (tangentMap _ _ (SmoothMfld.halfLineFun σ) v)
      rw [SmoothMfld.tangentMap_eq_fderiv, lift_line]
      refine congrArg (TotalSpace.mk b) ?_
      refine Eq.trans ?_ (SmoothMfld.fderiv_halfLineFun hσ v.proj v.2).symm
      change Real.exp (min (t : ℝ) 1 * (σ * v.proj 0)) • _ = _
      rw [min_eq_right h1, one_mul])

/-- A manifold with an embedding in `ℝ^n` and the pullback of the standard framing. -/
@[reducible] def ofEmbedding (b : B) {M : SmoothMfld n} (j : M ⟶ SmoothMfld.euclidean n) :
    BFrMfld n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))) where
  toSmoothMfld := M
  framing := framingOfLift M (ContinuousMap.const _ b)
    (fun x => j.2.2.mfderivToContinuousLinearEquiv (by simp) x)
    ((continuous_trivial_mk continuous_const
      (continuous_tangent_snd.comp (tangent j).continuous)).congr fun v =>
        congrArg (TotalSpace.mk b)
          (DFunLike.congr_fun (j.2.2.mfderivToContinuousLinearEquiv_coe (by simp) v.proj) v.2).symm)

/-- The inclusion of the punctured space. -/
def puncturedHom (n : ℕ) : SmoothMfld.punctured n ⟶ SmoothMfld.euclidean n :=
  SmoothMfld.homMk Subtype.val (SmoothMfld.puncturedOpens n).2.isOpenEmbedding_subtypeVal
    (isLocalDiffeomorph_opens_val (SmoothMfld.puncturedOpens n))

/-- The punctured space with the framing of `ℝ^n`. -/
@[reducible] def puncturedLine (b : B) (n : ℕ) :
    BFrMfld n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))) :=
  ofEmbedding b (puncturedHom n)

end FactorizationHomology.BFrMfld
