import Canon.Lemmas.ClassicalLanglands.DetCohomology.NormBasis
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.TwistBaseChange
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.ChartInclusion
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The ratio of the twists of `E ⊗ L`, `L` and `det E ⊗ L`

Three inclusions of two-term complexes have cokernels free over an algebra `B`, finite free over
the base, of ranks `r`, `1`, `1`. The product of the scalars of the first two twists is a multiple
of the `r`-th power of the second times the third. Changes of the three frames with
`det G * det g = det g ^ r * det h` leave the multiplier unchanged, as does a change of the basis
of `B`; this is the Weil pairing relation for a twist by a divisor.

## Main statements

* `DetCohomology.Weil.ratio_eq_of_compatible`, `DetCohomology.Weil.ratio_mul`,
  `DetCohomology.Weil.ratio_change`.
-/

open Module Matrix

universe u v w

namespace DetCohomology.Weil

variable {R : Type u} [CommRing R] {B : Type w} [CommRing B] [Algebra R B]

section FrameBasis

variable {T : Type*} [AddCommGroup T] [Module R T] {d n : ℕ}

/-- The basis over the base given by a basis of `B` and a frame over `B`. -/
noncomputable def frameBasis (b : Basis (Fin d) R B) (Φ : (Fin n → B) ≃ₗ[R] T) :
    Basis (Fin (d * n)) R T :=
  ((b.smulTower (Pi.basisFun B (Fin n))).map Φ).reindex finProdFinEquiv

theorem frameBasis_apply (b : Basis (Fin d) R B) (Φ : (Fin n → B) ≃ₗ[R] T) (i : Fin d × Fin n) :
    frameBasis b Φ (finProdFinEquiv i) = Φ (Pi.single i.2 (b i.1)) := by
  simp [frameBasis, Basis.smulTower_apply, ← Pi.single_smul']

theorem frameBasis_trans {T' : Type*} [AddCommGroup T'] [Module R T'] (b : Basis (Fin d) R B)
    (Φ : (Fin n → B) ≃ₗ[R] T) (e : T ≃ₗ[R] T') :
    frameBasis b (Φ.trans e) = (frameBasis b Φ).map e := by
  ext i
  simp [frameBasis]

/-- The determinant of a change of frame and of the basis of `B`. -/
theorem det_frameBasis (b b' : Basis (Fin d) R B) (Φ Φ' : (Fin n → B) ≃ₗ[R] T)
    (G : Matrix (Fin n) (Fin n) B) (h : ∀ c, Φ' c = Φ (G *ᵥ c)) :
    (frameBasis b Φ).det (frameBasis b' Φ') = Algebra.norm R G.det * b.det b' ^ n := by
  classical
  have : Module.Free R B := .of_basis b
  set e := Pi.basisFun B (Fin n)
  have hf : ⇑(b'.smulTower e |>.map Φ') = Φ ∘ ((toLin' G).restrictScalars R) ∘ b'.smulTower e := by
    funext x
    simp [h, Matrix.mulVec_smul]
  rw [frameBasis, frameBasis, Basis.det_reindex, Basis.coe_reindex,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Basis.det_map, hf,
    ← Function.comp_assoc (Φ.symm : T → Fin n → B)]
  rw [show (Φ.symm ∘ Φ : (Fin n → B) → Fin n → B) = id from funext Φ.symm_apply_apply,
    Function.id_comp, Basis.det_comp, Basis.det_smulTower_smulTower_left,
    LinearMap.det_restrictScalars, LinearMap.det_toLin', Fintype.card_fin]

end FrameBasis

variable {TE TL TK : Type*} [AddCommGroup TE] [AddCommGroup TL] [AddCommGroup TK] [Module R TE]
  [Module R TL] [Module R TK] {r d : ℕ}

/-- Frames over `B` of the three cokernels. -/
structure Frames (R : Type u) [CommRing R] (B : Type w) [CommRing B] [Algebra R B]
    (TE TL TK : Type*) [AddCommGroup TE] [AddCommGroup TL] [AddCommGroup TK] [Module R TE]
    [Module R TL] [Module R TK] (r : ℕ) where
  /-- The frame of the cokernel of `E ⊗ L`. -/
  E : (Fin r → B) ≃ₗ[R] TE
  /-- The frame of the cokernel of `L`. -/
  L : (Fin 1 → B) ≃ₗ[R] TL
  /-- The frame of the cokernel of `det E ⊗ L`. -/
  K : (Fin 1 → B) ≃ₗ[R] TK

/-- The second frames differ from the first by changes whose determinants satisfy the relation of
a change of a frame of `E` and of one of the twist. -/
def Frames.Compatible (F F' : Frames R B TE TL TK r) : Prop :=
  ∃ (G : Matrix (Fin r) (Fin r) B) (g h : Matrix (Fin 1) (Fin 1) B),
    (∀ c, F'.E c = F.E (G *ᵥ c)) ∧ (∀ c, F'.L c = F.L (g *ᵥ c)) ∧
    (∀ c, F'.K c = F.K (h *ᵥ c)) ∧ G.det * g.det = g.det ^ r * h.det

variable {E₀ E₁ E₀' E₁' L₀ L₁ L₀' L₁' K₀ K₁ K₀' K₁' : Type v}
  [AddCommGroup E₀] [AddCommGroup E₁] [AddCommGroup E₀'] [AddCommGroup E₁']
  [AddCommGroup L₀] [AddCommGroup L₁] [AddCommGroup L₀'] [AddCommGroup L₁']
  [AddCommGroup K₀] [AddCommGroup K₁] [AddCommGroup K₀'] [AddCommGroup K₁']
  [Module R E₀] [Module R E₁] [Module R E₀'] [Module R E₁']
  [Module R L₀] [Module R L₁] [Module R L₀'] [Module R L₁']
  [Module R K₀] [Module R K₁] [Module R K₀'] [Module R K₁']
  {dE : E₀ →ₗ[R] E₁} {dE' : E₀' →ₗ[R] E₁'} {dL : L₀ →ₗ[R] L₁} {dL' : L₀' →ₗ[R] L₁'}
  {dK : K₀ →ₗ[R] K₁} {dK' : K₀' →ₗ[R] K₁'}
  {IE : Inclusion dE dE'} {IL : Inclusion dL dL'} {IK : Inclusion dK dK'}

/-- Resolutions of the sources and targets of the three inclusions. -/
structure Resolutions (dE : E₀ →ₗ[R] E₁) (dE' : E₀' →ₗ[R] E₁') (dL : L₀ →ₗ[R] L₁)
    (dL' : L₀' →ₗ[R] L₁') (dK : K₀ →ₗ[R] K₁) (dK' : K₀' →ₗ[R] K₁') where
  /-- The source for `E ⊗ L`. -/
  aE : Res dE
  /-- The target for `E ⊗ L`. -/
  bE : Res dE'
  /-- The source for `L`. -/
  aL : Res dL
  /-- The target for `L`. -/
  bL : Res dL'
  /-- The source for `det E ⊗ L`. -/
  aK : Res dK
  /-- The target for `det E ⊗ L`. -/
  bK : Res dK'

variable (PE : IE.Classes TE) (PL : IL.Classes TL) (PK : IK.Classes TK)

/-- The ratio of the scalar of `E ⊗ L` times that of `L` to the `r`-th power of that of `L` times
that of `det E ⊗ L`. -/
noncomputable def ratio (A : Resolutions dE dE' dL dL' dK dK') (b : Basis (Fin d) R B)
    (F : Frames R B TE TL TK r) : R :=
  PE.twistScalar A.aE A.bE (frameBasis b F.E) * PL.twistScalar A.aL A.bL (frameBasis b F.L) *
    Ring.inverse (PL.twistScalar A.aL A.bL (frameBasis b F.L) ^ r *
      PK.twistScalar A.aK A.bK (frameBasis b F.K))

variable (A A' : Resolutions dE dE' dL dL' dK dK') (b : Basis (Fin d) R B)
  (F : Frames R B TE TL TK r)

theorem isUnit_ratio : IsUnit (ratio PE PL PK A b F) :=
  ((PE.isUnit_twistScalar _ _ _).mul (PL.isUnit_twistScalar _ _ _)).mul
    (((PL.isUnit_twistScalar _ _ _).pow _).mul (PK.isUnit_twistScalar _ _ _)).ringInverse

theorem ratio_mul :
    ratio PE PL PK A b F * (PL.twistScalar A.aL A.bL (frameBasis b F.L) ^ r *
      PK.twistScalar A.aK A.bK (frameBasis b F.K)) =
    PE.twistScalar A.aE A.bE (frameBasis b F.E) * PL.twistScalar A.aL A.bL (frameBasis b F.L) := by
  rw [ratio, mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _
    (((PL.isUnit_twistScalar _ _ _).pow _).mul (PK.isUnit_twistScalar _ _ _)), mul_one]

/-- The ratio is the only scalar with this property. -/
theorem eq_ratio {ρ : R}
    (h : PE.twistScalar A.aE A.bE (frameBasis b F.E) * PL.twistScalar A.aL A.bL (frameBasis b F.L) =
      ρ * (PL.twistScalar A.aL A.bL (frameBasis b F.L) ^ r *
        PK.twistScalar A.aK A.bK (frameBasis b F.K))) :
    ρ = ratio PE PL PK A b F :=
  (((PL.isUnit_twistScalar _ _ _).pow _).mul (PK.isUnit_twistScalar _ _ _)).mul_right_cancel
    (h.symm.trans (ratio_mul PE PL PK A b F).symm)

/-- The ratio depends neither on the basis of `B` nor on the frame in its class. -/
theorem ratio_eq_of_compatible (b' : Basis (Fin d) R B) (F' : Frames R B TE TL TK r)
    (hF : F.Compatible F') : ratio PE PL PK A b' F' = ratio PE PL PK A b F := by
  obtain ⟨G, g, h, hG, hg, hh, hrel⟩ := hF
  refine (eq_ratio PE PL PK A b' F' ?_).symm
  have hrel' := congrArg (Algebra.norm R) hrel
  rw [map_mul, map_mul, map_pow] at hrel'
  rw [PE.twistScalar_change A.aE A.aE A.bE A.bE (frameBasis b' F'.E) (frameBasis b F.E),
    PL.twistScalar_change A.aL A.aL A.bL A.bL (frameBasis b' F'.L) (frameBasis b F.L),
    PK.twistScalar_change A.aK A.aK A.bK A.bK (frameBasis b' F'.K) (frameBasis b F.K)]
  simp only [transition_self, one_mul, mul_one, det_frameBasis b b' _ _ G hG,
    det_frameBasis b b' _ _ g hg, det_frameBasis b b' _ _ h hh, pow_one, mul_pow]
  linear_combination (b.det b' ^ (r + 1) * PE.twistScalar A.aE A.bE (frameBasis b F.E) *
      PL.twistScalar A.aL A.bL (frameBasis b F.L)) * hrel' -
    (Algebra.norm R g.det ^ r * Algebra.norm R h.det * b.det b' ^ (r + 1)) *
      ratio_mul PE PL PK A b F

/-- A change of the resolutions changes the ratio by the transition scalars. -/
theorem ratio_change :
    ratio PE PL PK A b F * ((transition A.aL A'.aL * transition A'.bL A.bL) ^ r *
        (transition A.aK A'.aK * transition A'.bK A.bK)) =
      ratio PE PL PK A' b F * ((transition A.aE A'.aE * transition A'.bE A.bE) *
        (transition A.aL A'.aL * transition A'.bL A.bL)) := by
  have h := ratio_mul PE PL PK A b F
  rw [PE.twistScalar_change A.aE A'.aE A.bE A'.bE (frameBasis b F.E) (frameBasis b F.E),
    PL.twistScalar_change A.aL A'.aL A.bL A'.bL (frameBasis b F.L) (frameBasis b F.L),
    PK.twistScalar_change A.aK A'.aK A.bK A'.bK (frameBasis b F.K) (frameBasis b F.K)] at h
  simp only [Basis.det_self, mul_one, mul_pow] at h
  refine (((PL.isUnit_twistScalar A'.aL A'.bL (frameBasis b F.L)).pow r).mul
    (PK.isUnit_twistScalar A'.aK A'.bK (frameBasis b F.K))).mul_left_cancel ?_
  rw [mul_pow]
  linear_combination h - (transition A.aE A'.aE * transition A'.bE A.bE *
    (transition A.aL A'.aL * transition A'.bL A.bL)) * ratio_mul PE PL PK A' b F

/-- Isomorphic cokernels and carried frames give the same ratio. -/
theorem ratio_map {TE' TL' TK' : Type*} [AddCommGroup TE'] [AddCommGroup TL'] [AddCommGroup TK']
    [Module R TE'] [Module R TL'] [Module R TK'] (eE : TE ≃ₗ[R] TE') (eL : TL ≃ₗ[R] TL')
    (eK : TK ≃ₗ[R] TK') :
    ratio (PE.map eE) (PL.map eL) (PK.map eK) A b
        ⟨F.E.trans eE, F.L.trans eL, F.K.trans eK⟩ = ratio PE PL PK A b F := by
  simp only [ratio, frameBasis_trans, Inclusion.Classes.twistScalar_map]

end DetCohomology.Weil
