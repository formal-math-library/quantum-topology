import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge

namespace BridgeSanity

open CategoryTheory MonoidalCategory OrthogonalEmbeddingSpace CoordinateFreeOrthogonalSpectrum
open scoped OnePoint Matrix

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ

/-- The coordinate-free semifree spectrum `F = O(ℝ, −)` of the trivial group on `V = ℝ¹`
(the isometry form of the trivial representation `1 : Unit →* O(1)`).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
noncomputable abbrev F : CoordinateFreeOrthogonalSpectrum.{0} :=
  semifreeLevelSpectrum (V := euclid 1) (isometryForm (1 : Unit →* O(1)))

/-- The generator `[Id] ∈ F(ℝ¹)`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
noncomputable abbrev u : (toOrthogonalSpectrum.obj F).X 1 :=
  SemifreeLevel.unit (isometryForm (1 : Unit →* O(1)))

/-- Over the trivial group the quotient map `O(ℝ, W) → O(ℝ, W)/e` of the levels of `F`
is injective.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem F_mk_injective {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin 1)) W}
    (h : (Quot.mk _ x : SemifreeLevel W (isometryForm (1 : Unit →* O(1)))) = Quot.mk _ y) :
    x = y := by
  have hp : ∀ (g : Unit) (z : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin 1)) W),
      precomp (isometryForm (1 : Unit →* O(1)) g) z = z := fun g z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun v => ?_)
        rfl))
      change p.1.1 (isometryForm (1 : Unit →* O(1)) g v) = p.1.1 v
      rw [isometryForm, MonoidHom.comp_apply, MonoidHom.one_apply, map_one]
      rfl
  exact congrArg (Quot.lift (r := orbitRel W (isometryForm (1 : Unit →* O(1)))) _root_.id
    (fun z _ ⟨g, hg⟩ => hg ▸ (hp g z).symm)) h

/-- `orthogonalIsometry`, computed: `−1 ∈ O(1)` is `x ↦ −x`; at `x = 2`, the value `−2` (a reading
that forgets the matrix, or takes its transpose-inverse wrongly signed, fails).
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem orthogonalIsometry_neg :
    orthogonalIsometry 1 (-1) (WithLp.toLp 2 ![2]) = WithLp.toLp 2 ![-2] := by
  rw [orthogonalIsometry_apply]
  congr 1
  funext i
  fin_cases i
  simp [Unitary.coe_neg, Matrix.neg_mulVec]

/-- `isometryForm`, computed: for `ρ = id : O(1) →* O(1)` the isometry form sends `−1` to the
isometry `−Id` of `ℝ¹`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem isometryForm_sign :
    isometryForm (MonoidHom.id O(1)) (-1) = LinearIsometryEquiv.neg ℝ := by
  refine LinearIsometryEquiv.ext fun x => ?_
  change orthogonalIsometry 1 (-1) x = -x
  rw [orthogonalIsometry_apply]
  refine PiLp.ext fun i => ?_
  simp [Unitary.coe_neg, Matrix.neg_mulVec]

/-- `matrixPt`, computed: `(−1, 0) ≠ (Id, 0)` in `O(ℝ¹, ℝ¹)` (a reading that sends every matrix to
the identity fails).
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem matrixPt_neg_ne_id : matrixPt (-1 : O(1)) ≠ OrthogonalEmbeddingSpace.id _ := fun h => by
  have h1 := congrArg (fun q : OrthogonalComplementBundle (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1)) => q.1.1 (WithLp.toLp 2 ![2]) 0) (OnePoint.coe_injective h)
  change orthogonalIsometry 1 (-1) (WithLp.toLp 2 ![2]) 0 = 2 at h1
  rw [orthogonalIsometry_neg] at h1
  norm_num at h1

/-- `blockVec`, computed: `(5, (6, 7)) = (5, 6, 7)` in `ℝ³`.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem blockVec_value : blockVec (show 1 + 2 = 3 from rfl) ![5] ![6, 7] = ![5, 6, 7] := by
  funext j
  fin_cases j <;> simp [blockVec_apply]

/-- `inclCLM`, computed: `ι(2) = (2, 0)` in `ℝ²` (the first summand, not the second).
See more: Schwede, Global homotopy theory, Definition 3.1.3, (3.1.5) (pdf p. 247).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem inclCLM_value :
    inclCLM (show 1 + 1 = 2 from rfl) (WithLp.toLp 2 ![2]) = WithLp.toLp 2 ![2, 0] := by
  rw [inclCLM_apply]
  congr 1
  funext j
  fin_cases j <;> simp [blockVec_apply]

/-- `structureBundlePt`, computed: the vector of `(ι, (0, 3)) ∈ ξ(ℝ, ℝ²)` is `(0, 3)` (the
opposite structure map `σ^op`: `v` in the last coordinates).
See more: Schwede, Global homotopy theory, Definition 3.1.3, (3.1.5) (pdf p. 247).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem structureBundlePt_value :
    (structureBundlePt (n := 1) (show 1 + 1 = 2 from rfl) ![3]).1.2 = WithLp.toLp 2 ![0, 3] := by
  change WithLp.toLp 2 (blockVec _ 0 ![3]) = _
  congr 1
  funext j
  fin_cases j <;> simp [blockVec_apply]

/-- `structurePt`, computed: `v ↦ (ι, (0, v))` separates `3` and `4` and misses `∞` at finite
points (a reading that forgets `v` fails).
See more: Schwede, Global homotopy theory, Definition 3.1.3, (3.1.4) (pdf p. 247).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem structurePt_values :
    structurePt (n := 1) (show 1 + 1 = 2 from rfl) (![3] : Fin 1 → ℝ) ≠
      structurePt (n := 1) (show 1 + 1 = 2 from rfl) (![4] : Fin 1 → ℝ) ∧
    structurePt (n := 1) (show 1 + 1 = 2 from rfl) (![3] : Fin 1 → ℝ) ≠ ∞ := by
  refine ⟨fun h => ?_, OnePoint.coe_ne_infty _⟩
  have h1 := congrArg (fun q : OrthogonalComplementBundle (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 2)) => q.1.2 1) (OnePoint.coe_injective h)
  change blockVec (show 1 + 1 = 2 from rfl) 0 ![3] 1 =
    blockVec (show 1 + 1 = 2 from rfl) 0 ![4] 1 at h1
  simp [blockVec_apply] at h1

/-- `mulVec_blockVec`, applied: `(−1) ⊕ 2` sends `(1, 1)` to `(−1, 2)`.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem mulVec_blockVec_applied :
    Matrix.reindex (finSumFinEquiv.trans (finCongr (show 1 + 1 = 2 from rfl)))
        (finSumFinEquiv.trans (finCongr (show 1 + 1 = 2 from rfl)))
        (Matrix.fromBlocks !![(-1 : ℝ)] 0 0 !![2]) *ᵥ
      blockVec (show 1 + 1 = 2 from rfl) ![1] ![1] =
    blockVec (show 1 + 1 = 2 from rfl) ![-1] ![2] := by
  rw [mulVec_blockVec (show 1 + 1 = 2 from rfl) !![(-1 : ℝ)] !![2] _ rfl]
  congr 1 <;> funext i <;> fin_cases i <;> simp

/-- `structurePt_comp`, applied: `(ι, (0, 3)) ∈ O(ℝ, ℝ²)` then `(ι, (0, 4)) ∈ O(ℝ², ℝ³)` is
`(ι, (0, 3, 4)) ∈ O(ℝ, ℝ³)`.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem structurePt_comp_applied :
    (structurePt (n := 1) (show 1 + 1 = 2 from rfl) (![3] : Fin 1 → ℝ)).comp
        (structurePt (show 2 + 1 = 3 from rfl) (![4] : Fin 1 → ℝ)) =
      structurePt (show 1 + (1 + 1) = 3 from rfl) (![3, 4] : Fin 2 → ℝ) := by
  rw [structurePt_comp (show 1 + 1 = 2 from rfl) (show 2 + 1 = 3 from rfl)
    (show 1 + (1 + 1) = 3 from rfl)]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- `matrixPt_comp_structurePt`, applied: `A = B = −1 ∈ O(1)`, `C = −1 ∈ O(2)` (the block sum
`(−1) ⊕ (−1)`), `v = 3`: `(−1, 0) ∘ (ι, (0, −3)) = (ι, (0, 3)) ∘ (−1, 0)` in `O(ℝ, ℝ²)`.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem matrixPt_comp_structurePt_applied :
    (matrixPt (-1 : O(1))).comp (structurePt (show 1 + 1 = 2 from rfl)
        (OnePoint.map ((-1 : O(1)) : Matrix (Fin 1) (Fin 1) ℝ).mulVec
          ((![3] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))) =
      (structurePt (show 1 + 1 = 2 from rfl) (![3] : Fin 1 → ℝ)).comp (matrixPt (-1 : O(2))) := by
  have hblocks : ((-1 : O(2)) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.reindex
      (finSumFinEquiv.trans (finCongr (show 1 + 1 = 2 from rfl)))
      (finSumFinEquiv.trans (finCongr (show 1 + 1 = 2 from rfl)))
      (Matrix.fromBlocks ((-1 : O(1)) : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        ((-1 : O(1)) : Matrix (Fin 1) (Fin 1) ℝ)) := by
    have hb : Matrix.fromBlocks (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        (-1 : Matrix (Fin 1) (Fin 1) ℝ) = -1 := by
      rw [show (-1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = -Matrix.fromBlocks
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) by
        rw [Matrix.fromBlocks_one], Matrix.fromBlocks_neg, neg_zero]
    simp only [Unitary.coe_neg, OneMemClass.coe_one]
    rw [hb, Matrix.reindex_apply]
    ext i j
    simp [Matrix.one_apply]
  exact matrixPt_comp_structurePt _ _ _ _ hblocks _

/-- `continuous_structurePt`, applied: `S¹ → O(ℝ, ℝ²)`, `v ↦ (ι, (0, v))`, is continuous.
See more: Schwede, Global homotopy theory, Definition 3.1.3, (3.1.4) (pdf p. 247).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_structurePt_applied :
    Continuous (structurePt (n := 1) (show 1 + 1 = 2 from rfl)) :=
  continuous_structurePt _

/-- `structurePt_zero`, applied at `n = 1`: `(ι, 0) ∈ O(ℝ, ℝ)` is the identity.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem structurePt_zero_applied :
    structurePt (n := 1) (m := 0) rfl ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) =
      OrthogonalEmbeddingSpace.id _ :=
  structurePt_zero 1

/-- Level `0` of `toOrthogonalSpectrum.obj F` is a single point: every point `x` of it equals
the base point.
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem level_zero_point (x : (toOrthogonalSpectrum.obj F).X 0) :
    x = (toOrthogonalSpectrum.obj F).base 0 := by
  obtain ⟨y⟩ := x
  induction y using OnePoint.rec with
  | infty => rfl
  | coe p =>
    exfalso
    have h := p.2.1 (WithLp.toLp 2 ![1])
    rw [Subsingleton.elim (p.1.1 (WithLp.toLp 2 ![1])) 0, norm_zero, EuclideanSpace.norm_eq]
      at h
    simp at h

/-- `toOrthogonalSpectrumObj`, computed: `−1 ∈ O(1)` moves the generator `[Id] ∈ F(ℝ)` to
`[(−1, 0)] ≠ [Id]` (a reading with the trivial `O(1)`-action fails).
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem act_neg_generator :
    (toOrthogonalSpectrum.obj F).act 1 (-1) u = Quot.mk _ (matrixPt (-1 : O(1))) ∧
      (toOrthogonalSpectrum.obj F).act 1 (-1) u ≠ u := by
  have h : (toOrthogonalSpectrum.obj F).act 1 (-1) u = Quot.mk _ (matrixPt (-1 : O(1))) :=
    SemifreeLevel.unit_act _
  exact ⟨h, fun h' => matrixPt_neg_ne_id (F_mk_injective (h.symm.trans h'))⟩

/-- `toOrthogonalSpectrumObj`, computed: `σ([Id], 3) = [(ι, (0, 3))] ∈ F(ℝ²)`, not the base point
(a reading that sends the structure map to the base point fails).
See more: Schwede, Global homotopy theory, Definition 3.1.3, (3.1.5) (pdf p. 247).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem sigma_generator :
    (toOrthogonalSpectrum.obj F).σ 1 1 2 rfl u (![3] : Fin 1 → ℝ) =
        Quot.mk _ (structurePt (n := 1) (show 1 + 1 = 2 from rfl) (![3] : Fin 1 → ℝ)) ∧
      (toOrthogonalSpectrum.obj F).σ 1 1 2 rfl u (![3] : Fin 1 → ℝ) ≠
        (toOrthogonalSpectrum.obj F).base 2 := by
  have h : (toOrthogonalSpectrum.obj F).σ 1 1 2 rfl u (![3] : Fin 1 → ℝ) =
      Quot.mk _ (structurePt (n := 1) (show 1 + 1 = 2 from rfl) (![3] : Fin 1 → ℝ)) :=
    SemifreeLevel.unit_act _
  exact ⟨h, fun h' => structurePt_values.2 (F_mk_injective (h.symm.trans h'))⟩

/-- `S⁰ = (ℝ⁰)⁺` with the trivial group acting, the library's representation sphere. -/
local notation "S0" => OrthogonalSpectrum.repSphere (1 : Unit →* O(0))

/-- `toOrthogonalSpectrum`, computed on the morphism `O(ℝ, −) ∧ S⁰ → O(ℝ, −)`,
`[x, 0] ↦ [x]`: at level `1` it sends `[Id, 0]` to the generator `[Id]`, not the base point, and
`[Id, ∞]` to the base point.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem map_smashToLevel :
    (toOrthogonalSpectrum.map (smashToLevel (V := euclid 1)
      (isometryForm (1 : Unit →* O(1))))).f 1
        (SemifreeSmash.unit _ S0 (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) = u ∧
      u ≠ (toOrthogonalSpectrum.obj F).base 1 ∧
    (toOrthogonalSpectrum.map (smashToLevel (V := euclid 1)
      (isometryForm (1 : Unit →* O(1))))).f 1
        (SemifreeSmash.unit _ S0 (ULift.up ∞)) = (toOrthogonalSpectrum.obj F).base 1 := by
  refine ⟨?_, fun h => OnePoint.coe_ne_infty _ (F_mk_injective h), ?_⟩
  · exact SemifreeLevel.act_id (W := EuclideanSpace ℝ (Fin 1))
      (SemifreeLevel.unit (V := EuclideanSpace ℝ (Fin 1)) (isometryForm (1 : Unit →* O(1))))
  · exact SemifreeLevel.act_base (W := EuclideanSpace ℝ (Fin 1)) (ρ := isometryForm
      (1 : Unit →* O(1))) (OrthogonalEmbeddingSpace.id (EuclideanSpace ℝ (Fin 1)))

/-- `levelGSpaceIso`, applied over `G = O(1)` acting on `V = ℝ¹` by the sign: on
`ev_{G,V}` of the coordinatized `F = O(ℝ, −)` the element `−1` moves `[Id]`, and the iso carries
this action to the coordinate-free one of the isometry form.
See more: Schwede, Global homotopy theory, Construction 4.1.23, (4.1.24) (pdf p. 378).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem levelGSpaceIso_sign :
    ((levelGSpaceIso (MonoidHom.id O(1))).hom.app F).right.hom.hom
        ((((OrthogonalSpectrum.levelGSpace (MonoidHom.id O(1))).obj
          (toOrthogonalSpectrum.obj F)).right.ρ (-1)).hom u) =
      (((coordinateFreeLevelGSpace (V := euclid 1) (isometryForm (MonoidHom.id O(1)))).obj
        F).right.ρ (-1)).hom (((levelGSpaceIso (MonoidHom.id O(1))).hom.app F).right.hom.hom u) ∧
    (((OrthogonalSpectrum.levelGSpace (MonoidHom.id O(1))).obj
      (toOrthogonalSpectrum.obj F)).right.ρ (-1)).hom u ≠ u :=
  ⟨ConcreteCategory.congr_hom (((levelGSpaceIso (MonoidHom.id O(1))).hom.app F).right.comm (-1))
    u, act_neg_generator.2⟩

/-- `semifreeSmashHomEquivCoordinatized`, computed: the morphism `O(ℝ, −) ∧ S⁰ → O(ℝ, −)`
(`[x, 0] ↦ [x]`) corresponds to the based map `S⁰ → F(ℝ¹)` of the coordinatized spectrum with
`0 ↦ [Id]` (not the base point) and `∞ ↦` the base point.
See more: Schwede, Global homotopy theory, Construction 4.1.23, (4.1.24) (pdf p. 378).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem homEquivCoordinatized_value :
    (semifreeSmashHomEquivCoordinatized (1 : Unit →* O(1)) S0 F
        (smashToLevel (V := euclid 1) (isometryForm (1 : Unit →* O(1))))).right.hom.hom
        (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) = u ∧
      u ≠ (toOrthogonalSpectrum.obj F).base 1 ∧
    (semifreeSmashHomEquivCoordinatized (1 : Unit →* O(1)) S0 F
        (smashToLevel (V := euclid 1) (isometryForm (1 : Unit →* O(1))))).right.hom.hom
        (ULift.up ∞) = (toOrthogonalSpectrum.obj F).base 1 := by
  refine ⟨?_, map_smashToLevel.2.1, ?_⟩
  · change (smashToLevel (V := euclid 1) (isometryForm (1 : Unit →* O(1)))).f (euclid 1)
      (SemifreeSmash.unit _ S0 (ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) = u
    exact map_smashToLevel.1
  · change (smashToLevel (V := euclid 1) (isometryForm (1 : Unit →* O(1)))).f (euclid 1)
      (SemifreeSmash.unit _ S0 (ULift.up ∞)) = _
    exact map_smashToLevel.2.2

/-- The vector `(2, 0)` of `ℝ²` (not a unit vector). -/
local notation "x₀" => (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))

/-- `frameProj`, computed, and `starProjection_span_eq` applied: for the frame `((2, 0))` of `ℝ²`,
`frameProj` sends `(3, 4)` to `(3, 0)`, the orthogonal projection onto the first axis (a reading
without the inverse Gram matrix gives `(12, 0)`).
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem frameProj_value :
    Grassmannian.frameProj ![x₀] (WithLp.toLp 2 ![3, 4]) = WithLp.toLp 2 ![3, 0] := by
  have hli : LinearIndependent ℝ ![x₀] := by
    rw [linearIndependent_unique_iff]
    intro h
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h
    norm_num at h1
  rw [← Grassmannian.starProjection_span_eq _ hli, Matrix.range_cons, Matrix.range_empty,
    Set.union_empty, Submodule.starProjection_singleton]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> norm_num [PiLp.inner_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- `continuous_frameProj`, applied: on the Stiefel manifold of one-frames of `ℝ²`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_frameProj_applied :
    Continuous fun v : StiefelManifold ℝ (EuclideanSpace ℝ (Fin 2)) 1 =>
      Grassmannian.frameProj v.1 :=
  Grassmannian.continuous_frameProj 1

/-- `span_orthonormal_surjective`, applied: the line `ℝ (2, 0)` of `ℝ²` is spanned by an
orthonormal one-frame.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem line_orthonormal_frame (hli : LinearIndependent ℝ ![x₀]) :
    ∃ v : StiefelManifold ℝ (EuclideanSpace ℝ (Fin 2)) 1, Orthonormal ℝ v.1 ∧
      StiefelManifold.span v = StiefelManifold.span ⟨![x₀], hli⟩ :=
  Grassmannian.span_orthonormal_surjective 1 _

/-- `compactSpace_of_finiteDimensional`, applied: `G_1(ℝ²) = ℝP¹` is compact.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem grassmannian_compact_applied :
    CompactSpace (Grassmannian ℝ (EuclideanSpace ℝ (Fin 2)) 1) :=
  Grassmannian.compactSpace_of_finiteDimensional 1

/-- `t2Space_of_finiteDimensional`, applied: `G_1(ℝ²) = ℝP¹` is Hausdorff.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem grassmannian_t2_applied : T2Space (Grassmannian ℝ (EuclideanSpace ℝ (Fin 2)) 1) :=
  Grassmannian.t2Space_of_finiteDimensional 1

/-- The point `(ι, (0, 3))` of `ξ(ℝ, ℝ²)`: `ι(x) = (x, 0)`, vector `(0, 3)`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
noncomputable abbrev p₀ :
    OrthogonalComplementBundle (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) :=
  structureBundlePt (show 1 + 1 = 2 from rfl) ![3]

/-- `toGrassmannComplementHomeomorph`, computed: `[ι, (0, 3)] ∈ O(ℝ, ℝ²)/O(1)` goes to the point
`(P, (0, 3))` of `γ₁(ℝ²)^⊥` whose line `P` is the first axis (it holds `(1, 0)`, not `(0, 1)`: a
reading that takes the complement of `φ(V)` for the plane fails), and the inverse sends `∞` to
the base point.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem homeomorph_value :
    toGrassmannComplementHomeomorph (Quot.mk _ (OnePoint.some p₀)) =
        OnePoint.some (imagePoint p₀) ∧
      (imagePoint p₀).1.2 = WithLp.toLp 2 ![0, 3] ∧
      WithLp.toLp 2 ![1, 0] ∈ (imagePoint p₀).1.1.1 ∧
      WithLp.toLp 2 ![0, 1] ∉ (imagePoint p₀).1.1.1 ∧
      (toGrassmannComplementHomeomorph (V := EuclideanSpace ℝ (Fin 1))
        (W := EuclideanSpace ℝ (Fin 2))).symm ∞ = SemifreeLevel.base _ _ := by
  refine ⟨rfl, structureBundlePt_value, ⟨WithLp.toLp 2 ![1], ?_⟩, ?_, ?_⟩
  · change inclCLM (show 1 + 1 = 2 from rfl) (WithLp.toLp 2 ![1]) = _
    rw [inclCLM_apply]
    congr 1
    funext j
    fin_cases j <;> simp [blockVec_apply]
  · rintro ⟨x, hx⟩
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) hx
    change inclCLM (show 1 + 1 = 2 from rfl) x 1 = _ at h1
    simp [inclCLM_apply, blockVec_apply] at h1
  · exact Homeomorph.symm_apply_eq _ |>.2 rfl

/-- `continuous_toGrassmannComplement`, `continuous_imagePoint`, `tendsto_imagePoint` applied at
`V = ℝ`, `W = ℝ²`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem level_map_continuous_applied :
    Continuous (toGrassmannComplement (V := EuclideanSpace ℝ (Fin 1))
      (W := EuclideanSpace ℝ (Fin 2))) ∧
    Continuous (imagePoint (V := EuclideanSpace ℝ (Fin 1)) (W := EuclideanSpace ℝ (Fin 2))) ∧
    Filter.Tendsto (imagePoint (V := EuclideanSpace ℝ (Fin 1)) (W := EuclideanSpace ℝ (Fin 2)))
      (Filter.coclosedCompact _) (Filter.coclosedCompact _) :=
  ⟨continuous_toGrassmannComplement, continuous_imagePoint, tendsto_imagePoint⟩

/-- `isClosed_grassmannComplement`, `t2Space_grassmannComplement`,
`locallyCompactSpace_grassmannComplement` applied: the total space of `γ₁(ℝ²)^⊥`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).
Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem complement_topology_applied :
    IsClosed {q : Grassmannian ℝ (EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) |
      q.2 ∈ (q.1.1)ᗮ} ∧
    T2Space (GrassmannComplement (EuclideanSpace ℝ (Fin 2)) 1) ∧
    LocallyCompactSpace (GrassmannComplement (EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨isClosed_grassmannComplement 1, t2Space_grassmannComplement 1,
    locallyCompactSpace_grassmannComplement 1⟩

end BridgeSanity
