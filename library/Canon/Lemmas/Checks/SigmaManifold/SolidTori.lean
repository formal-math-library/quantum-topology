/-
The torus bounds infinitely many solid tori, one for each coset of mapping classes which extend.
-/
import Canon.Bordism.SigmaManifold
import Canon.Lemmas.Bordism.CircleBordism
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Manifold.FlatTorusMatrix
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.Topology.CircleMapExtension

/-!
# The solid tori bounded by a torus

Manifolds bounded by a given closed manifold are compared by diffeomorphisms which respect the
identifications of the boundary.  A surface therefore bounds infinitely many different
handlebodies, one for each coset of the mapping classes which extend over the handlebody.  This
file proves it in genus one: for the torus `ℝ² / ℤ²` and the solid torus `D² × S¹`, in which
the circle `S¹ × {1}` bounds, an integer matrix of determinant one extends over the solid torus
exactly when its lower left entry vanishes.

## Main definitions and results

* `Checks.SolidTori.equiv_iff_exists_diffeomorph`: for connected manifolds with nonempty
  boundary, a diffeomorphism which respects the identifications preserves the orientations.
* `Checks.SolidTori.solidTorus S`: the solid torus whose boundary is identified with the torus
  through the matrix `S`.
* `Checks.SolidTori.extending`: the group of the matrices which extend over the solid torus, and
  `Checks.SolidTori.mem_extending_iff`: they are the upper triangular ones.
* `Checks.SolidTori.class_eq_iff`: two solid tori have the same class exactly when their matrices
  lie in the same coset; `Checks.SolidTori.infinite_range_class`: there are infinitely many
  classes.
-/

open scoped Manifold ContDiff MatrixGroups
open BordismB Manifold.FlatTorus Set Function

noncomputable section

namespace Checks.SolidTori

/-! ### The orientation is respected by itself -/

/-- Two manifolds with the same nonempty boundary, the first of them connected, are equivalent as
soon as some diffeomorphism respects the identifications of the boundary: it then preserves the
orientations. -/
theorem equiv_iff_exists_diffeomorph {m : ℕ} {S : ClosedOrientedManifold m} [Nonempty S.carrier]
    (A B : SigmaManifold S) [ConnectedSpace A.carrier] :
    A.Equiv B ↔ ∃ f : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier,
      ∀ p, f (A.boundaryMap p) = B.boundaryMap p := by
  refine ⟨fun ⟨f, _, hf⟩ => ⟨f, hf⟩, fun ⟨f, hf⟩ => ?_⟩
  rcases Manifold.Orientation.preserves_or_neg_of_diffeomorph A.orientation B.orientation f with
    h | h
  · exact ⟨f, h, hf⟩
  · exfalso
    obtain ⟨x⟩ := ‹Nonempty S.carrier›
    let g : A.carrier ≃ₘ^1⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier :=
      ⟨f.toEquiv, f.contMDiff.of_le (by simp), f.symm.contMDiff.of_le (by simp)⟩
    have h1 := B.isBoundary_boundaryMap.neg.of_diffeomorph rfl g h
    have h2 : g.symm ∘ B.boundaryMap = A.boundaryMap :=
      funext fun p => f.toEquiv.symm_apply_eq.2 (hf p).symm
    rw [h2] at h1
    exact Module.Ray.ne_neg_self _ (A.isBoundary_boundaryMap.toFun_eq h1 x)

/-! ### The solid tori -/

/-- The torus `ℝ² / ℤ²` as the product of two circles. -/
abbrev torusProd : flatTorus.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ circle.carrier × Circle :=
  circleProd

/-- The solid torus `D² × S¹`, its boundary being the torus `ℝ² / ℤ²`: the class of `(s, t)` is
the point `(exp (2 π i s), exp (2 π i t))`. -/
abbrev solid : BordismB (ClosedOrientedManifold.empty 2) flatTorus :=
  prodCircleBordism disc CircleWitness.emptyProd (fun x => isEmptyElim x) torusProd
    preserves_circleProd

/-- The solid torus as the product of the disc and the circle. -/
abbrev toProd : solid.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 2).prod (𝓡 1)⟯ disc.carrier × Circle :=
  CircleBordism.toProd disc

/-- The boundary of the solid torus is the boundary of the disc times the circle. -/
theorem toProd_outEnd (q : flatTorus.carrier) :
    toProd (solid.outEnd q) = (disc.outEnd (torusProd q).1, (torusProd q).2) :=
  toProd_outCollar_prodCircleBordism (S := ClosedOrientedManifold.empty 2) disc
    CircleWitness.emptyProd (fun x => isEmptyElim x) torusProd preserves_circleProd
    (Manifold.halfLineMk 0) q

/-- The solid torus is connected. -/
instance : ConnectedSpace solid.carrier := by
  have := connectedSpace_disc
  exact toProd.symm.surjective.connectedSpace toProd.symm.continuous

/-- The diffeomorphism of the torus with the matrix `S`. -/
abbrev torusMap (S : SL(2, ℤ)) : flatTorus.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ flatTorus.carrier :=
  matrixDiffeo S

/-- The solid torus `D² × S¹` whose boundary is identified with the torus by the matrix `S`: the
point `q` of the boundary torus of `D² × S¹` belongs to the point `S q` of the torus. -/
def solidTorus (S : SL(2, ℤ)) : SigmaManifold flatTorus where
  carrier := solid.carrier
  orientation := solid.orientation
  boundaryMap := solid.outEnd ∘ torusMap S⁻¹
  contMDiff_boundaryMap := solid.contMDiff_outEnd.comp (torusMap S⁻¹).contMDiff
  isBoundary_boundaryMap := solid.isBoundary_outEnd_of_empty.comp_of_preserves
    ((torusMap S⁻¹).contMDiff.of_le (by simp)) (torusMap S⁻¹).toHomeomorph.isEmbedding
    (torusMap S⁻¹).surjective (preserves_matrixDiffeo S⁻¹)

/-- The product of two matrices acts as the composite. -/
theorem torusMap_mul (S S' : SL(2, ℤ)) (q : flatTorus.carrier) :
    torusMap (S * S') q = torusMap S (torusMap S' q) :=
  matrixMap_mul S.1 S'.1 q

/-- The unit matrix acts as the identity. -/
theorem torusMap_one (q : flatTorus.carrier) : torusMap 1 q = q := matrixMap_one q

/-- The group of the matrices which **extend over the solid torus**: some diffeomorphism of the
solid torus is the matrix on the boundary. -/
def extending : Subgroup SL(2, ℤ) where
  carrier := {R | ∃ f : solid.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ solid.carrier,
    ∀ q, f (solid.outEnd q) = solid.outEnd (torusMap R q)}
  mul_mem' := by
    rintro R R' ⟨f, hf⟩ ⟨f', hf'⟩
    exact ⟨f'.trans f, fun q => by
      rw [torusMap_mul, ← hf, ← hf']
      rfl⟩
  one_mem' := ⟨Diffeomorph.refl _ _ _, fun q => by rw [torusMap_one]; rfl⟩
  inv_mem' := by
    rintro R ⟨f, hf⟩
    exact ⟨f.symm, fun q => f.toEquiv.symm_apply_eq.2 (by
      rw [Diffeomorph.coe_toEquiv, hf, ← torusMap_mul, mul_inv_cancel, torusMap_one])⟩

/-- The solid tori of two matrices have the same class exactly when the matrices lie in the same
left coset of the group of the matrices which extend over the solid torus. -/
theorem class_eq_iff (S S' : SL(2, ℤ)) :
    SigmaManifold.Class.mk (solidTorus S) = SigmaManifold.Class.mk (solidTorus S') ↔
      (S : SL(2, ℤ) ⧸ extending) = S' := by
  have : Nonempty flatTorus.carrier := ⟨torusProd.symm ((1 : Circle), (1 : Circle))⟩
  have : ConnectedSpace (solidTorus S).carrier := inferInstanceAs (ConnectedSpace solid.carrier)
  rw [SigmaManifold.Class.mk_eq_mk, equiv_iff_exists_diffeomorph, eq_comm, QuotientGroup.eq]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun q => ?_⟩
    have h := hf (torusMap S q)
    change f (solid.outEnd (torusMap S⁻¹ (torusMap S q))) =
      solid.outEnd (torusMap S'⁻¹ (torusMap S q)) at h
    rwa [← torusMap_mul, inv_mul_cancel, torusMap_one, ← torusMap_mul] at h
  · rintro ⟨f, hf⟩
    refine ⟨f, fun p => ?_⟩
    change f (solid.outEnd (torusMap S⁻¹ p)) = solid.outEnd (torusMap S'⁻¹ p)
    rw [hf, ← torusMap_mul, mul_assoc, mul_inv_cancel, mul_one]

/-! ### The matrices which extend -/

/-- A matrix extends over the solid torus when some diffeomorphism of the product of the disc and
the circle is the matrix on the boundary. -/
theorem mem_extending_of {R : SL(2, ℤ)}
    (f : (disc.carrier × Circle) ≃ₘ^∞⟮(𝓡∂ 2).prod (𝓡 1), (𝓡∂ 2).prod (𝓡 1)⟯
      (disc.carrier × Circle))
    (hf : ∀ q : Manifold.FlatTorus 2, f (disc.outEnd (circleProd q).1, (circleProd q).2) =
      (disc.outEnd (circleProd (matrixDiffeo R q)).1, (circleProd (matrixDiffeo R q)).2)) :
    R ∈ extending :=
  ⟨toProd.trans (f.trans toProd.symm), fun q => toProd.injective <| by
    change toProd (toProd.symm (f (toProd (solid.outEnd q)))) = toProd (solid.outEnd (torusMap R q))
    rw [toProd.apply_symm_apply, toProd_outEnd, toProd_outEnd]
    exact hf q⟩

instance : Nonempty disc.carrier := connectedSpace_disc.toNonempty

variable {ι : disc.carrier → ℂ}

/-- Every point of the closed unit disc is the place of a point of the disc. -/
theorem apply_invFun (hι : IsStandardDisc disc ι) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ι (invFun ι z) = z :=
  invFun_eq (f := ι) (hι.2.1.superset (by simpa using hz) : z ∈ range ι)

/-- The place of a point of the disc has norm at most one. -/
theorem norm_apply_le (hι : IsStandardDisc disc ι) (x : disc.carrier) : ‖ι x‖ ≤ 1 := by
  simpa using hι.2.1.subset (mem_range_self x)

/-- The place of a boundary point is the point of the circle. -/
theorem apply_outEnd (hι : IsStandardDisc disc ι) (w : Circle) : ι (disc.outEnd w) = w := by
  refine (hι.2.2 (Manifold.halfLineMk 0, w)).trans ?_
  simp [Manifold.halfLineMk]

/-- A smooth map to the closed unit disc is a smooth map to the disc. -/
theorem contMDiff_invFun_comp (hι : IsStandardDisc disc ι) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type}
    [TopologicalSpace X] [ChartedSpace H X] {g : X → ℂ} (hg : ContMDiff J 𝓘(ℝ, ℂ) ∞ g)
    (hb : ∀ x, ‖g x‖ ≤ 1) : ContMDiff J (𝓡∂ 2) ∞ fun x => invFun ι (g x) := fun x => by
  refine hι.1.2.2.1 J _ x ?_
  have h : ι ∘ (fun x => invFun ι (g x)) = g := funext fun x => apply_invFun hι (hb x)
  rw [h]
  exact hg x

/-- A matrix which extends over the solid torus has lower left entry zero: it carries the circle
`S¹ × {1}`, which bounds a disc, to a circle which does not wind around the core. -/
theorem apply_one_zero_eq_zero {R : SL(2, ℤ)} (hR : R ∈ extending) : R.1 1 0 = 0 := by
  obtain ⟨f, hf⟩ := hR
  obtain ⟨ι, hι⟩ := disc_spec
  let F : disc.carrier → Circle := fun x => (toProd (f (toProd.symm (x, 1)))).2
  have hF : Continuous F := (toProd.continuous.comp (f.continuous.comp
    (toProd.symm.continuous.comp (continuous_id.prodMk continuous_const)))).snd
  have hg : ContinuousOn (fun z => F (invFun ι z)) (Metric.closedBall 0 1) := by
    refine hF.comp_continuousOn (hι.1.isEmbedding.isInducing.continuousOn_iff.2 ?_)
    exact continuousOn_id.congr fun z hz => apply_invFun hι (by simpa using hz)
  have h0 := Circle.winding_eq_zero zero_le_one hg
  rw [Circle.winding_eq_degree zero_le_one (hg.mono Metric.sphere_subset_closedBall)] at h0
  rw [← h0, eq_comm]
  refine Circle.degree_eq_of_lift (F := fun t => R.1 1 0 * t) (by fun_prop) (fun t => ?_) (t := 0)
    (by ring)
  have h1 : invFun ι ((0 : ℂ) + (1 : ℝ) * (Circle.exp t : ℂ)) = disc.outEnd (Circle.exp t) := by
    rw [zero_add, Complex.ofReal_one, one_mul, ← apply_outEnd hι]
    exact leftInverse_invFun hι.1.1 _
  have h2 : toProd.symm (disc.outEnd (Circle.exp t), 1) =
      solid.outEnd (torusProd.symm (Circle.exp t, 1)) := by
    refine toProd.toEquiv.symm_apply_eq.2 ?_
    refine Eq.symm ((toProd_outEnd _).trans ?_)
    rw [torusProd.apply_symm_apply]
  have h3 : torusProd.symm (Circle.exp t, 1) = proj !₂[t / (2 * Real.pi), 0] := by
    have h := circleProd_symm_exp (t / (2 * Real.pi)) 0
    rwa [mul_zero, Circle.exp_zero, mul_div_cancel₀ _ (by positivity)] at h
  change Circle.exp (R.1 1 0 * t) = F (invFun ι (0 + (1 : ℝ) * (Circle.exp t : ℂ)))
  rw [h1]
  change _ = (toProd (f (toProd.symm (disc.outEnd (Circle.exp t), 1)))).2
  rw [h2, hf, toProd_outEnd, h3]
  change _ = (circleProd (matrixDiffeo R (proj !₂[t / (2 * Real.pi), 0]))).2
  rw [matrixDiffeo_proj, circleProd_proj]
  congr 1
  simp [latticeMap_apply, Fin.sum_univ_two]
  field_simp

/-- The product of a smooth complex function and a smooth function on the circle is smooth. -/
theorem contMDiff_mul_coe {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {g : X → ℂ} {w : X → Circle} (hg : ContMDiff J 𝓘(ℝ, ℂ) ∞ g) (hw : ContMDiff J (𝓡 1) ∞ w) :
    ContMDiff J 𝓘(ℝ, ℂ) ∞ fun x => g x * (w x : ℂ) :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
    (hg.prodMk_space (PlanarDomain.contMDiff_coe_circle.comp hw))

/-- The twist `(s, t) ↦ (s + t, t)` extends over the solid torus: the disc is turned once on the
way around the circle. -/
theorem t_mem_extending : ModularGroup.T ∈ extending := by
  obtain ⟨ι, hι⟩ := disc_spec
  have hfst : ContMDiff ((𝓡∂ 2).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : disc.carrier × Circle => ι p.1 :=
    hι.1.2.1.comp contMDiff_fst
  have hinv : ContMDiff ((𝓡∂ 2).prod (𝓡 1)) (𝓡 1) ∞ fun p : disc.carrier × Circle => p.2⁻¹ :=
    contMDiff_snd.inv
  have hb : ∀ (x : disc.carrier) (w : Circle), ‖ι x * (w : ℂ)‖ ≤ 1 := fun x w => by
    rw [norm_mul, Circle.norm_coe, mul_one]
    exact norm_apply_le hι x
  refine mem_extending_of
    { toFun := fun p => (invFun ι (ι p.1 * (p.2 : ℂ)), p.2)
      invFun := fun p => (invFun ι (ι p.1 * ((p.2⁻¹ : Circle) : ℂ)), p.2)
      left_inv := fun p => Prod.ext (hι.1.1 ?_) rfl
      right_inv := fun p => Prod.ext (hι.1.1 ?_) rfl
      contMDiff_toFun := (contMDiff_invFun_comp hι (contMDiff_mul_coe hfst contMDiff_snd)
        fun p => hb _ _).prodMk contMDiff_snd
      contMDiff_invFun := (contMDiff_invFun_comp hι (contMDiff_mul_coe hfst hinv)
        fun p => hb _ _).prodMk contMDiff_snd } fun q => ?_
  · change ι (invFun ι (ι (invFun ι (ι p.1 * (p.2 : ℂ))) * ((p.2⁻¹ : Circle) : ℂ))) = ι p.1
    rw [apply_invFun hι (hb _ _), apply_invFun hι (hb _ _), mul_assoc, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one, mul_one]
  · change ι (invFun ι (ι (invFun ι (ι p.1 * ((p.2⁻¹ : Circle) : ℂ))) * (p.2 : ℂ))) = ι p.1
    rw [apply_invFun hι (hb _ _), apply_invFun hι (hb _ _), mul_assoc, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one, mul_one]
  · have h : circleProd (matrixDiffeo ModularGroup.T q) =
        ((circleProd q).1 * (circleProd q).2, (circleProd q).2) := by
      obtain ⟨x, rfl⟩ := proj_surjective q
      rw [matrixDiffeo_proj, circleProd_proj, circleProd_proj, ← Circle.exp_add]
      simp [latticeMap_apply, Fin.sum_univ_two, ModularGroup.T, mul_add]
    rw [h]
    refine Prod.ext (hι.1.1 ?_) rfl
    change ι (invFun ι (ι (disc.outEnd (circleProd q).1) * ((circleProd q).2 : ℂ))) = _
    rw [apply_invFun hι (hb _ _), apply_outEnd hι, apply_outEnd hι, ← Circle.coe_mul]

/-- The map `(s, t) ↦ (-s, -t)` extends over the solid torus: both the disc and the circle are
reflected. -/
theorem neg_one_mem_extending : -1 ∈ extending := by
  obtain ⟨ι, hι⟩ := disc_spec
  have hconj : ContMDiff ((𝓡∂ 2).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : disc.carrier × Circle =>
      (starRingEnd ℂ) (ι p.1) :=
    Complex.conjCLE.contDiff.contMDiff.comp (hι.1.2.1.comp contMDiff_fst)
  have hb : ∀ x : disc.carrier, ‖(starRingEnd ℂ) (ι x)‖ ≤ 1 := fun x => by
    rw [RCLike.norm_conj]
    exact norm_apply_le hι x
  let Φ : disc.carrier × Circle → disc.carrier × Circle := fun p =>
    (invFun ι ((starRingEnd ℂ) (ι p.1)), p.2⁻¹)
  have hs : ContMDiff ((𝓡∂ 2).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 1)) ∞ Φ :=
    (contMDiff_invFun_comp hι hconj fun p => hb _).prodMk contMDiff_snd.inv
  have hi : Involutive Φ := fun p => Prod.ext (hι.1.1 (by
    change ι (invFun ι ((starRingEnd ℂ) (ι (invFun ι ((starRingEnd ℂ) (ι p.1)))))) = ι p.1
    rw [apply_invFun hι (hb _), apply_invFun hι (hb _), Complex.conj_conj])) (inv_inv _)
  refine mem_extending_of ⟨hi.toPerm, hs, hs⟩ fun q => ?_
  have h : circleProd (matrixDiffeo (-1) q) = ((circleProd q).1⁻¹, (circleProd q).2⁻¹) := by
    obtain ⟨x, rfl⟩ := proj_surjective q
    rw [matrixDiffeo_proj, circleProd_proj, circleProd_proj, ← Circle.exp_neg, ← Circle.exp_neg]
    simp [latticeMap_apply, Fin.sum_univ_two]
  rw [h]
  refine Prod.ext (hι.1.1 ?_) rfl
  change ι (invFun ι ((starRingEnd ℂ) (ι (disc.outEnd (circleProd q).1)))) = _
  rw [apply_invFun hι (hb _), apply_outEnd hι, apply_outEnd hι, Circle.coe_inv_eq_conj]

/-- **The matrices which extend over the solid torus** are the upper triangular ones. -/
theorem mem_extending_iff {R : SL(2, ℤ)} : R ∈ extending ↔ R.1 1 0 = 0 := by
  refine ⟨apply_one_zero_eq_zero, fun h => ?_⟩
  have hdet := R.2
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hdet
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdet with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hR : R = ModularGroup.T ^ R.1 0 1 := by
      ext i j
      rw [ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;> simp [h, h0, h1]
    rw [hR]
    exact extending.zpow_mem t_mem_extending _
  · have hR : R = -1 * ModularGroup.T ^ (-R.1 0 1) := by
      ext i j
      rw [neg_one_mul, Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;> simp [h, h0, h1]
    rw [hR]
    exact extending.mul_mem neg_one_mem_extending (extending.zpow_mem t_mem_extending _)

/-- **The torus bounds infinitely many different solid tori.** -/
theorem infinite_range_class :
    (range fun S : SL(2, ℤ) => SigmaManifold.Class.mk (solidTorus S)).Infinite := by
  let U : ℤ → SL(2, ℤ) := fun n => ⟨!![1, 0; n, 1], by simp⟩
  have hU : Injective fun n => SigmaManifold.Class.mk (solidTorus (U n)) := fun m n h => by
    have h1 := mem_extending_iff.1 (QuotientGroup.eq.1 ((class_eq_iff _ _).1 h))
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two] at h1
    simp [U, Matrix.mul_apply, Fin.sum_univ_two] at h1
    linarith
  exact (infinite_range_of_injective hU).mono (range_subset_iff.2 fun n => ⟨U n, rfl⟩)

end Checks.SolidTori
