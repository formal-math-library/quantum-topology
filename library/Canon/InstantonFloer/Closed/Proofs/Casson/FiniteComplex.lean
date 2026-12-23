/-
The finite complex of a layered splitting pair at a meeting.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.FrameSign
import Canon.InstantonFloer.Closed.Proofs.Casson.LayerTransverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.Cone
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SmoothTuple.Differential
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Chart

/-!
# The finite complex at a meeting

At a meeting of the layered left restriction with the right one the orbit, the two differentials
and the differential of the relator form a complex on the slots of the surface.  Put in a cone,
its finite part has the determinant of minus the transposed rolled up system, so the local sign
of the meeting, and at the trivial meeting the block of the differentials beside a negative
multiple of the identity has minus `(-1) ^ g` times the sign of the homology determinant.

## Main definitions

* `FarTopology.InstantonClosed.Casson.pairDifferential`: the two differentials on the slots.
* `FarTopology.InstantonClosed.Casson.pairOrbit`: the two orbits on the slots.

## Main results

* `FarTopology.InstantonClosed.Casson.pairDifferential_layerWord_mul_pairOrbit`,
  `FarTopology.InstantonClosed.Casson.relatorDifferential_mul_pairDifferential_layerWord`:
  it is a complex.
* `FarTopology.InstantonClosed.Casson.continuousOn_pairDifferential_layerWord`,
  `FarTopology.InstantonClosed.Casson.continuous_pairOrbit`,
  `FarTopology.InstantonClosed.Casson.continuous_relatorDifferential`: it depends continuously on
  the times and the tuples.
* `FarTopology.InstantonClosed.Casson.ConeData.sign_det_corner`: the local sign.
* `FarTopology.InstantonClosed.Casson.ConeData.injective_corner`: transversality.
* `FarTopology.InstantonClosed.Casson.ConeData.sign_det_trivial`: the sign at the trivial meeting.
-/

noncomputable section

open Matrix Canon Canon.CassonHeegaard SU2Rep Function
open Transverse (tangentEntries hasDerivAt_entries)
open scoped ContDiff

namespace FarTopology.InstantonClosed.Casson

variable {g N : ℕ}

/-- The coordinates on the slots of the surface. -/
abbrev Slots (g : ℕ) : Type := EuclideanSpace ℝ ((Fin g × Fin 2) × Fin 3)

/-- The differentials of two maps at two tuples, with the sign changed on the second, read on the
slots of the surface. -/
def pairDifferential (f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2))
    (a b : SUTwoTuple (Fin g)) :
    Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ :=
  (fromCols (differentialMatrix f a) (-differentialMatrix h b)).submatrix id pairSlot

/-- The orbits of two tuples, read on the slots of the surface. -/
def pairOrbit (a b : SUTwoTuple (Fin g)) : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ :=
  (fromRows (orbitMatrix a) (orbitMatrix b)).submatrix pairSlot id

/-- The two differentials carry the orbits to the difference of the orbits of the values. -/
theorem pairDifferential_mul_pairOrbit {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    {a b : SUTwoTuple (Fin g)}
    (hf : differentialMatrix f a * orbitMatrix a = orbitMatrix (f a))
    (hh : differentialMatrix h b * orbitMatrix b = orbitMatrix (h b)) (hab : f a = h b) :
    pairDifferential f h a b * pairOrbit a b = 0 := by
  rw [pairDifferential, pairOrbit, Matrix.submatrix_mul_equiv, fromCols_mul_fromRows, hf,
    Matrix.neg_mul, hh, hab, add_neg_cancel, submatrix_id_id]

/-- The differential of the relator kills both differentials. -/
theorem relatorDifferential_mul_pairDifferential
    {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} {a b : SUTwoTuple (Fin g)}
    (hf : relatorDifferential (f a) * differentialMatrix f a = 0)
    (hh : relatorDifferential (h b) * differentialMatrix h b = 0) (hab : f a = h b) :
    relatorDifferential (h b) * pairDifferential f h a b = 0 := by
  rw [hab] at hf
  rw [pairDifferential, ← submatrix_id_id (relatorDifferential (h b)),
    ← submatrix_mul _ _ _ _ _ bijective_id, mul_fromCols, Matrix.mul_neg, hf, hh, neg_zero,
    fromCols_zero]
  rfl

/-- A layered restriction is smooth, commutes with conjugation and keeps the relation. -/
theorem layerWord_restriction_props (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : FreeGroup.lift w (SurfaceWord.orientableWord g) = 1) :
    IsSmoothFamily (fun _ => layerWord T s ∘ restriction w) ∧
      (∀ k u, layerWord T s (restriction w (conjugate k u)) =
        conjugate k (layerWord T s (restriction w u))) ∧
      ∀ u, relatorValue (layerWord T s (restriction w u)) = 1 := by
  refine ⟨?_, fun k u => ?_, fun u => ?_⟩
  · obtain ⟨F, hF, hFx⟩ := exists_layerWord_extension T
    have hL : IsSmoothFamily fun (_ : ℝ) x => layerWord T s x :=
      isSmoothFamily_iff.2 ⟨fun _ x => F (s, x),
        hF.comp (contDiff_const.prodMk contDiff_snd), fun _ x => hFx s x⟩
    exact hL.comp (isSmoothFamily_wordMap w)
  · rw [restriction_eq_wordMap, wordMap_conjugate]
    exact layerWord_conj T s k _
  · rw [← relator_eq_relatorValue, relator_layerWord, relator_eq_relatorValue,
      relatorValue_restriction hw]

/-- The relator kills the differential of a layered restriction, which carries orbits to
orbits. -/
theorem differentialMatrix_layerWord_restriction (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : FreeGroup.lift w (SurfaceWord.orientableWord g) = 1) (u : SUTwoTuple (Fin g)) :
    relatorDifferential (layerWord T s (restriction w u)) *
        differentialMatrix (layerWord T s ∘ restriction w) u = 0 ∧
      differentialMatrix (layerWord T s ∘ restriction w) u * orbitMatrix u =
        orbitMatrix (layerWord T s (restriction w u)) := by
  obtain ⟨hs, hk, hr⟩ := layerWord_restriction_props T s hw
  constructor
  · ext l c
    have h := congrFun (congrFun ((isSmoothFamily_wordMap
      fun _ : Unit => SurfaceWord.orientableWord g).differentialMatrix_comp hs 0 0 u) ((), l)) c
    have h1 : (fun x => wordMap (fun _ : Unit => SurfaceWord.orientableWord g)
        ((layerWord T s ∘ restriction w) x)) = fun _ => (fun _ => 1 : SUTwoTuple Unit) :=
      funext fun x => funext fun _ => hr x
    rw [h1] at h
    simp only [Matrix.mul_apply, relatorDifferential_eq]
    refine h.symm.trans ?_
    simp only [differentialMatrix, Matrix.of_apply, Matrix.zero_apply]
    exact (velocity_eq (D := fun _ => 0) (fun _ => hasTangent_const 1) () l).trans
      (by simp [map_zero])
  · ext r l
    have hv := hs.velocity_comp 0 (u := u) (c := fun t => conjugate (oneParameter l t) u)
      (by funext i; simp [conjugate, oneParameter_zero]) (hasTangents_orbit u l)
    simp only [Function.comp_apply, hk] at hv
    exact (congrFun hv r).symm

variable {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)} (hp : IsSplittingPair wU wV)
  (T : Fin N → TwistCurve g) (s : Fin N → ℝ) {a b : SUTwoTuple (Fin g)}
  (hab : layerWord T s (restriction wU a) = restriction wV b)
include hp hab

/-- **At every meeting** the differentials kill the orbits. -/
theorem pairDifferential_layerWord_mul_pairOrbit :
    pairDifferential (layerWord T s ∘ restriction wU) (restriction wV) a b * pairOrbit a b = 0 :=
  pairDifferential_mul_pairOrbit (differentialMatrix_layerWord_restriction T s hp.relator_left a).2
    (differentialMatrix_mul_orbitMatrix wV b) hab

/-- **At every meeting** the relator kills the differentials. -/
theorem relatorDifferential_mul_pairDifferential_layerWord :
    relatorDifferential (restriction wV b) *
      pairDifferential (layerWord T s ∘ restriction wU) (restriction wV) a b = 0 :=
  relatorDifferential_mul_pairDifferential
    (differentialMatrix_layerWord_restriction T s hp.relator_left a).1
    (relatorDifferential_mul_differentialMatrix hp.relator_right b) hab

omit hp hab

/-- The differential of a smooth family of maps of tuples depends continuously on the parameter
and the tuple. -/
theorem continuous_differentialMatrix_of_extension {P κ ι : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [Fintype κ] [DecidableEq κ] [Fintype ι]
    {φ : P → SUTwoTuple κ → SUTwoTuple ι}
    {F : P × (κ → Fin 2 → Fin 2 → ℂ) → ι → Fin 2 → Fin 2 → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFφ : ∀ p u, F (p, entries u) = entries (φ p u)) :
    Continuous fun z : P × SUTwoTuple κ => differentialMatrix (φ z.1) z.2 := by
  refine continuous_matrix fun r ⟨k, l⟩ => ?_
  have hent : Continuous fun z : P × SUTwoTuple κ => entries z.2 :=
    continuous_pi fun i => continuous_pi fun a => continuous_pi fun b =>
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).matrix_elem a b
  let D : P × SUTwoTuple κ → κ → Fin 2 → Fin 2 → ℂ := fun z =>
    tangentEntries (entries z.2) (Pi.single (k, l) 1)
  have hD : Continuous D := continuous_pi fun i => continuous_pi fun a => continuous_pi fun b =>
    ((show Continuous fun z : P × SUTwoTuple κ => Matrix.of (entries z.2 i) from
      (continuous_apply i).comp hent).mul continuous_const).matrix_elem a b
  let W : P × SUTwoTuple κ → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    Matrix.of (fderiv ℝ F (z.1, entries z.2) (0, D z) r.1)
  have hW : Continuous W := (continuous_apply r.1).comp
    (((hF.continuous_fderiv (by simp)).comp (continuous_fst.prodMk hent)).clm_apply
      (continuous_const.prodMk hD))
  have hd : ∀ z : P × SUTwoTuple κ, HasDerivAt
      (fun t => entries (φ z.1 (update z.2 k (z.2 k * oneParameter l t))))
      (fderiv ℝ F (z.1, entries z.2) (0, D z)) 0 := fun z => by
    have h := hasDerivAt_entries (hasTangents_update z.2 k l)
    rw [velocity_update, oneParameter_zero, mul_one, update_eq_self] at h
    simpa only [Function.comp_def, hFφ] using
      ((hF.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) z.1).prodMk h) (by simp [oneParameter_zero])
  have hval : Continuous fun z : P × SUTwoTuple κ =>
      (φ z.1 z.2 r.1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine continuous_matrix fun a b => ?_
    have h : Continuous fun z : P × SUTwoTuple κ => F (z.1, entries z.2) r.1 a b :=
      (continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply r.1).comp
        (hF.continuous.comp (continuous_fst.prodMk hent))))
    simpa only [hFφ, entries] using h
  have e : ∀ z, differentialMatrix (φ z.1) z.2 r (k, l) =
      ![((star (φ z.1 z.2 r.1 : Matrix (Fin 2) (Fin 2) ℂ) * W z) 0 0).im,
        ((star (φ z.1 z.2 r.1 : Matrix (Fin 2) (Fin 2) ℂ) * W z) 0 1).re,
        ((star (φ z.1 z.2 r.1 : Matrix (Fin 2) (Fin 2) ℂ) * W z) 0 1).im] r.2 := fun z => by
    have h : (Matrix.of fun a b => deriv (fun t =>
        (φ z.1 (update z.2 k (z.2 k * oneParameter l t)) r.1 : Matrix (Fin 2) (Fin 2) ℂ) a b) 0) =
        W z := Matrix.ext fun a b =>
      (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hd z) r.1) a) b).deriv
    simp [differentialMatrix, velocity, h, oneParameter_zero]
  simp only [e]
  have hX := hval.star.mul hW
  obtain ⟨r, m⟩ := r
  fin_cases m
  exacts [Complex.continuous_im.comp (hX.matrix_elem 0 0),
    Complex.continuous_re.comp (hX.matrix_elem 0 1),
    Complex.continuous_im.comp (hX.matrix_elem 0 1)]

/-- The orbit depends continuously on the tuple. -/
theorem continuous_orbitMatrix {κ : Type*} :
    Continuous fun u : SUTwoTuple κ => orbitMatrix u := by
  refine continuous_matrix fun ⟨i, m⟩ l => ?_
  simp only [orbitMatrix_apply]
  have hi : Continuous fun u : SUTwoTuple κ => (u i : Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_subtype_val.comp (continuous_apply i)
  exact (continuous_apply m).comp (CharacterVariety.toCoords.continuous_of_finiteDimensional.comp
    (((hi.star.mul continuous_const).mul hi).sub continuous_const))

/-- The orbits depend continuously on the tuples. -/
theorem continuous_pairOrbit :
    Continuous fun z : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) => pairOrbit z.1 z.2 := by
  refine continuous_matrix fun r l => ?_
  rcases hr : pairSlot r with i | i <;> simp only [pairOrbit, Matrix.submatrix_apply, hr, id]
  exacts [(continuous_orbitMatrix.comp continuous_fst).matrix_elem i l,
    (continuous_orbitMatrix.comp continuous_snd).matrix_elem i l]

/-- **Along a continuous family of times and tuples** the differentials vary continuously. -/
theorem continuousOn_pairDifferential_layerWord (T : Fin N → TwistCurve g)
    (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) {X : Type*} [TopologicalSpace X] {S : Set X}
    {u : X → Fin N → ℝ} {A B : X → SUTwoTuple (Fin g)} (hu : ContinuousOn u S)
    (hA : ContinuousOn A S) (hB : ContinuousOn B S) :
    ContinuousOn (fun x =>
      pairDifferential (layerWord T (u x) ∘ restriction wU) (restriction wV) (A x) (B x)) S := by
  obtain ⟨F, hF, hFx⟩ := exists_layerWord_extension T
  obtain ⟨W, hW, hWu⟩ := exists_contDiff_wordMap wU
  have hFW : ContDiff ℝ ∞ fun z : (Fin N → ℝ) × (Fin g → Fin 2 → Fin 2 → ℂ) => F (z.1, W z.2) :=
    hF.comp (contDiff_fst.prodMk (hW.comp contDiff_snd))
  have hL : Continuous fun z : (Fin N → ℝ) × SUTwoTuple (Fin g) =>
      differentialMatrix (layerWord T z.1 ∘ restriction wU) z.2 :=
    continuous_differentialMatrix_of_extension (φ := fun s => layerWord T s ∘ restriction wU)
      hFW fun s a => by rw [Function.comp_apply, restriction_eq_wordMap, hWu, hFx]
  refine continuousOn_pi.2 fun r => continuousOn_pi.2 fun c => ?_
  rcases hc : pairSlot c with i | i <;>
    simp only [pairDifferential, Matrix.submatrix_apply, hc, id, fromCols_apply_inl,
      fromCols_apply_inr, Matrix.neg_apply]
  · have h : ContinuousOn ((fun z : (Fin N → ℝ) × SUTwoTuple (Fin g) =>
        differentialMatrix (layerWord T z.1 ∘ restriction wU) z.2 r i) ∘ fun x => (u x, A x)) S :=
      Continuous.comp_continuousOn (hL.matrix_elem r i) (hu.prodMk hA)
    exact h
  · have h : ContinuousOn ((fun v : SUTwoTuple (Fin g) =>
        differentialMatrix (wordMap wV) v r i) ∘ B) S :=
      Continuous.comp_continuousOn ((continuous_differentialMatrix_wordMap wV).matrix_elem r i) hB
    exact h.neg

/-- The differential of the relator depends continuously on the tuple. -/
theorem continuous_relatorDifferential :
    Continuous fun x : SUTwoTuple (Fin g × Fin 2) => relatorDifferential x :=
  continuous_matrix fun l c =>
    (continuous_differentialMatrix_wordMap fun _ : Unit =>
      SurfaceWord.orientableWord g).matrix_elem ((), l) c

/-- A vanishing product of matrices gives a vanishing composite on Euclidean spaces. -/
theorem toEuclideanLin_toEuclideanLin_eq_zero {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix l m ℝ} {B : Matrix m n ℝ} (h : A * B = 0)
    (x : EuclideanSpace ℝ n) : toEuclideanLin A (toEuclideanLin B x) = 0 := by
  simp [toLpLin_apply, mulVec_mulVec, h]

/-- At the trivial tuple the orbit and the differential of the relator vanish. -/
theorem pairOrbit_one_and_relatorDifferential_one :
    pairOrbit (1 : SUTwoTuple (Fin g)) 1 = 0 ∧
      relatorDifferential (1 : SUTwoTuple (Fin g × Fin 2)) = 0 := by
  constructor
  · ext r l
    have h : ∀ i m, orbitMatrix (1 : SUTwoTuple (Fin g)) (i, m) l = 0 := fun i m => by
      rw [orbitMatrix_apply]; simp
    rcases hr : pairSlot r with ⟨i, m⟩ | ⟨i, m⟩ <;> simp [pairOrbit, hr, h]
  · ext l ⟨k, m⟩
    have h0 : exponentMatrix (fun _ : Unit => SurfaceWord.orientableWord g) () k = 0 := by
      rw [exponentMatrix, Matrix.of_apply, SurfaceWord.orientableWord, map_list_prod, List.map_ofFn,
        List.prod_eq_one fun z hz => ?_, toAdd_one]
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
      simp only [Function.comp_apply, map_commutatorElement]
      exact commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)
    rw [relatorDifferential_eq, differentialMatrix_wordMap_one]
    simp [h0]

namespace ConeData

variable {V₀ V₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [NormedAddCommGroup V₁]
  [InnerProductSpace ℝ V₁]
  {c : ConeData V₀ V₁ (EuclideanSpace ℝ (Fin 3)) (Slots g) (Slots g) (EuclideanSpace ℝ (Fin 3))}
  {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} {a b : SUTwoTuple (Fin g)} {t : ℤ}

/-- The transpose in a cone is the transposed matrix. -/
theorem Dt_eq_toEuclideanLin {M : Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ}
    (hD : c.D = toEuclideanLin M) : c.Dt = toEuclideanLin Mᵀ := by
  refine LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [c.inner_Dt, hD, ← conjTranspose_eq_transpose_of_trivial,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- The finite part in matrices. -/
theorem det_corner_eq {M : Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ}
    {O : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ}
    {R : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ} (hD : c.D = toEuclideanLin M)
    (hJ : c.J = toEuclideanLin O) (hR : c.R = toEuclideanLin R) :
    LinearMap.det c.corner = (fromBlocks (-Mᵀ) (-O) (-R) 0).det := by
  let B := (EuclideanSpace.basisFun ((Fin g × Fin 2) × Fin 3) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B c.corner]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [B, corner, LinearMap.toMatrix_apply, Dt_eq_toEuclideanLin hD, hJ, hR,
      toLpLin_apply]

/-- **The finite part at a meeting has its local sign.** -/
theorem sign_det_corner (hD : c.D = toEuclideanLin (pairDifferential f h a b))
    (hJ : c.J = toEuclideanLin (pairOrbit a b))
    (hR : c.R = toEuclideanLin (relatorDifferential (h b))) (H : HasLocalSign f h a b t) :
    (SignType.sign (LinearMap.det c.corner) : ℤ) = t := by
  obtain ⟨he, ⟨⟨-, -, hfR, hfJ⟩, -, -, hhR, hhJ⟩, hs⟩ := H
  rw [he] at hfR hfJ
  rw [det_corner_eq hD hJ hR]
  convert sign_det_neg_transpose_pairSystem hfJ hhJ hfR hhR hs using 4
  simp [pairSystem, pairDifferential, pairOrbit, fromBlocks_transpose, fromBlocks_neg]

/-- The finite part at a transverse meeting is injective. -/
theorem injective_corner (hD : c.D = toEuclideanLin (pairDifferential f h a b))
    (hJ : c.J = toEuclideanLin (pairOrbit a b))
    (hR : c.R = toEuclideanLin (relatorDifferential (h b))) (H : HasLocalSign f h a b t) :
    Injective c.corner := by
  have ht : t ≠ 0 := by
    obtain ⟨-, -, A, B, M, -, -, -, -, -, hd⟩ := H
    rcases hd with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hdet : LinearMap.det c.corner ≠ 0 := fun h0 => ht <| by
    rw [← sign_det_corner hD hJ hR H, h0, sign_zero, SignType.coe_zero]
  exact LinearMap.ker_eq_bot.1 (not_not.1 (mt LinearMap.det_eq_zero_iff_ker_ne_bot.2 hdet))

/-- **The sign at the trivial meeting**, beside a negative multiple of the identity. -/
theorem sign_det_trivial (hD : c.D = toEuclideanLin (pairDifferential (restriction wU)
    (restriction wV) 1 1)) {p : ℝ} (hp : 0 < p) :
    (SignType.sign (LinearMap.det ((-c.Dt).prodMap
        (-(p • (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _))))) : ℤ) =
      -((-1) ^ g * (homologyMatrix wU wV).det.sign) := by
  have hM : (-c.Dt) = Matrix.toLin (EuclideanSpace.basisFun _ ℝ).toBasis
      (EuclideanSpace.basisFun _ ℝ).toBasis
      (-(pairDifferential (restriction wU) (restriction wV) 1 1)ᵀ) := by
    rw [Dt_eq_toEuclideanLin hD, toEuclideanLin_eq_toLin_orthonormal, map_neg]
  have he : (-1 : ℝ) ^ Fintype.card ((Fin g × Fin 2) × Fin 3) = 1 :=
    Even.neg_one_pow ⟨3 * g, by simp; ring⟩
  rw [LinearMap.det_prodMap, hM, LinearMap.det_toLin, det_neg, he, one_mul, det_transpose,
    show -(p • (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)) = (-p) • LinearMap.id from
      (neg_smul _ _).symm, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace,
    Fintype.card_fin, mul_one]
  unfold pairDifferential
  rw [det_trivialBlock]
  have hp3 : SignType.sign ((-p) ^ 3) = -1 := sign_neg (Odd.pow_neg (by decide) (neg_neg_of_pos hp))
  rw [sign_mul, sign_mul, hp3, sign_pow, sign_pow]
  rcases lt_trichotomy (homologyMatrix wU wV).det 0 with hd | hd | hd <;>
    rcases Nat.even_or_odd g with hg | hg <;>
    simp [hd, hg.neg_one_pow, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, sign_neg,
      sign_pos, Int.cast_lt_zero]

end ConeData

end FarTopology.InstantonClosed.Casson

end
