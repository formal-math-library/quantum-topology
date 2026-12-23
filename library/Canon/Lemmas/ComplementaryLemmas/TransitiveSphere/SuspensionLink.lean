import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransitiveSphere.Spectra
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge

/-!
# The suspension spectrum of a global classifying space in coordinates

For a representation of a group `G` on `V = ℝᵏ` the spectrum in coordinates that belongs to the
suspension spectrum `Σ^∞_+ L_{G,V}` has the level `Sⁿ ∧ (L(ℝᵏ, ℝⁿ)/G)₊` at `n`, where `L(ℝᵏ, ℝⁿ)`
is the space of `n × k` matrices `M` with `Mᵀ M = 1`.

## Main definitions

* `ComplementaryLemmas.TransitiveSphere.matrixEmbedding n k`: these matrices are the isometric
  embeddings `ℝᵏ → ℝⁿ`.
* `ComplementaryLemmas.TransitiveSphere.semifreeSuspension ρ`: the description of the levels.
-/

open CategoryTheory CoordinateFreeOrthogonalSpectrum OrthogonalSpectrum Topology
open scoped OnePoint Matrix

noncomputable section

namespace ComplementaryLemmas.TransitiveSphere

/-- A matrix `M` preserves the norm exactly if `Mᵀ M = 1`. -/
theorem norm_toEuclideanLin_iff {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) :
    (∀ v, ‖M.toEuclideanLin v‖ = ‖v‖) ↔ Mᴴ * M = 1 := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self
    (LinearMap.toContinuousLinearMap M.toEuclideanLin)).trans ?_
  rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← ContinuousLinearMap.coe_inj, ← (Matrix.toLpLin 2 2).injective.eq_iff,
    Matrix.toLpLin_mul (q := 2), Matrix.toLpLin_one]
  rfl

variable (n k : ℕ)

/-- The space of `n × k` matrices `M` with `Mᵀ M = 1` is the space of isometric embeddings
`ℝᵏ → ℝⁿ`. -/
def matrixEmbedding : {M : Matrix (Fin n) (Fin k) ℝ // Mᴴ * M = 1} ≃ₜ
    {φ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) // ∀ v, ‖φ v‖ = ‖v‖} :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin k)).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.toHomeomorph.subtype fun M =>
      (norm_toEuclideanLin_iff M).symm

/-- The point `w ∧ M` of `Sⁿ ∧ L(ℝᵏ, ℝⁿ)₊`, for `w` in `Sⁿ` and a matrix `M` with `Mᵀ M = 1`. -/
def embeddingPoint (w : OnePoint (Fin n → ℝ)) (M : {M : Matrix (Fin n) (Fin k) ℝ // Mᴴ * M = 1}) :
    OnePoint (EmbeddingProduct (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin n))) :=
  OnePoint.map (fun a => (matrixEmbedding n k M, WithLp.toLp 2 a)) w

/-- The matrices `M` with `Mᵀ M = 1` form a compact space. -/
theorem compactSpace_matrixEmbedding :
    CompactSpace {M : Matrix (Fin n) (Fin k) ℝ // Mᴴ * M = 1} := by
  have h := (isClosed_isCompact_product (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin n)) 0).2
  refine ⟨((h.image continuous_fst).image (matrixEmbedding n k).symm.continuous).of_isClosed_subset
    isClosed_univ fun M _ => ⟨matrixEmbedding n k M, ⟨(matrixEmbedding n k M, 0), ?_, rfl⟩, ?_⟩⟩
  · exact norm_zero.le
  · exact (matrixEmbedding n k).symm_apply_apply M

/-- The map `(w, M) ↦ w ∧ M` is continuous. -/
theorem continuous_embeddingPoint : Continuous fun q : OnePoint (Fin n → ℝ) ×
    {M : Matrix (Fin n) (Fin k) ℝ // Mᴴ * M = 1} => embeddingPoint n k q.1 q.2 := by
  have := compactSpace_matrixEmbedding n k
  refine (OrthogonalEmbeddingSpace.continuous_prod_of_proper
    (F := fun q => q.2.elim ∞ (embeddingPoint n k q.1))
    (f := fun q => (matrixEmbedding n k q.2, WithLp.toLp 2 q.1))
    (((matrixEmbedding n k).continuous.comp continuous_snd).prodMk
      ((PiLp.continuous_toLp 2 _).comp continuous_fst)) (fun _ _ => rfl)
    (fun y => by cases y <;> rfl) (fun _ => rfl) fun K hK => ?_).comp
      (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd))
  have h := (hK.image continuous_snd).image (PiLp.continuous_ofLp 2 fun _ : Fin n => ℝ)
  exact ⟨_, Set.univ, h.isClosed, h, isClosed_univ, isCompact_univ, fun a M hM =>
    ⟨⟨_, ⟨_, hM, rfl⟩, rfl⟩, trivial⟩⟩

variable {n k} {G : Type} [Group G] (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ)

/-- The point `w ∧ [M]` of `Sⁿ ∧ (L(ℝᵏ, ℝⁿ)/G)₊`. -/
def orbitPoint (n : ℕ) (w : OnePoint (Fin n → ℝ)) :
    embOrbits ρ n → EmbeddingLevel (EuclideanSpace ℝ (Fin n)) (isometryForm ρ) :=
  Quot.map (embeddingPoint n k w) fun M N ⟨g, hg⟩ => ⟨g, by
    induction w using OnePoint.rec with
    | infty => rfl
    | coe a =>
      refine congrArg OnePoint.some (Prod.ext (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
        rfl)
      change WithLp.toLp 2 (N.1 *ᵥ WithLp.ofLp v) =
        WithLp.toLp 2 (M.1 *ᵥ ((ρ g).1 *ᵥ WithLp.ofLp v))
      rw [hg, Matrix.mulVec_mulVec]⟩

/-- A continuous map on `A × B`, extended to `A × (B ⊔ pt)` by a constant, is continuous. -/
theorem continuous_elim_prod {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A → B → C} (c : C) (hf : Continuous fun q : A × B => f q.1 q.2) :
    Continuous fun q : A × (B ⊕ Unit) => Sum.elim (f q.1) (fun _ => c) q.2 := by
  convert (hf.sumElim (g := fun _ : A × Unit => c) continuous_const).comp
    Homeomorph.prodSumDistrib.continuous using 1
  funext ⟨a, b⟩
  cases b <;> rfl

/-- The map `Sⁿ × L(ℝᵏ, ℝⁿ)₊ → Sⁿ ∧ L(ℝᵏ, ℝⁿ)₊` is a quotient map. -/
theorem isQuotientMap_embeddingPoint (n k : ℕ) : IsQuotientMap fun q : OnePoint (Fin n → ℝ) ×
    ({M : Matrix (Fin n) (Fin k) ℝ // Mᴴ * M = 1} ⊕ Unit) =>
      Sum.elim (embeddingPoint n k q.1) (fun _ => ∞) q.2 := by
  have := compactSpace_matrixEmbedding n k
  have := (matrixEmbedding n k).compactSpace
  have hc := continuous_elim_prod ∞ (continuous_embeddingPoint n k)
  refine hc.isClosedMap.isQuotientMap hc fun y => ?_
  induction y using OnePoint.rec with
  | infty => exact ⟨(∞, Sum.inr ()), rfl⟩
  | coe p =>
    refine ⟨(OnePoint.some (WithLp.ofLp p.2), Sum.inl ((matrixEmbedding n k).symm p.1)), ?_⟩
    exact congrArg OnePoint.some (Prod.ext ((matrixEmbedding n k).apply_symm_apply p.1) rfl)

/-- A point `w ∧ [M]` other than the base point determines `w` and the orbit `[M]`. -/
def orbitPointInv (n : ℕ) : EmbeddingLevel (EuclideanSpace ℝ (Fin n)) (isometryForm ρ) →
    Option ((Fin n → ℝ) × embOrbits ρ n) :=
  Quot.lift (fun y => y.elim none fun p =>
    Option.some (WithLp.ofLp p.2, Quot.mk _ ((matrixEmbedding n k).symm p.1))) fun x y ⟨g, hg⟩ => by
      subst hg
      induction x using OnePoint.rec with
      | infty => rfl
      | coe p =>
        refine congrArg (fun c => Option.some (WithLp.ofLp p.2, c)) (Quot.sound ⟨g, ?_⟩)
        refine (Matrix.toLpLin_symm_comp 2 2 2 p.1.1.toLinearMap
          (isometryForm ρ g).toLinearEquiv.toLinearMap).trans (congrArg (_ * ·) ?_)
        exact (Matrix.toLpLin 2 2).symm_apply_eq.2 rfl

/-- The map `(w, [M]) ↦ w ∧ [M]` is continuous. -/
theorem continuous_orbitPoint (n : ℕ) :
    Continuous fun q : OnePoint (Fin n → ℝ) × embOrbits ρ n => orbitPoint ρ n q.1 q.2 :=
  isQuotientMap_quot_mk.continuous_lift_prod_right
    (g := fun q : OnePoint (Fin n → ℝ) × embOrbits ρ n => orbitPoint ρ n q.1 q.2)
      (continuous_quot_mk.comp (continuous_embeddingPoint n k))

/-- The spectrum in coordinates of `Σ^∞_+ L_{G,V}`, `V = ℝᵏ`, has the levels
`Sⁿ ∧ (L(ℝᵏ, ℝⁿ)/G)₊`, on which `O(n)` acts by `A (w ∧ [M]) = A w ∧ [A M]`. -/
def semifreeSuspension : SemifreeSuspension.{0} ρ where
  spectrum := toOrthogonalSpectrum.obj (embeddingSuspension (V := euclid k) (isometryForm ρ))
  pt := orbitPoint ρ
  continuous_pt := continuous_orbitPoint ρ
  pt_infty n c := by
    obtain ⟨M⟩ := c
    rfl
  bijective n := by
    refine Function.bijective_iff_has_inverse.2 ⟨orbitPointInv ρ n, fun q => ?_, fun x => ?_⟩
    · rcases q with _ | ⟨a, ⟨M⟩⟩
      · rfl
      · exact congrArg (fun M => Option.some (a, Quot.mk _ M))
          ((matrixEmbedding n k).symm_apply_apply M)
    · obtain ⟨y⟩ := x
      induction y using OnePoint.rec with
      | infty => rfl
      | coe p =>
        exact congrArg (fun φ => Quot.mk _ (OnePoint.some (φ, p.2)))
          ((matrixEmbedding n k).apply_symm_apply p.1)
  isQuotientMap n := by
    have hq : IsQuotientMap fun q : OnePoint (Fin n → ℝ) ×
        ({M : Matrix (Fin n) (Fin k) ℝ // Mᴴ * M = 1} ⊕ Unit) =>
          Sum.elim (orbitPoint ρ n q.1) (fun _ => Quot.mk _ ∞) (q.2.map (Quot.mk _) id) := by
      convert! (isQuotientMap_quot_mk (r := fun x y : OnePoint (EmbeddingProduct
        (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin n))) => ∃ g, y = OnePoint.map
          (.precomp (isometryForm ρ g)) x)).comp (isQuotientMap_embeddingPoint n k) using 1
      funext ⟨w, c⟩
      cases c <;> rfl
    exact IsQuotientMap.of_comp (f := Prod.map id (Sum.map (Quot.mk _) id))
      (continuous_id.prodMap (continuous_quot_mk.sumMap continuous_id))
      (continuous_elim_prod _ (continuous_orbitPoint ρ n)) hq
  act_pt n A w M N h := by
    induction w using OnePoint.rec with
    | infty => rfl
    | coe a =>
      refine congrArg (fun z => Quot.mk _ (OnePoint.some z))
        (Prod.ext (Subtype.ext (ContinuousLinearMap.ext fun v => ?_)) (add_zero _))
      change WithLp.toLp 2 (A.1 *ᵥ (M.1 *ᵥ WithLp.ofLp v)) = WithLp.toLp 2 (N.1 *ᵥ WithLp.ofLp v)
      rw [h, Matrix.mulVec_mulVec]
  σ_pt n p l h w v M N hM hN := by
    refine congrArg (fun z => Quot.mk _ (OnePoint.some z))
      (Prod.ext (Subtype.ext (ContinuousLinearMap.ext fun x => PiLp.ext fun j => ?_))
        (PiLp.ext fun j => ?_))
    · change blockVec h (M.1 *ᵥ WithLp.ofLp x) 0 j = (N.1 *ᵥ WithLp.ofLp x) j
      subst h
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa [blockVec, Matrix.mulVec, dotProduct] using
          Finset.sum_congr rfl fun j _ => congrArg (· * x j) (hM i j).symm
      · simpa [blockVec, Matrix.mulVec, dotProduct] using
          (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (hN i j) (x j)).symm
    · change blockVec h w 0 j + blockVec h 0 v j = blockVec h w v j
      simp only [blockVec_apply]
      split_ifs <;> simp

end ComplementaryLemmas.TransitiveSphere
