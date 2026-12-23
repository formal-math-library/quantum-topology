import Canon.AlgebraicGeometry.Analytic.Comparison
import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.InfiniteAffine
import Canon.Lemmas.FurtherTheory.AnalyticPoints

/-!
# The infinite-dimensional affine space as an ind-variety

The pieces of the infinite-dimensional affine space are the spaces of complex points of the affine
spaces `𝔸ⁿ` over the complex numbers, and their inclusions are induced by the closed immersions
`𝔸ⁿ ⟶ 𝔸ⁿ⁺¹` on which the last coordinate is zero.

## Main definitions

* `ComplementaryLemmas.InfiniteAffine.scheme n`: the affine space over the complex numbers.
* `ComplementaryLemmas.InfiniteAffine.step n`: the closed immersion into the next one.
* `ComplementaryLemmas.InfiniteAffine.pieceHomeomorph n`: the complex points form the `n`-th piece.
-/

open AlgebraicGeometry CategoryTheory Topology
open AlgebraicGeometry.Scheme (ComplexPoints)
open StatementNotions.SchemePoints

noncomputable section

namespace ComplementaryLemmas.InfiniteAffine

/-- The affine space of dimension `n` over the complex numbers. -/
abbrev scheme (n : ℕ) : Scheme.{0} := Spec (.of (MvPolynomial (Fin n) ℂ))

/-- The structure map of the affine space. -/
abbrev structureMap (n : ℕ) : scheme n ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom MvPolynomial.C)

/-- The complex point of the affine space with given coordinates. -/
def point (n : ℕ) (a : Fin n → ℂ) : ComplexPoints (scheme n) (structureMap n) :=
  ⟨Spec.map (CommRingCat.ofHom (MvPolynomial.eval a)), by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c ↦ MvPolynomial.eval_C c)⟩

/-- The complex points of the affine space form `ℂⁿ`. -/
theorem exists_homeomorph_point (n : ℕ) : ∃ e : (Fin n → ℂ) ≃ₜ
    ComplexPoints (scheme n) (structureMap n), ∀ a, e a = point n a := by
  let X : Over (Spec (.of ℂ)) := Over.mk (structureMap n)
  let π : MvPolynomial (Fin n) ℂ →+* Γ(X.left, ⊤) := (Scheme.ΓSpecIso (.of _)).inv.hom
  have hπ : Function.Bijective π :=
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).commRingCatIsoToRingEquiv.symm.bijective
  have hC : π.comp MvPolynomial.C = constHom (X := X) ⊤ := by
    have h := congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := ℂ))))
    have e : X.hom.appLE ⊤ ⊤ (le_preimage_top ⊤) = X.hom.appTop := Scheme.Hom.appLE_eq_app _
    rw [constHom, e]
    exact h
  let c := chart (@isAffineOpen_top _ (inferInstanceAs (IsAffine (Spec _)))) hπ.2 hC
  let e : analyticPoints X ≃ₜ (Fin n → ℂ) :=
    (Homeomorph.Set.univ _).symm.trans <| (Homeomorph.setCongr pointsIn_top.symm).trans <|
      c.trans <| (Homeomorph.setCongr (Set.eq_univ_of_forall fun a q hq ↦ by
        rw [(injective_iff_map_eq_zero π).1 hπ.1 q hq, map_zero])).trans (Homeomorph.Set.univ _)
  refine ⟨e.symm, fun a ↦ (Homeomorph.symm_apply_eq e).2 (funext fun i ↦ Eq.symm ?_)⟩
  let φ := CommRingCat.ofHom (MvPolynomial.eval a)
  have h₁ : (Spec.map φ).appLE ⊤ ⊤ (fun _ _ ↦ trivial) = (Spec.map φ).appTop :=
    Scheme.Hom.appLE_eq_app _
  have h₂ := congrArg (fun ψ ↦ ψ.hom (π (MvPolynomial.X i))) (Scheme.ΓSpecIso_naturality φ)
  change ((Spec.map φ).appLE ⊤ ⊤ _ ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom (π (.X i)) = a i
  rw [h₁]
  refine h₂.trans ((congrArg φ.hom (congrArg (fun ψ ↦ ψ.hom (MvPolynomial.X i))
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv_hom_id)).trans ?_)
  exact MvPolynomial.eval_X i

/-- The inclusion of `ℂⁿ` is a homeomorphism onto the `n`-th piece. -/
theorem isClosedEmbedding_incl (n : ℕ) : IsClosedEmbedding (incl n) := by
  have hc : Continuous (incl n) :=
    continuous_def.2 fun s hs ↦ isOpen_iff.1 hs n
  have hl : Continuous fun (x : InfiniteAffine) (i : Fin n) ↦ x.1 i := by
    refine continuous_pi fun i ↦ continuous_def.2 fun s hs ↦ isOpen_iff.2 fun m ↦ ?_
    by_cases h : (i : ℕ) < m
    · have : incl m ⁻¹' ((fun x : InfiniteAffine ↦ x.1 i) ⁻¹' s) = (fun v ↦ v ⟨i, h⟩) ⁻¹' s := by
        ext v
        exact iff_of_eq (congrArg (· ∈ s) (dif_pos h))
      exact this ▸ hs.preimage (continuous_apply _)
    · have : incl m ⁻¹' ((fun x : InfiniteAffine ↦ x.1 i) ⁻¹' s) = (fun _ ↦ (0 : ℂ)) ⁻¹' s := by
        ext v
        exact iff_of_eq (congrArg (· ∈ s) (dif_neg h))
      exact this ▸ hs.preimage continuous_const
  have hi : Function.LeftInverse (fun (x : InfiniteAffine) (i : Fin n) ↦ x.1 i) (incl n) :=
    fun v ↦ funext fun i ↦ dif_pos i.2
  exact ⟨hi.isEmbedding hl hc, (range_incl n).symm ▸ isClosed_piece n⟩

/-- The complex points of the affine space form the `n`-th piece. -/
def pieceHomeomorph (n : ℕ) : ComplexPoints (scheme n) (structureMap n) ≃ₜ piece n :=
  (exists_homeomorph_point n).choose.symm.trans <|
    (isClosedEmbedding_incl n).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_incl n))

/-- The point with given coordinates in the infinite-dimensional affine space. -/
theorem pieceHomeomorph_point (n : ℕ) (a : Fin n → ℂ) :
    (pieceHomeomorph n (point n a) : InfiniteAffine) = incl n a := by
  rw [← (exists_homeomorph_point n).choose_spec a]
  exact congrArg (incl n) (Homeomorph.symm_apply_apply _ _)

/-- The closed immersion of an affine space into the next one, on which the last coordinate is
zero. -/
def step (n : ℕ) : scheme n ⟶ scheme (n + 1) :=
  Spec.map (CommRingCat.ofHom
    (MvPolynomial.aeval (R := ℂ) (Fin.snoc (α := fun _ ↦ _) MvPolynomial.X 0)).toRingHom)

instance (n : ℕ) : IsClosedImmersion (step n) := by
  refine IsClosedImmersion.spec_of_surjective _ fun q ↦ ⟨MvPolynomial.rename Fin.castSucc q, ?_⟩
  refine (MvPolynomial.aeval_rename _ _ q).trans ?_
  have : (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin n) ℂ) MvPolynomial.X 0 ∘ Fin.castSucc) =
      MvPolynomial.X := funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ _) _ _ i
  rw [this, MvPolynomial.aeval_X_left_apply]

/-- The closed immersion respects the structure maps. -/
theorem step_comp_structureMap (n : ℕ) : step n ≫ structureMap (n + 1) = structureMap n := by
  rw [step, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun c ↦ MvPolynomial.aeval_C _ c)

instance (n : ℕ) : LocallyOfFiniteType (structureMap n) :=
  HasRingHomProperty.Spec_iff.2 <| RingHom.finiteType_algebraMap.2
    (inferInstanceAs (Algebra.FiniteType ℂ (MvPolynomial (Fin n) ℂ)))

/-- The closed immersion adds the coordinate zero. -/
theorem point_comp_step (n : ℕ) (a : Fin n → ℂ) :
    (point n a).1 ≫ step n = (point (n + 1) (Fin.snoc a 0)).1 := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_)
  · change MvPolynomial.eval a (MvPolynomial.aeval _ (MvPolynomial.C c)) =
      MvPolynomial.eval _ (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    exact MvPolynomial.eval_C c
  · change MvPolynomial.eval a (MvPolynomial.aeval _ (MvPolynomial.X i)) =
      MvPolynomial.eval _ (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.snoc_last, map_zero]
    | cast i => rw [Fin.snoc_castSucc, Fin.snoc_castSucc, MvPolynomial.eval_X]

/-- The closed immersions induce the inclusions of the pieces. -/
theorem pieceHomeomorph_step (n : ℕ) (p : ComplexPoints (scheme n) (structureMap n)) :
    (pieceHomeomorph (n + 1) ⟨p.1 ≫ step n, by
      rw [Category.assoc, step_comp_structureMap, p.2]⟩ : InfiniteAffine) =
        pieceHomeomorph n p := by
  obtain ⟨e, he⟩ := exists_homeomorph_point n
  obtain ⟨a, rfl⟩ : ∃ a, point n a = p := ⟨e.symm p, by rw [← he, e.apply_symm_apply]⟩
  have h : (⟨(point n a).1 ≫ step n, by
      rw [Category.assoc, step_comp_structureMap, (point n a).2]⟩ :
      ComplexPoints (scheme (n + 1)) (structureMap (n + 1))) = point (n + 1) (Fin.snoc a 0) :=
    Subtype.ext (point_comp_step n a)
  rw [h, pieceHomeomorph_point, pieceHomeomorph_point]
  refine Subtype.ext (funext fun i ↦ ?_)
  simp only [incl]
  by_cases hi : i < n
  · rw [dif_pos (by omega), dif_pos hi]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℂ) 0 a ⟨i, hi⟩
  · rw [dif_neg hi]
    split_ifs with h
    · obtain rfl : i = n := by omega
      exact Fin.snoc_last (α := fun _ ↦ ℂ) 0 a
    · rfl

end ComplementaryLemmas.InfiniteAffine
