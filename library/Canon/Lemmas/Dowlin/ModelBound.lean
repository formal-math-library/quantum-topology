/-
A cube model bounds the homology of its reduction at a variable by reduced Khovanov homology.
-/
import Canon.Lemmas.Dowlin.ModelPage

/-!
# The bound of a cube model

The homology of a cube model modulo the variable of a marked arc, in degree `a`, is at most as
large as reduced Khovanov homology at `q - 2 h = 2 a + s`, for one shift `s`: the finite pieces of
the model are filtered by the height, and the second page of this filtration is the homology of
the `δ`-graded piece of the reduced Khovanov complex.

## Main results

* `Dowlin.CubeModel.nonempty_pieceHomology_equiv`: the homology in the finite pieces.
* `Dowlin.CubeModel.finrank_pieceHomology_le`: the bound.
-/

open MvPolynomial Finset Function Matrix KhovanovB MonomialGenerators
open scoped DirectSum

namespace Dowlin.CubeModel

variable {D : Diagram.PD} {ι σ : Type} [Fintype ι] [Fintype σ] (M : CubeModel D ι σ) (i : ι)

omit [Fintype ι] [Fintype σ] in
/-- The coefficients of the image of a polynomial under `generatorMap`. -/
theorem generatorMap_apply [Finite ι] (y z : σ) (m e : ι → ℕ) (P : MvPolynomial ι ℚ)
    [Decidable (z = y)] :
    generatorMap y m P (z, e) = if z = y then
      coeff (Finsupp.equivFunOnFinite.symm e) (monomial (Finsupp.equivFunOnFinite.symm m) 1 * P)
        else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial f c =>
    rw [generatorMap_monomial, monomial_mul, one_mul, coeff_monomial, Finsupp.single_apply]
    have hiff : m + ⇑f = e ↔
        Finsupp.equivFunOnFinite.symm m + f = Finsupp.equivFunOnFinite.symm e := by
      constructor
      · intro h
        exact DFunLike.coe_injective (by simpa using h)
      · intro h
        simpa using congrArg DFunLike.coe h
    by_cases h : z = y
    · subst h
      simp [hiff]
    · simp [h, Ne.symm h]
  | add p q hp hq =>
    rw [map_add, Finsupp.add_apply, hp, hq, mul_add, coeff_add]
    split_ifs <;> simp

/-- The chains on the generators of degree `a` among all chains. -/
noncomputable def emb (a : ℤ) : (M.Gen i a → ℚ) →ₗ[ℚ] ((σ × (ι → ℕ)) →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ Subtype.val ∘ₗ
    (Finsupp.linearEquivFunOnFinite ℚ ℚ (M.Gen i a)).symm.toLinearMap

/-- The chains of the generators are the piece of degree `a` free of the variable. -/
theorem range_emb (a : ℤ) :
    LinearMap.range (M.emb i a) = piece ℚ M.pieceDegree {i} a := by
  have h : {p : σ × (ι → ℕ) | (∀ j ∈ ({i} : Finset ι), p.2 j = 0) ∧ M.pieceDegree p = a} =
      Subtype.val '' (Set.univ : Set (M.Gen i a)) := by
    rw [Set.image_univ, Subtype.range_coe_subtype]
    ext p
    simp
  rw [emb, LinearEquiv.range_comp, piece, h, ← Finsupp.lmapDomain_supported,
    Finsupp.supported_univ, Submodule.map_top]

/-- The value of an embedded chain at a generator. -/
theorem emb_apply_gen {a : ℤ} (x : M.Gen i a → ℚ) (q : M.Gen i a) : M.emb i a x q.1 = x q :=
  Finsupp.mapDomain_apply Subtype.val_injective _ q

/-- The embedded chains are faithful. -/
theorem emb_injective (a : ℤ) : Function.Injective (M.emb i a) :=
  fun x y h => funext fun q => by rw [← M.emb_apply_gen i x q, h, M.emb_apply_gen i y q]

variable [DecidableEq ι]

/-- The operator of the model modulo the variable is the matrix between the finite pieces. -/
theorem polyOp_emb {a b : ℤ} (h : b + 1 = a) (x : M.Gen i a → ℚ) :
    polyOp (M.matrix.map (killHom {i})) (M.emb i a x) =
      M.emb i b (x ᵥ* M.pieceMatrix i a b) := by
  classical
  have key : ∀ p : M.Gen i a, polyOp (M.matrix.map (killHom {i})) (M.emb i a (Pi.single p 1)) =
      M.emb i b ((Pi.single p 1 : M.Gen i a → ℚ) ᵥ* M.pieceMatrix i a b) := fun p => by
    have hpiece : polyOp (M.matrix.map (killHom {i})) (M.emb i a (Pi.single p 1)) ∈
        piece ℚ M.pieceDegree {i} b := by
      rw [show b = a + -1 by omega]
      refine polyOp_mem_piece (M.isShift.killHom {i}) {i} ?_ a ?_
      · ext y z
        simp [killHom_killHom]
      · rw [show (fun p : σ × (ι → ℕ) => M.degree p.1 - ∑ j, (p.2 j : ℤ)) = M.pieceDegree from rfl,
          ← range_emb]
        exact ⟨_, rfl⟩
    obtain ⟨y, hy⟩ := (M.range_emb i b).symm ▸ hpiece
    rw [← hy]
    refine congrArg _ (funext fun q => ?_)
    rw [← M.emb_apply_gen i y q, hy, Matrix.single_one_vecMul]
    have hp : M.emb i a (Pi.single p 1) = Finsupp.single p.1 1 := by
      rw [emb, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Finsupp.linearEquivFunOnFinite_symm_single, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
    rw [hp, polyOp_single, one_smul, Finsupp.finsetSum_apply]
    rw [Fintype.sum_eq_single q.1.1 fun z hz => by rw [generatorMap_apply, if_neg (Ne.symm hz)],
      generatorMap_apply, if_pos rfl, Matrix.map_apply]
    show _ = coeff _ _
    generalize M.matrix p.1.1 q.1.1 = P
    induction P using MvPolynomial.induction_on' with
    | monomial f c =>
      rw [killHom_monomial]
      split_ifs with hf
      · rfl
      · rw [mul_zero, coeff_zero, monomial_mul, one_mul, coeff_monomial, if_neg]
        intro he
        have := DFunLike.congr_fun he i
        simp only [Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm, p.2.1, q.2.1,
          zero_add] at this
        exact hf (by simpa using this)
    | add P Q hP hQ => rw [map_add, mul_add, mul_add, coeff_add, coeff_add, hP, hQ]
  have hlin : polyOp (M.matrix.map (killHom {i})) ∘ₗ M.emb i a =
      M.emb i b ∘ₗ (M.pieceMatrix i a b).vecMulLinear := LinearMap.pi_ext' fun p =>
    LinearMap.ext_ring (by simpa using key p)
  exact LinearMap.congr_fun hlin x

/-- **The homology in the finite pieces.** -/
theorem nonempty_pieceHomology_equiv (a : ℤ) :
    Nonempty ((↥(LinearMap.ker (M.pieceMatrix i a (a - 1)).vecMulLinear) ⧸
        (LinearMap.range (M.pieceMatrix i (a + 1) a).vecMulLinear).comap
          (LinearMap.ker (M.pieceMatrix i a (a - 1)).vecMulLinear).subtype) ≃ₗ[ℚ]
      pieceHomology (polyOp (M.matrix.map (killHom {i}))) M.pieceDegree (-1) {i} a) := by
  set d := polyOp (M.matrix.map (killHom {i}))
  set B := (M.pieceMatrix i a (a - 1)).vecMulLinear
  set A := (M.pieceMatrix i (a + 1) a).vecMulLinear
  have hdB : ∀ x, d (M.emb i a x) = M.emb i (a - 1) (B x) := fun x =>
    M.polyOp_emb i (by ring) x
  have hdA : ∀ x, d (M.emb i (a + 1) x) = M.emb i a (A x) := fun x => M.polyOp_emb i rfl x
  have hcyc : (LinearMap.ker B).map (M.emb i a) =
      SubquotientHomology.cyclesIn d (piece ℚ M.pieceDegree {i} a) := by
    rw [← range_emb]
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact SubquotientHomology.mem_cyclesIn.2
        ⟨by rw [hdB, LinearMap.mem_ker.1 hx, map_zero], x, rfl⟩
    · intro hv
      obtain ⟨h0, x, rfl⟩ := SubquotientHomology.mem_cyclesIn.1 hv
      rw [hdB] at h0
      exact ⟨x, M.emb_injective i _ (h0.trans (map_zero _).symm), rfl⟩
  refine ⟨Submodule.Quotient.equiv _ _
    ((Submodule.equivMapOfInjective _ (M.emb_injective i a) _).trans (LinearEquiv.ofEq _ _ hcyc))
    ?_⟩
  ext ⟨v, hv⟩
  rw [SubquotientHomology.mem_boundariesIn]
  rw [show piece ℚ M.pieceDegree {i} (a - -1) = LinearMap.range (M.emb i (a + 1)) by
    rw [range_emb, sub_neg_eq_add]]
  constructor
  · rintro ⟨x, ⟨z, hz⟩, hxv⟩
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    rw [hdA]
    exact (congrArg (M.emb i a) hz).trans (congrArg Subtype.val hxv)
  · rintro ⟨_, ⟨z, rfl⟩, hzv⟩
    rw [hdA] at hzv
    obtain ⟨x, hx, rfl⟩ := hcyc.symm ▸ hv
    exact ⟨⟨x, hx⟩, ⟨z, M.emb_injective i a hzv⟩, Subtype.ext rfl⟩

/-- **The bound.**  The homology of a cube model modulo the variable of the marked arc is at most
reduced Khovanov homology, in every degree, up to one shift of `q - 2 h`. -/
theorem finrank_pieceHomology_le (o : D.Orientation) (p : D.Edge)
    (hp : ∃ u : ℚ, u ≠ 0 ∧ M.arcs (X i) = MvPolynomial.C u * X p) (a : ℤ) :
    Module.finrank ℚ
        (pieceHomology (polyOp (M.matrix.map (killHom {i}))) M.pieceDegree (-1) {i} a) ≤
      Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = 2 * a +
          ((univ.filter fun e : Fin D.numCrossings => D.sign o e = 1).card - 1 - M.shift)},
        reducedHomology ℚ D o p hq.1.1 hq.1.2) := by
  classical
  obtain ⟨pg, hmem, hsurj, hker, hd⟩ := M.exists_pageMap i p hp
  obtain ⟨e⟩ := M.nonempty_pieceHomology_equiv i a
  rw [← e.finrank_eq, show 2 * a +
      (((univ.filter fun e : Fin D.numCrossings => D.sign o e = 1).card : ℤ) - 1 - M.shift) =
    (2 * a - M.shift) + (univ.filter fun e : Fin D.numCrossings => D.sign o e = 1).card - 1
    by ring, ← finrank_deltaPiece_homology p o]
  have hA : ∀ {a b : ℤ} (x : M.Gen i a) (y : M.Gen i b),
      M.pieceMatrix i a b x y ≠ 0 → M.genHeight i x ≤ M.genHeight i y := M.genHeight_le i
  have hAB := fun (a b c : ℤ) (h : b + 1 = a) => M.pieceMatrix_mul_pieceMatrix i (c := c) h
  -- the pages at the three degrees
  let P := deltaPiece D p (2 * a - M.shift)
  let P' := deltaPiece D p (2 * a - M.shift + 2)
  let P'' := deltaPiece D p (2 * a - M.shift - 2)
  let dA : P' →ₗ[ℚ] P := (reducedDifferential ℚ D p).restrict fun f hf =>
    reducedDifferential_mem_deltaPiece p (show (2 * a - M.shift) + 2 = 2 * a - M.shift + 2 by ring) hf
  let dB : P →ₗ[ℚ] P'' := (reducedDifferential ℚ D p).restrict fun f hf =>
    reducedDifferential_mem_deltaPiece p (show (2 * a - M.shift - 2) + 2 = 2 * a - M.shift by ring) hf
  let pI : LinearMap.ker (heightPart (M.genHeight i) (M.genHeight i) 0
      (M.pieceMatrix i (a + 1) a)).vecMulLinear →ₗ[ℚ] P' :=
    (pg (a + 1) ∘ₗ Submodule.subtype _).codRestrict P' fun x => by
      have := hmem (a + 1) a rfl x.1 x.2
      rwa [show 2 * (a + 1) - M.shift = 2 * a - M.shift + 2 by ring] at this
  let pJ : LinearMap.ker (heightPart (M.genHeight i) (M.genHeight i) 0
      (M.pieceMatrix i a (a - 1))).vecMulLinear →ₗ[ℚ] P :=
    (pg a ∘ₗ Submodule.subtype _).codRestrict P fun x => hmem a (a - 1) (by ring) x.1 x.2
  let pL : LinearMap.ker (heightPart (M.genHeight i) (M.genHeight i) 0
      (M.pieceMatrix i (a - 1) (a - 2))).vecMulLinear →ₗ[ℚ] P'' :=
    (pg (a - 1) ∘ₗ Submodule.subtype _).codRestrict P'' fun x => by
      have := hmem (a - 1) (a - 2) (by ring) x.1 x.2
      rwa [show 2 * (a - 1) - M.shift = 2 * a - M.shift - 2 by ring] at this
  have hpI : Surjective pI := fun f => by
    obtain ⟨x, hx, hxf⟩ := hsurj (a + 1) a rfl f.1 (by
      rw [show 2 * (a + 1) - M.shift = 2 * a - M.shift + 2 by ring]; exact f.2)
    exact ⟨⟨x, hx⟩, Subtype.ext hxf⟩
  have hpJ : Surjective pJ := fun f => by
    obtain ⟨x, hx, hxf⟩ := hsurj a (a - 1) (by ring) f.1 f.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxf⟩
  refine (Matrix.finrank_homology_le_secondPage (hI := M.genHeight i) (hJ := M.genHeight i)
    (hL := M.genHeight i) hA hA (hAB (a + 1) a (a - 1) rfl) dA dB pI hpI pJ hpJ
    (fun z => Subtype.ext_iff.trans (hker (a + 1) a (a - 1) rfl (by ring) z.1 z.2)) _ pL
    (heightPart_mem_ker hA hA (hAB a (a - 1) (a - 2) (by ring))).1
    (fun z => Subtype.ext_iff.trans (hker a (a - 1) (a - 2) (by ring) (by ring) z.1 z.2))
    (fun x => Subtype.ext (hd (a + 1) a rfl x.1 x.2))
    fun y => ⟨(heightPart_mem_ker hA hA (hAB a (a - 1) (a - 2) (by ring))).2 y,
      Subtype.ext (hd a (a - 1) (by ring) y.1 y.2).symm⟩).trans (le_of_eq ?_)
  -- the homology of the restricted differentials is that in the piece
  have hk : (LinearMap.ker dB).map P.subtype = LinearMap.ker (reducedDifferential ℚ D p) ⊓ P := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨congrArg Subtype.val hg, g.2⟩
    · rintro ⟨hf, hfP⟩
      exact ⟨⟨f, hfP⟩, Subtype.ext hf, rfl⟩
  refine (Submodule.Quotient.equiv _ _ ((Submodule.equivMapOfInjective _ P.injective_subtype _).trans
    (LinearEquiv.ofEq _ _ hk)) ?_).finrank_eq
  ext ⟨f, hf⟩
  constructor
  · rintro ⟨g, ⟨z, hz⟩, hgf⟩
    exact ⟨z.1, z.2, (congrArg Subtype.val hz).trans (congrArg Subtype.val hgf)⟩
  · rintro ⟨z, hz, hzf⟩
    exact ⟨⟨⟨f, hf.2⟩, Subtype.ext hf.1⟩, ⟨⟨z, hz⟩, Subtype.ext hzf⟩, Subtype.ext rfl⟩

end Dowlin.CubeModel
