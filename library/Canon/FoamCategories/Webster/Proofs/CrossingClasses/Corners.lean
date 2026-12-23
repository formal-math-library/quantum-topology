import Canon.FoamCategories.Webster.Proofs.CrossingClasses.Series
import Canon.FoamCategories.Webster.Proofs.RedKLR.Degrees
import Canon.FoamCategories.Webster.Proofs.RedKLR.Violated
import Canon.FoamCategories.Webster.Proofs.RedOrder.RedProjection
import Canon.FoamCategories.Webster.Proofs.RedOrder.Symmetry

/-!
# The corners of the bimodule of a crossing

The map of the crossing identifies `B̃_w` with the diagrams between two orders of the red colours,
and its violated diagrams with those that begin with a black colour. So a corner `e(t) B e(s)` of
the bimodule of the crossing is, degree by degree, the corner of two colour sequences modulo red
dots, the degree shifted by the pairing of the two labels.

## Main results

* `FloerLinks.Webster.hasCrossingCorners`
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster

universe u v

open Canon.Stendhal (RedAlgebra redIdeal redQuotientMap extParams redContent)
open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLRAlgebra (lo hi)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

/-- Maps with the same kernel send a space onto spaces of the same dimension. -/
theorem finrank_map_eq_of_ker_eq {k V V₁ V₂ : Type*} [Field k] [AddCommGroup V] [Module k V]
    {_ : AddCommGroup V₁} {_ : Module k V₁} [AddCommGroup V₂] [Module k V₂] (f : V →ₗ[k] V₁)
    (g : V →ₗ[k] V₂) (h : ∀ x, f x = 0 ↔ g x = 0) (W : Submodule k V) :
    Module.finrank k (W.map f) = Module.finrank k (W.map g) := by
  have hk : LinearMap.ker (f.domRestrict W) = LinearMap.ker (g.domRestrict W) :=
    Submodule.ext fun x => h x.1
  rw [← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  exact ((f.domRestrict W).quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans
    (g.domRestrict W).quotKerEquivRange)).finrank_eq

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [hQ : Fact (IsParameterPolynomials C Q)]
  [NeZero D] {l : ℕ} {lam : Fin l → I → ℕ} {i : Fin (l - 1)} {ν : Multiset I}
  {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

variable (C Q D lam i ν) in
/-- The part of `B̃_w` of a degree in units of `1 / D`. -/
abbrev localPiece (j : ℤ) : Submodule k (LocalWQuotient Q lam (crossingPerm i) ν) :=
  (WStendhalModule.degreePiece k lam (crossingPerm i) ν
    (fun x => crossingDegree C D lam i x.2.2) j).map LocalWQuotient.mk

variable (C Q D lam i ν) in
/-- `B̃_w` onto the bimodule of the crossing. -/
def toCrossing : LocalWQuotient Q lam (crossingPerm i) ν →ₗ[k]
    RestrictScalars k (TensorProductAlgebra Q lam ν) (crossingBimodule C D Q lam i ν).carrier where
  toFun y := BraidingBimodule.mk Q lam (crossingPerm i) ν y
  map_add' := map_add _
  map_smul' r y := by
    show BraidingBimodule.mk Q lam (crossingPerm i) ν (r • y) =
      algebraMap k (TensorProductAlgebra Q lam ν) r •
        BraidingBimodule.mk Q lam (crossingPerm i) ν y
    rw [map_smul, Algebra.algebraMap_eq_smul_one, BraidingBimodule.smul_top_smul, one_smul]

/-- The pieces of the bimodule of the crossing come from those of `B̃_w`. -/
theorem deg_crossingBimodule (j : ℤ) (p : (crossingBimodule C D Q lam i ν).carrier) :
    p ∈ (crossingBimodule C D Q lam i ν).deg j ↔
      ∃ y ∈ localPiece C Q D lam i ν j, toCrossing C Q D lam i ν y = p := by
  show p ∈ BraidingBimodule.degreePiece Q lam (crossingPerm i) ν
    (fun x => crossingDegree C D lam i x.2.2) j ↔ _
  rw [BraidingBimodule.degreePiece, ← Set.image_image (BraidingBimodule.mk Q lam (crossingPerm i) ν),
    ← Set.image_image (LocalWQuotient.mk (Q := Q) (lam := lam) (w := crossingPerm i) (ν := ν)),
    Submodule.span_image, Submodule.span_image]
  rfl

omit hQ in
/-- The pieces of `B̃_w` span it. -/
theorem iSup_localPiece : ⨆ j, localPiece C Q D lam i ν j = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  induction x using WStendhalModule.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
  | smul x c =>
    rw [map_smul]
    exact Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem (crossingDegree C D lam i x.2.2)
      ⟨_, Submodule.subset_span ⟨x, rfl, rfl⟩, rfl⟩)

omit hQ in
/-- Pieces exist only in the degrees of the crossing. -/
theorem localPiece_eq_bot {j : ℤ} (h : ¬ (D : ℤ) ∣ j + redPair C D lam (lo i) (hi i)) :
    localPiece C Q D lam i ν j = ⊥ := by
  rw [localPiece, WStendhalModule.degreePiece, Submodule.map_span, Submodule.span_eq_bot,
    Set.forall_mem_image]
  rintro _ ⟨x, hx, rfl⟩
  exact absurd ⟨_, by rw [← hx, RedKLR.crossingDegree_eq lam i D x.2.2, sub_add_cancel]⟩ h

variable (t : StendhalTriple lam ν) (s : StendhalTriple (lam ∘ ⇑(crossingPerm i)⁻¹) ν)

variable (Q lam i ν) in
/-- Cutting `B̃_w` by the idempotents of two triples. -/
def cornerCut : LocalWQuotient Q lam (crossingPerm i) ν →ₗ[k]
    LocalWQuotient Q lam (crossingPerm i) ν :=
  LocalWQuotient.topAction Q lam (crossingPerm i) ν (StendhalAlgebra.idem Q lam t) ∘ₗ
    (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν
      (StendhalAlgebra.idem Q _ s)).unop

/-- In the bimodule the cut is the action of the two idempotents. -/
theorem toCrossing_cornerCut (y : LocalWQuotient Q lam (crossingPerm i) ν) :
    (show (crossingBimodule C D Q lam i ν).carrier from
      toCrossing C Q D lam i ν (cornerCut Q lam i ν t s y)) =
      TensorProductAlgebra.idem Q lam t •
        MulOpposite.op (TensorProductAlgebra.idem Q (lam ∘ ⇑(crossingPerm i)⁻¹) s) •
          (show (crossingBimodule C D Q lam i ν).carrier from toCrossing C Q D lam i ν y) := by
  have top : ∀ (a : StendhalAlgebra Q lam ν) z, BraidingBimodule.mk Q lam (crossingPerm i) ν
      (LocalWQuotient.topAction Q lam (crossingPerm i) ν a z) =
      TensorProductAlgebra.mk Q lam a • BraidingBimodule.mk Q lam (crossingPerm i) ν z := by
    intro a z
    rw [BraidingBimodule.mk_smul_eq]
    refine congrArg (BraidingBimodule.mk Q lam (crossingPerm i) ν) ?_
    show _ = LocalWQuotient.topAction Q lam (crossingPerm i) ν a
      (AlgHom.opComm (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν) 1 z)
    rw [map_one]
    rfl
  have bot : ∀ (b : StendhalAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν) z,
      BraidingBimodule.mk Q lam (crossingPerm i) ν
        ((LocalWQuotient.bottomAction Q lam (crossingPerm i) ν b).unop z) =
      MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑(crossingPerm i)⁻¹) b) •
        BraidingBimodule.mk Q lam (crossingPerm i) ν z := by
    intro b z
    rw [BraidingBimodule.op_mk_smul_eq]
    refine congrArg (BraidingBimodule.mk Q lam (crossingPerm i) ν) ?_
    show _ = LocalWQuotient.topAction Q lam (crossingPerm i) ν 1
      ((LocalWQuotient.bottomAction Q lam (crossingPerm i) ν b).unop z)
    rw [map_one]
    rfl
  exact (top _ _).trans (congrArg _ (bot _ _))

/-- The corners of the bimodule are the images of the cut pieces. -/
theorem bimoduleCorner_eq (j : ℤ) :
    bimoduleCorner (crossingBimodule C D Q lam i ν) t s j =
      ((localPiece C Q D lam i ν j).map (cornerCut Q lam i ν t s)).map
        (toCrossing C Q D lam i ν) := by
  ext p
  constructor
  · rintro ⟨hdeg, ht, hs⟩
    obtain ⟨y, hy, hyp⟩ := (deg_crossingBimodule j _).1 hdeg
    refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
    refine (toCrossing_cornerCut t s y).trans ?_
    rw [hyp]
    exact (congrArg _ hs).trans ht
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    all_goals rw [show (show (crossingBimodule C D Q lam i ν).carrier from
      toCrossing C Q D lam i ν (cornerCut Q lam i ν t s y)) = _ from toCrossing_cornerCut t s y]
    · have h := (crossingBimodule C D Q lam i ν).op_smul_mem
        (TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q _ s)
        ((deg_crossingBimodule j _).2 ⟨y, hy, rfl⟩)
      have h' := (crossingBimodule C D Q lam i ν).smul_mem
        (TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q lam t) h
      simpa using h'
    · exact (mul_smul_carrier _ _ _ _).symm.trans
        (congrArg (· • _) (TensorProductAlgebra.idem_mul_idem Q lam t))
    · refine (smul_comm _ _ _).symm.trans (congrArg _ ?_)
      exact (mul_smul _ _ _).symm.trans (congrArg (· • _)
        ((MulOpposite.op_mul _ _).symm.trans
          (congrArg MulOpposite.op (TensorProductAlgebra.idem_mul_idem Q _ s))))

variable (hQ) in
/-- The values of `B̃_w` modulo red dots and what begins with a black colour. -/
def crossingValueMap : LocalWQuotient Q lam (crossingPerm i) ν →ₗ[k]
    RedOrder.ModDots (extParams hQ.out.toOther lam) (redOrigin I) (redContent μ l)
      (Set.range Sum.inr) :=
  ((redIdeal hQ.out.toOther lam μ).restrictScalars k).liftQ
      (RedOrder.redProjection hQ.out.toOther lam μ (redOrigin I))
      (fun r hr => (RedOrder.redProjection_eq_zero_iff (fun _ => rfl) (fun _ => rfl) r).2
        ⟨0, zero_mem _, by
          rw [map_zero]
          exact (Ideal.Quotient.eq_zero_iff_mem.2 hr).symm⟩) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k (redIdeal hQ.out.toOther lam μ)).symm.toLinearMap ∘ₗ
      (RedKLR.crossingSpace hQ.out lam i μ).subtype ∘ₗ RedKLR.crossingMap hQ.out lam i hν

omit [Fintype I] [DecidableEq I] in
/-- Its value from a representative. -/
theorem crossingValueMap_eq {y : LocalWQuotient Q lam (crossingPerm i) ν}
    {r : RedAlgebra hQ.out.toOther lam μ}
    (h : (RedKLR.crossingMap hQ.out lam i hν y).1 = redQuotientMap hQ.out.toOther lam μ r) :
    crossingValueMap hQ hν y = RedOrder.redProjection hQ.out.toOther lam μ (redOrigin I) r := by
  simp only [crossingValueMap, LinearMap.comp_apply, Submodule.subtype_apply, h]
  rfl

/-- It forgets exactly the violated diagrams. -/
theorem toCrossing_eq_zero_iff (y : LocalWQuotient Q lam (crossingPerm i) ν) :
    toCrossing C Q D lam i ν y = 0 ↔ crossingValueMap hQ hν y = 0 := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal hQ.out.toOther lam μ)
    (RedKLR.crossingMap hQ.out lam i hν y).1
  rw [crossingValueMap_eq hν hr.symm, RedOrder.redProjection_eq_zero_iff (fun _ => rfl) fun _ => rfl]
  refine Iff.trans ?_ ((RedKLR.crossingMap_mem_blackFirstImage_iff hν (y := y)).symm.trans
    (by rw [← hr]; rfl))
  exact Submodule.Quotient.mk_eq_zero
    (LocalWQuotient.violatedSubbimodule Q lam (crossingPerm i) ν)

omit [Fintype I] [DecidableEq I] in
/-- The value of a cut element. -/
theorem crossingMap_cornerCut (y : LocalWQuotient Q lam (crossingPerm i) ν) :
    (RedKLR.crossingMap hQ.out lam i hν (cornerCut Q lam i ν t s y)).1 =
      redQuotientMap hQ.out.toOther lam μ (Canon.KLR.e _ (t.toTriple hν).toSeq) *
        (RedKLR.crossingMap hQ.out lam i hν y).1 *
          redQuotientMap hQ.out.toOther lam μ
            (Canon.KLR.e _ (RedKLR.orderSeq μ (crossingPerm i) (s.toTriple hν))) := by
  rw [cornerCut, LinearMap.comp_apply, RedKLR.crossingMap_top, RedKLR.crossingMap_bottom,
    RedKLR.topEmbedding_idem, RedKLR.bottomEmbedding, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, StendhalAlgebra.toOther_idem, RedKLR.orderEmbedding_e, ← mul_assoc]
  rfl

/-- **The cut pieces go onto the corners of the colour sequences.** -/
theorem map_crossingValueMap_localPiece (n : ℤ) :
    ((localPiece C Q D lam i ν (D * n - redPair C D lam (lo i) (hi i))).map
        (cornerCut Q lam i ν t s)).map (crossingValueMap hQ hν) =
      RedOrder.modCorner (extParams hQ.out.toOther lam) (redOrigin I) (Set.range Sum.inr)
        (RedOrder.originTriple (t.toTriple hν).toSeq)
        (RedOrder.originTriple (RedKLR.orderSeq μ (crossingPerm i) (s.toTriple hν))) n := by
  set T := (t.toTriple hν).toSeq
  set S := RedKLR.orderSeq μ (crossingPerm i) (s.toTriple hν)
  let M : ℤ → Submodule k _ := fun m =>
    ((localPiece C Q D lam i ν (D * m - redPair C D lam (lo i) (hi i))).map
      (cornerCut Q lam i ν t s)).map (crossingValueMap hQ hν)
  let N : ℤ → Submodule k _ := fun m =>
    (Canon.TensorProductAlgebra.degreePiece (extParams hQ.out.toOther lam) (redOrigin I) (redContent μ l) m).map
      (RedOrder.dotSpace _ _ _ (Set.range Sum.inr)).mkQ
  have hMN : ∀ m, M m ≤ RedOrder.modCorner (extParams hQ.out.toOther lam) (redOrigin I) (Set.range Sum.inr)
      (RedOrder.originTriple T) (RedOrder.originTriple S) m := by
    rintro m _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨r, hr, hry⟩ :=
      RedKLR.crossingMap_mem_redDegreePiece_of_crossingDegree hQ.out lam i hν D hy
    refine (RedOrder.mem_modCorner_redProjection_iff T S m _).2 ⟨r, hr, ?_⟩
    refine (crossingValueMap_eq hν ?_).symm
    rw [crossingMap_cornerCut, ← hry, map_mul, map_mul]
    rfl
  refine le_antisymm (hMN n) fun b hb => ?_
  have hbN : b ∈ N n := by
    obtain ⟨x, hx, rfl⟩ := hb
    exact ⟨x, hx.1, rfl⟩
  refine (RedOrder.inf_iSup_eq_of_iSupIndep (M := M) (N := N)
    (fun m => (hMN m).trans (Submodule.map_mono fun x hx => hx.1))
    (RedOrder.iSupIndep_map_degreePiece (RedOrder.redContent_le_one μ)) n).le ⟨hbN, ?_⟩
  obtain ⟨r, hr, rfl⟩ := (RedOrder.mem_modCorner_redProjection_iff T S n b).1 hb
  have hmem : redQuotientMap hQ.out.toOther lam μ (Canon.KLR.e _ T * r * Canon.KLR.e _ S) ∈
      RedKLR.crossingSpace hQ.out lam i μ := by
    constructor
    · rw [← RedKLR.topEmbedding_one (hQ := hQ.out) (hν := hν), map_mul, map_mul,
        show redQuotientMap hQ.out.toOther lam μ (Canon.KLR.e _ T) =
          RedKLR.topEmbedding hQ.out lam hν (StendhalAlgebra.idem Q lam t) from
          (RedKLR.topEmbedding_idem hQ.out lam hν t).symm]
      simp only [← mul_assoc, ← RedKLR.topEmbedding_mul, one_mul]
    · rw [← RedKLR.orderEmbedding_one, map_mul, map_mul,
        show redQuotientMap hQ.out.toOther lam μ (Canon.KLR.e _ S) = RedKLR.orderEmbedding hQ.out.toOther lam μ (crossingPerm i)
          (Canon.StendhalAlgebra.e hQ.out.toOther _ (s.toTriple hν)) from
          (RedKLR.orderEmbedding_e (crossingPerm i) _).symm]
      rw [mul_assoc, mul_assoc, ← RedKLR.orderEmbedding_mul, mul_one, ← mul_assoc]
  obtain ⟨y, hy⟩ := RedKLR.crossingMap_surjective (hQ := hQ.out) (lam := lam) (i := i) hν ⟨_, hmem⟩
  have hval : crossingValueMap hQ hν (cornerCut Q lam i ν t s y) =
      RedOrder.redProjection hQ.out.toOther lam μ (redOrigin I) (Canon.KLR.e _ T * r * Canon.KLR.e _ S) := by
    refine crossingValueMap_eq hν ?_
    rw [crossingMap_cornerCut, show (RedKLR.crossingMap hQ.out lam i hν y).1 =
      redQuotientMap hQ.out.toOther lam μ (Canon.KLR.e _ T * r * Canon.KLR.e _ S) from congrArg Subtype.val hy,
      ← map_mul, ← map_mul]
    refine congrArg (redQuotientMap hQ.out.toOther lam μ) ?_
    simp only [T, S, mul_assoc, Canon.KLR.e_mul_self]
    rw [← mul_assoc, Canon.KLR.e_mul_self]
  rw [← hval]
  refine (iSup_le (fun j => ?_) : (⨆ j, localPiece C Q D lam i ν j) ≤
    (⨆ m, M m).comap (crossingValueMap hQ hν ∘ₗ cornerCut Q lam i ν t s))
    (iSup_localPiece (C := C) (Q := Q) (D := D) ▸ trivial)
  by_cases hj : (D : ℤ) ∣ j + redPair C D lam (lo i) (hi i)
  · obtain ⟨m, hm⟩ := hj
    intro z hz
    refine Submodule.mem_iSup_of_mem m ⟨_, ⟨z, ?_, rfl⟩, rfl⟩
    rwa [← hm, add_sub_cancel_right]
  · rw [localPiece_eq_bot hj]
    exact bot_le

/-- **The corners of the bimodule of a crossing** have the graded dimensions of the colour
sequences modulo red dots. -/
theorem hasCrossingCorners (lam : Fin l → I → ℕ) (i : Fin (l - 1)) (ν : Multiset I) :
    HasCrossingCorners C Q D lam i ν := by
  intro μ hν t s
  refine ⟨fun n => ?_, fun j hj => ?_⟩
  · rw [RedOrder.seqGdim_comm (RedOrder.redContent_le_one μ), RedOrder.seqGdim,
      RedOrder.coeff_modGdim, bimoduleCorner_eq,
      ← map_crossingValueMap_localPiece (D := D) hν t s n]
    exact congrArg Nat.cast
      (finrank_map_eq_of_ker_eq _ _ (toCrossing_eq_zero_iff (D := D) hν) _)
  · rw [bimoduleCorner_eq, localPiece_eq_bot hj, Submodule.map_bot, Submodule.map_bot,
      finrank_bot]

end FloerLinks.Webster

end
