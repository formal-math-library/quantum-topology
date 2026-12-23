import Canon.FoamCategories.Webster.Proofs.CapEval
import Canon.FoamCategories.Webster.Proofs.CapHomogeneous
import Canon.FoamCategories.Webster.Proofs.CapLoops
import Canon.FoamCategories.Webster.Proofs.CapPositions

/-!
# The bimodule of a coevaluation as a sum of boxes

The evaluation on the boxes vanishes on every relation below every element. Hence, when the loops
under the cap are the scalar of the cap and the relations span a homogeneous left ideal, only
what the box kills goes to zero below a cap, and the part of the bimodule at a triple is the
module of the box with straight strands added (Webster, Lemma 7.17).

## Main statements

* `FloerLinks.Webster.capEval_eq_zero_of_isCapRelation`: the relations evaluate to zero.
* `FloerLinks.Webster.hasCapModules_of_hasFrameLoops`: the parts of the bimodule, given the
  loops under the cap and the homogeneity of the relations.
* `FloerLinks.Webster.hasCapModules_of_isLongestWord`: the parts of the bimodule for a reduced
  word of the longest element and a cap of a weight and its dual.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open KLRAlgebra (lo hi)
open FloerLinks.Webster.Stendhal (frame toGap Carries HasFrameLoops)

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (hg : Finsupp.toMultiset g = capContent C w lamPlus j)
  (hQ : IsParameterPolynomials C Q) {s : I → kˣ}
  {hs : HasFrameLoops hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ) s μ}

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- Carrying to a frame is carrying to the same frame named otherwise. -/
theorem carries_congr
    {R : Set (Canon.StendhalAlgebra hQ.toOther (Stendhal.boxLabels lamPlus j) g)}
    {W W' W'' : Canon.Stendhal.Triple μ l} {p p' p'' : ℕ} {h : W.IsGap j p}
    {h' : W'.IsGap j p'} {h'' : W''.IsGap j p''}
    {f : Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g)}
    (hf : Carries hQ.toOther lamPlus R h h' f) (hW : W' = W'') (hp : p' = p'') :
    Carries hQ.toOther lamPlus R h h'' f := by
  subst hW hp
  exact hf

omit [Fintype I] [DecidableEq I] in
/-- The number of strands of the box in the positions of the strands below. -/
theorem card_capContent_eq_size (hg : Finsupp.toMultiset g = capContent C w lamPlus j) :
    Multiset.card (capContent C w lamPlus j) = Canon.KLR.size g := by
  rw [Canon.KLR.size, hg]

omit [Fintype I] [DecidableEq I] in
/-- A dot above a cap acts as the dot beside the box. -/
theorem topAction_dot (x : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν))
    (c : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    topAction C Q D w hν hg hQ s hs
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ b x.triple))
        (placeClass C Q D w hν hg hQ s x c) =
      placeClass C Q D w hν hg hQ s x
        (dotAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) * capIdem C Q w x * c) := by
  obtain ⟨y, rfl⟩ := toBelow_surjective hν hg hQ c
  set p := blackPos x.triple.kappa b with hp
  have hcar : Carries hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ)
      (isGap_pos_add hν x) (isGap_pos_add hν x)
      (Canon.StendhalAlgebra.x hQ.toOther lamPlus (μ + g)
        (boxShiftPos (x.pos + j) (Canon.KLR.size g) p)) :=
    Stendhal.carries_x _ (by simp only [boxShiftPos]; split_ifs <;> omega)
  have e : dotPos Q lamPlus (boxShiftPos (x.pos + j) (Canon.KLR.size g) p) =
      toBelow C Q w lamPlus j hν hg hQ (Canon.StendhalAlgebra.x hQ.toOther lamPlus (μ + g)
        (boxShiftPos (x.pos + j) (Canon.KLR.size g) p)) := by
    rw [toBelow_apply, StendhalAlgebra.ofOther_x]; rfl
  rw [dotAt_outerPlace_mul_capIdem, card_capContent_eq_size hg, ← hp, e,
    placeClass_toBelow_mul_capIdem hν hg hQ hcar, ← map_mul, placeClass_toBelow,
    placeClass_toBelow]
  show Stendhal.capAction _ _ _ _ hs
    (TensorProductAlgebra.toOther hQ _ hν _) (Stendhal.capClass _ _ _) =
      Stendhal.capClass _ _ _
  rw [TensorProductAlgebra.toOther_mk, StendhalAlgebra.toOther_dot, map_mul, map_mul,
    Module.End.mul_apply, ← hp]
  rw [show Canon.TensorProductAlgebra.ofStendhal hQ.toOther (lamPlus ∘ gapSkip j) μ
      (Canon.StendhalAlgebra.e hQ.toOther _ (x.triple.toTriple hν)) =
    Canon.TensorProductAlgebra.e hQ.toOther _ (x.triple.toTriple hν) from rfl,
    Stendhal.capAction_e_single, if_pos rfl, Stendhal.capAction_x_single]
  refine Stendhal.capClass_congr ?_
  simp only [LinearMap.mulLeft_apply, ← mul_assoc]
  exact Stendhal.sub_mul_mem
    (Stendhal.dotOp_mul_toGap_sub_mem (hasBlackEdges_boxRelations hg hQ)
      (isGap_pos_add hν x) p) y

omit [Fintype I] [DecidableEq I] in
/-- A crossing above a cap that does not straddle the maximum acts as the crossing beside the
box. -/
theorem topAction_crossing {x y : CapPlace lamPlus j ν} {p : ℕ}
    (hy : y.triple.toTriple hν = (x.triple.toTriple hν).swap p) (hpos : y.pos = x.pos)
    (hp : p + 1 ≠ x.pos + j) {a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν}
    (ha : StendhalAlgebra.toOther hQ _ hν a = Canon.StendhalAlgebra.tau hQ.toOther _ μ p *
      Canon.StendhalAlgebra.e hQ.toOther _ (x.triple.toTriple hν))
    (c : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    topAction C Q D w hν hg hQ s hs (TensorProductAlgebra.mk Q _ a)
        (placeClass C Q D w hν hg hQ s x c) =
      placeClass C Q D w hν hg hQ s y (capIdem C Q w y * (crossPos Q lamPlus
        (boxShiftPos (x.pos + j) (Multiset.card (capContent C w lamPlus j)) p) *
          capIdem C Q w x) * c) := by
  obtain ⟨u, rfl⟩ := toBelow_surjective hν hg hQ c
  set p' := boxShiftPos (x.pos + j) (Canon.KLR.size g) p with hp'
  have hcar : Carries hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ)
      (isGap_pos_add hν x) (isGap_pos_add hν y)
      (Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) p') := by
    have h' := (isGap_pos_add hν x).swap hp
    refine carries_congr hQ (h' := h') ?_ hy.symm (by rw [hpos])
    rw [hp', boxShiftPos]
    split_ifs with h
    · exact Stendhal.carries_tau_left _ h' (by omega)
    · exact Stendhal.carries_tau_right _ h' (by omega)
  have e : crossPos Q lamPlus p' =
      toBelow C Q w lamPlus j hν hg hQ
        (Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) p') := by
    rw [toBelow_apply, StendhalAlgebra.ofOther_tau]; rfl
  rw [card_capContent_eq_size hg, ← hp', mul_assoc (capIdem C Q w y), placeClass_capIdem_mul, e,
    placeClass_toBelow_mul_capIdem hν hg hQ hcar, ← map_mul, placeClass_toBelow,
    placeClass_toBelow]
  show Stendhal.capAction _ _ _ _ hs
    (TensorProductAlgebra.toOther hQ _ hν _) (Stendhal.capClass _ _ _) =
      Stendhal.capClass _ _ _
  rw [TensorProductAlgebra.toOther_mk, ha, map_mul, map_mul, Module.End.mul_apply]
  rw [show Canon.TensorProductAlgebra.ofStendhal hQ.toOther (lamPlus ∘ gapSkip j) μ
      (Canon.StendhalAlgebra.e hQ.toOther _ (x.triple.toTriple hν)) =
    Canon.TensorProductAlgebra.e hQ.toOther _ (x.triple.toTriple hν) from rfl,
    Stendhal.capAction_e_single, if_pos rfl, Stendhal.capAction_tau_single, hy,
    hpos]
  refine Stendhal.capClass_congr ?_
  simp only [LinearMap.mulLeft_apply, ← mul_assoc]
  have hif : (if p + 1 < x.pos + j then p else p + (Canon.KLR.size g + 2)) = p' := by
    rw [hp', boxShiftPos]
    split_ifs <;> omega
  have := Stendhal.sub_mul_mem
    (Stendhal.crossOp_mul_toGap_sub_mem (hasBlackEdges_boxRelations hg hQ) hs
      (isGap_pos_add hν x) hp) u
  rwa [hif] at this

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A step does not straddle a maximum that stands at both its ends. -/
theorem redPos_add_one_ne {x y : CapPlace lamPlus j ν} {m : Fin l}
    (h : x.triple.Step m y.triple) (hpos : y.pos = x.pos) :
    redPos x.triple.kappa m + 1 ≠ x.pos + j := fun e => by
  simp only [redPos] at e
  have hk : (y.triple.kappa m : ℕ) = Nat.succ (x.triple.kappa m) := h.2.1
  rcases lt_or_ge (m : ℕ) j with hm | hm
  · have := kappa_le_pos y hm
    omega
  · have := pos_le_kappa x hm
    omega

omit [Fintype I] in
/-- The relations evaluate to zero below every element. -/
theorem capEval_eq_zero_of_isCapRelation
    (hsc : ∀ i, (s i : k) = capScalar C Q w lamPlus j i) {z}
    (hz : IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z)
    (c : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capEval C Q D w hν hg hQ s hs
      (((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
        TensorProductAlgebra.flip Q lamPlus c) * z) = 0 := by
  classical
  cases hz with
  | unit =>
    let _ : Fintype (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
    rw [mul_sub, mul_one, map_sub, capEval_tmul, map_one, TensorProductAlgebra.flip_flip,
      Module.End.one_apply, unitClass, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum, map_sum, LinearMap.sum_apply, sub_eq_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [one_tmul_mul_capTensor, capEval_capTensor_one, one_mul]
  | box x v hv =>
    rw [one_tmul_mul_capTensor, capEval_capTensor_one]
    refine placeClass_eq_zero hν hg hQ ?_
    rw [← op_smul_eq_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩))
  | dot x b =>
    rw [mul_sub, one_tmul_mul_capTensor, one_tmul_mul_capTensor, map_sub, capEval_capTensor,
      capEval_capTensor_one, one_mul, topAction_dot hν hg hQ x b c, sub_self]
  | cross x y b h hy hpos hb =>
    have hp : blackPos x.triple.kappa (lo b) + 1 ≠ x.pos + j := fun e => by
      have hne : (b : ℕ) + 1 ≠ x.pos := hb
      have h1 := (blackPos_lt_gap_iff x (lo b)).1 (by omega)
      have h2 := mt (blackPos_lt_gap_iff x (hi b)).2 (by rw [h.blackPos_hi]; omega)
      simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at h1 h2
      omega
    rw [mul_sub, one_tmul_mul_capTensor, one_tmul_mul_capTensor, map_sub, capEval_capTensor,
      capEval_capTensor_one, one_mul, topAction_crossing hν hg hQ
        (by rw [hy, toTriple_swap hν h]) hpos hp
        (StendhalAlgebra.toOther_cross hQ hν b x.triple h) c,
      crossAt_outerPlace_mul_capIdem x h hb, mul_assoc (capIdem C Q w y), placeClass_capIdem_mul,
      sub_self]
  | up x y m h hpos =>
    rw [mul_sub, one_tmul_mul_capTensor, one_tmul_mul_capTensor, map_sub, capEval_capTensor,
      capEval_capTensor_one, one_mul, topAction_crossing hν hg hQ (toTriple_step hν h) hpos
        (redPos_add_one_ne h hpos) (StendhalAlgebra.toOther_up hQ hν h) c,
      ← (capIdem_mul_redAt_mul_capIdem h hpos).1, mul_assoc (capIdem C Q w y),
      placeClass_capIdem_mul, sub_self]
  | down x y m h hpos =>
    rw [mul_sub, one_tmul_mul_capTensor, one_tmul_mul_capTensor, map_sub, capEval_capTensor,
      capEval_capTensor_one, one_mul, topAction_crossing hν hg hQ (toTriple_step' hν h) hpos.symm
        (hpos ▸ redPos_add_one_ne h hpos) (StendhalAlgebra.toOther_down hQ hν h) c, hpos,
      ← (capIdem_mul_redAt_mul_capIdem h hpos).2, mul_assoc (capIdem C Q w x),
      placeClass_capIdem_mul, sub_self]
  | fromLeft x y b hy hp v =>
    rw [mul_sub, mul_smul_comm, one_tmul_mul_capTensor, one_tmul_mul_capTensor, map_sub, map_smul,
      capEval_capTensor_one, capEval_capTensor_one, mul_assoc (insertDiagram x v), sub_eq_zero,
      ← hsc, ← hy]
    exact (placeClass_passes hν hg hQ hs hy hp v c).2
  | fromRight x y b hy hp v =>
    rw [mul_sub, one_tmul_mul_capTensor, one_tmul_mul_capTensor, map_sub, capEval_capTensor_one,
      capEval_capTensor_one, mul_assoc (insertDiagram x v), sub_eq_zero]
    exact (placeClass_passes hν hg hQ hs hy.symm hp v c).1

omit [Fintype I] in
include hν hg hQ in
/-- Everything in the left ideal of the relations evaluates to zero. -/
theorem capEval_eq_zero_of_mem_span (hsc : ∀ i, (s i : k) = capScalar C Q w lamPlus j i)
    {u : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hu : u ∈ Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z}) :
    capEval C Q D w hν hg hQ s hs u = 0 := by
  suffices h : ∀ t, capEval C Q D w hν hg hQ s hs (t * u) = 0 by simpa using h 1
  induction hu using Submodule.span_induction with
  | mem z hz =>
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' h h' => rw [add_mul, map_add, h, h', add_zero]
    | tmul a b =>
      rw [show a ⊗ₜ[k] b = (a ⊗ₜ[k] 1) * ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
          ⊗ₜ[k] TensorProductAlgebra.flip Q lamPlus (TensorProductAlgebra.flip Q lamPlus b)) by
        rw [TensorProductAlgebra.flip_flip]
        exact ((tmul_mul_tmul_eq _ _ _ _).trans (by rw [mul_one, one_mul])).symm,
        mul_assoc, capEval_tmul_one_mul, capEval_eq_zero_of_isCapRelation hν hg hQ hsc hz,
        map_zero]
  | zero => intro t; simp
  | add u u' _ _ h h' => intro t; rw [mul_add, map_add, h, h', add_zero]
  | smul r u _ h => intro t; rw [smul_eq_mul, ← mul_assoc]; exact h _

omit [Fintype I] in
include hν hg hQ in
/-- The parts of the bimodule are the modules of the boxes, if the loops under the cap are its
scalar and the relations span a homogeneous left ideal. -/
theorem hasCapModules_of_hasFrameLoops
    (hs : HasFrameLoops hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ) s μ)
    (hsc : ∀ i, (s i : k) = capScalar C Q w lamPlus j i)
    (hhom : capRelations C Q D w lamPlus j ν ≤
      Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z}) :
    HasCapModules C Q D w lamPlus j ν := by
  refine fun x => ⟨fun z => ⟨fun hz => ?_, capTensor_mem_capRelations⟩,
    exists_capTensor_sub_mem x⟩
  obtain ⟨y, rfl⟩ := toBelow_surjective hν hg hQ z
  have h := capEval_eq_zero_of_mem_span hν hg hQ (hs := hs) hsc (hhom hz)
  rw [capEval_capTensor_one, placeClass_toBelow] at h
  exact toBelow_mem_boxKilled hν hg hQ x
    (Stendhal.mem_frameKilled_of_toGap_mul_mem (hasBlackEdges_boxRelations hg hQ) hs
      (isGap_pos_add hν x) (Stendhal.capClass_eq_zero.1 h))

variable (C Q D w lamPlus j) in
/-- For a reduced word of the longest element and a cap of a weight and its dual the parts of the
bimodule are the modules of the boxes (Webster, Lemma 7.17). -/
theorem hasCapModules_of_isLongestWord (hw : C.IsLongestWord w)
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) (ν : Multiset I) :
    HasCapModules C Q D w lamPlus j ν :=
  hasCapModules_of_hasFrameLoops (Multiset.toFinsupp_toMultiset ν)
    (Multiset.toFinsupp_toMultiset _) (Fact.out : IsParameterPolynomials C Q)
    (hasFrameLoops_boxRelations C _ _ hw hdual
      (s := fun i => Units.mk0 (capScalar C Q w lamPlus j i) (capScalar_ne_zero i)) fun _ => rfl)
    (fun _ => rfl) (capRelations_eq_span hw hdual).le

end FloerLinks.Webster

end
