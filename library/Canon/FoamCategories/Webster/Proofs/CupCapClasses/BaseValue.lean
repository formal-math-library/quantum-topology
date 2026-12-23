/-
The value of a cap at a row of two strands.
-/
import Canon.FoamCategories.Webster.Proofs.CapBox
import Canon.Lemmas.FloerLinks.Webster.CapQuotient
import Canon.Lemmas.FloerLinks.Webster.PairClass
import Canon.Lemmas.FloerLinks.Webster.ProjectiveModules

/-!
# The value of a cap at a row of two strands

Under a cap with nothing outside it the box kills the reflections of the diagrams killed in the
module of the pair. So the value of the reflected bimodule at the projective module of a triple
`s` is the part of that module at `s` (Webster, Lemma 7.17).

## Main results

* `FloerLinks.Webster.mem_boxKilled_zero_iff`: what the box kills when nothing is outside it.
* `FloerLinks.Webster.pieceSeries_capBimodule_projObj_zero`: the value at a triple.
-/

noncomputable section

universe u v

open MulOpposite

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

section Relabel

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) {n : ℕ}
  {ls ls' : Fin n → I → ℕ} {ν ν' : Multiset I} (hls : ls = ls') (hν : ν = ν')

/-- Triples for equal labels. -/
def relabelTriple : StendhalTriple ls ν ≃ StendhalTriple ls' ν' := by
  subst hls hν
  exact Equiv.refl _

/-- The algebras for equal labels. -/
def relabelEquiv : TensorProductAlgebra Q ls ν ≃ₐ[k] TensorProductAlgebra Q ls' ν' := by
  subst hls hν
  exact AlgEquiv.refl

/-- A triple with the positions and the labels of another is its relabelling. -/
theorem eq_relabelTriple {s : StendhalTriple ls ν} {t : StendhalTriple ls' ν'}
    (hk : ∀ m, (t.kappa m : ℕ) = s.kappa m) (hl : List.ofFn t.seq.1 = List.ofFn s.seq.1) :
    t = relabelTriple hls hν s := by
  subst hls hν
  obtain ⟨⟨f, hf⟩, κ⟩ := t
  obtain ⟨⟨f₀, hf₀⟩, κ₀⟩ := s
  obtain rfl : f = f₀ := List.ofFn_injective hl
  obtain rfl : κ = κ₀ := OrderHom.ext _ _ (funext fun m => Fin.ext (hk m))
  rfl

/-- The idempotent of a relabelled triple. -/
theorem relabelEquiv_idem (s : StendhalTriple ls ν) :
    relabelEquiv Q hls hν (TensorProductAlgebra.idem Q ls s) =
      TensorProductAlgebra.idem Q ls' (relabelTriple hls hν s) := by
  subst hls hν
  rfl

/-- Relabelling commutes with reflection. -/
theorem relabelEquiv_flip (z : TensorProductAlgebra Q ls ν) :
    relabelEquiv Q hls hν (TensorProductAlgebra.flip Q ls z) =
      TensorProductAlgebra.flip Q ls' (relabelEquiv Q hls hν z) := by
  subst hls hν
  rfl

/-- Relabelling keeps degrees. -/
theorem relabelEquiv_mem_grading (c : I → I → ℤ) (d : I → ℤ) {i : ℤ}
    {z : TensorProductAlgebra Q ls ν} :
    relabelEquiv Q hls hν z ∈ TensorProductAlgebra.grading c d Q ls' ν' i ↔
      z ∈ TensorProductAlgebra.grading c d Q ls ν i := by
  subst hls hν
  rfl

/-- A relabelled dot. -/
theorem relabelEquiv_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple ls ν) :
    relabelEquiv Q hls hν
        (TensorProductAlgebra.mk Q ls (StendhalAlgebra.dot Q ls a s)) =
      dotAt Q ls' (a : ℕ) * TensorProductAlgebra.idem Q ls' (relabelTriple hls hν s) := by
  subst hls hν
  exact (dotAt_mul_idem_eq a).symm

/-- A relabelled crossing. -/
theorem relabelEquiv_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple ls ν)
    (h : s.Adjacent a) :
    relabelEquiv Q hls hν
        (TensorProductAlgebra.mk Q ls (StendhalAlgebra.cross Q ls a s h)) =
      crossAt Q ls' (a : ℕ) * TensorProductAlgebra.idem Q ls' (relabelTriple hls hν s) := by
  subst hls hν
  exact (crossAt_mul_idem_eq h).symm

/-- The relabelled crossings of a red strand. -/
theorem relabelEquiv_step {m m' : Fin n} (hm : m' = m) {s t : StendhalTriple ls ν}
    (h : s.Step m t) :
    relabelEquiv Q hls hν (TensorProductAlgebra.mk Q ls (StendhalAlgebra.up Q ls h)) =
        TensorProductAlgebra.idem Q ls' (relabelTriple hls hν t) * redAt Q ls' m' *
          TensorProductAlgebra.idem Q ls' (relabelTriple hls hν s) ∧
      relabelEquiv Q hls hν (TensorProductAlgebra.mk Q ls (StendhalAlgebra.down Q ls h)) =
        TensorProductAlgebra.idem Q ls' (relabelTriple hls hν s) * redAt Q ls' m' *
          TensorProductAlgebra.idem Q ls' (relabelTriple hls hν t) := by
  subst hls hν hm
  exact ⟨(idem_mul_redAt_mul_idem_eq h).1.symm, (idem_mul_redAt_mul_idem_eq h).2.symm⟩

end Relabel

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {lamPlus : Fin 2 → I → ℕ}

omit [Fintype I] [DecidableEq I] in
/-- The two ends of a cap with nothing outside are all the red strands. -/
theorem capPair_eq : capPair lamPlus 0 = lamPlus :=
  funext fun m => by fin_cases m <;> rfl

variable (C Q w lamPlus) in
/-- The block of the box as the block below a cap with nothing outside it. -/
def belowEquiv : Block C Q w (lamPlus 0) (lamPlus 1) ≃ₐ[k]
    TensorProductAlgebra Q lamPlus ((0 : Multiset I) + capContent C w lamPlus 0) :=
  relabelEquiv Q (capPair_eq (lamPlus := lamPlus)) (zero_add (capContent C w lamPlus 0)).symm

variable (C w) in
/-- The triples of the box as those below a cap with nothing outside it. -/
def belowTriple : StendhalTriple ![lamPlus 0, lamPlus 1] (content C w (lamPlus 0)) ≃
    StendhalTriple lamPlus ((0 : Multiset I) + capContent C w lamPlus 0) :=
  relabelTriple (capPair_eq (lamPlus := lamPlus)) (zero_add (capContent C w lamPlus 0)).symm

omit [Fintype I] [DecidableEq I] in
/-- Below a cap with nothing outside, an inserted triple is the triple. -/
theorem insertTriple_zero (x : CapPlace lamPlus 0 (0 : Multiset I))
    (s : StendhalTriple ![lamPlus 0, lamPlus 1] (content C w (lamPlus 0))) :
    insertTriple x s = belowTriple C w s := by
  have hpos : x.pos = 0 := Nat.lt_one_iff.1 x.1.2.isLt
  refine eq_relabelTriple _ _ (fun m => ?_) ?_
  · show insertKappa x s m = _
    rw [insertKappa, dif_neg (by simp), dif_pos (by have := m.isLt; simp; omega), hpos, zero_add]
    exact congrArg (fun a => (s.kappa a : ℕ)) (Fin.ext (by simp))
  · show List.ofFn (seqOfList (insertList x s.seq) (coe_insertList x s.seq)).1 = _
    rw [ofFn_seqOfList, insertList, show (List.ofFn x.triple.seq.1) = [] from
      List.length_eq_zero_iff.1 (by simp)]
    simp

omit [Fintype I] [DecidableEq I] in
/-- Below a cap with nothing outside, an inserted diagram is the diagram. -/
theorem insertDiagram_zero (x : CapPlace lamPlus 0 (0 : Multiset I))
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus 0) (capContent C w lamPlus 0))) :
    insertDiagram x v = belowEquiv C Q w lamPlus
      (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) := by
  have hpos : x.pos = 0 := Nat.lt_one_iff.1 x.1.2.isLt
  have h : insertDiagram (Q := Q) x = ((belowEquiv C Q w lamPlus).toAlgHom.comp
      (TensorProductAlgebra.mk Q _)).comp (StendhalAlgebra.mk Q (capPair lamPlus 0)) := by
    refine FreeAlgebra.hom_ext (funext fun e => ?_)
    have hins := insertTriple_zero (C := C) (w := w) x
    show insertDiagram x (FreeAlgebra.ι k e) = _
    rw [insertDiagram, FreeAlgebra.lift_ι_apply]
    rcases e with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · show TensorProductAlgebra.idem Q _ (insertTriple x s) = _
      rw [hins]
      exact (relabelEquiv_idem Q _ _ s).symm
    · show dotAt Q lamPlus (x.pos + a) * TensorProductAlgebra.idem Q _ (insertTriple x s) = _
      rw [hins, hpos, Nat.zero_add (a : ℕ)]
      exact (relabelEquiv_dot Q _ _ a s).symm
    · show crossAt Q lamPlus (x.pos + a) * TensorProductAlgebra.idem Q _ (insertTriple x s) = _
      rw [hins, hpos, Nat.zero_add (a : ℕ)]
      exact (relabelEquiv_cross Q _ _ a s h).symm
    · show TensorProductAlgebra.idem Q _ (insertTriple x t) * redAt Q lamPlus _ *
        TensorProductAlgebra.idem Q _ (insertTriple x s) = _
      rw [hins, hins]
      exact (relabelEquiv_step Q _ _ (Fin.ext (by simp)) h).1.symm
    · show TensorProductAlgebra.idem Q _ (insertTriple x s) * redAt Q lamPlus _ *
        TensorProductAlgebra.idem Q _ (insertTriple x t) = _
      rw [hins, hins]
      exact (relabelEquiv_step Q _ _ (Fin.ext (by simp)) h).2.symm
  exact DFunLike.congr_fun h v

variable [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] [DecidableEq I] in
/-- Under a cap with nothing outside it the box kills the reflections of what is killed in the
module of the pair. -/
theorem mem_boxKilled_zero_iff (x : CapPlace lamPlus 0 (0 : Multiset I))
    (u : Block C Q w (lamPlus 0) (lamPlus 1)) :
    belowEquiv C Q w lamPlus u ∈ boxKilled C Q D w x ↔
      TensorProductAlgebra.flip Q _ u ∈ Submodule.span (Block C Q w (lamPlus 0) (lamPlus 1))
        (killed C Q D w (lamPlus 0) (lamPlus 1) :
          Set (Block C Q w (lamPlus 0) (lamPlus 1))) := by
  classical
  set φ := belowEquiv C Q w lamPlus
  set S := Submodule.span (Block C Q w (lamPlus 0) (lamPlus 1))
    (killed C Q D w (lamPlus 0) (lamPlus 1) : Set (Block C Q w (lamPlus 0) (lamPlus 1)))
  constructor
  · suffices h : ∀ z ∈ boxKilled C Q D w x, TensorProductAlgebra.flip Q _ (φ.symm z) ∈ S by
      intro hu
      simpa using h _ hu
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | ⟨v, hv, rfl⟩
      · let M : Finset (StendhalTriple ![lamPlus 0, lamPlus 1] (content C w (lamPlus 0))) :=
          Finset.univ.filter fun s => (s.kappa 0 : ℕ) = 0 ∧
            (s.kappa 1 : ℕ) = Multiset.card (content C w (lamPlus 0))
        have hM : φ.symm (capIdem C Q w x) =
            ∑ s ∈ M, TensorProductAlgebra.idem Q _ s := by
          rw [φ.symm_apply_eq, map_sum, capIdem, finsum_eq_sum_of_fintype]
          refine Eq.trans ?_ (Finset.sum_congr rfl fun s _ =>
            (relabelEquiv_idem Q _ _ s).symm)
          refine Eq.trans ?_ (Finset.sum_congr rfl fun s _ => congrArg _ (insertTriple_zero x s))
          exact (Finset.sum_subtype M (fun s => by simp [M, capContent])
            (fun s => TensorProductAlgebra.idem Q lamPlus (insertTriple x s))).symm
        rw [map_sub, map_one, hM, map_sub, map_sum]
        have h1 : TensorProductAlgebra.flip Q ![lamPlus 0, lamPlus 1]
            (1 : Block C Q w (lamPlus 0) (lamPlus 1)) =
              ∑ s, TensorProductAlgebra.idem Q _ s := by
          rw [← TensorProductAlgebra.sum_idem Q, map_sum]
          exact Finset.sum_congr rfl fun s _ => TensorProductAlgebra.flip_idem Q _ s
        rw [h1, Finset.sum_congr rfl fun s _ => TensorProductAlgebra.flip_idem Q _ s,
          ← Finset.sum_sdiff (Finset.subset_univ M), add_sub_cancel_right]
        refine Submodule.sum_mem _ fun s hs => ?_
        rw [← mul_one (TensorProductAlgebra.idem Q _ s)]
        exact idem_mul_mem_span_killed_of_not_middle
          (fun h => (Finset.mem_sdiff.1 hs).2 (Finset.mem_filter.2 ⟨Finset.mem_univ s, h⟩)) 1
      · simp only [insertDiagram_zero x v, φ, AlgEquiv.symm_apply_apply]
        exact hv
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | smul c z _ h =>
      rw [MulOpposite.smul_eq_mul_unop, map_mul, TensorProductAlgebra.flip_mul]
      exact S.smul_mem _ h
  · intro hu
    obtain ⟨u', rfl⟩ := TensorProductAlgebra.mk_surjective Q _ u
    obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q _ u'
    rw [← insertDiagram_zero x v]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, hu, rfl⟩)

omit [Fintype I] in
/-- With nothing outside the cap, the value of the reflected bimodule at the projective module of
a triple is the graded dimension of the part of the module of the pair at that triple. -/
theorem pieceSeries_capBimodule_projObj_zero
    (hcap : HasCapModules C Q D w lamPlus 0 (0 : Multiset I))
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q lamPlus ((0 : Multiset I) + capContent C w lamPlus 0))
      (capBimodule C Q D w lamPlus 0 (0 : Multiset I)).carrier)]
    (t : StendhalTriple (lamPlus ∘ gapSkip 0) (0 : Multiset I))
    (s : StendhalTriple ![lamPlus 0, lamPlus 1] (content C w (lamPlus 0))) :
    pieceSeries t ((tensorWith (capBimodule C Q D w lamPlus 0 (0 : Multiset I))).obj
        (projObj C Q D (belowTriple C w s))) =
      pieceSeries s (pairObj C D Q w (lamPlus 0) (lamPlus 1)) := by
  classical
  let x : CapPlace lamPlus 0 (0 : Multiset I) := ⟨(t, 0), fun m => m.elim0⟩
  refine qSeries_ext fun i => ?_
  rw [coeff_pieceSeries, coeff_pieceSeries]
  refine congrArg Nat.cast
    ((finrank_piece_tensorWith_capBimodule hcap x (projObj C Q D (belowTriple C w s)) i).trans ?_)
  set φ := belowEquiv C Q w lamPlus with hφ
  set es := TensorProductAlgebra.idem Q lamPlus (belowTriple C w s) with hes
  set e₀ := TensorProductAlgebra.idem Q ![lamPlus 0, lamPlus 1] s
  have hsymm : φ.symm es = e₀ := φ.symm_apply_eq.2 (relabelEquiv_idem Q _ _ s).symm
  have hmem : ∀ (z : Block C Q w (lamPlus 0) (lamPlus 1)) (i : ℤ),
      φ z ∈ grading C Q D lamPlus _ i ↔ z ∈ grading C Q D ![lamPlus 0, lamPlus 1] _ i :=
    fun z i => relabelEquiv_mem_grading Q _ _ (form C D) (symmetrizer C D)
  let N := projObj C Q D (belowTriple C w s)
  let Z := (toVector C Q D lamPlus).obj N
  let L := pairObj C D Q w (lamPlus 0) (lamPlus 1)
  let V := (toVector C Q D ![lamPlus 0, lamPlus 1]).obj L
  let cls := pairClass C D Q w (lamPlus 0) (lamPlus 1)
  let val : Z → TensorProductAlgebra Q lamPlus ((0 : Multiset I) + capContent C w lamPlus 0) :=
    fun y => (show IdemModule.carrier (Matrix.of fun _ _ : Unit => es) from ofVector y).1 ()
  have hval : ∀ y, val y * es = val y := fun y =>
    (Fintype.sum_unique (ι := Unit) fun u => (show IdemModule.carrier
      (Matrix.of fun _ _ : Unit => es) from ofVector y).1 u * es).symm.trans
      (congrFun (IdemModule.mem_carrier.1 (show IdemModule.carrier
        (Matrix.of fun _ _ : Unit => es) from ofVector y).2) ())
  let gen : N.obj.carrier := show IdemModule.carrier (Matrix.of fun _ _ : Unit => es) from
    ⟨fun _ => es, IdemModule.mem_carrier.2 (funext fun _ =>
      (Fintype.sum_unique (ι := Unit) fun _ => es * es).trans
        (TensorProductAlgebra.idem_mul_idem Q lamPlus _))⟩
  let Ψ : Z →ₗ[k] V :=
    { toFun := fun y => cls (TensorProductAlgebra.flip Q _ (φ.symm (val y)))
      map_add' := fun y y' => by
        show cls (TensorProductAlgebra.flip Q _ (φ.symm (val y + val y'))) = _
        rw [map_add, map_add, map_add]
      map_smul' := fun r y => by
        show cls (TensorProductAlgebra.flip Q _ (φ.symm
          (algebraMap k _ r * val y))) = _
        rw [← Algebra.smul_def, map_smul, map_smul, map_smul]
        rfl }
  have hker : LinearMap.ker Ψ = killedPart x N := by
    refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 ?_)
    · refine Submodule.subset_span ⟨val y, ?_, gen, ?_⟩
      · rw [← φ.apply_symm_apply (val y)]
        exact (mem_boxKilled_zero_iff x _).2 ((pairClass_eq_zero C D Q w _ _).1 hy)
      · refine Subtype.ext (funext fun _ => ?_)
        exact (hval y).symm
    · rintro y ⟨g, hg, n, hy⟩
      refine (pairClass_eq_zero C D Q w _ _).2 ((mem_boxKilled_zero_iff x _).1 ?_)
      rw [φ.apply_symm_apply, show val y = g * val (show Z from n) from
        congrArg (fun z : N.obj.carrier => val (show Z from z)) hy]
      exact (boxKilled C Q D w x).smul_mem (op (val (show Z from n))) hg
  have hdeg : ∀ m, ∀ y ∈ degreePart m N, val y ∈ grading C Q D lamPlus _ m := fun m y hy => by
    have h := hy ()
    rwa [sub_zero] at h
  have himage : (degreePart (i + D * boxShift C w (lamPlus 0)) N).map Ψ =
      pieceSubspace C Q D ![lamPlus 0, lamPlus 1] s i L := by
    refine le_antisymm ?_ fun v hv => ?_
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨(mem_pairObj_deg C D Q w _ _).2 ⟨_, TensorProductAlgebra.flip_mem_grading Q _ _ _
        (form_comm C D) ((hmem _ _).1 ?_), rfl⟩,
        ?_⟩
      · show φ (φ.symm (val y)) ∈ _
        rw [φ.apply_symm_apply]
        exact hdeg _ y hy
      · refine (smul_pairClass C D Q w _ _ _ _).trans (congrArg (fun z => ofVector (cls z)) ?_)
        conv_rhs => rw [← hval y, map_mul, TensorProductAlgebra.flip_mul, hsymm,
          TensorProductAlgebra.flip_idem]
    · obtain ⟨z, hz, hzv⟩ := (mem_pairObj_deg C D Q w _ _).1 hv.1
      let a := φ (TensorProductAlgebra.flip Q _ z) * es
      refine ⟨(show Z from a • gen), ?_, ?_⟩
      · show a • gen ∈ N.obj.deg _
        intro _
        show a * es ∈ grading C Q D lamPlus _ (_ - 0)
        have h1 := SetLike.mul_mem_graded ((hmem _ _).2
          (TensorProductAlgebra.flip_mem_grading Q _ _ _ (form_comm C D) hz))
          (TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q lamPlus
            (belowTriple C w s))
        rw [add_zero] at h1
        rw [sub_zero, mul_assoc, TensorProductAlgebra.idem_mul_idem Q lamPlus]
        exact h1
      · show cls (TensorProductAlgebra.flip Q _ (φ.symm (a * es))) = v
        rw [mul_assoc, TensorProductAlgebra.idem_mul_idem Q lamPlus, map_mul, hsymm,
          φ.symm_apply_apply, TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_idem,
          TensorProductAlgebra.flip_flip]
        exact (smul_pairClass C D Q w _ _ e₀ z).symm.trans
          ((congrArg (fun u => e₀ • ofVector u) hzv).trans hv.2)
  have hlift : ∀ p, Submodule.liftQ (killedPart x N) Ψ hker.ge ((killedPart x N).mkQ p) = Ψ p :=
    fun p => Submodule.liftQ_apply _ _ _
  have hinj : Function.Injective (Submodule.liftQ (killedPart x N) Ψ hker.ge) :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hker.le)
  show Module.finrank k ((degreePart _ N).map (killedPart x N).mkQ) = _
  rw [(Submodule.equivMapOfInjective _ hinj _).finrank_eq, ← Submodule.map_comp,
    show (Submodule.liftQ (killedPart x N) Ψ hker.ge).comp (killedPart x N).mkQ = Ψ from
      LinearMap.ext hlift]
  exact LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ himage)

end FloerLinks.Webster
