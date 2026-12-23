import Canon.Lemmas.BandInsulator.ProductRegular
import Canon.Lemmas.BandInsulator.ProductTransport
import Canon.Lemmas.FreeFermion.Relative

/-!
# Phases of pairs on constant frames

Two sign fields of a constant frame of a product with a class are a pair of gapped Hamiltonians of
the class. Through constant completions this gives an invariant of all pairs on frames.

## Main definitions

* `AltlandZirnbauer.LatticeSymmetry.ClassSplit.constClass`: the class of phases of such a pair.
* `AltlandZirnbauer.LatticeSymmetry.ClassSplit.phaseOf`: that of any pair on a frame.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.ClassSplit.isFrameInvariant_phaseOf`: it is an invariant.
-/

noncomputable section

open Matrix KTheory
open FreeFermion (cj sgn labelSymm Data Phases momAct)

namespace AltlandZirnbauer.LatticeSymmetry.ClassSplit

variable {d : ℕ} {σ : LatticeSymmetry d} {L : CartanLabel} (S : σ.ClassSplit L)
  {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The group of phases of the class on the Brillouin torus. -/
abbrev TorusPhases (σ : LatticeSymmetry d) (L : CartanLabel) : Type :=
  Phases (labelSymm L) (momAct (labelSymm L) σ.realTorus.conj) (∅ : Set σ.realTorus.carrier)

/-- A sign field of a constant frame is a gapped Hamiltonian. -/
lemma isHam_sign {M : TwistFrame σ.twist n} (hM : S.IsConst M) {A : σ.Torus → Matrix n n ℂ}
    (hA : M.IsSign A) :
    FreeFermion.IsHam (S.repAt M) (momAct (labelSymm L) σ.realTorus.conj) A :=
  ⟨((S.isOdd_iff hM).1 hA.odd).1, hA.herm, fun x => IsUnit.of_mul_eq_one _ (hA.sq x),
    ((S.isOdd_iff hM).1 hA.odd).2⟩

/-- Two sign fields of a constant frame as a pair of Hamiltonians. -/
def constData {M : TwistFrame σ.twist n} (hM : S.IsConst M) {A A' : σ.Torus → Matrix n n ℂ}
    (hA : M.IsSign A) (hA' : M.IsSign A') :
    Data (labelSymm L) (momAct (labelSymm L) σ.realTorus.conj) (∅ : Set σ.realTorus.carrier) n where
  rep := S.repAt M
  H := A
  H₀ := A'
  ham := S.isHam_sign hM hA
  ham₀ := S.isHam_sign hM hA'
  eqOn _ hx := hx.elim

/-- The class of phases of two sign fields of a constant frame. -/
def constClass {M : TwistFrame σ.twist n} (hM : S.IsConst M) {A A' : σ.Torus → Matrix n n ℂ}
    (hA : M.IsSign A) (hA' : M.IsSign A') : TorusPhases σ L :=
  Phases.cls (S.constData hM hA hA')

/-- A block sum of constant frames is constant. -/
lemma IsConst.sum {M : TwistFrame σ.twist n} (hM : S.IsConst M) {M' : TwistFrame σ.twist m}
    (hM' : S.IsConst M') : S.IsConst (M.sum M') := fun i x => by
  show fromBlocks (M.U _ x) 0 0 (M'.U _ x) = fromBlocks (M.U _ _) 0 0 (M'.U _ _)
  rw [hM i x, hM' i x]

/-- A renamed constant frame is constant. -/
lemma IsConst.reindex {M : TwistFrame σ.twist n} (hM : S.IsConst M) (r : n ≃ m) :
    S.IsConst (M.reindex r) := fun i x => by
  show (M.U _ x).submatrix _ _ = (M.U _ _).submatrix _ _
  rw [hM i x]

/-- Renaming keeps the class. -/
lemma constClass_reindex {M : TwistFrame σ.twist n} (hM : S.IsConst M)
    {A A' : σ.Torus → Matrix n n ℂ} (hA : M.IsSign A) (hA' : M.IsSign A') (r : n ≃ m) :
    S.constClass (IsConst.reindex S hM r) (hA.reindex r) (hA'.reindex r) =
      S.constClass hM hA hA' := by
  refine Eq.trans ?_ (Phases.cls_reindex (S.constData hM hA hA') r.symm)
  exact congrArg Phases.cls (Data.ext' (FreeFermion.Rep.ext rfl) (fun _ => rfl) fun _ => rfl)

/-- The class of a block sum. -/
lemma constClass_sum {M : TwistFrame σ.twist n} (hM : S.IsConst M)
    {A A' : σ.Torus → Matrix n n ℂ} (hA : M.IsSign A) (hA' : M.IsSign A')
    {M' : TwistFrame σ.twist m} (hM' : S.IsConst M') {D D' : σ.Torus → Matrix m m ℂ}
    (hD : M'.IsSign D) (hD' : M'.IsSign D') :
    S.constClass (IsConst.sum S hM hM') (hA.sum hD) (hA'.sum hD') =
      S.constClass hM hA hA' + S.constClass hM' hD hD' := by
  refine Eq.trans ?_ (Phases.cls_sum (S.constData hM hA hA') (S.constData hM' hD hD'))
  exact congrArg Phases.cls (Data.ext' (FreeFermion.Rep.ext rfl) (fun _ => rfl) fun _ => rfl)

/-- Paths of sign fields give one class. -/
lemma constClass_path {M : TwistFrame σ.twist n} (hM : S.IsConst M)
    {a b : unitInterval → σ.Torus → Matrix n n ℂ} (ha : ∀ t, M.IsSign (a t))
    (hb : ∀ t, M.IsSign (b t))
    (hac : Continuous fun p : unitInterval × σ.Torus => a p.1 p.2)
    (hbc : Continuous fun p : unitInterval × σ.Torus => b p.1 p.2) :
    S.constClass hM (ha 0) (hb 0) = S.constClass hM (ha 1) (hb 1) := by
  have hZ : ∀ (c : unitInterval → σ.Torus → Matrix n n ℂ), (∀ t, M.IsSign (c t)) →
      (Continuous fun p : unitInterval × σ.Torus => c p.1 p.2) →
      FreeFermion.IsHam (S.repAt M)
        (FreeFermion.cylinderAct (momAct (labelSymm L) σ.realTorus.conj))
        (fun p : σ.realTorus.carrier × unitInterval => c p.2 p.1) := fun c hc hcc =>
    FreeFermion.Phases.isHam_cylinder (hcc.comp (continuous_snd.prodMk continuous_fst))
      (fun p => (hc p.2).herm p.1) (fun p => IsUnit.of_mul_eq_one _ ((hc p.2).sq p.1))
      fun i x t => (S.isHam_sign hM (hc t)).equiv i x
  let P : Data (labelSymm L) (FreeFermion.cylinderAct (momAct (labelSymm L) σ.realTorus.conj))
      ((∅ : Set σ.realTorus.carrier) ×ˢ Set.univ) n :=
    ⟨S.repAt M, fun p => a p.2 p.1, fun p => b p.2 p.1, hZ a ha hac, hZ b hb hbc,
      fun p hp => hp.1.elim⟩
  exact (congrArg Phases.cls (Data.ext' rfl (fun _ => rfl) fun _ => rfl)).trans
    ((Phases.cls_homotopy P).trans
      (congrArg Phases.cls (Data.ext' rfl (fun _ => rfl) fun _ => rfl)))

/-- Equal fields give zero. -/
lemma constClass_self {M : TwistFrame σ.twist n} (hM : S.IsConst M) {A : σ.Torus → Matrix n n ℂ}
    (hA : M.IsSign A) : S.constClass hM hA hA = 0 :=
  Phases.cls_eq_zero _ rfl

/-- Equal pairs of fields have equal classes. -/
lemma constClass_congr {M : TwistFrame σ.twist n} (hM : S.IsConst M)
    {A A' D D' : σ.Torus → Matrix n n ℂ} (hA : M.IsSign A) (hA' : M.IsSign A') (hD : M.IsSign D)
    (hD' : M.IsSign D') (e : A = D) (e' : A' = D') :
    S.constClass hM hA hA' = S.constClass hM hD hD' := by
  subst e e'
  rfl

section Completion

variable {B : BandFrame σ.twist n}

/-- The class of a pair of a band in a constant completion. -/
def completionClass (C : B.Completion) (hC : S.IsConst C.frame) {A A' : σ.Torus → Matrix n n ℂ}
    (h : B.IsSign A) (h' : B.IsSign A') : TorusPhases σ L :=
  S.constClass hC (C.isSign_complete h) (C.isSign_complete h')

/-- A sum of constant completions is constant. -/
lemma isConst_completion_sum {B' : BandFrame σ.twist m} {C : B.Completion}
    (hC : S.IsConst C.frame) {C' : B'.Completion} (hC' : S.IsConst C'.frame) :
    S.IsConst (C.sum C').frame :=
  IsConst.reindex S (IsConst.sum S hC hC') _

/-- The class of a block sum in a sum of completions. -/
lemma completionClass_sum {B' : BandFrame σ.twist m} {C : B.Completion} (hC : S.IsConst C.frame)
    {C' : B'.Completion} (hC' : S.IsConst C'.frame) {A A' : σ.Torus → Matrix n n ℂ}
    (h : B.IsSign A) (h' : B.IsSign A') {D D' : σ.Torus → Matrix m m ℂ} (k : B'.IsSign D)
    (k' : B'.IsSign D') :
    S.completionClass (C.sum C') (S.isConst_completion_sum hC hC') (h.sum k) (h'.sum k') =
      S.completionClass C hC h h' + S.completionClass C' hC' k k' := by
  refine Eq.trans ?_ (S.constClass_sum hC (C.isSign_complete h) (C.isSign_complete h') hC'
    (C'.isSign_complete k) (C'.isSign_complete k'))
  refine Eq.trans ?_ (S.constClass_reindex (IsConst.sum S hC hC') _ _ finSumFinEquiv)
  exact S.constClass_congr _ _ _ _ _ (C.complete_sum C' A D) (C.complete_sum C' A' D')

/-- Paths of sign fields of the band give one class in a completion. -/
lemma completionClass_path (C : B.Completion) (hC : S.IsConst C.frame)
    {a b : unitInterval → σ.Torus → Matrix n n ℂ} (ha : ∀ t, B.IsSign (a t))
    (hb : ∀ t, B.IsSign (b t))
    (hac : Continuous fun p : unitInterval × σ.Torus => a p.1 p.2)
    (hbc : Continuous fun p : unitInterval × σ.Torus => b p.1 p.2) :
    S.completionClass C hC (ha 0) (hb 0) = S.completionClass C hC (ha 1) (hb 1) := by
  have hW : Continuous fun p : unitInterval × σ.Torus => C.embed p.2 :=
    C.intertwines.continuous.comp continuous_snd
  exact S.constClass_path hC (a := fun t => C.complete (a t)) (b := fun t => C.complete (b t))
    (fun t => C.isSign_complete (ha t)) (fun t => C.isSign_complete (hb t))
    (((hW.matrix_mul hac).matrix_mul hW.matrix_conjTranspose).add
      (C.rest_odd.1.comp continuous_snd))
    (((hW.matrix_mul hbc).matrix_mul hW.matrix_conjTranspose).add
      (C.rest_odd.1.comp continuous_snd))

/-- **The class does not depend on the constant completion.** -/
theorem completionClass_eq (C C' : B.Completion) (hC : S.IsConst C.frame)
    (hC' : S.IsConst C'.frame) {A A' : σ.Torus → Matrix n n ℂ} (h : B.IsSign A)
    (h' : B.IsSign A') :
    S.completionClass C hC h h' = S.completionClass C' hC' h h' := by
  obtain ⟨F, hFc, hF, h0, h1⟩ := B.exists_swap_path h h'
  have hd := h'.sum h'
  have key := S.completionClass_path (C.sum C') (S.isConst_completion_sum hC hC') hF (fun _ => hd)
    hFc (hd.odd.continuous.comp continuous_snd)
  have e : ∀ {X Y : σ.Torus → Matrix (n ⊕ n) (n ⊕ n) ℂ} (hX : (B.sum B).IsSign X)
      (hY : (B.sum B).IsSign Y), X = Y →
      S.completionClass (C.sum C') (S.isConst_completion_sum hC hC') hX hd =
        S.completionClass (C.sum C') (S.isConst_completion_sum hC hC') hY hd := by
    intro X Y hX hY hXY
    subst hXY
    rfl
  rw [e (hF 0) (h.sum h') h0, e (hF 1) (h'.sum h) h1, S.completionClass_sum hC hC' h h' h' h',
    S.completionClass_sum hC hC' h' h' h h',
    show S.completionClass C' hC' h' h' = 0 from S.constClass_self _ _,
    show S.completionClass C hC h' h' = 0 from S.constClass_self _ _, add_zero, zero_add] at key
  exact key

end Completion

/-- The two fields of a pair are sign fields of its band. -/
lemma bandSign {M : TwistFrame σ.twist n} {A : σ.Torus → Matrix n n ℂ} (h : M.IsSign A) :
    M.fullBand.IsSign A :=
  ⟨h.isOddField, h.herm, h.sq_band⟩

/-- **The class of phases of a pair on a frame**, through a constant completion. -/
def phaseOf (P : FramePair σ.twist) : TorusPhases σ L :=
  S.completionClass _ (S.exists_const_completion P.frame P.second_isSign).choose_spec
    (bandSign P.first_isSign) (bandSign P.second_isSign)

/-- The class in any constant completion. -/
lemma phaseOf_eq (P : FramePair σ.twist) (C : P.frame.fullBand.Completion)
    (hC : S.IsConst C.frame) :
    S.phaseOf P =
      S.completionClass C hC (bandSign P.first_isSign) (bandSign P.second_isSign) :=
  S.completionClass_eq _ C _ hC _ _

/-- **The class of phases is an invariant of pairs on frames.** -/
theorem isFrameInvariant_phaseOf : IsFrameInvariant S.phaseOf where
  iso P Q := by
    rintro ⟨W, hc, hl, hr, hU, h₁, h₂⟩
    obtain ⟨C, hC⟩ := S.exists_const_completion Q.frame Q.second_isSign
    have hW := TwistFrame.intertwines_fullBand hc hU
    rw [S.phaseOf_eq Q C hC, S.phaseOf_eq P (C.comap hW hl hr) hC]
    exact S.constClass_congr hC _ _ _ _
      (C.comap_complete hW hl hr Q.first_isSign.isOddField fun x => (h₁ x).symm)
      (C.comap_complete hW hl hr Q.second_isSign.isOddField fun x => (h₂ x).symm)
  path {N} M a b ha hb hac hbc := by
    obtain ⟨C, hC⟩ := S.exists_const_completion M (hb 0)
    rw [S.phaseOf_eq ⟨N, M, a 0, b 0, ha 0, hb 0⟩ C hC,
      S.phaseOf_eq ⟨N, M, a 1, b 1, ha 1, hb 1⟩ C hC]
    exact S.completionClass_path C hC (fun t => bandSign (ha t)) (fun t => bandSign (hb t)) hac hbc
  sum P Q := by
    obtain ⟨C, hC⟩ := S.exists_const_completion P.frame P.second_isSign
    obtain ⟨C', hC'⟩ := S.exists_const_completion Q.frame Q.second_isSign
    let r := (finSumFinEquiv : Fin P.rank ⊕ Fin Q.rank ≃ Fin (P.rank + Q.rank))
    let R : σ.Torus → Matrix (Fin P.rank ⊕ Fin Q.rank) (Fin (P.rank + Q.rank)) ℂ := fun _ =>
      (1 : Matrix (Fin P.rank ⊕ Fin Q.rank) (Fin P.rank ⊕ Fin Q.rank) ℂ).submatrix id r.symm
    have hR : ((P.frame.sum Q.frame).reindex r).fullBand.Intertwines
        (P.frame.fullBand.sum Q.frame.fullBand) R := by
      refine ⟨continuous_const, fun x => ?_, fun x => Matrix.mul_one _, fun e x => ?_⟩
      · show fromBlocks 1 0 0 1 * R x = R x
        rw [fromBlocks_one, Matrix.one_mul]
      · show fromBlocks (P.frame.U e x * cj _ 1) 0 0 (Q.frame.U e x * cj _ 1) * cj _ (R x) =
          R x * (((P.frame.sum Q.frame).reindex r).U e x * cj _ 1)
        simp only [R, FreeFermion.cj_submatrix, FreeFermion.cj_one, Matrix.mul_one]
        exact (one_submatrix_mul r _).symm
    have hl : ∀ x, (R x)ᴴ * R x = 1 := fun x => by
      simp only [R, conjTranspose_submatrix, conjTranspose_one]
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]
      exact submatrix_one_equiv r.symm
    have hr : ∀ x, R x * (R x)ᴴ = (P.frame.fullBand.sum Q.frame.fullBand).P x := fun x => by
      simp only [R, conjTranspose_submatrix, conjTranspose_one]
      rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
      exact fromBlocks_one.symm
    rw [S.phaseOf_eq P C hC, S.phaseOf_eq Q C' hC']
    refine Eq.trans ?_ (S.completionClass_sum hC hC' (bandSign P.first_isSign)
      (bandSign P.second_isSign) (bandSign Q.first_isSign) (bandSign Q.second_isSign))
    refine (S.phaseOf_eq (P.sum Q) ((C.sum C').comap hR hl hr)
      (S.isConst_completion_sum hC hC')).trans ?_
    exact S.constClass_congr _ _ _ _ _
      ((C.sum C').comap_complete hR hl hr (P.first_isSign.isOddField.sum Q.first_isSign.isOddField)
        fun x => one_submatrix_mul r _)
      ((C.sum C').comap_complete hR hl hr
        (P.second_isSign.isOddField.sum Q.second_isSign.isOddField)
        fun x => one_submatrix_mul r _)
  eq M a ha := S.constClass_self _ _

end AltlandZirnbauer.LatticeSymmetry.ClassSplit

end
