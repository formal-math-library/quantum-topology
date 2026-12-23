import Canon.Lemmas.BandInsulator.ProductClass
import Canon.Lemmas.BandInsulator.LatticeTorus
import Canon.Lemmas.BandInsulator.PartialPolar
import Canon.Lemmas.FreeFermion.FlatContinuous
import Canon.Lemmas.FreeFermion.Labels

/-!
# K-theory of a product with a class as phases on the torus

For a product of the translations with the symmetries of a Cartan class, Karoubi's group of the
twisting of the Brillouin torus is the group of phases of pairs of gapped Hamiltonians of the
class on it.

## Main definitions

* `AltlandZirnbauer.LatticeSymmetry.ClassSplit.signPair`: the pair on a frame of two Hamiltonians.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.nonempty_karoubiK_phases`: the isomorphism.
* `AltlandZirnbauer.LatticeSymmetry.nonempty_karoubiK_real`,
  `AltlandZirnbauer.LatticeSymmetry.nonempty_karoubiK_complex`: the phases of the class by degree.
-/

noncomputable section

open Matrix KTheory
open FreeFermion (cj sgn labelSymm Data Phases momAct flat)

namespace AltlandZirnbauer.LatticeSymmetry

variable {d : ℕ} {σ : LatticeSymmetry d} {L : CartanLabel}

namespace ClassSplit

variable (S : σ.ClassSplit L) {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

open CartanLabel (ClassOps)

/-- The sign of a gapped Hamiltonian is a sign field of the frame of its representation. -/
lemma isSign_flat {R : FreeFermion.Rep (labelSymm L) n} {H : σ.Torus → Matrix n n ℂ}
    (hH : FreeFermion.IsHam R (momAct (labelSymm L) σ.realTorus.conj) H) :
    (S.frameOf (ClassOps.ofRep R)).IsSign fun x => flat (H x) where
  odd := (S.isOdd_iff (S.isConst_frameOf _)).2
    ⟨FreeFermion.continuous_flat_comp hH.continuous hH.herm hH.unit, fun i x => by
      rw [S.repAt_frameOf, ClassOps.toRep_ofRep]
      exact FreeFermion.equivAt_flat (hH.herm x) (hH.herm _) (hH.equiv i x)⟩
  herm x := FreeFermion.isHermitian_flat (hH.herm x)
  sq x := FreeFermion.flat_mul_flat (hH.herm x) (hH.unit x)

/-- The pair on a frame of a pair of gapped Hamiltonians. -/
def signPair (D : Data (labelSymm L) (momAct (labelSymm L) σ.realTorus.conj)
    (∅ : Set σ.realTorus.carrier) n) : FramePair σ.twist :=
  FramePair.of (S.frameOf (ClassOps.ofRep D.rep)) (S.isSign_flat D.ham) (S.isSign_flat D.ham₀)

/-- Isomorphic pairs of Hamiltonians give equivalent pairs on frames. -/
lemma signPair_iso {D : Data (labelSymm L) (momAct (labelSymm L) σ.realTorus.conj)
      (∅ : Set σ.realTorus.carrier) n}
    {D' : Data (labelSymm L) (momAct (labelSymm L) σ.realTorus.conj)
      (∅ : Set σ.realTorus.carrier) m}
    {W : Matrix n m ℂ} (h : Data.IsIso D D' W) : (S.signPair D').Iso (S.signPair D) := by
  let r := Fintype.equivFin n
  refine FramePair.iso_of _ _ _ (S.signPair D)
    (W := fun _ : σ.Torus => (W.submatrix r.symm id : Matrix (Fin (Fintype.card n)) m ℂ))
    continuous_const (fun x => ?_) (fun x => ?_) (fun e x => ?_) (fun x => ?_) fun x => ?_
  · show (W.submatrix r.symm id)ᴴ * W.submatrix r.symm id = 1
    rw [conjTranspose_submatrix, submatrix_mul_equiv, h.isometry, submatrix_id_id]
  · show W.submatrix r.symm id * (W.submatrix r.symm id)ᴴ = 1
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, h.coisometry]
    exact submatrix_one_equiv r.symm
  · show ((S.frameOf (ClassOps.ofRep D.rep)).U e x).submatrix r.symm r.symm *
        cj (σ.twist.antiFlag e) (W.submatrix r.symm id) =
      W.submatrix r.symm id * (S.frameOf (ClassOps.ofRep D'.rep)).U e x
    rw [FreeFermion.cj_submatrix, submatrix_mul_equiv, ← submatrix_id_id
      ((S.frameOf (ClassOps.ofRep D'.rep)).U e x), ← submatrix_mul _ _ _ _ _ Function.bijective_id]
    refine congrArg (fun Z : Matrix n m ℂ => Z.submatrix r.symm id)
      (S.intertwine_of_generators _ _ (fun _ => W) (fun i y => ?_) e x)
    erw [S.frameOf_classLift, S.frameOf_classLift]
    rw [CartanLabel.isAnti_genSymmetry, show (ClassOps.ofRep D.rep).V (L.genSymmetry i) = D.rep.U i
        from congrFun (congrArg FreeFermion.Rep.U (ClassOps.toRep_ofRep D.rep)) i,
      show (ClassOps.ofRep D'.rep).V (L.genSymmetry i) = D'.rep.U i
        from congrFun (congrArg FreeFermion.Rep.U (ClassOps.toRep_ofRep D'.rep)) i]
    exact (h.rep i).symm
  · show (flat (D.H x)).submatrix r.symm r.symm * W.submatrix r.symm id =
      W.submatrix r.symm id * flat (D'.H x)
    rw [submatrix_mul_equiv, ← submatrix_id_id (flat (D'.H x)),
      ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      FreeFermion.flat_intertwine (D.ham.herm x) (D'.ham.herm x) (h.ham x)]
  · show (flat (D.H₀ x)).submatrix r.symm r.symm * W.submatrix r.symm id =
      W.submatrix r.symm id * flat (D'.H₀ x)
    rw [submatrix_mul_equiv, ← submatrix_id_id (flat (D'.H₀ x)),
      ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      FreeFermion.flat_intertwine (D.ham₀.herm x) (D'.ham₀.herm x) (h.ham₀ x)]

/-- The pair on a frame of a block sum is the block sum. -/
lemma signPair_sum
    (D : Data (labelSymm L) (momAct (labelSymm L) σ.realTorus.conj)
      (∅ : Set σ.realTorus.carrier) n)
    (D' : Data (labelSymm L) (momAct (labelSymm L) σ.realTorus.conj)
      (∅ : Set σ.realTorus.carrier) m) :
    (S.signPair (D.sum D')).Iso ((S.signPair D).sum (S.signPair D')) := by
  let e : n ⊕ m ≃ Fin (Fintype.card n + Fintype.card m) :=
    (Equiv.sumCongr (Fintype.equivFin n) (Fintype.equivFin m)).trans finSumFinEquiv
  let W : Matrix (Fin (Fintype.card n + Fintype.card m)) (n ⊕ m) ℂ :=
    (1 : Matrix (n ⊕ m) (n ⊕ m) ℂ).submatrix e.symm id
  have hW : ∀ (X : Matrix n n ℂ) (Y : Matrix m m ℂ),
      ((fromBlocks (X.submatrix (Fintype.equivFin n).symm (Fintype.equivFin n).symm) 0 0
          (Y.submatrix (Fintype.equivFin m).symm (Fintype.equivFin m).symm)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm) * W = W * fromBlocks X 0 0 Y := fun X Y => by
    have hX : (fromBlocks (X.submatrix (Fintype.equivFin n).symm (Fintype.equivFin n).symm) 0 0
        (Y.submatrix (Fintype.equivFin m).symm (Fintype.equivFin m).symm)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm =
        (fromBlocks X 0 0 Y).submatrix e.symm e.symm := by
      ext i j
      simp only [e, Equiv.symm_trans_apply, Equiv.sumCongr_symm, submatrix_apply]
      rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> rfl
    rw [hX, submatrix_mul_equiv, Matrix.mul_one]
    conv_rhs => rw [← submatrix_id_id (fromBlocks X 0 0 Y),
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]
  refine FramePair.iso_of _ _ _ ((S.signPair D).sum (S.signPair D'))
    (W := fun _ : σ.Torus => W) continuous_const (fun x => ?_) (fun x => ?_) (fun g x => ?_)
    (fun x => ?_) fun x => ?_
  · show Wᴴ * W = 1
    simp [W, conjTranspose_submatrix, submatrix_mul_equiv]
  · show W * Wᴴ = 1
    simp only [W, conjTranspose_submatrix, conjTranspose_one]
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]
    exact submatrix_one_equiv e.symm
  · have hM : ∀ y, (S.frameOf (ClassOps.ofRep (D.sum D').rep)).U g y =
        ((S.frameOf (ClassOps.ofRep D.rep)).sum (S.frameOf (ClassOps.ofRep D'.rep))).U g y := by
      refine S.frame_ext (S.isConst_frameOf _) (IsConst.sum S (S.isConst_frameOf _)
        (S.isConst_frameOf _)) ?_ g
      rw [S.repAt_frameOf, ClassOps.toRep_ofRep]
      refine FreeFermion.Rep.ext (funext fun i => ?_)
      show fromBlocks (D.rep.U i) 0 0 (D'.rep.U i) = fromBlocks _ 0 0 _
      erw [S.frameOf_classLift, S.frameOf_classLift]
      exact (congrArg₂ (fun a b => fromBlocks a 0 0 b)
        (congrFun (congrArg FreeFermion.Rep.U (ClassOps.toRep_ofRep D.rep)) i)
        (congrFun (congrArg FreeFermion.Rep.U (ClassOps.toRep_ofRep D'.rep)) i)).symm
    have hc : cj (σ.twist.antiFlag g) W = W := by
      simp only [W, FreeFermion.cj_submatrix, FreeFermion.cj_one]
    show ((fromBlocks (((S.frameOf (ClassOps.ofRep D.rep)).U g x).submatrix
          (Fintype.equivFin n).symm (Fintype.equivFin n).symm) 0 0
          (((S.frameOf (ClassOps.ofRep D'.rep)).U g x).submatrix
          (Fintype.equivFin m).symm (Fintype.equivFin m).symm)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm) * cj (σ.twist.antiFlag g) W =
        W * (S.frameOf (ClassOps.ofRep (D.sum D').rep)).U g x
    rw [hc, hW, hM]
    rfl
  · refine (hW _ _).trans (congrArg (W * ·) ?_)
    exact (FreeFermion.flat_fromBlocks (D.ham.herm x) (D'.ham.herm x)).symm
  · refine (hW _ _).trans (congrArg (W * ·) ?_)
    exact (FreeFermion.flat_fromBlocks (D.ham₀.herm x) (D'.ham₀.herm x)).symm

/-- The class of the triple of the pair on a frame of two Hamiltonians. -/
def tripleOf (D : Data (labelSymm L) (momAct (labelSymm L) σ.realTorus.conj)
    (∅ : Set σ.realTorus.carrier) n) : KaroubiK σ.twist :=
  KaroubiK.mk (S.signPair D).triple

/-- The map from phases to Karoubi's group. -/
def toKaroubi : TorusPhases σ L →+ KaroubiK σ.twist :=
  Phases.lift (fun {k} _ _ D => S.tripleOf D)
    (fun W h => (FramePair.isFrameInvariant_triple.iso _ _ (S.signPair_iso h)).symm)
    (fun D h => KaroubiK.mk_of_eq (TwistedBundle.Gradation.ext_toFun fun x v => Subtype.ext (by
      show (flat (D.H x)).submatrix _ _ *ᵥ v.1 = (flat (D.H₀ x)).submatrix _ _ *ᵥ v.1
      rw [h])))
    (fun D D' => (FramePair.isFrameInvariant_triple.iso _ _ (S.signPair_sum D D')).trans
      (FramePair.isFrameInvariant_triple.sum _ _))
    (fun {k} _ _ P => by
      let M := (S.frameOf (ClassOps.ofRep P.rep)).reindex (Fintype.equivFin k)
      let c := fun (Z : σ.realTorus.carrier × unitInterval → Matrix k k ℂ) (t : unitInterval)
          (x : σ.twist.space) =>
        (flat (Z (x, t))).submatrix (Fintype.equivFin k).symm (Fintype.equivFin k).symm
      have hs : ∀ {Z : σ.realTorus.carrier × unitInterval → Matrix k k ℂ},
          FreeFermion.IsHam P.rep (FreeFermion.cylinderAct
            (momAct (labelSymm L) σ.realTorus.conj)) Z → ∀ t, M.IsSign (c Z t) := fun hZ t =>
        (S.isSign_flat (H := fun x => _) (hZ.comp (FreeFermion.cylinderSection t)
          fun i x => rfl)).reindex _
      have hcc : ∀ {Z : σ.realTorus.carrier × unitInterval → Matrix k k ℂ},
          FreeFermion.IsHam P.rep (FreeFermion.cylinderAct
            (momAct (labelSymm L) σ.realTorus.conj)) Z →
          Continuous fun p : unitInterval × σ.twist.space => c Z p.1 p.2 := fun hZ =>
        ((FreeFermion.continuous_flat_comp hZ.continuous hZ.herm hZ.unit).comp
          (continuous_snd.prodMk continuous_fst)).matrix_submatrix _ _
      exact FramePair.isFrameInvariant_triple.path M (c P.H) (c P.H₀) (hs P.ham) (hs P.ham₀)
        (hcc P.ham) (hcc P.ham₀))

/-- The value on a class. -/
lemma toKaroubi_cls (D : Data (labelSymm L) (momAct (labelSymm L) σ.realTorus.conj)
    (∅ : Set σ.realTorus.carrier) n) :
    S.toKaroubi (Phases.cls D) = KaroubiK.mk (S.signPair D).triple :=
  Phases.lift_cls _ _ _ _ _ D

/-- Sign fields of a constant frame come back as themselves. -/
lemma toKaroubi_constClass {N : ℕ} {M : TwistFrame σ.twist (Fin N)} (hM : S.IsConst M)
    {A A' : σ.Torus → Matrix (Fin N) (Fin N) ℂ} (hA : M.IsSign A) (hA' : M.IsSign A') :
    S.toKaroubi (S.constClass hM hA hA') =
      KaroubiK.mk (⟨N, M, A, A', hA, hA'⟩ : FramePair σ.twist).triple := by
  rw [constClass, S.toKaroubi_cls]
  refine FramePair.isFrameInvariant_triple.iso _ _ (FramePair.iso_of _ _ _ _
    (W := fun _ => 1) continuous_const (fun x => ?_) (fun x => ?_) (fun e x => ?_) (fun x => ?_)
    fun x => ?_)
  · simp
  · simp
  · rw [FreeFermion.cj_one, Matrix.mul_one, Matrix.one_mul]
    exact S.frame_ext hM (S.isConst_frameOf _)
      (((S.repAt_frameOf _).trans (ClassOps.toRep_ofRep _)).symm) e x
  · rw [Matrix.mul_one, Matrix.one_mul]
    exact (FreeFermion.flat_of_involution (hA.herm x) (hA.sq x)).symm
  · rw [Matrix.mul_one, Matrix.one_mul]
    exact (FreeFermion.flat_of_involution (hA'.herm x) (hA'.sq x)).symm

/-- A constant frame is its own completion. -/
def selfCompletion {N : ℕ} (M : TwistFrame σ.twist (Fin N)) : M.fullBand.Completion where
  rank := N
  frame := M
  embed _ := 1
  rest _ := 0
  intertwines := TwistFrame.intertwines_fullBand continuous_const fun e x => by simp
  isometry _ := by
    show (1 : Matrix _ _ ℂ)ᴴ * 1 = 1
    rw [conjTranspose_one, Matrix.one_mul]
  rest_odd := ⟨continuous_const, fun e x => by simp⟩
  rest_herm _ := isHermitian_zero
  rest_sq _ := by simp
  rest_embed _ := by simp

/-- Hamiltonians and their signs have one class. -/
lemma phaseOf_signPair (D : Data (labelSymm L) (momAct (labelSymm L) σ.realTorus.conj)
    (∅ : Set σ.realTorus.carrier) n) : S.phaseOf (S.signPair D) = Phases.cls D := by
  have hc : S.IsConst (selfCompletion (S.signPair D).frame).frame :=
    IsConst.reindex S (S.isConst_frameOf _) _
  rw [S.phaseOf_eq _ _ hc]
  refine (S.constClass_congr hc _ _ (S.signPair D).first_isSign (S.signPair D).second_isSign
    ?_ ?_).trans ((S.constClass_reindex (S.isConst_frameOf (ClassOps.ofRep D.rep))
      (S.isSign_flat D.ham) (S.isSign_flat D.ham₀) _).trans ?_)
  · funext x
    simp [BandFrame.Completion.complete, selfCompletion]
    exact (add_zero _).trans ((Matrix.mul_one _).trans (Matrix.one_mul _))
  · funext x
    simp [BandFrame.Completion.complete, selfCompletion]
    exact (add_zero _).trans ((Matrix.mul_one _).trans (Matrix.one_mul _))
  · refine (FreeFermion.Phases.cls_eq_of_segment ?_ (fun x t => ?_) fun x t => ?_).symm
    · exact ((S.repAt_frameOf _).trans (ClassOps.toRep_ofRep _)).symm
    · exact FreeFermion.isUnit_segment_flat (D.ham.herm x) (D.ham.unit x) t t.2
    · exact FreeFermion.isUnit_segment_flat (D.ham₀.herm x) (D.ham₀.unit x) t t.2

end ClassSplit

/-- **For a product of the translations with a class, Karoubi's group of the twisted Brillouin
torus is the group of phases of the class on it.** -/
theorem nonempty_karoubiK_phases (h : σ.IsProductWithClass L) :
    Nonempty (KaroubiK σ.twist ≃+
      Phases (labelSymm L) (momAct (labelSymm L) σ.realTorus.conj)
        (∅ : Set σ.realTorus.carrier)) := by
  obtain ⟨S⟩ := nonempty_classSplit h
  have : CompactSpace σ.twist.space := inferInstanceAs (CompactSpace σ.Torus)
  have : T2Space σ.twist.space := inferInstanceAs (T2Space σ.Torus)
  have : σ.twist.kernel.FiniteIndex := σ.finiteIndex
  have : Fintype (σ.twist.sym ⧸ σ.twist.kernel) := Subgroup.fintypeQuotientOfFiniteIndex
  refine ⟨S.isFrameInvariant_phaseOf.hom.toAddEquiv S.toKaroubi
    (FramePair.hom_ext fun P => ?_) (FreeFermion.Phases.hom_ext fun D => ?_)⟩
  · obtain ⟨C, hC⟩ := S.exists_const_completion P.frame P.second_isSign
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, S.isFrameInvariant_phaseOf.hom_triple,
      S.phaseOf_eq P C hC]
    exact (S.toKaroubi_constClass hC _ _).trans
      (C.mk_pair (ClassSplit.bandSign P.first_isSign) (ClassSplit.bandSign P.second_isSign))
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, S.toKaroubi_cls,
      S.isFrameInvariant_phaseOf.hom_triple, S.phaseOf_signPair]

/-- Karoubi's group of a product with a real class is the phases of the class of its degree. -/
theorem nonempty_karoubiK_real (h : σ.IsProductWithClass L) {s : ZMod 8}
    (hs : L.degree = Sum.inl s) :
    Nonempty (KaroubiK σ.twist ≃+
      Phases (FreeFermion.realClass s) (momAct _ σ.realTorus.conj)
        (∅ : Set σ.realTorus.carrier)) := by
  obtain ⟨e⟩ := nonempty_karoubiK_phases h
  obtain ⟨f⟩ := FreeFermion.labelPhases_real hs σ.realTorus.conj (∅ : Set σ.realTorus.carrier)
  exact ⟨e.trans f⟩

/-- Karoubi's group of a product with a complex class is the phases of the class of its degree. -/
theorem nonempty_karoubiK_complex (h : σ.IsProductWithClass L) {s : ZMod 2}
    (hs : L.degree = Sum.inr s) :
    Nonempty (KaroubiK σ.twist ≃+
      Phases (FreeFermion.complexClass s) (momAct _ σ.realTorus.conj)
        (∅ : Set σ.realTorus.carrier)) := by
  obtain ⟨e⟩ := nonempty_karoubiK_phases h
  obtain ⟨f⟩ := FreeFermion.labelPhases_complex hs σ.realTorus.conj (∅ : Set σ.realTorus.carrier)
  exact ⟨e.trans f⟩

end AltlandZirnbauer.LatticeSymmetry

end
