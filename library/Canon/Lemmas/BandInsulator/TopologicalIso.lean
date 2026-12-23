import Canon.Lemmas.BandInsulator.FreeBand

/-!
# Topological phases are Karoubi's group of the torus

The triple of the band of a pair and the pair of systems of a frame with two sign fields induce
inverse homomorphisms.

## Main results

* `AltlandZirnbauer.TopologicalPhases.exists_addEquiv_karoubiK`: the isomorphism, which sends a
  pair to any of its Bloch transforms.
-/

noncomputable section

open KTheory Matrix Bundle AltlandZirnbauer

namespace KTheory

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Equal bands with equal fields have isomorphic triples. -/
lemma BandFrame.triple_iso_of_eq {B B' : BandFrame τ n} (hB : B = B')
    {A A' D D' : τ.space → Matrix n n ℂ} (e : A = A') (e' : D = D') {hA : B.IsOddField A}
    {hs : ∀ x, A x * A x = B.P x} {hD : B.IsOddField D} {kD : ∀ x, D x * D x = B.P x}
    {hA' : B'.IsOddField A'} {hs' : ∀ x, A' x * A' x = B'.P x} {hD' : B'.IsOddField D'}
    {kD' : ∀ x, D' x * D' x = B'.P x} :
    (B.triple hA hs hD kD).Iso (B'.triple hA' hs' hD' kD') := by
  subst hB e e'
  exact ⟨_, TwistedBundle.IsIsoMap.refl _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A sign field of a frame is a sign field of its band. -/
lemma TwistFrame.IsSign.bandSign {M : TwistFrame τ n} {A : τ.space → Matrix n n ℂ}
    (h : M.IsSign A) : M.fullBand.IsSign A :=
  ⟨h.isOddField, h.herm, h.sq_band⟩

/-- The band of a reindexed sum of frames. -/
lemma TwistFrame.fullBand_sum_reindex (M : TwistFrame τ n) (M' : TwistFrame τ m) {k : Type}
    [Fintype k] [DecidableEq k] (e : n ⊕ m ≃ k) :
    ((M.sum M').reindex e).fullBand = (M.fullBand.sum M'.fullBand).reindex e := by
  refine BandFrame.ext' (fun x => ?_) fun g x => ?_
  · simp [TwistFrame.fullBand, TwistFrame.band, BandFrame.reindex, submatrix_one_equiv]
  · simp [TwistFrame.fullBand, TwistFrame.band, BandFrame.reindex, TwistFrame.reindex,
      TwistFrame.sum]

/-- A sign field of the band of a frame is a sign field of the frame. -/
lemma TwistFrame.isSign_of_fullBand {M : TwistFrame τ n} {A : τ.space → Matrix n n ℂ}
    (h : M.fullBand.IsSign A) : M.IsSign A :=
  ⟨⟨h.odd.continuous, fun e x => by
    simpa [TwistFrame.fullBand, TwistFrame.band] using h.odd.equiv e x⟩, h.herm, h.sq⟩

end KTheory

namespace AltlandZirnbauer

variable {d : ℕ} {σ : LatticeSymmetry d}

namespace TopologicalPhases

/-- The phase of the systems of a pair on a frame. -/
def ofFramePair (P : FramePair σ.twist) : TopologicalPhases σ :=
  mk (BandFrame.insulatorPair (B := P.frame.fullBand) (fun _ => rfl)
    P.first_isSign.bandSign.isGapped P.second_isSign.bandSign.isGapped)

/-- The phase is an invariant of pairs on frames. -/
theorem isFrameInvariant_ofFramePair : IsFrameInvariant (ofFramePair (σ := σ)) where
  iso P Q := by
    rintro ⟨W, hc, hl, hr, he, h₁, h₂⟩
    have hW : P.frame.fullBand.Intertwines Q.frame.fullBand W :=
      ⟨hc, fun _ => Matrix.one_mul _, fun _ => Matrix.mul_one _, fun e x => by
        simpa [TwistFrame.fullBand, TwistFrame.band] using he e x⟩
    refine InsulatorPair.mk_eq_of_intertwines (W := W)
      (P := BandFrame.insulatorPair (B := P.frame.fullBand) (fun _ => rfl)
        P.first_isSign.bandSign.isGapped P.second_isSign.bandSign.isGapped)
      (Q := BandFrame.insulatorPair (B := Q.frame.fullBand) (fun _ => rfl)
        Q.first_isSign.bandSign.isGapped Q.second_isSign.bandSign.isGapped)
      ?_ (fun x => (hl x).trans (P.frame.fullBand.latticeSystem_projMatrix x).symm)
      (fun x => (hr x).trans (Q.frame.fullBand.latticeSystem_projMatrix x).symm)
      (fun x => ?_) fun x => ?_
    · show P.frame.fullBand.latticeSystem.bandFrame.Intertwines
        Q.frame.fullBand.latticeSystem.bandFrame W
      rw [BandFrame.bandFrame_latticeSystem, BandFrame.bandFrame_latticeSystem]
      exact hW
    · exact ((congrArg (fun Z : Matrix (Fin P.rank) (Fin P.rank) ℂ => W x * Z)
        (BandFrame.field_hamiltonianOf _ P.first_isSign.bandSign.isGapped x)).trans
        (h₁ x).symm).trans (congrArg (fun Z : Matrix (Fin Q.rank) (Fin Q.rank) ℂ => Z * W x)
        (BandFrame.field_hamiltonianOf _ Q.first_isSign.bandSign.isGapped x)).symm
    · exact ((congrArg (fun Z : Matrix (Fin P.rank) (Fin P.rank) ℂ => W x * Z)
        (BandFrame.field_hamiltonianOf _ P.second_isSign.bandSign.isGapped x)).trans
        (h₂ x).symm).trans (congrArg (fun Z : Matrix (Fin Q.rank) (Fin Q.rank) ℂ => Z * W x)
        (BandFrame.field_hamiltonianOf _ Q.second_isSign.bandSign.isGapped x)).symm
  path M a b ha hb hac hbc :=
    mk_of_homotopic ⟨M.fullBand.latticeSystem, M.fullBand.isFree_latticeSystem fun _ => rfl,
      fun t => BandFrame.hamiltonianOf _ (ha t).bandSign.isGapped,
      fun t => BandFrame.hamiltonianOf _ (hb t).bandSign.isGapped,
      BandFrame.continuous_hamiltonianOf_op _ _ hac, BandFrame.continuous_hamiltonianOf_op _ _ hbc,
      rfl, rfl⟩
  sum P Q := BandFrame.mk_insulatorPair_sum (B := P.frame.fullBand) (B' := Q.frame.fullBand)
    (TwistFrame.fullBand_sum_reindex P.frame Q.frame finSumFinEquiv) (fun _ => rfl) (fun _ => rfl)
    _ _ _ _ _ (P.first_isSign.sum Q.first_isSign |>.reindex finSumFinEquiv).bandSign.isGapped
    (P.second_isSign.sum Q.second_isSign |>.reindex finSumFinEquiv).bandSign.isGapped
  eq M a ha := mk_of_eq rfl

/-- The map sending a pair to the class of the triple of its band. -/
def toKaroubiK : TopologicalPhases σ →+ KaroubiK σ.twist :=
  liftHom (fun P => KaroubiK.mk P.bandTriple)
    (fun _ _ h => InsulatorPair.mk_bandTriple_of_homotopic h)
    (fun _ _ _ h => InsulatorPair.mk_bandTriple_of_isDirectSum h) fun P h => by
      refine KaroubiK.mk_of_eq (TwistedBundle.Gradation.ext_toFun fun x v => Subtype.ext ?_)
      show P.first.sign x *ᵥ v.1 = P.second.sign x *ᵥ v.1
      rw [h]

/-- A pair has the phase of a pair of sign fields on a frame: its own, read through a
trivialisation of its band. -/
theorem exists_eq_ofFramePair (P : InsulatorPair σ) :
    ∃ F : FramePair σ.twist, mk P = ofFramePair F := by
  obtain ⟨N, ⟨T⟩⟩ := P.isFree.exists_trivialisation
  have h₁ := T.isGapped_field P.first.isGapped_field
  have h₂ := T.isGapped_field P.second.isGapped_field
  refine ⟨⟨N, T.frame, _, _, TwistFrame.isSign_of_fullBand h₁.isSign_flatField,
    TwistFrame.isSign_of_fullBand h₂.isSign_flatField⟩, ?_⟩
  refine (InsulatorPair.mk_eq_of_intertwines (P := P)
    (Q := BandFrame.insulatorPair (B := T.frame.fullBand) (fun _ => rfl) h₁ h₂)
    (W := fun χ => (T.W χ)ᴴ) ?_ (fun χ => ?_) (fun χ => ?_) (fun χ => ?_) fun χ => ?_).trans
    (BandFrame.mk_insulatorPair_flatField (fun _ => rfl) h₁ h₂)
  · show P.system.bandFrame.Intertwines T.frame.fullBand.latticeSystem.bandFrame _
    rw [BandFrame.bandFrame_latticeSystem]
    exact T.intertwines
  · exact (congrArg (· * (T.W χ)ᴴ) (conjTranspose_conjTranspose (T.W χ))).trans (T.right χ)
  · exact ((congrArg ((T.W χ)ᴴ * ·) (conjTranspose_conjTranspose (T.W χ))).trans (T.left χ)).trans
      (T.frame.fullBand.latticeSystem_projMatrix χ).symm
  · refine Eq.trans ?_ (congrArg (fun Z : Matrix (Fin N) (Fin N) ℂ => Z * (T.W χ)ᴴ)
      (BandFrame.field_hamiltonianOf _ h₁ χ)).symm
    show (T.W χ)ᴴ * P.first.field χ = (T.W χ)ᴴ * P.first.field χ * T.W χ * (T.W χ)ᴴ
    rw [Matrix.mul_assoc _ (T.W χ), T.right, Matrix.mul_assoc,
      P.first.isGapped_field.odd.mul_proj]
  · refine Eq.trans ?_ (congrArg (fun Z : Matrix (Fin N) (Fin N) ℂ => Z * (T.W χ)ᴴ)
      (BandFrame.field_hamiltonianOf _ h₂ χ)).symm
    show (T.W χ)ᴴ * P.second.field χ = (T.W χ)ᴴ * P.second.field χ * T.W χ * (T.W χ)ᴴ
    rw [Matrix.mul_assoc _ (T.W χ), T.right, Matrix.mul_assoc,
      P.second.isGapped_field.odd.mul_proj]

/-- The triple of a pair of sign fields on a frame is that of the band of its systems. -/
lemma exists_bandTriple_iso (F : FramePair σ.twist) :
    ∃ P : InsulatorPair σ, mk P = ofFramePair F ∧ P.bandTriple.Iso F.triple :=
  ⟨_, rfl, BandFrame.triple_iso_of_eq (n := Fin F.rank) F.frame.fullBand.bandFrame_latticeSystem
    ((BandFrame.sign_hamiltonianOf _).trans F.first_isSign.bandSign.flatField_eq)
    ((BandFrame.sign_hamiltonianOf _).trans F.second_isSign.bandSign.flatField_eq)⟩

/-- The class of the triple of a pair of sign fields on a frame is recovered from its phase. -/
lemma toKaroubiK_ofFramePair (F : FramePair σ.twist) :
    toKaroubiK (ofFramePair F) = KaroubiK.mk F.triple := by
  obtain ⟨P, hP, h⟩ := exists_bandTriple_iso F
  rw [← hP, toKaroubiK, liftHom_mk, KaroubiK.mk_iso h]

/-- Topological phases are Karoubi's group, by the Bloch transform. -/
theorem exists_addEquiv_karoubiK :
    ∃ Φ : TopologicalPhases σ ≃+ KaroubiK σ.twist,
      ∀ (P : InsulatorPair σ) (T : GradationTriple σ.twist),
        P.IsBlochTransform T → Φ (mk P) = KaroubiK.mk T := by
  refine ⟨toKaroubiK.toAddEquiv isFrameInvariant_ofFramePair.hom (hom_ext fun P => ?_)
    (FramePair.hom_ext fun F => ?_), fun P T h => ?_⟩
  · show isFrameInvariant_ofFramePair.hom (toKaroubiK (mk P)) = mk P
    obtain ⟨F, hF⟩ := exists_eq_ofFramePair P
    rw [hF, toKaroubiK_ofFramePair, isFrameInvariant_ofFramePair.hom_triple]
  · show toKaroubiK (isFrameInvariant_ofFramePair.hom (KaroubiK.mk F.triple)) =
      KaroubiK.mk F.triple
    rw [isFrameInvariant_ofFramePair.hom_triple, toKaroubiK_ofFramePair]
  · show toKaroubiK (mk P) = KaroubiK.mk T
    rw [toKaroubiK, liftHom_mk]
    exact (KaroubiK.mk_iso (InsulatorPair.iso_of_isBlochTransform h)).symm

end TopologicalPhases

end AltlandZirnbauer

end
