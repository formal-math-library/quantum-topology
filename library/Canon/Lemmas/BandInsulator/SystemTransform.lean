import Canon.Lemmas.BandInsulator.SystemRelations

/-!
# Bloch transforms are graded bands

The band of a system with the signs of its Hamiltonians is a Bloch transform, and every Bloch
transform is isomorphic to it.

## Main results

* `AltlandZirnbauer.GappedSystem.isBlochTransform_bandGraded`,
  `AltlandZirnbauer.InsulatorPair.isBlochTransform_bandTriple`: transforms exist.
* `AltlandZirnbauer.GappedSystem.iso_of_isBlochTransform`,
  `AltlandZirnbauer.InsulatorPair.iso_of_isBlochTransform`: they are unique up to isomorphism.
-/

noncomputable section

open KTheory Matrix Bundle
open scoped InnerProductSpace

namespace AltlandZirnbauer

open FreeFermion (cj cjVec sgn)

variable {d : ℕ} {σ : LatticeSymmetry d}

namespace LatticeSystem

variable (S : LatticeSystem σ)

/-- The projection applied to a vector. -/
lemma proj_apply (χ : σ.twist.space) (u : EuclideanSpace ℂ (Fin S.rank)) :
    S.proj χ u = WithLp.toLp 2 (S.bandFrame.P χ *ᵥ u.ofLp) :=
  (σ.symbolMap_matrixOf S.proj χ u).symm

/-- The symbol of an element applied to a vector. -/
lemma symbol_rep_eq {e : σ.extension.carrier}
    {U : σ.Torus → EuclideanSpace ℂ (Fin S.rank) → EuclideanSpace ℂ (Fin S.rank)}
    (hU : σ.HasBlochSymbol (σ.extension.ext.rightHom e) (S.inFrame (S.rep e)) U) (χ : σ.Torus)
    (u : EuclideanSpace ℂ (Fin S.rank)) :
    U χ u = LatticeSymmetry.symbolMap (S.repMatrix e χ)
      (σ.anti (σ.extension.ext.rightHom e)) u := by
  rw [show S.inFrame (S.rep e) = σ.symbolOp _ (S.repMatrix e) from funext (S.inFrame_rep e)] at hU
  obtain ⟨K, hK, hv⟩ := σ.exists_eq_symbolOp _ (σ.symbolOp_add _ _) (σ.symbolOp_smul _ _)
    (σ.continuous_symbolOp _ _) hU
  rw [hv, σ.symbolOp_injective _ hK]

/-- The symbol of a Hamiltonian applied to a vector. -/
lemma Hamiltonian.symbol_op_eq {S : LatticeSystem σ} (H : S.Hamiltonian)
    {U : σ.Torus → EuclideanSpace ℂ (Fin S.rank) → EuclideanSpace ℂ (Fin S.rank)}
    (hU : σ.HasBlochSymbol 1 (S.inFrame H.op) U) (χ : σ.Torus)
    (u : EuclideanSpace ℂ (Fin S.rank)) :
    U χ u = WithLp.toLp 2 (H.field χ *ᵥ u.ofLp) := by
  rw [show S.inFrame H.op = σ.symbolOp 1 H.field from H.exists_field.choose_spec] at hU
  obtain ⟨K, hK, hv⟩ := σ.exists_eq_symbolOp 1 (σ.symbolOp_add _ _) (σ.symbolOp_smul _ _)
    (σ.continuous_symbolOp _ _) hU
  rw [hv, σ.symbolOp_injective _ hK]
  simp [LatticeSymmetry.symbolMap, LatticeSymmetry.anti, cjVec]

/-- A fibre of the band in the euclidean space. -/
def bandCoe (χ : σ.twist.space) :
    S.bandFrame.twisted.bundle.E χ →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank) :=
  (WithLp.linearEquiv 2 ℂ (Fin S.rank → ℂ)).symm.toLinearMap.comp (Submodule.subtype _)

/-- The value of the inclusion of a fibre. -/
lemma bandCoe_apply (χ : σ.twist.space) (v : S.bandFrame.twisted.bundle.E χ) :
    S.bandCoe χ v = WithLp.toLp 2 v.1 :=
  rfl

/-- The band with its inclusion is a Bloch frame. -/
theorem isBlochFrame_bandCoe : S.IsBlochFrame S.bandFrame.twisted S.bandCoe := by
  have d := FreeFermion.rangeBundle_isInducing (P := S.bandFrame.P)
    (hc := S.bandFrame.P.continuous) (hP := S.bandFrame.idem)
  refine ⟨fun χ => ⟨fun v w h => Subtype.ext (congrArg WithLp.ofLp h), ?_⟩, ⟨?_, ?_⟩, fun e => ?_⟩
  · refine Set.ext fun u => ⟨?_, ?_⟩
    · rintro ⟨v, rfl⟩
      refine ⟨S.bandCoe χ v, ?_⟩
      rw [proj_apply, bandCoe_apply]
      exact congrArg (WithLp.toLp 2)
        ((FreeFermion.mem_range_mulVecLin_iff (S.bandFrame.idem χ)).1 v.2)
    · rintro ⟨w, rfl⟩
      exact ⟨⟨S.bandFrame.P χ *ᵥ w.ofLp, w.ofLp, rfl⟩, (S.proj_apply χ w).symm⟩
  · exact ((Homeomorph.refl σ.Torus).prodCongr
      (PiLp.homeomorph 2 fun _ : Fin S.rank => ℂ).symm).isInducing.comp d
  · intro p q h
    obtain ⟨x, v⟩ := p
    obtain ⟨y, w⟩ := q
    obtain rfl : x = y := congrArg Prod.fst h
    exact congrArg (TotalSpace.mk x) (Subtype.ext (congrArg (fun z => z.2.ofLp) h))
  · refine ⟨_, (funext (S.inFrame_rep e) : S.inFrame (S.rep e) = _) ▸
      σ.hasBlochSymbol_symbolOp _ (S.repMatrix e), fun χ v => ?_⟩
    rfl

/-- The sign of a Hamiltonian is the gradation of a Bloch frame. -/
theorem Hamiltonian.isSignOf_sign {S : LatticeSystem σ} (H : S.Hamiltonian) :
    S.IsSignOf S.bandFrame.twisted S.bandCoe H
      (S.bandFrame.gradation H.isSign_sign.odd H.isSign_sign.sq) := by
  refine ⟨fun χ u => WithLp.toLp 2 (H.field χ *ᵥ u.ofLp), ?_, fun χ v => ⟨fun w hw => ?_, ?_⟩⟩
  · rw [show S.inFrame H.op = σ.symbolOp 1 H.field from H.exists_field.choose_spec]
    have h := σ.hasBlochSymbol_symbolOp 1 H.field
    simpa [LatticeSymmetry.symbolMap, LatticeSymmetry.anti, cjVec] using h
  · have hw' : w.1 = H.field χ *ᵥ v.1 := congrArg WithLp.ofLp hw
    show WithLp.toLp 2 (H.sign χ *ᵥ w.1) = WithLp.toLp 2 (H.field χ *ᵥ (H.sign χ *ᵥ v.1))
    rw [hw', mulVec_mulVec, mulVec_mulVec]
    exact congrArg (fun A => WithLp.toLp 2 (A *ᵥ v.1)) (H.isGapped_field.flatField_comm χ)
  · intro hv
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    show 0 < ((H.field χ *ᵥ (H.sign χ *ᵥ v.1)) ⬝ᵥ star v.1).re
    rw [dotProduct_comm, mulVec_mulVec]
    exact H.isGapped_field.pos_flatField χ
      ((FreeFermion.mem_range_mulVecLin_iff (S.bandFrame.idem χ)).1 v.2)
      fun h => hv (Subtype.ext h)

variable {S} {E : TwistedBundle σ.twist}
  {ψ : ∀ χ : σ.twist.space, E.bundle.E χ →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank)}

/-- A Bloch frame is isomorphic to the band. -/
theorem IsBlochFrame.exists_isoMap (hψ : S.IsBlochFrame E ψ) :
    ∃ f, E.IsIsoMap S.bandFrame.twisted f ∧ ∀ χ v, WithLp.toLp 2 (f χ v).1 = ψ χ v := by
  obtain ⟨hinj, hemb, hop⟩ := hψ
  have hmem : ∀ χ (v : E.bundle.E χ),
      (ψ χ v).ofLp ∈ LinearMap.range (S.bandFrame.P χ).mulVecLin := fun χ v => by
    obtain ⟨u, hu⟩ : ψ χ v ∈ Set.range (S.proj χ) := (hinj χ).2 ▸ Set.mem_range_self v
    exact ⟨u.ofLp, (congrArg WithLp.ofLp (hu.symm.trans (S.proj_apply χ u))).symm⟩
  let f : ∀ χ, E.bundle.E χ →ₗ[ℂ] S.bandFrame.twisted.bundle.E χ := fun χ =>
    ((WithLp.linearEquiv 2 ℂ (Fin S.rank → ℂ)).toLinearMap.comp (ψ χ)).codRestrict _ (hmem χ)
  have hbij : ∀ χ, Function.Bijective (f χ) := fun χ => by
    refine ⟨fun v w h => (hinj χ).1 (WithLp.ofLp_injective 2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨u, hu⟩
    have e := (FreeFermion.mem_range_mulVecLin_iff (S.bandFrame.idem χ)).1 hu
    obtain ⟨v, hv⟩ : WithLp.toLp 2 u ∈ Set.range (ψ χ) :=
      (hinj χ).2.symm ▸ ⟨WithLp.toLp 2 u, (S.proj_apply χ _).trans (congrArg (WithLp.toLp 2) e)⟩
    exact ⟨v, Subtype.ext (congrArg WithLp.ofLp hv)⟩
  have d := FreeFermion.rangeBundle_isInducing (P := S.bandFrame.P)
    (hc := S.bandFrame.P.continuous) (hP := S.bandFrame.idem)
  refine ⟨fun χ => LinearEquiv.ofBijective (f χ) (hbij χ), ⟨?_, ?_, fun e {x y} h v => ?_⟩,
    fun χ v => rfl⟩
  · exact d.continuous_iff.2 (((continuous_fst).prodMk
      ((PiLp.continuous_ofLp 2 fun _ => ℂ).comp continuous_snd)).comp hemb.continuous)
  · refine hemb.isInducing.continuous_iff.2 ?_
    refine ((continuous_fst.prodMk ((PiLp.continuous_toLp 2 fun _ => ℂ).comp
      continuous_snd)).comp d.continuous).congr fun p => Prod.ext rfl ?_
    show WithLp.toLp 2 p.snd.1 = ψ p.proj ((LinearEquiv.ofBijective (f _) (hbij _)).symm p.snd)
    conv_lhs => rw [← (LinearEquiv.ofBijective (f _) (hbij _)).apply_symm_apply p.snd]
    rfl
  · subst h
    obtain ⟨U, hU, hUψ⟩ := hop e
    refine Subtype.ext ?_
    show (ψ _ (E.op e rfl v)).ofLp = S.repMatrix e x *ᵥ cjVec _ (ψ x v).ofLp
    exact congrArg WithLp.ofLp ((hUψ x v).symm.trans (S.symbol_rep_eq hU x _))

/-- The gradation of a sign is the sign. -/
theorem IsSignOf.apply_eq {H : S.Hamiltonian} {η : E.Gradation} (hη : S.IsSignOf E ψ H η)
    {f : ∀ χ, E.bundle.E χ ≃ₗ[ℂ] S.bandFrame.twisted.bundle.E χ}
    (hf : E.IsIsoMap S.bandFrame.twisted f)
    (hfψ : ∀ χ v, WithLp.toLp 2 (f χ v).1 = ψ χ v) (χ : σ.twist.space) (v : E.bundle.E χ) :
    f χ (η.toFun χ v) =
      (S.bandFrame.gradation H.isSign_sign.odd H.isSign_sign.sq).toFun χ (f χ v) := by
  obtain ⟨U, hU, hη⟩ := hη
  set A := S.bandFrame.gradationField (hf.push η) with hA
  have hodd := S.bandFrame.isOddField_gradationField (hf.push η)
  have happ : ∀ w : E.bundle.E χ, A χ *ᵥ (f χ w).1 = (f χ (η.toFun χ w)).1 := fun w => by
    rw [hA, BandFrame.gradationField, BandFrame.fieldOf_mulVec_coe]
    simp [TwistedBundle.IsIsoMap.push]
  have hfix : ∀ {u : Fin S.rank → ℂ}, S.bandFrame.P χ *ᵥ u = u →
      ∃ w, (f χ w).1 = u := fun {u} hu =>
    ⟨(f χ).symm ⟨u, (FreeFermion.mem_range_mulVecLin_iff (S.bandFrame.idem χ)).2 hu⟩,
      congrArg Subtype.val ((f χ).apply_symm_apply _)⟩
  have key : A χ = H.sign χ := by
    refine H.isGapped_field.flatField_unique χ (hodd.proj_mul χ) (hodd.mul_proj χ)
      (S.bandFrame.gradationField_sq _ χ) ?_ fun u hu hne => ?_
    · refine Matrix.ext_of_mulVec_single fun i => ?_
      have e1 : A χ * H.field χ = A χ * H.field χ * S.bandFrame.P χ := by
        rw [Matrix.mul_assoc, show H.field χ * S.bandFrame.P χ = H.field χ from
          H.field_mul_proj χ]
      have e2 : H.field χ * A χ = H.field χ * A χ * S.bandFrame.P χ := by
        rw [Matrix.mul_assoc, hodd.mul_proj]
      obtain ⟨w, hw⟩ := hfix (u := S.bandFrame.P χ *ᵥ Pi.single i 1)
        (by rw [mulVec_mulVec, S.bandFrame.idem])
      obtain ⟨w', hw'⟩ := hfix (u := H.field χ *ᵥ (f χ w).1)
        (by rw [mulVec_mulVec]; exact congrArg (· *ᵥ (f χ w).1) (H.proj_mul_field χ))
      have h0 := (hη χ w).1 w' ((hfψ χ w').symm.trans ((congrArg (WithLp.toLp 2) hw').trans
        ((H.symbol_op_eq hU χ _).symm.trans (congrArg (U χ) (hfψ χ w)))))
      have h := congrArg WithLp.ofLp (((hfψ χ _).trans h0).trans
        ((congrArg (U χ) (hfψ χ _).symm).trans (H.symbol_op_eq hU χ _)))
      rw [e1, e2, ← mulVec_mulVec, ← mulVec_mulVec (M := H.field χ * A χ), ← hw,
        ← mulVec_mulVec, ← mulVec_mulVec, happ, ← hw', happ]
      exact h
    · obtain ⟨w, hw⟩ := hfix hu
      have h := (hη χ w).2 fun h0 => hne (by rw [← hw, h0, map_zero]; rfl)
      rw [← hfψ, ← hfψ] at h
      erw [H.symbol_op_eq hU] at h
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      change 0 < ((H.field χ *ᵥ (f χ (η.toFun χ w)).1) ⬝ᵥ star (f χ w).1).re at h
      rw [dotProduct_comm, ← happ, mulVec_mulVec, hw] at h
      exact h
  refine Subtype.ext ?_
  show _ = H.sign χ *ᵥ (f χ v).1
  rw [← key, happ]

end LatticeSystem

namespace GappedSystem

/-- The graded band is a Bloch transform. -/
theorem isBlochTransform_bandGraded (P : GappedSystem σ) : P.IsBlochTransform P.bandGraded :=
  ⟨P.system.bandCoe, P.system.isBlochFrame_bandCoe, P.hamiltonian.isSignOf_sign⟩

/-- Every Bloch transform is isomorphic to the graded band. -/
theorem iso_of_isBlochTransform {P : GappedSystem σ}
    {T : GradedTwistedBundle σ.twist (.trivial _)} (h : P.IsBlochTransform T) :
    T.Iso P.bandGraded := by
  obtain ⟨ψ, hψ, hs⟩ := h
  obtain ⟨f, hf, hfψ⟩ := hψ.exists_isoMap
  exact ⟨f, hf, hs.apply_eq hf hfψ⟩

end GappedSystem

namespace InsulatorPair

/-- The triple of the band is a Bloch transform. -/
theorem isBlochTransform_bandTriple (P : InsulatorPair σ) : P.IsBlochTransform P.bandTriple :=
  ⟨P.system.bandCoe, P.system.isBlochFrame_bandCoe, P.first.isSignOf_sign,
    P.second.isSignOf_sign⟩

/-- Every Bloch transform is isomorphic to the triple of the band. -/
theorem iso_of_isBlochTransform {P : InsulatorPair σ} {T : GradationTriple σ.twist}
    (h : P.IsBlochTransform T) : T.Iso P.bandTriple := by
  obtain ⟨ψ, hψ, hs₁, hs₂⟩ := h
  obtain ⟨f, hf, hfψ⟩ := hψ.exists_isoMap
  exact ⟨f, hf, hs₁.apply_eq hf hfψ, hs₂.apply_eq hf hfψ⟩

end InsulatorPair

end AltlandZirnbauer

end
