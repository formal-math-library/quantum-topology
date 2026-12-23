import Canon.Lemmas.BandInsulator.SymmorphicBundles
import Canon.Lemmas.FurtherTheory.BandInsulator.Cancellation
import Canon.Lemmas.FurtherTheory.BandInsulator.DirectSum

/-!
# Bloch transforms, momenta and direct sums, characterised

The action on the Brillouin torus is the one on momenta, the Bloch transforms of a system are one
isomorphism class of bundles, and pairs of Hamiltonians have direct sums.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.momentumAct_eq_iff`: the momentum of a state after a symmetry.
* `AltlandZirnbauer.GappedSystem.exists_forall_isBlochTransform_iff`,
  `AltlandZirnbauer.InsulatorPair.exists_forall_isBlochTransform_iff`: the Bloch transforms are the
  bundles isomorphic to one of them.
* `AltlandZirnbauer.InsulatorPair.exists_isDirectSum`: two pairs have a direct sum.
-/

noncomputable section

open Matrix Bundle KTheory

namespace AltlandZirnbauer

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- The symmetries act on the functions on the group, antilinearly where `φ` is `-1`. -/
def regularRep (σ : LatticeSymmetry d) : σ.sym →* AddMonoid.End (σ.sym → ℂ) where
  toFun h :=
    { toFun := fun f x => signConj (σ.antiunitary h) (f (h⁻¹ * x))
      map_zero' := funext fun x => map_zero _
      map_add' := fun f f' => funext fun x => map_add _ _ _ }
  map_one' := by
    ext f x
    show signConj (σ.antiunitary 1) (f (1⁻¹ * x)) = f x
    simp [signConj]
  map_mul' h k := by
    ext f x
    show signConj (σ.antiunitary (h * k)) (f ((h * k)⁻¹ * x)) =
      signConj (σ.antiunitary h) (signConj (σ.antiunitary k) (f (k⁻¹ * (h⁻¹ * x))))
    rcases Int.units_eq_one_or (σ.antiunitary h) with h₁ | h₁ <;>
      rcases Int.units_eq_one_or (σ.antiunitary k) with h₂ | h₂ <;>
        simp [signConj, h₁, h₂, mul_assoc]

/-- `momentumAct g χ` is the one momentum to which `g` carries the momentum `χ`: wherever the
symmetries act by operators that are linear or antilinear as `φ` says, the operator of `g` carries
the states on which translations act by `χ` to states on which they act by `momentumAct g χ`. -/
theorem LatticeSymmetry.momentumAct_eq_iff (g : σ.sym) (χ χ' : σ.Torus) :
    σ.momentumAct g χ = χ' ↔
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : σ.sym →* AddMonoid.End V),
        (∀ h (z : ℂ) v, ρ h (z • v) = signConj (σ.antiunitary h) z • ρ h v) →
        ∀ v, (∀ n : σ.translations, ρ n v = (χ n : ℂ) • v) →
          ∀ n : σ.translations, ρ n (ρ g v) = (χ' n : ℂ) • ρ g v := by
  constructor
  · rintro rfl V _ _ ρ hρ v hv n
    have h : (n : σ.sym) * g = g * (σ.conjTranslation g⁻¹ n : σ.translations) := by
      simp [LatticeSymmetry.conjTranslation, mul_assoc]
    calc ρ n (ρ g v) = ρ (n * g) v := by rw [map_mul]; rfl
      _ = ρ g (ρ (σ.conjTranslation g⁻¹ n : σ.translations) v) := by rw [h, map_mul]; rfl
      _ = _ := by rw [hv, hρ, signConj_coe_circle]; rfl
  · intro H
    classical
    let v : σ.sym → ℂ := fun x => if hx : x ∈ σ.translations then ((χ ⟨x, hx⟩)⁻¹ : Circle) else 0
    have hv : ∀ n : σ.translations, regularRep σ n v = (χ n : ℂ) • v := fun n => by
      funext x
      show signConj (σ.antiunitary n) (v ((n : σ.sym)⁻¹ * x)) = (χ n : ℂ) * v x
      rw [σ.antiunitary_translation n n.2]
      by_cases hx : x ∈ σ.translations
      · have hx' : (n : σ.sym)⁻¹ * x ∈ σ.translations := mul_mem (inv_mem n.2) hx
        have e : χ ⟨_, hx'⟩ = (χ n)⁻¹ * χ ⟨x, hx⟩ :=
          (MonoidHom.map_mul (χ : σ.translations →* Circle) n⁻¹ ⟨x, hx⟩).trans
            (congrArg (· * χ ⟨x, hx⟩) (MonoidHom.map_inv (χ : σ.translations →* Circle) n))
        simp only [v, dif_pos hx, dif_pos hx', e]
        simp [signConj, mul_comm]
      · have hx' : (n : σ.sym)⁻¹ * x ∉ σ.translations := fun h =>
          hx ((Subgroup.mul_mem_cancel_left _ (inv_mem n.2)).1 h)
        simp [v, hx, hx']
    refine DFunLike.ext _ _ fun n => ?_
    have h := congrFun (H _ (regularRep σ) (fun h z v => funext fun x => map_mul (signConj _) z _)
      v hv n) g
    have h₁ : regularRep σ g v g = 1 := by
      show signConj (σ.antiunitary g) (v (g⁻¹ * g)) = 1
      have e : χ ⟨1, one_mem _⟩ = 1 := MonoidHom.map_one (χ : σ.translations →* Circle)
      simp [v, e]
    set m := σ.conjTranslation g⁻¹ n with hm
    have hmn : g⁻¹ * ((n : σ.sym)⁻¹ * g) = (m⁻¹ : σ.translations) := by
      simp [hm, LatticeSymmetry.conjTranslation, mul_assoc]
    have h₂ : regularRep σ n (regularRep σ g v) g = signConj (σ.antiunitary g) (χ m) := by
      show signConj (σ.antiunitary n)
        (signConj (σ.antiunitary g) (v (g⁻¹ * ((n : σ.sym)⁻¹ * g)))) = _
      have e : χ m⁻¹ = (χ m)⁻¹ := MonoidHom.map_inv (χ : σ.translations →* Circle) m
      rw [σ.antiunitary_translation n n.2, hmn,
        show v (m⁻¹ : σ.translations) = ((χ m⁻¹)⁻¹ : Circle) from dif_pos (m⁻¹).2, e, inv_inv]
      simp [signConj]
    refine Circle.ext ?_
    rw [σ.momentumAct_apply, ← signConj_coe_circle, ← h₂, h]
    show (χ' n : ℂ) * regularRep σ g v g = _
    rw [h₁, mul_one]

/-- A Bloch frame transported along an isomorphism. -/
lemma LatticeSystem.IsBlochFrame.comp {S : LatticeSystem σ} {E F : TwistedBundle σ.twist}
    {ψ : ∀ χ : σ.twist.space, F.bundle.E χ →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank)}
    (hψ : S.IsBlochFrame F ψ) {f : ∀ χ, E.bundle.E χ ≃ₗ[ℂ] F.bundle.E χ} (hf : E.IsIsoMap F f) :
    S.IsBlochFrame E fun χ => ψ χ ∘ₗ (f χ).toLinearMap := by
  obtain ⟨hinj, hemb, hop⟩ := hψ
  let e : TotalSpace ℂ E.bundle.E ≃ₜ TotalSpace ℂ F.bundle.E :=
    { toFun := fun p => ⟨p.proj, f p.proj p.snd⟩
      invFun := fun p => ⟨p.proj, (f p.proj).symm p.snd⟩
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := hf.continuous
      continuous_invFun := hf.continuous_symm }
  refine ⟨fun χ => ⟨(hinj χ).1.comp (f χ).injective, ?_⟩, hemb.comp e.isEmbedding, fun g => ?_⟩
  · rw [← (hinj χ).2]
    exact (f χ).surjective.range_comp (ψ χ)
  · obtain ⟨U, hU, hUψ⟩ := hop g
    refine ⟨U, hU, fun χ v => (hUψ χ (f χ v)).trans ?_⟩
    exact congrArg (ψ _) (hf.map_op g rfl v).symm

/-- The sign of a Hamiltonian transported along an isomorphism. -/
lemma LatticeSystem.IsSignOf.comp {S : LatticeSystem σ} {E F : TwistedBundle σ.twist}
    {ψ : ∀ χ : σ.twist.space, F.bundle.E χ →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank)}
    {H : S.Hamiltonian} {η : F.Gradation} (hη : S.IsSignOf F ψ H η)
    {f : ∀ χ, E.bundle.E χ ≃ₗ[ℂ] F.bundle.E χ} {η' : E.Gradation}
    (h : ∀ χ v, f χ (η'.toFun χ v) = η.toFun χ (f χ v)) :
    S.IsSignOf E (fun χ => ψ χ ∘ₗ (f χ).toLinearMap) H η' := by
  obtain ⟨U, hU, hs⟩ := hη
  refine ⟨U, hU, fun χ v => ⟨fun w hw => ?_, fun hv => ?_⟩⟩
  · simpa [h] using (hs χ (f χ v)).1 (f χ w) hw
  · simpa [h] using (hs χ (f χ v)).2 (by simpa using hv)

/-- The Bloch transforms of a gapped system are the graded bundles isomorphic to one of them. -/
theorem GappedSystem.exists_forall_isBlochTransform_iff (P : GappedSystem σ) :
    ∃ T, ∀ T', P.IsBlochTransform T' ↔ T'.Iso T := by
  refine ⟨P.bandGraded, fun T => ⟨iso_of_isBlochTransform, ?_⟩⟩
  rintro ⟨f, hf, hg⟩
  obtain ⟨ψ, hψ, hs⟩ := P.isBlochTransform_bandGraded
  exact ⟨_, hψ.comp hf, hs.comp hg⟩

/-- The Bloch transforms of a pair are the triples isomorphic to one of them. -/
theorem InsulatorPair.exists_forall_isBlochTransform_iff (P : InsulatorPair σ) :
    ∃ T, ∀ T', P.IsBlochTransform T' ↔ T'.Iso T := by
  refine ⟨P.bandTriple, fun T => ⟨iso_of_isBlochTransform, ?_⟩⟩
  rintro ⟨f, hf, hg, hg'⟩
  obtain ⟨ψ, hψ, hs, hs'⟩ := P.isBlochTransform_bandTriple
  exact ⟨_, hψ.comp hf, hs.comp hg, hs'.comp hg'⟩

/-- Hamiltonians of the two summands give one of the sum. -/
lemma LatticeSystem.Splitting.exists_hamiltonian {S Q R : LatticeSystem σ}
    (s : LatticeSystem.Splitting S Q R) (H : Q.Hamiltonian) (K : R.Hamiltonian) :
    ∃ G : S.Hamiltonian, ∀ v,
      s.equiv (G.op v) = WithLp.toLp 2 (H.op (s.equiv v).fst, K.op (s.equiv v).snd) := by
  have hU : S.bandFrame.Intertwines Q.bandFrame s.left :=
    ⟨s.left.continuous, s.proj_mul_left, s.left_mul_proj, s.left_equiv⟩
  have hV : S.bandFrame.Intertwines R.bandFrame s.right :=
    ⟨s.right.continuous, s.proj_mul_right, s.right_mul_proj, s.right_equiv⟩
  refine ⟨FurtherTheory.BandInsulator.ofField S (BandFrame.isGapped_pullback hU hV
    s.left_coisometry s.right_coisometry s.left_right s.isometry H.isGapped_field
    K.isGapped_field), s.equiv_op (fun χ => ?_) fun χ => ?_⟩
  · refine (congrArg (s.left χ * ·) (FurtherTheory.BandInsulator.field_ofField _ χ)).trans ?_
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, s.left_coisometry, s.left_right, Matrix.zero_mul, Matrix.zero_mul,
      add_zero]
    exact congrArg (· * s.left χ) (H.proj_mul_field χ)
  · have h : s.right χ * (s.left χ)ᴴ = 0 := by simpa using congrArg conjTranspose (s.left_right χ)
    refine (congrArg (s.right χ * ·) (FurtherTheory.BandInsulator.field_ofField _ χ)).trans ?_
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h, s.right_coisometry, Matrix.zero_mul, Matrix.zero_mul, zero_add]
    exact congrArg (· * s.right χ) (K.proj_mul_field χ)

/-- Any two pairs of Hamiltonians have a direct sum. -/
theorem InsulatorPair.exists_isDirectSum (P Q : InsulatorPair σ) :
    ∃ A : InsulatorPair σ, A.IsDirectSum P Q := by
  obtain ⟨N, ⟨T⟩⟩ := P.isFree.exists_trivialisation
  obtain ⟨M, ⟨T'⟩⟩ := Q.isFree.exists_trivialisation
  let B := (P.system.bandFrame.sum Q.system.bandFrame).reindex finSumFinEquiv
  let s : LatticeSystem.Splitting B.latticeSystem P.system Q.system :=
    ⟨BandFrame.sumFst P.system.bandFrame, BandFrame.sumSnd Q.system.bandFrame,
      BandFrame.sumFst_mul_adjoint _, BandFrame.sumSnd_mul_adjoint _,
      BandFrame.sumFst_mul_sumSnd _ _,
      fun χ => (BandFrame.sum_adjoint_mul P.system.bandFrame Q.system.bandFrame χ).trans
        (B.latticeSystem_projMatrix χ).symm,
      fun e χ => (BandFrame.sumFst_equiv P.system.bandFrame Q.system.bandFrame e χ).trans
        (congrArg (_ * ·) (B.latticeSystem_repMatrix e χ).symm),
      fun e χ => (BandFrame.sumSnd_equiv P.system.bandFrame Q.system.bandFrame e χ).trans
        (congrArg (_ * ·) (B.latticeSystem_repMatrix e χ).symm)⟩
  have hfree : B.latticeSystem.IsFree := by
    refine FurtherTheory.BandInsulator.isFree_of_frame B
      ⟨fun χ => (fromBlocks (T.W χ) 0 0 (T'.W χ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
        (T.W.continuous.matrix_fromBlocks continuous_const continuous_const
          T'.W.continuous).matrix_submatrix _ _⟩ (fun χ => ?_) fun χ => ?_
    · show ((fromBlocks (T.W χ) 0 0 (T'.W χ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ *
        (fromBlocks (T.W χ) 0 0 (T'.W χ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = 1
      simp [conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose,
        fromBlocks_multiply, T.left, T'.left]
    · show (fromBlocks (T.W χ) 0 0 (T'.W χ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
        ((fromBlocks (T.W χ) 0 0 (T'.W χ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ =
        (fromBlocks (P.system.bandFrame.P χ) 0 0 (Q.system.bandFrame.P χ)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm
      simp [conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose,
        fromBlocks_multiply, T.right, T'.right]
  obtain ⟨G, hG⟩ := s.exists_hamiltonian P.first Q.first
  obtain ⟨K, hK⟩ := s.exists_hamiltonian P.second Q.second
  exact ⟨⟨B.latticeSystem, hfree, G, K⟩, s.equiv, s.isSumMap, hG, hK⟩

end AltlandZirnbauer

end
