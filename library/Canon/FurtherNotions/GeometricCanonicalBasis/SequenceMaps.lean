import Canon.Lemmas.GeometricCanonicalBasis.SplitSequence
import Canon.FurtherNotions.GeometricCanonicalBasis.FlagScheme
import Canon.FurtherNotions.GeometricCanonicalBasis.SequenceScheme

/-!
# The maps of Lusztig's induction

The variety of the exact sequences `0 → W → V → T → 0` of representations of an oriented graph maps
to the spaces of representations on `W` and on `T`, and to the variety of the representations on `V`
with a stable graded subspace of the dimension of `W`. With these maps Lusztig's induction turns a
complex on each of the first two spaces into one on the space of representations on `V`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

section Flag

variable {I Ω : Type u} {t w : I → ℕ}

/-- The flag of an exact sequence `0 → W → V → T → 0` of free graded modules: `V`, the image of `W`,
zero. The matrices `A i` and `B i` are those of the maps from `W` and to `T`. -/
@[simps]
def PartialFlag.ofExact {R : Type*} [CommRing R] (A : ∀ i, Matrix (Fin ((t + w) i)) (Fin (w i)) R)
    (B : ∀ i, Matrix (Fin (t i)) (Fin ((t + w) i)) R)
    (h : ∀ i, Function.Injective (A i).mulVecLin ∧ Function.Surjective (B i).mulVecLin ∧
      (B i).mulVecLin.ker = (A i).mulVecLin.range) : PartialFlag R (t + w) ![t, w] where
  sub := ![⊤, fun i => (A i).mulVecLin.range, ⊥]
  sub_zero _ := rfl
  sub_last _ := rfl
  sub_succ_le := Fin.forall_fin_two.2 ⟨fun _ => le_top, fun _ => bot_le⟩
  nonempty_quotient := Fin.forall_fin_two.2
    ⟨fun i => ⟨(Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, (h i).2.2]; rfl)).trans
      (((B i).mulVecLin ∘ₗ Submodule.subtype ⊤).quotKerEquivOfSurjective fun v =>
        ((h i).2.1 v).imp' (fun u => ⟨u, trivial⟩) fun _ => id)⟩,
    fun i => ⟨(Submodule.quotEquivOfEqBot _ (Submodule.ker_subtype _)).trans
      (LinearEquiv.ofInjective _ (h i).1).symm⟩⟩

/-- A change of rings takes the flag of an exact sequence to the flag of its image. -/
theorem PartialFlag.map_ofExact {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    {A : ∀ i, Matrix (Fin ((t + w) i)) (Fin (w i)) R}
    {B : ∀ i, Matrix (Fin (t i)) (Fin ((t + w) i)) R} {h}
    {A' : ∀ i, Matrix (Fin ((t + w) i)) (Fin (w i)) R'}
    {B' : ∀ i, Matrix (Fin (t i)) (Fin ((t + w) i)) R'} {h'} (hφ : ∀ i, (A i).map φ = A' i) :
    (ofExact A B h).map φ = ofExact A' B' h' := by
  ext r i : 3
  fin_cases r
  · exact span_image_top φ
  · exact (span_image_range_mulVecLin φ (A i)).trans (by rw [hφ]; rfl)
  · refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain rfl : v = 0 := hv
    exact funext fun _ => map_zero φ

variable {out inn : Ω → I} {k : Type u} [Field k] [Finite I] {S S' : Scheme.{u}}

/-- The representation on `V` in an exact sequence `0 → W → V → T → 0` of representations, with the
flag that consists of `V`, the image of `W` and zero. -/
@[simps]
noncomputable def RepSequence.stableFlag (q : RepSequence out inn k t w S) :
    StableFlag out inn k (t + w) ![t, w] S where
  rep := q.mid
  flag s := .ofExact (fun i => (q.inc i).map (S.presheaf.germ ⊤ s trivial))
    (fun i => (q.proj i).map (S.presheaf.germ ⊤ s trivial)) fun i =>
      have ⟨_, _, h⟩ := (q.isExactPair i).exists_isSplitting (by simp) s
      h.exact
  exists_map_eq s := by
    choose U hU h using fun i => (q.isExactPair i).exists_opens_isSplitting (by simp) s
    choose L C h using fun i => h i (⨅ i, U i) (iInf_le U i)
    refine ⟨⨅ i, U i, ?_, .ofExact _ _ fun i => (h i).exact, fun s' hs =>
      PartialFlag.map_ofExact _ fun i => restrictMatrix_germ _ s' hs⟩
    rw [← SetLike.mem_coe, Opens.coe_iInf]
    exact Set.mem_iInter.2 hU
  stable s r h v hv := by
    fin_cases r
    · exact Submodule.mem_top
    · obtain ⟨u, rfl⟩ := hv
      refine ⟨((pointMatrix q.sub h).map (S.presheaf.germ ⊤ s trivial)).mulVec u, ?_⟩
      have e := congrArg (fun M : Matrix _ _ _ => M.map (S.presheaf.germ ⊤ s trivial))
        (q.mid_mul_inc h)
      simp only [Matrix.map_mul] at e
      exact (Matrix.mulVec_mulVec _ _ _).trans
        ((congrArg (fun M => Matrix.mulVec M u) e.symm).trans (Matrix.mulVec_mulVec _ _ _).symm)
    · obtain rfl : v = 0 := hv
      exact Matrix.mulVec_zero _

/-- The flag of the inverse image of an exact sequence is the inverse image of its flag. -/
theorem RepSequence.stableFlag_pullback (f : S' ⟶ S) (q : RepSequence out inn k t w S) :
    (q.pullback f).stableFlag = q.stableFlag.pullback f := by
  refine StableFlag.ext rfl (funext fun s => Eq.symm ?_)
  rw [stableFlag_flag, StableFlag.pullback_flag, stableFlag_flag]
  exact PartialFlag.map_ofExact _ fun i => Matrix.ext fun a b =>
    Scheme.Hom.germ_stalkMap_apply f ⊤ s trivial (q.inc i a b)

end Flag

variable {I Ω : Type u} (out inn : Ω → I)

/-- The number `d₁ - d₂` by which Lusztig's induction shifts a complex. Here `d₁` is the dimension
of the fibres of the map that sends an exact sequence `0 → W → V → T → 0` of representations to the
representations on `W` and `T`, and `d₂` is the dimension of the group of the automorphisms of the
graded vector spaces `W` and `T`, the fibres of `imageMap`. -/
noncomputable def inductionShift [Finite I] [Finite Ω] (t w : I → ℕ) : ℕ :=
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite Ω
  ∑ i, t i * w i + ∑ h, t (out h) * w (inn h)

/-- The shift is the sum of `t i * w i` over the vertices plus the sum of `t (out h) * w (inn h)`
over the arrows. -/
theorem inductionShift_eq [Finite I] [Finite Ω] (t w : I → ℕ) :
    inductionShift out inn t w = ∑ᶠ i, t i * w i + ∑ᶠ h, t (out h) * w (inn h) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite Ω
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  rfl

variable [Finite I] (k : Type u) [Field k] (t w : I → ℕ)

/-- The universal exact sequence. -/
noncomputable def universalSequence : RepSequence out inn k t w (sequenceScheme out inn k t w) :=
  (repSequenceFunctor out inn k t w).reprx

/-- The map that sends an exact sequence `0 → W → V → T → 0` to the representation on `W`. -/
noncomputable def subMap : sequenceScheme out inn k t w ⟶ repSpace out inn k w :=
  (universalSequence out inn k t w).sub

/-- The map that sends an exact sequence `0 → W → V → T → 0` to the representation on `T`. -/
noncomputable def quotMap : sequenceScheme out inn k t w ⟶ repSpace out inn k t :=
  (universalSequence out inn k t w).quot

/-- The map that sends an exact sequence `0 → W → V → T → 0` to the representation on `V` with the
image of `W`, a stable graded subspace of the dimension of `W`. -/
noncomputable def imageMap :
    sequenceScheme out inn k t w ⟶ flagScheme out inn k (t + w) ![t, w] :=
  (flagSchemeRepresentableBy out inn k (t + w) ![t, w]).homEquiv.symm
    (universalSequence out inn k t w).stableFlag

end ComparisonTheorems.GeometricCanonicalBasis
