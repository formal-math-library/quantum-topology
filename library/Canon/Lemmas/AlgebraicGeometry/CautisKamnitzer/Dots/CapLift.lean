/-
Flat deformations of the correspondences of caps and cups.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CapDeformation
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLocus

/-!
# Flat deformations of the correspondences of caps and cups

In the directions `c` for the shorter chains and `c` with `a, a` inserted at the cap for the longer
ones, the deformed correspondence of a cap is a flat deformation of the correspondence inside the
product of two charts; the same holds with the factors exchanged, for cups.  These are the lifts of
the kernels of caps and cups by which the dots pass to the other strand in the comparison with
Khovanov homology.

## Main definitions and results

* `CautisKamnitzer.capInsert`: the direction of the longer chains.
* `CautisKamnitzer.deformedCapRelation`, `CautisKamnitzer.deformedCupRelation`
* `CautisKamnitzer.deformedCap_flat`, `CautisKamnitzer.deformedCup_flat`
-/

noncomputable section

open DualNumber TrivSqZeroExt Submodule Algebra.TensorProduct

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {N n j : ℕ}

/-- The direction `c` with `a, a` inserted at `j`. -/
def capInsert (j : ℕ) (a : ℂ) (c : Fin n → ℂ) : Fin (n + 2) → ℂ := fun k =>
  if h : (k : ℕ) < j ∧ (k : ℕ) < n then c ⟨k, h.2⟩
  else if h' : j + 2 ≤ (k : ℕ) then c ⟨k - 2, by have := k.2; omega⟩ else a

section Param

variable {B : Type} [CommRing B] [Algebra ℂ B] (a : ℂ) (c : Fin n → ℂ) (e : B)

theorem deformationParam_capInsert_of_lt (hj : j ≤ n) {k : ℕ} (hk : k < j) :
    deformationParam (capInsert j a c) e k = deformationParam c e k := by
  rw [deformationParam, deformationParam, dif_pos (show k < n + 2 by omega),
    dif_pos (show k < n by omega), capInsert,
    dif_pos (show ((⟨k, _⟩ : Fin (n + 2)) : ℕ) < j ∧ k < n from ⟨hk, by omega⟩)]

theorem deformationParam_capInsert_of_eq {k : ℕ} (hk : k < n + 2) (h₁ : j ≤ k) (h₂ : k < j + 2) :
    deformationParam (capInsert j a c) e k = algebraMap ℂ B a * e := by
  rw [deformationParam, dif_pos hk, capInsert,
    dif_neg (show ¬(((⟨k, hk⟩ : Fin (n + 2)) : ℕ) < j ∧ k < n) from fun h => absurd h.1 (by
      show ¬k < j; omega)),
    dif_neg (show ¬j + 2 ≤ ((⟨k, hk⟩ : Fin (n + 2)) : ℕ) by show ¬j + 2 ≤ k; omega)]

theorem deformationParam_capInsert_add_two {k : ℕ} (hj : j ≤ k) (hk : k < n) :
    deformationParam (capInsert j a c) e (k + 2) = deformationParam c e k := by
  rw [deformationParam, deformationParam, dif_pos (show k + 2 < n + 2 by omega), dif_pos hk,
    capInsert, dif_neg (show ¬(((⟨k + 2, _⟩ : Fin (n + 2)) : ℕ) < j ∧ k + 2 < n) from
      fun h => absurd h.1 (by show ¬k + 2 < j; omega)),
    dif_pos (show j + 2 ≤ ((⟨k + 2, _⟩ : Fin (n + 2)) : ℕ) by show j + 2 ≤ k + 2; omega)]
  rfl

end Param

/-- The deformed correspondence of a cap, the shorter chains first. -/
def deformedCapRelation (N n j : ℕ) (a : ℂ) : DeformedRelation (Fin 2 × Fin N) :=
  fun B _ _ e M L => InDeformedCap j n (algebraMap ℂ B a * e) M L

/-- The deformed correspondence of a cup, the longer chains first. -/
def deformedCupRelation (N n j : ℕ) (a : ℂ) : DeformedRelation (Fin 2 × Fin N) :=
  fun B _ _ e L M => InDeformedCap j n (algebraMap ℂ B a * e) M L

section Points

variable {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ}

/-- At parameter zero the families of a deformed chain are the members of the chain it lifts. -/
theorem coordMap_comp_fst {A : Type} [CommRing A] [Algebra ℂ A] {W : Chain R N m}
    {M : ℕ → Submodule R[ε] (Fin 2 × Fin N → R[ε])}
    (hMW : ∀ k ≤ m, coordMap (fstHom ℂ R R).toRingHom (M k) = W.member k) (η : R →ₐ[ℂ] A) {k : ℕ}
    (hk : k ≤ m) :
    coordMap (η.comp (fstHom ℂ R R)).toRingHom (M k) = (W.map η.toRingHom).member k := by
  rw [member_map, ← hMW k hk, coordMap_algHom_comp]

/-- Composites with the reduction on the two factors. -/
theorem comp_reduceBoth {R' A : Type} [CommRing R'] [Algebra ℂ R'] [CommRing A] [Algebra ℂ A]
    (χ : R ⊗[ℂ] R' →ₐ[ℂ] A) :
    (χ.comp (reduceBoth R R')).comp includeLeft = (χ.comp includeLeft).comp (fstHom ℂ R R) ∧
      (χ.comp (reduceBoth R R')).comp includeRight =
        (χ.comp includeRight).comp (fstHom ℂ R' R') :=
  ⟨AlgHom.ext fun r => congrArg χ (by simp [reduceBoth]),
    AlgHom.ext fun r => congrArg χ (by simp [reduceBoth])⟩

end Points

variable {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
  {S : Finset (Frame N n)} {S' : Finset (Frame N (n + 2))} {c : Fin n → ℂ} {a : ℂ}
  {W : Chain R N n} {W' : Chain R' N (n + 2)}
  {M : ℕ → Submodule R[ε] (Fin 2 × Fin N → R[ε])}
  {L : ℕ → Submodule R'[ε] (Fin 2 × Fin N → R'[ε])}

/-- **A flat lift of a point is a point of the universal deformed chain.** -/
theorem exists_deformedPoint_of_isFlatLift {m : ℕ} {T : Finset (Frame N m)} {b : Fin m → ℂ}
    {V : Chain R N m} {L : ℕ → Submodule R[ε] (Fin 2 × Fin N → R[ε])}
    (hL : IsUniversalDeformed T b L)
    (hLV : ∀ k ≤ m, coordMap (fstHom ℂ R R).toRingHom (L k) = V.member k)
    (hV : ∀ t ∈ T, V.IsFramedBy t) {D : Type} [CommRing D] [Algebra ℂ D] (ρ : R →ₐ[ℂ] D)
    {L' : ℕ → Submodule D[ε] (Fin 2 × Fin N → D[ε])}
    (hL' : IsDeformedChain m (deformationParam b ε) L')
    (hlift : ∀ k ≤ m, IsFlatLift (L' k) ((V.map ρ.toRingHom).member k)) :
    ∃ g : R[ε] →ₐ[ℂ] D[ε], g ε = ε ∧ (fstHom ℂ D D).comp g = ρ.comp (fstHom ℂ R R) ∧
      ∀ k ≤ m, coordMap g.toRingHom (L k) = L' k := by
  have hfr : IsDeformedFramed T L' := fun t ht i => by
    refine (hlift i (Nat.le_of_lt_succ i.2)).isFramed ?_
    rw [member_eq_space _ i.2]
    exact (hV t ht).map ρ.toRingHom i
  obtain ⟨g, ⟨hgε, hg⟩, -⟩ := hL.2.2 D[ε] ε eps_mul_eps L' hL' hfr
  refine ⟨g, hgε, ?_, hg⟩
  have hz : deformationParam b (0 : D) = fun _ => 0 :=
    funext fun k => deformationParam_zero (A := D) _ k
  refine (hL.2.2 D 0 (mul_zero 0) (V.map ρ.toRingHom).member
    (hz ▸ (V.map ρ.toRingHom).isDeformedChain_member) (fun t ht i => ?_)).unique
    ⟨(congrArg TrivSqZeroExt.fst hgε).trans fst_eps, fun k hk => ?_⟩
    ⟨(congrArg ρ fst_eps).trans (map_zero ρ), fun k hk => coordMap_comp_fst hLV ρ hk⟩
  · rw [member_eq_space _ i.2]
    exact (hV t ht).map ρ.toRingHom i
  · rw [← coordMap_algHom_comp, hg k hk]
    exact (hlift k hk).coordMap_fst

/-- **A point of the correspondence lifts to the deformed one**, into the universal deformed
chains of the two charts. -/
theorem exists_deformedCapPoint (hN : n + 2 ≤ N) (hj : j ≤ n)
    (hM : IsUniversalDeformed S c M)
    (hMW : ∀ k ≤ n, coordMap (fstHom ℂ R R).toRingHom (M k) = W.member k) (hS : S.Nonempty)
    (hL : IsUniversalDeformed S' (capInsert j a c) L)
    (hLW : ∀ k ≤ n + 2, coordMap (fstHom ℂ R' R').toRingHom (L k) = W'.member k)
    (hW' : ∀ t ∈ S', W'.IsFramedBy t) {w : ℕ → Fin 2} (hw : stackFrame w hN ∈ S')
    {D : Type} [CommRing D] [Algebra ℂ D] (ρ : R →ₐ[ℂ] D) (ρ' : R' →ₐ[ℂ] D)
    (h : CapRel j (W.map ρ.toRingHom) (W'.map ρ'.toRingHom)) :
    ∃ (f : R[ε] →ₐ[ℂ] D[ε]) (g : R'[ε] →ₐ[ℂ] D[ε]), f ε = ε ∧ g ε = ε ∧
      (fstHom ℂ D D).comp f = ρ.comp (fstHom ℂ R R) ∧
      (fstHom ℂ D D).comp g = ρ'.comp (fstHom ℂ R' R') ∧
      InDeformedCap j n (algebraMap ℂ D[ε] a * ε) (fun k => coordMap f.toRingHom (M k))
        fun k => coordMap g.toRingHom (L k) := by
  let f : R[ε] →ₐ[ℂ] D[ε] := extendHom ((inlAlgHom ℂ D D).comp ρ) ε eps_mul_eps
  have hfε : f ε = ε := extendHom_eps _ _ eps_mul_eps
  have hf : (fstHom ℂ D D).comp f = ρ.comp (fstHom ℂ R R) :=
    algHom_eq_of_inl_of_eps
      (fun r => (congrArg TrivSqZeroExt.fst (extendHom_inl _ _ eps_mul_eps r)).trans
        ((fst_inl D (ρ r)).trans (congrArg ρ (fst_inl R r)).symm))
      ((congrArg TrivSqZeroExt.fst hfε).trans
        (fst_eps.trans ((map_zero ρ).symm.trans (congrArg ρ fst_eps).symm)))
  have hd : IsDeformedChain n (deformationParam c ε) fun k => coordMap f.toRingHom (M k) := by
    have := hM.1.map f.toRingHom
    rwa [show (fun k => f.toRingHom (deformationParam c ε k)) = deformationParam c ε from
      funext fun k => (map_deformationParam f c ε k).trans (by rw [hfε])] at this
  have hflat : ∀ k ≤ n, IsFlatLift (coordMap f.toRingHom (M k))
      ((W.map ρ.toRingHom).member k) := fun k hk => by
    obtain ⟨s, hs⟩ := hS
    obtain ⟨P, hP⟩ := hM.2.1 s hs ⟨k, Nat.lt_succ_of_le hk⟩
    have := IsFlatLift.of_isFrameMatrix (hP.coordMap f.toRingHom)
    rwa [coordMap_algHom_comp, hf, coordMap_comp_fst hMW ρ hk] at this
  obtain ⟨cf, e, hb⟩ := exists_isStepBasis ((hW' _ hw).map ρ'.toRingHom) (show j < n + 2 by omega)
  obtain ⟨L', hL', hrel, hlift, -⟩ := exists_inDeformedCap hN hj hd (deformationParam_eq c ε)
    (q := algebraMap ℂ D[ε] a * ε) (by simp)
    (fun k hk => deformationParam_capInsert_of_lt a c ε hj hk)
    (deformationParam_capInsert_of_eq a c ε (by omega) le_rfl (by omega))
    (deformationParam_capInsert_of_eq a c ε (by omega) (by omega) (by omega))
    (fun k hk hk' => deformationParam_capInsert_add_two a c ε hk hk') hflat h hb
  obtain ⟨g, hgε, hgfst, hg⟩ := exists_deformedPoint_of_isFlatLift hL hLW hW' ρ' hL' hlift
  exact ⟨f, g, hfε, hgε, hf, hgfst, hrel.congr hj (fun _ _ => rfl) fun k hk => (hg k hk).symm⟩

/-- The parameters and members of a point of the special fibre. -/
theorem isRelatedAt_comp_reduceBoth_iff (hN : n + 2 ≤ N) (hj : j ≤ n)
    (hMW : ∀ k ≤ n, coordMap (fstHom ℂ R R).toRingHom (M k) = W.member k)
    (hLW : ∀ k ≤ n + 2, coordMap (fstHom ℂ R' R').toRingHom (L k) = W'.member k)
    {A : Type} [CommRing A] [Algebra ℂ A] (ρ : R →ₐ[ℂ] A) (ρ' : R' →ₐ[ℂ] A) :
    InDeformedCap j n (algebraMap ℂ A a * 0)
        (fun k => coordMap (ρ.comp (fstHom ℂ R R)).toRingHom (M k))
        (fun k => coordMap (ρ'.comp (fstHom ℂ R' R')).toRingHom (L k)) ↔
      CapRel j (W.map ρ.toRingHom) (W'.map ρ'.toRingHom) := by
  rw [mul_zero, ← inDeformedCap_zero_iff hN]
  exact ⟨fun h => h.congr hj (fun k hk => coordMap_comp_fst hMW ρ hk) fun k hk =>
      coordMap_comp_fst hLW ρ' hk,
    fun h => h.congr hj (fun k hk => (coordMap_comp_fst hMW ρ hk).symm) fun k hk =>
      (coordMap_comp_fst hLW ρ' hk).symm⟩

/-- The related pairs are closed, whichever factor carries the shorter chains. -/
theorem exists_ideal_capPoints {T : Type} [CommRing T] [Algebra ℂ T] (hj : j ≤ n)
    (hM : IsUniversalDeformed S c M) (hS : S.Nonempty)
    (hL : IsUniversalDeformed S' (capInsert j a c) L)
    (hS' : S'.Nonempty) (ι₁ : R[ε] →ₐ[ℂ] T) (ι₂ : R'[ε] →ₐ[ℂ] T) (e e' : T) :
    ∃ E : Ideal T, ∀ (B : Type) [CommRing B] [Algebra ℂ B] (φ : T →ₐ[ℂ] B),
      (∀ x ∈ E, φ x = 0) ↔ φ e = φ e' ∧ InDeformedCap j n (algebraMap ℂ B a * φ e)
        (fun k => coordMap (φ.comp ι₁).toRingHom (M k))
        fun k => coordMap (φ.comp ι₂).toRingHom (L k) := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, ht⟩ := hS'
  obtain ⟨E, hE⟩ := exists_ideal_inDeformedCap j n (algebraMap ℂ T a * e)
    (M := fun k => coordMap ι₁.toRingHom (M k)) (L := fun k => coordMap ι₂.toRingHom (L k))
    (fun k hk => ⟨_, _, (hM.2.1 s hs ⟨k, Nat.lt_succ_of_le hk⟩).coordMap _⟩) hj
    fun k hk => ⟨_, _, (hL.2.1 t ht ⟨k, by omega⟩).coordMap _⟩
  refine ⟨E ⊔ Ideal.span {e - e'}, fun B _ _ φ => ?_⟩
  have hsup : (∀ x ∈ E ⊔ Ideal.span {e - e'}, φ x = 0) ↔ (∀ x ∈ E, φ x = 0) ∧ φ (e - e') = 0 := by
    show E ⊔ Ideal.span {e - e'} ≤ RingHom.ker φ ↔ E ≤ RingHom.ker φ ∧ e - e' ∈ RingHom.ker φ
    rw [sup_le_iff, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
  have h : (∀ x ∈ E, φ x = 0) ↔ InDeformedCap j n (algebraMap ℂ B a * φ e)
      (fun k => coordMap (φ.comp ι₁).toRingHom (M k))
      fun k => coordMap (φ.comp ι₂).toRingHom (L k) := by
    simp only [← coordMap_algHom_comp]
    have := hE B φ.toRingHom
    rwa [show φ.toRingHom (algebraMap ℂ T a * e) = algebraMap ℂ B a * φ e by simp] at this
  rw [hsup, h, map_sub, sub_eq_zero, and_comm]

/-- The product of two points that lift the reductions lifts the reduction. -/
theorem fstHom_comp_productMap {A : Type} [CommRing A] [Algebra ℂ A] (χ : R ⊗[ℂ] R' →ₐ[ℂ] A)
    {f : R[ε] →ₐ[ℂ] A[ε]} {g : R'[ε] →ₐ[ℂ] A[ε]}
    (hf : (fstHom ℂ A A).comp f = (χ.comp includeLeft).comp (fstHom ℂ R R))
    (hg : (fstHom ℂ A A).comp g = (χ.comp includeRight).comp (fstHom ℂ R' R')) :
    (fstHom ℂ A A).comp (productMap f g) = χ.comp (reduceBoth R R') := by
  refine Algebra.TensorProduct.ext ?_ ?_
  · rw [AlgHom.comp_assoc, productMap_left, hf, (comp_reduceBoth χ).1]
  · refine AlgHom.ext fun r => ?_
    show (fstHom ℂ A A) (productMap f g (1 ⊗ₜ r)) = χ (reduceBoth R R' (1 ⊗ₜ r))
    rw [productMap_apply_tmul, map_one, one_mul]
    exact (DFunLike.congr_fun hg r).trans (by simp [reduceBoth])

/-- Lifts of a point of the product on the two factors give a lift on the product. -/
theorem exists_productLift {A : Type} [CommRing A] [Algebra ℂ A] (χ : R ⊗[ℂ] R' →ₐ[ℂ] A)
    {f : R[ε] →ₐ[ℂ] A[ε]} {g : R'[ε] →ₐ[ℂ] A[ε]} (hfε : f ε = ε) (hgε : g ε = ε)
    (hf : (fstHom ℂ A A).comp f = (χ.comp includeLeft).comp (fstHom ℂ R R))
    (hg : (fstHom ℂ A A).comp g = (χ.comp includeRight).comp (fstHom ℂ R' R')) :
    ∃ ψ : R[ε] ⊗[ℂ] R'[ε] →ₐ[ℂ] A[ε], ψ (epsLeft R R') = ε ∧
      (fstHom ℂ A A).comp ψ = χ.comp (reduceBoth R R') ∧ ψ (epsRight R R') = ε ∧
      ψ.comp includeLeft = f ∧ ψ.comp includeRight = g :=
  ⟨productMap f g, by simp [hfε], fstHom_comp_productMap χ hf hg, by simp [hgε],
    productMap_left f g, productMap_right f g⟩

variable (hN : n + 2 ≤ N) (hj : j ≤ n) (hM : IsUniversalDeformed S c M)
  (hMW : ∀ k ≤ n, coordMap (fstHom ℂ R R).toRingHom (M k) = W.member k) (hS : S.Nonempty)
  (hL : IsUniversalDeformed S' (capInsert j a c) L)
  (hLW : ∀ k ≤ n + 2, coordMap (fstHom ℂ R' R').toRingHom (L k) = W'.member k)
  (hW' : ∀ t ∈ S', W'.IsFramedBy t) {w : ℕ → Fin 2} (hw : stackFrame w hN ∈ S')

include hN hj hM hMW hS hL hLW hW' hw

/-- **The deformed correspondence of a cap is a flat deformation of the correspondence.** -/
theorem deformedCap_flat {I : Ideal (R ⊗[ℂ] R')}
    (hI : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (χ : R ⊗[ℂ] R' →ₐ[ℂ] A),
      (∀ x ∈ I, χ x = 0) ↔ CapRel j (W.map (χ.comp includeLeft).toRingHom)
        (W'.map (χ.comp includeRight).toRingHom)) :
    (deformedLocusIdeal (deformedCapRelation N n j a) M L).map (reduceBoth R R') = I ∧
      ∀ g, epsLeft R R' * g ∈ deformedLocusIdeal (deformedCapRelation N n j a) M L →
        g ∈ deformedLocusIdeal (deformedCapRelation N n j a) M L ⊔
          Ideal.span {epsLeft R R'} := by
  have hfib : HasSpecialFibre (deformedCapRelation N n j a) M L I := fun A _ _ χ => by
    refine (hI A χ).trans (Iff.trans ?_ (and_iff_right ?_).symm)
    · show _ ↔ InDeformedCap j n (algebraMap ℂ A a * χ (reduceBoth R R' (epsLeft R R'))) _ _
      rw [(reduceBoth_eps χ).1, (comp_reduceBoth χ).1, (comp_reduceBoth χ).2]
      exact (isRelatedAt_comp_reduceBoth_iff hN hj hMW hLW _ _).symm
    · exact (reduceBoth_eps χ).1.trans (reduceBoth_eps χ).2.symm
  obtain ⟨E, hE⟩ := exists_ideal_capPoints (T := R[ε] ⊗[ℂ] R'[ε]) hj hM hS hL ⟨_, hw⟩ includeLeft
      includeRight (epsLeft R R') (epsRight R R')
  have hclosed : IsClosedDeformedRelation (deformedCapRelation N n j a) M L :=
    ⟨E, fun B _ _ φ => hE B φ⟩
  refine ⟨map_deformedLocusIdeal hfib hclosed, fun g => mem_sup_of_eps_mul_mem hfib hclosed ?_⟩
  let χ := Ideal.Quotient.mkₐ ℂ I
  obtain ⟨f, f', hfε, hf'ε, hf, hf', hrel⟩ := exists_deformedCapPoint hN hj hM hMW hS hL hLW hW' hw
    (χ.comp includeLeft) (χ.comp includeRight)
    ((hI _ χ).1 fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx)
  obtain ⟨ψ, hψε, hψ, hψε', hψl, hψr⟩ := exists_productLift χ hfε hf'ε hf hf'
  refine ⟨ψ, hψε, hψ, hψε.trans hψε'.symm, ?_⟩
  show InDeformedCap j n (algebraMap ℂ _ a * ψ (epsLeft R R')) _ _
  rw [hψl, hψr, hψε]
  exact hrel

/-- **The deformed correspondence of a cup is a flat deformation of the correspondence.** -/
theorem deformedCup_flat {I : Ideal (R' ⊗[ℂ] R)}
    (hI : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (χ : R' ⊗[ℂ] R →ₐ[ℂ] A),
      (∀ x ∈ I, χ x = 0) ↔ CapRel j (W.map (χ.comp includeRight).toRingHom)
        (W'.map (χ.comp includeLeft).toRingHom)) :
    (deformedLocusIdeal (deformedCupRelation N n j a) L M).map (reduceBoth R' R) = I ∧
      ∀ g, epsLeft R' R * g ∈ deformedLocusIdeal (deformedCupRelation N n j a) L M →
        g ∈ deformedLocusIdeal (deformedCupRelation N n j a) L M ⊔
          Ideal.span {epsLeft R' R} := by
  have hfib : HasSpecialFibre (deformedCupRelation N n j a) L M I := fun A _ _ χ => by
    refine (hI A χ).trans (Iff.trans ?_ (and_iff_right ?_).symm)
    · show _ ↔ InDeformedCap j n (algebraMap ℂ A a * χ (reduceBoth R' R (epsLeft R' R))) _ _
      rw [(reduceBoth_eps χ).1, (comp_reduceBoth χ).1, (comp_reduceBoth χ).2]
      exact (isRelatedAt_comp_reduceBoth_iff hN hj hMW hLW _ _).symm
    · exact (reduceBoth_eps χ).1.trans (reduceBoth_eps χ).2.symm
  obtain ⟨E, hE⟩ := exists_ideal_capPoints (T := R'[ε] ⊗[ℂ] R[ε]) hj hM hS hL ⟨_, hw⟩ includeRight
      includeLeft (epsLeft R' R) (epsRight R' R)
  have hclosed : IsClosedDeformedRelation (deformedCupRelation N n j a) L M :=
    ⟨E, fun B _ _ φ => hE B φ⟩
  refine ⟨map_deformedLocusIdeal hfib hclosed, fun g => mem_sup_of_eps_mul_mem hfib hclosed ?_⟩
  let χ := Ideal.Quotient.mkₐ ℂ I
  obtain ⟨f, f', hfε, hf'ε, hf, hf', hrel⟩ := exists_deformedCapPoint hN hj hM hMW hS hL hLW hW' hw
    (χ.comp includeRight) (χ.comp includeLeft)
    ((hI _ χ).1 fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx)
  obtain ⟨ψ, hψε, hψ, hψε', hψl, hψr⟩ := exists_productLift χ hf'ε hfε hf' hf
  refine ⟨ψ, hψε, hψ, hψε.trans hψε'.symm, ?_⟩
  show InDeformedCap j n (algebraMap ℂ _ a * ψ (epsLeft R' R)) _ _
  rw [hψl, hψr, hψε]
  exact hrel

end CautisKamnitzer

end
