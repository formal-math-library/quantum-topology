/-
Rings of incidence loci over intersections of charts.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Overlap

/-!
# Rings of incidence loci

For a relation between chains and sets `S`, `T` of frames, the pairs of related chains framed by
all frames of `S` and of `T` are the points of at most one algebra.  Where such an algebra exists,
enlarging `S` and `T` localises it at one element.

## Main definitions and results

* `CautisKamnitzer.IsLocusRing`: the universal related pair.
* `CautisKamnitzer.IsLocusRing.exists_algEquiv`: uniqueness.
* `CautisKamnitzer.IsLocusRing.exists_isLocalizationAway`: enlarging the sets of frames.
* `CautisKamnitzer.exists_isLocusRing_of_ideal`: from an ideal cutting out the relation.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

/-- A relation between chains over every ring. -/
abbrev ChainRelation (N n N' n' : ℕ) : Type 1 :=
  ∀ (A : Type) [CommRing A], Chain A N n → Chain A N' n' → Prop

variable {A B B' : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing B'] [Algebra ℂ B'] {N n N' n' : ℕ} {Rel : ChainRelation N n N' n'}
  {S S' : Finset (Frame N n)} {T T' : Finset (Frame N' n')}
  {K : Chain B N n} {L : Chain B N' n'} {K' : Chain B' N n} {L' : Chain B' N' n'}

/-- `(K, L)` over `B` is universal among related pairs framed by all frames of `S` and of `T`. -/
def IsLocusRing (Rel : ChainRelation N n N' n') (S : Finset (Frame N n))
    (T : Finset (Frame N' n')) (K : Chain B N n) (L : Chain B N' n') : Prop :=
  (∀ s ∈ S, K.IsFramedBy s) ∧ (∀ t ∈ T, L.IsFramedBy t) ∧ Rel B K L ∧
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] (K' : Chain A N n) (L' : Chain A N' n'),
      (∀ s ∈ S, K'.IsFramedBy s) → (∀ t ∈ T, L'.IsFramedBy t) → Rel A K' L' →
        ∃! φ : B →ₐ[ℂ] A, K.map φ.toRingHom = K' ∧ L.map φ.toRingHom = L'

namespace IsLocusRing

/-- Maps out of the ring of a locus are determined by the pair. -/
theorem algHom_ext (hB : IsLocusRing Rel S T K L) {φ ψ : B →ₐ[ℂ] A}
    (hrel : Rel A (K.map φ.toRingHom) (L.map φ.toRingHom))
    (hK : K.map φ.toRingHom = K.map ψ.toRingHom) (hL : L.map φ.toRingHom = L.map ψ.toRingHom) :
    φ = ψ :=
  (hB.2.2.2 A _ _ (fun s hs => (hB.1 s hs).map _) (fun t ht => (hB.2.1 t ht).map _) hrel).unique
    ⟨rfl, rfl⟩ ⟨hK.symm, hL.symm⟩

/-- The ring of a locus is unique. -/
theorem exists_algEquiv (hB : IsLocusRing Rel S T K L) (hB' : IsLocusRing Rel S T K' L') :
    ∃ e : B ≃ₐ[ℂ] B', K.map e.toAlgHom.toRingHom = K' ∧ L.map e.toAlgHom.toRingHom = L' := by
  obtain ⟨φ, ⟨hφK, hφL⟩, -⟩ := hB.2.2.2 B' K' L' hB'.1 hB'.2.1 hB'.2.2.1
  obtain ⟨ψ, ⟨hψK, hψL⟩, -⟩ := hB'.2.2.2 B K L hB.1 hB.2.1 hB.2.2.1
  have hid {C : Type} [CommRing C] [Algebra ℂ C] {M : Chain C N n} :
      M.map (AlgHom.id ℂ C).toRingHom = M := M.map_id
  have hid' {C : Type} [CommRing C] [Algebra ℂ C] {M : Chain C N' n'} :
      M.map (AlgHom.id ℂ C).toRingHom = M := M.map_id
  have h1K : K'.map (φ.comp ψ).toRingHom = K' :=
    (K'.map_map ψ.toRingHom φ.toRingHom).symm.trans (by rw [hψK, hφK])
  have h1L : L'.map (φ.comp ψ).toRingHom = L' :=
    (L'.map_map ψ.toRingHom φ.toRingHom).symm.trans (by rw [hψL, hφL])
  have h2K : K.map (ψ.comp φ).toRingHom = K :=
    (K.map_map φ.toRingHom ψ.toRingHom).symm.trans (by rw [hφK, hψK])
  have h2L : L.map (ψ.comp φ).toRingHom = L :=
    (L.map_map φ.toRingHom ψ.toRingHom).symm.trans (by rw [hφL, hψL])
  refine ⟨AlgEquiv.ofAlgHom φ ψ (hB'.algHom_ext ?_ ?_ ?_) (hB.algHom_ext ?_ ?_ ?_), hφK, hφL⟩
  · rw [h1K, h1L]
    exact hB'.2.2.1
  · rw [h1K, hid]
  · rw [h1L, hid']
  · rw [h2K, h2L]
    exact hB.2.2.1
  · rw [h2K, hid]
  · rw [h2L, hid']

/-- An isomorphism carries the universal pair along. -/
theorem map_algEquiv (hB : IsLocusRing Rel S T K L) (e : B ≃ₐ[ℂ] B')
    (hrel : Rel B' (K.map e.toAlgHom.toRingHom) (L.map e.toAlgHom.toRingHom)) :
    IsLocusRing Rel S T (K.map e.toAlgHom.toRingHom) (L.map e.toAlgHom.toRingHom) := by
  refine ⟨fun s hs => (hB.1 s hs).map _, fun t ht => (hB.2.1 t ht).map _, hrel,
    fun A _ _ K' L' hK' hL' h => ?_⟩
  obtain ⟨φ, ⟨hφK, hφL⟩, huniq⟩ := hB.2.2.2 A K' L' hK' hL' h
  have hcomp (ψ : B' →ₐ[ℂ] A) {m k : ℕ} (M : Chain B m k) :
      (M.map e.toAlgHom.toRingHom).map ψ.toRingHom = M.map (ψ.comp e.toAlgHom).toRingHom :=
    M.map_map _ _
  refine ⟨φ.comp e.symm.toAlgHom, ⟨?_, ?_⟩, fun ψ hψ => ?_⟩
  · rw [hcomp, show (φ.comp e.symm.toAlgHom).comp e.toAlgHom = φ from
      AlgHom.ext fun x => congrArg φ (e.symm_apply_apply x), hφK]
  · rw [hcomp, show (φ.comp e.symm.toAlgHom).comp e.toAlgHom = φ from
      AlgHom.ext fun x => congrArg φ (e.symm_apply_apply x), hφL]
  · rw [← huniq (ψ.comp e.toAlgHom) ⟨(hcomp ψ K).symm.trans hψ.1, (hcomp ψ L).symm.trans hψ.2⟩]
    exact AlgHom.ext fun x => (congrArg ψ (e.apply_symm_apply x)).symm

/-- **Enlarging the sets of frames localises the ring at one element**, provided the relation is
kept by base change. -/
theorem exists_isLocalizationAway
    (hRel : ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') (M : Chain A N n)
      (M' : Chain A N' n'), Rel A M M' → Rel A' (M.map f) (M'.map f))
    (hB : IsLocusRing Rel S T K L) (hB' : IsLocusRing Rel S' T' K' L')
    (hS : S.Nonempty) (hT : T.Nonempty) (hSS' : S ⊆ S') (hTT' : T ⊆ T') :
    ∃ (φ : B →ₐ[ℂ] B') (g : B), K.map φ.toRingHom = K' ∧ L.map φ.toRingHom = L' ∧
      letI := φ.toRingHom.toAlgebra
      IsLocalization.Away g B' := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, ht⟩ := hT
  obtain ⟨χ, hχ⟩ := exists_map_universalChain_eq (hB.1 s hs)
  obtain ⟨ξ, hξ⟩ := exists_map_universalChain_eq (hB.2.1 t ht)
  let gK : B := χ (∏ u ∈ S', frameMinor s u)
  let gL : B := ξ (∏ u ∈ T', frameMinor t u)
  let g := gK * gL
  let ι : B →ₐ[ℂ] Localization.Away g := IsScalarTower.toAlgHom ℂ B _
  have hrelι : Rel _ (K.map ι.toRingHom) (L.map ι.toRingHom) := hRel _ _ _ _ _ hB.2.2.1
  have hι : IsUnit (ι g) := IsLocalization.Away.algebraMap_isUnit g
  rw [map_mul] at hι
  have hcompK {C : Type} [CommRing C] [Algebra ℂ C] (ω : B →ₐ[ℂ] C) :
      (universalChain s).map (ω.comp χ).toRingHom = K.map ω.toRingHom := by
    rw [← hχ, map_map]
    rfl
  have hcompL {C : Type} [CommRing C] [Algebra ℂ C] (ω : B →ₐ[ℂ] C) :
      (universalChain t).map (ω.comp ξ).toRingHom = L.map ω.toRingHom := by
    rw [← hξ, map_map]
    rfl
  have huni : IsLocusRing Rel S' T' (K.map ι.toRingHom) (L.map ι.toRingHom) := by
    refine ⟨fun u hu => hcompK ι ▸ (isFramedBy_map_universalChain_iff s u _).2
      (isUnit_of_dvd_unit (map_dvd (ι.comp χ) (Finset.dvd_prod_of_mem _ hu))
        (isUnit_of_mul_isUnit_left hι)),
      fun u hu => hcompL ι ▸ (isFramedBy_map_universalChain_iff t u _).2
        (isUnit_of_dvd_unit (map_dvd (ι.comp ξ) (Finset.dvd_prod_of_mem _ hu))
          (isUnit_of_mul_isUnit_right hι)), hrelι, fun A _ _ M M' hM hM' h => ?_⟩
    obtain ⟨ω, ⟨hωK, hωL⟩, -⟩ :=
      hB.2.2.2 A M M' (fun u hu => hM u (hSS' hu)) (fun u hu => hM' u (hTT' hu)) h
    have hu : IsUnit (ω g) := by
      rw [map_mul]
      refine IsUnit.mul ?_ ?_
      · rw [show ω gK = ω.comp χ (∏ u ∈ S', frameMinor s u) from rfl, map_prod, IsUnit.prod_iff]
        exact fun u hu => (isFramedBy_map_universalChain_iff s u _).1
          (((hcompK ω).trans hωK).symm ▸ hM u hu)
      · rw [show ω gL = ω.comp ξ (∏ u ∈ T', frameMinor t u) from rfl, map_prod, IsUnit.prod_iff]
        exact fun u hu => (isFramedBy_map_universalChain_iff t u _).1
          (((hcompL ω).trans hωL).symm ▸ hM' u hu)
    let ψ : Localization.Away g →ₐ[ℂ] A := IsLocalization.Away.liftAlgHom g (f := ω) hu
    have hψ : ψ.comp ι = ω := AlgHom.ext fun x => IsLocalization.Away.lift_eq _ hu x
    have hlift (θ : Localization.Away g →ₐ[ℂ] A) {m k : ℕ} (P : Chain B m k) :
        (P.map ι.toRingHom).map θ.toRingHom = P.map (θ.comp ι).toRingHom := P.map_map _ _
    refine ⟨ψ, ⟨by rw [hlift, hψ, hωK], by rw [hlift, hψ, hωL]⟩, fun θ hθ => ?_⟩
    have hθK := (hlift θ K).symm.trans hθ.1
    have hθL := (hlift θ L).symm.trans hθ.2
    have h' : Rel A (K.map (θ.comp ι).toRingHom) (L.map (θ.comp ι).toRingHom) := by
      rw [hθK, hθL]
      exact h
    refine IsLocalization.algHom_ext (Submonoid.powers g) (hψ.symm ▸ ?_)
    exact hB.algHom_ext h' (hθK.trans hωK.symm) (hθL.trans hωL.symm)
  obtain ⟨e, heK, heL⟩ := huni.exists_algEquiv hB'
  refine ⟨e.toAlgHom.comp ι, g, ?_, ?_, ?_⟩
  · rw [← heK, map_map]
    rfl
  · rw [← heL, map_map]
    rfl
  · let := (e.toAlgHom.comp ι).toRingHom.toAlgebra
    let e' : Localization.Away g ≃ₐ[B] B' := AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ => rfl
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers g) e'

end IsLocusRing

/-- An ideal cutting out the relation in the product of two intersections of charts gives the ring
of the locus. -/
theorem exists_isLocusRing_of_ideal {R P : Type} [CommRing R] [Algebra ℂ R] [CommRing P]
    [Algebra ℂ P] {U : Chain R N n} {V : Chain P N' n'} (hU : U.IsUniversalFor S)
    (hV : V.IsUniversalFor T) {I : Ideal (R ⊗[ℂ] P)}
    (hI : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R ⊗[ℂ] P →ₐ[ℂ] A),
      (∀ x ∈ I, φ x = 0) ↔
        Rel A (U.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
          (V.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)) :
    ∃ (K : Chain ((R ⊗[ℂ] P) ⧸ I) N n) (L : Chain ((R ⊗[ℂ] P) ⧸ I) N' n'),
      IsLocusRing Rel S T K L ∧
        K = U.map ((Ideal.Quotient.mkₐ ℂ I).comp Algebra.TensorProduct.includeLeft).toRingHom ∧
        L = V.map ((Ideal.Quotient.mkₐ ℂ I).comp Algebra.TensorProduct.includeRight).toRingHom := by
  let π := Ideal.Quotient.mkₐ ℂ I
  refine ⟨_, _, ⟨fun s hs => (hU.1 s hs).map _, fun t ht => (hV.1 t ht).map _,
    (hI _ π).1 fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx, fun A _ _ M M' hM hM' h => ?_⟩,
    rfl, rfl⟩
  obtain ⟨α, hα, hαu⟩ := hU.2 A M hM
  obtain ⟨β, hβ, hβu⟩ := hV.2 A M' hM'
  let Φ : R ⊗[ℂ] P →ₐ[ℂ] A := Algebra.TensorProduct.productMap α β
  have hΦα : Φ.comp Algebra.TensorProduct.includeLeft = α :=
    Algebra.TensorProduct.productMap_left α β
  have hΦβ : Φ.comp Algebra.TensorProduct.includeRight = β :=
    Algebra.TensorProduct.productMap_right α β
  have hker : ∀ x ∈ I, Φ x = 0 := (hI A Φ).2 (by rw [hΦα, hΦβ, hα, hβ]; exact h)
  have hcomp {m k : ℕ} {C : Type} [CommRing C] [Algebra ℂ C] (Q : Chain C m k)
      (ι : C →ₐ[ℂ] (R ⊗[ℂ] P) ⧸ I) (θ : ((R ⊗[ℂ] P) ⧸ I) →ₐ[ℂ] A) :
      (Q.map ι.toRingHom).map θ.toRingHom = Q.map (θ.comp ι).toRingHom := Q.map_map _ _
  refine ⟨Ideal.Quotient.liftₐ I Φ hker, ⟨?_, ?_⟩, fun θ ⟨hθ, hθ'⟩ => ?_⟩
  · rw [hcomp, ← hα, ← hΦα]
    rfl
  · rw [hcomp, ← hβ, ← hΦβ]
    rfl
  · rw [hcomp] at hθ hθ'
    refine Ideal.Quotient.algHom_ext ℂ (Algebra.TensorProduct.ext ?_ ?_)
    · exact (hαu _ hθ).trans hΦα.symm
    · exact (hβu _ hθ').trans hΦβ.symm

end CautisKamnitzer
