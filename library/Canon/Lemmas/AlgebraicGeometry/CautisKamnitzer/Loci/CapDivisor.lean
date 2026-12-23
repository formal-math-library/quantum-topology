/-
The correspondence of a cap over the charts of the longer chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.Regularity
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Cap
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Frames

/-!
# The correspondence of a cap over the longer chains

Over the ring `P` of an intersection of stack charts the condition `z L (a+2) ⊆ L a` is one
equation `e`, which is regular, also modulo the equation of another place.  The ring of the
correspondence over charts of both chains is a principal localisation of `P ⧸ (e)`.  So two such
correspondences at different places meet properly in the longer chains: their derived tensor
product over `P` is the tensor product.

## Main definitions and results

* `IsLocalization.mem_map_of_mul_mem`: regularity modulo an ideal survives localisation.
* `CautisKamnitzer.IsCapDivisor`, `CautisKamnitzer.exists_capDivisor`: the equation.
* `CautisKamnitzer.mem_span_of_capDivisor_mul_mem`: two equations.
* `CautisKamnitzer.exists_isLocusRing_capRel_right`: the ring of the correspondence.
* `CautisKamnitzer.isSMulRegular_capRel_right`: the equation of another place is regular on it.
-/

noncomputable section

/-- A nonzerodivisor modulo an ideal stays one after localisation. -/
theorem IsLocalization.mem_map_of_mul_mem {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] {I : Ideal R} {f : R}
    (hf : ∀ q, f * q ∈ I → q ∈ I) {q : S} (h : algebraMap R S f * q ∈ I.map (algebraMap R S)) :
    q ∈ I.map (algebraMap R S) := by
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj M q
  have hfx : algebraMap R S (f * x) ∈ I.map (algebraMap R S) := by
    rw [map_mul, ← hxs, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ h
  obtain ⟨m, hm, hmem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I (f * x)).1 hfx
  have hx : algebraMap R S x ∈ I.map (algebraMap R S) :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I x).2
      ⟨m, hm, hf _ (by rwa [mul_left_comm])⟩
  rw [← hxs] at hx
  exact (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units S s)).1 hx

namespace CautisKamnitzer

open Chain Submodule
open MvPolynomial (X)

variable {N n m a b j : ℕ} {P : Type} [CommRing P] [Algebra ℂ P] {T : Finset (Frame N m)}
  {V : Chain P N m}

/-- Elements vanishing at the same points generate the same ideal. -/
theorem span_singleton_eq_of_forall {e e' : P}
    (h : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (θ : P →ₐ[ℂ] A), θ e = 0 ↔ θ e' = 0) :
    Ideal.span {e} = Ideal.span {e'} := by
  refine le_antisymm ?_ ?_ <;> rw [Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  · exact (h _ (Ideal.Quotient.mkₐ ℂ _)).2
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  · exact (h _ (Ideal.Quotient.mkₐ ℂ _)).1
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))

/-- `e` cuts out the chains with `z L (a+2) ⊆ L a`. -/
def IsCapDivisor (V : Chain P N m) (a : ℕ) (e : P) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (θ : P →ₐ[ℂ] A),
    ((V.map θ.toRingHom).member (a + 2)).map (shift A N) ≤ (V.map θ.toRingHom).member a ↔ θ e = 0

/-- In any stack chart the equation is that of the cap, and localising keeps it. -/
theorem exists_isCapDivisor_chart (hm : m ≤ N) (ha : a + 2 ≤ m) {w : ℕ → Fin 2}
    {L : Chain (MvPolynomial (Fin m) ℂ) N m} (hL : IsStackUniversal w hm L)
    (hX : ∀ i : Fin m, IsStepCoord w (i.2.trans_le hm) L (X i))
    {ρ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] P} (hρ : L.map ρ.toRingHom = V) :
    ∃ M : Matrix (Fin 2 × Fin N) (Fin a) (MvPolynomial (Fin m) ℂ),
      (L.member a).IsFrameMatrix (stack w (show a ≤ N by omega)) M ∧
      IsCapDivisor V a
        (ρ (capEquation w (show a < N by omega) M (X ⟨a + 1, by omega⟩))) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin a) (MvPolynomial (Fin m) ℂ),
      (L.member a).IsFrameMatrix (stack w (show a ≤ N by omega)) M := by
    rw [L.member_eq_space (k := a) (by omega)]
    exact hL.1 ⟨a, by omega⟩
  refine ⟨M, hM, fun A _ _ θ => ?_⟩
  subst hρ
  rw [map_map]
  exact (Chain.map_shift_member_le_iff_capEquation (hn := hm)
    (hL.1.map (θ.comp ρ).toRingHom) ha (hM.coordMap (θ.comp ρ).toRingHom)
    ((hX ⟨a + 1, by omega⟩).map (θ.comp ρ).toRingHom)).trans
      (by rw [capEquation_map]; rfl)

/-- **The locus of a cap in the charts of the longer chains is cut out by one equation.** -/
theorem exists_capDivisor (hm : m ≤ N) (ha : a + 2 ≤ m) (hV : V.IsUniversalFor T) {w : ℕ → Fin 2}
    (hw : stackFrame w hm ∈ T) : ∃ e : P, IsCapDivisor V a e := by
  obtain ⟨L, hL, hX⟩ := exists_isStackUniversal_coords w hm
  obtain ⟨ρ, -, hρ, -⟩ := hL.isUniversalFor.exists_isLocalizationAway hV
    (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.2 hw)
  obtain ⟨M, -, h⟩ := exists_isCapDivisor_chart hm ha hL hX hρ
  exact ⟨_, h⟩

variable (hm : m ≤ N) (hV : V.IsUniversalFor T) {w : ℕ → Fin 2} (hw : stackFrame w hm ∈ T)
  (ha : a + 2 ≤ m) {e : P} (he : IsCapDivisor V a e)

include hm hV hw ha he

/-- The equation of a cap is regular. -/
theorem capDivisor_eq_zero {q : P} (h : e * q = 0) : q = 0 := by
  obtain ⟨L, hL, hX⟩ := exists_isStackUniversal_coords w hm
  obtain ⟨ρ, g, hρ, hloc⟩ := hL.isUniversalFor.exists_isLocalizationAway hV
    (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.2 hw)
  obtain ⟨M, hM, h'⟩ := exists_isCapDivisor_chart hm ha hL hX hρ
  let := ρ.toRingHom.toAlgebra
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1
    ((span_singleton_eq_of_forall fun A _ _ θ => (h' A θ).symm.trans (he A θ)).le
      (Ideal.mem_span_singleton_self _))
  have := IsLocalization.mem_map_of_mul_mem (S := P) (Submonoid.powers g) (I := ⊥)
    (fun q hq => Ideal.mem_bot.2
      ((isLinearIn_capEquation w hm ha hX hM).1.eq_zero (Ideal.mem_bot.1 hq))) (q := q)
    (by rw [Ideal.map_bot, Ideal.mem_bot, RingHom.algebraMap_toAlgebra]
        exact (congrArg (· * q) hy.symm).trans (by rw [mul_assoc, h, mul_zero]))
  rwa [Ideal.map_bot, Ideal.mem_bot] at this

/-- **Two caps**: the equation of one is regular modulo that of the other. -/
theorem mem_span_of_capDivisor_mul_mem (hb : b + 2 ≤ m) (hab : a ≠ b) {e' : P}
    (he' : IsCapDivisor V b e') {q : P} (h : e * q ∈ Ideal.span {e'}) : q ∈ Ideal.span {e'} := by
  obtain ⟨L, hL, hX⟩ := exists_isStackUniversal_coords w hm
  obtain ⟨ρ, g, hρ, hloc⟩ := hL.isUniversalFor.exists_isLocalizationAway hV
    (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.2 hw)
  obtain ⟨Ma, hMa, hea⟩ := exists_isCapDivisor_chart hm ha hL hX hρ
  obtain ⟨Mb, hMb, heb⟩ := exists_isCapDivisor_chart hm hb hL hX hρ
  let := ρ.toRingHom.toAlgebra
  have hspan : (Ideal.span {capEquation w (show b < N by omega) Mb (X ⟨b + 1, by omega⟩)}).map
      (algebraMap _ P) = Ideal.span {e'} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact span_singleton_eq_of_forall fun A _ _ θ => (heb A θ).symm.trans (he' A θ)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1
    ((span_singleton_eq_of_forall fun A _ _ θ => (hea A θ).symm.trans (he A θ)).le
      (Ideal.mem_span_singleton_self _))
  rw [← hspan] at h ⊢
  refine IsLocalization.mem_map_of_mul_mem (Submonoid.powers g)
    (fun q hq => mem_span_of_capEquation_mul_mem hm hX ha hMa hb hMb hab hq) ?_
  rw [RingHom.algebraMap_toAlgebra]
  exact (congrArg (· * q) hy.symm).symm ▸ (mul_assoc y e q).symm ▸ Ideal.mul_mem_left _ y h

omit ha he

variable {V' : Chain P N (n + 2)} {T' : Finset (Frame N (n + 2))}

omit hm hV hw in
/-- **The ring of a cap over the longer chains** is a principal localisation of the locus in their
charts. -/
theorem exists_isLocusRing_capRel_right (hj : j ≤ n) (hN : n + 2 ≤ N)
    (hV : V'.IsUniversalFor T') {w : ℕ → Fin 2} (hw : stackFrame w hN ∈ T') {e : P}
    (he : IsCapDivisor V' j e) (S : Finset (Frame N n)) :
    ∃ (g : P ⧸ Ideal.span {e}) (M : Chain (Localization.Away g) N n),
      IsLocusRing (fun C _ M M' => CapRel j (A := C) M M') S T' M
        (V'.map (algebraMap P (Localization.Away g))) := by
  let mk : P →ₐ[ℂ] P ⧸ Ideal.span {e} := Ideal.Quotient.mkₐ ℂ _
  let L : Chain (P ⧸ Ideal.span {e}) N (n + 2) := V'.map mk.toRingHom
  have hle : (L.member (j + 2)).map (shift _ N) ≤ L.member j :=
    (he _ mk).2 (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self e))
  have hmem : L.member (j + 2) = (L.member j).comap (shift _ N) :=
    L.member_eq_comap_of_le L (by omega) (by omega) (by omega) hle
  obtain ⟨M₀, hM₀⟩ := CapRel.exists_left hj hN hmem
  obtain ⟨s₀, hs₀⟩ := hM₀.exists_frame_left hN ((hV.1 _ hw).map mk.toRingHom)
  obtain ⟨χ, hχ⟩ := exists_map_universalChain_eq hs₀
  let g : P ⧸ Ideal.span {e} := χ (∏ s ∈ S, frameMinor s₀ s)
  let ι : (P ⧸ Ideal.span {e}) →ₐ[ℂ] Localization.Away g := IsScalarTower.toAlgHom ℂ _ _
  have hiff (A : Type) [CommRing A] [Algebra ℂ A] (θ : (P ⧸ Ideal.span {e}) →ₐ[ℂ] A) :
      (∀ s ∈ S, (M₀.map θ.toRingHom).IsFramedBy s) ↔ IsUnit (θ g) := by
    rw [show θ g = θ.comp χ (∏ s ∈ S, frameMinor s₀ s) from rfl, map_prod, IsUnit.prod_iff]
    refine forall₂_congr fun s _ => ?_
    rw [← hχ, map_map]
    exact isFramedBy_map_universalChain_iff s₀ s (θ.comp χ)
  have halg : V'.map (algebraMap P (Localization.Away g)) = L.map ι.toRingHom :=
    (V'.map_map _ _).symm
  refine ⟨g, M₀.map ι.toRingHom, (hiff _ ι).2 (IsLocalization.Away.algebraMap_isUnit g),
    fun t ht => (hV.1 t ht).map _, halg.symm ▸ hM₀.map hN _, fun A _ _ K' L' hK' hL' h => ?_⟩
  obtain ⟨θ, hθ, -⟩ := hV.2 A L' hL'
  have hθe : θ e = 0 := (he A θ).1 (by
    rw [hθ, h.mem hj]
    exact map_comap_le _ _)
  let θ₀ : (P ⧸ Ideal.span {e}) →ₐ[ℂ] A := Ideal.Quotient.liftₐ _ θ fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, hθe, mul_zero]
  have hθ₀ : L.map θ₀.toRingHom = L' := (V'.map_map _ _).trans hθ
  have hK₀ : M₀.map θ₀.toRingHom = K' :=
    (hθ₀ ▸ hM₀.map hN θ₀.toRingHom : CapRel j (M₀.map θ₀.toRingHom) L').left_unique h hN
  have hu : IsUnit (θ₀ g) := (hiff A θ₀).1 (hK₀.symm ▸ hK')
  let ψ : Localization.Away g →ₐ[ℂ] A := IsLocalization.Away.liftAlgHom g (f := θ₀) hu
  have hψ : ψ.comp ι = θ₀ := AlgHom.ext fun x => IsLocalization.Away.lift_eq _ hu x
  refine ⟨ψ, ⟨?_, ?_⟩, fun ω ⟨_, hωL⟩ => ?_⟩
  · rw [map_map, ← hK₀, ← hψ]
    rfl
  · rw [halg, map_map, ← hθ₀, ← hψ]
    rfl
  · refine IsLocalization.algHom_ext (Submonoid.powers g) (AlgHom.ext fun x => ?_)
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have : (ω.comp ι).comp mk = θ := hV.algHom_ext (by
      rw [hθ, ← hωL, halg, map_map, map_map]
      rfl)
    exact (DFunLike.congr_fun this p).trans (DFunLike.congr_fun hψ (mk p)).symm

omit hm hV hw in
/-- **The equation of another cap is regular on the ring of a cap**, as a module over the ring of
the longer chains. -/
theorem isSMulRegular_capRel_right (hj : j ≤ n) (hN : n + 2 ≤ N)
    (hV : V'.IsUniversalFor T') {w : ℕ → Fin 2} (hw : stackFrame w hN ∈ T') {e : P}
    (ha : a + 2 ≤ n + 2) (haj : a ≠ j) (he : IsCapDivisor V' a e) {B : Type} [CommRing B]
    [Algebra ℂ B] {S : Finset (Frame N n)} {K : Chain B N n} {χ : P →ₐ[ℂ] B}
    (hB : IsLocusRing (fun C _ M M' => CapRel j (A := C) M M') S T' K (V'.map χ.toRingHom)) :
    IsSMulRegular B (χ e) := by
  obtain ⟨e', he'⟩ := exists_capDivisor hN (show j + 2 ≤ n + 2 by omega) hV hw
  obtain ⟨g, M, hM⟩ := exists_isLocusRing_capRel_right hj hN hV hw he' S
  obtain ⟨φ, -, hφ⟩ := hB.exists_algEquiv hM
  have hcomp : φ.toAlgHom.comp χ = IsScalarTower.toAlgHom ℂ P (Localization.Away g) :=
    hV.algHom_ext ((V'.map_map _ _).symm.trans hφ)
  refine isSMulRegular_iff_right_eq_zero_of_smul.2 fun x hx => φ.injective ?_
  have h0 : algebraMap (P ⧸ Ideal.span {e'}) (Localization.Away g)
      (Ideal.Quotient.mk _ e) * φ x = 0 := by
    refine ((congrArg (· * φ x) (DFunLike.congr_fun hcomp e)).symm.trans ?_)
    exact (map_mul φ (χ e) x).symm.trans (by rw [show χ e * x = 0 from hx, map_zero])
  have := IsLocalization.mem_map_of_mul_mem (S := Localization.Away g) (Submonoid.powers g)
    (I := ⊥) (fun q hq => ?_) (q := φ x) (by rwa [Ideal.map_bot, Ideal.mem_bot])
  · rw [Ideal.map_bot, Ideal.mem_bot] at this
    rw [this, map_zero]
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hq
  exact Ideal.mem_bot.2 (Ideal.Quotient.eq_zero_iff_mem.2
    (mem_span_of_capDivisor_mul_mem hN hV hw ha he (by omega) haj he' hq))

end CautisKamnitzer
