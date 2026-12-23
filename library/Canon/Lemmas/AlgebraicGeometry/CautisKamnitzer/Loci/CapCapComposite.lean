/-
The composed loci of two distant caps.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapDivisor
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Composite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Exchange

/-!
# The composed loci of two caps

Two caps in succession relate a chain to one longer by four, and the longest chain determines the
middle one.  So the outer pairs form a closed locus, the two orders of distant caps having the same,
and the rings of the composite over charts of the middle chains are principal localisations of its
ring which cover as the charts vary.  Over the middle chains the second cap is flat.

## Main results

* `CautisKamnitzer.exists_isLocusRing_capCap`: the outer locus.
* `CautisKamnitzer.exists_isCompositeRing_capCap`: the composite.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Submodule Chain

variable {N n a b : ℕ} {R P : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P]
  {S : Finset (Frame N n)} {S' : Finset (Frame N (n + 2 + 2))}

/-- **The outer locus of two caps in succession.** -/
theorem exists_isLocusRing_capCap (a : ℕ) (hb : b ≤ n + 2) (hN : n + 2 + 2 ≤ N) {U : Chain R N n}
    (hU : U.IsUniversalFor S) (hS : S.Nonempty) {V : Chain P N (n + 2 + 2)}
    (hV : V.IsUniversalFor S') {w : ℕ → Fin 2} (hw : stackFrame w hN ∈ S') :
    ∃ (I : Ideal (R ⊗[ℂ] P)) (M : Chain ((R ⊗[ℂ] P) ⧸ I) N n)
      (K : Chain ((R ⊗[ℂ] P) ⧸ I) N (n + 2 + 2)),
      IsLocusRing (fun C _ M K => ∃ L : Chain C N (n + 2), CapRel a M L ∧ CapRel b L K) S S' M K := by
  let inl : R →ₐ[ℂ] R ⊗[ℂ] P := Algebra.TensorProduct.includeLeft
  let inr : P →ₐ[ℂ] R ⊗[ℂ] P := Algebra.TensorProduct.includeRight
  obtain ⟨e, he⟩ := exists_capDivisor hN (show b + 2 ≤ n + 2 + 2 by omega) hV hw
  let π : R ⊗[ℂ] P →ₐ[ℂ] _ := Ideal.Quotient.mkₐ ℂ (Ideal.span {inr e})
  -- the middle chain over the locus of the second cap
  let K₀ := V.map (π.comp inr).toRingHom
  obtain ⟨L₀, hL₀⟩ := CapRel.exists_left (j := b) (L := K₀) hb hN <| by
    refine K₀.member_eq_comap_of_le K₀ (by omega) (by omega) (by omega) ?_
    exact (he _ (π.comp inr)).2
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  obtain ⟨t, ht⟩ := hL₀.exists_frame_left hN ((hV.1 _ hw).map _)
  obtain ⟨J, hJ⟩ := exists_ideal_capRel a (show n + 2 ≤ N by omega)
    ((hU.1 _ hS.choose_spec).map (π.comp inl).toRingHom) ht
  refine ⟨J.comap π.toRingHom, ?_⟩
  obtain ⟨M, K, h, -, -⟩ := exists_isLocusRing_of_ideal
    (Rel := fun C _ M K => ∃ L : Chain C N (n + 2), CapRel a M L ∧ CapRel b L K) hU hV
    (I := J.comap π.toRingHom) fun C _ _ φ => by
      constructor
      · intro h
        have hφe : φ (inr e) = 0 := h _ <| Ideal.mem_comap.2 <| by
          show π (inr e) ∈ J
          rw [show π (inr e) = 0 from
            Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
          exact zero_mem J
        let φ' := Ideal.Quotient.liftₐ (Ideal.span {inr e}) φ fun p hp => by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
          rw [map_mul, hφe, mul_zero]
        have h' := (hJ C φ'.toRingHom).1 fun x hx => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          exact h p hx
        rw [map_map] at h'
        exact ⟨L₀.map φ'.toRingHom, h', by
          have := hL₀.map hN φ'.toRingHom
          rw [map_map] at this
          exact this⟩
      · rintro ⟨L, h₁, h₂⟩ x hx
        have hφe : φ (inr e) = 0 := (he C (φ.comp inr)).1 (by
          rw [h₂.mem hb]
          exact map_comap_le _ _)
        let φ' := Ideal.Quotient.liftₐ (Ideal.span {inr e}) φ fun p hp => by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
          rw [map_mul, hφe, mul_zero]
        have hK₀ : K₀.map φ'.toRingHom = V.map (φ.comp inr).toRingHom :=
          (V.map_map _ _).trans rfl
        have hL : L₀.map φ'.toRingHom = L :=
          (hK₀ ▸ hL₀.map hN φ'.toRingHom : CapRel b (L₀.map φ'.toRingHom) _).left_unique h₂ hN
        refine (hJ C φ'.toRingHom).2 ?_ (π x) hx
        rw [hL, map_map]
        exact h₁
  exact ⟨M, K, h⟩

variable {W : Type} [CommRing W] [Algebra ℂ W] {M : Chain W N n} {K : Chain W N (n + 2 + 2)}
  {Rel : ChainRelation N n N (n + 2 + 2)}

/-- **Two caps in succession**: principal open pieces of the outer locus, which cover it. -/
theorem exists_isCompositeRing_capCap (hN : n + 2 + 2 ≤ N)
    (hRel : ∀ (A : Type) [CommRing A] (M : Chain A N n) (K : Chain A N (n + 2 + 2)),
      Rel A M K ↔ ∃ L : Chain A N (n + 2), CapRel a M L ∧ CapRel b L K)
    {w : ℕ → Fin 2} (hw : stackFrame w hN ∈ S') (hW : IsLocusRing Rel S S' M K) :
    ∃ (L : Chain W N (n + 2)) (g : Frame N (n + 2) → W),
      Ideal.span (g '' Set.range fun w => stackFrame w (show n + 2 ≤ N by omega)) = ⊤ ∧
        ∀ T : Finset (Frame N (n + 2)),
          IsCompositeRing (fun C _ M L => CapRel a (A := C) M L)
            (fun C _ L K => CapRel b (A := C) L K) S T S'
            (M.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
            (L.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
            (K.map (algebraMap W (Localization.Away (∏ t ∈ T, g t)))) := by
  obtain ⟨L, h₁, h₂⟩ := (hRel W M K).1 hW.2.2.1
  obtain ⟨s₀, hs₀⟩ := h₂.exists_frame_left hN (hW.2.1 _ hw)
  obtain ⟨g, hg, hT⟩ := exists_isCompositeRing_away
    (Rel₁ := fun C _ M L => CapRel a (A := C) M L)
    (Rel₂ := fun C _ L K => CapRel b (A := C) L K) (Rel₃ := Rel)
    (fun _ _ _ _ f _ _ h => h.map (by omega) f) (fun _ _ _ _ f _ _ h => h.map hN f)
    (fun A _ _ L' _ h h' => (hRel A _ _).2 ⟨L', h, h'⟩)
    (fun _ _ _ _ _ _ _ h _ k => h.left_unique k hN) hW h₁ h₂ hs₀
  exact ⟨L, g,
    span_eq_top_of_isFramedBy_iff (show n + 2 ≤ N by omega) L hg fun w => ⟨w, rfl⟩, hT⟩

end CautisKamnitzer
