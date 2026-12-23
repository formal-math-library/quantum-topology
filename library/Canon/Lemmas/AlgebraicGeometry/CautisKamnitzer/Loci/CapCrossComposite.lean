/-
The composed loci of a cap and a crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Composite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Containment
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CrossingRing
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Exchange
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Zigzag

/-!
# The composed loci of a cap and a crossing

In the exchanges of a cap and a crossing at distant places and in the two pitchforks the pairs of
outer chains form a closed locus over which the middle chain is determined, so for either order the
rings of the composites over charts of the middle chains are principal localisations of the ring of
that locus, and those of stack charts cover.  With the shorter chains in the middle the cap is flat;
with the longer ones the equation of the cap is regular on the crossing.

## Main results

* `CautisKamnitzer.exists_isLocusRing_capCrossAbove`,
  `CautisKamnitzer.exists_isLocusRing_capCrossBelow`,
  `CautisKamnitzer.exists_isLocusRing_pitchfork`: the outer loci.
* `CautisKamnitzer.exists_isCompositeRing_crossCap`: the shorter chains in the middle.
* `CautisKamnitzer.exists_isCompositeRing_capCross`: the longer chains in the middle.
* `CautisKamnitzer.isSMulRegular_capCross`: this composition is proper.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Submodule Chain

variable {N n a b j l : ℕ}

section Loci

variable {A : Type} [CommRing A] {M : Chain A N n} {L : Chain A N (n + 2)}

/-- The outer pairs of a cap and a crossing to its right, by equalities and containments. -/
theorem crossRel_capRel_above_iff_le (hjl : j + l + 2 ≤ n) (hN : n + 2 ≤ N) :
    (∃ M' : Chain A N n, CrossRel (j + l) M M' ∧ CapRel j M' L) ↔
      (∀ k ∈ Set.Iic j, M.member k = L.member k) ∧
        ∀ k ∈ {k | j ≤ k ∧ k ≤ n ∧ k ≠ j + l + 1},
          (L.member (k + 2)).map (shift A N) ≤ M.member k := by
  constructor
  · rintro ⟨M', h₁, h₂⟩
    refine ⟨fun k (hk : k ≤ j) => ?_, fun k ⟨hk, hkn, hne⟩ => ?_⟩
    · rw [h₂.1 k hk, h₁ k (by omega) (by omega)]
    · rw [h₁ k hkn hne]
      exact (h₂.map_shift hN hk hkn).le
  · rintro ⟨he, hz⟩
    obtain ⟨M', hM'⟩ := CapRel.exists_left (j := j) (L := L) (by omega) hN (by
      refine L.member_eq_comap_of_le L (by omega) (by omega) (by omega) ?_
      rw [← he j Set.self_mem_Iic]
      exact hz j ⟨le_rfl, by omega, by omega⟩)
    refine ⟨M', fun k hk hne => ?_, hM'⟩
    rcases le_total k j with hkj | hkj
    · rw [he k (Set.mem_Iic.2 hkj), hM'.1 k hkj]
    · refine member_eq_of_comap_eq M M' hk hk (by omega) (by omega) ?_
      rw [← hM'.2 k hkj hk, L.member_eq_comap_of_le M (by omega) hk (by omega) (hz k ⟨hkj, hk, hne⟩)]

/-- The outer pairs of a cap and a crossing to its left, by equalities and containments. -/
theorem crossRel_capRel_below_iff_le (hab : a + 2 ≤ b) (hb : b ≤ n) (hN : n + 2 ≤ N) :
    (∃ M' : Chain A N n, CrossRel a M M' ∧ CapRel b M' L) ↔
      (∀ k ∈ {k | k ≤ b ∧ k ≠ a + 1}, M.member k = L.member k) ∧
        ∀ k ∈ Set.Icc b n, (L.member (k + 2)).map (shift A N) ≤ M.member k := by
  constructor
  · rintro ⟨M', h₁, h₂⟩
    refine ⟨fun k ⟨hk, hne⟩ => ?_, fun k ⟨hk, hkn⟩ => ?_⟩
    · rw [h₂.1 k hk, h₁ k (by omega) hne]
    · rw [h₁ k hkn (by omega)]
      exact (h₂.map_shift hN hk hkn).le
  · rintro ⟨he, hz⟩
    obtain ⟨M', hM'⟩ := CapRel.exists_left (j := b) (L := L) hb hN (by
      refine L.member_eq_comap_of_le L (by omega) (by omega) (by omega) ?_
      rw [← he b ⟨le_rfl, by omega⟩]
      exact hz b ⟨le_rfl, hb⟩)
    refine ⟨M', fun k hk hne => ?_, hM'⟩
    rcases le_total k b with hkb | hkb
    · rw [he k ⟨hkb, hne⟩, hM'.1 k hkb]
    · refine member_eq_of_comap_eq M M' hk hk (by omega) (by omega) ?_
      rw [← hM'.2 k hkb hk, L.member_eq_comap_of_le M (by omega) hk (by omega) (hz k ⟨hkb, hk⟩)]

/-- The outer pairs of a pitchfork, by equalities and containments. -/
theorem pitchforkRel_iff_le (hN : n + 2 ≤ N) :
    PitchforkRel j M L ↔
      (∀ k ∈ Set.Iic j, M.member k = L.member k) ∧
        ∀ k ∈ Set.Icc (j + 1) n, (L.member (k + 2)).map (shift A N) ≤ M.member k :=
  ⟨fun h => ⟨fun k hk => (h.1 k hk).symm, fun k ⟨hk, hkn⟩ => by
      rw [h.2 k hk hkn]
      exact map_comap_le _ _⟩,
    fun h => ⟨fun k hk => (h.1 k hk).symm, fun k hk hkn =>
      L.member_eq_comap_of_le M (by omega) hkn (by omega) (h.2 k ⟨hk, hkn⟩)⟩⟩

end Loci

variable {R P : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P]
  {S : Finset (Frame N n)} {S' : Finset (Frame N (n + 2))} {U : Chain R N n}
  {V : Chain P N (n + 2)} (hN : n + 2 ≤ N) (hS : S.Nonempty) (hS' : S'.Nonempty)
  (hU : U.IsUniversalFor S) (hV : V.IsUniversalFor S')

include hN hS hS' hU hV

/-- **The outer locus of a cap and a crossing to its right.** -/
theorem exists_isLocusRing_capCrossAbove (hjl : j + l + 2 ≤ n) :
    ∃ (I : Ideal (R ⊗[ℂ] P)) (M : Chain ((R ⊗[ℂ] P) ⧸ I) N n)
      (L : Chain ((R ⊗[ℂ] P) ⧸ I) N (n + 2)),
      IsLocusRing (fun C _ M L => ∃ M' : Chain C N n, CrossRel (j + l) M M' ∧ CapRel j M' L)
        S S' M L :=
  exists_isLocusRing_of_containments _ _
    (Rel := fun C _ M L => ∃ M' : Chain C N n, CrossRel (j + l) M M' ∧ CapRel j M' L)
    (fun _ _ _ _ => crossRel_capRel_above_iff_le hjl hN) hS hS' hU hV

/-- **The outer locus of a cap and a crossing to its left.** -/
theorem exists_isLocusRing_capCrossBelow (hab : a + 2 ≤ b) (hb : b ≤ n) :
    ∃ (I : Ideal (R ⊗[ℂ] P)) (M : Chain ((R ⊗[ℂ] P) ⧸ I) N n)
      (L : Chain ((R ⊗[ℂ] P) ⧸ I) N (n + 2)),
      IsLocusRing (fun C _ M L => ∃ M' : Chain C N n, CrossRel a M M' ∧ CapRel b M' L) S S' M L :=
  exists_isLocusRing_of_containments _ _
    (Rel := fun C _ M L => ∃ M' : Chain C N n, CrossRel a M M' ∧ CapRel b M' L)
    (fun _ _ _ _ => crossRel_capRel_below_iff_le hab hb hN) hS hS' hU hV

/-- **The outer locus of a pitchfork.** -/
theorem exists_isLocusRing_pitchfork (j : ℕ) :
    ∃ (I : Ideal (R ⊗[ℂ] P)) (M : Chain ((R ⊗[ℂ] P) ⧸ I) N n)
      (L : Chain ((R ⊗[ℂ] P) ⧸ I) N (n + 2)),
      IsLocusRing (fun C _ M L => PitchforkRel j (A := C) M L) S S' M L :=
  exists_isLocusRing_of_containments _ _
    (Rel := fun C _ M L => PitchforkRel j (A := C) M L)
    (fun _ _ _ _ => pitchforkRel_iff_le hN) hS hS' hU hV

omit hS hS' hU hV

variable {W : Type} [CommRing W] [Algebra ℂ W] {M : Chain W N n} {L : Chain W N (n + 2)}
  {Rel : ChainRelation N n N (n + 2)}

/-- **The shorter chains in the middle**: principal open pieces of the outer locus, which cover
it. -/
theorem exists_isCompositeRing_crossCap
    (hRel : ∀ (A : Type) [CommRing A] (M : Chain A N n) (L : Chain A N (n + 2)),
      Rel A M L ↔ ∃ M' : Chain A N n, CrossRel a M M' ∧ CapRel b M' L)
    {w : ℕ → Fin 2} (hw : stackFrame w hN ∈ S') (hW : IsLocusRing Rel S S' M L) :
    ∃ (M' : Chain W N n) (g : Frame N n → W),
      Ideal.span (g '' Set.range fun w => stackFrame w (show n ≤ N by omega)) = ⊤ ∧
        ∀ T : Finset (Frame N n),
          IsCompositeRing (fun C _ M M' => CrossRel a (A := C) M M')
            (fun C _ M' L => CapRel b (A := C) M' L) S T S'
            (M.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
            (M'.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
            (L.map (algebraMap W (Localization.Away (∏ t ∈ T, g t)))) := by
  obtain ⟨M', h₁, h₂⟩ := (hRel W M L).1 hW.2.2.1
  obtain ⟨s₀, hs₀⟩ := h₂.exists_frame_left hN (hW.2.1 _ hw)
  obtain ⟨g, hg, hT⟩ := exists_isCompositeRing_away
    (Rel₁ := fun C _ M M' => CrossRel a (A := C) M M')
    (Rel₂ := fun C _ M' L => CapRel b (A := C) M' L) (Rel₃ := Rel)
    (fun _ _ _ _ f _ _ h => h.map f) (fun _ _ _ _ f _ _ h => h.map hN f)
    (fun A _ _ K _ h h' => (hRel A _ _).2 ⟨K, h, h'⟩)
    (fun _ _ _ _ _ _ _ h _ k => h.left_unique k hN) hW h₁ h₂ hs₀
  exact ⟨M', g,
    span_eq_top_of_isFramedBy_iff (show n ≤ N by omega) M' hg fun w => ⟨w, rfl⟩, hT⟩

/-- **The longer chains in the middle**: principal open pieces of the outer locus, which cover it.
The changed member of the crossing is not the inserted one. -/
theorem exists_isCompositeRing_capCross (hb : b ≤ n) (hne : b ≠ a)
    (hRel : ∀ (A : Type) [CommRing A] (M : Chain A N n) (L : Chain A N (n + 2)),
      Rel A M L ↔ ∃ L' : Chain A N (n + 2), CapRel b M L' ∧ CrossRel a L' L)
    {w w' : ℕ → Fin 2} (hw : stackFrame w (show n ≤ N by omega) ∈ S)
    (hw' : stackFrame w' hN ∈ S') (hW : IsLocusRing Rel S S' M L) :
    ∃ (L' : Chain W N (n + 2)) (g : Frame N (n + 2) → W),
      Ideal.span (g '' Set.range fun w => stackFrame w hN) = ⊤ ∧
        ∀ T : Finset (Frame N (n + 2)),
          IsCompositeRing (fun C _ M L' => CapRel b (A := C) M L')
            (fun C _ L' L => CrossRel a (A := C) L' L) S T S'
            (M.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
            (L'.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
            (L.map (algebraMap W (Localization.Away (∏ t ∈ T, g t)))) := by
  obtain ⟨L', h₁, h₂⟩ := (hRel W M L).1 hW.2.2.1
  obtain ⟨s₀, hs₀⟩ := h₁.exists_frame_right hb hN (hW.1 _ hw) ⟨_, by
    rw [h₂ (b + 1) (by omega) (by omega)]
    exact (hW.2.1 _ hw').isFramed_member (by omega)⟩
  obtain ⟨g, hg, hT⟩ := exists_isCompositeRing_away
    (Rel₁ := fun C _ M L' => CapRel b (A := C) M L')
    (Rel₂ := fun C _ L' L => CrossRel a (A := C) L' L) (Rel₃ := Rel)
    (fun _ _ _ _ f _ _ h => h.map hN f) (fun _ _ _ _ f _ _ h => h.map f)
    (fun A _ _ K _ h h' => (hRel A _ _).2 ⟨K, h, h'⟩)
    (fun _ _ _ _ _ _ h h' k k' => h.right_unique k <| by
      rw [h' (b + 1) (by omega) (by omega), k' (b + 1) (by omega) (by omega)])
    hW h₁ h₂ hs₀
  exact ⟨L', g, span_eq_top_of_isFramedBy_iff hN L' hg fun w => ⟨w, rfl⟩, hT⟩

/-- **A cap and a crossing meet properly** in the longer chains. -/
theorem isSMulRegular_capCross (ha : a ≤ n) (hb : b ≤ n) (hne : b ≠ a) {B : Type} [CommRing B]
    [Algebra ℂ B] {T : Finset (Frame N (n + 2))} {V' : Chain P N (n + 2)}
    (hV' : V'.IsUniversalFor T) {w : ℕ → Fin 2} (hw : stackFrame w hN ∈ T) (hS'' : S'.Nonempty)
    {K : Chain B N (n + 2)} {χ : P →ₐ[ℂ] B}
    (hB : IsLocusRing (fun C _ M M' => CrossRel a (A := C) M M') S' T K (V'.map χ.toRingHom)) :
    ∃ e : P, IsCapDivisor V' b e ∧ IsSMulRegular P e ∧ IsSMulRegular B (χ e) := by
  obtain ⟨e, he⟩ := exists_capDivisor hN (show b + 2 ≤ n + 2 by omega) hV' hw
  exact ⟨e, he, isSMulRegular_iff_right_eq_zero_of_smul.2 fun q hq =>
    capDivisor_eq_zero hN hV' hw (by omega) he hq,
    isSMulRegular_crossRel hN (by omega) (by omega) hne hS'' ⟨_, hw⟩ hV' he hB⟩

end CautisKamnitzer
