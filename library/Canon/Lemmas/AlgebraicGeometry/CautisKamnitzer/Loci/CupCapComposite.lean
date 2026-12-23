/-
The composed loci of a cup and a distant cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapDivisor
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Composite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Containment
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Exchange

/-!
# The composed loci of a cup and a distant cap

The two sides of the exchange of a cup and a cap at distant places have the same outer pairs, a
closed locus, and over it the middle chain of either side is determined.  So for either side the
rings of the composite over charts of the middle chains are principal localisations of the ring of
the outer locus, and those of stack charts cover.  On the side with the shorter middle chains one
factor is flat, on the other the two factors meet properly; hence both compositions of structure
sheaves are that of the common outer locus.

## Main definitions and results

* `CautisKamnitzer.CupCapRel`: the outer pairs, with `CautisKamnitzer.cupCapRel_iff_le`.
* `CautisKamnitzer.exists_isLocusRing_cupCapRel`: their ring.
* `CautisKamnitzer.exists_isCompositeRing_cupCap`, `CautisKamnitzer.exists_isCompositeRing_capCup`:
  the two composites.
* `CautisKamnitzer.isSMulRegular_capCup`: the composition through the longer chains is proper.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Submodule Chain

variable {N n j l : ℕ}

/-- The pairs of longer chains obtained from one shorter chain by caps at `j` and `j + l`. -/
def CupCapRel (j l : ℕ) {A : Type} [CommRing A] (M M' : Chain A N (n + 2)) : Prop :=
  ∃ L : Chain A N n, CapRel j L M ∧ CapRel (j + l) L M'

/-- The outer pairs by equalities and containments. -/
theorem cupCapRel_iff_le {A : Type} [CommRing A] {M M' : Chain A N (n + 2)} (hjl : j + l ≤ n)
    (hN : n + 2 ≤ N) :
    CupCapRel j l M M' ↔
      (∀ k ∈ {k | k ≤ n + 2 ∧ (k ≤ j ∨ j + l + 2 ≤ k)}, M'.member k = M.member k) ∧
        ∀ k ∈ Set.Icc j (j + l), (M.member (k + 2)).map (shift A N) ≤ M'.member k := by
  constructor
  · rintro ⟨L, h₁, h₂⟩
    refine ⟨fun k ⟨hk, h⟩ => ?_, fun k ⟨hk, hkl⟩ => ?_⟩
    · rcases h with h | h
      · rw [h₁.1 k h, h₂.1 k (by omega)]
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
        rw [h₁.2 i (by omega) (by omega), h₂.2 i (by omega) (by omega)]
    · rw [h₂.1 k hkl]
      exact (h₁.map_shift hN hk (by omega)).le
  · rintro ⟨he, hz⟩
    have e {k : ℕ} (hk : k ≤ n + 2) (h : k ≤ j ∨ j + l + 2 ≤ k) : M.member k = M'.member k :=
      (he k ⟨hk, h⟩).symm
    obtain ⟨L, hL⟩ := CapRel.exists_left (j := j) (L := M) (by omega) hN (by
      refine M.member_eq_comap_of_le M (by omega) (by omega) (by omega) ?_
      rw [e (k := j) (by omega) (Or.inl le_rfl)]
      exact hz j ⟨le_rfl, by omega⟩)
    refine ⟨L, hL, fun k hk => ?_, fun k hk hkn => ?_⟩
    · rcases le_total k j with hkj | hkj
      · rw [← hL.1 k hkj, e (by omega) (Or.inl hkj)]
      · refine member_eq_of_comap_eq M' L (by omega) (by omega) (by omega) (by omega) ?_
        rw [← hL.2 k hkj (by omega),
          M.member_eq_comap_of_le M' (by omega) (by omega) (by omega) (hz k ⟨hkj, hk⟩)]
    · rw [← hL.2 k (by omega) hkn, e (by omega) (Or.inr (by omega))]

/-- Base change keeps the outer pairs. -/
theorem CupCapRel.map {A B : Type} [CommRing A] [CommRing B] {M M' : Chain A N (n + 2)}
    (hN : n + 2 ≤ N) (h : CupCapRel j l M M') (f : A →+* B) :
    CupCapRel j l (M.map f) (M'.map f) :=
  h.elim fun L hL => ⟨L.map f, hL.1.map hN f, hL.2.map hN f⟩

variable {R P : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P]
  {S S' : Finset (Frame N (n + 2))}

/-- **The ring of the outer pairs exists.** -/
theorem exists_isLocusRing_cupCapRel (hjl : j + l ≤ n) (hN : n + 2 ≤ N) {U : Chain R N (n + 2)}
    {V : Chain P N (n + 2)} (hU : U.IsUniversalFor S) (hV : V.IsUniversalFor S')
    (hS : S.Nonempty) (hS' : S'.Nonempty) :
    ∃ (I : Ideal (P ⊗[ℂ] R)) (M M' : Chain ((P ⊗[ℂ] R) ⧸ I) N (n + 2)),
      IsLocusRing (fun C _ M M' => CupCapRel j l (A := C) M M') S S' M M' := by
  obtain ⟨a, M, M', h⟩ := exists_isLocusRing_of_containments
    {k | k ≤ n + 2 ∧ (k ≤ j ∨ j + l + 2 ≤ k)} (Set.Icc j (j + l))
    (Rel := fun C _ M' M => CupCapRel j l (A := C) M M')
    (fun _ _ _ _ => cupCapRel_iff_le hjl hN) hS' hS hV hU
  exact ⟨a, M', M, h.swap⟩

variable {W : Type} [CommRing W] [Algebra ℂ W] {M M' : Chain W N (n + 2)}

/-- **The side with the shorter middle chains**: principal open pieces of the outer locus, which
cover it. -/
theorem exists_isCompositeRing_cupCap (hN : n + 2 ≤ N) {w : ℕ → Fin 2}
    (hw : stackFrame w hN ∈ S)
    (hW : IsLocusRing (fun C _ M M' => CupCapRel j l (A := C) M M') S S' M M') :
    ∃ (L : Chain W N n) (g : Frame N n → W),
      Ideal.span (g '' Set.range fun w => stackFrame w (show n ≤ N by omega)) = ⊤ ∧
        ∀ T : Finset (Frame N n),
          IsCompositeRing (fun C _ M L => CapRel j (A := C) L M)
            (fun C _ L M' => CapRel (j + l) (A := C) L M') S T S'
            (M.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
            (L.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
            (M'.map (algebraMap W (Localization.Away (∏ t ∈ T, g t)))) := by
  obtain ⟨L, h₁, h₂⟩ := hW.2.2.1
  obtain ⟨s₀, hs₀⟩ := h₁.exists_frame_left hN (hW.1 _ hw)
  obtain ⟨g, hg, hT⟩ := exists_isCompositeRing_away
    (Rel₁ := fun C _ M L => CapRel j (A := C) L M)
    (Rel₂ := fun C _ L M' => CapRel (j + l) (A := C) L M')
    (Rel₃ := fun C _ M M' => CupCapRel j l (A := C) M M')
    (fun _ _ _ _ f _ _ h => h.map hN f) (fun _ _ _ _ f _ _ h => h.map hN f)
    (fun _ _ _ L _ h h' => ⟨L, h, h'⟩)
    (fun _ _ _ _ _ _ h _ k _ => h.left_unique k hN) hW h₁ h₂ hs₀
  exact ⟨L, g,
    span_eq_top_of_isFramedBy_iff (show n ≤ N by omega) L hg fun w => ⟨w, rfl⟩, hT⟩

/-- **The side with the longer middle chains**: principal open pieces of the same outer locus,
which cover it. -/
theorem exists_isCompositeRing_capCup (hjl : j + l ≤ n) (hN : n + 4 ≤ N) {w w' : ℕ → Fin 2}
    (hw : stackFrame w (show n + 2 ≤ N by omega) ∈ S)
    (hw' : stackFrame w' (show n + 2 ≤ N by omega) ∈ S')
    (hW : IsLocusRing (fun C _ M M' => CupCapRel j l (A := C) M M') S S' M M') :
    ∃ (K : Chain W N (n + 2 + 2)) (g : Frame N (n + 2 + 2) → W),
      Ideal.span (g '' Set.range fun w => stackFrame w (show n + 2 + 2 ≤ N by omega)) = ⊤ ∧
        ∀ T : Finset (Frame N (n + 2 + 2)),
          IsCompositeRing (fun C _ M K => CapRel (j + l + 2) (A := C) M K)
            (fun C _ K M' => CapRel j (A := C) M' K) S T S'
            (M.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
            (K.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
            (M'.map (algebraMap W (Localization.Away (∏ t ∈ T, g t)))) := by
  obtain ⟨K, h₁, h₂⟩ := (exists_cupRel_capRel_iff hjl hN).1 hW.2.2.1
  obtain ⟨s₀, hs₀⟩ := h₁.exists_frame_right (by omega) (by omega) (hW.1 _ hw) (by
    rw [h₂.2 (j + l + 1) (by omega) (by omega)]
    exact exists_isFramed_comap_shift (show 0 < N by omega)
      (fun i => by
        have h1 := height_le w' i (w' i)
        have h2 := i.2
        show height w' i (w' i) + 1 < N
        omega) ((hW.2.1 _ hw').isFramed_member (by omega))
      (M'.member_le_range_shift (by omega) (by omega)))
  obtain ⟨g, hg, hT⟩ := exists_isCompositeRing_away
    (Rel₁ := fun C _ M K => CapRel (j + l + 2) (A := C) M K)
    (Rel₂ := fun C _ K M' => CapRel j (A := C) M' K)
    (Rel₃ := fun C _ M M' => CupCapRel j l (A := C) M M')
    (fun _ _ _ _ f _ _ h => h.map (by omega) f) (fun _ _ _ _ f _ _ h => h.map (by omega) f)
    (fun _ _ _ K _ h h' => (exists_cupRel_capRel_iff hjl hN).2 ⟨K, h, h'⟩)
    (fun _ _ _ _ _ _ h h' k k' => cupRel_capRel_unique hjl h h' k k') hW h₁ h₂ hs₀
  exact ⟨K, g, span_eq_top_of_isFramedBy_iff (show n + 2 + 2 ≤ N by omega) K hg
    fun w => ⟨w, rfl⟩, hT⟩

/-- **A cup and a distant cap meet properly** in the longer chains. -/
theorem isSMulRegular_capCup (hjl : j + l ≤ n) (hN : n + 2 + 2 ≤ N) {B : Type} [CommRing B]
    [Algebra ℂ B] {T : Finset (Frame N (n + 2 + 2))} {V : Chain P N (n + 2 + 2)}
    (hV : V.IsUniversalFor T) {w : ℕ → Fin 2} (hw : stackFrame w hN ∈ T) {K : Chain B N (n + 2)}
    {χ : P →ₐ[ℂ] B} (hB : IsLocusRing (fun C _ M M' => CapRel (j + l + 2) (A := C) M M') S T K
      (V.map χ.toRingHom)) :
    ∃ e : P, IsCapDivisor V j e ∧ IsSMulRegular P e ∧ IsSMulRegular B (χ e) := by
  obtain ⟨e, he⟩ := exists_capDivisor hN (show j + 2 ≤ n + 2 + 2 by omega) hV hw
  exact ⟨e, he, isSMulRegular_iff_right_eq_zero_of_smul.2 fun q hq =>
    capDivisor_eq_zero hN hV hw (by omega) he hq,
    isSMulRegular_capRel_right (by omega) hN hV hw (by omega) (by omega) he hB⟩

end CautisKamnitzer
