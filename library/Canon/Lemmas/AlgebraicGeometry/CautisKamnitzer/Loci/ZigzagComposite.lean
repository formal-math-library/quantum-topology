/-
The composed loci of a cap and the cup one step aside.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapDivisor
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Composite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Zigzag

/-!
# The composed loci of a cap and the cup one step aside

The triples formed by a cap at `j` and the cup at `j + 1` are the pairs of equal chains, the middle
chain being determined.  So over charts `S`, `S'` of the outer chains and `T` of the middle ones
their ring is a principal localisation of the ring of the intersection of the charts in `S ∪ S'`,
and as `T` runs over the stack charts these localisations cover.  The two correspondences meet
properly, so this is the local form of the isomorphism of Reidemeister type zero.

## Main results

* `CautisKamnitzer.isLocusRing_diagonal`: the ring of the diagonal.
* `CautisKamnitzer.exists_isCompositeRing_zigzag`: the rings of the composite, and their cover.
* `CautisKamnitzer.isSMulRegular_zigzag`: the composition is proper.
-/

noncomputable section

namespace CautisKamnitzer

open Chain

variable {R : Type} [CommRing R] [Algebra ℂ R] {N n j : ℕ}

/-- The pairs of equal chains over two families of charts are the chains in all of these. -/
theorem isLocusRing_diagonal {S S' : Finset (Frame N n)} [DecidableEq (Frame N n)] {U : Chain R N n}
    (hU : U.IsUniversalFor (S ∪ S')) :
    IsLocusRing (fun C _ M M' => (M : Chain C N n) = M') S S' U U := by
  refine ⟨fun s hs => hU.1 s (Finset.mem_union_left _ hs),
    fun s hs => hU.1 s (Finset.mem_union_right _ hs), rfl, fun A _ _ K L hK hL h => ?_⟩
  subst h
  obtain ⟨φ, hφ, hu⟩ := hU.2 A K fun s hs => (Finset.mem_union.1 hs).elim (hK s) (hL s)
  exact ⟨φ, ⟨hφ, hφ⟩, fun ψ hψ => hu ψ hψ.1⟩

/-- **The composed loci of a cap and the cup one step to its right** are principal open pieces of
the diagonal, and they cover it. -/
theorem exists_isCompositeRing_zigzag (hj : j + 1 ≤ n) (hN : n + 2 ≤ N)
    {S S' : Finset (Frame N n)} [DecidableEq (Frame N n)] {w : ℕ → Fin 2}
    (hw : stackFrame w (show n ≤ N by omega) ∈ S) {U : Chain R N n}
    (hU : U.IsUniversalFor (S ∪ S')) :
    ∃ (L : Chain R N (n + 2)) (g : Frame N (n + 2) → R),
      Ideal.span (g '' Set.range fun w => stackFrame w hN) = ⊤ ∧
        ∀ T : Finset (Frame N (n + 2)),
          IsCompositeRing (fun C _ M K => CapRel j (A := C) M K)
            (fun C _ K M => CapRel (j + 1) (A := C) M K) S T S'
            (U.map (algebraMap R (Localization.Away (∏ t ∈ T, g t))))
            (L.map (algebraMap R (Localization.Away (∏ t ∈ T, g t))))
            (U.map (algebraMap R (Localization.Away (∏ t ∈ T, g t)))) := by
  have hframe : U.IsFramedBy (stackFrame w (show n ≤ N by omega)) :=
    hU.1 _ (Finset.mem_union_left _ hw)
  obtain ⟨L, ⟨h₁, h₂⟩, -⟩ :=
    (existsUnique_capRel_capRel_succ_iff (M := U) (M' := U) hj hN).2 rfl
  obtain ⟨s₀, hs₀⟩ := h₁.exists_frame_right (by omega) hN hframe
    ⟨_, by
      rw [h₂.1 (j + 1) le_rfl]
      exact hframe.isFramed_member (by omega)⟩
  obtain ⟨g, hg, hT⟩ := exists_isCompositeRing_away
    (Rel₁ := fun C _ M K => CapRel j (A := C) M K)
    (Rel₂ := fun C _ K M => CapRel (j + 1) (A := C) M K)
    (Rel₃ := fun C _ M M' => (M : Chain C N n) = M')
    (fun _ _ _ _ f _ _ h => h.map hN f) (fun _ _ _ _ f _ _ h => h.map hN f)
    (fun A _ M K M' h h' => (exists_capRel_capRel_succ_iff hj hN).1 ⟨K, h, h'⟩)
    (fun A _ M K K' M' h h' k k' => h.right_unique k
      (by rw [h'.1 (j + 1) le_rfl, k'.1 (j + 1) le_rfl]))
    (isLocusRing_diagonal hU) h₁ h₂ hs₀
  exact ⟨L, g, span_eq_top_of_isFramedBy_iff hN L hg fun w => ⟨w, rfl⟩, hT⟩

/-- **A cap and the cup one step aside meet properly**: in the ring `P` of the middle chains the
equation of the cap at `j + 1` is regular, also on the ring of the cap at `j`. -/
theorem isSMulRegular_zigzag (hj : j + 1 ≤ n) (hN : n + 2 ≤ N) {P B : Type} [CommRing P]
    [Algebra ℂ P] [CommRing B] [Algebra ℂ B] {T : Finset (Frame N (n + 2))}
    {V : Chain P N (n + 2)} (hV : V.IsUniversalFor T) {w : ℕ → Fin 2}
    (hw : stackFrame w hN ∈ T) {S : Finset (Frame N n)} {K : Chain B N n} {χ : P →ₐ[ℂ] B}
    (hB : IsLocusRing (fun C _ M M' => CapRel j (A := C) M M') S T K (V.map χ.toRingHom)) :
    ∃ e : P, IsCapDivisor V (j + 1) e ∧ IsSMulRegular P e ∧ IsSMulRegular B (χ e) := by
  obtain ⟨e, he⟩ := exists_capDivisor hN (show j + 1 + 2 ≤ n + 2 by omega) hV hw
  exact ⟨e, he, isSMulRegular_iff_right_eq_zero_of_smul.2 fun q hq =>
    capDivisor_eq_zero hN hV hw (by omega) he hq,
    isSMulRegular_capRel_right (by omega) hN hV hw (by omega) (by omega) he hB⟩

end CautisKamnitzer
