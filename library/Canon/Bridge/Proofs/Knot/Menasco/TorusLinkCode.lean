/-
Links with the code of a closed two-strand braid of one letter.
-/
import Canon.Braid.ClosureDiagram
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.Knot.Families.TorusLink
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.Torus.Witnesses.Mirror
import Canon.Knot.TwoStrandTorusLink
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.YamadaBound
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Knot.TorusLinkIsotopies
import Canon.Other.Proofs.Lemmas.Knot.TorusLink.BraidClosure

/-!
# The code of a closed two-strand braid of one letter is a code of a two-strand torus link

The closed braid of `σᵏ` on two strands is the torus link `T(2, k)` and that of `σ⁻ᵏ` is its
mirror image `T(2, -k)`.  A code determines its link up to numbering and directions, so every link
with a relabelling of the code of such a closed braid is a two-strand torus link.

* `Diagram.PD.IsDiagramOf.isTwoStrandTorusLink_toSphere`.
* `Knot.Link.isTwoStrandTorusLink_iff_exists_isClosedBraid`: the two-strand torus links are the
  closures of the braids on two strands.
-/

noncomputable section

open scoped Manifold

/-- On two strands the alternating blocks of even and odd generators are powers of the one
generator. -/
theorem Canon.BraidWord.oddEvenWord_two (q : ℕ) :
    Canon.BraidWord.oddEvenWord 2 q = List.replicate q ((0 : Fin (2 - 1)), true) := by
  induction q with
  | zero => simp [oddEvenWord]
  | succ q ih =>
    have hb : ∀ s, parityBlock 2 (s + 2) = parityBlock 2 s := fun s => by
      simp [parityBlock, Nat.add_mod_right]
    have h0 : parityBlock 2 0 = [((0 : Fin (2 - 1)), true)] := by decide
    have h1 : parityBlock 2 1 = [] := by decide
    rw [List.replicate_succ, ← ih]
    show (List.ofFn fun s : Fin (2 * q + 1 + 1) => parityBlock 2 s).flatten = _
    simp [oddEvenWord, List.ofFn_succ, hb, h0, h1]

namespace Knot.Link

variable {n : ℕ}

/-- Being a two-strand torus link depends only on the link up to numbering and directions. -/
theorem IsTwoStrandTorusLink.of_unorientedEquivalent
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : K'.IsTwoStrandTorusLink) (h : K.UnorientedEquivalent K') : K.IsTwoStrandTorusLink :=
  let ⟨m, hn, hm⟩ := hK
  ⟨m, hn, h.trans hm⟩

/-- The mirror image of the torus link `T(2, m)` is `T(2, -m)`. -/
private theorem mirror_torusLink_two {m : ℤ} (hn : n = Int.gcd 2 m)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.toSphere.UnorientedEquivalent ((torusLink 2 m).sublink (finCongr hn).toEmbedding)) :
    ∃ hn' : n = Int.gcd 2 (-m), L.mirror.toSphere.UnorientedEquivalent
      ((torusLink 2 (-m)).sublink (finCongr hn').toEmbedding) := by
  subst hn
  have h : Int.gcd 2 m = Int.gcd 2 (-m) := (Int.gcd_neg).symm
  refine ⟨h, ?_⟩
  rw [Link.mirror_toSphere]
  exact (hL.map _ _ _ _).trans (torusLink_rotate_reflectFour_unorientedEquivalent 2 m h)

/-- The mirror image of a two-strand torus link is one. -/
theorem IsTwoStrandTorusLink.mirror {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.toSphere.IsTwoStrandTorusLink) : L.mirror.toSphere.IsTwoStrandTorusLink :=
  let ⟨m, hn, hm⟩ := hL
  ⟨-m, mirror_torusLink_two hn hm⟩

end Knot.Link

namespace Braid

/-- The closed braid of `σᵏ` on two strands is `T(2, k)` and that of `σ⁻ᵏ` is `T(2, -k)`. -/
private theorem IsClosedBraid.exists_unorientedEquivalent_torusLink {k : ℕ} {b : Bool} {m : ℕ}
    {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hM : IsClosedBraid (List.replicate k ((0 : Fin (2 - 1)), b)) M) :
    ∃ h : m = Int.gcd 2 (cond b (k : ℤ) (-k)), M.toSphere.UnorientedEquivalent
      ((Knot.torusLink 2 (cond b (k : ℤ) (-k))).sublink (finCongr h).toEmbedding) := by
  -- the positive case
  have key : ∀ {m : ℕ} {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m},
      IsClosedBraid (List.replicate k ((0 : Fin (2 - 1)), true)) M →
      ∃ h : m = Int.gcd 2 (k : ℤ), M.toSphere.UnorientedEquivalent
        ((Knot.torusLink 2 (k : ℤ)).sublink (finCongr h).toEmbedding) := by
    intro m M hM
    have h1 := Canon.Link.isIsotopic_closedLink_oddEvenWord 2 k
    rw [Canon.BraidWord.oddEvenWord_two] at h1
    have h2 := hM.isIsotopic_closedLink.trans h1.symm
    obtain ⟨K, hK, hK'⟩ := Knot.exists_torusLink_eq_toSphere (k : ℤ) 2
    have h3 := h2.trans hK'.symm
    obtain rfl : m = Int.gcd (k : ℤ) 2 := h3.numComponents_eq
    have h : Int.gcd (k : ℤ) 2 = Int.gcd 2 (k : ℤ) := Int.gcd_comm _ _
    refine ⟨h, ?_⟩
    have h4 : M.toSphere.UnorientedEquivalent K.toSphere :=
      (Knot.Link.isIsotopic_toPeriodOne_iff_equivalent.1 h3).unorientedEquivalent.map _ _ _ _
    exact (hK ▸ h4).trans (Knot.torusLink_unorientedEquivalent_swap _ _ h)
  cases b with
  | true => exact key hM
  | false =>
    have hM' := hM.mirror
    simp only [List.map_replicate, Bool.not_false] at hM'
    have e : M.mirror.mirror = M := Knot.Link.ext fun i t => by
      show !₂[!₂[M i t 0, M i t 1, -(M i t 2)] 0, !₂[M i t 0, M i t 1, -(M i t 2)] 1,
        -(!₂[M i t 0, M i t 1, -(M i t 2)] 2)] = M i t
      ext j
      fin_cases j <;> simp
    obtain ⟨h, h'⟩ := key hM'
    exact e ▸ Knot.Link.mirror_torusLink_two h h'

/-- **The closed braid of `σᵏ` or of `σ⁻ᵏ` on two strands is a two-strand torus link.** -/
theorem IsClosedBraid.isTwoStrandTorusLink_toSphere {k : ℕ} {b : Bool} {m : ℕ}
    {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hM : IsClosedBraid (List.replicate k ((0 : Fin (2 - 1)), b)) M) :
    M.toSphere.IsTwoStrandTorusLink :=
  ⟨_, hM.exists_unorientedEquivalent_torusLink⟩

/-- **The two-strand torus links are the closures of the braids on two strands.**  A link of the
3-sphere is a two-strand torus link exactly when it is isotopic, without directions and numbering,
to the closed braid of a power `σᵏ` or `σ⁻ᵏ` of the generator of the braid group on two strands. -/
theorem _root_.Knot.Link.isTwoStrandTorusLink_iff_exists_isClosedBraid {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} :
    K.IsTwoStrandTorusLink ↔ ∃ (k : ℕ) (b : Bool)
      (M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      IsClosedBraid (List.replicate k ((0 : Fin (2 - 1)), b)) M ∧
        K.UnorientedEquivalent M.toSphere := by
  refine ⟨fun ⟨m, hn, hK⟩ => ?_, fun ⟨k, b, M, hM, hK⟩ =>
    hM.isTwoStrandTorusLink_toSphere.of_unorientedEquivalent hK⟩
  obtain ⟨k, b, rfl⟩ : ∃ (k : ℕ) (b : Bool), m = cond b (k : ℤ) (-k) := by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
    exacts [⟨k, true, rfl⟩, ⟨k, false, rfl⟩]
  obtain ⟨m, M, hM⟩ : ∃ (m : ℕ)
      (M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosedBraid (List.replicate k ((0 : Fin (2 - 1)), b)) M :=
    ⟨_, ClosedBraid.exists_isClosedBraid _⟩
  obtain ⟨h, h'⟩ := hM.exists_unorientedEquivalent_torusLink
  obtain rfl : m = n := h.trans hn.symm
  exact ⟨k, b, M, hM, hK.trans h'.symm⟩

end Braid

namespace Diagram.PD

/-- **A link with the code of a closed two-strand braid of one letter is a two-strand torus
link.** -/
theorem IsDiagramOf.isTwoStrandTorusLink_toSphere {n : ℕ} {P : PD} {o : P.Orientation}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hP : P.IsDiagramOf o L) {k : ℕ} {b : Bool}
    (h : (Braid.closureDiagram (List.replicate k ((0 : Fin (2 - 1)), b))).Iso P) :
    L.toSphere.IsTwoStrandTorusLink := by
  obtain ⟨M, hM⟩ := Braid.ClosedBraid.exists_isClosedBraid
    (List.replicate k ((0 : Fin (2 - 1)), b))
  obtain ⟨D, hD, hDM⟩ := hM.isDiagramOf
  obtain ⟨o', ho'⟩ := hD.of_iso h
  have hPM : P.IsDiagramOf o' M := ⟨D, ho', hDM⟩
  obtain rfl : n = _ := hP.numComponents_eq.symm.trans hPM.numComponents_eq
  obtain ⟨ε, hε⟩ := hP.exists_reorient o'
  exact hM.isTwoStrandTorusLink_toSphere.of_unorientedEquivalent
    (((Knot.Link.unorientedEquivalent_reorient L ε).trans
      (hε.equivalent hPM).unorientedEquivalent).map _ _ _ _)

end Diagram.PD

end
