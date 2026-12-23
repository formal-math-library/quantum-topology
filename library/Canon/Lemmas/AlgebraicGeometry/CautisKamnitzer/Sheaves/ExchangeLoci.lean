/-
The outer loci of two caps and of a cap and a cup.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CupCapComposite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CompositeLocus
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusComponents
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.LocusPoints

/-!
# The outer loci of two caps and of a cap and a cup

The outer chains of two distant caps, and those of a distant cap and cup, are related by equalities
of members and by containments under `z` and `z²`.  So these relations are closed, natural and
stable under the torus, and the ideals of their loci on charts have homogeneous components.

## Main definitions and results

* `CautisKamnitzer.capCapRelation`, `CautisKamnitzer.cupCupRelation`
* `CautisKamnitzer.capCapRelation_iff_le`: two caps by equalities and containments.
* `CautisKamnitzer.isClosedRelation_capCapRelation`, `CautisKamnitzer.isClosedRelation_cupCapRel`
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace CautisKamnitzer

open Submodule Chain

variable {N n j l : ℕ}

/-- The pairs of chains related by a cap at `j + l` followed by one at `j`. -/
abbrev capCapRelation (N n j l : ℕ) : ChainRelation N n N (n + 2 + 2) :=
  fun A _ M K => ∃ L : Chain A N (n + 2), CapRel (j + l) M L ∧ CapRel j L K

/-- The pairs of chains related by a cup at `j` followed by one at `j + l`. -/
abbrev cupCupRelation (N n j l : ℕ) : ChainRelation N (n + 2 + 2) N n :=
  fun A _ K M => capCapRelation N n j l A M K

/-- The outer chains of two caps, by equalities and containments. -/
theorem capCapRelation_iff_le {A : Type} [CommRing A] {M : Chain A N n}
    {K : Chain A N (n + 2 + 2)} (hjl : j + l ≤ n) (hN : n + 2 + 2 ≤ N) :
    capCapRelation N n j l A M K ↔
      (∀ k ≤ j, K.member k = M.member k) ∧
        (∀ k ∈ Set.Icc j (j + l), (K.member (k + 2)).map (shift A N) ≤ M.member k) ∧
        ∀ k ∈ Set.Icc (j + l) n,
          ((K.member (k + 2 + 2)).map (shift A N)).map (shift A N) ≤ M.member k := by
  constructor
  · rintro ⟨L, h₁, h₂⟩
    refine ⟨fun k hk => (h₂.1 k hk).trans (h₁.1 k (by omega)), fun k ⟨hk, hkl⟩ => ?_,
      fun k ⟨hk, hkn⟩ => ?_⟩
    · rw [h₂.map_shift hN hk (by omega), h₁.1 k hkl]
    · rw [h₂.map_shift hN (k := k + 2) (by omega) (by omega), h₁.map_shift (by omega) hk hkn]
  · rintro ⟨he, hz, hzz⟩
    obtain ⟨L, hL⟩ := CapRel.exists_left (j := j) (L := K) (by omega) hN <| by
      refine K.member_eq_comap_of_le K (by omega) (by omega) (by omega) ?_
      exact (hz j ⟨le_rfl, by omega⟩).trans (he j le_rfl).ge
    refine ⟨L, (capRel_iff_le (by omega)).2 ⟨fun k hk => ?_, fun k hk hkn => ?_⟩, hL⟩
    · have h : L.member k = M.member k := by
        rcases le_total k j with hkj | hkj
        · rw [← hL.1 k hkj, he k hkj]
        · refine (L.isMemberOfIndex_member (by omega)).eq_of_le
            (M.isMemberOfIndex_member (by omega)) ?_
          rw [← hL.map_shift hN hkj (by omega)]
          exact hz k ⟨hkj, hk⟩
      exact ⟨h.le, h.ge⟩
    · rw [← hL.map_shift hN (k := k + 2) (by omega) (by omega)]
      exact hzz k ⟨hk, hkn⟩

/-- Two caps commute with base change. -/
theorem isNatural_capCapRelation (hN : n + 2 + 2 ≤ N) : (capCapRelation N n j l).IsNatural :=
  fun _ _ _ _ f _ _ ⟨L, h₁, h₂⟩ => ⟨L.map f, h₁.map (by omega) f, h₂.map hN f⟩

/-- **Two caps relate the chains killing an ideal.** -/
theorem isClosedRelation_capCapRelation (hjl : j + l ≤ n) (hN : n + 2 + 2 ≤ N) :
    IsClosedRelation (capCapRelation N n j l) := by
  intro A _ M K s t hM hK
  obtain ⟨I₁, h₁⟩ := exists_ideal_of_le (fun k : {k // k ≤ j} => K.member k)
    (fun k => M.member k) fun k => hM.exists_isFramed_member k
  obtain ⟨I₂, h₂⟩ := exists_ideal_of_le (fun k : {k // k ≤ j} => M.member k)
    (fun k => K.member k) fun k => hK.exists_isFramed_member k
  obtain ⟨I₃, h₃⟩ := exists_ideal_of_le
    (fun k : Set.Icc j (j + l) => (K.member ((k : ℕ) + 2)).map (shift A N))
    (fun k => M.member k) fun k => hM.exists_isFramed_member k
  obtain ⟨I₄, h₄⟩ := exists_ideal_of_le
    (fun k : Set.Icc (j + l) n =>
      ((K.member ((k : ℕ) + 2 + 2)).map (shift A N)).map (shift A N))
    (fun k => M.member k) fun k => hM.exists_isFramed_member k
  refine ⟨I₁ ⊔ I₂ ⊔ I₃ ⊔ I₄, fun B _ φ => ?_⟩
  have hsup : (∀ x ∈ I₁ ⊔ I₂ ⊔ I₃ ⊔ I₄, φ x = 0) ↔ (∀ x ∈ I₁, φ x = 0) ∧
      (∀ x ∈ I₂, φ x = 0) ∧ (∀ x ∈ I₃, φ x = 0) ∧ ∀ x ∈ I₄, φ x = 0 := by
    show I₁ ⊔ I₂ ⊔ I₃ ⊔ I₄ ≤ RingHom.ker φ ↔ I₁ ≤ RingHom.ker φ ∧ I₂ ≤ RingHom.ker φ ∧
      I₃ ≤ RingHom.ker φ ∧ I₄ ≤ RingHom.ker φ
    rw [sup_le_iff, sup_le_iff, sup_le_iff, and_assoc, and_assoc]
  rw [hsup, h₁, h₂, h₃, h₄, capCapRelation_iff_le hjl hN]
  simp only [coordMap_map_shift, ← member_map, Subtype.forall]
  exact ⟨fun ⟨p, q, r⟩ => ⟨fun k hk => le_antisymm (p k hk) (q k hk), r⟩,
    fun ⟨p, r⟩ => ⟨fun k hk => (p k hk).le, fun k hk => (p k hk).ge, r⟩⟩

/-- Two cups relate the chains killing an ideal. -/
theorem isClosedRelation_cupCupRelation (hjl : j + l ≤ n) (hN : n + 2 + 2 ≤ N) :
    IsClosedRelation (cupCupRelation N n j l) :=
  fun A _ K M s t hK hM => isClosedRelation_capCapRelation hjl hN A M K t s hM hK

/-- **A cap and a cup relate the chains killing an ideal.** -/
theorem isClosedRelation_cupCapRel (hjl : j + l ≤ n) (hN : n + 2 ≤ N) :
    IsClosedRelation (fun A _ M M' => CupCapRel (N := N) (n := n) j l (A := A) M M') := by
  intro A _ M M' s t hM hM'
  let I : Set ℕ := {k | k ≤ n + 2 ∧ (k ≤ j ∨ j + l + 2 ≤ k)}
  obtain ⟨I₁, h₁⟩ := exists_ideal_of_le (fun k : I => M'.member k)
    (fun k => M.member k) fun k => hM.exists_isFramed_member k
  obtain ⟨I₂, h₂⟩ := exists_ideal_of_le (fun k : I => M.member k)
    (fun k => M'.member k) fun k => hM'.exists_isFramed_member k
  obtain ⟨I₃, h₃⟩ := exists_ideal_of_le
    (fun k : Set.Icc j (j + l) => (M.member ((k : ℕ) + 2)).map (shift A N))
    (fun k => M'.member k) fun k => hM'.exists_isFramed_member k
  refine ⟨I₁ ⊔ I₂ ⊔ I₃, fun B _ φ => ?_⟩
  have hsup : (∀ x ∈ I₁ ⊔ I₂ ⊔ I₃, φ x = 0) ↔
      (∀ x ∈ I₁, φ x = 0) ∧ (∀ x ∈ I₂, φ x = 0) ∧ ∀ x ∈ I₃, φ x = 0 := by
    show I₁ ⊔ I₂ ⊔ I₃ ≤ RingHom.ker φ ↔
      I₁ ≤ RingHom.ker φ ∧ I₂ ≤ RingHom.ker φ ∧ I₃ ≤ RingHom.ker φ
    rw [sup_le_iff, sup_le_iff, and_assoc]
  rw [hsup, h₁, h₂, h₃]
  refine Iff.trans ?_ (cupCapRel_iff_le hjl hN).symm
  simp only [coordMap_map_shift, ← member_map, Subtype.forall, I]
  exact ⟨fun ⟨p, q, r⟩ => ⟨fun k hk => le_antisymm (p k hk) (q k hk), r⟩,
    fun ⟨p, r⟩ => ⟨fun k hk => (p k hk).le, fun k hk => (p k hk).ge, r⟩⟩

variable (d : ℤ) (w : Fin 2 → ℤ)

/-- The ideal of two caps has homogeneous components. -/
theorem hasComponents_capCapIdeal (hn : n ≤ N) (hN : n + 2 + 2 ≤ N)
    (U : ChartSet n × ChartSet (n + 2 + 2)) :
    HasComponents (X := (chartDiagram hn d w).prod (chartDiagram hN d w))
      (locusIdeal hn hN (capCapRelation N n j l) U) :=
  fun _ hx => component_mem_locusIdeal d w (isNatural_capCapRelation hN)
    (fun _ _ _ _ hu _ _ ⟨L, h₁, h₂⟩ => ⟨L.scale hu, h₁.scale hu, h₂.scale hu⟩) hx

/-- The ideal of two cups has homogeneous components. -/
theorem hasComponents_cupCupIdeal (hn : n ≤ N) (hN : n + 2 + 2 ≤ N)
    (U : ChartSet (n + 2 + 2) × ChartSet n) :
    HasComponents (X := (chartDiagram hN d w).prod (chartDiagram hn d w))
      (locusIdeal hN hn (cupCupRelation N n j l) U) :=
  fun _ hx => component_mem_locusIdeal d w (Rel := cupCupRelation N n j l)
    (fun _ _ _ _ f _ _ h => isNatural_capCapRelation hN _ _ f _ _ h)
    (fun _ _ _ _ hu _ _ ⟨L, h₁, h₂⟩ => ⟨L.scale hu, h₁.scale hu, h₂.scale hu⟩) hx

/-- The ideal of a cap and a cup has homogeneous components. -/
theorem hasComponents_cupCapIdeal (hN : n + 2 ≤ N) (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    HasComponents (X := (chartDiagram hN d w).prod (chartDiagram hN d w))
      (locusIdeal hN hN (fun A _ M M' => CupCapRel (N := N) (n := n) j l (A := A) M M') U) :=
  fun _ hx => component_mem_locusIdeal d w
    (Rel := fun A _ M M' => CupCapRel (N := N) (n := n) j l (A := A) M M')
    (fun _ _ _ _ f _ _ h => h.map hN f)
    (fun _ _ _ _ hu _ _ ⟨L, h₁, h₂⟩ => ⟨L.scale hu, h₁.scale hu, h₂.scale hu⟩) hx

end CautisKamnitzer

end
