import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingSum
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAId

/-!
# Pairing with struts that rename some of the glued colours

Gluing with the exponential of struts from glued colours to kept ones renames the glued colours,
whatever series they are glued to. If the series with which one glues is this exponential on some
colours times a substantial series on the others, only these others stay to be glued.

## Main definitions and results

* `JacobiSeries.pairing_comm`: the pairing is symmetrical.
* `JacobiSeries.linksSeries`: the exponential of the struts.
* `JacobiSeries.pairing_sum_right`: two steps, for a product of substantial series.
* `JacobiSeries.pairing_linksSeries_mul`: the theorem.
-/

noncomputable section

namespace FiniteTypeFoundations

universe u

variable {k : Type u} [CommRing k]

/-- Renaming the glued colours on both sides, injectively, changes nothing. -/
theorem DiagramSpace.pairing_recolour_injective {C D S S' : Type} {e : S → S'}
    (he : Function.Injective e) (x : DiagramSpace k (C ⊕ S)) (y : DiagramSpace k (D ⊕ S)) :
    pairing k C D S' (recolour k (Sum.map id e) x) (recolour k (Sum.map id e) y) =
      pairing k C D S x y := by
  classical
  have hw : (fun z => crossWeight k S' (z.map (Sum.map e e))) = crossWeight k S := by
    funext z
    induction z using Sym2.ind with
    | _ a b => rcases a with a | a <;> rcases b with b | b <;>
      simp only [Sym2.map_mk, Sum.map_inl, Sum.map_inr, crossWeight_mk] <;>
        exact if_congr (by simp [he.eq_iff]) rfl rfl
  rw [pairing_eq_wick, pairing_eq_wick, ← hw, ← wick_recolour_right]
  simp only [map_mul, recolour_recolour_apply]
  congr 4 <;> (funext z; rcases z with z | z <;> rfl)

namespace JacobiSeries

variable {C D E G H S : Type}

/-- **The pairing of series is symmetrical.** -/
theorem pairing_comm (x : JacobiSeries k (C ⊕ S)) (y : JacobiSeries k (D ⊕ S)) :
    pairing k C D S x y = recolour k Sum.swap (pairing k D C S y x) := by
  refine GradedCompletion.ext fun n => ?_
  simp only [component_pairing, recolour, GradedCompletion.component_map,
    ← DiagramSpace.degreeProj_recolour, map_sum, ← DiagramSpace.pairing_comm]
  exact Finset.sum_comm

/-- Renaming the glued colours of series on both sides, injectively, changes nothing. -/
theorem pairing_recolour_injective {S' : Type} {e : S → S'} (he : Function.Injective e)
    (x : JacobiSeries k (C ⊕ S)) (y : JacobiSeries k (D ⊕ S)) :
    pairing k C D S' (recolour k (Sum.map id e) x) (recolour k (Sum.map id e) y) =
      pairing k C D S x y := by
  refine GradedCompletion.ext fun n => ?_
  simp only [component_pairing, recolour, GradedCompletion.component_map,
    DiagramSpace.pairing_recolour_injective he]

/-- A term of a pairing with a substantial second factor. -/
theorem component_pairing_of_lt_right (x : JacobiSeries k (C ⊕ S)) {y : JacobiSeries k (D ⊕ S)}
    (hy : y ∈ substantial k (Set.range Sum.inr)) {n M : ℕ} (hM : 4 * n < M) :
    GradedCompletion.component _ n (pairing k C D S x y) = DiagramSpace.degreeProj n
      (DiagramSpace.pairing k C D S (truncation x M) (truncation y M)) := by
  rw [pairing_comm, recolour, GradedCompletion.component_map, component_pairing_of_lt x hy hM,
    ← DiagramSpace.degreeProj_recolour, ← DiagramSpace.pairing_comm]

/-- A truncation of a pairing with a substantial second factor. -/
theorem truncation_pairing_right (x : JacobiSeries k (C ⊕ S)) {y : JacobiSeries k (D ⊕ S)}
    (hy : y ∈ substantial k (Set.range Sum.inr)) {N M : ℕ} (hM : 4 * N < M) :
    truncation (pairing k C D S x y) N = DiagramSpace.degreeTrunc k _ N
      (DiagramSpace.pairing k C D S (truncation x M) (truncation y M)) := by
  simp only [truncation, DiagramSpace.degreeTrunc, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i hi => component_pairing_of_lt_right x hy (by
    have := Finset.mem_range.mp hi
    omega)

/-- **Gluing two sets of colours in two steps**, when both factors of the product are
substantial. -/
theorem pairing_sum_right (Y : JacobiSeries k (C ⊕ (G ⊕ H))) {X : JacobiSeries k (D ⊕ G)}
    {Z : JacobiSeries k (E ⊕ H)} (hX : X ∈ substantial k (Set.range Sum.inr))
    (hZ : Z ∈ substantial k (Set.range Sum.inr)) :
    pairing k C (D ⊕ E) (G ⊕ H) Y
        (recolour k (Sum.map Sum.inl Sum.inl) X * recolour k (Sum.map Sum.inr Sum.inr) Z) =
      recolour k lastColours (pairing k D (C ⊕ E) G X
        (recolour k stepColours
          (pairing k (C ⊕ G) E H (recolour k (Equiv.sumAssoc C G H).symm Y) Z))) := by
  set P := recolour k (Sum.map Sum.inl Sum.inl) X * recolour k (Sum.map Sum.inr Sum.inr) Z
  have hP : P ∈ substantial k (Set.range (Sum.inr : G ⊕ H → (D ⊕ E) ⊕ (G ⊕ H))) :=
    mul_mem_substantial
      (recolour_mem_substantial _ (by rintro (d | g) ⟨b, hb⟩ <;> simp at hb ⊢) hX)
      (recolour_mem_substantial _ (by rintro (e | h) ⟨b, hb⟩ <;> simp at hb ⊢) hZ)
  refine GradedCompletion.ext fun n => ?_
  set M := 4 * (4 * n + 1) + 1 with hM
  have hn : 4 * n < M := by omega
  have hc : ∀ {A B : Type} (f : A → B) (x : JacobiSeries k A),
      GradedCompletion.component _ n (recolour k f x) =
        DiagramSpace.recolour k f (GradedCompletion.component _ n x) := fun f x => by
    rw [recolour, GradedCompletion.component_map]
  rw [component_pairing_of_lt_right Y hP hn, DiagramSpace.pairing_comm (truncation Y M),
    DiagramSpace.degreeProj_recolour, truncation_mul, DiagramSpace.degreeProj_pairing_left hn
      (DiagramSpace.mul_mem_substantialPart (truncation_mem_substantialPart
        (recolour_mem_substantial _ (by rintro (d | g) ⟨b, hb⟩ <;> simp at hb ⊢) hX) M)
        (truncation_mem_substantialPart
          (recolour_mem_substantial _ (by rintro (e | h) ⟨b, hb⟩ <;> simp at hb ⊢) hZ) M)),
    ← DiagramSpace.degreeProj_recolour, ← DiagramSpace.pairing_comm (truncation Y M),
    truncation_recolour, truncation_recolour (Sum.map Sum.inr Sum.inr), DiagramSpace.pairing_sum,
    DiagramSpace.degreeProj_recolour,
    hc, component_pairing_of_lt _ hX (show 4 * n < 4 * n + 1 by omega),
    truncation_recolour stepColours,
    truncation_pairing_right _ hZ (Nat.lt_succ_self (4 * (4 * n + 1))),
    ← DiagramSpace.degreeTrunc_recolour,
    DiagramSpace.degreeProj_pairing_right (Nat.lt_succ_self _)
      (truncation_mem_substantialPart hX _),
    ← degreeTrunc_truncation X (show 4 * n + 1 ≤ M by omega),
    DiagramSpace.degreeProj_pairing_left (Nat.lt_succ_self _)
      (truncation_mem_substantialPart hX M), truncation_recolour]

variable [Algebra ℚ k] [Fintype G]

variable (k) in
/-- The exponential of the struts that join each glued colour to a kept one. -/
def linksSeries (v : G → D) : JacobiSeries k (D ⊕ G) :=
  GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 ⟨DiagramSpace.linkStruts k v,
    Submodule.sum_mem _ fun _ _ => DiagramSpace.strut_mem_degreePart _ _⟩)

/-- No strut of it has both ends in the glued colours. -/
theorem linksSeries_mem_substantial (v : G → D) :
    linksSeries k v ∈ substantial k (Set.range Sum.inr) :=
  exp_mem_substantial (ofHomogeneous_mem_substantial 1
    (Submodule.sum_mem (DiagramSpace.substantialPart k (Set.range Sum.inr)) fun i _ =>
      DiagramSpace.strut_mem_substantialPart (a := Sum.inl (v i)) (b := Sum.inr i)
        fun h => by simp at h))

/-- **The pairing with the exponential of the struts renames**, for every series. -/
theorem pairing_linksSeries (v : G → D) (x : JacobiSeries k (C ⊕ G)) :
    pairing k C D G x (linksSeries k v) = recolour k (Sum.map id v) x := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_pairing_of_lt_right x (linksSeries_mem_substantial v)
      (show 4 * n < 2 * (4 * n + 1) by omega), DiagramSpace.pairing_comm,
    DiagramSpace.degreeProj_recolour,
    ← DiagramSpace.degreeProj_pairing_right (Nat.lt_succ_self _)
      (truncation_mem_substantialPart (linksSeries_mem_substantial v) _),
    ← DiagramSpace.degreeProj_recolour, ← DiagramSpace.pairing_comm, linksSeries,
    DiagramSpace.truncation_exp v _ rfl, DiagramSpace.pairing_expLinks _ le_rfl,
    degreeTrunc_truncation x (by omega), DiagramSpace.degreeProj_recolour,
    degreeProj_truncation x (by omega), recolour, GradedCompletion.component_map]

/-- The colours of a series whose colours in `G` are renamed by `v`, those in `H` glued. -/
def renamedColours (v : G → D) : C ⊕ (G ⊕ H) → (C ⊕ D) ⊕ H :=
  Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr ∘ v) Sum.inr)

/-- **Only the colours outside the struts stay to be glued.** -/
theorem pairing_linksSeries_mul (v : G → D) (Y : JacobiSeries k (C ⊕ (G ⊕ H)))
    {Z : JacobiSeries k (E ⊕ H)} (hZ : Z ∈ substantial k (Set.range Sum.inr)) :
    pairing k C (D ⊕ E) (G ⊕ H) Y
        (recolour k (Sum.map Sum.inl Sum.inl) (linksSeries k v) *
          recolour k (Sum.map Sum.inr Sum.inr) Z) =
      recolour k (Equiv.sumAssoc C D E) (pairing k (C ⊕ D) E H
        (recolour k (renamedColours v) Y) Z) := by
  rw [pairing_sum_right Y (linksSeries_mem_substantial v) hZ, pairing_comm, pairing_linksSeries,
    recolour_recolour_apply, recolour_recolour_apply, recolour_recolour_apply,
    show renamedColours (C := C) (H := H) v =
      Sum.map (Sum.map id v) id ∘ (Equiv.sumAssoc C G H).symm from
        funext fun x => by rcases x with c | g | h <;> rfl]
  have h := pairing_recolour_free (k := k) (S := H) (Sum.map (id : C → C) v) (id : E → E)
    (recolour k (Equiv.sumAssoc C G H).symm Y) Z
  rw [Sum.map_id_id (α := E) (β := H), recolour_id_apply, recolour_recolour_apply] at h
  simp only [h, recolour_recolour_apply]
  refine congrArg (fun f => recolour k f _) (funext fun x => ?_)
  rcases x with (c | g) | e <;> rfl

end JacobiSeries

end FiniteTypeFoundations

end
