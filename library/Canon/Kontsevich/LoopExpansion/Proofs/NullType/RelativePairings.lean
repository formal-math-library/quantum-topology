import Canon.Kontsevich.LoopExpansion.Proofs.NullType.PairingsCommute
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeIota
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.ShareVanishing
import Canon.Lemmas.Jacobi.CompletedSymmetrization

/-!
# The maps `ι_n` with one component kept kill the sums over pairings

Joining `2 n + 2` legs in all pairings and gluing forests to other legs are done in either order,
and such a sum of joinings leaves only graphs of degree more than `n`.

## Main results

* `SkeinStructure.NullType.killsPairings_comp_relativeIota`.
* `SkeinStructure.NullType.killsPairings_degreeComponent_comp_relativeIota`: the part of a degree
  up to `n`.
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi Canon.FiniteType Canon.FiniteType.LeggedGraph

attribute [local instance] LeggedGraph.LegPairing.fintype

variable {R : Type} [CommRing R] [Algebra ℚ R] {M : Type*} [AddCommGroup M] [Module R M]
  {m : ℕ} {κ : Fin (m + 1) → SiteKind} {n : ℕ}

namespace Placing

variable {L : Type} (p : Placing (Fin (m + 1)) L) (x : Fin (m + 1))

/-- The places at the other sites, as names of the other legs. -/
def otherPlaces :
    (Σ i, Fin (p.legs (x.succAbove i)).length) ≃ {l : L // l ∉ p.legs x} :=
  Equiv.ofBijective (fun z => ⟨(p.legs (x.succAbove z.1)).get z.2, fun h =>
      p.legs_disjoint _ x (Fin.succAbove_ne x z.1) (List.get_mem _ _) h⟩)
    ⟨by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      replace h : (p.legs (x.succAbove i)).get a = (p.legs (x.succAbove j)).get b :=
        congrArg Subtype.val h
      obtain rfl : i = j := by
        by_contra hij
        exact p.legs_disjoint _ _ (fun e => hij (Fin.succAbove_right_injective e))
          (List.get_mem _ a) (h ▸ List.get_mem _ b)
      exact congrArg (Sigma.mk i) ((p.legs_nodup _).injective_get h), fun ⟨l, hl⟩ => by
      obtain ⟨s, hs⟩ := p.legs_cover l
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (show s ≠ x from fun e => hl (e ▸ hs))
      obtain ⟨a, ha⟩ := List.get_of_mem hs
      exact ⟨⟨i, a⟩, Subtype.ext ha⟩⟩

end Placing

/-- **The maps `ι_n` with one component kept kill the sums over pairings of `2 n + 2` legs**, seen
by a map that kills the diagrams of degree more than `n`. -/
theorem killsPairings_comp_relativeIota (x : Fin (m + 1))
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (G : TangleSpace R (fun _ : Unit => κ x) →ₗ[R] M)
    (hG : ∀ D : TangleDiagram Unit, n < D.degree → G (TangleSpace.of R _ D) = 0) :
    KillsPairings n (G ∘ₗ relativeIota R κ x (-(2 * n : R)) n hκ) := by
  classical
  intro L _ _ p u
  let e : L ≃ {l : L // l ∉ p.legs x} ⊕ {l : L // l ∈ p.legs x} :=
    (Equiv.sumCompl fun l => l ∈ p.legs x).symm.trans (Equiv.sumComm _ _)
  rw [LinearMap.comp_apply, relativeIota_classOn x _ n hκ p e (p.otherPlaces x) (p.kept x)
    (fun i => (List.ofFn_get _).symm ▸ List.IsRotated.refl _)
    (SiteKind.SameLegs.of_eq _ (List.attach_map_subtype_val _))]
  simp only [glueKeep, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [partialPairCls_joinAllPairings]
  generalize partialPairCls (-(2 * n : R)) (A := {l : L // l ∉ p.legs x})
    (L := Fin (2 * n + 2) ⊕ {l : L // l ∈ p.legs x}) _ _ = v
  have hmem := joinAllPairings_mem_span (R := R) (L := {l : L // l ∈ p.legs x}) n
    (Fintype.card_fin (2 * n + 2)) v
  generalize joinAllPairings R (Fin (2 * n + 2)) {l : L // l ∈ p.legs x} (-(2 * n : R)) v = y
    at hmem ⊢
  induction hmem using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb, add_zero]
  | smul r a _ ha => simp only [map_smul, ha, smul_zero]
  | mem a ha =>
    obtain ⟨k, H, hk, rfl⟩ := ha
    rw [Space.legged_symm_cls, Placing.classOn_cls]
    split_ifs with h
    · refine hG _ ?_
      show n < (Fintype.card (Fin k) + Fintype.card {l : L // l ∈ p.legs x}) / 2
      rw [Fintype.card_fin]
      omega
    · exact map_zero G

/-- The part of degree `d ≤ n` of the map kills the sums over pairings. -/
theorem killsPairings_degreeComponent_comp_relativeIota (x : Fin (m + 1))
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle) {d : ℕ} (hd : d ≤ n) :
    KillsPairings n (TangleSpace.degreeComponent R (fun _ : Unit => κ x) d ∘ₗ
      relativeIota R κ x (-(2 * n : R)) n hκ) :=
  killsPairings_comp_relativeIota x hκ _ fun D hD => by
    rw [TangleSpace.degreeComponent_of, if_neg (by omega)]

end SkeinStructure.NullType

end
