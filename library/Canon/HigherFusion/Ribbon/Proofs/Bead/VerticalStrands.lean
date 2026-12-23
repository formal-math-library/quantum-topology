import Canon.HigherFusion.Ribbon.Proofs.Bead.LevelMotions
import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandContraction

/-!
# Vertical strands among upright families

Upright families with beads contract to families of vertical lines relative to the vertical ones,
without new colours or heights.  So the vertical families include in the upright ones, and those
without beads in the upright ones without beads, by weak equivalences at each index.

## Main definitions

* `HigherFusion.Bead.verticalSub S c`: the vertical families.

## Main results

* `HigherFusion.Bead.isWeakEquivalence_verticalSub_le_uprightSub`.
* `HigherFusion.Bead.isWeakEquivalence_inter_verticalSub_le_inter_uprightSub`.
-/

open CategoryTheory Simplicial Opposite Set
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Local (Sub)
open scoped unitInterval

noncomputable section

namespace HigherFusion.Bead

variable (S : Type) [TopologicalSpace S] (c : ℕ)

/-- The families of vertical lines. -/
def verticalSub : Sub (uprightBeadModel S c).diagram :=
  (uprightBeadModel S c).memberSub (fun μ ↦ IsVerticalMember μ) fun lo hi _ h ↦ h.regrid lo hi

/-- Vertical families are upright. -/
theorem verticalSub_le_uprightSub : verticalSub S c ≤ uprightSub S c :=
  fun _ _ _ h s ↦ (h s).isUprightMember

/-- The vertical families without beads are upright ones without beads. -/
theorem inter_verticalSub_le_inter_uprightSub :
    Sub.inter (unbeadedSub S c) (verticalSub S c) ≤ Sub.inter (unbeadedSub S c) (uprightSub S c) :=
  fun _ _ _ h ↦ ⟨h.1, verticalSub_le_uprightSub S c _ h.2⟩

variable {S c}

/-- Classes of members into which the families with members in a larger class move relative to
them give subdiagrams included by weak equivalences. -/
private theorem isWeakEquivalence_homOfLE_of_motions {s t : Sub (uprightBeadModel S c).diagram}
    (R R' : ∀ {K : Fin (2 + 1) → ℕ}, TangMember (beadPlane S) K → Prop)
    (hs : ∀ {d L} (z : ((uprightBeadModel S c).diagram.obj d).obj L),
      s.Mem z ↔ ∀ a, R (z.1 a))
    (ht : ∀ {d L} (z : ((uprightBeadModel S c).diagram.obj d).obj L),
      t.Mem z ↔ ∀ a, R' (z.1 a))
    (hle : s ≤ t)
    (hmove : ∀ {K : Fin (2 + 1) → ℕ} {l : ℕ}
      (v : Canon.TopologicalSimplex l → TangMember (beadPlane S) K), IsBeadFamily c v →
      (∀ a, R' (v a)) → ∃ Φ : I × Canon.TopologicalSimplex l → TangMember (beadPlane S) K,
        IsBeadFamily c Φ ∧ (∀ a, IsUprightAtBeads c (Φ a)) ∧ (∀ a, R' (Φ a)) ∧
        (∀ a, Φ ((0 : I), a) = v a) ∧ (∀ a, R (Φ ((1 : I), a))) ∧
        ∀ r a, R (v a) → Φ (r, a) = v a)
    (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Sub.homOfLE hle).app d) := by
  let K : Fin (2 + 1) → ℕ := fun i ↦ (d.unop i).len
  let Q : TangMember (beadPlane S) K → Prop := fun μ ↦ R μ ∧ R' μ
  have hQ : ∀ {L} (z : ((uprightBeadModel S c).diagram.obj d).obj L),
      z ∈ (s.set d).obj L ↔ z ∈ (memberLevel S c Q).obj L := fun z ↦
    ⟨fun h a ↦ ⟨(hs z).1 h a, (ht z).1 (hle z h) a⟩, fun h ↦ (hs z).2 fun a ↦ (h a).1⟩
  have hT : (t.set d) = memberLevel S c R' := Subfunctor.ext (funext fun _ ↦ Set.ext ht)
  have key := isWeakEquivalence_memberLevel_homOfLE (c := c) (K := K) (R := Q) (R' := R')
    (fun _ h ↦ h.2) fun v hv h ↦ by
      obtain ⟨Φ, hΦ, hup, hR', h₀, h₁, hfix⟩ := hmove v hv h
      exact ⟨Φ, hΦ, hup, hR', h₀, fun a ↦ ⟨h₁ a, hR' _⟩,
        fun r a hr ↦ ⟨(hfix r a hr.1).symm ▸ hr.1, hR' _⟩⟩
  have hS : s.set d = memberLevel S c Q := Subfunctor.ext (funext fun _ ↦ Set.ext hQ)
  have aux : ∀ (A B : ((uprightBeadModel S c).level K).Subcomplex) (h : A ≤ B),
      A = memberLevel S c Q → B = memberLevel S c R' →
        HigherCat.IsWeakEquivalence (SSet.Subcomplex.homOfLE h) := by
    rintro A B h rfl rfl
    exact key
  exact aux (s.set d) (t.set d) (fun _ z h ↦ hle z h) hS hT

/-- The motion of an upright family over a simplex to vertical lines. -/
private theorem exists_simplexContraction {K : Fin (2 + 1) → ℕ} {l : ℕ}
    {v : Canon.TopologicalSimplex l → TangMember (beadPlane S) K} (hv : IsBeadFamily c v)
    (hu : ∀ a, IsUprightMember (v a)) :
    ∃ Φ : I × Canon.TopologicalSimplex l → TangMember (beadPlane S) K, IsBeadFamily c Φ ∧
      (∀ a, IsUprightMember (Φ a)) ∧ (∀ a, Φ ((0 : I), a) = v a) ∧
      (∀ a, IsVerticalMember (Φ ((1 : I), a))) ∧
      (∀ r a, IsVerticalMember (v a) → Φ (r, a) = v a) ∧
      ∀ a, IsUnbeaded c (v a.2) → IsUnbeaded c (Φ a) :=
  have : LocallyPathConnectedSpace (Canon.TopologicalSimplex l) :=
    (convex_stdSimplex ℝ (Fin (l + 1))).locallyPathConnectedSpace
  have : ContractibleSpace (Canon.TopologicalSimplex l) :=
    (convex_stdSimplex ℝ (Fin (l + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  exists_contraction hv hu

variable (S c)

/-- **The vertical families include in the upright ones by weak equivalences.** -/
theorem isWeakEquivalence_verticalSub_le_uprightSub
    (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Sub.homOfLE (verticalSub_le_uprightSub S c)).app d) :=
  isWeakEquivalence_homOfLE_of_motions (s := verticalSub S c) (t := uprightSub S c)
    (fun μ ↦ IsVerticalMember μ) (fun μ ↦ IsUprightMember μ)
    (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) _ (fun v hv hu ↦ by
      obtain ⟨Φ, hΦ, hup, h₀, h₁, hfix, -⟩ := exists_simplexContraction hv hu
      exact ⟨Φ, hΦ, fun a e z hz _ ↦ hup a e z hz, hup, h₀, h₁, hfix⟩) d

/-- **The vertical families without beads include in the upright ones without beads by weak
equivalences.** -/
theorem isWeakEquivalence_inter_verticalSub_le_inter_uprightSub
    (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      ((Sub.homOfLE (inter_verticalSub_le_inter_uprightSub S c)).app d) :=
  isWeakEquivalence_homOfLE_of_motions (s := Sub.inter (unbeadedSub S c) (verticalSub S c))
    (t := Sub.inter (unbeadedSub S c) (uprightSub S c))
    (fun μ ↦ IsUnbeaded c μ ∧ IsVerticalMember μ)
    (fun μ ↦ IsUnbeaded c μ ∧ IsUprightMember μ) (fun _ ↦ forall_and.symm)
    (fun _ ↦ forall_and.symm) _ (fun v hv hu ↦ by
      obtain ⟨Φ, hΦ, hup, h₀, h₁, hfix, hbead⟩ :=
        exists_simplexContraction hv fun a ↦ (hu a).2
      exact ⟨Φ, hΦ, fun a e z hz _ ↦ hup a e z hz, fun a ↦ ⟨hbead a (hu a.2).1, hup a⟩, h₀,
        fun a ↦ ⟨hbead _ (hu a).1, h₁ a⟩, fun r a h ↦ hfix r a h.2⟩) d

end HigherFusion.Bead

end
