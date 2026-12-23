import Canon.HigherFusion.Ribbon.Proofs.BeadLevels
import Canon.TangleGeneral.Excision.Proofs.SmallBase
import Canon.TangleGeneral.Local.Proofs.Deformations
import Canon.TangleGeneral.Local.Proofs.Faces

/-!
# Classes of members reached by motions

Let each upright family with beads in a larger class of members move into a smaller one, staying
in the larger class, and in the smaller one where it already is.  Then at one index the
families in the smaller class include in those in the larger one by a weak equivalence.

## Main definitions

* `HigherFusion.Bead.memberLevel S c R`: the simplices of families with members in a class.

## Main results

* `HigherFusion.Bead.isWeakEquivalence_memberLevel_homOfLE`.
-/

open CategoryTheory Simplicial Opposite Set
open TangleGeneral.Continuous TangleGeneral.Excision
open scoped unitInterval

noncomputable section

namespace HigherFusion.Bead

variable (S : Type) [TopologicalSpace S] (c : ℕ) {K : Fin (2 + 1) → ℕ}

/-- The simplices of upright families whose members lie in a class. -/
def memberLevel (R : TangMember (beadPlane S) K → Prop) :
    ((uprightBeadModel S c).level K).Subcomplex where
  obj _ := {v | ∀ a, R (v.1 a)}
  map _ _ hv _ := hv _

variable {S c}

/-- A smaller class gives fewer simplices. -/
theorem memberLevel_mono {R R' : TangMember (beadPlane S) K → Prop} (h : ∀ μ, R μ → R' μ) :
    memberLevel S c R ≤ memberLevel S c R' :=
  fun _ _ hv a ↦ h _ (hv a)

/-- The simplices of families with members in a class form a Kan complex. -/
theorem kanComplex_memberLevel (R : TangMember (beadPlane S) K → Prop) :
    SSet.KanComplex (memberLevel S c R : SSet.{0}) :=
  have : SSet.KanComplex ((uprightBeadModel S c).level K) :=
    kanComplex_of_glueFamilies (gluesFamilies_uprightBeadModel S c) K
  ((uprightBeadModel S c).pullbacks K).kanComplex_of_pointwise _ fun _ ↦
    ⟨fun h s _ ↦ h s, fun h a ↦ h a (stdSimplex.vertex 0)⟩

/-- **A class of members into which the families in a larger class move relative to it gives a
weakly equivalent space at each index.** -/
theorem isWeakEquivalence_memberLevel_homOfLE {R R' : TangMember (beadPlane S) K → Prop}
    (hle : ∀ μ, R μ → R' μ)
    (hmove : ∀ {l : ℕ} (v : Canon.TopologicalSimplex l → TangMember (beadPlane S) K),
      IsBeadFamily c v → (∀ a, R' (v a)) →
      ∃ Φ : I × Canon.TopologicalSimplex l → TangMember (beadPlane S) K,
        IsBeadFamily c Φ ∧ (∀ a, IsUprightAtBeads c (Φ a)) ∧ (∀ a, R' (Φ a)) ∧
        (∀ a, Φ ((0 : I), a) = v a) ∧ (∀ a, R (Φ ((1 : I), a))) ∧
        ∀ r a, R (v a) → R (Φ (r, a))) :
    HigherCat.IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (memberLevel_mono (S := S) (c := c) hle)) := by
  classical
  let T := memberLevel S c R'
  let A : (T : SSet.{0}).Subcomplex :=
    { obj := fun _ ↦ {x | ∀ a, R (x.1.1 a)}
      map := fun _ _ hx _ ↦ hx _ }
  let P : TangleGeneral.Local.Pullbacks (T : SSet.{0}) :=
    { pull := fun u x ↦ ⟨((uprightBeadModel S c).pullbacks K).pull u x.1, fun a ↦ x.2 (u a)⟩
      pull_map := fun _ _ ↦ rfl
      pull_pull := fun _ _ _ ↦ rfl }
  have : SSet.KanComplex (T : SSet.{0}) := kanComplex_memberLevel R'
  have : SSet.KanComplex (A : SSet.{0}) := P.kanComplex_of_pointwise A fun _ ↦
    ⟨fun h s _ ↦ h s, fun h a ↦ h a (stdSimplex.vertex 0)⟩
  have hA : Canon.IsWeakEquivalence A.ι := by
    refine P.isWeakEquivalence_ι_of_deformations A fun {l} x hx ↦ ?_
    obtain ⟨Φ, hΦ, hup, hR', h₀, h₁, hfix⟩ := hmove x.1.1 x.1.2.1 x.2
    have hbd : ∀ a : Canon.TopologicalSimplex l, (∃ j, a.1 j = 0) → R (x.1.1 a) :=
      fun a ⟨j, hj⟩ ↦ by
        cases l with
        | zero =>
          have h₁ := a.2.2
          rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 j] at h₁
          exact absurd (hj.symm.trans h₁) zero_ne_one
        | succ l =>
          obtain ⟨u, rfl⟩ := Canon.TopologicalSimplex.exists_map_δ_eq j a hj
          exact hx (SimplexCategory.δ j) (fun hsur ↦ by
            obtain ⟨i, hi⟩ := hsur j
            exact Fin.succAbove_ne j i hi) u
    refine ⟨fun w ↦ ⟨⟨Φ ∘ w, (uprightBeadModel S c).isFamily_comp ⟨hΦ, hup⟩ w⟩,
      fun a ↦ hR' (w a)⟩, fun _ _ ↦ rfl,
      fun u ↦ Subtype.ext (Subtype.ext (funext fun a ↦ h₀ (u a))),
      fun {a} w hw b ↦ ?_⟩
    change R (Φ (w b))
    rcases hw b with h | h
    · rw [show w b = ((1 : I), (w b).2) from Prod.ext h rfl]
      exact h₁ _
    · exact hfix (w b).1 (w b).2 (hbd _ h)
  let e : (memberLevel S c R : SSet.{0}) ≅ (A : SSet.{0}) :=
    { hom := { app := fun _ ↦ ↾fun x ↦ ⟨⟨x.1, memberLevel_mono hle _ x.2⟩, x.2⟩
               naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun _ ↦ ↾fun x ↦ ⟨x.1.1, x.2⟩
               naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have := e.isIso_hom
  exact (HigherCat.isWeakEquivalence_of_isIso e.hom).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff A.ι).1 hA)

end HigherFusion.Bead

end
