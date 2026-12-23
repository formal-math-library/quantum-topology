import Canon.HigherCat.CoherentNat.Witnesses.Invariance
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Coherent transformations into products

A coherent transformation into a product of two diagrams is a pair of coherent transformations,
also up to homotopy: two of them are homotopic as soon as both components are.

## Main results

* `FurtherTheory.GappedBoundary.pairNat`: the pairing of two coherent transformations.
* `FurtherTheory.GappedBoundary.π₀_eq_of_components`: homotopy is checked on components.
* `FurtherTheory.GappedBoundary.bijective_pair_of_lift`: pairs lift uniquely along a levelwise
  weak equivalence to a product.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat

universe u

noncomputable section

namespace FurtherTheory.GappedBoundary

variable {D : Type} [SmallCategory D] {S A B P : D ⥤ SSet.{u}}

/-- The pairing of two coherent transformations with the same source. -/
def pairNat {q : SimplexCategoryᵒᵖ} (a : (coherentNat S A).obj q) (b : (coherentNat S B).obj q) :
    (coherentNat S (A ⊗ B)).obj q :=
  ⟨fun n σ => lift (a.1 n σ) (b.1 n σ), fun k n θ σ => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact a.2 k n θ σ
    · exact b.2 k n θ σ⟩

/-- The first component of a pairing. -/
theorem postcomp_fst_pairNat {q : SimplexCategoryᵒᵖ} (a : (coherentNat S A).obj q)
    (b : (coherentNat S B).obj q) :
    (coherentNat.postcomp S (fst A B)).app q (pairNat a b) = a :=
  Subtype.ext (funext fun _ => funext fun _ => lift_fst _ _)

/-- The second component of a pairing. -/
theorem postcomp_snd_pairNat {q : SimplexCategoryᵒᵖ} (a : (coherentNat S A).obj q)
    (b : (coherentNat S B).obj q) :
    (coherentNat.postcomp S (snd A B)).app q (pairNat a b) = b :=
  Subtype.ext (funext fun _ => funext fun _ => lift_snd _ _)

/-- A coherent transformation into a product is the pairing of its components. -/
theorem pairNat_components {q : SimplexCategoryᵒᵖ} (φ : (coherentNat S (A ⊗ B)).obj q) :
    pairNat ((coherentNat.postcomp S (fst A B)).app q φ)
      ((coherentNat.postcomp S (snd A B)).app q φ) = φ :=
  Subtype.ext (funext fun _ => funext fun _ =>
    CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _))

/-- Transformations into a product of diagrams of Kan complexes are homotopic when their
components are. -/
theorem π₀_eq_of_components (kA : ∀ d, SSet.KanComplex (A.obj d))
    (kB : ∀ d, SSet.KanComplex (B.obj d)) {φ ψ : coherentNat S (A ⊗ B) _⦋0⦌}
    (h₁ : SSet.π₀.mk ((coherentNat.postcomp S (fst A B)).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((coherentNat.postcomp S (fst A B)).app (op ⦋0⦌) ψ))
    (h₂ : SSet.π₀.mk ((coherentNat.postcomp S (snd A B)).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((coherentNat.postcomp S (snd A B)).app (op ⦋0⦌) ψ)) :
    SSet.π₀.mk φ = SSet.π₀.mk ψ := by
  have := coherentNat.kanComplex_of_kanComplex (F := S) kA
  have := coherentNat.kanComplex_of_kanComplex (F := S) kB
  obtain ⟨e₁⟩ := nonempty_edge_of_π₀_mk_eq _ h₁
  obtain ⟨e₂⟩ := nonempty_edge_of_π₀_mk_eq _ h₂
  refine SSet.π₀.sound (SSet.Edge.mk (pairNat e₁.edge e₂.edge) ?_ ?_)
  · refine Eq.trans ?_ ((congrArg₂ pairNat e₁.src_eq e₂.src_eq).trans (pairNat_components φ))
    exact Subtype.ext (funext fun _ => funext fun _ => comp_lift _ _ _)
  · refine Eq.trans ?_ ((congrArg₂ pairNat e₁.tgt_eq e₂.tgt_eq).trans (pairNat_components ψ))
    exact Subtype.ext (funext fun _ => funext fun _ => comp_lift _ _ _)

/-- Along a levelwise weak equivalence `q` to a product, every pair of coherent transformations
lifts, uniquely up to homotopy. -/
theorem bijective_pair_of_lift (q : P ⟶ A ⊗ B) (hq : ∀ d, IsWeakEquivalence (q.app d))
    (kP : ∀ d, SSet.KanComplex (P.obj d)) (kA : ∀ d, SSet.KanComplex (A.obj d))
    (kB : ∀ d, SSet.KanComplex (B.obj d)) (a : coherentNat S A _⦋0⦌) (b : coherentNat S B _⦋0⦌) :
    (∃ l : coherentNat S P _⦋0⦌,
      SSet.π₀.mk ((coherentNat.postcomp S (q ≫ fst A B)).app (op ⦋0⦌) l) = SSet.π₀.mk a ∧
      SSet.π₀.mk ((coherentNat.postcomp S (q ≫ snd A B)).app (op ⦋0⦌) l) = SSet.π₀.mk b) ∧
    ∀ l l' : coherentNat S P _⦋0⦌,
      SSet.π₀.mk ((coherentNat.postcomp S (q ≫ fst A B)).app (op ⦋0⦌) l) =
        SSet.π₀.mk ((coherentNat.postcomp S (q ≫ fst A B)).app (op ⦋0⦌) l') →
      SSet.π₀.mk ((coherentNat.postcomp S (q ≫ snd A B)).app (op ⦋0⦌) l) =
        SSet.π₀.mk ((coherentNat.postcomp S (q ≫ snd A B)).app (op ⦋0⦌) l') →
      SSet.π₀.mk l = SSet.π₀.mk l' := by
  have kAB : ∀ d, SSet.KanComplex ((A ⊗ B).obj d) := fun d => by
    have := kA d
    have := kB d
    exact kanComplex_tensor (A.obj d) (B.obj d)
  have hb := (coherentNat.isWeakEquivalence_postcomp_of_levelwise S hq kP kAB).bijective_mapπ₀
  refine ⟨?_, fun l l' h₁ h₂ => hb.1 ?_⟩
  · obtain ⟨c, hc⟩ := hb.2 (SSet.π₀.mk (pairNat a b))
    obtain ⟨l, rfl⟩ := c.mk_surjective
    refine ⟨l, ?_, ?_⟩
    · rw [coherentNat.postcomp_comp]
      refine (congrArg (SSet.mapπ₀ (coherentNat.postcomp S (fst A B))) hc).trans ?_
      exact congrArg SSet.π₀.mk (postcomp_fst_pairNat a b)
    · rw [coherentNat.postcomp_comp]
      refine (congrArg (SSet.mapπ₀ (coherentNat.postcomp S (snd A B))) hc).trans ?_
      exact congrArg SSet.π₀.mk (postcomp_snd_pairNat a b)
  · rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    rw [coherentNat.postcomp_comp] at h₁ h₂
    exact π₀_eq_of_components kA kB h₁ h₂

end FurtherTheory.GappedBoundary
