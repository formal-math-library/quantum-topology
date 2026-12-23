import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Families
import Canon.Lemmas.SSet.EdgeExtension.Basic

/-!
# Extending families with cones from a boundary

## Main results

* `ComplementaryLemmas.InducedTuple.exists_extension`: families with cones on the product of the
  classifying space and a boundary extend to the product with the simplex if the last vertex is a
  relative product.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.InducedTuple

variable {G : Type u} [Group G] {O S : SSet.{u}} {q : O ⟶ S} {z : O _⦋0⦌}
  {c : cover G ⟶ slice (q.app _ z)}

/-- The cones of a vertex of the families make it a relative product. -/
def IsProduct {n : ℕ} (ε : Fin n ≃ G) (w : (families q z c) _⦋0⦌) : Prop :=
  IsDiscreteRelativeLimit q w.1.2.1 fun j => (w.1.2.2 (ε j)).1

/-- Families on the boundary of a simplex, equivariant for the group, extend to the simplex if the
last vertex is a relative product. -/
theorem exists_extension {P : nerve (SingleObj G) ⟶ S} (hP : c ≫ body _ = proj G ≫ P) {n : ℕ}
    (ε : Fin n ≃ G) {m : ℕ} (a : nerve (SingleObj G) ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ families q z c)
    (ha : a ≫ base q z c = fst _ _)
    (hlim : ∀ v, IsProduct ε (a.app _ (v, InfinityCat.boundaryVertex m (Fin.last (m + 1))))) :
    ∃ F : nerve (SingleObj G) ⊗ Δ[m + 1] ⟶ families q z c,
      nerve (SingleObj G) ◁ ∂Δ[m + 1].ι ≫ F = a ∧ F ≫ base q z c = fst _ _ := by
  let A : (nerve (SingleObj G) ⊗ Δ[m + 1] : SSet.{u}).Subcomplex := ∂Δ[m + 1].preimage (snd _ _)
  let r : (A : SSet.{u}) ⟶ nerve (SingleObj G) ⊗ (∂Δ[m + 1] : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (∂Δ[m + 1].fromPreimage (snd _ _))
  obtain ⟨F, hF, hF'⟩ := SSet.EdgeExtension.exists_lift_of_boundaries (A := A) (base q z c)
    (fun w => by
      change w.2 ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)
      rw [boundary_obj_eq_univ 0 (m + 1) (Nat.succ_pos m)]
      trivial)
    (r ≫ a) (fst _ _) (by rw [Category.assoc, ha, lift_fst]) fun k b _ hb a' ha' hv => by
      have hb' : Function.Surjective (stdSimplex.objEquiv b.2).toOrderHom := not_not.1 hb
      have hlast : (stdSimplex.objEquiv b.2).toOrderHom (Fin.last (k + 1)) = Fin.last (m + 1) := by
        obtain ⟨l, hl⟩ := hb' (Fin.last (m + 1))
        exact le_antisymm (Fin.le_last _)
          (hl.symm.le.trans ((stdSimplex.objEquiv b.2).toOrderHom.monotone (Fin.le_last l)))
      obtain ⟨τ, hτ, hτ'⟩ := exists_extension_boundary hP ε a' (b := b.1) ha' (by
        rw [hv (Fin.last (k + 1))]
        have h := hlim ((nerve (SingleObj G)).map
          (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))).op b.1)
        rw [show InfinityCat.boundaryVertex m (Fin.last (m + 1)) =
          (∂Δ[m + 1].fromPreimage (snd (nerve (SingleObj G)) _)).app _
            ⟨(nerve (SingleObj G) ⊗ Δ[m + 1]).map
              (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))).op b, _⟩ from
          Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => hlast.symm)] at h
        exact h)
      exact ⟨τ, hτ, hτ'⟩
  refine ⟨F, ?_, hF'⟩
  ext Δ x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hF Δ) ⟨(x.1, x.2.1), x.2.2⟩

end ComplementaryLemmas.InducedTuple
