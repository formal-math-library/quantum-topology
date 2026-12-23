/-
Families of collections of little boxes prescribed on the faces of a cube.
-/
import Canon.Lemmas.BoxMap.Extension
import Mathlib.Topology.LocallyFinite

/-!
# Families of little boxes prescribed on the faces of a cube

In the inductive construction of a spatial refinement, the family of collections of little
boxes of a sequence of `d + 1` morphisms is known on the boundary of the cube `[0, 1]^d`: on
every face it is given by a continuous family coming from shorter sequences, and these
families agree where faces meet. This file extends such data over the cube.

## Main results

* `BoxMap.Config.exists_of_faces`: for `d < k` and finitely many labels, a relation between
  the points of the cube `[0, 1]^d` and collections of `k`-dimensional boxes that is
  single-valued, holds only over the boundary of the cube, and has a continuous section on
  every closed face, is satisfied by a continuous family on the whole cube.
-/

open Set

namespace BoxMap

namespace Config

/-- **Extension from the faces of a cube.** Let `R` relate points of the cube `[0, 1]^d` to
collections of `k`-dimensional little boxes with finitely many labels, where `d < k`. Assume
that `R` is single-valued, that it relates only points of the boundary of the cube, and that
on every closed face `{t | t j = 0}` and `{t | t j = 1}` a continuous family of collections
satisfies it. Then a continuous family on the whole cube satisfies `R` wherever `R` holds. -/
theorem exists_of_faces {d k : ℕ} (hd : d < k) {A X : Type*} [Finite A] (s : A → X)
    (R : (Fin d → unitInterval) → Config k s → Prop)
    (huniq : ∀ t e e', R t e → R t e' → e = e')
    (hT : ∀ t e, R t e → ∃ j, t j = 0 ∨ t j = 1)
    (φ : Fin d → Bool → (Fin d → unitInterval) → Config k s)
    (hφ : ∀ j b, Continuous (φ j b))
    (hφR : ∀ j b t, t j = (bif b then 1 else 0) → R t (φ j b t)) :
    ∃ G : C(Fin d → unitInterval, Config k s), ∀ t e, R t e → G t = e := by
  classical
  -- the boundary of the cube, as the union of the closed faces
  let face : Fin d × Bool → Set (Fin d → unitInterval) := fun jb =>
    {t | t jb.1 = (bif jb.2 then 1 else 0)}
  have hface : ∀ jb, IsClosed (face jb) := fun jb =>
    isClosed_eq (continuous_apply jb.1) continuous_const
  let T : Set (Fin d → unitInterval) := ⋃ jb, face jb
  have hTclosed : IsClosed T := isClosed_iUnion_of_finite hface
  have hmemT : ∀ t, (∃ j, t j = 0 ∨ t j = 1) → t ∈ T := by
    rintro t ⟨j, hj | hj⟩
    · exact mem_iUnion.2 ⟨(j, false), hj⟩
    · exact mem_iUnion.2 ⟨(j, true), hj⟩
  -- the family on the boundary
  have hex : ∀ t : T, ∃ e, R t.1 e := fun t => by
    obtain ⟨jb, hjb⟩ := mem_iUnion.1 t.2
    exact ⟨φ jb.1 jb.2 t.1, hφR jb.1 jb.2 t.1 hjb⟩
  let g : T → Config k s := fun t => (hex t).choose
  have hg : ∀ t : T, R t.1 (g t) := fun t => (hex t).choose_spec
  have hgface : ∀ (jb : Fin d × Bool) (t : T), t.1 ∈ face jb → g t = φ jb.1 jb.2 t.1 :=
    fun jb t ht => huniq t.1 _ _ (hg t) (hφR jb.1 jb.2 t.1 ht)
  have hgcont : Continuous g := by
    refine (locallyFinite_of_finite fun jb : Fin d × Bool =>
      ((↑) : T → Fin d → unitInterval) ⁻¹' face jb).continuous ?_ ?_ ?_
    · refine eq_univ_of_forall fun t => ?_
      obtain ⟨jb, hjb⟩ := mem_iUnion.1 t.2
      exact mem_iUnion.2 ⟨jb, hjb⟩
    · exact fun jb => (hface jb).preimage continuous_subtype_val
    · intro jb
      refine ((hφ jb.1 jb.2).comp continuous_subtype_val).continuousOn.congr fun t ht => ?_
      exact hgface jb t ht
  obtain ⟨G, hG⟩ := exists_extension hd s T hTclosed g hgcont
  refine ⟨G, fun t e hte => ?_⟩
  have ht : t ∈ T := hmemT t (hT t e hte)
  rw [hG ⟨t, ht⟩]
  exact huniq t _ _ (hg ⟨t, ht⟩) hte

end Config

end BoxMap
