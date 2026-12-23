import Canon.AlgebraicTopology.TQFT.TCFT.ModuliSpace
import Canon.Lemmas.ComplementaryLemmas.BorderedDisc.Carrier

/-!
# Discs with marked boundary points

The closed disc with `r` different marked points on its boundary circle is a marked surface of
genus zero with one hole.  It is stable if and only if there are at least three marked points.

## Main definitions

* `ComplementaryLemmas.BorderedDisc.marked`: the disc with marked points.

## Main results

* `ComplementaryLemmas.BorderedDisc.isStable_marked_iff`: it is stable from three marked points on.
* `ComplementaryLemmas.BorderedDisc.isBuiltFromDiscs_marked`: it is built from discs.
-/

open Set Topology OnePoint
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace ComplementaryLemmas.BorderedDisc

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- Without nodes nothing is glued: the quotient by the smoothing relation is the surface. -/
def quotHomeomorph {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}
    (c : BoundaryCoordinates X n) (node : Fin 0 → (Fin n × Circle) × (Fin n × Circle)) (ε : ℝ) :
    Quot (c.SmoothingRel node ε) ≃ₜ c.surface where
  toFun := Quot.lift id fun _ _ ⟨j, _⟩ => j.elim0
  invFun := Quot.mk _
  left_inv := by rintro ⟨x⟩; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk

/-- The closed disc with the boundary points `m` marked. -/
def marked {r : ℕ} (m : Fin r → Circle) (hm : Function.Injective m) :
    MarkedBorderedSurface 0 1 r 0 where
  carrier := OnePoint ℂ
  holes := 1
  coords := DiscSurface.coords
  nodes := 0
  node := Fin.elim0
  boundaryMark i := (0, m i)
  interiorMark := Fin.elim0
  injective_special := by
    rintro (i | ⟨k, -⟩) (j | ⟨k, -⟩) h
    · rw [hm (congrArg Prod.snd h)]
    all_goals exact k.elim0
  injective_interiorMark i := i.elim0
  interiorMark_not_mem i := i.elim0
  smoothing := .of_forall fun ε => by
    obtain ⟨B, hg, hh, ⟨e⟩⟩ := exists_borderedSurface_disc
    exact ⟨B, hg, hh, ⟨(quotHomeomorph _ _ ε).trans e⟩⟩

/-- The sphere is one component. -/
theorem connectedComponent_eq (x : OnePoint ℂ) : connectedComponent x = univ :=
  PreconnectedSpace.connectedComponent_eq_univ x

/-- The component of a point of the sphere is a sphere. -/
def componentHomeomorph (x : OnePoint ℂ) : connectedComponent x ≃ₜ OnePoint ℂ :=
  (Homeomorph.setCongr (connectedComponent_eq x)).trans (Homeomorph.Set.univ _)

/-- Every point lies in the component of any other. -/
theorem card_mem_connectedComponent {ι : Type*} (p : ι → OnePoint ℂ) (x : OnePoint ℂ) :
    Nat.card {i // p i ∈ connectedComponent x} = Nat.card ι :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun i => by rw [connectedComponent_eq]; exact mem_univ _)

variable {r : ℕ} {m : Fin r → Circle} {hm : Function.Injective m}

/-- A disc with `r` boundary special points is stable from three points on. -/
theorem isStableType_iff {g h b s : ℕ} (hg : g = 0) (hh : h = 1) (hb : b = r) (hs : s = 0) :
    MarkedBorderedSurface.IsStableType g h b s ↔ 3 ≤ r := by
  subst hg hh hb hs
  rw [MarkedBorderedSurface.IsStableType]
  omega

/-- **Stable discs.** A disc with `r` marked boundary points is stable if and only if `r` is at
least three. -/
theorem isStable_marked_iff : (marked m hm).IsStable ↔ 3 ≤ r := by
  have h (x : OnePoint ℂ) := isStableType_iff (r := r)
    (genus_eq_zero_of_homeomorph (componentHomeomorph x))
    ((card_mem_connectedComponent (marked m hm).coords.point x).trans (Nat.card_fin 1))
    ((card_mem_connectedComponent (fun p => (marked m hm).coords.point
      (nodalSpecialPoints (marked m hm).boundaryMark (marked m hm).node p).1) x).trans
        ((Nat.card_congr (Equiv.sumEmpty (Fin r) (Fin 0 × Bool))).trans (Nat.card_fin r)))
    ((card_mem_connectedComponent (marked m hm).interiorMark x).trans (Nat.card_fin 0))
  exact ⟨fun hs => (h ∞).1 (hs (∞ : OnePoint ℂ)), fun hr x => (h x).2 hr⟩

/-- A disc with marked boundary points is built from discs. -/
theorem isBuiltFromDiscs_marked : (marked m hm).IsBuiltFromDiscs := fun x =>
  ⟨hasGenus_zero_of_homeomorph (componentHomeomorph x),
    (card_mem_connectedComponent (marked m hm).coords.point x).trans (Nat.card_fin 1),
    ((card_mem_connectedComponent (marked m hm).interiorMark x).trans (Nat.card_fin 0)).le.trans
      zero_le_one⟩

end ComplementaryLemmas.BorderedDisc
