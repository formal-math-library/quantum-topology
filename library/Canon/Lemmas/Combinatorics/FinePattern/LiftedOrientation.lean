/-
The lift of an orientation of a complex.
-/
import Canon.Lemmas.Combinatorics.FinePattern.LiftedComplex
import Canon.Lemmas.Combinatorics.FinePattern.LiftedSurfaceComplex
import Canon.Lemmas.Combinatorics.FinePattern.Orientation

/-!
# Orientations of lifted complexes

An orientation of the triangles of a complex gives one of the complex lifted along a cocycle,
invariant under the group: a lifted triangle is positive when the triangle below is.  It is
coherent when the orientation below is, and a boundary followed by positive triangles lifts to one.

## Main definitions and results

* `FinePattern.liftPositive`, `FinePattern.isOrientation_liftPositive`.
* `FinePattern.eq_of_liftPositive`: it is coherent.
* `FinePattern.exists_liftPositive_next`: the lifted boundary is followed by positive triangles.
-/

namespace FinePattern

variable {ι : Type} [DecidableEq ι] {π : Type} [Group π] [DecidableEq π] {K : Set (Finset ι)}
  {ω : ι → ι → π} {P : ι → ι → ι → Prop}

/-- A lifted triangle with its orientation from below. -/
def liftPositive (K : Set (Finset ι)) (ω : ι → ι → π) (P : ι → ι → ι → Prop) (u v w : π × ι) :
    Prop :=
  ({u, v, w} : Finset (π × ι)) ∈ liftFaces K ω ∧ P u.2 v.2 w.2

/-- **The lifted orientation is an orientation.** -/
theorem isOrientation_liftPositive (hP : IsOrientation K P) :
    IsOrientation (liftFaces K ω) (liftPositive K ω P) where
  mem := fun ⟨h, hp⟩ => by
    obtain ⟨h₁, h₂, h₃, -⟩ := hP.mem hp
    exact ⟨ne_of_apply_ne Prod.snd h₁, ne_of_apply_ne Prod.snd h₂, ne_of_apply_ne Prod.snd h₃, h⟩
  rotate := fun {a b c} ⟨h, hp⟩ => ⟨by
    rwa [show ({b, c, a} : Finset (π × ι)) = {a, b, c} by
      rw [Finset.pair_comm c a, Finset.insert_comm]], hP.rotate hp⟩
  not_swap := fun h h' => hP.not_swap h.2 h'.2
  total := fun {a b c} hab hac hbc h => by
    have hK : ({a.2, b.2, c.2} : Finset ι) ∈ K := by simpa using h.1
    refine (hP.total (fst_of_mem_liftFaces h (by simp) (by simp) hab).1
      (fst_of_mem_liftFaces h (by simp) (by simp) hac).1
      (fst_of_mem_liftFaces h (by simp) (by simp) hbc).1 hK).imp (fun hp => ⟨h, hp⟩)
      fun hp => ⟨?_, hp⟩
    rwa [Finset.insert_comm]

/-- The group keeps the lifted orientation. -/
theorem liftPositive_smul (g : π) {u v w : π × ι} (h : liftPositive K ω P u v w) :
    liftPositive K ω P ((Equiv.mulLeft g).prodCongr (Equiv.refl ι) u)
      ((Equiv.mulLeft g).prodCongr (Equiv.refl ι) v)
      ((Equiv.mulLeft g).prodCongr (Equiv.refl ι) w) :=
  ⟨by simpa [Finset.image_insert] using image_mem_liftFaces g h.1, h.2⟩

/-- **The lift of a coherent orientation is coherent.** -/
theorem eq_of_liftPositive (hP : IsOrientation K P)
    (hco : ∀ a b c d, P a b c → P a b d → c = d) {u v w w' : π × ι}
    (h : liftPositive K ω P u v w) (h' : liftPositive K ω P u v w') : w = w' := by
  have e : w.2 = w'.2 := hco _ _ _ _ h.2 h'.2
  have hne : ∀ {x : π × ι}, liftPositive K ω P u v x → u ≠ x := fun hx =>
    ne_of_apply_ne Prod.snd (hP.mem hx.2).2.1
  refine Prod.ext ?_ e
  rw [(fst_of_mem_liftFaces h.1 (by simp) (by simp) (hne h)).2,
    (fst_of_mem_liftFaces h'.1 (by simp) (by simp) (hne h')).2, e]

/-- **The lifted boundary is followed by positive triangles.** -/
theorem exists_liftPositive_next (hc : IsClosedComplex K) (hP : IsOrientation K P)
    (hω : IsCocycle K ω) {Pos : Type} {b : Pos → ι} {next : Equiv.Perm Pos}
    (hb : IsBoundary K b next) (hnext : ∀ y, ∃ c, P (b y) (b (next y)) c) (y : π × Pos) :
    ∃ c, liftPositive K ω P (y.1, b y.2) ((liftNext hb hω y).1, b (liftNext hb hω y).2) c := by
  obtain ⟨c, h⟩ := hnext y.2
  obtain ⟨h₁, h₂, h₃, hK⟩ := hP.mem h
  exact ⟨(y.1 * ω (b y.2) c, c), triangle_mem_liftFaces hω hc h₁ h₃ h₂ hK y.1, h⟩

end FinePattern
