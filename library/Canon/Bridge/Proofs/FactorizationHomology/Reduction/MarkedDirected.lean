/-
Small unions of marked discs around the marked points.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTuples

/-!
# Unions of marked discs are directed downwards

Small squares around the marked points form a union of marked discs inside any two.

* `FactorizationHomology.Bridge.exists_markedDiscs_le`.
-/

universe u w

open CategoryTheory Set TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

open Surface

variable {X : CoveredSurface.{u}} {M₀ : Type w} [TopologicalSpace M₀]
  {e : X.marked.surface ≃ₜ M₀}

/-- A marked plane inside a union of marked discs, at a mark that is the origin of a plane of
the cover. -/
theorem exists_markedPlaneHom {D : MarkedPointSurface.{u}} (c : MarkedCover D) (a : Fin c.cover.card)
    (ha : Hom.toContinuousMap (c.cover.emb a) (ModelDisk.ofPlane 0) ∈ D.marks) :
    ∃ g : MarkedPointSurface.markedPlane ⟶ D, g.1 = c.cover.emb a :=
  ⟨⟨c.cover.emb a, fun p => ⟨fun hp => Finset.mem_singleton.2 (c.eq_origin a p hp),
    fun hp => (Finset.mem_singleton.1 hp).symm ▸ ha⟩⟩, rfl⟩

theorem isDiskUnion_markedPlane : MarkedPointSurface.markedPlane.{u}.IsDiskUnion :=
  ⟨1, fun _ => MarkedPointSurface.markedPlane, fun _ => 𝟙 _, fun _ => Or.inr rfl,
    fun a b h => absurd (Subsingleton.elim a b) h,
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨0, x, rfl⟩⟩

/-- Two unions of marked discs contain a common smaller one. -/
theorem exists_markedDiscs_le (U U' : MarkedDiscs e) : ∃ V : MarkedDiscs e, V ≤ U ∧ V ≤ U' := by
  classical
  let D := restrictMarked X (pullOpens e U.1)
  let ι : D.marked ⟶ X.marked := restrictMarkedHom X (pullOpens e U.1)
  obtain ⟨c⟩ := nonempty_markedCover U.2.2
  let A := {a : Fin c.cover.card //
    Hom.toContinuousMap (c.cover.emb a) (ModelDisk.ofPlane 0) ∈ D.marked.marks}
  let O : Set D.marked.surface := Hom.toContinuousMap ι.1 ⁻¹' (pullOpens e U'.1) ∪
    ⋃ a : {a : Fin c.cover.card //
      Hom.toContinuousMap (c.cover.emb a) (ModelDisk.ofPlane 0) ∉ D.marked.marks},
      range (Hom.toContinuousMap (c.cover.emb a.1))
  have hO : IsOpen O := ((pullOpens e U'.1).isOpen.preimage
    (Hom.toContinuousMap ι.1).continuous).union
      (isOpen_iUnion fun a => (Hom.isOpenEmbedding (c.cover.emb a.1)).isOpen_range)
  have h0 : c.cover.squares 0 ⊆ O := by
    intro x hx
    obtain ⟨a, p, rfl⟩ := c.cover.exists_eq x
    have hp : ModelDisk.toPlane p = 0 :=
      PiLp.ext fun i => abs_nonpos_iff.1 (c.cover.mem_squares.1 hx i)
    have hp' : p = ModelDisk.ofPlane 0 :=
      (ModelDisk.ofPlane_toPlane p).symm.trans (congrArg ModelDisk.ofPlane hp)
    by_cases ha : Hom.toContinuousMap (c.cover.emb a) (ModelDisk.ofPlane 0) ∈ D.marked.marks
    · refine Or.inl ?_
      have hq : Hom.toContinuousMap ι.1 (Hom.toContinuousMap (c.cover.emb a) p) ∈
          X.marked.marks := (ι.2 _).2 (hp' ▸ ha)
      exact U'.2.1 _ hq
    · exact Or.inr (mem_iUnion.2 ⟨⟨a, ha⟩, p, rfl⟩)
  obtain ⟨ρ, hρ, hsub⟩ := c.cover.exists_squares_subset hO h0
  have hπ := Real.pi_div_two_pos
  have hr : 0 < ρ / (Real.pi / 2) := div_pos hρ hπ
  choose j hj using fun a : A => exists_markedPlaneHom c a.1 a.2
  let s : D ⟶ D := MarkedCover.shrinkHom (X := D) c hr
  let g (a : A) : MarkedPointSurface.markedPlane ⟶ X.marked := j a ≫ s.1 ≫ ι
  have hval : ∀ (a : A) p, Hom.toContinuousMap (g a).1 p =
      Hom.toContinuousMap ι.1 (Hom.toContinuousMap s.1.1
        (Hom.toContinuousMap (c.cover.emb a.1) p)) := fun a p => by
    rw [← hj a]
    rfl
  have hsq : ∀ (a : A) p, Hom.toContinuousMap s.1.1 (Hom.toContinuousMap (c.cover.emb a.1) p) ∈
      range (Hom.toContinuousMap (c.cover.emb a.1)) ∩ O := fun a p => by
    refine ⟨⟨_, (c.cover.isotopy_apply hr a.1 1 p).symm⟩, hsub ?_⟩
    have := c.cover.range_shrinkHom_subset hr ⟨Hom.toContinuousMap (c.cover.emb a.1) p, rfl⟩
    rwa [div_mul_cancel₀ _ hπ.ne'] at this
  have hdisj : Pairwise fun a a' : A =>
      Disjoint (range (Hom.toContinuousMap (g a).1)) (range (Hom.toContinuousMap (g a').1)) :=
    fun a a' hne => disjoint_left.2 <| by
      rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
      rw [hval, hval] at hp'
      obtain ⟨y, hy⟩ := (hsq a p).1
      obtain ⟨y', hy'⟩ := (hsq a' p').1
      have e' := Hom.injective ι.1 hp'
      rw [← hy, ← hy'] at e'
      exact hne (Subtype.ext (c.cover.eq_of_eq e'.symm).1)
  let W : Opens X.marked.surface := ⟨⋃ a : A, range (Hom.toContinuousMap (g a).1),
    isOpen_iUnion fun a => (Hom.isOpenEmbedding (g a).1).isOpen_range⟩
  have hW : ∀ q ∈ X.marked.marks, q ∈ W := fun q hq => by
    let x : D.marked.surface := ⟨q, U.2.1 q hq⟩
    have hx : x ∈ D.marked.marks := (ι.2 x).1 hq
    obtain ⟨a, p, hp⟩ := c.cover.exists_eq x
    have hp₀ : p = ModelDisk.ofPlane 0 := c.eq_origin a p (hp.symm ▸ hx)
    refine mem_iUnion.2 ⟨⟨a, hp₀ ▸ hp.symm ▸ hx⟩, p, (hval _ p).trans ?_⟩
    have hfix : Hom.toContinuousMap s.1.1 x = x :=
      MarkedCover.isotopy_eq_self (X := D) c hr 1 hx
    exact congrArg (Hom.toContinuousMap ι.1)
      ((congrArg (Hom.toContinuousMap s.1.1) hp).trans hfix)
  have hpull : pullOpens e ⟨e '' W, e.isOpenMap _ W.isOpen⟩ = W :=
    Opens.ext (e.injective.preimage_image _)
  refine ⟨⟨⟨e '' W, e.isOpenMap _ W.isOpen⟩, ?_⟩, ?_, ?_⟩
  · rw [hpull]
    exact ⟨hW, isDiskUnion_restrictMarked_iUnion (Y := X) (fun _ => isDiskUnion_markedPlane) g
      hdisj W rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, p, rfl⟩ := mem_iUnion.1 hy
    rw [hval]
    exact (Hom.toContinuousMap s.1.1 (Hom.toContinuousMap (c.cover.emb a.1) p)).2
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, p, rfl⟩ := mem_iUnion.1 hy
    rw [hval]
    obtain ⟨⟨y, hy⟩, h | h⟩ := hsq a p
    · exact h
    · obtain ⟨⟨b, hb⟩, z, hz⟩ := mem_iUnion.1 h
      rw [← hy] at hz
      exact absurd a.2 ((c.cover.eq_of_eq hz).1 ▸ hb)

end FactorizationHomology.Bridge

end
