/-
Tests for matchings of path classes.
-/
import Canon.Export.Waldhausen.PathClassMatching
import Canon.Lemmas.Topology.CircleClass
import Mathlib.Topology.UnitInterval

/-!
# Tests for matchings of path classes

Properties: a homeomorphism of pairs gives a matching, which it realises; it realises no other;
constant and reversed classes correspond; at a point a matching is an isomorphism of fundamental
groups; on the whole space a matching is the induced map.

Examples and non-examples: the flip of the thickened torus gives a matching along the exchange of
its two boundary tori; on the circle with one base point the inversion of loops is a matching,
realised by `z ↦ z⁻¹` and not by the identity; no matching joins two points of one component to
two points of different components, in either direction.
-/

namespace Export

open Path.Homotopic (Quotient)
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
  {h : A ≃ₜ B}

/-- Property: a homeomorphism of pairs realises some matching along its restriction. -/
theorem PathClassMatching.exists_isRealisedBy (H : X ≃ₜ Y) (hH : ∀ p : A, H p = (h p : Y)) :
    ∃ Θ : PathClassMatching h, Θ.IsRealisedBy H := by
  let e : ∀ p q : A, Quotient (p : X) q ≃ Quotient (h p : Y) (h q) := fun p q =>
    { toFun := fun γ => (γ.map (H : C(X, Y))).cast (hH p).symm (hH q).symm
      invFun := fun δ => (δ.map (H.symm : C(Y, X))).cast (by simp [← hH]) (by simp [← hH])
      left_inv := fun γ => by
        induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
        exact congrArg Path.Homotopic.Quotient.mk
          (Path.ext (funext fun t => H.symm_apply_apply (a t)))
      right_inv := fun δ => by
        induction δ using Path.Homotopic.Quotient.ind with | mk a => ?_
        exact congrArg Path.Homotopic.Quotient.mk
          (Path.ext (funext fun t => H.apply_symm_apply (a t))) }
  refine ⟨⟨e, fun p q r γ δ => ?_, fun p q α => ?_⟩, hH, fun p q γ => rfl⟩
  · induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
    induction δ using Path.Homotopic.Quotient.ind with | mk c => ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    show H (a.trans c t) = _
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  · induction α using Path.Homotopic.Quotient.ind with | mk a => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hH (a t)))

/-- Property: a homeomorphism realises at most one matching. -/
theorem PathClassMatching.eq_of_isRealisedBy {Θ Θ' : PathClassMatching h} {H : X ≃ₜ Y}
    (hΘ : Θ.IsRealisedBy H) (hΘ' : Θ'.IsRealisedBy H) : Θ = Θ' := by
  obtain ⟨_, e⟩ := hΘ
  obtain ⟨_, e'⟩ := hΘ'
  exact PathClassMatching.ext (funext₂ fun p q => Equiv.ext fun γ => (e p q γ).trans (e' p q γ).symm)

/-- Property: constant classes correspond. -/
theorem PathClassMatching.map_refl (Θ : PathClassMatching h) (p : A) :
    Θ.toEquiv p p (.refl (p : X)) = .refl (h p : Y) := by
  refine (congrArg (Θ.toEquiv p p) ?_).trans ((Θ.map_subspace p p (.refl p)).trans ?_) <;>
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl))

/-- Property: reversed classes correspond. -/
theorem PathClassMatching.map_symm (Θ : PathClassMatching h) {p q : A}
    (γ : Quotient (p : X) q) : Θ.toEquiv q p γ.symm = (Θ.toEquiv p q γ).symm := by
  have e := (Θ.map_trans p q p γ γ.symm).symm
  rw [Path.Homotopic.Quotient.trans_symm, Θ.map_refl] at e
  have := congrArg (fun r => (Θ.toEquiv p q γ).symm.trans r) e
  simpa [← Path.Homotopic.Quotient.trans_assoc] using this

/-- Property: at each point a matching is an isomorphism of fundamental groups. -/
theorem PathClassMatching.exists_mulEquiv (Θ : PathClassMatching h) (p : A) :
    ∃ φ : FundamentalGroup X (p : X) ≃* FundamentalGroup Y (h p : Y),
      ∀ g, φ g = Θ.toEquiv p p g :=
  ⟨{ Θ.toEquiv p p with map_mul' := fun a b => Θ.map_trans p p p b a }, fun _ => rfl⟩

/-- Property: when the subspace is the whole space, a matching is the map induced by `h`. -/
theorem PathClassMatching.toEquiv_univ {h : (Set.univ : Set X) ≃ₜ B}
    (Θ : PathClassMatching h) (p q : (Set.univ : Set X)) (a : Path (p : X) q) :
    Θ.toEquiv p q (.mk a) = .mk
      { toFun := fun t => (h ⟨a t, trivial⟩ : Y)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp } := by
  let a' : Path p q :=
    { toFun := fun t => ⟨a t, trivial⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext a.source
      target' := Subtype.ext a.target }
  refine (congrArg (Θ.toEquiv p q) ?_).trans ((Θ.map_subspace p q (.mk a')).trans ?_) <;>
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl))

/-- Example: on the thickened torus the flip of the interval gives a matching of the path classes
between boundary points, along the exchange of the two boundary tori. -/
theorem exists_pathClassMatching_thickenedTorus :
    ∃ (h : {x : (Circle × Circle) × I | x.2 = 0 ∨ x.2 = 1} ≃ₜ
        {x : (Circle × Circle) × I | x.2 = 0 ∨ x.2 = 1})
      (Θ : PathClassMatching h),
      (∀ p, (h p : (Circle × Circle) × I) = (p.1.1, σ p.1.2)) ∧
      Θ.IsRealisedBy ((Homeomorph.refl (Circle × Circle)).prodCongr unitInterval.symmHomeomorph) := by
  let H : (Circle × Circle) × I ≃ₜ (Circle × Circle) × I :=
    (Homeomorph.refl (Circle × Circle)).prodCongr unitInterval.symmHomeomorph
  have hm : ∀ x : (Circle × Circle) × I, (x.2 = 0 ∨ x.2 = 1) ↔
      ((H x).2 = 0 ∨ (H x).2 = 1) := fun x => by
    show _ ↔ (σ x.2 = 0 ∨ σ x.2 = 1)
    rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one]
    exact or_comm
  let h := H.subtype (q := fun x => x.2 = 0 ∨ x.2 = 1) hm
  obtain ⟨Θ, hΘ⟩ := PathClassMatching.exists_isRealisedBy (h := h) H fun _ => rfl
  exact ⟨h, Θ, fun _ => rfl, hΘ⟩

/-- Example: on the circle with the base point `1` the inversion of loops is a matching. It is
realised by `z ↦ z⁻¹` and not by the identity, although both maps fix the base point. -/
theorem exists_pathClassMatching_circle :
    ∃ Θ : PathClassMatching (Homeomorph.refl ({1} : Set Circle)),
      Θ.IsRealisedBy (Homeomorph.inv Circle) ∧ ¬ Θ.IsRealisedBy (Homeomorph.refl Circle) := by
  have hH : ∀ p : ({1} : Set Circle), Homeomorph.inv Circle p =
      (Homeomorph.refl ({1} : Set Circle) p : Circle) := fun p => by
    have hp : (p : Circle) = 1 := p.2
    simp [hp]
  obtain ⟨Θ, hΘ⟩ := PathClassMatching.exists_isRealisedBy (Homeomorph.inv Circle) hH
  refine ⟨Θ, hΘ, fun hid => ?_⟩
  obtain ⟨h₁, e⟩ := hΘ
  obtain ⟨h₂, e'⟩ := hid
  have key : ∀ (f : C(Circle, Circle)) {y : Circle} (hf : f 1 = y) (g : FundamentalGroup Circle 1),
      Circle.fundamentalGroupEquiv y (FundamentalGroup.mapOfEq f hf g) =
        Circle.fundamentalGroupEquiv (f 1) (FundamentalGroup.map f 1 g) := by
    rintro f y rfl g
    simp [FundamentalGroup.mapOfEq]
  let g := (Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1)
  let p : ({1} : Set Circle) := ⟨1, rfl⟩
  have heq : FundamentalGroup.mapOfEq (Homeomorph.inv Circle : C(Circle, Circle)) (h₁ p) g =
      FundamentalGroup.mapOfEq (Homeomorph.refl Circle : C(Circle, Circle)) (h₂ p) g := by
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    exact (e p p g).symm.trans (e' p p g)
  have := congrArg (Circle.fundamentalGroupEquiv ((Homeomorph.refl ({1} : Set Circle) p : Circle)))
    heq
  rw [key, key] at this
  have hinv : (Homeomorph.inv Circle : C(Circle, Circle)) = (ContinuousMap.id Circle)⁻¹ := by
    ext z; rfl
  rw [hinv, Circle.fundamentalGroupEquiv_map_inv'] at this
  have hid : (Homeomorph.refl Circle : C(Circle, Circle)) = ContinuousMap.id Circle := rfl
  rw [hid] at this
  have hg : Circle.fundamentalGroupEquiv ((ContinuousMap.id Circle) 1)
      (FundamentalGroup.map (ContinuousMap.id Circle) 1 g) = Multiplicative.ofAdd 1 := by
    refine (congrArg (Circle.fundamentalGroupEquiv 1) (?_ : FundamentalGroup.map (ContinuousMap.id Circle) 1 g = g)).trans ?_
    · induction g using Path.Homotopic.Quotient.ind with | mk a => ?_
      rfl
    exact (Circle.fundamentalGroupEquiv 1).apply_symm_apply _
  rw [hg] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)

/-- Non-example: the two ends of an interval are joined by a path and two points of a discrete
space are not, so no matching exists along a bijection of these pairs. -/
theorem isEmpty_pathClassMatching_interval_bool
    (h : ({0, 1} : Set I) ≃ₜ (Set.univ : Set Bool)) : IsEmpty (PathClassMatching h) := by
  refine ⟨fun Θ => ?_⟩
  have hne : (⟨0, .inl rfl⟩ : ({0, 1} : Set I)) ≠ ⟨1, .inr rfl⟩ := fun e =>
    zero_ne_one (congrArg Subtype.val e)
  obtain ⟨a⟩ : Nonempty (Path (0 : I) 1) := ⟨⟨ContinuousMap.id I, rfl, rfl⟩⟩
  obtain ⟨b, -⟩ := Path.Homotopic.Quotient.mk_surjective
    (Θ.toEquiv ⟨0, .inl rfl⟩ ⟨1, .inr rfl⟩ (.mk a))
  refine hne (h.injective (Subtype.ext ?_))
  have := PreconnectedSpace.constant inferInstance b.continuous (x := 0) (y := 1)
  simpa using this

/-- Non-example in the other direction: two points of a discrete space and the ends of an
interval. -/
theorem isEmpty_pathClassMatching_bool_interval
    (h : (Set.univ : Set Bool) ≃ₜ ({0, 1} : Set I)) : IsEmpty (PathClassMatching h) := by
  refine ⟨fun Θ => ?_⟩
  let p := h.symm ⟨0, .inl rfl⟩
  let q := h.symm ⟨1, .inr rfl⟩
  have hne : (p : Bool) ≠ q := fun e => zero_ne_one
    (congrArg Subtype.val (h.symm.injective (Subtype.ext e)))
  let c : Path (h p : I) (h q) :=
    { toFun := id
      continuous_toFun := continuous_id
      source' := by simp [p]
      target' := by simp [q] }
  obtain ⟨b, -⟩ := Path.Homotopic.Quotient.mk_surjective ((Θ.toEquiv p q).symm (.mk c))
  refine hne ?_
  have := PreconnectedSpace.constant inferInstance b.continuous (x := 0) (y := 1)
  simpa using this

end Export
