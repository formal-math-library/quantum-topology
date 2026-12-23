import Canon.AlgebraicTopology.StableHomotopy.SuspensionSpectrum
import Canon.Lemmas.StableHomotopy.SphereSuspensionSpectrum

/-!
# Tests for suspension spectra and the sphere spectrum

The spaces of `Σ^∞ Z` are the smash products `S^n ∧ Z`: two points of `I^n × Z` have the same
class exactly when they are equal or both lie in `∂I^n × Z ∪ I^n × {z₀}`.  The zeroth space is `Z`
itself, the structure maps are the bijections `S¹ ∧ (S^n ∧ Z) → S^(n+1) ∧ Z`, and the suspension
spectrum of a point is trivial.  The spaces of the sphere spectrum are the two-point space and,
from the first one on, the round spheres; its group `π_0` is not trivial, it is not weakly
equivalent to the suspension spectrum of a point, and it corepresents `π_0` on the homotopy
category of spectra (Freed–Hopkins, Example 6.3, for `k = 0`).  The `n`-th space of the suspension
spectrum of the round `k`-sphere, `k ≥ 1`, is the round sphere of dimension `n + k`; its group
`π_k` is not trivial, and it corepresents `π_k` (Example 6.3, for `k ≥ 1`).
-/

namespace SequentialSpectrum

universe u

open CategoryTheory Set Metric
open scoped unitInterval Topology

section Spaces

variable {n : ℕ} {Z : Type u} [TopologicalSpace Z] {z₀ : Z}

omit [TopologicalSpace Z] in
/-- Two points of `I^n × Z` have the same class in `S^n ∧ Z` exactly when they are equal or both
lie in `∂I^n × Z ∪ I^n × {z₀}`. -/
theorem smashSphere_mk_eq_mk_iff {v v' : Fin n → I} {z z' : Z} :
    (SmashSphere.mk v z : SmashSphere n Z z₀) = SmashSphere.mk v' z' ↔
      (v = v' ∧ z = z') ∨ ((v ∈ Cube.boundary (Fin n) ∨ z = z₀) ∧
        (v' ∈ Cube.boundary (Fin n) ∨ z' = z₀)) := by
  constructor
  · intro h
    rcases Quotient.exact h with e | e
    · exact Or.inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    · exact Or.inr e
  · rintro (⟨rfl, rfl⟩ | e)
    · rfl
    · exact Quotient.sound (Or.inr e)

omit [TopologicalSpace Z] in
/-- Every point of `S^n ∧ Z` is the class of a point of `I^n × Z`. -/
theorem smashSphere_exists_mk_eq (x : SmashSphere n Z z₀) :
    ∃ (v : Fin n → I) (z : Z), SmashSphere.mk v z = x := by
  induction x using Quotient.inductionOn with
  | _ p => exact ⟨p.1, p.2, rfl⟩

/-- The topology of `S^n ∧ Z` is the quotient topology of `I^n × Z`. -/
theorem smashSphere_isQuotientMap_mk :
    Topology.IsQuotientMap fun p : (Fin n → I) × Z => (SmashSphere.mk p.1 p.2 : SmashSphere n Z z₀) :=
  isQuotientMap_quotient_mk'

/-- A point of `I^n × Z` represents the base point of `S^n ∧ Z` exactly when its cube coordinate
lies on the boundary or its `Z`-coordinate is the base point. -/
theorem suspensionSpectrum_mk_eq_base_iff {v : Fin n → I} {z : Z} :
    (SmashSphere.mk v z : SmashSphere n Z z₀) = (suspensionSpectrum Z z₀).base n ↔
      v ∈ Cube.boundary (Fin n) ∨ z = z₀ := by
  constructor
  · intro h
    rcases smashSphere_mk_eq_mk_iff.1 h with ⟨-, e⟩ | ⟨e, -⟩
    · exact Or.inr e
    · exact e
  · intro h
    exact smashSphere_mk_eq_mk_iff.2 (Or.inr ⟨h, Or.inr rfl⟩)

/-- The structure map of a suspension spectrum puts the circle coordinate in front of the cube
coordinates: `(t, [v, z]) ↦ [(t, v), z]`. -/
theorem suspensionSpectrum_structMap_mk (t : I) (v : Fin n → I) (z : Z) :
    (suspensionSpectrum Z z₀).structMap n (t, SmashSphere.mk v z) =
      (SmashSphere.mk (Fin.cons t v) z : SmashSphere (n + 1) Z z₀) :=
  rfl

/-- The structure maps of a suspension spectrum are onto: every point of `S^(n+1) ∧ Z` comes from
`S¹ ∧ (S^n ∧ Z)`. -/
theorem suspensionSpectrum_structMap_surjective (Z : Type u) [TopologicalSpace Z] (z₀ : Z)
    (n : ℕ) : Function.Surjective ((suspensionSpectrum Z z₀).structMap n) := by
  intro x
  obtain ⟨w, z, rfl⟩ := smashSphere_exists_mk_eq x
  refine ⟨(w 0, SmashSphere.mk (fun i => w i.succ) z), ?_⟩
  rw [suspensionSpectrum_structMap_mk]
  exact congrArg (fun v : Fin (n + 1) → I => (SmashSphere.mk v z : SmashSphere (n + 1) Z z₀))
    (Fin.cons_self_tail w)

/-- The structure maps of a suspension spectrum identify two points of `[0, 1] × (S^n ∧ Z)` only
when both are collapsed in `S¹ ∧ (S^n ∧ Z)`: the time is an end point or the point of `S^n ∧ Z`
is the base point. So they induce bijections `S¹ ∧ (S^n ∧ Z) → S^(n+1) ∧ Z`. -/
theorem suspensionSpectrum_structMap_eq_iff (Z : Type u) [TopologicalSpace Z] (z₀ : Z) (n : ℕ)
    (t t' : I) (x x' : (suspensionSpectrum Z z₀).space n) :
    (suspensionSpectrum Z z₀).structMap n (t, x) = (suspensionSpectrum Z z₀).structMap n (t', x') ↔
      (t = t' ∧ x = x') ∨
        ((t = 0 ∨ t = 1 ∨ x = (suspensionSpectrum Z z₀).base n) ∧
          (t' = 0 ∨ t' = 1 ∨ x' = (suspensionSpectrum Z z₀).base n)) := by
  have hb : ∀ (s : I) (w : Fin n → I), (Fin.cons s w : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) ↔
      (s = 0 ∨ s = 1) ∨ w ∈ Cube.boundary (Fin n) := by
    intro s w
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.cases with
      | zero => exact Or.inl hi
      | succ j => exact Or.inr ⟨j, hi⟩
    · rintro (h | ⟨j, hj⟩)
      · exact ⟨0, h⟩
      · exact ⟨j.succ, hj⟩
  have hc : ∀ (s : I) (w : Fin n → I) (z : Z),
      ((Fin.cons s w : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) ∨ z = z₀) ↔
        (s = 0 ∨ s = 1 ∨
          (SmashSphere.mk w z : SmashSphere n Z z₀) = (suspensionSpectrum Z z₀).base n) := by
    intro s w z
    rw [hb, suspensionSpectrum_mk_eq_base_iff]
    tauto
  obtain ⟨v, z, rfl⟩ := smashSphere_exists_mk_eq x
  obtain ⟨v', z', rfl⟩ := smashSphere_exists_mk_eq x'
  show (SmashSphere.mk (Fin.cons t v) z : SmashSphere (n + 1) Z z₀) =
    SmashSphere.mk (Fin.cons t' v') z' ↔ _
  rw [smashSphere_mk_eq_mk_iff, hc, hc]
  constructor
  · rintro (⟨h, rfl⟩ | h)
    · have h0 : t = t' := by simpa using congrFun h 0
      have hv : v = v' := by
        funext i
        simpa using congrFun h i.succ
      exact Or.inl ⟨h0, by rw [hv]⟩
    · exact Or.inr h
  · rintro (⟨rfl, h⟩ | h)
    · rcases smashSphere_mk_eq_mk_iff.1 h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨Or.inr (Or.inr (suspensionSpectrum_mk_eq_base_iff.2 h1)),
          Or.inr (Or.inr (suspensionSpectrum_mk_eq_base_iff.2 h2))⟩
    · exact Or.inr h

/-- The zeroth space of the suspension spectrum of `Z` is `Z` itself. -/
def suspensionSpectrumSpaceZero (Z : Type u) [TopologicalSpace Z] (z₀ : Z) :
    (suspensionSpectrum Z z₀).space 0 ≃ₜ Z where
  toFun := Quotient.lift (fun p : (Fin 0 → I) × Z => p.2) (by
    rintro ⟨v, z⟩ ⟨v', z'⟩ (h | ⟨h, h'⟩)
    · exact congrArg Prod.snd h
    · rcases h with ⟨i, -⟩ | hz
      · exact i.elim0
      · rcases h' with ⟨i, -⟩ | hz'
        · exact i.elim0
        · exact hz.trans hz'.symm)
  invFun z := SmashSphere.mk (fun i => i.elim0) z
  left_inv x := by
    obtain ⟨v, z, rfl⟩ := smashSphere_exists_mk_eq x
    exact congrArg (fun w : Fin 0 → I => (SmashSphere.mk w z : SmashSphere 0 Z z₀))
      (funext fun i => i.elim0)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

/-- The homeomorphism of the zeroth space of the suspension spectrum of `Z` with `Z` takes the base
point to the base point. -/
theorem suspensionSpectrumSpaceZero_base (Z : Type u) [TopologicalSpace Z] (z₀ : Z) :
    suspensionSpectrumSpaceZero Z z₀ ((suspensionSpectrum Z z₀).base 0) = z₀ :=
  rfl

/-- The spaces of the suspension spectrum of a point are points. -/
theorem suspensionSpectrum_punit_subsingleton (n : ℕ) :
    Subsingleton ((suspensionSpectrum PUnit.{u + 1} PUnit.unit).space n) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨v, z, rfl⟩ := smashSphere_exists_mk_eq x
  obtain ⟨w, z', rfl⟩ := smashSphere_exists_mk_eq y
  exact smashSphere_mk_eq_mk_iff.2 (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)

/-- A point of the open cube and a point other than the base point give a point of `S^n ∧ Z`
other than the base point: the smash product is not collapsed further. -/
theorem suspensionSpectrum_mk_ne_base {v : Fin n → I} {z : Z} (hv : v ∉ Cube.boundary (Fin n))
    (hz : z ≠ z₀) : (SmashSphere.mk v z : SmashSphere n Z z₀) ≠ (suspensionSpectrum Z z₀).base n :=
  fun h => (suspensionSpectrum_mk_eq_base_iff.1 h).elim hv hz

end Spaces

section Maps

variable {Z W V : Type u} [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace V]
  {z₀ : Z} {w₀ : W} {v₀ : V}

/-- The map of suspension spectra of a based map `g` is `[v, z] ↦ [v, g z]` on every space. -/
theorem suspensionSpectrumMap_app_mk (g : C(Z, W)) (hg : g z₀ = w₀) (n : ℕ) (v : Fin n → I)
    (z : Z) :
    Hom.app (suspensionSpectrumMap g hg) n (SmashSphere.mk v z) =
      (SmashSphere.mk v (g z) : SmashSphere n W w₀) :=
  rfl

/-- The map of suspension spectra of the identity is the identity. -/
theorem suspensionSpectrumMap_id :
    suspensionSpectrumMap (ContinuousMap.id Z) (rfl : ContinuousMap.id Z z₀ = z₀) = 𝟙 _ := by
  refine hom_ext fun n x => ?_
  obtain ⟨v, z, rfl⟩ := smashSphere_exists_mk_eq x
  rfl

/-- The map of suspension spectra of a composite is the composite of the maps. -/
theorem suspensionSpectrumMap_comp (g : C(Z, W)) (hg : g z₀ = w₀) (h : C(W, V))
    (hh : h w₀ = v₀) :
    suspensionSpectrumMap (h.comp g) ((congrArg h hg).trans hh) =
      suspensionSpectrumMap g hg ≫ suspensionSpectrumMap h hh := by
  refine hom_ext fun n x => ?_
  obtain ⟨v, z, rfl⟩ := smashSphere_exists_mk_eq x
  rfl

end Maps

section Sphere

open SphereCollapse

/-- The zeroth space of the sphere spectrum has exactly two points. -/
theorem sphereSpectrum_space_zero_card : Nat.card (sphereSpectrum.{u}.space 0) = 2 := by
  exact (Nat.card_congr ((suspensionSpectrumSpaceZero (ULift.{u} Bool) ⟨false⟩).toEquiv.trans
    Equiv.ulift)).trans (by simp)

/-- The continuous map from the `n`-th space of the sphere spectrum to the round `n`-sphere that
collapses the boundary of the cube to the north pole. -/
noncomputable def sphereSpectrumToSphere (n : ℕ) :
    C(sphereSpectrum.{u}.space n, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  toFun := Quotient.lift
    (fun p : (Fin n → I) × ULift.{u} Bool => if p.2.down = true then collapse n p.1 else northPole n)
    (by
      have hgb : ∀ p : (Fin n → I) × ULift.{u} Bool,
          p ∈ smashSphereCollapsed n (ULift.{u} Bool) ⟨false⟩ →
            (if p.2.down = true then collapse n p.1 else northPole n) = northPole n := by
        rintro ⟨v, ⟨_ | _⟩⟩ hp
        · rfl
        · rcases hp with hv | hz
          · exact (collapse n).2 v hv
          · exact absurd (show true = false from congrArg ULift.down hz) (by decide)
      rintro p q (rfl | ⟨hp, hq⟩)
      · rfl
      · exact (hgb p hp).trans (hgb q hq).symm)
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    refine continuous_prod_of_discrete_right.2 fun b => ?_
    rcases b with ⟨_ | _⟩
    · exact continuous_const
    · exact (collapse n).1.continuous

theorem sphereSpectrumToSphere_mk_true (n : ℕ) (v : Fin n → I) :
    sphereSpectrumToSphere.{u} n (SmashSphere.mk v ⟨true⟩) = collapse n v :=
  rfl

theorem sphereSpectrumToSphere_mk_false (n : ℕ) (v : Fin n → I) :
    sphereSpectrumToSphere.{u} n (SmashSphere.mk v ⟨false⟩) = northPole n :=
  rfl

/-- The map from the `n`-th space of the sphere spectrum, `n ≥ 1`, to the round `n`-sphere is
injective. -/
theorem sphereSpectrumToSphere_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (sphereSpectrumToSphere.{u} n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpole : ∀ v : Fin n → I, collapse n v = northPole n → v ∈ Cube.boundary (Fin n) := by
    intro v hv
    have h0 : collapse n (fun _ => 0) = northPole n := (collapse n).2 _ Cube.zero_mem_boundary
    rcases eq_of_collapse_eq (hv.trans h0.symm) with ⟨h, -⟩ | rfl
    · exact h
    · exact Cube.zero_mem_boundary
  intro x x' h
  obtain ⟨v, ⟨b⟩, rfl⟩ := smashSphere_exists_mk_eq x
  obtain ⟨v', ⟨b'⟩, rfl⟩ := smashSphere_exists_mk_eq x'
  cases b <;> cases b'
  · exact smashSphere_mk_eq_mk_iff.2 (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)
  · rw [sphereSpectrumToSphere_mk_true, sphereSpectrumToSphere_mk_false] at h
    exact smashSphere_mk_eq_mk_iff.2 (Or.inr ⟨Or.inr rfl, Or.inl (hpole v' h.symm)⟩)
  · rw [sphereSpectrumToSphere_mk_true, sphereSpectrumToSphere_mk_false] at h
    exact smashSphere_mk_eq_mk_iff.2 (Or.inr ⟨Or.inl (hpole v h), Or.inr rfl⟩)
  · rw [sphereSpectrumToSphere_mk_true, sphereSpectrumToSphere_mk_true] at h
    rcases eq_of_collapse_eq h with ⟨hv, hv'⟩ | rfl
    · exact smashSphere_mk_eq_mk_iff.2 (Or.inr ⟨Or.inl hv, Or.inl hv'⟩)
    · rfl

/-- The spaces of the sphere spectrum are compact. -/
instance sphereSpectrum_compactSpace (n : ℕ) : CompactSpace (sphereSpectrum.{u}.space n) :=
  inferInstanceAs (CompactSpace (Quotient (smashSphereSetoid n (ULift.{u} Bool) ⟨false⟩)))

/-- The `n`-th space of the sphere spectrum, `n ≥ 1`, is the round `n`-sphere, with the base point
at the north pole. -/
theorem sphereSpectrum_space_homeomorph_sphere {n : ℕ} (hn : 0 < n) :
    ∃ e : sphereSpectrum.{u}.space n ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      e (sphereSpectrum.{u}.base n) = northPole n := by
  have hsurj : Function.Surjective (sphereSpectrumToSphere.{u} n) := fun y => by
    obtain ⟨v, rfl⟩ := collapse_surjective hn y
    exact ⟨SmashSphere.mk v ⟨true⟩, rfl⟩
  exact ⟨(sphereSpectrumToSphere.{u} n).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨sphereSpectrumToSphere_injective hn, hsurj⟩), rfl⟩

/-- The spaces of the sphere spectrum are Hausdorff from the first one on. -/
theorem sphereSpectrum_t2Space {n : ℕ} (hn : 0 < n) : T2Space (sphereSpectrum.{u}.space n) :=
  T2Space.of_injective_continuous (sphereSpectrumToSphere_injective hn)
    (sphereSpectrumToSphere.{u} n).continuous

/-- The fundamental loop `v ↦ [v, true]` of the `n`-th space of the sphere spectrum. -/
def sphereSpectrumLoop (n : ℕ) :
    GenLoop (Fin n) (sphereSpectrum.{u}.space n) (sphereSpectrum.{u}.base n) :=
  ⟨⟨fun v => (SmashSphere.mk v ⟨true⟩ : SmashSphere n (ULift.{u} Bool) ⟨false⟩),
      continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)⟩,
    fun _ hv => suspensionSpectrum_mk_eq_base_iff.2 (Or.inl hv)⟩

/-- The loops `v ↦ [v, true]` are fundamental loops of the sphere spectrum: they are compatible
with suspension, and each collapses exactly the boundary of the cube onto the `n`-th space. -/
def sphereSpectrumFundamentalLoops : FundamentalLoops sphereSpectrum.{u} where
  loop := sphereSpectrumLoop
  suspendLoop_loop n := GenLoop.ext _ _ fun w =>
    congrArg (fun v : Fin (n + 1) → I =>
      (SmashSphere.mk v ⟨true⟩ : SmashSphere (n + 1) (ULift.{u} Bool) ⟨false⟩))
      (Fin.cons_self_tail w)
  t2Space _ hn := sphereSpectrum_t2Space hn
  surjective n hn x := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨v, ⟨b⟩, rfl⟩ := smashSphere_exists_mk_eq x
    cases b
    · exact ⟨fun _ => 0, smashSphere_mk_eq_mk_iff.2
        (Or.inr ⟨Or.inl Cube.zero_mem_boundary, Or.inr rfl⟩)⟩
    · exact ⟨v, rfl⟩
  eq_of_loop_eq n v v' h := by
    have hne : (ULift.up true : ULift.{u} Bool) ≠ ULift.up false := fun e =>
      absurd (show true = false from congrArg ULift.down e) (by decide)
    rcases smashSphere_mk_eq_mk_iff.1 h with ⟨e, -⟩ | ⟨e, e'⟩
    · exact Or.inr e
    · exact Or.inl ⟨e.resolve_right hne, e'.resolve_right hne⟩

/-- The group `π_0` of the sphere spectrum is not trivial: the class of the loop `v ↦ [v, true]`
of the second space is not the unit. -/
theorem sphereSpectrum_homotopyGroup_zero_ne_one :
    sphereSpectrum.{u}.homotopyGroupOf 0 0 (Quotient.mk _ (sphereSpectrumLoop 2)) ≠ 1 :=
  sphereSpectrumFundamentalLoops.unit_ne_one

/-- The group `π_0` of the sphere spectrum is not trivial. -/
theorem sphereSpectrum_homotopyGroup_zero_nontrivial :
    Nontrivial (sphereSpectrum.{u}.homotopyGroup 0) :=
  sphereSpectrumFundamentalLoops.{u}.nontrivial_homotopyGroup

/-- The homotopy groups of the suspension spectrum of a point are trivial. -/
theorem suspensionSpectrum_punit_homotopyGroup_subsingleton (n : ℤ) :
    Subsingleton ((suspensionSpectrum PUnit.{u + 1} PUnit.unit).homotopyGroup n) := by
  have h : ∀ z : (suspensionSpectrum PUnit.{u + 1} PUnit.unit).homotopyGroup n, z = 1 := by
    intro z
    obtain ⟨j, x, rfl⟩ := exists_homotopyGroupOf n z
    have hx : x = 1 := by
      rw [HomotopyGroup.one_def]
      induction x using Quotient.inductionOn with
      | _ p =>
        have := suspensionSpectrum_punit_subsingleton.{u} ((-n).toNat + 2 + j)
        exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)
    rw [hx, map_one]
  exact ⟨fun z w => (h z).trans (h w).symm⟩

/-- The map from the sphere spectrum to the suspension spectrum of a point induced by the map of
the two-point space to the point is not a weak equivalence; nor is any other map between them. -/
theorem not_weakEquivalences_sphereSpectrum_suspensionSpectrum_punit
    (f : sphereSpectrum.{u} ⟶ suspensionSpectrum PUnit.{u + 1} PUnit.unit) :
    ¬ weakEquivalences f := by
  intro h
  have := suspensionSpectrum_punit_homotopyGroup_subsingleton.{u} 0
  have hs : Subsingleton (sphereSpectrum.{u}.homotopyGroup 0) := (h 0).1.subsingleton
  exact sphereSpectrum_homotopyGroup_zero_ne_one (Subsingleton.elim _ _)

/-- The sphere spectrum and the suspension spectrum of a point are not isomorphic in the homotopy
category of spectra. -/
theorem isEmpty_iso_sphereSpectrum_suspensionSpectrum_punit :
    IsEmpty (toHomotopyCategory.obj sphereSpectrum.{u} ≅
      toHomotopyCategory.obj (suspensionSpectrum PUnit.{u + 1} PUnit.unit)) := by
  refine ⟨fun e => ?_⟩
  have := suspensionSpectrum_punit_homotopyGroup_subsingleton.{u} 0
  have hs : Subsingleton (sphereSpectrum.{u}.homotopyGroup 0) :=
    (homotopyGroupEquivOfIso e 0).subsingleton
  exact sphereSpectrum_homotopyGroup_zero_ne_one (Subsingleton.elim _ _)

/-- The sphere spectrum corepresents `π_0` on the homotopy category of spectra: for every spectrum
`X`, sending a morphism `φ : S ⟶ X` of the homotopy category to the image under `π_0 φ` of the
class of the loop `v ↦ [v, true]` is a bijection `[S, X] → π_0 X`. -/
theorem sphereSpectrum_homotopyClasses_bijective (X : SequentialSpectrum.{u}) :
    Function.Bijective fun φ : HomotopyClasses sphereSpectrum.{u} X =>
      (hoHomotopyGroup 0).map φ
        (sphereSpectrum.{u}.homotopyGroupOf 0 0 (Quotient.mk _ (sphereSpectrumLoop 2))) := by
  have h := (sphereSpectrumFundamentalLoops.{u}.homotopyClassesEquiv X).bijective
  have e : (fun φ : HomotopyClasses sphereSpectrum.{u} X =>
      (hoHomotopyGroup 0).map φ
        (sphereSpectrum.{u}.homotopyGroupOf 0 0 (Quotient.mk _ (sphereSpectrumLoop 2)))) =
      sphereSpectrumFundamentalLoops.{u}.homotopyClassesEquiv X :=
    funext fun φ => (sphereSpectrumFundamentalLoops.{u}.homotopyClassesEquiv_apply φ).symm
  rw [e]
  exact h

/-- The only morphism from the sphere spectrum to the suspension spectrum of a point in the
homotopy category of spectra is the zero one: the set `[S, Σ^∞ pt]` has one element. -/
theorem sphereSpectrum_homotopyClasses_punit_subsingleton :
    Subsingleton (HomotopyClasses sphereSpectrum.{u}
      (suspensionSpectrum PUnit.{u + 1} PUnit.unit)) := by
  have := suspensionSpectrum_punit_homotopyGroup_subsingleton.{u} 0
  exact (sphereSpectrumFundamentalLoops.{u}.homotopyClassesEquiv _).subsingleton

/-- The identity of the sphere spectrum is not the only endomorphism of the sphere spectrum in the
homotopy category: the set `[S, S]` has more than one element. -/
theorem sphereSpectrum_homotopyClasses_self_nontrivial :
    Nontrivial (HomotopyClasses sphereSpectrum.{u} sphereSpectrum.{u}) := by
  have : Nontrivial (sphereSpectrum.{u}.homotopyGroup 0) :=
    sphereSpectrumFundamentalLoops.{u}.nontrivial_homotopyGroup
  exact (sphereSpectrumFundamentalLoops.{u}.homotopyClassesEquiv _).nontrivial

end Sphere

section SphereSuspension

open SphereCollapse

/-- The spaces of a suspension spectrum carry the quotient topology of `I^n × Z`. -/
theorem suspensionSpectrum_isQuotientMap_mk (Z : Type u) [TopologicalSpace Z] (z₀ : Z) (n : ℕ) :
    Topology.IsQuotientMap
      fun p : (Fin n → I) × Z => (SmashSphere.mk p.1 p.2 : (suspensionSpectrum Z z₀).space n) :=
  smashSphere_isQuotientMap_mk

/-- The `n`-th space, `n ≥ 1`, of the suspension spectrum of the two-point space `S⁰` is the round
`n`-sphere, with the base point at the north pole. -/
theorem suspensionSpectrum_bool_space_homeomorph_sphere {n : ℕ} (hn : 0 < n) :
    ∃ e : (suspensionSpectrum (ULift.{u} Bool) ⟨false⟩).space n ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      e ((suspensionSpectrum (ULift.{u} Bool) ⟨false⟩).base n) = northPole n :=
  sphereSpectrum_space_homeomorph_sphere hn

/-- The group `π_0` of the suspension spectrum of the two-point space `S⁰` is not trivial. -/
theorem suspensionSpectrum_bool_homotopyGroup_zero_nontrivial :
    Nontrivial ((suspensionSpectrum (ULift.{u} Bool) ⟨false⟩).homotopyGroup 0) :=
  sphereSpectrum_homotopyGroup_zero_nontrivial

/-- The `n`-th space of the suspension spectrum of the round `k`-sphere, `k ≥ 1`, is the round
sphere of dimension `n + k`, with the base point at the north pole. -/
theorem suspensionSpectrum_sphere_space_homeomorph_sphere {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∃ e : (suspensionSpectrum (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (northPole k)).space n
        ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + k + 1))) 1,
      e ((suspensionSpectrum (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (northPole k)).base n) =
        northPole (n + k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hpole : ∀ v : Fin k → I, collapse k v = northPole k ↔ v ∈ Cube.boundary (Fin k) := by
    refine fun v => ⟨fun hv => ?_, (collapse k).2 v⟩
    have h0 : collapse k (fun _ => 0) = northPole k := (collapse k).2 _ Cube.zero_mem_boundary
    rcases eq_of_collapse_eq (hv.trans h0.symm) with ⟨h, -⟩ | rfl
    · exact h
    · exact Cube.zero_mem_boundary
  have happ : ∀ (u : Fin n → I) (v : Fin k → I), Fin.append u v ∈ Cube.boundary (Fin (n + k)) ↔
      u ∈ Cube.boundary (Fin n) ∨ v ∈ Cube.boundary (Fin k) := by
    intro u v
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i, by simpa using hi⟩
      | right i => exact Or.inr ⟨i, by simpa using hi⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨Fin.castAdd k i, by simpa using hi⟩
      · exact ⟨Fin.natAdd n i, by simpa using hi⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
  let c : (Fin n → I) × (Fin k → I) → (Fin n → I) × S := Prod.map id (collapse k)
  have hc : Continuous c := continuous_id.prodMap (collapse k).1.continuous
  have hcs : Function.Surjective c := Function.surjective_id.prodMap (collapse_surjective hk)
  have hq := (suspensionSpectrum_isQuotientMap_mk S (northPole k) n).comp
    (hc.isClosedMap.isQuotientMap hc hcs)
  let q : C((Fin n → I) × (Fin k → I), (suspensionSpectrum S (northPole k)).space n) :=
    ⟨_, hq.continuous⟩
  have happc : Continuous fun p : (Fin n → I) × (Fin k → I) => Fin.append p.1 p.2 := by
    refine continuous_pi fun i => ?_
    induction i using Fin.addCases with
    | left i => simpa using by fun_prop
    | right i => simpa using by fun_prop
  let f : C((Fin n → I) × (Fin k → I), sphere (0 : EuclideanSpace ℝ (Fin (n + k + 1))) 1) :=
    ⟨fun p => collapse (n + k) (Fin.append p.1 p.2), (collapse (n + k)).1.continuous.comp happc⟩
  have hfs : Function.Surjective f := fun y => by
    obtain ⟨w, rfl⟩ := collapse_surjective (by lia : 0 < n + k) y
    exact ⟨(fun i => w (Fin.castAdd k i), fun i => w (Fin.natAdd n i)),
      congrArg (collapse (n + k)) (Fin.append_castAdd_natAdd)⟩
  have hfib : ∀ p p' : (Fin n → I) × (Fin k → I), f p = f p' ↔ q p = q p' := by
    rintro ⟨u, v⟩ ⟨u', v'⟩
    refine Iff.trans ?_ smashSphere_mk_eq_mk_iff.symm
    change _ ↔ (u = u' ∧ collapse k v = collapse k v') ∨
      ((u ∈ Cube.boundary (Fin n) ∨ collapse k v = northPole k) ∧
        (u' ∈ Cube.boundary (Fin n) ∨ collapse k v' = northPole k))
    rw [hpole, hpole, ← happ, ← happ]
    have hf : ∀ w ∈ Cube.boundary (Fin (n + k)), collapse (n + k) w = northPole (n + k) :=
      (collapse (n + k)).2
    constructor
    · intro h
      rcases eq_of_collapse_eq h with h | h
      · exact Or.inr h
      · have hu : u = u' := funext fun i => by simpa using congrFun h (Fin.castAdd k i)
        have hv : v = v' := funext fun i => by simpa using congrFun h (Fin.natAdd n i)
        exact Or.inl ⟨hu, congrArg _ hv⟩
    · rintro (⟨rfl, h⟩ | ⟨h, h'⟩)
      · rcases eq_of_collapse_eq h with ⟨h, h'⟩ | rfl
        · exact (hf _ ((happ _ _).2 (Or.inr h))).trans (hf _ ((happ _ _).2 (Or.inr h'))).symm
        · rfl
      · exact (hf _ h).trans (hf _ h').symm
  have hfac : Function.FactorsThrough f q := fun p p' h => (hfib p p').2 h
  have hq' : Topology.IsQuotientMap q := hq
  have hF : ∀ p, hq'.lift f hfac (q p) = f p := fun p =>
    congrArg (fun g : C((Fin n → I) × (Fin k → I), _) => g p) (hq'.lift_comp f hfac)
  have hFi : Function.Injective (hq'.lift f hfac) := fun x x' h => by
    obtain ⟨p, rfl⟩ := hq'.surjective x
    obtain ⟨p', rfl⟩ := hq'.surjective x'
    exact (hfib p p').1 ((hF p).symm.trans (h.trans (hF p')))
  have hFs : Function.Surjective (hq'.lift f hfac) := fun y => by
    obtain ⟨p, rfl⟩ := hfs y
    exact ⟨q p, hF p⟩
  have : CompactSpace ((suspensionSpectrum S (northPole k)).space n) :=
    hq'.surjective.compactSpace hq'.continuous
  refine ⟨(hq'.lift f hfac).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hFi, hFs⟩), ?_⟩
  have hb : q (fun _ => 0, fun _ => 0) = (suspensionSpectrum S (northPole k)).base n :=
    congrArg (SmashSphere.mk fun _ => 0) ((hpole _).2 Cube.zero_mem_boundary)
  exact (congrArg (hq'.lift f hfac) hb.symm).trans ((hF _).trans
    ((collapse (n + k)).2 _ ((happ _ _).2 (Or.inr Cube.zero_mem_boundary))))

/-- The suspension spectrum of the round `k`-sphere, `k ≥ 1`, corepresents `π_k` on the homotopy
category of spectra: `[Σ^∞ S^k, X] ≅ π_k X`, an isomorphism of groups, for every spectrum `X`. -/
theorem suspensionSpectrum_sphere_homotopyClasses_equiv {k : ℕ} (hk : 0 < k)
    (X : SequentialSpectrum.{0}) :
    ∃ e : HomotopyClasses (suspensionSpectrum (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
        (northPole k)) X ≃ X.homotopyGroup k,
      ∀ f g, e (hoAdd X f g) = e f * e g := by
  obtain ⟨a, ha⟩ := sphereSpectrum_space_homeomorph_sphere.{0} hk
  obtain ⟨e, he⟩ := exists_equiv_homotopyClasses_suspensionSpectrum_smashSphere k X
  refine ⟨((toHomotopyCategory.mapIso (suspensionSpectrumIso a ha)).homCongr
    (Iso.refl _)).symm.trans e, fun f g => ?_⟩
  refine Eq.trans (congrArg e ?_) (he _ _)
  simp only [Iso.homCongr_symm, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_symm, Iso.refl_hom,
    Category.comp_id]
  exact comp_hoAdd X _ f g

/-- The group `π_k` of the `k`-fold suspension of the sphere spectrum is not trivial. -/
theorem nontrivial_homotopyGroup_iterate_suspension (k : ℕ) :
    Nontrivial ((suspension^[k] sphereSpectrum.{u}).homotopyGroup k) := by
  induction k with
  | zero => exact sphereSpectrum_homotopyGroup_zero_nontrivial
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ((suspension^[k] sphereSpectrum.{u}).suspensionHomotopyGroupEquiv
      k).symm.toEquiv.nontrivial

/-- The group `π_k` of the suspension spectrum of the round `k`-sphere, `k ≥ 1`, is not
trivial. -/
theorem suspensionSpectrum_sphere_homotopyGroup_nontrivial {k : ℕ} (hk : 0 < k) :
    Nontrivial ((suspensionSpectrum (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      (northPole k)).homotopyGroup k) := by
  obtain ⟨a, ha⟩ := sphereSpectrum_space_homeomorph_sphere.{0} hk
  obtain ⟨i⟩ := nonempty_iterate_suspension_iso_smashSphere (ULift.{0} Bool) ⟨false⟩ k
  have : Nontrivial ((suspension^[k] (suspensionSpectrum (ULift.{0} Bool)
      ⟨false⟩)).homotopyGroup k) :=
    nontrivial_homotopyGroup_iterate_suspension.{0} k
  exact (homotopyGroupEquivOfIso (toHomotopyCategory.mapIso
    (i.trans (suspensionSpectrumIso a ha))) k).symm.nontrivial

end SphereSuspension

end SequentialSpectrum
