import Canon.AlgebraicTopology.StableHomotopy.Suspension
import Canon.AlgebraicTopology.StableHomotopy.Smash.Sanity
import Canon.Lemmas.StableHomotopy.LoopSuspension
import Canon.Lemmas.StableHomotopy.LoopSuspensionAdjunction
import Canon.Lemmas.StableHomotopy.SuspensionShift
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# Tests for the suspension of a spectrum

The spaces of `ΣX` are the smash products `X_n ∧ S¹`: the classes of two points of `X_n × I`
agree exactly when the points are equal or both are collapsed, a point being collapsed when its
first coordinate is the base point or its second coordinate is an end of the interval. The
structure maps act on the factor `X_n`. The map `X → Ω(ΣX)` sending `x` to the loop `t ↦ [x, t]`
is a weak equivalence and `π_n X ≅ π_{n+1} (ΣX)` (Freed–Hopkins §6.1.3), the suspension of the
point spectrum is a point, and the suspension of the sphere spectrum has a nontrivial `π_1`.
Maps out of `ΣX` are the maps of `X` into a loop spectrum, and `ΣX` is the smash product of `X`
with the pointed circle, the interval with its two ends identified; for the sphere spectrum it
is the suspension spectrum of the circle (Freed–Hopkins, Example 6.4). Exchanging the two factors
gives Schwede's form `S¹ ∧ X` of the suspension, with structure maps `id ∧ σ_n`. If `X` is a
symmetric spectrum, so is `ΣX`, with the symmetric groups acting on the factor `X_n`.
-/

namespace SequentialSpectrum

universe u

open CategoryTheory
open scoped unitInterval

section Levels

variable (X : SequentialSpectrum.{u})

/-- Every point of `X_n ∧ S¹` is the class of a point of `X_n × I`. -/
theorem suspensionMk_surjective (n : ℕ) : Function.Surjective (X.suspensionMk n) :=
  Quot.mk_surjective

/-- Two points of `X_n × I` have the same class in `X_n ∧ S¹` exactly when they are equal or both
are collapsed: the first coordinate is the base point or the second one is an end of `I`. -/
theorem suspensionMk_eq_suspensionMk_iff (n : ℕ) (p q : X.space n × I) :
    X.suspensionMk n p = X.suspensionMk n q ↔
      p = q ∨ ((p.1 = X.base n ∨ p.2 = 0 ∨ p.2 = 1) ∧ (q.1 = X.base n ∨ q.2 = 0 ∨ q.2 = 1)) := by
  classical
  constructor
  · intro h
    let f : X.space n × I → Option (X.space n × I) := fun r =>
      if r.1 = X.base n ∨ r.2 = 0 ∨ r.2 = 1 then none else some r
    have hf : ∀ a b : X.space n × I,
        (X.IsCollapsed I {0, 1} n a ∧ X.IsCollapsed I {0, 1} n b) → f a = f b := by
      intro a b hab
      have ha : a.1 = X.base n ∨ a.2 = 0 ∨ a.2 = 1 := hab.1
      have hb : b.1 = X.base n ∨ b.2 = 0 ∨ b.2 = 1 := hab.2
      simp only [f, if_pos ha, if_pos hb]
    have key : f p = f q := congrArg (Quot.lift f hf) h
    by_cases hp : p.1 = X.base n ∨ p.2 = 0 ∨ p.2 = 1
    · by_cases hq : q.1 = X.base n ∨ q.2 = 0 ∨ q.2 = 1
      · exact Or.inr ⟨hp, hq⟩
      · simp only [f, if_pos hp, if_neg hq, reduceCtorEq] at key
    · by_cases hq : q.1 = X.base n ∨ q.2 = 0 ∨ q.2 = 1
      · simp only [f, if_neg hp, if_pos hq, reduceCtorEq] at key
      · simp only [f, if_neg hp, if_neg hq, Option.some.injEq] at key
        exact Or.inl key
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · exact Quot.sound ⟨hp, hq⟩

/-- The base point of `X_n ∧ S¹` is the class of `(base, 0)`. -/
theorem suspension_base (n : ℕ) : X.suspension.base n = X.suspensionMk n (X.base n, 0) :=
  rfl

/-- The points `(x, 0)` go to the base point of `X_n ∧ S¹`. -/
theorem suspensionMk_zero (n : ℕ) (x : X.space n) :
    X.suspensionMk n (x, 0) = X.suspension.base n :=
  (X.suspensionMk_eq_suspensionMk_iff n _ _).2 (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)

/-- The points `(x, 1)` go to the base point of `X_n ∧ S¹`. -/
theorem suspensionMk_one (n : ℕ) (x : X.space n) :
    X.suspensionMk n (x, 1) = X.suspension.base n :=
  (X.suspensionMk_eq_suspensionMk_iff n _ _).2 (Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)

/-- The points `(base, t)` go to the base point of `X_n ∧ S¹`. -/
theorem suspensionMk_base (n : ℕ) (t : I) :
    X.suspensionMk n (X.base n, t) = X.suspension.base n :=
  (X.suspensionMk_eq_suspensionMk_iff n _ _).2 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)

/-- A point `(x, t)` with `x` not the base point and `t` in the interior of the interval does not
go to the base point of `X_n ∧ S¹`. -/
theorem suspensionMk_ne_base (n : ℕ) {x : X.space n} {t : I} (hx : x ≠ X.base n) (h₀ : t ≠ 0)
    (h₁ : t ≠ 1) : X.suspensionMk n (x, t) ≠ X.suspension.base n := fun h =>
  ((X.suspensionMk_eq_suspensionMk_iff n _ _).1 h).elim (fun e => hx (congrArg Prod.fst e))
    fun e => e.1.elim hx fun e' => e'.elim h₀ h₁

/-- The topology of `X_n ∧ S¹` is the quotient topology of `X_n × I`. -/
theorem suspensionMk_isQuotientMap (n : ℕ) : Topology.IsQuotientMap (X.suspensionMk n) :=
  isQuotientMap_quot_mk

/-- The structure maps of `ΣX` are those of `X` on the first factor:
`s_n (t, [x, r]) = [s_n (t, x), r]`. -/
theorem suspension_structMap_suspensionMk (n : ℕ) (t : I) (x : X.space n) (r : I) :
    X.suspension.structMap n (t, X.suspensionMk n (x, r)) =
      X.suspensionMk (n + 1) (X.structMap n (t, x), r) :=
  rfl

end Levels

section Stability

variable (X : SequentialSpectrum.{u})

/-- The maps `x ↦ (u ↦ [x, u])` from `X_n` to the loops of `X_n ∧ S¹` commute with the structure
maps, those of `ΣX` acting on the factor `X_n` and leaving the new circle alone: they form a map
of spectra `X → Ω(ΣX)`. -/
theorem exists_hom_loop_suspension_apply :
    ∃ f : X ⟶ X.suspension.loop, ∀ (n : ℕ) (x : X.space n) (u : I),
      (Hom.app f n x : Path (X.suspension.base n) (X.suspension.base n)) u =
        X.suspensionMk n (x, u) :=
  ⟨X.loopUnit, fun _ _ _ => rfl⟩

/-- The map `X → Ω(ΣX)` sending a point `x` to the loop `t ↦ [x, t]` of the suspension is a weak
equivalence of spectra. -/
theorem weakEquivalences_loopUnit_suspension :
    weakEquivalences (X.loopUnit : X ⟶ X.suspension.loop) :=
  X.weakEquivalences_loopUnit

/-- The map `X → Ω(ΣX)` induces bijections on all homotopy groups. -/
theorem homotopyGroupMap_loopUnit_bijective (n : ℤ) :
    Function.Bijective (Hom.homotopyGroupMap (X.loopUnit : X ⟶ X.suspension.loop) n) :=
  X.weakEquivalences_loopUnit n

/-- Stability: the homotopy groups of the suspension are those of the spectrum, shifted by one,
`π_n X ≅ π_{n+1} (ΣX)`. -/
theorem nonempty_homotopyGroup_mulEquiv_suspension (n : ℤ) :
    Nonempty (X.homotopyGroup n ≃* X.suspension.homotopyGroup (n + 1)) :=
  ⟨X.suspensionHomotopyGroupEquiv n⟩

/-- A map of spectra induces a map of suspensions, `[x, t] ↦ [f x, t]`. -/
theorem suspensionMap_suspensionMk {Y : SequentialSpectrum.{u}} (f : X ⟶ Y) (n : ℕ)
    (x : X.space n) (t : I) :
    Hom.app (suspensionMap f : X.suspension ⟶ Y.suspension) n (X.suspensionMk n (x, t)) =
      Y.suspensionMk n (Hom.app f n x, t) :=
  rfl

end Stability

section Point

/-- Every space of the suspension of the point spectrum is a point. -/
instance suspension_pointSpectrum_subsingleton (n : ℕ) :
    Subsingleton (pointSpectrum.{u}.suspension.space n) :=
  ⟨fun a b => by
    obtain ⟨p, rfl⟩ := pointSpectrum.{u}.suspensionMk_surjective n a
    obtain ⟨q, rfl⟩ := pointSpectrum.{u}.suspensionMk_surjective n b
    exact (pointSpectrum.{u}.suspensionMk_eq_suspensionMk_iff n p q).2
      (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)⟩

/-- The suspension of the point spectrum is the point spectrum. -/
def suspensionPointIso : pointSpectrum.{u}.suspension ≅ pointSpectrum.{u} where
  hom := toPointSpectrum _
  inv :=
    { app := fun n => ContinuousMap.const _ (pointSpectrum.{u}.suspension.base n)
      app_base := fun _ => rfl
      app_structMap := fun n t _ => (pointSpectrum.{u}.suspension.structMap_base n t).symm }
  hom_inv_id := hom_ext fun _ _ => Subsingleton.elim _ _
  inv_hom_id := hom_ext fun _ _ => rfl

/-- The first space of the suspension of the sphere spectrum has a point other than the base
point: the class of `([*, true], 1/2)`. -/
theorem suspension_sphereSpectrum_space_nontrivial :
    Nontrivial (sphereSpectrum.{u}.suspension.space 0) := by
  have hx : (SmashSphere.mk (fun _ => 0) ⟨true⟩ : sphereSpectrum.{u}.space 0) ≠
      sphereSpectrum.{u}.base 0 := fun h => by
    rcases SmashSphere.mk_eq_base_iff.1 h with ⟨i, -⟩ | e
    · exact i.elim0
    · exact absurd (show true = false from congrArg ULift.down e) (by decide)
  have h₀ : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    norm_num at this
  have h₁ : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    norm_num at this
  exact ⟨⟨_, _, sphereSpectrum.{u}.suspensionMk_ne_base 0 hx h₀ h₁⟩⟩

/-- The homotopy groups of the suspension of the point spectrum are trivial. -/
theorem suspension_pointSpectrum_homotopyGroup_subsingleton (n : ℤ) :
    Subsingleton (pointSpectrum.{u}.suspension.homotopyGroup n) :=
  (homotopyGroupEquivOfIso (toHomotopyCategory.mapIso suspensionPointIso.{u}) n).subsingleton

/-- The group `π_1` of the suspension of the sphere spectrum is not trivial: it is `π_0` of the
sphere spectrum. -/
theorem suspension_sphereSpectrum_homotopyGroup_nontrivial :
    Nontrivial (sphereSpectrum.{u}.suspension.homotopyGroup 1) :=
  (sphereSpectrum.{u}.suspensionHomotopyGroupEquiv 0).symm.toEquiv.nontrivial

/-- The suspension of the sphere spectrum and the point spectrum are not isomorphic in the
homotopy category of spectra. -/
theorem isEmpty_iso_suspension_sphereSpectrum_pointSpectrum :
    IsEmpty (toHomotopyCategory.obj sphereSpectrum.{u}.suspension ≅
      toHomotopyCategory.obj pointSpectrum.{u}) :=
  ⟨fun e =>
    have := suspension_sphereSpectrum_homotopyGroup_nontrivial.{u}
    not_subsingleton (sphereSpectrum.{u}.suspension.homotopyGroup 1)
      (homotopyGroupEquivOfIso e 1).subsingleton⟩

end Point

section Adjunction

variable {X Y : SequentialSpectrum.{u}}

/-- Every map `f : X → ΩY` has exactly one adjoint `ΣX → Y`, the map `[x, t] ↦ f x t`. -/
theorem existsUnique_suspension_hom (f : X ⟶ Y.loop) :
    ∃! g : X.suspension ⟶ Y, ∀ (n : ℕ) (x : X.space n) (t : I),
      Hom.app g n (X.suspensionMk n (x, t)) = (Hom.app f n x : Path (Y.base n) (Y.base n)) t := by
  refine ⟨suspensionMap f ≫ Y.loopCounit, fun _ _ _ => rfl, fun g hg => hom_ext fun n => ?_⟩
  exact Quot.ind fun p => hg n p.1 p.2

/-- The evaluation `Σ(ΩY) → Y`, `[l, t] ↦ l t`, is a weak equivalence, and the suspension keeps
weak equivalences. -/
theorem weakEquivalences_loopCounit_and_suspensionMap :
    weakEquivalences (Y.loopCounit : Y.loop.suspension ⟶ Y) ∧
      ∀ f : X ⟶ Y, weakEquivalences f →
        weakEquivalences (suspensionMap f : X.suspension ⟶ Y.suspension) :=
  ⟨Y.weakEquivalences_loopCounit, fun f hf => weakEquivalences_suspensionMap f hf⟩

end Adjunction

section Circle

variable (X : SequentialSpectrum.{u})

/-- The pointed circle: the interval with its two ends identified. -/
abbrev TestCircle : Type :=
  Quot fun a b : I => a ∈ ({0, 1} : Set I) ∧ b ∈ ({0, 1} : Set I)

/-- The base point of the circle, the class of the ends. -/
abbrev testCircleBase : TestCircle := Quot.mk _ 0

/-- The map from the interval to the circle. -/
abbrev testCircleMk (t : I) : TestCircle := Quot.mk _ t

/-- The class of `t` is the base point exactly when `t` is an end of the interval. -/
theorem testCircleMk_eq_base_iff (t : I) : testCircleMk t = testCircleBase ↔ t = 0 ∨ t = 1 := by
  classical
  constructor
  · intro h
    by_contra ht
    let f : I → Prop := fun s => s = 0 ∨ s = 1
    have hf : ∀ a b : I, a ∈ ({0, 1} : Set I) ∧ b ∈ ({0, 1} : Set I) → f a = f b := fun a b hab =>
      propext ⟨fun _ => hab.2, fun _ => hab.1⟩
    have : f t = f 0 := congrArg (Quot.lift f hf) h
    exact ht (this.mpr (Or.inl rfl))
  · exact fun h => Quot.sound ⟨h, Or.inl rfl⟩

/-- The map from the interval to the circle is proper. -/
theorem isProperMap_testCircleMk : IsProperMap testCircleMk := by
  have hsat (K : Set I) : testCircleMk ⁻¹' (testCircleMk '' K) =
      K ∪ {t | (t = 0 ∨ t = 1) ∧ ∃ s ∈ K, s = 0 ∨ s = 1} := by
    ext t
    constructor
    · rintro ⟨s, hs, h⟩
      by_cases ht : t = 0 ∨ t = 1
      · exact Or.inr ⟨ht, s, hs, (testCircleMk_eq_base_iff s).1
          (h.trans ((testCircleMk_eq_base_iff t).2 ht))⟩
      · refine Or.inl ?_
        classical
        let f : I → Option I := fun r => if r = 0 ∨ r = 1 then none else some r
        have hf : ∀ a b : I, a ∈ ({0, 1} : Set I) ∧ b ∈ ({0, 1} : Set I) → f a = f b :=
          fun a b hab => by
            have ha : a = 0 ∨ a = 1 := hab.1
            have hb : b = 0 ∨ b = 1 := hab.2
            simp only [f, if_pos ha, if_pos hb]
        have e : f s = f t := congrArg (Quot.lift f hf) h
        by_cases hs' : s = 0 ∨ s = 1
        · simp only [f, if_pos hs', if_neg ht, reduceCtorEq] at e
        · simp only [f, if_neg hs', if_neg ht, Option.some.injEq] at e
          exact e ▸ hs
    · rintro (h | ⟨ht, s, hs, hs'⟩)
      · exact ⟨t, h, rfl⟩
      · exact ⟨s, hs, Quot.sound ⟨hs', ht⟩⟩
  have hfin (P : Prop) : IsClosed {t : I | (t = 0 ∨ t = 1) ∧ P} :=
    ((Set.toFinite ({0, 1} : Set I)).subset fun _ h => h.1).isClosed
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_quot_mk,
    fun K hK => isQuotientMap_quot_mk.isClosed_preimage.1 ?_, Quot.ind fun s => ?_⟩
  · exact (hsat K).symm ▸ hK.union (hfin _)
  · refine IsClosed.isCompact ?_
    change IsClosed (testCircleMk ⁻¹' {testCircleMk s})
    rw [← Set.image_singleton]
    exact (hsat {s}).symm ▸ isClosed_singleton.union (hfin _)

/-- `ΣX` is the smash product of `X` with the pointed circle, `[x, t]` going to `[x, [t]]`. -/
theorem exists_iso_smash_circle :
    ∃ e : X.suspension ≅ X.smash TestCircle testCircleBase, ∀ (n : ℕ) (x : X.space n) (t : I),
      Hom.app e.hom n (X.suspensionMk n (x, t)) =
        X.smashMk TestCircle testCircleBase n (x, testCircleMk t) := by
  have hto (n : ℕ) (p : X.space n × I) (hp : X.IsCollapsed I {0, 1} n p) :
      X.smashMk TestCircle testCircleBase n (p.1, testCircleMk p.2) =
        (X.smash TestCircle testCircleBase).base n :=
    X.smashSpace_eq_base testCircleBase (hp.imp id fun h => (testCircleMk_eq_base_iff p.2).2 h)
  let toSmash : X.suspension ⟶ X.smash TestCircle testCircleBase :=
    { app := fun n => ⟨Quot.lift
        (fun p : X.space n × I => X.smashMk TestCircle testCircleBase n (p.1, testCircleMk p.2))
        fun p q h => (hto n p h.1).trans (hto n q h.2).symm,
        continuous_quot_lift _ (continuous_quot_mk.comp
          (continuous_fst.prodMk (continuous_quot_mk.comp continuous_snd)))⟩
      app_base := fun _ => rfl
      app_structMap := fun n t => Quot.ind fun _ => rfl }
  have key (n : ℕ) (x : X.space n) (a b : I)
      (h : a ∈ ({0, 1} : Set I) ∧ b ∈ ({0, 1} : Set I)) :
      X.suspensionMk n (x, a) = X.suspensionMk n (x, b) := Quot.sound ⟨Or.inr h.1, Or.inr h.2⟩
  let back (n : ℕ) : X.space n × TestCircle → X.suspension.space n := fun p =>
    Quot.lift (fun t => X.suspensionMk n (p.1, t)) (key n p.1) p.2
  have hback (n : ℕ) (p : X.space n × TestCircle)
      (hp : X.IsCollapsed TestCircle {testCircleBase} n p) : back n p = X.suspension.base n := by
    obtain ⟨x, c⟩ := p
    induction c using Quot.ind with
    | _ t => exact X.suspensionMk_eq_base (hp.imp id fun h => (testCircleMk_eq_base_iff t).1 h)
  have hcont (n : ℕ) : Continuous (back n) := by
    have hq : Topology.IsQuotientMap fun p : X.space n × I => (p.1, testCircleMk p.2) :=
      (isProperMap_id.prodMap isProperMap_testCircleMk).isClosedMap.isQuotientMap
        (continuous_fst.prodMk (continuous_quot_mk.comp continuous_snd))
        (Function.surjective_id.prodMap Quot.mk_surjective)
    exact hq.continuous_iff.2 continuous_quot_mk
  let inv : X.smash TestCircle testCircleBase ⟶ X.suspension :=
    { app := fun n => ⟨Quot.lift (back n) fun p q h => (hback n p h.1).trans (hback n q h.2).symm,
        continuous_quot_lift _ (hcont n)⟩
      app_base := fun _ => rfl
      app_structMap := fun n t => Quot.ind fun ⟨x, c⟩ => by
        induction c using Quot.ind with
        | _ r => rfl }
  exact ⟨⟨toSmash, inv, hom_ext fun n => Quot.ind fun _ => rfl, hom_ext fun n => Quot.ind fun ⟨x, c⟩ => by
    induction c using Quot.ind with
    | _ r => rfl⟩, fun _ _ _ => rfl⟩

/-- The suspension of the sphere spectrum is the suspension spectrum of the pointed circle, the
case `Z = S¹` of Freed–Hopkins, Example 6.4: `[[u, true], t]` goes to `[u, [t]]`. -/
theorem exists_iso_suspension_sphereSpectrum :
    ∃ e : sphereSpectrum.{0}.suspension ≅ suspensionSpectrum TestCircle testCircleBase,
      ∀ (n : ℕ) (u : Fin n → I) (t : I),
        Hom.app e.hom n (sphereSpectrum.{0}.suspensionMk n (SmashSphere.mk u ⟨true⟩, t)) =
          SmashSphere.mk u (testCircleMk t) := by
  obtain ⟨e, he⟩ := sphereSpectrum.{0}.exists_iso_smash_circle
  refine ⟨e ≪≫ sphereSpectrumSmashIso TestCircle testCircleBase, fun n u t => ?_⟩
  change Hom.app (sphereSpectrumSmashIso TestCircle testCircleBase).hom n
    (Hom.app e.hom n (sphereSpectrum.{0}.suspensionMk n (SmashSphere.mk u ⟨true⟩, t))) = _
  exact (congrArg (Hom.app (sphereSpectrumSmashIso TestCircle testCircleBase).hom n)
    (he n (SmashSphere.mk u ⟨true⟩) t)).trans rfl

end Circle

section Mirror

variable (X : SequentialSpectrum.{u})

/-- The points of `I × X_n` that go to the base point of `S¹ ∧ X_n`. -/
abbrev TestCollapsed (n : ℕ) (p : I × X.space n) : Prop :=
  p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.base n

/-- The space `S¹ ∧ X_n`, the circle being the left factor. -/
abbrev TestLeftSpace (n : ℕ) : Type u :=
  Quot fun p q : I × X.space n => X.TestCollapsed n p ∧ X.TestCollapsed n q

/-- The spectrum `S¹ ∧ X` with spaces `S¹ ∧ X_n` and structure maps `id ∧ σ_n`, written directly
with the circle as the left factor. -/
def testLeftSuspension : SequentialSpectrum.{u} where
  space := X.TestLeftSpace
  base n := Quot.mk _ (0, X.base n)
  structMap n := ⟨fun p => Quot.lift
      (fun q : I × X.space n =>
        (Quot.mk _ (q.1, X.structMap n (p.1, q.2)) : X.TestLeftSpace (n + 1)))
      (fun q q' h =>
        have key (r : I × X.space n) (hr : X.TestCollapsed n r) :
            X.TestCollapsed (n + 1) (r.1, X.structMap n (p.1, r.2)) :=
          hr.imp id fun h => h.imp id fun e =>
            (congrArg (fun x => X.structMap n (p.1, x)) e).trans (X.structMap_base n p.1)
        Quot.sound ⟨key q h.1, key q' h.2⟩) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
      ((continuous_fst.comp continuous_snd).prodMk ((X.structMap n).continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))⟩
  structMap_zero n := Quot.ind fun q =>
    Quot.sound ⟨Or.inr (Or.inr (X.structMap_zero n q.2)), Or.inl rfl⟩
  structMap_one n := Quot.ind fun q =>
    Quot.sound ⟨Or.inr (Or.inr (X.structMap_one n q.2)), Or.inl rfl⟩
  structMap_base _ _ := Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

/-- Exchanging the factors, `[x, r] ↦ [r, x]`, is an isomorphism from `ΣX` to the spectrum
`S¹ ∧ X` with structure maps `id ∧ σ_n`. -/
theorem exists_iso_testLeftSuspension :
    ∃ e : X.suspension ≅ X.testLeftSuspension, ∀ (n : ℕ) (x : X.space n) (r : I),
      Hom.app e.hom n (X.suspensionMk n (x, r)) = Quot.mk _ (r, x) := by
  let hom : X.suspension ⟶ X.testLeftSuspension :=
    { app := fun n => ⟨Quot.map Prod.swap fun p q h =>
          have key (a : X.space n × I) (ha : X.IsCollapsed I {0, 1} n a) :
              X.TestCollapsed n (a.2, a.1) :=
            ha.elim (fun h => Or.inr (Or.inr h)) fun h => h.elim Or.inl fun h => Or.inr (Or.inl h)
          ⟨key p h.1, key q h.2⟩,
        continuous_quot_lift _ (continuous_quot_mk.comp continuous_swap)⟩
      app_base := fun _ => rfl
      app_structMap := fun n t => Quot.ind fun _ => rfl }
  let inv : X.testLeftSuspension ⟶ X.suspension :=
    { app := fun n => ⟨Quot.map Prod.swap fun p q h =>
          have key (a : I × X.space n) (ha : X.TestCollapsed n a) :
              X.IsCollapsed I {0, 1} n (a.2, a.1) :=
            ha.elim (fun h => Or.inr (Or.inl h)) fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl
          ⟨key p h.1, key q h.2⟩,
        continuous_quot_lift _ (continuous_quot_mk.comp continuous_swap)⟩
      app_base := fun _ => rfl
      app_structMap := fun n t => Quot.ind fun _ => rfl }
  exact ⟨⟨hom, inv, hom_ext fun n => Quot.ind fun _ => rfl,
    hom_ext fun n => Quot.ind fun _ => rfl⟩, fun _ _ _ => rfl⟩

end Mirror

section Symmetric

variable (X : SequentialSpectrum.{u})

/-- The iterated structure map `X_n ∧ S^m → X_{n+m}`: the circles are put in one after another,
from the first coordinate to the last. -/
def testIterMap (n : ℕ) : ∀ m : ℕ, (Fin m → I) → X.space n → X.space (n + m)
  | 0, _, x => x
  | m + 1, t, x => X.structMap (n + m) (t (Fin.last m), testIterMap n m (Fin.init t) x)

/-- Actions of the symmetric groups `Σ_n` on the spaces `X_n` that make `X` a symmetric spectrum:
they fix the base points, and the iterated structure maps `X_n ∧ S^m → X_{n+m}` are
`Σ_n × Σ_m`-equivariant, where `Σ_m` permutes the circles. -/
def TestIsSymmetric (act : ∀ n, Equiv.Perm (Fin n) →* (X.space n ≃ₜ X.space n)) : Prop :=
  (∀ n γ, act n γ (X.base n) = X.base n) ∧
    ∀ (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (t : Fin m → I) (x : X.space n),
      X.testIterMap n m (t ∘ τ.symm) (act n γ x) =
        act (n + m) (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr γ τ)) (X.testIterMap n m t x)

/-- The symmetric case (Schwede, 2.1): let the symmetric groups act on the spaces of `X` so that `X`
is a symmetric spectrum.  Then exactly one action of `Σ_n` on `X_n ∧ S¹` is the given one on `X_n`
and trivial on the circle, and these actions make `ΣX` a symmetric spectrum. -/
theorem existsUnique_symmetric_suspension
    (act : ∀ n, Equiv.Perm (Fin n) →* (X.space n ≃ₜ X.space n)) (h : X.TestIsSymmetric act) :
    ∃! act' : ∀ n, Equiv.Perm (Fin n) →* (X.suspension.space n ≃ₜ X.suspension.space n),
      X.suspension.TestIsSymmetric act' ∧ ∀ n γ x r,
        act' n γ (X.suspensionMk n (x, r)) = X.suspensionMk n (act n γ x, r) := by
  let f (n : ℕ) (γ : Equiv.Perm (Fin n)) : C(X.suspension.space n, X.suspension.space n) :=
    ⟨Quot.map (fun p : X.space n × I => (act n γ p.1, p.2)) fun p q hpq =>
        have key (r : X.space n × I) (hr : X.IsCollapsed I {0, 1} n r) :
            X.IsCollapsed I {0, 1} n (act n γ r.1, r.2) :=
          hr.imp (fun e => (congrArg (act n γ) e).trans (h.1 n γ)) id
        ⟨key p hpq.1, key q hpq.2⟩,
      continuous_quot_lift _ (continuous_quot_mk.comp
        (((act n γ).continuous.comp continuous_fst).prodMk continuous_snd))⟩
  have hf (n : ℕ) (γ τ : Equiv.Perm (Fin n)) (p : X.suspension.space n) :
      f n (γ * τ) p = f n γ (f n τ p) := by
    induction p using Quot.ind with
    | _ p =>
      exact congrArg (fun g : X.space n ≃ₜ X.space n => X.suspensionMk n (g p.1, p.2))
        (map_mul (act n) γ τ)
  have hf1 (n : ℕ) (p : X.suspension.space n) : f n 1 p = p := by
    induction p using Quot.ind with
    | _ p =>
      exact congrArg (fun g : X.space n ≃ₜ X.space n => X.suspensionMk n (g p.1, p.2))
        (map_one (act n))
  have hiter (n m : ℕ) (t : Fin m → I) (x : X.space n) (r : I) :
      X.suspension.testIterMap n m t (X.suspensionMk n (x, r)) =
        X.suspensionMk (n + m) (X.testIterMap n m t x, r) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      exact congrArg (fun p => X.suspension.structMap (n + m) (t (Fin.last m), p))
        (ih (Fin.init t))
  refine ⟨fun n =>
    { toFun := fun γ =>
        { toFun := f n γ
          invFun := f n γ⁻¹
          left_inv := fun p => by rw [← hf, inv_mul_cancel, hf1]
          right_inv := fun p => by rw [← hf, mul_inv_cancel, hf1]
          continuous_toFun := (f n γ).continuous
          continuous_invFun := (f n γ⁻¹).continuous }
      map_one' := Homeomorph.ext (hf1 n)
      map_mul' := fun γ τ => Homeomorph.ext (hf n γ τ) },
    ⟨⟨fun n γ => congrArg (fun x => X.suspensionMk n (x, 0)) (h.1 n γ), fun n m γ τ t p => ?_⟩,
      fun _ _ _ _ => rfl⟩, fun act' h' => funext fun n => MonoidHom.ext fun γ =>
        Homeomorph.ext fun p => ?_⟩
  · induction p using Quot.ind with
    | _ p => exact (hiter n m _ _ p.2).trans ((congrArg (fun y => X.suspensionMk (n + m) (y, p.2))
        (h.2 n m γ τ t p.1)).trans (congrArg (f (n + m) _) (hiter n m t p.1 p.2)).symm)
  · induction p using Quot.ind with
    | _ p => exact h'.2 n γ p.1 p.2

end Symmetric

end SequentialSpectrum
