import Canon.AlgebraicTopology.StableHomotopy.Smash
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# Tests for the smash product of a spectrum with a space

The spaces of `X ∧ Z` are the smash products `X_n ∧ Z`: the classes of two points of `X_n × Z`
agree exactly when the points are equal or both lie in the wedge, and the topology is the quotient
topology. The structure maps act on the factor `X_n`. Examples: `X ∧ S⁰` is `X`, the smash product
with a point is the point spectrum, and `S ∧ Z` is the suspension spectrum of `Z`
(Freed–Hopkins, Example 6.4).
-/

namespace SequentialSpectrum

universe u v

open CategoryTheory
open scoped unitInterval

section Levels

variable (X : SequentialSpectrum.{u}) (Z : Type v) [TopologicalSpace Z] (z₀ : Z)

/-- Every point of `X_n ∧ Z` is the class of a point of `X_n × Z`. -/
theorem smashMk_surjective (n : ℕ) : Function.Surjective (X.smashMk Z z₀ n) :=
  Quot.mk_surjective

/-- Two points of `X_n × Z` have the same class in `X_n ∧ Z` exactly when they are equal or both
lie in the wedge `{base} × Z ∪ X_n × {z₀}`. -/
theorem smashMk_eq_smashMk_iff (n : ℕ) (p q : X.space n × Z) :
    X.smashMk Z z₀ n p = X.smashMk Z z₀ n q ↔
      p = q ∨ ((p.1 = X.base n ∨ p.2 = z₀) ∧ (q.1 = X.base n ∨ q.2 = z₀)) := by
  classical
  constructor
  · intro h
    let f : X.space n × Z → Option (X.space n × Z) := fun r =>
      if r.1 = X.base n ∨ r.2 = z₀ then none else some r
    have hf : ∀ a b : X.space n × Z,
        (X.IsCollapsed Z {z₀} n a ∧ X.IsCollapsed Z {z₀} n b) → f a = f b := by
      intro a b hab
      have ha : a.1 = X.base n ∨ a.2 = z₀ := hab.1
      have hb : b.1 = X.base n ∨ b.2 = z₀ := hab.2
      simp only [f, if_pos ha, if_pos hb]
    have key : f p = f q := congrArg (Quot.lift f hf) h
    by_cases hp : p.1 = X.base n ∨ p.2 = z₀
    · by_cases hq : q.1 = X.base n ∨ q.2 = z₀
      · exact Or.inr ⟨hp, hq⟩
      · simp only [f, if_pos hp, if_neg hq, reduceCtorEq] at key
    · by_cases hq : q.1 = X.base n ∨ q.2 = z₀
      · simp only [f, if_neg hp, if_pos hq, reduceCtorEq] at key
      · simp only [f, if_neg hp, if_neg hq, Option.some.injEq] at key
        exact Or.inl key
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · exact Quot.sound ⟨hp, hq⟩

/-- The base point of `X_n ∧ Z` is the class of the pair of base points. -/
theorem smash_base (n : ℕ) : (X.smash Z z₀).base n = X.smashMk Z z₀ n (X.base n, z₀) :=
  rfl

/-- The points `(base, z)` go to the base point of `X_n ∧ Z`. -/
theorem smashMk_base_left (n : ℕ) (z : Z) :
    X.smashMk Z z₀ n (X.base n, z) = (X.smash Z z₀).base n :=
  (X.smashMk_eq_smashMk_iff Z z₀ n _ _).2 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)

/-- The points `(x, z₀)` go to the base point of `X_n ∧ Z`. -/
theorem smashMk_base_right (n : ℕ) (x : X.space n) :
    X.smashMk Z z₀ n (x, z₀) = (X.smash Z z₀).base n :=
  (X.smashMk_eq_smashMk_iff Z z₀ n _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)

/-- A point of `X_n × Z` outside the wedge does not go to the base point of `X_n ∧ Z`. -/
theorem smashMk_ne_base (n : ℕ) {x : X.space n} {z : Z} (hx : x ≠ X.base n) (hz : z ≠ z₀) :
    X.smashMk Z z₀ n (x, z) ≠ (X.smash Z z₀).base n := fun h =>
  ((X.smashMk_eq_smashMk_iff Z z₀ n _ _).1 h).elim (fun e => hx (congrArg Prod.fst e))
    fun e => e.1.elim hx hz

/-- The topology of `X_n ∧ Z` is the quotient topology of `X_n × Z`. -/
theorem smashMk_isQuotientMap (n : ℕ) : Topology.IsQuotientMap (X.smashMk Z z₀ n) :=
  isQuotientMap_quot_mk

/-- The structure maps of `X ∧ Z` are those of `X` on the first factor:
`s_n (t, [x, z]) = [s_n (t, x), z]`. -/
theorem smash_structMap_smashMk (n : ℕ) (t : I) (x : X.space n) (z : Z) :
    (X.smash Z z₀).structMap n (t, X.smashMk Z z₀ n (x, z)) =
      X.smashMk Z z₀ (n + 1) (X.structMap n (t, x), z) :=
  rfl

end Levels

section SmashBool

variable (X : SequentialSpectrum.{u})

/-- The map `X ∧ S⁰ → X` sending `[x, true]` to `x`, where `S⁰` is the two-point space with base
point `false`. -/
def smashBoolHom : X.smash Bool false ⟶ X where
  app n := ⟨Quot.lift (fun p : X.space n × Bool => if p.2 then p.1 else X.base n) (by
      have key (r : X.space n × Bool) (hr : X.IsCollapsed Bool {false} n r) :
          (if r.2 then r.1 else X.base n) = X.base n := by
        obtain ⟨x, b⟩ := r
        cases b
        · rfl
        · exact hr.resolve_right (by simp)
      exact fun p q h => (key p h.1).trans (key q h.2).symm),
    continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun b => by
      cases b
      · exact continuous_const
      · exact continuous_id)⟩
  app_base n := rfl
  app_structMap n t := Quot.ind fun ⟨x, b⟩ => by
    cases b
    · exact (X.structMap_base n t).symm
    · rfl

/-- The map `X → X ∧ S⁰` sending `x` to `[x, true]`. -/
def smashBoolInv : X ⟶ X.smash Bool false where
  app n := ⟨fun x => X.smashMk Bool false n (x, true),
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩
  app_base n := X.smashMk_base_left Bool false n true
  app_structMap _ _ _ := rfl

/-- The smash product `X ∧ S⁰` with the two-point space is isomorphic to `X`. -/
def smashBoolIso : X.smash Bool false ≅ X where
  hom := X.smashBoolHom
  inv := X.smashBoolInv
  hom_inv_id := hom_ext fun n => Quot.ind fun ⟨x, b⟩ => by
    cases b
    · exact (X.smashMk_base_left Bool false n true).trans
        (X.smashMk_base_right Bool false n x).symm
    · rfl
  inv_hom_id := hom_ext fun n x => rfl

/-- The isomorphism `X ∧ S⁰ ≅ X` sends the class `[x, true]` to `x`. -/
theorem smashBoolIso_hom_smashMk_true (n : ℕ) (x : X.space n) :
    Hom.app X.smashBoolIso.hom n (X.smashMk Bool false n (x, true)) = x :=
  rfl

/-- The unit law of the smash product: `X ∧ S⁰` is isomorphic to `X` by an isomorphism of spectra
that sends every class `[x, true]` to `x`. -/
theorem exists_iso_smash_bool_apply :
    ∃ e : X.smash Bool false ≅ X,
      ∀ (n : ℕ) (x : X.space n), Hom.app e.hom n (X.smashMk Bool false n (x, true)) = x :=
  ⟨X.smashBoolIso, X.smashBoolIso_hom_smashMk_true⟩

end SmashBool

section SmashPoint

variable (X : SequentialSpectrum.{u})

/-- Every space of the smash product of a spectrum with a one-point space is a point. -/
instance smash_punit_subsingleton (n : ℕ) :
    Subsingleton ((X.smash PUnit.{1} PUnit.unit).space n) :=
  ⟨fun a b => by
    obtain ⟨p, rfl⟩ := X.smashMk_surjective PUnit.{1} PUnit.unit n a
    obtain ⟨q, rfl⟩ := X.smashMk_surjective PUnit.{1} PUnit.unit n b
    exact (X.smashMk_eq_smashMk_iff PUnit.{1} PUnit.unit n p q).2 (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)⟩

/-- The smash product of a spectrum with a one-point space is the point spectrum. -/
def smashPUnitIso : X.smash PUnit.{1} PUnit.unit ≅ pointSpectrum.{u} where
  hom := toPointSpectrum _
  inv :=
    { app := fun n => ContinuousMap.const _ ((X.smash PUnit.{1} PUnit.unit).base n)
      app_base := fun _ => rfl
      app_structMap := fun n t _ => ((X.smash PUnit.{1} PUnit.unit).structMap_base n t).symm }
  hom_inv_id := hom_ext fun _ _ => Subsingleton.elim _ _
  inv_hom_id := hom_ext fun _ _ => rfl

/-- The homotopy groups of the smash product of a spectrum with a one-point space are trivial. -/
theorem smash_punit_homotopyGroup_subsingleton (n : ℤ) :
    Subsingleton ((X.smash PUnit.{1} PUnit.unit).homotopyGroup n) :=
  (homotopyGroupEquivOfIso (toHomotopyCategory.mapIso X.smashPUnitIso) n).subsingleton

end SmashPoint

/-- The spaces `S^n ∧ S⁰` of the sphere spectrum are Hausdorff. -/
theorem sphereSpectrum_t2Space (n : ℕ) : T2Space (sphereSpectrum.{u}.space n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hresp : ∀ p q : (Fin 0 → I) × ULift.{u} Bool,
        (smashSphereSetoid 0 (ULift.{u} Bool) ⟨false⟩) p q → p.2.down = q.2.down := by
      rintro p q (rfl | ⟨hp, hq⟩)
      · rfl
      · have key : ∀ r : (Fin 0 → I) × ULift.{u} Bool,
            r ∈ smashSphereCollapsed 0 (ULift.{u} Bool) ⟨false⟩ → r.2.down = false := by
          rintro r (⟨i, -⟩ | hr)
          · exact i.elim0
          · exact congrArg ULift.down hr
        rw [key p hp, key q hq]
    refine T2Space.of_injective_continuous
      (f := Quotient.lift (fun p : (Fin 0 → I) × ULift.{u} Bool => p.2.down) hresp) ?_
      ((continuous_uliftDown.comp continuous_snd).quotient_lift hresp)
    intro x y h
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        obtain ⟨u, ⟨b⟩⟩ := p
        obtain ⟨v, ⟨c⟩⟩ := q
        have hbc : b = c := h
        subst hbc
        exact congrArg (Quotient.mk _) (Prod.ext (Subsingleton.elim u v) rfl)
  · exact SmashSphere.t2Space_bool hn

section Values

/-- The group `π_0` of the smash product `S ∧ S⁰` of the sphere spectrum with the two-point space
is not trivial, as it is that of the sphere spectrum. -/
theorem sphereSpectrum_smash_bool_homotopyGroup_nontrivial :
    Nontrivial ((sphereSpectrum.{u}.smash Bool false).homotopyGroup 0) :=
  (homotopyGroupEquivOfIso (toHomotopyCategory.mapIso sphereSpectrum.{u}.smashBoolIso)
    0).nontrivial

/-- The smash products of the sphere spectrum with the two-point space and with a point are not
isomorphic in the homotopy category of spectra. -/
theorem isEmpty_iso_smash_bool_smash_punit :
    IsEmpty (toHomotopyCategory.obj (sphereSpectrum.{u}.smash Bool false) ≅
      toHomotopyCategory.obj (sphereSpectrum.{u}.smash PUnit.{1} PUnit.unit)) :=
  ⟨fun e =>
    have := sphereSpectrum_smash_bool_homotopyGroup_nontrivial.{u}
    have := sphereSpectrum.{u}.smash_punit_homotopyGroup_subsingleton 0
    not_subsingleton ((sphereSpectrum.{u}.smash Bool false).homotopyGroup 0)
      (homotopyGroupEquivOfIso e 0).subsingleton⟩

end Values

section Functoriality

variable {X Y W : SequentialSpectrum.{u}} (Z : Type v) [TopologicalSpace Z] (z₀ : Z)

/-- The map `X ∧ Z → Y ∧ Z` induced by a map `f : X → Y` sends `[x, z]` to `[f x, z]`. -/
theorem smashPairMap_smashMk (f : X ⟶ Y) (n : ℕ) (x : X.space n) (z : Z) :
    Hom.app (smashPairMap Z {z₀} f z₀ : X.smash Z z₀ ⟶ Y.smash Z z₀) n (X.smashMk Z z₀ n (x, z)) =
      Y.smashMk Z z₀ n (Hom.app f n x, z) :=
  rfl

/-- The map induced on smash products by an identity map is the identity. -/
theorem smashPairMap_id : (smashPairMap Z {z₀} (𝟙 X) z₀ : X.smash Z z₀ ⟶ X.smash Z z₀) = 𝟙 _ :=
  hom_ext fun _ => Quot.ind fun _ => rfl

/-- The map induced on smash products by a composite is the composite of the induced maps. -/
theorem smashPairMap_comp (f : X ⟶ Y) (g : Y ⟶ W) :
    (smashPairMap Z {z₀} (f ≫ g) z₀ : X.smash Z z₀ ⟶ W.smash Z z₀) =
      smashPairMap Z {z₀} f z₀ ≫ smashPairMap Z {z₀} g z₀ :=
  hom_ext fun _ => Quot.ind fun _ => rfl

/-- The isomorphism `X ∧ S⁰ ≅ X` is natural in `X`. -/
theorem smashBoolIso_naturality (f : X ⟶ Y) :
    smashPairMap Bool {false} f false ≫ Y.smashBoolIso.hom = X.smashBoolIso.hom ≫ f :=
  hom_ext fun n => Quot.ind fun ⟨x, b⟩ => by
    cases b
    · exact (f.app_base n).symm
    · rfl

end Functoriality

section SmashSphereSpectrum

variable (Z : Type u) [TopologicalSpace Z] (z₀ : Z)

/-- The map `(I^n × S⁰) × Z → S^n ∧ Z` sending `((u, true), z)` to `[u, z]` and `((u, false), z)`
to the base point. -/
def sphereSmashFun (n : ℕ) (p : ((Fin n → I) × ULift.{u} Bool) × Z) : SmashSphere n Z z₀ :=
  if p.1.2.down then SmashSphere.mk p.1.1 p.2 else SmashSphere.base n Z z₀

theorem continuous_sphereSmashFun (n : ℕ) : Continuous (sphereSmashFun Z z₀ n) := by
  have h : Continuous fun w : ((Fin n → I) × Z) × ULift.{u} Bool =>
      if w.2.down then (SmashSphere.mk w.1.1 w.1.2 : SmashSphere n Z z₀)
      else SmashSphere.base n Z z₀ :=
    continuous_prod_of_discrete_right.2 fun b => by
      rcases b with ⟨_ | _⟩
      · exact continuous_const
      · exact continuous_quotient_mk'
  exact h.comp (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
    (continuous_snd.comp continuous_fst))

omit [TopologicalSpace Z] in
theorem sphereSmashFun_of_collapsed (n : ℕ) (q : (Fin n → I) × ULift.{u} Bool) (z : Z)
    (h : q ∈ smashSphereCollapsed n (ULift.{u} Bool) ⟨false⟩ ∨ z = z₀) :
    sphereSmashFun Z z₀ n (q, z) = SmashSphere.base n Z z₀ := by
  obtain ⟨u, ⟨b⟩⟩ := q
  cases b
  · rfl
  · refine Quotient.sound (Or.inr ⟨?_, Or.inr rfl⟩)
    rcases h with (hu | hb) | hz
    · exact Or.inl hu
    · exact absurd (show true = false from congrArg ULift.down hb) (by decide)
    · exact Or.inr hz

/-- The map `(S^n ∧ S⁰) ∧ Z → S^n ∧ Z` sending `[[u, true], z]` to `[u, z]`. -/
def sphereSmashLevel (n : ℕ) : C((sphereSpectrum.{u}.smash Z z₀).space n, SmashSphere n Z z₀) where
  toFun := Quot.lift (fun p : sphereSpectrum.{u}.space n × Z =>
      Quotient.liftOn p.1 (fun q => sphereSmashFun Z z₀ n (q, p.2)) (by
        rintro q q' (rfl | ⟨hq, hq'⟩)
        · rfl
        · rw [sphereSmashFun_of_collapsed Z z₀ n q p.2 (Or.inl hq),
            sphereSmashFun_of_collapsed Z z₀ n q' p.2 (Or.inl hq')])) (by
    have key : ∀ r : sphereSpectrum.{u}.space n × Z,
        sphereSpectrum.{u}.IsCollapsed Z {z₀} n r →
        Quotient.liftOn r.1 (fun q => sphereSmashFun Z z₀ n (q, r.2)) (by
          rintro q q' (rfl | ⟨hq, hq'⟩)
          · rfl
          · rw [sphereSmashFun_of_collapsed Z z₀ n q r.2 (Or.inl hq),
              sphereSmashFun_of_collapsed Z z₀ n q' r.2 (Or.inl hq')]) =
          SmashSphere.base n Z z₀ := by
      rintro ⟨s, z⟩ hr
      induction s using Quotient.inductionOn with
      | _ q =>
        rcases hr with hs | hz
        · have hq : Quotient.mk (smashSphereSetoid n (ULift.{u} Bool) ⟨false⟩) q =
              Quotient.mk _ ((fun _ => 0), ⟨false⟩) := hs
          rcases Quotient.exact hq with rfl | ⟨h, -⟩
          · rfl
          · exact sphereSmashFun_of_collapsed Z z₀ n q z (Or.inl h)
        · exact sphereSmashFun_of_collapsed Z z₀ n q z (Or.inr hz)
    exact fun p p' h => (key p h.1).trans (key p' h.2).symm)
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    have : T2Space (SmashSphere n (ULift.{u} Bool) ⟨false⟩) := sphereSpectrum_t2Space n
    let π : (Fin n → I) × ULift.{u} Bool → SmashSphere n (ULift.{u} Bool) ⟨false⟩ :=
      Quotient.mk (smashSphereSetoid n (ULift.{u} Bool) ⟨false⟩)
    have hπ : Continuous π := continuous_quotient_mk'
    have hq : Topology.IsQuotientMap (Prod.map π (id : Z → Z)) :=
      (hπ.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap
        (hπ.prodMap continuous_id)
        (Function.Surjective.prodMap Quotient.mk_surjective Function.surjective_id)
    exact hq.continuous_iff.2 (continuous_sphereSmashFun Z z₀ n)

/-- The map `(S^n ∧ S⁰) ∧ Z → S^n ∧ Z` on a class: `[[u, b], z]` goes to `[u, z]` when `b` is
`true` and to the base point otherwise. -/
theorem sphereSmashLevel_mk (n : ℕ) (u : Fin n → I) (b : Bool) (z : Z) :
    sphereSmashLevel Z z₀ n (sphereSpectrum.{u}.smashMk Z z₀ n (SmashSphere.mk u ⟨b⟩, z)) =
      if b then SmashSphere.mk u z else SmashSphere.base n Z z₀ :=
  rfl

/-- The map `S^n ∧ Z → (S^n ∧ S⁰) ∧ Z` sending `[u, z]` to `[[u, true], z]`. -/
def sphereSmashLevelInv (n : ℕ) :
    C(SmashSphere n Z z₀, (sphereSpectrum.{u}.smash Z z₀).space n) where
  toFun := Quotient.lift (fun q : (Fin n → I) × Z =>
      sphereSpectrum.{u}.smashMk Z z₀ n (SmashSphere.mk q.1 ⟨true⟩, q.2)) (by
    have key : ∀ r : (Fin n → I) × Z, r ∈ smashSphereCollapsed n Z z₀ →
        sphereSpectrum.{u}.smashMk Z z₀ n (SmashSphere.mk r.1 ⟨true⟩, r.2) =
          (sphereSpectrum.{u}.smash Z z₀).base n := by
      rintro ⟨v, z⟩ (hv | hz)
      · exact Quot.sound ⟨Or.inl (Quotient.sound (Or.inr ⟨Or.inl hv, Or.inr rfl⟩)), Or.inl rfl⟩
      · exact Quot.sound ⟨Or.inr hz, Or.inl rfl⟩
    rintro q q' (rfl | ⟨hq, hq'⟩)
    · rfl
    · exact (key q hq).trans (key q' hq').symm)
  continuous_toFun := Continuous.quotient_lift
    ((sphereSpectrum.{u}.smashMk_isQuotientMap Z z₀ n).continuous.comp
      ((continuous_quotient_mk'.comp (continuous_fst.prodMk continuous_const)).prodMk
        continuous_snd)) _

/-- The smash product `S ∧ Z` of the sphere spectrum with a pointed space `Z` is the suspension
spectrum of `Z` (Freed–Hopkins, Example 6.4). -/
def sphereSpectrumSmashIso : sphereSpectrum.{u}.smash Z z₀ ≅ suspensionSpectrum Z z₀ where
  hom :=
    { app := sphereSmashLevel Z z₀
      app_base := fun _ => rfl
      app_structMap := fun n t => Quot.ind fun ⟨s, z⟩ => by
        induction s using Quotient.inductionOn with
        | _ q =>
          obtain ⟨v, ⟨b⟩⟩ := q
          cases b
          · exact ((suspensionSpectrum Z z₀).structMap_base n t).symm
          · rfl }
  inv :=
    { app := sphereSmashLevelInv Z z₀
      app_base := fun n => Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩
      app_structMap := fun n t x => by
        induction x using Quotient.inductionOn with
        | _ q => rfl }
  hom_inv_id := hom_ext fun n => Quot.ind fun ⟨s, z⟩ => by
    induction s using Quotient.inductionOn with
    | _ q =>
      obtain ⟨v, ⟨b⟩⟩ := q
      cases b
      · exact Quot.sound ⟨Or.inr rfl, Or.inl (Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩))⟩
      · rfl
  inv_hom_id := hom_ext fun n x => by
    induction x using Quotient.inductionOn with
    | _ q => rfl

end SmashSphereSpectrum

end SequentialSpectrum
