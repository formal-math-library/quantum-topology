import Canon.AlgebraicTopology.StableHomotopy.HomotopyOrbits
import Canon.Lemmas.StableHomotopy.HomotopyRetract
import Canon.Lemmas.MilnorJoin.Principal
import Canon.Lemmas.StableHomotopy.LevelZero
import Canon.Lemmas.StableHomotopy.SmashSpace
import Canon.Lemmas.Topology.CompactOpenSlice
import Canon.Lemmas.FoundationalLemmas.HomotopyFixedPoints.Equivariance
import Canon.Lemmas.FoundationalLemmas.HomotopyFixedPoints.Values
import Canon.Lemmas.FoundationalLemmas.HomotopyOrbits.Properties

/-!
# Tests for the homotopy orbit spectrum and the pre-homotopy-fixed-point spectrum

For the homotopy orbits `X_{hG}`: the classes `[e, x]` satisfy `[g • e, g • x] = [e, x]` and
`[e, base] = base` and nothing more, so that `EG₊ ∧_G X_n` is the smash product `X_n ∧ EG₊` modulo
the diagonal action; each `X_n` embeds in it as the fibre over a point of `EG`, and for a trivial
action the points other than the base point are the pairs of a point of `BG` and a point of `X_n`;
the construction is functorial; a spectrum with the trivial action is a retract of its homotopy
orbits; and for the trivial group `X → X_{hG}` is a weak equivalence.

For the pre-homotopy fixed points `X^{h'G}`: restriction to `EG` is a homeomorphism from the space
of base point preserving equivariant maps `EG₊ → X_n` onto the `n`-th space; the construction is
functorial; for a trivial action the `n`-th space is the space of maps `BG → X_n`, and the
spectrum is a retract of its pre-homotopy fixed points; for the trivial group `X → X^{h'G}` is a
weak equivalence; and on a discrete level the homotopy fixed points are the fixed points.

Both have their universal properties: maps out of `X_{hG}` are the balanced families of maps out
of `EG × X_n`, and maps into `X^{h'G}` are the equivariant families of maps out of `EG × A_n`; for
a trivial action `A_{hG}` is `A ∧ BG₊`.

Both are computed on the integers with the sign action of `ℤ/2`, placed in level `0`; for `EG₊`
in level `0` the identity of `EG` is a homotopy fixed point, although only the base point is
fixed.
-/

namespace GSpectrum

universe u

open CategoryTheory
open scoped unitInterval

variable {G : Type u} [Group G] [TopologicalSpace G] (X : GSpectrum.{u} G)

/-! ### The space `EG` -/

/-- The space `EG` of both constructions, Milnor's infinite join, is contractible. -/
theorem contractibleSpace_milnorJoin : ContractibleSpace (MilnorJoin G) :=
  inferInstance

/-- The group acts freely on `EG`: an element that fixes a point is the unit. -/
theorem eq_one_of_smul_milnorJoin_eq (g : G) (e : MilnorJoin G) (h : g • e = e) : g = 1 :=
  MilnorJoin.eq_one_of_smul_eq h

/-! ### Homotopy orbits -/

/-- The class `[e, x]` of a pair in the homotopy orbit space `EG₊ ∧_G X_n`. -/
noncomputable def orbitMk (n : ℕ) (e : MilnorJoin G) (x : X.space n) : X.homotopyOrbits.space n :=
  Quot.mk _ (e, x)

/-- The relation defining the homotopy orbit space is an equivalence relation. -/
theorem homotopyOrbitRel_equivalence (n : ℕ) : Equivalence (X.HomotopyOrbitRel n) where
  refl p := Or.inl ⟨1, one_smul G p.1, X.act_one n p.2⟩
  symm := by
    rintro p q (⟨g, he, hx⟩ | ⟨hp, hq⟩)
    · refine Or.inl ⟨g⁻¹, ?_, ?_⟩
      · rw [← he, inv_smul_smul]
      · rw [← hx, ← X.act_mul, inv_mul_cancel, X.act_one]
    · exact Or.inr ⟨hq, hp⟩
  trans := by
    rintro p q r (⟨g, he, hx⟩ | ⟨hp, hq⟩) (⟨g', he', hx'⟩ | ⟨hq', hr⟩)
    · refine Or.inl ⟨g' * g, ?_, ?_⟩
      · rw [mul_smul, he, he']
      · rw [X.act_mul, hx, hx']
    · refine Or.inr ⟨?_, hr⟩
      rw [← X.act_one n p.2, ← inv_mul_cancel g, X.act_mul, hx, hq', X.act_base]
    · refine Or.inr ⟨hp, ?_⟩
      rw [← hx', hq, X.act_base]
    · exact Or.inr ⟨hp, hr⟩

/-- Two pairs have the same class in `EG₊ ∧_G X_n` exactly when they are translates of each other
under the diagonal action, or both lie over the base point: no further identification is made. -/
theorem orbitMk_eq_orbitMk_iff {n : ℕ} {e e' : MilnorJoin G} {x x' : X.space n} :
    X.orbitMk n e x = X.orbitMk n e' x' ↔
      (∃ g : G, g • e = e' ∧ X.act n g x = x') ∨ (x = X.base n ∧ x' = X.base n) :=
  ⟨fun h => (X.homotopyOrbitRel_equivalence n).eqvGen_iff.1 (Quot.eqvGen_exact h), fun h =>
    Quot.sound h⟩

/-- The smash product is taken over `G`: `[g • e, g • x] = [e, x]`. -/
theorem orbitMk_smul (n : ℕ) (g : G) (e : MilnorJoin G) (x : X.space n) :
    X.orbitMk n (g • e) (X.act n g x) = X.orbitMk n e x :=
  (X.orbitMk_eq_orbitMk_iff.2 (Or.inl ⟨g, rfl, rfl⟩)).symm

/-- The smash product is taken over `G`, in the balanced form: `[g⁻¹ • e, x] = [e, g • x]`. -/
theorem orbitMk_inv_smul (n : ℕ) (g : G) (e : MilnorJoin G) (x : X.space n) :
    X.orbitMk n (g⁻¹ • e) x = X.orbitMk n e (X.act n g x) := by
  rw [← X.orbitMk_smul n g (g⁻¹ • e) x, smul_inv_smul]

/-- All the pairs `(e, base)` are collapsed to the base point. -/
theorem orbitMk_base (n : ℕ) (e : MilnorJoin G) :
    X.orbitMk n e (X.base n) = X.homotopyOrbits.base n :=
  Quot.sound (Or.inr ⟨rfl, rfl⟩)

/-- Only the pairs `(e, base)` are collapsed to the base point. -/
theorem orbitMk_eq_base_iff {n : ℕ} {e : MilnorJoin G} {x : X.space n} :
    X.orbitMk n e x = X.homotopyOrbits.base n ↔ x = X.base n := by
  refine ⟨fun h => ?_, fun h => h ▸ X.orbitMk_base n e⟩
  rcases X.orbitMk_eq_orbitMk_iff.1 h with ⟨g, -, hx⟩ | ⟨hx, -⟩
  · rw [← X.act_one n x, ← inv_mul_cancel g, X.act_mul, hx, X.act_base]
  · exact hx

/-- Every point of `EG₊ ∧_G X_n` is a class `[e, x]`. -/
theorem exists_orbitMk (n : ℕ) (y : X.homotopyOrbits.space n) : ∃ e x, X.orbitMk n e x = y :=
  Quot.inductionOn y fun p => ⟨p.1, p.2, rfl⟩

/-- The classes `[e, x]` depend continuously on the pair, and the homotopy orbit space has the
quotient topology. -/
theorem isQuotientMap_orbitMk (n : ℕ) :
    Topology.IsQuotientMap fun p : MilnorJoin G × X.space n => X.orbitMk n p.1 p.2 :=
  isQuotientMap_quot_mk

/-- The space `X_n` embeds in `EG₊ ∧_G X_n` as the fibre over any point `e` of `EG`: the action
of `G` on `EG` is free, so `[e, x] = [e, y]` only if `x = y`. -/
theorem orbitMk_injective (n : ℕ) (e : MilnorJoin G) : Function.Injective (X.orbitMk n e) := by
  intro x y h
  rcases X.orbitMk_eq_orbitMk_iff.1 h with ⟨g, he, hx⟩ | ⟨hx, hy⟩
  · rw [← hx, MilnorJoin.eq_one_of_smul_eq he, X.act_one]
  · rw [hx, hy]

/-- The homotopy orbit space is the smash product of `EG₊` and `X_n` taken over `G`: two pairs
have the same class in it exactly when their classes in the smash product `X_n ∧ EG₊`, where `EG₊`
is `EG` with a disjoint base point, are translates of each other under the diagonal action. -/
theorem orbitMk_eq_orbitMk_iff_smashMk {n : ℕ} {e e' : MilnorJoin G} {x x' : X.space n} :
    X.orbitMk n e x = X.orbitMk n e' x' ↔ ∃ g : G,
      X.toSequentialSpectrum.smashMk (MilnorJoin G ⊕ PUnit.{u + 1}) (Sum.inr PUnit.unit) n
          (X.act n g x, Sum.inl (g • e)) =
        X.toSequentialSpectrum.smashMk (MilnorJoin G ⊕ PUnit.{u + 1}) (Sum.inr PUnit.unit) n
          (x', Sum.inl e') := by
  have hc : ∀ (y : X.space n) (a : MilnorJoin G),
      X.toSequentialSpectrum.IsCollapsed (MilnorJoin G ⊕ PUnit.{u + 1}) {Sum.inr PUnit.unit} n
        (y, Sum.inl a) ↔ y = X.base n := fun y a =>
    ⟨fun h => h.resolve_right (by simp), Or.inl⟩
  have hb : ∀ g : G, X.act n g x = X.base n ↔ x = X.base n := fun g =>
    ⟨fun h => by rw [← X.act_one n x, ← inv_mul_cancel g, X.act_mul, h, X.act_base],
      fun h => by rw [h, X.act_base]⟩
  have key : ∀ g : G, (X.toSequentialSpectrum.smashMk (MilnorJoin G ⊕ PUnit.{u + 1})
      (Sum.inr PUnit.unit) n (X.act n g x, Sum.inl (g • e)) =
        X.toSequentialSpectrum.smashMk (MilnorJoin G ⊕ PUnit.{u + 1}) (Sum.inr PUnit.unit) n
          (x', Sum.inl e')) ↔ (g • e = e' ∧ X.act n g x = x') ∨ (x = X.base n ∧ x' = X.base n) := by
    intro g
    refine (X.toSequentialSpectrum.smashSpace_mk_eq_mk_iff _ _ n _ _).trans ?_
    rw [hc, hc, hb, Prod.mk.injEq, Sum.inl.injEq, and_comm]
  rw [X.orbitMk_eq_orbitMk_iff]
  constructor
  · rintro (⟨g, he, hx⟩ | h)
    · exact ⟨g, (key g).2 (Or.inl ⟨he, hx⟩)⟩
    · exact ⟨1, (key 1).2 (Or.inr h)⟩
  · rintro ⟨g, hg⟩
    exact ((key g).1 hg).imp (fun h => ⟨g, h⟩) id

/-- The structure maps of the homotopy orbit spectrum: `(t, [e, x]) ↦ [e, s_n (t, x)]`. -/
theorem homotopyOrbits_structMap_orbitMk (n : ℕ) (t : I) (e : MilnorJoin G) (x : X.space n) :
    X.homotopyOrbits.structMap n (t, X.orbitMk n e x) =
      X.orbitMk (n + 1) e (X.structMap n (t, x)) := rfl

/-- For a spectrum `A` with the trivial action, the `n`-th space of the homotopy orbits is
`BG₊ ∧ A_n`: away from the base point a class `[e, x]` is the pair of the point of `BG` under `e`
and the point `x`. -/
theorem orbitMk_trivial_eq_iff (A : SequentialSpectrum.{u}) {n : ℕ} {e e' : MilnorJoin G}
    {x x' : A.space n} :
    ((trivial G).obj A).orbitMk n e x = ((trivial G).obj A).orbitMk n e' x' ↔
      (MilnorJoin.proj G e = MilnorJoin.proj G e' ∧ x = x') ∨
        (x = A.base n ∧ x' = A.base n) := by
  refine ((trivial G).obj A).orbitMk_eq_orbitMk_iff.trans (or_congr ⟨?_, ?_⟩ Iff.rfl)
  · rintro ⟨g, he, hx⟩
    exact ⟨(Quotient.sound ⟨g, he⟩ : MilnorJoin.proj G e' = MilnorJoin.proj G e).symm, hx⟩
  · rintro ⟨he, hx⟩
    obtain ⟨g, hg⟩ := Quotient.exact he.symm
    exact ⟨g, hg, hx⟩

/-- The map `X_{hG} → Y_{hG}` of homotopy orbit spectra induced by a map of naive `G`-spectra:
`[e, x] ↦ [e, f x]`. -/
noncomputable def homotopyOrbitsMap {X Y : GSpectrum.{u} G} (f : X ⟶ Y) :
    X.homotopyOrbits ⟶ Y.homotopyOrbits where
  app n := ⟨Quot.map
      (fun p : MilnorJoin G × X.space n => (p.1, SequentialSpectrum.Hom.app f.hom n p.2))
      (fun p _ h => h.imp
        (fun ⟨g, he, hx⟩ => ⟨g, he, (f.hom_act n g p.2).symm.trans
          (congrArg (SequentialSpectrum.Hom.app f.hom n) hx)⟩)
        (fun ⟨hp, hq⟩ => ⟨(congrArg (SequentialSpectrum.Hom.app f.hom n) hp).trans
          (f.hom.app_base n), (congrArg (SequentialSpectrum.Hom.app f.hom n) hq).trans
          (f.hom.app_base n)⟩)),
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_fst.prodMk
      ((SequentialSpectrum.Hom.app f.hom n).continuous.comp continuous_snd)))⟩
  app_base n := congrArg (Quot.mk _) (Prod.ext rfl (f.hom.app_base n))
  app_structMap n t := Quot.ind fun q =>
    congrArg (Quot.mk _) (Prod.ext rfl (f.hom.app_structMap n t q.2))

/-- The induced map on homotopy orbits, on classes. -/
theorem homotopyOrbitsMap_app_orbitMk {X Y : GSpectrum.{u} G} (f : X ⟶ Y) (n : ℕ)
    (e : MilnorJoin G) (x : X.space n) :
    SequentialSpectrum.Hom.app (homotopyOrbitsMap f) n (X.orbitMk n e x) =
      Y.orbitMk n e (SequentialSpectrum.Hom.app f.hom n x) := rfl

/-- Homotopy orbits take the identity to the identity. -/
theorem homotopyOrbitsMap_id : homotopyOrbitsMap (𝟙 X) = 𝟙 X.homotopyOrbits :=
  SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl

/-- Homotopy orbits take composites to composites. -/
theorem homotopyOrbitsMap_comp {X Y Z : GSpectrum.{u} G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homotopyOrbitsMap (f ≫ g) = homotopyOrbitsMap f ≫ homotopyOrbitsMap g :=
  SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl

/-- The inclusion `X → X_{hG}` of the underlying spectrum as the fibre over a point `e` of `EG`:
`x ↦ [e, x]`. -/
noncomputable def orbitsInclusion (e : MilnorJoin G) :
    X.toSequentialSpectrum ⟶ X.homotopyOrbits where
  app n := ⟨X.orbitMk n e, continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩
  app_base n := X.orbitMk_base n e
  app_structMap _ _ _ := rfl

/-- For a spectrum on which `G` acts trivially, the projection `X_{hG} → X`, `[e, x] ↦ x`,
induced by the map from `EG` to a point. -/
noncomputable def orbitsProjection (h : ∀ n g x, X.act n g x = x) :
    X.homotopyOrbits ⟶ X.toSequentialSpectrum where
  app n := ⟨Quot.lift (fun p : MilnorJoin G × X.space n => p.2) (fun p _ hpq => hpq.elim
      (fun ⟨g, _, hx⟩ => (h n g p.2).symm.trans hx) (fun ⟨hp, hq⟩ => hp.trans hq.symm)),
    continuous_quot_lift _ continuous_snd⟩
  app_base _ := rfl
  app_structMap _ _ := Quot.ind fun _ => rfl

/-- For every point `e` of `EG` the maps `x ↦ [e, x]` form a map of spectra from the underlying
spectrum: the structure maps of the homotopy orbits are induced by those of `X`. -/
theorem exists_hom_to_homotopyOrbits {G : Type} [Group G] [TopologicalSpace G]
    (X : GSpectrum.{0} G) (e : MilnorJoin G) :
    ∃ φ : X.toSequentialSpectrum ⟶ X.homotopyOrbits,
      ∀ n x, SequentialSpectrum.Hom.app φ n x = X.orbitMk n e x :=
  ⟨X.orbitsInclusion e, fun _ _ => rfl⟩

/-- A spectrum with the trivial action is a retract of its homotopy orbit spectrum. -/
theorem orbitsInclusion_orbitsProjection (h : ∀ n g x, X.act n g x = x) (e : MilnorJoin G) :
    X.orbitsInclusion e ≫ X.orbitsProjection h = 𝟙 X.toSequentialSpectrum := rfl

/-- For the trivial group the homotopy orbit spectrum is weakly equivalent to the spectrum: the
projection `X_{hG} → X` is a weak equivalence, because `EG` is contractible. -/
theorem weakEquivalences_orbitsProjection [Subsingleton G] (h : ∀ n g x, X.act n g x = x) :
    SequentialSpectrum.weakEquivalences (X.orbitsProjection h) := by
  obtain ⟨y, ⟨F⟩⟩ := (contractible_iff_id_nullhomotopic (MilnorJoin G)).1 inferInstance
  have hG : ∀ g : G, g = 1 := fun g => Subsingleton.elim g 1
  refine (SequentialSpectrum.weakEquivalences_of_retraction_of_homotopy
    (X.orbitsInclusion_orbitsProjection h y) (SequentialSpectrum.Homotopy.ofLevelwise
      (fun n => ⟨fun q => Quot.lift
          (fun p : MilnorJoin G × X.space n => X.orbitMk n (F (σ q.2, p.1)) p.2)
          (fun p p' hpp' => by
            rcases hpp' with ⟨g, he, hx⟩ | ⟨hp, hp'⟩
            · rw [hG g, one_smul] at he
              rw [hG g, X.act_one] at hx
              rw [he, hx]
            · rw [hp, hp', X.orbitMk_base, X.orbitMk_base]) q.1,
        isQuotientMap_quot_mk.continuous_lift_prod_left (continuous_quot_mk.comp
          ((F.continuous.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk
            (continuous_fst.comp continuous_fst))).prodMk (continuous_snd.comp continuous_fst)))⟩)
      (fun n r => X.orbitMk_base n _) (fun n s => Quot.ind fun _ _ => rfl)
      (fun n => Quot.ind fun p => ?_) (fun n => Quot.ind fun p => ?_))).2
  · show X.orbitMk n (F (σ 0, p.1)) p.2 = X.orbitMk n y p.2
    rw [unitInterval.symm_zero, F.apply_one]
    rfl
  · show X.orbitMk n (F (σ 1, p.1)) p.2 = X.orbitMk n p.1 p.2
    rw [unitInterval.symm_one, F.apply_zero]
    rfl

/-- For the trivial group every inclusion `X → X_{hG}` is a weak equivalence. -/
theorem weakEquivalences_orbitsInclusion [Subsingleton G] (e : MilnorJoin G) :
    SequentialSpectrum.weakEquivalences (X.orbitsInclusion e) :=
  have h : ∀ n g x, X.act n g x = x := fun n g x => by
    rw [Subsingleton.elim g 1, X.act_one]
  SequentialSpectrum.weakEquivalences_of_section (X.orbitsInclusion_orbitsProjection h e)
    (X.weakEquivalences_orbitsProjection h)

/-- Maps out of the homotopy orbit spectrum: continuous maps `EG × X_n → A_n` that are invariant
under the diagonal action, send `EG × {base}` to the base point and commute with the structure
maps come from exactly one map of spectra `X_{hG} → A`. -/
theorem existsUnique_homotopyOrbits_desc {A : SequentialSpectrum.{u}}
    (f : ∀ n, C(MilnorJoin G × X.space n, A.space n))
    (hact : ∀ n (g : G) (e : MilnorJoin G) x, f n (g • e, X.act n g x) = f n (e, x))
    (hbase : ∀ n (e : MilnorJoin G), f n (e, X.base n) = A.base n)
    (hstruct : ∀ n t (e : MilnorJoin G) x,
      f (n + 1) (e, X.structMap n (t, x)) = A.structMap n (t, f n (e, x))) :
    ∃! φ : X.homotopyOrbits ⟶ A,
      ∀ n e x, SequentialSpectrum.Hom.app φ n (X.orbitMk n e x) = f n (e, x) :=
  FoundationalLemmas.HomotopyOrbits.existsUnique_desc X f hact hbase hstruct

/-- Conversely, a map out of the homotopy orbit spectrum gives on `EG × X_n` a continuous family
that is invariant under the diagonal action, sends `EG × {base}` to the base point and commutes
with the structure maps. -/
theorem homotopyOrbits_hom_orbitMk {A : SequentialSpectrum.{u}} (φ : X.homotopyOrbits ⟶ A)
    (n : ℕ) :
    (Continuous fun p : MilnorJoin G × X.space n =>
        SequentialSpectrum.Hom.app φ n (X.orbitMk n p.1 p.2)) ∧
      (∀ (g : G) e x, SequentialSpectrum.Hom.app φ n (X.orbitMk n (g • e) (X.act n g x)) =
        SequentialSpectrum.Hom.app φ n (X.orbitMk n e x)) ∧
      (∀ e, SequentialSpectrum.Hom.app φ n (X.orbitMk n e (X.base n)) = A.base n) ∧
      ∀ t e x, SequentialSpectrum.Hom.app φ (n + 1)
          (X.orbitMk (n + 1) e (X.structMap n (t, x))) =
        A.structMap n (t, SequentialSpectrum.Hom.app φ n (X.orbitMk n e x)) :=
  FoundationalLemmas.HomotopyOrbits.desc_conditions X φ n

/-- For a spectrum `A` with the trivial action the homotopy orbit spectrum is `A ∧ BG₊`, the class
`[e, x]` going to the point `x` smashed with the point of `BG` under `e`. -/
theorem exists_iso_homotopyOrbits_trivial [IsTopologicalGroup G] (A : SequentialSpectrum.{u}) :
    ∃ i : ((trivial G).obj A).homotopyOrbits ≅
        A.smash (MilnorJoin.Base G ⊕ PUnit.{u + 1}) (Sum.inr PUnit.unit),
      ∀ n (e : MilnorJoin G) (x : A.space n),
        SequentialSpectrum.Hom.app i.hom n (((trivial G).obj A).orbitMk n e x) =
          A.smashMk (MilnorJoin.Base G ⊕ PUnit.{u + 1}) (Sum.inr PUnit.unit) n
            (x, Sum.inl (MilnorJoin.proj G e)) :=
  ⟨FoundationalLemmas.HomotopyOrbits.trivialIso A, fun n e x =>
    FoundationalLemmas.HomotopyOrbits.trivialIso_hom_cls A n e x⟩

/-! ### Pre-homotopy fixed points -/

/-- The points of `(X_n)^{hG}` are equivariant maps `EG → X_n`. -/
theorem preHomotopyFixedPoints_apply_smul {n : ℕ} (f : X.preHomotopyFixedPoints.space n) (g : G)
    (e : MilnorJoin G) : f.1 (g • e) = X.act n g (f.1 e) :=
  f.2 g e

/-- The base point of `(X_n)^{hG}` is the constant map to the base point. -/
theorem preHomotopyFixedPoints_base_apply (n : ℕ) (e : MilnorJoin G) :
    (X.preHomotopyFixedPoints.base n).1 e = X.base n := rfl

/-- The structure maps of the pre-homotopy-fixed-point spectrum apply those of `X` to the values of
a map: `(t, f) ↦ (e ↦ s_n (t, f e))`. -/
theorem preHomotopyFixedPoints_structMap_apply (n : ℕ) (t : I)
    (f : X.preHomotopyFixedPoints.space n) (e : MilnorJoin G) :
    (X.preHomotopyFixedPoints.structMap n (t, f)).1 e = X.structMap n (t, f.1 e) := rfl

/-- The source's form of the homotopy fixed point space: restriction to `EG` is a homeomorphism
from the space of the base point preserving equivariant maps `EG₊ → X_n`, where `EG₊` is `EG` with
a disjoint base point and the maps have the compact-open topology, onto the `n`-th space of the
pre-homotopy-fixed-point spectrum. -/
theorem isHomeomorph_restrict_pointed (n : ℕ) :
    IsHomeomorph (Y := X.preHomotopyFixedPoints.space n)
      fun F : {F : C(MilnorJoin G ⊕ PUnit.{u + 1}, X.space n) //
        F (Sum.inr PUnit.unit) = X.base n ∧
          ∀ (g : G) (e : MilnorJoin G), F (Sum.inl (g • e)) = X.act n g (F (Sum.inl e))} =>
      (⟨F.1.comp ⟨Sum.inl, continuous_inl⟩, F.2.2⟩ : X.preHomotopyFixedPoints.space n) := by
  refine Homeomorph.isHomeomorph (X := {F : C(MilnorJoin G ⊕ PUnit.{u + 1}, X.space n) //
        F (Sum.inr PUnit.unit) = X.base n ∧
          ∀ (g : G) (e : MilnorJoin G), F (Sum.inl (g • e)) = X.act n g (F (Sum.inl e))})
    (Y := X.preHomotopyFixedPoints.space n)
    { toFun := fun F => ⟨F.1.comp ⟨Sum.inl, continuous_inl⟩, F.2.2⟩
      invFun := fun f => ⟨⟨Sum.elim f.1 fun _ => X.base n, f.1.continuous.sumElim continuous_const⟩,
        rfl, f.2⟩
      left_inv := fun F => Subtype.ext (ContinuousMap.ext fun z => ?_)
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk
        ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk
        ((ContinuousMap.continuous_sumElim_const (X.base n)).comp continuous_subtype_val) _ }
  rcases z with e | ⟨⟩
  · rfl
  · exact F.2.1.symm

/-- The map `X^{h'G} → Y^{h'G}` of pre-homotopy-fixed-point spectra induced by a map `f` of naive
`G`-spectra: composition with `f`. -/
noncomputable def preHomotopyFixedPointsMap {X Y : GSpectrum.{u} G} (f : X ⟶ Y) :
    X.preHomotopyFixedPoints ⟶ Y.preHomotopyFixedPoints where
  app n := ⟨fun φ => ⟨(SequentialSpectrum.Hom.app f.hom n).comp φ.1, fun g e =>
      (congrArg (SequentialSpectrum.Hom.app f.hom n) (φ.2 g e)).trans (f.hom_act n g (φ.1 e))⟩,
    Continuous.subtype_mk ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val) _⟩
  app_base n := Subtype.ext (ContinuousMap.ext fun _ => f.hom.app_base n)
  app_structMap n t φ := Subtype.ext (ContinuousMap.ext fun e => f.hom.app_structMap n t (φ.1 e))

/-- The induced map on pre-homotopy fixed points, on values. -/
theorem preHomotopyFixedPointsMap_app_apply {X Y : GSpectrum.{u} G} (f : X ⟶ Y) (n : ℕ)
    (φ : X.preHomotopyFixedPoints.space n) (e : MilnorJoin G) :
    (SequentialSpectrum.Hom.app (preHomotopyFixedPointsMap f) n φ).1 e =
      SequentialSpectrum.Hom.app f.hom n (φ.1 e) := rfl

/-- Pre-homotopy fixed points take the identity to the identity. -/
theorem preHomotopyFixedPointsMap_id :
    preHomotopyFixedPointsMap (𝟙 X) = 𝟙 X.preHomotopyFixedPoints := rfl

/-- Pre-homotopy fixed points take composites to composites. -/
theorem preHomotopyFixedPointsMap_comp {X Y Z : GSpectrum.{u} G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    preHomotopyFixedPointsMap (f ≫ g) = preHomotopyFixedPointsMap f ≫ preHomotopyFixedPointsMap g :=
  rfl

/-- Evaluation at a point `e` of `EG`, a map of spectra `X^{h'G} → X`. -/
noncomputable def fixedPointsEval (e : MilnorJoin G) :
    X.preHomotopyFixedPoints ⟶ X.toSequentialSpectrum where
  app _ := ⟨fun f => f.1 e, (continuous_eval_const e).comp continuous_subtype_val⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- For a spectrum on which `G` acts trivially, the map `X → X^{h'G}` of constant maps, induced by
the map from `EG` to a point. -/
noncomputable def fixedPointsConst (h : ∀ n g x, X.act n g x = x) :
    X.toSequentialSpectrum ⟶ X.preHomotopyFixedPoints where
  app n := ⟨fun x => ⟨ContinuousMap.const _ x, fun g _ => (h n g x).symm⟩,
    Continuous.subtype_mk ContinuousMap.continuous_const' _⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- A spectrum with the trivial action is a retract of its pre-homotopy-fixed-point spectrum. -/
theorem fixedPointsConst_fixedPointsEval (h : ∀ n g x, X.act n g x = x) (e : MilnorJoin G) :
    X.fixedPointsConst h ≫ X.fixedPointsEval e = 𝟙 X.toSequentialSpectrum := rfl

/-- For the trivial group the pre-homotopy-fixed-point spectrum is weakly equivalent to the
spectrum: the map `X → X^{h'G}` of constant maps is a weak equivalence, because `EG` is
contractible. -/
theorem weakEquivalences_fixedPointsConst [Subsingleton G] (h : ∀ n g x, X.act n g x = x) :
    SequentialSpectrum.weakEquivalences (X.fixedPointsConst h) := by
  obtain ⟨y, ⟨F⟩⟩ := (contractible_iff_id_nullhomotopic (MilnorJoin G)).1 inferInstance
  have hG : ∀ g : G, g = 1 := fun g => Subsingleton.elim g 1
  let c : C(MilnorJoin G × I, MilnorJoin G) :=
    ⟨fun q => F (σ q.2, q.1), F.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst)⟩
  refine (SequentialSpectrum.weakEquivalences_of_retraction_of_homotopy
    (X.fixedPointsConst_fixedPointsEval h y) (SequentialSpectrum.Homotopy.ofLevelwise
      (fun n => ⟨fun q => ⟨q.1.1.comp (c.slice q.2), fun g e => by
          rw [hG g, one_smul, X.act_one]⟩,
        Continuous.subtype_mk ((ContinuousMap.continuous_comp_slice c).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) _⟩)
      (fun n r => rfl) (fun n s f r => rfl)
      (fun n f => Subtype.ext (ContinuousMap.ext fun e => ?_))
      (fun n f => Subtype.ext (ContinuousMap.ext fun e => ?_)))).1
  · show f.1 (F (σ 0, e)) = f.1 y
    rw [unitInterval.symm_zero, F.apply_one]
    rfl
  · show f.1 (F (σ 1, e)) = f.1 e
    rw [unitInterval.symm_one, F.apply_zero]
    rfl

/-- For the trivial group every evaluation map `X^{h'G} → X` is a weak equivalence. -/
theorem weakEquivalences_fixedPointsEval [Subsingleton G] (e : MilnorJoin G) :
    SequentialSpectrum.weakEquivalences (X.fixedPointsEval e) := by
  obtain ⟨y, ⟨F⟩⟩ := (contractible_iff_id_nullhomotopic (MilnorJoin G)).1 inferInstance
  have hG : ∀ g : G, g = 1 := fun g => Subsingleton.elim g 1
  have h : ∀ n g x, X.act n g x = x := fun n g x => by rw [hG g, X.act_one]
  have hc := X.weakEquivalences_fixedPointsConst h
  rw [SequentialSpectrum.weakEquivalences_iff_isIso] at hc ⊢
  have e₁ : SequentialSpectrum.toHomotopyCategory.map (X.fixedPointsConst h) ≫
      SequentialSpectrum.toHomotopyCategory.map (X.fixedPointsEval e) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, X.fixedPointsConst_fixedPointsEval h e,
      CategoryTheory.Functor.map_id]
  rw [IsIso.eq_inv_of_hom_inv_id e₁]
  infer_instance

/-- For a spectrum `A` with the trivial action, the `n`-th space of the pre-homotopy fixed points
is the space of maps `BG → A_n`: composition with the projection `EG → BG` is a bijection from the
continuous maps `BG → A_n` onto it. -/
theorem bijective_comp_proj (A : SequentialSpectrum.{u}) (n : ℕ) :
    Function.Bijective (β := ((trivial G).obj A).preHomotopyFixedPoints.space n)
      fun φ : C(MilnorJoin.Base G, A.space n) =>
      (⟨φ.comp ⟨MilnorJoin.proj G, MilnorJoin.continuous_proj⟩, fun g _ =>
        congrArg φ (MilnorJoin.proj_eq_proj_iff.2 ⟨g, rfl⟩)⟩ :
        ((trivial G).obj A).preHomotopyFixedPoints.space n) := by
  constructor
  · intro φ ψ h
    refine ContinuousMap.ext fun b => ?_
    obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
    exact congrArg (fun f : ((trivial G).obj A).preHomotopyFixedPoints.space n => f.1 e) h
  · intro f
    have hf : ∀ a b : MilnorJoin.Point G, MulAction.orbitRel G (MilnorJoin.Point G) a b →
        f.1 a = f.1 b := by
      intro a b hab
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 hab
      exact f.2 g b
    exact ⟨⟨Quotient.lift f.1 hf, f.1.continuous.quotient_lift hf⟩, rfl⟩

/-- On a discrete level the homotopy fixed points are constant maps: `EG` is connected. -/
theorem preHomotopyFixedPoints_apply_eq_of_discrete {n : ℕ} [DiscreteTopology (X.space n)]
    (f : X.preHomotopyFixedPoints.space n) (e e' : MilnorJoin G) : f.1 e = f.1 e' :=
  PreconnectedSpace.constant inferInstance f.1.continuous

/-- On a discrete level the homotopy fixed points are the fixed points: the value of a point of
`(X_n)^{hG}` is fixed by `G`. -/
theorem act_preHomotopyFixedPoints_apply_of_discrete {n : ℕ} [DiscreteTopology (X.space n)]
    (f : X.preHomotopyFixedPoints.space n) (g : G) (e : MilnorJoin G) :
    X.act n g (f.1 e) = f.1 e :=
  (f.2 g e).symm.trans (X.preHomotopyFixedPoints_apply_eq_of_discrete f (g • e) e)

/-- If a level of `X` is discrete and its base point is the only point fixed by `G`, then the
corresponding homotopy fixed point space is a single point. -/
theorem subsingleton_preHomotopyFixedPoints_of_discrete {n : ℕ} [DiscreteTopology (X.space n)]
    (h : ∀ x, (∀ g, X.act n g x = x) → x = X.base n) :
    Subsingleton (X.preHomotopyFixedPoints.space n) := by
  have key : ∀ f : X.preHomotopyFixedPoints.space n, f = X.preHomotopyFixedPoints.base n :=
    fun f => Subtype.ext (ContinuousMap.ext fun e =>
      h _ fun g => X.act_preHomotopyFixedPoints_apply_of_discrete f g e)
  exact ⟨fun f f' => (key f).trans (key f').symm⟩

/-- Maps into the pre-homotopy-fixed-point spectrum: continuous maps `EG × A_n → X_n` that are
equivariant in `EG`, send `EG × {base}` to the base point and commute with the structure maps come
from exactly one map of spectra `A → X^{h'G}`. -/
theorem existsUnique_preHomotopyFixedPoints_lift {A : SequentialSpectrum.{u}}
    (f : ∀ n, C(MilnorJoin G × A.space n, X.space n))
    (hact : ∀ n (g : G) (e : MilnorJoin G) a, f n (g • e, a) = X.act n g (f n (e, a)))
    (hbase : ∀ n (e : MilnorJoin G), f n (e, A.base n) = X.base n)
    (hstruct : ∀ n t (e : MilnorJoin G) a,
      f (n + 1) (e, A.structMap n (t, a)) = X.structMap n (t, f n (e, a))) :
    ∃! φ : A ⟶ X.preHomotopyFixedPoints,
      ∀ n a e, (SequentialSpectrum.Hom.app φ n a).1 e = f n (e, a) :=
  ⟨{ app := fun n => ⟨fun a => ⟨((f n).comp ⟨Prod.swap, continuous_swap⟩).curry a,
        fun g e => hact n g e a⟩, (ContinuousMap.continuous _).subtype_mk _⟩
     app_base := fun n => Subtype.ext (ContinuousMap.ext fun e => hbase n e)
     app_structMap := fun n t a => Subtype.ext (ContinuousMap.ext fun e => hstruct n t e a) },
    fun _ _ _ => rfl,
    fun _ hφ => SequentialSpectrum.hom_ext fun n a =>
      Subtype.ext (ContinuousMap.ext fun e => hφ n a e)⟩

/-- Evaluation of homotopy fixed points along a path of `EG` is jointly continuous in the point and
in time, as it is for the compact-open topology and not for pointwise convergence. -/
theorem continuous_preHomotopyFixedPoints_apply_path (n : ℕ) (γ : C(I, MilnorJoin G)) :
    Continuous fun p : X.preHomotopyFixedPoints.space n × I => p.1.1 (γ p.2) :=
  FoundationalLemmas.HomotopyFixedPoints.continuous_apply_path X n γ

/-- On a discrete level evaluation at a point of `EG` takes the homotopy fixed points bijectively
onto the fixed points. -/
theorem bijective_apply_of_discrete {n : ℕ} [DiscreteTopology (X.space n)] (e : MilnorJoin G) :
    Function.Bijective fun f : X.preHomotopyFixedPoints.space n =>
      (⟨f.1 e, fun g => X.act_preHomotopyFixedPoints_apply_of_discrete f g e⟩ :
        {x : X.space n // ∀ g, X.act n g x = x}) := by
  obtain ⟨-, hinj, hsurj⟩ :=
    FoundationalLemmas.HomotopyFixedPoints.bijective_eval_of_discrete X (n := n) e
  exact ⟨fun f f' h => hinj (congrArg Subtype.val h), fun x =>
    (hsurj x.1 x.2).imp fun f hf => Subtype.ext hf⟩

/-! ### `EG₊` -/

/-- For every group the identity of `EG` gives a homotopy fixed point of `EG₊`, placed in level
`0`, other than the base point. -/
theorem preHomotopyFixedPoints_joinSpectrum_ne_base (G : Type) [Group G] [TopologicalSpace G]
    [ContinuousMul G] :
    ∃ f : (FoundationalLemmas.HomotopyFixedPoints.joinSpectrum G).preHomotopyFixedPoints.space 0,
      f ≠ (FoundationalLemmas.HomotopyFixedPoints.joinSpectrum G).preHomotopyFixedPoints.base 0 :=
  ⟨_, FoundationalLemmas.HomotopyFixedPoints.tautologicalFixedPoint_ne_base G⟩

/-- The homotopy fixed points of `EG₊`, placed in level `0`, are not its fixed points: it has a
homotopy fixed point other than the base point, while its only fixed point is the base point. -/
theorem preHomotopyFixedPoints_joinSpectrum_ne_fixedPoints :
    (∃ f : (FoundationalLemmas.HomotopyFixedPoints.joinSpectrum ℤˣ).preHomotopyFixedPoints.space 0,
      f ≠ (FoundationalLemmas.HomotopyFixedPoints.joinSpectrum ℤˣ).preHomotopyFixedPoints.base 0) ∧
      ∀ x : (FoundationalLemmas.HomotopyFixedPoints.joinSpectrum ℤˣ).space 0,
        (∀ g, (FoundationalLemmas.HomotopyFixedPoints.joinSpectrum ℤˣ).act 0 g x = x) →
          x = (FoundationalLemmas.HomotopyFixedPoints.joinSpectrum ℤˣ).base 0 :=
  haveI : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  ⟨⟨_, FoundationalLemmas.HomotopyFixedPoints.tautologicalFixedPoint_ne_base ℤˣ⟩, fun x hx =>
    FoundationalLemmas.HomotopyFixedPoints.eq_base_of_fixed_joinSpectrum x hx⟩

/-! ### The integers with the sign action -/

/-- Homotopy orbits of the integers with the sign action of `ℤ/2`: the classes `[e, 1]` and
`[-1 • e, -1]` agree. -/
theorem orbitMk_signIntegers_neg (e : MilnorJoin ℤˣ) :
    signIntegers.orbitMk 0 ((-1 : ℤˣ) • e) (signIntegersMk (-1)) =
      signIntegers.orbitMk 0 e (signIntegersMk 1) :=
  signIntegers.orbitMk_smul 0 (-1) e (signIntegersMk 1)

/-- Homotopy orbits of the integers with the sign action of `ℤ/2`: the classes `[e, 1]` and
`[e, -1]` differ, and neither is the base point. -/
theorem orbitMk_signIntegers_ne (e : MilnorJoin ℤˣ) :
    signIntegers.orbitMk 0 e (signIntegersMk 1) ≠ signIntegers.orbitMk 0 e (signIntegersMk (-1)) ∧
      signIntegers.orbitMk 0 e (signIntegersMk 1) ≠ signIntegers.homotopyOrbits.base 0 :=
  ⟨fun h => absurd (signIntegersMk_injective (signIntegers.orbitMk_injective 0 e h)) (by decide),
    fun h => absurd (show (1 : ℤ) = 0 from signIntegersMk_injective
      (signIntegers.orbitMk_eq_base_iff.1 h)) (by decide)⟩

/-- Homotopy orbits of the integers with the sign action of `ℤ/2`: the sign acts freely away from
`0`, so every point other than the base point is `[e, z]` for exactly one pair of a point `e` of
`EG` and a positive integer `z`; the homotopy orbit space is `EG₊` smashed with the natural
numbers based at `0`. -/
theorem existsUnique_orbitMk_signIntegers_pos (y : signIntegers.homotopyOrbits.space 0)
    (hy : y ≠ signIntegers.homotopyOrbits.base 0) :
    ∃! p : MilnorJoin ℤˣ × ℤ, 0 < p.2 ∧ signIntegers.orbitMk 0 p.1 (signIntegersMk p.2) = y := by
  obtain ⟨e, x, rfl⟩ := signIntegers.exists_orbitMk 0 y
  obtain ⟨z, rfl⟩ := signIntegersMk_surjective x
  have hz : z ≠ 0 := fun h => hy (signIntegers.orbitMk_eq_base_iff.2 (congrArg signIntegersMk h))
  have huniq : ∀ a b : MilnorJoin ℤˣ × ℤ, 0 < a.2 → 0 < b.2 →
      signIntegers.orbitMk 0 a.1 (signIntegersMk a.2) =
        signIntegers.orbitMk 0 b.1 (signIntegersMk b.2) → a = b := by
    intro a b ha hb h
    rcases signIntegers.orbitMk_eq_orbitMk_iff.1 h with ⟨g, he, hx⟩ | ⟨hp, -⟩
    · have hx' : (g : ℤ) * a.2 = b.2 := signIntegersMk_injective hx
      rcases Int.units_eq_one_or g with rfl | rfl
      · refine Prod.ext ((one_smul ℤˣ a.1).symm.trans he) ?_
        simpa using hx'
      · have : -a.2 = b.2 := by simpa using hx'
        omega
    · have : a.2 = 0 := signIntegersMk_injective hp
      omega
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have h : signIntegers.orbitMk 0 ((-1 : ℤˣ) • e) (signIntegersMk (-z)) =
        signIntegers.orbitMk 0 e (signIntegersMk z) := by
      rw [← signIntegers.orbitMk_smul 0 (-1) e (signIntegersMk z), signIntegers_act_zero,
        Units.val_neg, Units.val_one, neg_one_mul]
    exact ⟨((-1 : ℤˣ) • e, -z), ⟨by simpa using hlt, h⟩, fun q hq =>
      huniq q _ hq.1 (by simpa using hlt) (hq.2.trans h.symm)⟩
  · exact ⟨(e, z), ⟨hgt, rfl⟩, fun q hq => huniq q _ hq.1 hgt hq.2⟩

/-- Homotopy fixed points of the integers with the sign action of `ℤ/2`: a single point, although
the integers have many points. -/
theorem subsingleton_preHomotopyFixedPoints_signIntegers :
    Subsingleton (signIntegers.preHomotopyFixedPoints.space 0) := by
  refine signIntegers.subsingleton_preHomotopyFixedPoints_of_discrete fun x hx => ?_
  obtain ⟨z, rfl⟩ := signIntegersMk_surjective x
  have h : (((-1 : ℤˣ) : ℤ)) * z = z := signIntegersMk_injective (hx (-1))
  have hz : z = 0 := by
    rw [Units.val_neg, Units.val_one] at h
    omega
  rw [hz]
  rfl

end GSpectrum
