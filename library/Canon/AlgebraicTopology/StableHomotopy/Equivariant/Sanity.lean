import Canon.AlgebraicTopology.StableHomotopy.Equivariant
import Canon.Lemmas.StableHomotopy.Sphere
import Canon.Lemmas.StableHomotopy.EquivariantHomotopy
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for naive equivariant spectra, Borel weak equivalences and `ho Sh_G`

The examples are the suspension spectrum of the pointed `G`-set `G₊` for a discrete group `G`,
the line spectrum with the sign action of `ℤˣ`, the plane spectrum with the rotation action of
the circle group, and spectra with the trivial action, among them the sphere spectrum and the
point spectrum.

* `G`-spectra: the elements of `G` act by automorphisms of the underlying spectrum, through
  continuous left actions on its spaces in the sense of Mathlib, and an element that acts
  trivially on `X_0` acts trivially on every `X_n` when the structure maps are onto; the action
  on the suspension spectrum of `G₊` is free away from the base points.
* Equivariant maps: forgetting the action is faithful and not full; maps out of a spectrum with
  the trivial action land in the fixed points.
* The trivial action: it is a full embedding of the category of spectra, a section of the
  functor forgetting the action, and the line spectrum with the sign action is not in its image.
* Borel weak equivalences: isomorphisms, two out of three, the collapse of the line spectrum with
  the sign action is one, the collapses of the sphere spectrum to the point and of the
  suspension spectrum of `(ℤˣ)₊` to the sphere spectrum are not, and a Borel weak equivalence
  need not be an isomorphism of the underlying spectra.
* The homotopy category: a map becomes invertible exactly when it is a Borel weak equivalence,
  equivariantly homotopic maps become equal, the functors forgetting and adding the action
  descend and the second is injective on homotopy classes, the sphere and the point with trivial
  actions are not isomorphic there, the set `[S, S]^{hG}` has more than one element, and the
  universal property.
-/

namespace GSpectrumSanity

universe u

open CategoryTheory SequentialSpectrum GSpectrum
open scoped unitInterval

/-! ### Examples of naive equivariant spectra -/

/-- The spectrum with all spaces the real line, pointed by `0`, and structure maps
`(t, x) ↦ t (1 - t) x`. -/
def line : SequentialSpectrum.{0} where
  space _ := ℝ
  base _ := 0
  structMap _ := ⟨fun p => (p.1 : ℝ) * (1 - (p.1 : ℝ)) * p.2, by fun_prop⟩
  structMap_zero _ x := by simp
  structMap_one _ x := by simp
  structMap_base _ t := by simp

/-- The line spectrum with the sign action of `ℤˣ`, a group of order two: the element `-1` acts
on every space by `x ↦ -x`. -/
def signLine : GSpectrum ℤˣ where
  toSequentialSpectrum := line
  act := fun (_ : ℕ) (g : ℤˣ) (x : ℝ) => ((g : ℤ) : ℝ) * x
  act_one := fun (_ : ℕ) (x : ℝ) => show (((1 : ℤˣ) : ℤ) : ℝ) * x = x by simp
  act_mul := fun (_ : ℕ) (g h : ℤˣ) (x : ℝ) =>
    show (((g * h : ℤˣ) : ℤ) : ℝ) * x = ((g : ℤ) : ℝ) * (((h : ℤ) : ℝ) * x) by push_cast; ring
  continuous_act := fun (_ : ℕ) =>
    show Continuous fun p : ℤˣ × ℝ => ((p.1 : ℤ) : ℝ) * p.2 from
      ((continuous_of_discreteTopology (f := fun g : ℤˣ => ((g : ℤ) : ℝ))).comp
        continuous_fst).mul continuous_snd
  act_base := fun (_ : ℕ) (g : ℤˣ) => mul_zero ((g : ℤ) : ℝ)
  act_structMap := fun (_ : ℕ) (g : ℤˣ) (t : I) (x : ℝ) =>
    show ((g : ℤ) : ℝ) * ((t : ℝ) * (1 - (t : ℝ)) * x) =
      (t : ℝ) * (1 - (t : ℝ)) * (((g : ℤ) : ℝ) * x) by ring

/-- The spectrum with all spaces the complex plane, pointed by `0`, and structure maps
`(t, z) ↦ t (1 - t) z`. -/
noncomputable def plane : SequentialSpectrum.{0} where
  space _ := ℂ
  base _ := 0
  structMap _ := ⟨fun p => (((p.1 : ℝ) * (1 - (p.1 : ℝ)) : ℝ) : ℂ) * p.2, by fun_prop⟩
  structMap_zero _ x := by simp
  structMap_one _ x := by simp
  structMap_base _ t := by simp

/-- The plane spectrum with the rotation action of the circle group, a compact Lie group of
positive dimension: a complex number `c` of modulus one acts on every space by `z ↦ c z`. -/
noncomputable def circlePlane : GSpectrum Circle where
  toSequentialSpectrum := plane
  act := fun (_ : ℕ) (c : Circle) (z : ℂ) => (c : ℂ) * z
  act_one := fun (_ : ℕ) (z : ℂ) => show ((1 : Circle) : ℂ) * z = z by simp
  act_mul := fun (_ : ℕ) (c d : Circle) (z : ℂ) =>
    show ((c * d : Circle) : ℂ) * z = (c : ℂ) * ((d : ℂ) * z) by push_cast; ring
  continuous_act := fun (_ : ℕ) =>
    show Continuous fun p : Circle × ℂ => (p.1 : ℂ) * p.2 from
      (continuous_subtype_val.comp continuous_fst).mul continuous_snd
  act_base := fun (_ : ℕ) (c : Circle) => mul_zero (c : ℂ)
  act_structMap := fun (_ : ℕ) (c : Circle) (t : I) (z : ℂ) =>
    show (c : ℂ) * ((((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * z) =
      (((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * ((c : ℂ) * z) by ring

/-- The element `-1` of `ℤˣ` acts on the line spectrum by the sign: the action is not trivial. -/
theorem act_signLine_neg_one (n : ℕ) (x : ℝ) : signLine.act n (-1) x = -x :=
  show (((-1 : ℤˣ) : ℤ) : ℝ) * x = -x by simp

/-- The circle group acts faithfully on the plane spectrum: an element that fixes the point `1`
of the `0`-th space is the unit. -/
theorem eq_one_of_act_circlePlane (c : Circle) (h : circlePlane.act 0 c (1 : ℂ) = (1 : ℂ)) :
    c = 1 := by
  have h' : (c : ℂ) * 1 = 1 := h
  exact Circle.ext (by simpa using h')

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Left translation by `g` on the pointed `G`-set `G₊`, the discrete group `G` with a disjoint
base point. -/
def translate [DiscreteTopology G] (g : G) : C(G ⊕ PUnit.{u + 1}, G ⊕ PUnit.{u + 1}) :=
  ⟨Sum.map (fun h => g * h) id, continuous_of_discreteTopology⟩

/-- The suspension spectrum of the pointed `G`-set `G₊`, for a discrete group `G`: the group acts
on the space `S^n ∧ G₊` by left translation on `G₊`, freely away from the base point. -/
def free (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] : GSpectrum.{u} G where
  toSequentialSpectrum := suspensionSpectrum (G ⊕ PUnit.{u + 1}) (Sum.inr PUnit.unit)
  act n g x := SequentialSpectrum.Hom.app (suspensionSpectrumMap (translate g) rfl) n x
  act_one n x := by
    induction x using Quotient.inductionOn with
    | _ q =>
      obtain ⟨v, z⟩ := q
      exact congrArg (fun w => Quotient.mk _ (v, w)) (by cases z <;> simp [translate])
  act_mul n g h x := by
    induction x using Quotient.inductionOn with
    | _ q =>
      obtain ⟨v, z⟩ := q
      exact congrArg (fun w => Quotient.mk _ (v, w)) (by cases z <;> simp [translate, mul_assoc])
  continuous_act n := continuous_prod_of_discrete_left.2 fun g =>
    (SequentialSpectrum.Hom.app (suspensionSpectrumMap (translate g) rfl) n).continuous
  act_base n g := (suspensionSpectrumMap (translate g) rfl).app_base n
  act_structMap n g t x := (suspensionSpectrumMap (translate g) rfl).app_structMap n t x

/-- The underlying spectrum of the naive `G`-spectrum `free G` is the suspension spectrum of
`G₊`. -/
theorem toSequentialSpectrum_free [DiscreteTopology G] :
    (free G).toSequentialSpectrum =
      suspensionSpectrum (G ⊕ PUnit.{u + 1}) (Sum.inr PUnit.unit) :=
  rfl

/-- The group acts on the suspension spectrum of `G₊` by left translation. -/
theorem act_free_mk [DiscreteTopology G] (n : ℕ) (g h : G) (v : Fin n → I) :
    (free G).act n g (SmashSphere.mk v (Sum.inl h)) = SmashSphere.mk v (Sum.inl (g * h)) :=
  rfl

/-- The action on the `0`-th space `G₊` of the suspension spectrum of `G₊` is free away from the
base point. -/
theorem eq_one_of_act_free [DiscreteTopology G] (g h : G)
    (e : (free G).act 0 g (SmashSphere.mk (fun i => i.elim0) (Sum.inl h)) =
      SmashSphere.mk (fun i => i.elim0) (Sum.inl h)) : g = 1 := by
  rcases SmashSphere.mk_eq_mk_iff.1 e with ⟨-, e'⟩ | ⟨⟨i, -⟩ | e', -⟩
  · exact mul_eq_right.1 (Sum.inl.inj e')
  · exact i.elim0
  · exact absurd e' (by simp [translate])

/-! ### The action -/

/-- The inverse of an element of `G` acts by the inverse map. -/
theorem act_inv_act (X : GSpectrum.{u} G) (n : ℕ) (g : G) (x : X.space n) :
    X.act n g⁻¹ (X.act n g x) = x := by
  rw [← X.act_mul, inv_mul_cancel, X.act_one]

/-- Each element of `G` acts on each space by an injective map. -/
theorem act_injective (X : GSpectrum.{u} G) (n : ℕ) (g : G) : Function.Injective (X.act n g) :=
  Function.LeftInverse.injective (act_inv_act X n g)

/-- Each element of `G` acts on each space by a continuous map. -/
theorem continuous_act_apply (X : GSpectrum.{u} G) (n : ℕ) (g : G) : Continuous (X.act n g) :=
  (X.continuous_act n).comp (continuous_const.prodMk continuous_id)

/-- The map of the underlying spectrum by which an element of `G` acts. -/
def actHom (X : GSpectrum.{u} G) (g : G) : X.toSequentialSpectrum ⟶ X.toSequentialSpectrum :=
  ⟨fun n => ⟨X.act n g, continuous_act_apply X n g⟩, fun n => X.act_base n g,
    fun n t x => X.act_structMap n g t x⟩

/-- Each element of `G` acts by a map of the underlying spectrum: a naive `G`-spectrum is a
spectrum with an action of `G`. -/
theorem exists_hom_app_eq_act (X : GSpectrum.{u} G) (g : G) :
    ∃ f : X.toSequentialSpectrum ⟶ X.toSequentialSpectrum,
      ∀ n x, SequentialSpectrum.Hom.app f n x = X.act n g x :=
  ⟨actHom X g, fun _ _ => rfl⟩

/-- The unit of `G` acts by the identity map of the underlying spectrum. -/
theorem actHom_one (X : GSpectrum.{u} G) : actHom X 1 = 𝟙 X.toSequentialSpectrum :=
  SequentialSpectrum.hom_ext fun n x => X.act_one n x

/-- A product in `G` acts by the composite of the maps of its factors. -/
theorem actHom_mul (X : GSpectrum.{u} G) (g h : G) : actHom X (g * h) = actHom X h ≫ actHom X g :=
  SequentialSpectrum.hom_ext fun n x => X.act_mul n g h x

/-- If the structure maps of a naive `G`-spectrum are onto, an element of `G` that acts trivially
on `X_0` acts trivially on every `X_n`, because the structure maps are equivariant for the trivial
action on the circle. -/
theorem act_eq_self_of_surjective (X : GSpectrum.{u} G)
    (hX : ∀ n, Function.Surjective (X.structMap n)) (g : G) (h : ∀ x, X.act 0 g x = x) (n : ℕ)
    (x : X.space n) : X.act n g x = x := by
  induction n with
  | zero => exact h x
  | succ n ih =>
    obtain ⟨⟨t, y⟩, rfl⟩ := hX n x
    rw [X.act_structMap, ih]

/-- The action of `G` on the `n`-th space of a naive `G`-spectrum, as a left action in the sense
of Mathlib. -/
abbrev mulAction (X : GSpectrum.{u} G) (n : ℕ) : MulAction G (X.space n) where
  smul g x := X.act n g x
  one_smul := X.act_one n
  mul_smul := X.act_mul n

/-- The action of `G` on each space of a naive `G`-spectrum is continuous in the sense of
Mathlib. -/
theorem continuousSMul_mulAction (X : GSpectrum.{u} G) (n : ℕ) :
    @ContinuousSMul G (X.space n) (mulAction X n).toSMul _ _ :=
  @ContinuousSMul.mk G (X.space n) (mulAction X n).toSMul _ _ (X.continuous_act n)

/-- A spectrum with continuous left actions of `G` on its spaces that fix the base points and
commute with the structure maps, the circle coordinate not being moved, is a naive
`G`-spectrum. -/
def ofContinuousSMul (X : SequentialSpectrum.{u}) [∀ n, MulAction G (X.space n)]
    [∀ n, ContinuousSMul G (X.space n)] (hbase : ∀ n (g : G), g • X.base n = X.base n)
    (hstruct : ∀ n (g : G) (t : I) (x : X.space n),
      g • X.structMap n (t, x) = X.structMap n (t, g • x)) : GSpectrum.{u} G where
  toSequentialSpectrum := X
  act _ g x := g • x
  act_one _ x := one_smul G x
  act_mul _ g h x := mul_smul g h x
  continuous_act _ := continuous_smul
  act_base := hbase
  act_structMap := hstruct

/-- Every naive `G`-spectrum arises from continuous left actions of `G` on the spaces of its
underlying spectrum: for a compact Lie group `G` this is the notion of the source. -/
theorem ofContinuousSMul_mulAction (X : GSpectrum.{u} G) :
    @ofContinuousSMul G _ _ X.toSequentialSpectrum (mulAction X) (continuousSMul_mulAction X)
      X.act_base X.act_structMap = X :=
  rfl

/-! ### Equivariant maps -/

/-- The map `x ↦ |x|` of the line spectrum to itself. -/
def absHom : line ⟶ line :=
  ⟨fun _ => (⟨fun x : ℝ => |x|, continuous_abs⟩ : C(ℝ, ℝ)), fun _ => (abs_zero : |(0 : ℝ)| = 0),
    fun (_ : ℕ) (t : I) (x : ℝ) =>
      show |(t : ℝ) * (1 - (t : ℝ)) * x| = (t : ℝ) * (1 - (t : ℝ)) * |x| by
        rw [abs_mul, abs_of_nonneg (mul_nonneg t.2.1 (sub_nonneg.2 t.2.2))]⟩

/-- The functor that forgets the action is faithful. -/
theorem forget_map_injective (X Y : GSpectrum.{u} G) :
    Function.Injective ((forget G).map : (X ⟶ Y) → _) := fun _ _ h =>
  GSpectrum.hom_ext h

/-- The functor that forgets the action is not full: the map `x ↦ |x|` of the line spectrum is
a map of spectra that is not equivariant for the sign action. -/
theorem not_exists_forget_map_eq_absHom :
    ¬ ∃ f : signLine ⟶ signLine, (forget ℤˣ).map f = absHom := by
  rintro ⟨f, hf⟩
  have hf' : GSpectrum.Hom.hom f = absHom := hf
  have h := f.hom_act 0 (-1) (1 : ℝ)
  rw [hf'] at h
  have h' : |(((-1 : ℤˣ) : ℤ) : ℝ) * 1| = (((-1 : ℤˣ) : ℤ) : ℝ) * |(1 : ℝ)| := h
  norm_num at h'

/-- An equivariant map out of a spectrum with the trivial action takes its values in the fixed
points of the action. -/
theorem act_app_of_trivial (X : SequentialSpectrum.{u}) (Y : GSpectrum.{u} G)
    (f : (trivial G).obj X ⟶ Y) (n : ℕ) (g : G) (x : X.space n) :
    Y.act n g (SequentialSpectrum.Hom.app (GSpectrum.Hom.hom f) n x) =
      SequentialSpectrum.Hom.app (GSpectrum.Hom.hom f) n x :=
  (f.hom_act n g x).symm

/-- The pointed map `G₊ → S⁰` that sends the group to the point other than the base point. -/
def collapse (G : Type u) [TopologicalSpace G] [DiscreteTopology G] :
    C(G ⊕ PUnit.{u + 1}, ULift.{u} Bool) :=
  ⟨Sum.elim (fun _ => ULift.up true) (fun _ => ULift.up false), continuous_of_discreteTopology⟩

/-- The pointed map `G₊ → S⁰` that sends the unit of the group to the point other than the base
point, and everything else to the base point. -/
noncomputable def unitIndicator (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    C(G ⊕ PUnit.{u + 1}, ULift.{u} Bool) :=
  ⟨Sum.elim (fun g => ULift.up (open Classical in decide (g = 1))) (fun _ => ULift.up false),
    continuous_of_discreteTopology⟩

/-- The map of suspension spectra of the collapse `G₊ → S⁰`. -/
def collapseMap (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    (free G).toSequentialSpectrum ⟶ sphereSpectrum.{u} :=
  suspensionSpectrumMap (collapse G) rfl

/-- The collapse of the suspension spectrum of `G₊` onto the sphere spectrum with the trivial
action: the map of suspension spectra of the collapse `G₊ → S⁰` is equivariant. -/
def freeCollapse (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    free G ⟶ (trivial G).obj sphereSpectrum.{u} :=
  ⟨collapseMap G, fun n g x => by
    induction x using Quotient.inductionOn with
    | _ q =>
      obtain ⟨v, z⟩ := q
      exact congrArg (fun w => Quotient.mk _ (v, w)) (by cases z <;> rfl)⟩

/-- The underlying map of the collapse is the map of suspension spectra of `G₊ → S⁰`. -/
theorem forget_map_freeCollapse [DiscreteTopology G] :
    (forget G).map (freeCollapse G) = collapseMap G :=
  rfl

/-- The map of suspension spectra of the indicator of the unit, `(ℤˣ)₊ → S⁰`, is a map of spectra
that is not equivariant: it separates the two points of a free orbit. -/
theorem not_exists_forget_map_eq_suspensionSpectrumMap_unitIndicator :
    ¬ ∃ f : free ℤˣ ⟶ (trivial ℤˣ).obj sphereSpectrum.{0},
      (forget ℤˣ).map f = suspensionSpectrumMap (unitIndicator ℤˣ) rfl := by
  rintro ⟨f, hf⟩
  have hf' : GSpectrum.Hom.hom f = suspensionSpectrumMap (unitIndicator ℤˣ) rfl := hf
  have h := f.hom_act 0 (-1) (SmashSphere.mk (fun i => i.elim0) (Sum.inl 1))
  rw [hf'] at h
  have h' : (SmashSphere.mk (fun i : Fin 0 => i.elim0)
      (unitIndicator ℤˣ (Sum.inl (-1 * 1))) : SmashSphere 0 (ULift.{0} Bool) ⟨false⟩) =
        SmashSphere.mk (fun i : Fin 0 => i.elim0) (unitIndicator ℤˣ (Sum.inl 1)) := h
  rcases SmashSphere.mk_eq_mk_iff.1 h' with ⟨-, e⟩ | ⟨-, ⟨i, -⟩ | e⟩
  · simp [unitIndicator] at e
  · exact i.elim0
  · simp [unitIndicator] at e

/-- Every element of `G` acts by the identity on a spectrum with the trivial action. -/
theorem act_trivial (X : SequentialSpectrum.{u}) (n : ℕ) (g : G) (x : X.space n) :
    ((trivial G).obj X).act n g x = x :=
  rfl

/-- The underlying spectrum of a spectrum with the trivial action is the spectrum. -/
theorem forget_obj_trivial_obj (X : SequentialSpectrum.{u}) :
    (forget G).obj ((trivial G).obj X) = X :=
  rfl

/-- The underlying map of a map of spectra, regarded as an equivariant map for the trivial
actions, is the map. -/
theorem forget_map_trivial_map {A B : SequentialSpectrum.{u}} (f : A ⟶ B) :
    (forget G).map ((trivial G).map f) = f :=
  rfl

/-- Giving a spectrum the trivial action and then forgetting the action is the identity. -/
theorem trivial_comp_forget : trivial G ⋙ forget G = 𝟭 SequentialSpectrum.{u} :=
  rfl

/-- Not every naive `G`-spectrum has the trivial action: the line spectrum with the sign action
is not isomorphic to a spectrum with the trivial action of `ℤˣ`. -/
theorem isEmpty_iso_trivial_obj_signLine (X : SequentialSpectrum.{0}) :
    IsEmpty ((trivial ℤˣ).obj X ≅ signLine) := by
  refine ⟨fun e => ?_⟩
  have key : ∀ y : ℝ, y = 1 → y = (((-1 : ℤˣ) : ℤ) : ℝ) * y → False := fun y h₁ h₂ => by
    rw [h₁] at h₂
    norm_num at h₂
  exact key (SequentialSpectrum.Hom.app (GSpectrum.Hom.hom e.hom) 0
      (SequentialSpectrum.Hom.app (GSpectrum.Hom.hom e.inv) 0 (1 : ℝ)))
    (congrArg (fun f : signLine ⟶ signLine =>
      SequentialSpectrum.Hom.app (GSpectrum.Hom.hom f) 0 (1 : ℝ)) e.inv_hom_id)
    (e.hom.hom_act 0 (-1) (SequentialSpectrum.Hom.app (GSpectrum.Hom.hom e.inv) 0 (1 : ℝ)))

/-- The equivariant maps between two spectra with the trivial action are exactly the maps of
spectra. -/
theorem trivial_map_bijective (X Y : SequentialSpectrum.{u}) :
    Function.Bijective
      ((trivial G).map : (X ⟶ Y) → ((trivial G).obj X ⟶ (trivial G).obj Y)) :=
  ⟨fun _ _ h => congrArg GSpectrum.Hom.hom h, fun f => ⟨GSpectrum.Hom.hom f, GSpectrum.hom_ext rfl⟩⟩

/-- The point spectrum with the trivial action is a zero object of the category of naive
`G`-spectra. -/
theorem isZero_trivial_pointSpectrum :
    Limits.IsZero ((trivial G).obj pointSpectrum.{u}) :=
  ⟨fun Y => ⟨⟨⟨⟨⟨fun n => ContinuousMap.const _ (Y.base n), fun _ => rfl,
      fun n t _ => (Y.structMap_base n t).symm⟩, fun n g _ => (Y.act_base n g).symm⟩⟩,
      fun f => GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun n _ =>
        (GSpectrum.Hom.hom f).app_base n)⟩⟩,
    fun Y => ⟨⟨⟨(⟨toPointSpectrum Y.toSequentialSpectrum, fun _ _ _ => rfl⟩ :
        Y ⟶ (trivial G).obj pointSpectrum.{u})⟩,
      fun _ => GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun _ _ => rfl)⟩⟩⟩

/-! ### Borel weak equivalences -/

variable {X Y Z : GSpectrum.{u} G}

/-- A map of naive `G`-spectra is a Borel weak equivalence exactly when the map of the
underlying spectra induces bijections of all homotopy groups. -/
theorem borelWeakEquivalences_iff (f : X ⟶ Y) :
    borelWeakEquivalences G f ↔
      ∀ n : ℤ, Function.Bijective (SequentialSpectrum.Hom.homotopyGroupMap (GSpectrum.Hom.hom f) n) :=
  Iff.rfl

/-- An isomorphism of naive `G`-spectra is a Borel weak equivalence. -/
theorem borelWeakEquivalences_of_isIso (f : X ⟶ Y) [IsIso f] : borelWeakEquivalences G f :=
  weakEquivalences_of_isIso ((forget G).map f)

/-- The composite of two Borel weak equivalences is a Borel weak equivalence. -/
theorem borelWeakEquivalences_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : borelWeakEquivalences G f)
    (hg : borelWeakEquivalences G g) : borelWeakEquivalences G (f ≫ g) :=
  weakEquivalences.comp_mem _ _ hf hg

/-- If `g` and `f ≫ g` are Borel weak equivalences, so is `f`. -/
theorem borelWeakEquivalences_of_comp_right (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : borelWeakEquivalences G g) (hfg : borelWeakEquivalences G (f ≫ g)) :
    borelWeakEquivalences G f :=
  weakEquivalences.of_postcomp ((forget G).map f) ((forget G).map g) hg hfg

/-- If `f` and `f ≫ g` are Borel weak equivalences, so is `g`. -/
theorem borelWeakEquivalences_of_comp_left (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : borelWeakEquivalences G f) (hfg : borelWeakEquivalences G (f ≫ g)) :
    borelWeakEquivalences G g :=
  weakEquivalences.of_precomp ((forget G).map f) ((forget G).map g) hf hfg

/-- A map of spectra with the trivial action is a Borel weak equivalence exactly when it is a
weak equivalence. -/
theorem borelWeakEquivalences_trivial_map_iff {A B : SequentialSpectrum.{u}} (f : A ⟶ B) :
    borelWeakEquivalences G ((trivial G).map f) ↔ weakEquivalences f :=
  Iff.rfl

/-- The collapse of the sphere spectrum with the trivial action to the point is not a Borel weak
equivalence. -/
theorem not_borelWeakEquivalences_trivial_map_toPointSpectrum :
    ¬ borelWeakEquivalences G ((trivial G).map (toPointSpectrum sphereSpectrum.{u})) :=
  not_weakEquivalences_sphereSpectrum_pointSpectrum _

/-- Not every map of naive `G`-spectra is a Borel weak equivalence. -/
theorem exists_not_borelWeakEquivalences :
    ∃ (X Y : GSpectrum.{u} G) (f : X ⟶ Y), ¬ borelWeakEquivalences G f :=
  ⟨_, _, _, not_borelWeakEquivalences_trivial_map_toPointSpectrum⟩

/-- A map of spectra that sends every point to the base point induces the trivial homomorphisms
of homotopy groups. -/
theorem homotopyGroupMap_eq_one_of_app_eq_base {A B : SequentialSpectrum.{u}} (f : A ⟶ B)
    (h : ∀ n x, SequentialSpectrum.Hom.app f n x = B.base n) (n : ℤ) (z : A.homotopyGroup n) :
    SequentialSpectrum.Hom.homotopyGroupMap f n z = 1 := by
  obtain ⟨j, x, rfl⟩ := A.homotopyGroupOf_surjective n z
  induction x using Quotient.inductionOn with
  | _ γ =>
    have e : f.mapLoop ((-n).toNat + 2 + j) γ = GenLoop.const := GenLoop.ext _ _ fun y => h _ _
    exact (congrArg (fun δ => B.homotopyGroupOf n j (Quotient.mk _ δ)) e).trans
      (map_one (B.homotopyGroupOf n j))

/-- The pointed map `S⁰ → G₊` onto the base point and the point `g` of the group. -/
def orbitPoint [DiscreteTopology G] (g : G) : C(ULift.{u} Bool, G ⊕ PUnit.{u + 1}) :=
  ⟨fun b => if b.down then Sum.inl g else Sum.inr PUnit.unit, continuous_of_discreteTopology⟩

/-- The inclusion of the sphere spectrum into the suspension spectrum of `G₊` at the point `g`:
a map of spectra that is not equivariant. -/
def orbitMap [DiscreteTopology G] (g : G) : sphereSpectrum.{u} ⟶ (free G).toSequentialSpectrum :=
  suspensionSpectrumMap (orbitPoint g) rfl

/-- The map of suspension spectra of the indicator of the unit. -/
noncomputable def indicatorMap (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    (free G).toSequentialSpectrum ⟶ sphereSpectrum.{u} :=
  suspensionSpectrumMap (unitIndicator G) rfl

/-- The inclusion of an orbit point followed by the collapse is the identity of the sphere
spectrum. -/
theorem orbitMap_comp_collapseMap [DiscreteTopology G] (g : G) :
    orbitMap g ≫ collapseMap G = 𝟙 sphereSpectrum.{u} :=
  SequentialSpectrum.hom_ext fun n x => by
    induction x using Quotient.inductionOn with
    | _ q =>
      obtain ⟨v, ⟨b⟩⟩ := q
      exact congrArg (fun w => Quotient.mk _ (v, w)) (by cases b <;> rfl)

/-- The group `π_0` of the underlying spectrum of the suspension spectrum of `G₊` is not
trivial: the sphere spectrum is a retract of it. -/
theorem not_subsingleton_homotopyGroup_free [DiscreteTopology G] :
    ¬ Subsingleton ((free G).toSequentialSpectrum.homotopyGroup 0) := by
  intro h
  have e := congrArg (fun f : sphereSpectrum.{u} ⟶ sphereSpectrum.{u} =>
    SequentialSpectrum.Hom.homotopyGroupMap f 0 sphereUnit)
    (orbitMap_comp_collapseMap (1 : G))
  simp only [SequentialSpectrum.Hom.homotopyGroupMap_comp,
    SequentialSpectrum.Hom.homotopyGroupMap_id] at e
  rw [h.elim (SequentialSpectrum.Hom.homotopyGroupMap (orbitMap (1 : G)) 0 sphereUnit) 1,
    map_one] at e
  exact sphereUnit_ne_one e.symm

/-- The collapse of the suspension spectrum of `(ℤˣ)₊` onto the sphere spectrum with the trivial
action is an equivariant map that is not a Borel weak equivalence: the inclusions of the sphere
spectrum at the two points of the orbit have the same composite with the collapse, and the
indicator of the unit tells them apart on `π_0`. -/
theorem not_borelWeakEquivalences_freeCollapse :
    ¬ borelWeakEquivalences ℤˣ (freeCollapse ℤˣ) := by
  intro hw
  have e₁ := congrArg (fun f : sphereSpectrum.{0} ⟶ sphereSpectrum.{0} =>
    SequentialSpectrum.Hom.homotopyGroupMap f 0 sphereUnit)
    ((orbitMap_comp_collapseMap (1 : ℤˣ)).trans (orbitMap_comp_collapseMap (-1 : ℤˣ)).symm)
  simp only [SequentialSpectrum.Hom.homotopyGroupMap_comp] at e₁
  have e₂ := congrArg (SequentialSpectrum.Hom.homotopyGroupMap (indicatorMap ℤˣ) 0)
    ((hw 0).1 e₁)
  simp only [← SequentialSpectrum.Hom.homotopyGroupMap_comp] at e₂
  have hp : orbitMap (1 : ℤˣ) ≫ indicatorMap ℤˣ = 𝟙 sphereSpectrum.{0} :=
    SequentialSpectrum.hom_ext fun n x => by
      induction x using Quotient.inductionOn with
      | _ q =>
        obtain ⟨v, ⟨b⟩⟩ := q
        exact congrArg (fun w => Quotient.mk _ (v, w))
          (by cases b <;> simp [orbitPoint, unitIndicator])
  have hm : ∀ n x, SequentialSpectrum.Hom.app (orbitMap (-1 : ℤˣ) ≫ indicatorMap ℤˣ) n x =
      sphereSpectrum.{0}.base n := by
    intro n x
    induction x using Quotient.inductionOn with
    | _ q =>
      obtain ⟨v, ⟨b⟩⟩ := q
      refine (SmashSphere.mk_eq_base_iff (u := v)).2 (Or.inr ?_)
      cases b <;> simp [orbitPoint, unitIndicator]
  rw [hp, SequentialSpectrum.Hom.homotopyGroupMap_id,
    homotopyGroupMap_eq_one_of_app_eq_base _ hm] at e₂
  exact sphereUnit_ne_one e₂

/-- The other point of the `0`-th space `S⁰` of the sphere spectrum is not the base point. -/
theorem mk_true_ne_base :
    (SmashSphere.mk (fun i : Fin 0 => i.elim0) ⟨true⟩ : SmashSphere 0 (ULift.{u} Bool) ⟨false⟩) ≠
      SmashSphere.base 0 (ULift.{u} Bool) ⟨false⟩ := by
  intro h
  rcases SmashSphere.mk_eq_base_iff.1 h with ⟨i, -⟩ | h
  · exact i.elim0
  · exact Bool.noConfusion (congrArg ULift.down h)

/-- The inclusion of the truncation of the sphere spectrum below the level `1`, which replaces
`S⁰` by a point, is not an isomorphism of spectra. -/
theorem not_isIso_truncationι_sphereSpectrum :
    ¬ IsIso (sphereSpectrum.{u}.truncationι 1) := by
  intro h
  have e := congrArg (fun f : sphereSpectrum.{u} ⟶ sphereSpectrum.{u} =>
    SequentialSpectrum.Hom.app f 0 (SmashSphere.mk (fun i : Fin 0 => i.elim0) ⟨true⟩))
    (IsIso.inv_hom_id (sphereSpectrum.{u}.truncationι 1))
  rcases (SequentialSpectrum.Hom.app (inv (sphereSpectrum.{u}.truncationι 1)) 0
    (SmashSphere.mk (fun i : Fin 0 => i.elim0) ⟨true⟩)).2 with h' | h'
  · exact absurd h' (by norm_num)
  · exact mk_true_ne_base (e.symm.trans h')

/-- A Borel weak equivalence need not be an isomorphism of the underlying spectra. -/
theorem exists_borelWeakEquivalences_not_isIso :
    ∃ (X Y : GSpectrum.{u} G) (f : X ⟶ Y),
      borelWeakEquivalences G f ∧ ¬ IsIso ((forget G).map f) :=
  ⟨_, _, (trivial G).map (sphereSpectrum.{u}.truncationι 1),
    weakEquivalences_truncationι _ 1, not_isIso_truncationι_sphereSpectrum⟩

/-- The homotopy groups of the line spectrum are trivial: its spaces are real lines. -/
theorem subsingleton_homotopyGroup_line (n : ℤ) : Subsingleton (line.homotopyGroup n) := by
  have key : ∀ z : line.homotopyGroup n, z = 1 := by
    intro z
    obtain ⟨j, x, rfl⟩ := line.homotopyGroupOf_surjective n z
    have : Subsingleton (line.Stage n.toNat ((-n).toNat + 2) j) :=
      HomotopyGroup.subsingleton_of_module (0 : ℝ)
    rw [Subsingleton.elim x 1, map_one]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- The collapse of the line spectrum with the sign action to the point spectrum. -/
def signLineToPoint : signLine ⟶ (trivial ℤˣ).obj pointSpectrum.{0} :=
  ⟨toPointSpectrum line, fun _ _ _ => rfl⟩

/-- The collapse of the line spectrum with the sign action to the point is a Borel weak
equivalence, although the action on its source is not trivial: only the underlying spectra
count. -/
theorem borelWeakEquivalences_signLineToPoint : borelWeakEquivalences ℤˣ signLineToPoint :=
  fun n => by
    have h₁ : Subsingleton (line.homotopyGroup n) := subsingleton_homotopyGroup_line n
    have h₂ : Subsingleton (pointSpectrum.{0}.homotopyGroup n) := inferInstance
    exact ⟨fun a b _ => h₁.elim a b, fun b => ⟨1, h₂.elim _ _⟩⟩

/-! ### The homotopy category -/

/-- The functor forgetting the action, on the homotopy categories: it exists because the Borel
weak equivalences are weak equivalences of the underlying spectra. -/
noncomputable def hoForget (G : Type u) [Group G] [TopologicalSpace G] :
    BorelHomotopyCategory.{u} G ⥤ HomotopyCategory.{u} :=
  Localization.Construction.lift (forget G ⋙ toHomotopyCategory)
    fun _ _ f hf => MorphismProperty.Q_inverts weakEquivalences ((forget G).map f) hf

/-- The functor forgetting the action is compatible with the universal homotopy functors. -/
theorem toBorelHomotopyCategory_comp_hoForget :
    toBorelHomotopyCategory G ⋙ hoForget G = forget G ⋙ toHomotopyCategory :=
  Localization.Construction.fac _ _

/-- On the class of an equivariant map, the functor forgetting the action gives the class of the
underlying map of spectra. -/
theorem hoForget_map (f : X ⟶ Y) :
    (hoForget G).map ((toBorelHomotopyCategory G).map f) =
      toHomotopyCategory.map (GSpectrum.Hom.hom f) :=
  rfl

/-- The universal homotopy functor inverts exactly the Borel weak equivalences: an equivariant
map becomes an isomorphism in `ho Sh_G` if and only if it is a Borel weak equivalence. -/
theorem isIso_toBorelHomotopyCategory_map_iff (f : X ⟶ Y) :
    IsIso ((toBorelHomotopyCategory G).map f) ↔ borelWeakEquivalences G f := by
  constructor
  · intro h
    have h' : IsIso ((hoForget G).map ((toBorelHomotopyCategory G).map f)) := inferInstance
    exact (weakEquivalences_iff_isIso _).2 h'
  · exact fun h => MorphismProperty.Q_inverts (borelWeakEquivalences G) f h

/-- The homotopy category is not obtained by inverting every equivariant map. -/
theorem exists_not_isIso_toBorelHomotopyCategory_map :
    ∃ (X Y : GSpectrum.{u} G) (f : X ⟶ Y), ¬ IsIso ((toBorelHomotopyCategory G).map f) :=
  ⟨_, _, _, fun h => not_borelWeakEquivalences_trivial_map_toPointSpectrum
    ((isIso_toBorelHomotopyCategory_map_iff _).1 h)⟩

/-- The homotopy category inverts maps that are not isomorphisms of the underlying spectra. -/
theorem exists_isIso_toBorelHomotopyCategory_map_not_isIso :
    ∃ (X Y : GSpectrum.{u} G) (f : X ⟶ Y),
      IsIso ((toBorelHomotopyCategory G).map f) ∧ ¬ IsIso ((forget G).map f) :=
  ⟨_, _, (trivial G).map (sphereSpectrum.{u}.truncationι 1),
    (isIso_toBorelHomotopyCategory_map_iff _).2 (weakEquivalences_truncationι _ 1),
    not_isIso_truncationι_sphereSpectrum⟩

/-- The line spectrum with the sign action is isomorphic in `ho Sh_G` to the point spectrum with
the trivial action. -/
theorem isIso_toBorelHomotopyCategory_map_signLineToPoint :
    IsIso ((toBorelHomotopyCategory ℤˣ).map signLineToPoint) :=
  (isIso_toBorelHomotopyCategory_map_iff _).2 borelWeakEquivalences_signLineToPoint

/-- The sphere spectrum and the point spectrum, with the trivial actions, are not isomorphic in
`ho Sh_G`: an isomorphism there would give one of the underlying spectra in the homotopy
category of spectra. -/
theorem isEmpty_iso_trivial_sphereSpectrum_pointSpectrum :
    IsEmpty ((toBorelHomotopyCategory G).obj ((trivial G).obj sphereSpectrum.{u}) ≅
      (toBorelHomotopyCategory G).obj ((trivial G).obj pointSpectrum.{u})) :=
  ⟨fun e => isEmpty_iso_sphereSpectrum_pointSpectrum.false ((hoForget G).mapIso e)⟩

/-- The suspension spectrum of `G₊` is not isomorphic in `ho Sh_G` to the point spectrum: its
underlying spectrum has a group `π_0` that is not trivial. -/
theorem isEmpty_iso_free_trivial_pointSpectrum [DiscreteTopology G] :
    IsEmpty ((toBorelHomotopyCategory G).obj (free G) ≅
      (toBorelHomotopyCategory G).obj ((trivial G).obj pointSpectrum.{u})) :=
  ⟨fun e => not_subsingleton_homotopyGroup_free (G := G)
    (@Function.Injective.subsingleton _ (pointSpectrum.{u}.homotopyGroup 0) _
      (homotopyGroupEquivOfIso (X := (free G).toSequentialSpectrum) (Y := pointSpectrum.{u})
        ((hoForget G).mapIso e) 0).injective inferInstance)⟩

/-- The class of the collapse of the suspension spectrum of `(ℤˣ)₊` onto the sphere spectrum is
not invertible in `ho Sh_G`. -/
theorem not_isIso_toBorelHomotopyCategory_map_freeCollapse :
    ¬ IsIso ((toBorelHomotopyCategory ℤˣ).map (freeCollapse ℤˣ)) := fun h =>
  not_borelWeakEquivalences_freeCollapse ((isIso_toBorelHomotopyCategory_map_iff _).1 h)

/-- Equivariantly homotopic maps of naive `G`-spectra have the same class in `ho Sh_G`: a
homotopy is a family of homotopies `H_n : X_n × I → Y_n` that preserve the base points and
commute with the structure maps and with the action of `G` at each time. -/
theorem toBorelHomotopyCategory_map_eq_of_homotopy (f g : X ⟶ Y)
    (H : ∀ n, C(X.space n × I, Y.space n)) (hbase : ∀ n r, H n (X.base n, r) = Y.base n)
    (hstruct : ∀ n s x r, H (n + 1) (X.structMap n (s, x), r) = Y.structMap n (s, H n (x, r)))
    (hact : ∀ n a x r, H n (X.act n a x, r) = Y.act n a (H n (x, r)))
    (h0 : ∀ n x, H n (x, 0) = SequentialSpectrum.Hom.app (GSpectrum.Hom.hom f) n x)
    (h1 : ∀ n x, H n (x, 1) = SequentialSpectrum.Hom.app (GSpectrum.Hom.hom g) n x) :
    (toBorelHomotopyCategory G).map f = (toBorelHomotopyCategory G).map g :=
  eq_in_ho_of_homotopy (SequentialSpectrum.Homotopy.ofLevelwise H hbase hstruct h0 h1)
    fun n a x => ContinuousMap.ext fun r => hact n a x r

/-- The zero map of the line spectrum with the sign action. -/
def signLineZero : signLine ⟶ signLine :=
  ⟨⟨fun _ => (ContinuousMap.const ℝ (0 : ℝ) : C(ℝ, ℝ)), fun _ => rfl,
    fun (_ : ℕ) (t : I) (_ : ℝ) => show (0 : ℝ) = (t : ℝ) * (1 - (t : ℝ)) * 0 by ring⟩,
    fun (_ : ℕ) (g : ℤˣ) (_ : ℝ) => show (0 : ℝ) = ((g : ℤ) : ℝ) * 0 by ring⟩

/-- The identity and the zero map of the line spectrum with the sign action have the same class
in `ho Sh_G`: the contraction `(x, r) ↦ (1 - r) x` of the line is an equivariant homotopy
between them. -/
theorem toBorelHomotopyCategory_map_id_signLine :
    (toBorelHomotopyCategory ℤˣ).map (𝟙 signLine) = (toBorelHomotopyCategory ℤˣ).map signLineZero :=
  toBorelHomotopyCategory_map_eq_of_homotopy (𝟙 signLine) signLineZero
    (fun _ => (⟨fun p : ℝ × I => (1 - (p.2 : ℝ)) * p.1, by fun_prop⟩ : C(ℝ × I, ℝ)))
    (fun (_ : ℕ) (r : I) => show (1 - (r : ℝ)) * 0 = 0 by ring)
    (fun (_ : ℕ) (s : I) (x : ℝ) (r : I) => show (1 - (r : ℝ)) * ((s : ℝ) * (1 - (s : ℝ)) * x) =
      (s : ℝ) * (1 - (s : ℝ)) * ((1 - (r : ℝ)) * x) by ring)
    (fun (_ : ℕ) (a : ℤˣ) (x : ℝ) (r : I) => show (1 - (r : ℝ)) * (((a : ℤ) : ℝ) * x) =
      ((a : ℤ) : ℝ) * ((1 - (r : ℝ)) * x) by ring)
    (fun (_ : ℕ) (x : ℝ) => show (1 - ((0 : I) : ℝ)) * x = x by simp)
    (fun (_ : ℕ) (x : ℝ) => show (1 - ((1 : I) : ℝ)) * x = 0 by simp)

/-- Every object of `ho Sh_G` is the image of a naive `G`-spectrum. -/
theorem toBorelHomotopyCategory_obj_surjective :
    Function.Surjective (toBorelHomotopyCategory.{u} G).obj :=
  (Localization.Construction.objEquiv (borelWeakEquivalences.{u} G)).surjective

/-- The universal property of `ho Sh_G`: a functor on naive `G`-spectra that sends the Borel weak
equivalences to isomorphisms factors through the universal homotopy functor in exactly one
way. -/
theorem existsUnique_toBorelHomotopyCategory_comp_eq {E : Type*} [Category E]
    (F : GSpectrum.{u} G ⥤ E) (hF : (borelWeakEquivalences.{u} G).IsInvertedBy F) :
    ∃! L : BorelHomotopyCategory.{u} G ⥤ E, toBorelHomotopyCategory G ⋙ L = F :=
  ⟨Localization.Construction.lift F hF, Localization.Construction.fac F hF,
    fun _ hL => Localization.Construction.uniq _ _ (hL.trans
      (Localization.Construction.fac F hF).symm)⟩

/-- Restriction along the universal homotopy functor is an equivalence from the functors on
`ho Sh_G` to the functors on naive `G`-spectra that invert the Borel weak equivalences. -/
theorem isEquivalence_whiskeringLeftFunctor (E : Type*) [Category E] :
    (Localization.whiskeringLeftFunctor (toBorelHomotopyCategory.{u} G)
      (borelWeakEquivalences G) E).IsEquivalence :=
  inferInstance

/-- The functor giving a spectrum the trivial action, on the homotopy categories. -/
noncomputable def hoTrivial (G : Type u) [Group G] [TopologicalSpace G] :
    HomotopyCategory.{u} ⥤ BorelHomotopyCategory.{u} G :=
  Localization.Construction.lift (trivial G ⋙ toBorelHomotopyCategory G)
    fun _ _ f hf => MorphismProperty.Q_inverts (borelWeakEquivalences G) ((trivial G).map f) hf

/-- The functor giving the trivial action is compatible with the universal homotopy functors. -/
theorem toHomotopyCategory_comp_hoTrivial :
    toHomotopyCategory ⋙ hoTrivial G = trivial G ⋙ toBorelHomotopyCategory G :=
  Localization.Construction.fac _ _

/-- On the homotopy categories, giving the trivial action and then forgetting it is the identity:
the homotopy category of spectra is a retract of `ho Sh_G`. -/
theorem hoTrivial_comp_hoForget : hoTrivial G ⋙ hoForget G = 𝟭 HomotopyCategory.{u} :=
  Localization.Construction.uniq _ _ rfl

/-- Giving the trivial action is injective on homotopy classes of maps, `[A, B] → [A, B]^{hG}`:
forgetting the action is a retraction. -/
theorem hoTrivial_map_injective (A B : HomotopyCategory.{u}) :
    Function.Injective ((hoTrivial G).map : (A ⟶ B) → ((hoTrivial G).obj A ⟶ (hoTrivial G).obj B)) :=
  haveI : (hoTrivial G).Faithful :=
    Functor.Faithful.of_comp_eq (hoTrivial_comp_hoForget (G := G))
  (hoTrivial G).map_injective

/-- A set of morphisms of `ho Sh_G` with more than one element: the set `[S, S]^{hG}` of
equivariant homotopy classes of self-maps of the sphere spectrum with the trivial action contains
the set `[S, S] ≃ π_0 S`, which is not trivial. -/
theorem nontrivial_borelHomotopyClasses_trivial_sphereSpectrum :
    Nontrivial (BorelHomotopyClasses ((trivial G).obj sphereSpectrum.{u})
      ((trivial G).obj sphereSpectrum.{u})) := by
  have h : Nontrivial (HomotopyClasses sphereSpectrum.{u} sphereSpectrum.{u}) :=
    (sphereHomotopyClassesEquiv sphereSpectrum.{u}).nontrivial
  obtain ⟨φ, ψ, hφψ⟩ := h
  exact ⟨(hoTrivial G).map φ, (hoTrivial G).map ψ, fun e => hφψ (hoTrivial_map_injective _ _ e)⟩

end GSpectrumSanity
