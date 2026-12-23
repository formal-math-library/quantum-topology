import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Canon.Lemmas.StableHomotopy.SuspensionTowerConnectivity
import Canon.Lemmas.StableHomotopy.FundamentalLoops
import Canon.Lemmas.StableHomotopy.StageShift
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Tests for spectra, their homotopy groups and the homotopy category

The examples are the point spectrum, the suspension spectra of pointed spaces, among them the
sphere spectrum with spaces `S^k ∧ S⁰`, the spectra with constant structure maps, the truncations
of the sphere spectrum, and the sphere spectra `S^k` of Example 6.3 for all integers `k`, obtained
from the sphere spectrum by shifting its spaces forwards or backwards.

* Spectra: the structure maps descend uniquely to pointed maps out of the reduced suspensions
  `S¹ ∧ X_n`, and are never injective on the cylinder; those of a suspension spectrum are the
  quotient maps onto the reduced suspensions, and those of the sphere spectrum are not constant.
* Maps: the set of maps is the subset of the product of the sets of maps `X_n → Y_n` cut out by
  the two conditions; the point spectrum is a zero object; a suspension spectrum is free on its
  `0`-th space; a pointed map induces the map of suspension spectra made of its suspensions;
  families of pointed maps that do not commute with the structure maps are not maps of spectra;
  the backward shift of spectra is left adjoint to the shift.
* Homotopy groups: the universal property of the colimit, over the stages of the definition and
  over all the groups `π_{n+k} (X_k)` with `n + k ≥ 1`; trivial for spectra with constant
  structure maps, although their stages need not be; `π_0` of the sphere spectrum is not trivial;
  functoriality.
* Homotopy groups and the degree: shifting the spaces of a spectrum shifts its homotopy groups,
  naturally; a spectrum whose `k`-th space is `(k-1)`-connected has no homotopy in negative
  degrees, so the sphere spectrum has none; the group `π_n (S^k)` is trivial for `n < k` and not
  for `n = k`.
* Weak equivalences: isomorphisms, two out of three, maps that are homeomorphisms from some
  level on, such as the inclusions of the truncations of the sphere spectrum (Example 6.5); a map
  is one exactly when its shift is; the map of the sphere spectrum to the point is not one, no
  map `S^k → S^l` with `k ≠ l` is one, and a weak equivalence need not be an isomorphism.
* The homotopy category: a map becomes invertible exactly when it is a weak equivalence,
  homotopic maps become equal, the sphere and the point are not isomorphic there and neither are
  `S^k` and `S^l` for `k ≠ l`, distinct maps can become equal but the identity and the constant
  map of the sphere spectrum do not, the shift and the backward shift become inverse
  equivalences, the sphere spectrum `S^k` corepresents `π_k` for every integer `k`
  (Example 6.3), and the universal property.
-/

namespace SequentialSpectrumSanity

universe u

open CategoryTheory SequentialSpectrum SuspensionTower
open scoped unitInterval Topology

/-! ### Examples of spectra -/

/-- The spectrum all of whose spaces are one point. -/
def point : SequentialSpectrum.{u} where
  space _ := PUnit
  base _ := PUnit.unit
  structMap _ := ContinuousMap.const _ PUnit.unit
  structMap_zero _ _ := rfl
  structMap_one _ _ := rfl
  structMap_base _ _ := rfl

/-- The suspension spectrum of a pointed space `Z`: its `k`-th space is the iterated reduced
suspension `S^k ∧ Z` and its structure maps are the quotient maps
`I × (S^k ∧ Z) → S¹ ∧ (S^k ∧ Z)`. -/
def suspensionSpectrum (Z : PointedSpace.{u}) : SequentialSpectrum.{u} where
  space k := (Z.iter k).carrier
  base k := (Z.iter k).base
  structMap k := (Z.iter k).glue
  structMap_zero k x := (Z.iter k).glue_zero x
  structMap_one k x := (Z.iter k).glue_one x
  structMap_base k t := (Z.iter k).glue_base t

/-- The sphere spectrum: the suspension spectrum of the two-point space `S⁰`, with `k`-th space
`S^k ∧ S⁰`. -/
def sphere : SequentialSpectrum.{u} := suspensionSpectrum sphereZero

/-- The spectrum with all spaces equal to a pointed space `Z` and constant structure maps. -/
def constant (Z : PointedSpace.{u}) : SequentialSpectrum.{u} where
  space _ := Z.carrier
  base _ := Z.base
  structMap _ := ContinuousMap.const _ Z.base
  structMap_zero _ _ := rfl
  structMap_one _ _ := rfl
  structMap_base _ _ := rfl

/-- The spectrum made of pointed spaces `Z_n` and pointed maps `s_n : S¹ ∧ Z_n → Z_{n+1}` out of
their reduced suspensions: its structure maps are the composites of the `s_n` with the quotient
maps of the cylinders. -/
def ofPointedMaps (Z : ℕ → PointedSpace.{u}) (s : ∀ n, C((Z n).susp.carrier, (Z (n + 1)).carrier))
    (hs : ∀ n, s n (Z n).susp.base = (Z (n + 1)).base) : SequentialSpectrum.{u} where
  space n := (Z n).carrier
  base n := (Z n).base
  structMap n := (s n).comp (Z n).glue
  structMap_zero n x := (congrArg (s n) ((Z n).glue_zero x)).trans (hs n)
  structMap_one n x := (congrArg (s n) ((Z n).glue_one x)).trans (hs n)
  structMap_base n t := (congrArg (s n) ((Z n).glue_base t)).trans (hs n)

/-! ### The structure maps -/

/-- A structure map sends the collapsed points of the cylinder `I × X_n`, those on an end or
over the base point, to the base point of `X_{n+1}`. -/
theorem structMap_of_collapsed (X : SequentialSpectrum.{u}) (n : ℕ) (p : I × X.space n)
    (h : Collapsed (X.base n) p) : X.structMap n p = X.base (n + 1) := by
  obtain ⟨t, x⟩ := p
  rcases h with h | h | h
  · obtain rfl : t = 0 := h
    exact X.structMap_zero n x
  · obtain rfl : t = 1 := h
    exact X.structMap_one n x
  · obtain rfl : x = X.base n := h
    exact X.structMap_base n t

/-- The structure map `I × X_n → X_{n+1}` of a spectrum is the composite of the quotient map
onto the reduced suspension `S¹ ∧ X_n` with exactly one continuous map
`s_n : S¹ ∧ X_n → X_{n+1}`, and `s_n` preserves the base points. -/
theorem existsUnique_structMap_eq_comp_glue (X : SequentialSpectrum.{u}) (n : ℕ) :
    ∃! s : C((⟨X.space n, X.base n⟩ : PointedSpace.{u}).susp.carrier, X.space (n + 1)),
      s (⟨X.space n, X.base n⟩ : PointedSpace.{u}).susp.base = X.base (n + 1) ∧
        s.comp (⟨X.space n, X.base n⟩ : PointedSpace.{u}).glue = X.structMap n := by
  refine ⟨(⟨X.space n, X.base n⟩ : PointedSpace.{u}).suspLift (X.structMap n) fun p q hp hq =>
    (structMap_of_collapsed X n p hp).trans (structMap_of_collapsed X n q hq).symm,
    ⟨X.structMap_zero n _, rfl⟩, fun s hs => ContinuousMap.ext fun z => ?_⟩
  obtain ⟨p, rfl⟩ := (⟨X.space n, X.base n⟩ : PointedSpace.{u}).glue_surjective z
  exact congrArg (fun g : C(I × X.space n, X.space (n + 1)) => g p) hs.2

/-- Conversely, pointed maps `s_n : S¹ ∧ Z_n → Z_{n+1}` are the maps through which the structure
maps of the spectrum `ofPointedMaps Z s` factor. -/
theorem structMap_ofPointedMaps (Z : ℕ → PointedSpace.{u})
    (s : ∀ n, C((Z n).susp.carrier, (Z (n + 1)).carrier))
    (hs : ∀ n, s n (Z n).susp.base = (Z (n + 1)).base) (n : ℕ) (p : I × (Z n).carrier) :
    (ofPointedMaps Z s hs).structMap n p = s n ((Z n).glue p) :=
  rfl

/-- The two ends of the interval are different points. -/
theorem unitInterval_zero_ne_one : (0 : I) ≠ 1 := fun h =>
  absurd (congrArg Subtype.val h) (by norm_num)

/-- A structure map is never injective on the cylinder `I × X_n`: the two end points over the
base point have the same image. In particular a projection `I × Z → Z` is not a structure
map. -/
theorem not_injective_structMap (X : SequentialSpectrum.{u}) (n : ℕ) :
    ¬ Function.Injective (X.structMap n) := fun h =>
  unitInterval_zero_ne_one (congrArg Prod.fst
    (h ((X.structMap_zero n (X.base n)).trans (X.structMap_one n (X.base n)).symm)))

/-- The `0`-th space of the sphere spectrum is the two-point space `S⁰`, and its base point is
the point `false`. -/
theorem exists_homeomorph_space_zero_sphere :
    ∃ e : (sphere.{u}).space 0 ≃ₜ ULift.{u} Bool, e ((sphere.{u}).base 0) = ULift.up false :=
  ⟨Homeomorph.refl _, rfl⟩

/-- The structure maps of a suspension spectrum identify two points of the cylinder
`I × (S^k ∧ Z)` exactly when the points are equal or both collapsed, that is, on an end of the
interval or over the base point. -/
theorem structMap_suspensionSpectrum_eq_iff (Z : PointedSpace.{u}) (k : ℕ)
    (p q : I × (suspensionSpectrum Z).space k) :
    (suspensionSpectrum Z).structMap k p = (suspensionSpectrum Z).structMap k q ↔
      p = q ∨ ((p.1 = 0 ∨ p.1 = 1 ∨ p.2 = (suspensionSpectrum Z).base k) ∧
        (q.1 = 0 ∨ q.1 = 1 ∨ q.2 = (suspensionSpectrum Z).base k)) :=
  (Z.iter k).glue_eq_iff p q

/-- The structure maps of a suspension spectrum are onto. -/
theorem structMap_suspensionSpectrum_surjective (Z : PointedSpace.{u}) (k : ℕ) :
    Function.Surjective ((suspensionSpectrum Z).structMap k) :=
  (Z.iter k).glue_surjective

/-- The structure maps of a suspension spectrum are quotient maps: with the two statements
before, the space `S^(k+1) ∧ Z` is the cylinder `I × (S^k ∧ Z)` with its two ends and the
interval over the base point collapsed to a point, the reduced suspension `S¹ ∧ (S^k ∧ Z)`. -/
theorem isQuotientMap_structMap_suspensionSpectrum (Z : PointedSpace.{u}) (k : ℕ) :
    Topology.IsQuotientMap ((suspensionSpectrum Z).structMap k) :=
  isQuotientMap_quotient_mk'

/-- The `0`-th structure map of the suspension spectrum of `Z` is the quotient map
`I × Z → S¹ ∧ Z` onto the reduced suspension. -/
theorem structMap_suspensionSpectrum_zero (Z : PointedSpace.{u}) :
    (suspensionSpectrum Z).structMap 0 = Z.glue :=
  rfl

/-- The first structure map of the sphere spectrum is not constant: the point of `S¹` over the
middle of the interval is not the base point. -/
theorem structMap_sphere_ne_base :
    (sphere.{u}).structMap 0 (⟨1 / 2, by norm_num, by norm_num⟩, ULift.up true) ≠
      (sphere.{u}).base 1 :=
  glue_half_ne_base

/-- Structure maps need not be constant. -/
theorem exists_structMap_ne_base :
    ∃ (X : SequentialSpectrum.{u}) (n : ℕ) (p : I × X.space n),
      X.structMap n p ≠ X.base (n + 1) :=
  ⟨sphere, 0, _, structMap_sphere_ne_base⟩

/-- Structure maps may be constant on spaces with more than one point: the adjoint maps
`X_n → Ω X_{n+1}` need not be injective, as they are for an `Ω`-spectrum. -/
theorem exists_structMap_eq_base :
    ∃ X : SequentialSpectrum.{u}, (∃ x, x ≠ X.base 0) ∧
      ∀ n p, X.structMap n p = X.base (n + 1) :=
  ⟨constant sphereZero, ⟨ULift.up true, fun h => Bool.noConfusion (congrArg ULift.down h)⟩,
    fun _ _ => rfl⟩

/-! ### Maps of spectra -/

variable {X Y Z : SequentialSpectrum.{u}}

/-- The map of a spectrum to the point spectrum. -/
def toPoint (X : SequentialSpectrum.{u}) : X ⟶ point :=
  ⟨fun _ => ContinuousMap.const _ PUnit.unit, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The map of the point spectrum to a spectrum: the base points. -/
def fromPoint (X : SequentialSpectrum.{u}) : point ⟶ X :=
  ⟨fun n => ContinuousMap.const _ (X.base n), fun _ => rfl,
    fun n t _ => (X.structMap_base n t).symm⟩

/-- A spectrum has exactly one map to the point spectrum. -/
theorem hom_point_eq (f g : X ⟶ point) : f = g :=
  SequentialSpectrum.hom_ext fun _ _ => rfl

/-- The point spectrum has exactly one map to a spectrum, since maps of spectra preserve the
base points. -/
theorem point_hom_eq (f g : point ⟶ X) : f = g :=
  SequentialSpectrum.hom_ext fun n _ => (f.app_base n).trans (g.app_base n).symm

/-- The point spectrum is a zero object of the category of spectra. -/
theorem isZero_point : Limits.IsZero point.{u} :=
  ⟨fun X => ⟨⟨⟨fromPoint X⟩, fun f => point_hom_eq f _⟩⟩,
    fun X => ⟨⟨⟨toPoint X⟩, fun f => hom_point_eq f _⟩⟩⟩

/-- The composite of two maps of spectra is computed on each space. -/
theorem comp_app_apply (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : X.space n) :
    Hom.app (f ≫ g) n x = Hom.app g n (Hom.app f n x) :=
  rfl

/-- The set of maps of spectra `X → Y` is a subset of the product of the sets of continuous maps
`X_n → Y_n`: a map of spectra is determined by its sequence of maps. -/
theorem app_injective (X Y : SequentialSpectrum.{u}) :
    Function.Injective fun f : X ⟶ Y => Hom.app f :=
  fun _ _ h => Hom.ext h

/-- The subset of the product formed by the maps of spectra: the sequences of maps that preserve
the base points and commute with the structure maps. -/
theorem range_app (X Y : SequentialSpectrum.{u}) :
    Set.range (fun f : X ⟶ Y => Hom.app f) =
      {g | (∀ n, g n (X.base n) = Y.base n) ∧
        ∀ n t x, g (n + 1) (X.structMap n (t, x)) = Y.structMap n (t, g n x)} :=
  Set.ext fun g => ⟨fun ⟨f, hf⟩ => hf ▸ ⟨f.app_base, f.app_structMap⟩,
    fun hg => ⟨⟨g, hg.1, hg.2⟩, rfl⟩⟩

/-- A map out of a spectrum whose structure maps are onto, such as a suspension spectrum, is
determined by its map of `0`-th spaces. -/
theorem hom_eq_of_app_zero_eq (X Y : SequentialSpectrum.{u})
    (hX : ∀ n, Function.Surjective (X.structMap n)) (f g : X ⟶ Y)
    (h : Hom.app f 0 = Hom.app g 0) : f = g := by
  refine SequentialSpectrum.hom_ext fun k => ?_
  induction k with
  | zero => exact fun x => congrArg (fun ψ : C(X.space 0, Y.space 0) => ψ x) h
  | succ k ih =>
    intro y
    obtain ⟨⟨t, x⟩, rfl⟩ := hX k y
    rw [f.app_structMap, g.app_structMap, ih x]

/-- The composite of a structure map with a pointed map `ψ : W → X_k` on the second factor sends
the collapsed points of the cylinder `I × W` to the base point. -/
theorem structMap_map_of_collapsed (X : SequentialSpectrum.{u}) (k : ℕ) (W : PointedSpace.{u})
    (ψ : C(W.carrier, X.space k)) (hψ : ψ W.base = X.base k) (p : I × W.carrier)
    (hp : Collapsed W.base p) : X.structMap k (p.1, ψ p.2) = X.base (k + 1) := by
  obtain ⟨t, z⟩ := p
  rcases hp with h | h | h
  · exact structMap_of_collapsed X k _ (Or.inl h)
  · exact structMap_of_collapsed X k _ (Or.inr (Or.inl h))
  · exact structMap_of_collapsed X k _ (Or.inr (Or.inr ((congrArg ψ h).trans hψ)))

/-- The maps `S^k ∧ Z → X_k` that a pointed map `φ : Z → X_0` generates: the next one sends the
class of `(t, z)` to the image of `(t, ψ z)` under the structure map of `X`. -/
def suspensionExtend (Z : PointedSpace.{u}) (X : SequentialSpectrum.{u})
    (φ : C(Z.carrier, X.space 0)) (hφ : φ Z.base = X.base 0) :
    ∀ k, {ψ : C((Z.iter k).carrier, X.space k) // ψ (Z.iter k).base = X.base k}
  | 0 => ⟨φ, hφ⟩
  | k + 1 =>
    ⟨(Z.iter k).suspLift
      ((X.structMap k).comp ((ContinuousMap.id I).prodMap (suspensionExtend Z X φ hφ k).1))
      fun p q hp hq =>
        (structMap_map_of_collapsed X k (Z.iter k) _ (suspensionExtend Z X φ hφ k).2 p hp).trans
          (structMap_map_of_collapsed X k (Z.iter k) _ (suspensionExtend Z X φ hφ k).2 q hq).symm,
      X.structMap_zero k _⟩

/-- The suspension spectrum is free on its `0`-th space: a pointed map `φ : Z → X_0` is the
`0`-th map of exactly one map of spectra `Σ^∞ Z → X`. -/
theorem existsUnique_hom_suspensionSpectrum (Z : PointedSpace.{u}) (X : SequentialSpectrum.{u})
    (φ : C(Z.carrier, X.space 0)) (hφ : φ Z.base = X.base 0) :
    ∃! f : suspensionSpectrum Z ⟶ X, Hom.app f 0 = φ :=
  ⟨⟨fun k => (suspensionExtend Z X φ hφ k).1, fun k => (suspensionExtend Z X φ hφ k).2,
      fun _ _ _ => rfl⟩, rfl,
    fun _ hg => hom_eq_of_app_zero_eq _ _ (structMap_suspensionSpectrum_surjective Z) _ _ hg⟩

/-- A pointed map `f : A → B` induces the map of suspension spectra `Σ^∞ A → Σ^∞ B` whose maps are
its iterated reduced suspensions. -/
def suspensionSpectrumMap {A B : PointedSpace.{u}} (f : C(A.carrier, B.carrier))
    (hf : f A.base = B.base) : suspensionSpectrum A ⟶ suspensionSpectrum B :=
  ⟨fun k => (suspensionExtend A (suspensionSpectrum B) f hf k).1,
    fun k => (suspensionExtend A (suspensionSpectrum B) f hf k).2, fun _ _ _ => rfl⟩

/-- The induced map of suspension spectra is `f` on the `0`-th spaces, and each next map is the
reduced suspension of the one before: the class of `(t, x)` goes to the class of `(t, f_n x)`. -/
theorem suspensionSpectrumMap_app {A B : PointedSpace.{u}} (f : C(A.carrier, B.carrier))
    (hf : f A.base = B.base) :
    Hom.app (suspensionSpectrumMap f hf) 0 = f ∧ ∀ (n : ℕ) (t : I) (x : (A.iter n).carrier),
      Hom.app (suspensionSpectrumMap f hf) (n + 1) ((A.iter n).glue (t, x)) =
        (B.iter n).glue (t, Hom.app (suspensionSpectrumMap f hf) n x) :=
  ⟨rfl, fun _ _ _ => rfl⟩

/-- Composites of pointed maps induce the composites of the maps of suspension spectra. -/
theorem suspensionSpectrumMap_comp {A B W : PointedSpace.{u}} (f : C(A.carrier, B.carrier))
    (hf : f A.base = B.base) (g : C(B.carrier, W.carrier)) (hg : g B.base = W.base) :
    suspensionSpectrumMap (g.comp f) ((congrArg g hf).trans hg) =
      suspensionSpectrumMap f hf ≫ suspensionSpectrumMap g hg :=
  hom_eq_of_app_zero_eq _ _ (structMap_suspensionSpectrum_surjective A) _ _ rfl

/-- No map of the sphere spectrum to itself moves the base point of `S⁰` to the other point:
maps of spectra preserve the base points. -/
theorem not_exists_hom_sphere_app_zero_base :
    ¬ ∃ f : sphere.{u} ⟶ sphere, Hom.app f 0 (ULift.up false) = ULift.up true := by
  rintro ⟨f, hf⟩
  exact Bool.noConfusion (congrArg ULift.down ((f.app_base 0).symm.trans hf))

/-- No map of the sphere spectrum to itself is the identity on `S⁰` and constant on `S¹`: maps
of spectra commute with the structure maps. -/
theorem not_exists_hom_sphere_id_const :
    ¬ ∃ f : sphere.{u} ⟶ sphere,
      (∀ x, Hom.app f 0 x = x) ∧ ∀ y, Hom.app f 1 y = (sphere.{u}).base 1 := by
  rintro ⟨f, h₀, h₁⟩
  refine structMap_sphere_ne_base.{u} ?_
  have e := f.app_structMap 0 ⟨1 / 2, by norm_num, by norm_num⟩ (ULift.up true)
  exact ((congrArg (fun w => (sphere.{u}).structMap 0 (_, w)) (h₀ _)).symm.trans e.symm).trans
    (h₁ _)

/-! ### Homotopy groups -/

/-- The bonding map from a stage to the next one is the suspension homomorphism. -/
theorem bonding_next (X : SequentialSpectrum.{u}) (a b j : ℕ) (x : X.Stage a b j) :
    X.bonding a b j (j + 1) (Nat.le_succ j) x = X.suspensionHom (b + j) (a + 2 + j) x := by
  have h := X.bonding_succ a b (le_refl j) x
  rwa [X.bonding_self] at h

/-- A spectrum whose structure maps are constant has trivial homotopy groups: every class of a
stage is killed by one suspension. -/
theorem subsingleton_homotopyGroup_of_structMap_eq_base (X : SequentialSpectrum.{u})
    (h : ∀ k p, X.structMap k p = X.base (k + 1)) (n : ℤ) : Subsingleton (X.homotopyGroup n) := by
  have key : ∀ z : X.homotopyGroup n, z = 1 := by
    intro z
    obtain ⟨j, x, rfl⟩ := X.homotopyGroupOf_surjective n z
    refine (X.homotopyGroupOf_eq_one_iff n j x).2 ⟨j + 1, Nat.le_succ j, ?_⟩
    rw [bonding_next]
    induction x using Quotient.inductionOn with
    | _ γ => exact congrArg Quotient.mk' (GenLoop.ext _ _ fun y => h _ _)
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- The homotopy groups of the point spectrum are trivial. -/
theorem subsingleton_homotopyGroup_point (n : ℤ) :
    Subsingleton ((point.{u}).homotopyGroup n) :=
  subsingleton_homotopyGroup_of_structMap_eq_base point (fun _ _ => rfl) n

/-- The homotopy groups of a spectrum with constant structure maps are trivial. -/
theorem subsingleton_homotopyGroup_constant (Z : PointedSpace.{u}) (n : ℤ) :
    Subsingleton ((constant Z).homotopyGroup n) :=
  subsingleton_homotopyGroup_of_structMap_eq_base (constant Z) (fun _ _ => rfl) n

/-- The suspension of the collapse loop of `S^k ∧ S⁰` along the structure map of the sphere
spectrum is the collapse loop of `S^(k+1) ∧ S⁰`. -/
theorem suspendLoop_collapseLoop (k : ℕ) :
    (sphere.{u}).suspendLoop k k (collapseLoop k) = collapseLoop (k + 1) :=
  rfl

/-- The class of the collapse loop of `S^(2+j) ∧ S⁰` in the stage `π_{2+j} (S^(2+j) ∧ S⁰)` of
`π_0` of the sphere spectrum. -/
def collapseClass (j : ℕ) : (sphere.{u}).Stage 0 2 j :=
  (⟦collapseLoop (2 + j)⟧ :
    HomotopyGroup (Fin (2 + j)) (sphereZero.iter (2 + j)).carrier (sphereZero.iter (2 + j)).base)

/-- The suspension homomorphisms carry the class of the collapse loop of `S² ∧ S⁰` to the
classes of the later collapse loops. -/
theorem bonding_collapseClass (j : ℕ) (hj : 0 ≤ j) :
    (sphere.{u}).bonding 0 2 0 j hj (collapseClass 0) = collapseClass j := by
  induction j with
  | zero => exact sphere.bonding_self 0 2 0 _
  | succ j ih =>
    rw [sphere.bonding_succ 0 2 (Nat.zero_le j), ih (Nat.zero_le j)]
    rfl

/-- The class of the collapse loop of `S² ∧ S⁰`, an element of the stage `π_2 (S² ∧ S⁰)`, is not
the unit of `π_0` of the sphere spectrum. -/
theorem homotopyGroupOf_collapseClass_ne_one :
    (sphere.{u}).homotopyGroupOf 0 0 (collapseClass 0) ≠ 1 := by
  intro h
  obtain ⟨j, hj, e⟩ := ((sphere.{u}).homotopyGroupOf_eq_one_iff 0 0 (collapseClass 0)).1 h
  exact mk_collapseLoop_ne_const (2 + j) (by omega) ((bonding_collapseClass j hj).symm.trans e)

/-- `π_0` of the sphere spectrum is not a trivial group. -/
theorem not_subsingleton_homotopyGroup_sphere :
    ¬ Subsingleton ((sphere.{u}).homotopyGroup 0) := fun h =>
  homotopyGroupOf_collapseClass_ne_one (h.elim _ _)

/-- There is a spectrum with a homotopy group that is not trivial. -/
theorem exists_not_subsingleton_homotopyGroup :
    ∃ X : SequentialSpectrum.{u}, ¬ Subsingleton (X.homotopyGroup 0) :=
  ⟨sphere, not_subsingleton_homotopyGroup_sphere⟩

/-- The colimit is taken along the suspension homomorphisms, and is not its first stage: in the
spectrum with all spaces `S² ∧ S⁰` and constant structure maps, the stage `π_2 (S² ∧ S⁰)` of
`π_0` has a class that is not trivial, and the class dies in `π_0`. -/
theorem exists_ne_one_homotopyGroupOf_eq_one :
    ∃ x : (constant (sphereZero.{u}.iter 2)).Stage 0 2 0,
      x ≠ 1 ∧ (constant (sphereZero.{u}.iter 2)).homotopyGroupOf 0 0 x = 1 := by
  have h := subsingleton_homotopyGroup_constant (sphereZero.{u}.iter 2) 0
  exact ⟨(⟦collapseLoop 2⟧ :
    HomotopyGroup (Fin 2) (sphereZero.iter 2).carrier (sphereZero.iter 2).base),
    mk_collapseLoop_ne_const 2 (by omega), Subsingleton.elim _ _⟩

/-- The group `π_n X` is the colimit of its stages `π_{n+k} (X_k)`: homomorphisms `φ_j` from the
stages to a group that are compatible with the suspension homomorphisms factor through exactly
one homomorphism out of `π_n X`. -/
theorem existsUnique_homotopyGroup_lift (X : SequentialSpectrum.{u}) (n : ℤ) {A : Type*}
    [Group A] (φ : ∀ j, X.Stage n.toNat ((-n).toNat + 2) j →* A)
    (hφ : ∀ j x,
      φ (j + 1) (X.suspensionHom ((-n).toNat + 2 + j) (n.toNat + 2 + j) x) = φ j x) :
    ∃! ψ : X.homotopyGroup n →* A, ∀ j x, ψ (X.homotopyGroupOf n j x) = φ j x := by
  have compat : ∀ i j (h : i ≤ j) (x : X.Stage n.toNat ((-n).toNat + 2) i),
      φ i x = φ j (X.bonding n.toNat ((-n).toNat + 2) i j h x) := by
    intro i j h x
    induction j, h using Nat.le_induction with
    | base => rw [X.bonding_self]
    | succ j h ih => rw [X.bonding_succ _ _ h, hφ, ih]
  refine ⟨⟨⟨DirectLimit.lift _ (fun j x => φ j x) compat,
      (congrArg (DirectLimit.lift _ (fun j x => φ j x) compat)
        (map_one (X.homotopyGroupOf n 0)).symm).trans (map_one (φ 0))⟩, fun x y => ?_⟩,
    fun j x => rfl, fun ψ hψ => MonoidHom.ext fun z => ?_⟩
  · induction x, y using DirectLimit.induction₂ with
    | _ i x y =>
      change DirectLimit.lift _ _ compat (X.homotopyGroupOf n i x * X.homotopyGroupOf n i y) =
        φ i x * φ i y
      rw [← map_mul]
      exact map_mul (φ i) x y
  · obtain ⟨j, x, rfl⟩ := X.homotopyGroupOf_surjective n z
    exact hψ j x

instance (m d : ℕ) [h : Nonempty (Fin m)] : Nonempty (Fin (m + d)) :=
  Fin.pos_iff_nonempty.1 (Nat.lt_of_lt_of_le (Fin.pos_iff_nonempty.2 h) (Nat.le_add_right m d))

/-- The `d`-fold suspension homomorphism `π_m (X_k) → π_{m+d} (X_{k+d})`, for `m ≥ 1`. -/
noncomputable def iteratedSuspensionHom (X : SequentialSpectrum.{u}) (k m : ℕ)
    [Nonempty (Fin m)] : ∀ d : ℕ, HomotopyGroup (Fin m) (X.space k) (X.base k) →*
      HomotopyGroup (Fin (m + d)) (X.space (k + d)) (X.base (k + d))
  | 0 => MonoidHom.id _
  | d + 1 => (X.suspensionHom (k + d) (m + d)).comp (iteratedSuspensionHom X k m d)

theorem castLevel_rfl (X : SequentialSpectrum.{u}) {k m : ℕ} [Nonempty (Fin m)]
    (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) : X.castLevel rfl rfl x = x := rfl

theorem castLevel_castLevel (X : SequentialSpectrum.{u}) {k k' k'' m m' m'' : ℕ}
    [Nonempty (Fin m)] [Nonempty (Fin m')] [Nonempty (Fin m'')] (hk : k = k') (hm : m = m')
    (hk' : k' = k'') (hm' : m' = m'') (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) :
    X.castLevel hk' hm' (X.castLevel hk hm x) = X.castLevel (hk.trans hk') (hm.trans hm') x := by
  subst hk hm hk' hm'
  rfl

/-- Suspending first and then `d` times is suspending `d` times and then once. -/
theorem iteratedSuspensionHom_suspensionHom (X : SequentialSpectrum.{u}) (k m : ℕ)
    [Nonempty (Fin m)] (d : ℕ) (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) :
    iteratedSuspensionHom X (k + 1) (m + 1) d (X.suspensionHom k m x) =
      X.castLevel (by omega) (by omega)
        (X.suspensionHom (k + d) (m + d) (iteratedSuspensionHom X k m d x)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change X.suspensionHom (k + 1 + d) (m + 1 + d)
      (iteratedSuspensionHom X (k + 1) (m + 1) d (X.suspensionHom k m x)) = _
    rw [ih, X.suspensionHom_castLevel]
    rfl

/-- The bonding maps are the iterated suspension homomorphisms. -/
theorem bonding_eq_iteratedSuspensionHom (X : SequentialSpectrum.{u}) (a b j d : ℕ)
    (x : X.Stage a b j) :
    X.bonding a b j (j + d) (Nat.le_add_right j d) x =
      X.castLevel (by omega) (by omega) (iteratedSuspensionHom X (b + j) (a + 2 + j) d x) := by
  induction d with
  | zero => exact X.bonding_self a b j x
  | succ d ih =>
    rw [show X.bonding a b j (j + (d + 1)) (Nat.le_add_right j (d + 1)) x =
      X.suspensionHom (b + (j + d)) (a + 2 + (j + d))
        (X.bonding a b j (j + d) (Nat.le_add_right j d) x) from
      X.bonding_succ a b (Nat.le_add_right j d) x, ih, X.suspensionHom_castLevel]
    rfl

/-- The class in `π_n X` of an element of `π_m (X_k)`, for all `k` and `m ≥ 1` with `m = n + k`:
the class of its suspension in a stage of the colimit. -/
noncomputable def stageClass (X : SequentialSpectrum.{u}) (n : ℤ) (k m : ℕ) [Nonempty (Fin m)]
    (h : (m : ℤ) = n + k) : HomotopyGroup (Fin m) (X.space k) (X.base k) →* X.homotopyGroup n :=
  (X.homotopyGroupOf n k).comp (((X.castLevel (Nat.add_comm k _) (by omega)).toMonoidHom).comp
    (iteratedSuspensionHom X k m ((-n).toNat + 2)))

/-- The class of an element of a stage does not change when the stage is written differently. -/
theorem homotopyGroupOf_castLevel (X : SequentialSpectrum.{u}) (n : ℤ) {j j' : ℕ} (hj : j = j')
    (y : X.Stage n.toNat ((-n).toNat + 2) j) :
    X.homotopyGroupOf n j' (X.castLevel (by omega) (by omega) y) = X.homotopyGroupOf n j y := by
  subst hj
  rfl

/-- The class of a suspension is the class of the element. -/
theorem stageClass_suspensionHom (X : SequentialSpectrum.{u}) (n : ℤ) (k m : ℕ)
    [Nonempty (Fin m)] (h : (m : ℤ) = n + k)
    (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) :
    stageClass X n (k + 1) (m + 1) (by push_cast; omega) (X.suspensionHom k m x) =
      stageClass X n k m h x := by
  change X.homotopyGroupOf n (k + 1) (X.castLevel _ _
    (iteratedSuspensionHom X (k + 1) (m + 1) ((-n).toNat + 2) (X.suspensionHom k m x))) =
    X.homotopyGroupOf n k (X.castLevel _ _ (iteratedSuspensionHom X k m ((-n).toNat + 2) x))
  rw [iteratedSuspensionHom_suspensionHom, castLevel_castLevel,
    ← X.homotopyGroupOf_suspension n k, X.suspensionHom_castLevel]

/-- On the stages of the colimit, the class is the canonical map to the colimit. -/
theorem stageClass_stage (X : SequentialSpectrum.{u}) (n : ℤ) (j : ℕ)
    (x : X.Stage n.toNat ((-n).toNat + 2) j) :
    stageClass X n ((-n).toNat + 2 + j) (n.toNat + 2 + j) (by push_cast; omega) x =
      X.homotopyGroupOf n j x := by
  change X.homotopyGroupOf n ((-n).toNat + 2 + j) (X.castLevel _ _
    (iteratedSuspensionHom X ((-n).toNat + 2 + j) (n.toNat + 2 + j) ((-n).toNat + 2) x)) = _
  rw [← X.homotopyGroupOf_bonding n (Nat.le_add_right j ((-n).toNat + 2)) x,
    bonding_eq_iteratedSuspensionHom,
    ← homotopyGroupOf_castLevel X n (Nat.add_comm j ((-n).toNat + 2)), castLevel_castLevel]

/-- The group `π_n X` is the colimit of the groups `π_{n+k} (X_k)` over all `k ≥ 0` with
`n + k ≥ 1`, not only over the stages used to define it: homomorphisms from these groups to a
group that are compatible with the suspension homomorphisms factor through exactly one
homomorphism out of `π_n X`. -/
theorem existsUnique_lift_stageClass (X : SequentialSpectrum.{u}) (n : ℤ) {A : Type*} [Group A]
    (g : ∀ (k m : ℕ) [Nonempty (Fin m)], (m : ℤ) = n + k →
      (HomotopyGroup (Fin m) (X.space k) (X.base k) →* A))
    (hg : ∀ (k m : ℕ) [Nonempty (Fin m)] (h : (m : ℤ) = n + k)
      (x : HomotopyGroup (Fin m) (X.space k) (X.base k)),
      g (k + 1) (m + 1) (by push_cast; omega) (X.suspensionHom k m x) = g k m h x) :
    ∃! ψ : X.homotopyGroup n →* A, ∀ (k m : ℕ) [Nonempty (Fin m)] (h : (m : ℤ) = n + k)
      (x : HomotopyGroup (Fin m) (X.space k) (X.base k)),
      ψ (stageClass X n k m h x) = g k m h x := by
  have hcast : ∀ {k k' m m' : ℕ} [Nonempty (Fin m)] [Nonempty (Fin m')] (hk : k = k')
      (hm : m = m') (h : (m : ℤ) = n + k) (h' : (m' : ℤ) = n + k')
      (y : HomotopyGroup (Fin m) (X.space k) (X.base k)),
      g k' m' h' (X.castLevel hk hm y) = g k m h y := by
    intro k k' m m' _ _ hk hm h h' y
    subst hk hm
    rfl
  have hiter : ∀ (k m : ℕ) [Nonempty (Fin m)] (h : (m : ℤ) = n + k) (d : ℕ)
      (x : HomotopyGroup (Fin m) (X.space k) (X.base k)),
      g (k + d) (m + d) (by push_cast; omega) (iteratedSuspensionHom X k m d x) = g k m h x := by
    intro k m _ h d x
    induction d with
    | zero => rfl
    | succ d ih => exact (hg (k + d) (m + d) (by push_cast; omega) _).trans ih
  obtain ⟨ψ, hψ, huniq⟩ := existsUnique_homotopyGroup_lift X n
    (fun j => g ((-n).toNat + 2 + j) (n.toNat + 2 + j) (by push_cast; omega))
    (fun j x => hg ((-n).toNat + 2 + j) (n.toNat + 2 + j) (by push_cast; omega) x)
  refine ⟨ψ, fun k m _ h x => ?_, fun ψ' hψ' => huniq ψ' fun j x => ?_⟩
  · exact (hψ k _).trans ((hcast _ _ (by push_cast; omega) _ _).trans
      (hiter k m h ((-n).toNat + 2) x))
  · rw [← stageClass_stage X n j x]
    exact hψ' _ _ _ x

/-- The identity map of a spectrum induces the identity of `π_n`. -/
theorem homotopyGroupMap_id (X : SequentialSpectrum.{u}) (n : ℤ) (z : X.homotopyGroup n) :
    Hom.homotopyGroupMap (𝟙 X) n z = z := by
  obtain ⟨j, x, rfl⟩ := X.homotopyGroupOf_surjective n z
  induction x using Quotient.inductionOn with
  | _ γ => rfl

/-- The homomorphisms of homotopy groups are compatible with composition. -/
theorem homotopyGroupMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) (z : X.homotopyGroup n) :
    Hom.homotopyGroupMap (f ≫ g) n z = Hom.homotopyGroupMap g n (Hom.homotopyGroupMap f n z) := by
  obtain ⟨j, x, rfl⟩ := X.homotopyGroupOf_surjective n z
  induction x using Quotient.inductionOn with
  | _ γ => rfl

/-- The homomorphism of `π_n` induced by a map is computed on the loops of each stage: the class
of a loop `γ` in `X_k` goes to the class of its composite with `f_k`. -/
theorem homotopyGroupMap_homotopyGroupOf_mk (f : X ⟶ Y) (n : ℤ) (j : ℕ)
    (γ : GenLoop (Fin (n.toNat + 2 + j)) (X.space ((-n).toNat + 2 + j))
      (X.base ((-n).toNat + 2 + j))) :
    Hom.homotopyGroupMap f n (X.homotopyGroupOf n j ⟦γ⟧) =
      Y.homotopyGroupOf n j ⟦f.mapLoop ((-n).toNat + 2 + j) γ⟧ :=
  rfl

/-! ### Homotopy groups in other degrees: shifts and the spheres `S^k` -/

/-- The shift of a spectrum `X`: the spectrum with spaces `X_{n+1}` and the structure maps of
`X`. -/
def shift (X : SequentialSpectrum.{u}) : SequentialSpectrum.{u} where
  space n := X.space (n + 1)
  base n := X.base (n + 1)
  structMap n := X.structMap (n + 1)
  structMap_zero n := X.structMap_zero (n + 1)
  structMap_one n := X.structMap_one (n + 1)
  structMap_base n := X.structMap_base (n + 1)

/-- The spaces of the backward shift of a spectrum `X`: a point in level `0` and `X_n` in level
`n + 1`. -/
def unshiftSpace (X : SequentialSpectrum.{u}) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => X.space n

instance (X : SequentialSpectrum.{u}) : ∀ n, TopologicalSpace (unshiftSpace X n)
  | 0 => inferInstanceAs (TopologicalSpace PUnit)
  | n + 1 => X.top n

/-- The backward shift of a spectrum `X`: a point in level `0` and `X_n` in level `n + 1`, with
the structure maps of `X`. -/
def unshift (X : SequentialSpectrum.{u}) : SequentialSpectrum.{u} where
  space := unshiftSpace X
  base := fun n => match n with
    | 0 => PUnit.unit
    | n + 1 => X.base n
  structMap := fun n => match n with
    | 0 => ContinuousMap.const _ (X.base 0)
    | n + 1 => X.structMap n
  structMap_zero := fun n => match n with
    | 0 => fun _ => rfl
    | n + 1 => X.structMap_zero n
  structMap_one := fun n => match n with
    | 0 => fun _ => rfl
    | n + 1 => X.structMap_one n
  structMap_base := fun n => match n with
    | 0 => fun _ => rfl
    | n + 1 => X.structMap_base n

/-- The shift of the backward shift of a spectrum is the spectrum. -/
theorem shift_unshift (X : SequentialSpectrum.{u}) : shift (unshift X) = X := rfl

/-- The `n`-th space of the `m`-fold shift of `X` is `X_{n+m}`. -/
theorem space_iterate_shift (X : SequentialSpectrum.{u}) (m n : ℕ) :
    (shift^[m] X).space n = X.space (n + m) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (n + 1)).trans (congrArg X.space (by omega))

/-- The spaces of the `m`-fold backward shift of `X` are points below the level `m`. -/
theorem space_iterate_unshift_of_lt (X : SequentialSpectrum.{u}) {m n : ℕ} (h : n < m) :
    (unshift^[m] X).space n = PUnit := by
  induction m generalizing n with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    cases n with
    | zero => rfl
    | succ n => exact ih (Nat.lt_of_succ_lt_succ h)

/-- The `(n + m)`-th space of the `m`-fold backward shift of `X` is `X_n`. -/
theorem space_iterate_unshift (X : SequentialSpectrum.{u}) (m n : ℕ) :
    (unshift^[m] X).space (n + m) = X.space n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih n

/-- The shift of a map of spectra. -/
def shiftMap (f : X ⟶ Y) : shift X ⟶ shift Y where
  app n := Hom.app f (n + 1)
  app_base n := f.app_base (n + 1)
  app_structMap n := f.app_structMap (n + 1)

/-- The backward shift of a map of spectra. -/
def unshiftMap (f : X ⟶ Y) : unshift X ⟶ unshift Y where
  app := fun n => match n with
    | 0 => ContinuousMap.id PUnit
    | n + 1 => Hom.app f n
  app_base := fun n => match n with
    | 0 => rfl
    | n + 1 => f.app_base n
  app_structMap := fun n => match n with
    | 0 => fun _ _ => f.app_base 0
    | n + 1 => f.app_structMap n

/-- The shift of spectra as a functor. -/
def shiftFunctor : SequentialSpectrum.{u} ⥤ SequentialSpectrum.{u} where
  obj := shift
  map := shiftMap

/-- The backward shift of spectra as a functor. -/
def unshiftFunctor : SequentialSpectrum.{u} ⥤ SequentialSpectrum.{u} where
  obj := unshift
  map := unshiftMap
  map_id X := hom_ext fun n => by cases n <;> intro x <;> rfl
  map_comp f g := hom_ext fun n => by cases n <;> intro x <;> rfl

/-- The map from the backward shift of the shift of `X` to `X`: the identity of `X_n` in the
levels `n ≥ 1`. -/
def unshiftCounit (X : SequentialSpectrum.{u}) : unshift (shift X) ⟶ X where
  app := fun n => match n with
    | 0 => ContinuousMap.const PUnit (X.base 0)
    | n + 1 => ContinuousMap.id (X.space (n + 1))
  app_base := fun n => match n with
    | 0 => rfl
    | _ + 1 => rfl
  app_structMap := fun n => match n with
    | 0 => fun t _ => (X.structMap_base 0 t).symm
    | _ + 1 => fun _ _ => rfl

/-- The backward shift is left adjoint to the shift. -/
def unshiftShiftAdjunction : unshiftFunctor.{u} ⊣ shiftFunctor.{u} :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun A => 𝟙 A, naturality := fun _ _ f => rfl }
      counit := { app := unshiftCounit
                  naturality := fun X Y f => hom_ext fun n => by
                    cases n with
                    | zero => exact fun _ => (f.app_base 0).symm
                    | succ n => exact fun _ => rfl }
      left_triangle := NatTrans.ext (funext fun A => hom_ext fun n => by
        cases n <;> intro x <;> rfl)
      right_triangle := NatTrans.ext (funext fun X => hom_ext fun n x => rfl) }

/-- The isomorphism `π_{n+1} (shift X) ≃ π_n X`: the stages `π_{n+1+k} (X_{k+1})` of the first
group are stages of the second, from the stage `δ` on, where `δ` is `1` for `n ≥ 0` and `0`
for `n < 0`. -/
noncomputable def shiftEquiv (X : SequentialSpectrum.{u}) (n : ℤ) :
    (shift X).homotopyGroup (n + 1) ≃* X.homotopyGroup n :=
  stageShift (X := shift X) (Y := X) (n + 1) n (if 0 ≤ n then 1 else 0) (fun j =>
    (X.castLevel (k := (-(n + 1)).toNat + 2 + j + 1) (by split_ifs <;> omega)
        (by split_ifs <;> omega) :
      (shift X).Stage (n + 1).toNat ((-(n + 1)).toNat + 2) j ≃*
        X.Stage n.toNat ((-n).toNat + 2) ((if 0 ≤ n then 1 else 0) + j))) fun j x =>
    (X.suspensionHom_castLevel (k := (-(n + 1)).toNat + 2 + j + 1)
      (k' := (-n).toNat + 2 + ((if 0 ≤ n then 1 else 0) + j)) (m := (n + 1).toNat + 2 + j)
      (m' := n.toNat + 2 + ((if 0 ≤ n then 1 else 0) + j)) (by split_ifs <;> omega)
      (by split_ifs <;> omega) x).symm

/-- The isomorphisms `π_{n+1} (shift X) ≃ π_n X` are natural in the spectrum. -/
theorem shiftEquiv_homotopyGroupMap (f : X ⟶ Y) (n : ℤ) (z : (shift X).homotopyGroup (n + 1)) :
    shiftEquiv Y n (Hom.homotopyGroupMap (shiftMap f) (n + 1) z) =
      Hom.homotopyGroupMap f n (shiftEquiv X n z) :=
  stageShift_homotopyGroupMap (X := shift X) (Y := X) (X' := shift Y) (Y' := Y) (n + 1) n
    (if 0 ≤ n then 1 else 0) _ _ _ _ (shiftMap f) f
    (fun j x => castLevel_mapHomotopyGroup f (k := (-(n + 1)).toNat + 2 + j + 1)
      (k' := (-n).toNat + 2 + ((if 0 ≤ n then 1 else 0) + j)) (m := (n + 1).toNat + 2 + j)
      (m' := n.toNat + 2 + ((if 0 ≤ n then 1 else 0) + j)) (by split_ifs <;> omega)
      (by split_ifs <;> omega) x) z

/-- Shifting a spectrum shifts its homotopy groups: `π_{n+1}` of the shift of `X` is `π_n X`. -/
theorem nonempty_mulEquiv_homotopyGroup_shift (X : SequentialSpectrum.{u}) (n : ℤ) :
    Nonempty ((shift X).homotopyGroup (n + 1) ≃* X.homotopyGroup n) :=
  ⟨shiftEquiv X n⟩

/-- Shifting a spectrum backwards shifts its homotopy groups: `π_n` of the backward shift of `X`
is `π_{n+1} X`. -/
theorem nonempty_mulEquiv_homotopyGroup_unshift (X : SequentialSpectrum.{u}) (n : ℤ) :
    Nonempty ((unshift X).homotopyGroup n ≃* X.homotopyGroup (n + 1)) :=
  (nonempty_mulEquiv_homotopyGroup_shift (unshift X) n).map MulEquiv.symm

/-- The homotopy groups of an iterated shift. -/
theorem nonempty_mulEquiv_homotopyGroup_iterate_shift (X : SequentialSpectrum.{u}) (m : ℕ)
    (n : ℤ) : Nonempty ((shift^[m] X).homotopyGroup (n + m) ≃* X.homotopyGroup n) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact ⟨MulEquiv.refl _⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih n
    rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc]
    obtain ⟨e'⟩ := nonempty_mulEquiv_homotopyGroup_shift (shift^[m] X) (n + m)
    exact ⟨e'.trans e⟩

/-- The homotopy groups of an iterated backward shift. -/
theorem nonempty_mulEquiv_homotopyGroup_iterate_unshift (X : SequentialSpectrum.{u}) (m : ℕ)
    (n : ℤ) : Nonempty ((unshift^[m] X).homotopyGroup (n - m) ≃* X.homotopyGroup n) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.cast_zero, sub_zero]
    exact ⟨MulEquiv.refl _⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih n
    rw [Function.iterate_succ_apply']
    obtain ⟨e'⟩ := nonempty_mulEquiv_homotopyGroup_unshift (unshift^[m] X) (n - (m + 1 : ℕ))
    have h : n - ((m + 1 : ℕ) : ℤ) + 1 = n - m := by push_cast; ring
    rw [h] at e'
    exact ⟨e'.trans e⟩

/-- The sphere spectrum `S^k` of Example 6.3, for an integer `k`: the `k`-fold shift of the
sphere spectrum, with spaces the spheres `S^(n+k)`, for `k ≥ 0`, and the `-k`-fold backward shift
of the sphere spectrum, with a point in the levels `n < -k` and then the spheres `S^(n+k)`, for
`k ≤ 0`. -/
def sphereShift (k : ℤ) : SequentialSpectrum.{u} :=
  shift^[k.toNat] (unshift^[(-k).toNat] sphere)

/-- For `k ≥ 0` the `n`-th space of `S^k` is the sphere `S^(n+k) ∧ S⁰`. -/
theorem space_sphereShift_natCast (k n : ℕ) :
    (sphereShift.{u} (k : ℤ)).space n = (sphereZero.{u}.iter (n + k)).carrier := by
  have h : (-(k : ℤ)).toNat = 0 := by omega
  rw [sphereShift, Int.toNat_natCast, h, Function.iterate_zero, id]
  exact space_iterate_shift sphere k n

/-- The spaces of `S^(-k)` are points below the level `k`. -/
theorem space_sphereShift_neg_of_lt {k n : ℕ} (h : n < k) :
    (sphereShift.{u} (-(k : ℤ))).space n = PUnit := by
  have h₁ : (-(k : ℤ)).toNat = 0 := by omega
  have h₂ : (- -(k : ℤ)).toNat = k := by omega
  rw [sphereShift, h₁, h₂, Function.iterate_zero, id]
  exact space_iterate_unshift_of_lt sphere h

/-- The `(n + k)`-th space of `S^(-k)` is the sphere `S^n ∧ S⁰`. -/
theorem space_sphereShift_neg (k n : ℕ) :
    (sphereShift.{u} (-(k : ℤ))).space (n + k) = (sphereZero.{u}.iter n).carrier := by
  have h₁ : (-(k : ℤ)).toNat = 0 := by omega
  have h₂ : (- -(k : ℤ)).toNat = k := by omega
  rw [sphereShift, h₁, h₂, Function.iterate_zero, id]
  exact space_iterate_unshift sphere k n

/-- The homotopy groups of the sphere spectra: `π_{n+k} (S^k)` is `π_n` of the sphere spectrum. -/
theorem nonempty_mulEquiv_homotopyGroup_sphereShift (k n : ℤ) :
    Nonempty ((sphereShift.{u} k).homotopyGroup (n + k) ≃* (sphere.{u}).homotopyGroup n) := by
  obtain ⟨e₁⟩ := nonempty_mulEquiv_homotopyGroup_iterate_shift
    (unshift^[(-k).toNat] sphere.{u}) k.toNat (n - (-k).toNat)
  obtain ⟨e₂⟩ := nonempty_mulEquiv_homotopyGroup_iterate_unshift sphere.{u} (-k).toNat n
  have h : n - ((-k).toNat : ℤ) + (k.toNat : ℤ) = n + k := by omega
  rw [h] at e₁
  exact ⟨e₁.trans e₂⟩

/-- A spectrum whose `k`-th space has trivial homotopy groups `π_i` for `0 < i < k`, for every
`k`, has trivial homotopy groups in negative degrees: the terms `π_{n+k} (X_k)` of the colimit
are trivial for `n < 0`. -/
theorem subsingleton_homotopyGroup_of_connected (X : SequentialSpectrum.{u})
    (h : ∀ k i : ℕ, 0 < i → i < k → Subsingleton (HomotopyGroup (Fin i) (X.space k) (X.base k)))
    (n : ℤ) (hn : n < 0) : Subsingleton (X.homotopyGroup n) := by
  have key : ∀ z : X.homotopyGroup n, z = 1 := by
    intro z
    obtain ⟨j, x, rfl⟩ := X.homotopyGroupOf_surjective n z
    have := h ((-n).toNat + 2 + j) (n.toNat + 2 + j) (by omega) (by omega)
    rw [Subsingleton.elim x 1, map_one]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- The sphere spectrum has no homotopy in negative degrees: `π_i (S^k)` is trivial for
`0 < i < k`. -/
theorem subsingleton_homotopyGroup_sphere_of_neg (n : ℤ) (hn : n < 0) :
    Subsingleton ((sphere.{u}).homotopyGroup n) :=
  subsingleton_homotopyGroup_of_connected sphere
    (fun _ _ hi hik => subsingleton_homotopyGroup_iter_sphereZero hi hik) n hn

/-- The homotopy groups of a spectrum depend on the degree: `π_0` of the sphere spectrum is not
trivial and `π_{-1}` is. -/
theorem exists_homotopyGroup_zero_ne_neg_one :
    ∃ X : SequentialSpectrum.{u},
      ¬ Subsingleton (X.homotopyGroup 0) ∧ Subsingleton (X.homotopyGroup (-1)) :=
  ⟨sphere, not_subsingleton_homotopyGroup_sphere,
    subsingleton_homotopyGroup_sphere_of_neg (-1) (by norm_num)⟩

/-- The group `π_k (S^k)` is not trivial, for every integer `k`. -/
theorem not_subsingleton_homotopyGroup_sphereShift (k : ℤ) :
    ¬ Subsingleton ((sphereShift.{u} k).homotopyGroup k) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_sphereShift.{u} k 0
  rw [zero_add] at e
  exact fun h => not_subsingleton_homotopyGroup_sphere e.symm.toEquiv.subsingleton

/-- The groups `π_n (S^k)` are trivial for `n < k`. -/
theorem subsingleton_homotopyGroup_sphereShift_of_lt (k n : ℤ) (h : n < k) :
    Subsingleton ((sphereShift.{u} k).homotopyGroup n) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_sphereShift.{u} k (n - k)
  rw [sub_add_cancel] at e
  have := subsingleton_homotopyGroup_sphere_of_neg.{u} (n - k) (by omega)
  exact e.toEquiv.subsingleton

/-! ### Weak equivalences -/

/-- An isomorphism of spectra is a weak equivalence. -/
theorem weakEquivalences_of_isIso (f : X ⟶ Y) [IsIso f] : weakEquivalences f := fun n =>
  Function.bijective_iff_has_inverse.2 ⟨Hom.homotopyGroupMap (inv f) n,
    fun z => by rw [← homotopyGroupMap_comp, IsIso.hom_inv_id, homotopyGroupMap_id],
    fun z => by rw [← homotopyGroupMap_comp, IsIso.inv_hom_id, homotopyGroupMap_id]⟩

/-- The map of homotopy groups of a composite is the composite of the maps. -/
theorem coe_homotopyGroupMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) :
    ⇑(Hom.homotopyGroupMap (f ≫ g) n) =
      ⇑(Hom.homotopyGroupMap g n) ∘ ⇑(Hom.homotopyGroupMap f n) :=
  funext fun z => homotopyGroupMap_comp f g n z

/-- The composite of two weak equivalences is a weak equivalence. -/
theorem weakEquivalences_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : weakEquivalences f)
    (hg : weakEquivalences g) : weakEquivalences (f ≫ g) := fun n => by
  rw [coe_homotopyGroupMap_comp]
  exact (hg n).comp (hf n)

/-- If `g` and `f ≫ g` are weak equivalences, so is `f`. -/
theorem weakEquivalences_of_comp_right (f : X ⟶ Y) (g : Y ⟶ Z) (hg : weakEquivalences g)
    (hfg : weakEquivalences (f ≫ g)) : weakEquivalences f := fun n => by
  have h := hfg n
  rw [coe_homotopyGroupMap_comp] at h
  exact (Function.Bijective.of_comp_iff' (hg n) _).1 h

/-- If `f` and `f ≫ g` are weak equivalences, so is `g`. -/
theorem weakEquivalences_of_comp_left (f : X ⟶ Y) (g : Y ⟶ Z) (hf : weakEquivalences f)
    (hfg : weakEquivalences (f ≫ g)) : weakEquivalences g := fun n => by
  have h := hfg n
  rw [coe_homotopyGroupMap_comp] at h
  exact (Function.Bijective.of_comp_iff _ (hf n)).1 h

/-- A weak equivalence out of a spectrum with trivial homotopy groups ends in a spectrum with
trivial homotopy groups. -/
theorem subsingleton_homotopyGroup_of_weakEquivalences (f : X ⟶ Y) (hf : weakEquivalences f)
    (hX : ∀ n : ℤ, Subsingleton (X.homotopyGroup n)) (n : ℤ) :
    Subsingleton (Y.homotopyGroup n) := by
  have := hX n
  exact (hf n).2.subsingleton

/-- A weak equivalence into a spectrum with trivial homotopy groups starts from a spectrum with
trivial homotopy groups. -/
theorem subsingleton_homotopyGroup_of_weakEquivalences_right (f : X ⟶ Y)
    (hf : weakEquivalences f) (hY : ∀ n : ℤ, Subsingleton (Y.homotopyGroup n)) (n : ℤ) :
    Subsingleton (X.homotopyGroup n) := by
  have := hY n
  exact (hf n).1.subsingleton

/-- The map to the point spectrum is a weak equivalence exactly when all homotopy groups are
trivial. -/
theorem weakEquivalences_toPoint_iff (X : SequentialSpectrum.{u}) :
    weakEquivalences (toPoint X) ↔ ∀ n : ℤ, Subsingleton (X.homotopyGroup n) := by
  constructor
  · exact fun h => subsingleton_homotopyGroup_of_weakEquivalences_right _ h
      subsingleton_homotopyGroup_point
  · intro h n
    have := subsingleton_homotopyGroup_point.{u} n
    have := h n
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨1, Subsingleton.elim _ b⟩⟩

/-- The map of the sphere spectrum to the point spectrum is not a weak equivalence. -/
theorem not_weakEquivalences_toPoint_sphere : ¬ weakEquivalences (toPoint sphere.{u}) := fun h =>
  not_subsingleton_homotopyGroup_sphere ((weakEquivalences_toPoint_iff sphere).1 h 0)

/-- The map of the point spectrum to the sphere spectrum is not a weak equivalence. -/
theorem not_weakEquivalences_fromPoint_sphere :
    ¬ weakEquivalences (fromPoint sphere.{u}) := fun h =>
  not_subsingleton_homotopyGroup_sphere
    (subsingleton_homotopyGroup_of_weakEquivalences _ h subsingleton_homotopyGroup_point 0)

/-- A map of spectra induces a bijection on `π_n` if and only if its shift induces a bijection on
`π_{n+1}`. -/
theorem bijective_homotopyGroupMap_shiftMap_iff (f : X ⟶ Y) (n : ℤ) :
    Function.Bijective (Hom.homotopyGroupMap (shiftMap f) (n + 1)) ↔
      Function.Bijective (Hom.homotopyGroupMap f n) := by
  have h : ⇑(shiftEquiv Y n) ∘ ⇑(Hom.homotopyGroupMap (shiftMap f) (n + 1)) =
      ⇑(Hom.homotopyGroupMap f n) ∘ ⇑(shiftEquiv X n) :=
    funext (shiftEquiv_homotopyGroupMap f n)
  rw [← Function.Bijective.of_comp_iff' (shiftEquiv Y n).bijective, h,
    Function.Bijective.of_comp_iff _ (shiftEquiv X n).bijective]

/-- The shift of a map of spectra is a weak equivalence if and only if the map is. -/
theorem weakEquivalences_shiftMap_iff (f : X ⟶ Y) :
    weakEquivalences (shiftMap f) ↔ weakEquivalences f := by
  constructor
  · exact fun h n => (bijective_homotopyGroupMap_shiftMap_iff f n).1 (h (n + 1))
  · intro h m
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact (bijective_homotopyGroupMap_shiftMap_iff f n).2 (h n)

/-- The backward shift of a map of spectra is a weak equivalence if and only if the map is. -/
theorem weakEquivalences_unshiftMap_iff (f : X ⟶ Y) :
    weakEquivalences (unshiftMap f) ↔ weakEquivalences f :=
  (weakEquivalences_shiftMap_iff (unshiftMap f)).symm

/-- The map from the backward shift of the shift of a spectrum to the spectrum is a weak
equivalence: its shift is the identity. -/
theorem weakEquivalences_unshiftCounit (X : SequentialSpectrum.{u}) :
    weakEquivalences (unshiftCounit X) :=
  (weakEquivalences_shiftMap_iff (unshiftCounit X)).1
    (weakEquivalences_of_isIso (𝟙 (shift X)))

/-- No map between sphere spectra `S^k → S^l` with `k ≠ l` is a weak equivalence: the group
`π_n` for the smaller of the two degrees is trivial for one spectrum and not for the other. -/
theorem not_weakEquivalences_of_sphereShift {k l : ℤ} (hkl : k ≠ l)
    (f : sphereShift.{u} k ⟶ sphereShift l) : ¬ weakEquivalences f := by
  intro hf
  rcases lt_or_gt_of_ne hkl with h | h
  · have := subsingleton_homotopyGroup_sphereShift_of_lt.{u} l k h
    exact not_subsingleton_homotopyGroup_sphereShift k (hf k).1.subsingleton
  · have := subsingleton_homotopyGroup_sphereShift_of_lt.{u} k l h
    exact not_subsingleton_homotopyGroup_sphereShift l (hf l).2.subsingleton

/-- Not every map of spectra is a weak equivalence. -/
theorem exists_not_weakEquivalences :
    ∃ (X Y : SequentialSpectrum.{u}) (f : X ⟶ Y), ¬ weakEquivalences f :=
  ⟨sphere, point, toPoint sphere, not_weakEquivalences_toPoint_sphere⟩

/-- The map of the point spectrum to a spectrum with constant structure maps is a weak
equivalence. -/
theorem weakEquivalences_fromPoint_constant (Z : PointedSpace.{u}) :
    weakEquivalences (fromPoint (constant Z)) := fun n => by
  have := subsingleton_homotopyGroup_point.{u} n
  have := subsingleton_homotopyGroup_constant Z n
  exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨1, Subsingleton.elim _ b⟩⟩

/-- The map of the point spectrum to the spectrum of two-point spaces with constant structure
maps is not an isomorphism of spectra. -/
theorem not_isIso_fromPoint_constant : ¬ IsIso (fromPoint (constant sphereZero.{u})) := by
  intro h
  have e := congrArg (fun f : constant sphereZero.{u} ⟶ constant sphereZero =>
    Hom.app f 0 (ULift.up true)) (IsIso.inv_hom_id (fromPoint (constant sphereZero.{u})))
  exact Bool.noConfusion (congrArg ULift.down e)

/-- A weak equivalence need not be an isomorphism of spectra. -/
theorem exists_weakEquivalences_not_isIso :
    ∃ (X Y : SequentialSpectrum.{u}) (f : X ⟶ Y), weakEquivalences f ∧ ¬ IsIso f :=
  ⟨point, constant sphereZero, fromPoint _, weakEquivalences_fromPoint_constant _,
    not_isIso_fromPoint_constant⟩

/-- The homotopy groups of a spectrum only depend on its spaces from any level on: a map of
spectra whose maps of spaces are homeomorphisms from some level on is a weak equivalence. -/
theorem weakEquivalences_of_homeomorph_of_le (f : X ⟶ Y) (N : ℕ)
    (h : ∀ k, N ≤ k → ∃ e : X.space k ≃ₜ Y.space k, ∀ x, e x = Hom.app f k x) :
    weakEquivalences f :=
  weakEquivalences_of_bijective_of_le f N fun k m _ hk _ => by
    obtain ⟨e, he⟩ := h k hk
    exact Hom.mapHomotopyGroup_bijective_of_inverse f k m ⟨e.symm, e.symm.continuous⟩
      (e.symm_apply_eq.2 ((he _).trans (f.app_base k)).symm)
      (fun x => e.symm_apply_eq.2 (he x).symm) (fun y => (he _).symm.trans (e.apply_symm_apply y))

/-- The spaces of the truncation `τ_m A` of a spectrum: the space `A_n` for `n ≥ m` and the
base point of `A_n` for `n < m`. -/
theorem space_truncation (A : SequentialSpectrum.{u}) (m n : ℕ) :
    (A.truncation m).space n = {x : A.space n // m ≤ n ∨ x = A.base n} :=
  rfl

/-- The inclusion `τ_m A → A` of the truncation is the inclusion on every space. -/
theorem truncationι_app (A : SequentialSpectrum.{u}) (m n : ℕ) (x : (A.truncation m).space n) :
    Hom.app (A.truncationι m) n x = x.1 :=
  rfl

/-- The inclusion of the spectrum `(∗, …, ∗, S^k, S^(k+1), …)`, the truncation of the sphere
spectrum, into the sphere spectrum is a weak equivalence. -/
theorem weakEquivalences_truncationι_sphere (k : ℕ) :
    weakEquivalences ((sphere.{u}).truncationι k) :=
  weakEquivalences_of_homeomorph_of_le _ k fun _ hn =>
    ⟨⟨⟨fun x => x.1, fun x => ⟨x, Or.inl hn⟩, fun _ => rfl, fun _ => rfl⟩,
      continuous_subtype_val, Continuous.subtype_mk continuous_id _⟩, fun _ => rfl⟩

/-- The inclusion of the spectrum `(∗, S¹, S², …)` into the sphere spectrum is not an
isomorphism of spectra: it misses a point of `S⁰`. -/
theorem not_isIso_truncationι_sphere : ¬ IsIso ((sphere.{u}).truncationι 1) := by
  intro h
  have e := congrArg (fun f : sphere.{u} ⟶ sphere => Hom.app f 0 (ULift.up true))
    (IsIso.inv_hom_id ((sphere.{u}).truncationι 1))
  rcases (Hom.app (inv ((sphere.{u}).truncationι 1)) 0 (ULift.up true)).2 with h' | h'
  · exact absurd h' (by norm_num)
  · exact Bool.noConfusion (congrArg ULift.down (e.symm.trans h'))

/-! ### The homotopy category -/

/-- The homotopy group `π_n` as a functor from spectra to sets. -/
noncomputable def homotopyGroupFunctor (n : ℤ) : SequentialSpectrum.{u} ⥤ Type u where
  obj X := X.homotopyGroup n
  map f := TypeCat.ofHom (Hom.homotopyGroupMap f n)
  map_id X := ConcreteCategory.hom_ext _ _ fun z => homotopyGroupMap_id X n z
  map_comp f g := ConcreteCategory.hom_ext _ _ fun z => homotopyGroupMap_comp f g n z

/-- The functors `π_n` send weak equivalences to bijections. -/
theorem isInvertedBy_homotopyGroupFunctor (n : ℤ) :
    weakEquivalences.{u}.IsInvertedBy (homotopyGroupFunctor n) := fun _ _ _ hf =>
  (isIso_iff_bijective _).2 (hf n)

/-- The functor that `π_n` induces on the homotopy category. -/
noncomputable def hoHomotopyGroup (n : ℤ) : HomotopyCategory.{u} ⥤ Type u :=
  Localization.Construction.lift (homotopyGroupFunctor n) (isInvertedBy_homotopyGroupFunctor n)

/-- On the class of a map of spectra, the functor induced by `π_n` on the homotopy category is
the homomorphism of homotopy groups of the map. -/
theorem hoHomotopyGroup_map (f : X ⟶ Y) (n : ℤ) (z : X.homotopyGroup n) :
    (hoHomotopyGroup n).map (toHomotopyCategory.map f) z = Hom.homotopyGroupMap f n z :=
  rfl

/-- The universal homotopy functor inverts exactly the weak equivalences: a map of spectra
becomes an isomorphism in the homotopy category if and only if it is a weak equivalence. -/
theorem isIso_toHomotopyCategory_map_iff (f : X ⟶ Y) :
    IsIso (toHomotopyCategory.map f) ↔ weakEquivalences f := by
  constructor
  · intro h n
    have h' : IsIso ((hoHomotopyGroup n).map (toHomotopyCategory.map f)) := inferInstance
    exact (isIso_iff_bijective _).1 h'
  · exact fun h => MorphismProperty.Q_inverts weakEquivalences f h

/-- Two maps of spectra with the same class in the homotopy category induce the same
homomorphisms of homotopy groups. -/
theorem homotopyGroupMap_eq_of_toHomotopyCategory_map_eq (f g : X ⟶ Y)
    (h : toHomotopyCategory.map f = toHomotopyCategory.map g) (n : ℤ) (z : X.homotopyGroup n) :
    Hom.homotopyGroupMap f n z = Hom.homotopyGroupMap g n z := by
  rw [← hoHomotopyGroup_map f n z, ← hoHomotopyGroup_map g n z, h]

/-- The class of the map of the sphere spectrum to the point spectrum is not invertible in the
homotopy category. -/
theorem not_isIso_toHomotopyCategory_map_toPoint_sphere :
    ¬ IsIso (toHomotopyCategory.map (toPoint sphere.{u})) := fun h =>
  not_weakEquivalences_toPoint_sphere ((isIso_toHomotopyCategory_map_iff _).1 h)

/-- The homotopy category is not obtained by inverting every map of spectra. -/
theorem exists_not_isIso_toHomotopyCategory_map :
    ∃ (X Y : SequentialSpectrum.{u}) (f : X ⟶ Y), ¬ IsIso (toHomotopyCategory.map f) :=
  ⟨sphere, point, toPoint sphere, not_isIso_toHomotopyCategory_map_toPoint_sphere⟩

/-- The homotopy category inverts maps that are not isomorphisms of spectra. -/
theorem exists_isIso_toHomotopyCategory_map_not_isIso :
    ∃ (X Y : SequentialSpectrum.{u}) (f : X ⟶ Y),
      IsIso (toHomotopyCategory.map f) ∧ ¬ IsIso f :=
  ⟨point, constant sphereZero, fromPoint _,
    (isIso_toHomotopyCategory_map_iff _).2 (weakEquivalences_fromPoint_constant _),
    not_isIso_fromPoint_constant⟩

/-- The sphere spectrum and the point spectrum are not isomorphic in the homotopy category: an
isomorphism there would induce a bijection between `π_0` of the sphere spectrum and a one-point
set. -/
theorem isEmpty_iso_sphere_point :
    IsEmpty (toHomotopyCategory.obj sphere.{u} ≅ toHomotopyCategory.obj point) := by
  refine ⟨fun e => not_subsingleton_homotopyGroup_sphere.{u} ?_⟩
  have : Subsingleton ((hoHomotopyGroup 0).obj (toHomotopyCategory.obj point.{u})) :=
    subsingleton_homotopyGroup_point.{u} 0
  exact (((hoHomotopyGroup 0).mapIso e).toEquiv.injective).subsingleton

/-- The sphere spectra `S^k`, for the integers `k`, are pairwise not isomorphic in the homotopy
category: an isomorphism would induce bijections between their homotopy groups. -/
theorem isEmpty_iso_sphereShift {k l : ℤ} (hkl : k ≠ l) :
    IsEmpty (toHomotopyCategory.obj (sphereShift.{u} k) ≅
      toHomotopyCategory.obj (sphereShift.{u} l)) := by
  refine ⟨fun e => ?_⟩
  rcases lt_or_gt_of_ne hkl with h | h
  · have : Subsingleton ((hoHomotopyGroup k).obj (toHomotopyCategory.obj (sphereShift.{u} l))) :=
      subsingleton_homotopyGroup_sphereShift_of_lt.{u} l k h
    exact not_subsingleton_homotopyGroup_sphereShift.{u} k
      (((hoHomotopyGroup k).mapIso e).toEquiv.injective).subsingleton
  · have : Subsingleton ((hoHomotopyGroup l).obj (toHomotopyCategory.obj (sphereShift.{u} k))) :=
      subsingleton_homotopyGroup_sphereShift_of_lt.{u} k l h
    exact not_subsingleton_homotopyGroup_sphereShift.{u} l
      (((hoHomotopyGroup l).mapIso e.symm).toEquiv.injective).subsingleton

/-- Every object of the homotopy category is the image of a spectrum. -/
theorem toHomotopyCategory_obj_surjective :
    Function.Surjective (toHomotopyCategory.{u}).obj :=
  (Localization.Construction.objEquiv weakEquivalences.{u}).surjective

/-- The constant map of the sphere spectrum to itself, through the point spectrum. -/
def sphereZeroMap : sphere.{u} ⟶ sphere := toPoint sphere ≫ fromPoint sphere

/-- The identity and the constant map of the sphere spectrum have different classes in the
homotopy category: the set of homotopy classes of maps from the sphere spectrum to itself has at
least two elements. -/
theorem toHomotopyCategory_map_id_sphere_ne :
    toHomotopyCategory.map (𝟙 sphere.{u}) ≠ toHomotopyCategory.map sphereZeroMap := by
  intro h
  have e := homotopyGroupMap_eq_of_toHomotopyCategory_map_eq _ _ h 0
    ((sphere.{u}).homotopyGroupOf 0 0 (collapseClass 0))
  rw [homotopyGroupMap_id, sphereZeroMap, homotopyGroupMap_comp] at e
  have := subsingleton_homotopyGroup_point.{u} 0
  rw [Subsingleton.elim (Hom.homotopyGroupMap (toPoint sphere.{u}) 0 _) 1, map_one] at e
  exact homotopyGroupOf_collapseClass_ne_one e

/-- Distinct maps of spectra can have the same class in the homotopy category: the identity and
the constant map of the spectrum of two-point spaces with constant structure maps do, because
that spectrum receives a weak equivalence from the point spectrum. -/
theorem exists_ne_toHomotopyCategory_map_eq :
    ∃ (X Y : SequentialSpectrum.{u}) (f g : X ⟶ Y),
      f ≠ g ∧ toHomotopyCategory.map f = toHomotopyCategory.map g := by
  refine ⟨constant sphereZero, constant sphereZero, 𝟙 _,
    toPoint _ ≫ fromPoint _, fun h => ?_, ?_⟩
  · exact Bool.noConfusion (congrArg ULift.down
      (congrArg (fun f : constant sphereZero.{u} ⟶ constant sphereZero =>
        Hom.app f 0 (ULift.up true)) h))
  · have : IsIso (toHomotopyCategory.map (fromPoint (constant sphereZero.{u}))) :=
      (isIso_toHomotopyCategory_map_iff _).2 (weakEquivalences_fromPoint_constant _)
    rw [← cancel_epi (toHomotopyCategory.map (fromPoint (constant sphereZero.{u}))),
      ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (point_hom_eq _ _)

/-- Homotopic maps of spectra have the same class in the homotopy category: a homotopy is a
family of homotopies `H_n : X_n × I → Y_n` that preserve the base points and commute with the
structure maps at each time. -/
theorem toHomotopyCategory_map_eq_of_homotopy (f g : X ⟶ Y)
    (H : ∀ n, C(X.space n × I, Y.space n)) (hbase : ∀ n r, H n (X.base n, r) = Y.base n)
    (hstruct : ∀ n s x r, H (n + 1) (X.structMap n (s, x), r) = Y.structMap n (s, H n (x, r)))
    (h0 : ∀ n x, H n (x, 0) = Hom.app f n x) (h1 : ∀ n x, H n (x, 1) = Hom.app g n x) :
    toHomotopyCategory.map f = toHomotopyCategory.map g :=
  (Homotopy.ofLevelwise H hbase hstruct h0 h1).eq_in_ho

/-- The collapse loops `I^k → S^k ∧ S⁰` present the spaces of the sphere spectrum as cubes with
their boundaries collapsed, compatibly with the structure maps. -/
def sphereLoops : FundamentalLoops sphere.{u} where
  loop := collapseLoop
  suspendLoop_loop _ := rfl
  t2Space n _ := t2Space_iter_sphereZero n
  surjective n hn := collapseLoop_surjective n hn
  eq_of_loop_eq n := eq_of_collapseLoop_eq n

/-- The sphere spectrum represents `π_0` on the homotopy category: for every spectrum `X`,
sending a homotopy class of maps `φ : S → X` to the image under `π_0 φ` of the class of the
collapse loop of `S² ∧ S⁰` is a bijection from `[S, X]` to `π_0 X`. It is natural in `X`, since
`π_0` is a functor on the homotopy category. -/
theorem bijective_hoHomotopyGroup_map_collapseClass (X : SequentialSpectrum.{u}) :
    Function.Bijective fun φ : HomotopyClasses sphere.{u} X =>
      (hoHomotopyGroup 0).map φ ((sphere.{u}).homotopyGroupOf 0 0 (collapseClass 0)) := by
  have h := (sphereLoops.{u}.homotopyClassesEquiv X).bijective
  have e : ⇑(sphereLoops.{u}.homotopyClassesEquiv X) = fun φ : HomotopyClasses sphere.{u} X =>
      (hoHomotopyGroup 0).map φ ((sphere.{u}).homotopyGroupOf 0 0 (collapseClass 0)) :=
    funext fun φ => sphereLoops.homotopyClassesEquiv_apply φ
  rwa [e] at h

/-- Every map from the sphere spectrum to the point spectrum in the homotopy category is the
same map: the set `[S, ∗]` has one element, as `π_0` of the point spectrum has. -/
theorem subsingleton_homotopyClasses_sphere_point :
    Subsingleton (HomotopyClasses sphere.{u} point) := by
  have h := subsingleton_homotopyGroup_point.{u} 0
  exact ⟨fun a b => (bijective_hoHomotopyGroup_map_collapseClass point.{u}).1 (h.elim _ _)⟩

/-- The shift as a functor on the homotopy category of spectra. -/
noncomputable def hoShift : HomotopyCategory.{u} ⥤ HomotopyCategory.{u} :=
  Localization.Construction.lift (shiftFunctor ⋙ toHomotopyCategory) fun _ _ f hf =>
    MorphismProperty.Q_inverts weakEquivalences _ ((weakEquivalences_shiftMap_iff f).2 hf)

/-- The backward shift as a functor on the homotopy category of spectra. -/
noncomputable def hoUnshift : HomotopyCategory.{u} ⥤ HomotopyCategory.{u} :=
  Localization.Construction.lift (unshiftFunctor ⋙ toHomotopyCategory) fun _ _ f hf =>
    MorphismProperty.Q_inverts weakEquivalences _ ((weakEquivalences_unshiftMap_iff f).2 hf)

noncomputable instance hoShiftCatCommSq :
    CatCommSq shiftFunctor.{u} toHomotopyCategory toHomotopyCategory hoShift :=
  ⟨Iso.refl _⟩

noncomputable instance hoUnshiftCatCommSq :
    CatCommSq unshiftFunctor.{u} toHomotopyCategory toHomotopyCategory hoUnshift :=
  ⟨Iso.refl _⟩

/-- On the homotopy category of spectra the backward shift is left adjoint to the shift. -/
noncomputable def hoUnshiftShiftAdjunction : hoUnshift.{u} ⊣ hoShift.{u} :=
  unshiftShiftAdjunction.localization toHomotopyCategory weakEquivalences toHomotopyCategory
    weakEquivalences hoUnshift hoShift

/-- The unit of the adjunction on the homotopy category at a spectrum is an identity. -/
theorem hoUnshiftShiftAdjunction_unit_app (A : SequentialSpectrum.{u}) :
    hoUnshiftShiftAdjunction.unit.app (toHomotopyCategory.obj A) =
      𝟙 (toHomotopyCategory.obj A) := by
  refine (Adjunction.localization_unit_app unshiftShiftAdjunction toHomotopyCategory
    weakEquivalences toHomotopyCategory weakEquivalences hoUnshift hoShift A).trans ?_
  change toHomotopyCategory.map (𝟙 A) ≫ 𝟙 (toHomotopyCategory.obj A) ≫
    hoShift.map (𝟙 (toHomotopyCategory.obj (unshift A))) = _
  exact (congrArg (fun φ => toHomotopyCategory.map (𝟙 A) ≫ φ)
    ((Category.id_comp _).trans (hoShift.map_id (toHomotopyCategory.obj (unshift A))))).trans
      ((Category.comp_id _).trans (toHomotopyCategory.map_id A))

/-- The counit of the adjunction on the homotopy category at a spectrum is the class of the map
from the backward shift of the shift of the spectrum. -/
theorem hoUnshiftShiftAdjunction_counit_app (X : SequentialSpectrum.{u}) :
    hoUnshiftShiftAdjunction.counit.app (toHomotopyCategory.obj X) =
      toHomotopyCategory.map (unshiftCounit X) := by
  refine (Adjunction.localization_counit_app unshiftShiftAdjunction toHomotopyCategory
    weakEquivalences toHomotopyCategory weakEquivalences hoUnshift hoShift X).trans ?_
  change hoUnshift.map (𝟙 (toHomotopyCategory.obj (shift X))) ≫
    𝟙 (toHomotopyCategory.obj (unshift (shift X))) ≫ toHomotopyCategory.map (unshiftCounit X) = _
  exact (congrArg₂ (· ≫ ·) (hoUnshift.map_id (toHomotopyCategory.obj (shift X)))
    (Category.id_comp (toHomotopyCategory.map (unshiftCounit X)))).trans (Category.id_comp _)

instance (A : HomotopyCategory.{u}) : IsIso (hoUnshiftShiftAdjunction.unit.app A) := by
  obtain ⟨B, rfl⟩ := (Localization.Construction.objEquiv weakEquivalences.{u}).surjective A
  have h : IsIso (𝟙 (toHomotopyCategory.obj B)) := inferInstance
  rwa [← hoUnshiftShiftAdjunction_unit_app] at h

instance (A : HomotopyCategory.{u}) : IsIso (hoUnshiftShiftAdjunction.counit.app A) := by
  obtain ⟨B, rfl⟩ := (Localization.Construction.objEquiv weakEquivalences.{u}).surjective A
  have h : IsIso (toHomotopyCategory.map (unshiftCounit B)) :=
    MorphismProperty.Q_inverts weakEquivalences _ (weakEquivalences_unshiftCounit B)
  rwa [← hoUnshiftShiftAdjunction_counit_app] at h

/-- The backward shift and the shift are inverse equivalences of the homotopy category of
spectra. -/
noncomputable def hoUnshiftShiftEquivalence : HomotopyCategory.{u} ≌ HomotopyCategory.{u} :=
  hoUnshiftShiftAdjunction.toEquivalence

/-- On the homotopy category of spectra the shift is also left adjoint to the backward shift. -/
noncomputable def hoShiftUnshiftAdjunction : hoShift.{u} ⊣ hoUnshift.{u} :=
  hoUnshiftShiftEquivalence.symm.toAdjunction

/-- A spectrum `A` corepresents `π_k` on the homotopy category of spectra: there are bijections
`[A, X] ≃ π_k X`, natural in the spectrum `X`. -/
def Corepresents (A : SequentialSpectrum.{u}) (k : ℤ) : Prop :=
  ∃ e : ∀ X : SequentialSpectrum.{u}, HomotopyClasses A X ≃ X.homotopyGroup k,
    ∀ (X Y : SequentialSpectrum.{u}) (f : X ⟶ Y) (φ : HomotopyClasses A X),
      e Y (φ ≫ toHomotopyCategory.map f) = Hom.homotopyGroupMap f k (e X φ)

/-- If `A` corepresents `π_{n+1}`, then its backward shift corepresents `π_n`:
`[unshift A, X] ≃ [A, shift X] ≃ π_{n+1} (shift X) ≃ π_n X`. -/
theorem corepresents_unshift {A : SequentialSpectrum.{u}} {n : ℤ} (h : Corepresents A (n + 1)) :
    Corepresents (unshift A) n := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun X => (hoUnshiftShiftAdjunction.homEquiv (toHomotopyCategory.obj A)
    (toHomotopyCategory.obj X)).trans ((e (shift X)).trans (shiftEquiv X n).toEquiv),
    fun X Y f φ => ?_⟩
  exact ((congrArg (fun ψ => shiftEquiv Y n (e (shift Y) ψ))
    (hoUnshiftShiftAdjunction.homEquiv_naturality_right φ (toHomotopyCategory.map f))).trans
      (congrArg (shiftEquiv Y n) (he (shift X) (shift Y) (shiftMap f) _))).trans
        (shiftEquiv_homotopyGroupMap f n _)

/-- If `A` corepresents `π_n`, then its shift corepresents `π_{n+1}`:
`[shift A, X] ≃ [A, unshift X] ≃ π_n (unshift X) ≃ π_{n+1} X`. -/
theorem corepresents_shift {A : SequentialSpectrum.{u}} {n : ℤ} (h : Corepresents A n) :
    Corepresents (shift A) (n + 1) := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun X => (hoShiftUnshiftAdjunction.homEquiv (toHomotopyCategory.obj A)
    (toHomotopyCategory.obj X)).trans
      ((e (unshift X)).trans (shiftEquiv (unshift X) n).symm.toEquiv),
    fun X Y f φ => ?_⟩
  have hA : e (unshift Y) (hoShiftUnshiftAdjunction.homEquiv (toHomotopyCategory.obj A)
      (toHomotopyCategory.obj Y) (φ ≫ toHomotopyCategory.map f)) =
        Hom.homotopyGroupMap (unshiftMap f) n (e (unshift X) (hoShiftUnshiftAdjunction.homEquiv
          (toHomotopyCategory.obj A) (toHomotopyCategory.obj X) φ)) :=
    (congrArg (fun ψ => e (unshift Y) ψ)
      (hoShiftUnshiftAdjunction.homEquiv_naturality_right φ (toHomotopyCategory.map f))).trans
        (he (unshift X) (unshift Y) (unshiftMap f) _)
  have hB := shiftEquiv_homotopyGroupMap (unshiftMap f) n
    ((shiftEquiv (unshift X) n).symm (e (unshift X) (hoShiftUnshiftAdjunction.homEquiv
      (toHomotopyCategory.obj A) (toHomotopyCategory.obj X) φ)))
  rw [MulEquiv.apply_symm_apply] at hB
  exact (MulEquiv.symm_apply_eq _).2 (hA.trans hB.symm)

/-- The sphere spectrum corepresents `π_0`. -/
theorem corepresents_sphere : Corepresents sphere.{u} 0 :=
  ⟨fun X => sphereLoops.homotopyClassesEquiv X,
    fun _ _ f φ => sphereLoops.homotopyClassesEquiv_comp φ f⟩

/-- The `m`-fold backward shift of the sphere spectrum corepresents `π_{-m}`. -/
theorem corepresents_iterate_unshift (m : ℕ) (n : ℤ) (h : n + m = 0) :
    Corepresents (unshift^[m] sphere.{u}) n := by
  induction m generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using h
    exact corepresents_sphere
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact corepresents_unshift (ih (n + 1) (by push_cast at h ⊢; omega))

/-- If `B` corepresents `π_b`, its `j`-fold shift corepresents `π_{b+j}`. -/
theorem corepresents_iterate_shift {B : SequentialSpectrum.{u}} {b : ℤ} (hB : Corepresents B b)
    (j : ℕ) (n : ℤ) (h : n = b + j) : Corepresents (shift^[j] B) n := by
  induction j generalizing n with
  | zero =>
    obtain rfl : n = b := by simpa using h
    exact hB
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain rfl : n = (b + j) + 1 := by push_cast at h; omega
    exact corepresents_shift (ih (b + j) rfl)

/-- Example 6.3: for every integer `k` the sphere spectrum `S^k` corepresents `π_k` on the
homotopy category of spectra: there are bijections `[S^k, X] ≃ π_k X`, natural in `X`. -/
theorem exists_equiv_homotopyClasses_sphereShift (k : ℤ) :
    ∃ e : ∀ X : SequentialSpectrum.{u}, HomotopyClasses (sphereShift.{u} k) X ≃ X.homotopyGroup k,
      ∀ (X Y : SequentialSpectrum.{u}) (f : X ⟶ Y) (φ : HomotopyClasses (sphereShift.{u} k) X),
        e Y (φ ≫ toHomotopyCategory.map f) = Hom.homotopyGroupMap f k (e X φ) :=
  corepresents_iterate_shift
    (corepresents_iterate_unshift (-k).toNat (-((-k).toNat : ℤ)) (by omega)) k.toNat k (by omega)

/-- The universal property of the homotopy category: a functor on spectra that sends the weak
equivalences to isomorphisms factors through the universal homotopy functor in exactly one
way. -/
theorem existsUnique_toHomotopyCategory_comp_eq {E : Type*} [Category E]
    (G : SequentialSpectrum.{u} ⥤ E) (hG : weakEquivalences.{u}.IsInvertedBy G) :
    ∃! L : HomotopyCategory.{u} ⥤ E, toHomotopyCategory ⋙ L = G :=
  ⟨Localization.Construction.lift G hG, Localization.Construction.fac G hG,
    fun _ hL => Localization.Construction.uniq _ _ (hL.trans
      (Localization.Construction.fac G hG).symm)⟩

/-- Restriction along the universal homotopy functor is an equivalence from the functors on the
homotopy category to the functors on spectra that invert the weak equivalences. -/
theorem isEquivalence_whiskeringLeftFunctor (E : Type*) [Category E] :
    (Localization.whiskeringLeftFunctor toHomotopyCategory.{u} weakEquivalences E).IsEquivalence :=
  inferInstance

/-- A levelwise weak equivalence is a weak equivalence of spectra: a map of spectra that induces a
bijection `π_m (X_k) → π_m (Y_k)` for every level `k` and every `m ≥ 1` induces an isomorphism on
every homotopy group. -/
theorem weakEquivalences_of_levelwise (f : X ⟶ Y)
    (h : ∀ (k m : ℕ) [Nonempty (Fin m)], Function.Bijective (f.mapHomotopyGroup k m)) :
    weakEquivalences f :=
  weakEquivalences_of_bijective f h

/-- A weak equivalence of spectra need not be a levelwise weak equivalence: the map of the point
spectrum to the spectrum with all spaces `S² ∧ S⁰` and constant structure maps is a weak
equivalence, and it is not onto on `π_2` of the spaces of level `0`. -/
theorem exists_weakEquivalences_not_levelwise :
    ∃ (X Y : SequentialSpectrum.{u}) (f : X ⟶ Y), weakEquivalences f ∧
      ¬ Function.Surjective (f.mapHomotopyGroup 0 2) := by
  refine ⟨point, constant (sphereZero.{u}.iter 2), fromPoint _,
    weakEquivalences_fromPoint_constant _, fun h => ?_⟩
  obtain ⟨x, hx⟩ := h (⟦collapseLoop 2⟧ :
    HomotopyGroup (Fin 2) (sphereZero.iter 2).carrier (sphereZero.iter 2).base)
  induction x using Quotient.inductionOn with
  | _ γ =>
    refine mk_collapseLoop_ne_const 2 (by omega) (hx.symm.trans ?_)
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)

end SequentialSpectrumSanity
