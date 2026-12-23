import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Canon.AlgebraicTopology.Spectrum.Symmetric.Module
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.SmashOne
import Canon.Lemmas.FoundationalLemmas.SymmetricRing.Perm

/-!
# The smash product of no symmetric spectrum

The smash product of the empty family of symmetric spectra of spaces is the sphere spectrum: a map
from the sphere spectrum to `Z` is a point of `Z₀`.

## Main results

* `ComplementaryLemmas.Multimorphism.smashNoneIso`: the isomorphism.
-/

open CategoryTheory OnePoint Topology

noncomputable section

namespace ComplementaryLemmas.Multimorphism

/-- The sphere spectrum as a symmetric spectrum of spaces. -/
abbrev sphereObj : SymmetricSpectrum.{0} :=
  SymmetricRingSpectrum.forgetToSpectrum.obj SymmetricRingSpectrum.sphereSpectrum

variable {Z : SymmetricSpectrum.{0}}

/-- The maps `Sⁿ → Zₙ` that a point of `Z₀` gives. -/
def pointMap (z : Z.X 0) : ∀ n, sphere n → Z.X n
  | 0, p => p.elim (Z.base 0) fun _ => z
  | n + 1, p => p.elim (Z.base (n + 1)) fun v =>
      Z.σ n (pointMap z n ((Fin.init v : Fin n → ℝ) : sphere n))
        ((fun _ => v (Fin.last n) : Fin 1 → ℝ) : sphere 1)

/-- The maps respect the basepoints. -/
theorem pointMap_infty (z : Z.X 0) (n : ℕ) : pointMap z n ∞ = Z.base n := by
  cases n <;> rfl

/-- The maps respect the structure maps. -/
theorem pointMap_σ (z : Z.X 0) (n : ℕ) (p : sphere n) (t : sphere 1) :
    pointMap z (n + 1) (sphereSmash n 1 (p, t)) = Z.σ n (pointMap z n p) t := by
  induction p using OnePoint.rec with
  | infty => exact (Z.σ_base n t).symm.trans (congrArg (Z.σ n · t) (pointMap_infty z n).symm)
  | coe a =>
    induction t using OnePoint.rec with
    | infty => exact (Z.σ_infty n _).symm
    | coe b =>
      have h1 : (Fin.init (Fin.append a b : Fin (n + 1) → ℝ) : Fin n → ℝ) = a :=
        funext fun i => Fin.append_left a b i
      have h2 : (fun _ => (Fin.append a b : Fin (n + 1) → ℝ) (Fin.last n) : Fin 1 → ℝ) = b :=
        funext fun i => (Fin.append_right a b 0).trans (congrArg b (Subsingleton.elim _ _))
      exact congrArg₂ (fun (a : Fin n → ℝ) (b : Fin 1 → ℝ) => Z.σ n (pointMap z n a) b) h1 h2

/-- Every point of `Sⁿ⁺¹` comes from `Sⁿ × S¹`. -/
theorem surjective_sphereSmash_one (n : ℕ) : Function.Surjective (sphereSmash n 1) := fun p => by
  induction p using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe v =>
    refine ⟨(((Fin.init v : Fin n → ℝ) : sphere n),
      ((fun _ => v (Fin.last n) : Fin 1 → ℝ) : sphere 1)), congrArg OnePoint.some ?_⟩
    refine funext fun i => ?_
    induction i using Fin.addCases with
    | left i => exact Fin.append_left _ _ i
    | right i =>
      obtain rfl := Subsingleton.elim 0 i
      exact Fin.append_right _ _ _

/-- The maps are continuous. -/
theorem continuous_pointMap (z : Z.X 0) (n : ℕ) : Continuous (pointMap z n) := by
  induction n with
  | zero => exact continuous_of_discreteTopology
  | succ n ih =>
    rw [((sphereSmash n 1).continuous.isClosedMap.isQuotientMap (sphereSmash n 1).continuous
      (surjective_sphereSmash_one n)).continuous_iff]
    have := Z.kcont_σ n (i := CompHaus.of (sphere n × sphere 1))
      ⟨fun p => (pointMap z n p.1, p.2), (ih.comp continuous_fst).prodMk continuous_snd⟩
    convert this using 1
    ext p
    exact pointMap_σ z n p.1 p.2

/-- The maps are the iterated structure maps. -/
theorem atLevel_iterStructureMap (z : Z.X 0) (n : ℕ) (p : sphere n) :
    atLevel Z (zero_add n) (SymmetricSpectrum.iterStructureMap Z.base Z.σ 0 n z p) =
      pointMap z n p := by
  have h {a b : ℕ} (h : a = b) (x t) :
      atLevel Z (congrArg (· + 1) h) (Z.σ a x t) = Z.σ b (atLevel Z h x) t := by
    subst h
    rfl
  have h' {a b : ℕ} (h : a = b) : atLevel Z h (Z.base a) = Z.base b := by
    subst h
    rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    induction p using OnePoint.rec with
    | infty => exact h' _
    | coe v => exact (h (zero_add n) _ _).trans (congrArg (Z.σ n · _) (ih _))

/-- The maps are equivariant. -/
theorem pointMap_act (z : Z.X 0) (n : ℕ) (γ : Equiv.Perm (Fin n)) (p : sphere n) :
    pointMap z n (sphereAct n γ p) = Z.act n γ (pointMap z n p) := by
  have h {a b : ℕ} (h : a = b) (g x) :
      atLevel Z h (Z.act a g x) = Z.act b ((finCongr h).permCongr g) (atLevel Z h x) := by
    subst h
    rfl
  have e := congrArg (atLevel Z (zero_add n)) (Z.equivariant 0 n 1 γ z p)
  rw [map_one, h] at e
  rw [← atLevel_iterStructureMap, ← atLevel_iterStructureMap]
  refine e.trans (congrArg (fun g => Z.act n g _) (Equiv.ext fun j => Fin.ext ?_))
  refine (FoundationalLemmas.SymmetricRing.blockSum_val 0 n 1 γ _).trans ?_
  simp

/-- The map from the sphere spectrum that a point of `Z₀` gives. -/
def fromSphere (z : Z.X 0) : sphereObj ⟶ Z where
  app n := ⟨pointMap z n, continuous_pointMap z n⟩
  base := pointMap_infty z
  act := pointMap_act z
  σ := pointMap_σ z

/-- A map from the sphere spectrum is determined by its value at `0 ∈ S⁰`. -/
theorem hom_sphere_ext {f g : sphereObj ⟶ Z}
    (h : f.app 0 ((0 : Fin 0 → ℝ) : sphere 0) = g.app 0 ((0 : Fin 0 → ℝ) : sphere 0)) : f = g := by
  refine SymmetricSpectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p => ?_)
  induction n with
  | zero =>
    induction p using OnePoint.rec with
    | infty => exact (f.base 0).trans (g.base 0).symm
    | coe a =>
      obtain rfl := Subsingleton.elim 0 a
      exact h
  | succ n ih =>
    obtain ⟨⟨p, t⟩, rfl⟩ := surjective_sphereSmash_one n p
    exact (f.σ n p t).trans ((congrArg (Z.σ n · t) (ih p)).trans (g.σ n p t).symm)

variable (X : Fin 0 → SymmetricSpectrum.{0})

/-- The multimorphism `() → 𝕊` with the value `0 ∈ S⁰`. -/
def ofNone : Multimorphism X sphereObj where
  map _ n _ _ := ((0 : Fin n → ℝ) : sphere n)
  kcont_map _ _ _ := continuous_const.continuousGeneratedBy
  map_base _ _ _ _ i := i.elim0
  map_act _ _ _ _ _ := rfl
  map_σ d m n k h h' x v := by
    obtain rfl : 0 = n := h
    obtain rfl : 0 = k := h'
    rfl

/-- **The smash product of no symmetric spectrum** is the sphere spectrum. -/
def smashNoneIso : smash X ≅ sphereObj where
  hom := (ofNone X).desc
  inv := fromSphere ((universal X).map (fun i => i.elim0) 0 rfl fun i => i.elim0)
  hom_inv_id := hom_ext (ext_map fun d n h x => by
    obtain rfl : 0 = n := h
    obtain rfl := Subsingleton.elim (fun i => i.elim0) d
    obtain rfl := Subsingleton.elim (fun i => i.elim0) x
    rfl)
  inv_hom_id := hom_sphere_ext rfl

end ComplementaryLemmas.Multimorphism
