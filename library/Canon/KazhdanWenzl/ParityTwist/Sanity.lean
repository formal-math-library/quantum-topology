/-
Tests of the twists along a parity.
-/
import Canon.KazhdanWenzl.ParityTwist
import Canon.TensorCat.AbelianCocycleCategory
import Canon.TensorCat.BraidingEigenvalues
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TwistBack
import Canon.Lemmas.TensorCat.VecG.Grading
import Mathlib.Analysis.Complex.Basic

/-!
# Tests of the twists along a parity

* The values of the twisted associativity, unit and braiding on homogeneous objects and of the
  braiding on the parts of any objects.
* An eigenvalue `a` of the braiding of an odd object becomes `ξ * a`, so that the eigenvalues `q`,
  `-q⁻¹` and `r⁻¹` become `iq`, `-iq⁻¹` and `ir⁻¹` for `ξ = i`; for `ξ ^ 2 = -1` the skein
  relation `σ - σ⁻¹ = z (1 - ι π)` becomes `σ + σ⁻¹ = ξ z (1 + ι π)`, the cap and the loop
  value changing sign.
* Twisting by `1` changes nothing and twisting twice multiplies the odd braiding by `ξ ^ 2`.
* The semion is the twist of the graded lines with trivial associativity and braiding; its
  associativity scalars are not a coboundary, and different `ξ` give different twists.
-/

namespace TubaWenzl.ParityTwistSanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe w v u

section General

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  (γ : Grading (Multiplicative (ZMod 2)) C) (ξ : kˣ) (hξ : ξ ^ 4 = 1)

/-- The identity, read as a functor to the twist. -/
def ofBase : C ⥤ (ParityTwist γ ξ hξ).1 where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Three odd objects: the associativity is multiplied by `ξ ^ 2`. -/
theorem associator_odd {X Y Z : C} (hX : γ.component (Multiplicative.ofAdd 1) X)
    (hY : γ.component (Multiplicative.ofAdd 1) Y) (hZ : γ.component (Multiplicative.ofAdd 1) Z) :
    (α_ ((ofBase γ ξ hξ).obj X) ((ofBase γ ξ hξ).obj Y)
      ((ofBase γ ξ hξ).obj Z)).hom =
      (ξ : k) ^ 2 • (ofBase γ ξ hξ).map (α_ X Y Z).hom := by
  refine (Grading.twistAssociator_hom_of_mem γ _ hX hY hZ).trans ?_
  congr 1

/-- If one of three homogeneous objects is even, the associativity does not change. -/
theorem associator_even {X Y Z : C} {b c : Multiplicative (ZMod 2)}
    (hX : γ.component 1 X) (hY : γ.component b Y) (hZ : γ.component c Z) :
    (α_ ((ofBase γ ξ hξ).obj X) ((ofBase γ ξ hξ).obj Y)
      ((ofBase γ ξ hξ).obj Z)).hom =
      (ofBase γ ξ hξ).map (α_ X Y Z).hom := by
  refine (Grading.twistAssociator_hom_of_mem γ _ hX hY hZ).trans ?_
  simp [cyclicAssoc]
  rfl

/-- Two odd objects: the braiding is multiplied by `ξ`. -/
theorem braiding_odd {X Y : C} (hX : γ.component (Multiplicative.ofAdd 1) X)
    (hY : γ.component (Multiplicative.ofAdd 1) Y) :
    (β_ ((ofBase γ ξ hξ).obj X) ((ofBase γ ξ hξ).obj Y)).hom =
      (ξ : k) • (ofBase γ ξ hξ).map (β_ X Y).hom := by
  refine (Grading.twistBraiding_hom_of_mem γ _ hX hY).trans ?_
  congr 1
  exact congrArg Units.val (pow_one ξ)

/-- With an even first object the braiding does not change. -/
theorem braiding_even {X Y : C} {b : Multiplicative (ZMod 2)} (hX : γ.component 1 X)
    (hY : γ.component b Y) :
    (β_ ((ofBase γ ξ hξ).obj X) ((ofBase γ ξ hξ).obj Y)).hom =
      (ofBase γ ξ hξ).map (β_ X Y).hom := by
  refine (Grading.twistBraiding_hom_of_mem γ _ hX hY).trans ?_
  simp [cyclicBraid]
  rfl

/-- With an even second object the braiding does not change. -/
theorem braiding_even_right {X Y : C} {a : Multiplicative (ZMod 2)} (hX : γ.component a X)
    (hY : γ.component 1 Y) :
    (β_ ((ofBase γ ξ hξ).obj X) ((ofBase γ ξ hξ).obj Y)).hom =
      (ofBase γ ξ hξ).map (β_ X Y).hom := by
  refine (Grading.twistBraiding_hom_of_mem γ _ hX hY).trans ?_
  simp [cyclicBraid]
  rfl

/-- On objects of mixed parity: the odd parts braid with the scalar `ξ`. -/
theorem braiding_odd_parts {P Q X Y : C} (hP : γ.component (Multiplicative.ofAdd 1) P)
    (hQ : γ.component (Multiplicative.ofAdd 1) Q) (f : P ⟶ X) (g : Q ⟶ Y) :
    ((ofBase γ ξ hξ).map f ⊗ₘ (ofBase γ ξ hξ).map g) ≫
        (β_ ((ofBase γ ξ hξ).obj X) ((ofBase γ ξ hξ).obj Y)).hom =
      (ξ : k) • (ofBase γ ξ hξ).map ((f ⊗ₘ g) ≫ (β_ X Y).hom) := by
  rw [BraidedCategory.braiding_naturality, braiding_odd γ ξ hξ hP hQ,
    BraidedCategory.braiding_naturality]
  exact Linear.smul_comp (C := C) _ _ _ _ _ _

/-- On objects of mixed parity: an even part braids as before the twist. -/
theorem braiding_even_parts {P Q X Y : C} {b : Multiplicative (ZMod 2)} (hP : γ.component 1 P)
    (hQ : γ.component b Q) (f : P ⟶ X) (g : Q ⟶ Y) :
    ((ofBase γ ξ hξ).map f ⊗ₘ (ofBase γ ξ hξ).map g) ≫
        (β_ ((ofBase γ ξ hξ).obj X) ((ofBase γ ξ hξ).obj Y)).hom =
      (ofBase γ ξ hξ).map ((f ⊗ₘ g) ≫ (β_ X Y).hom) := by
  rw [BraidedCategory.braiding_naturality, braiding_even γ ξ hξ hP hQ,
    BraidedCategory.braiding_naturality]
  rfl

/-- An eigenvalue `a` of the braiding of two odd objects becomes `ξ * a`: the values `q`, `-q⁻¹`
and `r⁻¹` become `ξ q`, `-ξ q⁻¹` and `ξ r⁻¹`. -/
theorem eigenvalue_iff {X W : C} (hX : γ.component (Multiplicative.ofAdd 1) X) (f : W ⟶ X ⊗ X)
    (a : k) :
    ((ofBase γ ξ hξ).map f :
          (ofBase γ ξ hξ).obj W ⟶ (ofBase γ ξ hξ).obj X ⊗ (ofBase γ ξ hξ).obj X) ≫
        (β_ ((ofBase γ ξ hξ).obj X) ((ofBase γ ξ hξ).obj X)).hom =
        ((ξ : k) * a) • (ofBase γ ξ hξ).map f ↔ f ≫ (β_ X X).hom = a • f := by
  rw [braiding_odd γ ξ hξ hX hX]
  change f ≫ ((ξ : k) • (β_ X X).hom) = ((ξ : k) * a) • f ↔ _
  rw [Linear.comp_smul, mul_smul]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa [smul_smul] using congrArg (((ξ⁻¹ : kˣ) : k) • ·) h

/-- The left unit isomorphism of a homogeneous object does not change. -/
theorem leftUnitor_eq {X : C} {a : Multiplicative (ZMod 2)} (hX : γ.component a X) :
    (λ_ ((ofBase γ ξ hξ).obj X)).hom = (ofBase γ ξ hξ).map (λ_ X).hom := by
  refine (Grading.twistLeftUnitor_hom_of_mem γ _ hX).trans ?_
  simp [cyclicAssoc]
  rfl

/-- The right unit isomorphism of a homogeneous object does not change. -/
theorem rightUnitor_eq {X : C} {a : Multiplicative (ZMod 2)} (hX : γ.component a X) :
    (ρ_ ((ofBase γ ξ hξ).obj X)).inv = (ofBase γ ξ hξ).map (ρ_ X).inv := by
  refine (Grading.twistRightUnitor_inv_of_mem γ _ hX).trans ?_
  simp [cyclicAssoc]
  rfl

/-- A self-duality `(ι, π)` of an odd object gives the self-duality `(ι, ξ ^ 2 • π)` of the
twist, so that the loop value is multiplied by `ξ ^ 2`. -/
theorem exists_exactPairing {X : C} (hX : γ.component (Multiplicative.ofAdd 1) X)
    (p : ExactPairing X X) :
    ∃ p' : ExactPairing ((ofBase γ ξ hξ).obj X) ((ofBase γ ξ hξ).obj X),
      p'.coevaluation' = (ofBase γ ξ hξ).map p.coevaluation' ∧
      p'.evaluation' = (ξ : k) ^ 2 • (ofBase γ ξ hξ).map p.evaluation' ∧
      p'.coevaluation' ≫ p'.evaluation' =
        (ξ : k) ^ 2 • (ofBase γ ξ hξ).map (p.coevaluation' ≫ p.evaluation') := by
  let ω := cyclicAssoc (n := 2) ξ
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg : ω g g g = ξ ^ 2 := congrArg (ξ ^ ·) (by decide)
  have h4 : (ξ : k) ^ 2 * (ξ : k) ^ 2 = 1 := by
    rw [← pow_add, show 2 + 2 = 4 from rfl, ← Units.val_pow_eq_pow_val, hξ, Units.val_one]
  have h4' : ((ω g g g)⁻¹ : kˣ) = ξ ^ 2 := by
    rw [hg]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact hξ)
  have h1a : ω 1 1 g = 1 := by simp [ω, cyclicAssoc]
  have ha11 : ω g 1 1 = 1 := by simp [ω, cyclicAssoc]
  have hαh : (γ.twistAssociator ω X X X).hom = (ξ : k) ^ 2 • (α_ X X X).hom := by
    rw [Grading.twistAssociator_hom_of_mem γ _ hX hX hX, hg, Units.val_pow_eq_pow_val]
  have hαi : (γ.twistAssociator ω X X X).inv = (ξ : k) ^ 2 • (α_ X X X).inv := by
    change (α_ X X X).inv ≫ γ.scale₃ (fun a b c => (((ω a b c)⁻¹ : kˣ) : k)) X X X = _
    rw [Grading.scale₃_of_mem γ _ hX hX hX, Linear.comp_smul, Category.comp_id, h4',
      Units.val_pow_eq_pow_val]
  have hlh : (γ.twistLeftUnitor ω X).hom = (λ_ X).hom := by
    rw [Grading.twistLeftUnitor_hom_of_mem γ _ hX, h1a, inv_one, Units.val_one, one_smul]
  have hli : (γ.twistLeftUnitor ω X).inv = (λ_ X).inv := by
    change γ.scale (fun a => (ω 1 1 a : k)) X ≫ (λ_ X).inv = _
    rw [Grading.scale_of_mem γ _ hX, h1a, Units.val_one, one_smul, Category.id_comp]
  have hri : (γ.twistRightUnitor ω X).inv = (ρ_ X).inv := by
    rw [Grading.twistRightUnitor_inv_of_mem γ _ hX, ha11, inv_one, Units.val_one, one_smul]
  have hrh : (γ.twistRightUnitor ω X).hom = (ρ_ X).hom := by
    change (ρ_ X).hom ≫ γ.scale (fun a => (ω a 1 1 : k)) X = _
    rw [Grading.scale_of_mem γ _ hX, ha11, Units.val_one, one_smul, Category.comp_id]
  have h1 : X ◁ p.coevaluation' ≫ (γ.twistAssociator ω X X X).inv ≫
      ((ξ : k) ^ 2 • p.evaluation') ▷ X =
        (γ.twistRightUnitor ω X).hom ≫ (γ.twistLeftUnitor ω X).inv := by
    rw [hαi, hrh, hli, MonoidalLinear.smul_whiskerRight]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, h4, one_smul]
    exact p.coevaluation_evaluation'
  have h2 : p.coevaluation' ▷ X ≫ (γ.twistAssociator ω X X X).hom ≫
      X ◁ ((ξ : k) ^ 2 • p.evaluation') =
        (γ.twistLeftUnitor ω X).hom ≫ (γ.twistRightUnitor ω X).inv := by
    rw [hαh, hlh, hri, MonoidalLinear.whiskerLeft_smul]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, h4, one_smul]
    exact p.evaluation_coevaluation'
  exact ⟨@ExactPairing.mk C _
    (γ.twistMonoidal ω (isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ hξ).1) X X
    p.coevaluation' ((ξ : k) ^ 2 • p.evaluation') h1 h2, rfl, rfl,
    Linear.comp_smul (C := C) _ _ _ _ _ _⟩

/-- For `ξ ^ 2 = -1` the relation `σ - σ⁻¹ = z (1 - ι π)` on an odd object becomes
`σ + σ⁻¹ = ξ z (1 + ι π)` in the twist, for the twisted duality. -/
theorem skein_relation_minus {X : C} (hX : γ.component (Multiplicative.ofAdd 1) X)
    (h2 : (ξ : k) ^ 2 = -1) (p : ExactPairing X X) {z : k}
    (h : (β_ X X).hom - (β_ X X).inv = z • (𝟙 (X ⊗ X) - p.evaluation' ≫ p.coevaluation')) :
    ∃ p' : ExactPairing ((ofBase γ ξ hξ).obj X) ((ofBase γ ξ hξ).obj X),
      p'.coevaluation' = (ofBase γ ξ hξ).map p.coevaluation' ∧
      (β_ ((ofBase γ ξ hξ).obj X) ((ofBase γ ξ hξ).obj X)).hom +
          (β_ ((ofBase γ ξ hξ).obj X) ((ofBase γ ξ hξ).obj X)).inv =
        ((ξ : k) * z) • (𝟙 _ + p'.evaluation' ≫ p'.coevaluation') := by
  obtain ⟨p', hc, he, -⟩ := exists_exactPairing γ ξ hξ hX p
  refine ⟨p', hc, ?_⟩
  have hb := braiding_odd γ ξ hξ hX hX
  have hg : cyclicBraid ξ (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd 1) = ξ :=
    pow_one ξ
  have hinv : ((ξ⁻¹ : kˣ) : k) = -(ξ : k) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, h2, neg_neg])
  have hbi : (γ.twistBraiding (cyclicBraid ξ) X X).inv = -(ξ : k) • (β_ X X).inv := by
    have hs := Grading.tensorHom_comp_scale₂ γ
      (fun a b => (((cyclicBraid ξ a b)⁻¹ : kˣ) : k)) (f := 𝟙 X) (g := 𝟙 X)
      (a := Multiplicative.ofAdd 1) (b := Multiplicative.ofAdd 1)
      (by rw [Category.id_comp, Grading.proj_eq_id_of_mem γ hX])
      (by rw [Category.id_comp, Grading.proj_eq_id_of_mem γ hX])
    rw [id_tensorHom_id, Category.id_comp, hg, hinv] at hs
    rw [Grading.twistBraiding]
    simp only [hs, Linear.comp_smul, Category.comp_id]
  have hbh : (γ.twistBraiding (cyclicBraid ξ) X X).hom = (ξ : k) • (β_ X X).hom := by
    rw [Grading.twistBraiding_hom_of_mem γ _ hX hX, hg]
  rw [hc, he, h2]
  change (γ.twistBraiding (cyclicBraid ξ) X X).hom + (γ.twistBraiding (cyclicBraid ξ) X X).inv =
    ((ξ : k) * z) • (𝟙 (X ⊗ X) + ((-1 : k) • p.evaluation') ≫ p.coevaluation')
  rw [hbh, hbi, Linear.smul_comp, neg_one_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg,
    ← smul_sub, h, smul_smul]

/-- Twisting by `1` does not change the braiding of any objects. -/
theorem twist_one_braiding (X Y : C) :
    (β_ ((ofBase γ 1 (one_pow _)).obj X) ((ofBase γ 1 (one_pow _)).obj Y)).hom =
      (ofBase γ (1 : kˣ) (one_pow _)).map (β_ X Y).hom := by
  change (γ.twistBraiding (cyclicBraid (1 : kˣ)) X Y).hom = (β_ X Y).hom
  have h1 : (fun a b : Multiplicative (ZMod 2) => ((cyclicBraid (1 : kˣ) a b : kˣ) : k)) =
      fun _ _ => 1 := by funext a b; simp [cyclicBraid]
  rw [Grading.twistBraiding]
  simp only [h1, Grading.scale₂_one, Category.id_comp]

end General

/-- The lines graded by two degrees, with trivial associativity and braiding. -/
noncomputable abbrev lines : Type 1 :=
  AbelianCocycleCategory ℂ (mulAbelianCocycles₃.cyclic (n := 2) (1 : ℂˣ) (one_pow _) (one_pow _))

/-- Their parity. -/
noncomputable def parity : Grading (Multiplicative (ZMod 2)) lines :=
  VecG.gradingOfHom (MonoidHom.id _)

/-- The twist by `i` of these lines is the semion: the odd line braids with itself by `i` and
associates with itself by `-1`. -/
theorem semion (hI : Complex.I ≠ 0) (h4 : (Units.mk0 Complex.I hI) ^ 4 = 1) :
    let g := AbelianCocycleCategory.delta
      (mulAbelianCocycles₃.cyclic (n := 2) (1 : ℂˣ) (one_pow _) (one_pow _))
      (Multiplicative.ofAdd (1 : ZMod 2))
    (β_ ((ofBase parity _ h4).obj g) ((ofBase parity _ h4).obj g)).hom =
        Complex.I • (ofBase parity _ h4).map (β_ g g).hom ∧
      (α_ ((ofBase parity _ h4).obj g) ((ofBase parity _ h4).obj g)
        ((ofBase parity _ h4).obj g)).hom = -(ofBase parity _ h4).map (α_ g g g).hom := by
  intro g
  have hg : parity.component (Multiplicative.ofAdd (1 : ZMod 2)) g := fun _ => rfl
  refine ⟨braiding_odd parity _ h4 hg hg, ?_⟩
  rw [associator_odd parity _ h4 hg hg hg]
  simp
  rfl

/-- The odd line. -/
noncomputable abbrev oddLine : lines :=
  AbelianCocycleCategory.delta
    (mulAbelianCocycles₃.cyclic (n := 2) (1 : ℂˣ) (one_pow _) (one_pow _))
    (Multiplicative.ofAdd (1 : ZMod 2))

/-- The odd line is odd. -/
theorem component_oddLine : parity.component (Multiplicative.ofAdd (1 : ZMod 2)) oddLine :=
  fun _ => rfl

/-- The braiding of the odd line with itself is not zero, so its multiples are told apart. -/
theorem smul_braiding_injective {a b : ℂ}
    (h : a • (β_ oddLine oddLine).hom = b • (β_ oddLine oddLine).hom) : a = b := by
  have f := congrArg
    (fun f => VecG.mat (k := ℂ) f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h
  have hb : VecG.mat (k := ℂ) (β_ oddLine oddLine).hom (PUnit.unit, PUnit.unit)
      (PUnit.unit, PUnit.unit) = 1 := congrArg Units.val (pow_one (1 : ℂˣ))
  change a * VecG.mat (k := ℂ) (β_ oddLine oddLine).hom (PUnit.unit, PUnit.unit)
      (PUnit.unit, PUnit.unit) =
    b * VecG.mat (k := ℂ) (β_ oddLine oddLine).hom (PUnit.unit, PUnit.unit)
      (PUnit.unit, PUnit.unit) at f
  rwa [hb, mul_one, mul_one] at f

/-- The self-braiding of the odd line in the twist by `ξ` is `ξ` and nothing else: the four
twists of these lines have four different values, so the semion is neither the untwisted lines,
nor the fermion, nor its mirror. -/
theorem lines_braiding_iff (ξ : ℂˣ) (hξ : ξ ^ 4 = 1) (a : ℂ) :
    (β_ ((ofBase parity ξ hξ).obj oddLine) ((ofBase parity ξ hξ).obj oddLine)).hom =
        a • (ofBase parity ξ hξ).map (β_ oddLine oddLine).hom ↔ a = ξ := by
  rw [braiding_odd parity ξ hξ component_oddLine component_oddLine]
  exact ⟨fun h => (smul_braiding_injective h).symm, fun h => by rw [h]⟩

/-- For `ξ ^ 2 ≠ 1` no normalisation of the tensor product of the lines removes the twist: the
associativity scalars, which square to `1`, are not the coboundary of a 2-cochain, so their
class has order `2`. -/
theorem associator_not_coboundary (ξ : ℂˣ) (hξ : ξ ^ 4 = 1) (h2 : ξ ^ 2 ≠ 1) :
    ¬ ∃ ψ : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂˣ,
      ∀ {a b c : Multiplicative (ZMod 2)} {X Y Z : lines},
        parity.component a X → parity.component b Y → parity.component c Z →
        (α_ ((ofBase parity ξ hξ).obj X) ((ofBase parity ξ hξ).obj Y)
            ((ofBase parity ξ hξ).obj Z)).hom =
          ((ψ b c * ψ a (b * c) / (ψ (a * b) c * ψ a b) : ℂˣ) : ℂ) •
            (ofBase parity ξ hξ).map (α_ X Y Z).hom := by
  rintro ⟨ψ, hψ⟩
  set c := mulAbelianCocycles₃.cyclic (n := 2) (1 : ℂˣ) (one_pow _) (one_pow _)
  have inj : ∀ (a b d : Multiplicative (ZMod 2)) (u v : ℂ),
      u • (α_ (AbelianCocycleCategory.delta c a) (AbelianCocycleCategory.delta c b)
        (AbelianCocycleCategory.delta c d)).hom =
      v • (α_ (AbelianCocycleCategory.delta c a) (AbelianCocycleCategory.delta c b)
        (AbelianCocycleCategory.delta c d)).hom → u = v := fun a b d u v h => by
    by_contra huv
    have h0 : (u - v) • (α_ (AbelianCocycleCategory.delta c a)
        (AbelianCocycleCategory.delta c b) (AbelianCocycleCategory.delta c d)).hom = 0 := by
      rw [sub_smul, h, sub_self]
    have hz := (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 huv)
    have h1 := (α_ (AbelianCocycleCategory.delta c a) (AbelianCocycleCategory.delta c b)
      (AbelianCocycleCategory.delta c d)).hom_inv_id
    rw [hz, Limits.zero_comp] at h1
    have f := congrArg (fun f => VecG.mat (k := ℂ) f
      ((PUnit.unit, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit)) h1
    exact zero_ne_one (f.trans (VecG.mat_id_apply_self _ _))
  have scalar : ∀ (a b d : Multiplicative (ZMod 2)),
      ψ b d * ψ a (b * d) / (ψ (a * b) d * ψ a b) = cyclicAssoc (n := 2) ξ a b d := by
    intro a b d
    have ha : parity.component a (AbelianCocycleCategory.delta c a) := fun _ => rfl
    have hb : parity.component b (AbelianCocycleCategory.delta c b) := fun _ => rfl
    have hd : parity.component d (AbelianCocycleCategory.delta c d) := fun _ => rfl
    exact Units.ext (inj a b d _ _ ((hψ ha hb hd).symm.trans
      (Grading.twistAssociator_hom_of_mem parity _ ha hb hd)))
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hgg : g * g = 1 := by decide
  have hg : cyclicAssoc (n := 2) ξ g g g = ξ ^ 2 := congrArg (ξ ^ ·) (by decide)
  have e1 := scalar g g g
  have e2 := scalar 1 1 g
  have e3 := scalar g 1 1
  simp only [hgg, hg, one_mul, mul_one] at e1 e2 e3
  have h11 : cyclicAssoc (n := 2) ξ 1 1 g = 1 := by simp [cyclicAssoc]
  have h11' : cyclicAssoc (n := 2) ξ g 1 1 = 1 := by simp [cyclicAssoc]
  rw [h11, div_eq_one] at e2
  rw [h11', div_eq_one] at e3
  refine h2 ?_
  rw [← e1, div_eq_one]
  have h1g : ψ 1 g = ψ 1 1 := mul_left_cancel (a := ψ 1 g) (by simpa using e2)
  have hg1 : ψ g 1 = ψ 1 1 := mul_right_cancel (b := ψ g 1) (by simpa using e3.symm)
  rw [h1g, hg1, mul_comm]

/-- The semion lines, whose odd line braids with itself by `i`. -/
noncomputable abbrev semionLines (h4 : (Units.mk0 Complex.I Complex.I_ne_zero) ^ 4 = 1) : Type 1 :=
  AbelianCocycleCategory ℂ
    (mulAbelianCocycles₃.cyclic (n := 2) (Units.mk0 Complex.I Complex.I_ne_zero) h4 h4)

/-- The parity of the semion lines. -/
noncomputable def semionParity (h4 : (Units.mk0 Complex.I Complex.I_ne_zero) ^ 4 = 1) :
    Grading (Multiplicative (ZMod 2)) (semionLines h4) :=
  VecG.gradingOfHom (MonoidHom.id _)

/-- The twist keeps the orientation of crossings: twisting the semion by `1` keeps its braiding,
and does not give its mirror. -/
theorem semion_twist_one (h4 : (Units.mk0 Complex.I Complex.I_ne_zero) ^ 4 = 1) :
    let g := AbelianCocycleCategory.delta
      (mulAbelianCocycles₃.cyclic (n := 2) (Units.mk0 Complex.I Complex.I_ne_zero) h4 h4)
      (Multiplicative.ofAdd (1 : ZMod 2))
    (β_ ((ofBase (semionParity h4) (1 : ℂˣ) (one_pow _)).obj g)
        ((ofBase (semionParity h4) (1 : ℂˣ) (one_pow _)).obj g)).hom =
      (ofBase (semionParity h4) (1 : ℂˣ) (one_pow _)).map (β_ g g).hom :=
  twist_one_braiding _ _ _

section Field

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  (γ : Grading (Multiplicative (ZMod 2)) C) (ξ : kˣ) (hξ : ξ ^ 4 = 1)

/-- The eigenvalues of the braiding of an odd object with itself are multiplied by `ξ`. -/
theorem braidingEigenvalues_eq {X : C} (hX : γ.component (Multiplicative.ofAdd 1) X) :
    braidingEigenvalues k ((ofBase γ ξ hξ).obj X) =
      (fun a => (ξ : k) * a) '' braidingEigenvalues k X := by
  ext b
  constructor
  · rintro ⟨W, f, hf, h⟩
    have hb : (ξ : k) * (((ξ⁻¹ : kˣ) : k) * b) = b := by rw [← mul_assoc, Units.mul_inv, one_mul]
    exact ⟨_, ⟨W, f, hf, (eigenvalue_iff γ ξ hξ hX (W := W) f _).1 (by rw [hb]; exact h)⟩, hb⟩
  · rintro ⟨a, ⟨W, f, hf, h⟩, rfl⟩
    exact ⟨W, f, hf, (eigenvalue_iff γ ξ hξ hX f a).2 h⟩

/-- **The two forms of the eigenvalues.** Where the braiding of an odd object with itself has the
eigenvalues `q`, `-q⁻¹` and `r⁻¹`, its twist has the eigenvalues `ξq`, `-ξq⁻¹` and `ξr⁻¹`. -/
theorem braidingEigenvalues_eq_three {X : C} (hX : γ.component (Multiplicative.ofAdd 1) X) {q r : k}
    (h : braidingEigenvalues k X = {q, -q⁻¹, r⁻¹}) :
    braidingEigenvalues k ((ofBase γ ξ hξ).obj X) =
      {(ξ : k) * q, -((ξ : k) * q⁻¹), (ξ : k) * r⁻¹} := by
  rw [braidingEigenvalues_eq γ ξ hξ hX, h, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton, mul_neg]

/-- Twisting twice multiplies the braiding of two odd objects by `ξ ^ 2`, so that two semion
twists make the fermion. -/
theorem twist_twice {X Y : C} (hX : γ.component (Multiplicative.ofAdd 1) X)
    (hY : γ.component (Multiplicative.ofAdd 1) Y) :
    (β_ ((ofBase (ParityTwist.grading γ ξ hξ) ξ hξ).obj ((ofBase γ ξ hξ).obj X))
        ((ofBase (ParityTwist.grading γ ξ hξ) ξ hξ).obj ((ofBase γ ξ hξ).obj Y))).hom =
      (ξ : k) ^ 2 • (ofBase (ParityTwist.grading γ ξ hξ) ξ hξ).map
        ((ofBase γ ξ hξ).map (β_ X Y).hom) := by
  refine (braiding_odd (ParityTwist.grading γ ξ hξ) ξ hξ
    (X := (ofBase γ ξ hξ).obj X) (Y := (ofBase γ ξ hξ).obj Y) hX hY).trans ?_
  rw [braiding_odd γ ξ hξ hX hY]
  change (ξ : k) • ((ξ : k) • (β_ X Y).hom) = (ξ : k) ^ 2 • (β_ X Y).hom
  rw [smul_smul, ← sq]

end Field

end TubaWenzl.ParityTwistSanity
