import Canon.AlgebraicTopology.Spectrum.Equivariant.Pin2
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

noncomputable section

namespace Pin2Widening.FurutaMahowald

open CategoryTheory MonoidalCategory Quaternion

/-- A Pin(2)-intertwiner as a morphism of `FDRep`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered (RO(Pin(2))).
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
def fdRepHom {A B : Type} [AddCommGroup A] [Module ℝ A] [Module.Finite ℝ A] [AddCommGroup B]
    [Module ℝ B] [Module.Finite ℝ B] {ρA : Representation ℝ pin2 A}
    {ρB : Representation ℝ pin2 B} (f : A →ₗ[ℝ] B) (hf : ∀ g x, f (ρA g x) = ρB g (f x)) :
    FDRep.of ρA ⟶ FDRep.of ρB where
  hom := FGModuleCat.ofHom f
  comm g := by
    ext x
    exact hf g x

/-- `[V ⊕ U] = [V] + [U]` in `RO(Pin(2))`, as `V × U` is a biproduct in `FDRep`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered (RO(Pin(2))).
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
theorem cls_prod (V U : Pin2Rep) : (V.prod U).cls = V.cls + U.cls := by
  let b : Limits.BinaryBicone (FDRep.of V.ρ) (FDRep.of U.ρ) :=
    { pt := FDRep.of (V.ρ.prod U.ρ)
      fst := fdRepHom (LinearMap.fst ℝ V.carrier U.carrier) fun _ _ => rfl
      snd := fdRepHom (LinearMap.snd ℝ V.carrier U.carrier) fun _ _ => rfl
      inl := fdRepHom (LinearMap.inl ℝ V.carrier U.carrier) fun g _ =>
        Prod.ext rfl (map_zero (U.ρ g)).symm
      inr := fdRepHom (LinearMap.inr ℝ V.carrier U.carrier) fun g _ =>
        Prod.ext (map_zero (V.ρ g)).symm rfl
      inl_fst := by ext x; rfl
      inl_snd := by ext x; rfl
      inr_fst := by ext x; rfl
      inr_snd := by ext x; rfl }
  have hb : b.IsBilimit := Limits.isBinaryBilimitOfTotal b (by
    ext x
    all_goals first | exact add_zero _ | exact zero_add _)
  apply Subtype.ext
  show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
  rw [← map_add, Ideal.Quotient.eq, ← sub_sub]
  exact Ideal.subset_span ⟨_, _, b, ⟨hb⟩, rfl⟩

/-- The trivial `RO(Pin(2))`-shift of a category: every shift functor is the identity.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered (RO(Pin(2))-grading).
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
abbrev unitShift (D : Type*) [Category D] : HasShift D (FDRep.realRepresentationRing pin2) :=
  hasShiftMk _ _
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _
      assoc_hom_app := fun _ _ _ _ => by simp
      zero_add_hom_app := fun _ _ => by simp
      add_zero_hom_app := fun _ _ => by simp }

/-- `ℚ`-modules; the trivial shift `unitShift` is made a local instance below.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered;
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
abbrev Q := ModuleCat.{0} ℚ

attribute [local instance] unitShift

/-- A stem of `Q` as an endomorphism of `𝟙 = ℚ`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered;
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
def toEnd (x : Pin2Stem Q) : 𝟙_ Q ⟶ 𝟙_ Q := x.2

/-- The product of stems of `Q` is composition.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered;
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
theorem toEnd_mul (x y : Pin2Stem Q) : toEnd (x * y) = toEnd x ≫ toEnd y := by
  obtain ⟨a, x⟩ := x
  obtain ⟨b, y⟩ := y
  change ShiftedHom.comp x y (neg_add_rev a b).symm = (x ≫ y : 𝟙_ Q ⟶ 𝟙_ Q)
  simp [ShiftedHom.comp, shiftFunctorAdd']
  rfl

/-- The unit stem of `Q` is the identity.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered;
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
theorem toEnd_one : toEnd 1 = 𝟙 _ := by
  change ShiftedHom.mk₀ (-0 : FDRep.realRepresentationRing pin2) neg_zero (𝟙 (𝟙_ Q)) = 𝟙 _
  simp [ShiftedHom.mk₀, shiftFunctorZero']
  rfl

/-- Stems of `Q` are equal when their degrees and endomorphisms are.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered;
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
theorem ext' {x y : Pin2Stem Q} (h1 : x.1 = y.1) (h2 : toEnd x = toEnd y) : x = y := by
  obtain ⟨a, x⟩ := x
  obtain ⟨b, y⟩ := y
  cases h1
  exact congrArg (Sigma.mk a) h2

/-- The instance `S`: `Σ^∞` into `Q` sending every map of representation spheres to the identity of
`ℚ` in its degree. It satisfies the laws of the interface; it is not the genuine `Σ^∞`.
See more: hopkins-lin-shi-xu-10-8, Definition 1.15, pdf p. 7 (the Euler classes of Theorem 1.14).
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
def unitS : Pin2SuspensionSpectrum Q where
  sigmaInfty _ := (𝟙 (𝟙_ Q) : 𝟙_ Q ⟶ 𝟙_ Q)
  sigmaInfty_homotopic _ _ _ _ := rfl
  sigmaInfty_id {V _} _ := ext' (sub_self V.cls) toEnd_one.symm
  sigmaInfty_comp {U V W _ _ _} _ _ _ _ _ _ _ :=
    ext' (sub_add_sub_cancel U.cls V.cls W.cls).symm
      (by rw [toEnd_mul]; exact (Category.comp_id _).symm)
  sigmaInfty_smash {V W} U {_ _} _ _ _ _ _ _ :=
    ext' ((congrArg₂ (· - ·) (cls_prod V U) (cls_prod W U)).trans
        (add_sub_add_right_eq_sub V.cls W.cls U.cls)) rfl

/-- The class `γ = 1` in degree `[H] - [0]`.
See more: hopkins-lin-shi-xu-10-8, Definition 1.15, pdf p. 7.
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
abbrev gammaOne : Pin2Stem Q :=
  ⟨Pin2Rep.quaternion.cls - Pin2Rep.zero.cls, (𝟙 (𝟙_ Q) : 𝟙_ Q ⟶ 𝟙_ Q)⟩

/-- The instance is not the one-point degenerate term: in degree `0` its stems `1` and `0` of
`ℚ` differ.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered;
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
theorem stem_one_ne_zero :
    (⟨0, (𝟙 (𝟙_ Q) : 𝟙_ Q ⟶ 𝟙_ Q)⟩ : Pin2Stem Q) ≠ ⟨0, (0 : 𝟙_ Q ⟶ 𝟙_ Q)⟩ := by
  intro h
  have h2 := congrArg (fun f : 𝟙_ Q ⟶ 𝟙_ Q => f.hom (1 : ℚ)) (congrArg toEnd h)
  change (1 : ℚ) = 0 at h2
  exact one_ne_zero h2

/-- `a_H · γ = 1` for `a_H = Σ^∞ (S^0 ↪ S^H)` of `unitS` and `γ = gammaOne`.
See more: hopkins-lin-shi-xu-10-8, Definition 1.15, pdf p. 7;
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
theorem eulerH_mul_gammaOne :
    (GradedMonoid.mk _ (unitS.eulerClass Pin2Rep.quaternion) : Pin2Stem Q) * gammaOne = 1 := by
  refine ext' ((sub_add_sub_cancel _ _ _).trans (sub_self _))
    ((toEnd_mul _ _).trans (Eq.trans ?_ toEnd_one.symm))
  exact Category.id_comp _

/-- Fact (1): for the instance `S = unitS`, `γ = 1` in degree `[H] - [0]` is a Furuta–Mahowald
class of level `(1, 0)`: `γ ∘ a_H = a_R̃^0`.
See more: hopkins-lin-shi-xu-10-8, Definition 1.15, pdf p. 7.
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
theorem isFurutaMahowaldClassOf_unitS : IsFurutaMahowaldClassOf unitS 1 0 gammaOne :=
  ⟨le_rfl, (congrArg (· * gammaOne) (pow_one _)).trans
    (eulerH_mul_gammaOne.trans (pow_zero _).symm)⟩

/-- Fact (2), against the dropped assumption: the source's Theorem 1.16 (Furuta), stated for the
genuine `Σ^∞`, bounds the level of every Furuta–Mahowald class by `2 * p + 1 ≤ q`; this fails
for `unitS`: its class `gammaOne` has level `(1, 0)`, and `0 < 2 · 1 + 1`. So `unitS` is not the
genuine `Σ^∞`, which the source's definition assumes.
See more: hopkins-lin-shi-xu-10-8, Theorem 1.16 and Definition 1.15, pdf p. 7.
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
theorem not_furuta_bound_unitS :
    ¬ ∀ (p q : ℕ) (γ : Pin2Stem Q), IsFurutaMahowaldClassOf unitS p q γ → 2 * p + 1 ≤ q :=
  fun h => absurd (h 1 0 gammaOne isFurutaMahowaldClassOf_unitS) (by norm_num)

end Pin2Widening.FurutaMahowald
