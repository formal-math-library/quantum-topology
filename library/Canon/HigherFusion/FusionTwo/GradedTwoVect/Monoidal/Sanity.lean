import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Tests for twisted graded 2-vector spaces

Degrees multiply in order, inverse degrees give the unit degree, the pentagonator on lines is
multiplication by the cochain, and only cocycles give the associahedron axiom.
-/

namespace HigherFusion.GradedTwoVectMonoidalSanity

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Prod

universe u v

open GradedTwoVect
open scoped Classical

variable {k : Type u} [Field k] {G : Type v} [Group G]

/-- `Vect` in degree `g`. -/
noncomputable def line (k : Type u) {G : Type v} (g : G) : GradedTwoVect k G := ⟨Unit, fun _ => g⟩

/-- Degrees multiply in order. -/
theorem deg_tensorObj_line (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω) (g h : G)
    (x : ((monoidal ω hω).tensorObj (line k g) (line k h)).ι) :
    ((monoidal ω hω).tensorObj (line k g) (line k h)).deg x = g * h :=
  rfl

/-- The unit is one summand of degree `1`, and so is `Vect_g ⊗ Vect_{g⁻¹}`. -/
theorem deg_unit_and_inverse (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω) (g : G) :
    (∀ x, (monoidal ω hω).tensorUnit.unit.deg x = 1) ∧
      ∀ x, ((monoidal ω hω).tensorObj (line k g) (line k g⁻¹)).deg x = 1 :=
  ⟨fun _ => rfl, fun _ => mul_inv_cancel g⟩

/-- The pentagonator on lines is multiplication by the cochain at their degrees. -/
theorem pentagonator_line (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω) (a b c d : G)
    (p : (pentagonSource (line k a) (line k b) (line k c) (line k d)).basis)
    (q : (pentagonTarget (line k a) (line k b) (line k c) (line k d)).basis) :
    ((monoidal ω hω).pentagonator.app (line k a) (line k b) (line k c) (line k d)).hom.mat p q =
      ω ![a, b, c, d] := by
  have hq : pentagonEquiv (line k a) (line k b) (line k c) (line k d) p = q := by
    obtain ⟨⟨x, y⟩, hq⟩ := q
    exact Meet.ext (Subsingleton.elim (α := ((Unit × Unit) × Unit) × Unit) _ _)
      (Subsingleton.elim (α := (Unit × Unit) × (Unit × Unit)) _ _)
  subst hq
  exact monoHom_mat_apply (pentagonEquiv (line k a) (line k b) (line k c) (line k d))
    (fun p => (ω (quadDeg (line k a) (line k b) (line k c) (line k d) p.fst) : k))
    (pentagonEquiv_src _ _ _ _) (pentagonEquiv_tgt _ _ _ _) p

omit [Group G] in
/-- Monomial matrices into a functor with one basis vector at each summand have equal
coefficients if they are equal. -/
theorem coeff_eq {X Y : GradedTwoVect k G} {f g : X ⟶ Y} {e e' : f.basis ≃ g.basis}
    {c c' : f.basis → k} {hs ht hs' ht'} (h : monoHom e c hs ht = monoHom e' c' hs' ht')
    (hg : Function.Injective g.src) (b : f.basis) : c b = c' b := by
  have h₁ := congrArg (fun t => t.mat b (e b)) h
  simp only [monoHom_mat_apply] at h₁
  rw [h₁, hg ((hs b).trans (hs' b).symm), monoHom_mat_apply]

omit [Field k] [Group G] in
/-- A composite of functors with a vector at every summand has one at every summand. -/
theorem surjective_src_comp {X Y Z : GradedTwoVect k G} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Function.Surjective f.src) (hg : Function.Surjective g.src) :
    Function.Surjective (f ≫ g).src := fun x => by
  obtain ⟨b, rfl⟩ := hf x
  obtain ⟨c, hc⟩ := hg (f.tgt b)
  exact ⟨Meet.mk b c hc.symm, rfl⟩

/-- The associahedron axiom holds for the pentagonator of a cochain only if the cochain satisfies
the cocycle equation. -/
theorem cocycle_of_associahedron (ω : (Fin 4 → G) → kˣ) (h : (pentagonator ω).Associahedron)
    (a b c d e : G) :
    ω ![a, b, c, d] * ω ![a, b, c * d, e] * ω ![a * b, c, d, e] =
      ω ![b, c, d, e] * ω ![a, b * c, d, e] * ω ![a, b, c, d * e] := by
  have h₁ := h (line k a) (line k b) (line k c) (line k d) (line k e)
  simp only [TensorAssociator.tensorIso3, bicategoricalComp, BicategoricalCoherence.iso,
    pentagonator, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorHomIso_hom, tensorIdIso_eq, tensorator_eq, assocNat_eq, monoIso_hom,
    monoIso_inv, associator_eq, leftUnitor_eq, id_eq_monoHom,
    whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp] at h₁
  let x : (((Unit × Unit) × Unit) × Unit) × Unit := (((((), ()), ()), ()), ())
  have h₂ := coeff_eq h₁ (injective_src_comp (injective_src_comp Function.injective_id
    Function.injective_id) Function.injective_id)
    (Classical.choose (surjective_src_comp
      (surjective_src_comp Function.surjective_id (surjective_src_comp Function.surjective_id
        Function.surjective_id))
      (surjective_src_comp Function.surjective_id (surjective_src_comp Function.surjective_id
        Function.surjective_id)) x))
  simp only [Units.val_one, inv_one, one_mul, mul_one] at h₂
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc]
  exact h₂

/-- The associahedron axiom of the pentagonator of a cochain is the cocycle equation. -/
theorem associahedron_iff_cocycle (ω : (Fin 4 → G) → kˣ) :
    (pentagonator ω).Associahedron ↔ ∀ a b c d e : G,
      ω ![a, b, c, d] * ω ![a, b, c * d, e] * ω ![a * b, c, d, e] =
        ω ![b, c, d, e] * ω ![a, b * c, d, e] * ω ![a, b, c, d * e] :=
  ⟨cocycle_of_associahedron ω, pentagonator_associahedron ω⟩

/-- The group of order 3. -/
abbrev C₃ := Multiplicative (ZMod 3)

/-- A normalised cochain on the group of order 3, `-1` at one quadruple alone. -/
noncomputable def spike (g : Fin 4 → C₃) : ℚˣ :=
  if ∀ i, g i = Multiplicative.ofAdd 1 then -1 else 1

/-- A non-example: the pentagonator of a normalised cochain that is no cocycle fails the
associahedron axiom. -/
theorem not_associahedron_spike : ¬ (pentagonator spike).Associahedron := by
  intro h
  have h' := cocycle_of_associahedron spike h (.ofAdd 1) (.ofAdd 1) (.ofAdd 1) (.ofAdd 1) (.ofAdd 2)
  have e : ∀ g : Fin 4 → C₃, (∃ i, g i ≠ Multiplicative.ofAdd 1) → spike g = 1 :=
    fun g ⟨i, hi⟩ => if_neg fun hg => hi (hg i)
  rw [show spike ![.ofAdd 1, .ofAdd 1, .ofAdd 1, .ofAdd 1] = -1 from if_pos (by decide),
    e _ ⟨2, by decide⟩, e _ ⟨0, by decide⟩, e _ ⟨3, by decide⟩, e _ ⟨1, by decide⟩,
    e _ ⟨3, by decide⟩] at h'
  simp [Units.ext_iff] at h'
  norm_num at h'

/-- The trivial cochain gives back the untwisted 2-category: its pentagonator relabels bases. -/
theorem pentagonator_one (A B C D : GradedTwoVect k G) :
    (pentagonator (fun _ : Fin 4 → G => (1 : kˣ))).app A B C D =
      relabel (pentagonEquiv A B C D) (pentagonEquiv_src A B C D) (pentagonEquiv_tgt A B C D) :=
  rfl

/-- The product of two sums of two lines has four summands, all of the product degree, and the
product of two functors on lines has as many basis vectors as pairs of them. -/
theorem tensor_card (g h : G) (f : line k g ⟶ line k g) (f' : line k h ⟶ line k h) :
    Fintype.card ((tensor k G).obj (⟨Bool, fun _ => g⟩, ⟨Bool, fun _ => h⟩)).ι = 4 ∧
      (∀ x, ((tensor k G).obj (line k g, line k h)).deg x = g * h) ∧
        Fintype.card ((tensor k G).map (f ×ₘ f')).basis =
          Fintype.card f.basis * Fintype.card f'.basis := by
  refine ⟨?_, fun _ => rfl, ?_⟩
  · exact (Fintype.card_congr (Equiv.refl (Bool × Bool))).trans rfl
  · exact (Fintype.card_congr (Equiv.refl (f.basis × f'.basis))).trans (Fintype.card_prod _ _)

/-- The tensor product multiplies scalars on lines. -/
theorem tensor_map₂_scalar (g h : G) (a b : k) :
    (tensor k G).map₂ (f := 𝟙 (line k g) ×ₘ 𝟙 (line k h)) (g := 𝟙 (line k g) ×ₘ 𝟙 (line k h))
        ((a • 𝟙 (𝟙 (line k g))) ×ₘ (b • 𝟙 (𝟙 (line k h)))) =
      (a * b) • (tensor k G).map₂ (𝟙 (𝟙 (line k g) ×ₘ 𝟙 (line k h))) := by
  ext p q
  change (a • 𝟙 (𝟙 (line k g)) : _ ⟶ _).mat p.1 q.1 * (b • 𝟙 (𝟙 (line k h)) : _ ⟶ _).mat p.2 q.2 =
    a * b * (Hom₂.mat (𝟙 (𝟙 (line k g))) p.1 q.1 * Hom₂.mat (𝟙 (𝟙 (line k h))) p.2 q.2)
  simp only [smul_mat]
  ring

/-- The group of order 2. -/
abbrev C₂ := Multiplicative (ZMod 2)

/-- The sign cochain with values in the rationals. -/
noncomputable def sign (g : Fin 4 → C₂) : ℚˣ := if ∀ i, g i ≠ 1 then -1 else 1

/-- The sign cochain gives a monoidal 2-category whose pentagonator is `-1` on four lines of
non-trivial degree. -/
theorem exists_pentagonator_eq_neg_one :
    ∃ hω : IsNormalizedCocycle sign, ∀ p q,
      ((monoidal sign hω).pentagonator.app (line ℚ (Multiplicative.ofAdd 1 : C₂))
        (line ℚ (.ofAdd 1)) (line ℚ (.ofAdd 1)) (line ℚ (.ofAdd 1))).hom.mat p q = -1 := by
  have hsign : IsNormalizedCocycle sign := by
    refine ⟨fun g => ?_, fun g ⟨i, hi⟩ => if_neg fun h => h i hi⟩
    let φ : ℤˣ →* ℚˣ := Units.map ((Int.castRingHom ℚ) : ℤ →* ℚ)
    let ε : (Fin 4 → C₂) → ℤˣ := fun g => if ∀ i, g i ≠ 1 then -1 else 1
    have hε : ∀ g, groupCohomology.mulCoboundaryOf (1 : C₂ →* MulAut ℤˣ) ε g = 1 := by
      unfold groupCohomology.mulCoboundaryOf
      decide +kernel
    have hφ : ∀ g, sign g = φ (ε g) := fun g => by
      simp only [sign, ε]
      split_ifs <;> simp [φ]
    have h := congrArg φ (hε g)
    simp only [groupCohomology.mulCoboundaryOf, MonoidHom.one_apply, MulAut.one_apply, map_mul,
      map_prod, map_zpow, map_one] at h ⊢
    simpa only [hφ] using h
  refine ⟨hsign, fun p q => ?_⟩
  refine (pentagonator_line sign hsign _ _ _ _ p q).trans ?_
  have h : ∀ i, ![(Multiplicative.ofAdd 1 : C₂), .ofAdd 1, .ofAdd 1, .ofAdd 1] i ≠ 1 := by decide
  simp [sign, if_pos h]

/-- The source's setting: over `ℂ` and for a finite group it is a fusion 2-category. -/
theorem isFusion_complex {H : Type v} [Group H] [Finite H] (ω : (Fin 4 → H) → ℂˣ)
    (hω : IsNormalizedCocycle ω) : IsFusionTwoCategory ℂ (monoidal ω hω) :=
  isFusionTwoCategory _ hω

/-- The grading is by a group: an endomorphism of the unit with one basis vector is the identity,
so the fusion category of endomorphisms of the unit is `Vect`. -/
theorem nonempty_iso_id_unit (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω)
    (f : (monoidal ω hω).tensorUnit.unit ⟶ (monoidal ω hω).tensorUnit.unit)
    (hf : Function.Bijective f.src) : Nonempty (f ≅ 𝟙 _) := by
  have hs : Subsingleton (unitObj k G).ι := inferInstanceAs (Subsingleton Unit)
  exact ⟨relabel (f := f) (g := 𝟙 (unitObj k G)) (Equiv.ofBijective f.src hf) (fun _ => rfl)
    fun _ => hs.elim _ _⟩

end HigherFusion.GradedTwoVectMonoidalSanity
