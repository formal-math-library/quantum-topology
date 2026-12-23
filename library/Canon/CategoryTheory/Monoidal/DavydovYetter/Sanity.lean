import Canon.CategoryTheory.Monoidal.DavydovYetter
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory.DavydovYetterSanity

/-- The two-object codiscrete category on `Bool`, monoidal with every `X ⊗ Y = true`;
it is monoidally equivalent to the one-object category. -/
def codiscreteBoolMonoidal : MonoidalCategory (Codiscrete Bool) where
  tensorObj _ _ := ⟨true⟩
  whiskerLeft _ _ _ _ := ()
  whiskerRight _ _ := ()
  tensorUnit := ⟨true⟩
  associator _ _ _ := Codiscrete.iso _ _
  leftUnitor _ := Codiscrete.iso _ _
  rightUnitor _ := Codiscrete.iso _ _

attribute [local instance] codiscreteBoolMonoidal

/-- Every monoidal category is isomorphic to itself (identity equivalence).
Catalogue: qt-def-isomorphism-of-monoidal-categories. -/
theorem monoidalIsomorphism_refl (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Nonempty (MonoidalIsomorphism C C) :=
  ⟨{ toEquivalence := Equivalence.refl, isMonoidal := inferInstance,
     isIso := inferInstanceAs (𝟭 C).IsIso }⟩

/-- Non-instance: a two-object codiscrete monoidal category is monoidally equivalent to, but not
isomorphic to, the one-object category.
Catalogue: qt-def-isomorphism-of-monoidal-categories. -/
theorem isEmpty_monoidalIsomorphism_codiscrete :
    IsEmpty (MonoidalIsomorphism (Codiscrete Bool) (Discrete PUnit.{1})) :=
  ⟨fun e => absurd (congrArg Codiscrete.as
    ((Functor.bijective_obj e.toEquivalence.functor).1 (Discrete.ext (Subsingleton.elim _ _)) :
      (⟨true⟩ : Codiscrete Bool) = ⟨false⟩)) (by decide)⟩

/-- `Ad_𝟙` is isomorphic to the identity functor.
Catalogue: qt-con-conjugation-adjoint-action-by-an-invertible-object. -/
theorem conjugation_unit_iso (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Nonempty (conjugation (𝟙_ C) (𝟙_ C) ≅ 𝟭 C) :=
  ⟨NatIso.ofComponents (fun A => ρ_ _ ≪≫ λ_ A) fun f => by simp [conjugation]⟩

/-- Test, monoidal form: for the unit pairing `(𝟙, 𝟙)`, `Ad_𝟙 ≅ 𝟭` by a monoidal natural
isomorphism (the lax structure `conjugationμ`, `conjugationε` is carried to the identity's).
Catalogue: qt-con-conjugation-adjoint-action-by-an-invertible-object. -/
theorem conjugation_unit_monoidalIso (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    ∃ e : conjugation (𝟙_ C) (𝟙_ C) ≅ 𝟭 C, NatTrans.IsMonoidal e.hom :=
  ⟨NatIso.ofComponents (fun A => ρ_ _ ≪≫ λ_ A) fun f => by simp [conjugation],
    { unit := by
        show conjugationε (𝟙_ C) (𝟙_ C) ≫ (ρ_ _ ≪≫ λ_ _).hom = 𝟙 _
        rw [conjugationε, show η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv from rfl, Iso.trans_hom]
        monoidal
      tensor := fun A B => by
        show conjugationμ (𝟙_ C) (𝟙_ C) A B ≫ (ρ_ _ ≪≫ λ_ (A ⊗ B)).hom =
          ((ρ_ _ ≪≫ λ_ A).hom ⊗ₘ (ρ_ _ ≪≫ λ_ B).hom) ≫ 𝟙 _
        rw [conjugationμ, show ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom from rfl]
        simp only [Iso.trans_hom]
        monoidal }⟩

/-- The conjugating `3`-cycle `c = (0 1 2)` of `S₃`. -/
abbrev threeCycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- In `Discrete S₃`, `Ad_c` for the `3`-cycle `c = (0 1 2)` (with `Y = c⁻¹`) sends `(0 1)` to
`c (0 1) c⁻¹ = (1 2)`: `Ad_X(A) = X A X⁻¹`. Since `c ≠ c⁻¹`, the opposite order `c⁻¹ (0 1) c`,
which is `(0 2)`, is excluded.
Catalogue: qt-con-conjugation-adjoint-action-by-an-invertible-object. -/
theorem conjugation_perm :
    ((conjugation (Discrete.mk threeCycle) (Discrete.mk threeCycle⁻¹)).obj
      (Discrete.mk (Equiv.swap 0 1))).as = Equiv.swap 1 2 := by
  show threeCycle * Equiv.swap 0 1 * threeCycle⁻¹ = Equiv.swap 1 2
  decide

section DY

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] (k : Type w) [CommRing k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- `δ⁰` vanishes on scalar `0`-cochains `c • id_𝟙` (`End 𝟙 = k`).
Catalogue: qt-def-tangent-complex. -/
theorem davydovYetterDifferential_zero_scalar (c : k) :
    davydovYetterDifferential C k 0 (fun _ => c • 𝟙 _) = 0 := by
  funext X
  simp [davydovYetterDifferential, consFace, snocFace, Linear.homCongr_apply,
    Functor.mapLinearMap]
  erw [Functor.mapAddHom_apply, Functor.mapAddHom_apply]
  simp

/-- Convention: `δ⁰ g = f₀ g - f₁ g` with `f₀ g = ρ⁻¹ (X ◁ g) ρ` (the identity on the LEFT,
EGNO's face order) and `f₁ g = λ⁻¹ (g ▷ X) λ`. The swapped end faces give `-δ⁰`.
Catalogue: qt-def-tangent-complex. -/
theorem davydovYetterDifferential_zero_apply (g : DavydovYetterFamily C 0) (X : Fin 1 → C) :
    davydovYetterDifferential C k 0 g X =
      (ρ_ (X 0)).inv ≫ X 0 ◁ g (fun i => X i.succ) ≫ (ρ_ (X 0)).hom -
        (λ_ (X 0)).inv ≫ g (fun i => X i.castSucc) ▷ X 0 ≫ (λ_ (X 0)).hom := by
  simp [davydovYetterDifferential, consFace, snocFace, Linear.homCongr_apply,
    Functor.mapLinearMap]
  erw [Functor.mapAddHom_apply, Functor.mapAddHom_apply]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Merge position: the face `f₁` of `δ²` (`mergeFace 1 0`) fuses the entries `X₁`, `X₂` and
conjugates by the associator, `g ↦ α⁻¹ g_{X₁X₂, X₃} α`.
Catalogue: qt-def-tangent-complex. -/
theorem mergeFace_one_zero_apply (g : DavydovYetterFamily C 2) (X : Fin 3 → C) :
    mergeFace C k 1 0 g X =
      (α_ (X 0) (X 1) (X 2)).inv ≫ g (Fin.cons (X 0 ⊗ X 1) fun _ => X 2) ≫
        (α_ (X 0) (X 1) (X 2)).hom := by
  simp only [mergeFace, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_coe, Linear.homCongr_apply, mergeIso]
  erw [Iso.symm_inv, Iso.symm_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  have e : mergeTuple C 1 0 X = Fin.cons (X 0 ⊗ X 1) fun _ => X 2 :=
    funext fun i => by fin_cases i <;> rfl
  have e2 : g (mergeTuple C 1 0 X) = g (Fin.cons (X 0 ⊗ X 1) fun _ => X 2) :=
    eq_of_heq (congr_arg_heq g e)
  rw [e2]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Merge position: the face `f₂` of `δ²` (`mergeFace 1 1`) fuses the entries `X₂`, `X₃`,
`g ↦ g_{X₁, X₂X₃}` (no associator is needed on `X₁ ⊗ (X₂ ⊗ X₃)`).
Catalogue: qt-def-tangent-complex. -/
theorem mergeFace_one_one_apply (g : DavydovYetterFamily C 2) (X : Fin 3 → C) :
    mergeFace C k 1 1 g X = g (Fin.cons (X 0) fun _ => X 1 ⊗ X 2) := by
  simp only [mergeFace, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_coe, Linear.homCongr_apply, mergeIso]
  erw [Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.refl_hom,
    Iso.refl_inv, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  exact eq_of_heq (congr_arg_heq g (funext fun i => by fin_cases i <;> rfl))

/-- Degenerate: every `0`-cochain (endomorphism of the empty tuple) is natural.
Catalogue: qt-def-tangent-complex. -/
theorem davydovYetterCochains_zero : davydovYetterCochains C k 0 = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  intro X Y f
  obtain rfl : X = Y := funext fun i => i.elim0
  obtain rfl : f = 𝟙 X := funext fun i => i.elim0
  simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Naturality: a `1`-cochain is exactly a natural endomorphism of the identity functor
(`C¹ = End(id_C)`, EGNO); a non-natural family of endomorphisms is excluded.
Catalogue: qt-def-tangent-complex. -/
theorem mem_davydovYetterCochains_one_iff (g : DavydovYetterFamily C 1) :
    g ∈ davydovYetterCochains C k 1 ↔
      ∀ ⦃A B : C⦄ (f : A ⟶ B), g (fun _ => A) ≫ f = f ≫ g (fun _ => B) := by
  refine ⟨fun hg A B f => hg (X := fun _ => A) (X' := fun _ => B) fun _ => f,
    fun h X X' f => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ A, X = fun _ => A := ⟨X 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨B, rfl⟩ : ∃ B, X' = fun _ => B := ⟨X' 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  exact h (f 0)

/-- The scalar `0`-cochain `c • id_𝟙`. -/
abbrev scalarCochain (c : k) : DavydovYetterFamily C 0 := fun _ => c • 𝟙 _

/-- The identity `n`-cochain. -/
abbrev oneCochain (n : ℕ) : DavydovYetterFamily C n := fun _ => 𝟙 _

/-- The face `f₀` sends the identity family to the identity family. -/
theorem consFace_one (n : ℕ) :
    consFace C k n (oneCochain C n) = oneCochain C (n + 1) := by
  funext X
  simp [consFace, Linear.homCongr_apply, Functor.mapLinearMap]
  erw [Functor.mapAddHom_apply]
  simp

/-- The face `fₙ₊₁` sends the identity family to the identity family. -/
theorem snocFace_one (n : ℕ) :
    snocFace C k n (oneCochain C n) = oneCochain C (n + 1) := by
  funext X
  simp [snocFace, Linear.homCongr_apply, Functor.mapLinearMap]
  erw [Functor.mapAddHom_apply]
  simp

/-- A merge face sends the identity family to the identity family. -/
theorem mergeFace_one (n i : ℕ) :
    mergeFace C k n i (oneCochain C (n + 1)) = oneCochain C (n + 2) := by
  funext X
  simp [mergeFace, Linear.homCongr_apply]

/-- The identity family is natural. -/
theorem one_mem_davydovYetterCochains (n : ℕ) :
    oneCochain C n ∈ davydovYetterCochains C k n :=
  fun _ _ f => by simp

/-- Scalar `0`-cochains are `0`-cocycles (the easy half of `H⁰ = k`).
Catalogue: qt-con-davydov-yetter-cohomology. -/
theorem scalar_mem_davydovYetterCocycles (c : k) :
    scalarCochain C k c ∈ davydovYetterCocycles C k 0 :=
  Submodule.mem_inf.2 ⟨davydovYetterDifferential_zero_scalar C k c,
    (davydovYetterCochains_zero C k).symm ▸ Submodule.mem_top⟩

/-- Non-degeneracy: when `End 𝟙` is nontrivial the class of the unit `0`-cocycle `1 • id_𝟙` in
`H⁰` is nonzero (there are no `0`-coboundaries).
Catalogue: qt-con-davydov-yetter-cohomology. -/
theorem unit_class_ne_zero [Nontrivial (𝟙_ C ⟶ 𝟙_ C)] :
    (Submodule.Quotient.mk ⟨scalarCochain C k 1, scalar_mem_davydovYetterCocycles C k 1⟩ :
      davydovYetterCocycles C k 0 ⧸
        (davydovYetterCoboundaries C k 0).comap (davydovYetterCocycles C k 0).subtype) ≠ 0 := by
  intro h
  have h0 := (Submodule.Quotient.mk_eq_zero _).1 h
  rw [Submodule.mem_comap, show davydovYetterCoboundaries C k 0 = ⊥ from rfl,
    Submodule.mem_bot] at h0
  have h1 := congrFun h0 (Fin.elim0 : Fin 0 → C)
  obtain ⟨a, b, hab⟩ := exists_pair_ne (𝟙_ C ⟶ 𝟙_ C)
  have h1' : (1 : k) • 𝟙 (𝟙_ C) = 0 := h1
  rw [one_smul] at h1'
  exact hab (by rw [← Category.comp_id a, ← Category.comp_id b, h1', Limits.comp_zero,
    Limits.comp_zero])

/-- Degenerate: `H⁰ = Z⁰` (no `0`-coboundaries).
Catalogue: qt-con-davydov-yetter-cohomology. -/
theorem davydovYetterCohomology_zero_equiv :
    Nonempty ((davydovYetterCocycles C k 0 ⧸
      (davydovYetterCoboundaries C k 0).comap (davydovYetterCocycles C k 0).subtype) ≃
        davydovYetterCocycles C k 0) :=
  ⟨(Submodule.quotEquivOfEqBot _ (by
    rw [show davydovYetterCoboundaries C k 0 = ⊥ from rfl, Submodule.comap_bot,
      Submodule.ker_subtype])).toEquiv⟩

/-- The identity `2`-cochain is a `2`-cocycle and a coboundary, `id = δ¹ id` (`1 - 1 + 1`), so its
class in `H²` vanishes although the cocycle itself is not zero in general.
Catalogue: qt-con-davydov-yetter-cohomology. -/
theorem one_class_eq_zero_two :
    ∃ h : oneCochain C 2 ∈ davydovYetterCocycles C k 2,
      (Submodule.Quotient.mk ⟨_, h⟩ : davydovYetterCocycles C k 2 ⧸
        (davydovYetterCoboundaries C k 2).comap (davydovYetterCocycles C k 2).subtype) = 0 := by
  have hδ1 : davydovYetterDifferential C k 1 (oneCochain C 1) = oneCochain C 2 := by
    simp only [davydovYetterDifferential, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, consFace_one, snocFace_one, mergeFace_one]
    funext X
    simp
  have hδ2 : davydovYetterDifferential C k 2 (oneCochain C 2) = 0 := by
    simp only [davydovYetterDifferential, LinearMap.add_apply, LinearMap.smul_apply,
      consFace_one, snocFace_one, mergeFace_one, Finset.sum_range_succ, Finset.sum_range_zero]
    funext X
    simp [pow_succ]
  refine ⟨Submodule.mem_inf.2 ⟨hδ2, one_mem_davydovYetterCochains C k 2⟩, ?_⟩
  exact (Submodule.Quotient.mk_eq_zero _).2
    ⟨oneCochain C 1, one_mem_davydovYetterCochains C k 1, hδ1⟩

end DY

section Fusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  (F : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)) (αm : ∀ X : C, X ⟶ X ⊗ 𝟙_ C)
  (βm : ∀ X : C, X ⟶ 𝟙_ C ⊗ X)

omit [Linear ℂ C] in
/-- Non-instance: rescaling the associator, `f = F = α`, is permissible only if every pentagon
composite vanishes (it would need `3 P = 2 P`).
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
theorem associator_rescaling_permissible_imp [MonoidalPreadditive C]
    (h : InfinitesimalDeformation.IsPermissible (fun x y z => α_ x y z) αm βm
      ⟨(associatorNatIso C).hom, 0, 0⟩)
    (x y z w : C) (u : SimpleClass C) (ψ : u.1.out ⟶ ((x ⊗ y) ⊗ z) ⊗ w) :
    ψ ≫ (α_ x y z).hom ▷ w ≫ (α_ x (y ⊗ z) w).hom ≫ x ◁ (α_ y z w).hom = 0 := by
  have hp := h.pentagon x y z w u ψ
  simp only [InfinitesimalDeformation.f, associatorNatIso_hom_app, Preadditive.comp_add] at hp
  rw [← pentagon] at hp
  simpa using hp

/-- The zero deformation. -/
abbrev zeroDeformation : InfinitesimalDeformation (C := C) := ⟨0, 0, 0⟩

omit [Linear ℂ C] in
/-- The components of the zero deformation. -/
theorem zeroDeformation_f (x y z : C) :
    (zeroDeformation (C := C)).f x y z = (0 : (x ⊗ y) ⊗ z ⟶ x ⊗ (y ⊗ z)) := rfl

omit [Linear ℂ C] in
/-- The components of the zero deformation. -/
theorem zeroDeformation_a (x : C) : (zeroDeformation (C := C)).a x = (0 : x ⟶ x ⊗ 𝟙_ C) := rfl

omit [Linear ℂ C] in
/-- The components of the zero deformation. -/
theorem zeroDeformation_b (x : C) : (zeroDeformation (C := C)).b x = (0 : x ⟶ 𝟙_ C ⊗ x) := rfl

omit [Linear ℂ C] in
/-- Degenerate: the zero deformation is permissible for any moves.
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
theorem zeroDeformation_isPermissible [MonoidalPreadditive C] :
    InfinitesimalDeformation.IsPermissible F αm βm zeroDeformation := by
  constructor <;> intros <;> simp [zeroDeformation_f, zeroDeformation_a, zeroDeformation_b]

/-- Degenerate: the zero deformation is trivial (`g = 0`, `c = 0`).
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
theorem zeroDeformation_isTrivial [MonoidalPreadditive C] :
    InfinitesimalDeformation.IsTrivial F αm βm zeroDeformation :=
  ⟨0, 0, fun _ _ _ => by simp [zeroDeformation_f, gaugeComponent],
    fun _ => by simp [zeroDeformation_a, gaugeComponent],
    fun _ => by simp [zeroDeformation_b, gaugeComponent]⟩

section EndDeformation

variable [MonoidalPreadditive C]

/-- The component `h_X : X ⟶ X` of a natural endomorphism of `𝟭 C`. -/
abbrev hc (h : 𝟭 C ⟶ 𝟭 C) (X : C) : X ⟶ X := h.app X

/-- Naturality of `h`. -/
@[reassoc]
theorem hc_nat (h : 𝟭 C ⟶ 𝟭 C) {X Y : C} (f : X ⟶ Y) : hc h X ≫ f = f ≫ hc h Y :=
  (h.naturality f).symm

/-- Whiskering is additive. -/
theorem wl_sub (X : C) {Y Z : C} (f g : Y ⟶ Z) : X ◁ (f - g) = X ◁ f - X ◁ g := by
  rw [eq_sub_iff_add_eq, ← MonoidalPreadditive.whiskerLeft_add, sub_add_cancel]

/-- Whiskering is additive. -/
theorem sub_wr {Y Z : C} (f g : Y ⟶ Z) (X : C) : (f - g) ▷ X = f ▷ X - g ▷ X := by
  rw [eq_sub_iff_add_eq, ← MonoidalPreadditive.add_whiskerRight, sub_add_cancel]

/-- The trivial deformation of the standard moves `(α, ρ⁻¹, λ⁻¹)` generated by a natural
endomorphism `h` of `𝟭 C` (the gauge direction `g_{xy} = h_{x ⊗ y}`, `c = 0`):
`f = α (x ◁ h_{yz}) - (h_{xy} ▷ z) α`, `a = h ρ⁻¹`, `b = h λ⁻¹`. -/
def endDeformation (h : 𝟭 C ⟶ 𝟭 C) : InfinitesimalDeformation (C := C) where
  assoc :=
    { app := fun p => (α_ p.1 p.2.1 p.2.2).hom ≫ p.1 ◁ hc h (p.2.1 ⊗ p.2.2) -
        hc h (p.1 ⊗ p.2.1) ▷ p.2.2 ≫ (α_ p.1 p.2.1 p.2.2).hom
      naturality := by
        rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨f₁, f₂, f₃⟩
        dsimp
        simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
        have key : ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ hc h (x' ⊗ y') ▷ z' =
            hc h (x ⊗ y) ▷ z ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) := by
          rw [tensorHom_def' (f₁ ⊗ₘ f₂) f₃, Category.assoc, ← comp_whiskerRight, ← hc_nat,
            comp_whiskerRight, whisker_exchange_assoc]
        congr 1
        · rw [associator_naturality_assoc, tensorHom_def' f₁, Category.assoc]
          dsimp only
          rw [← whisker_exchange, ← whiskerLeft_comp_assoc, ← hc_nat, whiskerLeft_comp_assoc]
        · rw [← associator_naturality, reassoc_of% key] }
  rightUnit := h ≫ (rightUnitorNatIso C).inv
  leftUnit := h ≫ (leftUnitorNatIso C).inv

/-- A component of `endDeformation`. -/
theorem endDeformation_f (h : 𝟭 C ⟶ 𝟭 C) (x y z : C) :
    (endDeformation h).f x y z =
      (α_ x y z).hom ≫ x ◁ hc h (y ⊗ z) - hc h (x ⊗ y) ▷ z ≫ (α_ x y z).hom := rfl

/-- A component of `endDeformation`. -/
theorem endDeformation_a (h : 𝟭 C ⟶ 𝟭 C) (x : C) :
    (endDeformation h).a x = hc h x ≫ (ρ_ x).inv := rfl

/-- A component of `endDeformation`. -/
theorem endDeformation_b (h : 𝟭 C ⟶ 𝟭 C) (x : C) :
    (endDeformation h).b x = hc h x ≫ (λ_ x).inv := rfl

/-- For every natural endomorphism `h` of `𝟭 C`, the deformation `endDeformation h` of the
standard moves `(α, ρ⁻¹, λ⁻¹)` is permissible: the linearised pentagon and the three linearised
triangles (including the `-F⁻¹ f F⁻¹` term of the right triangle) hold. On a category with
non-scalar `h` (e.g. the grading of `Vec_{ℤ/2}`) its `F`-direction is nonzero.
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
theorem endDeformation_isPermissible (h : 𝟭 C ⟶ 𝟭 C) :
    (endDeformation h).IsPermissible (fun x y z => α_ x y z) (fun x => (ρ_ x).inv)
      (fun x => (λ_ x).inv) where
  pentagon x y z w u ψ := by
    congr 1
    simp only [endDeformation_f, sub_wr, wl_sub, Preadditive.sub_comp, Preadditive.comp_sub,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    have i : (α_ x y z).hom ▷ w ≫ (x ◁ hc h (y ⊗ z)) ▷ w ≫ (α_ x (y ⊗ z) w).hom ≫
        x ◁ (α_ y z w).hom = (α_ x y z).hom ▷ w ≫ (α_ x (y ⊗ z) w).hom ≫
          x ◁ hc h (y ⊗ z) ▷ w ≫ x ◁ (α_ y z w).hom := by
      rw [associator_naturality_middle_assoc]
    have ii : (α_ x y z).hom ▷ w ≫ (α_ x (y ⊗ z) w).hom ≫ x ◁ hc h ((y ⊗ z) ⊗ w) ≫
        x ◁ (α_ y z w).hom = (α_ (x ⊗ y) z w).hom ≫ (α_ x y (z ⊗ w)).hom ≫
          x ◁ hc h (y ⊗ z ⊗ w) := by
      rw [← whiskerLeft_comp, hc_nat, whiskerLeft_comp, ← pentagon_assoc]
    have iii : (α_ x y z).hom ▷ w ≫ (α_ x (y ⊗ z) w).hom ≫ x ◁ (α_ y z w).hom ≫
        x ◁ y ◁ hc h (z ⊗ w) = (α_ (x ⊗ y) z w).hom ≫ (x ⊗ y) ◁ hc h (z ⊗ w) ≫
          (α_ x y (z ⊗ w)).hom := by
      rw [pentagon_assoc, associator_naturality_right]
    have iv : (α_ x y z).hom ▷ w ≫ hc h (x ⊗ y ⊗ z) ▷ w ≫ (α_ x (y ⊗ z) w).hom ≫
        x ◁ (α_ y z w).hom = hc h ((x ⊗ y) ⊗ z) ▷ w ≫ (α_ (x ⊗ y) z w).hom ≫
          (α_ x y (z ⊗ w)).hom := by
      rw [← comp_whiskerRight_assoc, ← hc_nat, comp_whiskerRight_assoc, pentagon]
    have v : (hc h (x ⊗ y) ▷ z) ▷ w ≫ (α_ x y z).hom ▷ w ≫ (α_ x (y ⊗ z) w).hom ≫
        x ◁ (α_ y z w).hom = (α_ (x ⊗ y) z w).hom ≫ hc h (x ⊗ y) ▷ (z ⊗ w) ≫
          (α_ x y (z ⊗ w)).hom := by
      rw [pentagon, associator_naturality_left_assoc]
    rw [i, ii, iii, iv, v]
    abel
  middle x w u ψ := by
    congr 1
    simp only [endDeformation_f, endDeformation_a, endDeformation_b, wl_sub,
      Preadditive.comp_sub, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    have e1 : (ρ_ x).inv ▷ w ≫ hc h (x ⊗ 𝟙_ C) ▷ w = hc h x ▷ w ≫ (ρ_ x).inv ▷ w := by
      rw [← comp_whiskerRight, ← hc_nat, comp_whiskerRight]
    rw [reassoc_of% e1, triangle_assoc_comp_right_inv_assoc, ← whiskerLeft_comp, ← hc_nat,
      whiskerLeft_comp]
    abel
  left x w u ψ := by
    have e1 : (λ_ x).inv ▷ w ≫ hc h (𝟙_ C ⊗ x) ▷ w = hc h x ▷ w ≫ (λ_ x).inv ▷ w := by
      rw [← comp_whiskerRight, ← hc_nat, comp_whiskerRight]
    have e2 : (λ_ x).inv ▷ w ≫ (α_ (𝟙_ C) x w).hom ≫ 𝟙_ C ◁ hc h (x ⊗ w) =
        hc h (x ⊗ w) ≫ (λ_ (x ⊗ w)).inv := by
      rw [← leftUnitor_tensor_inv_assoc, ← leftUnitor_inv_naturality]
    have e3 : hc h u.1.out ≫ (λ_ u.1.out).inv ≫ 𝟙_ C ◁ ψ =
        ψ ≫ hc h (x ⊗ w) ≫ (λ_ (x ⊗ w)).inv := by
      rw [← leftUnitor_inv_naturality, hc_nat_assoc]
    simp only [endDeformation_f, endDeformation_b, Preadditive.comp_sub, Preadditive.comp_add,
      comp_whiskerRight, Category.assoc]
    rw [reassoc_of% e1, e2, e3]
    abel
  right x w u ψ := by
    have e1 : x ◁ (ρ_ w).inv ≫ x ◁ hc h (w ⊗ 𝟙_ C) = x ◁ hc h w ≫ x ◁ (ρ_ w).inv := by
      rw [← whiskerLeft_comp, ← hc_nat, whiskerLeft_comp]
    have e2 : x ◁ (ρ_ w).inv ≫ (α_ x w (𝟙_ C)).inv ≫ hc h (x ⊗ w) ▷ 𝟙_ C =
        hc h (x ⊗ w) ≫ (ρ_ (x ⊗ w)).inv := by
      rw [← rightUnitor_tensor_inv_assoc, ← rightUnitor_inv_naturality]
    have e3 : hc h u.1.out ≫ (ρ_ u.1.out).inv ≫ ψ ▷ 𝟙_ C =
        ψ ≫ hc h (x ⊗ w) ≫ (ρ_ (x ⊗ w)).inv := by
      rw [← rightUnitor_inv_naturality, hc_nat_assoc]
    simp only [endDeformation_f, endDeformation_a, Preadditive.comp_sub, Preadditive.sub_comp,
      whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [reassoc_of% e1, e2, e3]
    abel

/-- For every natural endomorphism `h` of `𝟭 C`, `endDeformation h` is trivial for the standard
moves `(α, ρ⁻¹, λ⁻¹)`, with gauge direction `g_{xy} = h_{x ⊗ y}` and `c = 0`. With
`endDeformation_isPermissible` this pins the sign convention of `IsTrivial` against
`IsPermissible` on a non-zero family (the `F`-direction is nonzero for non-scalar `h`).
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
theorem endDeformation_isTrivial (h : 𝟭 C ⟶ 𝟭 C) :
    (endDeformation h).IsTrivial (fun x y z => α_ x y z) (fun x => (ρ_ x).inv)
      (fun x => (λ_ x).inv) := by
  refine ⟨Functor.whiskerLeft (tensor C) h, 0, fun x y z => ?_, fun x => ?_, fun x => ?_⟩
  · have e : (α_ x y z).hom ≫ h.app (x ⊗ (y ⊗ z)) = h.app ((x ⊗ y) ⊗ z) ≫ (α_ x y z).hom :=
      h.naturality (α_ x y z).hom
    simp only [endDeformation_f, gaugeComponent, Functor.whiskerLeft_app, hc,
      Preadditive.comp_add, Preadditive.add_comp, tensor_obj]
    rw [e]
    abel
  · simp only [endDeformation_a, gaugeComponent, Functor.whiskerLeft_app, hc, zero_smul,
      zero_add]
    exact (h.naturality _).symm
  · simp only [endDeformation_b, gaugeComponent, Functor.whiskerLeft_app, hc, zero_smul,
      zero_add]
    exact (h.naturality _).symm

end EndDeformation

variable [DaggerCategory C]

/-- Every fusion theory is gauge equivalent to itself (`Γ = id`, `γ = 1`).
Catalogue: qt-def-isomorphism-between-two-fusion-theories-gauge-equivalence. -/
theorem fusionGaugeEquivalence_refl : Nonempty (FusionGaugeEquivalence F αm βm F αm βm) :=
  ⟨{ Γ := Iso.refl _, γ := 1, unitary := fun _ _ => ⟨by simp [DaggerCategory.dagger_id],
       by simp [DaggerCategory.dagger_id]⟩, norm_γ := by simp,
     assoc := fun _ _ _ _ _ => by simp, rightUnit := fun _ => by simp,
     leftUnit := fun _ => by simp }⟩

/-- The overall phase: `(F, -α, -β)` is gauge equivalent to `(F, α, β)` with `Γ = id`,
`γ = -1`.
Catalogue: qt-def-isomorphism-between-two-fusion-theories-gauge-equivalence. -/
theorem fusionGaugeEquivalence_neg :
    Nonempty (FusionGaugeEquivalence F αm βm F (-αm ·) (-βm ·)) :=
  ⟨{ Γ := Iso.refl _, γ := -1, unitary := fun _ _ => ⟨by simp [DaggerCategory.dagger_id],
       by simp [DaggerCategory.dagger_id]⟩, norm_γ := by simp,
     assoc := fun _ _ _ _ _ => by simp, rightUnit := fun _ => by simp,
     leftUnit := fun _ => by simp }⟩

/-- Non-instance: a theory with a nonzero `α` is not gauge equivalent to one with `α' = 0`.
Catalogue: qt-def-isomorphism-between-two-fusion-theories-gauge-equivalence. -/
theorem isEmpty_fusionGaugeEquivalence_zero_alpha (x : C) (hx : αm x ≠ 0) :
    IsEmpty (FusionGaugeEquivalence F αm βm F (fun _ => 0) βm) :=
  ⟨fun G => hx (by simpa using G.rightUnit x)⟩

/-- The `Γ`-transform of the moves: `F' = Γ_{xy,z} (Γ_{xy} ▷ z) F (x ◁ Γ_{yz})⁻¹ Γ_{x,yz}⁻¹`,
`α' = α Γ_{x1}⁻¹`, `β' = β Γ_{1x}⁻¹` (Eq. (239) solved for `F'`). -/
def gaugeTransformF (Γ : tensor C ≅ tensor C) (x y z : C) : (x ⊗ y) ⊗ z ≅ x ⊗ (y ⊗ z) :=
  Γ.app (x ⊗ y, z) ≪≫ whiskerRightIso (Γ.app (x, y)) z ≪≫ F x y z ≪≫
    (whiskerLeftIso x (Γ.app (y, z))).symm ≪≫ (Γ.app (x, y ⊗ z)).symm

/-- Eq. (239) with an arbitrary (in particular non-scalar) unitary basis change `Γ`: `Γ`, `γ = 1`
is a gauge equivalence from the `Γ`-transform `(F', α', β')` to `(F, α, β)`. This pins the two
sides of Eq. (239): `Γ` acts after `F` on the left-bracketed side and after `F'` on the other.
Catalogue: qt-def-isomorphism-between-two-fusion-theories-gauge-equivalence. -/
theorem fusionGaugeEquivalence_gaugeTransform (Γ : tensor C ≅ tensor C)
    (hΓ : ∀ x y, IsUnitary (Γ.hom.app (x, y))) :
    Nonempty (FusionGaugeEquivalence F αm βm (gaugeTransformF F Γ)
      (fun x => αm x ≫ Γ.inv.app (x, 𝟙_ C)) (fun x => βm x ≫ Γ.inv.app (𝟙_ C, x))) :=
  ⟨{ Γ := Γ, γ := 1, unitary := hΓ, norm_γ := by simp,
     assoc := fun x y z _ ψ => by
       simp only [gaugeTransformF, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
         whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc]
       rw [Iso.inv_hom_id_app_assoc]
       simp only [← MonoidalCategory.whiskerLeft_comp]
       rw [show Γ.inv.app (y, z) ≫ Γ.hom.app (y, z) = 𝟙 _ from Iso.inv_hom_id_app Γ (y, z)]
       simp
     rightUnit := fun x => by simp
     leftUnit := fun x => by simp }⟩

/-- Degenerate, Eq. (241): the identity gauge equivalence (`Γ = id`, `γ = 1`) is braided for
`R = R'`.
Catalogue: qt-def-isomorphism-between-two-fusion-theories-gauge-equivalence. -/
theorem fusionGaugeEquivalence_refl_isBraided (R : ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X) :
    ∃ e : FusionGaugeEquivalence F αm βm F αm βm,
      e.Γ = Iso.refl _ ∧ e.γ = 1 ∧ e.IsBraided F αm βm R R :=
  ⟨{ Γ := Iso.refl _, γ := 1, unitary := fun _ _ => ⟨by simp [DaggerCategory.dagger_id],
       by simp [DaggerCategory.dagger_id]⟩, norm_γ := by simp,
     assoc := fun _ _ _ _ _ => by simp, rightUnit := fun _ => by simp,
     leftUnit := fun _ => by simp }, rfl, rfl, fun _ _ _ _ => by simp⟩

/-- Eq. (241) with an arbitrary (in particular non-scalar) unitary `Γ`: the gauge equivalence
`Γ`, `γ = 1` of `fusionGaugeEquivalence_gaugeTransform` is braided for `R` and the `Γ`-transform
`R'_{xy} = Γ_{xy} R_{xy} Γ_{yx}⁻¹`. This pins the orientation of Eq. (241): `Γ` acts before `R`
and after `R'`.
Catalogue: qt-def-isomorphism-between-two-fusion-theories-gauge-equivalence. -/
theorem fusionGaugeEquivalence_gaugeTransform_isBraided (Γ : tensor C ≅ tensor C)
    (hΓ : ∀ x y, IsUnitary (Γ.hom.app (x, y))) (R : ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X) :
    ∃ e : FusionGaugeEquivalence F αm βm (gaugeTransformF F Γ)
      (fun x => αm x ≫ Γ.inv.app (x, 𝟙_ C)) (fun x => βm x ≫ Γ.inv.app (𝟙_ C, x)),
      e.Γ = Γ ∧ e.IsBraided F αm βm R
        (fun x y => Γ.app (x, y) ≪≫ R x y ≪≫ (Γ.app (y, x)).symm) :=
  ⟨{ Γ := Γ, γ := 1, unitary := hΓ, norm_γ := by simp,
     assoc := fun x y z _ ψ => by
       simp only [gaugeTransformF, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
         whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc]
       rw [Iso.inv_hom_id_app_assoc]
       simp only [← MonoidalCategory.whiskerLeft_comp]
       rw [show Γ.inv.app (y, z) ≫ Γ.hom.app (y, z) = 𝟙 _ from Iso.inv_hom_id_app Γ (y, z)]
       simp
     rightUnit := fun x => by simp
     leftUnit := fun x => by simp }, rfl, fun x y _ ψ => by simp⟩

end Fusion

end CategoryTheory.MonoidalCategory.DavydovYetterSanity

namespace DYPrep

open CategoryTheory MonoidalCategory

/-- Finite-dimensional complex vector spaces with a chosen orthonormal basis, labelled by `ι`. -/
structure FMat where
  /-- The basis labels. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]

attribute [instance] FMat.fintype FMat.decEq

namespace FMat

instance : Category FMat where
  Hom X Y := Matrix X.ι Y.ι ℂ
  id X := (1 : Matrix X.ι X.ι ℂ)
  comp {X Y Z} f g := (show Matrix X.ι Y.ι ℂ from f) * (show Matrix Y.ι Z.ι ℂ from g)
  id_comp := Matrix.one_mul
  comp_id := Matrix.mul_one
  assoc := Matrix.mul_assoc

@[ext]
theorem hom_ext {X Y : FMat} {f g : X ⟶ Y} (h : ∀ i j, f i j = g i j) : f = g :=
  Matrix.ext h

theorem comp_apply {X Y Z : FMat} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (k : Z.ι) :
    (f ≫ g) i k = ∑ j, f i j * g j k :=
  Matrix.mul_apply

theorem id_apply (X : FMat) (i j : X.ι) : (𝟙 X : X ⟶ X) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

/-- The tensor product: labels are pairs. -/
abbrev tensorObj (X Y : FMat) : FMat := ⟨X.ι × Y.ι⟩

/-- The unit: one label. -/
abbrev unitObj : FMat := ⟨PUnit.{1}⟩

variable {X Y Z X' Y' Z' : FMat}

/-- The Kronecker product of matrices. -/
def kron (f : X ⟶ Y) (g : X' ⟶ Y') : tensorObj X X' ⟶ tensorObj Y Y' :=
  fun p q => f p.1 q.1 * g p.2 q.2

@[simp] theorem kron_apply (f : X ⟶ Y) (g : X' ⟶ Y') (p : X.ι × X'.ι) (q : Y.ι × Y'.ι) :
    kron f g p q = f p.1 q.1 * g p.2 q.2 := rfl

/-- The matrix of a map of labels (a permutation matrix when the map is bijective). -/
def perm (e : X.ι → Y.ι) : X ⟶ Y := fun a b => if e a = b then 1 else 0

theorem perm_comp_apply (e : X.ι → Y.ι) (f : Y ⟶ Z) (a : X.ι) (c : Z.ι) :
    (perm e ≫ f) a c = f (e a) c := by
  rw [comp_apply]
  simp [perm]

theorem comp_perm_apply (f : X ⟶ Y) (e : Y.ι → Z.ι) (e' : Z.ι → Y.ι)
    (h₁ : ∀ y, e' (e y) = y) (h₂ : ∀ z, e (e' z) = z) (a : X.ι) (c : Z.ι) :
    (f ≫ perm e) a c = f a (e' c) := by
  rw [comp_apply]
  have h : ∀ b, (e b = c) ↔ (b = e' c) := fun b =>
    ⟨fun h => h ▸ (h₁ b).symm, fun h => h ▸ h₂ c⟩
  simp only [perm, mul_ite, mul_one, mul_zero, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_comp (e : X.ι → Y.ι) (e' : Y.ι → Z.ι) :
    perm e ≫ perm e' = perm (e' ∘ e) := by
  ext a c
  rw [perm_comp_apply]
  rfl

theorem perm_id (X : FMat) : perm (id : X.ι → X.ι) = 𝟙 X := by
  ext a b
  rw [id_apply]
  rfl

theorem kron_comp_kron (f : X ⟶ Y) (g : X' ⟶ Y') (f' : Y ⟶ Z) (g' : Y' ⟶ Z') :
    kron f g ≫ kron f' g' = kron (f ≫ f') (g ≫ g') := by
  ext p q
  rw [comp_apply, kron_apply, comp_apply, comp_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [kron_apply]
  ring

theorem kron_id (X Y : FMat) : kron (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, id_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem kron_perm (e : X.ι → Y.ι) (e' : X'.ι → Y'.ι) :
    kron (perm e) (perm e') = perm (Prod.map e e') := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, perm, Prod.map, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The isomorphism given by a bijection of labels. -/
def permIso (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) : X ≅ Y where
  hom := perm e
  inv := perm e'
  hom_inv_id := by
    rw [perm_comp, ← perm_id]
    exact congrArg perm (funext h₁)
  inv_hom_id := by
    rw [perm_comp, ← perm_id]
    exact congrArg perm (funext h₂)

/-- The associativity map of labels. -/
abbrev assocFun (X Y Z : FMat) : (X.ι × Y.ι) × Z.ι → X.ι × (Y.ι × Z.ι) :=
  fun p => (p.1.1, (p.1.2, p.2))

/-- Its inverse. -/
abbrev assocInvFun (X Y Z : FMat) : X.ι × (Y.ι × Z.ι) → (X.ι × Y.ι) × Z.ι :=
  fun p => ((p.1, p.2.1), p.2.2)

instance : MonoidalCategoryStruct FMat where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := kron (𝟙 X) g
  whiskerRight f Y := kron f (𝟙 Y)
  tensorHom f g := kron f g
  tensorUnit := unitObj
  associator X Y Z := permIso (assocFun X Y Z) (assocInvFun X Y Z) (fun _ => rfl) (fun _ => rfl)
  leftUnitor _ := permIso (fun p => p.2) (fun a => (PUnit.unit, a)) (fun _ => rfl) (fun _ => rfl)
  rightUnitor _ := permIso (fun p => p.1) (fun a => (a, PUnit.unit)) (fun _ => rfl)
    (fun _ => rfl)

theorem whiskerLeft_def (X : FMat) (g : Y ⟶ Z) : X ◁ g = kron (𝟙 X) g := rfl
theorem whiskerRight_def (f : Y ⟶ Z) (X : FMat) : f ▷ X = kron f (𝟙 X) := rfl
theorem tensorHom_def' (f : X ⟶ Y) (g : X' ⟶ Y') : f ⊗ₘ g = kron f g := rfl
theorem associator_hom (X Y Z : FMat) : (α_ X Y Z).hom = perm (assocFun X Y Z) := rfl
theorem leftUnitor_hom (X : FMat) :
    (λ_ X).hom = perm (fun p : PUnit.{1} × X.ι => p.2) := rfl
theorem rightUnitor_hom (X : FMat) :
    (ρ_ X).hom = perm (fun p : X.ι × PUnit.{1} => p.1) := rfl

instance : MonoidalCategory FMat where
  tensorHom_def f g := by
    rw [tensorHom_def', whiskerRight_def, whiskerLeft_def, kron_comp_kron, Category.comp_id,
      Category.id_comp]
  id_tensorHom_id X Y := kron_id X Y
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := kron_comp_kron f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := kron_id X Y
  id_whiskerRight X Y := kron_id X Y
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    ext ⟨⟨a, b⟩, c⟩ ⟨x, y, z⟩
    rw [associator_hom, associator_hom, comp_perm_apply _ _ (assocInvFun Y₁ Y₂ Y₃)
      (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    exact mul_assoc (f₁ a x) (f₂ b y) (f₃ c z)
  leftUnitor_naturality {X Y} f := by
    ext ⟨⟨⟩, a⟩ b
    rw [leftUnitor_hom, leftUnitor_hom, comp_perm_apply _ _ (fun b => (PUnit.unit, b))
      (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    show (𝟙 (𝟙_ FMat) : _ ⟶ _) PUnit.unit PUnit.unit * f a b = f a b
    simp [id_apply]
  rightUnitor_naturality {X Y} f := by
    ext ⟨a, ⟨⟩⟩ b
    rw [rightUnitor_hom, rightUnitor_hom, comp_perm_apply _ _ (fun b => (b, PUnit.unit))
      (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    show f a b * (𝟙 (𝟙_ FMat) : _ ⟶ _) PUnit.unit PUnit.unit = f a b
    simp [id_apply]
  pentagon W X Y Z := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, ← perm_id, kron_perm,
      perm_comp]
    rfl
  triangle X Y := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, leftUnitor_hom,
      rightUnitor_hom, ← perm_id, kron_perm, perm_comp]
    rfl

end FMat

/-- `ℤ/2`-graded finite-dimensional complex vector spaces with a chosen homogeneous orthonormal
basis: a finite label type with a degree in `ℤ/2` for each label. -/
structure GMat where
  /-- The basis labels. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  /-- The degree of each basis vector. -/
  deg : ι → ZMod 2

attribute [instance] GMat.fintype GMat.decEq

namespace GMat

/-- The underlying ungraded space. -/
abbrev toFMat (X : GMat) : FMat := ⟨X.ι⟩

/-- The degree-preserving matrices `X ⟶ Y`. -/
def homSubmodule (X Y : GMat) : Submodule ℂ (Matrix X.ι Y.ι ℂ) where
  carrier := {f | ∀ a b, X.deg a ≠ Y.deg b → f a b = 0}
  add_mem' {f g} hf hg a b h := by
    rw [Matrix.add_apply, hf a b h, hg a b h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf a b h := by
    rw [Matrix.smul_apply, hf a b h, smul_zero]

theorem mul_mem {X Y Z : GMat} {f : Matrix X.ι Y.ι ℂ} {g : Matrix Y.ι Z.ι ℂ}
    (hf : f ∈ homSubmodule X Y) (hg : g ∈ homSubmodule Y Z) : f * g ∈ homSubmodule X Z :=
  fun a c h => Finset.sum_eq_zero fun b _ => by
    show f a b * g b c = 0
    by_cases hab : X.deg a = Y.deg b
    · rw [hg b c fun e => h (hab.trans e), mul_zero]
    · rw [hf a b hab, zero_mul]

theorem one_mem (X : GMat) : (1 : Matrix X.ι X.ι ℂ) ∈ homSubmodule X X :=
  fun _ _ h => Matrix.one_apply_ne fun e => h (congrArg X.deg e)

instance : Category GMat where
  Hom X Y := homSubmodule X Y
  id X := ⟨1, one_mem X⟩
  comp f g := ⟨f.1 * g.1, mul_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Matrix.one_mul f.1)
  comp_id f := Subtype.ext (Matrix.mul_one f.1)
  assoc f g h := Subtype.ext (Matrix.mul_assoc f.1 g.1 h.1)

@[ext]
theorem hom_ext {X Y : GMat} {f g : X ⟶ Y} (h : ∀ a b, f.1 a b = g.1 a b) : f = g :=
  Subtype.ext (Matrix.ext h)

theorem comp_val {X Y Z : GMat} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 * g.1 := rfl

theorem id_val (X : GMat) : (𝟙 X : X ⟶ X).1 = 1 := rfl

instance (X Y : GMat) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (homSubmodule X Y))

instance (X Y : GMat) : Module ℂ (X ⟶ Y) :=
  inferInstanceAs (Module ℂ (homSubmodule X Y))

theorem add_val {X Y : GMat} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl
theorem sub_val {X Y : GMat} (f g : X ⟶ Y) : (f - g).1 = f.1 - g.1 := rfl
theorem zero_val {X Y : GMat} : (0 : X ⟶ Y).1 = 0 := rfl

instance : Preadditive GMat where
  add_comp _ _ _ f f' g := Subtype.ext (by
    show (f.1 + f'.1) * g.1 = f.1 * g.1 + f'.1 * g.1
    exact Matrix.add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (by
    show f.1 * (g.1 + g'.1) = f.1 * g.1 + f.1 * g'.1
    exact Matrix.mul_add f.1 g.1 g'.1)

instance : Linear ℂ GMat where
  smul_comp _ _ _ c f g := Subtype.ext (by
    show (c • f.1) * g.1 = c • (f.1 * g.1)
    exact Matrix.smul_mul c f.1 g.1)
  comp_smul _ _ _ f c g := Subtype.ext (by
    show f.1 * (c • g.1) = c • (f.1 * g.1)
    exact Matrix.mul_smul f.1 c g.1)

/-- Forgetting the grading: `Vec_{ℤ/2} ⥤ Vec`. -/
def forget : GMat ⥤ FMat where
  obj X := X.toFMat
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

instance : forget.Faithful where
  map_injective h := Subtype.ext h

/-- The tensor product: labels are pairs, degrees add. -/
abbrev tensorObj (X Y : GMat) : GMat := ⟨X.ι × Y.ι, fun q => X.deg q.1 + Y.deg q.2⟩

/-- The unit: one label, in degree `0`. -/
abbrev unitObj : GMat := ⟨PUnit.{1}, fun _ => 0⟩

variable {X Y Z X' Y' : GMat}

/-- The Kronecker product of degree-preserving matrices. -/
def kron (f : X ⟶ Y) (g : X' ⟶ Y') : tensorObj X X' ⟶ tensorObj Y Y' :=
  ⟨FMat.kron (X := X.toFMat) (Y := Y.toFMat) (X' := X'.toFMat) (Y' := Y'.toFMat) f.1 g.1,
    fun p q h => by
      by_cases h1 : X.deg p.1 = Y.deg q.1
      · have h2 : X'.deg p.2 ≠ Y'.deg q.2 := fun h2 => h (by
          show X.deg p.1 + X'.deg p.2 = Y.deg q.1 + Y'.deg q.2
          rw [h1, h2])
        rw [FMat.kron_apply, g.2 _ _ h2, mul_zero]
      · rw [FMat.kron_apply, f.2 _ _ h1, zero_mul]⟩

theorem kron_val (f : X ⟶ Y) (g : X' ⟶ Y') (p : X.ι × X'.ι) (q : Y.ι × Y'.ι) :
    (kron f g).1 p q = f.1 p.1 q.1 * g.1 p.2 q.2 := rfl

/-- The permutation matrix of a degree-preserving map of labels. -/
def perm (e : X.ι → Y.ι) (he : ∀ a, Y.deg (e a) = X.deg a) : X ⟶ Y :=
  ⟨FMat.perm (X := X.toFMat) (Y := Y.toFMat) e, fun a b h =>
    if_neg fun hb => h (by subst hb; exact (he a).symm)⟩

/-- The isomorphism given by a degree-preserving bijection of labels. -/
def permIso (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) (he : ∀ a, Y.deg (e a) = X.deg a)
    (he' : ∀ b, X.deg (e' b) = Y.deg b) : X ≅ Y where
  hom := perm e he
  inv := perm e' he'
  hom_inv_id :=
    forget.map_injective (FMat.permIso (X := X.toFMat) (Y := Y.toFMat) e e' h₁ h₂).hom_inv_id
  inv_hom_id :=
    forget.map_injective (FMat.permIso (X := X.toFMat) (Y := Y.toFMat) e e' h₁ h₂).inv_hom_id

instance : MonoidalCategoryStruct GMat where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := kron (𝟙 X) g
  whiskerRight f Y := kron f (𝟙 Y)
  tensorHom f g := kron f g
  tensorUnit := unitObj
  associator X Y Z := permIso (FMat.assocFun X.toFMat Y.toFMat Z.toFMat)
    (FMat.assocInvFun X.toFMat Y.toFMat Z.toFMat) (fun _ => rfl) (fun _ => rfl)
    (fun _ => (add_assoc _ _ _).symm) (fun _ => add_assoc _ _ _)
  leftUnitor _ := permIso (fun p => p.2) (fun a => (PUnit.unit, a)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => (zero_add _).symm) (fun _ => zero_add _)
  rightUnitor _ := permIso (fun p => p.1) (fun a => (a, PUnit.unit)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => (add_zero _).symm) (fun _ => add_zero _)

/-- Each law is the law of `FMat`, read through the faithful forgetful functor. -/
instance : MonoidalCategory GMat where
  tensorHom_def f g := forget.map_injective
    (MonoidalCategory.tensorHom_def (C := FMat) (forget.map f) (forget.map g))
  id_tensorHom_id X Y := forget.map_injective
    (MonoidalCategory.id_tensorHom_id (C := FMat) X.toFMat Y.toFMat)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := forget.map_injective
    (MonoidalCategory.tensorHom_comp_tensorHom (C := FMat) (forget.map f₁) (forget.map f₂)
      (forget.map g₁) (forget.map g₂))
  whiskerLeft_id X Y := forget.map_injective
    (MonoidalCategory.whiskerLeft_id (C := FMat) X.toFMat Y.toFMat)
  id_whiskerRight X Y := forget.map_injective
    (MonoidalCategory.id_whiskerRight (C := FMat) X.toFMat Y.toFMat)
  associator_naturality f₁ f₂ f₃ := forget.map_injective
    (MonoidalCategory.associator_naturality (C := FMat) (forget.map f₁) (forget.map f₂)
      (forget.map f₃))
  leftUnitor_naturality f := forget.map_injective
    (MonoidalCategory.leftUnitor_naturality (C := FMat) (forget.map f))
  rightUnitor_naturality f := forget.map_injective
    (MonoidalCategory.rightUnitor_naturality (C := FMat) (forget.map f))
  pentagon W X Y Z := forget.map_injective
    (MonoidalCategory.pentagon (C := FMat) W.toFMat X.toFMat Y.toFMat Z.toFMat)
  triangle X Y := forget.map_injective
    (MonoidalCategory.triangle (C := FMat) X.toFMat Y.toFMat)

theorem whiskerLeft_val (X : GMat) (g : Y ⟶ Z) (p q) :
    (X ◁ g).1 p q = (if p.1 = q.1 then 1 else 0) * g.1 p.2 q.2 := rfl

theorem whiskerRight_val (f : Y ⟶ Z) (X : GMat) (p q) :
    (f ▷ X).1 p q = f.1 p.1 q.1 * (if p.2 = q.2 then 1 else 0) := rfl

instance : MonoidalPreadditive GMat where
  whiskerLeft_zero := by
    intros; ext; simp only [whiskerLeft_val, zero_val, Matrix.zero_apply, mul_zero]
  zero_whiskerRight := by
    intros; ext; simp only [whiskerRight_val, zero_val, Matrix.zero_apply, zero_mul]
  whiskerLeft_add := by
    intros; ext; simp only [whiskerLeft_val, add_val, Matrix.add_apply, mul_add]
  add_whiskerRight := by
    intros; ext; simp only [whiskerRight_val, add_val, Matrix.add_apply, add_mul]

/-- The dagger of `Hilb` in a homogeneous orthonormal basis: the conjugate transpose. -/
instance : DaggerCategory GMat where
  dagger {X Y} f := ⟨f.1.conjTranspose, fun b a h => by
    rw [Matrix.conjTranspose_apply, f.2 a b (Ne.symm h), star_zero]⟩
  dagger_id _ := Subtype.ext Matrix.conjTranspose_one
  dagger_comp f g := Subtype.ext (Matrix.conjTranspose_mul f.1 g.1)
  dagger_dagger f := Subtype.ext (Matrix.conjTranspose_conjTranspose f.1)

theorem dagger_val {X Y : GMat} (f : X ⟶ Y) : (f†).1 = f.1.conjTranspose := rfl

/-- The simple object of degree `g`: one basis vector in degree `g`. -/
abbrev simple (g : ZMod 2) : GMat := ⟨PUnit.{1}, fun _ => g⟩

end GMat

open GMat

/-- The grading projection `h_X` of `Vec_{ℤ/2}`: the diagonal matrix with entry `1` on basis
vectors of degree `1` and `0` on those of degree `0`, a natural endomorphism of `𝟭`. -/
def gradingEnd : 𝟭 GMat ⟶ 𝟭 GMat where
  app X := ⟨Matrix.diagonal fun i => if X.deg i = 1 then 1 else 0, fun a b h => by
    rw [Matrix.diagonal_apply_ne]
    rintro rfl
    exact h rfl⟩
  naturality X Y f := by
    ext a b
    show (f.1 * Matrix.diagonal (fun i => if Y.deg i = 1 then (1 : ℂ) else 0)) a b =
      (Matrix.diagonal (fun i => if X.deg i = 1 then (1 : ℂ) else 0) * f.1) a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hab : X.deg a = Y.deg b
    · rw [hab, mul_comm]
    · rw [f.2 a b hab, zero_mul, mul_zero]

/-- The grading involution `s_X = (-1)^deg`, diagonal. -/
def signMat (X : GMat) : X ⟶ X :=
  ⟨Matrix.diagonal fun i => if X.deg i = 1 then -1 else 1, fun a b h => by
    rw [Matrix.diagonal_apply_ne]
    rintro rfl
    exact h rfl⟩

theorem signMat_nat {X Y : GMat} (f : X ⟶ Y) : f ≫ signMat Y = signMat X ≫ f := by
  ext a b
  show (f.1 * Matrix.diagonal (fun i => if Y.deg i = 1 then (-1 : ℂ) else 1)) a b =
    (Matrix.diagonal (fun i => if X.deg i = 1 then (-1 : ℂ) else 1) * f.1) a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hab : X.deg a = Y.deg b
  · rw [hab, mul_comm]
  · rw [f.2 a b hab, zero_mul, mul_zero]

theorem signMat_mul_self (X : GMat) : signMat X ≫ signMat X = 𝟙 X := by
  ext a b
  show (Matrix.diagonal (fun i => if X.deg i = 1 then (-1 : ℂ) else 1) *
    Matrix.diagonal (fun i => if X.deg i = 1 then (-1 : ℂ) else 1)) a b = (1 : Matrix _ _ ℂ) a b
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 2
  ext i
  split_ifs <;> norm_num

theorem signMat_dagger (X : GMat) : (signMat X)† = signMat X := by
  ext a b
  show (Matrix.diagonal (fun i => if X.deg i = 1 then (-1 : ℂ) else 1)).conjTranspose a b = _
  rw [Matrix.diagonal_conjTranspose]
  congr 2
  ext i
  split_ifs with h <;> simp [h]

theorem whiskerRight_dagger {X Y : GMat} (f : X ⟶ Y) (Z : GMat) : (f ▷ Z)† = f† ▷ Z := by
  ext p q
  simp only [dagger_val, Matrix.conjTranspose_apply, whiskerRight_val, star_mul']
  rcases eq_or_ne p.2 q.2 with h | h
  · rw [if_pos h.symm, if_pos h, star_one]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

/-- Kitaev's basis change `Γ_{ab} = u(a, b) = (-1)^a` (Eq. (185) with `u(a, b) = (-1)^a`),
`Γ_{xy} = s_x ▷ y`: a unitary natural automorphism of `⊗` that is not a scalar. -/
def signGauge : tensor GMat ≅ tensor GMat :=
  NatIso.ofComponents
    (fun p => { hom := signMat p.1 ▷ p.2, inv := signMat p.1 ▷ p.2
                hom_inv_id := by
                  rw [← comp_whiskerRight, signMat_mul_self, id_whiskerRight]; rfl
                inv_hom_id := by
                  rw [← comp_whiskerRight, signMat_mul_self, id_whiskerRight]; rfl })
    (fun {p q} f => by
      dsimp
      rw [MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange,
        ← comp_whiskerRight_assoc, signMat_nat, comp_whiskerRight_assoc,
        ← MonoidalCategory.tensorHom_def])

theorem signGauge_hom_app (x y : GMat) : signGauge.hom.app (x, y) = signMat x ▷ y := rfl

theorem signGauge_unitary (x y : GMat) : IsUnitary (signGauge.hom.app (x, y)) := by
  rw [signGauge_hom_app]
  constructor <;>
  · rw [whiskerRight_dagger, signMat_dagger, ← comp_whiskerRight, signMat_mul_self,
      id_whiskerRight]; rfl

/-- The sign bicharacter `(a, b) ↦ (-1)^{a b}` of `ℤ/2`. -/
def signBichar (a b : ZMod 2) : ℂ := if a = 1 ∧ b = 1 then -1 else 1

/-- Every element of `ℤ/2` is `0` or `1`. -/
theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- `(-1)^{ab}` is additive in its first argument. -/
theorem signBichar_add_left (a b c : ZMod 2) :
    signBichar (a + b) c = signBichar a c * signBichar b c := by
  have h : (0 : ZMod 2) ≠ 1 := by decide
  have h' : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl <;> simp [signBichar, h, h']

/-- `(-1)^{ab}` is additive in its second argument. -/
theorem signBichar_add_right (a b c : ZMod 2) :
    signBichar a (b + c) = signBichar a b * signBichar a c := by
  have h : (0 : ZMod 2) ≠ 1 := by decide
  have h' : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl <;> simp [signBichar, h, h']

theorem signBichar_zero_left (a : ZMod 2) : signBichar 0 a = 1 := by simp [signBichar]

theorem signBichar_zero_right (a : ZMod 2) : signBichar a 0 = 1 := by simp [signBichar]

theorem signBichar_mul_self (a b : ZMod 2) : signBichar a b * signBichar a b = 1 := by
  unfold signBichar; split_ifs <;> norm_num

/-- The diagonal endomorphism of a graded space with entries `d`. -/
def diagHom (X : GMat) (d : X.ι → ℂ) : X ⟶ X :=
  ⟨Matrix.diagonal d, fun a b h => by
    rw [Matrix.diagonal_apply_ne]
    rintro rfl
    exact h rfl⟩

theorem diagHom_comp_diagHom (X : GMat) (d e : X.ι → ℂ) :
    diagHom X d ≫ diagHom X e = diagHom X (d * e) :=
  Subtype.ext (Matrix.diagonal_mul_diagonal d e)

theorem diagHom_one (X : GMat) : diagHom X 1 = 𝟙 X :=
  Subtype.ext Matrix.diagonal_one

/-- A diagonal matrix commutes past `f` when its entries agree along the support of `f`. -/
theorem diagHom_comp_eq {X Y : GMat} (d : X.ι → ℂ) (e : Y.ι → ℂ) (f : X ⟶ Y)
    (h : ∀ a b, f.1 a b ≠ 0 → d a = e b) : diagHom X d ≫ f = f ≫ diagHom Y e := by
  ext a b
  show (Matrix.diagonal d * f.1) a b = (f.1 * Matrix.diagonal e) a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hf : f.1 a b = 0
  · rw [hf, mul_zero, zero_mul]
  · rw [h a b hf, mul_comm]

theorem deg_eq_of_ne_zero {X Y : GMat} (f : X ⟶ Y) {a b} (h : f.1 a b ≠ 0) :
    X.deg a = Y.deg b := by
  by_contra h'
  exact h (f.2 a b h')

theorem diagHom_whiskerRight (X Z : GMat) (d : X.ι → ℂ) :
    diagHom X d ▷ Z = diagHom (X ⊗ Z) fun p => d p.1 := by
  ext p q
  rw [whiskerRight_val]
  show Matrix.diagonal d p.1 q.1 * _ = Matrix.diagonal (fun p : X.ι × Z.ι => d p.1) p q
  obtain ⟨a, c⟩ := p
  obtain ⟨a', c'⟩ := q
  simp only [Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem whiskerLeft_diagHom (X Y : GMat) (d : Y.ι → ℂ) :
    X ◁ diagHom Y d = diagHom (X ⊗ Y) fun p => d p.2 := by
  ext p q
  rw [whiskerLeft_val]
  show _ * Matrix.diagonal d p.2 q.2 = Matrix.diagonal (fun p : X.ι × Y.ι => d p.2) p q
  obtain ⟨a, c⟩ := p
  obtain ⟨a', c'⟩ := q
  simp only [Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The tensorator `μ_{X,Y} = diag((-1)^{deg x · deg y})` on `X ⊗ Y`. -/
def signTwistμ (X Y : GMat) : X ⊗ Y ⟶ X ⊗ Y :=
  diagHom (X ⊗ Y) fun p => signBichar (X.deg p.1) (Y.deg p.2)

/-- The tensorator is an involution. -/
theorem signTwistμ_comp_self (X Y : GMat) : signTwistμ X Y ≫ signTwistμ X Y = 𝟙 _ := by
  rw [signTwistμ, diagHom_comp_diagHom, ← diagHom_one]
  exact congrArg _ (funext fun _ => signBichar_mul_self _ _)

theorem signTwistμ_unit_left (X : GMat) : signTwistμ (𝟙_ GMat) X = 𝟙 _ := by
  rw [signTwistμ, ← diagHom_one]
  exact congrArg _ (funext fun _ => signBichar_zero_left _)

theorem signTwistμ_unit_right (X : GMat) : signTwistμ X (𝟙_ GMat) = 𝟙 _ := by
  rw [signTwistμ, ← diagHom_one]
  exact congrArg _ (funext fun _ => signBichar_zero_right _)

/-- The tensorator as an isomorphism (an involution). -/
def signTwistμIso (X Y : GMat) : X ⊗ Y ≅ X ⊗ Y where
  hom := signTwistμ X Y
  inv := signTwistμ X Y
  hom_inv_id := signTwistμ_comp_self X Y
  inv_hom_id := signTwistμ_comp_self X Y

/-- The identity functor of `GMat` with tensorator `diag((-1)^{deg x · deg y})`. -/
def signTwistCoreMonoidal : (𝟭 GMat).CoreMonoidal where
  εIso := Iso.refl _
  μIso := signTwistμIso
  μIso_hom_natural_left {X Y} f X' := by
    refine (diagHom_comp_eq _ _ _ fun p q h => ?_).symm
    rw [whiskerRight_val] at h
    have h1 : f.1 p.1 q.1 ≠ 0 := left_ne_zero_of_mul h
    have h2 : p.2 = q.2 := by by_contra h2; exact h (by rw [if_neg h2, mul_zero])
    show signBichar _ _ = signBichar _ _
    rw [deg_eq_of_ne_zero f h1, h2]
  μIso_hom_natural_right {X Y} X' f := by
    refine (diagHom_comp_eq _ _ _ fun p q h => ?_).symm
    rw [whiskerLeft_val] at h
    have h1 : f.1 p.2 q.2 ≠ 0 := right_ne_zero_of_mul h
    have h2 : p.1 = q.1 := by by_contra h2; exact h (by rw [if_neg h2, zero_mul])
    show signBichar _ _ = signBichar _ _
    rw [deg_eq_of_ne_zero f h1, h2]
  associativity X Y Z := by
    show signTwistμ X Y ▷ Z ≫ signTwistμ (X ⊗ Y) Z ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ signTwistμ Y Z ≫ signTwistμ X (Y ⊗ Z)
    rw [signTwistμ, signTwistμ, signTwistμ, signTwistμ, diagHom_whiskerRight, whiskerLeft_diagHom,
      ← Category.assoc, diagHom_comp_diagHom, diagHom_comp_diagHom]
    refine diagHom_comp_eq _ _ _ fun p q h => ?_
    have hq : FMat.assocFun X.toFMat Y.toFMat Z.toFMat p = q := by
      by_contra hq
      exact h (if_neg hq)
    subst hq
    show signBichar _ _ * signBichar (X.deg _ + Y.deg _) _ =
      signBichar _ _ * signBichar _ (Y.deg _ + Z.deg _)
    rw [signBichar_add_left, signBichar_add_right]
    ring
  left_unitality X := by
    show (λ_ X).hom = 𝟙 _ ▷ X ≫ signTwistμ (𝟙_ GMat) X ≫ (λ_ X).hom
    rw [signTwistμ_unit_left]
    simp
  right_unitality X := by
    show (ρ_ X).hom = X ◁ 𝟙 _ ≫ signTwistμ X (𝟙_ GMat) ≫ (ρ_ X).hom
    rw [signTwistμ_unit_right]
    simp

/-- The identity functor `𝟭 GMat` with the sign-twisted tensorator. -/
@[instance_reducible]
def signTwistMonoidal : (𝟭 GMat).Monoidal := signTwistCoreMonoidal.toMonoidal

/-- The sign twist is `-1` on `simple 1 ⊗ simple 1`, so it is not the identity. -/
theorem signTwistμ_ne : signTwistμ (simple 1) (simple 1) ≠ 𝟙 _ := by
  intro h
  have := congrArg (fun f => f.1 (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h
  simp [signTwistμ, diagHom, signBichar, id_val] at this
  norm_num at this

/-- The monoidal isomorphism `𝟭 GMat` of `Vec_{ℤ/2}` with the non-identity tensorator
`μ_{X,Y} = diag((-1)^{deg x · deg y})` (a bicharacter of `ℤ/2`, so associative and unital) and
`ε = 𝟙`; the inverse is the same twisted functor, since `μ ≫ μ = 𝟙`. `GMat` is not thin, and
`μ ≠ 𝟙` on `(simple 1, simple 1)` (`signTwistMonoidalIsomorphism_prepWitness_μ_ne`).
Catalogue: qt-def-isomorphism-of-monoidal-categories. -/
def signTwistMonoidalIsomorphism_prepWitness : MonoidalIsomorphism GMat GMat where
  toEquivalence := CategoryTheory.Equivalence.refl
  functorMonoidal := signTwistMonoidal
  inverseMonoidal := signTwistMonoidal
  isMonoidal :=
    letI : (CategoryTheory.Equivalence.refl (C := GMat)).functor.Monoidal := signTwistMonoidal
    letI : (CategoryTheory.Equivalence.refl (C := GMat)).inverse.Monoidal := signTwistMonoidal
    { leftAdjoint_ε := by
        show 𝟙 (𝟙_ GMat) = 𝟙 _ ≫ 𝟙 _
        simp
      leftAdjoint_μ := fun X Y => by
        show signTwistμ X Y = 𝟙 _ ≫ (𝟭 GMat).map (signTwistμ X Y ≫ (𝟙 X ⊗ₘ 𝟙 Y))
        simp }
  isIso := inferInstanceAs (𝟭 GMat).IsIso

/-- Non-degeneracy: the tensorator of the isomorphism is not the identity on
`(simple 1, simple 1)`, where it is `-1`.
Catalogue: qt-def-isomorphism-of-monoidal-categories. -/
theorem signTwistMonoidalIsomorphism_prepWitness_μ_ne :
    Functor.LaxMonoidal.μ signTwistMonoidalIsomorphism_prepWitness.toEquivalence.functor
      (simple 1) (simple 1) ≠ 𝟙 _ :=
  signTwistμ_ne

/-- Kitaev's example 2 (p. 72) for `M = ℤ/2`, linearised: the first-order basis change
`ψ_{xy} ↦ (1 + t u(x, y)) ψ_{xy}` with `u(x, y) = [x + y = 1]` of the standard theory of
`Vec_{ℤ/2}` (`F = α`, `α = ρ⁻¹`, `β = λ⁻¹`); its `F`-direction is the coboundary of `u`,
nonzero on `(1, 0, 0)` (`gradingDeformation_prepWitness_f_ne_zero`).
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
def gradingDeformation_prepWitness : MonoidalCategory.InfinitesimalDeformation (C := GMat) :=
  MonoidalCategory.DavydovYetterSanity.endDeformation gradingEnd

/-- The grading deformation of `Vec_{ℤ/2}` is permissible for the standard moves
`F = α`, `α = ρ⁻¹`, `β = λ⁻¹`.
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
theorem gradingDeformation_isPermissible_prepWitness :
    gradingDeformation_prepWitness.IsPermissible (fun x y z => α_ x y z) (fun x => (ρ_ x).inv)
      (fun x => (λ_ x).inv) :=
  MonoidalCategory.DavydovYetterSanity.endDeformation_isPermissible gradingEnd

/-- Non-degeneracy: the `F`-direction of the grading deformation is nonzero on the simples
`(1, 0, 0)`, where it is `-α`.
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
theorem gradingDeformation_prepWitness_f_ne_zero :
    gradingDeformation_prepWitness.f (simple 1) (simple 0) (simple 0) ≠ 0 := by
  intro h
  have := congrArg (fun f => f.1 ((PUnit.unit, PUnit.unit), PUnit.unit)
    (PUnit.unit, (PUnit.unit, PUnit.unit))) h
  simp only [gradingDeformation_prepWitness, MonoidalCategory.DavydovYetterSanity.endDeformation_f,
    sub_val, zero_val, comp_val, Matrix.sub_apply, Matrix.zero_apply] at this
  simp only [Matrix.mul_apply, whiskerLeft_val, whiskerRight_val] at this
  simp [gradingEnd, MonoidalCategory.DavydovYetterSanity.hc, Matrix.diagonal, FMat.perm,
    MonoidalCategoryStruct.associator, GMat.permIso, GMat.perm,
    MonoidalCategoryStruct.tensorObj] at this

/-- The `Γ`-transformed moves `F' = (-1)^x F` of the standard theory of `Vec_{ℤ/2}`. -/
abbrev signF : ∀ x y z : GMat, (x ⊗ y) ⊗ z ≅ x ⊗ (y ⊗ z) :=
  MonoidalCategory.DavydovYetterSanity.gaugeTransformF (fun x y z => α_ x y z) signGauge

/-- Kitaev's group-like fusion theory on `M = ℤ/2` (example 2, §E.1.3, p. 72) realised on
`Vec_{ℤ/2}`, with the gauge equivalence of §E.6.1, Eqs. (239)-(240), given by the non-scalar
unitary basis change `Γ_{ab} = (-1)^a` (Eq. (185)) and `γ = 1`: from the transformed theory
`(F', α', β') = ((-1)^x F, α Γ⁻¹, β Γ⁻¹)` to the standard theory `(α, ρ⁻¹, λ⁻¹)`; `Γ` is not the
identity (`signGaugeFusionEquivalence_prepWitness_Γ_ne`).
Catalogue: qt-def-isomorphism-between-two-fusion-theories-gauge-equivalence. -/
def signGaugeFusionEquivalence_prepWitness :
    MonoidalCategory.FusionGaugeEquivalence (fun x y z => α_ x y z)
      (fun x => (ρ_ x).inv) (fun x => (λ_ x).inv) signF
      (fun x => (ρ_ x).inv ≫ signGauge.inv.app (x, 𝟙_ GMat))
      (fun x => (λ_ x).inv ≫ signGauge.inv.app (𝟙_ GMat, x)) where
  Γ := signGauge
  γ := 1
  unitary := signGauge_unitary
  norm_γ := by simp
  assoc x y z _ ψ := by
    simp only [signF, MonoidalCategory.DavydovYetterSanity.gaugeTransformF, Iso.trans_hom,
      Iso.symm_hom, Iso.app_hom, Iso.app_inv, whiskerRightIso_hom, whiskerLeftIso_inv,
      Category.assoc]
    rw [Iso.inv_hom_id_app_assoc]
    simp only [← MonoidalCategory.whiskerLeft_comp]
    rw [show signGauge.inv.app (y, z) ≫ signGauge.hom.app (y, z) = 𝟙 _ from
      Iso.inv_hom_id_app signGauge (y, z)]
    simp
  rightUnit x := by simp
  leftUnit x := by simp

/-- Non-degeneracy: the basis change `Γ` of the gauge equivalence is `-1` on
`simple 1 ⊗ simple 0`, so it is not the identity (nor a scalar: it is `1` on
`simple 0 ⊗ simple 0`).
Catalogue: qt-def-isomorphism-between-two-fusion-theories-gauge-equivalence. -/
theorem signGaugeFusionEquivalence_prepWitness_Γ_ne :
    signGaugeFusionEquivalence_prepWitness.Γ.hom.app (simple 1, simple 0) ≠ 𝟙 _ := by
  intro h
  have := congrArg (fun f => f.1 (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h
  simp [signGaugeFusionEquivalence_prepWitness, signGauge_hom_app, whiskerRight_val, signMat,
    id_val] at this
  norm_num at this

end DYPrep

namespace CategoryTheory.MonoidalCategory.DavydovYetterSanity

section ZeroDirection

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The zero direction `(f, a, b) = (0, 0, 0)`, tangent to the constant family, is an
infinitesimal deformation, permissible for the standard moves `(α, ρ⁻¹, λ⁻¹)`. Catches a definition
that demands the `F`-direction be invertible (confusing the direction `f` with the deformed
associator `F + t f`): on any category with a nonzero object the zero direction is then excluded.
Catalogue: qt-def-permissible-and-trivial-infinitesimal-deformations. -/
theorem zeroDirection_isPermissible :
    InfinitesimalDeformation.IsPermissible (fun x y z => α_ x y z) (fun x => (ρ_ x).inv)
      (fun x => (λ_ x).inv) (⟨0, 0, 0⟩ : InfinitesimalDeformation (C := C)) :=
  zeroDeformation_isPermissible (C := C) _ _ _

end ZeroDirection

end CategoryTheory.MonoidalCategory.DavydovYetterSanity

