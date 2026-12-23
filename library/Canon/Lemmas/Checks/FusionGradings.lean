/-
Gradings of a fusion category, of its fusion rule and of its identity functor.
-/
import Canon.Lemmas.SatakeTheory.Existence.SimpleTransformations
import Canon.Lemmas.TensorCat.GCrossed.GradingFinite
import Canon.Lemmas.TensorCat.UniversalGrading
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Gradings of a fusion category

Etingof, Gelaki, Nikshych and Ostrik note that the gradings of a tensor category by a group
correspond to the gradings of its Grothendieck ring, and prove that the automorphisms of the
identity functor as a monoidal functor are the characters of the universal grading group
(Proposition 4.14.3) by letting such an automorphism grade the category by its scalars on the simple
objects.  Both are proved here for fusion categories and `TensorCat.Grading`.

* `Checks.FusionGradings.degreeEquiv`: gradings of the category and of its fusion rule.
* `Checks.FusionGradings.existsUnique_grading` and `Checks.FusionGradings.existsUnique_aut`:
  gradings by the units of the ground field and monoidal automorphisms of the identity functor.
-/

universe w w' v u

namespace Checks.FusionGradings

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The gradings of a fusion category by a group are the functions on the classes of simple objects
that are multiplicative on the fusion rule. -/
noncomputable def degreeEquiv (G : Type w') [Group G] :
    {d : SimpleClass C → G //
      ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y} ≃
    Grading G C :=
  .ofBijective (fun d ↦ .ofSimpleClassDegree k d.1 d.2) <| by
    have h (d : {d : SimpleClass C → G //
        ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y})
        (a : SimpleClass C) :
        (Grading.ofSimpleClassDegree k d.1 d.2).component (d.1 a) a.out :=
      (ofSimpleClasses_out_iff k _ a).2 rfl
    refine ⟨fun d d' hd ↦ Subtype.ext (funext fun a ↦ ?_), fun γ ↦ ?_⟩
    · have := IsLocallyFinite.toAbelian k C
      have h' := h d' a
      rw [show Grading.ofSimpleClassDegree k d'.1 d'.2 = _ from hd.symm] at h'
      exact Grading.eq_of_hom_ne_zero _ (h d a) h' (SimpleClass.id_out_ne_zero a)
    · obtain ⟨d, hd, hc, -⟩ := γ.exists_simpleClassDegree k
      exact ⟨⟨d, hd⟩, Grading.eq_of_component_eq (funext fun g ↦ (hc g).symm)⟩

variable {k C}

omit [Preadditive C] [Linear k C] [IsFusion k C] in
/-- An automorphism of the unit object that is its own tensor square is the identity. -/
theorem eq_id_of_leftUnitor (t : 𝟙_ C ≅ 𝟙_ C)
    (h : (t.hom ⊗ₘ t.hom) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ t.hom) : t.hom = 𝟙 _ := by
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc, cancel_mono,
    unitors_equal, rightUnitor_naturality] at h
  exact (cancel_epi (ρ_ (𝟙_ C)).hom).1 (h.trans (Category.comp_id _).symm)

/-- An automorphism of the identity functor is monoidal exactly when its values on the simple
objects are multiplicative on the fusion rule. -/
theorem isMonoidal_iff {θ : 𝟭 C ≅ 𝟭 C} {d : SimpleClass C → kˣ}
    (h : ∀ a : SimpleClass C, θ.hom.app a.out = (d a : k) • 𝟙 a.out) :
    NatTrans.IsMonoidal θ.hom ↔
      ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have hab (a b : SimpleClass C) : (θ.hom.app a.out ⊗ₘ θ.hom.app b.out) =
      ((d a * d b : kˣ) : k) • 𝟙 (a.out ⊗ b.out) := by
    simp [h, tensorHom_def, smul_smul, mul_comm]
  constructor
  · intro hθ x y z hz
    obtain ⟨f, hf⟩ := (exists_hom_ne_zero_iff k z _).2 hz
    have h1 := θ.hom.naturality f
    have h2 := hθ.tensor x.out y.out
    rw [hab] at h2
    simp only [Functor.LaxMonoidal.id_μ, Functor.id_obj, Category.id_comp, Category.comp_id] at h2
    rw [h2, h] at h1
    have h3 : ((d x * d y : kˣ) : k) • f = (d z : k) • f := by simpa using h1
    exact Units.ext (smul_left_injective k hf h3).symm
  · intro hd
    have hout (a b : SimpleClass C) : θ.hom.app (a.out ⊗ b.out) =
        ((d a * d b : kˣ) : k) • 𝟙 (a.out ⊗ b.out) := by
      obtain ⟨E⟩ := nonempty_decomposition_out k (a.out ⊗ b.out)
      have hj (j) : d (E.idx j) = d a * d b := by
        refine hd a b _ ((exists_hom_ne_zero_iff k _ _).1 ⟨E.ι j, fun h0 ↦ ?_⟩)
        apply SimpleClass.id_out_ne_zero (E.idx j)
        rw [← E.ι_π j, h0, Limits.zero_comp]
      have hE : θ.hom.app (a.out ⊗ b.out) =
          (∑ j, E.π j ≫ E.ι j) ≫ θ.hom.app (a.out ⊗ b.out) := by
        rw [E.total]
        exact (Category.id_comp _).symm
      rw [hE, ← E.total, Preadditive.sum_comp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := θ.hom.naturality (E.ι j)
      simp only [Functor.id_obj, Functor.id_map] at h1
      rw [Category.assoc, h1, h, hj]
      simp
    have hleft (a : SimpleClass C) (Y : C) :
        θ.hom.app (a.out ⊗ Y) = θ.hom.app a.out ⊗ₘ θ.hom.app Y :=
      Ocneanu.eq_of_forall_out k (tensorLeft a.out) (tensorLeft a.out) _
        (fun Y ↦ θ.hom.app a.out ⊗ₘ θ.hom.app Y) (fun f ↦ θ.hom.naturality _)
        (fun f ↦ by
          have h1 := θ.hom.naturality f
          simp only [Functor.id_obj, Functor.id_map] at h1
          simp [← id_tensorHom, h1]) (fun b ↦ by rw [hout, hab]) Y
    have htensor (X Y : C) : θ.hom.app (X ⊗ Y) = θ.hom.app X ⊗ₘ θ.hom.app Y :=
      Ocneanu.eq_of_forall_out k (tensorRight Y) (tensorRight Y) (fun X ↦ θ.hom.app (X ⊗ Y))
        (fun X ↦ θ.hom.app X ⊗ₘ θ.hom.app Y) (fun f ↦ θ.hom.naturality _)
        (fun f ↦ by
          have h1 := θ.hom.naturality f
          simp only [Functor.id_obj, Functor.id_map] at h1
          simp [← tensorHom_id, h1]) (fun a ↦ hleft a Y) X
    refine ⟨?_, fun X Y ↦ by simp [htensor]⟩
    have h1 : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := eq_id_of_leftUnitor (θ.app (𝟙_ C)) (by
      have h1 := θ.hom.naturality (λ_ (𝟙_ C)).hom
      rw [htensor] at h1
      exact h1.symm)
    rw [h1]
    exact Category.comp_id _

/-- The objects on which an automorphism of the identity functor is a given scalar. -/
theorem ofSimpleClasses_iff {θ : 𝟭 C ≅ 𝟭 C} {d : SimpleClass C → kˣ}
    (h : ∀ a : SimpleClass C, θ.hom.app a.out = (d a : k) • 𝟙 a.out) (c : kˣ) (X : C) :
    ofSimpleClasses {a | d a = c} X ↔ θ.hom.app X = (c : k) • 𝟙 X := by
  constructor
  · intro hX
    obtain ⟨E⟩ := nonempty_decomposition_out k X
    have hE : θ.hom.app X = (∑ j, E.π j ≫ E.ι j) ≫ θ.hom.app X := by
      rw [E.total]
      exact (Category.id_comp _).symm
    rw [hE, ← E.total, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : d (E.idx j) = c := hX _ ⟨E.ι j, fun h0 ↦ SimpleClass.id_out_ne_zero (E.idx j) (by
      rw [← E.ι_π j, h0, Limits.zero_comp])⟩
    have h1 := θ.hom.naturality (E.ι j)
    simp only [Functor.id_obj, Functor.id_map] at h1
    rw [Category.assoc, h1, h, hj]
    simp
  · rintro hX a ⟨f, hf⟩
    have h1 := θ.hom.naturality f
    rw [h, hX] at h1
    have h2 : (c : k) • f = (d a : k) • f := by simpa using h1
    exact Units.ext (smul_left_injective k hf h2).symm

variable [IsAlgClosed k]

/-- An automorphism of the identity functor is a scalar on every simple object. -/
theorem exists_scalar (θ : 𝟭 C ≅ 𝟭 C) :
    ∃ d : SimpleClass C → kˣ, ∀ a : SimpleClass C, θ.hom.app a.out = (d a : k) • 𝟙 a.out := by
  have := IsLocallyFinite.toAbelian k C
  have hfin := IsLocallyFinite.finite_hom (k := k) (C := C)
  have h (a : SimpleClass C) : ∃ c : kˣ, θ.hom.app a.out = (c : k) • 𝟙 a.out := by
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id (X := a.out) k (θ.hom.app a.out)
    refine ⟨Units.mk0 c fun h0 ↦ SimpleClass.id_out_ne_zero a ?_, hc.symm⟩
    have h1 : θ.hom.app a.out = 0 := by rw [← hc, h0, zero_smul]
    refine (θ.hom_inv_id_app a.out).symm.trans ?_
    rw [h1, Limits.zero_comp]
  exact ⟨fun a ↦ (h a).choose, fun a ↦ (h a).choose_spec⟩

/-- An automorphism of the identity functor as a monoidal functor grades a fusion category by the
units of the ground field: an object is homogeneous of degree `c` when the automorphism acts on it
as `c`. -/
theorem existsUnique_grading (θ : 𝟭 C ≅ 𝟭 C) (hθ : NatTrans.IsMonoidal θ.hom) :
    ∃! γ : Grading kˣ C, ∀ (c : kˣ) (X : C), γ.component c X ↔ θ.hom.app X = (c : k) • 𝟙 X := by
  obtain ⟨d, hd⟩ := exists_scalar (k := k) θ
  refine ⟨.ofSimpleClassDegree k d ((isMonoidal_iff hd).1 hθ), ofSimpleClasses_iff hd, ?_⟩
  intro γ hγ
  refine Grading.eq_of_component_eq (funext fun c ↦ ?_)
  ext X
  exact (hγ c X).trans (ofSimpleClasses_iff hd c X).symm

/-- A grading of a fusion category by the units of the ground field is given by exactly one
automorphism of the identity functor as a monoidal functor. -/
theorem existsUnique_aut (γ : Grading kˣ C) :
    ∃! θ : 𝟭 C ≅ 𝟭 C, NatTrans.IsMonoidal θ.hom ∧
      ∀ (c : kˣ) (X : C), γ.component c X ↔ θ.hom.app X = (c : k) • 𝟙 X := by
  obtain ⟨d, hd, hc, -⟩ := γ.exists_simpleClassDegree k
  obtain ⟨θ, hθ⟩ := SatakeTheory.exists_natIso_of_simple (k := k) (F := 𝟭 C) (G := 𝟭 C)
    (fun a ↦ ⟨(d a : k) • 𝟙 a.out, ((d a)⁻¹ : kˣ).1 • 𝟙 a.out, by simp [smul_smul],
      by simp [smul_smul]⟩) (by simp [smul_smul, mul_comm])
  have h (a : SimpleClass C) : θ.hom.app a.out = (d a : k) • 𝟙 a.out := congr(Iso.hom $(hθ a))
  refine ⟨θ, ⟨(isMonoidal_iff h).2 hd, fun c X ↦ by rw [hc]; exact ofSimpleClasses_iff h c X⟩, ?_⟩
  rintro θ' ⟨-, h'⟩
  refine Iso.ext (Ocneanu.natTrans_ext_of_app_out k fun a ↦ ?_)
  rw [h, ← h', hc]
  exact (ofSimpleClasses_out_iff k _ a).2 rfl

end Checks.FusionGradings
