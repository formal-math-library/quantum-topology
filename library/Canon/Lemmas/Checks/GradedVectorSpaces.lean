/-
Monoidal functors between categories of graded vector spaces with twisted associators.
-/
import Canon.Lemmas.TensorCat.VecG.Comap
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.FunctorCommutator
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Monoidal functors between categories of graded vector spaces

Etingof, Gelaki, Nikshych and Ostrik determine the monoidal functors between the categories
`Vec_G^ω` of graded vector spaces whose associator is twisted by a 3-cocycle (Section 2.6): they
correspond to the pairs of a homomorphism `f` of the groups and a 2-cochain `μ` by which `ω` and the
pulled back cocycle differ (formula 2.31), so that the tensor equivalence classes are the orbits of
the group automorphisms on the third cohomology (Proposition 2.6.1).

This is proved here for `TensorCat.VecG` and `TensorCat.IsTensorEquivalent`.  It depends on the
direction in which the associator carries the cocycle, and it fails for equivalences that are not
monoidal, which see only the number of elements of the group.

* `Checks.GradedVectorSpaces.exists_hom_cochain`: the pair of a monoidal functor.
* `Checks.GradedVectorSpaces.exists_monoidal_functor`: the monoidal functor of a pair.
* `Checks.GradedVectorSpaces.isTensorEquivalent_iff`: the classification of the categories.
-/

universe u v v'

namespace Checks.GradedVectorSpaces

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG groupCohomology
open Functor.LaxMonoidal

variable {k : Type u} [Field k] {G : Type v} [Group G] {H : Type v'} [Group H]
  {ω : mulCocycles₃ G kˣ} {ω' : mulCocycles₃ H kˣ}

/-- Isomorphic objects have bases with the same number of elements. -/
theorem card_eq_of_iso {X Y : VecG k ω} (e : X ≅ Y) : Fintype.card X.ι = Fintype.card Y.ι :=
  Matrix.square_of_invertible (mat e.hom) (mat e.inv)
    (by rw [← mat_comp, e.hom_inv_id, mat_id]) (by rw [← mat_comp, e.inv_hom_id, mat_id])

/-- A monoidal functor sends one-dimensional objects to one-dimensional objects. -/
theorem nonempty_unique_obj_single (F : VecG k ω ⥤ VecG k ω') [F.Monoidal] (g : G) :
    Nonempty (Unique (F.obj (single k ω g)).ι) := by
  have e : F.obj (single k ω g) ⊗ F.obj (single k ω g⁻¹) ≅ 𝟙_ (VecG k ω') :=
    Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (singleMulIso g g⁻¹ 1 (mul_inv_cancel g).symm) ≪≫
      (Functor.Monoidal.εIso F).symm
  have h := card_eq_of_iso e
  have h1 : Fintype.card (F.obj (single k ω g)).ι *
      Fintype.card (F.obj (single k ω g⁻¹)).ι = 1 := by
    rw [← Fintype.card_prod]
    exact h
  exact Fintype.card_eq_one_iff_nonempty_unique.1 (Nat.eq_one_of_mul_eq_one_right h1)

/-- The two ways to multiply three one-dimensional objects differ by the cocycle. -/
theorem smul_singleMulIso_comp (a b c : G) :
    (ω.1 a b c : k) • ((singleMulIso (k := k) (ω := ω) a b (a * b) rfl).hom ▷ single k ω c ≫
        (singleMulIso (a * b) c (a * b * c) rfl).hom) =
      (α_ (single k ω a) (single k ω b) (single k ω c)).hom ≫
        single k ω a ◁ (singleMulIso b c (b * c) rfl).hom ≫
          (singleMulIso a (b * c) (a * b * c) (mul_assoc a b c)).hom := by
  refine hom_ext fun p q => ?_
  rw [mat_smul_apply, mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
    mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, (PUnit.unit, PUnit.unit)) (fun _ => rfl),
    mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
    mat_whiskerRight, mat_whiskerLeft, mat_associator_hom, mat_singleMulIso_hom,
    mat_singleMulIso_hom, mat_singleMulIso_hom, mat_singleMulIso_hom]
  simp

/-- A linear monoidal functor from `Vec_G^ω` to `Vec_H^ω'` restricts to a homomorphism `f` from `G`
to `H`, with `F δ_g ≅ δ_{f g}`, and `ω` and the pulled back cocycle `f^* ω'` are cohomologous. -/
theorem exists_hom_cochain (F : VecG k ω ⥤ VecG k ω') [F.Monoidal] [F.Linear k] :
    ∃ (f : G →* H) (μ : G → G → kˣ),
      (∀ g, Nonempty (F.obj (single k ω g) ≅ single k ω' (f g))) ∧
        ∀ a b c, ω.1 a b c * μ (a * b) c * μ a b =
          μ a (b * c) * μ b c * ω'.1 (f a) (f b) (f c) := by
  let u : ∀ g, Unique (F.obj (single k ω g)).ι := fun g => (nonempty_unique_obj_single F g).some
  let pt : ∀ g, (F.obj (single k ω g)).ι := fun g => (u g).default
  have hpt : ∀ g (i : (F.obj (single k ω g)).ι), i = pt g := fun g => (u g).uniq
  have hpt₂ : ∀ g h (p : (F.obj (single k ω g)).ι × (F.obj (single k ω h)).ι),
      p = (pt g, pt h) := fun g h p => Prod.ext (hpt g p.1) (hpt h p.2)
  let m : ∀ g h l, l = g * h →
      (F.obj (single k ω g) ⊗ F.obj (single k ω h) ≅ F.obj (single k ω l)) := fun g h l hl =>
    Functor.Monoidal.μIso F (single k ω g) (single k ω h) ≪≫ F.mapIso (singleMulIso g h l hl)
  let c : G → G → k := fun g h => mat (m g h (g * h) rfl).hom (pt g, pt h) (pt (g * h))
  have hc : ∀ (g h l : G) (hl : l = g * h) p q, mat (m g h l hl).hom p q = c g h := by
    rintro g h l rfl p q
    obtain rfl := hpt₂ g h p
    obtain rfl := hpt (g * h) q
    rfl
  have hc0 : ∀ g h, c g h ≠ 0 := fun g h hgh => by
    have h1 := congrArg (fun t => mat t (pt g, pt h) (pt g, pt h)) (m g h (g * h) rfl).hom_inv_id
    rw [mat_comp_of_forall_eq _ _ _ _ _ (hpt (g * h))] at h1
    change c g h * _ = _ at h1
    rw [hgh, zero_mul, mat_id_apply_self] at h1
    exact zero_ne_one h1
  let f : G →* H := MonoidHom.mk' (fun g => (F.obj (single k ω g)).deg (pt g)) fun g h =>
    (deg_eq_of_mat_ne_zero (m g h (g * h) rfl).hom (hc0 g h)).symm
  refine ⟨f, fun g h => Units.mk0 (c g h) (hc0 g h), fun g => ⟨?_⟩, fun a b d => Units.ext ?_⟩
  · exact
      { hom := proj _ (pt g)
        inv := incl _ (pt g)
        hom_inv_id := by
          rw [← proj_incl_total, Finset.sum_eq_single (pt g) (fun i _ hi => absurd (hpt g i) hi)
            (fun h => absurd (Finset.mem_univ _) h)]
          rfl
        inv_hom_id := incl_proj _ (pt g) }
  · have key : (ω.1 a b d : k) • ((m a b (a * b) rfl).hom ▷ F.obj (single k ω d) ≫
          (m (a * b) d (a * b * d) rfl).hom) =
        (α_ (F.obj (single k ω a)) (F.obj (single k ω b)) (F.obj (single k ω d))).hom ≫
          F.obj (single k ω a) ◁ (m b d (b * d) rfl).hom ≫
            (m a (b * d) (a * b * d) (mul_assoc a b d)).hom := by
      simp only [m, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
        comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        μ_natural_left_assoc, μ_natural_right_assoc, ← Functor.map_comp]
      rw [← Linear.comp_smul, ← Linear.comp_smul, ← F.map_smul, smul_singleMulIso_comp]
      simp
    have h1 := congrArg (fun t => mat t ((pt a, pt b), pt d) (pt (a * b * d))) key
    rw [mat_smul_apply, mat_comp_of_forall_eq _ _ _ _ _ (hpt₂ (a * b) d),
      mat_comp_of_forall_eq _ _ _ _ (pt a, (pt b, pt d))
        (fun p : (F.obj (single k ω a)).ι × ((F.obj (single k ω b)).ι × (F.obj (single k ω d)).ι) =>
          Prod.ext (hpt a p.1) (hpt₂ b d p.2)),
      mat_comp_of_forall_eq _ _ _ _ _ (hpt₂ a (b * d)),
      mat_whiskerRight, mat_whiskerLeft, mat_associator_hom, hc, hc, hc, hc] at h1
    rw [if_pos rfl, if_pos rfl, if_pos rfl] at h1
    change (ω.1 a b d : k) * c (a * b) d * c a b =
      c a (b * d) * c b d * (ω'.1 (f a) (f b) (f d) : k)
    calc (ω.1 a b d : k) * c (a * b) d * c a b = ω.1 a b d * (c a b * c (a * b) d) := by ring
      _ = ω'.1 (f a) (f b) (f d) * (c b d * c a (b * d)) := h1
      _ = _ := by ring

/-- The map between the groups of degrees that an equivalence induces is bijective. -/
theorem bijective_of_isEquivalence (F : VecG k ω ⥤ VecG k ω') [F.IsEquivalence] (f : G → H)
    (hF : ∀ g, Nonempty (F.obj (single k ω g) ≅ single k ω' (f g))) : Function.Bijective f := by
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · obtain ⟨i⟩ := hF a
    obtain ⟨j⟩ := hF b
    exact single_iso_iff.1 ⟨F.preimageIso (i ≪≫ eqToIso (congrArg (single k ω') hab) ≪≫ j.symm)⟩
  · have := F.preservesZeroMorphisms_of_isLeftAdjoint
    let e := F.objObjPreimageIso (single k ω' x)
    have : Simple (F.obj (F.objPreimage (single k ω' x))) := Simple.of_iso e
    have : Simple (F.objPreimage (single k ω' x)) := F.simple_of_simple_obj _
    obtain ⟨i, hi⟩ := exists_iso_single_of_simple (F.objPreimage (single k ω' x))
    obtain ⟨j⟩ := hF (Obj.deg _ i)
    exact ⟨_, single_iso_iff.1 ⟨j.symm ≪≫ F.mapIso (asIso (incl _ i)) ≪≫ e⟩⟩

/-- A homomorphism `f` from `G` to `H` and a 2-cochain `μ` by which `ω` and `f^* ω'` differ give a
linear monoidal functor from `Vec_G^ω` to `Vec_H^ω'` with `F δ_g = δ_{f g}`.  It is an equivalence
exactly when `f` is bijective. -/
theorem exists_monoidal_functor (f : G →* H) (μ : G → G → kˣ)
    (h : ∀ a b c, ω.1 a b c * μ (a * b) c * μ a b =
      μ a (b * c) * μ b c * ω'.1 (f a) (f b) (f c)) :
    ∃ (F : VecG k ω ⥤ VecG k ω') (_ : F.Monoidal), F.Additive ∧ F.Linear k ∧
      (∀ g, F.obj (single k ω g) = single k ω' (f g)) ∧
        (F.IsEquivalence ↔ Function.Bijective f) := by
  have h' : ∀ a b c, (mulCocycles₃.comap f ω').1 a b c * μ b c * μ a (b * c) =
      ω.1 a b c * μ a b * μ (a * b) c := fun a b c => by
    rw [mulCocycles₃.comap_apply, mul_right_comm (ω.1 a b c), h, mul_comm _ (ω'.1 _ _ _),
      mul_assoc, mul_comm (μ b c)]
  let _ := relabelMonoidal μ h'
  let φ := CocycleHom.ofComap f ω'
  let F : VecG k ω ⥤ VecG k ω' := relabel (mulCocycles₃.comap f ω') ⋙ pushforward φ
  refine ⟨F, inferInstance, inferInstance, inferInstance, fun _ => rfl,
    fun _ => bijective_of_isEquivalence F f fun g => ⟨Iso.refl (single k ω' (f g))⟩, fun hf => ?_⟩
  have := pushforward_full φ hf.1
  have : (pushforward φ).EssSurj :=
    ⟨fun X => (essImage_pushforward_iff φ X).2 fun i => hf.2 (X.deg i)⟩
  have : (pushforward φ).IsEquivalence := { }
  infer_instance

/-- **The classification of the categories `Vec_G^ω`.**  Two of them are tensor equivalent exactly
when some isomorphism `f` of the groups carries one cocycle to the other up to the coboundary of a
2-cochain `μ`. -/
theorem isTensorEquivalent_iff :
    IsTensorEquivalent k (VecG k ω) (VecG k ω') ↔
      ∃ (f : G ≃* H) (μ : G → G → kˣ), ∀ a b c, ω.1 a b c * μ (a * b) c * μ a b =
        μ a (b * c) * μ b c * ω'.1 (f a) (f b) (f c) := by
  constructor
  · rintro ⟨F, hm, ⟨_, _, -⟩, hE⟩
    obtain ⟨f, μ, hf, h⟩ := exists_hom_cochain F
    exact ⟨MulEquiv.ofBijective f (bijective_of_isEquivalence F f hf), μ, h⟩
  · rintro ⟨f, μ, h⟩
    obtain ⟨F, hm, _, _, -, hF⟩ := exists_monoidal_functor f.toMonoidHom μ h
    have := hF.2 f.bijective
    exact ⟨F, hm, IsTensorFunctor.of_isEquivalence F, this⟩

end Checks.GradedVectorSpaces
