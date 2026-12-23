/-
The labels of the Crane–Yetter state space are the simple objects of the category.
-/
import Canon.CraneYetter.StateSpace
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.TensorCat.Modular

/-!
# The labels of the Crane–Yetter state space

The state space is taken for a premodular category, which is abelian, as the categories of Crane,
Kauffman and Yetter are. There `CraneYetter.IsSimpleLabelling` says what the source says:

* `CraneYetter.isSimpleLabelling_iff_of_isPremodular`: in a premodular category over an
  algebraically closed field, the setting of the theorem about the state space, the labels represent
  the isomorphism classes of the objects with scalar endomorphisms.
* `CraneYetter.isSimpleLabelling_iff_exists_iso_biproduct`: in a category with kernels and finite
  direct sums, every object is a finite direct sum of labels, the endomorphisms of a label are the
  scalars, and there are no nonzero maps between different labels.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

namespace CraneYetter

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {I : Type*}

/-- A premodular category is abelian, and over an algebraically closed field its labels are the
simple objects in the source's sense, one in each isomorphism class: their endomorphisms are the
scalars, and every object with this property is isomorphic to exactly one of them. -/
theorem isSimpleLabelling_iff_of_isPremodular [IsAlgClosed k] (hC : IsPremodular k θ) (S : I → C) :
    IsSimpleLabelling k θ S ↔ (∀ a, Module.finrank k (S a ⟶ S a) = 1) ∧
      ∀ X : C, Module.finrank k (X ⟶ X) = 1 → ∃! a, Nonempty (X ≅ S a) := by
  have := hC.1
  constructor
  · rintro ⟨-, -, -, -, hinj, hsurj, hend⟩
    refine ⟨hend, fun X hX => ?_⟩
    obtain ⟨a, ⟨e⟩⟩ := hsurj X (simple_of_finrank_end_eq_one k X hX)
    exact ⟨a, ⟨e⟩, fun b ⟨e'⟩ => hinj b a ⟨e'.symm ≪≫ e⟩⟩
  · rintro ⟨hend, h⟩
    refine ⟨hC.2, ⟨IsMultitensor.monoidalPreadditiveB k, IsMultitensor.monoidalLinear⟩,
      inferInstance, fun a => simple_of_finrank_end_eq_one k (S a) (hend a),
      fun a b ⟨e⟩ => (h (S a) (hend a)).unique ⟨Iso.refl _⟩ ⟨e⟩, fun X hX => ?_, hend⟩
    obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
    exact (h X (finrank_endomorphism_simple_eq_one k X)).exists

/-- In a category with kernels and finite direct sums, so in every abelian one, the condition says
that the category is ribbon with bilinear tensor product, every object is a finite direct sum of
labels, the endomorphisms of a label are the scalars, and there are no nonzero maps between
different labels. -/
theorem isSimpleLabelling_iff_exists_iso_biproduct [HasKernels C] [HasFiniteBiproducts C]
    (S : I → C) :
    IsSimpleLabelling k θ S ↔ IsRibbon θ ∧ (∃ _ : MonoidalPreadditive C, MonoidalLinear k C) ∧
      (∀ a, Module.finrank k (S a ⟶ S a) = 1) ∧ (∀ a b, a ≠ b → ∀ f : S a ⟶ S b, f = 0) ∧
        ∀ X : C, ∃ (n : ℕ) (l : Fin n → I), Nonempty (X ≅ ⨁ fun i => S (l i)) := by
  constructor
  · rintro ⟨hθ, hlin, hss, hS, hinj, hsurj, hend⟩
    refine ⟨hθ, hlin, hend, fun a b hab f => ?_, fun X => ?_⟩
    · by_contra hf
      have := isIso_of_hom_simple hf
      exact hab (hinj a b ⟨asIso f⟩)
    · obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := hss.isSemisimpleObject X
      choose l e' using fun i => hsurj (T i) (hT i)
      exact ⟨n, l, ⟨e ≪≫ biproduct.uniqueUpToIso _ hb ≪≫ biproduct.mapIso fun i => (e' i).some⟩⟩
  · rintro ⟨hθ, hlin, hend, hzero, hsum⟩
    have hid : ∀ a, 𝟙 (S a) ≠ 0 := fun a h => by
      have := Module.nontrivial_of_finrank_pos ((hend a).symm ▸ one_pos)
      obtain ⟨f, hf⟩ := exists_ne (0 : S a ⟶ S a)
      exact hf (by rw [← Category.comp_id f, h, comp_zero])
    have hsimple : ∀ a, Simple (S a) := by
      refine fun a => ⟨fun {Y} f _ => ⟨fun _ h0 => hid a ?_, fun hf => ?_⟩⟩
      · exact (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h0).trans comp_zero)
      obtain ⟨n, l, ⟨e⟩⟩ := hsum Y
      obtain ⟨i, hi⟩ : ∃ i, biproduct.ι (fun i => S (l i)) i ≫ e.inv ≫ f ≠ 0 := by
        by_contra! h
        exact hf ((cancel_epi e.inv).1 (biproduct.hom_ext' _ _ fun i => by simp [h i]))
      obtain rfl : l i = a := by
        by_contra h
        exact hi (hzero _ _ h _)
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hi).1 (hend _) (𝟙 _)
      have : IsSplitEpi f := ⟨⟨⟨c • (biproduct.ι (fun i => S (l i)) i ≫ e.inv), by simpa using hc⟩⟩⟩
      exact isIso_of_mono_of_isSplitEpi f
    refine ⟨hθ, hlin, ⟨fun X => ?_⟩, hsimple, fun a b ⟨e⟩ => ?_, fun X hX => ?_, hend⟩
    · obtain ⟨n, l, e⟩ := hsum X
      exact ⟨n, _, biproduct.bicone _, fun i => hsimple (l i), ⟨biproduct.isBilimit _⟩, e⟩
    · by_contra hab
      exact hid a (by rw [← e.hom_inv_id, hzero a b hab e.hom, zero_comp])
    · obtain ⟨n, l, ⟨e⟩⟩ := hsum X
      obtain ⟨i, hi⟩ := exists_iso_of_simple_of_bicone _ (biproduct.isBilimit _) e
      exact ⟨l i, hi⟩

end CraneYetter
