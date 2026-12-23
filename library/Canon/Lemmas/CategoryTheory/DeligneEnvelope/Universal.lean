/-
Every Deligne category is the Karoubi envelope of the additive envelope of the partition category.
-/
import Canon.CategoryTheory.Monoidal.Semisimplification.Deligne
import Canon.Lemmas.CategoryTheory.KaroubiExtension
import Canon.Lemmas.CategoryTheory.MatLift
import Canon.Lemmas.CategoryTheory.PartitionDiagram.Monoidal

/-!
# A Deligne category is the envelope of the partition category

Let `R` be a structure `DeligneCategory k t`, with generating object `V`.

* `DeligneCategory.basis_identity`: the basis vector of the identity diagram is the identity of
  `V^{⊗n}`.
* `DeligneCategory.fromPre`: the functor from the partition category `DeligneCategory.Pre k t`
  to `R.D` that sends `[n]` to `V^{⊗n}` and a combination of diagrams to the same combination of
  the basis vectors. It is additive and fully faithful.
* `DeligneCategory.fromEnvelope`: the extension of `fromPre` to the Karoubi envelope of the
  additive envelope of the partition category. It is an additive equivalence
  (`fromEnvelope_isEquivalence`), because every object of `R.D` is a summand of a direct sum of
  tensor powers of `V`, and it restricts to `fromPre` on the partition category
  (`fromEnvelopeIso`).
* `DeligneCategory.exists_equivalence_envelope`: these facts in one statement that does not
  name the functors.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory

universe w u

namespace CategoryTheory.DeligneCategory

variable {k : Type w} [Field k] {t : k} (R : DeligneCategory.{w, u} k t)

/-- The basis vector of the identity diagram is the identity of the tensor power. -/
theorem basis_identity (n : ℕ) :
    R.basis n n (PartitionDiagram.identity n) = 𝟙 (tensorPow R.V n) := by
  have h : Linear.leftComp k (tensorPow R.V n) (R.basis n n (PartitionDiagram.identity n)) =
      LinearMap.id :=
    (R.basis n n).ext fun p => by
      rw [Linear.leftComp_apply, R.basis_comp, PartitionDiagram.identity_loops, pow_zero,
        one_smul, PartitionDiagram.identity_comp, LinearMap.id_apply]
  have := LinearMap.congr_fun h (𝟙 (tensorPow R.V n))
  rwa [Linear.leftComp_apply, Category.comp_id, LinearMap.id_apply] at this

/-- The functor from the partition category `P(t)` to a Deligne category: the object `[n]`
goes to `V^{⊗n}` and a combination of diagrams to the same combination of the basis vectors. -/
noncomputable def fromPre : DeligneCategory.Pre k t ⥤ R.D where
  obj X := tensorPow R.V X.n
  map {X Y} f := Finsupp.linearCombination k (R.basis X.n Y.n) f
  map_id X := by
    rw [WeightedPartitionCategory.id_def, Finsupp.linearCombination_single, one_smul,
      basis_identity]
  map_comp {X Y Z} f g := by
    induction f using Pre.hom_induction with
    | zero => rw [Limits.zero_comp, map_zero, map_zero, Limits.zero_comp]
    | add f f' hf hf' => rw [Preadditive.add_comp, map_add, map_add, hf, hf', Preadditive.add_comp]
    | single p a =>
      induction g using Pre.hom_induction with
      | zero => rw [Limits.comp_zero, map_zero, map_zero, Limits.comp_zero]
      | add g g' hg hg' =>
        rw [Preadditive.comp_add, map_add, map_add, hg, hg', Preadditive.comp_add]
      | single q b =>
        rw [Pre.single_comp_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, Finsupp.linearCombination_single, Linear.smul_comp,
          Linear.comp_smul, R.basis_comp, smul_smul, smul_smul]
        congr 1
        ring

/-- The functor `fromPre` from the partition category to a Deligne category is additive. -/
instance fromPre_additive : (fromPre R).Additive where
  map_add := map_add _ _ _

/-- The functor from the partition category is bijective on morphisms: the diagrams are a
basis of the morphisms between the tensor powers. -/
theorem fromPre_map_bijective (X Y : DeligneCategory.Pre k t) :
    Function.Bijective ((fromPre R).map : (X ⟶ Y) → _) := by
  have h : ((fromPre R).map : (X ⟶ Y) → _) = (R.basis X.n Y.n).repr.symm :=
    funext fun f => ((R.basis X.n Y.n).repr_symm_apply f).symm
  rw [h]
  exact (R.basis X.n Y.n).repr.symm.bijective

/-- The functor `fromPre` is faithful: it is injective on morphisms. -/
instance fromPre_faithful : (fromPre R).Faithful :=
  ⟨fun h => (fromPre_map_bijective R _ _).1 h⟩

/-- The functor `fromPre` is full: it is surjective on morphisms. -/
instance fromPre_full : (fromPre R).Full :=
  ⟨(fromPre_map_bijective R _ _).2⟩

/-- The functor from the Karoubi envelope of the additive envelope of the partition category
`P(t)` to a Deligne category that extends `fromPre`. -/
noncomputable def fromEnvelope : Karoubi (Mat_ (DeligneCategory.Pre k t)) ⥤ R.D :=
  haveI := R.isIdempotentComplete
  (functorExtension _ _).obj (Mat_.lift' (fromPre R))

/-- The functor from the envelope of the partition category is an equivalence: it is fully
faithful because the diagrams are a basis, and every object is a summand of a sum of tensor
powers of `V`. -/
theorem fromEnvelope_isEquivalence : (fromEnvelope R).IsEquivalence := by
  have := R.isIdempotentComplete
  refine functorExtension_obj_isEquivalence _ fun Y => ?_
  obtain ⟨r, e, i, π, h⟩ := R.retract Y
  exact ⟨(⟨Fin r, fun j => ⟨e j⟩⟩ : Mat_ (DeligneCategory.Pre k t)), i, π, h⟩

/-- The functor from the envelope of the partition category is additive. -/
theorem fromEnvelope_additive : (fromEnvelope R).Additive :=
  haveI := R.isIdempotentComplete
  functorExtension_obj_additive _

/-- The functor from the envelope of the partition category restricts to `fromPre` on the
partition category. -/
noncomputable def fromEnvelopeIso :
    Mat_.embedding (DeligneCategory.Pre k t) ⋙ toKaroubi _ ⋙ fromEnvelope R ≅ fromPre R :=
  haveI := R.isIdempotentComplete
  Functor.isoWhiskerLeft _ (toKaroubiCompFunctorExtensionObjIso (Mat_.lift' (fromPre R))) ≪≫
    Mat_.embeddingLift'Iso (fromPre R)

/-- Every Deligne category is the envelope of the partition category: there is an additive
equivalence from the Karoubi envelope of the additive envelope of `P(t)` that sends the object
`[n]` to `V^{⊗n}`, and a combination of diagrams to the same combination of the basis vectors,
up to a family of isomorphisms. -/
theorem exists_equivalence_envelope :
    ∃ (F : Karoubi (Mat_ (DeligneCategory.Pre k t)) ⥤ R.D)
      (e : ∀ n : ℕ, F.obj ((toKaroubi _).obj ((Mat_.embedding _).obj ⟨n⟩)) ≅ tensorPow R.V n),
      F.IsEquivalence ∧ F.Additive ∧ ∀ (n m : ℕ) (f : PartitionDiagram n m →₀ k),
        F.map ((toKaroubi _).map ((Mat_.embedding _).map
          (f : (⟨n⟩ : DeligneCategory.Pre k t) ⟶ ⟨m⟩))) =
          (e n).hom ≫ Finsupp.linearCombination k (R.basis n m) f ≫ (e m).inv :=
  ⟨fromEnvelope R, fun n => (fromEnvelopeIso R).app ⟨n⟩, fromEnvelope_isEquivalence R,
    fromEnvelope_additive R, fun n m f =>
      ((Iso.eq_comp_inv ((fromEnvelopeIso R).app ⟨m⟩)).2
        ((fromEnvelopeIso R).hom.naturality (X := ⟨n⟩) (Y := ⟨m⟩) f)).trans
        (Category.assoc _ _ _)⟩

end CategoryTheory.DeligneCategory
