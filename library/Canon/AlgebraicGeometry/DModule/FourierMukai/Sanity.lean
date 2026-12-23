import Canon.AlgebraicGeometry.DModule.FourierMukai
import Canon.Lemmas.ComplementaryLemmas.AffineZariski
import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.Affine
import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.LocalSystems
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.ShiftedUnit

namespace AlgebraicGeometry.SheafFormalism

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

universe v u v₁ u₁

section Laws

variable {C : Type u} [Category.{v} C] {F : SheafFormalism.{v, u, v₁, u₁} C}
  {J : GrothendieckTopology C} {Z W : C}

/-- The structure sheaf is a line bundle. -/
theorem exists_lineBundle_unit (Z : C) : ∃ L : F.LineBundle J Z, L.obj = 𝟙_ (F.D Z) :=
  ⟨⟨𝟙_ _, ⟨𝟙_ _, ⟨λ_ _⟩⟩, ⊤, J.top_mem Z, fun _ f _ ↦
    ⟨(Functor.Monoidal.εIso (F.pull f)).symm⟩⟩, rfl⟩

/-- Tensor products of line bundles are line bundles. -/
theorem exists_lineBundle_tensor (L M : F.LineBundle J Z) :
    ∃ N : F.LineBundle J Z, N.obj = L.obj ⊗ M.obj := by
  obtain ⟨L', ⟨l⟩⟩ := L.exists_inv
  obtain ⟨M', ⟨m⟩⟩ := M.exists_inv
  obtain ⟨S, hS, s⟩ := L.exists_cover
  obtain ⟨T, hT, t⟩ := M.exists_cover
  refine ⟨⟨L.obj ⊗ M.obj, ⟨M' ⊗ L', ⟨?_⟩⟩, S ⊓ T, J.intersection_covering hS hT, ?_⟩, rfl⟩
  · exact α_ _ _ _ ≪≫ whiskerLeftIso L.obj ((α_ _ _ _).symm ≪≫ whiskerRightIso m L' ≪≫ λ_ L') ≪≫ l
  · rintro U f ⟨hs, ht⟩
    obtain ⟨i⟩ := s f hs
    obtain ⟨j⟩ := t f ht
    exact ⟨(Functor.Monoidal.μIso (F.pull f) _ _).symm ≪≫ (i ⊗ᵢ j) ≪≫ λ_ _⟩

/-- The inverse of a line bundle is a line bundle. -/
theorem exists_lineBundle_inv (L : F.LineBundle J Z) {N : F.D Z} (e : L.obj ⊗ N ≅ 𝟙_ (F.D Z)) :
    ∃ M : F.LineBundle J Z, M.obj = N := by
  obtain ⟨S, hS, s⟩ := L.exists_cover
  refine ⟨⟨N, ⟨L.obj, ⟨β_ _ _ ≪≫ e⟩⟩, S, hS, fun U f hf ↦ ?_⟩, rfl⟩
  obtain ⟨i⟩ := s f hf
  exact ⟨(λ_ _).symm ≪≫ whiskerRightIso i.symm _ ≪≫ Functor.Monoidal.μIso (F.pull f) _ _ ≪≫
    (F.pull f).mapIso e ≪≫ (Functor.Monoidal.εIso (F.pull f)).symm⟩

/-- Inverse images of line bundles are line bundles. -/
theorem exists_lineBundle_pull (L : F.LineBundle J Z) (f : W ⟶ Z) :
    ∃ M : F.LineBundle J W, M.obj = (F.pull f).obj L.obj := by
  obtain ⟨L', ⟨l⟩⟩ := L.exists_inv
  obtain ⟨S, hS, s⟩ := L.exists_cover
  refine ⟨⟨(F.pull f).obj L.obj, ⟨(F.pull f).obj L', ⟨?_⟩⟩, S.pullback f, J.pullback_stable f hS,
    fun U g hg ↦ ?_⟩, rfl⟩
  · exact Functor.Monoidal.μIso (F.pull f) _ _ ≪≫ (F.pull f).mapIso l ≪≫
      (Functor.Monoidal.εIso (F.pull f)).symm
  · exact (s (g ≫ f) hg).map fun i ↦ ((F.pullComp rfl).app L.obj).symm ≪≫ i

/-- On a space whose only covering sieve is the maximal one, such as a point, every line bundle is
trivial. -/
theorem lineBundle_nonempty_iso_unit (hZ : ∀ S ∈ J Z, S = ⊤) (L : F.LineBundle J Z) :
    Nonempty (L.obj ≅ 𝟙_ (F.D Z)) := by
  obtain ⟨S, hS, s⟩ := L.exists_cover
  exact (s (𝟙 Z) (by simp [hZ S hS])).map fun i ↦ ((F.pullId Z).app L.obj).symm ≪≫ i

end Laws

section Affine

open ComplementaryLemmas ComplementaryLemmas.TensorComplexes

attribute [local instance] derivedMonoidal derivedSymmetric HasDerivedCategory.standard

/-- On the spectrum of a local ring every line bundle is trivial. -/
theorem affine_lineBundle_of_isLocalRing (R : CommRingCat.{0}) [IsLocalRing R]
    (L : affineFormalism.LineBundle affineZariskiTopology (op R)) :
    Nonempty (L.obj ≅ 𝟙_ (affineFormalism.D (op R))) :=
  lineBundle_nonempty_iso_unit (fun _ hS ↦ eq_top_of_mem_affineZariskiTopology R hS) L

/-- On a point every line bundle is trivial. -/
theorem affine_lineBundle_spec_rat
    (L : affineFormalism.LineBundle affineZariskiTopology (op (CommRingCat.of ℚ))) :
    Nonempty (L.obj ≅ 𝟙_ (affineFormalism.D (op (CommRingCat.of ℚ)))) :=
  have : IsLocalRing (CommRingCat.of ℚ) := inferInstanceAs (IsLocalRing ℚ)
  affine_lineBundle_of_isLocalRing _ L

/-- Exclusion: the shift `ℚ[1]` of the structure sheaf of a point has the inverse `ℚ[-1]`, but it is
no line bundle. -/
theorem affine_shift_not_lineBundle :
    (∃ N : affineFormalism.D (op (CommRingCat.of ℚ)), Nonempty
      ((kFlatQ ℚ).obj (shiftedUnit ℚ 1) ⊗ N ≅ 𝟙_ (affineFormalism.D (op (CommRingCat.of ℚ))))) ∧
    ∀ L : affineFormalism.LineBundle affineZariskiTopology (op (CommRingCat.of ℚ)),
      L.obj ≠ (kFlatQ ℚ).obj (shiftedUnit ℚ 1) := by
  refine ⟨⟨_, ⟨shiftedUnitInverse ℚ 1⟩⟩, fun L hL ↦ ?_⟩
  obtain ⟨e⟩ := affine_lineBundle_spec_rat L
  rw [hL] at e
  exact (isEmpty_shiftedUnit_iso ℚ one_ne_zero).false e

end Affine

section LocalSystems

open ComplementaryLemmas.LocalSystems

/-- The fibres of a line bundle of local systems are lines. -/
theorem localSystem_nonempty_fibre_iso {X : Cat.{0, 0}}
    (L : localSystemModel.LineBundle pointTopology X) (x : X) :
    Nonempty (L.obj.obj x ≅ 𝟙_ (ModuleCat.{0} ℚ)) := by
  obtain ⟨S, hS, s⟩ := L.exists_cover
  exact (s _ (hS x)).map fun i ↦ i.app ⟨⟨⟩⟩

/-- The transition maps of a line bundle of local systems are invertible. -/
theorem localSystem_isIso_map {X : Cat.{0, 0}}
    (L : localSystemModel.LineBundle pointTopology X) {x y : X} (f : x ⟶ y) :
    IsIso (L.obj.map f) := by
  obtain ⟨N, ⟨e⟩⟩ := L.exists_inv
  let e' (z : X) : L.obj.obj z ⊗ N.obj z ≅ 𝟙_ (ModuleCat.{0} ℚ) := e.app z
  have i (z : X) : N.obj z ≅ 𝟙_ (ModuleCat.{0} ℚ) :=
    (λ_ _).symm ≪≫ whiskerRightIso (localSystem_nonempty_fibre_iso L z).some.symm _ ≪≫ e' z
  have h (z : X) : L.obj.map f = (ρ_ _).inv ≫ L.obj.obj x ◁ (i z).inv ≫ L.obj.map f ▷ N.obj z ≫
      L.obj.obj y ◁ (i z).hom ≫ (ρ_ _).hom := by
    rw [whisker_exchange_assoc]
    simp
  have hf : (L.obj.map f ⊗ₘ N.map f) ≫ (e' y).hom = (e' x).hom :=
    (e.hom.naturality f).trans (Category.comp_id _)
  have : IsIso (L.obj.map f ⊗ₘ N.map f) := by
    rw [← Iso.eq_comp_inv] at hf
    rw [hf]
    infer_instance
  have : Mono (L.obj.map f ▷ N.obj x) :=
    mono_of_mono_fac (tensorHom_def (L.obj.map f) (N.map f)).symm
  have : Epi (L.obj.map f ▷ N.obj y) :=
    epi_of_epi_fac (tensorHom_def' (L.obj.map f) (N.map f)).symm
  have : Mono (L.obj.map f) := by
    rw [h x]
    infer_instance
  have : Epi (L.obj.map f) := by
    rw [h y]
    infer_instance
  exact isIso_of_mono_of_epi _

/-- The universal line bundle on the product of the space of the two characters of the group
`{1, -1}` with the classifying space of this group. -/
noncomputable def cartierLineBundle : localSystemModel.LineBundle pointTopology (Y₁ ⊗ Y₂) where
  obj := dualityKernel
  exists_inv := ⟨dualityKernel, ⟨dualityKernelSquare⟩⟩
  exists_cover := exists_cover_of_iso (X := Y₁ ⊗ Y₂) dualityKernel fun _ ↦ Iso.refl _

/-- The universal line bundle sends a family of vector spaces `V_a`, indexed by the characters, to
their sum, on which the group acts on `V_a` through `a`. -/
theorem nonempty_fourierMukai_cartier_iso :
    Nonempty (fourierMukai cartierLineBundle ≅ gradedToRep) :=
  ⟨Functor.isoWhiskerLeft (localSystemModel.pull (fst Y₁ Y₂) ⋙
    (localSystemModel.tensor (Y₁ ⊗ Y₂)).obj dualityKernel) (pushSndIso Bool _) ≪≫
      fmExplicitIso⟩

/-- The universal line bundle is of Fourier–Mukai type: families of vector spaces indexed by the
characters are the representations of the group. -/
theorem isFourierMukaiType_cartier : IsFourierMukaiType cartierLineBundle where
  continuous := continuous_pushSnd Bool _
  isEquivalence := by
    obtain ⟨e⟩ := nonempty_fourierMukai_cartier_iso
    exact (Functor.isEquivalence_iff_of_iso e).mpr (inferInstanceAs gradedToRep.IsEquivalence)

/-- Exclusion: no line bundle on the product of two points with a point is of Fourier–Mukai type. -/
theorem not_isFourierMukaiType_bool
    (L : localSystemModel.LineBundle pointTopology (Y₁ ⊗ Cat.of (Discrete PUnit.{1}))) :
    ¬ IsFourierMukaiType L :=
  fun h ↦ not_isEquivalence _ h.isEquivalence

end LocalSystems

end AlgebraicGeometry.SheafFormalism
