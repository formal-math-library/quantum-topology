import Canon.Lemmas.ComplementaryLemmas.EquivariantNorm.TensorPower
import Canon.Lemmas.ComplementaryLemmas.UnderlyingCategory
import Canon.Lemmas.Checks.InfinityCat.SymmetricMonoidalOperad
import Canon.Lemmas.InfinityCat.NerveHomotopyLift
import Canon.AlgebraicTopology.Spectrum.Tate.Diagonal

/-!
# The symmetric monoidal ∞-category of rational vector spaces

## Main definitions

* `ComplementaryLemmas.EquivariantNorm.vectorSpaces`: the finite families of vector spaces over `ℚ`, over
  the finite pointed sets.
* `ComplementaryLemmas.EquivariantNorm.vectIso`: its underlying ∞-category is the nerve of the category of
  vector spaces.
* `ComplementaryLemmas.EquivariantNorm.tensorPowers`: the tensor powers with the permutations of their
  factors.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open SSet hiding Fam
open InfinityCat FoundationalLemmas.TensorPresentable.RatVect

noncomputable section

namespace ComplementaryLemmas.EquivariantNorm

/-- The finite families of vector spaces over `ℚ`, over the finite pointed sets. -/
def vectorSpaces : nerve Fam ⟶ finPointedNerve.{1} :=
  FoundationalLemmas.TensorPresentable.RatVect.proj ≫ nfinIso.hom

theorem isSymmetricMonoidalInfinityCategory_vectorSpaces :
    IsSymmetricMonoidalInfinityCategory vectorSpaces :=
  Checks.SymmetricMonoidalOperad.isSymmetricMonoidal_iff.1 inferInstance

theorem isCocartesianEdge_of_isUniversal {X Y : Fam} (f : X ⟶ Y) (hf : f.IsUniversal) :
    IsCocartesianEdge vectorSpaces (ComposableArrows.mk₁ f) :=
  isCocartesianEdge_of_iso (Iso.refl _) nfinIso (Category.id_comp _)
    (isCoCartesianEdge_of_universal f hf)

/-- The category of vector spaces is the underlying ∞-category. -/
def vectIso : nerve Vect ≅ underlyingCategory vectorSpaces :=
  underlyingIso ≪≫ underlyingCategoryIso _

theorem vectIso_hom_ι : vectIso.hom ≫ underlyingι vectorSpaces = nerveMap single :=
  (Category.assoc _ _ _).trans ((congrArg (underlyingIso.hom ≫ ·)
    (pullback.lift_fst _ _ _)).trans underlyingIso_hom_ι)

theorem vectIso_inv_comp : vectIso.inv ≫ nerveMap single = underlyingι vectorSpaces := by
  rw [Iso.inv_comp_eq, vectIso_hom_ι]

variable {G : Type 1} [Group G] {n : ℕ} (ρ : G →* Equiv.Perm (Fin n))

/-- A pair of simplices of two nerves is a simplex of the nerve of the product. -/
def nervePair : nerve (SingleObj G) ⊗ nerve Vect ⟶ nerve (SingleObj G × Vect) where
  app _ := ↾fun s => s.1.prod' s.2

/-- The pairs of a simplex of the nerve of the group and a simplex of the underlying ∞-category. -/
def pairs : nerve (SingleObj G) ⊗ underlyingCategory vectorSpaces ⟶ nerve (SingleObj G × Vect) :=
  (nerve (SingleObj G) ◁ vectIso.inv) ≫ nervePair

/-- A vector space with the one object of the group. -/
abbrev atBase : Vect ⥤ SingleObj G × Vect :=
  Functor.prod' ((Functor.const _).obj (SingleObj.star G)) (𝟭 _)

/-- The tuple `(V, …, V)`. -/
abbrev diagonal (n : ℕ) : Vect ⥤ (Fin n → Vect) :=
  Functor.pi' fun _ => 𝟭 _

theorem atBase_comp_copies : atBase ⋙ copies ρ = diagonal n ⋙ fam n := by
  have h (i : Fin n) : some (ρ 1 i) = some i :=
    congrArg (fun e : Equiv.Perm (Fin n) => some (e i)) (map_one ρ)
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun V W f => heq_of_eq (hom_ext (funext h)
    fun j (x : Over (fun i => some (ρ 1 i)) j → V) => congrArg (fun i => f.hom (x i))
      (eq_placeBefore ρ 1 j ⟨j, h j⟩).symm)

theorem lift_const_pairs {D : Type 1} [Category.{0} D] (F : SingleObj G × Vect ⥤ D) :
    lift (SSet.const (baseVertex G)) (𝟙 (underlyingCategory vectorSpaces)) ≫
      pairs ≫ nerveMapLift F = vectIso.inv ≫ nerveMap (atBase ⋙ F) := by
  rfl

theorem evalTransformation_comp (i : Fin n) : nerveHomotopy (evalTransformation n i) ≫
    vectorSpaces = snd _ _ ≫ SSet.yonedaEquiv.symm (finStarEdge (FinPointed.proj n i)) := by
  refine ((congrArg (· ≫ nfinIso.hom) (nerveHomotopy_comp_nerveMap _ _ _
    (transformationFunctor_comp_index (FinPtd.rho.{1} n i) (evalTransformation n i)
      fun _ => rfl))).trans (Category.assoc _ _ _)).trans (congrArg (snd _ _ ≫ ·) ?_)
  exact (yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm (nfinIso_hom_rho n i))

theorem component_whiskerRight {A K X : SSet.{1}} (f : A ⟶ K) (H : K ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) :
    lift (SSet.const a) (𝟙 Δ[1]) ≫ (f ▷ Δ[1]) ≫ H =
      lift (SSet.const (f.app _ a)) (𝟙 Δ[1]) ≫ H := by
  rw [← Category.assoc, lift_whiskerRight, const_comp]

/-- The tensor powers `V ⊗ ⋯ ⊗ V` with the permutations of their factors. -/
def tensorPowers : EquivariantTensorProduct vectorSpaces ρ
    fun _ => 𝟙 (underlyingCategory vectorSpaces) where
  tuple := pairs ≫ nerveMapLift (copies ρ)
  tensor := pairs ≫ nerveMapLift (tensorPower ρ) ≫ vectIso.hom
  invariant _ _ := rfl
  tuple_proj := rfl
  tuple_equiv g a := by
    obtain ⟨V, hV⟩ := nerveEquiv.symm.surjective (vectIso.inv.app _ a)
    obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective g
    have h : SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g))
      (SSet.const a) ≫ pairs ≫ nerveMapLift (copies ρ)) = ComposableArrows.mk₁
        ((copies ρ).map ((g, 𝟙 V) : (x, V) ⟶ (y, V))) := by
      rw [pairs, Category.assoc, lift_whiskerLeft_assoc, const_comp, ← hV]
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [h]
    exact isCocartesianEdge_of_isUniversal _
      (isUniversal_copies_map ρ _ Function.bijective_id)
  componentTransport i := ((vectIso.inv ≫ nerveMap (diagonal n)) ▷ Δ[1]) ≫
    nerveHomotopy (evalTransformation n i)
  componentTransport_spec i := by
    refine ⟨?_, ?_, ?_, fun a => ?_⟩
    · change ι₀ ≫ _ = _
      rw [ι₀_comp_assoc, ι₀_nerveHomotopy, lift_const_pairs, atBase_comp_copies]
      rfl
    · change ι₁ ≫ _ = _
      rw [ι₁_comp_assoc, ι₁_nerveHomotopy, Category.id_comp, ← vectIso_inv_comp]
      rfl
    · rw [Category.assoc, evalTransformation_comp, whiskerRight_snd_assoc]
    · rw [component_whiskerRight]
      obtain ⟨V, hV⟩ := nerveEquiv.symm.surjective ((vectIso.inv ≫ nerveMap (diagonal n)).app _ a)
      rw [← hV, component_nerveHomotopy]
      exact isCocartesianEdge_of_isUniversal _ (isUniversal_evalHom i V)
  foldTransport := (pairs ▷ Δ[1]) ≫ nerveHomotopyLift (toTensorPower ρ)
  foldTransport_spec := by
    refine ⟨?_, ?_, fun a => ?_⟩
    · change ι₀ ≫ _ = _
      rw [ι₀_comp_assoc, ι₀_nerveHomotopyLift]
    · change ι₁ ≫ _ = _
      rw [ι₁_comp_assoc, ι₁_nerveHomotopyLift, Category.assoc, Category.assoc, vectIso_hom_ι]
      rfl
    · obtain ⟨V, hV⟩ := nerveEquiv.symm.surjective (pairs.app _ a)
      rw [component_whiskerRight, ← hV, component_nerveHomotopyLift]
      exact ⟨ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl rfl),
        isCocartesianEdge_of_isUniversal _ (isUniversal_toTensorPower ρ V)⟩

end ComplementaryLemmas.EquivariantNorm
