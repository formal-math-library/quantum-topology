import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionPush
import Canon.Lemmas.CategoryTheory.Monoidal.StrictPullback

/-!
# Convolution products on a part

In the setting of `Convolution.lean` the convolution product of two objects over `U` has a universal
arrow from their exterior product, natural in the first object.  If `V` is a part of `U` closed
under multiplication and under factors, then the restriction of a convolution product to `V` depends
only on that of the first factor.  So products with a morphism that splits over `V` split there.
Here the pullbacks are strict.

## Main results

* `CategoryTheory.exists_convolutionArrow`: the universal arrows.
* `CategoryTheory.isSplitMono_map_whiskerRight`: morphisms that split on a part.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory GradedSystem Functor.LaxMonoidal

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜) {U : S}

variable [CartesianMonoidalCategory S] [MonObj U] {D : Type*} [Category* D] (E' : D ⥤ 𝒜 U)
  [BraidedCategory S] [IsCommMonObj U] [E'.IsEquivalence] [HasConvolution F U]

attribute [local instance] Hom.monoid Hom.commMonoid

/-- **Convolution products have universal arrows** from exterior products, natural in the first
factor. -/
theorem exists_convolutionArrow (Y : D) {m : U ⊗ U ⟶ U}
    (hm : (fst U U ≫ 𝟙 U) * (snd U U ≫ 𝟙 U) = m) :
    letI := convolution F E'
    ∃ η : ∀ A : D, (F.map (fst U U)).obj (E'.obj A) ⊗ (F.map (snd U U)).obj (E'.obj Y) ⟶
        (F.map m).obj (E'.obj (A ⊗ Y)),
      (∀ A, (F.map m).IsUniversalArrowTo (η A)) ∧ ∀ {A A' : D} (φ : A ⟶ A'),
        (F.map (fst U U)).map (E'.map φ) ▷ (F.map (snd U U)).obj (E'.obj Y) ≫ η A' =
          η A ≫ (F.map m).map (E'.map (φ ▷ Y)) := by
  subst hm
  let := convolution F E'
  let ι := E' ⋙ overBase F U
  have : (Reflected.inclusion ι).Full := inferInstanceAs (toReflected ι).Full
  have : (Reflected.inclusion ι).Faithful := inferInstanceAs (toReflected ι).Faithful
  let adj := Reflected.adjunction ι
  let i := Reflected.inclusion ι
  let := adj.rightAdjointLaxMonoidal
  let t (A : D) : i.obj A ⊗ i.obj Y ⟶ i.obj (A ⊗ Y) := μ i A Y
  have ht (A N : D) : Function.Bijective fun g : A ⊗ Y ⟶ N => t A ≫ i.map g := by
    let m : (Reflected.reflection ι).obj (i.obj A ⊗ i.obj Y) ⟶ A ⊗ Y :=
      Functor.OplaxMonoidal.δ (Reflected.reflection ι) _ _ ≫ (adj.counit.app A ⊗ₘ adj.counit.app Y)
    have h₀ (B : D) : IsIso (adj.counit.app B) :=
      ((asIso (Reflected.adjunction ι).counit).app B).isIso_hom
    have : IsIso m := inferInstanceAs (IsIso (Functor.OplaxMonoidal.δ (Reflected.reflection ι) _ _ ≫
      (adj.counit.app A ⊗ₘ adj.counit.app Y)))
    have h : (fun g : A ⊗ Y ⟶ N => t A ≫ i.map g) = adj.homEquiv _ _ ∘ fun g => m ≫ g :=
      funext fun g => (adj.homEquiv_naturality_right m g).symm
    rw [h]
    exact (adj.homEquiv _ _).bijective.comp (((asIso m).homFromEquiv).symm.bijective)
  refine ⟨fun A => value (t A).hom.hom (fst U U, snd U U), fun A W => ?_, fun {A A'} φ => ?_⟩
  · let N := E'.objPreimage W
    have h : (fun g : A ⊗ Y ⟶ N => value (t A).hom.hom (fst U U, snd U U) ≫
          (F.map ((fst U U ≫ 𝟙 U) * (snd U U ≫ 𝟙 U))).map (E'.map g)) =
        (fun ψ => value ψ (fst U U, snd U U)) ∘ (represented F U).fullyFaithfulι.homEquiv ∘
          (tensorReflected ι).fullyFaithfulι.homEquiv ∘ fun g => t A ≫ i.map g :=
      funext fun g => (value_comp_overBase F (t A).hom.hom (E'.map g) (fst U U, snd U U)).symm
    have hb := (bijective_value (isUniversal_tensor_overBase (F := F) (E'.obj A) (E'.obj Y))
      (E'.obj N)).comp ((represented F U).fullyFaithfulι.homEquiv.bijective.comp
        ((tensorReflected ι).fullyFaithfulι.homEquiv.bijective.comp (ht A N)))
    have hb' := (congrArg Function.Bijective h).mpr hb
    let e := E'.objObjPreimageIso W
    refine (Function.Bijective.of_comp_iff _ ((Functor.FullyFaithful.ofFullyFaithful E').homEquiv
      (X := A ⊗ Y) (Y := N) |>.trans e.homToEquiv).bijective).1 ?_
    convert! ((F.map ((fst U U ≫ 𝟙 U) * (snd U U ≫ 𝟙 U))).mapIso e).homToEquiv.bijective.comp hb'
      using 1
    funext g
    exact (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _).symm
  · have h : i.map φ ▷ i.obj Y ≫ t A' = t A ≫ i.map (φ ▷ Y) := μ_natural_left i φ Y
    have h' := congrArg (fun f => value f.hom.hom (fst U U, snd U U)) h
    refine Eq.trans ?_ (h'.trans (value_comp_overBase F (t A).hom.hom (E'.map (φ ▷ Y))
      (fst U U, snd U U)))
    have h'' := congrArg (· ≫ value (t A').hom.hom (fst U U, snd U U))
      (tensorHom_id ((F.map (fst U U)).map (E'.map φ)) ((F.map (snd U U)).obj (E'.obj Y)))
    refine h''.symm.trans ?_
    exact (Category.assoc _ _ _).symm

/-- Naturally isomorphic functors split the same morphisms. -/
theorem IsSplitMono.map_of_iso {C C' : Type*} [Category* C] [Category* C'] {G G' : C ⥤ C'}
    (e : G ≅ G') {X Y : C} {f : X ⟶ Y} (h : IsSplitMono (G.map f)) : IsSplitMono (G'.map f) :=
  .mk' ⟨e.inv.app Y ≫ retraction (G.map f) ≫ e.hom.app X, by
    rw [e.inv.naturality_assoc, IsSplitMono.id_assoc, Iso.inv_hom_id_app]⟩

variable {F} in
/-- **Convolution products with a morphism that splits on a part** closed under multiplication and
under factors split there. -/
theorem isSplitMono_map_whiskerRight (hF : F.IsStrict) {V : S} {j : V ⟶ U} {m : U ⊗ U ⟶ U} {n : V ⊗ V ⟶ V}
    (hm : (fst U U ≫ 𝟙 U) * (snd U U ≫ 𝟙 U) = m) (hn : n ≫ j = (j ⊗ₘ j) ≫ m)
    (hj : ∀ {c : 𝒜 (U ⊗ U)} {e : 𝒜 U} {a : c ⟶ (F.map m).obj e}, (F.map m).IsUniversalArrowTo a →
      ∀ i : (F.map (j ⊗ₘ j)).obj ((F.map m).obj e) = (F.map n).obj ((F.map j).obj e),
        (F.map n).IsUniversalArrowTo ((F.map (j ⊗ₘ j)).map a ≫ eqToHom i)) :
    letI := convolution F E'
    ∀ {A A' : D} (φ : A ⟶ A') [IsSplitMono ((F.map j).map (E'.map φ))] (Y : D),
      IsSplitMono ((F.map j).map (E'.map (φ ▷ Y))) := by
  intro A A' φ hs Y
  let := convolution F E'
  obtain ⟨η, hη, hφ⟩ := exists_convolutionArrow F E' Y hm
  let G := F.map (j ⊗ₘ j)
  let W := (F.map (snd U U)).obj (E'.obj Y)
  let f := (F.map (fst U U)).map (E'.map φ)
  have h₁ : IsSplitMono (G.map f) :=
    .map_of_iso (G := F.map j ⋙ F.map (fst V V)) (G' := F.map (fst U U) ⋙ G)
      (F.comp rfl ≪≫ (F.comp (tensorHom_fst j j)).symm) (inferInstanceAs (IsSplitMono
        ((F.map (fst V V)).map ((F.map j).map (E'.map φ)))))
  have h₂ : IsSplitMono (G.map (f ▷ W)) :=
    .map_of_iso (G := G ⋙ tensorRight (G.obj W)) (G' := tensorRight W ⋙ G)
      (Functor.Monoidal.commTensorRight G W)
      (inferInstanceAs (IsSplitMono ((tensorRight (G.obj W)).map (G.map f))))
  let θ (B : D) := G.map (η B) ≫ (F.comp rfl).hom.app (E'.obj (B ⊗ Y)) ≫
    (F.comp hn).inv.app (E'.obj (B ⊗ Y))
  have hθ : θ A ≫ (F.map n).map ((F.map j).map (E'.map (φ ▷ Y))) = G.map (f ▷ W) ≫ θ A' := by
    have h₃ := (F.comp hn).inv.naturality (E'.map (φ ▷ Y))
    have h₄ := (F.comp (f := j ⊗ₘ j) (g := m) rfl).hom.naturality (E'.map (φ ▷ Y))
    dsimp only [Functor.comp_obj, Functor.comp_map] at h₃ h₄
    simp only [θ, Category.assoc]
    rw [← h₃, ← reassoc_of% h₄, ← Functor.map_comp_assoc, ← hφ, Functor.map_comp_assoc]
  have hu (B : D) : (F.map n).IsUniversalArrowTo (θ B) := by
    obtain ⟨i, hi⟩ := hF.exists_square hn (E'.obj (B ⊗ Y))
    simp only [θ, hi]
    exact hj (hη B) i
  obtain ⟨ρ, hρ⟩ := (hu A' _).2 (retraction (G.map (f ▷ W)) ≫ θ A)
  refine .mk' ⟨ρ, (hu A _).1 ?_⟩
  refine (congrArg (θ A ≫ ·) ((F.map n).map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ (F.map n).map ρ) hθ).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (G.map (f ▷ W) ≫ ·) hρ).trans ((IsSplitMono.id_assoc _ _).trans ?_)
  exact ((congrArg (θ A ≫ ·) ((F.map n).map_id _)).trans (Category.comp_id _)).symm

end CategoryTheory

end
