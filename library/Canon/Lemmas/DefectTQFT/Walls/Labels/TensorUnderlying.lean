/-
Tensor products over label algebras, on underlying objects.
-/
import Canon.Lemmas.Bimod.TensorPi
import Canon.Lemmas.DefectTQFT.Walls.Labels.BimodulesUnderlying

/-!
# Tensor products over label algebras, on underlying objects

The product of two bimodules between label algebras is a quotient of the tensor product of their
underlying objects by `DefectTQFT.Walls.labelπ`, compatibly with whiskerings, associators and
unitors.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [IsIdempotentComplete E] [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}
  [RightRigidCategory E] [PivotalCategoryB E] {F G H K : WallLabel A B}

/-- A morphism of bimodules between label algebras, as a morphism of bimodules. -/
def carrierMap {M N : Bimod (labelMon hA hB F) (labelMon hA hB G)} (f : M ⟶ N) :
    carrier M ⟶ carrier N :=
  f.hom

/-- Morphisms of bimodules between label algebras agree when their underlying morphisms do. -/
theorem hom_ext_carrierMap {M N : Bimod (labelMon hA hB F) (labelMon hA hB G)} {f g : M ⟶ N}
    (h : (carrierMap f).hom = (carrierMap g).hom) : f = g :=
  Bimod.hom_ext _ _ (Bimod.hom_ext _ _ h)

variable [HasCoequalizers (BimodulesOverPair hA hB)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (M : Bimod (labelMon hA hB F) (labelMon hA hB G))
  (N : Bimod (labelMon hA hB G) (labelMon hA hB H))

/-- The quotient morphism of the product, as a morphism of bimodules. -/
noncomputable def carrierπ :
    tensor hA hB (carrier M) (carrier N) ⟶ carrier (M.tensorBimod N) :=
  Bimod.tensorπ M N

/-- The quotient morphism from the product of the underlying objects. -/
noncomputable def labelπ : (carrier M).X ⊗ (carrier N).X ⟶ (carrier (M.tensorBimod N)).X :=
  proj hA hB (carrier M) (carrier N) ≫ (carrierπ M N).hom

/-- The quotient morphism coequalizes the actions of the middle label. -/
theorem labelπ_condition :
    underlyingActRight M ▷ (carrier N).X ≫ labelπ M N =
      (α_ _ _ _).hom ≫ (carrier M).X ◁ underlyingActLeft N ≫ labelπ M N := by
  have h : (tensorMap hA hB (carrierActRight M) (𝟙 (carrier N)) ≫ carrierπ M N).hom =
      ((assocIso hA hB (carrier M) (labelBimod G.algebra) (carrier N)).hom ≫
        tensorMap hA hB (𝟙 (carrier M)) (carrierActLeft N) ≫ carrierπ M N).hom :=
    congrArg Bimod.Hom.hom (Bimod.tensorπ_condition M N)
  have h2 := congrArg (fun f => proj hA hB (carrier M) (labelBimod G.algebra) ▷ (carrier N).X ≫
    proj hA hB (tensor hA hB (carrier M) (labelBimod G.algebra)) (carrier N) ≫ f) h
  rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom', proj_assocIso_assoc,
    proj_tensorMap_assoc, proj_tensorMap_assoc, Bimod.id_hom', Bimod.id_hom', tensorHom_id,
    id_tensorHom] at h2
  simpa only [labelπ, underlyingActLeft, underlyingActRight, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc] using h2

/-- The left action on the quotient morphism. -/
theorem labelπ_actLeft :
    F.algebra.obj ◁ labelπ M N ≫ underlyingActLeft (M.tensorBimod N) =
      (α_ _ _ _).inv ≫ underlyingActLeft M ▷ (carrier N).X ≫ labelπ M N := by
  have h : (tensorMap hA hB (𝟙 (labelBimod F.algebra)) (carrierπ M N) ≫
        carrierActLeft (M.tensorBimod N)).hom =
      ((assocIso hA hB (labelBimod F.algebra) (carrier M) (carrier N)).inv ≫
        tensorMap hA hB (carrierActLeft M) (𝟙 (carrier N)) ≫ carrierπ M N).hom :=
    congrArg Bimod.Hom.hom (Bimod.whiskerLeft_tensorπ_actLeft M N)
  have h2 := congrArg (fun f => (labelBimod F.algebra).X ◁ proj hA hB (carrier M) (carrier N) ≫
    proj hA hB (labelBimod F.algebra) (tensor hA hB (carrier M) (carrier N)) ≫ f) h
  rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom', proj_assocIso_inv_assoc,
    proj_tensorMap_assoc, proj_tensorMap_assoc, Bimod.id_hom', Bimod.id_hom', tensorHom_id,
    id_tensorHom] at h2
  simpa only [labelπ, underlyingActLeft, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc] using h2

/-- The right action on the quotient morphism. -/
theorem labelπ_actRight :
    labelπ M N ▷ H.algebra.obj ≫ underlyingActRight (M.tensorBimod N) =
      (α_ _ _ _).hom ≫ (carrier M).X ◁ underlyingActRight N ≫ labelπ M N := by
  have h : (tensorMap hA hB (carrierπ M N) (𝟙 (labelBimod H.algebra)) ≫
        carrierActRight (M.tensorBimod N)).hom =
      ((assocIso hA hB (carrier M) (carrier N) (labelBimod H.algebra)).hom ≫
        tensorMap hA hB (𝟙 (carrier M)) (carrierActRight N) ≫ carrierπ M N).hom :=
    congrArg Bimod.Hom.hom (Bimod.tensorπ_whiskerRight_actRight M N)
  have h2 := congrArg (fun f => proj hA hB (carrier M) (carrier N) ▷ (labelBimod H.algebra).X ≫
    proj hA hB (tensor hA hB (carrier M) (carrier N)) (labelBimod H.algebra) ≫ f) h
  rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom', proj_assocIso_assoc,
    proj_tensorMap_assoc, proj_tensorMap_assoc, Bimod.id_hom', Bimod.id_hom', tensorHom_id,
    id_tensorHom] at h2
  simpa only [labelπ, underlyingActRight, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc] using h2

/-- Left whiskering on the quotient morphism. -/
theorem labelπ_whiskerLeft {N' : Bimod (labelMon hA hB G) (labelMon hA hB H)} (f : N ⟶ N') :
    labelπ M N ≫ (carrierMap (Bimod.whiskerLeft M f)).hom =
      (carrier M).X ◁ (carrierMap f).hom ≫ labelπ M N' := by
  have h : (carrierπ M N ≫ carrierMap (Bimod.whiskerLeft M f)).hom =
      (tensorMap hA hB (𝟙 (carrier M)) (carrierMap f) ≫ carrierπ M N').hom :=
    congrArg Bimod.Hom.hom (Bimod.tensorπ_whiskerLeft_hom M f)
  have h2 := congrArg (proj hA hB (carrier M) (carrier N) ≫ ·) h
  simp only [Bimod.comp_hom'] at h2
  rw [proj_tensorMap_assoc, Bimod.id_hom', id_tensorHom] at h2
  simpa only [labelπ, Category.assoc] using h2

/-- Right whiskering on the quotient morphism. -/
theorem labelπ_whiskerRight {M' : Bimod (labelMon hA hB F) (labelMon hA hB G)} (f : M ⟶ M') :
    labelπ M N ≫ (carrierMap (Bimod.whiskerRight f N)).hom =
      (carrierMap f).hom ▷ (carrier N).X ≫ labelπ M' N := by
  have h : (carrierπ M N ≫ carrierMap (Bimod.whiskerRight f N)).hom =
      (tensorMap hA hB (carrierMap f) (𝟙 (carrier N)) ≫ carrierπ M' N).hom :=
    congrArg Bimod.Hom.hom (Bimod.tensorπ_whiskerRight_hom f N)
  have h2 := congrArg (proj hA hB (carrier M) (carrier N) ≫ ·) h
  simp only [Bimod.comp_hom'] at h2
  rw [proj_tensorMap_assoc, Bimod.id_hom', tensorHom_id] at h2
  simpa only [labelπ, Category.assoc] using h2

/-- The associator on the quotient morphisms. -/
theorem labelπ_associator (L : Bimod (labelMon hA hB H) (labelMon hA hB K)) :
    labelπ M N ▷ (carrier L).X ≫ labelπ (M.tensorBimod N) L ≫
        (carrierMap (Bimod.associatorBimod M N L).hom).hom =
      (α_ _ _ _).hom ≫ (carrier M).X ◁ labelπ N L ≫ labelπ M (N.tensorBimod L) := by
  have h : (tensorMap hA hB (carrierπ M N) (𝟙 (carrier L)) ≫
        carrierπ (M.tensorBimod N) L ≫ carrierMap (Bimod.associatorBimod M N L).hom).hom =
      ((assocIso hA hB (carrier M) (carrier N) (carrier L)).hom ≫
        tensorMap hA hB (𝟙 (carrier M)) (carrierπ N L) ≫ carrierπ M (N.tensorBimod L)).hom :=
    congrArg Bimod.Hom.hom (Bimod.tensorπ_tensorπ_associator_hom M N L)
  have h2 := congrArg (fun f => proj hA hB (carrier M) (carrier N) ▷ (carrier L).X ≫
    proj hA hB (tensor hA hB (carrier M) (carrier N)) (carrier L) ≫ f) h
  rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom', proj_assocIso_assoc,
    proj_tensorMap_assoc, proj_tensorMap_assoc, Bimod.id_hom', Bimod.id_hom', tensorHom_id,
    id_tensorHom] at h2
  simpa only [labelπ, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    using h2

/-- The left unitor on the quotient morphism. -/
theorem labelπ_leftUnitor :
    labelπ (Bimod.regular (labelMon hA hB F)) M ≫
        (carrierMap (Bimod.leftUnitorBimod M).hom).hom =
      underlyingActLeft M := by
  have h : (carrierπ (Bimod.regular (labelMon hA hB F)) M ≫
      carrierMap (Bimod.leftUnitorBimod M).hom).hom = (carrierActLeft M).hom :=
    congrArg Bimod.Hom.hom (Bimod.tensorπ_leftUnitor_hom M)
  have h2 := congrArg (proj hA hB (labelBimod F.algebra) (carrier M) ≫ ·) h
  simp only [Bimod.comp_hom'] at h2
  simp only [labelπ, underlyingActLeft, Category.assoc]
  exact h2

/-- The right unitor on the quotient morphism. -/
theorem labelπ_rightUnitor :
    labelπ M (Bimod.regular (labelMon hA hB G)) ≫
        (carrierMap (Bimod.rightUnitorBimod M).hom).hom =
      underlyingActRight M := by
  have h : (carrierπ M (Bimod.regular (labelMon hA hB G)) ≫
      carrierMap (Bimod.rightUnitorBimod M).hom).hom = (carrierActRight M).hom :=
    congrArg Bimod.Hom.hom (Bimod.tensorπ_rightUnitor_hom M)
  have h2 := congrArg (proj hA hB (carrier M) (labelBimod G.algebra) ≫ ·) h
  simp only [Bimod.comp_hom'] at h2
  simp only [labelπ, underlyingActRight, Category.assoc]
  exact h2

end DefectTQFT.Walls
