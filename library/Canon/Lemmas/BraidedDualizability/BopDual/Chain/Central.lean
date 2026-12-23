/-
The central isomorphism and the outer slot of the chain on a zigzag frame.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Chain.Extensions
import Canon.Lemmas.PrTensor.ProdSectMonoidal

/-!
# The central structure of the chain

The composing functor of a frame sends the images of `a` and of `q` under the outer central
functors to `a ⊗ q`, carrying the pair of their half-braidings to that of the canonical functor.
-/

namespace BraidedDualizability.Chain

open CategoryTheory MonoidalCategory PrTensor BrDual

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

attribute [local instance] sectLMonoidal sectRMonoidal sectLCompMonoidal sectRCompMonoidal
  regularPairMonoidal PrTensorLemmas.constUnitMonoidalB

section Prod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {C' : Type u₃} [Category.{v₃} C'] [MonoidalCategory C']
  {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D']
  {C'' : Type u₅} [Category.{v₅} C''] [MonoidalCategory C'']
  {D'' : Type u₆} [Category.{v₆} D''] [MonoidalCategory D'']

/-- A pair of monoidal transformations is monoidal. -/
theorem isMonoidal_prod {F F' : C ⥤ C'} {G G' : D ⥤ D'} [F.Monoidal] [F'.Monoidal] [G.Monoidal]
    [G'.Monoidal] (α : F ⟶ F') (β : G ⟶ G') [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β] :
    NatTrans.IsMonoidal (NatTrans.prod α β) :=
  ⟨Prod.ext (NatTrans.IsMonoidal.unit (τ := α)) (NatTrans.IsMonoidal.unit (τ := β)),
    fun p q => Prod.ext (NatTrans.IsMonoidal.tensor (τ := α) p.1 q.1)
      (NatTrans.IsMonoidal.tensor (τ := β) p.2 q.2)⟩

/-- A product of composites is the composite of the products. -/
def prodCompIso (F : C ⥤ C') (G : D ⥤ D') (K : C' ⥤ C'') (L : D' ⥤ D'') :
    F.prod G ⋙ K.prod L ≅ (F ⋙ K).prod (G ⋙ L) :=
  Iso.refl _

/-- A product of composites is monoidally the composite of the products. -/
instance prodCompIso_isMonoidal (F : C ⥤ C') (G : D ⥤ D') (K : C' ⥤ C'') (L : D' ⥤ D'')
    [F.Monoidal] [G.Monoidal] [K.Monoidal] [L.Monoidal] :
    NatTrans.IsMonoidal (prodCompIso F G K L).hom where
  unit := by
    refine (Category.comp_id _).trans (Prod.ext ?_ ?_) <;> simp
  tensor p q := by
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans
      (congrArg (· ≫ μ ((F ⋙ K).prod (G ⋙ L)) p q) (id_tensorHom_id _ _).symm))
    refine Prod.ext ?_ ?_ <;> simp

end Prod

/-- The restriction of the tensor product to the first factor is the identity, by the unit
isomorphism. -/
def sectLTensorIso (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] :
    Prod.sectL C (𝟙_ C) ⋙ tensor C ≅ 𝟭 C :=
  NatIso.ofComponents (fun a => ρ_ a) fun {a a'} f => by
    change (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ a').hom = (ρ_ a).hom ≫ f
    rw [tensorHom_id, rightUnitor_naturality]

/-- The unit isomorphisms absorb the exchange of two units. -/
theorem tensorμ_unit_unit {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C] (a q : C) :
    tensorμ a (𝟙_ C) (𝟙_ C) q ≫ ((ρ_ a).hom ⊗ₘ (λ_ q).hom) = (ρ_ a).hom ⊗ₘ (λ_ q).hom := by
  simp only [tensorμ, braiding_tensorUnit_left]
  monoidal

/-- The pairing of the identity with the constant unit is the inclusion of the first factor. -/
noncomputable def sectLPairIso (C D : Type*) [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] [BraidedCategory C] :
    (Center.ofBraided C ⋙ Center.forget C).prod'
        ((Functor.const C).obj (𝟙_ (Center D)) ⋙ Center.forget D) ≅ Prod.sectL C (𝟙_ D) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- The pairing of the constant unit with the identity is the inclusion of the second factor. -/
noncomputable def sectRPairIso (C D : Type*) [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] [BraidedCategory D] :
    ((Functor.const D).obj (𝟙_ (Center C)) ⋙ Center.forget C).prod'
        (Center.ofBraided D ⋙ Center.forget D) ≅ Prod.sectR (𝟙_ C) D :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- That pairing is monoidally the inclusion of the first factor. -/
instance sectLPairIso_isMonoidal (C D : Type*) [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] [BraidedCategory C] :
    NatTrans.IsMonoidal (sectLPairIso C D).hom where
  unit := by
    refine (Category.comp_id _).trans (Prod.ext ?_ ?_) <;> simp <;> exact Category.id_comp _
  tensor X Y := by
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans
      (congrArg (· ≫ μ (Prod.sectL C (𝟙_ D)) X Y) (id_tensorHom_id _ _).symm))
    refine Prod.ext ?_ ?_ <;> simp <;> exact Category.id_comp _

/-- That pairing is monoidally the inclusion of the second factor. -/
instance sectRPairIso_isMonoidal (C D : Type*) [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] [BraidedCategory D] :
    NatTrans.IsMonoidal (sectRPairIso C D).hom where
  unit := by
    refine (Category.comp_id _).trans (Prod.ext ?_ ?_) <;> simp <;> exact Category.id_comp _
  tensor X Y := by
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans
      (congrArg (· ≫ μ (Prod.sectR (𝟙_ C) D) X Y) (id_tensorHom_id _ _).symm))
    refine Prod.ext ?_ ?_ <;> simp <;> exact Category.id_comp _

variable {k : Type u} [Field k] {A X : BrTensCat k} {I : CentralAlg A X} {J : CentralAlg X A}
  {fr : ZigzagFrame A X I J} (e : Extensions fr)

namespace Extensions

/-- The composing functor on the generators of the outer left factor is the identity. -/
noncomputable def slotIso :
    (Prod.sectL A.bop.carrier (𝟙_ A.bop.carrier) ⋙ firstGen fr) ⋙
        Prod.sectL I.carrier (𝟙_ J.carrier) ⋙ e.compose ≅ 𝟭 A.bop.carrier :=
  Functor.isoWhiskerLeft _ (chainLeft e.first e.second e.mult) ≪≫
    Functor.associator _ (firstGen fr) (e.first ⋙ e.mult) ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e.firstIso e.mult ≪≫ e.multIso) ≪≫
      sectLTensorIso A.bop.carrier

/-- The outer left central functor, carried into `Q`, is the first copy. -/
noncomputable def outerLeftIso :
    (I.left ⋙ Center.forget I.carrier) ⋙ e.first ≅
      Prod.sectL A.bop.carrier (𝟙_ A.bop.carrier) ⋙ e.pairs.functor :=
  Functor.isoWhiskerRight fr.outerLeft.iso.symm e.first ≪≫
    Functor.associator _ (firstGen fr) e.first ≪≫
      Functor.isoWhiskerLeft _ e.firstIso ≪≫
        Functor.isoWhiskerRight (sectLPairIso A.carrier A.carrier) e.pairs.functor

/-- The outer right central functor, carried into `Q`, is the second copy. -/
noncomputable def outerRightIso :
    (J.right ⋙ Center.forget J.carrier) ⋙ e.second ≅
      Prod.sectR (𝟙_ A.bop.carrier) A.bop.carrier ⋙ e.pairs.functor :=
  Functor.isoWhiskerRight fr.outerRight.iso.symm e.second ≪≫
    Functor.associator _ (secondGen fr) e.second ≪≫
      Functor.isoWhiskerLeft _ e.secondIso ≪≫
        Functor.isoWhiskerRight (sectRPairIso A.bop.carrier A.bop.carrier) e.pairs.functor

/-- The identification with the first copy is monoidal. -/
instance outerLeftIso_isMonoidal : NatTrans.IsMonoidal e.outerLeftIso.hom :=
  haveI := fr.outerLeft.isMonoidal
  inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight fr.outerLeft.iso.inv e.first ≫
    (Functor.associator _ (firstGen fr) e.first).hom ≫
      Functor.whiskerLeft _ e.firstIso.hom ≫
        Functor.whiskerRight (sectLPairIso A.carrier A.carrier).hom e.pairs.functor))

/-- The identification with the second copy is monoidal. -/
instance outerRightIso_isMonoidal : NatTrans.IsMonoidal e.outerRightIso.hom :=
  haveI := fr.outerRight.isMonoidal
  inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight fr.outerRight.iso.inv e.second ≫
    (Functor.associator _ (secondGen fr) e.second).hom ≫
      Functor.whiskerLeft _ e.secondIso.hom ≫
        Functor.whiskerRight (sectRPairIso A.bop.carrier A.bop.carrier).hom e.pairs.functor))

/-- The half-braiding of the outer left central functor becomes the inverse braiding with the
first copy. -/
theorem crossesSquare_outerLeft (a : A.bop.carrier) (c : I.carrier) :
    CrossesSquare (e.outerLeftIso.hom.app a) (𝟙 (e.first.obj c))
      (conjMap e.first ((I.left.obj a).2.β c).hom)
      (β_ (e.first.obj c) (e.pairs.functor.obj (a, 𝟙_ A.bop.carrier))).inv := by
  have h := @crossesSquare_pairIso k _ _ _ _ A.bop.toTensCat A.bop.toTensCat I.toTensCat
    e.target.toTensCat (firstProduct fr) (Center.ofBraided A.carrier)
    ((Functor.const A.carrier).obj (𝟙_ (Center A.carrier))) I.left
    (inferInstance : (Center.ofBraided A.carrier).Monoidal)
    (inferInstance : ((Functor.const A.carrier).obj (𝟙_ (Center A.carrier))).Monoidal)
    inferInstance fr.outerLeft e.first e.firstMonoidal e.first_linear e.pairs.functor
    e.pairs.monoidal e.firstIso e.firstIso_isMonoidal a a (𝟙_ A.bop.carrier) (𝟙 _) (𝟙 _)
    (fun q : A.bop.carrier => (β_ q a).inv)
    (fun q : A.bop.carrier => (β_ q (𝟙_ A.bop.carrier)).inv)
    (fun q => CrossesSquare.refl _)
    (fun q => (congrArg (CrossesSquare _ _ _)
      (braiding_inv_tensorUnit_right (C := A.bop.carrier) q)).mpr (CrossesSquare.refl _))
    (fun r : e.target.carrier => (β_ r _).inv)
    (fun {r r' : e.target.carrier} (g : r ⟶ r') => CrossesSquare.braiding_inv _ g)
    (fun x => conjMap_pair_braiding_inv e.pairs (a, _) x) c
  refine (congrArg (fun t => CrossesSquare t _ _ _) ?_).mp h
  simp [outerLeftIso, sectLPairIso]
  rfl

/-- The half-braiding of the outer right central functor becomes the braiding with the second
copy. -/
theorem crossesSquare_outerRight (q : A.bop.carrier) (d : J.carrier) :
    CrossesSquare (e.outerRightIso.hom.app q) (𝟙 (e.second.obj d))
      (conjMap e.second ((J.right.obj q).2.β d).hom)
      (β_ (e.pairs.functor.obj (𝟙_ A.bop.carrier, q)) (e.second.obj d)).hom := by
  have h := @crossesSquare_pairIso k _ _ _ _ A.bop.toTensCat A.bop.toTensCat J.toTensCat
    e.target.toTensCat (secondProduct fr)
    ((Functor.const A.carrier).obj (𝟙_ (Center A.carrier))) (Center.ofBraided A.bop.carrier)
    (J.right : A.carrier ⥤ Center J.carrier)
    (inferInstance : ((Functor.const A.carrier).obj (𝟙_ (Center A.carrier))).Monoidal)
    (inferInstance : (Center.ofBraided A.bop.carrier).Monoidal)
    (inferInstance : (J.right).Monoidal) fr.outerRight e.second e.secondMonoidal e.second_linear
    e.pairs.functor e.pairs.monoidal e.secondIso e.secondIso_isMonoidal q (𝟙_ A.bop.carrier) q
    (𝟙 _) (𝟙 _)
    (fun a : A.bop.carrier => (β_ (𝟙_ A.bop.carrier) a).hom)
    (fun a : A.bop.carrier => (β_ q a).hom)
    (fun a => (congrArg (CrossesSquare _ _ _)
      (braiding_tensorUnit_left (C := A.bop.carrier) a)).mpr (CrossesSquare.refl _))
    (fun a => CrossesSquare.refl _)
    (fun r : e.target.carrier => (β_ _ r).hom)
    (fun {r r' : e.target.carrier} (g : r ⟶ r') => CrossesSquare.braiding _ g)
    (fun x => conjMap_pair_braiding e.pairs (_, q) x) d
  refine (congrArg (fun t => CrossesSquare t _ _ _) ?_).mp h
  simp [outerRightIso, sectRPairIso]
  rfl

/-- The images of the outer central functors compose to the tensor product. -/
noncomputable def centralIso :
    ((I.left ⋙ Center.forget I.carrier).prod (J.right ⋙ Center.forget J.carrier)) ⋙ e.compose ≅
      regularUnderlying A :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (prodCompIso _ _ e.first e.second ≪≫
        NatIso.prod e.outerLeftIso e.outerRightIso) (tensor e.target.carrier) ≪≫
      PrTensorLemmas.prodSectIso e.pairs.functor) e.mult ≪≫
    e.multIso ≪≫ (regularForgetIso A).symm

/-- That isomorphism is monoidal. -/
instance centralIso_isMonoidal : NatTrans.IsMonoidal e.centralIso.hom :=
  haveI := isMonoidal_prod e.outerLeftIso.hom e.outerRightIso.hom
  haveI := PrTensorLemmas.isMonoidal_prodSectIso e.pairs.functor rfl (fun _ _ => rfl) rfl
    (fun _ _ => rfl) e.pairs.isProdBraided
  haveI : NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight ((prodCompIso (I.left ⋙ Center.forget I.carrier)
        (J.right ⋙ Center.forget J.carrier) e.first e.second).hom ≫
          NatTrans.prod e.outerLeftIso.hom e.outerRightIso.hom) (tensor e.target.carrier) ≫
        (PrTensorLemmas.prodSectIso e.pairs.functor).hom) := inferInstance
  haveI : NatTrans.IsMonoidal (e.multIso.hom ≫ (regularForgetIso A).inv) := inferInstance
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫
    Functor.whiskerRight ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight ((prodCompIso _ _ e.first e.second).hom ≫
        NatTrans.prod e.outerLeftIso.hom e.outerRightIso.hom) (tensor e.target.carrier) ≫
      (PrTensorLemmas.prodSectIso e.pairs.functor).hom) e.mult ≫
    e.multIso.hom ≫ (regularForgetIso A).inv))

/-- The image of the tensor of the two copies is the tensor of their images. -/
theorem mult_map_prodSect (a q : A.bop.carrier) :
    e.mult.map (μ e.pairs.functor (a, 𝟙_ A.bop.carrier) (𝟙_ A.bop.carrier, q) ≫
        e.pairs.functor.map (Prod.mkHom (ρ_ a).hom (λ_ q).hom)) ≫ e.multIso.hom.app (a, q) =
      δ e.mult (e.pairs.functor.obj (a, 𝟙_ A.bop.carrier))
          (e.pairs.functor.obj (𝟙_ A.bop.carrier, q)) ≫
        ((leftCopyIso e.pairs e.multIso a).hom ⊗ₘ (rightCopyIso e.pairs e.multIso q).hom) := by
  have ht : μ e.mult (e.pairs.functor.obj (a, 𝟙_ A.bop.carrier))
      (e.pairs.functor.obj (𝟙_ A.bop.carrier, q)) ≫
      e.mult.map (μ e.pairs.functor (a, 𝟙_ A.bop.carrier) (𝟙_ A.bop.carrier, q)) ≫
        e.multIso.hom.app (a ⊗ 𝟙_ A.bop.carrier, 𝟙_ A.bop.carrier ⊗ q) =
      (e.multIso.hom.app (a, 𝟙_ A.bop.carrier) ⊗ₘ e.multIso.hom.app (𝟙_ A.bop.carrier, q)) ≫
        tensorμ a (𝟙_ A.bop.carrier) (𝟙_ A.bop.carrier) q :=
    (Category.assoc _ _ _).symm.trans
      (NatTrans.IsMonoidal.tensor (τ := e.multIso.hom) (a, 𝟙_ A.bop.carrier)
        (𝟙_ A.bop.carrier, q))
  rw [← cancel_epi (μ e.mult (e.pairs.functor.obj (a, 𝟙_ A.bop.carrier))
    (e.pairs.functor.obj (𝟙_ A.bop.carrier, q))), Functor.Monoidal.μ_δ_assoc, Functor.map_comp,
    Category.assoc]
  erw [e.multIso.hom.naturality (Prod.mkHom (ρ_ a).hom (λ_ q).hom)]
  erw [reassoc_of% ht]
  change (e.multIso.hom.app (a, 𝟙_ A.bop.carrier) ⊗ₘ e.multIso.hom.app (𝟙_ A.bop.carrier, q)) ≫
      tensorμ a (𝟙_ A.bop.carrier) (𝟙_ A.bop.carrier) q ≫ ((ρ_ a).hom ⊗ₘ (λ_ q).hom) =
    (e.multIso.hom.app (a, 𝟙_ A.bop.carrier) ≫ (ρ_ a).hom) ⊗ₘ
      (e.multIso.hom.app (𝟙_ A.bop.carrier, q) ≫ (λ_ q).hom)
  rw [tensorμ_unit_unit, tensorHom_comp_tensorHom]

/-- The value of the central isomorphism. -/
theorem centralIso_app (a q : A.bop.carrier) :
    e.centralIso.hom.app (a, q) =
      e.mult.map (e.outerLeftIso.hom.app a ⊗ₘ e.outerRightIso.hom.app q) ≫
        δ e.mult (e.pairs.functor.obj (a, 𝟙_ A.bop.carrier))
          (e.pairs.functor.obj (𝟙_ A.bop.carrier, q)) ≫
        ((leftCopyIso e.pairs e.multIso a).hom ⊗ₘ (rightCopyIso e.pairs e.multIso q).hom) := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (e.mult_map_prodSect a q))
  simp [centralIso, prodCompIso, regularForgetIso, PrTensorLemmas.prodSectIso]
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (e.mult.map_comp _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _)))))

/-- The central isomorphism carries the pair of the half-braidings to that of the canonical
functor. -/
theorem crossesSquare_centralIso (a q : A.bop.carrier) (c : I.carrier) (d : J.carrier) :
    CrossesSquare (e.centralIso.hom.app (a, q)) (𝟙 (e.compose.obj (c, d)))
      (conjMap e.compose (z := ((I.left.obj a).1, (J.right.obj q).1)) (p := (c, d))
        (Prod.mkHom ((I.left.obj a).2.β c).hom ((J.right.obj q).2.β d).hom))
      (((regularPair A).obj (a, q)).2.β (e.compose.obj (c, d))).hom := by
  have h₁ : CrossesSquare (z := (e.first.obj (I.left.obj a).1, e.second.obj (J.right.obj q).1))
      (z' := (e.pairs.functor.obj (a, 𝟙_ A.bop.carrier),
        e.pairs.functor.obj (𝟙_ A.bop.carrier, q)))
      (p := (e.first.obj c, e.second.obj d)) (p' := (e.first.obj c, e.second.obj d))
      (Prod.mkHom (e.outerLeftIso.hom.app a) (e.outerRightIso.hom.app q)) (𝟙 _)
      (conjMap (e.first.prod e.second) (z := ((I.left.obj a).1, (J.right.obj q).1)) (p := (c, d))
        (Prod.mkHom ((I.left.obj a).2.β c).hom ((J.right.obj q).2.β d).hom))
      (Prod.mkHom (β_ (e.first.obj c) (e.pairs.functor.obj (a, 𝟙_ A.bop.carrier))).inv
        (β_ (e.pairs.functor.obj (𝟙_ A.bop.carrier, q)) (e.second.obj d)).hom) :=
    Prod.ext (e.crossesSquare_outerLeft a c) (e.crossesSquare_outerRight q d)
  have h₂ := (h₁.map (tensor e.target.carrier)).map e.mult
  rw [← conjMap_comp (e.first.prod e.second) (tensor e.target.carrier), ← conjMap_comp _ e.mult,
    conjMap_tensor_pair, crossPair_braiding_inv, crossPair_braiding] at h₂
  have h₃ := CrossesSquare.symm
    (e := Functor.Monoidal.μIso e.mult (e.pairs.functor.obj (a, 𝟙_ A.bop.carrier))
      (e.pairs.functor.obj (𝟙_ A.bop.carrier, q))) (d := Iso.refl _)
    (conjMap_tensorCross e.mult (p := e.first.obj c ⊗ e.second.obj d)
      (β_ (e.first.obj c ⊗ e.second.obj d) (e.pairs.functor.obj (a, 𝟙_ A.bop.carrier))).inv
      (β_ (e.pairs.functor.obj (𝟙_ A.bop.carrier, q)) (e.first.obj c ⊗ e.second.obj d)).hom)
  have h₄ := (crossesSquare_leftCopy_inv e.pairs e.multIso e.mult_linear a
      (e.first.obj c ⊗ e.second.obj d)).tensor
    (crossesSquare_rightCopy e.pairs e.multIso e.mult_linear q
      (e.first.obj c ⊗ e.second.obj d))
  have h₅ := (h₂.comp h₃).comp h₄
  have hβ : (((regularPair A).obj (a, q)).2.β (e.compose.obj (c, d))).hom =
      tensorCross (β_ (e.compose.obj (c, d)) a).inv (β_ q (e.compose.obj (c, d))).hom :=
    (tensorCross_halfBraiding ((Center.ofBraided A.carrier).obj a)
      ((Center.ofBraided A.bop.carrier).obj q) _).symm
  rw [hβ]
  refine (Iff.of_eq ?_).2 h₅
  · rw [centralIso_app]
    exact ((congrArg (fun t => CrossesSquare t _ _ _) (Category.assoc _ _ _).symm).trans
      (congrArg (fun t => CrossesSquare _ t _ _)
        (show (𝟙 (e.compose.obj (c, d))) = _ by simp)))

end Extensions

end BraidedDualizability.Chain
