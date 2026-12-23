/-
The central functor of a composite on its last factor, through the inclusion of the second algebra.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitInclusionSnd
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.SndGenerators
import Canon.Lemmas.TensorCat.CenterAction

/-!
# The last central factor of a composite

Let `E` be a composite of central algebras `C` and `D`. The central functor of `E` at `(𝟙, b)` is,
monoidally, the image of that of `D` at `(𝟙, b)` under the inclusion of `D`, and its half-braiding
with such images is that of `D`. If the last central factor of a central algebra `F` is an
equivalence, both facts transport along its inverse.

* `BraidedDualizability.LevelOne.sndCentralIso`: the monoidal isomorphism.
* `BraidedDualizability.LevelOne.sndCentralIso_halfBraiding`: the half-braiding.
* `BraidedDualizability.LevelOne.exists_snd_centralData`: the transported data.
-/

noncomputable section

universe u

namespace BraidedDualizability.LevelOne

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod

attribute [local instance] CentralAlg.Composite.monoidal PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂}
  {D : CentralAlg A₂ A₃} {E : CentralAlg A₁ A₃}

/-- The image of `(𝟙, b)` in the product of two central algebras, by either inclusion. -/
def sndPairIso (C : CentralAlg A₁ A₂) (D : CentralAlg A₂ A₃) :
    (D.right ⋙ Center.forget D.carrier) ⋙ Canon.inclRight C.carrier D.carrier ≅
      Prod.sectR (𝟙_ A₁.carrier) A₃.bop.carrier ⋙
        (C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier) :=
  NatIso.ofComponents (fun _ =>
      (Functor.Monoidal.εIso (C.left ⋙ Center.forget C.carrier)).prod (Iso.refl _))
    fun {b b'} f => by
      let L := C.left ⋙ Center.forget C.carrier
      let R := D.right ⋙ Center.forget D.carrier
      refine Prod.ext ?_ ?_
      · change 𝟙 (𝟙_ C.carrier) ≫ ε L = ε L ≫ L.map (𝟙 (𝟙_ A₁.carrier))
        rw [L.map_id, Category.id_comp, Category.comp_id]
      · change R.map f ≫ 𝟙 _ = 𝟙 _ ≫ R.map f
        rw [Category.id_comp, Category.comp_id]

instance : NatTrans.IsMonoidal (sndPairIso C D).hom where
  unit := by
    let L := C.left ⋙ Center.forget C.carrier
    let R := D.right ⋙ Center.forget D.carrier
    refine Prod.ext ?_ ?_
    · change ((ε (Canon.inclRight C.carrier D.carrier)).1 ≫ 𝟙 _) ≫ ε L = ε L ≫ L.map (𝟙 _)
      rw [Functor.prod'_ε_fst, L.map_id]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
    · change ((ε (Canon.inclRight C.carrier D.carrier)).2 ≫ ε R) ≫ 𝟙 _ = ε R ≫ R.map (𝟙 _)
      rw [Functor.prod'_ε_snd, R.map_id]
      erw [Category.id_comp]
  tensor b b' := by
    let L := C.left ⋙ Center.forget C.carrier
    let R := D.right ⋙ Center.forget D.carrier
    refine Prod.ext ?_ ?_
    · change ((μ (Canon.inclRight C.carrier D.carrier) _ _).1 ≫ 𝟙 _) ≫ ε L =
        (ε L ⊗ₘ ε L) ≫ μ L _ _ ≫ L.map (λ_ (𝟙_ A₁.carrier)).hom
      rw [Functor.prod'_μ_fst, tensorHom_def', Category.assoc,
        ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality]
      erw [Category.comp_id]
      rfl
    · change ((μ (Canon.inclRight C.carrier D.carrier) _ _).2 ≫ μ R b b') ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ R b b' ≫ R.map (𝟙 _)
      rw [Functor.prod'_μ_snd, id_tensorHom_id, R.map_id]
      erw [Category.id_comp, Category.id_comp]

/-- The inclusion of the second algebra takes the central functor at `(𝟙, b)` to that of the
composite. -/
def sndCentralIso (c : CentralAlg.Composite C D E) :
    (D.right ⋙ Center.forget D.carrier) ⋙ sndInclusion c ≅
      Prod.sectR (𝟙_ A₁.carrier) A₃.bop.carrier ⋙ E.functor ⋙ Center.forget E.carrier :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (sndPairIso C D) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ c.centralIso

instance (c : CentralAlg.Composite C D E) : NatTrans.IsMonoidal (sndCentralIso c).hom :=
  have := c.centralIso_isMonoidal
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (sndPairIso C D).hom _ ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ c.centralIso.hom))

/-- A monoidal functor carries half-braidings along a morphism compatible with them. -/
theorem map_halfBraiding {K : Type*} [Category K] [MonoidalCategory K] {T : Type*} [Category T]
    [MonoidalCategory T] (B : K ⥤ T) [B.Monoidal] {x a a' : K} {e : T} (ν : a ⟶ a')
    (κ : B.obj a' ⟶ e) {β : a' ⊗ x ⟶ x ⊗ a'} {γ : a ⊗ x ⟶ x ⊗ a}
    (hγ : γ ≫ x ◁ ν = ν ▷ x ≫ β) {βe : e ⊗ B.obj x ⟶ B.obj x ⊗ e}
    (hκ : κ ▷ B.obj x ≫ βe = μ B a' x ≫ B.map β ≫ δ B x a' ≫ B.obj x ◁ κ) :
    (μ B a x ≫ B.map γ ≫ δ B x a) ≫ B.obj x ◁ (B.map ν ≫ κ) =
      (B.map ν ≫ κ) ▷ B.obj x ≫ βe := by
  rw [comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc, hκ,
    μ_natural_left_assoc, MonoidalCategory.whiskerLeft_comp, δ_natural_right_assoc,
    ← Functor.map_comp_assoc, hγ, Functor.map_comp, Category.assoc]

/-- The half-braiding of the central functor of the composite at `(𝟙, b)` with the inclusion of
the second algebra is that of the second algebra. -/
theorem sndCentralIso_halfBraiding (c : CentralAlg.Composite C D E) (b : A₃.bop.carrier)
    (d : D.carrier) :
    (μ (sndInclusion c) (D.right.obj b).1 d ≫ (sndInclusion c).map ((D.right.obj b).2.β d).hom ≫
        δ (sndInclusion c) d (D.right.obj b).1) ≫
          (sndInclusion c).obj d ◁ (sndCentralIso c).hom.app b =
      (sndCentralIso c).hom.app b ▷ (sndInclusion c).obj d ≫
        ((E.functor.obj (𝟙_ A₁.carrier, b)).2.β ((sndInclusion c).obj d)).hom := by
  let B := Functor.uncurry.obj c.balanced.functor
  let I := Canon.inclRight C.carrier D.carrier
  let L := C.left ⋙ Center.forget C.carrier
  let ν : I.obj (D.right.obj b).1 ⟶ (L.obj (𝟙_ A₁.carrier), (D.right.obj b).1) :=
    (sndPairIso C D).hom.app b
  let β : (L.obj (𝟙_ A₁.carrier), (D.right.obj b).1) ⊗ I.obj d ⟶
      I.obj d ⊗ (L.obj (𝟙_ A₁.carrier), (D.right.obj b).1) :=
    ((C.left.obj (𝟙_ A₁.carrier)).2.β (𝟙_ C.carrier)).hom ×ₘ ((D.right.obj b).2.β d).hom
  have hγ : (μ I _ d ≫ I.map ((D.right.obj b).2.β d).hom ≫ δ I d _) ≫ I.obj d ◁ ν =
      ν ▷ I.obj d ≫ β := by
    refine Prod.ext ?_ ?_
    · change ((μ I _ d).1 ≫ 𝟙 _ ≫ (δ I d _).1) ≫ 𝟙_ C.carrier ◁ ε L =
        ε L ▷ 𝟙_ C.carrier ≫ ((C.left.obj (𝟙_ A₁.carrier)).2.β (𝟙_ C.carrier)).hom
      rw [Functor.prod'_μ_fst, Functor.prod'_δ_fst, TensorCat.Center.β_unit_hom]
      change ((λ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _ ≫ (λ_ (𝟙_ C.carrier)).inv) ≫ _ =
        ε L ▷ 𝟙_ C.carrier ≫ (ρ_ (L.obj (𝟙_ A₁.carrier))).hom ≫
          (λ_ (L.obj (𝟙_ A₁.carrier))).inv
      rw [MonoidalCategory.rightUnitor_naturality_assoc, Category.id_comp, Iso.hom_inv_id]
      refine (Category.id_comp _).trans ?_
      rw [MonoidalCategory.leftUnitor_inv_naturality, ← unitors_equal]
      exact (Iso.hom_inv_id_assoc _ _).symm
    · change ((μ I _ d).2 ≫ ((D.right.obj b).2.β d).hom ≫ (δ I d _).2) ≫ d ◁ 𝟙 _ =
        (𝟙 _) ▷ d ≫ ((D.right.obj b).2.β d).hom
      rw [Functor.prod'_μ_snd, Functor.prod'_δ_snd]
      erw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
        Category.id_comp]
      exact Category.comp_id _
  have h : (sndCentralIso c).hom.app b = B.map ν ≫ c.centralIso.hom.app (𝟙_ A₁.carrier, b) :=
    (Category.id_comp _).trans (congrArg (B.map ν ≫ ·) (Category.id_comp _))
  rw [h]
  refine Eq.trans ?_ (map_halfBraiding B ν _ hγ
    (c.centralIso_halfBraiding (𝟙_ A₁.carrier, b) (𝟙_ C.carrier) d))
  simp only [comp_μ, comp_δ, Functor.comp_map, Functor.map_comp, Category.assoc]
  rfl

/-- With an equivalence on the last factor of `F`, its objects come monoidally from pairs with
images under the inclusion of the second algebra, compatibly with the half-braidings. -/
theorem exists_snd_centralData (c : CentralAlg.Composite C D E) (F : CentralAlg A₁ A₃)
    [(F.right ⋙ Center.forget F.carrier).IsEquivalence] :
    ∃ (U : F.carrier ⥤ D.carrier) (_ : U.Monoidal)
      (S : F.carrier ⥤ A₁.carrier × A₃.bop.carrier) (_ : S.Monoidal)
      (t : U ⋙ sndInclusion c ≅ S ⋙ E.functor ⋙ Center.forget E.carrier)
      (_ : NatTrans.IsMonoidal t.hom)
      (v : S ⋙ F.functor ⋙ Center.forget F.carrier ≅ 𝟭 F.carrier)
      (_ : NatTrans.IsMonoidal v.hom) (γ : ∀ d y, U.obj y ⊗ d ⟶ d ⊗ U.obj y),
      (∀ p, ∃ y q, Nonempty
        (S.obj y ⊗ (Prod.sectL A₁.carrier (𝟙_ A₃.bop.carrier)).obj q ≅ p)) ∧
      ∀ d y, (μ (sndInclusion c) (U.obj y) d ≫ (sndInclusion c).map (γ d y) ≫
          δ (sndInclusion c) d (U.obj y)) ≫ (sndInclusion c).obj d ◁ t.hom.app y =
        t.hom.app y ▷ (sndInclusion c).obj d ≫
          ((E.functor.obj (S.obj y)).2.β ((sndInclusion c).obj d)).hom := by
  let R := F.right ⋙ Center.forget F.carrier
  let e := R.asEquivalence
  let : e.functor.Monoidal := show R.Monoidal from inferInstance
  let := e.inverseMonoidal
  have : e.IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have : NatTrans.IsMonoidal e.counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.counit)
  let G := e.inverse
  refine ⟨G ⋙ D.right ⋙ Center.forget D.carrier, inferInstance,
    G ⋙ Prod.sectR (𝟙_ A₁.carrier) A₃.bop.carrier, inferInstance,
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G (sndCentralIso c) ≪≫
      (Functor.associator _ _ _).symm, ?_,
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G (Functor.associator _ _ _).symm ≪≫
      e.counitIso, ?_,
    fun d y => ((D.right.obj (G.obj y)).2.β d).hom, exists_tensor_sectR_sectL G, fun d y => ?_⟩
  · exact inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft G (sndCentralIso c).hom ≫ (Functor.associator _ _ _).inv))
  · let τ : G ⋙ R ⟶ 𝟭 F.carrier := e.counitIso.hom
    have : NatTrans.IsMonoidal τ := this
    exact inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft G (Functor.associator _ _ _).inv ≫ τ))
  · refine (congrArg (_ ≫ _ ◁ ·) ?_).trans
      ((sndCentralIso_halfBraiding c (G.obj y) d).trans (congrArg (· ▷ _ ≫ _) ?_))
    · exact (Category.id_comp _).trans (Category.comp_id _)
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end BraidedDualizability.LevelOne
