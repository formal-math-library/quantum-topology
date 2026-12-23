/-
Transformations descend along biequivalences.
-/
import Canon.Lemmas.Bicategory.EquivalenceCancellation
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.Bicategory.Whitehead

/-!
# Transformations descend along biequivalences

Let `P : A ⥤ᵖ B` be a biequivalence and let `F` and `G` be homomorphisms out of `B`. A
transformation between the restrictions of `F` and `G` to `A` is the restriction of one from `F` to
`G`, up to an invertible modification.

* `CategoryTheory.Pseudofunctor.exists_strongTrans_of_comp`: the transformation from `F` to `G`.
* `CategoryTheory.Pseudofunctor.exists_equivalence_of_comp`: an equivalence of `F` and `G` from
  equivalences of their restrictions with a third homomorphism.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- The image of a transformation to the identity. -/
def whiskerCounit {K : B ⥤ᵖ B} (ε : K ⟶ Pseudofunctor.id B) (F : B ⥤ᵖ C) : K.comp F ⟶ F where
  app b := F.map (ε.app b)
  naturality f := F.mapSquare (ε.naturality f)
  naturality_naturality η := (StrongTrans.postWhisker ε F).naturality_naturality η
  naturality_id b :=
    (congrArg (fun m => (F.mapSquare (ε.naturality (𝟙 b))).hom ≫ F.map (ε.app b) ◁ m)
      ((F.map₂_id _ =≫ _).trans (Category.id_comp _)).symm).trans
      ((StrongTrans.postWhisker ε F).naturality_id b)
  naturality_comp f g :=
    (congrArg (fun m => (F.mapSquare (ε.naturality (f ≫ g))).hom ≫ F.map (ε.app _) ◁ m)
      ((F.map₂_id _ =≫ _).trans (Category.id_comp _)).symm).trans
      ((StrongTrans.postWhisker ε F).naturality_comp f g)

/-- The restriction of a transformation between restrictions. -/
def restrictTrans (Q : B ⥤ᵖ A) {P : A ⥤ᵖ B} {F G : B ⥤ᵖ C} (θ : P.comp F ⟶ P.comp G) :
    (Q.comp P).comp F ⟶ (Q.comp P).comp G where
  app b := θ.app (Q.obj b)
  naturality f := θ.naturality (Q.map f)
  naturality_naturality η := θ.naturality_naturality (Q.map₂ η)
  naturality_id b :=
    (congrArg (fun m => (θ.naturality (Q.map (𝟙 b))).hom ≫ θ.app (Q.obj b) ◁ m)
      ((G.map₂_comp _ _ =≫ _).trans (Category.assoc _ _ _))).trans
      (((StrongTrans.preWhisker Q θ).naturality_id b).trans
        (congrArg (fun m => m ▷ θ.app (Q.obj b) ≫ _)
          ((F.map₂_comp _ _ =≫ _).trans (Category.assoc _ _ _)).symm))
  naturality_comp f g :=
    (congrArg (fun m => (θ.naturality (Q.map (f ≫ g))).hom ≫ θ.app (Q.obj _) ◁ m)
      ((G.map₂_comp _ _ =≫ _).trans (Category.assoc _ _ _))).trans
      (((StrongTrans.preWhisker Q θ).naturality_comp f g).trans
        (congrArg (fun m => m ▷ θ.app (Q.obj _) ≫ _)
          ((F.map₂_comp _ _ =≫ _).trans (Category.assoc _ _ _)).symm))

/-- The image of the naturality cell over a 1-cell of the source is the chosen square. -/
theorem unitNat_squareComm (P : A ⥤ᵖ B) [∀ a a', (P.mapFunctor a a').IsEquivalence] (g : B → A)
    (e : ∀ b, P.obj (g b) ≌ b) {a a' : A} (f : a ⟶ a') :
    SquareComm (P.mapSquare (Whitehead.unitNat P g e f)) (Whitehead.square P g e (P.map f))
      (Whitehead.unitAppIso P g e a).hom (Whitehead.unitAppIso P g e a').hom := by
  unfold SquareComm Pseudofunctor.mapSquare
  simp [Whitehead.map_unitNat_hom]

/-- Let `P` be a biequivalence. A transformation `θ` between the restrictions along `P` of two
homomorphisms `F` and `G` is isomorphic to the restriction of a transformation `η` from `F` to `G`.
If the components of `θ` are equivalences, so are those of `η`. -/
theorem exists_strongTrans_of_comp (P : A ⥤ᵖ B) (hP : P.IsBiequivalence) {F G : B ⥤ᵖ C}
    (θ : P.comp F ⟶ P.comp G) :
    ∃ (η : F ⟶ G) (m : ∀ a, η.app (P.obj a) ≅ θ.app a),
      (∀ {a a' : A} (f : a ⟶ a'),
        SquareComm (η.naturality (P.map f)) (θ.naturality f) (m a).hom (m a').hom) ∧
      ((∀ a, Bicategory.IsEquivalence (θ.app a)) → ∀ b, Bicategory.IsEquivalence (η.app b)) := by
  have := hP.2
  choose g he using hP.1
  let e : ∀ b, P.obj (g b) ≌ b := fun b => (he b).some
  have hF (K : B ⥤ᵖ C) (b : B) : Bicategory.IsEquivalence (K.map (e b).hom) :=
    SymBicatGeneral.isEquivalence_pseudofunctor_map K ⟨(e b).inv, ⟨(e b).unit⟩, ⟨(e b).counit⟩⟩
  let κ := whiskerCounit (Whitehead.counitTrans P g e) F
  let σ := restrictTrans (Whitehead.inverse P g e) θ ≫
    whiskerCounit (Whitehead.counitTrans P g e) G
  obtain ⟨κ', ⟨i⟩, -⟩ := StrongTrans.isEquivalence_of_app κ (hF F)
  let ν : κ ≫ κ' ≫ σ ≅ σ := (α_ _ _ _).symm ≪≫ whiskerRightIso i.symm _ ≪≫ λ_ _
  let ν' (b : B) : F.map (e b).hom ≫ (κ' ≫ σ).app b ≅ θ.app (g b) ≫ G.map (e b).hom :=
    ⟨ν.hom.as.app b, ν.inv.as.app b, congrArg (fun m => m.as.app b) ν.hom_inv_id,
      congrArg (fun m => m.as.app b) ν.inv_hom_id⟩
  let u (a : A) := Whitehead.unitApp P g e a
  let j (a : A) : P.map (u a) ≅ (e (P.obj a)).hom := Whitehead.unitAppIso P g e a
  let X (a : A) : F.map (e (P.obj a)).hom ≫ (κ' ≫ σ).app (P.obj a) ≅
      F.map (e (P.obj a)).hom ≫ θ.app a :=
    ν' (P.obj a) ≪≫ whiskerLeftIso _ (G.map₂Iso (j a)).symm ≪≫ (θ.naturality (u a)).symm ≪≫
      whiskerRightIso (F.map₂Iso (j a)) _
  choose r hr hr' using hF F
  let m (a : A) : (κ' ≫ σ).app (P.obj a) ≅ θ.app a :=
    (whiskerLeftIsoEquiv (hr (P.obj a)).some (hr' (P.obj a)).some _ _).symm (X a)
  have hm (a : A) : F.map (e (P.obj a)).hom ◁ (m a).hom = (X a).hom :=
    congrArg Iso.hom (Equiv.apply_symm_apply (whiskerLeftIsoEquiv _ _ _ _) (X a))
  refine ⟨κ' ≫ σ, m, fun {a a'} f => ?_, fun h b => ?_⟩
  · have hX : SquareComm (pasteNat (κ.naturality (P.map f)) ((κ' ≫ σ).naturality (P.map f)))
        (pasteNat (κ.naturality (P.map f)) (θ.naturality f)) (X a).hom (X a').hom := by
      have h₁ : SquareComm (pasteNat (κ.naturality (P.map f)) ((κ' ≫ σ).naturality (P.map f)))
          (σ.naturality (P.map f)) (ν' (P.obj a)).hom (ν' (P.obj a')).hom :=
        ν.hom.as.naturality (P.map f)
      have h₂ := unitNat_squareComm P g e f
      have h₃ := θ.naturality_inv_squareComm (Whitehead.unitNat P g e f)
      rw [mapSquare_comp, mapSquare_comp] at h₃
      exact h₁.comp <| (((h₂.inv _ _).map G).whiskerLeft _).comp <|
        h₃.comp ((h₂.map F).whiskerRight _)
    rw [← hm, ← hm] at hX
    exact SquareComm.of_whiskerLeft (κ.naturality (P.map f)) (hr' (P.obj a)).some hX
  · exact .of_comp_left (hF F b) (.of_iso (ν' b).symm ((h (g b)).comp (hF G b)))

/-- Let `P` be a biequivalence and let `L` and `M` be transformations from the restrictions of `F`
and `G` along `P` to `R`, with equivalences as components. Then there is an equivalence from `F` to
`G` whose restriction followed by `M` is isomorphic to `L`. -/
theorem exists_equivalence_of_comp (P : A ⥤ᵖ B) (hP : P.IsBiequivalence) {F G : B ⥤ᵖ C}
    {R : A ⥤ᵖ C} (L : P.comp F ⟶ R) (M : P.comp G ⟶ R)
    (hL : ∀ a, Bicategory.IsEquivalence (L.app a)) (hM : ∀ a, Bicategory.IsEquivalence (M.app a)) :
    ∃ (E : Bicategory.Equivalence F G) (ω : ∀ a, E.hom.app (P.obj a) ≫ M.app a ≅ L.app a),
      ∀ {a a' : A} (f : a ⟶ a'),
        SquareComm (pasteNat (E.hom.naturality (P.map f)) (M.naturality f)) (L.naturality f)
          (ω a).hom (ω a').hom := by
  obtain ⟨M', ⟨i⟩, ⟨j⟩⟩ := StrongTrans.isEquivalence_of_app M hM
  obtain ⟨η, m, hm, hη⟩ := exists_strongTrans_of_comp P hP (L ≫ M')
  obtain ⟨η', ⟨u⟩, ⟨c⟩⟩ := StrongTrans.isEquivalence_of_app η <| hη fun a =>
    (hL a).comp ⟨M.app a,
      ⟨⟨j.inv.as.app a, j.hom.as.app a, congrArg (fun m => m.as.app a) j.inv_hom_id,
        congrArg (fun m => m.as.app a) j.hom_inv_id⟩⟩,
      ⟨⟨i.inv.as.app a, i.hom.as.app a, congrArg (fun m => m.as.app a) i.inv_hom_id,
        congrArg (fun m => m.as.app a) i.hom_inv_id⟩⟩⟩
  let ν : (L ≫ M') ≫ M ≅ L := α_ _ _ _ ≪≫ whiskerLeftIso L j ≪≫ ρ_ _
  exact ⟨.mkOfAdjointifyCounit u c, fun a => whiskerRightIso (m a) (M.app a) ≪≫
    ⟨ν.hom.as.app a, ν.inv.as.app a, congrArg (fun m => m.as.app a) ν.hom_inv_id,
      congrArg (fun m => m.as.app a) ν.inv_hom_id⟩,
    fun f => ((hm f).whiskerRight (M.naturality f)).comp (ν.hom.as.naturality f)⟩

end CategoryTheory.Pseudofunctor

end
