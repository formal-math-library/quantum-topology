/-
Right exact linear functors as right exact displayed functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Move
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexExtension
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexReadings
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexTransformations

/-!
# Right exact linear functors as right exact displayed functors

The right exact displayed functors between the displayed categories of two finitely cocomplete
linear categories are the right exact linear functors between these.

## Main results

* `FurtherProofs.CatC.Displayed.exists_labelFunctor`: an equivalence of the category of right
  exact linear functors with that of right exact displayed functors.
-/

open CategoryTheory CategoryTheory.Limits HigherCat HigherFusion

namespace FurtherProofs.CatC.Displayed

variable {V V' : Displayed (1 : ℕ) (Fin 1)}

/-- Right exact linear functors give right exact displayed functors over `⟨1⟩`. -/
theorem IsRexFamily.exists_rexHom (hV : V.IsRexFamily) (hV' : V'.IsRexFamily) (F : V.cat ⥤ V'.cat)
    [PreservesFiniteColimits F]
    (hF : ∀ (x : V.cat) (z : ℂ), F.map (V.scal x z) = V'.scal (F.obj x) z) :
    ∃ G : RexHom V V', Nonempty (RexHom.functor.obj G ≅ F) := by
  have key : ∀ r : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ), SegalGamma.segalMorphism 1 0 = r →
      ∀ F : V.Fib 0 r ⥤ V'.Fib 0 r, PreservesFiniteColimits F →
        (∀ (x : V.Fib 0 r) (z : ℂ), F.map (V.scal x z) = V'.scal (F.obj x) z) →
          ∃ G : RexHom V V', Nonempty ((RexHom.fib 0 r).obj G ≅ F) := by
    rintro _ rfl F hF hF'
    obtain ⟨G, hG, h⟩ := hV.exists_map hV' (fun | 0 => F) (fun | 0 => hF) (fun | 0 => hF')
    exact ⟨⟨G, hG⟩, h 0⟩
  exact key (𝟙 _) (hom_ext_one rfl) F inferInstance hF

/-- Transformations of right exact displayed functors over `⟨1⟩` are those of their functors. -/
theorem IsRexFamily.bijective_functor_map (hV : V.IsRexFamily) (hV' : V'.IsRexFamily)
    (F G : RexHom V V') : Function.Bijective (RexHom.functor.map : (F ⟶ G) → _) := by
  have key : ∀ r : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ), SegalGamma.segalMorphism 1 0 = r →
      Function.Bijective ((RexHom.fib 0 r).map : (F ⟶ G) → _) := by
    rintro _ rfl
    refine (Function.bijective_iff_existsUnique _).2 fun τ => ?_
    obtain ⟨t, ht, hu⟩ := hV.existsUnique_trans hV' F.isRexMap G.isRexMap (fun | 0 => τ)
    exact ⟨t, NatTrans.ext (funext fun x => ht 0 x), fun s hs => hu s fun
      | 0 => fun x => congrArg (fun τ => τ.app x) hs⟩
  exact key (𝟙 _) (hom_ext_one rfl)

/-- The inverse of a reading is linear. -/
theorem IsReading.inv_map_smul {A : CatCObj} {ε : V.cat ⥤ A} (hε : IsReading ε)
    [ε.IsEquivalence] (x : A) (z : ℂ) : ε.inv.map (z • 𝟙 x) = V.scal (ε.inv.obj x) z :=
  ε.map_injective (by simp [hε.map_scal]; rfl)

/-- Read on given categories, a right exact displayed functor is a right exact linear functor. -/
theorem IsReading.isRightExactLinear {A B : CatCObj} {ε : V.cat ⥤ A} (hε : IsReading ε)
    [ε.IsEquivalence] {δ : V'.cat ⥤ B} (hδ : IsReading δ) (G : RexHom V V') :
    TensorCat.IsRightExactLinear ℂ (ε.inv ⋙ RexHom.functor.obj G ⋙ δ) := by
  have := hδ.isEquivalence
  have := hasZeroObject_of_hasInitial_object (C := A)
  have := hasZeroObject_of_hasInitial_object (C := B)
  have := HasBinaryBiproducts.of_hasBinaryCoproducts (C := A)
  have : PreservesFiniteColimits (RexHom.functor.obj G) :=
    G.isRexMap.preservesFiniteColimits 0 (𝟙 _)
  have := comp_preservesFiniteColimits (RexHom.functor.obj G) δ
  have := comp_preservesFiniteColimits ε.inv (RexHom.functor.obj G ⋙ δ)
  refine ⟨rightExactFunctor_le_additiveFunctor _ _ _ this, ⟨fun f z => ?_⟩, this⟩
  rw [← Category.id_comp (z • f), Linear.comp_smul, ← Linear.smul_comp, Functor.map_comp]
  have h (x : V.cat) : (RexHom.functor.obj G).map (V.scal x z) =
    V'.scal ((RexHom.functor.obj G).obj x) z := G.isRexMap.map_scal x z
  simp [hε.inv_map_smul, h, hδ.map_scal]

/-- Right exact linear functors are right exact displayed functors over `⟨1⟩`. -/
theorem exists_labelFunctor (hV : V.IsRexFamily) (hV' : V'.IsRexFamily) {A B : CatCObj}
    {ε : V.cat ⥤ A} (hε : IsReading ε) {δ : V'.cat ⥤ B} (hδ : IsReading δ) :
    ∃ (L : (A ⟶ B) ⥤ RexHom V V')
      (φ : ∀ F : A ⟶ B, RexHom.functor.obj (L.obj F) ⋙ δ ≅ ε ⋙ F.functor),
      L.IsEquivalence ∧ ∀ {F G : A ⟶ B} (η : F ⟶ G),
        Functor.whiskerRight (RexHom.functor.map (L.map η)) δ ≫ (φ G).hom =
          (φ F).hom ≫ Functor.whiskerLeft ε η := by
  have := hε.isEquivalence
  have := hδ.isEquivalence
  have : (RexHom.functor : RexHom V V' ⥤ _).Full :=
    ⟨fun {F G} => (hV.bijective_functor_map hV' F G).2⟩
  have : (RexHom.functor : RexHom V V' ⥤ _).Faithful :=
    ⟨fun {F G} _ _ h => (hV.bijective_functor_map hV' F G).1 h⟩
  let U : (A ⟶ B) ⥤ A ⥤ B := { obj F := F.functor, map η := η }
  have : U.Full := ⟨fun τ => ⟨τ, rfl⟩⟩
  have : U.Faithful := ⟨fun h => h⟩
  let H : (A ⟶ B) ⥤ V.cat ⥤ B := U ⋙ (Functor.whiskeringLeft _ _ _).obj ε
  let K : RexHom V V' ⥤ V.cat ⥤ B := RexHom.functor ⋙ (Functor.whiskeringRight _ _ _).obj δ
  have hK (F : A ⟶ B) : K.essImage (H.obj F) := by
    have := comp_preservesFiniteColimits F.functor δ.inv
    have := comp_preservesFiniteColimits ε (F.functor ⋙ δ.inv)
    obtain ⟨G, ⟨e⟩⟩ := hV.exists_rexHom hV' (ε ⋙ F.functor ⋙ δ.inv) fun x z => by
      simp [hδ.inv_map_smul, hε.map_scal, Functor.map_smul]
    exact ⟨G, ⟨Functor.isoWhiskerRight e δ ≪≫
      Functor.isoWhiskerLeft (ε ⋙ F.functor) δ.asEquivalence.counitIso⟩⟩
  let e : Functor.essImage.liftFunctor H K hK ⋙ K ≅ H := Functor.essImage.liftFunctorCompIso H K hK
  have := Functor.Faithful.of_comp_iso e
  have := Functor.Full.of_comp_faithful_iso e
  refine ⟨_, fun F => e.app F, { essSurj := ⟨fun G => ?_⟩ }, fun η => e.hom.naturality η⟩
  obtain ⟨_, _, _⟩ := hε.isRightExactLinear hδ G
  let F : A ⟶ B := { functor := ε.inv ⋙ RexHom.functor.obj G ⋙ δ }
  exact ⟨F, ⟨K.preimageIso (e.app F ≪≫ Functor.isoWhiskerRight ε.asEquivalence.unitIso.symm
    (RexHom.functor.obj G ⋙ δ))⟩⟩

end FurtherProofs.CatC.Displayed
