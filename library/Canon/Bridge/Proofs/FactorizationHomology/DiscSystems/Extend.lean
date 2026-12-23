/-
Cocones extended along maps of systems of discs which are equivalences on paths of families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Cocone
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.PathInvariance
import Canon.Other.Proofs.Lemmas.Category.FullEssSurjDescent

/-!
# Extension along equivalences of systems

When a map of systems induces equivalences of the fundamental groupoids of the spaces of families,
pullback of cocones along it is an equivalence: values and operations descend, and the laws hold
at all families as they hold at those coming from the source and are kept along paths.

## Main definitions

* `DiscSystem.Ops.extend`: the extended operations.
* `DiscSystem.Cocone.extend`: the extended cocone.

## Main results

* `DiscSystem.isEquivalence_comapFunctor`: pullback is an equivalence.
-/

open CategoryTheory Limits MonoidalCategory Canon DiscConfiguration

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe w uY uZ uA vA uE vE

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A]
  {E : Type uE} [Category.{vE} E] (φ : Map S T)

/-- A natural transformation at the smaller discs inside the image of a family, through the image
of the smaller discs. -/
theorem Map.app_preFunctor_obj {C : Type*} [Category C] {s r : ℕ} (c : DiscConfiguration s r)
    {F F' : FundamentalGroupoid (T.Y s) ⥤ C} (η : F ⟶ F') (x : FundamentalGroupoid (S.Y r)) :
    η.app ((T.preFunctor c).obj ((FundamentalGroupoid.map (φ.toMap r)).obj x)) =
      eqToHom (congrArg F.obj (Functor.congr_obj (φ.preFunctor_comp c) x).symm) ≫
        η.app ((FundamentalGroupoid.map (φ.toMap s)).obj ((S.preFunctor c).obj x)) ≫
          eqToHom (congrArg F'.obj (Functor.congr_obj (φ.preFunctor_comp c) x)) :=
  dcongr_arg η.app (Functor.congr_obj (φ.preFunctor_comp c) x).symm

variable [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence]

/-- The values extended along an equivalence of systems. -/
abbrev Value.extend (V : Value S A E) : Value T A E :=
  fun r => (FundamentalGroupoid.map (φ.toMap r)).descend (V r) fun _ _ h =>
    congrArg (V r).map ((FundamentalGroupoid.map (φ.toMap r)).map_injective h)

/-- The extended values at the families of the source are the values. -/
def Value.extendIso (V : Value S A E) (r : ℕ) :
    (V.extend φ).pullback φ r ≅ V r :=
  (FundamentalGroupoid.map (φ.toMap r)).descendIso (V r) fun _ _ h =>
    congrArg (V r).map ((FundamentalGroupoid.map (φ.toMap r)).map_injective h)

variable [MonoidalCategory A] {V : Value S A E}

/-- An operation extended along an equivalence of systems. -/
def Value.extendOp (V : Value S A E) {s r n : ℕ} (c : DiscConfiguration s r)
    (F : ((Fin s → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E)) (F' : ((Fin r → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E))
    (α : S.preFunctor c ⋙ V s ⋙ F ≅ V r ⋙ F') :
    T.preFunctor c ⋙ V.extend φ s ⋙ F ≅ V.extend φ r ⋙ F' :=
  (FundamentalGroupoid.map (φ.toMap r)).descendNatIso
    ((Functor.isoWhiskerRight (φ.preIso c) (V.extend φ s ⋙ F)).symm ≪≫
      Functor.isoWhiskerLeft (S.preFunctor c) (Functor.isoWhiskerRight (V.extendIso φ s) F) ≪≫
      α ≪≫ (Functor.isoWhiskerRight (V.extendIso φ r) F').symm)

omit [MonoidalCategory A] in
/-- The extended operation at the image of a family. -/
theorem Value.extendOp_app (V : Value S A E) {s r n : ℕ} (c : DiscConfiguration s r)
    (F : ((Fin s → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E)) (F' : ((Fin r → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E))
    (α : S.preFunctor c ⋙ V s ⋙ F ≅ V r ⋙ F') (x : FundamentalGroupoid (S.Y r)) :
    (Functor.whiskerRight (φ.preIso c).hom (V.extend φ s ⋙ F)).app x ≫
        (V.extendOp φ c F F' α).hom.app ((FundamentalGroupoid.map (φ.toMap r)).obj x) ≫
          F'.map ((V.extendIso φ r).hom.app x) =
      F.map ((V.extendIso φ s).hom.app ((S.preFunctor c).obj x)) ≫ α.hom.app x := by
  simp [Value.extendOp, Functor.descendNatIso, Map.preIso, eqToHom_map, eqToHom_app,
    ← Functor.map_comp]

omit [MonoidalCategory A] in
/-- The extended operation at the image of a family, read backwards. -/
theorem Value.extendOp_comm (V : Value S A E) {s r n : ℕ} (c : DiscConfiguration s r)
    (F : ((Fin s → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E)) (F' : ((Fin r → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E))
    (α : S.preFunctor c ⋙ V s ⋙ F ≅ V r ⋙ F') (x : FundamentalGroupoid (S.Y r)) :
    α.hom.app x ≫ F'.map ((V.extendIso φ r).inv.app x) =
      F.map ((V.extendIso φ s).inv.app ((S.preFunctor c).obj x)) ≫
        (Functor.whiskerRight (φ.preIso c).hom (V.extend φ s ⋙ F)).app x ≫
          (V.extendOp φ c F F' α).hom.app ((FundamentalGroupoid.map (φ.toMap r)).obj x) := by
  simp [Value.extendOp, Functor.descendNatIso, Map.preIso, eqToHom_map, eqToHom_app,
    ← Functor.map_comp_assoc]

/-- The operations extended along an equivalence of systems. -/
def Ops.extend (O : Ops V) : Ops (V.extend φ) where
  relabel τ := V.extendOp φ (DiscConfiguration.relabel τ) _ (𝟭 _) (O.relabel τ)
  fuse r := V.extendOp φ (pair r) (𝟭 _) _ (O.fuse r)
  unit r := V.extendOp φ (drop r) (𝟭 _) _ (O.unit r)

/-- The operations correspond to the extended ones. -/
def Ops.extendComparison (O : Ops V) : Comparison O (O.extend φ) φ (𝟭 E) where
  app r := NatIso.ofComponents (fun x => NatIso.ofComponents (fun _ => Iso.refl _)
    fun f => (Category.comp_id _).trans (Category.id_comp _).symm) (fun f => by
      ext X
      exact (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫ (V.extendIso φ r).symm
  relabel_comm τ e X := by
    have h := congr_app (V.extendOp_comm φ (DiscConfiguration.relabel τ) _ (𝟭 _)
      (O.relabel τ) ⟨e⟩) X
    simp [Map.preIso, eqToHom_map, eqToHom_app] at h
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans h).trans
      (congrArg (· ≫ _) (Category.id_comp _).symm)
  fuse_comm {r} e X := by
    have h := congr_app (V.extendOp_comm φ (pair r) (𝟭 _) _
      (O.fuse r) ⟨e⟩) X
    simp [Map.preIso, eqToHom_map, eqToHom_app] at h
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans h).trans
      (congrArg (· ≫ _) (Category.id_comp _).symm)
  unit_comm {r} e X := by
    have h := congr_app (V.extendOp_comm φ (drop r) (𝟭 _) _
      (O.unit r) ⟨e⟩) X
    simp [Map.preIso, eqToHom_map, eqToHom_app] at h
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans h).trans
      (congrArg (· ≫ _) (Category.id_comp _).symm)

variable {k : Type w} [CommRing k] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Linear k A] [Preadditive E] [Linear k E]

/-- A cocone extended along an equivalence of systems. -/
def Cocone.extend (σ : Cocone S A E k) : Cocone T A E k where
  value := σ.value.extend φ
  ops := σ.ops.extend φ
  preservesColimits _ := σ.preservesColimits _
  additive _ := σ.additive _
  linear _ := σ.linear _
  laws := ((σ.ops.extendComparison φ).lawsOn_image σ.laws).of_joined.mono fun r e _ =>
    let G := FundamentalGroupoid.map (φ.toMap r)
    let ⟨p, _⟩ := Path.Homotopic.Quotient.mk_surjective (G.objObjPreimageIso ⟨e⟩).hom
    ⟨_, ⟨(G.objPreimage ⟨e⟩).as, trivial, rfl⟩, ⟨p⟩⟩

end FactorizationHomology.Bridge.DiscSystem

end
