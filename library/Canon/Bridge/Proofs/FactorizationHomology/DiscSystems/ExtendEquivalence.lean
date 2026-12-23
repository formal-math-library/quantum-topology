/-
Pullback of cocones along an equivalence of systems of discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Extend

/-!
# Pullback along an equivalence of systems is an equivalence

If a map of systems induces equivalences of the fundamental groupoids of the spaces of families,
morphisms of pulled back cocones descend uniquely, and every cocone is the pullback of its
extension.

## Main results

* `DiscSystem.isEquivalence_comapFunctor`: pullback is an equivalence.
-/

open CategoryTheory Limits MonoidalCategory Canon DiscConfiguration

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe w uY uZ uA vA uE vE

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A]
  [MonoidalCategory A] {E : Type uE} [Category.{vE} E] (φ : Map S T)
  [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence]
  {k : Type w} [CommRing k] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Linear k A] [Preadditive E] [Linear k E]

omit [MonoidalCategory A] [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
/-- A morphism of pulled back cocones at an operation, moved to the systems below. -/
theorem descend_comm {s r n : ℕ} (c : DiscConfiguration s r) {V V' : Value T A E}
    (F : ((Fin s → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E)) (F' : ((Fin r → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E))
    (α : T.preFunctor c ⋙ V s ⋙ F ⟶ V r ⋙ F') (α' : T.preFunctor c ⋙ V' s ⋙ F ⟶ V' r ⋙ F')
    (fs : V s ⟶ V' s) (fr : V r ⟶ V' r) (x : FundamentalGroupoid (S.Y r))
    (h : ((Functor.whiskerRight (φ.preIso c).hom (V s ⋙ F)).app x ≫
        α.app ((FundamentalGroupoid.map (φ.toMap r)).obj x)) ≫
        F'.map (fr.app ((FundamentalGroupoid.map (φ.toMap r)).obj x)) =
      F.map (fs.app ((FundamentalGroupoid.map (φ.toMap s)).obj ((S.preFunctor c).obj x))) ≫
        (Functor.whiskerRight (φ.preIso c).hom (V' s ⋙ F)).app x ≫
          α'.app ((FundamentalGroupoid.map (φ.toMap r)).obj x)) :
    α.app ((FundamentalGroupoid.map (φ.toMap r)).obj x) ≫
        F'.map (fr.app ((FundamentalGroupoid.map (φ.toMap r)).obj x)) =
      F.map (fs.app ((T.preFunctor c).obj ((FundamentalGroupoid.map (φ.toMap r)).obj x))) ≫
        α'.app ((FundamentalGroupoid.map (φ.toMap r)).obj x) := by
  rw [φ.app_preFunctor_obj c fs x]
  simp [Map.preIso, eqToHom_map, eqToHom_app] at h ⊢
  simp [← h]

instance faithful_comapFunctor :
    (comapFunctor (k := k) (A := A) (E := E) φ).Faithful where
  map_injective {_ _ _ _} h := Cocone.Hom.ext <| funext fun r => Iso.ext <|
    (FundamentalGroupoid.map (φ.toMap r)).natTrans_ext_of_essSurj fun x =>
      congr_app (congrArg Iso.hom (congr_fun (congrArg Cocone.Hom.iso h) r)) x

instance full_comapFunctor : (comapFunctor (k := k) (A := A) (E := E) φ).Full where
  map_surjective {σ σ'} f := by
    refine ⟨{ iso := fun r => (FundamentalGroupoid.map (φ.toMap r)).descendNatIso (f.iso r)
              relabel_comm := fun {r} τ => ?_
              fuse_comm := fun r => ?_
              unit_comm := fun r => ?_ },
      Cocone.Hom.ext (funext fun r => Iso.ext (NatTrans.ext (funext fun x =>
        (FundamentalGroupoid.map (φ.toMap r)).descendTrans_app_obj (f.iso r).hom x)))⟩
    all_goals refine (FundamentalGroupoid.map (φ.toMap _)).natTrans_ext_of_essSurj fun x => ?_
    · refine descend_comm φ (DiscConfiguration.relabel τ) _ (𝟭 _) (σ.ops.relabel τ).hom
        (σ'.ops.relabel τ).hom
        ((FundamentalGroupoid.map (φ.toMap r)).descendNatIso (f.iso r)).hom
        ((FundamentalGroupoid.map (φ.toMap r)).descendNatIso (f.iso r)).hom x ?_
      simpa [comapFunctor, Cocone.comap, Ops.pullback, Functor.descendNatIso] using
        congr_app (f.relabel_comm τ) x
    · refine descend_comm φ (DiscConfiguration.pair r) (𝟭 _) _ (σ.ops.fuse r).hom
        (σ'.ops.fuse r).hom _ _ x ?_
      simpa [comapFunctor, Cocone.comap, Ops.pullback, Functor.descendNatIso] using congr_app (f.fuse_comm r) x
    · refine descend_comm φ (DiscConfiguration.drop r) (𝟭 _) _ (σ.ops.unit r).hom
        (σ'.ops.unit r).hom _ _ x ?_
      simpa [comapFunctor, Cocone.comap, Ops.pullback, Functor.descendNatIso] using congr_app (f.unit_comm r) x

/-- The pullback of an extended cocone is the cocone. -/
def Cocone.extendComapIso (σ : Cocone S A E k) : (σ.extend φ).comap φ ≅ σ where
  hom :=
    { iso := fun r => σ.value.extendIso φ r
      relabel_comm := fun τ => by
        ext x : 2
        exact (Category.assoc _ _ _).trans
          (σ.value.extendOp_app φ (DiscConfiguration.relabel τ) _ (𝟭 _) (σ.ops.relabel τ) x)
      fuse_comm := fun r => by
        ext x : 2
        exact (Category.assoc _ _ _).trans
          (σ.value.extendOp_app φ (pair r) (𝟭 _) _ (σ.ops.fuse r) x)
      unit_comm := fun r => by
        ext x : 2
        exact (Category.assoc _ _ _).trans
          (σ.value.extendOp_app φ (drop r) (𝟭 _) _ (σ.ops.unit r) x) }
  inv :=
    { iso := fun r => (σ.value.extendIso φ r).symm
      relabel_comm := fun τ => by
        ext x : 2
        exact σ.value.extendOp_comm φ (DiscConfiguration.relabel τ) _ (𝟭 _) (σ.ops.relabel τ) x
      fuse_comm := fun r => by
        ext x : 2
        exact σ.value.extendOp_comm φ (pair r) (𝟭 _) _ (σ.ops.fuse r) x
      unit_comm := fun r => by
        ext x : 2
        exact σ.value.extendOp_comm φ (drop r) (𝟭 _) _ (σ.ops.unit r) x }
  hom_inv_id := Cocone.Hom.ext (funext fun _ => Iso.self_symm_id _)
  inv_hom_id := Cocone.Hom.ext (funext fun _ => Iso.symm_self_id _)

instance essSurj_comapFunctor : (comapFunctor (k := k) (A := A) (E := E) φ).EssSurj where
  mem_essImage σ := ⟨σ.extend φ, ⟨σ.extendComapIso φ⟩⟩

/-- Pullback of cocones along an equivalence of systems is an equivalence. -/
instance isEquivalence_comapFunctor :
    (comapFunctor (k := k) (A := A) (E := E) φ).IsEquivalence where

end FactorizationHomology.Bridge.DiscSystem

end
