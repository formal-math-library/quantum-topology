/-
Composition of comparisons, and morphisms of cocones from comparisons.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Cocone

/-!
# Composing comparisons

Comparisons compose along composed maps of systems and composed functors, and a comparison of
cocones over the identities is a morphism of cocones.

## Main definitions

* `DiscSystem.Comparison.comp`.
* `DiscSystem.Cocone.homOfComparison`.
-/

open CategoryTheory Limits MonoidalCategory Canon DiscConfiguration

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe w uY uZ uW uA vA uE vE uF vF uG vG

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {U : DiscSystem.{uW}}
  {A : Type uA} [Category.{vA} A] {E : Type uE} [Category.{vE} E] {E' : Type uF}
  [Category.{vF} E'] {E'' : Type uG} [Category.{vG} E''] [MonoidalCategory A]

omit [MonoidalCategory A] in
/-- Values along a composed map are the values along the two maps in turn. -/
def Value.compMapIso (φ : Map S T) (ψ : Map T U) (V : Value U A E) (r : ℕ) :
    FundamentalGroupoid.map (φ.toMap r) ⋙ FundamentalGroupoid.map (ψ.toMap r) ⋙ V r ≅
      FundamentalGroupoid.map ((φ.comp ψ).toMap r) ⋙ V r :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} p => by
    obtain ⟨p⟩ := p
    exact (Category.comp_id _).trans (Category.id_comp _).symm

omit [MonoidalCategory A] in
/-- Values along the identity are the values. -/
def Value.idMapIso (V : Value S A E) (r : ℕ) :
    V r ≅ FundamentalGroupoid.map ((Map.id S).toMap r) ⋙ V r :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} p => by
    obtain ⟨p⟩ := p
    exact (Category.comp_id _).trans (Category.id_comp _).symm

namespace Comparison

variable {V : Value S A E} {V' : Value T A E'} {V'' : Value U A E''} {O : Ops V} {O' : Ops V'}
  {O'' : Ops V''} {φ : Map S T} {ψ : Map T U} {Φ : E ⥤ E'} {Ψ : E' ⥤ E''}

/-- The first of two comparisons, followed by the second, at an operation. -/
theorem comp_comm (κ : Comparison O O' φ Φ) (κ' : Comparison O' O'' ψ Ψ) {p q : ℕ} {x : S.Y p}
    {y : S.Y q} {X : Fin p → A} {Y : Fin q → A} {z : T.Y p} (hz : φ.toMap p x = z) {w : U.Y p}
    (hw : ψ.toMap p z = w) (f : V.obj x X ⟶ V.obj y Y)
    (f' : V'.obj z X ⟶ V'.obj (φ.toMap q y) Y)
    (f'' : V''.obj w X ⟶ V''.obj (ψ.toMap q (φ.toMap q y)) Y)
    (h₁ : Φ.map f ≫ (κ.isoAt y Y).hom = (κ.isoAt x X).hom ≫ (V'.cast hz rfl).hom ≫ f')
    (h₂ : Ψ.map f' ≫ (κ'.isoAt _ Y).hom = (κ'.isoAt z X).hom ≫ (V''.cast hw rfl).hom ≫ f'') :
    Ψ.map (Φ.map f) ≫ Ψ.map (κ.isoAt y Y).hom ≫ (κ'.isoAt _ Y).hom =
      Ψ.map (κ.isoAt x X).hom ≫ (κ'.isoAt _ X).hom ≫
        (V''.cast ((congrArg (ψ.toMap p) hz).trans hw) rfl).hom ≫ f'' := by
  subst hz hw
  rw [← Functor.map_comp_assoc, h₁, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, h₂]
  simp [Value.cast]

/-- The composite of two comparisons. -/
def comp (κ : Comparison O O' φ Φ) (κ' : Comparison O' O'' ψ Ψ) :
    Comparison O O'' (φ.comp ψ) (Φ ⋙ Ψ) where
  app r := Functor.isoWhiskerRight (κ.app r) ((Functor.whiskeringRight _ _ _).obj Ψ) ≪≫
    Functor.isoWhiskerLeft (FundamentalGroupoid.map (φ.toMap r)) (κ'.app r) ≪≫
    Value.compMapIso φ ψ V'' r
  relabel_comm τ e X :=
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))).trans
      ((comp_comm κ κ' (φ.toMap_pre _ e) (ψ.toMap_pre _ _) (O.relabelAt τ e X).hom _ _
        (κ.relabel_comm τ e X) (κ'.relabel_comm τ _ X)).trans
          ((congrArg (fun q => (_ ≫ q) ≫ _) (Category.comp_id _)).trans
            (Category.assoc _ _ _)).symm)
  fuse_comm e X :=
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))).trans
      ((comp_comm κ κ' (φ.toMap_pre _ e) (ψ.toMap_pre _ _) (O.fuseAt e X).hom _ _
        (κ.fuse_comm e X) (κ'.fuse_comm _ X)).trans
          ((congrArg (fun q => (_ ≫ q) ≫ _) (Category.comp_id _)).trans
            (Category.assoc _ _ _)).symm)
  unit_comm e X :=
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))).trans
      ((comp_comm κ κ' (φ.toMap_pre _ e) (ψ.toMap_pre _ _) (O.unitAt e X).hom _ _
        (κ.unit_comm e X) (κ'.unit_comm _ X)).trans
          ((congrArg (fun q => (_ ≫ q) ≫ _) (Category.comp_id _)).trans
            (Category.assoc _ _ _)).symm)

end Comparison

section Cocones

variable {k : Type w} [CommRing k] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Linear k A] [Preadditive E] [Linear k E] {σ σ' : Cocone S A E k}

/-- A comparison over the identities as a morphism of cocones. -/
def Cocone.homOfComparison (κ : Comparison σ.ops σ'.ops (Map.id S) (𝟭 E)) : σ ⟶ σ' where
  iso r := κ.app r ≪≫ (Value.idMapIso σ'.value r).symm
  relabel_comm τ := by
    ext ⟨e⟩ X
    exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (κ.relabel_comm τ e X)).trans
      (congrArg₂ (· ≫ ·) (Category.comp_id _).symm (Category.id_comp _))
  fuse_comm r := by
    ext ⟨e⟩ X
    exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (κ.fuse_comm e X)).trans
      (congrArg₂ (· ≫ ·) (Category.comp_id _).symm (Category.id_comp _))
  unit_comm r := by
    ext ⟨e⟩ X
    exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (κ.unit_comm e X)).trans
      (congrArg₂ (· ≫ ·) (Category.comp_id _).symm (Category.id_comp _))

end Cocones

end FactorizationHomology.Bridge.DiscSystem

end
