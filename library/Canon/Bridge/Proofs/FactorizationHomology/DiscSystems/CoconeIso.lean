/-
Isomorphisms of cocones on systems of discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Cocone

/-!
# Isomorphisms of cocones

The morphisms of cocones on a system of discs are isomorphisms; they compose with colimit
preserving linear functors, and composition commutes with pullback along maps of systems.

## Main definitions

* `DiscSystem.Cocone.toIso`: a morphism as an isomorphism.
* `DiscSystem.Cocone.postcompHom`: a morphism followed by a functor.
* `DiscSystem.Cocone.comapPostcompIso`: pullback and composition commute.
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem.Cocone

universe w uY uZ uA vA uE vE uF vF

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A]
  [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] {k : Type w} [CommRing k] [Linear k A]
  [Linear k E] {σ σ' : Cocone S A E k}

/-- A morphism of cocones as an isomorphism. -/
def toIso (f : σ ⟶ σ') : σ ≅ σ' where
  hom := f
  inv :=
    { iso := fun r => (f.iso r).symm
      relabel_comm := fun τ => by
        simp only [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, f.relabel_comm τ]
        simp [← Functor.whiskerLeft_comp_assoc, ← Functor.whiskerRight_comp]
      fuse_comm := fun r => by
        rw [← cancel_epi (Functor.whiskerLeft (S.preFunctor (DiscConfiguration.pair r))
          (f.iso (r + 2)).hom), ← Category.assoc, ← f.fuse_comm r]
        simp [← Functor.whiskerLeft_comp_assoc, ← Functor.whiskerRight_comp]
      unit_comm := fun r => by
        rw [← cancel_epi (Functor.whiskerLeft (S.preFunctor (DiscConfiguration.drop r))
          (f.iso r).hom), ← Category.assoc, ← f.unit_comm r]
        simp [← Functor.whiskerLeft_comp_assoc, ← Functor.whiskerRight_comp] }
  hom_inv_id := Hom.ext (funext fun r => (f.iso r).self_symm_id)
  inv_hom_id := Hom.ext (funext fun r => (f.iso r).symm_self_id)

variable {E' : Type uF} [Category.{vF} E'] [Preadditive E'] [Linear k E'] (Φ : E ⥤ E')
  [Φ.Additive] [Φ.Linear k] [PreservesColimitsOfSize.{vA, vA} Φ]

/-- A morphism of cocones followed by a functor. -/
def postcompHom (f : σ ⟶ σ') : σ.postcomp Φ ⟶ σ'.postcomp Φ where
  iso r := Functor.isoWhiskerRight (f.iso r) ((Functor.whiskeringRight _ _ _).obj Φ)
  relabel_comm τ := by
    ext e X
    exact (Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map (congr_app (congr_app (f.relabel_comm τ) e) X)).trans (Φ.map_comp _ _))
  fuse_comm r := by
    ext e X
    exact (Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map (congr_app (congr_app (f.fuse_comm r) e) X)).trans (Φ.map_comp _ _))
  unit_comm r := by
    ext e X
    exact (Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map (congr_app (congr_app (f.unit_comm r) e) X)).trans (Φ.map_comp _ _))

/-- Pullback commutes with composition with a functor. -/
def comapPostcompIso (φ : Map S T) (τ : Cocone T A E k) :
    (τ.postcomp Φ).comap φ ≅ (τ.comap φ).postcomp Φ :=
  toIso
    { iso := fun r => Iso.refl _
      relabel_comm := fun τ' => by
        ext e X
        simp [comap, postcomp, Ops.pullback, Ops.postcomp, Map.preIso, eqToHom_app, eqToHom_map]
      fuse_comm := fun r => by
        ext e X
        simp [comap, postcomp, Ops.pullback, Ops.postcomp, Map.preIso, eqToHom_app, eqToHom_map]
      unit_comm := fun r => by
        ext e X
        simp [comap, postcomp, Ops.pullback, Ops.postcomp, Map.preIso, eqToHom_app, eqToHom_map] }

end FactorizationHomology.Bridge.DiscSystem.Cocone

end
