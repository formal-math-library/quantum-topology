/-
Squares of isomorphisms of disc cocones, and universal cocones are unique.
-/
import Canon.Other.Proofs.Lemmas.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Bridges

/-!
# Isomorphisms of disc cocones at one family of discs, and uniqueness of universal cocones

An isomorphism of disc cocones commutes with renumbering, splitting, forgetting and casts at each
family of discs and each tuple of labels. Two cocones on a surface that exhibit presentable
linear categories as its factorization homology have equivalent categories of values, by an
equivalence that carries the first cocone to the second.

* `FactorizationHomology.Bridge.homAt`: the isomorphism of the values at one family.
* `FactorizationHomology.Bridge.exists_isEquivalence_of_isFactorizationHomology`: uniqueness.
-/

universe w v u vE uE uD uS

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

open Canon (BalancedBraided DiscValue DiscEmbeddings DiscConfiguration SurfaceOrientation)

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}

section HomAt

variable {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {σ σ' : Canon.DiscCocone k A E o} (f : σ.Hom σ') {r : ℕ}

/-- An isomorphism of cocones at one family of discs and one tuple of labels. -/
def homAt (e : DiscEmbeddings o r) (X : Fin r → A) : σ.value.obj e X ≅ σ'.value.obj e X :=
  ((f.iso r).app ⟨e⟩).app X

theorem homAt_natural (e : DiscEmbeddings o r) {X Y : Fin r → A} (u : X ⟶ Y) :
    ((σ.value r).obj ⟨e⟩).map u ≫ (homAt f e Y).hom =
      (homAt f e X).hom ≫ ((σ'.value r).obj ⟨e⟩).map u :=
  (((f.iso r).hom.app ⟨e⟩).naturality u)

theorem homAt_cast {e e' : DiscEmbeddings o r} (he : e = e') {X X' : Fin r → A} (hX : X = X') :
    (σ.value.cast he hX).hom ≫ (homAt f e' X').hom =
      (homAt f e X).hom ≫ (σ'.value.cast he hX).hom := by
  subst he hX
  simp [DiscValue.cast]

theorem homAt_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) (X : Fin r → A) :
    (DiscValue.relabelAt (σ.relabel τ) e X).hom ≫ (homAt f e X).hom =
      (homAt f ((DiscConfiguration.relabel τ).precomp e) (X ∘ τ)).hom ≫
        (DiscValue.relabelAt (σ'.relabel τ) e X).hom :=
  congrArg (fun t => (t.app ⟨e⟩).app X) (f.relabel_comm τ)

theorem homAt_fuse (e : DiscEmbeddings o (r + 1)) (X : Fin (r + 2) → A) :
    (DiscValue.fuseAt σ.fuse e X).hom ≫ (homAt f e _).hom =
      (homAt f ((DiscConfiguration.pair r).precomp e) X).hom ≫
        (DiscValue.fuseAt σ'.fuse e X).hom :=
  congrArg (fun t => (t.app ⟨e⟩).app X) (f.fuse_comm r)

theorem homAt_unit (e : DiscEmbeddings o (r + 1)) (X : Fin r → A) :
    (DiscValue.unitAt σ.unit e X).hom ≫ (homAt f e _).hom =
      (homAt f ((DiscConfiguration.drop r).precomp e) X).hom ≫
        (DiscValue.unitAt σ'.unit e X).hom :=
  congrArg (fun t => (t.app ⟨e⟩).app X) (f.unit_comm r)

end HomAt

section Unique

section Hom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {σ σ' : Canon.DiscCocone k A E o}

/-- An isomorphism of cocones, as an isomorphism in the category of cocones. -/
def homToIso (f : σ.Hom σ') : σ ≅ σ' where
  hom := f
  inv := f.symm
  hom_inv_id := Canon.DiscCocone.Hom.ext (funext fun r => (f.iso r).self_symm_id)
  inv_hom_id := Canon.DiscCocone.Hom.ext (funext fun r => (f.iso r).symm_self_id)

variable {E' : Type uD} [Category.{v} E'] [Preadditive E'] [Linear k E'] (Φ : E ⥤ E')
  [Φ.Additive] [Φ.Linear k] [PreservesColimitsOfSize.{v, v} Φ]

/-- An isomorphism of cocones followed by a functor. -/
def postcompHom (f : σ.Hom σ') : (σ.postcomp Φ).Hom (σ'.postcomp Φ) where
  iso r := Functor.isoWhiskerRight (f.iso r) ((Functor.whiskeringRight _ _ _).obj Φ)
  relabel_comm τ := by
    ext e X
    exact (Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map (homAt_relabel f τ e.as X)).trans (Φ.map_comp _ _))
  fuse_comm r := by
    ext e X
    exact (Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map (homAt_fuse f e.as X)).trans (Φ.map_comp _ _))
  unit_comm r := by
    ext e X
    exact (Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map (homAt_unit f e.as X)).trans (Φ.map_comp _ _))

end Hom

variable {D D' : Canon.PresentableLinearCategory.{w, v, uD} k}
  {σ : Canon.DiscCocone k A D.carrier o} {τ : Canon.DiscCocone k A D'.carrier o}

/-- The identity morphism takes a cocone to itself. -/
def postcompId : ((σ.postcompFunctor D).obj (𝟙 D)).Hom σ where
  iso r := Iso.refl _
  relabel_comm τ := by ext e X; exact (Category.comp_id _).trans (Category.id_comp _).symm
  fuse_comm r := by ext e X; exact (Category.comp_id _).trans (Category.id_comp _).symm
  unit_comm r := by ext e X; exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A composite takes a cocone where its factors take it one after the other. -/
def postcompComp {E : Canon.PresentableLinearCategory.{w, v, uD} k} (Φ : D ⟶ E) (Ψ : E ⟶ D') :
    ((σ.postcompFunctor D').obj (Φ ≫ Ψ)).Hom
      ((((σ.postcompFunctor E).obj Φ).postcompFunctor D').obj Ψ) where
  iso r := Iso.refl _
  relabel_comm τ := by ext e X; exact (Category.comp_id _).trans (Category.id_comp _).symm
  fuse_comm r := by ext e X; exact (Category.comp_id _).trans (Category.id_comp _).symm
  unit_comm r := by ext e X; exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Morphisms that carry a factorization homology back to itself are isomorphic to the identity. -/
theorem nonempty_iso_id_of_roundTrip (hτ : τ.IsFactorizationHomology) (Φ : D' ⟶ D) (Ψ : D ⟶ D')
    (i : (τ.postcompFunctor D).obj Φ ≅ σ) (j : (σ.postcompFunctor D').obj Ψ ≅ τ) :
    Nonempty ((Φ ≫ Ψ).functor ≅ 𝟭 D'.carrier) := by
  have := hτ D'
  have := Ψ.linear
  have := Ψ.preservesColimits
  let h : (τ.postcompFunctor D').obj (Φ ≫ Ψ) ≅ (τ.postcompFunctor D').obj (𝟙 D') :=
    homToIso (postcompComp Φ Ψ) ≪≫ homToIso (postcompHom Ψ.functor i.hom) ≪≫ j ≪≫
      (homToIso postcompId).symm
  exact ⟨((τ.postcompFunctor D').preimage h.hom).iso⟩

/-- Two factorization homologies of one surface: a cocontinuous linear equivalence between the
categories of values carries one cocone to the other. -/
theorem exists_isEquivalence_of_isFactorizationHomology (hσ : σ.IsFactorizationHomology)
    (hτ : τ.IsFactorizationHomology) :
    ∃ Φ : D' ⟶ D, Φ.functor.IsEquivalence ∧ Nonempty ((τ.postcompFunctor D).obj Φ ≅ σ) := by
  have := hσ D'
  have := hτ D
  let Φ := (τ.postcompFunctor D).objPreimage σ
  let i := (τ.postcompFunctor D).objObjPreimageIso σ
  let Ψ := (σ.postcompFunctor D').objPreimage τ
  let j := (σ.postcompFunctor D').objObjPreimageIso τ
  obtain ⟨u⟩ := nonempty_iso_id_of_roundTrip hτ Φ Ψ i j
  obtain ⟨u'⟩ := nonempty_iso_id_of_roundTrip hσ Ψ Φ j i
  exact ⟨Φ, (CategoryTheory.Equivalence.mk Φ.functor Ψ.functor u.symm u').isEquivalence_functor,
    ⟨i⟩⟩

end Unique

end FactorizationHomology.Bridge
