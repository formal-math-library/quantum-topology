import Canon.Lemmas.DerivedGeometry.Laft.AlgebraModules
import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Colimits of algebras on elements

A cocone of commutative algebras on a filtered diagram of any size is a colimit when every
element comes from a stage and elements with equal images agree later.  So a colimit of algebras
with modules on elements gives colimits of the algebras and of the trivial extensions.

## Main definitions and results

* `DerivedGeometry.nonempty_isColimit_of_elements`: the criterion.
* `DerivedGeometry.AlgebraModule.extensions`: the trivial extensions.
* `DerivedGeometry.AlgebraModule.IsElementwiseColimit.nonempty_isColimit_algebras`,
  `DerivedGeometry.AlgebraModule.IsElementwiseColimit.nonempty_isColimit_extensions`.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [Category.{u} J] [IsFiltered J]

/-- **Filtered colimits of algebras on elements.** -/
theorem nonempty_isColimit_of_elements {G : J ⥤ CommAlgCat.{u} k} (d : Cocone G)
    (hsurj : ∀ x : d.pt, ∃ (i : J) (y : G.obj i), (d.ι.app i).hom y = x)
    (hinj : ∀ {i : J} (y y' : G.obj i), (d.ι.app i).hom y = (d.ι.app i).hom y' →
      ∃ (l : J) (f : i ⟶ l), (G.map f).hom y = (G.map f).hom y') :
    Nonempty (IsColimit d) := by
  choose stage elt helt using hsurj
  -- images in another cocone depend on the image alone
  have wd : ∀ (s : Cocone G) {i i' : J} (y : G.obj i) (y' : G.obj i'),
      (d.ι.app i).hom y = (d.ι.app i').hom y' → (s.ι.app i).hom y = (s.ι.app i').hom y' := by
    intro s i i' y y' h
    let l := IsFiltered.max i i'
    obtain ⟨l', f, hf⟩ := hinj ((G.map (IsFiltered.leftToMax i i')).hom y)
      ((G.map (IsFiltered.rightToMax i i')).hom y') (by
        rw [← CommAlgCat.comp_apply, d.w, ← CommAlgCat.comp_apply, d.w, h])
    have e := congrArg (s.ι.app l').hom hf
    simp only [← CommAlgCat.comp_apply, Category.assoc, s.w] at e
    exact e
  have val : ∀ (s : Cocone G) {i : J} (y : G.obj i),
      (s.ι.app (stage ((d.ι.app i).hom y))).hom (elt ((d.ι.app i).hom y)) = (s.ι.app i).hom y :=
    fun s i y => wd s _ _ (helt _)
  -- two elements come from one stage
  have pair : ∀ x x' : d.pt, ∃ (i : J) (y y' : G.obj i),
      (d.ι.app i).hom y = x ∧ (d.ι.app i).hom y' = x' := fun x x' =>
    ⟨IsFiltered.max (stage x) (stage x'), (G.map (IsFiltered.leftToMax _ _)).hom (elt x),
      (G.map (IsFiltered.rightToMax _ _)).hom (elt x'),
      by rw [← CommAlgCat.comp_apply, d.w, helt],
      by rw [← CommAlgCat.comp_apply, d.w, helt]⟩
  let i₀ : J := IsFiltered.nonempty.some
  let f : ∀ s : Cocone G, d.pt →ₐ[k] s.pt := fun s =>
    { toFun := fun x => (s.ι.app (stage x)).hom (elt x)
      map_one' := by
        conv_lhs => rw [← map_one (d.ι.app i₀).hom]
        rw [val, map_one]
      map_zero' := by
        conv_lhs => rw [← map_zero (d.ι.app i₀).hom]
        rw [val, map_zero]
      map_mul' := fun x x' => by
        obtain ⟨i, y, y', rfl, rfl⟩ := pair x x'
        rw [← map_mul, val, val, val, map_mul]
      map_add' := fun x x' => by
        obtain ⟨i, y, y', rfl, rfl⟩ := pair x x'
        rw [← map_add, val, val, val, map_add]
      commutes' := fun r => by
        refine Eq.trans ?_ ((s.ι.app i₀).hom.commutes r)
        rw [← val s (algebraMap k (G.obj i₀) r), AlgHom.commutes (d.ι.app i₀).hom r]
        rfl }
  exact ⟨{
    desc := fun s => CommAlgCat.ofHom (f s)
    fac := fun s i => CommAlgCat.hom_ext (AlgHom.ext fun y => val s y)
    uniq := fun s m hm => CommAlgCat.hom_ext (AlgHom.ext fun x => by
      conv_lhs => rw [← helt x]
      rw [← CommAlgCat.comp_apply, hm]
      rfl) }⟩

namespace AlgebraModule

/-- The trivial extensions. -/
def extensions : AlgebraModule.{u} k ⥤ CommAlgCat.{u} k where
  obj X := CommAlgCat.of k (TrivSqZeroExt X.algebra X.module)
  map f := CommAlgCat.ofHom (extensionMap f.algebraMap f.moduleMap f.moduleMap_smul)
  map_id X := CommAlgCat.hom_ext (AlgHom.ext fun x => TrivSqZeroExt.ext
    (fst_extensionMap _ _ (𝟙 X : X ⟶ X).moduleMap_smul x)
    (snd_extensionMap _ _ (𝟙 X : X ⟶ X).moduleMap_smul x))
  map_comp f g := CommAlgCat.hom_ext (AlgHom.ext fun x => TrivSqZeroExt.ext
    ((fst_extensionMap _ _ (f ≫ g).moduleMap_smul x).trans ((congrArg g.algebraMap
      (fst_extensionMap f.algebraMap f.moduleMap f.moduleMap_smul x).symm).trans
        (fst_extensionMap g.algebraMap g.moduleMap g.moduleMap_smul _).symm))
    ((snd_extensionMap _ _ (f ≫ g).moduleMap_smul x).trans ((congrArg g.moduleMap
      (snd_extensionMap f.algebraMap f.moduleMap f.moduleMap_smul x).symm).trans
        (snd_extensionMap g.algebraMap g.moduleMap g.moduleMap_smul _).symm)))

/-- The algebra part of an image in the trivial extensions. -/
theorem fst_extensions_map {X X' : AlgebraModule.{u} k} (f : X ⟶ X')
    (x : TrivSqZeroExt X.algebra X.module) :
    TrivSqZeroExt.fst ((extensions.map f).hom x : TrivSqZeroExt X'.algebra X'.module) =
      f.algebraMap (TrivSqZeroExt.fst x) :=
  fst_extensionMap f.algebraMap f.moduleMap f.moduleMap_smul x

/-- The module part of an image in the trivial extensions. -/
theorem snd_extensions_map {X X' : AlgebraModule.{u} k} (f : X ⟶ X')
    (x : TrivSqZeroExt X.algebra X.module) :
    TrivSqZeroExt.snd ((extensions.map f).hom x : TrivSqZeroExt X'.algebra X'.module) =
      f.moduleMap (TrivSqZeroExt.snd x) :=
  snd_extensionMap f.algebraMap f.moduleMap f.moduleMap_smul x

variable {F : J ⥤ AlgebraModule.{u} k} {c : Cocone F}

/-- The algebras form a colimit. -/
theorem IsElementwiseColimit.nonempty_isColimit_algebras (hc : IsElementwiseColimit c) :
    Nonempty (IsColimit (algebras.mapCocone c)) :=
  nonempty_isColimit_of_elements _ hc.exists_algebra fun y y' h => hc.exists_algebra_eq y y' h

/-- The trivial extensions form a colimit. -/
theorem IsElementwiseColimit.nonempty_isColimit_extensions (hc : IsElementwiseColimit c) :
    Nonempty (IsColimit (extensions.mapCocone c)) := by
  refine nonempty_isColimit_of_elements _ (fun x => ?_) fun {i} y y' h => ?_
  · obtain ⟨i, t, ht⟩ := hc.exists_algebra (TrivSqZeroExt.fst x)
    obtain ⟨i', n, hn⟩ := hc.exists_module (TrivSqZeroExt.snd x)
    refine ⟨IsFiltered.max i i',
      (TrivSqZeroExt.inl ((F.map (IsFiltered.leftToMax i i')).algebraMap t) +
        TrivSqZeroExt.inr ((F.map (IsFiltered.rightToMax i i')).moduleMap n) :
        TrivSqZeroExt _ _), ?_⟩
    refine TrivSqZeroExt.ext ((fst_extensions_map _ _).trans ?_)
      ((snd_extensions_map _ _).trans ?_)
    · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, ← ht]
      exact DFunLike.congr_fun (congrArg Hom.algebraMap (c.w (IsFiltered.leftToMax i i'))) t
    · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, ← hn]
      exact DFunLike.congr_fun (congrArg Hom.moduleMap (c.w (IsFiltered.rightToMax i i'))) n
  · obtain ⟨l, f, hf⟩ := hc.exists_algebra_eq (TrivSqZeroExt.fst y) (TrivSqZeroExt.fst y')
      ((fst_extensions_map _ y).symm.trans
        ((congrArg TrivSqZeroExt.fst h).trans (fst_extensions_map _ y')))
    have hw : ∀ z, (c.ι.app l).moduleMap ((F.map f).moduleMap z) = (c.ι.app i).moduleMap z :=
      fun z => DFunLike.congr_fun (congrArg Hom.moduleMap (c.w f)) z
    obtain ⟨l', g, hg⟩ := hc.exists_module_eq ((F.map f).moduleMap (TrivSqZeroExt.snd y))
      ((F.map f).moduleMap (TrivSqZeroExt.snd y')) (by
        rw [hw, hw]
        exact (snd_extensions_map _ y).symm.trans
          ((congrArg TrivSqZeroExt.snd h).trans (snd_extensions_map _ y')))
    refine ⟨l', f ≫ g, TrivSqZeroExt.ext ?_ ?_⟩
    · refine (fst_extensions_map _ y).trans (Eq.trans ?_ (fst_extensions_map _ y').symm)
      rw [F.map_comp]
      exact congrArg (F.map g).algebraMap hf
    · refine (snd_extensions_map _ y).trans (Eq.trans ?_ (snd_extensions_map _ y').symm)
      rw [F.map_comp]
      exact hg

end AlgebraModule

end DerivedGeometry

end
