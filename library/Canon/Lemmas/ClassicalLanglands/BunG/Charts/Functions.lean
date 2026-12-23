/-
Functions pulled back along affine charts.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorSections

/-!
# Functions pulled back along affine charts

A map `g : Spec A → Z` over `k` carrying everything into an open `W` pulls the functions on `W`
back to `A`; it does so bijectively when it is an open immersion with image `W`.

## Main definitions

* `ClassicalLanglands.BunG.specPullback`: the pullback.

## Main results

* `ClassicalLanglands.BunG.specPullback_comp`, `ClassicalLanglands.BunG.specPullback_overMap`:
  compatibility with composition.
* `ClassicalLanglands.BunG.bijective_specPullback`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace ClassicalLanglands.BunG

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] {Z Z' : Scheme.{u}} {z : Z ⟶ Spec (.of k)} {z' : Z' ⟶ Spec (.of k)}

/-- The global functions on the spectrum of an algebra are its elements. -/
theorem bijective_toSpecSections_algebra : Function.Bijective (toSpecSections (k := k) A) :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv

/-- The functions on an open `W` pulled back to `A` along `g : Spec A ⟶ Z`. -/
def specPullback (g : Spec (.of A) ⟶ Z)
    (hg : g ≫ z = Spec.map (CommRingCat.ofHom (algebraMap k A))) {W : Z.Opens}
    (e : ⊤ ≤ g ⁻¹ᵁ W) : overSections z W →ₐ[k] A :=
  (AlgEquiv.ofBijective (toSpecSections A) bijective_toSpecSections_algebra).symm.toAlgHom.comp
    (overMap g hg e)

variable {g : Spec (.of A) ⟶ Z} {hg : g ≫ z = Spec.map (CommRingCat.ofHom (algebraMap k A))}
  {W : Z.Opens} {e : ⊤ ≤ g ⁻¹ᵁ W}

/-- The pullback, as a global function on the spectrum. -/
theorem toSpecSections_specPullback (x : overSections z W) :
    toSpecSections A (specPullback g hg e x) = overMap g hg e x :=
  (AlgEquiv.ofBijective (toSpecSections A) bijective_toSpecSections_algebra).apply_symm_apply _

/-- Functions on `Spec A` pulled back along the map of spectra of `φ`. -/
theorem overMap_toSpecSections (φ : A →ₐ[k] B)
    (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k B))) (a : A) :
    overMap (Spec.map (CommRingCat.ofHom φ.toRingHom)) h (W' := ⊤) le_top (toSpecSections A a) =
      toSpecSections B (φ a) := by
  refine Eq.trans ?_ (congrArg (fun f => f.hom a)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom))).symm
  show (Scheme.Hom.appLE (Spec.map (CommRingCat.ofHom φ.toRingHom)) ⊤ ⊤ le_top).hom
      ((Scheme.ΓSpecIso (.of A)).inv.hom a) =
    (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom
      ((Scheme.ΓSpecIso (.of A)).inv.hom a)
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

/-- Pulling back further along a map of spectra applies the map of algebras. -/
theorem specPullback_comp (φ : A →ₐ[k] B) {g' : Spec (.of B) ⟶ Z}
    {hg' : g' ≫ z = Spec.map (CommRingCat.ofHom (algebraMap k B))} {e' : ⊤ ≤ g' ⁻¹ᵁ W}
    (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g = g') (x : overSections z W) :
    specPullback g' hg' e' x = φ (specPullback g hg e x) := by
  have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A)) =
        Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
  refine (bijective_toSpecSections_algebra (k := k)).1 ?_
  rw [toSpecSections_specPullback, ← overMap_toSpecSections φ hφ (specPullback g hg e x),
    toSpecSections_specPullback]
  exact (overMap_congr h.symm _ _ _ _ x).trans (overMap_comp g hg _ hφ e le_top x).symm

/-- Pullback after a pullback is the pullback along the composite. -/
theorem specPullback_overMap {h : Z ⟶ Z'} {hh : h ≫ z' = z} {W' : Z'.Opens}
    {eh : W ≤ h ⁻¹ᵁ W'} (x : overSections z' W') :
    specPullback g hg e (overMap h hh eh x) =
      specPullback (g ≫ h) (by rw [Category.assoc, hh, hg])
        (e.trans ((Opens.map g.base).map (homOfLE eh)).le) x := by
  refine (bijective_toSpecSections_algebra (k := k)).1 ?_
  rw [toSpecSections_specPullback, toSpecSections_specPullback, overMap_comp]

/-- Functions on `Spec A` pulled back to `B` along the map of spectra of `φ`. -/
theorem specPullback_toSpecSections (φ : A →ₐ[k] B) {g : Spec (.of B) ⟶ Spec (.of A)}
    {hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k B))}
    {e : ⊤ ≤ g ⁻¹ᵁ ⊤} (h : g = Spec.map (CommRingCat.ofHom φ.toRingHom)) (a : A) :
    specPullback g hg e (toSpecSections A a) = φ a := by
  subst h
  exact (bijective_toSpecSections_algebra (k := k)).1
    ((toSpecSections_specPullback _).trans (overMap_toSpecSections φ hg a))

/-- An open immersion with image `W` pulls back the functions on `W` bijectively. -/
theorem bijective_specPullback [IsOpenImmersion g] (hW : W ≤ g.opensRange) :
    Function.Bijective (specPullback g hg e) := by
  refine (AlgEquiv.ofBijective (toSpecSections A)
    bijective_toSpecSections_algebra).symm.bijective.comp ?_
  have : IsIso (g.app W) := g.isIso_app W hW
  have : IsIso (g.appLE W ⊤ e) := by
    have : (homOfLE e : (⊤ : (Spec (.of A)).Opens) ⟶ g ⁻¹ᵁ W) =
        eqToHom (top_le_iff.1 e).symm := rfl
    rw [Scheme.Hom.appLE, this]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso (g.appLE W ⊤ e)

end ClassicalLanglands.BunG
