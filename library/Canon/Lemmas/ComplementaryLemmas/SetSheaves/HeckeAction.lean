import Canon.Lemmas.ComplementaryLemmas.SetSheaves.TwistedProduct

/-!
# The Hecke action on skyscrapers

For families of modules, the Hecke action moves the sheaf `H_V` of a representation `V` along the
support: `H_V ⋆ δ_(g K)` has the stalk `(H_V)(g⁻¹ w)` at `w`.

## Main definitions

* `ComplementaryLemmas.SetSheaves.skyscraper x`: the family with the stalk `k` at `x` and no other stalks.
* `ComplementaryLemmas.SetSheaves.heckeStalkIso`: the stalks of the Hecke action on a skyscraper.
-/

universe u v u₁

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace ComplementaryLemmas.SetSheaves

open ModuleFamilies ShriekSheafFormalism

attribute [local instance] objAction

/-- A coproduct whose other terms are initial is the remaining term. -/
def sigmaIso {V : Type*} [Category V] {I : Type*} (f : I → V) [HasCoproduct f] (i₀ : I)
    (h : ∀ i, i ≠ i₀ → IsInitial (f i)) : ∐ f ≅ f i₀ :=
  open Classical in
  { hom := Limits.Sigma.desc fun i =>
      if hi : i = i₀ then eqToHom (congrArg f hi) else (h i hi).to _
    inv := Limits.Sigma.ι f i₀
    hom_inv_id := Limits.Sigma.hom_ext _ _ fun i => by
      by_cases hi : i = i₀
      · subst hi
        simp
      · exact (h i hi).hom_ext _ _
    inv_hom_id := by simp }

variable {k : Type u} [CommRing k] {J : Type u₁} [Category.{v} J] {j : J}

variable (k) in
/-- The family with the stalk `k` at `x` and no other stalks. -/
def skyscraper {X : J ⥤ Type u} (x : X.obj j) : (valueFormalism k j).D X :=
  ((moduleFormalism k).pushShriek (TypeCat.ofHom fun _ : PUnit.{u + 1} => x)).obj (𝟙_ _)

/-- The stalk of the skyscraper at its support. -/
def skyscraperIso {X : J ⥤ Type u} (x : X.obj j) :
    stalkAt (skyscraper k x) x ≅ 𝟙_ (LargeModule k) :=
  sigmaIso (V := LargeModule k) (fun _ : {_t : PUnit.{u + 1} // x = x} => 𝟙_ (LargeModule k))
    ⟨PUnit.unit, rfl⟩ fun _ h => (h (Subsingleton.elim _ _)).elim

/-- The skyscraper has no stalk elsewhere. -/
def skyscraperInitial {X : J ⥤ Type u} (x x' : X.obj j) (h : x' ≠ x) :
    IsInitial (stalkAt (skyscraper k x) x') :=
  IsInitial.ofUniqueHom (fun _ => Limits.Sigma.desc fun t => (h t.2.symm).elim)
    fun _ _ => Limits.Sigma.hom_ext _ _ fun t => (h t.2.symm).elim

variable {K G : J ⥤ GrpCat.{u}} (i : K ⟶ G) (Y : J ⥤ Type u) [ModObj (functorGrp G).X Y]

/-- The Hecke action on the skyscraper at `g K` has the stalk `H_V(g⁻¹ w)` at `w`. -/
def heckeStalkIso {P : ObjectProperty ((valueFormalism k j).D Y)} {k' Hd : Type*} [Field k']
    [CommRing Hd] [HopfAlgebra k' Hd] :
    letI := rightTranslations i
    letI := Mod.scalarRestriction (functorGrpMap i) Y
    ∀ (T : (valueFormalism k j).TwistedProduct (cosetQuotient i Y) P)
      (S : FDComod k' Hd ⥤ (valueFormalism k j).CategoricalHecke (functorGrp K).X P)
      (V : FDComod k' Hd) (g : G.obj j) (w : Y.obj j),
      stalkAt ((heckeAction T (m := snd (cosetFunctor i) Y) trivial S).obj
        (skyscraper k ((toCosets i).app j g), V)) w ≅ stalk (S.obj V) (g⁻¹ • w : Y.obj j) :=
  letI := rightTranslations i
  letI := Mod.scalarRestriction (functorGrpMap i) Y
  fun T S V g w =>
    sigmaIso (V := LargeModule k) (fun z : {z : (cosetFunctor i).obj j × Y.obj j // z.2 = w} =>
        stalkAt (T.obj.obj (skyscraper k ((toCosets i).app j g), S.obj V)) z.1)
      ⟨((toCosets i).app j g, w), rfl⟩ (fun z hz =>
        have h : (toCosets i).app j (representative i z.1.1) ≠ (toCosets i).app j g := fun h =>
          hz (Subtype.ext (Prod.ext ((toCosets_representative i z.1.1).symm.trans h) z.2))
        (IsInitial.isInitialObj (tensorRight _) _ (skyscraperInitial _ _ h)).ofIso
          ((twistedStalkIso i Y T _ _ (representative i z.1.1) z.1.2).symm ≪≫
            eqToIso (congrArg (fun x : (cosetFunctor i).obj j => stalkAt (T.obj.obj
              (skyscraper k ((toCosets i).app j g), S.obj V)) (x, z.1.2))
                (toCosets_representative i z.1.1)))) ≪≫
      twistedStalkIso i Y T _ _ g w ≪≫ whiskerRightIso (skyscraperIso _) _ ≪≫ λ_ _

end ComplementaryLemmas.SetSheaves
