import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.HomComplexSquares
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.CorepresentedFamilies

/-!
# Precomposition on complexes of morphisms

A cycle of degree zero in a differential graded category acts on the complexes of morphisms by
precomposition.  For chain maps it is composition in each component, so a degreewise split exact
sequence of complexes gives short exact sequences of complexes of morphisms.

## Main definitions and results

* `MainEquivalence.preCycle f Z`: precomposition with `f`, on the morphisms into `Z`.
* `MainEquivalence.homFunctorMap f`: precomposition, as a natural transformation.
* `MainEquivalence.surjective_preCycle`, `MainEquivalence.existsUnique_preCycle`: the exactness.
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite EnrichedDGCategory LanglandsSpectral

noncomputable section

namespace MainEquivalence

/-- Composition with a cycle of degree zero, on the complexes of morphisms into `Z`. -/
def preCycle {k : Type w} [CommRing k] {C : Type v} [EnrichedDGCategory.{u} k C]
    {X Y : ZeroCycles k C} (f : X ⟶ Y) (Z : C) :
    hom (k := k) Y.as Z ⟶ hom (k := k) X.as Z where
  f m := ModuleCat.ofHom ((comp (k := k) m 0 m (add_zero m)).flip f.1)
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine (leibniz (k := k) i 0 i j (-1) j (add_zero i) hij' (by norm_num) hij' x f.1).trans ?_
    rw [LinearMap.mem_ker.1 f.2, map_zero, smul_zero, add_zero]
    rfl

variable {C : Type v} [EnrichedDGCategory.{u} ℤ C]

/-- Precomposition commutes with postcomposition. -/
theorem postCycle_comp_preCycle {X Y Z Z' : ZeroCycles ℤ C} (f : X ⟶ Y) (g : Z ⟶ Z') :
    postCycle Y.as g ≫ preCycle f Z'.as = preCycle f Z.as ≫ postCycle X.as g :=
  HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext (LinearMap.ext fun x =>
    EnrichedDGCategory.assoc (k := ℤ) 0 m 0 m m m (zero_add m) (add_zero m) (add_zero m)
      (zero_add m) g.1 x f.1)

/-- Precomposition on the complexes of morphisms, as a natural transformation. -/
def homFunctorMap {X Y : ZeroCycles ℤ C} (f : X ⟶ Y) : homFunctor Y.as ⟶ homFunctor X.as where
  app Z := preCycle f Z.as
  naturality _ _ g := postCycle_comp_preCycle f g

open CochainComplex.HomComplex

variable {R : Type u} [CommRing R] {L D L₁ : ChainComplex (ModuleCat.{u} R) ℤ}

/-- **Precomposition with a chain map is composition in each component.** -/
theorem preCycle_chainMapCycles_v (φ : L ⟶ D) (E : ChainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    (x : (hom (k := ℤ) D E).X m) (p q : ℤ) (hpq : p + -m = q) :
    (asCochain (((preCycle ((chainMapCycles (ModuleCat.{u} R)).map φ) E).f m).hom x)).v p q hpq =
      φ.f (-p) ≫ (asCochain x).v p q hpq := by
  have h : asCochain (((preCycle ((chainMapCycles (ModuleCat.{u} R)).map φ) E).f m).hom x) =
      (Cochain.ofHom ((ChainComplex.cochainComplexEquivalence _).functor.map φ)).comp
        (asCochain x) (zero_add (-m)) := rfl
  refine (Cochain.congr_v h p q hpq).trans ((Cochain.zero_cochain_comp_v
    _ (asCochain x) p q hpq).trans ?_)
  exact congrArg (· ≫ (asCochain x).v p q hpq) (Cochain.ofHom_v _ p)

variable (i : L ⟶ D) (p : D ⟶ L₁)

/-- **Morphisms extend along a degreewise split injection.** -/
theorem surjective_preCycle (r : ∀ n, D.X n ⟶ L.X n) (hr : ∀ n, i.f n ≫ r n = 𝟙 _)
    (E : ChainComplex (ModuleCat.{u} R) ℤ) (m : ℤ) :
    Function.Surjective ((preCycle ((chainMapCycles (ModuleCat.{u} R)).map i) E).f m).hom := by
  intro y
  refine ⟨Cochain.mk fun a b hab => r (-a) ≫ (asCochain y).v a b hab,
    Cochain.ext _ _ fun a b hab => ?_⟩
  refine (preCycle_chainMapCycles_v i E m _ a b hab).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hr _)).trans (Category.id_comp _))

/-- **Morphisms that vanish on a subcomplex are those out of the quotient.** -/
theorem existsUnique_preCycle (h : ∀ n (T : ModuleCat.{u} R) (y : D.X n ⟶ T), i.f n ≫ y = 0 →
      ∃! z : L₁.X n ⟶ T, p.f n ≫ z = y)
    (E : ChainComplex (ModuleCat.{u} R) ℤ) (m : ℤ) (x : (hom (k := ℤ) D E).X m)
    (hx : ((preCycle ((chainMapCycles (ModuleCat.{u} R)).map i) E).f m).hom x = 0) :
    ∃! z, ((preCycle ((chainMapCycles (ModuleCat.{u} R)).map p) E).f m).hom z = x := by
  have hv : ∀ a b (hab : a + -m = b), i.f (-a) ≫ (asCochain x).v a b hab = 0 := fun a b hab => by
    rw [← preCycle_chainMapCycles_v]
    exact Cochain.congr_v hx a b hab
  choose z hz hu using fun a b hab => h (-a) _ _ (hv a b hab)
  refine ⟨Cochain.mk z, Cochain.ext _ _ fun a b hab => ?_, fun z' hz' =>
    Cochain.ext _ _ fun a b hab => ?_⟩
  · exact (preCycle_chainMapCycles_v p E m _ a b hab).trans (hz a b hab)
  · refine hu a b hab _ ?_
    exact (preCycle_chainMapCycles_v p E m _ a b hab).symm.trans (Cochain.congr_v hz' a b hab)

end MainEquivalence

end
