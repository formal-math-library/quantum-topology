/-
Products of categories of representations of finite commutative groups.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Universal
import Canon.Lemmas.BraidedDualizability.RepDual.Characters
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.PrTensor.InflatedFunctor
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.Lemmas.PrTensor.RepBrTensCat
import Canon.Lemmas.BraidedDualizability.TensorFunctor
import Canon.Lemmas.TensorCat.FunctorExamples
import Canon.BraidedDualizability.Product

/-!
# The representations of a product of two groups

* `BraidedDualizability.RepDual.repTensor p q`: for homomorphisms `p : R →* G` and
  `q : R →* H`, the monoidal functor `(x, y) ↦ x ⊗ y` from representations of `G` and of `H`
  to representations of `R`.
* `isDeligneKellyProduct_repTensor`, `repProduct`: it is a Deligne–Kelly product when `(p, q)`
  is bijective and `G` and `H` have orthogonal families of characters.
* `isAssociatedProduct_repTensor`: the two bracketings of three factors associate.
-/

universe u

namespace BraidedDualizability.RepDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor PrTensorLemmas FamilyDual
open Functor.LaxMonoidal Functor.OplaxMonoidal

section Transport

variable {M M' N N' P P' : Type*} [Category M] [Category M'] [Category N] [Category N'] [Category P]
  [Category P']

/-- A functor of two variables moved along equivalences of its sources and its target and moved
back is isomorphic to the functor. -/
def transportBackIso (a : M ≌ M') (b : N ≌ N') (c : P ≌ P') (T : M × N ⥤ P) :
    a.functor ⋙
        (((a.inverse ⋙ Functor.curry.obj T ⋙ (Functor.whiskeringLeft _ _ _).obj b.inverse) ⋙
            (Functor.whiskeringRight _ _ _).obj c.functor) ⋙
          (Functor.whiskeringRight _ _ _).obj c.inverse) ⋙
        (Functor.whiskeringLeft _ _ _).obj b.functor ≅
      Functor.curry.obj T :=
  NatIso.ofComponents (fun x => NatIso.ofComponents
    (fun y => (c.unitIso.app _).symm ≪≫
      T.mapIso (Iso.prod (a.unitIso.app x).symm (b.unitIso.app y).symm))
    fun {y y'} g => by
      change c.inverse.map (c.functor.map
          (T.map (Prod.mkHom (𝟙 (a.inverse.obj (a.functor.obj x)))
            (b.inverse.map (b.functor.map g))))) ≫
          c.unitIso.inv.app _ ≫ T.map (Prod.mkHom (a.unitIso.inv.app x) (b.unitIso.inv.app y')) =
        (c.unitIso.inv.app _ ≫
          T.map (Prod.mkHom (a.unitIso.inv.app x) (b.unitIso.inv.app y))) ≫
          T.map (Prod.mkHom (𝟙 x) g)
      refine (c.unitIso.inv.naturality_assoc _ _).trans
        (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (fun t => c.unitIso.inv.app _ ≫ t) ?_
      exact (T.map_comp _ _).symm.trans ((congrArg T.map (Prod.ext
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        (b.unitIso.inv.naturality g))).trans (T.map_comp _ _)))
    fun {x x'} f => by
      ext y
      change c.inverse.map (c.functor.map
          (T.map (Prod.mkHom (a.inverse.map (a.functor.map f))
            (𝟙 (b.inverse.obj (b.functor.obj y)))))) ≫
          c.unitIso.inv.app _ ≫ T.map (Prod.mkHom (a.unitIso.inv.app x') (b.unitIso.inv.app y)) =
        (c.unitIso.inv.app _ ≫
          T.map (Prod.mkHom (a.unitIso.inv.app x) (b.unitIso.inv.app y))) ≫
          T.map (Prod.mkHom f (𝟙 y))
      refine (c.unitIso.inv.naturality_assoc _ _).trans
        (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (fun t => c.unitIso.inv.app _ ≫ t) ?_
      exact (T.map_comp _ _).symm.trans ((congrArg T.map (Prod.ext
        (a.unitIso.inv.naturality f)
        ((Category.id_comp _).trans (Category.comp_id _).symm))).trans (T.map_comp _ _))

end Transport

variable {k : Type u} [Field k]
variable {G H R : Type} [CommGroup G] [CommGroup H] [CommGroup R]

/-- The representation `x ⊗ y` of `R`, acting through `p` on `x` and through `q` on `y`. -/
noncomputable def repTensor (p : R →* G) (q : R →* H) :
    Action (ModuleCat.{u} k) G × Action (ModuleCat.{u} k) H ⥤ Action (ModuleCat.{u} k) R :=
  (Action.res (ModuleCat.{u} k) p).prod (Action.res (ModuleCat.{u} k) q) ⋙
    tensor (Action (ModuleCat.{u} k) R)

/-- The exterior tensor product of representations is monoidal. -/
noncomputable instance (p : R →* G) (q : R →* H) : (repTensor (k := k) p q).Monoidal :=
  letI := TensorCat.FunctorExamples.resMonoidal (ModuleCat.{u} k) p
  letI := TensorCat.FunctorExamples.resMonoidal (ModuleCat.{u} k) q
  inferInstanceAs (((Action.res (ModuleCat.{u} k) p).prod (Action.res (ModuleCat.{u} k) q) ⋙
    tensor (Action (ModuleCat.{u} k) R)).Monoidal)

/-- The map of a pair under the exterior tensor product is the tensor product of the underlying
linear maps. -/
theorem repTensor_map_hom (p : R →* G) (q : R →* H)
    {x y : Action (ModuleCat.{u} k) G × Action (ModuleCat.{u} k) H} (f : x ⟶ y) :
    ((repTensor p q).map f).hom = f.1.hom ⊗ₘ f.2.hom :=
  rfl

/-- The exterior tensor product is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_repTensor (p : R →* G) (q : R →* H) :
    IsCocontinuousBilinear k (Functor.curry.obj (repTensor (k := k) p q)) := by
  have hC := (isPrTensor_action k R).isCocontinuousBilinear_curriedTensor
  refine ⟨fun x => ?_, fun y => ?_⟩
  · exact ((isCocontinuousLinear_res k q).comp k
      (hC.1 ((Action.res (ModuleCat.{u} k) p).obj x))).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp [repTensor])
  · exact ((isCocontinuousLinear_res k p).comp k
      (hC.2 ((Action.res (ModuleCat.{u} k) q).obj y))).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp [repTensor])

/-- The exterior product of the lines of two characters is the line of their product. -/
noncomputable def repTensorCharRep (p : R →* G) (q : R →* H) (χ : G →* k) (ψ : H →* k) :
    (repTensor (k := k) p q).obj (charRep χ, charRep ψ) ≅ charRep (χ.comp p * ψ.comp q) :=
  Action.mkIso (λ_ (ModuleCat.of k k)) fun r => by
    refine ModuleCat.MonoidalCategory.tensor_ext fun (a : k) (b : k) => ?_
    change (χ (p r) * a) * (ψ (q r) * b) = (χ (p r) * ψ (q r)) * (a * b)
    ring

/-- The tensorator of the exterior tensor product is that of the tensor product of the
underlying vector spaces. -/
theorem repTensor_μ_hom (p : R →* G) (q : R →* H)
    (x x' : Action (ModuleCat.{u} k) G × Action (ModuleCat.{u} k) H) :
    (μ (repTensor (k := k) p q) x x').hom =
      μ (tensor (ModuleCat.{u} k)) (x.1.V, x.2.V) (x'.1.V, x'.2.V) := by
  change (tensorμ ((Action.res (ModuleCat.{u} k) p).obj x.1)
      ((Action.res (ModuleCat.{u} k) q).obj x.2) ((Action.res (ModuleCat.{u} k) p).obj x'.1)
      ((Action.res (ModuleCat.{u} k) q).obj x'.2) ≫ (𝟙 _ ⊗ₘ 𝟙 _)).hom =
    tensorμ x.1.V x.2.V x'.1.V x'.2.V
  rw [id_tensorHom_id, Category.comp_id]
  simp only [tensorμ, Action.comp_hom, Action.associator_hom_hom, Action.associator_inv_hom,
    Action.whiskerLeft_hom, Action.whiskerRight_hom, Action.β_hom_hom]
  rfl

/-- The unit comparison of the exterior tensor product is that of the tensor product of the
underlying vector spaces. -/
theorem repTensor_ε_hom (p : R →* G) (q : R →* H) :
    (ε (repTensor (k := k) p q)).hom = ε (tensor (ModuleCat.{u} k)) := by
  change (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) = (λ_ (𝟙_ (ModuleCat.{u} k))).inv
  rw [id_tensorHom_id]
  exact Category.comp_id _

attribute [local instance] famPreadditive famLinear

/-- With orthogonal families of characters and `(p, q)` bijective, the exterior tensor product
is a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_repTensor [Fintype G] [Fintype H] [Fintype R] {S T : Type u}
    [Fintype S] [Fintype T] {χ : S → G →* k} {ψ : T → H →* k} (hχ : IsCharBasis χ)
    (hψ : IsCharBasis ψ) {p : R →* G} {q : R →* H}
    (hpq : Function.Bijective fun r => (p r, q r)) :
    IsDeligneKellyProduct k (Functor.curry.obj (repTensor (k := k) p q)) := by
  let a := hχ.equivalence
  let b := hψ.equivalence
  let c := (hχ.prod hψ hpq).equivalence
  have := hχ.additive_equivalence
  have := hχ.linear_equivalence
  have := hψ.additive_equivalence
  have := hψ.linear_equivalence
  have := (hχ.prod hψ hpq).additive_equivalence
  have := (hχ.prod hψ hpq).linear_equivalence
  have := isLocallyPresentable_action k R
  have : c.symm.functor.Additive := inferInstanceAs c.inverse.Additive
  have : c.symm.functor.Linear k := inferInstanceAs (c.inverse.Linear k)
  let G₀ : Fam k S ⥤ Fam k T ⥤ Action (ModuleCat.{u} k) R :=
    a.inverse ⋙ Functor.curry.obj (repTensor p q) ⋙
      (Functor.whiskeringLeft _ _ _).obj b.inverse
  let F : Fam k S ⥤ Fam k T ⥤ Fam k (S × T) :=
    G₀ ⋙ (Functor.whiskeringRight _ _ _).obj c.functor
  have hF : IsCocontinuousBilinear k F := by
    have h₀ : IsCocontinuousBilinear k G₀ := (isCocontinuousBilinear_repTensor p q).precomp
      (isCocontinuousLinear_equivalence_inverse a) (isCocontinuousLinear_equivalence_inverse b)
    exact ⟨fun x => (h₀.1 x).comp k (isCocontinuousLinear_equivalence_functor c),
      fun y => ((h₀.2 y).comp k (isCocontinuousLinear_equivalence_functor c)).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _))⟩
  have hDK : IsDeligneKellyProduct k F :=
    isDeligneKellyProduct_of_points hF (Equiv.refl _) fun r =>
      c.functor.mapIso
          ((repTensor (k := k) p q).mapIso (Iso.prod
            ((a.inverse.mapIso (hχ.nonempty_charRepIso r.1).some.symm) ≪≫
              (a.unitIso.app (charRep (χ r.1))).symm)
            ((b.inverse.mapIso (hψ.nonempty_charRepIso r.2).some.symm) ≪≫
              (b.unitIso.app (charRep (ψ r.2))).symm)) ≪≫ repTensorCharRep p q _ _) ≪≫
        ((hχ.prod hψ hpq).nonempty_charRepIso r).some
  exact ((isDeligneKellyProduct_comp_equivalence k hDK c.symm).precomp_equivalence a b).of_iso
    (transportBackIso a b c (repTensor p q))

/-- The representations of `R` as the product of the tensor categories of representations of
`G` and of `H`. -/
noncomputable def repProduct [Fintype G] [Fintype H] [Fintype R] {S T : Type u}
    [Fintype S] [Fintype T] {χ : S → G →* k} {ψ : T → H →* k} (hχ : IsCharBasis χ)
    (hψ : IsCharBasis ψ) (p : R →* G) (q : R →* H)
    (hpq : Function.Bijective fun r => (p r, q r)) :
    TensCat.Product (repBrTensCat k G).toTensCat (repBrTensCat k H).toTensCat
      (repBrTensCat k R).toTensCat where
  functor := repTensor p q
  monoidal := (inferInstance : (repTensor p q).Monoidal)
  isDeligneKellyProduct := isDeligneKellyProduct_repTensor hχ hψ hpq

/-- The two bracketings of a product of three categories of representations associate. -/
theorem isAssociatedProduct_repTensor {P Q K : Type} [CommGroup P] [CommGroup Q] [CommGroup K]
    (p₁ : P →* G) (p₂ : P →* H) (q₂ : Q →* H) (q₃ : Q →* K) (a : R →* G) (bc : R →* Q)
    (ab : R →* P) (c : R →* K) (ha : p₁.comp ab = a) (hb : p₂.comp ab = q₂.comp bc)
    (hc : q₃.comp bc = c) :
    IsAssociatedProduct (repTensor (k := k) p₁ p₂) (repTensor (k := k) q₂ q₃)
      (repTensor (k := k) a bc) (repTensor (k := k) ab c) := by
  obtain ⟨φ, hn, hμ, hε⟩ := isAssociatedProduct_tensor (ModuleCat.{u} k)
  refine ⟨fun x y z => Action.mkIso (φ x.V y.V z.V) fun r => ?_, fun f g h => ?_,
    fun x x' y y' z z' => ?_, ?_⟩
  · have e₁ := congrArg (fun f : R →* G => f r) ha
    have e₂ := congrArg (fun f : R →* H => f r) hb
    have e₃ := congrArg (fun f : R →* K => f r) hc
    simp only [MonoidHom.comp_apply] at e₁ e₂ e₃
    change ((x.ρ (a r)) ⊗ₘ (y.ρ (q₂ (bc r)) ⊗ₘ z.ρ (q₃ (bc r)))) ≫ (φ x.V y.V z.V).hom =
      (φ x.V y.V z.V).hom ≫ ((x.ρ (p₁ (ab r)) ⊗ₘ y.ρ (p₂ (ab r))) ⊗ₘ z.ρ (c r))
    rw [e₁, e₂, e₃]
    exact hn _ _ _
  · exact Action.Hom.ext (hn f.hom g.hom h.hom)
  · refine Action.Hom.ext ?_
    simp only [Action.comp_hom, Action.tensorHom_hom, repTensor_map_hom, repTensor_μ_hom,
      Action.id_hom]
    exact hμ x.V x'.V y.V y'.V z.V z'.V
  · refine Action.Hom.ext ?_
    simp only [Action.comp_hom, repTensor_map_hom, repTensor_ε_hom, Action.id_hom]
    exact hε

end BraidedDualizability.RepDual
