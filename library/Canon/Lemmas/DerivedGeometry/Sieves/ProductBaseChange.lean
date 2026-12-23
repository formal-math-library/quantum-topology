import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ProductCriterion
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleCobaseChange
import Canon.Lemmas.DerivedGeometry.Sieves.ProductLegs
import Canon.Lemmas.DerivedGeometry.Sieves.ProductPush
import Canon.Lemmas.FurtherTheory.AnimatedColimits.Limits

/-!
# Base change of product covers of animated algebras

When semifree dg algebras model the animated algebras, maps of semifree algebras are a finite
product in the homotopy category exactly when they are jointly bijective on homology.  So the
cobase changes of the legs of a finite product along any map form a product again, and the sieve
of the legs of a product pulls back to that of the legs of one.

## Main results

* `DerivedGeometry.nonempty_isLimit_fan_of_bijective_homologyModuleMap`: products from homology.
* `DerivedGeometry.exists_isLimit_fan_cobaseChange`: cobase changes of products.
* `DerivedGeometry.exists_sieve_product_baseChange`: base change of their sieves.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization
  SimplicialCategory CommDGAlgCat

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

/-- A fan isomorphic to a limit fan is one. -/
theorem nonempty_isLimit_fan_of_isos {C : Type*} [Category C] {ι : Type*} {X X' : C}
    {S S' : ι → C} {f : ∀ i, X ⟶ S i} {f' : ∀ i, X' ⟶ S' i} (a : X' ≅ X) (b : ∀ i, S' i ≅ S i)
    (h : ∀ i, f' i ≫ (b i).hom = a.hom ≫ f i) (hf : Nonempty (IsLimit (Fan.mk X f))) :
    Nonempty (IsLimit (Fan.mk X' f')) := by
  obtain ⟨L⟩ := hf
  refine ⟨Fan.IsLimit.mk _ (fun s => L.lift (Fan.mk s.pt fun i => s.proj i ≫ (b i).hom) ≫ a.inv)
    (fun s i => ?_) fun s m hm => ?_⟩
  · show (L.lift (Fan.mk s.pt fun j => s.proj j ≫ (b j).hom) ≫ a.inv) ≫ f' i = s.proj i
    rw [Category.assoc, ← cancel_mono (b i).hom, Category.assoc, Category.assoc, h,
      Iso.inv_hom_id_assoc]
    exact L.fac _ ⟨i⟩
  · show m = _ ≫ a.inv
    rw [Iso.eq_comp_inv]
    refine L.hom_ext fun ⟨i⟩ => (?_ : _ = s.proj i ≫ (b i).hom).trans
      (L.fac (Fan.mk s.pt fun i => s.proj i ≫ (b i).hom) ⟨i⟩).symm
    show (m ≫ a.hom) ≫ f i = _
    rw [Category.assoc, ← h, ← Category.assoc, ← hm i]
    rfl

/-- Fans on the same edges are limit fans together. -/
theorem nonempty_isLimit_fan_of_edge_eq {S : SSet.{u}} [SSet.Quasicategory S] {ι : Type*}
    {a a' : S _⦋0⦌} {x x' : ι → S _⦋0⦌} (e : ∀ i, SSet.Edge a (x i))
    (e' : ∀ i, SSet.Edge a' (x' i)) (ha : a = a') (h : ∀ i, (e i).edge = (e' i).edge)
    (hl : Nonempty (IsLimit (Fan.mk _ fun i => edgeClass (e i)))) :
    Nonempty (IsLimit (Fan.mk _ fun i => edgeClass (e' i))) := by
  subst ha
  obtain rfl : x = x' := funext fun i =>
    (e i).tgt_eq.symm.trans ((congrArg (S.δ 0) (h i)).trans (e' i).tgt_eq)
  rwa [show e = e' from funext fun i => SSet.Edge.ext (h i)] at hl

variable {k : Type u} [CommRing k] [Algebra ℚ k] (hE : InfinityCat.IsEquivalence (toAnimated k))
  {n : ℕ}
include hE

/-- **Maps of semifree algebras jointly bijective on homology form a product in the homotopy
category.** -/
theorem nonempty_isLimit_fan_of_bijective_homologyModuleMap {X : (semifreeAlgebras k).Obj}
    {S : Fin n → (semifreeAlgebras k).Obj} (φ : ∀ i, X.1 ⟶ (S i).1)
    (h : ∀ m, Function.Bijective fun c i => homologyModuleMap (φ i) m c) :
    Nonempty (IsLimit (Fan.mk _ fun i => classOfHom (homOfMap (φ i)))) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hE
  choose x hx using fun i : ULift.{u + 1} (Fin n) =>
    HomotopyCategory.mk_surjective (modelled (S i.down))
  obtain ⟨y, e, hL⟩ := animatedAlgebras.exists_isLimit_fan x
  obtain ⟨Y, ⟨a⟩⟩ := exists_model hE y
  choose p hp using fun i : Fin n =>
    exists_modelledMap_eq hE (a.inv ≫ edgeClass (e ⟨i⟩) ≫ eqToHom (hx ⟨i⟩))
  obtain ⟨L₀⟩ := hL
  have L₁ : IsLimit (Fan.mk _ fun i : Fin n => edgeClass (e ⟨i⟩)) :=
    L₀.whiskerEquivalence (Discrete.equivalence Equiv.ulift.symm) |>.ofIsoLimit
      (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)
  obtain ⟨L₂⟩ := nonempty_isLimit_fan_of_isos (f' := fun i => modelledMap (X := Y) (Y := S i) (p i))
    a.symm (fun i => eqToIso (hx ⟨i⟩).symm) (fun i => by
      show modelledMap (p i) ≫ eqToHom (hx ⟨i⟩).symm = a.inv ≫ edgeClass (e ⟨i⟩)
      rw [hp, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
    ⟨L₁⟩
  let L : IsLimit (Fan.mk _ fun i => classOfHom (homOfMap (X := Y) (Y := S i) (p i))) :=
    isLimitOfIsLimitFanMkObj (hoToAnimated k) _ _ L₂
  obtain ⟨u, hu⟩ := exists_classOfHom_eq
    (L.lift (Fan.mk _ fun i => classOfHom (homOfMap (φ i))))
  obtain ⟨u, rfl⟩ := exists_homOfMap_eq u
  have hui : ∀ i, classOfHom (homOfMap (X := X) (Y := S i) (u ≫ p i)) =
      classOfHom (homOfMap (φ i)) := fun i => by
    rw [homOfMap_comp (Y := Y), ← classOfHom_comp, hu]
    exact L.fac _ ⟨i⟩
  have hub : IsHomologyBijective u := isHomologyBijective_of_bijective_homologyModuleMap u fun m =>
    by
      refine (Function.Bijective.of_comp_iff'
        (bijective_homologyModuleMap_of_isLimit_classFan p L m) _).1 ?_
      refine Eq.mp (congrArg Function.Bijective (funext fun c => funext fun i => ?_)) (h m)
      exact (homologyModuleMap_eq_of_classOfHom_eq (X := X) (Y := S i) (hui i) m c).trans
        (homologyModuleMap_comp_apply u (p i) m c)
  have : IsIso (classOfHom (homOfMap (X := X) (Y := Y) u)) :=
    (isInvertibleEdge_iff_isIso_class (edgeOfHom X Y (homOfMap u))).1
      (hub.isInvertibleEdge_algebraEdge (R := X) (S := Y))
  exact nonempty_isLimit_fan_of_isos (asIso (classOfHom (homOfMap (X := X) (Y := Y) u)))
    (fun i => Iso.refl _) (fun i => by
      rw [Iso.refl_hom, Category.comp_id, asIso_hom, classOfHom_comp,
        ← homOfMap_comp (Y := Y), hui]) ⟨L⟩

/-- The cobase changes of cell extensions that model the legs of a product model those of one. -/
theorem nonempty_isLimit_fan_push {X Z : (semifreeAlgebras k).Obj} (E : Fin n → CellExtension X.1)
    (ψ : X.1 ⟶ Z.1)
    (hl : Nonempty (IsLimit (Fan.mk _ fun i =>
      modelledMap (X := X) (Y := (E i).semifreeTotal) (E i).incl))) :
    Nonempty (IsLimit (Fan.mk _ fun i =>
      modelledMap (X := Z) (Y := ((E i).push ψ).semifreeTotal) ((E i).push ψ).incl)) := by
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hE
  obtain ⟨L₁⟩ := hl
  let L : IsLimit (Fan.mk _ fun i =>
      classOfHom (homOfMap (X := X) (Y := (E i).semifreeTotal) (E i).incl)) :=
    isLimitOfIsLimitFanMkObj (hoToAnimated k) _ _ L₁
  let T : Fin n → (semifreeAlgebras k).Obj := fun i => (E i).semifreeTotal
  have hflat : ∀ i, IsFlatMap (E i).incl :=
    isFlatMap_of_isLimit_fan (S := T) (fun i => (E i).incl) L
  have hzero : Function.Bijective fun r i => homologyZeroMap (E i).incl r :=
    bijective_homologyZeroMap_of_isLimit_fan (S := T) (fun i => (E i).incl) L
  have hb := CellExtension.bijective_homologyModuleMap_push E ψ hflat hzero
  obtain ⟨L₂⟩ := nonempty_isLimit_fan_of_bijective_homologyModuleMap hE (X := Z)
    (S := fun i => ((E i).push ψ).semifreeTotal) (fun i => ((E i).push ψ).incl) hb
  exact ⟨isLimitFanMkObjOfIsLimit (hoToAnimated k) _ _ L₂⟩

/-- **Cobase changes of the legs of a product form a product**: for a product with legs `e i` and
a map `γ` out of its vertex there is a product with legs `e' i` out of the end of `γ` closing the
squares in the homotopy category, through which factor the maps whose composites with `γ` factor
through the `e i`. -/
theorem exists_isLimit_fan_cobaseChange {b c : (animatedAlgebras k) _⦋0⦌}
    {x : Fin n → (animatedAlgebras k) _⦋0⦌} (e : ∀ i, SSet.Edge b (x i))
    (hl : Nonempty (IsLimit (Fan.mk _ fun i => edgeClass (e i)))) (γ : SSet.Edge b c) :
    ∃ (d : Fin n → (animatedAlgebras k) _⦋0⦌) (e' : ∀ i, SSet.Edge c (d i)),
      Nonempty (IsLimit (Fan.mk _ fun i => edgeClass (e' i))) ∧
        (∀ i, ∃ β, edgeClass (e i) ≫ β = edgeClass γ ≫ edgeClass (e' i)) ∧
        ∀ i (w : (animatedAlgebras k) _⦋0⦌)
          (g : HomotopyCategory.mk
            (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})) c ⟶
              HomotopyCategory.mk w) (f),
          edgeClass (e i) ≫ f = edgeClass γ ≫ g → ∃ δ, edgeClass (e' i) ≫ δ = g := by
  have := animatedAlgebras.quasicategory k
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hE
  obtain ⟨X, ⟨a⟩⟩ := exists_model hE b
  obtain ⟨Z, ⟨z⟩⟩ := exists_model hE c
  obtain ⟨ψ, hψ⟩ := exists_modelledMap_eq hE (a.inv ≫ edgeClass γ ≫ z.hom)
  choose E y hy using fun i => exists_modelledMap_incl hE (e i) a
  obtain ⟨L₂⟩ := nonempty_isLimit_fan_push hE E ψ (nonempty_isLimit_fan_of_isos
    (f' := fun i => modelledMap (X := X) (Y := (E i).semifreeTotal) (E i).incl) a.symm
    (fun i => (y i).symm) (fun i => by
      show modelledMap (E i).incl ≫ (y i).inv = a.inv ≫ edgeClass (e i)
      rw [Iso.comp_inv_eq, Category.assoc, hy, Iso.inv_hom_id_assoc]) hl)
  let P : Fin n → (semifreeAlgebras k).Obj := fun i => ((E i).push ψ).semifreeTotal (B := Z)
  choose d hd using fun i => HomotopyCategory.mk_surjective (modelled (P i))
  choose e' he' using fun i => TwoCells.exists_homMk_eq
    (z.hom ≫ modelledMap (X := Z) (Y := P i) ((E i).push ψ).incl ≫ eqToHom (hd i).symm)
  have he₂ : ∀ i, edgeClass (e' i) =
      z.hom ≫ modelledMap (X := Z) (Y := P i) ((E i).push ψ).incl ≫ eqToHom (hd i).symm := he'
  refine ⟨d, e', nonempty_isLimit_fan_of_isos z (fun i => eqToIso (hd i)) (fun i => ?_)
      ⟨L₂⟩, fun i => ?_, fun i w g f hfg => ?_⟩
  · show edgeClass (e' i) ≫ eqToHom (hd i) = z.hom ≫ modelledMap ((E i).push ψ).incl
    rw [he₂, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · refine ⟨(y i).hom ≫ modelledMap (X := (E i).semifreeTotal) (Y := P i) ((E i).pushHom ψ) ≫
      eqToHom (hd i).symm, ?_⟩
    rw [← Category.assoc, hy, Category.assoc, ← Category.assoc (modelledMap _),
      ← modelledMap_comp, (E i).incl_pushHom ψ, modelledMap_comp (Y := Z), hψ, he₂]
    simp
  · obtain ⟨δ, hδ⟩ := exists_modelled_desc hE (E i) ψ (z.inv ≫ g) ((y i).inv ≫ f) (by
      rw [hψ, (Iso.eq_inv_comp a).2 (hy i).symm]
      simp [hfg])
    refine ⟨eqToHom (hd i) ≫ δ, ?_⟩
    rw [he₂, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, hδ, Iso.hom_inv_id_assoc]

/-- **Sieves of the legs of products are stable under base change.** Along any arrow `z` out of
`b` the sieve of the legs `v i` of a product with vertex `b` pulls back to that of the legs of a
product with vertex the end of `z`. -/
theorem exists_sieve_product_baseChange {b : (animatedAlgebras k) _⦋0⦌}
    {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k} (hF : IsProductDiagram F)
    (hb : F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))) = b)
    (v : ULift.{u + 1} (Fin n) → (slice b) _⦋0⦌)
    (hv : ∀ i, (sliceEdge (v i)).edge = (productLeg F i).edge) (z : (slice b) _⦋0⦌) :
    ∃ (F' : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k)
      (v₁ : ULift.{u + 1} (Fin n) → (slice ((sliceEnd b).app _ z)) _⦋0⦌),
      IsProductDiagram F' ∧
        F'.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))) =
          (sliceEnd b).app _ z ∧
        (∀ i, (sliceEdge (v₁ i)).edge = (productLeg F' i).edge) ∧
        (sieve v₁).preimage (sliceMap (sliceEnd b) z) = (sieve v).preimage (sliceEnd z) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨L⟩ := nonempty_isLimit_fan_of_edge_eq (fun i => productLeg F i)
    (fun i => sliceEdge (v i)) hb (fun i => (hv i).symm) (nonempty_isLimit_fan_productLeg hF)
  obtain ⟨d, e', ⟨L'⟩, hw, hdesc⟩ := exists_isLimit_fan_cobaseChange hE
    (fun i : Fin n => sliceEdge (v ⟨i⟩))
    ⟨L.whiskerEquivalence (Discrete.equivalence Equiv.ulift.symm) |>.ofIsoLimit
      (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩ (sliceEdge z)
  choose v₁ hv₁ hv₁e using fun i : ULift.{u + 1} (Fin n) => exists_sliceEdge_eq (e' i.down)
  obtain rfl : d = fun i => (sliceEnd _).app _ (v₁ ⟨i⟩) := funext fun i => (hv₁ ⟨i⟩).symm
  obtain rfl : e' = fun i => sliceEdge (v₁ ⟨i⟩) := funext fun i => SSet.Edge.ext (hv₁e ⟨i⟩).symm
  obtain ⟨F', hs, hleg⟩ := exists_productLeg_edge_eq fun i => sliceEdge (v₁ i)
  refine ⟨F', v₁, ?_, hs, fun i => (hleg i).symm, preimage_sliceMap_sieve v z v₁
    (fun i => hw i.down) fun i w g f h => hdesc i.down w g f h⟩
  refine isProductDiagram_of_isLimit_fan (fun q => ?_) (nonempty_isLimit_fan_of_edge_eq
    (fun i => sliceEdge (v₁ i)) (productLeg F') hs.symm (fun i => (hleg i).symm)
    ⟨L'.whiskerEquivalence (Discrete.equivalence Equiv.ulift) |>.ofIsoLimit
      (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩)
  obtain ⟨c, hc⟩ := FurtherTheory.AnimatedColimits.hasSmallLimits k _
    (fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} (Fin n)))) q
  exact ⟨coneCylinder c, SSet.coneApex c, ι₁_coneCylinder c, ι₀_coneCylinder c,
    (isLimitCone_iff_isFinalCone c).1 hc⟩

end DerivedGeometry

end
