import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.Admissible
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.ConeLevels
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelScalars
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.SmoothCones
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeCounit

/-!
# The rings over the apex of a cone of smooth points

Coproducts in the homotopy category of the dg points are coproducts in that of the points.  So
when the base of a cone of smooth points consists of coproducts of its apex with the levels of a
point, two injections of index sets with disjoint images covering the target give a pushout of
the homology rings in degree zero over that of the apex.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.2.

## Main results

* `DerivedGeometry.Prestack.existsUnique_coproduct_point`: the coproducts in the points.
* `DerivedGeometry.Prestack.isPushout_zeroHomology_of_cone`: the pushouts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat (IsStronglyInitial altSlice AreNaturallyEquivalent cylinderCone)
open InfinityCat.NerveEdge (obj hom hom_congr)
open SSet (edgeClass)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace CategoryTheory

/-- A commutative square stays one when its left ends are moved along equalities. -/
theorem comp_eqToHom_square {C : Type*} [Category C] {A A' B B' P Q : C} {f : A ⟶ B} {g : A' ⟶ B'}
    {E : A' ⟶ P} {E' : B' ⟶ Q} {m : P ⟶ Q} (a : A = A') (b : B' = B) (b' : B = B')
    (hf : f = eqToHom a ≫ g ≫ eqToHom b) (hg : g ≫ E' = E ≫ m) :
    f ≫ eqToHom b' ≫ E' = (eqToHom a ≫ E) ≫ m := by
  subst a b hf
  simpa using hg

/-- An equivalence of categories takes a pair of arrows with the universal property of a coproduct
to one with it. -/
theorem Functor.existsUnique_desc_map {C D : Type*} [Category C] [Category D] (E : C ⥤ D)
    [E.IsEquivalence] {A A' B : C} {e : A ⟶ B} {d : A' ⟶ B}
    (h : ∀ (Z : C) (p : A ⟶ Z) (p' : A' ⟶ Z), ∃! t : B ⟶ Z, e ≫ t = p ∧ d ≫ t = p') (W : D)
    (p : E.obj A ⟶ W) (p' : E.obj A' ⟶ W) :
    ∃! t : E.obj B ⟶ W, E.map e ≫ t = p ∧ E.map d ≫ t = p' := by
  let i := E.objObjPreimageIso W
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := h _ (E.preimage (p ≫ i.inv)) (E.preimage (p' ≫ i.inv))
  refine ⟨E.map t ≫ i.hom, ⟨?_, ?_⟩, fun s hs => ?_⟩
  · rw [← E.map_comp_assoc, ht, E.map_preimage, Category.assoc, i.inv_hom_id, Category.comp_id]
  · rw [← E.map_comp_assoc, ht', E.map_preimage, Category.assoc, i.inv_hom_id, Category.comp_id]
  · obtain ⟨r, hr⟩ := E.map_surjective (s ≫ i.inv)
    rw [← hu r ⟨E.map_injective ?_, E.map_injective ?_⟩, hr, Category.assoc, i.inv_hom_id,
      Category.comp_id]
    · rw [E.map_comp, hr, E.map_preimage, reassoc_of% hs.1]
    · rw [E.map_comp, hr, E.map_preimage, reassoc_of% hs.2]

end CategoryTheory

namespace CommAlgCat

variable {k : Type u} [CommRing k]

/-- An equivalence from the carrier of an algebra, as an isomorphism. -/
def isoOfEquiv {A : CommAlgCat.{u} k} {R : Type u} [CommRing R] [Algebra k R] (e : A ≃ₐ[k] R) :
    A ≅ CommAlgCat.of k R :=
  CommAlgCat.isoMk (X := A) e

/-- A square of such isomorphisms commutes when it does on elements. -/
theorem isoOfEquiv_natural {A B : CommAlgCat.{u} k} {R S : Type u} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] {E : A ≃ₐ[k] R} {E' : B ≃ₐ[k] S} {g : A ⟶ B} {φ : R →ₐ[k] S}
    (h : ∀ x, E' (g.hom x) = φ (E x)) :
    g ≫ (isoOfEquiv E').hom = (isoOfEquiv E).hom ≫ CommAlgCat.ofHom φ :=
  CommAlgCat.hom_ext (AlgHom.ext h)

open TensorProduct in
/-- A pushout of algebras makes multiplication of the tensor product bijective. -/
theorem bijective_productMap_of_isPushout {R A B T : Type u} [CommRing R] [CommRing A]
    [CommRing B] [CommRing T] [Algebra k R] [Algebra k A] [Algebra k B] [Algebra k T] [Algebra R A]
    [Algebra R B] [Algebra R T] (f : A →ₐ[R] T) (g : B →ₐ[R] T) {f₀ : R →ₐ[k] A} {g₀ : R →ₐ[k] B}
    {f₁ : A →ₐ[k] T} {g₁ : B →ₐ[k] T} (hA : ∀ r, algebraMap R A r = f₀ r)
    (hB : ∀ r, algebraMap R B r = g₀ r) (hf : ∀ a, f a = f₁ a) (hg : ∀ b, g b = g₁ b)
    (h : IsPushout (CommAlgCat.ofHom f₀) (CommAlgCat.ofHom g₀) (CommAlgCat.ofHom f₁)
      (CommAlgCat.ofHom g₁)) :
    Function.Bijective (Algebra.TensorProduct.productMap f g) := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have : IsScalarTower R A T := .of_algebraMap_eq fun r => (f.commutes r).symm
  have : IsScalarTower R B T := .of_algebraMap_eq fun r => (g.commutes r).symm
  have h' := isPushout_forget₂ h
  have key : IsPushout (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom (algebraMap R B))
      (CommRingCat.ofHom (algebraMap A T)) (CommRingCat.ofHom (algebraMap B T)) := by
    have e₁ : CommRingCat.ofHom (algebraMap R A) =
        (forget₂ (CommAlgCat.{u} k) CommRingCat).map (CommAlgCat.ofHom f₀) :=
      CommRingCat.hom_ext (RingHom.ext hA)
    have e₂ : CommRingCat.ofHom (algebraMap R B) =
        (forget₂ (CommAlgCat.{u} k) CommRingCat).map (CommAlgCat.ofHom g₀) :=
      CommRingCat.hom_ext (RingHom.ext hB)
    have e₃ : CommRingCat.ofHom (algebraMap A T) =
        (forget₂ (CommAlgCat.{u} k) CommRingCat).map (CommAlgCat.ofHom f₁) :=
      CommRingCat.hom_ext (RingHom.ext hf)
    have e₄ : CommRingCat.ofHom (algebraMap B T) =
        (forget₂ (CommAlgCat.{u} k) CommRingCat).map (CommAlgCat.ofHom g₁) :=
      CommRingCat.hom_ext (RingHom.ext hg)
    rw [e₁, e₂, e₃, e₄]
    exact h'
  have := CommRingCat.isPushout_iff_isPushout.1 key
  convert (Algebra.IsPushout.equiv R A B T).bijective
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.IsPushout.equiv_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end CommAlgCat

namespace InfinityCat.MapEdge

/-- Postcomposing a homotopy maps its components. -/
theorem edge_component_comp {K D E : SSet.{u}} {f g : K ⟶ D} {f' g' : K ⟶ E} (h : K ⊗ Δ[1] ⟶ D)
    (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) (F : D ⟶ E) (h₀' : ι₀ ≫ h ≫ F = f')
    (h₁' : ι₁ ≫ h ≫ F = g') (k : K _⦋0⦌) :
    F.app _ (component h h₀ h₁ k).edge = (component (h ≫ F) h₀' h₁' k).edge := by
  change F.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) =
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h ≫ F)
  rw [← Category.assoc]
  exact (SSet.yonedaEquiv_comp _ _).symm

end InfinityCat.MapEdge

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **Coproducts of dg points are coproducts of points.** -/
theorem existsUnique_coproduct_point (hT : InfinityCat.IsEquivalence (toAnimated k))
    {Y : Prestack k} {l l' b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge l b) (d : Edge l' b)
    (h : ∀ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (p : hoObj l ⟶ hoObj z)
      (p' : hoObj l' ⟶ hoObj z),
      ∃! t : hoObj b ⟶ hoObj z, edgeClass e ≫ t = p ∧ edgeClass d ≫ t = p')
    (y : Y.points _⦋0⦌) (p : hoObj ((dgPoints.point Y).app _ l) ⟶ hoObj y)
    (p' : hoObj ((dgPoints.point Y).app _ l') ⟶ hoObj y) :
    ∃! t : hoObj ((dgPoints.point Y).app _ b) ⟶ hoObj y,
      edgeClass (e.map (dgPoints.point Y)) ≫ t = p ∧
        edgeClass (d.map (dgPoints.point Y)) ≫ t = p' := by
  have := quasicategory_points Y
  let E := mapHomotopyCategory ((truncation 2).map (dgPoints.point Y))
  have : E.IsEquivalence :=
    (isEquivalence_dgPoints_fst hT Y).isEquivalence_mapHomotopyCategory
  have he : E.map (edgeClass e) = edgeClass (e.map (dgPoints.point Y)) :=
    Truncated.mapHomotopyCategory_homMk _ _
  have hd : E.map (edgeClass d) = edgeClass (d.map (dgPoints.point Y)) :=
    Truncated.mapHomotopyCategory_homMk _ _
  refine (existsUnique_congr fun t => and_congr (iff_of_eq (congrArg (fun m => m ≫ t = p) he))
    (iff_of_eq (congrArg (fun m => m ≫ t = p') hd))).1 (E.existsUnique_desc_map
      (A := hoObj l) (A' := hoObj l') (B := hoObj b)
      (e := edgeClass e) (d := edgeClass d) ?_ (hoObj y) p p')
  intro Z
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective
    (V := (truncation 2).obj (dgPoints Y : SSet.{u + 1})) Z
  exact h z

variable {Y : Prestack k}

/-- The point of a smooth dg point, in the points. -/
abbrev smoothPoint (Y : Prestack k) : (smoothPoints Y : SSet.{u + 1}) ⟶ Y.points :=
  (smoothPoints Y).ι ≫ dgPoints.point Y

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The components of the animated algebra of the point of a smooth dg point are those of its
algebra. -/
theorem piZero_smoothPoint (n : SimplexCategoryᵒᵖ) (x : (smoothPoints Y : SSet.{u + 1}).obj n) :
    (Y.proj ≫ animatedAlgebras.piZero k).app n ((smoothPoint Y).app n x) =
      (animatedAlgebras.piZero k).app n ((toAnimated k).app n
        ((smoothPoints.algebra Y).app n x)) := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact congrArg ((animatedAlgebras.piZero k).app n)
    (ConcreteCategory.congr_hom (NatTrans.congr_app smoothPoints_point_proj n) x)

/-- The components of a dg algebra are its homology in degree zero. -/
def algebraComponentsIso (v : (DGAlgebra k) _⦋0⦌) :
    (obj ((animatedAlgebras.piZero k).app _ ((toAnimated k).app _ v)) : CommAlgCat.{u} k) ≅
      CommAlgCat.of k (algebraOf v).1.zeroHomology :=
  CommAlgCat.isoOfEquiv (componentsEquiv v)

/-- The identification is natural along the edge of a map of algebras. -/
theorem algebraComponentsIso_natural {v w : (DGAlgebra k) _⦋0⦌} (e : Edge v w)
    (ψ : (algebraOf v).1 ⟶ (algebraOf w).1) (hψ : (algebraEdge ψ).edge = e.edge) :
    hom ((e.map (toAnimated k)).map (animatedAlgebras.piZero k)) ≫
        (algebraComponentsIso w).hom =
      (algebraComponentsIso v).hom ≫ CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap ψ) :=
  CommAlgCat.isoOfEquiv_natural fun x => componentsEquiv_map e ψ hψ x

/-- The components of the point of a smooth dg point are the homology of its algebra in degree
zero. -/
def componentsIso (a : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (obj ((Y.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌)
        ((smoothPoint Y).app (op ⦋0⦌) a)) : CommAlgCat.{u} k) ≅
      CommAlgCat.of k (algebraOf ((smoothPoints.algebra Y).app _ a)).1.zeroHomology :=
  eqToIso (congrArg obj (piZero_smoothPoint (op ⦋0⦌) a)) ≪≫
    algebraComponentsIso ((smoothPoints.algebra Y).app _ a)

/-- The identification is natural along an edge with a map of algebras over it. -/
theorem componentsIso_natural {a b : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : Edge a b)
    (ψ : (algebraOf ((smoothPoints.algebra Y).app _ a)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ b)).1)
    (hψ : (algebraEdge ψ).edge = (smoothPoints.algebra Y).app _ f.edge) :
    hom ((f.map (smoothPoint Y)).map (Y.proj ≫ animatedAlgebras.piZero k)) ≫
        (componentsIso b).hom =
      (componentsIso a).hom ≫ CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap ψ) := by
  rw [componentsIso, componentsIso, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom]
  have e := hom_congr ((f.map (smoothPoint Y)).map (Y.proj ≫ animatedAlgebras.piZero k))
    (((f.map (smoothPoints.algebra Y)).map (toAnimated k)).map (animatedAlgebras.piZero k))
    (piZero_smoothPoint _ a) (piZero_smoothPoint _ b) (piZero_smoothPoint _ f.edge)
  exact comp_eqToHom_square _ _ _ e
    (algebraComponentsIso_natural (f.map (smoothPoints.algebra Y)) ψ hψ)

/-- The identification at a point equal to that of a smooth dg point. -/
def componentsIsoOfEq {v : Y.points _⦋0⦌} {a : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    (h : v = (smoothPoint Y).app (op ⦋0⦌) a) :
    (obj ((Y.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌) v) : CommAlgCat.{u} k) ≅
      CommAlgCat.of k (algebraOf ((smoothPoints.algebra Y).app _ a)).1.zeroHomology :=
  eqToIso (congrArg (fun v => obj ((Y.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌) v)) h) ≪≫
    componentsIso a

/-- It is natural along edges equal to those of smooth dg points. -/
theorem componentsIsoOfEq_natural {v w : Y.points _⦋0⦌} (E : Edge v w)
    {a b : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : Edge a b)
    (hv : v = (smoothPoint Y).app (op ⦋0⦌) a) (hw : w = (smoothPoint Y).app (op ⦋0⦌) b)
    (hE : E.edge = (smoothPoint Y).app (op ⦋1⦌) f.edge)
    (ψ : (algebraOf ((smoothPoints.algebra Y).app _ a)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ b)).1)
    (hψ : (algebraEdge ψ).edge = (smoothPoints.algebra Y).app _ f.edge) :
    hom (E.map (Y.proj ≫ animatedAlgebras.piZero k)) ≫ (componentsIsoOfEq hw).hom =
      (componentsIsoOfEq hv).hom ≫ CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap ψ) := by
  subst hv hw
  obtain rfl : E = f.map (smoothPoint Y) := Edge.ext hE
  simp only [componentsIsoOfEq, eqToIso_refl, Iso.refl_trans]
  exact componentsIso_natural f ψ hψ

variable {y₀ : Y.points _⦋0⦌}
  {c₀ : ∀ S : tuplePower.Index, ((tuplePower (altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).obj
    (op S.1)) _⦋0⦌} (hc : ∀ S, IsStronglyInitial (c₀ S))
  (L : nerve tuplePower.SmallIndex.{u} ⟶ Y.points)
  (hL : ∀ S : tuplePower.SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm S) =
    ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _ (c₀ (AsSmall.down.obj S)))
  (hl : ∀ {S T : tuplePower.SmallIndex.{u}} (φ : S ⟶ T),
    ∃ e : Edge (c₀ (AsSmall.down.obj S))
        (((tuplePower (altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).map
          (AsSmall.down.map φ).hom.op).app _ (c₀ (AsSmall.down.obj T))),
      L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
        ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _ e.edge)
  {B : Type (u + 1)} [Category.{0} B]
  {ι : (nerve B : SSet.{u + 1}) ⟶ nerve tuplePower.SmallIndex.{u}}
  {e : B ⥤ tuplePower.SmallIndex.{u}}
  (he₀ : ∀ b, ι.app (op ⦋0⦌) (nerveEquiv.symm b) = nerveEquiv.symm (e.obj b))
  (he₁ : ∀ {a b : B} (θ : a ⟶ b),
    ι.app (op ⦋1⦌) (nerve.edgeMk θ).edge = (nerve.edgeMk (e.map θ)).edge)
  {j : (nerve B : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1})}
  (hj : AreNaturallyEquivalent (ι ≫ L) (j ≫ smoothPoint Y))
  {l : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
  {c : cylinderCone (nerve B : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1})}
  (γ₀ : ι₀ ≫ Limits.pushout.inr _ _ ≫ c = SSet.const l)
  (γ₁ : ι₁ ≫ Limits.pushout.inr _ _ ≫ c = cylinderCone.base _ ≫ c)
  (δ : nerve B ⊗ Δ[1] ⟶ (smoothPoints Y : SSet.{u + 1})) (δ₀ : ι₀ ≫ δ = j)
  (δ₁ : ι₁ ≫ δ = cylinderCone.base _ ≫ c)
  (hcop : ∀ (x : (nerve B : SSet.{u + 1}) _⦋0⦌) (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (p₁ : hoObj ((smoothPoints Y).ι.app _ ((SSet.const l : (nerve B : SSet.{u + 1}) ⟶
      (smoothPoints Y : SSet.{u + 1})).app _ x)) ⟶ hoObj z)
    (p₂ : hoObj ((smoothPoints Y).ι.app _ (j.app _ x)) ⟶ hoObj z),
    ∃! t : hoObj ((smoothPoints Y).ι.app _ ((cylinderCone.base _ ≫ c).app _ x)) ⟶ hoObj z,
      edgeClass ((InfinityCat.MapEdge.component (Limits.pushout.inr _ _ ≫ c) γ₀ γ₁ x).map
          (smoothPoints Y).ι) ≫ t = p₁ ∧
        edgeClass ((InfinityCat.MapEdge.component δ δ₀ δ₁ x).map (smoothPoints Y).ι) ≫ t = p₂)

omit [Algebra ℚ k] in
include hj δ₁ hcop in
/-- The homotopy from the levels to the base along which they are coproducts. -/
theorem exists_levelsToBase (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    ∃ (D : nerve B ⊗ Δ[1] ⟶ Y.points) (D₀ : ι₀ ≫ D = ι ≫ L)
      (D₁ : ι₁ ≫ D = (cylinderCone.base _ ≫ c) ≫ smoothPoint Y),
      ∀ (x : (nerve B : SSet.{u + 1}) _⦋0⦌) (y : Y.points _⦋0⦌)
        (p : hoObj ((SSet.const ((smoothPoint Y).app _ l) :
          (nerve B : SSet.{u + 1}) ⟶ Y.points).app _ x) ⟶ hoObj y)
        (p' : hoObj ((ι ≫ L).app _ x) ⟶ hoObj y),
        ∃! t : hoObj (((cylinderCone.base _ ≫ c) ≫ smoothPoint Y).app _ x) ⟶ hoObj y,
          edgeClass (InfinityCat.MapEdge.component ((Limits.pushout.inr _ _ ≫ c) ≫ smoothPoint Y)
              (f := SSet.const ((smoothPoint Y).app _ l))
              (by rw [← Category.assoc, γ₀, SSet.const_comp])
              (by rw [← Category.assoc, γ₁]) x) ≫ t = p ∧
            edgeClass (InfinityCat.MapEdge.component D D₀ D₁ x) ≫ t = p' := by
  have := quasicategory_points Y
  obtain ⟨η, η₀, η₁, hη⟩ := hj
  have d₀ : ι₀ ≫ δ ≫ smoothPoint Y = j ≫ smoothPoint Y := by rw [← Category.assoc, δ₀]
  have d₁ : ι₁ ≫ δ ≫ smoothPoint Y = (cylinderCone.base _ ≫ c) ≫ smoothPoint Y := by
    rw [← Category.assoc, δ₁]
  obtain ⟨D, D₀, D₁, hD⟩ := InfinityCat.MapEdge.exists_cls_eq
    (InfinityCat.MapEdge.cls η η₀ η₁ ≫ InfinityCat.MapEdge.cls (δ ≫ smoothPoint Y) d₀ d₁)
  refine ⟨D, D₀, D₁, fun x y p p' => ?_⟩
  obtain ⟨σ, h₂, h₀, h₁⟩ := (InfinityCat.MapEdge.cls_comp_cls_iff η (δ ≫ smoothPoint Y) D η₀ η₁
    d₀ d₁ D₀ D₁).1 hD.symm
  obtain ⟨T⟩ := InfinityCat.MapEdge.nonempty_compStruct_component (a₀ := η₀) (a₁ := η₁)
    (b₀ := d₀) (b₁ := d₁) (c₀ := D₀) (c₁ := D₁) h₂ h₀ h₁ x
  have hcls := (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨T⟩
  let i := edgeClass (InfinityCat.MapEdge.component η η₀ η₁ x)
  have hi : IsIso i := (InfinityCat.MapEdge.isInvertibleTransformation_iff η η₀ η₁).1 hη x
  let f₁ := InfinityCat.MapEdge.component ((Limits.pushout.inr _ _ ≫ c) ≫ smoothPoint Y)
    (f := SSet.const ((smoothPoint Y).app _ l)) (g := (cylinderCone.base _ ≫ c) ≫ smoothPoint Y)
    (by rw [← Category.assoc, γ₀, SSet.const_comp]) (by rw [← Category.assoc, γ₁]) x
  let f₂ := InfinityCat.MapEdge.component (δ ≫ smoothPoint Y) d₀ d₁ x
  have key := InfinityCat.existsUnique_of_edge_eq
    (((InfinityCat.MapEdge.component (Limits.pushout.inr _ _ ≫ c) γ₀ γ₁ x).map
      (smoothPoints Y).ι).map (dgPoints.point Y))
    (((InfinityCat.MapEdge.component δ δ₀ δ₁ x).map (smoothPoints Y).ι).map (dgPoints.point Y))
    f₁ f₂ (InfinityCat.MapEdge.edge_component_comp _ γ₀ γ₁ (smoothPoint Y) _ _ x)
    (InfinityCat.MapEdge.edge_component_comp δ δ₀ δ₁ (smoothPoint Y) _ _ x)
    (existsUnique_coproduct_point hT _ _ (hcop x)) y p (@inv _ _ _ _ i hi ≫ p')
  refine (existsUnique_congr fun t => and_congr Iff.rfl ?_).1 key
  refine (@IsIso.eq_inv_comp _ _ _ _ _ i hi _ _).trans (iff_of_eq (congrArg (· = p') ?_))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) hcls)

include hc hL hl he₀ he₁ hj γ₁ δ₁ hcop in
/-- **Disjoint index sets give pushouts of the homology rings over the apex.** -/
theorem isPushout_zeroHomology_of_cone (hT : InfinityCat.IsEquivalence (toAnimated k))
    {a a₁ a₂ : B} (θ₁ : a₁ ⟶ a) (θ₂ : a₂ ⟶ a)
    (hcover : ∀ t, (∃ s, (AsSmall.down.map (e.map θ₁)).hom s = t) ∨
      ∃ s, (AsSmall.down.map (e.map θ₂)).hom s = t)
    (h₁ : Function.Injective (AsSmall.down.map (e.map θ₁)).hom)
    (h₂ : Function.Injective (AsSmall.down.map (e.map θ₂)).hom)
    (hmeet : ∀ s s', (AsSmall.down.map (e.map θ₁)).hom s ≠ (AsSmall.down.map (e.map θ₂)).hom s')
    {p₀ p₁ p₂ p : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f₁ : Edge p₀ p₁) (f₂ : Edge p₀ p₂)
    (g₁ : Edge p₁ p) (g₂ : Edge p₂ p)
    (hf₁ : f₁.edge =
      (InfinityCat.MapEdge.component (Limits.pushout.inr _ _ ≫ c) γ₀ γ₁ (nerveEquiv.symm a₁)).edge)
    (hf₂ : f₂.edge =
      (InfinityCat.MapEdge.component (Limits.pushout.inr _ _ ≫ c) γ₀ γ₁ (nerveEquiv.symm a₂)).edge)
    (hg₁ : g₁.edge = ((nerve.edgeMk θ₁).map (cylinderCone.base _ ≫ c)).edge)
    (hg₂ : g₂.edge = ((nerve.edgeMk θ₂).map (cylinderCone.base _ ≫ c)).edge)
    {φ₁ : (algebraOf ((smoothPoints.algebra Y).app _ p₀)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ p₁)).1}
    {φ₂ : (algebraOf ((smoothPoints.algebra Y).app _ p₀)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ p₂)).1}
    {ψ₁ : (algebraOf ((smoothPoints.algebra Y).app _ p₁)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ p)).1}
    {ψ₂ : (algebraOf ((smoothPoints.algebra Y).app _ p₂)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ p)).1}
    (hφ₁ : (algebraEdge φ₁).edge = (smoothPoints.algebra Y).app _ f₁.edge)
    (hφ₂ : (algebraEdge φ₂).edge = (smoothPoints.algebra Y).app _ f₂.edge)
    (hψ₁ : (algebraEdge ψ₁).edge = (smoothPoints.algebra Y).app _ g₁.edge)
    (hψ₂ : (algebraEdge ψ₂).edge = (smoothPoints.algebra Y).app _ g₂.edge) :
    IsPushout (CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ₁))
      (CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ₂))
      (CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap ψ₁))
      (CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap ψ₂)) := by
  have := quasicategory_points Y
  obtain ⟨D, D₀, D₁, hD⟩ := exists_levelsToBase L hj γ₀ γ₁ δ δ₀ δ₁ hcop hT
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  have H₀ : ι₀ ≫ (Limits.pushout.inr _ _ ≫ c) ≫ smoothPoint Y =
      SSet.const ((smoothPoint Y).app _ l) := by rw [← Category.assoc, γ₀, SSet.const_comp]
  have H₁ : ι₁ ≫ (Limits.pushout.inr _ _ ≫ c) ≫ smoothPoint Y =
      (cylinderCone.base _ ≫ c) ≫ smoothPoint Y := by rw [← Category.assoc, γ₁]
  have hint : ∀ y : Y.points _⦋0⦌,
      ∃ w : (Limits.pullback (altSlice.forget (const ((smoothPoint Y).app _ l) : Δ[0] ⟶ Y.points))
        (altSlice.forget (const y : Δ[0] ⟶ Y.points)) : SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial w := fun y => by
    have h := isSmoothPoint_of_mem_smoothPoints l
    first
      | obtain ⟨w, hw, -⟩ := h.4 y
      | obtain ⟨w, hw⟩ := h.4 y
      | obtain ⟨w, hw, -⟩ := h.5 y
      | obtain ⟨w, hw⟩ := h.5 y
    exact ⟨_, (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration
      (MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
        (isPullback_fibreProduct _ _).isoPullback.hom) w).2 hw⟩
  have key := tuplePower.isPushout_of_disjoint adj Y.property
    (altSlice.leftFibrations_forget _) hc L hL hl hint he₀ he₁ _ H₀ H₁ D D₀ D₁ hD
    θ₁ θ₂ hcover h₁ h₂ hmeet
  obtain rfl : p₀ = l := f₁.src_eq.symm.trans ((congrArg _ hf₁).trans
    ((InfinityCat.MapEdge.component _ γ₀ γ₁ _).src_eq.trans (InfinityCat.const_app_vertex l _)))
  obtain rfl : p₁ = (cylinderCone.base _ ≫ c).app (op ⦋0⦌) (nerveEquiv.symm a₁) :=
    f₁.tgt_eq.symm.trans ((congrArg _ hf₁).trans (InfinityCat.MapEdge.component _ γ₀ γ₁ _).tgt_eq)
  obtain rfl : p₂ = (cylinderCone.base _ ≫ c).app (op ⦋0⦌) (nerveEquiv.symm a₂) :=
    f₂.tgt_eq.symm.trans ((congrArg _ hf₂).trans (InfinityCat.MapEdge.component _ γ₀ γ₁ _).tgt_eq)
  obtain rfl : p = (cylinderCone.base _ ≫ c).app (op ⦋0⦌) (nerveEquiv.symm a) :=
    g₁.tgt_eq.symm.trans ((congrArg _ hg₁).trans
      ((nerve.edgeMk θ₁).map (cylinderCone.base _ ≫ c)).tgt_eq)
  refine key.of_iso (componentsIsoOfEq rfl) (componentsIsoOfEq (a := _) rfl)
    (componentsIsoOfEq (a := _) rfl) (componentsIsoOfEq (a := _) rfl) ?_ ?_ ?_ ?_
  · exact componentsIsoOfEq_natural _ f₁ rfl rfl
      ((InfinityCat.MapEdge.edge_component_comp _ γ₀ γ₁ (smoothPoint Y) H₀ H₁ _).symm.trans
        (congrArg ((smoothPoint Y).app (op ⦋1⦌)) hf₁.symm)) φ₁ hφ₁
  · exact componentsIsoOfEq_natural _ f₂ rfl rfl
      ((InfinityCat.MapEdge.edge_component_comp _ γ₀ γ₁ (smoothPoint Y) H₀ H₁ _).symm.trans
        (congrArg ((smoothPoint Y).app (op ⦋1⦌)) hf₂.symm)) φ₂ hφ₂
  · exact componentsIsoOfEq_natural
      ((nerve.edgeMk θ₁).map ((cylinderCone.base _ ≫ c) ≫ smoothPoint Y))
      g₁ rfl rfl
      (congrArg ((smoothPoint Y).app (op ⦋1⦌)) hg₁.symm) ψ₁ hψ₁
  · exact componentsIsoOfEq_natural
      ((nerve.edgeMk θ₂).map ((cylinderCone.base _ ≫ c) ≫ smoothPoint Y))
      g₂ rfl rfl
      (congrArg ((smoothPoint Y).app (op ⦋1⦌)) hg₂.symm) ψ₂ hψ₂

end DerivedGeometry.Prestack

end
