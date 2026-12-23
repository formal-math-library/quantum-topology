/-
Products at families of planes carried to unions of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.Pasting
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Products
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ModelMaps
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ReadingCocone
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.PlanesUnion
import Canon.Bridge.Proofs.FactorizationHomology.Reading.UnionProducts

/-!
# Products at unions of planes

The morphisms of the covers of the unions of planes map the families of planes, with the functor
read from a disk algebra, to the unions of planes, with its functor on disjoint unions of planes.
Products at the families of planes go to products at the unions, with their laws and universality.

## Main definitions

* `DiskFunctor.coverModelMap`: the map of natural morphisms between two models of the planes.
* `DiskFunctor.conjModelMap`: the map to isomorphic values.
* `FactorizationHomology.Bridge.unionModelMap`: the map of the covers.
* `FactorizationHomology.Bridge.unionProducts`: the products at the unions of planes.

## Main results

* `FactorizationHomology.Bridge.laws_unionProducts`, `isUniversal_unionProducts`.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat InfinityCat.OperadicNerve Simplicial Opposite

noncomputable section

namespace FactorizationHomology.Bridge

universe vC uC vC' uC' v u w

namespace DiskFunctor

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {C' : Type uC'} [Category.{vC'} C']
  [∀ X Y : C', TopologicalSpace (X ⟶ Y)] {hC' : ContinuousComp C'} {P' : C' → Prop}

/-- The comparisons of the sides of commutative squares are natural in paths of squares. -/
theorem squareComparison_natural (G : DiskFunctor.{w, w + 1} hC P) {p p' x x' : {D : C // P D}}
    {φ φ' : p.1 ⟶ p'.1} {b : p'.1 ⟶ x'.1} {a : p.1 ⟶ x.1} {f f' : x.1 ⟶ x'.1} (β : Path φ φ')
    (α : Path f f') (w : φ ≫ b = a ≫ f) (w' : φ' ≫ b = a ≫ f')
    (h : ∀ t, β t ≫ b = a ≫ α t) (y : G.obj p) :
    ((G.map x x').map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk α)).app
        (((G.map p x).obj ⟨a⟩).obj y) ≫ (G.squareComparison w').hom.app y =
      (G.squareComparison w).hom.app y ≫ ((G.map p' x').obj ⟨b⟩).map
        (((G.map p p').map (X := ⟨φ⟩) (Y := ⟨φ'⟩) (Path.Homotopic.Quotient.mk β)).app y) := by
  have hr := G.mapComp_right a α (rfl : a ≫ f = _) (rfl : a ≫ f' = _) y
  have hl := G.mapComp_left β b w w' y
  rw [show pathPostcomp hC β b w w' = pathPrecomp hC a α rfl rfl from
    Path.ext (funext fun t => h t)] at hl
  simp only [squareComparison, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  rw [← cancel_epi ((G.mapComp a f (a ≫ f) rfl).hom.app y), Iso.hom_inv_id_app_assoc, ← hl,
    ← reassoc_of% hr, Iso.hom_inv_id_app_assoc]

/-- Morphisms from one model of the planes to the image of another, natural in the
configurations, map the first to the second. -/
def coverModelMap (G : DiskFunctor.{w, w + 1} hC' P') (D' : PlaneModel P') (D : PlaneModel P)
    (Φ : C ⥤ C') (hΦ : ∀ X Y : C, Continuous fun f : X ⟶ Y => Φ.map f)
    (hP : ∀ X, P X → P' (Φ.obj X)) (a : ∀ n, (D'.obj n).1 ⟶ Φ.obj (D.obj n).1)
    (ha : ∀ {s r} (c : Canon.DiscConfiguration s r),
      D'.hom c ≫ a r = a s ≫ Φ.map (D.hom c)) :
    PlaneModelMap G D' (G.comap (hC := hC) Φ hΦ hP) D where
  functor n := (G.map (D'.obj n) (comapObj Φ hP (D.obj n))).obj ⟨a n⟩
  iso {s r} c := G.squareComparison (p := D'.obj s) (p' := D'.obj r)
    (x := comapObj Φ hP (D.obj s)) (x' := comapObj Φ hP (D.obj r)) (ha c)
  iso_natural {s r c c'} p x :=
    G.squareComparison_natural (x := comapObj Φ hP (D.obj s)) (x' := comapObj Φ hP (D.obj r))
      (p.map D'.hom.continuous) ((p.map D.hom.continuous).map (hΦ _ _)) (ha c) (ha c')
      (fun t => ha (p t)) x
  iso_comp {q s r} c d x := by
    have h := G.pasteIso_comp (p := D'.obj q) (p' := D'.obj s) (p'' := D'.obj r)
      (x := comapObj Φ hP (D.obj q)) (x' := comapObj Φ hP (D.obj s))
      (x'' := comapObj Φ hP (D.obj r)) (D'.hom_comp c d)
      ((Φ.map_comp _ _).symm.trans (congrArg Φ.map (D.hom_comp c d))) (ha c) (ha d)
      (ha (compConfig c d)) (c := 𝟭 _) (c' := 𝟭 _) (c'' := 𝟭 _)
      (t := (G.map _ _).obj ⟨D'.hom c⟩) (t' := (G.map _ _).obj ⟨D'.hom d⟩)
      (t'' := (G.map _ _).obj ⟨D'.hom (compConfig c d)⟩) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (y := x) (r := (G.mapComp (D'.hom c) (D'.hom d) _ (D'.hom_comp c d)).hom.app x)
      (by simp)
    simp only [pasteIso_hom_app, Iso.refl_hom, NatTrans.id_app, Functor.id_obj,
      Functor.id_map] at h
    simp only [squareComparison, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id, CategoryTheory.Functor.map_id,
      Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h

private theorem eqToHom_conj_cancel {A : Type*} [Category A] {a b c d : A} (h₁ : a = b)
    (f : b ⟶ c) (h₂ : c = d) (h₃ : d = c) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂) ≫ eqToHom h₃ = eqToHom h₁ ≫ f := by
  subst h₂
  simp

private theorem eqToHom_conj_map_cancel {A B : Type*} [Category A] [Category B] (G : B ⥤ A)
    {a b c : A} {u v : B} (h₁ : a = b) (f : b ⟶ c) (h₂ : c = G.obj u) (h : u = v)
    (h₃ : G.obj v = c) :
    eqToHom h₁ ≫ f = (eqToHom h₁ ≫ f ≫ eqToHom h₂) ≫ G.map (eqToHom h) ≫ eqToHom h₃ := by
  subst h h₂
  simp

variable (F : DiskFunctor.{w, w + 1} hC P) (V : {X : C // P X} → Cat.{w, w + 1})
  (i : ∀ X, V X ⥤ F.obj X) (e : ∀ X, F.obj X ⥤ V X) (hie : ∀ X, i X ⋙ e X = 𝟭 (V X))
  (hei : ∀ X, e X ⋙ i X = 𝟭 (F.obj X))

/-- The map to isomorphic values. -/
def conjModelMap (D : PlaneModel P) : PlaneModelMap F D (F.conj V i e hie hei) D where
  functor n := e (D.obj n)
  iso {s r} c :=
    eqToIso (congrArg
      (fun Φ => (Φ ⋙ (F.map (D.obj s) (D.obj r)).obj ⟨D.hom c⟩) ⋙ e (D.obj r))
      (hei (D.obj s)))
  iso_natural {s r c c'} p x := by
    simp [conj, app_of_eq ((F.map (D.obj s) (D.obj r)).map (X := ⟨D.hom c⟩) (Y := ⟨D.hom c'⟩)
      (Path.Homotopic.Quotient.mk (p.map D.hom.continuous)))
      (obj_of_comp_eq_id (hei (D.obj s)) x), eqToHom_map]
    erw [eqToHom_app _ x, eqToHom_app _ x]
    · exact eqToHom_conj_cancel _ _ _ _
    all_goals exact congrArg (fun Φ => (Φ ⋙ _) ⋙ _) (hei _)
  iso_comp {q s r} c d x := by
    simp [conj, app_of_eq (F.mapComp (D.hom c) (D.hom d) _ (D.hom_comp c d)).hom
      (obj_of_comp_eq_id (hei (D.obj q)) x), eqToHom_app, eqToHom_map]
    erw [eqToHom_app, eqToHom_app, eqToHom_app]
    · exact eqToHom_conj_map_cancel
        ((i (D.obj s) ⋙ (F.map (D.obj s) (D.obj r)).obj ⟨D.hom d⟩) ⋙ e (D.obj r)) _ _ _ _ _
    all_goals exact congrArg (fun Φ => (Φ ⋙ _) ⋙ _) (hei _)

end DiskFunctor

open PrTensor Disk2Op

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k}
  {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
  (hA : IsDiskAlgebra false false (PrOp.proj k) 𝔸)

/-- The cover of the surface of `n` planes by its planes. -/
def unionCover (n : ℕ) : DiskCover (planesUnion.{w + 1} n) where
  card := n
  emb := unionIncl n
  disjoint := (isCover_unionIncl n).disjoint
  cover := Set.eq_univ_of_forall fun x =>
    let ⟨i, p, hp⟩ := (isCover_unionIncl n).exists_eq x
    Set.mem_iUnion.2 ⟨i, p, hp⟩

theorem configHom_comp_unionHom {s r : ℕ} (c : Canon.DiscConfiguration s r) :
    configHom.{w + 1} c ≫ (unionCover r).unionHom =
      (unionCover s).unionHom ≫ (singleFunctor (U := Surface.forget.{w + 1} false)
        (hC := Surface.continuous_comp.{w + 1} false) fun j => Surface.Hom.injective j).map
          (unionModel.hom c) :=
  Subtype.ext (funext fun i => congrArg (fun f : Surface.plane.{w + 1} false ⟶ planesUnion r =>
    Sum.inr (⟨(0 : Fin 1), f⟩ : Σ _ : Fin 1, Surface.plane.{w + 1} false ⟶ planesUnion r))
      (unionIncl_comp_unionGlue ((unionSelf r).precomp (spreadConfig c)) i).symm)

variable (hplanes : ∀ n, IsDiskFamily.{w} (planes n))

/-- The covers map the families of planes to the unions of planes. -/
def unionModelMap :
    PlaneModelMap (readFunctor (diskData 𝔸)) (configModel hplanes) (diskReading hA)
      unionModel.{w + 1} :=
  ((readFunctor (diskData 𝔸)).coverModelMap (configModel hplanes) unionModel
      (singleFunctor fun j => Surface.Hom.injective j) (continuous_singleFunctor_map _)
      isDiskFamily_singleObj (fun n => (unionCover n).unionHom) configHom_comp_unionHom).comp
    (DiskFunctor.conjModelMap _ _ _ _ (fun _ => oneIncl_comp_oneEval _)
      (fun _ => oneEval_comp_oneIncl _) _)

variable [MonoidalCategory A.carrier]
  {K : PlaneCoordinates (readFunctor (diskData 𝔸)) A.carrier} (O : PlaneMultiplication K)

/-- The products at the unions of planes. -/
def unionProducts : PlaneProducts (diskReading hA) unionModel.{w + 1} A.carrier :=
  O.products.transfer (unionModelMap hA K.mem)

/-- The laws at families of planes give those at unions of planes. -/
theorem laws_unionProducts [BraidedCategory A.carrier] [Canon.BalancedBraided A.carrier]
    (h : O.products.Laws) : (unionProducts hA O).Laws :=
  PlaneProducts.laws_transfer _ _ h

open PrTensor.PrOp.Fam in
/-- The products at the unions of planes are universal. -/
theorem isUniversal_unionProducts {B : Pr.{w, w, w+1} k}
    (eB : readObj (diskData 𝔸) ⟨planes 1, K.mem 1⟩ = single B)
    (hone' : (K.one ⋙ oneEval eB).IsEquivalence)
    (hone : Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB)) :
    (unionProducts hA O).IsUniversal (diskReadingLinear hA) :=
  fun n => (isUniversal_mult_unionHom hA K eB hone' hone (isDiskUnion_planesUnion n)
    (unionCover n)).of_iso (Functor.associator _ _ _)

end FactorizationHomology.Bridge

end
