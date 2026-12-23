import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineCoCartesian
import Canon.Lemmas.DerivedGeometry.DGModule.ReplacementCartesianEdges
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Exists
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Lifts
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.UnaryOpenImmersion

/-!
# Bijections of sections on spectra give Cartesian edges of the family of modules

A map of tuples of K-flat complexes that keeps the positions and is at each bijective on global
sections gives, by global sections and semifree replacement, a Cartesian edge of the family of
modules.

## Main results

* `DerivedGeometry.isCartesianEdge_toSemifreeTuples_sectionsTupleMap`: global sections;
* `DerivedGeometry.isCartesianEdge_affineFamily`: a diagram on spectra;
* `DerivedGeometry.isCartesianEdge_affineFamily_of_isOpenImmersion`: coCartesian maps along open
  immersions of spectra with sections supported in the image.
-/

universe w' w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet DerivedGeometry.Koszul DirectSum
open AlgebraicGeometry.Scheme (GradedSection sectionsComplex)

noncomputable section

namespace DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

attribute [local instance] Scheme.functionsAlgebraStructure

/-- A map of tuples which keeps the positions is bijective on global sections. -/
def IsBijectiveOnSections {A B : Scheme.KFlatTuple P} (φ : A ⟶ B) : Prop :=
  ∀ (j : Fin B.arity) (a : Fin A.arity) (ha : φ.index a = some j)
    (huniq : ∀ a', φ.index a' = some j → a' = a) (m : ℤ),
    letI : Unique {a : Fin A.arity // φ.index a = some j} :=
      ⟨⟨⟨a, ha⟩⟩, fun b => Subtype.ext (huniq b.1 b.2)⟩
    Function.Bijective fun v : Γ((A.complex a).obj.X m, ⊤) =>
      (φ.map j).app ⊤ (uniqueElim
        (α := fun b : {b : Fin A.arity // φ.index b = some j} =>
          GradedSection (A.complex b.1).obj ⊤) ⟨m, v⟩) m

/-- **Global sections of a map of tuples bijective on sections**, resolved, give a Cartesian
edge. -/
theorem isCartesianEdge_toSemifreeTuples_sectionsTupleMap {A B : Scheme.KFlatTuple P}
    (φ : A ⟶ B) {h : A.arity = B.arity} (hi : φ.index = fun a => some (Fin.cast h a))
    (hb : IsBijectiveOnSections φ) :
    SSet.IsCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
      ((ModuleTuple.toSemifreeTuples k).map (Scheme.KFlatTuple.sectionsTupleMap φ))) := by
  rw [isCartesianEdge_iff_isCoCartesianEdge_op]
  classical
  obtain ⟨X, n, K⟩ := A
  obtain ⟨Y, n', L⟩ := B
  obtain rfl : n = n' := h
  obtain ⟨f, i, φ⟩ := φ
  obtain rfl : i = some := hi
  let m := Scheme.KFlatTuple.sectionsTupleMap
    (⟨f, some, φ⟩ : (⟨X, n, K⟩ : Scheme.KFlatTuple P) ⟶ ⟨Y, n, L⟩)
  let ν := DGModule.degreeZeroHom (Scheme.functionsMap f)
  have hfib : ∀ j : Fin n, fibre (some : Fin n → Option (Fin n)) j = {j} := fun j =>
    Finset.ext fun a => mem_fibre.trans ((Option.some_inj).trans Finset.mem_singleton.symm)
  choose T hT using fun j : Fin n => MultilinearMap.exists_semilinear
    (φ := ν) (M := fun a => Scheme.sectionsModule X.obj (K a).obj) (m.maps j) (hfib j)
  refine ModuleTuple.isCoCartesianEdge_op_toSemifreeTuples (n := n) (φ := m.algHom) m rfl rfl T hT
    fun j => ?_
  let := Scheme.KFlatTuple.uniqueFiber j
  let β : ∀ d : ℤ, Γ((K j).obj.X (-d), ⊤) →+ Γ((L j).obj.X (-d), ⊤) := fun d =>
    AddMonoidHom.mk' (fun v => (φ j).app ⊤ (uniqueElim
        (α := fun a : {a : Fin n // some a = some j} => GradedSection (K a.1).obj ⊤) ⟨-d, v⟩) (-d))
      fun v w => by
        have e : ∀ z : Γ((K j).obj.X (-d), ⊤), uniqueElim
            (α := fun a : {a : Fin n // some a = some j} => GradedSection (K a.1).obj ⊤) ⟨-d, z⟩ =
          Function.update (uniqueElim
            (α := fun a : {a : Fin n // some a = some j} => GradedSection (K a.1).obj ⊤) ⟨-d, 0⟩)
            default ⟨-d, z⟩ := fun z => funext fun a => by
          obtain rfl := Unique.eq_default a
          rw [Function.update_self, uniqueElim_default]
        rw [e (v + w), e v, e w]
        exact (φ j).map_add ⊤ _ default (-d) v w (-d)
  have hβ : ∀ d, Function.Bijective (β d) := fun d =>
    hb j j rfl (fun a ha => Option.some_injective _ ha) (-d)
  have hTof : ∀ (d : ℤ) (y : Γ((K j).obj.X (-d), ⊤)),
      (T j).toLinearMap (DirectSum.of (fun n : ℤ => (sectionsComplex (K j).obj ⊤).X (-n)) d y) =
        DirectSum.of (fun n : ℤ => (sectionsComplex (L j).obj ⊤).X (-n)) d (β d y) := by
    intro d y
    let x : ∀ a, (Scheme.sectionsModule X.obj (K a).obj).Homog :=
      Function.update (fun a => DGModule.zeroHomog _) j ⟨d, _, ⟨y, rfl⟩⟩
    have hx : x j = ⟨d, _, ⟨y, rfl⟩⟩ := Function.update_self _ _ _
    have e := (hT j x).symm
    rw [hx] at e
    refine e.trans ?_
    have hd : ∑ a ∈ fibre (some : Fin n → Option (Fin n)) j, (x a).degree = d := by
      rw [hfib j, Finset.sum_singleton, hx]
    have ht : Scheme.tupleSections (c := fun a => some a = some j)
        (K' := fun a => (K a).obj) x = uniqueElim
          (α := fun a : {a : Fin n // some a = some j} => GradedSection (K a.1).obj ⊤)
          ⟨-d, y⟩ := funext fun a => by
      obtain rfl := Unique.eq_default a
      rw [uniqueElim_default]
      refine Scheme.homogSection_eq (x j) y ?_ ?_
      · rw [hx]
      · rw [hx]
    change Scheme.sectionsValue f (φ j) x (∑ a ∈ fibre (some : Fin n → Option (Fin n)) j,
      (x a).degree) = _
    rw [hd, Scheme.sectionsValue, ht]
    rfl
  have hT' : ∀ w, (T j).toLinearMap w = DirectSum.map β w := fun w => by
    induction w using DirectSum.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | of d y => exact (hTof d y).trans (DirectSum.map_of β d y).symm
    | add v w hv hw =>
      exact (map_add _ v w).trans ((congrArg₂ (· + ·) hv hw).trans (map_add _ v w).symm)
  refine DGModule.quasiIsomorphisms_of_bijective ?_ fun d y hy => ?_
  · exact (congrArg Function.Bijective (funext hT')).mpr
      ⟨(DirectSum.map_injective β).2 fun d => (hβ d).1,
      (DirectSum.map_surjective β).2 fun d => (hβ d).2⟩
  · obtain ⟨y', rfl⟩ := hy
    obtain ⟨v, rfl⟩ := (hβ d).2 y'
    exact ⟨_, ⟨v, rfl⟩, hTof d v⟩

/-- Composing with isomorphisms of semifree tuples keeps edges Cartesian. -/
theorem isCartesianEdge_edge_iso_comp {X X' Y Y' : SemifreeTuples k} (e : X' ≅ X) (f : X ⟶ Y)
    (e' : Y ≅ Y') (hf : SSet.IsCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge f)) :
    SSet.IsCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge (e.hom ≫ f ≫ e'.hom)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  have hp : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have hiso : ∀ {A B : SemifreeTuples k} (a : A ≅ B),
      SSet.IsCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge a.hom) := fun a => by
    obtain ⟨I⟩ := InfinityCat.LocalizationExistence.isInvertibleEdge_app
      (SemifreeTuples.toFamily k) (isInvertibleEdge_nerve_mk₁ a.hom)
    exact isCartesianEdge_of_isInvertibleEdge hp (SSet.Edge.mk' (SemifreeTuples.edge a.hom))
      (InfinityCat.isInvertibleEdge_of_edge_eq rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩)
  have hcomp : ∀ {A B C : SemifreeTuples k} (a : A ⟶ B) (b : B ⟶ C),
      SSet.IsCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge a) →
      SSet.IsCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge b) →
      SSet.IsCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge (a ≫ b)) := by
    intro A B C a b ha hb
    let t : (moduleFamily k) _⦋2⦌ :=
      (SemifreeTuples.toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ a b)
    have hface : ∀ j : Fin 3, (moduleFamily k).δ j t = (SemifreeTuples.toFamily k).app (op ⦋1⦌)
        ((nerve (SemifreeTuples k)).δ j (ComposableArrows.mk₂ a b)) :=
      fun j => (SSet.δ_naturality_apply (SemifreeTuples.toFamily k) j _).symm
    have h₀ : (moduleFamily k).δ 0 t = SemifreeTuples.edge b := by rw [hface, nerve.δ₀_mk₂_eq]
    have h₁ : (moduleFamily k).δ 1 t = SemifreeTuples.edge (a ≫ b) := by
      rw [hface, nerve.δ₁_mk₂_eq]
    have h₂ : (moduleFamily k).δ 2 t = SemifreeTuples.edge a := by rw [hface, nerve.δ₂_mk₂_eq]
    rw [← h₁]
    exact IsCartesianEdge.long_of_triangle hp t (h₀ ▸ hb) (h₂ ▸ ha)
  exact hcomp _ _ (hiso e) (hcomp _ _ hf (hiso e'))

variable {C : Type (u + 1)} [Category.{u} C] (G : C ⥤ Scheme.KFlatTuple (qcsSchemes k))
  (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
  (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))

/-- **A bijection of sections in a diagram of tuples on spectra gives a Cartesian edge.** -/
theorem isCartesianEdge_affineFamily {c d : C} (f : c ⟶ d)
    {ha : (G.obj c).arity = (G.obj d).arity} (hi : (G.map f).index = fun a => some (Fin.cast ha a))
    (hf : IsBijectiveOnSections (G.map f)) :
    SSet.IsCartesianEdge (moduleFamilyProj k)
      ((affineFamily G b h).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  let F := ModuleTuple.toSemifreeTuples k
  let e := Functor.isoWhiskerRight (affineTuplesIso G b h) F
  have hmap : (affineModel G b h).map f =
      (e.app c).symm.hom ≫ F.map (Scheme.KFlatTuple.sectionsTupleMap (G.map f)) ≫
        (e.app d).hom :=
    ((e.app c).eq_inv_comp).2 (e.hom.naturality f).symm
  have hedge : (affineFamily G b h).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      SemifreeTuples.edge ((affineModel G b h).map f) :=
    congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [hedge, hmap]
  exact isCartesianEdge_edge_iso_comp _ _ _
    (isCartesianEdge_toSemifreeTuples_sectionsTupleMap (G.map f) hi hf)

/-- **A coCartesian map along an open immersion gives a Cartesian edge** when the sections of the
complexes of its source do not change by intersection with the image. -/
theorem isCartesianEdge_affineFamily_of_isOpenImmersion {c d : C} (f : c ⟶ d)
    [(Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)).IsStronglyCocartesian
      ((Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)).map (G.map f)) (G.map f)]
    [IsOpenImmersion (G.map f).base.left]
    {ha : (G.obj c).arity = (G.obj d).arity} (hi : (G.map f).index = fun a => some (Fin.cast ha a))
    (hres : ∀ a m, Function.Bijective (((((G.obj c).complex a).obj.X m)).res
      (inf_le_left : ⊤ ⊓ (G.map f).base.left.opensRange ≤ ⊤))) :
    SSet.IsCartesianEdge (moduleFamilyProj k)
      ((affineFamily G b h).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  classical
  let p := Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)
  let α : Fin (G.obj c).arity → Option (Fin (G.obj d).arity) := (G.map f).index
  choose T u hT hu using fun j => Scheme.ComplexMultilinearMap.exists_isUniversal
    (G.map f).base.left
    (fun a : {a : Fin (G.obj c).arity // α a = some j} => ((G.obj c).complex a.1).obj)
    fun a => ((G.obj c).complex a.1).property
  let B : Scheme.KFlatTuple (qcsSchemes k) :=
    ⟨(G.obj d).base, (G.obj d).arity, fun j => ⟨T j, hT j⟩⟩
  let ψ : G.obj c ⟶ B := ⟨(G.map f).base, α, u⟩
  have hψ : p.IsStronglyCocartesian (p.map (G.map f)) ψ :=
    Scheme.KFlatTuple.isStronglyCocartesian_of_isUniversal ψ hu
  let χ := Functor.IsCocartesian.codomainUniqueUpToIso p (p.map (G.map f)) ψ (G.map f)
  have hb : IsBijectiveOnSections ψ := fun j a haj huniq m =>
    letI : Unique {b : Fin (G.obj c).arity // α b = some j} :=
      ⟨⟨⟨a, haj⟩⟩, fun b => Subtype.ext (huniq b.1 b.2)⟩
    (hu j).bijective_app_of_isOpenImmersion ⊤ m (hres a m)
  let F := ModuleTuple.toSemifreeTuples k
  let Γ := Scheme.KFlatTuple.globalSections (qcsSchemes k)
  let e := Functor.isoWhiskerRight (affineTuplesIso G b h) F
  have hmap : (affineModel G b h).map f = (e.app c).symm.hom ≫ F.map (Γ.map ψ) ≫
      ((F.mapIso (Γ.mapIso χ)).hom ≫ (e.app d).hom) := by
    refine ((e.app c).eq_inv_comp).2 ((e.hom.naturality f).symm.trans ?_)
    rw [← Category.assoc]
    refine congrArg (· ≫ (e.app d).hom) ?_
    rw [Functor.mapIso_hom, Functor.mapIso_hom, ← F.map_comp, ← Γ.map_comp,
      show ψ ≫ χ.hom = G.map f from Functor.IsCocartesian.fac p (p.map (G.map f)) ψ (G.map f)]
    rfl
  have hedge : (affineFamily G b h).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      SemifreeTuples.edge ((affineModel G b h).map f) :=
    congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [hedge, hmap]
  exact isCartesianEdge_edge_iso_comp _ _ (F.mapIso (Γ.mapIso χ) ≪≫ e.app d)
    (isCartesianEdge_toSemifreeTuples_sectionsTupleMap ψ hi hb)

end DerivedGeometry

end
