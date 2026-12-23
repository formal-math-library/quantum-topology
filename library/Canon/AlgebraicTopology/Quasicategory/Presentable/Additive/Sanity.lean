import Canon.AlgebraicTopology.Quasicategory.Presentable.Additive
import Canon.Lemmas.FoundationalLemmas.PrL.Equivalences
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.FiniteChainPresentable
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.SSet.CompactIso
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Tests of the ∞-categories of preadditive and of additive presentable ∞-categories

* `PrLAddTest.vertex_mem_prLPre_iff`, `PrLAddTest.vertex_mem_prLAdd_iff`: the objects.
* `PrLAddTest.prLAdd_le_prLPre`: additive ∞-categories are preadditive.
* `PrLAddTest.edgeOf_mem_prLAdd`: every cocontinuous map between additive presentable
  ∞-categories is a map of `PrLAdd`.
* `PrLAddTest.exists_isInvertibleEdge_point_two`: the one-point category and the indiscrete
  category on two points, which are equivalent but not isomorphic, are equivalent objects of
  `PrLAdd`.
* `PrLAddTest.chain_notMem_prLPre`: the ordered set of the two truth values is a presentable
  ∞-category that is not preadditive.
-/

section

open CategoryTheory SSet Simplicial Limits Opposite

namespace PrLAddTest

universe w u

/-- The object of `PrL` given by a presentable ∞-category. -/
noncomputable abbrev vertex (X : InfinityCat.PresentableObj.{w, u}) :
    InfinityCat.PrL.{w, u} _⦋0⦌ :=
  (CoherentNerve.ofNerve _).app _ (nerveEquiv.symm X)

/-- A presentable ∞-category is an object of `PrLPre` if and only if it is preadditive. -/
theorem vertex_mem_prLPre_iff (X : InfinityCat.PresentableObj.{w, u}) :
    vertex X ∈ PrLPre.{w, u}.obj (op ⦋0⦌) ↔ IsSemiadditive X.carrier :=
  InfinityCat.vertex_mem_fullSubcomplex_iff _

/-- A presentable ∞-category is an object of `PrLAdd` if and only if it is additive. -/
theorem vertex_mem_prLAdd_iff (X : InfinityCat.PresentableObj.{w, u}) :
    vertex X ∈ PrLAdd.{w, u}.obj (op ⦋0⦌) ↔ IsAdditive X.carrier :=
  InfinityCat.vertex_mem_fullSubcomplex_iff _

/-- `PrLAdd` is contained in `PrLPre`. -/
theorem prLAdd_le_prLPre : PrLAdd.{w, u} ≤ PrLPre.{w, u} :=
  fun _ _ hs v => (hs v).toIsSemiadditive

/-- `PrLPre` is an ∞-category. -/
theorem quasicategory_prLPre : Quasicategory (PrLPre.{w, u} : SSet.{u + 1}) :=
  have := FoundationalLemmas.PrL.quasicategory_prL.{w, u}
  InfinityCat.quasicategory_fullSubcomplex _

/-- `PrLAdd` is an ∞-category. -/
theorem quasicategory_prLAdd : Quasicategory (PrLAdd.{w, u} : SSet.{u + 1}) :=
  have := FoundationalLemmas.PrL.quasicategory_prL.{w, u}
  InfinityCat.quasicategory_fullSubcomplex _

/-- Every cocontinuous map between additive presentable ∞-categories is a map of `PrLAdd`: the
sub-∞-category is full. -/
theorem edgeOf_mem_prLAdd {X Y : InfinityCat.PresentableObj.{w, u}} (hX : IsAdditive X.carrier)
    (hY : IsAdditive Y.carrier) (f : X ⟶ Y) :
    (FoundationalLemmas.PrL.edgeOf f).edge ∈ PrLAdd.{w, u}.obj (op ⦋1⦌) := by
  intro v
  obtain ⟨a, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
  fin_cases a
  · exact Set.mem_of_eq_of_mem ((congrArg (fun k => InfinityCat.PrL.{w, u}.map k.op _)
      SimplexCategory.δ_one_eq_const.symm).trans (FoundationalLemmas.PrL.edgeOf f).src_eq) hX
  · exact Set.mem_of_eq_of_mem ((congrArg (fun k => InfinityCat.PrL.{w, u}.map k.op _)
      SimplexCategory.δ_zero_eq_const.symm).trans (FoundationalLemmas.PrL.edgeOf f).tgt_eq) hY

section Indiscrete

variable {P : Type} [Preorder P] [Nonempty P] (h : ∀ a b : P, a ≤ b)

include h

theorem isPresentable_nerve : InfinityCat.IsPresentable.{0} (nerve P) :=
  InfinityCat.isPresentable_nerve_of_forall_exists_le
    (fun _ => ⟨Classical.arbitrary P, fun _ _ => h _ _, fun _ _ => h _ _⟩)
    fun _ _ _ ⟨y, hy⟩ _ _ => ⟨y, hy, h _ _⟩

omit [Nonempty P] in
theorem nonempty_unique_hom (x y : hoFunctor.obj (nerve P)) : Nonempty (Unique (x ⟶ y)) := by
  let E : hoFunctor.obj (nerve P) ≌ P :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.{0}.app (Cat.of P))
  have sub (a b : P) : Subsingleton (a ⟶ b) := inferInstance
  exact ⟨⟨⟨E.functor.preimage (homOfLE (h _ _))⟩,
    fun f => E.functor.map_injective ((sub _ _).elim _ _)⟩⟩

omit [Nonempty P] in
theorem isIso_hom {x y : hoFunctor.obj (nerve P)} (f : x ⟶ y) : IsIso f :=
  ⟨(nonempty_unique_hom h y x).some.default,
    ((nonempty_unique_hom h x x).some.instSubsingleton).elim _ _,
    ((nonempty_unique_hom h y y).some.instSubsingleton).elim _ _⟩

omit [Nonempty P] in
/-- The nerve of an indiscrete category is isomorphic to its opposite. -/
theorem nonempty_iso_op : Nonempty (nerve P ≅ (nerve P).op) := by
  let F : Pᵒᵖ ⥤ P := { obj := fun x => x.unop, map := fun _ => homOfLE (h _ _) }
  let G : P ⥤ Pᵒᵖ := { obj := fun x => op x, map := fun _ => (homOfLE (h _ _)).op }
  exact ⟨{ hom := nerveMap G ≫ (nerveOppositeIso P).hom
           inv := (nerveOppositeIso P).inv ≫ nerveMap F
           hom_inv_id := by rw [Category.assoc, Iso.hom_inv_id_assoc]; rfl
           inv_hom_id := by
             have hFG : nerveMap F ≫ nerveMap G = 𝟙 _ := rfl
             rw [Category.assoc, ← Category.assoc (nerveMap F), hFG, Category.id_comp,
               Iso.inv_hom_id] }⟩

/-- An indiscrete nonempty category is an additive ∞-category. -/
theorem isAdditive_nerve : IsAdditive (nerve P) := by
  have sub (x y : hoFunctor.obj (nerve P)) : Subsingleton (x ⟶ y) :=
    (nonempty_unique_hom h x y).some.instSubsingleton
  have x₀ : hoFunctor.obj (nerve P) := hoObj (nerveEquiv.symm (Classical.arbitrary P))
  have hl {J : Type} [Category.{0} J] (F : J ⥤ hoFunctor.obj (nerve P)) : HasLimit F :=
    ⟨⟨⟨x₀, { app := fun _ => (nonempty_unique_hom h _ _).some.default
             naturality := fun _ _ _ => (sub _ _).elim _ _ }⟩,
      { lift := fun _ => (nonempty_unique_hom h _ _).some.default
        fac := fun _ _ => (sub _ _).elim _ _
        uniq := fun _ _ _ => (sub _ _).elim _ _ }⟩⟩
  have hc {J : Type} [Category.{0} J] (F : J ⥤ hoFunctor.obj (nerve P)) : HasColimit F :=
    ⟨⟨⟨x₀, { app := fun _ => (nonempty_unique_hom h _ _).some.default
             naturality := fun _ _ _ => (sub _ _).elim _ _ }⟩,
      { desc := fun _ => (nonempty_unique_hom h _ _).some.default
        fac := fun _ _ => (sub _ _).elim _ _
        uniq := fun _ _ _ => (sub _ _).elim _ _ }⟩⟩
  exact
  { quasicategory := inferInstance
    hasFiniteProducts := fun K _ _ p => exists_isColimitCocone_of_iso.{0} (nonempty_iso_op h).some
      (isPresentable_nerve h).1 K (fun _ => inferInstance) p
    hasFiniteCoproducts := fun K _ _ p =>
      (isPresentable_nerve h).1 K (fun _ => inferInstance) p
    hasZeroObject := ⟨x₀, fun _ => nonempty_unique_hom h _ _, fun _ => nonempty_unique_hom h _ _⟩
    hasBinaryProducts := ⟨fun F => hl F⟩
    hasBinaryCoproducts := ⟨fun F => hc F⟩
    isIso_coprodToProd := fun _ _ => isIso_hom h _
    isIso_shear := fun _ => isIso_hom h _ }

end Indiscrete

/-- Two points, each below the other. -/
structure Two : Type where
  /-- The point. -/
  b : Bool

instance : Preorder Two where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

instance : Nonempty Two := ⟨⟨true⟩⟩

/-- The one-point category, as a presentable ∞-category. -/
noncomputable def point : InfinityCat.PresentableObj.{0, 0} :=
  ⟨nerve Unit, inferInstance, isPresentable_nerve fun _ _ => le_rfl⟩

/-- The indiscrete category on two points, as a presentable ∞-category. -/
noncomputable def two : InfinityCat.PresentableObj.{0, 0} :=
  ⟨nerve Two, inferInstance, isPresentable_nerve fun _ _ => trivial⟩

/-- Both are objects of `PrLAdd`. -/
theorem point_two_mem_prLAdd :
    vertex point ∈ PrLAdd.{0, 0}.obj (op ⦋0⦌) ∧ vertex two ∈ PrLAdd.{0, 0}.obj (op ⦋0⦌) :=
  ⟨(vertex_mem_prLAdd_iff _).2 (isAdditive_nerve fun _ _ => le_rfl),
    (vertex_mem_prLAdd_iff _).2 (isAdditive_nerve fun _ _ => trivial)⟩

/-- The one-point category and the indiscrete category on two points are equivalent objects,
though no isomorphism of simplicial sets relates them. -/
theorem exists_isInvertibleEdge_point_two :
    (∃ f : point ⟶ two, InfinityCat.IsInvertibleEdge (FoundationalLemmas.PrL.edgeOf f)) ∧
      IsEmpty (point.carrier ≅ two.carrier) := by
  let e : Unit ≌ Two :=
    { functor := { obj := fun _ => ⟨true⟩, map := fun _ => 𝟙 _ }
      inverse := { obj := fun _ => (), map := fun _ => 𝟙 _ }
      unitIso := NatIso.ofComponents fun _ => Iso.refl _
      counitIso := NatIso.ofComponents fun _ => ⟨homOfLE trivial, homOfLE trivial, rfl, rfl⟩ }
  have he : InfinityCat.IsEquivalence (nerveMap e.functor) :=
    CoherentNerve.isEquivalence_nerveMap e
  refine ⟨⟨⟨nerveMap e.functor, he.preservesSmallColimits⟩,
    (FoundationalLemmas.PrL.isInvertibleEdge_ofNerve_iff _).2 he⟩, ⟨fun i => ?_⟩⟩
  have k : (nerve Unit : SSet.{0}) _⦋0⦌ ≃ (nerve Two : SSet.{0}) _⦋0⦌ :=
    (i.app (op ⦋0⦌)).toEquiv
  have := (nerveEquiv.symm.trans (k.trans nerveEquiv)).symm.injective
    (a₁ := (⟨true⟩ : Two)) (a₂ := ⟨false⟩) rfl
  simp at this

/-- The two truth values, ordered, form a presentable ∞-category. -/
theorem isPresentable_chain : InfinityCat.IsPresentable.{0} (nerve (Fin 2)) := by
  refine InfinityCat.isPresentable_nerve_of_forall_exists_le
    (fun S => ⟨sSup S, isLUB_sSup S⟩) fun x S b hS hb hx => ?_
  obtain ⟨y, hy⟩ := hS
  by_cases h1 : (1 : Fin 2) ∈ S
  · exact ⟨1, h1, Fin.le_last x⟩
  · have : b ≤ 0 := hb.2 fun z hz => by
      fin_cases z
      · exact le_rfl
      · exact absurd hz h1
    exact ⟨y, hy, hx.trans (this.trans (Fin.zero_le y))⟩

/-- The two truth values, ordered, form a presentable ∞-category. -/
noncomputable def chain : InfinityCat.PresentableObj.{0, 0} :=
  ⟨nerve (Fin 2), inferInstance, isPresentable_chain⟩

/-- The ordered set of the two truth values is not an object of `PrLPre`: its least and its
greatest element differ. -/
theorem chain_notMem_prLPre : vertex chain ∉ PrLPre.{0, 0}.obj (op ⦋0⦌) := fun h => by
  obtain ⟨z, hz₁, hz₂⟩ := ((vertex_mem_prLPre_iff _).1 h).hasZeroObject
  let E : hoFunctor.obj (nerve (Fin 2)) ≌ Fin 2 :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.{0}.app (Cat.of (Fin 2)))
  have h₁ : (1 : Fin 2) ≤ E.functor.obj z :=
    leOfHom ((E.counitIso.app (1 : Fin 2)).inv ≫ E.functor.map (hz₂ _).some.default)
  have h₀ : E.functor.obj z ≤ (0 : Fin 2) :=
    leOfHom (E.functor.map (hz₁ _).some.default ≫ (E.counitIso.app (0 : Fin 2)).hom)
  exact absurd (h₁.trans h₀) (by decide)

end PrLAddTest

end
