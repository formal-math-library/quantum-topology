import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint.CalabiYau

universe w v

namespace CategoryTheory

open Bicategory

variable {K : Type w} [Field K]

namespace CalabiYauCategory

/-- The quasi-inverse of a Calabi–Yau functor that is an equivalence of categories is again a
Calabi–Yau functor: it is additive and `K`-linear, and it preserves traces, since
`tr(F (G g)) = tr(ε⁻¹ ∘ g ∘ ε) = tr(g)` by cyclicity of the trace.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem IsCalabiYauFunctor.inverse {C D : CalabiYauCategory.{w, v} K}
    (e : C.carrier ≌ D.carrier) (he : IsCalabiYauFunctor C D e.functor) :
    IsCalabiYauFunctor D C e.inverse := by
  obtain ⟨hA, hL, htr⟩ := he
  refine ⟨inferInstance, inferInstance, fun Y g => ?_⟩
  rw [← htr, e.fun_inv_map, D.trace_comp_comm]
  simp

end CalabiYauCategory

namespace CalabiYauCat

/-- A 1-cell of `CY` that lies in the bigroupoid `UnderlyingTwoGroupoid (CalabiYauCat K)` has an
underlying functor that is an equivalence of categories.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem isEquivalence_of_mem_equivalenceClass {C D : CalabiYauCat.{w, v} K} {F : C ⟶ D}
    (hF : (equivalenceClass (CalabiYauCat.{w, v} K)).mem F) : (Hom.functor F).IsEquivalence := by
  obtain ⟨G, ⟨η⟩, ⟨ε⟩⟩ := hF
  let η' : 𝟭 C.cat.carrier ≅ Hom.functor F ⋙ Hom.functor G :=
    { hom := η.hom.hom.toNatTrans
      inv := η.inv.hom.toNatTrans
      hom_inv_id := congrArg (fun t => t.hom.toNatTrans) η.hom_inv_id
      inv_hom_id := congrArg (fun t => t.hom.toNatTrans) η.inv_hom_id }
  let ε' : Hom.functor G ⋙ Hom.functor F ≅ 𝟭 D.cat.carrier :=
    { hom := ε.hom.hom.toNatTrans
      inv := ε.inv.hom.toNatTrans
      hom_inv_id := congrArg (fun t => t.hom.toNatTrans) ε.hom_inv_id
      inv_hom_id := congrArg (fun t => t.hom.toNatTrans) ε.inv_hom_id }
  exact (Equivalence.mk (Hom.functor F) (Hom.functor G) η' ε').isEquivalence_functor

/-- A 1-cell of `CY` whose underlying functor is an equivalence lies in the
bigroupoid `UnderlyingTwoGroupoid (CalabiYauCat K)`: a quasi-inverse is a Calabi–Yau functor, and
the unit and counit are 2-isomorphisms of `CY`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem mem_equivalenceClass_of_isEquivalence {C D : CalabiYauCat.{w, v} K} (F : C ⟶ D)
    [(Hom.functor F).IsEquivalence] : (equivalenceClass (CalabiYauCat.{w, v} K)).mem F := by
  let e := (Hom.functor F).asEquivalence
  refine ⟨⟨InducedBicategory.mkHom e.inverse.toCatHom,
    CalabiYauCategory.IsCalabiYauFunctor.inverse e F.2⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact PredicateSubbicategory.isoMk (InducedBicategory.isoMk (Cat.Hom.isoMk e.unitIso))
  · exact PredicateSubbicategory.isoMk (InducedBicategory.isoMk (Cat.Hom.isoMk e.counitIso))

/-- The 1-cells of the bigroupoid of Calabi–Yau categories are exactly the Calabi–Yau functors
that are equivalences of categories: a 1-cell `F` of `CY` lies in
`equivalenceClass (CalabiYauCat K)` if and only if its underlying functor is an equivalence.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem mem_equivalenceClass_iff {C D : CalabiYauCat.{w, v} K} (F : C ⟶ D) :
    (equivalenceClass (CalabiYauCat.{w, v} K)).mem F ↔ (Hom.functor F).IsEquivalence :=
  ⟨isEquivalence_of_mem_equivalenceClass, fun _ => mem_equivalenceClass_of_isEquivalence F⟩

end CalabiYauCat

end CategoryTheory
