import Canon.DerivedGeometry.FamilyComparison
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.LocalizationBridge

/-!
# Comparisons at all maps

A comparison carries the maps that are inverted to isomorphisms of pointed finite sets, so no map
in a fibre from a tuple of length zero to one of positive length is inverted.

## Main results

* `DerivedGeometry.false_of_isFamilyComparison_top`
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry

/-- A localisation carries every chosen edge to an invertible edge. -/
theorem invertsEdge_of_mem {C D : SSet.{u}} {f : C ⟶ D} {W : Set (C _⦋1⦌)}
    (h : InfinityCat.IsLocalization f W) {e : C _⦋1⦌} (he : e ∈ W) : InvertsEdge f e := by
  obtain ⟨R, hR, -⟩ := h.2 D h.1
  let g := SSet.yonedaEquiv (MonoidalClosed.curry (fst D Δ[0] ≫ 𝟙 D))
  have hv : (R.app _ g).1 ∈ invertingFunctors W D :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (R.app _ g).2
  have key : (R.app _ g).1 = SSet.yonedaEquiv (MonoidalClosed.curry (fst C Δ[0] ≫ f)) := by
    have h1 : SSet.yonedaEquiv (MonoidalClosed.curry (fst D Δ[0] ≫ 𝟙 D) ≫ R ≫
        (InfinityCat.fullSubcomplex _ (invertingFunctors W D)).ι) =
        SSet.yonedaEquiv (MonoidalClosed.curry (fst C Δ[0] ≫ f)) := by
      rw [hR, MonoidalClosed.curry_pre_app, ← Category.assoc, whiskerRight_fst, Category.assoc,
        Category.comp_id]
    rw [SSet.yonedaEquiv_comp] at h1
    exact h1
  rw [key] at hv
  have h2 := hv e he
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, ← Category.assoc, lift_fst,
    Category.id_comp] at h2
  exact h2

/-- A map carries invertible edges to invertible edges. -/
theorem isInvertibleEdge_image {X Y : SSet.{u}} (p : X ⟶ Y) {x y : X _⦋0⦌} {e : Edge x y}
    (h : InfinityCat.IsInvertibleEdge e) : InfinityCat.IsInvertibleEdge (e.map p) := by
  obtain ⟨g, l, ⟨c⟩, ⟨d⟩⟩ := h
  exact ⟨g.map p, l.map p, ⟨(c.map p).ofEq rfl rfl (by rw [Edge.map_id])⟩,
    ⟨(d.map p).ofEq rfl rfl (by rw [Edge.map_id])⟩⟩

/-- An invertible morphism of pointed finite sets does not start at the empty one unless it ends
there. -/
theorem not_isInvertibleEdge_of_card {a b : FinPtd.{u}} (φ : a ⟶ b) (ha : a.card = 0)
    (hb : 0 < b.card) : ¬ InfinityCat.IsInvertibleEdge (nerve.edgeMk φ) := by
  rintro ⟨g, l, -, ⟨d⟩⟩
  obtain ⟨l', rfl⟩ := nerve.edgeMk_surjective l
  rw [← nerve.edgeMk_id] at d
  have h := congrFun ((nerve.nonempty_compStruct_iff _ _ _).1 ⟨d⟩) ⟨0, hb⟩
  change (l' ⟨0, hb⟩).bind φ = some _ at h
  rcases hl : l' ⟨0, hb⟩ with _ | j
  · rw [hl] at h
    exact nomatch h
  · exact (Fin.cast ha j).elim0

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C]
  {T : Type (u + 1)} [Category.{u} T] {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {G : C ⥤ Prestack k}
  [Algebra ℚ k]

/-- At all maps no comparison has, over one object, a map of tuples from length zero to a positive
length. -/
theorem false_of_isFamilyComparison_top
    {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)}
    (h : IsFamilyComparison pr G ⊤ Φ Λ) {c : C} {A B : T} (f : A ⟶ B)
    (hc : ComposableArrows.mk₁ f ∈ (operatorFibre pr c).obj (op ⦋1⦌))
    (hA : (pr.obj A).2.card = 0) (hB : 0 < (pr.obj B).2.card) : False := by
  let e : (operatorFibre pr c : SSet.{u + 1}) _⦋1⦌ := ⟨ComposableArrows.mk₁ f, hc⟩
  have h1 := isInvertibleEdge_image (Prestack.qcohProj (G.obj c))
    (invertsEdge_of_mem (h.isLocalization c) (e := e) trivial)
  refine not_isInvertibleEdge_of_card (pr.map f).2 hA hB
    (isInvertibleEdge_of_edge_eq ?_ h1)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (h.proj c) (op ⦋1⦌)) e).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

end DerivedGeometry

end
