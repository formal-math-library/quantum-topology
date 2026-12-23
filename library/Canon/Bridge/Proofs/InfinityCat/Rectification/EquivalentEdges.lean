/-
CoCartesian edges of maps into relative nerves under natural equivalence.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Bridge.Proofs.InfinityCat.Rectification.ExtensionAlong
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionEdges
import Canon.Bridge.Proofs.InfinityCat.Rectification.SegalReindex
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.RelativeNerve

/-!
# CoCartesian edges under natural equivalence

An invertible transformation over the base gives two triangles with the same diagonal on every
edge.  So it keeps coCartesian edges, and the edges of a relative nerve with invertible last
component.  Hence a map to the elements of a coCartesian fibration which is equivalent, in the
relative nerve of the rectified diagram, to the map of a section sends to coCartesian edges
exactly the edges that the section inverts.

## Main results

* `SSet.exists_triangles_of_cylinder`
* `InfinityCat.AreNaturallyEquivalentOver.isCoCartesianEdge`

* `Canon.RelativeNerve.isCocartesianEdge_of_homotopy`
* `InfinityCat.Rectification.isCoCartesianEdge_iff_isEquivalenceEdge_val`
* `InfinityCat.Rectification.isCoCartesianEdge_of_isEquivalenceEdge_val`
* `InfinityCat.Rectification.isEquivalenceEdge_val_of_isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace SSet

/-- A cylinder gives two triangles with the same diagonal on every edge. -/
theorem exists_triangles_of_cylinder {X W : SSet.{u}} (H : X ⊗ Δ[1] ⟶ W) (e : X _⦋1⦌) :
    ∃ s t : W _⦋2⦌, W.δ 2 s = (ι₀ ≫ H).app _ e ∧
      W.δ 0 s = H.app _ (X.σ 0 (X.δ 0 e), stdSimplex.objMk₁ 1) ∧
      W.δ 2 t = H.app _ (X.σ 0 (X.δ 1 e), stdSimplex.objMk₁ 1) ∧
      W.δ 0 t = (ι₁ ≫ H).app _ e ∧ W.δ 1 s = W.δ 1 t := by
  let s : W _⦋2⦌ := H.app _ (X.σ 1 e, stdSimplex.objMk₁ 2)
  let t : W _⦋2⦌ := H.app _ (X.σ 0 e, stdSimplex.objMk₁ 1)
  have hδ : ∀ (k : Fin 3) (σ : X _⦋2⦌) (a : (Δ[1] : SSet.{u}) _⦋2⦌),
      W.δ k (H.app _ (σ, a)) = H.app _ (X.δ k σ, (Δ[1] : SSet.{u}).δ k a) := fun k σ a =>
    (SSet.δ_naturality_apply H k (show (X ⊗ Δ[1]) _⦋2⦌ from (σ, a))).symm
  have key : ∀ {σ σ' : X _⦋1⦌} {a a' : (Δ[1] : SSet.{u}) _⦋1⦌}, σ = σ' →
      (∀ i, a i = a' i) → H.app (op ⦋1⦌) (σ, a) = H.app (op ⦋1⦌) (σ', a') := by
    rintro σ _ a a' rfl ha
    rw [SSet.stdSimplex.ext a a' ha]
  refine ⟨s, t, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hδ 2 _ _).trans (key (SSet.δ_comp_σ_succ_apply (S := X) (i := (1 : Fin 2)) e)
      fun i => by fin_cases i <;> rfl)
  · exact (hδ 0 _ _).trans (key (SSet.δ_comp_σ_of_le_apply (S := X) (i := (0 : Fin 2)) (j := 0)
      le_rfl e) fun i => by fin_cases i <;> rfl)
  · exact (hδ 2 _ _).trans (key (SSet.δ_comp_σ_of_gt_apply (S := X) (i := (1 : Fin 2)) (j := 0)
      (by decide) e) fun i => by fin_cases i <;> rfl)
  · exact (hδ 0 _ _).trans (key (SSet.δ_comp_σ_self_apply (S := X) (i := (0 : Fin 2)) e)
      fun i => by fin_cases i <;> rfl)
  · exact (hδ 1 _ _).trans ((key ((SSet.δ_comp_σ_self_apply (S := X) (i := (1 : Fin 2)) e).trans
      (SSet.δ_comp_σ_succ_apply (S := X) (i := (0 : Fin 2)) e).symm)
      fun i => by fin_cases i <;> rfl).trans (hδ 1 _ _).symm)

end SSet

namespace InfinityCat

variable {D : Type u} [Category.{0} D] {X V : SSet.{u}} {q : V ⟶ nerve D}

/-- Naturally equivalent maps over the nerve of a category send the same edges to coCartesian
edges. -/
theorem AreNaturallyEquivalentOver.isCoCartesianEdge (hq : InnerFibration q) {F G : X ⟶ V}
    (h : AreNaturallyEquivalentOver q F G) {e : X _⦋1⦌}
    (he : IsCoCartesianEdge q (F.app _ e)) : IsCoCartesianEdge q (G.app _ e) := by
  have := hq
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨H, h₀, h₁, -, hH⟩ := h.exists_invertibleTransformation
  obtain ⟨s, t, s₂, s₀, t₂, t₀, hd⟩ := SSet.exists_triangles_of_cylinder H e
  have hv : ∀ v : X _⦋0⦌,
      IsCoCartesianEdge q (H.app _ (X.σ 0 v, stdSimplex.objMk₁ 1)) := fun v =>
    isCoCartesianEdge_of_isEquivalenceEdge hq ((isInvertibleTransformation_iff_edges H).1 hH v)
  rw [h₀] at s₂
  rw [h₁] at t₀
  have h' := IsCoCartesianEdge.comp_triangle hq s (by rwa [s₂]) (by rw [s₀]; exact hv _)
  rw [← t₀]
  exact IsCoCartesianEdge.of_triangle hq t (by rw [t₂]; exact hv _) (hd ▸ h')

end InfinityCat

namespace Canon.RelativeNerve

variable {I : Type} [SmallCategory I] {G : I ⥤ SSet.{u}} [∀ c, Quasicategory (G.obj c)]
  [Quasicategory (relativeNerve G)] {X : SSet.{u}}

/-- An invertible transformation over a constant base on the vertices keeps the edges with
invertible last component. -/
theorem isCocartesianEdge_of_homotopy (H : X ⊗ Δ[1] ⟶ relativeNerve G)
    (hH : InfinityCat.IsInvertibleTransformation H)
    (hb : ∀ v : X _⦋0⦌, ∃ c, (H.app _ (X.σ 0 v, stdSimplex.objMk₁ 1)).base =
      (Functor.const _).obj c) (e : X _⦋1⦌) :
    IsCocartesianEdge ((ι₀ ≫ H).app _ e) ↔ IsCocartesianEdge ((ι₁ ≫ H).app _ e) := by
  have hv : ∀ v : X _⦋0⦌, IsCocartesianEdge (H.app _ (X.σ 0 v, stdSimplex.objMk₁ 1)) := fun v => by
    obtain ⟨c, hc⟩ := hb v
    exact (isEquivalenceEdge_iff_isCocartesianEdge _ hc).1
      ((InfinityCat.isInvertibleTransformation_iff_edges H).1 hH v)
  obtain ⟨s, t, s₂, s₀, t₂, t₀, hd⟩ := SSet.exists_triangles_of_cylinder H e
  have hiso : IsIso (s.base.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) := by
    obtain ⟨c, hc⟩ := hb (X.δ 0 e)
    have : IsIso (((relativeNerve G).δ 0 s).base.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
      rw [s₀, hc]
      exact inferInstanceAs (IsIso (𝟙 c))
    exact this
  have h₁ := isCocartesianEdge_triangle_left t (by rw [t₂]; exact hv _)
  have h₂ := isCocartesianEdge_triangle_right s (by rw [s₀]; exact hv _)
  rw [t₀, ← hd] at h₁
  rw [s₂] at h₂
  exact h₂.trans h₁.symm

end Canon.RelativeNerve

namespace InfinityCat.Rectification

open Canon (SegalGamma)
open Canon.RelativeExtension (PartialSection baseChain)

variable {X V : SSet.{u}} {p : X ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- For a map to the elements equivalent to the map of a section, an edge goes to a coCartesian
edge exactly when the section inverts it over the identity of its last object. -/
theorem isCoCartesianEdge_iff_isEquivalenceEdge_val (hq : IsSymmetricMonoidal q)
    {Φ : PartialSection (p ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ straighten q) fun {_} _ ↦ True}
    {g : X ⟶ elements q}
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (Φ.toMap ≫ (segalReindexIso (straighten q)).hom))
    (e : X _⦋1⦌) :
    IsCoCartesianEdge q ((g ≫ elementsToTotal q).app _ e) ↔
      SSet.IsEquivalenceEdge_o (Edge.mk' (Φ.val _
        (Canon.RelativeExtension.mk (p ≫ toSegalNerve) (m := op ⦋1⦌) e (𝟙 _)) trivial)) := by
  let G := straighten (I := FinPtd.{u}) q
  have hG : ∀ i, SSet.Quasicategory (G.obj i) := fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have := quasicategory_relativeNerve_finPtd G hG
  have hF : ∀ c, SSet.Quasicategory ((FinPtd.ofSegal.{u} ⋙ G).obj c) := fun _ => hG _
  have := Canon.RelativeNerve.quasicategory_relativeNerve (FinPtd.ofSegal.{u} ⋙ G) hF
  obtain ⟨H, h₀, h₁, hH, hHi⟩ := hg.exists_invertibleTransformation
  refine (isCoCartesianEdge_value_iff (I := FinPtd.{u}) hq.isCoCartesianFibration
    (g.app _ e)).trans ?_
  have h := Canon.RelativeNerve.isCocartesianEdge_of_homotopy (H ≫ (segalReindexIso G).inv)
    ((isInvertibleTransformation_iff_edges _).2 fun b => SSet.isEquivalenceEdge_mk'_app
      ((isInvertibleTransformation_iff_edges H).1 hHi b) (segalReindexIso G).inv)
    (fun v => ⟨FinPtd.toSegal.obj (((g.app _ v).base).obj 0), ?_⟩) e
  · rw [← Category.assoc, h₀, ← Category.assoc, h₁] at h
    refine Iff.trans h ?_
    have key : ∀ {y : X _⦋1⦌}, y = e → ∀ {c : SegalGamma}
        (k : (baseChain (p ≫ toSegalNerve) y).obj (Fin.last 1) ⟶ c)
        (_ : ∃ r, k = eqToHom r),
        SSet.IsEquivalenceEdge_o (Edge.mk' (Φ.val c
          (Canon.RelativeExtension.mk (p ≫ toSegalNerve) (m := op ⦋1⦌) y k) trivial)) ↔
        SSet.IsEquivalenceEdge_o (Edge.mk' (Φ.val _
          (Canon.RelativeExtension.mk (p ≫ toSegalNerve) (m := op ⦋1⦌) e (𝟙 _)) trivial)) := by
      rintro _ rfl c k ⟨r, rfl⟩
      subst r
      exact Iff.rfl
    exact key ((congrArg (fun k => X.map (Quiver.Hom.op k) e)
      (show Canon.RelativeNerve.initialSegment (1 : Fin 2) = 𝟙 ⦋1⦌ from
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))).trans (X.map_id_apply _ e)) _ ⟨_, rfl⟩
  · have hb : (H.app _ (X.σ 0 v, stdSimplex.objMk₁ 1)).base =
        (g.app _ (X.σ 0 v)).base :=
      congrArg (fun k : X ⊗ Δ[1] ⟶ NFin.{u} => k.app (op ⦋1⦌) (X.σ 0 v, stdSimplex.objMk₁ 1)) hH
    show (H.app _ _).base ⋙ FinPtd.toSegal = _
    rw [hb, SSet.σ_naturality_apply g 0 v]
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg FinPtd.toSegal.map ((g.app _ v).base.map_id 0)).trans
      (FinPtd.toSegal.map_id _)

/-- A map to the elements which is equivalent to the map of a section sends to coCartesian edges
the edges that the section inverts. -/
theorem isCoCartesianEdge_of_isEquivalenceEdge_val (hq : IsSymmetricMonoidal q)
    {Φ : PartialSection (p ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ straighten q) fun {_} _ ↦ True}
    {g : X ⟶ elements q}
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (Φ.toMap ≫ (segalReindexIso (straighten q)).hom))
    (e : X _⦋1⦌)
    (he : ∀ (c : SegalGamma) (h : (baseChain (p ≫ toSegalNerve) e).obj (Fin.last 1) ⟶ c),
      SSet.IsEquivalenceEdge_o (Edge.mk' (Φ.val c
        (Canon.RelativeExtension.mk (p ≫ toSegalNerve) (m := op ⦋1⦌) e h) trivial))) :
    IsCoCartesianEdge q ((g ≫ elementsToTotal q).app _ e) :=
  (isCoCartesianEdge_iff_isEquivalenceEdge_val hq hg e).2 (he _ (𝟙 _))

/-- A section whose map is equivalent to a map to the elements inverts, over every object, the
edges which that map sends to coCartesian edges. -/
theorem isEquivalenceEdge_val_of_isCoCartesianEdge (hq : IsSymmetricMonoidal q)
    {Φ : PartialSection (p ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ straighten q) fun {_} _ ↦ True}
    {g : X ⟶ elements q}
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (Φ.toMap ≫ (segalReindexIso (straighten q)).hom))
    {e : X _⦋1⦌} (he : IsCoCartesianEdge q ((g ≫ elementsToTotal q).app _ e)) {c : SegalGamma}
    (h : (baseChain (p ≫ toSegalNerve) e).obj (Fin.last 1) ⟶ c) :
    SSet.IsEquivalenceEdge_o (Edge.mk' (Φ.val c
      (Canon.RelativeExtension.mk (p ≫ toSegalNerve) (m := op ⦋1⦌) e h) trivial)) := by
  refine SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
    (SSet.isEquivalenceEdge_mk'_app ((isCoCartesianEdge_iff_isEquivalenceEdge_val hq hg e).1 he)
      ((FinPtd.ofSegal.{u} ⋙ straighten q).map h))
  exact (Φ.val_push h _ trivial).symm.trans (Φ.val_congr
    ((Canon.RelativeExtension.overMap_mk h e (𝟙 _)).trans
      (congrArg (Canon.RelativeExtension.mk (p ≫ toSegalNerve) (m := op ⦋1⦌) e)
        (Category.id_comp h))) _ trivial)

end InfinityCat.Rectification
