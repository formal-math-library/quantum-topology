import Canon.InfinityCat.CompositeAlgebra.OperadicExtension
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ConePushforward
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.FurtherNotions.GluedExcision.Comparison

/-!
# Colimits of single objects

In an ∞-category a cocone on a single object is a morphism, and it is a colimit exactly when it is
invertible.  Let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be a coCartesian fibration.  The active morphisms of `C` whose
pushforward to the fibre over the corolla is invertible are, among those to objects over the
corolla, the `p`-coCartesian ones.

## Main results

* `ComparisonTheorems.CompositeAlgebra.isColimitCocone_point_iff`
* `ComparisonTheorems.CompositeAlgebra.IsUnderlyingPushforward.isCoCartesianEdge_map_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {C K L X Y : SSet.{u}}

/-- The morphism of a cocone on a single object. -/
noncomputable abbrev pointEdge (h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) : X _⦋1⦌ :=
  component h (stdSimplex.obj₀Equiv.symm 0)

/-- A morphism, as a cocone on its source, is a colimit exactly when it is invertible. -/
theorem isColimitCocone_constEdge_iff [Quasicategory X] {x y : X _⦋0⦌} (e : Edge x y) :
    IsColimitCocone (constEdge Δ[0] e) y ↔ IsInvertibleEdge e := by
  refine FurtherNotions.GluedExcision.isColimitCocone_iff_isInvertibleEdge
    (isColimitCocone_const_stdSimplex_zero x) (by rw [ι₀_constEdge, comp_const]) (ι₁_constEdge e)
    ⟨snd _ _ ≫ SSet.yonedaEquiv.symm (X.σ 0 e.edge), ?_, ?_, ?_⟩
  all_goals rw [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
  · refine (congrArg (fun z => snd _ _ ≫ SSet.yonedaEquiv.symm z)
      ((δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) e.edge).trans
        (congrArg (X.σ 0) e.src_eq))).trans ?_
    exact (congrArg (snd _ _ ≫ ·) ((Equiv.symm_apply_eq _).2 (yonedaEquiv_const_one x).symm)).trans
      (comp_const _ _)
  · exact congrArg (fun z => snd _ _ ≫ SSet.yonedaEquiv.symm z)
      (δ_comp_σ_self_apply (0 : Fin 2) e.edge)
  · exact congrArg (fun z => snd _ _ ≫ SSet.yonedaEquiv.symm z)
      (δ_comp_σ_succ_apply (0 : Fin 2) e.edge)

/-- A cocone on a single object is given by its morphism. -/
theorem eq_constEdge (h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    h = constEdge Δ[0] (Edge.mk' (pointEdge h)) := by
  have key : snd _ _ ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
      𝟙 ((Δ[0] : SSet.{u}) ⊗ Δ[1]) :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  exact (Category.id_comp h).symm.trans ((congrArg (· ≫ h) key.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) (Equiv.symm_apply_apply _ _).symm)))

/-- A cocone on a single object is a colimit exactly when its morphism is invertible. -/
theorem isColimitCocone_point_iff [Quasicategory X] {h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X} {y : X _⦋0⦌}
    (hy : ι₁ ≫ h = const y) : IsColimitCocone h y ↔ IsInvertibleEdge (Edge.mk' (pointEdge h)) := by
  obtain rfl : y = X.δ 0 (pointEdge h) := by
    refine ((δ_zero_component h _).trans ?_).symm
    rw [hy, InfinityCat.const_app_vertex]
  have key := isColimitCocone_constEdge_iff (Edge.mk' (pointEdge h))
  rwa [← eq_constEdge] at key

/-- All functors preserve colimits of single objects. -/
theorem preservesColimitsOfShape_point [Quasicategory X] [Quasicategory Y] (T : X ⟶ Y) :
    PreservesColimitsOfShape Δ[0] T := fun h x hx => by
  have hy : ι₁ ≫ h ≫ T = const (T.app _ x) := by rw [← Category.assoc, hx.1, const_comp]
  exact (isColimitCocone_point_iff hy).2 (isInvertibleEdge_of_edge_eq (component_comp _ _ _).symm
    (((isColimitCocone_point_iff hx.1).1 hx).map T))

/-- The start of a homotopy with coCartesian components carries an edge to a coCartesian edge if the
end does and the component at the end of the edge lies over a degenerate edge. -/
theorem isCoCartesianEdge_map_start {q : X ⟶ Y} [Quasicategory Y] (hq : InnerFibration q)
    {h : K ⊗ Δ[1] ⟶ X} (hh : ∀ k, IsCoCartesianEdge q (component h k)) {x y : K _⦋0⦌} (e : Edge x y)
    (he : IsCoCartesianEdge q (e.map (ι₁ ≫ h)).edge) {s : Y _⦋0⦌}
    (hs : q.app _ (component h y) = Y.σ 0 s) : IsCoCartesianEdge q (e.map (ι₀ ≫ h)).edge := by
  have hc : ∀ k, (homotopyEdge h k).edge = component h k := fun k => (component_eq_app_σ h k).symm
  let U := homotopyUpper h e
  let L := homotopyLower h e
  have hL := IsCoCartesianEdge.long_of_triangle hq L.simplex (by rw [L.d₂, hc]; exact hh x)
    (by rw [L.d₀]; exact he)
  have hU := Straightening.isCoCartesianEdge_first_of_quasicategory hq U.simplex (s := s)
    (by rw [U.d₀, hc]; exact hs) (by rw [U.d₀, hc]; exact hh y) (by rw [U.d₁, ← L.d₁]; exact hL)
  rwa [U.d₂] at hU

/-- A morphism to an object over the corolla is coCartesian exactly when its pushforward to the
fibre over the corolla is invertible. -/
theorem IsUnderlyingPushforward.isCoCartesianEdge_map_iff {p : C ⟶ NDelta.{u} n}
    (hp : InnerFibration p) {F : L ⟶ C} {E : L ⟶ (deltaUnderlying n p : SSet.{u})}
    (h : IsUnderlyingPushforward p F E) {x y : L _⦋0⦌} (e : Edge x y)
    (hy : p.app _ (F.app _ y) = NDelta.corolla n) :
    IsCoCartesianEdge p (e.map F).edge ↔ IsInvertibleEdge (e.map E) := by
  have := hp
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  have : Quasicategory (deltaUnderlying n p : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨G, hG, rfl, h₁⟩ := h
  refine ⟨fun h => ?_, fun h => isCoCartesianEdge_map_start hp (fun k => (hG k).1) e ?_
    (s := NDelta.corolla n) (activeEdge_ext (hG _).2 (isActiveEdge_σ _) ?_ ?_ ?_)⟩
  · obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (e.map E) (by
      have := isCoCartesianEdge_app_end hp G e.edge h fun k => (hG k).1
      rwa [h₁] at this)
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · rw [h₁]
    obtain ⟨I⟩ := (h.map (deltaUnderlying n p).ι).nonempty_invStruct
    exact isCoCartesianEdge_of_isInvertibleEdge hp _ ⟨I.ofEq rfl⟩
  · rw [← δ_naturality_apply]
    exact (congrArg (p.app _) (δ_one_component G _)).trans
      (hy.trans (δ_comp_σ_succ_apply (0 : Fin 1) _).symm)
  · rw [← δ_naturality_apply]
    refine (congrArg (p.app _) ((δ_zero_component G _).trans ?_)).trans
      ((vertex_mem_fibre_iff p _ _).1 (E.app _ y).2)
    rw [h₁]
    rfl
  · exact δ_comp_σ_self_apply (0 : Fin 1) _

end ComparisonTheorems.CompositeAlgebra
