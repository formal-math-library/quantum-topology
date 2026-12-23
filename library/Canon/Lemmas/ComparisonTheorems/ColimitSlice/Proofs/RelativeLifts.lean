import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.Directions.Gluing

/-!
# Equivalences from lifts of simplices up to homotopy relative to the boundary

Let `f : X ⟶ Y` be a map to a quasicategory such that every simplex of `Y` whose boundary comes from
`X` is joined to one that comes from `X` by invertible homotopies that are constant on the boundary.
Then the invertible paths in `Y` that start in `X` form a space over `Y` that is a trivial
fibration, so `X` is a quasicategory and `f` is an equivalence.

## Main definitions and results

* `ComparisonTheorems.ColimitSlice.HasBoundaryLifts`: the condition on `f`.
* `ComparisonTheorems.ColimitSlice.HasBoundaryLifts.isEquivalence`: such a map is an equivalence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet

namespace ComparisonTheorems.ColimitSlice

variable {A B X Y : SSet.{u}}

/-- The edge of maps on `A` given by a homotopy that is constant there. -/
theorem edgeOfMaps_pre_of_constant (i : A ⟶ B) {c m : B ⟶ Y} {g : A ⟶ Y} (K : Homotopy c m)
    (hK : i ▷ Δ[1] ≫ K.h = fst _ _ ≫ g) :
    (K.edgeOfMaps.map ((MonoidalClosed.pre i).app Y)).edge = (Edge.id (homVertex_o g)).edge := by
  rw [← funEdge_fst, funEdge_edge]
  exact (K.edgeOfMaps_pre i).trans (congrArg (fun k ↦ yonedaEquiv (curry k)) hK)

/-- In an inner fibration of quasicategories, the composite of an edge, the inverse of an
equivalence and a further edge lies over the image of the last if the first two lie over degenerate
edges. -/
theorem exists_composite_of_degenerate {P Q : SSet.{u}} {p : P ⟶ Q} [InnerFibration p]
    [Quasicategory P] [Quasicategory Q] {c m g b : P _⦋0⦌} {q : Q _⦋0⦌} (k : Edge c m)
    (hk : IsEquivalenceEdge_o k) (n : Edge g m) (hn : IsEquivalenceEdge_o n) (l : Edge g b)
    (hl : IsEquivalenceEdge_o l) (hkq : (k.map p).edge = (Edge.id q).edge)
    (hnq : (n.map p).edge = (Edge.id q).edge) :
    ∃ r : Edge c b, IsEquivalenceEdge_o r ∧ p.app _ r.edge = p.app _ l.edge := by
  have hg : p.app _ g = q := by rw [← (n.map p).src_eq, hnq, Edge.src_eq]
  have hm : p.app _ m = q := by rw [← (n.map p).tgt_eq, hnq, Edge.tgt_eq]
  have hc : p.app _ c = q := by rw [← (k.map p).src_eq, hkq, Edge.src_eq]
  let d : Edge q (p.app _ b) := (l.map p).ofEq hg rfl
  obtain ⟨e, he, ⟨s⟩⟩ := exists_second_over n hn l (d := d.ofEq hm.symm rfl)
    ((Edge.CompStruct.idComp d).ofEq hnq.symm rfl rfl)
  obtain ⟨r, hr, ⟨s'⟩⟩ := exists_composite_over k e (d := d.ofEq hc.symm rfl)
    ((Edge.CompStruct.idComp d).ofEq hkq.symm he.symm rfl)
  refine ⟨r, ?_, hr⟩
  have he' : IsEquivalenceEdge_o e := isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) s.d₀
    ((Canon.isEquivalenceEdge_triangle_left s.simplex
      (isEquivalenceEdge_of_edge_eq (e := n) s.d₂.symm hn)).2
      (isEquivalenceEdge_of_edge_eq (e := l) s.d₁.symm hl))
  exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) s'.d₁
    ((Canon.isEquivalenceEdge_triangle s'.simplex
      (isEquivalenceEdge_of_edge_eq (e := e) s'.d₀.symm he')).1
      (isEquivalenceEdge_of_edge_eq (e := k) s'.d₂.symm hk))

/-- Two invertible homotopies that are constant on `A` and end at the same map, and an invertible
homotopy that starts where the second does, compose to one that agrees on `A` with the last. -/
theorem exists_concat [Quasicategory Y] (i : A ⟶ B) [Mono i] {c m g b : B ⟶ Y}
    (K : Homotopy c m) (hK : K.IsInvertible) (N : Homotopy g m) (hN : N.IsInvertible)
    (L : Homotopy g b) (hL : L.IsInvertible) {a : A ⟶ Y} (hKi : i ▷ Δ[1] ≫ K.h = fst _ _ ≫ a)
    (hNi : i ▷ Δ[1] ≫ N.h = fst _ _ ≫ a) :
    ∃ P : Homotopy c b, P.IsInvertible ∧ i ▷ Δ[1] ≫ P.h = i ▷ Δ[1] ≫ L.h := by
  obtain ⟨r, hr, hrL⟩ := exists_composite_of_degenerate (p := (MonoidalClosed.pre i).app Y)
    K.edgeOfMaps hK.isEquivalenceEdge_funEdge N.edgeOfMaps hN.isEquivalenceEdge_funEdge
    L.edgeOfMaps hL.isEquivalenceEdge_funEdge (edgeOfMaps_pre_of_constant i K hKi)
    (edgeOfMaps_pre_of_constant i N hNi)
  obtain ⟨P, rfl⟩ := Homotopy.edgeOfMaps_surjective r
  exact ⟨P, Homotopy.isInvertible_of_edgeOfMaps hr,
    Homotopy.h_eq_of_edge_eq (H := P.precomp i) (H' := L.precomp i)
      ((P.edgeOfMaps_pre i).symm.trans (hrL.trans (L.edgeOfMaps_pre i)))⟩

/-- A retract of a quasicategory is a quasicategory. -/
theorem quasicategory_of_retract [Quasicategory Y] (s : X ⟶ Y) (r : Y ⟶ X) (h : s ≫ r = 𝟙 X) :
    Quasicategory X where
  hornFilling' _ _ σ h₀ hn := by
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h₀ hn (σ ≫ s)
    exact ⟨τ ≫ r, by rw [← Category.assoc, ← hτ, Category.assoc, h, Category.comp_id]⟩

/-- Lifts of simplices relative to the boundary, up to invertible homotopies that are constant on
the boundary. -/
def HasBoundaryLifts (f : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n] : SSet.{u}) ⟶ X) (g : Δ[n] ⟶ Y), ∂Δ[n].ι ≫ g = a ≫ f →
    ∃ (z : Δ[n] ⟶ X) (m : Δ[n] ⟶ Y) (K : Homotopy (z ≫ f) m) (N : Homotopy g m),
      K.IsInvertible ∧ N.IsInvertible ∧ ∂Δ[n].ι ≫ z = a ∧
        ∂Δ[n].ι ▷ Δ[1] ≫ K.h = fst _ _ ≫ a ≫ f ∧ ∂Δ[n].ι ▷ Δ[1] ≫ N.h = fst _ _ ≫ a ≫ f

/-- Maps on a cylinder agree if they agree on the prisms over the simplices of the base. -/
theorem cylinder_hom_ext {F G : A ⊗ Δ[1] ⟶ Y} (h : ∀ (m : SimplexCategoryᵒᵖ) (w : A.obj m),
    yonedaEquiv.symm w ▷ Δ[1] ≫ F = yonedaEquiv.symm w ▷ Δ[1] ≫ G) : F = G := by
  ext m ⟨w, t⟩
  have hw : (yonedaEquiv.symm w).app m (yonedaEquiv (𝟙 _)) = w := by
    rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have h' := congrArg (fun k : stdSimplex.obj m.unop ⊗ Δ[1] ⟶ Y ↦
    k.app m (yonedaEquiv (𝟙 _), t)) (h m w)
  rw [← hw]
  exact h'

/-- The ends of the invertible paths of a map with such lifts form a trivial fibration. -/
theorem HasBoundaryLifts.rlp_pathEnd [Quasicategory Y] {f : X ⟶ Y} (hf : HasBoundaryLifts f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pathEnd f) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {w b} sq ↦ ?_⟩
  obtain ⟨H, hH, hw⟩ := exists_homotopy_pathSpace w
  obtain ⟨g, L, hL, hg, hLH⟩ := exists_homotopy_extension ∂Δ[n].ι b
    (Homotopy.ofCylinder (a := w ≫ pathStart f ≫ f) H.h H.h₀ (H.h₁.trans sq.w))
    fun x ↦ isEquivalenceEdge_of_edge_eq (e := H.track x) rfl (hH x)
  obtain ⟨z, m, K, N, hK, hN, hz, hKc, hNc⟩ := hf n (w ≫ pathStart f) g
    (hg.trans (Category.assoc _ _ _).symm)
  obtain ⟨P, hP, hPL⟩ := exists_concat ∂Δ[n].ι K hK N hN L hL hKc hNc
  obtain ⟨l, hl, hlb, hlP⟩ := exists_hom_pathSpace z P hP
  have hPH : ∂Δ[n].ι ▷ Δ[1] ≫ P.h = H.h := hPL.trans hLH
  refine ⟨⟨⟨l, ?_, hlb⟩⟩⟩
  ext m x
  refine PathSimplex.ext ?_ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (show ∂Δ[n].ι ≫ l ≫ pathStart f = w ≫ pathStart f by rw [hl, hz]) m) x
  · refine (hlP m _).trans (Eq.trans ?_ (hw m x))
    rw [← hPH, ← comp_whiskerRight_assoc, yonedaEquiv_symm_comp]
    rfl

/-- A map with such lifts extends invertible homotopies along monomorphisms. -/
theorem HasBoundaryLifts.hasHomotopyLifts [Quasicategory Y] {f : X ⟶ Y}
    (hf : HasBoundaryLifts f) : HasHomotopyLifts f := by
  intro A B i _ a b H hH
  obtain ⟨l, hl, hlb, hlH⟩ := exists_hom_pathSpace a H hH
  have := hf.rlp_pathEnd i (.infer_property i)
  have sq : CommSq l i (pathEnd f) b := ⟨hlb⟩
  obtain ⟨K, hK, hKl⟩ := exists_homotopy_pathSpace sq.lift
  refine ⟨sq.lift ≫ pathStart f, .ofCylinder K.h (K.h₀.trans (Category.assoc _ _ _).symm)
    (K.h₁.trans sq.fac_right), fun x ↦ isEquivalenceEdge_of_edge_eq (e := K.track x) rfl (hK x),
    by rw [sq.fac_left_assoc, hl], cylinder_hom_ext fun m w ↦ ?_⟩
  rw [← hlH, ← comp_whiskerRight_assoc, yonedaEquiv_symm_comp]
  exact (hKl m _).trans (congrArg PathSimplex.path
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m) w))

/-- The source of a map with such lifts to a quasicategory is a quasicategory. -/
theorem HasBoundaryLifts.quasicategory [Quasicategory Y] {f : X ⟶ Y} (hf : HasBoundaryLifts f) :
    Quasicategory X :=
  have := quasicategory_of_rlp hf.rlp_pathEnd
  quasicategory_of_retract (constPath f) (pathStart f) rfl

/-- A map to a quasicategory with such lifts is an equivalence of `∞`-categories. -/
theorem HasBoundaryLifts.isEquivalence [Quasicategory Y] {f : X ⟶ Y} (hf : HasBoundaryLifts f) :
    InfinityCat.IsEquivalence f :=
  have := hf.quasicategory
  (InfinityCat.isEquivalence_iff_isCategoricalEquivalence f).2
    (isCategoricalEquivalence_of_hasHomotopyLifts hf.hasHomotopyLifts)

end ComparisonTheorems.ColimitSlice
