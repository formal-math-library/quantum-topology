import Canon.InfinityCat.MultilinearTransformation
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Calculation with composites of natural transformations

For maps `K ⊗ Δ[1] ⟶ X` into a simplicial set, `IsCompositeTransformation u v w` says that some
prism has the faces `u`, `v` and `w`.  Such composites restrict, are preserved by maps and form
pairs.  In a quasicategory they exist and are associative.

## Main results

* `ComplementaryLemmas.CoherentMonoidal.isComposite_restrict`, `isComposite_comp`, `isComposite_lift`:
  restriction, postcomposition and pairs.
* `ComplementaryLemmas.CoherentMonoidal.exists_isComposite`: existence.
* `ComplementaryLemmas.CoherentMonoidal.isComposite_assoc`: associativity.
* `ComplementaryLemmas.CoherentMonoidal.isComposite_move_left`, `isComposite_move_right`: transformations
  with an inverse move across a composite.
* `ComplementaryLemmas.CoherentMonoidal.exists_inverse_pentagon`: the inverse of a pentagon.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat

namespace ComplementaryLemmas.CoherentMonoidal

variable {X Y K L : SSet.{u}}

/-- Composites restrict along maps. -/
theorem isComposite_restrict (s : L ⟶ K) {u v w : K ⊗ Δ[1] ⟶ X}
    (h : IsCompositeTransformation u v w) :
    IsCompositeTransformation ((s ▷ Δ[1]) ≫ u) ((s ▷ Δ[1]) ≫ v) ((s ▷ Δ[1]) ≫ w) := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  exact ⟨(s ▷ Δ[2]) ≫ σ, by simp only [whisker_exchange_assoc],
    by simp only [whisker_exchange_assoc], by simp only [whisker_exchange_assoc]⟩

/-- Maps carry composites to composites. -/
theorem isComposite_comp (f : X ⟶ Y) {u v w : K ⊗ Δ[1] ⟶ X}
    (h : IsCompositeTransformation u v w) :
    IsCompositeTransformation (u ≫ f) (v ≫ f) (w ≫ f) := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  exact ⟨σ ≫ f, by simp, by simp, by simp⟩

/-- Pairs of composites are composites. -/
theorem isComposite_lift {u v w : K ⊗ Δ[1] ⟶ X} {u' v' w' : K ⊗ Δ[1] ⟶ Y}
    (h : IsCompositeTransformation u v w) (h' : IsCompositeTransformation u' v' w') :
    IsCompositeTransformation (lift u u') (lift v v') (lift w w') := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  obtain ⟨τ, rfl, rfl, rfl⟩ := h'
  exact ⟨lift σ τ, by simp, by simp, by simp⟩

/-- Faces of the 2-simplex move vertices of the interval. -/
theorem const_δ (i : Fin 3) (j : Fin 2) :
    (SSet.const (stdSimplex.obj₀Equiv.symm j) : K ⟶ Δ[1]) ≫ stdSimplex.δ i =
      SSet.const (stdSimplex.obj₀Equiv.symm (i.succAbove j)) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (stdSimplex.ext _ _ fun _ => rfl))

/-- The ends of a composite. -/
theorem isComposite_ends {u v w : K ⊗ Δ[1] ⟶ X} (h : IsCompositeTransformation u v w) :
    ι₁ ≫ u = ι₀ ≫ v ∧ ι₀ ≫ w = ι₀ ≫ u ∧ ι₁ ≫ w = ι₁ ≫ v := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  simp only [← Category.assoc, ι₀, ι₁, lift_whiskerLeft, const_δ]
  exact ⟨rfl, rfl, rfl⟩

variable [Quasicategory X]

/-- Transformations into a quasicategory that follow each other have a composite. -/
theorem exists_isComposite {u v : K ⊗ Δ[1] ⟶ X} (h : ι₁ ≫ u = ι₀ ≫ v) :
    ∃ w, IsCompositeTransformation u v w := by
  obtain ⟨w, w₀, w₁, hw⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls u rfl h ≫ MapEdge.cls v rfl rfl)
  exact ⟨w, (MapEdge.cls_comp_cls_iff u v w rfl h rfl rfl w₀ w₁).1 hw.symm⟩

/-- Composites of transformations are associative. -/
theorem isComposite_assoc {u v w x y z : K ⊗ Δ[1] ⟶ X} (hx : IsCompositeTransformation u v x)
    (hy : IsCompositeTransformation v w y) :
    IsCompositeTransformation x w z ↔ IsCompositeTransformation u y z := by
  obtain ⟨uv, x₀, x₁⟩ := isComposite_ends hx
  obtain ⟨vw, y₀, y₁⟩ := isComposite_ends hy
  have ex := (MapEdge.cls_comp_cls_iff u v x rfl rfl uv.symm rfl x₀ x₁).2 hx
  have ey := (MapEdge.cls_comp_cls_iff v w y uv.symm rfl vw.symm rfl (y₀.trans uv.symm) y₁).2 hy
  have key (z₀ : ι₀ ≫ z = ι₀ ≫ u) (z₁ : ι₁ ≫ z = ι₁ ≫ w) :
      IsCompositeTransformation x w z ↔ IsCompositeTransformation u y z := by
    refine (MapEdge.cls_comp_cls_iff x w z x₀ x₁ vw.symm rfl z₀ z₁).symm.trans
      (Iff.trans ?_ (MapEdge.cls_comp_cls_iff u y z rfl rfl (y₀.trans uv.symm) y₁ z₀ z₁))
    rw [← ex, ← ey, Category.assoc]
  refine ⟨fun h => (key ?_ ?_).1 h, fun h => (key ?_ ?_).2 h⟩
  · exact (isComposite_ends h).2.1.trans x₀
  · exact (isComposite_ends h).2.2
  · exact (isComposite_ends h).2.1
  · exact (isComposite_ends h).2.2.trans y₁

/-- A constant transformation followed by `u` is `u`. -/
theorem isComposite_fst_left {u : K ⊗ Δ[1] ⟶ X} {f : K ⟶ X} (h : ι₀ ≫ u = f) :
    IsCompositeTransformation (fst K Δ[1] ≫ f) u u := by
  refine (MapEdge.cls_comp_cls_iff _ u u (f := f) (g := f) (by simp) (by simp) h rfl h rfl).1 ?_
  rw [MapEdge.cls_fst, Category.id_comp]

/-- The transformation `u` followed by a constant one is `u`. -/
theorem isComposite_fst_right {u : K ⊗ Δ[1] ⟶ X} {f : K ⟶ X} (h : ι₁ ≫ u = f) :
    IsCompositeTransformation u (fst K Δ[1] ≫ f) u := by
  refine (MapEdge.cls_comp_cls_iff u _ u (g := f) (k := f) rfl h (by simp) (by simp) rfl h).1 ?_
  rw [MapEdge.cls_fst, Category.comp_id]

/-- If `u'` followed by `u` is constant, `u` moves across a composite as `u'`. -/
theorem isComposite_move_left {u u' v w : K ⊗ Δ[1] ⟶ X} {f : K ⟶ X}
    (h : IsCompositeTransformation u' u (fst K Δ[1] ≫ f)) (h' : IsCompositeTransformation u v w) :
    IsCompositeTransformation u' w v :=
  (isComposite_assoc h h').1 (isComposite_fst_left
    ((isComposite_ends h').1.symm.trans ((isComposite_ends h).2.2.symm.trans (by simp))))

/-- If `v` followed by `v'` is constant, `v` moves across a composite as `v'`. -/
theorem isComposite_move_right {u v v' w : K ⊗ Δ[1] ⟶ X} {f : K ⟶ X}
    (h : IsCompositeTransformation v v' (fst K Δ[1] ≫ f)) (h' : IsCompositeTransformation u v w) :
    IsCompositeTransformation w v' u :=
  (isComposite_assoc h' h).2 (isComposite_fst_right
    ((isComposite_ends h').1.trans ((isComposite_ends h).2.1.symm.trans (by simp))))

/-- **Inverting a pentagon**: if `p₁`, `p₂`, `p₃` and `q₁`, `q₂` have the same composite, so have
their inverses in the opposite order. -/
theorem exists_inverse_pentagon {p₁ p₂ p₃ q₁ q₂ u v p₁' p₂' p₃' q₁' q₂' : K ⊗ Δ[1] ⟶ X}
    {f₁ f₂ f₃ g₁ g₂ : K ⟶ X} (hu : IsCompositeTransformation p₁ p₂ u)
    (hv : IsCompositeTransformation u p₃ v) (hq : IsCompositeTransformation q₁ q₂ v)
    (h₁ : IsCompositeTransformation p₁' p₁ (fst K Δ[1] ≫ f₁))
    (h₂ : IsCompositeTransformation p₂' p₂ (fst K Δ[1] ≫ f₂))
    (h₃ : IsCompositeTransformation p₃' p₃ (fst K Δ[1] ≫ f₃))
    (k₁ : IsCompositeTransformation q₁ q₁' (fst K Δ[1] ≫ g₁))
    (k₂ : IsCompositeTransformation q₂ q₂' (fst K Δ[1] ≫ g₂)) :
    ∃ u' v', IsCompositeTransformation p₃' p₂' u' ∧ IsCompositeTransformation u' p₁' v' ∧
      IsCompositeTransformation q₂' q₁' v' := by
  have swap {s s' : K ⊗ Δ[1] ⟶ X} {f : K ⟶ X}
      (h : IsCompositeTransformation s' s (fst K Δ[1] ≫ f)) : ι₁ ≫ s = ι₀ ≫ s' :=
    (isComposite_ends h).2.2.symm.trans (Eq.trans (by simp) (isComposite_ends h).2.1)
  obtain ⟨u', hu'⟩ := exists_isComposite (((isComposite_ends h₃).1.trans
    (isComposite_ends hv).1.symm).trans ((isComposite_ends hu).2.2.trans (swap h₂)))
  obtain ⟨v', hv'⟩ := exists_isComposite (((isComposite_ends hu').2.2.trans
    (isComposite_ends h₂).1).trans ((isComposite_ends hu).1.symm.trans (swap h₁)))
  have a := (isComposite_assoc hv' (isComposite_move_left h₁ hu)).2 (isComposite_move_right h₂ hu')
  exact ⟨u', v', hu', hv', isComposite_move_right k₁ (isComposite_move_left
    ((isComposite_assoc a hv).1 h₃) (isComposite_move_right k₂ hq))⟩

end ComplementaryLemmas.CoherentMonoidal
