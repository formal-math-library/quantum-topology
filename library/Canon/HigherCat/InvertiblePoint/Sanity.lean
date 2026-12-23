import Canon.HigherCat.InvertiblePoint
import Canon.HigherCat.SegalSpace.Sanity
import Canon.Lemmas.HigherCat.DiscreteDegenerateArrow
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.SegalInverse
import Canon.Lemmas.HigherCat.ConstantSegal

/-!
# Tests for the invertible points of a Segal space

* The class of an identity arrow lies in the essential image of the degeneracy map; for a
  simplicial space with discrete levels a class does so exactly when its edge is degenerate.
* For a simplicial set whose simplicial space with discrete levels is a Segal space, an edge is
  an invertible point exactly when an edge back bounds with it two `2`-simplices whose third
  edges are degenerate. In the nerve of a category the invertible points are the isomorphisms.
* For a Segal space the invertible points are the arrows that are invertible in the homotopy
  category: those with a left and a right inverse, or with a two-sided inverse, among the
  homotopy classes of arrows. So invertibility depends only on the path component of the point
  in `X_1`, identity arrows are invertible, and in a constant Segal space every point is. The
  full subspace of `X_1` on the invertible points is the space of invertible arrows `invSpace`.
-/

namespace HigherCat

namespace InvertiblePointSanity

universe v u

open CategoryTheory Simplicial Opposite

/-! ### The essential image of the degeneracy map -/

/-- The class of the identity arrow of an object lies in the essential image of the degeneracy
map. -/
theorem isDegenerateClass_mk_idPoint (X : SimplicialObject SSet.{u}) (x : (X _⦋0⦌) _⦋0⦌) :
    IsDegenerateClass X (SSet.π₀.mk (mapSpace.idPoint X x)) :=
  ⟨SSet.π₀.mk x, ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
    (hoPullback.fst_app_yonedaEquiv_lift_const ((X.σ 0).app (op ⦋0⦌) x)
      (mapSpace.idPoint_comm X x)).symm)).trans (SSet.mapπ₀_mk _ _).symm⟩

/-- In the simplicial space with discrete levels of a simplicial set `Y`, the class of an edge
lies in the essential image of the degeneracy map exactly when the edge is degenerate. -/
theorem isDegenerateClass_mk_edgePoint_iff (Y : SSet.{u}) {x y : Y _⦋0⦌} (w : Y.Edge x y) :
    IsDegenerateClass (Y ⋙ discrete) (SSet.π₀.mk (edgePoint w)) ↔
      w.edge ∈ Set.range (Y.σ (0 : Fin 1)) :=
  mapπ₀_fst_mk_edgePoint_mem_range_iff Y w

/-- In a simplicial space whose levels are Kan complexes, a class of arrows in the essential
image of the degeneracy map has a right inverse and a left inverse for the composition of
classes. -/
theorem exists_isComposite_idPoint_of_isDegenerateClass (X : SimplicialObject SSet.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) {x y : (X _⦋0⦌) _⦋0⦌}
    (w : SSet.π₀ (mapSpace X x y)) (hw : IsDegenerateClass X w) :
    (∃ g : SSet.π₀ (mapSpace X y x), IsComposite X w g (SSet.π₀.mk (mapSpace.idPoint X x))) ∧
      ∃ k : SSet.π₀ (mapSpace X y x),
        IsComposite X k w (SSet.π₀.mk (mapSpace.idPoint X y)) := by
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective w
  obtain ⟨a, p₁, q₁, hp₀, hp₁, hq₀, hq₁, hφ⟩ :=
    mapSpace.exists_eq_pathPoint X (SSet.yonedaEquiv.symm p)
  have hp : p = SSet.yonedaEquiv (mapSpace.pathPoint X a p₁ q₁ hp₀ hp₁ hq₀ hq₁) := by
    rw [← hφ, Equiv.apply_symm_apply]
  have ha : (hoPullback.fst _ _).app (op ⦋0⦌) p = a := by
    rw [hp]
    refine (SSet.yonedaEquiv_comp (mapSpace.pathPoint X a p₁ q₁ hp₀ hp₁ hq₀ hq₁)
      (hoPullback.fst _ _)).symm.trans ?_
    rw [show mapSpace.pathPoint X a p₁ q₁ hp₀ hp₁ hq₀ hq₁ ≫ hoPullback.fst _ _ = SSet.const a
      from hoPullback.mk_fst _ _ _ _ _]
    exact SSet.yonedaEquiv_const a
  obtain ⟨c, hc⟩ := hw
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  have hc' : SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) z) = SSet.π₀.mk a :=
    (SSet.mapπ₀_mk _ _).symm.trans (hc.trans ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ha)))
  have hinv : IsInvertible X a :=
    (isInvertible_congr_of_π₀_mk_eq hX hc').1 (isInvertible_degenerate X z)
  rw [hp]
  exact (isInvertible_iff_pathPoint X hX a p₁ q₁ hp₀ hp₁ hq₀ hq₁).1 hinv

/-! ### Simplicial spaces with discrete levels -/

/-- When the simplicial space with discrete levels of a simplicial set `Y` is a Segal space, an
edge `e` is an invertible point exactly when some edge `g` back from its target to its source
bounds a `2`-simplex with `e` whose third edge is degenerate, in each of the two orders. -/
theorem isInvertiblePoint_comp_discrete_iff (Y : SSet.{u}) (h : IsSegalSpace (Y ⋙ discrete))
    (e : Y _⦋1⦌) :
    IsInvertiblePoint (Y ⋙ discrete) h e ↔
      ∃ g : Y.Edge (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e)
          (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e),
        (∃ w : Y.Edge (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e)
            (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e),
          Nonempty (SSet.Edge.CompStruct g (edgeOfSimplex Y e) w) ∧
            w.edge ∈ Set.range (Y.σ (0 : Fin 1))) ∧
        ∃ w : Y.Edge (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e)
            (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e),
          Nonempty (SSet.Edge.CompStruct (edgeOfSimplex Y e) g w) ∧
            w.edge ∈ Set.range (Y.σ (0 : Fin 1)) := by
  refine (exists_vertex_hoPullback_arrowEnds_iff Y
    (x := Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e)
    (y := Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e)
    (fun c => (∃ w : SSet.π₀ (hoPullback (arrowEnds Y) (pairPoint _ _)),
        IsComposite (Y ⋙ discrete) c (SSet.π₀.mk (edgePoint (edgeOfSimplex Y e))) w ∧
          IsDegenerateClass (Y ⋙ discrete) w) ∧
      ∃ w : SSet.π₀ (hoPullback (arrowEnds Y) (pairPoint _ _)),
        IsComposite (Y ⋙ discrete) (SSet.π₀.mk (edgePoint (edgeOfSimplex Y e))) c w ∧
          IsDegenerateClass (Y ⋙ discrete) w)).trans (exists_congr fun g => and_congr ?_ ?_)
  · exact (exists_π₀_hoPullback_arrowEnds_iff Y (fun w =>
      IsComposite (Y ⋙ discrete) (SSet.π₀.mk (edgePoint g))
          (SSet.π₀.mk (edgePoint (edgeOfSimplex Y e))) w ∧
        IsDegenerateClass (Y ⋙ discrete) w)).trans (exists_congr fun w => and_congr
      (isComposite_mk_edgePoint_iff Y g (edgeOfSimplex Y e) w)
      (mapπ₀_fst_mk_edgePoint_mem_range_iff Y w))
  · exact (exists_π₀_hoPullback_arrowEnds_iff Y (fun w =>
      IsComposite (Y ⋙ discrete) (SSet.π₀.mk (edgePoint (edgeOfSimplex Y e)))
          (SSet.π₀.mk (edgePoint g)) w ∧
        IsDegenerateClass (Y ⋙ discrete) w)).trans (exists_congr fun w => and_congr
      (isComposite_mk_edgePoint_iff Y (edgeOfSimplex Y e) g w)
      (mapπ₀_fst_mk_edgePoint_mem_range_iff Y w))

/-- In the nerve of a category, seen as a simplicial space with discrete levels, an arrow is an
invertible point exactly when it is an isomorphism of the category. -/
theorem isInvertiblePoint_nerve_iff (C : Type u) [Category.{v} C] {a b : C} (f : a ⟶ b) :
    IsInvertiblePoint (nerve C ⋙ discrete)
      (isSegalSpace_comp_discrete_of_isStrictSegal (nerve C)) (ComposableArrows.mk₁ f) ↔
        IsIso f := by
  refine (isInvertiblePoint_comp_discrete_iff (nerve C)
    (isSegalSpace_comp_discrete_of_isStrictSegal (nerve C)) (ComposableArrows.mk₁ f)).trans ?_
  refine (nerve.edgeMk_surjective (x := b) (y := a)).exists.trans ?_
  refine (exists_congr fun g => and_congr (exists_edge_compStruct_edgeMk_iff g f)
    (exists_edge_compStruct_edgeMk_iff f g)).trans ?_
  constructor
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨g, h₂, h₁⟩
  · intro hf
    exact ⟨inv f, IsIso.inv_hom_id f, IsIso.hom_inv_id f⟩

/-- The identity arrows of the nerve of a category are invertible points. -/
theorem isInvertiblePoint_nerve_id (C : Type u) [Category.{v} C] (a : C) :
    IsInvertiblePoint (nerve C ⋙ discrete)
      (isSegalSpace_comp_discrete_of_isStrictSegal (nerve C)) (ComposableArrows.mk₁ (𝟙 a)) :=
  (isInvertiblePoint_nerve_iff C (𝟙 a)).2 inferInstance

/-- In the nerve of the ordered set `0 < 1`, the arrow from `0` to `1` is not an invertible
point. -/
theorem not_isInvertiblePoint_nerve_fin_two :
    ¬ IsInvertiblePoint (nerve (Fin 2) ⋙ discrete)
      (isSegalSpace_comp_discrete_of_isStrictSegal (nerve (Fin 2)))
      (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
  fun h => absurd (leOfHom (inv (homOfLE (Fin.zero_le (1 : Fin 2)))
    (I := (isInvertiblePoint_nerve_iff (Fin 2) _).1 h))) (by decide)

/-! ### Segal spaces -/

/-- In a Segal space the invertible points are the arrows that are invertible in the homotopy
category: those whose class has a right inverse and a left inverse. -/
theorem isInvertiblePoint_iff_isInvertible (X : SimplicialObject SSet.{u})
    (h : IsSegalSpace X) (α : (X _⦋1⦌) _⦋0⦌) : IsInvertiblePoint X h α ↔ IsInvertible X α := by
  have hE := fun {x y z : (X _⦋0⦌) _⦋0⦌} (u : SSet.π₀ (mapSpace X x y))
    (v : SSet.π₀ (mapSpace X y z)) => (existsUnique_isComposite_of_isSegalSpace X h u v).exists
  have hU := fun {x y z : (X _⦋0⦌) _⦋0⦌} {u : SSet.π₀ (mapSpace X x y)}
    {v : SSet.π₀ (mapSpace X y z)} {p p' : SSet.π₀ (mapSpace X x z)}
    (hp : IsComposite X u v p) (hp' : IsComposite X u v p') =>
    (existsUnique_isComposite_of_isSegalSpace X h u v).unique hp hp'
  have hA := fun {x y z t : (X _⦋0⦌) _⦋0⦌} {u : SSet.π₀ (mapSpace X x y)}
    {v : SSet.π₀ (mapSpace X y z)} {w : SSet.π₀ (mapSpace X z t)}
    {p : SSet.π₀ (mapSpace X x z)} {q : SSet.π₀ (mapSpace X x t)}
    {r : SSet.π₀ (mapSpace X y t)} (hp : IsComposite X u v p) (hq : IsComposite X p w q)
    (hr : IsComposite X v w r) => isComposite_assoc_of_isSegalSpace X h hp hq hr
  constructor
  · rintro ⟨β, ⟨w, hw, dw⟩, ⟨w', hw', dw'⟩⟩
    obtain ⟨-, ⟨k₁, hk₁⟩⟩ := exists_isComposite_idPoint_of_isDegenerateClass X h.1 w dw
    obtain ⟨⟨g₂, hg₂⟩, -⟩ := exists_isComposite_idPoint_of_isDegenerateClass X h.1 w' dw'
    obtain ⟨r, hr⟩ := hE (SSet.π₀.mk β) g₂
    obtain ⟨r', hr'⟩ := hE k₁ (SSet.π₀.mk β)
    obtain ⟨q, hq⟩ := hE r' (SSet.π₀.mk (mapSpace.ofEdge X α))
    refine ⟨⟨r, hA hw' hg₂ hr⟩, ⟨r', ?_⟩⟩
    obtain rfl := hU (hA hr' hq hw) hk₁
    exact hq
  · rintro ⟨⟨g, hg⟩, ⟨k, hk⟩⟩
    obtain rfl := eq_of_isComposite_one_of_isComposite_one
      (C := fun {x y z : (X _⦋0⦌) _⦋0⦌} (u : SSet.π₀ (mapSpace X x y))
        (v : SSet.π₀ (mapSpace X y z)) (w : SSet.π₀ (mapSpace X x z)) => IsComposite X u v w)
      (one := fun x => SSet.π₀.mk (mapSpace.idPoint X x)) hU hA
      (fun u => isComposite_idPoint_left X (h.1 0) u)
      (fun u => isComposite_idPoint_right X (h.1 0) u) hg hk
    obtain ⟨β, rfl⟩ := SSet.π₀.mk_surjective g
    exact ⟨β, ⟨_, hk, isDegenerateClass_mk_idPoint X _⟩, ⟨_, hg, isDegenerateClass_mk_idPoint X _⟩⟩

/-- In a Segal space a point of `X_1` is invertible exactly when its class has a two-sided
inverse: a class `g` of arrows back whose composites with it, in the two orders, are the
classes of the identity arrows. -/
theorem isInvertiblePoint_iff_exists_isComposite (X : SimplicialObject SSet.{u})
    (h : IsSegalSpace X) (α : (X _⦋1⦌) _⦋0⦌) :
    IsInvertiblePoint X h α ↔
      ∃ g : SSet.π₀ (mapSpace X (edgeTarget X α) (edgeSource X α)),
        IsComposite X (SSet.π₀.mk (mapSpace.ofEdge X α)) g
            (SSet.π₀.mk (mapSpace.idPoint X (edgeSource X α))) ∧
          IsComposite X g (SSet.π₀.mk (mapSpace.ofEdge X α))
            (SSet.π₀.mk (mapSpace.idPoint X (edgeTarget X α))) := by
  constructor
  · intro hα
    obtain ⟨⟨g, hg⟩, ⟨k, hk⟩⟩ := (isInvertiblePoint_iff_isInvertible X h α).1 hα
    obtain rfl := eq_of_isComposite_one_of_isComposite_one
      (C := fun {x y z : (X _⦋0⦌) _⦋0⦌} (u : SSet.π₀ (mapSpace X x y))
        (v : SSet.π₀ (mapSpace X y z)) (w : SSet.π₀ (mapSpace X x z)) => IsComposite X u v w)
      (one := fun x => SSet.π₀.mk (mapSpace.idPoint X x))
      (fun {x y z u v p p'} hp hp' =>
        (existsUnique_isComposite_of_isSegalSpace X h u v).unique hp hp')
      (fun hp hq hr => isComposite_assoc_of_isSegalSpace X h hp hq hr)
      (fun u => isComposite_idPoint_left X (h.1 0) u)
      (fun u => isComposite_idPoint_right X (h.1 0) u) hg hk
    exact ⟨g, hg, hk⟩
  · rintro ⟨g, hg, hk⟩
    exact (isInvertiblePoint_iff_isInvertible X h α).2 ⟨⟨g, hg⟩, ⟨g, hk⟩⟩

/-- In a Segal space, whether a point of `X_1` is invertible depends only on its path component
in `X_1`. -/
theorem isInvertiblePoint_iff_of_π₀_mk_eq (X : SimplicialObject SSet.{u}) (h : IsSegalSpace X)
    {a b : (X _⦋1⦌) _⦋0⦌} (hab : SSet.π₀.mk a = SSet.π₀.mk b) :
    IsInvertiblePoint X h a ↔ IsInvertiblePoint X h b :=
  (isInvertiblePoint_iff_isInvertible X h a).trans
    ((isInvertible_congr_of_π₀_mk_eq h.1 hab).trans (isInvertiblePoint_iff_isInvertible X h b).symm)

/-- In a Segal space the identity arrows, the degenerate points of `X_1`, are invertible. -/
theorem isInvertiblePoint_σ_zero (X : SimplicialObject SSet.{u}) (h : IsSegalSpace X)
    (x : (X _⦋0⦌) _⦋0⦌) : IsInvertiblePoint X h ((X.σ 0).app (op ⦋0⦌) x) :=
  (isInvertiblePoint_iff_isInvertible X h _).2 (isInvertible_degenerate X x)

/-- The full subspace of `X_1` on the invertible points of a Segal space `X` is its space of
invertible arrows `invSpace X`: a simplex of `X_1` lies in it exactly when all its vertices
are invertible points. -/
theorem mem_invSpace_iff_forall_isInvertiblePoint (X : SimplicialObject SSet.{u})
    (h : IsSegalSpace X) (n : SimplexCategoryᵒᵖ) (s : (X _⦋1⦌).obj n) :
    s ∈ (invSpace X).obj n ↔ ∀ i : Fin (n.unop.len + 1),
      IsInvertiblePoint X h ((X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ n.unop i).op s) :=
  forall_congr' fun _ => (isInvertiblePoint_iff_isInvertible X h _).symm

/-- In the constant Segal space on a Kan complex every arrow is an identity arrow, and every
point of level `1` is invertible. -/
theorem isInvertiblePoint_const_obj (K : SSet.{u}) [SSet.KanComplex K] (e : K _⦋0⦌) :
    IsInvertiblePoint ((Functor.const SimplexCategoryᵒᵖ).obj K) (isSegalSpace_const K) e :=
  (isInvertiblePoint_iff_isInvertible _ (isSegalSpace_const K) e).2
    (isInvertible_const_obj K e)

end InvertiblePointSanity

end HigherCat
