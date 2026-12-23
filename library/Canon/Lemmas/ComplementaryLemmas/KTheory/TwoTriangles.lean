/-
Loops made of two triangles with the same boundary.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Canon.Lemmas.HomotopyGroup.SphereSelfMap
import Canon.Lemmas.SSet.CocycleLoop

/-!
# Loops made of two triangles

Two triangles of a simplicial set with the same middle edge, whose other edges are constant at a
vertex, fit together to a square whose boundary is constant.  A cocycle that vanishes on one of the
triangles and not on the other shows that the class of this square in the second homotopy group is
not trivial.

## Main results

All names are in `ComplementaryLemmas.TwoTriangles`.

* `IsPair x b c`: the pairs of triangles considered; `loop`: the square; `loopClass`: its class.
* `piMap_loopClass`: maps of simplicial sets keep the classes of these squares.
* `loopClass_eq_sphereClass`: if the second triangle is constant, the square is the class of the
  first.
* `loopClass_ne_one`: the criterion with cocycles.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SimplexCube DeltaGeneratedQuillen SSet
open scoped unitInterval Topology Topology.Homotopy

namespace ComplementaryLemmas.TwoTriangles

/-- The square folded along its diagonal to a triangle. -/
def fold : C(I^(Fin 2), stdSimplex ℝ (Fin 3)) where
  toFun c := ⟨![1 - max (c 0 : ℝ) (c 1), max (c 0 : ℝ) (c 1) - min (c 0 : ℝ) (c 1),
    min (c 0 : ℝ) (c 1)], fun i => by
      fin_cases i
      · exact sub_nonneg.2 (max_le (c 0).2.2 (c 1).2.2)
      · exact sub_nonneg.2 min_le_max
      · exact le_min (c 0).2.1 (c 1).2.1, by
      rw [Fin.sum_univ_three]
      simp⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · change Continuous fun c : I^(Fin 2) => 1 - max (c 0 : ℝ) (c 1)
      fun_prop
    · change Continuous fun c : I^(Fin 2) => max (c 0 : ℝ) (c 1) - min (c 0 : ℝ) (c 1)
      fun_prop
    · change Continuous fun c : I^(Fin 2) => min (c 0 : ℝ) (c 1)
      fun_prop

variable {X Y : SSet.{u}}

/-- Two triangles with the same middle edge, whose other edges are constant. -/
structure IsPair (x : SSet.toTop.obj X) (b c : X _⦋2⦌) : Prop where
  /-- The outer edges of the first triangle are constant. -/
  left (t : stdSimplex ℝ (Fin 3)) : t 0 = 0 ∨ t 2 = 0 → simplexMap b t = x
  /-- The outer edges of the second triangle are constant. -/
  right (t : stdSimplex ℝ (Fin 3)) : t 0 = 0 ∨ t 2 = 0 → simplexMap c t = x
  /-- The middle edges agree. -/
  middle (t : stdSimplex ℝ (Fin 3)) : t 1 = 0 → simplexMap b t = simplexMap c t

/-- Pairs of triangles from their faces. -/
theorem IsPair.of_faces {v : X _⦋0⦌} {b c : X _⦋2⦌} (hb : X.δ 0 b = constSimplex v 1)
    (hb' : X.δ 2 b = constSimplex v 1) (hc : X.δ 0 c = constSimplex v 1)
    (hc' : X.δ 2 c = constSimplex v 1) (h : X.δ 1 b = X.δ 1 c) :
    IsPair (realizationPoint v) b c where
  left _ ht := ht.elim (simplexMap_eq_realizationPoint hb) (simplexMap_eq_realizationPoint hb')
  right _ ht := ht.elim (simplexMap_eq_realizationPoint hc) (simplexMap_eq_realizationPoint hc')
  middle t ht := by
    obtain ⟨s, rfl⟩ := exists_map_succAbove_eq 1 t ht
    rw [simplexMap_succAbove, simplexMap_succAbove, h]

variable {x : SSet.toTop.obj X} {b c : X _⦋2⦌}

open Classical in
/-- **The square of two triangles with the same middle edge**. -/
def loop (h : IsPair x b c) : GenLoop (Fin 2) (SSet.toTop.obj X) x :=
  ⟨⟨fun z => if (z 1 : ℝ) ≤ z 0 then simplexMap b (fold z) else simplexMap c (fold z),
    Continuous.if_le ((simplexMap b).continuous.comp fold.continuous)
      ((simplexMap c).continuous.comp fold.continuous) (by fun_prop) (by fun_prop) fun z hz =>
        h.middle _ (by
          change max (z 0 : ℝ) (z 1) - min (z 0 : ℝ) (z 1) = 0
          rw [hz, max_self, min_self, sub_self])⟩, fun z hz => by
    have h0 : fold z 0 = 0 ∨ fold z 2 = 0 := by
      change 1 - max (z 0 : ℝ) (z 1) = 0 ∨ min (z 0 : ℝ) (z 1) = 0
      obtain ⟨i, hi⟩ := hz
      have h00 := (z 0).2.1
      have h01 := (z 0).2.2
      have h10 := (z 1).2.1
      have h11 := (z 1).2.2
      fin_cases i <;> rcases hi with hi | hi
      · refine .inr ?_
        change z 0 = 0 at hi
        rw [hi]
        exact min_eq_left h10
      · refine .inl ?_
        change z 0 = 1 at hi
        rw [hi]
        exact sub_eq_zero.2 (max_eq_left h11).symm
      · refine .inr ?_
        change z 1 = 0 at hi
        rw [hi]
        exact min_eq_right h00
      · refine .inl ?_
        change z 1 = 1 at hi
        rw [hi]
        exact sub_eq_zero.2 (max_eq_right h01).symm
    change (if (z 1 : ℝ) ≤ z 0 then simplexMap b (fold z) else simplexMap c (fold z)) = x
    rw [h.left _ h0, h.right _ h0, ite_self]⟩

/-- The class of the square of two triangles. -/
def loopClass (h : IsPair x b c) : π_ 2 (SSet.toTop.obj X) x :=
  Quotient.mk _ (loop h)

/-- Maps of simplicial sets keep pairs of triangles. -/
theorem IsPair.map (h : IsPair x b c) (g : X ⟶ Y) :
    IsPair (SSet.toTop.map g x) (g.app _ b) (g.app _ c) where
  left t ht := by rw [← toTop_map_simplexMap, h.left t ht]
  right t ht := by rw [← toTop_map_simplexMap, h.right t ht]
  middle t ht := by rw [← toTop_map_simplexMap, ← toTop_map_simplexMap, h.middle t ht]

/-- Maps of simplicial sets keep the classes of the squares of two triangles. -/
theorem piMap_loopClass (h : IsPair x b c) (g : X ⟶ Y) {y : SSet.toTop.obj Y}
    (hy : (SSet.toTop.map g).hom x = y) (h' : IsPair y (g.app _ b) (g.app _ c)) :
    piMap (SSet.toTop.map g).hom hy 2 (loopClass h) = loopClass h' := by
  refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun z => ?_)
  change (SSet.toTop.map g).hom (if (z 1 : ℝ) ≤ z 0 then simplexMap b (fold z)
    else simplexMap c (fold z)) = if (z 1 : ℝ) ≤ z 0 then simplexMap (g.app _ b) (fold z)
      else simplexMap (g.app _ c) (fold z)
  rw [apply_ite (SSet.toTop.map g).hom]
  exact congrArg₂ (fun p q => if (z 1 : ℝ) ≤ z 0 then p else q) (toTop_map_simplexMap g b _)
    (toTop_map_simplexMap g c _)

/-- The square collapsed to a triangle along one of its halves. -/
def collapse : C(I^(Fin 2), stdSimplex ℝ (Fin 3)) where
  toFun z := ⟨![1 - (z 0 : ℝ), max (z 0 : ℝ) (z 1) - z 1, min (z 0 : ℝ) (z 1)], fun i => by
      fin_cases i
      · exact sub_nonneg.2 (z 0).2.2
      · exact sub_nonneg.2 (le_max_right _ _)
      · exact le_min (z 0).2.1 (z 1).2.1, by
      rw [Fin.sum_univ_three]
      change 1 - (z 0 : ℝ) + (max (z 0 : ℝ) (z 1) - z 1) + min (z 0 : ℝ) (z 1) = 1
      linarith [max_add_min (z 0 : ℝ) (z 1)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · change Continuous fun z : I^(Fin 2) => 1 - (z 0 : ℝ)
      fun_prop
    · change Continuous fun z : I^(Fin 2) => max (z 0 : ℝ) (z 1) - z 1
      fun_prop
    · change Continuous fun z : I^(Fin 2) => min (z 0 : ℝ) (z 1)
      fun_prop

/-- The coordinates of the parametrisation of the triangle by the square. -/
theorem cubeSimplex_two (z : I^(Fin 2)) : cubeSimplex 2 z 0 = 1 - (z 0 : ℝ) ∧
    cubeSimplex 2 z 1 = (z 0 : ℝ) * (1 - z 1) ∧ cubeSimplex 2 z 2 = (z 0 : ℝ) * z 1 := by
  refine ⟨rfl, rfl, ?_⟩
  change (z 0 : ℝ) * ((z 1 : ℝ) * stdSimplex.vertex (S := ℝ) (0 : Fin 1) 0) = _
  rw [show stdSimplex.vertex (S := ℝ) (0 : Fin 1) 0 = 1 from
    stdSimplex.eq_one_of_unique _ _, mul_one]

/-- On the boundary of the square the collapse and the parametrisation have a common vanishing
coordinate. -/
theorem exists_collapse_eq_zero {z : I^(Fin 2)} (hz : z ∈ Cube.boundary (Fin 2)) :
    ∃ i, collapse z i = 0 ∧ cubeSimplex 2 z i = 0 := by
  obtain ⟨h0, h1, h2⟩ := cubeSimplex_two z
  obtain ⟨i, hi⟩ := hz
  fin_cases i <;> rcases hi with hi | hi
  · change z 0 = 0 at hi
    refine ⟨2, ?_, by rw [h2, hi]; exact zero_mul _⟩
    change min (z 0 : ℝ) (z 1) = 0
    rw [hi]
    exact min_eq_left (z 1).2.1
  · change z 0 = 1 at hi
    refine ⟨0, ?_, by rw [h0, hi]; exact sub_self _⟩
    change 1 - (z 0 : ℝ) = 0
    rw [hi]
    exact sub_self _
  · change z 1 = 0 at hi
    refine ⟨2, ?_, by rw [h2, hi]; exact mul_zero _⟩
    change min (z 0 : ℝ) (z 1) = 0
    rw [hi]
    exact min_eq_right (z 0).2.1
  · change z 1 = 1 at hi
    refine ⟨1, ?_, by rw [h1, hi]; exact mul_eq_zero_of_right _ (sub_self _)⟩
    change max (z 0 : ℝ) (z 1) - z 1 = 0
    rw [hi]
    exact sub_eq_zero.2 (max_eq_right (z 0).2.2)

/-- **A square whose second triangle is constant is the class of the first triangle**. -/
theorem loopClass_eq_sphereClass {v : X _⦋0⦌} (h : IsPair (realizationPoint v) b c)
    (hb : IsSphere v b) (hc : c = constSimplex v 2) :
    loopClass h = sphereClass ⟨b, hb⟩ := by
  refine Quotient.sound ⟨⟨⟨(simplexMap b).comp (segmentMap.comp ((ContinuousMap.id I).prodMap
    (collapse.prodMk (cubeSimplex 2)))), fun z => ?_, fun z => ?_⟩, fun s z hz => ?_⟩⟩
  · change simplexMap b (segmentMap (0, (collapse z, cubeSimplex 2 z))) =
      if (z 1 : ℝ) ≤ z 0 then simplexMap b (fold z) else simplexMap c (fold z)
    rw [show segmentMap (0, (collapse z, cubeSimplex 2 z)) = collapse z from
      stdSimplex.ext (funext fun i => by rw [segmentMap_apply]; simp)]
    split_ifs with hz
    · refine congrArg _ (stdSimplex.ext (funext fun i => ?_))
      fin_cases i
      · exact congrArg (1 - ·) (max_eq_left hz).symm
      · exact congrArg (max (z 0 : ℝ) (z 1) - ·) (min_eq_right hz).symm
      · rfl
    · rw [hc, simplexMap_constSimplex]
      exact hb.simplexMap_eq ⟨1, sub_eq_zero.2 (max_eq_right (not_le.1 hz).le)⟩
  · change simplexMap b (segmentMap (1, (collapse z, cubeSimplex 2 z))) =
      simplexMap b (cubeSimplex 2 z)
    exact congrArg _ (stdSimplex.ext (funext fun i => by rw [segmentMap_apply]; simp))
  · obtain ⟨i, h1, h2⟩ := exists_collapse_eq_zero hz
    refine (hb.simplexMap_eq ⟨i, ?_⟩).trans ((loop h).2 z hz).symm
    change segmentMap (s, (collapse z, cubeSimplex 2 z)) i = 0
    rw [segmentMap_apply, h1, h2, mul_zero, mul_zero, add_zero]

section Cocycle

variable {A : Type u} [AddCommGroup A]

/-- The simplices of the simplicial set of cocycles that are constant at the zero cocycle. -/
theorem constSimplex_zero (n m : ℕ) :
    constSimplex (X := cocycleSpace A n) (0 : (cocycleSpace A n).obj (op ⦋0⦌)) m =
      (0 : (cocycleSpace A n).obj (op ⦋m⦌)) := rfl

variable {κ : X _⦋2⦌ → A} (hκ : coboundary κ = 0)

include hκ

/-- A cocycle that vanishes on the faces of a simplex sends this simplex to zero. -/
theorem lift_app_eq_zero {k : ℕ} (y : X _⦋k⦌) (h : ∀ θ : ⦋2⦌ ⟶ ⦋k⦌, κ (X.map θ.op y) = 0) :
    (cocycleSpace.lift κ hκ).app _ y = (0 : (cocycleSpace A 2).obj (op ⦋k⦌)) := by
  refine Subtype.ext (funext fun s => ?_)
  obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  change κ ((yonedaEquiv.symm y).app _ (stdSimplex.objEquiv.symm θ)) = 0
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  exact h θ

/-- **A cocycle that vanishes on the second triangle and not on the first shows that the class of
the square is not trivial**. -/
theorem loopClass_ne_one (h : IsPair x b c)
    (hdeg : ∀ (θ : ⦋2⦌ ⟶ ⦋1⦌) (y : X _⦋1⦌), κ (X.map θ.op y) = 0) (hc : κ c = 0) (hb : κ b ≠ 0) :
    loopClass h ≠ 1 := by
  intro h1
  let f : X ⟶ cocycleSpace A 2 := cocycleSpace.lift κ hκ
  let v : (cocycleSpace A 2) _⦋0⦌ := (0 : (cocycleSpace A 2).obj (op ⦋0⦌))
  have hK : KanComplex (cocycleSpace A 2) := cocycleSpace.kanComplex A 2
  have hs : IsSphere v (f.app _ b) := fun i => by
    rw [← δ_naturality_apply]
    exact lift_app_eq_zero hκ _ fun θ => hdeg θ _
  have hfc : f.app _ c = constSimplex v 2 := lift_app_eq_zero hκ _ fun θ => by
    by_cases hθ : Function.Surjective θ
    · have : Epi θ := SimplexCategory.epi_iff_surjective.2 hθ
      rw [SimplexCategory.eq_id_of_epi θ, op_id, Functor.map_id_apply, hc]
    · obtain ⟨i, g, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hθ
      rw [op_comp, Functor.map_comp_apply]
      exact hdeg g _
  have hx : (SSet.toTop.map f).hom x = realizationPoint v := by
    rw [← h.left (stdSimplex.vertex 1) (.inl (by simp))]
    exact (toTop_map_simplexMap f b _).trans (hs.simplexMap_eq ⟨0, by simp⟩)
  have h' : IsPair (realizationPoint v) (f.app _ b) (f.app _ c) := hx ▸ h.map f
  have h2 : sphereClass ⟨f.app _ b, hs⟩ = 1 := by
    rw [← loopClass_eq_sphereClass h' hs hfc, ← piMap_loopClass h f hx h', h1]
    exact (MonoidHom.mk' (piMap _ hx 2) (piMap_mul _ hx 1)).map_one
  obtain ⟨y, hy, hy'⟩ := exists_of_sphereClass_eq_one h2
  have h3 : ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • cocycleSpace.gen ((cocycleSpace A 2).δ j y) = 0 :=
    congrFun cocycleSpace.coboundary_gen y
  rw [Finset.sum_eq_single (Fin.last 3) (fun j _ hj => by
    rw [hy' j hj]
    exact smul_zero _) (fun hj => absurd (Finset.mem_univ _) hj), hy,
    show cocycleSpace.gen (f.app _ b) = κ b from congrFun (cocycleSpace.pullCochain_lift κ hκ) b]
    at h3
  refine hb ?_
  simpa using h3

end Cocycle

end ComplementaryLemmas.TwoTriangles
