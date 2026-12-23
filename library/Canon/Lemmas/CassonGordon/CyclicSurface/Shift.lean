/-
The translations on the cohomology of the triangulated Fermat surface.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.FundamentalClass

/-!
# Translations on the cohomology of the Fermat surface

A translation shifts the numbers on the edges and on the triangles, so it shifts the defects and
keeps the integral.

## Main results

* `Knot.CassonGordon.CyclicSurface.map_translate_classOf`, `map_translate_topClass`.
* `Knot.CassonGordon.CyclicSurface.totalDegree_classOf_cup`: the form on the defects.
-/

open Set Function AlgebraicTopology

noncomputable section

namespace Knot.CassonGordon.CyclicSurface

variable {N : ℕ}

/-- The translation on pairs of numbers of the first two colours. -/
def shift (u w : ZMod N) : ZMod N × ZMod N ≃ ZMod N × ZMod N :=
  (Equiv.addRight u).prodCongr (Equiv.addRight w)

/-- A point lands in a star exactly when it lies in the shifted one. -/
theorem translate_mem_star_iff (u w : ZMod N) (k : Fin 3) (x : ZMod N) (p : CyclicSurface N) :
    translate u w p ∈ star k x ↔ p ∈ star k (x - ![u, w, -u - w] k) :=
  Iff.rfl

/-- Translations keep the sets of the colours. -/
theorem preimage_translate_colourSet (u w : ZMod N) (k : Fin 3) :
    ⇑(translate u w) ⁻¹' colourSet k = colourSet k := by
  ext p
  simp only [colourSet, mem_preimage, mem_iUnion, translate_mem_star_iff]
  exact (Equiv.subRight (![u, w, -u - w] k)).exists_congr_left.trans (by simp)

/-- The value of a pulled back cochain of degree zero. -/
theorem map_translate_vertexAt (u w : ZMod N) (g : singularCochain (CyclicSurface N) ℚ 0)
    (p : CyclicSurface N) :
    singularCochainMap ℚ ℚ 0 (translate u w : C(CyclicSurface N, CyclicSurface N)) g
      (SingularSimplex.vertexAt p) = g (SingularSimplex.vertexAt (translate u w p)) := by
  rw [singularCochainMap_apply]
  exact congrArg g (SingularSimplex.ext_toMap fun z => by
    rw [toMap_singularSimplexMap, SingularSimplex.vertexAt, SingularSimplex.vertexAt,
      SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap]
    rfl)

variable [NeZero N]

/-- **The numbers of a translated class.** -/
theorem HasEdgeData.map_translate {x : singularCohomologyB ℚ (CyclicSurface N) ℚ 1}
    {e : EdgeData N} (h : HasEdgeData x e) (u w : ZMod N) :
    HasEdgeData (singularCohomologyB.map ℚ ℚ 1
        (translate u w : C(CyclicSurface N, CyclicSurface N)) x)
      (fun k a b => e k (a + ![u, w, -u - w] (fstColour k))
        (b + ![u, w, -u - w] (sndColour k))) := by
  obtain ⟨φ, f, rfl, h1, h2⟩ := h
  set T : C(CyclicSurface N, CyclicSurface N) := ↑(translate u w)
  have hT : ∀ k, ⇑T ⁻¹' colourSet k = colourSet (N := N) k := preimage_translate_colourSet u w
  refine ⟨singularCocycleMap ℚ ℚ 1 T φ, fun k => singularCochainMap ℚ ℚ 0 T (f k),
    by rw [singularCohomologyB.map_mk], fun k => ?_, fun k => ?_⟩
  · have := (h1 k).singularCochainMap ℚ T
    rw [hT, map_sub, singularCochainMap_singularCoboundary] at this
    exact this
  · rw [isVanishingOn_zero_iff, edgeSet_eq]
    intro p hp
    obtain ⟨q, hq⟩ := mem_iUnion.1 hp
    have hq' : translate u w p ∈ edgeStar k
        (q.1 + ![u, w, -u - w] (fstColour k), q.2 + ![u, w, -u - w] (sndColour k)) :=
      ⟨(translate_mem_star_iff ..).2 (by rw [add_sub_cancel_right]; exact hq.1),
        (translate_mem_star_iff ..).2 (by rw [add_sub_cancel_right]; exact hq.2)⟩
    have := isVanishingOn_zero_iff.1 (h2 k) _
      (edgeSet_eq (N := N) k ▸ mem_iUnion.2 ⟨_, hq'⟩)
    simp only [Pi.sub_apply, edgeCochain_apply k e hq', edgeCochain_apply k _ hq, T,
      map_translate_vertexAt] at this ⊢
    exact this

variable [Fact (1 < N)]

/-- The defect of the numbers with a centred defect. -/
theorem defect_ofDefect {D : ZMod N × ZMod N → ℚ} (h : ∀ b, ∑ a, D (a, b) = 0) :
    defect (ofDefect D) = D := by
  funext q
  have hq : ∑ m, D (-q.2 - m, q.2) = 0 := by
    rw [← h q.2]
    exact Equiv.sum_comp (Equiv.subLeft (-q.2)) fun y => D (y, q.2)
  have := cumulative_sub_cumulative hq (-q.1 - q.2)
  simp only [defect, ofDefect, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  rw [this]
  congr
  abel

/-- The class depends on the centred function. -/
theorem classOf_centred (D : ZMod N × ZMod N → ℚ) : classOf (centred D) = classOf D := by
  rw [eq_classOf_defect (hasEdgeData_classOf D), defect_ofDefect fun b => (sum_centred D b).2]

omit [Fact (1 < N)] in
/-- Centring commutes with translations. -/
theorem centred_comp_shift (D : ZMod N × ZMod N → ℚ) (u w : ZMod N) :
    centred (D ∘ shift u w) = centred D ∘ shift u w := by
  funext q
  simp only [centred, LinearMap.coe_mk, AddHom.coe_mk, comp_apply]
  rw [Equiv.sum_comp (shift u w) D]
  simp only [shift, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]
  rw [← Equiv.sum_comp (Equiv.addRight w) fun y => D (q.1 + u, y),
    ← Equiv.sum_comp (Equiv.addRight u) fun x => D (x, q.2 + w)]
  rfl

/-- **Translations shift the defects.** -/
theorem map_translate_classOf (u w : ZMod N) (D : ZMod N × ZMod N → ℚ) :
    singularCohomologyB.map ℚ ℚ 1 (translate u w : C(CyclicSurface N, CyclicSurface N))
      (classOf D) = classOf (D ∘ shift u w) := by
  rw [eq_classOf_defect ((hasEdgeData_classOf D).map_translate u w),
    ← classOf_centred (D ∘ shift u w), centred_comp_shift]
  refine congrArg classOf (funext fun q => ?_)
  have hd := congrFun (defect_ofDefect fun b => (sum_centred D b).2) (shift u w q)
  rw [comp_apply, ← hd]
  simp only [defect, LinearMap.coe_mk, AddHom.coe_mk, shift, fstColour, sndColour,
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Equiv.prodCongr_apply, Equiv.coe_addRight, Prod.map_fst, Prod.map_snd]
  ring_nf

/-- **Translations keep the top class.** -/
theorem map_translate_topClass (u w : ZMod N) :
    singularCohomologyB.map ℚ ℚ 2 (translate u w : C(CyclicSurface N, CyclicSurface N))
      topClass = topClass := by
  obtain ⟨τ, hτ⟩ := exists_triangleData (topClass (N := N))
  obtain ⟨φ, f, g, hx, h1, h2, h3⟩ := hτ
  set T : C(CyclicSurface N, CyclicSurface N) := ↑(translate u w)
  have hT : ∀ k, ⇑T ⁻¹' colourSet k = colourSet (N := N) k := preimage_translate_colourSet u w
  have hTe : ∀ k, ⇑T ⁻¹' edgeSet k = edgeSet (N := N) k := fun k => by
    rw [edgeSet, preimage_inter, hT, hT]
  have hdata : HasTriangleData (singularCohomologyB.map ℚ ℚ 2 T topClass)
      (τ ∘ Triangle.translate u w) := by
    refine ⟨singularCocycleMap ℚ ℚ 2 T φ, fun k => singularCochainMap ℚ ℚ 1 T (f k),
      fun k => singularCochainMap ℚ ℚ 0 T (g k), by rw [← hx]; rfl, fun k => ?_, fun k => ?_, ?_⟩
    · have := (h1 k).singularCochainMap ℚ T
      rw [hT, map_sub, singularCochainMap_singularCoboundary] at this
      exact this
    · have := (h2 k).singularCochainMap ℚ T
      rw [hTe, map_sub, map_sub, singularCochainMap_singularCoboundary] at this
      exact this
    · rw [isVanishingOn_zero_iff]
      intro p hp
      obtain ⟨t, ht⟩ := mem_iUnion.1 (tripleSet_eq (N := N) ▸ hp)
      have ht' : translate u w p ∈ triangleStar (Triangle.translate u w t) :=
        mem_iInter₂.2 fun k hk => (translate_mem_star_iff ..).2 (by
          rw [Triangle.vertex_translate, add_sub_cancel_right]
          exact mem_iInter₂.1 ht k hk)
      have := isVanishingOn_zero_iff.1 h3 _ (tripleSet_eq (N := N) ▸ mem_iUnion.2 ⟨_, ht'⟩)
      simp only [Pi.sub_apply, Pi.add_apply, triangleCochain, T, map_translate_vertexAt,
        pieceCochain_apply pairwise_disjoint_triangleStar _ ht',
        pieceCochain_apply pairwise_disjoint_triangleStar _ ht, comp_apply] at this ⊢
      exact this
  rw [eq_totalDegree_smul_topClass (singularCohomologyB.map ℚ ℚ 2 T topClass),
    totalDegree_eq hdata, show signedSum (τ ∘ Triangle.translate u w) = signedSum τ from
      Equiv.sum_comp (Triangle.translate u w) fun t => triangleSign t * τ t,
    ← totalDegree_eq ⟨φ, f, g, hx, h1, h2, h3⟩, totalDegree_topClass, one_smul]

/-- **The cup product in terms of the defects.** -/
theorem totalDegree_classOf_cup (D D' : ZMod N × ZMod N → ℚ) :
    totalDegree (cupProductB (LinearMap.mul ℚ ℚ) (classOf D) (classOf D')) =
      ∑ a, ∑ b, ofDefect (centred D) 0 a b * centred D' (a, b) := by
  rw [totalDegree_cup (hasEdgeData_classOf D) (hasEdgeData_classOf D'),
    defect_ofDefect fun b => (sum_centred D' b).2]

end Knot.CassonGordon.CyclicSurface
