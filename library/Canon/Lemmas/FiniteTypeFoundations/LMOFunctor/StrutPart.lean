import Canon.FiniteTypeFoundations.LMOFunctor.OpenDiagrams
import Canon.FiniteTypeFoundations.JacobiCategory.Parts
import Canon.Jacobi.Symmetrization
import Canon.Jacobi.Stack
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Jacobi.TreeIso

/-!
# The part without trivalent vertices of a diagram on a skeleton

Keeping the diagrams without trivalent vertices and forgetting the order of the legs on each
component gives coloured diagrams made of struts.  This does not see the symmetrisation, so it
computes the struts of `χ⁻¹` of a series on a skeleton.

## Main definitions

* `LMOExamples.strutPart κ`: this map.
-/

noncomputable section

namespace FiniteTypeFoundations.LMOExamples

open Jacobi

variable {S : Type}

open Classical in
/-- The value of a diagram: nothing if it has a trivalent vertex. -/
def strutValue (D : TangleDiagram S) : DiagramSpace ℚ S :=
  if IsEmpty D.V then DiagramSpace.of ℚ D.graph D.site else 0

theorem strutValue_of_isEmpty (D : TangleDiagram S) (h : IsEmpty D.V) :
    strutValue D = DiagramSpace.of ℚ D.graph D.site :=
  if_pos h

theorem strutValue_of_vertex (D : TangleDiagram S) (v : D.V) : strutValue D = 0 :=
  if_neg fun h => h.false v

/-- Two diagrams with vertices together and equal without vertices have the same value. -/
theorem strutValue_eq {D E : TangleDiagram S} (h : IsEmpty D.V ↔ IsEmpty E.V)
    (he : DiagramSpace.of ℚ D.graph D.site = DiagramSpace.of ℚ E.graph E.site) :
    strutValue D = strutValue E := by
  classical
  exact if_congr h he rfl

/-- Only the graph and the sites of the legs matter. -/
theorem strutValue_congr (D : TangleDiagram S) (σ : Equiv.Perm D.L)
    (h : ∀ l, D.site (σ l) = D.site l) : strutValue (D.permLegs σ) = strutValue D := by
  have hs : ∀ l, (D.permLegs σ).site l = D.site l := fun l => by
    refine (D.permLegs σ).site_eq_of_mem ?_
    refine List.mem_map.mpr ⟨σ.symm l, ?_, σ.apply_symm_apply l⟩
    have hl : D.site (σ.symm l) = D.site l :=
      (h (σ.symm l)).symm.trans (congrArg D.site (σ.apply_symm_apply l))
    exact hl ▸ D.mem_legs_site (σ.symm l)
  exact strutValue_eq Iff.rfl (congrArg (DiagramSpace.of ℚ D.graph) (funext hs))

/-- The diagrams without trivalent vertices are kept with the sites of their legs as colours; the
others go to zero. -/
def strutPart (κ : S → SiteKind) : TangleSpace ℚ κ →ₗ[ℚ] DiagramSpace ℚ S :=
  TangleSpace.lift strutValue
    (fun D E ⟨f, g, hG, hl⟩ => by
      refine strutValue_eq f.symm.isEmpty_congr ?_
      rw [hG]
      exact DiagramSpace.of_map D.graph f g D.site E.site (TangleDiagram.site_of_iso g hl))
    (fun D v i j _ => (strutValue_of_vertex (D.swapSlots v i j) v).trans
      (neg_eq_zero.mpr (strutValue_of_vertex D v)).symm)
    (fun D v w hD _ => (strutValue_of_vertex D v).trans
      ((congrArg₂ (· + ·) (strutValue_of_vertex (D.ihxSwap v w 1 hD (by decide)) v)
        (strutValue_of_vertex (D.ihxSwap v w 2 hD (by decide)) v)).trans (add_zero 0)).symm)
    (fun D s l₁ l₂ p q hpq _ hl => by
      classical
      rw [strutValue_of_vertex (D.fuse p q hpq) none]
      refine (sub_eq_zero.mpr (strutValue_congr D _ fun l => ?_).symm).symm
      have hp : D.site p = s := D.site_eq_of_mem (by rw [hl]; simp)
      have hq : D.site q = s := D.site_eq_of_mem (by rw [hl]; simp)
      rcases eq_or_ne l p with rfl | h1
      · rw [Equiv.swap_apply_left, hp, hq]
      · rcases eq_or_ne l q with rfl | h2
        · rw [Equiv.swap_apply_right, hp, hq]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2])
    (fun D s ℓ _ _ => Finset.sum_eq_zero fun v _ => by
      rw [strutValue_of_vertex (D.fuse v.1 ℓ v.2) none, ite_self])

/-- The value on a diagram. -/
theorem strutPart_of (κ : S → SiteKind) (D : TangleDiagram S) :
    strutPart κ (TangleSpace.of ℚ κ D) = strutValue D :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- For legs that are all free it is the projection to the diagrams without trivalent vertices. -/
theorem keep_ofOpenSpace (x : TangleSpace ℚ (fun _ : S => SiteKind.asterisk)) :
    DiagramSpace.keep ℚ DiagramSpace.noVertices_stable (ofOpenSpace S x) =
      strutPart (fun _ : S => SiteKind.asterisk) x := by
  refine LinearMap.congr_fun (f := (DiagramSpace.keep ℚ DiagramSpace.noVertices_stable).comp
    (ofOpenSpace S)) (g := strutPart _) (TangleSpace.hom_ext fun D => ?_) x
  classical
  rw [LinearMap.comp_apply, ofOpenSpace_of, DiagramSpace.keep_of, strutPart_of]
  exact if_congr Iff.rfl rfl rfl

/-- Listing the legs of a site in another order changes nothing. -/
theorem strutValue_setLegs [DecidableEq S] (D : TangleDiagram S) (s : S) (p : List D.L) :
    strutValue (D.setLegs s p) = strutValue D := by
  have hs : ∀ l, (D.setLegs s p).site l = D.site l := fun l => by
    refine (D.setLegs s p).site_eq_of_mem ?_
    show l ∈ Function.update D.legs s (D.reorder s p) (D.site l)
    by_cases h : D.site l = s
    · rw [h, Function.update_self]
      exact (D.reorder_perm s p).mem_iff.mpr (h ▸ D.mem_legs_site l)
    · rw [Function.update_of_ne h]
      exact D.mem_legs_site l
  exact strutValue_eq Iff.rfl (congrArg (DiagramSpace.of ℚ D.graph) (funext hs))

/-- A reordering has the same value. -/
theorem strutValue_of_mem_reorderings [DecidableEq S] {D E : TangleDiagram S} {l : List S}
    (h : E ∈ D.reorderings l) : strutValue E = strutValue D := by
  induction l generalizing E with
  | nil => rw [TangleDiagram.reorderings_nil, List.mem_singleton] at h; rw [h]
  | cons s l ih =>
    rw [TangleDiagram.reorderings_cons, List.mem_flatMap] at h
    obtain ⟨F, hF, hE⟩ := h
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hE
    exact (strutValue_setLegs F s p).trans (ih hF)

/-- **The part without vertices does not see the symmetrisation.** -/
theorem strutPart_symmetrization [DecidableEq S] (l : List S) (κ κ' : S → SiteKind)
    (hl : l.Nodup) (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (x : TangleSpace ℚ κ) :
    strutPart κ' (symmetrization ℚ l κ κ' hl h hκ x) = strutPart κ x := by
  refine LinearMap.congr_fun (f := (strutPart κ').comp (symmetrization ℚ l κ κ' hl h hκ))
    (g := strutPart κ) (TangleSpace.hom_ext fun D => ?_) x
  rw [LinearMap.comp_apply, show symmetrization ℚ l κ κ' hl h hκ (TangleSpace.of ℚ κ D) =
      (l.map fun s => ((D.numLegs s).factorial : ℚ)⁻¹).prod •
        ((D.reorderings l).map (TangleSpace.of ℚ κ')).sum from TangleSpace.lift_of _ _ _ _ _ _ D,
    map_smul, map_list_sum,
    List.map_map, strutPart_of, TangleDiagram.sum_map_reorderings_eq_nsmul D l _ (strutValue D)
      (fun E hE => by rw [Function.comp_apply, strutPart_of, strutValue_of_mem_reorderings hE]),
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  refine (congrArg (· • strutValue D) ?_).trans (one_smul ℚ _)
  clear hl h hκ
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Nat.cast_mul,
      mul_mul_mul_comm, ih, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- A stack of diagrams goes to the product. -/
theorem strutValue_stack (D E : TangleDiagram S) :
    strutValue (D.stack E) = strutValue D * strutValue E := by
  by_cases hD : IsEmpty D.V
  · by_cases hE : IsEmpty E.V
    · rw [strutValue_of_isEmpty _ (inferInstanceAs (IsEmpty (D.V ⊕ E.V))),
        strutValue_of_isEmpty D hD, strutValue_of_isEmpty E hE, DiagramSpace.of_mul_of]
      refine congrArg (DiagramSpace.of ℚ (D.graph.sum E.graph)) (funext fun l => ?_)
      rcases l with l | l
      · exact (D.stack E).site_eq_of_mem
          (List.mem_append.mpr (Or.inl (List.mem_map_of_mem (D.mem_legs_site l))))
      · exact (D.stack E).site_eq_of_mem
          (List.mem_append.mpr (Or.inr (List.mem_map_of_mem (E.mem_legs_site l))))
    · rw [not_isEmpty_iff] at hE
      obtain ⟨v⟩ := hE
      rw [strutValue_of_vertex (D.stack E) (Sum.inr v), strutValue_of_vertex E v, mul_zero]
  · rw [not_isEmpty_iff] at hD
    obtain ⟨v⟩ := hD
    rw [strutValue_of_vertex (D.stack E) (Sum.inl v), strutValue_of_vertex D v, zero_mul]

/-- Stacking becomes the product. -/
theorem strutPart_stack (κ : S → SiteKind)
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk) (x y : TangleSpace ℚ κ) :
    strutPart κ (TangleSpace.stack ℚ κ hκ x y) = strutPart κ x * strutPart κ y := by
  refine LinearMap.congr_fun (LinearMap.congr_fun
    (f := (TangleSpace.stack ℚ κ hκ).compr₂ (strutPart κ))
    (g := (LinearMap.mul ℚ (DiagramSpace ℚ S)).compl₁₂ (strutPart κ) (strutPart κ))
    (TangleSpace.hom_ext fun D => TangleSpace.hom_ext fun E => ?_) x) y
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    TangleSpace.stack_of_of, strutPart_of, strutPart_of, strutPart_of, strutValue_stack]

/-- A disjoint union has no vertices exactly when both parts have none. -/
theorem keep_mul (x y : DiagramSpace ℚ S) :
    DiagramSpace.keep ℚ DiagramSpace.noVertices_stable (x * y) =
      DiagramSpace.keep ℚ DiagramSpace.noVertices_stable x *
        DiagramSpace.keep ℚ DiagramSpace.noVertices_stable y := by
  classical
  refine LinearMap.congr_fun (LinearMap.congr_fun
    (f := (DiagramSpace.mulHom ℚ S).compr₂ (DiagramSpace.keep ℚ DiagramSpace.noVertices_stable))
    (g := (DiagramSpace.mulHom ℚ S).compl₁₂ (DiagramSpace.keep ℚ DiagramSpace.noVertices_stable)
      (DiagramSpace.keep ℚ DiagramSpace.noVertices_stable))
    (DiagramSpace.hom_ext fun n L _ _ G col => DiagramSpace.hom_ext fun m M _ _ H col' => ?_) x) y
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, DiagramSpace.mulHom_of_of,
    DiagramSpace.keep_of, DiagramSpace.keep_of, DiagramSpace.keep_of]
  by_cases hn : IsEmpty (Fin n)
  · by_cases hm : IsEmpty (Fin m)
    · rw [if_pos hn, if_pos hm, if_pos (inferInstanceAs (IsEmpty (Fin n ⊕ Fin m))),
        DiagramSpace.mulHom_of_of]
    · rw [if_neg hm, map_zero, if_neg fun h => hm ⟨fun v => h.false (Sum.inr v)⟩]
  · rw [if_neg hn, map_zero, LinearMap.zero_apply,
      if_neg fun h => hn ⟨fun v => h.false (Sum.inl v)⟩]

/-- A change of colours keeps the vertices. -/
theorem keep_recolour {S' : Type} (u : S → S') (x : DiagramSpace ℚ S) :
    DiagramSpace.keep ℚ DiagramSpace.noVertices_stable (DiagramSpace.recolour ℚ u x) =
      DiagramSpace.recolour ℚ u (DiagramSpace.keep ℚ DiagramSpace.noVertices_stable x) := by
  classical
  refine LinearMap.congr_fun
    (f := (DiagramSpace.keep ℚ DiagramSpace.noVertices_stable).comp
      (DiagramSpace.recolour ℚ u).toLinearMap)
    (g := (DiagramSpace.recolour ℚ u).toLinearMap.comp
      (DiagramSpace.keep ℚ DiagramSpace.noVertices_stable))
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, DiagramSpace.recolour_of, DiagramSpace.keep_of,
    DiagramSpace.keep_of, apply_ite (DiagramSpace.recolour ℚ u), map_zero,
    DiagramSpace.recolour_of]

/-- The struts of a product are the product of the struts. -/
theorem sPart_mul (x y : JacobiSeries ℚ S) :
    JacobiSeries.sPart ℚ S (x * y) = JacobiSeries.sPart ℚ S x * JacobiSeries.sPart ℚ S y := by
  refine GradedCompletion.ext fun d => ?_
  simp only [JacobiSeries.sPart, GradedCompletion.component_mapL, GradedCompletion.component_mul,
    map_sum, keep_mul]

/-- A change of colours commutes with taking the struts. -/
theorem sPart_recolour {S' : Type} (u : S → S') (x : JacobiSeries ℚ S) :
    JacobiSeries.sPart ℚ S' (JacobiSeries.recolour ℚ u x) =
      JacobiSeries.recolour ℚ u (JacobiSeries.sPart ℚ S x) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [JacobiSeries.sPart, JacobiSeries.recolour, GradedCompletion.component_mapL,
    GradedCompletion.component_map, keep_recolour]

/-- The struts of a series of open diagrams. -/
theorem component_sPart_ofOpenSeries
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : S => SiteKind.asterisk)))
    (d : ℕ) :
    GradedCompletion.component _ d (JacobiSeries.sPart ℚ S (ofOpenSeries S G)) =
      strutPart (fun _ : S => SiteKind.asterisk) (G.1 d) := by
  rw [JacobiSeries.sPart, GradedCompletion.component_mapL, component_ofOpenSeries, keep_ofOpenSpace]

end FiniteTypeFoundations.LMOExamples

end
