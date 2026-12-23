/-
The leg of a colimit cone at a terminal object.
-/
import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.KanExtension.TerminalExtension

/-!
# Colimit cones on categories with a terminal object have coCartesian legs

A cone over a point is a simplex and its rims are the horns at the first vertex, so the arrow of
a colimit cone over a point is coCartesian.  A category with a terminal object reflects onto it,
so the arrow of a colimit cone from that object is coCartesian (the converse of
`InfinityCat.NerveCone.isColimitOver_of_isTerminal`; Lurie, *Higher topos theory*, Example
4.3.1.4).

## Main results

* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_leg`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite Limits
open InfinityCat InfinityCat.NerveCone

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable (K : Type u) [Category.{v} K] (N : ℕ)

/-- The position in the simplex of an object of the join with a point. -/
def joinPosition : Join K (Fin (N + 1)) → Fin (N + 2)
  | .left _ => 0
  | .right l => l.succ

/-- Arrows of the join do not decrease the position. -/
theorem joinPosition_le {a b : Join K (Fin (N + 1))} (g : a ⟶ b) :
    joinPosition K N a ≤ joinPosition K N b := by
  rcases a with a | a <;> rcases b with b | b
  · exact le_rfl
  · exact Fin.zero_le _
  · exact (Join.false_of_right_to_left g).elim
  · exact Fin.succ_le_succ_iff.2 (leOfHom g.down)

/-- The chains of the join as simplices, by the positions of their objects. -/
def joinPositions : nerve (Join K (Fin (N + 1))) ⟶ (Δ[N + 1] : SSet.{max u v}) where
  app m := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k ↦ joinPosition K N ((x : ComposableArrows (Join K (Fin (N + 1))) m.unop.len).obj k),
      fun _ _ h ↦ joinPosition_le K N
        ((x : ComposableArrows (Join K (Fin (N + 1))) m.unop.len).map (homOfLE h))⟩)
  naturality _ _ _ := rfl

/-- The join with a point is a simplex. -/
theorem isIso_joinPositions (t : K) (ht : ∀ k : K, k = t)
    (hhom : ∀ k k' : K, Subsingleton (k ⟶ k')) : IsIso (joinPositions K N) := by
  let J := Join K (Fin (N + 1))
  have : Quiver.IsThin J := fun a b ↦ by
    rcases a with a | a <;> rcases b with b | b
    · exact ⟨fun g g' ↦ ULift.ext _ _ ((hhom a b).elim _ _)⟩
    · exact ⟨fun g g' ↦ Subsingleton.elim (α := PUnit) _ _⟩
    · exact ⟨fun g ↦ (Join.false_of_right_to_left g).elim⟩
    · exact ⟨fun g g' ↦ ULift.down_injective (Subsingleton.elim _ _)⟩
  let obj : Fin (N + 2) → J := Fin.cases (.left t) .right
  have hobj : ∀ a, obj (joinPosition K N a) = a := by
    rintro (a | a)
    · exact congrArg Join.left (ht a).symm
    · rfl
  have hpos : ∀ i, joinPosition K N (obj i) = i := fun i ↦ by induction i using Fin.cases <;> rfl
  have hmor : ∀ i j, i ≤ j → Nonempty (obj i ⟶ obj j) := fun i j hij ↦ by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact ⟨𝟙 _⟩
      | succ j => exact ⟨Join.edge t j⟩
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
      | succ j => exact ⟨(Join.inclRight K _).map (homOfLE (Fin.succ_le_succ_iff.1 hij))⟩
  let top : ComposableArrows J (N + 1) :=
    { obj := obj
      map := fun g ↦ (hmor _ _ (leOfHom g)).some
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  refine ⟨SSet.yonedaEquiv.symm (top : (nerve J) _⦋N + 1⦌), ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine CategoryTheory.Functor.hext
      (fun i ↦ hobj ((x : ComposableArrows J m.unop.len).obj i)) fun i j g ↦ ?_
    exact Subsingleton.helim (congrArg₂ Quiver.Hom (hobj _) (hobj _)) _ _
  · ext m s
    exact stdSimplex.ext _ _ fun i ↦ hpos _

variable {K} {X S : SSet.{max u v}} {p : X ⟶ S}

/-- The arrow of a colimit cone over a point is coCartesian. -/
theorem isCoCartesianEdge_leg_of_point (t : K) (ht : ∀ k : K, k = t)
    (hhom : ∀ k k' : K, Subsingleton (k ⟶ k')) {F : nerve (Join K (Fin 1)) ⟶ X}
    (hF : IsColimitOver p F) :
    IsCoCartesianEdge p (F.app _ (nerve.edgeMk (Join.edge t (0 : Fin 1))).edge) := by
  intro n σ₀ τ hσ he
  let φ := joinPositions K (n + 1)
  have := isIso_joinPositions K (n + 1) t ht hhom
  have := isIso_joinPositions K 0 t ht hhom
  have hrim : ∀ (m : SimplexCategoryᵒᵖ) (x : (nerve (Join K (Fin (n + 2)))).obj m),
      x ∈ (rim K (n + 1)).obj m ↔
        φ.app m x ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{max u v}).Subcomplex).obj m := by
    rintro ⟨⟨d⟩⟩ x
    refine Iff.trans ?_ (mem_horn_iff_notMem_range _ 0).symm
    refine ⟨fun ⟨l, hl⟩ ↦ ⟨l.succ, Fin.succ_ne_zero l, fun ⟨i, hi⟩ ↦ ?_⟩, fun ⟨j, hj, h⟩ ↦ ?_⟩
    · refine hl i ?_
      change joinPosition K (n + 1) ((x : ComposableArrows _ d).obj i) = l.succ at hi
      rcases hx : (x : ComposableArrows _ d).obj i with a | a <;> rw [hx] at hi
      · exact absurd hi.symm (Fin.succ_ne_zero l)
      · exact congrArg Join.right (Fin.succ_injective _ hi)
    · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact ⟨l, fun i e ↦ h ⟨i, congrArg (joinPosition K (n + 1)) e⟩⟩
  let f : (rim K (n + 1) : SSet.{max u v}) ⟶ X :=
    Subcomplex.lift ((rim K (n + 1)).ι ≫ φ)
      (by rintro m _ ⟨x, rfl⟩; exact (hrim m x.1).1 x.2) ≫ σ₀
  have hzero : toRim n ≫ f = F := by
    rw [← cancel_epi (inv (joinPositions K 0))]
    apply SSet.yonedaEquiv.injective
    let edge : (nerve (Join K (Fin 1))) _⦋1⦌ := (nerve.edgeMk (Join.edge t (0 : Fin 1))).edge
    have e : SSet.yonedaEquiv (inv (joinPositions K 0)) = edge := by
      refine ((mono_iff_injective ((joinPositions K 0).app (op ⦋1⦌))).1 inferInstance) ?_
      refine (SSet.yonedaEquiv_comp (inv (joinPositions K 0)) (joinPositions K 0)).symm.trans ?_
      rw [IsIso.inv_hom_id]
      exact stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
    refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    rw [e]
    refine Eq.trans ?_ he
    exact congrArg (σ₀.app (op ⦋1⦌)) (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by
      fin_cases i <;> rfl))
  obtain ⟨G, hG, hGp⟩ := hF n f (φ ≫ τ) (by
    rw [Category.assoc, hσ]
    rfl) hzero
  refine ⟨inv φ ≫ G, ?_, ?_⟩
  · ext m s
    have hs : φ.app m ((inv φ).app m s.1) = s.1 :=
      congrArg (fun g ↦ g.app m s.1) (IsIso.inv_hom_id φ)
    refine (congrArg (fun g ↦ g.app m ⟨_, (hrim m _).2 (hs.symm ▸ s.2)⟩) hG).trans ?_
    exact congrArg (σ₀.app m) (Subtype.ext hs)
  · rw [Category.assoc, hGp, IsIso.inv_hom_id_assoc]

/-- **The arrow of a colimit cone from a terminal object is coCartesian.** -/
theorem isCoCartesianEdge_leg [InnerFibration p] [Quasicategory S] {t : K} (ht : IsTerminal t)
    {F : nerve (Join K (Fin 1)) ⟶ X} (hF : IsColimitOver p F) :
    IsCoCartesianEdge p (F.app _ (nerve.edgeMk (Join.edge t (0 : Fin 1))).edge) := by
  let P : ObjectProperty K := fun k ↦ k = t
  have hP : Reflective.HasReflections P := fun e _ ↦
    ⟨t, ht.from e, ⟨rfl, fun {z} hz g ↦ by
      have e' : t = z := hz.symm
      subst e'
      exact ⟨𝟙 t, ht.hom_ext _ _, fun k _ ↦ ht.hom_ext _ _⟩⟩⟩
  have h := isCoCartesianEdge_leg_of_point (⟨t, rfl⟩ : P.FullSubcategory)
    (fun k ↦ ObjectProperty.FullSubcategory.ext k.2)
    (fun k k' ↦ ⟨fun g g' ↦ ObjectProperty.hom_ext _ (by
      exact (cancel_mono (eqToHom (k'.2 : k'.1 = t))).1 (ht.hom_ext _ _))⟩) (Reflective.isColimitOver_restrict hP hF)
  refine (congrArg (fun z ↦ IsCoCartesianEdge p (F.app _ z)) ?_).mp h
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)

end FieldTheoryResults.DefectTriple

end
