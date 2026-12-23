import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Homotopic
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.LevelForget
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Slide

/-!
# The diagonal of the families above levels

Sliding at the time one is natural in chains of empty levels and forgets what lies below the
first one.  It gives a map from the diagonal of the families above levels to the families of
members joined to the empty one; it is a weak equivalence when forgetting empty levels is one.

## Main definitions

* `CobordismProgram.Delooping.upperSlide`: the map.

## Main results

* `CobordismProgram.Delooping.isWeakEquivalence_upperSlide`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter
open CobordismProgram.Submanifolds CobordismProgram.Bisimplicial
open Canon (TopologicalSimplex)
open FamilyClass (intervalPoint simplexMap simplexMap_map intervalPoint_simplexMap_const)
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Delooping

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {i : Fin N} {d n : ℕ}
  {P : Type} [TopologicalSpace P] {v : P → Member D} {a : Fin (n + 1) → ℝ}
  {ξ : P → TopologicalSimplex n} {τ : P → I}

/-- Sliding keeps members joined to the empty one. -/
theorem isMember_null_slideMember (hv : (nullClass D i d).IsMember v)
    (he : ∀ k z, EmptyAt (height i) (a k) (v z)) (hξ : Continuous ξ) (hτ : Continuous τ) :
    (nullClass D i d).IsMember fun z => slideMember i a (ξ z) (τ z) (v z) := by
  have h := isMember_slideMember hv.1 he hξ
  refine ⟨FamilyClass.comp _ h (⟨fun z => (z, τ z), continuous_id.prodMk hτ⟩ : C(P, P × I)),
    fun z => IsJoined.trans ?_ (hv.2 z)⟩
  refine IsJoined.symm ⟨fun u => slideMember i a (ξ z) (u * τ z) (v z), FamilyClass.comp _ h
    (⟨fun u => (z, u * τ z), by fun_prop⟩ : C(I, P × I)), ?_, ?_⟩
  · simp only [zero_mul, slideMember_zero]
  · simp only [one_mul]

variable (D i d)

/-- Sliding at the time one on the diagonal of the families above levels. -/
def upperSlide : diag.obj (upperLevels (isCuttable_nullClass D i d)) ⟶ (nullClass D i d).space where
  app L := ↾fun x : Σ _, _ => ⟨fun s => slideMember i x.1 s 1 (x.2.1 s),
    isMember_null_slideMember x.2.2.1 (fun k z => (x.2.2.2 z).2 k) continuous_id continuous_const⟩
  naturality L L' α := by
    ext x
    refine Subtype.ext (funext fun s => ?_)
    have he : EmptyAt (height i) (x.1 (α.unop.toOrderHom 0))
        (x.2.1 (TopologicalSimplex.map α.unop s)) := (x.2.2.2 _).2 _
    exact (slideMember_one (a := fun k => x.1 (α.unop.toOrderHom k)) (s := s)
        (fun _ _ h => x.1.monotone (α.unop.toOrderHom.monotone h)) he).symm.trans
      (slideMember_comp α.unop s)

/-- Cutting families with empty levels at their first level has in each degree a homotopy
inverse. -/
theorem isWeakEquivalence_toUpperLevels (p : SimplexCategoryᵒᵖ) :
    Canon.IsWeakEquivalence ((toUpperLevels (isCuttable_nullClass D i d)).app p) := by
  let g : (upperLevels (isCuttable_nullClass D i d)).obj p ⟶
      (levels (nullClass D i d) (EmptyAt (height i))).obj p :=
    { app := fun L => ↾fun x : Σ _, _ =>
        (⟨x.1, x.2.1, x.2.2.1, fun s => (x.2.2.2 s).2⟩ : Σ _, _)
      naturality := fun _ _ _ => rfl }
  have hfg : g ≫ (toUpperLevels (isCuttable_nullClass D i d)).app p = 𝟙 _ := by
    ext L x
    exact sigmaSpace_ext rfl (funext fun s => cutAbove_of_emptyUpTo (x.2.2.2 s).1)
  let pt : TopologicalSimplex 0 := stdSimplex.vertex 0
  have hw : ∀ (c : ℝ) (y : ℝ), c ≤ y → levelWeight (fun _ : Fin 1 => c) pt y = 0 :=
    fun c y h => Finset.sum_eq_zero fun _ _ => if_neg h.not_gt
  -- what lies below the first level slides away
  let H : (levels (nullClass D i d) (EmptyAt (height i))).obj p ⊗ Δ[1] ⟶
      (levels (nullClass D i d) (EmptyAt (height i))).obj p :=
    { app := fun L => ↾fun z => ⟨z.1.1,
        ⟨fun s => slideMember i (fun _ : Fin 1 => z.1.1 0) pt
            (σ (intervalPoint (simplexMap z.2 s))) (z.1.2.1 s),
          isMember_null_slideMember z.1.2.2.1 (fun _ s => z.1.2.2.2 s 0) continuous_const
            (unitInterval.continuous_symm.comp (intervalPoint.comp (simplexMap z.2)).continuous),
          fun s k e he hk => by
            obtain ⟨x, hx, hlt, rfl⟩ := mem_carrier_slideMember.1 he
            have hk' : slidePoint i (fun _ : Fin 1 => z.1.1 0) pt
              (σ (intervalPoint (simplexMap z.2 s))) x i = z.1.1 k := hk
            rw [slidePoint_self] at hk'
            rcases lt_or_gt_of_ne (z.1.2.2.2 s 0 x hx) with h | h
            · have h' : x i < z.1.1 0 := h
              linarith [slideSpeed_nonneg (mul_nonneg (σ (intervalPoint (simplexMap z.2 s))).2.1
                levelWeight_nonneg) hlt, z.1.1.monotone (Fin.zero_le k)]
            · have h' : z.1.1 0 < x i := h
              rw [hw _ _ h'.le, mul_zero, slideSpeed, zero_div, sub_zero] at hk'
              exact z.1.2.2.2 s k x hx hk'⟩⟩
      naturality := fun L L' α => by
        ext z
        refine sigmaSpace_ext rfl (funext fun s => ?_)
        exact congrArg (slideMember i _ pt · _)
          (congrArg σ (congrArg intervalPoint (simplexMap_map α z.2 s))) }
  refine .of_homotopy_inverse _ g
    { h := H, h₀ := ?_, h₁ := ?_, rel := ?_ } ?_
  · ext L x
    refine sigmaSpace_ext rfl (funext fun s => ?_)
    have hσ : σ (intervalPoint
        (simplexMap (SSet.stdSimplex.const 1 0 L : (Δ[1] : SSet.{0}).obj L) s)) = 1 := by
      simp [intervalPoint_simplexMap_const]
    refine (congrArg (slideMember i _ pt · _) hσ).trans ?_
    refine (slideMember_one (a := fun _ : Fin 1 => x.1 0) (fun _ _ _ => le_rfl)
      (x.2.2.2 s 0)).trans ?_
    funext e
    by_cases he : x.1 0 < e i
    · have hw' := hw (x.1 0) (e i) he.le
      conv_lhs => rw [show e = slidePoint i (fun _ : Fin 1 => x.1 0) pt 1 e by
        simp [slidePoint, hw', slideSpeed]]
      exact slideMember_slidePoint (by simp [hw'])
    · refine Eq.trans (slideMember_eq_none fun y hy hm hye => he ?_)
        (restrict_of_notMem _ (show e ∉ {e | x.1 0 < height i e} from he)).symm
      have hy' : x.1 0 < y i := (carrier_cutAbove.le hm).2
      rw [← hye, slidePoint_self, hw _ _ hy'.le, mul_zero, slideSpeed, zero_div, sub_zero]
      exact hy'
  · ext L x
    refine sigmaSpace_ext rfl (funext fun s => ?_)
    have hσ : σ (intervalPoint
        (simplexMap (SSet.stdSimplex.const 1 1 L : (Δ[1] : SSet.{0}).obj L) s)) = 0 := by
      simp [intervalPoint_simplexMap_const]
    exact (congrArg (slideMember i _ pt · _) hσ).trans slideMember_zero
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · refine { h := CartesianMonoidalCategory.fst _ _, h₀ := ?_, h₁ := ?_, rel := ?_ }
    · exact (SSet.ι₀_fst _).trans hfg.symm
    · exact SSet.ι₁_fst _
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

/-- The map from the diagonal of the families above levels is a weak equivalence when forgetting
empty levels is one. -/
theorem isWeakEquivalence_upperSlide
    (h : Canon.IsWeakEquivalence (forgetLevels (nullClass D i d) (EmptyAt (height i)))) :
    Canon.IsWeakEquivalence (upperSlide D i d) := by
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (f := diag.map (toUpperLevels (isCuttable_nullClass D i d))) ?_).1 ?_
  · exact (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_diag_map _ fun p =>
      (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_toUpperLevels D i d p))
  refine (isWeakEquivalence_iff_of_homotopy (g := forgetLevels _ _) ?_).2 h
  refine
    { h :=
        { app := fun L => ↾fun z => ⟨fun s => slideMember i z.1.1 s
              (σ (intervalPoint (simplexMap z.2 s))) (z.1.2.1 s),
            isMember_null_slideMember z.1.2.2.1 (fun k s => z.1.2.2.2 s k) continuous_id
              (unitInterval.continuous_symm.comp (intervalPoint.comp (simplexMap z.2)).continuous)⟩
          naturality := fun L L' α => by
            ext z
            refine Subtype.ext (funext fun s => ?_)
            exact (slideMember_comp α.unop s).trans (congrArg (slideMember i _ _ · _)
              (congrArg σ (congrArg intervalPoint (simplexMap_map α z.2 s)))) }
      h₀ := ?_, h₁ := ?_, rel := ?_ }
  · ext L x
    refine Subtype.ext (funext fun s => ?_)
    have hσ : σ (intervalPoint
        (simplexMap (SSet.stdSimplex.const 1 0 L : (Δ[1] : SSet.{0}).obj L) s)) = 1 := by
      simp [intervalPoint_simplexMap_const]
    exact (congrArg (slideMember i _ _ · _) hσ).trans
      (slideMember_one x.1.monotone (x.2.2.2 s 0))
  · ext L x
    refine Subtype.ext (funext fun s => ?_)
    have hσ : σ (intervalPoint
        (simplexMap (SSet.stdSimplex.const 1 1 L : (Δ[1] : SSet.{0}).obj L) s)) = 0 := by
      simp [intervalPoint_simplexMap_const]
    exact (congrArg (slideMember i _ _ · _) hσ).trans slideMember_zero
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end CobordismProgram.Delooping
