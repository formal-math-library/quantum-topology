/-
The sum along the side of a handlebody and a product depends on the order.
-/
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumHandlebody
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorUnique
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Windings
import Canon.Lemmas.FiniteTypeFoundations.Examples.CapCobordism
import Canon.Lemmas.FiniteTypeFoundations.IdentityCobordism

/-!
# The order of the factors of a sum matters

In the sum of the product over `F₁` and the handlebody `V₁` the meridian of the first handle of
the top lives on, as the sum retracts onto `F₁`; in `V₁` it dies.  So it dies when the handlebody
is on the left.

## Main results

* `FiniteTypeFoundations.top_meridianClass_ne_zero_of_isTensor`.
* `FiniteTypeFoundations.exists_capCobordism_top_meridianClass_eq_zero`.
* `FiniteTypeFoundations.Cobordism.IsTensor.top_meridianClass_eq_zero`.
-/

open CategoryTheory AlgebraicTopology Set SingularHomology

noncomputable section

namespace FiniteTypeFoundations

/-- The handlebody is a cobordism from `F_g` to the disc at whose top the meridians die. -/
theorem exists_capCobordism_top_meridianClass_eq_zero (g : ℕ) :
    ∃ (M : Cobordism g 0) (e : M.carrier ≃ₜ standardHandlebody g),
      (∀ p, (e (M.param p) : Space) = p - vertical) ∧
        ∀ a : Fin g, integralH1.map M.top (meridianClass a) = 0 := by
  obtain ⟨M, e, he⟩ := exists_capCobordism g
  refine ⟨M, e, he, fun a => ?_⟩
  have hc : M.top = (⟨e.symm, e.symm.continuous⟩ :
      C(standardHandlebody g, M.carrier)).comp (handlebodyInclusion g) :=
    ContinuousMap.ext fun x => e.injective (by
      refine Subtype.ext ((he _).trans ?_)
      show (x : Space) + vertical - vertical = (e (e.symm (handlebodyInclusion g x)) : Space)
      rw [e.apply_symm_apply, add_sub_cancel_right]
      rfl)
  rw [hc]
  exact (integralH1.map_comp_apply _ _ _).trans
    ((congrArg _ (firstHomologyMap_handlebodyInclusion_meridianClass a)).trans (map_zero _))

/-- What vanishes at the top of a cobordism vanishes at the top of an equivalent one. -/
theorem Cobordism.Equivalent.map_top_eq_zero {g f : ℕ} {M N : Cobordism g f}
    (h : Cobordism.Equivalent M N) {x : integralH1 (standardSurface g)}
    (hx : integralH1.map M.top x = 0) : integralH1.map N.top x = 0 := by
  obtain ⟨F, hF, -⟩ := h
  rw [show N.top = (⟨F, F.continuous⟩ : C(M.carrier, N.carrier)).comp M.top from
    ContinuousMap.ext fun p => (hF (modelTop g f p)).symm]
  exact (integralH1.map_comp_apply _ _ _).trans ((congrArg _ hx).trans (map_zero _))

/-- A meridian that dies at the top of the left factor dies at the top of the sum. -/
theorem Cobordism.IsTensor.top_meridianClass_eq_zero {g f h k : ℕ} {M : Cobordism g f}
    {N : Cobordism h k} {P : Cobordism (g + h) (f + k)} (hP : Cobordism.IsTensor M N P)
    {a : Fin g} (ha : integralH1.map M.top (meridianClass a) = 0) :
    integralH1.map P.top (meridianClass (a.castAdd h)) = 0 := by
  obtain ⟨i, j, hi, -, -, -, t1, -, -, -, -, -⟩ := hP
  have h0 : integralH1.map (sumLeft g h) (meridianClass a) = meridianClass (a.castAdd h) :=
    map_loopHomology (sumLeft g h) _ _ _ _ _ _ fun t => Subtype.ext (by
      show leftPoint g h (meridianPoint a t) = meridianPoint (a.castAdd h) t
      refine space_ext ?_ rfl rfl
      show leftCoord g h _ = _
      have hlt : ((a : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast a.isLt
      have hg : ((g : ℝ) + 1) ≠ 0 := by positivity
      simp only [meridianPoint, handlePoint, PiLp.toLp_apply, Matrix.cons_val_zero]
      rw [leftCoord, leftStretch_of_le (by field_simp; linarith)]
      simp [Fin.val_castAdd]
      field_simp)
  rw [← h0]
  refine (integralH1.map_comp_apply _ _ _).symm.trans ?_
  rw [show P.top.comp (sumLeft g h) = ContinuousMap.comp ⟨i, hi.continuous⟩ M.top from
    ContinuousMap.ext t1]
  exact (integralH1.map_comp_apply _ _ _).trans ((congrArg _ ha).trans (map_zero _))

/-- In the sum of the product over `F₁` with the handlebody `V₁`, the product on the left, the
meridian of the first handle of the top is not zero. -/
theorem top_meridianClass_ne_zero_of_isTensor {M : Cobordism 1 0}
    (e : M.carrier ≃ₜ standardHandlebody 1) (he : ∀ p, (e (M.param p) : Space) = p - vertical)
    {Q : Cobordism (1 + 1) (1 + 0)} (hQ : Cobordism.IsTensor (Cobordism.identity 1) M Q) :
    integralH1.map Q.top (meridianClass ((0 : Fin 1).castAdd 1)) ≠ 0 := by
  intro hzero
  obtain ⟨i, j, hi, hj, hcov, hmeet, t1, -, -, -, -, -⟩ := hQ
  have hedge : ∀ b : M.carrier, (!₂[1, max (-1) (min 1 ((e b : Space) 1)), 0] : Space) ∈
      standardSurface 1 := fun b => edge_mem_standardSurface (by simp)
    (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩) (by simp)
    (Or.inl (by simp))
  let v : C(M.carrier, standardSurface 1) :=
    ⟨fun b => ⟨_, hedge b⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hagree : ∀ a b, i a = j b →
      (⟨fun z => z.1, continuous_fst⟩ : C((Cobordism.identity 1).carrier, standardSurface 1)) a =
        v b := fun a b hab => by
    obtain ⟨y, z, rfl, rfl⟩ := (hmeet a b).1 hab
    refine Subtype.ext ?_
    have hs : (((Cobordism.identity 1).side (rightFace y z)).1 : Space) =
        (rightFace y z : Space) - (rightFace y z : Space) 2 • vertical := by
      show (rightFace y z : Space) - productHeight (rightFace y z : Space) • vertical = _
      rw [productHeight_side (rightFace y z).2]
    have hb : (e (M.side (leftFace y z)) : Space) 1 = y := by
      rw [show M.side (leftFace y z) = M.param (modelSide 1 0 (leftFace y z)) from rfl, he]
      simp [modelSide, leftFace, vertical]
    refine hs.trans ?_
    show _ = (!₂[1, max (-1) (min 1 ((e (M.side (leftFace y z)) : Space) 1)), 0] : Space)
    rw [hb, min_eq_right y.2.2, max_eq_right y.2.1]
    refine space_ext ?_ ?_ ?_ <;> simp [rightFace, vertical]
  have := M.compactSpace
  have : CompactSpace (Cobordism.identity 1).carrier := (Cobordism.identity 1).compactSpace
  have := Q.isTopologicalManifold.t2Space
  obtain ⟨G, hG, -⟩ := exists_map_of_two_pieces hi.injective hj.injective hcov _ v hagree
  have hid : G.comp (Q.top.comp (sumLeft 1 1)) = ContinuousMap.id (standardSurface 1) :=
    ContinuousMap.ext fun x => by
      show G (Q.top (sumLeft 1 1 x)) = x
      rw [t1 x, hG, show (Cobordism.identity 1).top x = _ from productParam_top x]
      rfl
  have h0 : integralH1.map (sumLeft 1 1) (meridianClass (0 : Fin 1)) =
      meridianClass ((0 : Fin 1).castAdd 1) :=
    map_loopHomology (sumLeft 1 1) _ _ _ _ _ _ fun t => Subtype.ext (by
      show leftPoint 1 1 (meridianPoint (0 : Fin 1) t) = meridianPoint ((0 : Fin 1).castAdd 1) t
      refine space_ext ?_ rfl rfl
      show leftCoord 1 1 _ = _
      simp only [meridianPoint, handlePoint, PiLp.toLp_apply, Matrix.cons_val_zero]
      norm_num [leftCoord, leftStretch])
  have h1 : integralH1.map (ContinuousMap.id (standardSurface 1))
      (meridianClass (0 : Fin 1)) = 0 := by
    rw [← hid]
    refine (integralH1.map_comp_apply _ _ _).trans
      ((congrArg (integralH1.map _) ?_).trans (map_zero _))
    exact (integralH1.map_comp_apply _ _ _).trans ((congrArg (integralH1.map Q.top) h0).trans hzero)
  rw [integralH1.map_id] at h1
  have hw := Windings.core_meridianClass (0 : Fin 1) (0 : Fin 1)
  rw [show meridianClass (0 : Fin 1) = 0 from h1, map_zero, if_pos rfl] at hw
  exact zero_ne_one hw

end FiniteTypeFoundations

end
