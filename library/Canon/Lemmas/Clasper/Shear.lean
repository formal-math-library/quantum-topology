/-
Shears of a thickened normed space, and two different string links that are equivalent.
-/
import Canon.Clasper.StringLink
import Canon.Lemmas.Clasper.TurnLink

/-!
# Shears of a thickened normed space

The shear `(y, t) ↦ (y + s t (1 - t) v, t)` of the thickened normed space `F × [0, 1]` is a
diffeomorphism which fixes the two ends `F × {0}` and `F × {1}` pointwise, and for `s` from `0`
to `1` these diffeomorphisms form an ambient isotopy.  So a string link in `F × [0, 1]` is
equivalent to its sheared copy.

In the thickened line the vertical arc `t ↦ (0, t)` and its sheared copy `t ↦ (t (1 - t), t)`
are two different string links on one string over the origin, with different images, and they
are equivalent.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The shear of the thickened space `F × [0, 1]` by the vector `v` at the time `s`:
`(y, t) ↦ (y + s t (1 - t) v, t)`. -/
def shearMap (v : F) (s : ℝ) (p : F × unitInterval) : F × unitInterval :=
  (p.1 + (s * ((p.2 : ℝ) * (1 - (p.2 : ℝ)))) • v, p.2)

/-- The shears depend smoothly on the time and on the point. -/
theorem contMDiff_shearMap (v : F) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, F).prod (𝓡∂ 1))) (𝓘(ℝ, F).prod (𝓡∂ 1)) ∞
      (fun q : ℝ × F × unitInterval => shearMap v q.1 q.2) := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, F).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × F × unitInterval => q.1) := contMDiff_fst
  have hy : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, F).prod (𝓡∂ 1))) 𝓘(ℝ, F) ∞
      (fun q : ℝ × F × unitInterval => q.2.1) := contMDiff_fst.comp contMDiff_snd
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, F).prod (𝓡∂ 1))) (𝓡∂ 1) ∞
      (fun q : ℝ × F × unitInterval => q.2.2) := contMDiff_snd.comp contMDiff_snd
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, F).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × F × unitInterval => ((q.2.2 : unitInterval) : ℝ)) :=
    (contMDiff_height (I := 𝓘(ℝ, F)) (S := F)).comp contMDiff_snd
  exact (hy.add ((hs.mul (hτ.mul (contMDiff_const.sub hτ))).smul contMDiff_const)).prodMk ht

/-- The shear at the time `-s` undoes the shear at the time `s`. -/
theorem shearMap_neg_shearMap (v : F) (s : ℝ) (p : F × unitInterval) :
    shearMap v (-s) (shearMap v s p) = p := by
  refine Prod.ext ?_ rfl
  simp only [shearMap]
  rw [add_assoc, ← add_smul]
  simp

/-- The shear at the time `0` is the identity. -/
theorem shearMap_zero (v : F) (p : F × unitInterval) : shearMap v 0 p = p := by
  simp [shearMap]

/-- The shears fix the two ends of the thickened space pointwise. -/
theorem shearMap_end (v : F) (s : ℝ) (y : F) (b : Bool) :
    shearMap v s (y, if b then (1 : unitInterval) else 0) = (y, if b then 1 else 0) := by
  cases b <;> simp [shearMap]

/-- The shear of the thickened space by the vector `v` at the time `s`, as a
diffeomorphism. -/
def shear (v : F) (s : ℝ) :
    (F × unitInterval) ≃ₘ⟮𝓘(ℝ, F).prod (𝓡∂ 1), 𝓘(ℝ, F).prod (𝓡∂ 1)⟯ (F × unitInterval) where
  toFun := shearMap v s
  invFun := shearMap v (-s)
  left_inv p := shearMap_neg_shearMap v s p
  right_inv p := by simpa using shearMap_neg_shearMap v (-s) p
  contMDiff_toFun := (contMDiff_shearMap v).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_shearMap v).comp (contMDiff_const.prodMk contMDiff_id)

/-- A string link in a thickened normed space is equivalent to its sheared copy: the shears
form an ambient isotopy which fixes the two ends. -/
theorem equivalent_of_shearMap {n : ℕ} {x : Fin n → F} {γ γ' : StringLink 𝓘(ℝ, F) x} (v : F)
    (h : ∀ i t, γ'.arc i t = shearMap v 1 (γ.arc i t)) : γ.Equivalent γ' := by
  refine ⟨shear v, contMDiff_shearMap v, ?_, fun t e => shearMap_end v t (x e.1) e.2,
    fun i => ⟨Diffeomorph.refl _ _ _, rfl, fun t => h i t⟩, fun j => j.elim0⟩
  ext p : 1
  exact shearMap_zero v p

/-- A link of a pattern equal to `P'` gives a link of the pattern `P'` with the same arcs. -/
theorem exists_link_arc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {a c : ℕ} {P P' : Fin a × Bool → M} (h : P = P') (γ : Link I M P c) :
    ∃ γ' : Link I M P' c, ∀ i t, γ'.arc i t = γ.arc i t := by
  subst h
  exact ⟨γ, fun _ _ => rfl⟩

/-- A smooth loop of a manifold without boundary based at `y` sweeps a string link on one string
over `y`: its arc is `t ↦ (p t, t)`. -/
theorem exists_stringLink_of_loop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    [BoundarylessManifold I S] (p : unitInterval → S)
    (hp : ContMDiff (𝓡∂ 1) I ∞ p) {y : S} (h0 : p 0 = y) (h1 : p 1 = y) :
    ∃ γ : StringLink I (fun _ : Fin 1 => y), ∀ i t, γ.arc i t = (p t, t) := by
  have hP : (fun e : Fin 1 × Bool => (p (if e.2 then (1 : unitInterval) else 0),
      if e.2 then (1 : unitInterval) else 0)) =
      fun e : Fin 1 × Bool => (y, if e.2 then (1 : unitInterval) else 0) := by
    funext e
    obtain ⟨i, b⟩ := e
    cases b
    · exact Prod.ext h0 rfl
    · exact Prod.ext h1 rfl
  obtain ⟨γ, hγ⟩ := exists_link_arc_eq hP (ofPaths (I := I) (fun _ : Fin 1 => p) (fun _ => hp)
    (fun i j _ _ => Subsingleton.elim i j)
    (fun i t => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _)
    (fun i => exists_boundary_function (p 0) (p 1)))
  exact ⟨γ, fun i t => hγ i t⟩

/-- The bump `t ↦ t (1 - t)` on the interval `[0, 1]` is smooth. -/
theorem contMDiff_bump :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun t : unitInterval => (t : ℝ) * (1 - (t : ℝ))) :=
  contMDiff_subtypeVal_Icc.mul (contMDiff_const.sub contMDiff_subtypeVal_Icc)

/-- Two different string links that are equivalent: in the thickened line, the vertical arc
`t ↦ (0, t)` and the arc `t ↦ (t (1 - t), t)` are string links on one string over the origin;
they are equivalent, they are not equal, and their images are different. -/
theorem exists_stringLink_equivalent_ne :
    ∃ γ γ' : StringLink 𝓘(ℝ, ℝ) (fun _ : Fin 1 => (0 : ℝ)),
      γ.Equivalent γ' ∧ γ ≠ γ' ∧ γ.carrier ≠ γ'.carrier ∧ (∀ i t, γ.arc i t = (0, t)) ∧
        ∀ i t, γ'.arc i t = ((t : ℝ) * (1 - (t : ℝ)), t) := by
  obtain ⟨γ, hγ⟩ := exists_stringLink_of_loop (I := 𝓘(ℝ, ℝ)) (fun _ : unitInterval => (0 : ℝ))
    contMDiff_const rfl rfl
  obtain ⟨γ', hγ'⟩ := exists_stringLink_of_loop (I := 𝓘(ℝ, ℝ))
    (fun t : unitInterval => (t : ℝ) * (1 - (t : ℝ))) contMDiff_bump (y := (0 : ℝ))
    (by simp) (by simp)
  have hc : γ.carrier ≠ γ'.carrier := by
    intro h
    have h1 : γ'.arc 0 ⟨1 / 2, by norm_num, by norm_num⟩ ∈ γ.carrier :=
      h ▸ γ'.arc_mem_carrier 0 _
    rcases Link.mem_carrier.1 h1 with ⟨i, t, ht⟩ | ⟨j, -⟩
    · rw [hγ, hγ'] at ht
      have h2 := congrArg Prod.fst ht
      norm_num at h2
    · exact j.elim0
  refine ⟨γ, γ', equivalent_of_shearMap (1 : ℝ) fun i t => ?_, fun h => hc (h ▸ rfl), hc, hγ,
    hγ'⟩
  rw [hγ, hγ']
  simp [shearMap]

end Clasper
