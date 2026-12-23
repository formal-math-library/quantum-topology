/-
Ordered heights modelled on ordered functions of the interior.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Ends.EndFunctions.Combination
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Extension
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.Levels

/-!
# Models of ordered functions

An ordered tame Morse function on the interior of a based cobordism, scaled so that the levels
`0` and `1` go to the coordinates of `1/3` and `2/3`, blended with the height of the ends and
carried back by the logistic function, gives an ordered height, a model of it.  Models of one
function, and those of the ends of a tame path of ordered functions, are joined by paths of
ordered heights.

## Main definitions

* `FloerAnalysis.Piece.IsOrderedStep W f g`: a path of ordered heights or a birth between two;
* `FloerAnalysis.Piece.IsModelOf W ι E f₀ h g`: the height `g` is a model of the function `h`.

## Main results

* `FloerAnalysis.Piece.exists_isModelOf`, `FloerAnalysis.Piece.IsModelOf.isOrdered`;
* `FloerAnalysis.Piece.eqvGen_of_path`: paths carry over.
-/

noncomputable section

open Set Filter Function Topology HandleCalculus
open scoped Manifold ContDiff

namespace FloerAnalysis

namespace Piece

/-- The affine change which carries `0` and `1` to the coordinates of `1/3` and `2/3`. -/
def level (z : ℝ) : ℝ := endCoord (1 / 3) + (endCoord (2 / 3) - endCoord (1 / 3)) * z

/-- The inverse change. -/
def levelInv (y : ℝ) : ℝ := (y - endCoord (1 / 3)) / (endCoord (2 / 3) - endCoord (1 / 3))

/-- The logistic function increases. -/
theorem deriv_sigmoid_pos (z : ℝ) : 0 < deriv Real.sigmoid z := by
  rw [Real.deriv_sigmoid]
  exact mul_pos (Real.sigmoid_pos z) (sub_pos.2 (Real.sigmoid_lt_one z))

/-- The coordinate of the interval increases. -/
theorem deriv_endCoord_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < deriv endCoord s := by
  have h : HasDerivAt endCoord (s⁻¹ + (1 - s)⁻¹) s := by
    refine ((Real.hasDerivAt_log hs.1.ne').sub
      (((hasDerivAt_id s).const_sub 1).log (sub_pos.2 hs.2).ne')).congr_deriv ?_
    simp only [id_eq, neg_div, sub_neg_eq_add, one_div]
  rw [h.deriv]
  exact add_pos (inv_pos.2 hs.1) (inv_pos.2 (sub_pos.2 hs.2))

/-- The two levels are in order. -/
theorem endCoord_third_lt : endCoord (1 / 3) < endCoord (2 / 3) := by
  by_contra! h
  have := Real.sigmoid_strictMono.monotone h
  rw [BordismB.sigmoid_endCoord (by norm_num), BordismB.sigmoid_endCoord (by norm_num)] at this
  norm_num at this

/-- The two changes are inverse. -/
theorem level_levelInv (y : ℝ) : level (levelInv y) = y := by
  rw [level, levelInv, mul_div_cancel₀ _ (sub_pos.2 endCoord_third_lt).ne']
  ring

/-- The two changes are inverse. -/
theorem levelInv_level (z : ℝ) : levelInv (level z) = z := by
  rw [level, levelInv, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (sub_pos.2 endCoord_third_lt).ne']

/-- The lower level. -/
theorem level_zero : level 0 = endCoord (1 / 3) := by simp [level]

/-- The upper level. -/
theorem level_one : level 1 = endCoord (2 / 3) := by simp [level]

/-- The derivative of the change. -/
theorem hasDerivAt_level (z : ℝ) :
    HasDerivAt level (endCoord (2 / 3) - endCoord (1 / 3)) z :=
  (((hasDerivAt_id' z).const_mul _).const_add _).congr_deriv (mul_one _)

/-- The change increases. -/
theorem deriv_level_pos (z : ℝ) : 0 < deriv level z :=
  (hasDerivAt_level z).deriv.symm ▸ sub_pos.2 endCoord_third_lt

/-- The change is smooth. -/
theorem contDiff_level : ContDiff ℝ ∞ level := contDiff_const.add (contDiff_const.mul contDiff_id)

section Levels

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U] {E : Ends 4 U}

/-- A change of the value, positive on the values, keeps Morse functions and their levels. -/
theorem morse_levelled_postcomp {k : U → ℝ} {φ : ℝ → ℝ} {S : Set ℝ} {lo hi : ℝ}
    (hk : Canon.IsMorseFunction (𝓡 4) k) (hl : Manifold.IsLevelled (𝓡 4) k lo hi)
    (hS : ∀ u, k u ∈ S) (hlo : lo ∈ S) (hhi : hi ∈ S) (hφ : ∀ u, ContDiffAt ℝ ∞ φ (k u))
    (hd : ∀ u, 0 < deriv φ (k u)) (hm : StrictMonoOn φ S) :
    Canon.IsMorseFunction (𝓡 4) (φ ∘ k) ∧
      Manifold.IsLevelled (𝓡 4) (φ ∘ k) (φ lo) (φ hi) := by
  refine ⟨isMorseFunction_iff_nondegenerate.2 ⟨fun u => (hφ u).contMDiffAt.comp u (hk.1 u),
    fun u hu => ?_⟩, hl.postcomp hk.1 hS hlo hhi
      (fun u => (hφ u).of_le (WithTop.coe_le_coe.2 le_top)) hd hm⟩
  have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) 2 k u := (hk.1 u).of_le (WithTop.coe_le_coe.2 le_top)
  exact (Manifold.isNondegenerateCriticalPointB_postcomp_iff h2
    ((hφ u).of_le (WithTop.coe_le_coe.2 le_top)) (hd u).ne').2
    ((isMorseFunction_iff_nondegenerate.1 hk).2 u ((Manifold.isCriticalPoint_postcomp_iff
      (h2.mdifferentiableAt (by norm_num)) ((hφ u).differentiableAt (by simp)) (hd u).ne').1 hu))

/-- A function which agrees with a levelled Morse function near each point where it does not
increase along the field is one. -/
theorem morse_levelled_of_germ {k k' : U → ℝ} {lo hi : ℝ} (hk : Canon.IsMorseFunction (𝓡 4) k)
    (hl : Manifold.IsLevelled (𝓡 4) k lo hi) (hk' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ k')
    (h : ∀ u, k' =ᶠ[𝓝 u] k ∨ 0 < Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) k' u (E.field u)) :
    Canon.IsMorseFunction (𝓡 4) k' ∧ Manifold.IsLevelled (𝓡 4) k' lo hi := by
  have he : ∀ u, Manifold.IsCriticalPoint (𝓡 4) k' u → k' =ᶠ[𝓝 u] k := fun u hu => by
    refine (h u).resolve_right fun hp => ?_
    rw [show Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) k' u = 0 from hu.2] at hp
    exact lt_irrefl (0 : ℝ) hp
  refine ⟨⟨hk', fun u hu => ?_⟩, hl.congr he⟩
  exact (hk.2 u ⟨hu.1.congr_of_eventuallyEq (he u hu).symm,
    (he u hu).symm.mfderiv_eq.trans hu.2⟩).congr_of_eventuallyEq (he u hu)

/-- The levels of an ordered function carried to the coordinates of `1/3` and `2/3`. -/
theorem morse_levelled_level {h : U → ℝ} (hh : E.IsOrdered h) :
    Canon.IsMorseFunction (𝓡 4) (level ∘ h) ∧
      Manifold.IsLevelled (𝓡 4) (level ∘ h) (endCoord (1 / 3)) (endCoord (2 / 3)) := by
  obtain ⟨hm, hl⟩ := Ends.isOrdered_iff.1 hh
  rw [← level_zero, ← level_one]
  exact morse_levelled_postcomp hm.isMorse hl (fun u => mem_univ _) (mem_univ _) (mem_univ _)
    (fun u => contDiff_level.contDiffAt) (fun u => deriv_level_pos _)
    ((strictMono_of_deriv_pos deriv_level_pos).strictMonoOn _)

/-- The blend of an ordered function is Morse and levelled. -/
theorem morse_levelled_blend {h : U → ℝ} (hh : E.IsOrdered h) {a C : ℝ}
    (hr : E.HasRoom a C (level ∘ h)) :
    Canon.IsMorseFunction (𝓡 4) (E.blend a C (level ∘ h)) ∧ Manifold.IsLevelled (𝓡 4)
      (E.blend a C (level ∘ h)) (endCoord (1 / 3)) (endCoord (2 / 3)) := by
  obtain ⟨hm, hl⟩ := morse_levelled_level hh
  refine morse_levelled_of_germ (E := E) hm hl (Ends.contMDiff_blend hm.1 a C) fun u => ?_
  rcases lt_or_ge |E.height u| a with hu | hu
  · exact .inl (Ends.blend_eventuallyEq hu)
  · exact .inr (Ends.differential_blend_pos hr.nonneg hm.1 hr.bound (hr.height_pos u hu)
      (hr.pos u hu))

end Levels

variable {X X' : BasedThreeManifold} (W : BasedCobordism X X')

/-- A path of ordered heights, or an inserted birth which makes one ordered height another. -/
def IsOrderedStep (f g : W.bordism.carrier → ℝ) : Prop :=
  (∃ H : ℝ → W.bordism.carrier → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞ (uncurry H) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsOrdered ⟨W, H t⟩) ∧ H 0 = f ∧ H 1 = g) ∨
  (IsOrdered ⟨W, f⟩ ∧ IsOrdered ⟨W, g⟩ ∧ ∃ j, IsBirth W f g j)

variable {W}

/-- A height separates the ends. -/
theorem IsHeight.isEndFunction {g : W.bordism.carrier → ℝ} (h : IsHeight ⟨W, g⟩) :
    BordismB.IsEndFunction W.bordism g :=
  ⟨h.contMDiff, h.mem_Icc, h.eq_zero_iff, h.eq_one_iff, h.isInteriorPoint⟩

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U]
  [Nonempty X.toClosedOrientedManifold.carrier] [Nonempty X'.toClosedOrientedManifold.carrier]
  {ι : U → W.bordism.carrier} {E : Ends 4 U} {f₀ : W.bordism.carrier → ℝ}

variable (W ι E f₀) in
/-- The height `g` is a model of the ordered function `h`: blended with the height of the ends and
carried to the bordism by the logistic function. -/
def IsModelOf (h : U → ℝ) (g : W.bordism.carrier → ℝ) : Prop :=
  E.IsOrdered h ∧ ∃ a C : ℝ, E.HasRoom a C (level ∘ h) ∧
    g = BordismB.interiorExtend ι f₀ (E.blend a C (level ∘ h))

variable (hM : BordismB.IsInteriorModel W.bordism ι E f₀)
include hM

/-- An ordered height is Morse and levelled on the interior. -/
theorem IsOrdered.morse_levelled_comp {g : W.bordism.carrier → ℝ} (hg : IsOrdered ⟨W, g⟩) :
    Canon.IsMorseFunction (𝓡 4) (g ∘ ι) ∧
      Manifold.IsLevelled (𝓡 4) (g ∘ ι) (1 / 3) (2 / 3) := by
  have he := hg.1.isEndFunction
  refine ⟨isMorseFunction_iff_nondegenerate.2
    ⟨he.contMDiff.comp hM.isLocalDiffeomorph.contMDiff, fun u hu =>
      (hM.isNondegenerate_comp_iff he.contMDiff u).2
        (hg.1.nondegenerate _ ((hM.isCriticalPoint_comp_iff he.contMDiff u).1 hu))⟩,
    fun u hu => ?_⟩
  have hu' := (hM.isCriticalPoint_comp_iff he.contMDiff u).1 hu
  rw [hM.morseIndexB_comp he.contMDiff hu']
  exact hg.2 _ hu'

/-- A function which separates the ends and is Morse and levelled on the interior is an ordered
height. -/
theorem isOrdered_of_comp {g : W.bordism.carrier → ℝ} (he : BordismB.IsEndFunction W.bordism g)
    (hm : Canon.IsMorseFunction (𝓡 4) (g ∘ ι))
    (hl : Manifold.IsLevelled (𝓡 4) (g ∘ ι) (1 / 3) (2 / 3)) : IsOrdered ⟨W, g⟩ := by
  refine ⟨⟨he.contMDiff, he.mem_Icc, he.eq_zero_iff, he.eq_one_iff, he.isInteriorPoint,
    fun x hx => ?_⟩, fun x hx => ?_⟩ <;>
    obtain ⟨u, rfl⟩ := hM.exists_eq (he.isInteriorPoint x hx) <;>
    have hu := (hM.isCriticalPoint_comp_iff he.contMDiff u).2 hx
  · exact (hM.isNondegenerate_comp_iff he.contMDiff u).1
      ((isMorseFunction_iff_nondegenerate.1 hm).2 u hu)
  · obtain ⟨h1, h2, h3⟩ := hl u hu
    rw [hM.morseIndexB_comp he.contMDiff hx] at h1 h2 h3
    exact ⟨h1, h2, h3⟩

/-- The extension of a standard levelled Morse function is an ordered height. -/
theorem isOrdered_extend [T2Space U] {k : U → ℝ} {b C : ℝ} (hk : Canon.IsMorseFunction (𝓡 4) k)
    (hl : Manifold.IsLevelled (𝓡 4) k (endCoord (1 / 3)) (endCoord (2 / 3)))
    (hstd : E.IsStd b C k) : IsOrdered ⟨W, BordismB.interiorExtend ι f₀ k⟩ := by
  obtain ⟨hm, hl'⟩ := morse_levelled_postcomp hk hl (φ := Real.sigmoid) (fun u => mem_univ _)
    (mem_univ _) (mem_univ _) (fun u => (contDiff_sigmoid.of_le le_top).contDiffAt)
    (fun u => deriv_sigmoid_pos _) (Real.sigmoid_strictMono.strictMonoOn _)
  rw [BordismB.sigmoid_endCoord (by norm_num), BordismB.sigmoid_endCoord (by norm_num),
    ← hM.extend_comp k] at hl'
  rw [← hM.extend_comp k] at hm
  exact isOrdered_of_comp hM (hM.isEndFunction_extend hk.1 hstd) hm hl'

/-- A standard family of levelled Morse functions gives a step. -/
theorem isOrderedStep_of_family [T2Space U] {K : ℝ → U → ℝ} {C : ℝ → ℝ} {b : ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry K)) (hC : ContDiff ℝ ∞ C)
    (hstd : ∀ t, E.IsStd b (C t) (K t))
    (hml : ∀ t, Canon.IsMorseFunction (𝓡 4) (K t) ∧
      Manifold.IsLevelled (𝓡 4) (K t) (endCoord (1 / 3)) (endCoord (2 / 3))) :
    IsOrderedStep W (BordismB.interiorExtend ι f₀ (K 0)) (BordismB.interiorExtend ι f₀ (K 1)) :=
  .inl ⟨fun t => BordismB.interiorExtend ι f₀ (K t), hM.contMDiff_extend_family hK hC hstd,
    fun t _ => isOrdered_extend hM (hml t).1 (hml t).2 (hstd t), rfl, rfl⟩

/-- A model is an ordered height. -/
theorem IsModelOf.isOrdered [T2Space U] {h : U → ℝ} {g : W.bordism.carrier → ℝ}
    (hg : IsModelOf W ι E f₀ h g) : IsOrdered ⟨W, g⟩ := by
  obtain ⟨hh, a, C, hr, rfl⟩ := hg
  exact isOrdered_extend hM (morse_levelled_blend hh hr).1 (morse_levelled_blend hh hr).2
    (Ends.isStd_blend hr.nonneg)

omit hM [Nonempty X.toClosedOrientedManifold.carrier]
  [Nonempty X'.toClosedOrientedManifold.carrier] in
/-- Every ordered function has a model. -/
theorem exists_isModelOf [T2Space U] {h : U → ℝ} (hh : E.IsOrdered h) :
    ∃ g, IsModelOf W ι E f₀ h g := by
  have hs := hh.isMorse.isMorse.1
  obtain ⟨a, C, hr, -⟩ := Ends.exists_hasRoom (E := E) (K := fun _ => level ∘ h)
    ((contDiff_level.contMDiff.comp hs).comp contMDiff_snd)
    (fun t => tendsto_snd.eventually (hh.isMorse.isTame.pos.mono fun u hu =>
      Manifold.differential_postcomp_pos ((hs u).mdifferentiableAt (by simp)) (deriv_level_pos _)
        hu))
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_empty (X := U))
  exact ⟨_, hh, a, C, hr 0 rfl, rfl⟩

/-- Two models of one function are joined by steps. -/
theorem IsModelOf.isOrderedStep [T2Space U] {h : U → ℝ} {g g' : W.bordism.carrier → ℝ}
    (hg : IsModelOf W ι E f₀ h g) (hg' : IsModelOf W ι E f₀ h g') :
    Relation.EqvGen (IsOrderedStep W) g g' := by
  obtain ⟨hh, a, C, hr, rfl⟩ := hg
  obtain ⟨-, a', C', hr', rfl⟩ := hg'
  wlog haa : a ≤ a' generalizing a C a' C'
  · exact .symm _ _ (this a' C' hr' a C hr (le_of_not_ge haa))
  obtain ⟨hm, hl⟩ := morse_levelled_level hh
  refine .rel _ _ ?_
  set γ := Real.smoothTransition
  have := isOrderedStep_of_family hM
    (K := fun t u => (1 - γ t) * E.blend a C (level ∘ h) u + γ t * E.blend a' C' (level ∘ h) u)
    (C := fun t => (1 - γ t) * C + γ t * C') (b := a' + 1)
    (by
      have hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × U => γ q.1 :=
        Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
      exact ((contMDiff_const.sub hγ).mul ((Ends.contMDiff_blend hm.1 a C).comp contMDiff_snd)).add
        (hγ.mul ((Ends.contMDiff_blend hm.1 a' C').comp contMDiff_snd)))
    (((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const))
    (fun t => ((Ends.isStd_blend hr.nonneg).mono (by linarith)).convexComb
      (Ends.isStd_blend hr'.nonneg) (γ t))
    fun t => ?_
  · simpa [γ, Real.smoothTransition.zero, Real.smoothTransition.one] using this
  refine morse_levelled_of_germ (E := E) hm hl ?_ fun u => ?_
  · exact (contMDiff_const.mul (Ends.contMDiff_blend hm.1 a C)).add
      (contMDiff_const.mul (Ends.contMDiff_blend hm.1 a' C'))
  rcases lt_or_ge |E.height u| a with hu | hu
  · refine .inl ?_
    filter_upwards [Ends.blend_eventuallyEq (E := E) (k := level ∘ h) (C := C) hu,
      Ends.blend_eventuallyEq (E := E) (k := level ∘ h) (C := C') (hu.trans_le haa)] with y hy hy'
    rw [hy, hy']
    ring
  · exact .inr (Manifold.differential_convexComb_pos
      ((Ends.contMDiff_blend hm.1 a C u).mdifferentiableAt (by simp))
      ((Ends.contMDiff_blend hm.1 a' C' u).mdifferentiableAt (by simp))
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
      (Ends.differential_blend_pos hr.nonneg hm.1 hr.bound (hr.height_pos u hu) (hr.pos u hu))
      (Ends.differential_blend_pos hr'.nonneg hm.1 hr'.bound (hr.height_pos u hu) (hr.pos u hu)))

/-- A tame path of ordered functions joins any models of its ends. -/
theorem eqvGen_of_path [T2Space U] {H : ℝ → U → ℝ} (hH : E.IsTameFamily H)
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, E.IsOrdered (H t)) {g g' : W.bordism.carrier → ℝ}
    (hg : IsModelOf W ι E f₀ (H 0) g) (hg' : IsModelOf W ι E f₀ (H 1) g') :
    Relation.EqvGen (IsOrderedStep W) g g' := by
  set γ := Real.smoothTransition
  have hmem : ∀ t, γ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry fun t => level ∘ H t) :=
    contDiff_level.contMDiff.comp hH.contMDiff
  obtain ⟨a, C, hr, -⟩ := Ends.exists_hasRoom (E := E) hs
    (fun t => (hH.eventually_pos t).mono fun q hq => Manifold.differential_postcomp_pos
      ((hH.contMDiff_apply q.1 q.2).mdifferentiableAt (by simp)) (deriv_level_pos _) hq)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_empty (X := U))
  have hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
      (uncurry fun t => E.blend a C (level ∘ H (γ t))) :=
    Ends.contMDiff_blend_family (E := E) (K := fun t => level ∘ H (γ t)) (C := fun _ => C)
      (hs.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) contDiff_const a
  have hstep := isOrderedStep_of_family hM (b := a + 1) hK contDiff_const
    (fun t => Ends.isStd_blend (hr _ (hmem t)).nonneg)
    fun t => morse_levelled_blend (ho _ (hmem t)) (hr _ (hmem t))
  simp only [γ, Real.smoothTransition.zero, Real.smoothTransition.one] at hstep
  refine .trans _ _ _ (hg.isOrderedStep hM ⟨hg.1, a, C, hr 0 (left_mem_Icc.2 zero_le_one), rfl⟩)
    (.trans _ _ _ (.rel _ _ hstep) ?_)
  exact IsModelOf.isOrderedStep hM ⟨hg'.1, a, C, hr 1 (right_mem_Icc.2 zero_le_one), rfl⟩ hg'

end Piece

end FloerAnalysis

end
