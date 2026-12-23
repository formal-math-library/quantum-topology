/-
Cobordisms which are not Lagrangian.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Identity
import Canon.Lemmas.FiniteTypeFoundations.Examples.BandTurnWinding
import Canon.Lemmas.FiniteTypeFoundations.Examples.CapCobordism
import Canon.Lemmas.FiniteTypeFoundations.Examples.TopReparametrisation
import Canon.Lemmas.FiniteTypeFoundations.Examples.TurnedOver
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyWindings
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# Failures of the two Lagrangian conditions

The product with its top parametrised by the turn of the bands carries the meridian of the top
out of the Lagrangian of the bottom.  The handlebody turned over, from `F₀` to `F_g`, has first
homology which neither its bottom Lagrangian nor its top reaches.

## Main results

* `FiniteTypeFoundations.exists_turned_not_lagrangian`.
* `FiniteTypeFoundations.exists_cup_not_lagrangian`.
-/

open Set Topology SingularHomology

noncomputable section

namespace FiniteTypeFoundations

open HandleTwist Windings

/-- The winding of a composed map is the winding at the image. -/
theorem winding_comp_apply {g : ℕ} (F : C(standardSurface g, Circle))
    (φ : C(standardSurface g, standardSurface g)) (x : firstHomology (standardSurface g)) :
    winding (F.comp φ) x = winding F (firstHomologyMap φ x) := by
  have e : firstHomologyMap (F.comp φ) x = firstHomologyMap F (firstHomologyMap φ x) :=
    congrArg (fun m => m.hom x) ((AlgebraicTopology.singularHomologyB ℤ 1).map_comp
      (TopCat.ofHom φ) (TopCat.ofHom F))
  show (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)))
      (firstHomologyMap (F.comp φ) x) =
    (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)))
      (firstHomologyMap F (firstHomologyMap φ x))
  rw [e]

/-- The turn of the bands fixes the rim. -/
theorem rim_mem_offBand {g : ℕ} {x : standardSurface g}
    (h : max |(x : Space) 0| |(x : Space) 1| = 1) : x ∈ offBand g := by
  intro j
  rcases max_choice |(x : Space) 0| |(x : Space) 1| with e | e
  · refine Or.inr (le_trans ?_ (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))
    by_contra hc
    push Not at hc
    exact (abs_zero_lt_one (i := j) (hc.trans (by norm_num))).ne (e ▸ h)
  · exact Or.inl (by rw [← e, h]; norm_num)

/-- **The first condition does not suffice**: the product with a top parametrised by the turn of
the bands has a top surjective in first homology and is not Lagrangian. -/
theorem exists_turned_not_lagrangian {g : ℕ} (i : Fin g) :
    ∃ M : Cobordism g g, LinearMap.range (firstHomologyMap M.top) = ⊤ ∧ ¬ M.IsLagrangian := by
  obtain ⟨B, hoff, hband⟩ := exists_bandTurn g
  obtain ⟨M, e, ht, hb⟩ := exists_reparametrised (Cobordism.identity g) B
    fun x hx => hoff x (rim_mem_offBand hx)
  obtain ⟨hbij, -, he⟩ := Cobordism.firstHomologyMap_identity_ends g
  let φ : C(standardSurface g, standardSurface g) := ⟨B, B.continuous⟩
  let E : C((Cobordism.identity g).carrier, M.carrier) := ⟨e, e.continuous⟩
  have hE : Function.Bijective (integralH1.map E) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso
      (AlgebraicTopology.singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 e).hom
  have hφ : Function.Bijective (integralH1.map φ) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso
      (AlgebraicTopology.singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 B).hom
  have et : ∀ a, integralH1.map M.top a =
      integralH1.map E (integralH1.map (Cobordism.identity g).top (integralH1.map φ a)) := by
    intro a
    rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
      show M.top = (E.comp (Cobordism.identity g).top).comp φ from ContinuousMap.ext ht]
  have eb : ∀ a, integralH1.map M.bottom a =
      integralH1.map E (integralH1.map (Cobordism.identity g).top a) := by
    intro a
    rw [show integralH1.map (Cobordism.identity g).top a =
      integralH1.map (Cobordism.identity g).bottom a from LinearMap.congr_fun he a,
      ← integralH1.map_comp_apply,
      show M.bottom = E.comp (Cobordism.identity g).bottom from ContinuousMap.ext hb]
  refine ⟨M, LinearMap.range_eq_top.2 fun y => ?_, fun hL => ?_⟩
  · obtain ⟨a, ha⟩ := hE.2 y
    obtain ⟨b, hb'⟩ := hbij.2 a
    obtain ⟨c, hc⟩ := hφ.2 b
    refine ⟨c, (et c).trans ?_⟩
    rw [hc, show integralH1.map (Cobordism.identity g).top b = a from hb', ha]
  · have hα : meridianClass i ∈ surfaceLagrangian g :=
      firstHomologyMap_handlebodyInclusion_meridianClass i
    obtain ⟨a, ha, hae⟩ := hL.2 ⟨_, hα, rfl⟩
    have ha' : integralH1.map φ (meridianClass i) = a :=
      hbij.1 (hE.1 ((et _).symm.trans (hae.symm.trans (eb a))))
    have h1 := winding_bandTurn_meridianClass i hoff hband
    have h2 : winding ((alongMap i).comp φ) (meridianClass i) = winding (alongMap i) a :=
      (winding_comp_apply _ φ _).trans (congrArg (winding (alongMap i)) ha')
    rw [winding_alongMap_eq_zero i ha] at h2
    exact one_ne_zero (h1.symm.trans h2)

/-- The first homology of `F₀`, a square, vanishes. -/
theorem subsingleton_firstHomology_surface_zero :
    Subsingleton (firstHomology (standardSurface 0)) := by
  have hconv : Convex ℝ (standardSurface 0) := by
    have e : standardSurface 0 = {q : Space | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ q 2 = 0} := by
      ext q
      constructor
      · rintro ⟨h0, h1, -, ⟨h, -⟩ | ⟨i, -⟩⟩
        · exact ⟨h0, h1, h⟩
        · exact i.elim0
      · rintro ⟨h0, h1, h⟩
        exact ⟨h0, h1, h.ge, Or.inl ⟨h, fun i => i.elim0⟩⟩
    rw [e]
    intro v hv w hw a b ha hb hab
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith [hv.1, hw.1]
    · refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith [hv.2.1, hw.2.1]
    · rw [hv.2.2, hw.2.2]; ring
  have : ContractibleSpace (standardSurface 0) :=
    hconv.contractibleSpace ⟨_, (surfaceBasepoint 0).2⟩
  exact AlgebraicTopology.subsingleton_singularHomology_of_contractibleSpace _ one_ne_zero _

/-- **The second condition does not suffice**: the handlebody turned over, from `F₀` to `F_g`,
sends the top Lagrangian to zero and is not Lagrangian. -/
theorem exists_cup_not_lagrangian {g : ℕ} (i : Fin g) :
    ∃ M : Cobordism 0 g, (surfaceLagrangian 0).map (firstHomologyMap M.top) = ⊥ ∧
      ¬ M.IsLagrangian := by
  obtain ⟨N, e, he⟩ := exists_capCobordism g
  obtain ⟨M, e', -, hb⟩ := exists_turnedOver N
  have h0 := subsingleton_firstHomology_surface_zero
  refine ⟨M, (Submodule.eq_bot_iff _).2 ?_, fun hL => ?_⟩
  · rintro _ ⟨a, -, rfl⟩
    rw [Subsingleton.elim a 0, map_zero]
  let K : C(M.carrier, standardHandlebody g) :=
    ⟨fun z => e (e'.symm z), e.continuous.comp e'.symm.continuous⟩
  have hK : K.comp M.bottom = handlebodyInclusion g := ContinuousMap.ext fun x => by
    refine Subtype.ext ?_
    show (e (e'.symm (M.bottom x)) : Space) = x
    rw [hb, e'.symm_apply_apply]
    exact (he _).trans (add_sub_cancel_right (x : Space) vertical)
  obtain ⟨G, hG⟩ := exists_extension_alongMap i
  have htop : firstHomologyMap M.bottom (parallelClass i) ∈
      (surfaceLagrangian g).map (firstHomologyMap M.bottom) ⊔
        LinearMap.range (firstHomologyMap M.top) := by
    rw [hL.1]; trivial
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, rfl⟩, hac⟩ := Submodule.mem_sup.1 htop
  rw [Subsingleton.elim c 0, map_zero] at hac
  have hac := (add_zero _).symm.trans hac
  have h1 : integralH1.map (handlebodyInclusion g) a =
      integralH1.map (handlebodyInclusion g) (parallelClass i) := by
    rw [← hK]
    exact (integralH1.map_comp_apply K M.bottom a).trans
      ((congrArg (integralH1.map K) hac).trans
        (integralH1.map_comp_apply K M.bottom (parallelClass i)).symm)
  have hp : parallelClass i ∈ surfaceLagrangian g := h1.symm.trans ha
  have := winding_alongMap_eq_zero i hp
  rw [along_parallelClass, if_pos rfl] at this
  norm_num at this

end FiniteTypeFoundations

end
