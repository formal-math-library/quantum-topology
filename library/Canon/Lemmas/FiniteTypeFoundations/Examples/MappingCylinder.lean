/-
Mapping cylinders of homeomorphisms of the standard surface.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.Examples.NotLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwistedSum

/-!
# Mapping cylinders

The mapping cylinder of a homeomorphism `φ` of `F_g` which fixes the rim is `F_g × [-1, 1]` with
`φ` on the top and the identity on the bottom.  Stacked cylinders give the cylinder of the
composed homeomorphism, the cylinder remembers the homotopy class of `φ` relative to the rim and
it is Lagrangian exactly when `φ` carries the Lagrangian into itself.

## Main results

* `FiniteTypeFoundations.Cobordism.mappingCylinder`.
* `FiniteTypeFoundations.Cobordism.isComposite_mappingCylinder`.
* `FiniteTypeFoundations.Cobordism.Equivalent.exists_homotopy`,
  `FiniteTypeFoundations.Cobordism.Equivalent.firstHomologyMap_eq`.
* `FiniteTypeFoundations.Cobordism.isLagrangian_mappingCylinder_iff`.
* `FiniteTypeFoundations.exists_not_map_surfaceLagrangian_le`.
-/

open Set Topology SingularHomology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

/-- A homeomorphism of `F_g` **fixes the rim** when it fixes each point over the boundary of the
square. -/
def FixesRim (φ : standardSurface g ≃ₜ standardSurface g) : Prop :=
  ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → φ x = x

theorem FixesRim.refl : FixesRim (Homeomorph.refl (standardSurface g)) :=
  fun _ _ => rfl

theorem FixesRim.trans {φ ψ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ)
    (hψ : FixesRim ψ) : FixesRim (φ.trans ψ) := fun x hx => by
  show ψ (φ x) = x
  rw [hφ x hx, hψ x hx]

theorem FixesRim.symm {φ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ) :
    FixesRim φ.symm := fun x hx => by
  conv_lhs => rw [← hφ x hx]
  exact φ.symm_apply_apply x

/-- The twist of a handle fixes the rim. -/
theorem fixesRim_handleTwist (i : Fin g) : FixesRim (handleTwist i) :=
  fun x hx => handleTwist_of_eq_zero i (apply_two_of_rim x.2 hx)

namespace Cobordism

/-- The **mapping cylinder** of `φ`: the product with `φ` on the top. -/
def mappingCylinder (φ : standardSurface g ≃ₜ standardSurface g) (hφ : FixesRim φ) :
    Cobordism g g :=
  (Cobordism.identity g).reparametrise φ hφ

variable {φ ψ : standardSurface g ≃ₜ standardSurface g}

theorem mappingCylinder_top (hφ : FixesRim φ) (x : standardSurface g) :
    (mappingCylinder φ hφ).top x = (φ x, ⟨1, by norm_num⟩) :=
  ((Cobordism.identity g).reparametrise_top φ hφ x).trans (productParam_top (φ x))

theorem mappingCylinder_bottom (hφ : FixesRim φ) (x : standardSurface g) :
    (mappingCylinder φ hφ).bottom x = (x, ⟨-1, by norm_num⟩) :=
  ((Cobordism.identity g).reparametrise_bottom φ hφ x).trans (productParam_bottom x)

/-- The point of `F_g` below a point of a vertical face. -/
def rimPoint (p : sideFaces) : standardSurface g :=
  ⟨(p : Space) - (p : Space) 2 • vertical, sideFaces_sub_mem g p.2⟩

theorem max_abs_rimPoint (p : sideFaces) :
    max |((rimPoint p : standardSurface g) : Space) 0| |((rimPoint p : standardSurface g) : Space) 1| = 1 := by
  show max |((p : Space) - (p : Space) 2 • vertical) 0| |((p : Space) - (p : Space) 2 • vertical) 1| = 1
  simpa [vertical] using p.2.1

theorem mappingCylinder_side (hφ : FixesRim φ) (p : sideFaces) :
    (mappingCylinder φ hφ).side p =
      (rimPoint p, ⟨(p : Space) 2, abs_le.1 p.2.2⟩) := by
  refine ((Cobordism.identity g).reparametrise_side φ hφ p).trans ?_
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (productHeight_side p.2))
  show (p : Space) - productHeight p • vertical = (p : Space) - (p : Space) 2 • vertical
  rw [productHeight_side p.2]

/-- **Stacked mapping cylinders**: the cylinder of `φ` on that of `ψ` is the cylinder of `φ`
followed by `ψ`. -/
theorem isComposite_mappingCylinder (hφ : FixesRim φ) (hψ : FixesRim ψ) :
    IsComposite (mappingCylinder φ hφ) (mappingCylinder ψ hψ)
      (mappingCylinder (φ.trans ψ) (hφ.trans hψ)) := by
  let up : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun t =>
    ⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  let down : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun t =>
    ⟨((t : ℝ) - 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  let i : C(standardSurface g × Icc (-1 : ℝ) 1, standardSurface g × Icc (-1 : ℝ) 1) :=
    ⟨fun z => (ψ z.1, up z.2), (ψ.continuous.comp continuous_fst).prodMk
      ((by fun_prop : Continuous up).comp continuous_snd)⟩
  let j : C(standardSurface g × Icc (-1 : ℝ) 1, standardSurface g × Icc (-1 : ℝ) 1) :=
    ⟨fun z => (z.1, down z.2),
      continuous_fst.prodMk ((by fun_prop : Continuous down).comp continuous_snd)⟩
  refine ⟨i, j,
    (i.continuous.isClosedEmbedding (ψ.injective.prodMap fun a b e => Subtype.ext (by
      have := congrArg Subtype.val e; simp [up] at this; linarith))).isEmbedding,
    (j.continuous.isClosedEmbedding (Function.injective_id.prodMap fun a b e => Subtype.ext (by
      have := congrArg Subtype.val e; simp [down] at this; linarith))).isEmbedding,
    eq_univ_of_forall ?_, ?_, fun x => ?_, fun x => ?_, fun p q h0 h1 h2 => ?_,
    fun p q h0 h1 h2 => ?_⟩
  · rintro ⟨x, t⟩
    rcases le_total (0 : ℝ) t with h | h
    · exact Or.inl ⟨(ψ.symm x, ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩),
        Prod.ext (ψ.apply_symm_apply x)
          (Subtype.ext (show (2 * (t : ℝ) - 1 + 1) / 2 = t by ring))⟩
    · exact Or.inr ⟨(x, ⟨2 * (t : ℝ) + 1, by linarith [t.2.1], by linarith⟩),
        Prod.ext rfl (Subtype.ext (show (2 * (t : ℝ) + 1 - 1) / 2 = t by ring))⟩
  · rintro ⟨x, s⟩ ⟨y, t⟩
    constructor
    · intro e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      have e₃ : ψ x = y := e₁
      subst e₃
      have e₄ : ((s : ℝ) + 1) / 2 = ((t : ℝ) - 1) / 2 := congrArg Subtype.val e₂
      have hs : s = ⟨-1, by norm_num⟩ :=
        Subtype.ext (show (s : ℝ) = -1 by linarith [s.2.1, t.2.2])
      have ht : t = ⟨1, by norm_num⟩ :=
        Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1, t.2.2])
      subst hs ht
      exact ⟨x, (mappingCylinder_bottom hφ x).symm, (mappingCylinder_top hψ x).symm⟩
    · rintro ⟨z, hs, ht⟩
      rw [hs, ht, mappingCylinder_bottom hφ z, mappingCylinder_top hψ z]
      exact Prod.ext rfl (Subtype.ext (show ((-1 : ℝ) + 1) / 2 = (1 - 1) / 2 by norm_num))
  · rw [mappingCylinder_top (hφ.trans hψ), mappingCylinder_top hφ]
    exact Prod.ext rfl (Subtype.ext (show (1 : ℝ) = (1 + 1) / 2 by norm_num))
  · rw [mappingCylinder_bottom (hφ.trans hψ), mappingCylinder_bottom hψ]
    exact Prod.ext rfl (Subtype.ext (show (-1 : ℝ) = (-1 - 1) / 2 by norm_num))
  · have e : (rimPoint p : standardSurface g) = rimPoint q := Subtype.ext (by
      show (p : Space) - (p : Space) 2 • vertical = (q : Space) - (q : Space) 2 • vertical
      ext l; fin_cases l <;> simp [vertical, h0, h1])
    rw [mappingCylinder_side (hφ.trans hψ), mappingCylinder_side hφ, e]
    refine Prod.ext (hψ _ (max_abs_rimPoint q)).symm (Subtype.ext ?_)
    show (p : Space) 2 = ((q : Space) 2 + 1) / 2
    rw [h2]; ring
  · have e : (rimPoint p : standardSurface g) = rimPoint q := Subtype.ext (by
      show (p : Space) - (p : Space) 2 • vertical = (q : Space) - (q : Space) 2 • vertical
      ext l; fin_cases l <;> simp [vertical, h0, h1])
    rw [mappingCylinder_side (hφ.trans hψ), mappingCylinder_side hψ, e]
    refine Prod.ext rfl (Subtype.ext ?_)
    show (p : Space) 2 = ((q : Space) 2 - 1) / 2
    rw [h2]; ring

/-- The cylinder of the identity is the product. -/
theorem equivalent_mappingCylinder_refl :
    (mappingCylinder (Homeomorph.refl (standardSurface g)) FixesRim.refl).Equivalent
      (Cobordism.identity g) := by
  refine equivalent_of_homeomorph (Homeomorph.refl _) fun p => ?_
  rcases p.2 with (⟨x, hx, e⟩ | hs) | ⟨x, hx, e⟩
  · rw [show p = modelTop g g ⟨x, hx⟩ from Subtype.ext e.symm]
    exact (Cobordism.identity g).reparametrise_top _ FixesRim.refl ⟨x, hx⟩
  · exact (Cobordism.identity g).reparametrise_side _ FixesRim.refl ⟨p, hs⟩
  · rw [show p = modelBottom g g ⟨x, hx⟩ from Subtype.ext e.symm]
    exact (Cobordism.identity g).reparametrise_bottom _ FixesRim.refl ⟨x, hx⟩

/-- **The cylinder remembers `φ` up to homotopy relative to the rim.** -/
theorem Equivalent.exists_homotopy {hφ : FixesRim φ} {hψ : FixesRim ψ}
    (h : (mappingCylinder φ hφ).Equivalent (mappingCylinder ψ hψ)) :
    ∃ H : C(I × standardSurface g, standardSurface g),
      (∀ x, H (0, x) = φ x) ∧ (∀ x, H (1, x) = ψ x) ∧
        ∀ t, ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → H (t, x) = x := by
  obtain ⟨F, hF, -⟩ := h
  let lvl : I → Icc (-1 : ℝ) 1 := fun t =>
    ⟨2 * (t : ℝ) - 1, by linarith [t.2.1], by linarith [t.2.2]⟩
  let G : C(standardSurface g × Icc (-1 : ℝ) 1, standardSurface g × Icc (-1 : ℝ) 1) :=
    ⟨F, F.continuous⟩
  let H : C(I × standardSurface g, standardSurface g) :=
    ⟨fun z => (G (φ z.2, lvl z.1)).1, continuous_fst.comp (G.continuous.comp
      ((φ.continuous.comp continuous_snd).prodMk
        ((by fun_prop : Continuous lvl).comp continuous_fst)))⟩
  refine ⟨H, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · have e : G ((mappingCylinder φ hφ).bottom (φ x)) = (mappingCylinder ψ hψ).bottom (φ x) :=
      hF _
    rw [mappingCylinder_bottom, mappingCylinder_bottom] at e
    exact (congrArg (fun t => (G (φ x, t)).1)
      (Subtype.ext (show (2 * (0 : ℝ) - 1) = -1 by norm_num))).trans (congrArg Prod.fst e)
  · have e : G ((mappingCylinder φ hφ).top x) = (mappingCylinder ψ hψ).top x := hF _
    rw [mappingCylinder_top, mappingCylinder_top] at e
    exact (congrArg (fun t => (G (φ x, t)).1)
      (Subtype.ext (show (2 * (1 : ℝ) - 1) = 1 by norm_num))).trans (congrArg Prod.fst e)
  · have hz : (x : Space) 2 = 0 := apply_two_of_rim x.2 hx
    have hl : |(2 * (t : ℝ) - 1)| ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    let p : sideFaces := ⟨(x : Space) + (2 * (t : ℝ) - 1) • vertical,
      by simpa [vertical] using hx, by simpa [vertical, hz] using hl⟩
    have hp : ((p : Space) 2) = 2 * (t : ℝ) - 1 := by simp [p, vertical, hz]
    have hr : (rimPoint p : standardSurface g) = x := Subtype.ext (by
      show (p : Space) - (p : Space) 2 • vertical = x
      rw [hp]; exact add_sub_cancel_right _ _)
    have hv : (⟨(p : Space) 2, abs_le.1 p.2.2⟩ : Icc (-1 : ℝ) 1) = lvl t := Subtype.ext hp
    have e : G ((mappingCylinder φ hφ).side p) = (mappingCylinder ψ hψ).side p := hF _
    rw [mappingCylinder_side, mappingCylinder_side, hr, hv] at e
    show (G (φ x, lvl t)).1 = x
    rw [hφ x hx, e]

/-- **The cylinder remembers the action of `φ` in first homology.** -/
theorem Equivalent.firstHomologyMap_eq {hφ : FixesRim φ} {hψ : FixesRim ψ}
    (h : (mappingCylinder φ hφ).Equivalent (mappingCylinder ψ hψ)) :
    firstHomologyMap (φ : C(standardSurface g, standardSurface g)) =
      firstHomologyMap (ψ : C(standardSurface g, standardSurface g)) := by
  obtain ⟨H, h0, h1, -⟩ := h.exists_homotopy
  exact congrArg ModuleCat.Hom.hom (AlgebraicTopology.singularHomologyFunctor_map_eq_of_homotopic
    _ 1 ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := h1 }⟩)

/-- The ends of a mapping cylinder in first homology. -/
theorem firstHomologyMap_mappingCylinder (hφ : FixesRim φ) :
    firstHomologyMap (mappingCylinder φ hφ).top =
        (firstHomologyMap (Cobordism.identity g).top).comp
          (firstHomologyMap (φ : C(standardSurface g, standardSurface g))) ∧
      firstHomologyMap (mappingCylinder φ hφ).bottom =
        firstHomologyMap (Cobordism.identity g).top := by
  constructor
  · refine LinearMap.ext fun a => ?_
    exact (congrArg (fun u => firstHomologyMap u a) (ContinuousMap.ext fun x =>
      (Cobordism.identity g).reparametrise_top φ hφ x :
      (mappingCylinder φ hφ).top = (Cobordism.identity g).top.comp
        (φ : C(standardSurface g, standardSurface g)))).trans
      (integralH1.map_comp_apply _ _ a)
  · rw [(firstHomologyMap_identity_ends g).2.2]
    exact congrArg (fun u => firstHomologyMap u)
      (ContinuousMap.ext fun x => (Cobordism.identity g).reparametrise_bottom φ hφ x)

/-- **A mapping cylinder is Lagrangian exactly when the homeomorphism carries the Lagrangian into
itself.** -/
theorem isLagrangian_mappingCylinder_iff (hφ : FixesRim φ) :
    (mappingCylinder φ hφ).IsLagrangian ↔
      (surfaceLagrangian g).map (firstHomologyMap (φ : C(standardSurface g, standardSurface g))) ≤
        surfaceLagrangian g := by
  obtain ⟨et, eb⟩ := firstHomologyMap_mappingCylinder hφ
  have ht : Function.Bijective (firstHomologyMap (Cobordism.identity g).top) :=
    (firstHomologyMap_identity_ends g).1
  have hb : Function.Bijective
      (firstHomologyMap (φ : C(standardSurface g, standardSurface g))) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso
      (AlgebraicTopology.singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 φ).hom
  rw [Cobordism.IsLagrangian, et, eb]
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, hc, e⟩ := h.2 ⟨a, ha, rfl⟩
    exact ht.1 e ▸ hc
  · refine eq_top_iff.2 fun y _ => Submodule.mem_sup_right ?_
    exact (ht.comp hb).2 y
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, h ⟨a, ha, rfl⟩, rfl⟩

/-- The cylinder of a homeomorphism acting trivially in first homology is a homology cylinder. -/
theorem isHomologyCylinder_mappingCylinder (hφ : FixesRim φ)
    (h : firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id) :
    (mappingCylinder φ hφ).IsHomologyCylinder := by
  obtain ⟨et, eb⟩ := firstHomologyMap_mappingCylinder hφ
  rw [h, LinearMap.comp_id] at et
  have ht := (firstHomologyMap_identity_ends g).1
  exact ⟨by rw [et]; exact ht, by rw [eb]; exact ht, et.trans eb.symm⟩

end Cobordism

open Windings in
/-- A homeomorphism fixing the rim which moves the Lagrangian, for positive genus. -/
theorem exists_not_map_surfaceLagrangian_le (i : Fin g) :
    ∃ φ : standardSurface g ≃ₜ standardSurface g, FixesRim φ ∧
      ¬ (surfaceLagrangian g).map
          (firstHomologyMap (φ : C(standardSurface g, standardSurface g))) ≤
        surfaceLagrangian g := by
  obtain ⟨B, hoff, hband⟩ := exists_bandTurn g
  refine ⟨B, fun x hx => hoff x (rim_mem_offBand hx), fun h => ?_⟩
  have h2 := winding_alongMap_eq_zero i
    (h ⟨_, firstHomologyMap_handlebodyInclusion_meridianClass i, rfl⟩)
  rw [← winding_comp_apply] at h2
  exact one_ne_zero ((winding_bandTurn_meridianClass i hoff hband).symm.trans h2)

/-- The twist of a handle acts on first homology otherwise than the identity. -/
theorem firstHomologyMap_handleTwist_ne (i : Fin g) :
    firstHomologyMap (handleTwist i : C(standardSurface g, standardSurface g)) ≠
      firstHomologyMap (ContinuousMap.id (standardSurface g)) := fun h => by
  refine HandleTwist.angleMap_moves i ?_
  rw [h]
  exact congrArg _ (LinearMap.congr_fun integralH1.map_id (parallelClass i))

end FiniteTypeFoundations

end
