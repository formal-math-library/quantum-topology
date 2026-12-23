/-
Stacks on the handlebodies and isotopic mapping cylinders.
-/
import Canon.FiniteTypeFoundations.Cobordism.Composition
import Canon.Lemmas.FiniteTypeFoundations.CobordismClassLaws
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCylinders
import Canon.Lemmas.FiniteTypeFoundations.Examples.LagrangianCups
import Canon.Lemmas.FiniteTypeFoundations.Examples.Reparametrise
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingLagrangian

/-!
# Stacks on the handlebodies

The handlebody `C₀^g` has one class as a cobordism from `F_g` to `F₀`, for `g = 0` the unit.
A mapping cylinder stacked on a cobordism reparametrises its top, so one that moves the kernel
`A_g` does not fix the class of the handlebody.  Isotopic homeomorphisms have equivalent cylinders,
and in a Lagrangian cobordism the bottom meridians and the top parallels form a basis.

## Main results

* `FiniteTypeFoundations.Cobordism.IsCap`, `IsCap.equivalent`, `exists_isCap`,
  `IsCap.equivalent_identity`.
* `FiniteTypeFoundations.Cobordism.IsCap.map_le_of_comp_mappingCylinder`.
* `FiniteTypeFoundations.Cobordism.equivalent_mappingCylinder_of_isotopy`.
* `FiniteTypeFoundations.Cobordism.IsLagrangian.bijective_meridians_parallels`.
-/

open Set Topology SingularHomology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

namespace Cobordism

/-- The cobordism `M` from `F_g` to `F₀` is the handlebody `C₀^g` with its standard
parametrisation. -/
def IsCap (M : Cobordism g 0) : Prop :=
  ∃ e : M.carrier ≃ₜ standardHandlebody g, ∀ p, (e (M.param p) : Space) = p - vertical

/-- The handlebody is a cobordism. -/
theorem exists_isCap (g : ℕ) : ∃ M : Cobordism g 0, M.IsCap :=
  exists_capCobordism g

/-- The handlebody has one class. -/
theorem IsCap.equivalent {M N : Cobordism g 0} (hM : M.IsCap) (hN : N.IsCap) :
    M.Equivalent N := by
  obtain ⟨e, he⟩ := hM
  obtain ⟨e', he'⟩ := hN
  exact equivalent_of_homeomorph (e.trans e'.symm) fun p =>
    e'.injective ((e'.apply_symm_apply _).trans (Subtype.ext ((he p).trans (he' p).symm)))

/-- Without handles the handlebody is the unit. -/
theorem IsCap.equivalent_identity {M : Cobordism 0 0} (hM : M.IsCap) :
    M.Equivalent (Cobordism.identity 0) := by
  obtain ⟨e, he⟩ := hM
  let t : standardHandlebody 0 ≃ₜ standardCube :=
    (Homeomorph.addRight vertical).subtype fun q => by
      show q ∈ standardHandlebody 0 ↔ q + vertical ∈ standardCube
      constructor
      · rintro ⟨h0, h1, h | ⟨-, i, -⟩⟩
        · exact ⟨by simpa [vertical] using h0, by simpa [vertical] using h1,
            abs_le.2 ⟨by simp [vertical]; linarith [h.1], by simp [vertical]; linarith [h.2]⟩⟩
        · exact i.elim0
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨a, b⟩ := abs_le.1 h2
        simp [vertical] at a b
        exact ⟨by simpa [vertical] using h0, by simpa [vertical] using h1,
          Or.inl ⟨by linarith, by linarith⟩⟩
  exact (equivalent_of_homeomorph (N := cubeCobordism) (e.trans t) fun p => Subtype.ext
    (show (e (M.param p) : Space) + vertical = p by rw [he p, sub_add_cancel])).trans
    identity_zero_equivalent_cube.symm

end Cobordism

/-- If the cylinder of `φ` fixes the class of the handlebody, `φ` keeps the kernel `A_g`. -/
theorem Cobordism.IsCap.map_le_of_comp_mappingCylinder {C : Cobordism g 0} (hC : C.IsCap)
    {φ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ)
    (h : CobordismClass.comp (CobordismClass.mk (Cobordism.mappingCylinder φ hφ))
      (CobordismClass.mk C) = CobordismClass.mk C) :
    (surfaceLagrangian g).map (firstHomologyMap (φ : C(standardSurface g, standardSurface g))) ≤
      surfaceLagrangian g := by
  rw [CobordismClass.comp_mappingCylinder_mk hφ] at h
  obtain ⟨F, hF, -⟩ := Cobordism.equivalent_of_mk_eq h
  obtain ⟨e, he⟩ := hC
  let k : C(standardHandlebody g, standardHandlebody g) :=
    ⟨fun v => e (F (e.symm v)), e.continuous.comp (F.continuous.comp e.symm.continuous)⟩
  have het : ∀ x, e (C.top x) = handlebodyInclusion g x := fun x =>
    Subtype.ext ((he _).trans (add_sub_cancel_right (x : Space) vertical))
  have key : k.comp ((handlebodyInclusion g).comp
      (φ : C(standardSurface g, standardSurface g))) = handlebodyInclusion g := by
    refine ContinuousMap.ext fun x => ?_
    show e (F (e.symm (handlebodyInclusion g (φ x)))) = _
    rw [← het, e.symm_apply_apply, ← C.reparametrise_top φ hφ x, ← het x]
    exact congrArg e (hF _)
  rintro _ ⟨a, ha, rfl⟩
  have hk : Function.Injective (firstHomologyMap k) := Function.LeftInverse.injective
    (g := firstHomologyMap (⟨fun v => e (F.symm (e.symm v)),
      e.continuous.comp (F.symm.continuous.comp e.symm.continuous)⟩ :
      C(standardHandlebody g, standardHandlebody g)))
    (fun y => firstHomologyMap_leftInverse (u := k) (fun v => by
      show e (F.symm (e.symm (e (F (e.symm v))))) = v
      rw [e.symm_apply_apply]
      exact (congrArg e (F.symm_apply_apply _)).trans (e.apply_symm_apply v)) y)
  refine hk ?_
  rw [map_zero, ← firstHomologyMap_comp_apply, ← firstHomologyMap_comp_apply,
    ContinuousMap.comp_assoc, key]
  exact ha

namespace Cobordism

variable {φ ψ : standardSurface g ≃ₜ standardSurface g}

/-- **Isotopic homeomorphisms have equivalent mapping cylinders.** -/
theorem equivalent_mappingCylinder_of_isotopy (hφ : FixesRim φ) (hψ : FixesRim ψ)
    (H : C(I × standardSurface g, standardSurface g))
    (hH : ∀ t, Function.Bijective fun x => H (t, x))
    (h0 : ∀ x, H (0, x) = φ x) (h1 : ∀ x, H (1, x) = ψ x)
    (hrim : ∀ t, ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 →
      H (t, x) = x) :
    (mappingCylinder φ hφ).Equivalent (mappingCylinder ψ hψ) := by
  let τ : Icc (-1 : ℝ) 1 → I := fun s =>
    ⟨((s : ℝ) + 1) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
  let K : standardSurface g × Icc (-1 : ℝ) 1 → standardSurface g × Icc (-1 : ℝ) 1 :=
    fun z => (H (τ z.2, φ.symm z.1), z.2)
  have hK : Continuous K := (H.continuous.comp (((by fun_prop : Continuous τ).comp
    continuous_snd).prodMk (φ.symm.continuous.comp continuous_fst))).prodMk continuous_snd
  have hbij : Function.Bijective K := by
    refine ⟨fun a b e => ?_, fun z => ?_⟩
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      have e₂' : a.2 = b.2 := e₂
      exact Prod.ext (φ.symm.injective ((hH (τ a.2)).1 (by
        simpa [K, e₂'] using e₁))) e₂'
    · obtain ⟨y, hy⟩ := (hH (τ z.2)).2 z.1
      exact ⟨(φ y, z.2), Prod.ext (by simpa [K] using hy) rfl⟩
  have : CompactSpace (mappingCylinder φ hφ).carrier := (mappingCylinder φ hφ).compactSpace
  have : T2Space (mappingCylinder ψ hψ).carrier :=
    (mappingCylinder ψ hψ).isTopologicalManifold.2.1
  refine equivalent_of_homeomorph (M := mappingCylinder φ hφ) (N := mappingCylinder ψ hψ)
    (Continuous.homeoOfEquivCompactToT2 (X := standardSurface g × Icc (-1 : ℝ) 1) (Y := standardSurface g × Icc (-1 : ℝ) 1) (f := Equiv.ofBijective K hbij) hK) fun p => ?_
  show K ((mappingCylinder φ hφ).param p) = (mappingCylinder ψ hψ).param p
  rcases p.2 with (⟨x, hx, e⟩ | hs) | ⟨x, hx, e⟩
  · rw [show p = modelTop g g ⟨x, hx⟩ from Subtype.ext e.symm]
    show K ((mappingCylinder φ hφ).top _) = (mappingCylinder ψ hψ).top _
    rw [mappingCylinder_top, mappingCylinder_top]
    refine Prod.ext ?_ rfl
    show H (τ _, φ.symm (φ _)) = _
    rw [φ.symm_apply_apply, show τ ⟨1, by norm_num⟩ = 1 from Subtype.ext (by norm_num [τ]), h1]
  · show K ((mappingCylinder φ hφ).side ⟨p, hs⟩) = (mappingCylinder ψ hψ).side ⟨p, hs⟩
    rw [mappingCylinder_side, mappingCylinder_side]
    refine Prod.ext ?_ rfl
    show H (τ _, φ.symm _) = _
    rw [FixesRim.symm hφ _ (max_abs_rimPoint _), hrim _ _ (max_abs_rimPoint _)]
  · rw [show p = modelBottom g g ⟨x, hx⟩ from Subtype.ext e.symm]
    show K ((mappingCylinder φ hφ).bottom _) = (mappingCylinder ψ hψ).bottom _
    rw [mappingCylinder_bottom, mappingCylinder_bottom]
    refine Prod.ext ?_ rfl
    show H (τ _, φ.symm _) = _
    rw [show τ ⟨-1, by norm_num⟩ = 0 from Subtype.ext (by norm_num [τ]), h0, φ.apply_symm_apply]

open Windings HandleTwist in
/-- **Condition (1′)**: in a Lagrangian cobordism `A_f` through the bottom and `B_g` through the
top give the whole first homology freely. -/
theorem IsLagrangian.bijective_meridians_parallels {M : Cobordism g f} (hM : M.IsLagrangian) :
    Function.Bijective fun p : surfaceLagrangian f × surfaceComplement g =>
      firstHomologyMap M.bottom p.1 + firstHomologyMap M.top p.2 := by
  have hB : ∀ y ∈ surfaceComplement g,
      y = -∑ i, winding (alongMap i) y • loopClassInt (betaLoop i) := by
    intro y hy
    have hang : ∀ k, winding (angleMap k) y = 0 := fun k => by
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
      simp [map_sum, core_parallelClass]
    refine eq_neg_of_add_eq_zero_left (eq_zero_of_windings (fun j => ?_) fun j => ?_)
    · simp [map_sum, core_betaLoop, hang]
    · simp [map_sum, along_betaLoop]
  refine ⟨fun p q e => ?_, fun y => ?_⟩
  · obtain ⟨T, hT, hTM⟩ := hM.exists_presents_isHomologyCube
    set a : firstHomology (standardSurface f) := (p.1 : firstHomology (standardSurface f)) - q.1
      with ha
    set b : firstHomology (standardSurface g) := (p.2 : firstHomology (standardSurface g)) - q.2
      with hb
    have haA : a ∈ surfaceLagrangian f := Submodule.sub_mem _ p.1.2 q.1.2
    have hbB : b ∈ surfaceComplement g := Submodule.sub_mem _ p.2.2 q.2.2
    have h0 : firstHomologyMap M.bottom a + firstHomologyMap M.top b = 0 := by
      rw [ha, hb, map_sub, map_sub, sub_add_sub_comm, sub_eq_zero]
      exact e
    have hz := hTM.meridianClass_independent hT
      (Sum.elim (fun i => -winding (alongMap i) b) fun i => winding (angleMap i) a) (by
        rw [eq_sum_alphaLoop_of_mem haA, hB b hbB, map_neg, map_sum, map_sum] at h0
        rw [Fintype.sum_sum_type, ← h0, add_comm]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).symm) ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_zsmul, ← neg_zsmul]; rfl)
    have ha0 : a = 0 := by
      rw [eq_sum_alphaLoop_of_mem haA]
      exact Finset.sum_eq_zero fun i _ => by
        rw [show winding (angleMap i) a = 0 from hz (.inr i), zero_zsmul]
    have hb0 : b = 0 := by
      rw [hB b hbB, neg_eq_zero]
      exact Finset.sum_eq_zero fun i _ => by
        rw [show winding (alongMap i) b = 0 from neg_eq_zero.1 (hz (.inl i)), zero_zsmul]
    exact Prod.ext (Subtype.ext (sub_eq_zero.1 ha0)) (Subtype.ext (sub_eq_zero.1 hb0))
  · obtain ⟨u, ⟨a, ha, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ :=
      Submodule.mem_sup.1 (hM.1.ge (Submodule.mem_top (x := y)))
    set S := ∑ i, winding (alongMap i) x • parallelClass i with hS
    have hA : x + S ∈ surfaceLagrangian g := Windings.mem_surfaceLagrangian_iff.2 fun i => by
      simp [hS, map_sum, along_parallelClass]
    obtain ⟨c, hc, ec⟩ := hM.2 (Submodule.mem_map_of_mem hA)
    refine ⟨(⟨a + c, Submodule.add_mem _ ha hc⟩, ⟨-S, Submodule.neg_mem _ (Submodule.sum_mem _
      fun i _ => zsmul_mem (Submodule.subset_span (mem_range_self i)) _)⟩), ?_⟩
    show firstHomologyMap M.bottom (a + c) + firstHomologyMap M.top (-S) = _
    rw [map_add, ec, map_add, map_neg]
    abel

end Cobordism

end FiniteTypeFoundations

end
