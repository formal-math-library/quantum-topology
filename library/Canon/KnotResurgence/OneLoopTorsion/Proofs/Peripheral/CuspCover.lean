/-
The cusp system of a complete structure on the interior of an ideal triangulation.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.Interior
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Peripheral.Injective
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspSystem
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Transfer

/-!
# The cusp system of a complete structure

For a complete structure of finite volume on the interior of an oriented ideal triangulation
whose torus holonomies fix vectors, the coordinates of the cusps form a cusp system of the group:
their horoballs lie over disjoint ends and, with a compact set, meet every orbit.

## Main results

* `SpineCalculus.Peripheral.pslIsometry_mem`: holonomies of all loops lie in the group.
* `SpineCalculus.Peripheral.exists_isCuspSystem`: the cusp system, with the loops of the tori.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.UpperHalfSpace
open Set Topology Matrix SpineCalculus.InfinitesimalRigidity
open scoped MatrixGroups

namespace SpineCalculus.Peripheral

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
variable (S : CompleteStructure (Interior T)) {x₀ : Interior T}
  (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)

/-- The loops of the space deform into its interior, so their holonomies lie in the group. -/
theorem pslIsometry_mem (hO : T.IsOrientedIdeal)
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map incl x₀))) (g : FundamentalGroup M x₀) :
    pslIsometry (ρ g) ∈ S.Γ := by
  obtain ⟨e, he⟩ := InfinitesimalRigidity.exists_holonomyEquiv S hρ
  obtain ⟨g', rfl⟩ := InfinitesimalRigidity.surjective_map_of_deformation (pushInward hO)
    (pushInward_zero hO) (fun s z hz => pushInward_mem hO s z hz) x₀ g
  exact (he g').symm ▸ (e g').2

/-- Multiples of translations are powers in a coordinate. -/
theorem cuspTranslation_zsmul (H : SL(2, ℂ)) (l : ℂ) (n : ℤ) :
    cuspTranslation H (n • l) = cuspTranslation H l ^ n := by
  induction n using Int.induction_on with
  | zero =>
    refine IsometryEquiv.ext fun p => ?_
    rw [← (moebius H).apply_inv_self p, cuspTranslation_apply, zpow_zero]
    exact congrArg (moebius H) (UpperHalfSpace.ext (by simp) (by simp))
  | succ n ih => rw [_root_.zpow_add_one, ← ih, add_smul, one_smul, cuspTranslation_add]
  | pred n ih =>
    rw [_root_.zpow_sub_one, ← ih, eq_mul_inv_iff_mul_eq, ← cuspTranslation_add, sub_smul,
      one_smul, sub_add_cancel]

/-- A loop moved to another point of its torus has a conjugate class. -/
theorem exists_conjugateLoop_eq {h : T.Cusp} {y y' : M} (hI : ∀ t a, T.ideal t a)
    (hy : y ∈ T.cuspTorus h) (hy' : y' ∈ T.cuspTorus h)
    (c : Path.Homotopic.Quotient (x₀ : M) y) (c' : Path.Homotopic.Quotient (x₀ : M) y')
    (η : Path y' y') (hη : ∀ u, η u ∈ T.cuspTorus h) :
    ∃ (η' : Path y y) (k : FundamentalGroup M x₀), (∀ u, η' u ∈ T.cuspTorus h) ∧
      conjugateLoop c' η = k * conjugateLoop c η' * k⁻¹ := by
  obtain ⟨σ, hσ⟩ := (isPathConnected_cuspTorus hI h).joinedIn y hy y' hy'
  let d : Path.Homotopic.Quotient (x₀ : M) y' := c.trans (Path.Homotopic.Quotient.mk σ)
  refine ⟨(σ.trans η).trans σ.symm,
    FundamentalGroup.fromPath ((c'.trans d.symm).symm), fun u => ?_, ?_⟩
  · simp only [Path.trans_apply, Path.symm_apply]
    split_ifs <;> first | exact hσ _ | exact hη _
  · have e : conjugateLoop c ((σ.trans η).trans σ.symm) = conjugateLoop d η := by
      simp only [conjugateLoop, d, quotient_symm_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
    rw [e, conjugateLoop_eq_conj c' d η]
    refine congrArg _ (eq_inv_of_mul_eq_one_right ?_)
    show FundamentalGroup.fromPath ((c'.trans d.symm).trans (c'.trans d.symm).symm) = 1
    rw [Path.Homotopic.Quotient.trans_symm]
    rfl

/-- **The cusps form a cusp system**, and the loops of each torus are its translations up to
conjugation in the group. -/
theorem exists_isCuspSystem (hO : T.IsOrientedIdeal) (hvol : S.volume < ⊤)
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map incl x₀)))
    (hfix : ∀ (h : T.Cusp) (y : M) (c : Path.Homotopic.Quotient (x₀ : M) y), y ∈ T.cuspTorus h →
      ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ η : Path y y, (∀ u, η u ∈ T.cuspTorus h) →
        ∀ A : SL(2, ℂ), (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
            ρ (conjugateLoop c η) →
          (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = w ∨
            (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = -w) :
    ∃ (H : T.Cusp → SL(2, ℂ)) (ht : T.Cusp → ℝ), IsCuspSystem S.Γ H ht ∧
      ∀ (h : T.Cusp) (y : M), y ∈ T.cuspTorus h → ∀ (c : Path.Homotopic.Quotient (x₀ : M) y)
        (η : Path y y), (∀ u, η u ∈ T.cuspTorus h) → ∃ g ∈ S.Γ, ∃ l : ℂ,
          pslIsometry (ρ (conjugateLoop c η)) = g * cuspTranslation (H h) l * g⁻¹ := by
  have hI : ∀ t a, T.ideal t a := hO.1
  have hne : ∀ h, ∃ y : T.truncationSurface, (y : M) ∈ T.cuspTorus h := fun h =>
    let ⟨y, hy⟩ := (isPathConnected_cuspTorus hI h).nonempty
    ⟨⟨y, (iUnion_cuspTorus hI).subset (Set.mem_iUnion.2 ⟨h, hy⟩)⟩, hy⟩
  choose y hy using hne
  choose c H a b ht ε hab hht hε htrans hreal hend hprec hdeep _ using fun h =>
    exists_cuspCoordinate hI S ρ hvol hρ (y h) (hy h) fun c => hfix h (y h) c (hy h)
  have hmem : ∀ h, ∀ l : ℂ, l = a h ∨ l = b h → cuspTranslation (H h) l ∈ S.Γ := fun h l hl => by
    obtain ⟨η, -, hη⟩ := hreal h l hl
    exact show moebius (H h) * translation l * (moebius (H h))⁻¹ ∈ S.Γ from
      hη ▸ pslIsometry_mem S ρ hO hρ _
  refine ⟨H, ht, ⟨hht, fun h h' g hg p hp hgp => ?_, fun h => ?_, ?_⟩,
    fun h z hz d η hη => ?_⟩
  · -- a common point of two horoballs lies over both tori
    have h1 := (hend h p hp).2
    have h2 := (hend h' _ hgp).2
    rw [IsometryEquiv.apply_inv_self, S.proj_apply_of_mem hg] at h2
    have e : h = h' := by_contra fun hne =>
      Set.disjoint_left.1 (pairwise_disjoint_cuspTorus hI hne) h1 h2
    subst e
    exact ⟨rfl, hprec h g hg p hp hgp⟩
  · refine ⟨Metric.closedBall 0 (‖a h‖ + ‖b h‖), isCompact_closedBall _ _, fun z => ?_⟩
    obtain ⟨m, n, hmn⟩ := exists_int_norm_sub_le (hab h) z
    refine ⟨(-m) • a h + (-n) • b h, ?_, mem_closedBall_zero_iff.2 ?_⟩
    · rw [cuspTranslation_add, cuspTranslation_zsmul, cuspTranslation_zsmul]
      exact mul_mem (zpow_mem (hmem h _ (Or.inl rfl)) _) (zpow_mem (hmem h _ (Or.inr rfl)) _)
    · rwa [show z + ((-m) • a h + (-n) • b h) = z - ((m : ℂ) * a h + (n : ℂ) * b h) by
        rw [neg_smul, neg_smul, ← zsmul_eq_mul, ← zsmul_eq_mul]; abel]
  · -- a depth common to all cusps
    obtain ⟨e, he, he6, hel⟩ : ∃ e > 0, e ≤ 1 / 12 ∧ ∀ h, e < ε h := by
      obtain ⟨δ, hδ, hδ1, hδl⟩ := (Set.finite_univ (α := T.Cusp)).exists_pos_forall_le_of_pos
        (f := ε) fun h _ => hε h
      exact ⟨min (δ / 2) (1 / 12), lt_min (half_pos hδ) (by norm_num), min_le_right _ _,
        fun h => (min_le_left _ _).trans_lt ((half_lt_self hδ).trans_le (hδl h trivial))⟩
    -- the points below the depth form a compact set
    have := TuraevViro.GluedTetrahedra.compactSpace T
    have hC : IsCompact {x : Interior T | level T (x : M) ≤ 2 / 3 - e} := by
      rw [Subtype.isCompact_iff]
      have himg : Subtype.val '' {x : Interior T | level T (x : M) ≤ 2 / 3 - e} =
          {x : M | level T x ≤ 2 / 3 - e} := by
        refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx => hx) fun x hx => ?_
        refine ⟨⟨x, fun hs => ?_⟩, hx, rfl⟩
        rw [iUnion_cuspTorus hI, mem_truncationSurface_iff hI] at hs
        have hx' : level T x ≤ 2 / 3 - e := hx
        linarith
      rw [himg]
      exact (isClosed_le (continuous_level T) continuous_const).isCompact
    -- a compact set over it
    choose q hq using fun x : Interior T => S.proj_surj x
    obtain ⟨F, hF⟩ := hC.elim_finite_subcover
      (fun x : Interior T => S.proj '' Metric.ball (q x) 1)
      (fun x => S.proj_isOpenMap _ Metric.isOpen_ball) fun x _ =>
        Set.mem_iUnion.2 ⟨x, q x, Metric.mem_ball_self one_pos, hq x⟩
    refine ⟨⋃ x ∈ F, Metric.closedBall (q x) 1,
      F.finite_toSet.isCompact_biUnion fun x _ => isCompact_closedBall _ _, fun p => ?_⟩
    rcases le_or_gt (level T (S.proj p : M)) (2 / 3 - e) with hl | hl
    · obtain ⟨x, hx, v, hv, hvp⟩ := Set.mem_iUnion₂.1 (hF hl)
      obtain ⟨g, hg, hgp⟩ := S.proj_eq_iff_exists_mem.1 hvp.symm
      exact ⟨g, hg, Or.inl (Set.mem_iUnion₂.2
        ⟨x, hx, hgp ▸ Metric.ball_subset_closedBall hv⟩)⟩
    · have hr : (S.proj p : M) ∈ Set.range (collar hI) := by
        rw [range_collar]
        exact lt_trans (by linarith) hl
      obtain ⟨h, hh⟩ := Set.mem_iUnion.1
        ((iUnion_cuspTorus hI).symm.subset (retract_mem hI ⟨_, hr⟩))
      obtain ⟨v, hv, hvp⟩ := hdeep h _ ⟨hr, hh⟩ (lt_trans (by linarith [hel h]) hl)
      obtain ⟨g, hg, hgp⟩ := S.proj_eq_iff_exists_mem.1 hvp.symm
      refine ⟨g, hg, Or.inr ⟨h, ?_⟩⟩
      rwa [hgp, IsometryEquiv.inv_apply_self]
  · obtain ⟨η', k, hη', e⟩ := exists_conjugateLoop_eq hI (hy h) hz (c h) d η hη
    obtain ⟨l, hl⟩ := htrans h η' hη'
    refine ⟨_, pslIsometry_mem S ρ hO hρ k, l, ?_⟩
    rw [e, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hl]
    rfl

end SpineCalculus.Peripheral

end
