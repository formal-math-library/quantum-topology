import Canon.CobordismLurie.TopologicalEquivariant.Proofs.Counit
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.DiscExtension
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.PathFibration
import Canon.Lemmas.CobordismLow.Equivariant.SimplexLift

/-!
# Lifting paths relative to the sphere in a principal bundle

A homotopy on a closed disc in the base of a principal bundle lifts with given start and given
lift on the sphere: two lifts differ on the start and the sphere by a map to the group, which
extends by the retraction of the cylinder. So a disc in the bundle with, on the sphere, paths
ending over the realisation extends to such paths once this holds in the base.

## Main results

* `CobordismLurie.TopEq.exists_bundle_extension`: relative homotopy lifting.
* `CobordismLurie.TopEq.exists_pathsOver_extension`: extension of paths.
-/

open CategoryTheory Simplicial HigherCat HigherBord Metric Topology Set CobordismLow

open scoped unitInterval

noncomputable section

namespace CobordismLurie.TopEq

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cylinder on a closed ball retracts onto the union of its bottom and the cylinder on the
sphere. -/
theorem exists_cylinder_retraction :
    ∃ r : C(closedBall (0 : V) 1 × I, closedBall (0 : V) 1 × I),
      (∀ q, ‖((r q).1 : V)‖ = 1 ∨ (r q).2 = 0) ∧
        (∀ q : closedBall (0 : V) 1 × I, ‖(q.1 : V)‖ = 1 ∨ q.2 = 0 → r q = q) := by
  let ρ : closedBall (0 : V) 1 × I → ℝ := fun q => max ‖(q.1 : V)‖ ((2 - (q.2 : ℝ)) / 2)
  have hρ0 : ∀ q, 0 < ρ q := fun q => lt_max_of_lt_right (by linarith [q.2.2.2])
  have hρ1 : ∀ q, ρ q ≤ 1 := fun q =>
    max_le (mem_closedBall_zero_iff.1 q.1.2) (by linarith [q.2.2.1])
  have hρc : Continuous ρ := (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).max
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div_const _)
  let d : closedBall (0 : V) 1 × I → closedBall (0 : V) 1 := fun q =>
    ⟨(ρ q)⁻¹ • (q.1 : V), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos (hρ0 q), inv_mul_le_one₀ (hρ0 q)]
      exact le_max_left _ _⟩
  let u : closedBall (0 : V) 1 × I → I := fun q =>
    ⟨2 - (2 - (q.2 : ℝ)) / ρ q, by
      have h1 : (2 - (q.2 : ℝ)) / ρ q ≤ 2 := by
        rw [div_le_iff₀ (hρ0 q)]
        linarith [show (2 - (q.2 : ℝ)) / 2 ≤ ρ q from le_max_right _ _]
      have h2 : 2 - (q.2 : ℝ) ≤ (2 - (q.2 : ℝ)) / ρ q :=
        le_div_self (by linarith [q.2.2.2]) (hρ0 q) (hρ1 q)
      exact ⟨by linarith, by linarith [q.2.2.2]⟩⟩
  have hc : Continuous fun q => (d q, u q) :=
    (((hρc.inv₀ fun q => (hρ0 q).ne').smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      ((continuous_const.sub
        ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div
          hρc fun q => (hρ0 q).ne')).subtype_mk _)
  refine ⟨⟨_, hc⟩, fun q => ?_, fun q hq => ?_⟩
  · rcases le_total ((2 - (q.2 : ℝ)) / 2) ‖(q.1 : V)‖ with h | h
    · left
      have hp : ρ q = ‖(q.1 : V)‖ := max_eq_left h
      show ‖(ρ q)⁻¹ • (q.1 : V)‖ = 1
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hρ0 q), ← hp,
        inv_mul_cancel₀ (hρ0 q).ne']
    · right
      refine Subtype.ext ?_
      show 2 - (2 - (q.2 : ℝ)) / ρ q = 0
      have h2 : (2 : ℝ) - q.2 ≠ 0 := by linarith [q.2.2.2]
      rw [show ρ q = (2 - (q.2 : ℝ)) / 2 from max_eq_right h]
      field_simp
      ring
  · have hρ : ρ q = 1 := by
      refine le_antisymm (hρ1 q) ?_
      rcases hq with hq | hq
      · exact hq.symm.le.trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        simp [hq]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (ρ q)⁻¹ • (q.1 : V) = q.1
      rw [hρ, inv_one, one_smul]
    · show 2 - (2 - (q.2 : ℝ)) / ρ q = q.2
      rw [hρ]
      ring

variable {G P X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [TopologicalSpace X] [MulAction G P] {π : P → X}

/-- **Relative homotopy lifting.** A homotopy of a closed disc in the base of a principal bundle
lifts with given start and given lift on the sphere. -/
theorem exists_bundle_extension [ContinuousSMul G P] (h : IsPrincipalBundle G π) {k : ℕ}
    (H : C(closedBall (0 : Fin k → ℝ) 1 × I, X))
    (p₀ : C(closedBall (0 : Fin k → ℝ) 1, P)) (hp₀ : ∀ x, π (p₀ x) = H (x, 0))
    (Γ : C(sphere (0 : Fin k → ℝ) 1 × I, P))
    (hΓ : ∀ s t, π (Γ (s, t)) = H (⟨s.1, sphere_subset_closedBall s.2⟩, t))
    (hΓ₀ : ∀ s, Γ (s, 0) = p₀ ⟨s.1, sphere_subset_closedBall s.2⟩) :
    ∃ L : C(closedBall (0 : Fin k → ℝ) 1 × I, P), (∀ q, π (L q) = H q) ∧
      (∀ x, L (x, 0) = p₀ x) ∧
      ∀ s t, L (⟨s.1, sphere_subset_closedBall s.2⟩, t) = Γ (s, t) := by
  classical
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : Fin k → ℝ) 1)
  obtain ⟨M, hM, hM₀, -⟩ := Bundle.exists_lift (fun b => let ⟨e, he, _⟩ := h b; ⟨e, he⟩) H p₀ hp₀
  let inc : C(sphere (0 : Fin k → ℝ) 1 × I, closedBall (0 : Fin k → ℝ) 1 × I) :=
    ⟨fun w => (⟨w.1.1, sphere_subset_closedBall w.1.2⟩, w.2),
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd⟩
  obtain ⟨g, hg⟩ := exists_continuous_smul_eq h (M.comp inc) Γ
    fun w => (hM _ _).trans (hΓ w.1 w.2).symm
  have hg₀ : ∀ s, g (s, 0) = 1 := fun s =>
    h.eq_one_of_smul_eq (p := M (inc (s, 0)))
      ((hg (s, 0)).trans ((hΓ₀ s).trans (hM₀ _).symm))
  obtain ⟨r, hr, hrfix⟩ := exists_cylinder_retraction (V := Fin k → ℝ)
  let c : closedBall (0 : Fin k → ℝ) 1 × I → G := fun q =>
    if hq : ‖((r q).1 : Fin k → ℝ)‖ = 1 then
      g (⟨(r q).1, mem_sphere_zero_iff_norm.2 hq⟩, (r q).2) else 1
  have hc1 : ∀ q (hq : ‖((r q).1 : Fin k → ℝ)‖ = 1),
      c q = g (⟨(r q).1, mem_sphere_zero_iff_norm.2 hq⟩, (r q).2) := fun q hq => dif_pos hq
  have hc0 : ∀ q, (r q).2 = 0 → c q = 1 := fun q hq => by
    by_cases h1 : ‖((r q).1 : Fin k → ℝ)‖ = 1
    · rw [hc1 q h1, hq, hg₀]
    · exact dif_neg h1
  have hcc : Continuous c := by
    refine LocallyFinite.continuous (f := fun b : Bool => cond b
      ({q | ‖((r q).1 : Fin k → ℝ)‖ = 1} : Set (closedBall (0 : Fin k → ℝ) 1 × I))
      {q | (r q).2 = 0}) (locallyFinite_of_finite _) ?_ ?_ ?_
    · exact eq_univ_of_forall fun q => mem_iUnion.2
        ((hr q).elim (fun hq => ⟨true, hq⟩) fun hq => ⟨false, hq⟩)
    · rintro (_ | _)
      · exact isClosed_eq (continuous_snd.comp r.continuous) continuous_const
      · exact isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp
          (continuous_fst.comp r.continuous))) continuous_const
    · rintro (_ | _)
      · exact continuousOn_const.congr fun q hq => hc0 q hq
      · rw [continuousOn_iff_continuous_domRestrict]
        have hc' : Continuous fun q : {q | ‖((r q).1 : Fin k → ℝ)‖ = 1} =>
            g (⟨(r q.1).1, mem_sphere_zero_iff_norm.2 q.2⟩, (r q.1).2) :=
          g.continuous.comp (((continuous_subtype_val.comp (continuous_fst.comp
            (r.continuous.comp continuous_subtype_val))).subtype_mk _).prodMk
              (continuous_snd.comp (r.continuous.comp continuous_subtype_val)))
        exact hc'.congr fun q => (hc1 q.1 q.2).symm
  refine ⟨⟨fun q => c q • M q, hcc.smul M.continuous⟩,
    fun q => (h.map_smul _ _).trans (hM q.1 q.2), fun x => ?_, fun s t => ?_⟩
  · show c (x, 0) • M (x, 0) = p₀ x
    rw [hc0 (x, 0) (by rw [hrfix (x, 0) (Or.inr rfl)]), one_smul, hM₀]
  · let q := inc (s, t)
    have hq : r q = q := hrfix q (Or.inl (mem_sphere_zero_iff_norm.1 s.2))
    show c q • M q = Γ (s, t)
    rw [hc1 q (by rw [hq]; exact mem_sphere_zero_iff_norm.1 s.2), ← hg (s, t)]
    exact congrArg (fun a => g a • M q) (Prod.ext
      (Subtype.ext (congrArg (fun q => (q.1 : Fin k → ℝ)) hq))
      (show (r q).2 = q.2 from congrArg Prod.snd hq))

/-- **Extending paths over the realisation.** If discs in the base with, on the sphere, paths to
marked points of the realisation extend to such paths, then so do discs in the bundle. -/
theorem exists_pathsOver_extension_of_disc_lift [ContinuousSMul G P] (h : IsPrincipalBundle G π)
    {k : ℕ} (p : C(closedBall (0 : Fin k → ℝ) 1, P))
    (w : C(sphere (0 : Fin k → ℝ) 1, PathsOver π))
    (hw : ∀ s, PathsOver.start π (w s) = p ⟨s.1, sphere_subset_closedBall s.2⟩)
    (hlift : ∀ (f : C(closedBall (0 : Fin k → ℝ) 1, X))
      (r : C(sphere (0 : Fin k → ℝ) 1, PathsTo (realisationMap X))),
      (∀ s, PathsTo.start (realisationMap X) (r s) = f ⟨s.1, sphere_subset_closedBall s.2⟩) →
      ∃ r' : C(closedBall (0 : Fin k → ℝ) 1, PathsTo (realisationMap X)),
        (∀ x, PathsTo.start (realisationMap X) (r' x) = f x) ∧
        ∀ s : sphere (0 : Fin k → ℝ) 1, r' ⟨s.1, sphere_subset_closedBall s.2⟩ = r s) :
    ∃ w' : C(closedBall (0 : Fin k → ℝ) 1, PathsOver π), (∀ x, PathsOver.start π (w' x) = p x) ∧
      ∀ s : sphere (0 : Fin k → ℝ) 1, w' ⟨s.1, sphere_subset_closedBall s.2⟩ = w s := by
  let Γ : C(sphere (0 : Fin k → ℝ) 1 × I, P) :=
    (⟨fun s => (w s).1.2, continuous_snd.comp (continuous_subtype_val.comp w.continuous)⟩ :
      C(_, C(I, P))).uncurry
  let πc : C(P, X) := ⟨π, h.continuous⟩
  let r : C(sphere (0 : Fin k → ℝ) 1, PathsTo (realisationMap X)) :=
    ⟨fun s => ⟨((w s).1.1, (πc.comp Γ).curry s), (w s).2⟩,
      ((continuous_fst.comp (continuous_subtype_val.comp w.continuous)).prodMk
        (πc.comp Γ).curry.continuous).subtype_mk _⟩
  obtain ⟨r', hr'₀, hr'⟩ := hlift (πc.comp p) r fun s => congrArg π (hw s)
  let H : C(closedBall (0 : Fin k → ℝ) 1 × I, X) :=
    (⟨fun x => (r' x).1.2, continuous_snd.comp (continuous_subtype_val.comp r'.continuous)⟩ :
      C(_, C(I, X))).uncurry
  obtain ⟨L, hL, hL₀, hLs⟩ := exists_bundle_extension h H p (fun x => (hr'₀ x).symm) Γ
    (fun s t => (congrArg (fun q : PathsTo (realisationMap X) => q.1.2 t) (hr' s)).symm) hw
  refine ⟨⟨fun x => ⟨((r' x).1.1, L.curry x), (hL (x, 1)).trans (r' x).2⟩,
    ((continuous_fst.comp (continuous_subtype_val.comp r'.continuous)).prodMk
      L.curry.continuous).subtype_mk _⟩, hL₀, fun s => Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact congrArg (fun q : PathsTo (realisationMap X) => q.1.1) (hr' s)
  · exact ContinuousMap.ext fun t => hLs s t


/-- Discs in the bundle with, on the sphere, paths ending over the realisation of the extended
singular complex of the base extend to such paths. -/
theorem exists_pathsOver_extension [ContinuousSMul G P] (h : IsPrincipalBundle G π) {k : ℕ}
    (p : C(closedBall (0 : Fin k → ℝ) 1, P)) (w : C(sphere (0 : Fin k → ℝ) 1, PathsOver π))
    (hw : ∀ s, PathsOver.start π (w s) = p ⟨s.1, sphere_subset_closedBall s.2⟩) :
    ∃ w' : C(closedBall (0 : Fin k → ℝ) 1, PathsOver π), (∀ x, PathsOver.start π (w' x) = p x) ∧
      ∀ s : sphere (0 : Fin k → ℝ) 1, w' ⟨s.1, sphere_subset_closedBall s.2⟩ = w s :=
  exists_pathsOver_extension_of_disc_lift h p w hw (exists_disc_lift (g := PathsTo.start _)
    (hasLiftingProperty_start _ (isWeakEquivalence_sing_realisationMap X)))

end CobordismLurie.TopEq
