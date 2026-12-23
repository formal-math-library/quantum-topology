/-
A bicollared torus around the core bounds a solid torus that carries the group of the complement
of the core on its boundary.
-/
import Canon.Bridge.Proofs.Manifold3.TubeTorus.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening

/-!
# The solid torus inside a torus around the core

The homotopy inverse of the projection retracts the open solid torus onto the closed inside of
the torus. So some curve of the torus dies in the inside, which is therefore a solid torus, and
the boundary torus carries the group of the inside without the core.

## Main results

* `Manifold3.TubeTorus.exists_solidTorus_carried`
-/

noncomputable section

open Set Metric Topology Function Filter Canon
open scoped unitInterval

namespace Manifold3.TubeTorus

variable {e : Torus × ℝ → Circle × ℂ} {V : Set (Circle × ℂ)}

/-- A map from the whole open solid torus onto the inside, fixed there, which sends points off
the core to points off the core. -/
theorem exists_retraction (he : IsOpenEmbedding e) (h0 : ∀ p, (e p).2 ≠ 0) (hV : IsCompact V)
    (hcore : univ ×ˢ {0} ⊆ interior V) (hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2)
    (hfr : frontier V = range fun x => e (x, 0)) {g h : C(Torus, Torus)}
    (hg : ∀ y, g y = (polar (e (y, 0))).1)
    (H : ContinuousMap.Homotopy (h.comp g) (ContinuousMap.id _)) :
    ∃ R : C(Circle × ℂ, Circle × ℂ),
      (∀ x, R x ∈ V) ∧ (∀ x ∈ V, R x = x) ∧ ∀ x, x.2 ≠ 0 → (R x).2 ≠ 0 := by
  classical
  let Φ : Torus × ℝ → Torus := fun w =>
    if 0 ≤ 2 * w.2 + 1 then H (projIcc 0 1 zero_le_one (2 * w.2 + 1), w.1)
    else h (polar (e (w.1, 2 * w.2 + 1))).1
  have hpc : Continuous fun w : Torus × ℝ => (polar (e w)).1 :=
    continuous_fst.comp (continuousOn_polar.comp_continuous he.continuous fun p => h0 p)
  have hΦ : Continuous Φ := by
    refine Continuous.if_le ?_ ?_ continuous_const (by fun_prop) fun w hw => ?_
    · exact H.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_fst)
    · exact h.continuous.comp (hpc.comp (by fun_prop : Continuous fun w : Torus × ℝ =>
        (w.1, 2 * w.2 + 1)))
    · rw [← hw, projIcc_left]
      show H (0, w.1) = _
      rw [H.apply_zero, ContinuousMap.comp_apply, hg]
  have hΦ0 : ∀ y, Φ (y, 0) = y := fun y => by
    simp [Φ]
  have hΦ1 : ∀ y, Φ (y, -1) = h (polar (e (y, -1))).1 := fun y => by
    simp only [Φ]
    rw [if_neg (by norm_num)]
    norm_num
  let C₁ : Set (Circle × ℂ) := e '' (univ ×ˢ Icc (-1) 0)
  let C₂ : Set (Circle × ℂ) := (interior V ∪ e '' (univ ×ˢ Ioi (-1)))ᶜ
  let R : Circle × ℂ → Circle × ℂ := fun x =>
    if x ∈ V then x else if x ∈ C₁ then e (Φ (invFun e x), 0) else e (h (polar x).1, 0)
  have hR₁ : ∀ x ∈ C₁, R x = e (Φ (invFun e x), 0) := fun x hx => by
    simp only [R]
    split_ifs with hxV
    · obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := hx
      obtain rfl : t = 0 := le_antisymm ht.2 ((hside _).1 hxV)
      rw [leftInverse_invFun he.injective, hΦ0]
    · rfl
  have hC₂ : ∀ x ∈ C₂, x ∉ V ∧ x.2 ≠ 0 := fun x hx => by
    have hxV : x ∉ V := fun hxV => hx <| by
      by_cases hi : x ∈ interior V
      · exact Or.inl hi
      · obtain ⟨w, hw⟩ := hfr.subset (show x ∈ frontier V from ⟨subset_closure hxV, hi⟩)
        exact Or.inr ⟨(w, 0), ⟨mem_univ _, show (-1 : ℝ) < 0 by norm_num⟩, hw⟩
    exact ⟨hxV, fun h => hxV (interior_subset (hcore ⟨mem_univ _, h⟩))⟩
  have hR₂ : ∀ x ∈ C₂, R x = e (h (polar x).1, 0) := fun x hx => by
    simp only [R]
    rw [if_neg (hC₂ x hx).1]
    split_ifs with hxC
    · obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := hxC
      obtain rfl : t = -1 := le_antisymm (not_lt.1 fun ht' =>
        hx (Or.inr ⟨(y, t), ⟨mem_univ _, ht'⟩, rfl⟩)) ht.1
      rw [leftInverse_invFun he.injective, hΦ1]
    · rfl
  have hc₁ : ContinuousOn R C₁ := by
    refine ContinuousOn.congr ?_ hR₁
    have hi : ContinuousOn (invFun e) (range e) := by
      rintro _ ⟨w, rfl⟩
      refine (he.continuousAt_iff.1 ?_).continuousWithinAt
      rw [show invFun e ∘ e = id from funext (leftInverse_invFun he.injective)]
      exact continuousAt_id
    exact (he.continuous.comp (by fun_prop : Continuous fun w : Torus × ℝ => (Φ w, (0 : ℝ))))
      |>.comp_continuousOn (hi.mono (image_subset_range _ _))
  have hc₂ : ContinuousOn R C₂ := by
    refine ContinuousOn.congr ?_ hR₂
    exact (he.continuous.comp (by fun_prop : Continuous fun y : Torus => (h y, (0 : ℝ))))
      |>.comp_continuousOn (continuous_fst.comp_continuousOn
        (continuousOn_polar.mono fun x hx => (hC₂ x hx).2))
  have hcV : ContinuousOn R V := continuousOn_id.congr fun x hx => if_pos hx
  have hcov : V ∪ C₁ ∪ C₂ = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ V
    · exact Or.inl (Or.inl hx)
    by_cases hx' : x ∈ e '' (univ ×ˢ Ioi (-1))
    · obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := hx'
      exact Or.inl (Or.inr ⟨(y, t), ⟨mem_univ _, le_of_lt ht,
        (not_le.1 fun h => hx ((hside (y, t)).2 h)).le⟩, rfl⟩)
    · exact Or.inr fun h => h.elim (fun h => hx (interior_subset h)) hx'
  have hC₁c : IsClosed C₁ :=
    ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed
  have hC₂c : IsClosed C₂ := (isOpen_interior.union
    (he.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))).isClosed_compl
  have hR : Continuous R := by
    rw [← continuousOn_univ, ← hcov]
    exact (hcV.union_of_isClosed hc₁ hV.isClosed hC₁c).union_of_isClosed hc₂
      (hV.isClosed.union hC₁c) hC₂c
  refine ⟨⟨R, hR⟩, fun x => ?_, fun x hx => if_pos hx, fun x hx => ?_⟩
  · show R x ∈ V
    simp only [R]
    split_ifs with h₁ h₂
    · exact h₁
    · exact (hside _).2 le_rfl
    · exact (hside _).2 le_rfl
  · show (R x).2 ≠ 0
    simp only [R]
    split_ifs
    · exact hx
    · exact h0 _
    · exact h0 _

/-- The inside of a bicollared torus around the core is a solid torus, and its boundary carries
the group of the inside without the core. -/
theorem exists_solidTorus_carried (he : IsOpenEmbedding e) (h0 : ∀ p, (e p).2 ≠ 0)
    (hV : IsCompact V) (hVc : IsPreconnected V) (hcore : univ ×ˢ {0} ⊆ interior V)
    (hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2) (hfr : frontier V = range fun x => e (x, 0)) :
    ∃ F : Circle × ℂ → Circle × ℂ, IsOpenEmbedding F ∧ F '' (univ ×ˢ closedBall 0 1) = V ∧
      F '' (univ ×ˢ sphere 0 1) = frontier V ∧
      ∃ ι₀ : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ F ⁻¹' (univ ×ˢ {0})}),
        (∀ x, (ι₀ x : SolidTorus) = SolidTorus.boundaryMap x) ∧
        ∀ x, Bijective (FundamentalGroup.map ι₀ x) := by
  have hpc : Continuous fun w : Torus × ℝ => (polar (e w)).1 :=
    continuous_fst.comp (continuousOn_polar.comp_continuous he.continuous fun p => h0 p)
  let g : C(Torus, Torus) := ⟨fun y => (polar (e (y, 0))).1, hpc.comp (by fun_prop)⟩
  obtain ⟨h, ⟨p, q, hpq, hz⟩, ⟨H⟩, ⟨H'⟩⟩ :=
    exists_homotopy_inverse_projection he h0 hV hVc hcore hside hfr g fun y => rfl
  obtain ⟨R, hRV, hRid, hR0⟩ := exists_retraction he h0 hV hcore hside hfr (fun y => rfl) H
  -- a curve of the torus dies inside
  let γ : C(Circle, V) := ⟨fun z => ⟨e (torusCurve p q z, 0), (hside _).2 le_rfl⟩,
    Continuous.subtype_mk (he.continuous.comp (by fun_prop)) _⟩
  have hnull : γ.Nullhomotopic := by
    refine ⟨⟨R (1, 0), hRV _⟩, ⟨⟨⟨fun s => ⟨R ((H' (s.1, (1, s.2))).1,
      (1 - (s.1 : ℝ)) • (e (torusCurve p q s.2, 0)).2), hRV _⟩, ?_⟩, fun z => ?_, fun z => ?_⟩⟩⟩
    · refine Continuous.subtype_mk (R.continuous.comp (Continuous.prodMk ?_ ?_)) _
      · exact continuous_fst.comp (H'.continuous.comp (by fun_prop))
      · exact (by fun_prop : Continuous fun s : I × Circle => (1 - (s.1 : ℝ))).smul
          (continuous_snd.comp (he.continuous.comp (by fun_prop)))
    · refine Subtype.ext ?_
      show R _ = e (torusCurve p q z, 0)
      rw [H'.apply_zero]
      show R ((polar (e (h (1, z), 0))).1.1, (1 - ((0 : I) : ℝ)) • _) = _
      rw [hz, Icc.coe_zero, sub_zero, one_smul]
      exact hRid _ ((hside _).2 le_rfl)
    · refine Subtype.ext ?_
      show R _ = R (1, 0)
      rw [H'.apply_one]
      simp
  obtain ⟨f, hf, hfV, φ, hφ, -⟩ := exists_solidTorus_of_null_slope Smoothing.handleStraightens
    (IsOpenEmbedding.id (X := Circle × ℂ)) he hV hVc (by simp) hside hfr hpq γ (fun _ => rfl)
    hnull
  have hfe := hf.isEmbedding
  obtain ⟨F, hF, hfF⟩ := hf
  have hclosed : F '' (univ ×ˢ closedBall 0 1) = V := by
    rw [← hfV]
    ext x
    constructor
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨(z, ⟨w, hw⟩), hfF _⟩
    · rintro ⟨⟨z, w⟩, rfl⟩
      exact ⟨(z, w), ⟨mem_univ _, w.2⟩, (hfF (z, w)).symm⟩
  have hsphere : F '' (univ ×ˢ sphere 0 1) = frontier V := by
    rw [hfr]
    ext x
    constructor
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨φ (z, ⟨w, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hw)⟩), ?_⟩
      exact (hφ _).symm.trans (hfF _)
    · rintro ⟨y, rfl⟩
      refine ⟨((φ.symm y).1, ((φ.symm y).2 : ℂ)), ⟨mem_univ _,
        mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩, ?_⟩
      have := hφ (φ.symm y)
      rw [φ.apply_symm_apply, hfF] at this
      exact this
  -- the boundary carries the group off the core
  let P := {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ F ⁻¹' (univ ×ˢ {0})}
  have hPne : ∀ x : P, (f x.1).2 ≠ 0 := fun x h' => x.2 (by
    show F (x.1.1, (x.1.2 : ℂ)) ∈ univ ×ˢ ({0} : Set ℂ)
    rw [← hfF]
    exact ⟨mem_univ _, h'⟩)
  let ι₀ : C(Torus, P) := ⟨fun x => ⟨SolidTorus.boundaryMap x, fun h' => h0 (φ x, 0) (by
    rw [← hφ x, hfF]
    exact h'.2)⟩, Continuous.subtype_mk SolidTorus.continuous_boundaryMap _⟩
  let pr : C(P, Torus) := ⟨fun x => (polar (f x.1)).1, continuous_fst.comp
    (continuousOn_polar.comp_continuous (hfe.continuous.comp continuous_subtype_val) hPne)⟩
  let ht : C(P, ℝ) := ⟨fun x => (polar (f x.1)).2, continuous_snd.comp
    (continuousOn_polar.comp_continuous (hfe.continuous.comp continuous_subtype_val) hPne)⟩
  let φc : C(Torus, Torus) := ⟨φ, φ.continuous⟩
  let φi : C(Torus, Torus) := ⟨φ.symm, φ.symm.continuous⟩
  let k : C(P, Torus) := φi.comp (h.comp pr)
  let back : range f → SolidTorus := hfe.toHomeomorph.symm
  have hback : ∀ x, f (back x) = x := fun x =>
    congrArg Subtype.val (hfe.toHomeomorph.apply_symm_apply x)
  have hbackf : ∀ x, back ⟨f x, mem_range_self x⟩ = x := fun x =>
    hfe.toHomeomorph.symm_apply_apply x
  let e₀ : ContinuousMap.HomotopyEquiv Torus P :=
    { toFun := ι₀
      invFun := k
      left_inv := by
        have h₁ : k.comp ι₀ = φi.comp ((h.comp g).comp φc) := ContinuousMap.ext fun x => by
          show φ.symm (h (polar (f (SolidTorus.boundaryMap x))).1) = _
          rw [hφ]
          rfl
        rw [h₁]
        have h₂ : (φi.comp ((h.comp g).comp φc)).Homotopic
            (φi.comp ((ContinuousMap.id Torus).comp φc)) :=
          ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl φi)
            (ContinuousMap.Homotopic.comp ⟨H⟩ (ContinuousMap.Homotopic.refl φc))
        convert h₂ using 1
        exact ContinuousMap.ext fun x => (φ.symm_apply_apply x).symm
      right_inv := by
        let t₀ : C(P, ℝ) := ⟨fun x => (polar (e (h (pr x), 0))).2, continuous_snd.comp
          (continuousOn_polar.comp_continuous (he.continuous.comp (by fun_prop)) fun _ => h0 _)⟩
        let J : I × P → Circle × ℂ := fun sx => R (unpolar (H' (sx.1, pr sx.2),
          (1 - (sx.1 : ℝ)) * t₀ sx.2 + (sx.1 : ℝ) * ht sx.2))
        have hJc : Continuous J := R.continuous.comp (continuous_unpolar.comp
          ((H'.continuous.comp (by fun_prop)).prodMk (by fun_prop)))
        have hJf : ∀ sx, J sx ∈ range f := fun sx => by rw [hfV]; exact hRV _
        refine ⟨⟨⟨fun sx => ⟨back ⟨J sx, hJf sx⟩, fun hC => ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
        · have h₁ := hR0 _ (unpolar_snd_ne_zero (H' (sx.1, pr sx.2),
            (1 - (sx.1 : ℝ)) * t₀ sx.2 + (sx.1 : ℝ) * ht sx.2))
          refine h₁ ?_
          have h₂ := hC.2
          rw [← hfF, hback] at h₂
          exact h₂
        · exact ((hfe.toHomeomorph.symm.continuous).comp (hJc.subtype_mk _)).subtype_mk _
        · refine Subtype.ext (hfe.injective ?_)
          show f (back _) = f (SolidTorus.boundaryMap (φ.symm (h (pr x))))
          rw [hback, hφ, φ.apply_symm_apply]
          show R (unpolar (H' (0, pr x), (1 - ((0 : I) : ℝ)) * t₀ x + ((0 : I) : ℝ) * ht x)) = _
          rw [H'.apply_zero]
          simp only [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
          show R (unpolar (polar (e (h (pr x), 0)))) = _
          rw [unpolar_polar (h0 _)]
          exact hRid _ ((hside _).2 le_rfl)
        · refine Subtype.ext (hfe.injective ?_)
          show f (back _) = f x.1
          rw [hback]
          show R (unpolar (H' (1, pr x), (1 - ((1 : I) : ℝ)) * t₀ x + ((1 : I) : ℝ) * ht x)) = _
          rw [H'.apply_one]
          simp only [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
          show R (unpolar (polar (f x.1))) = _
          rw [unpolar_polar (hPne x)]
          exact hRid _ (hfV ▸ mem_range_self x.1) }
  exact ⟨F, hF, hclosed, hsphere, ι₀, fun _ => rfl, fun x =>
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e₀).fullyFaithfulFunctor.map_bijective _ _⟩

end Manifold3.TubeTorus
