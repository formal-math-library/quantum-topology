import Canon.Bridge.Proofs.MullerSkein.Product
import Canon.Bridge.Proofs.MullerSkein.Window
import Canon.Lemmas.Skein.VerticalAnnulusClass
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftUnknot

/-!
# The classes of links with an unknot

A simple loop around a disc without marked points lies in a window, where its lift at height `0`
is a vertical annulus, so a trivial loop.  A link with such a loop is the loop over the rest.

## Main results

* `Canon.MarkedSurface.HasLiftExchange.liftValue_unknotRemoval`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open ShiftBoxes (loopOf arcOf loopOf_isArc arcOf_isArc LoopIndex ArcIndex)

variable {S : MarkedSurface} {o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier}
  {R : Type*} [CommRing R]

/-- A relation of the skein module of tangles holds in the skein module of the marked surface. -/
lemma mullerMk_eq_smul_of_tangleMk {P : Set S.carrier} {q : Rˣ}
    {T T' : _root_.Skein.MarkedTangle (𝓡∂ 2) P} {c : R}
    (h : _root_.Skein.TangleSkein.mk o P Unit R q T =
      c • _root_.Skein.TangleSkein.mk o P Unit R q T') :
    _root_.Skein.MullerSkein.mk o P R q T = c • _root_.Skein.MullerSkein.mk o P R q T' :=
  (Submodule.Quotient.eq _).2 (Submodule.span_mono subset_union_left
    ((Submodule.Quotient.eq _).1 h))

namespace HasLiftExchange

variable {hS : S.BoundaryMarked} {v : Rˣ}

/-- An unknot has the class `-(q² + q⁻²)`, where `q = v²`. -/
theorem liftValue_loop
    (hex : HasLiftExchange hS (_root_.Manifold.Orientation.ofOther S.orientation) v) {L : Link S}
    (hn : L.numCurves = 1) {i : Fin L.numCurves} (hi : L.isArc i = false)
    (hs : ∀ s t, L.curve i s = L.curve i t → ∃ k : ℤ, t = s + k)
    (hd : L.toCurveDiagram.BoundsDisc i 0) :
    liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) v L =
      (-((v ^ (4 : ℤ) : Rˣ) : R) - ((v ^ (-4 : ℤ) : Rˣ) : R)) • 1 := by
  classical
  obtain ⟨φ, hφ, hφC⟩ := CurveDiagram.exists_circle_window hi hd
  have hsub : Subsingleton (Fin L.numCurves) := Fin.subsingleton_iff_le_one.2 hn.le
  have hloop : ∀ j, L.isArc j = false := fun j => Subsingleton.elim i j ▸ hi
  have hno : ∀ a : L.ends, False := fun a =>
    Bool.noConfusion ((CurveDiagram.isArc_of_mem_ends a).symm.trans (hloop a.1.1))
  -- the loop in the coordinates of the window
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => Function.invFun φ (L.curve i t)
  have hmem : ∀ t, L.curve i t ∈ range φ := fun t => by
    obtain ⟨z, -, hz⟩ := hφC.ge (show L.curve i t ∈ L.toCurveDiagram.component i from
      mem_image_of_mem _ (by rw [hi]; exact mem_univ t))
    exact ⟨z, hz⟩
  have hφγ : ∀ t, φ (γ t) = L.curve i t := fun t => Function.invFun_eq (hmem t)
  have hcur : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (L.curve i) := by
    have := L.isTransverse.contMDiffOn i
    rw [hi] at this
    exact contMDiffOn_univ.1 this
  have hγ : ContDiff ℝ ∞ γ := contMDiff_iff_contDiff.1 fun t => by
    obtain ⟨z, hz⟩ := hmem t
    exact (hz ▸ hφ.contMDiffAt_invFun z).comp t (hcur t)
  have hper : ∀ t, γ (t + 1) = γ t := fun t => by
    simp only [γ, L.isTransverse.periodic hi t]
  have hγ' : ∀ t, deriv γ t ≠ 0 := fun t h0 => by
    refine L.isTransverse.2.2.1 i t (by rw [hi]; exact mem_univ t) ?_
    rw [curveVelocityWithin, hi]
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (L.curve i) univ t (1 : ℝ) = 0
    rw [mfderivWithin_univ, show L.curve i = φ ∘ γ from funext fun t => (hφγ t).symm,
      mfderiv_comp t ((hφ.1 _).mdifferentiableAt (by simp))
        ((hγ.differentiable (by simp) t).mdifferentiableAt)]
    show mfderiv (𝓡 2) (𝓡∂ 2) φ (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)) = 0
    rw [mfderiv_eq_fderiv]
    exact (congrArg (mfderiv (𝓡 2) (𝓡∂ 2) φ (γ t))
      ((fderiv_apply_one_eq_deriv (f := γ)).trans h0)).trans (map_zero _)
  -- its lift at height zero
  have hinn : ∀ j t, t ∈ innerDomain (L.isArc j) := fun j t => by
    rw [hloop j]; exact mem_univ t
  have hdiag : ∀ {j k : Fin L.numCurves} {s t : ℝ}, L.curve j s = L.curve k t →
      j = k ∧ ∃ m : ℤ, t = s + m := fun {j k s t} e => by
    rw [Subsingleton.elim j i, Subsingleton.elim k i] at e
    exact ⟨Subsingleton.elim j k, hs s t e⟩
  have H : IsLiftHeight L (fun _ _ => 0) 1 :=
    { contDiffOn := fun _ => contDiffOn_const
      periodic := fun _ _ _ => rfl
      crossing := fun j k s _ t _ e hne => absurd (hdiag e) hne
      end_ne := fun j hj => absurd ((hloop j).symm.trans hj) Bool.false_ne_true
      width_pos := one_pos
      crossing_gap := fun j k s _ t _ e hne => absurd (hdiag e) hne
      end_gap := fun j hj => absurd ((hloop j).symm.trans hj) Bool.false_ne_true }
  have hE : liftExponent L (fun _ _ => (0 : ℝ)) = 0 := by
    rw [liftExponent, ← Link.sum_pairWeight]
    exact Finset.sum_eq_zero fun a _ => (hno a).elim
  rw [hex.liftValue_eq_smul_mk H, hE, zpow_zero, Units.val_one, one_smul,
    _root_.Skein.MullerSkein.one_def]
  set a : Fin 0 → ℝ × ℝ → S.carrier × ℝ := fun k => k.elim0
  have hca : _root_.Skein.IsTangleParam (𝓡∂ 2) (S.marked : Set S.carrier)
      (fun _ : Fin 1 => _root_.Skein.verticalBand (fun τ => φ (γ τ)) (fun _ => 0) 1) a := by
    have ha : a = fun j => _root_.Skein.verticalBand ((Fin.elim0 : Fin 0 → ℝ → S.carrier) j)
        ((Fin.elim0 : Fin 0 → ℝ → ℝ) j) ((Fin.elim0 : Fin 0 → ℝ) j) := funext fun k => k.elim0
    rw [ha]
    refine _root_.Skein.isTangleParam_verticalArcs ?_ ?_ (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0)
    · refine _root_.Skein.isBandFamily_verticalBand (fun _ => one_pos)
        (fun _ => by simpa [hφγ] using hcur) (fun _ => contDiff_const)
        (fun _ t => by simp [hper]) (fun _ _ => rfl) (fun _ t h0 => ?_)
        (fun j k s t e => .inl ⟨Subsingleton.elim j k, hs s t (by simpa [hφγ] using e)⟩)
        (fun _ t => by simpa [hφγ] using L.isTransverse.isInteriorPoint (hinn i t))
      refine L.isTransverse.2.2.1 i t (by rw [hi]; exact mem_univ t) ?_
      rw [curveVelocityWithin, hi]
      show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (L.curve i) univ t (1 : ℝ) = 0
      rw [mfderivWithin_univ, show L.curve i = fun τ => φ (γ τ) from funext fun τ => (hφγ τ).symm,
        h0]
      rfl
    · refine disjoint_left.2 fun p _ hp => ?_
      obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  have hpts : (liftTangle hS H).1 =
      (_root_.Skein.StatedTangle.ofParam hca fun (k : Fin 0) _ => (k.elim0 : Unit)).1 := by
    refine Prod.ext (Set.ext fun p => ?_) (funext fun l => ?_)
    · rw [mem_liftTangle_iff]
      show _ ↔ p ∈ _root_.Skein.bandSystemSet _ a
      rw [_root_.Skein.bandSystemSet_fin_zero_right]
      constructor
      · rintro ⟨k, t, -, s, hs', rfl⟩
        obtain rfl := Subsingleton.elim k i
        exact ⟨0, t, s, abs_le.2 hs', by simp [liftBand, _root_.Skein.verticalBand, hφγ]⟩
      · rintro ⟨-, t, s, hs', rfl⟩
        exact ⟨i, t, by rw [hi]; exact mem_univ t, s, abs_le.1 hs',
          by simp [liftBand, _root_.Skein.verticalBand, hφγ]⟩
    · refine (eq_empty_of_forall_notMem fun p hp => ?_).trans
        (_root_.Skein.bandEnds_fin_zero a (fun (k : Fin 0) _ => (k.elim0 : Unit)) l).symm
      obtain ⟨hp', hm⟩ := (mem_liftTangle_ends_iff hS H l).1 hp
      obtain ⟨k, t, -, s, -, rfl⟩ := (mem_liftTangle_iff hS H).1 hp'
      exact L.isTransverse.notMem_marked (hinn k t) hm
  have hcl := _root_.Skein.mk_ofParam_verticalAnnulus (R := R) (S.marked : Set S.carrier) Unit
    (v ^ 2) hφ.1 hφ.2.1 hφ.preserves hγ hper hγ' one_pos hca fun (k : Fin 0) _ => k.elim0
  rw [← neg_smul] at hcl
  rw [liftClass, show liftTangle hS H = _ from Subtype.ext hpts,
    mullerMk_eq_smul_of_tangleMk hcl]
  congr 1
  rw [zpow_neg, zpow_ofNat, ← inv_pow]
  push_cast
  ring

/-- Removing an unknot multiplies the class by `-(q² + q⁻²)`, where `q = v²`. -/
theorem liftValue_unknotRemoval
    (hex : HasLiftExchange hS (_root_.Manifold.Orientation.ofOther S.orientation) v) {L L' : Link S}
    (h : L.IsUnknotRemoval L') :
    liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) v L =
      (-((v ^ (4 : ℤ) : Rˣ) : R) - ((v ^ (-4 : ℤ) : Rˣ) : R)) •
        liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) v L' := by
  obtain ⟨hrem, hov⟩ := h
  obtain ⟨i, hi, hsimple, hoff, himg, hd⟩ := hrem.exists_component
  let e₂ := ⇑((Finset.univ.erase i).orderEmbOfFin rfl)
  have hr : range e₂ = (range fun _ : Fin 1 => i)ᶜ := by
    rw [Finset.range_orderEmbOfFin, range_const]; ext; simp
  set X := L.selectLink (fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  set Y := L.selectLink e₂ (RelEmbedding.injective _)
  have hne : ∀ b, e₂ b ≠ i := fun b e => hr.le (mem_range_self b) ⟨0, e.symm⟩
  have hsup : Link.IsSuperposition X Y L := Link.isSuperposition_selectLink _ _ hr
    fun _ s hs b t ht e => absurd (mem_image_of_mem (L.curve i) hs)
      (disjoint_left.1 (hoff _ (hne b)) ⟨t, ht, e.symm⟩)
  have hYimg : Y.image = L'.image := by
    rw [Link.selectLink_image, himg]
    refine Subset.antisymm (iUnion_subset fun b x hx => ⟨mem_iUnion.2 ⟨_, hx⟩, fun hxi =>
      disjoint_left.1 (hoff _ (hne b)) hx hxi⟩) fun x ⟨hx, hxi⟩ => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨b, rfl⟩ := hr.ge (show j ∈ (range fun _ : Fin 1 => i)ᶜ from
      fun ⟨_, e⟩ => hxi ((show i = j from e).symm ▸ hj))
    exact mem_iUnion.2 ⟨b, hj⟩
  have hYov : Y.IsOver = L'.IsOver := by
    rw [hov]
    funext x u w
    refine propext ⟨fun h => (hsup.2 x u w).2 (.inr (.inl h)), fun h => ?_⟩
    rcases (hsup.2 x u w).1 h with ⟨_, s, _, _, t, _, hs, ht, hlt, -⟩ | h | ⟨⟨_, s, hs, e, -⟩,
      ⟨b, t, ht, e', -⟩⟩
    · obtain ⟨k, rfl⟩ := hsimple s t (hs.trans ht.symm)
      exact absurd ((L.periodic_height i hi).int_mul k s)
        (by simpa [X, Link.selectLink] using hlt.ne)
    · exact h
    · exact absurd (mem_image_of_mem (L.curve i) hs)
        (disjoint_left.1 (hoff _ (hne b)) ⟨t, ht, e'.trans e.symm⟩)
  rw [← hex.liftValue_eq_of_eq hYimg hYov, ← hex.liftValue_mul hsup,
    hex.liftValue_loop (L := X) rfl (i := (0 : Fin 1)) hi hsimple hd, smul_mul_assoc, one_mul]

end HasLiftExchange

end Canon.MarkedSurface

end
