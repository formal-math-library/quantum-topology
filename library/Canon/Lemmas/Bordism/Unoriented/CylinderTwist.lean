/-
Twists of cylinders which are not trivial relative to the ends.
-/
import Canon.Bordism.Unoriented.Cylinder
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Bordism.Unoriented.TwoClassCalculus
import Canon.Lemmas.Surface.AnnulusTwist

/-!
# Twists of cylinders

Let the circle act smoothly on a closed manifold `M` and let a map from `M` to the circle commute
with the action.  Turning the slices of the cylinder over `M` once around, through the profile of
the twist of the annulus, is an isomorphism of the cylinder with itself, and its mapping cylinder
is not equivalent to the cylinder: on a 2-bordism between the two, the winding of an arc from one
end to the other could not change.

## Main results

* `Unoriented.BordismB.turnCollarDiffeo`: the isomorphism.
* `Unoriented.BordismB.ofDiffeo_turnCollarDiffeo_ne_id`,
  `Unoriented.BordismB.exists_collarDiffeo_ofDiffeo_ne_id`: its class is not the identity.
* `Unoriented.BordismB.exists_collarDiffeo_circle_ne_id`: in particular over the circle, and over
  the disjoint union of the circle and the empty manifold.
-/

open scoped Manifold ContDiff
open Set Manifold

namespace Unoriented

noncomputable section

namespace BordismB

open Surface.AnnulusTwist TwoBordism

/-- The circle as a closed 1-manifold. -/
def circleManifold : ClosedManifold 1 where
  carrier := Circle

variable {m : ℕ} {M : ClosedManifold m}

/-- The height-dependent rotation angle is smooth. -/
theorem contMDiff_exp_profile (c : ℝ) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡 1) ∞
      (fun p : Icc (0 : ℝ) 1 × M.carrier => Circle.exp (c * profile (p.1 : ℝ))) :=
  contMDiff_circleExp.comp ((contMDiff_const.mul
    (contDiff_profile.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_fst))))

/-- The turn of the product `[0, 1] × M` by the angle `c` times the profile. -/
def turnDiffeomorph (rot : Circle × M.carrier → M.carrier)
    (hrot : ContMDiff ((𝓡 1).prod (𝓡 m)) (𝓡 m) ∞ rot)
    (hone : ∀ x, rot (1, x) = x) (hmul : ∀ z w x, rot (z, rot (w, x)) = rot (z * w, x))
    (c : ℝ) :
    (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), (𝓡∂ 1).prod (𝓡 m)⟯
      (Icc (0 : ℝ) 1 × M.carrier) where
  toFun p := (p.1, rot (Circle.exp (c * profile (p.1 : ℝ)), p.2))
  invFun p := (p.1, rot (Circle.exp (-c * profile (p.1 : ℝ)), p.2))
  left_inv p := by
    refine Prod.ext rfl ?_
    change rot (_, rot (_, p.2)) = p.2
    rw [hmul, ← Circle.exp_add, neg_mul, neg_add_cancel, Circle.exp_zero, hone]
  right_inv p := by
    refine Prod.ext rfl ?_
    change rot (_, rot (_, p.2)) = p.2
    rw [hmul, ← Circle.exp_add, neg_mul, add_neg_cancel, Circle.exp_zero, hone]
  contMDiff_toFun := contMDiff_fst.prodMk
    (hrot.comp ((contMDiff_exp_profile c).prodMk contMDiff_snd))
  contMDiff_invFun := contMDiff_fst.prodMk
    (hrot.comp ((contMDiff_exp_profile (-c)).prodMk contMDiff_snd))

/-- The turn of the cylinder over `M` once around, as an isomorphism of the cylinder with
itself: it is the identity near both ends. -/
def turnCollarDiffeo (rot : Circle × M.carrier → M.carrier)
    (hrot : ContMDiff ((𝓡 1).prod (𝓡 m)) (𝓡 m) ∞ rot)
    (hone : ∀ x, rot (1, x) = x) (hmul : ∀ z w x, rot (z, rot (w, x)) = rot (z * w, x)) :
    CollarDiffeo (cylinder M) (cylinder M) :=
  { toDiffeomorph := (cylinderDiffeomorph M).trans ((turnDiffeomorph rot hrot hone hmul
      (2 * Real.pi)).trans (cylinderDiffeomorph M).symm)
    inCollar := ⟨1, one_pos, fun q hq => by
      refine Prod.ext rfl ?_
      change rot (Circle.exp (2 * Real.pi *
        profile ((_root_.BordismB.cylinderInCollar M.carrier q).1 : ℝ)), q.2) = q.2
      rw [profile_of_le, mul_zero, Circle.exp_zero, hone]
      rw [_root_.BordismB.cylinderInCollar_fst]
      have h0 := halfLineCoord_nonneg q.1
      have hq' : halfLineCoord q.1 < 1 := hq
      rw [_root_.BordismB.collarProfile, div_le_iff₀ (by linarith)]
      linarith⟩
    outCollar := ⟨1, one_pos, fun q hq => by
      refine Prod.ext rfl ?_
      change rot (Circle.exp (2 * Real.pi *
        profile ((_root_.BordismB.cylinderOutCollar M.carrier q).1 : ℝ)), q.2) = q.2
      rw [profile_of_ge, mul_one, Circle.exp_two_pi, hone]
      rw [_root_.BordismB.cylinderOutCollar_fst]
      have h0 := halfLineCoord_nonneg q.1
      have hq' : halfLineCoord q.1 < 1 := hq
      have : _root_.BordismB.collarProfile (halfLineCoord q.1) ≤ 1 / 3 := by
        rw [_root_.BordismB.collarProfile, div_le_iff₀ (by linarith)]
        linarith
      linarith⟩ }

/-- If a map to the circle commutes with a smooth action of the circle on a closed manifold, the
turn of the cylinder once around is not equal, as a class of 2-bordisms, to the identity. -/
theorem ofDiffeo_turnCollarDiffeo_ne_id (rot : Circle × M.carrier → M.carrier)
    (hrot : ContMDiff ((𝓡 1).prod (𝓡 m)) (𝓡 m) ∞ rot)
    (hone : ∀ x, rot (1, x) = x) (hmul : ∀ z w x, rot (z, rot (w, x)) = rot (z * w, x))
    (r : M.carrier → Circle) (hr : Continuous r) (heq : ∀ z x, r (rot (z, x)) = z * r x)
    (x₀ : M.carrier) :
    TwoBordism.Class.ofDiffeo (turnCollarDiffeo rot hrot hone hmul) ≠
      TwoBordism.Class.id (cylinder M) := by
  set τ := turnCollarDiffeo rot hrot hone hmul
  intro hcl
  obtain ⟨ψ, ε, hε, hsrc, htgt, hin, hout⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hcl
  let bot : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let top : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = bot := projIcc_left zero_le_one
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = top := projIcc_right zero_le_one
  let o : EuclideanHalfSpace 1 := halfLineMk 0
  have ho : o.1 0 < ε := by simpa [o, halfLineMk] using hε
  have hzero : _root_.BordismB.collarProfile (halfLineCoord o) = 0 := by
    simp [o, _root_.BordismB.collarProfile]
  have hI : ∀ (X : Type) (x : X), _root_.BordismB.cylinderInCollar X (o, x) = (bot, x) :=
    fun X x => Prod.ext (by
      simp only [_root_.BordismB.cylinderInCollar]; rw [hzero, hp0]) rfl
  have hO : ∀ (X : Type) (x : X), _root_.BordismB.cylinderOutCollar X (o, x) = (top, x) :=
    fun X x => Prod.ext (by
      simp only [_root_.BordismB.cylinderOutCollar]; rw [hzero, sub_zero, hp1]) rfl
  let pt : ℝ → ℝ → (TwoBordism.mappingCylinder τ.toDiffeomorph τ.inCollar τ.outCollar).carrier :=
    fun a b => (projIcc 0 1 zero_le_one a,
      (cylinderDiffeomorph M).symm (projIcc 0 1 zero_le_one b, x₀))
  let out : (TwoBordism.cylinder (cylinder M)).carrier → Circle :=
    fun w => r (cylinderDiffeomorph M w.2).2
  let H : C(ℝ × ℝ, Circle) :=
    ⟨fun q => out (ψ (pt q.1 q.2)), by
      have hpt : Continuous fun q : ℝ × ℝ => pt q.1 q.2 :=
        (continuous_projIcc.comp continuous_fst).prodMk
          ((cylinderDiffeomorph M).symm.contMDiff.continuous.comp
            ((continuous_projIcc.comp continuous_snd).prodMk continuous_const))
      exact hr.comp (continuous_snd.comp ((cylinderDiffeomorph M).contMDiff.continuous.comp
        (continuous_snd.comp (ψ.contMDiff.continuous.comp hpt))))⟩
  have hH : ∀ a b : ℝ, H (a, b) = out (ψ (pt a b)) := fun _ _ => rfl
  have hbot : ∀ a : ℝ, H (a, 0) = r x₀ := by
    intro a
    have hpt : pt a 0 = (TwoBordism.mappingCylinder τ.toDiffeomorph τ.inCollar
        τ.outCollar).inCollar (o, (cylinderDiffeomorph M).symm
          (projIcc 0 1 zero_le_one a, x₀)) := by
      refine Prod.ext rfl ?_
      change (projIcc (0 : ℝ) 1 zero_le_one 0, x₀) = _
      rw [hp0]
      exact (hI M.carrier x₀).symm
    rw [hH, hpt, hin _ ho]
    rfl
  have htop : ∀ a : ℝ, H (a, 1) = r x₀ := by
    intro a
    have hpt : pt a 1 = (TwoBordism.mappingCylinder τ.toDiffeomorph τ.inCollar
        τ.outCollar).outCollar (o, (cylinderDiffeomorph M).symm
          (projIcc 0 1 zero_le_one a, x₀)) := by
      refine Prod.ext rfl ?_
      change (projIcc (0 : ℝ) 1 zero_le_one 1, x₀) = _
      rw [hp1]
      exact (hO M.carrier x₀).symm
    rw [hH, hpt, hout _ ho]
    rfl
  have hsource : ∀ b : ℝ, H (0, b) = r x₀ := by
    intro b
    have hpt : pt 0 b = (TwoBordism.mappingCylinder τ.toDiffeomorph τ.inCollar
        τ.outCollar).sourceCollar (o, (cylinderDiffeomorph M).symm
          (projIcc 0 1 zero_le_one b, x₀)) := by
      refine Eq.trans ?_ (hI _ _).symm
      exact Prod.ext hp0 rfl
    rw [hH, hpt, hsrc _ ho]
    exact congrArg out (hI _ _)
  have htarget : ∀ b : ℝ, H (1, b) =
      Circle.exp (2 * Real.pi * profile (projIcc 0 1 zero_le_one b)) * r x₀ := by
    intro b
    have hpt : pt 1 b = (TwoBordism.mappingCylinder τ.toDiffeomorph τ.inCollar
        τ.outCollar).targetCollar (o, τ.toDiffeomorph ((cylinderDiffeomorph M).symm
          (projIcc 0 1 zero_le_one b, x₀))) := by
      refine Eq.trans ?_ (hO _ _).symm
      exact Prod.ext hp1 (τ.toDiffeomorph.symm_apply_apply _).symm
    rw [hH, hpt, htgt _ ho]
    refine (congrArg out (hO _ _)).trans ?_
    exact heq _ _
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (H (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    H (0 : ℝ × ℝ) e₀ he₀
  have hL' : ∀ q, Circle.exp (L q) = H q := fun q => congrFun hL q
  have hLc : Continuous L := L.continuous
  have hb : (fun a : ℝ => L (a, 0)) = fun _ => L (0, 0) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun a => by rw [hL', hL', hbot, hbot]) 0 rfl
  have ht : (fun a : ℝ => L (a, 1)) = fun _ => L (0, 1) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun a => by rw [hL', hL', htop, htop]) 0 rfl
  have hs : (fun b : ℝ => L (0, b)) = fun _ => L (0, 0) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun b => by rw [hL', hL', hsource, hsource]) 0 rfl
  have hpc : Continuous fun b : ℝ => profile (projIcc 0 1 zero_le_one b) :=
    contDiff_profile.continuous.comp (continuous_subtype_val.comp continuous_projIcc)
  have htt : (fun b : ℝ => L (1, b)) =
      fun b => L (1, 0) + 2 * Real.pi * profile (projIcc 0 1 zero_le_one b) := by
    refine Circle.eq_of_exp_eq (by fun_prop) (by fun_prop) (fun b => ?_) 0 ?_
    · rw [hL', Circle.exp_add, hL', hbot, htarget, mul_comm]
    · rw [hp0, profile_of_le (by norm_num [bot])]
      ring
  have e1 : L (1, 1) = L (1, 0) + 2 * Real.pi := by
    have h := congrFun htt 1
    rw [hp1, profile_of_ge (by norm_num [top]), mul_one] at h
    exact h
  have e2 : L (0, 1) = L (0, 0) := congrFun hs 1
  have e3 : L (1, 0) = L (0, 0) := congrFun hb 1
  have e4 : L (1, 1) = L (0, 1) := congrFun ht 1
  linarith [Real.pi_pos]

/-- If a map to the circle commutes with a smooth action of the circle on a closed manifold, some
isomorphism of the cylinder with itself is not equal, as a class of 2-bordisms, to the
identity. -/
theorem exists_collarDiffeo_ofDiffeo_ne_id (rot : Circle × M.carrier → M.carrier)
    (hrot : ContMDiff ((𝓡 1).prod (𝓡 m)) (𝓡 m) ∞ rot)
    (hone : ∀ x, rot (1, x) = x) (hmul : ∀ z w x, rot (z, rot (w, x)) = rot (z * w, x))
    (r : M.carrier → Circle) (hr : Continuous r) (heq : ∀ z x, r (rot (z, x)) = z * r x)
    (x₀ : M.carrier) :
    ∃ τ : CollarDiffeo (cylinder M) (cylinder M),
      TwoBordism.Class.ofDiffeo τ ≠ TwoBordism.Class.id (cylinder M) :=
  ⟨_, ofDiffeo_turnCollarDiffeo_ne_id rot hrot hone hmul r hr heq x₀⟩

/-- An isomorphism followed by one whose class is not the identity has another class. -/
theorem ofDiffeo_trans_ne {N : ClosedManifold m} {S T : BordismB M N} (p : CollarDiffeo S T)
    {q : CollarDiffeo T T} (hq : TwoBordism.Class.ofDiffeo q ≠ TwoBordism.Class.id T) :
    TwoBordism.Class.ofDiffeo (p.trans q) ≠ TwoBordism.Class.ofDiffeo p := fun h => hq <| by
  have h' := congrArg (TwoBordism.Class.vcomp (TwoBordism.Class.ofDiffeo p.symm)) h
  rw [← TwoBordism.Class.vcomp_ofDiffeo, ← TwoBordism.Class.vcomp_assoc,
    TwoBordism.Class.vcomp_ofDiffeo_symm', TwoBordism.Class.id_vcomp] at h'
  exact h'

/-- A conjugate of an isomorphism whose class is not the identity has such a class. -/
theorem ofDiffeo_conj_ne {N : ClosedManifold m} {S T : BordismB M N} (p : CollarDiffeo S T)
    {q : CollarDiffeo T T} (hq : TwoBordism.Class.ofDiffeo q ≠ TwoBordism.Class.id T) :
    TwoBordism.Class.ofDiffeo (p.trans (q.trans p.symm)) ≠ TwoBordism.Class.id S := fun h =>
  hq <| by
  have h' := congrArg (fun η => TwoBordism.Class.vcomp (TwoBordism.Class.ofDiffeo p.symm)
    (TwoBordism.Class.vcomp η (TwoBordism.Class.ofDiffeo p))) h
  simp only [← TwoBordism.Class.vcomp_ofDiffeo, TwoBordism.Class.vcomp_assoc,
    TwoBordism.Class.id_vcomp, TwoBordism.Class.vcomp_ofDiffeo_symm',
    TwoBordism.Class.vcomp_id] at h'
  rw [← TwoBordism.Class.vcomp_assoc, TwoBordism.Class.vcomp_ofDiffeo_symm',
    TwoBordism.Class.id_vcomp] at h'
  exact h'

/-- Multiplication in the circle is smooth. -/
theorem contMDiff_circle_mul :
    ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ fun p : Circle × Circle => p.1 * p.2 :=
  contMDiff_fst.mul contMDiff_snd

/-- The cylinder over the circle, and that over the disjoint union of the circle and the empty
manifold, have isomorphisms with themselves which are not the identity as classes of
2-bordisms. -/
theorem exists_collarDiffeo_circle_ne_id :
    (∃ τ : CollarDiffeo (cylinder circleManifold) (cylinder circleManifold),
      TwoBordism.Class.ofDiffeo τ ≠ TwoBordism.Class.id (cylinder circleManifold)) ∧
    ∃ τ : CollarDiffeo (cylinder (circleManifold.sum (ClosedManifold.empty 1)))
        (cylinder (circleManifold.sum (ClosedManifold.empty 1))),
      TwoBordism.Class.ofDiffeo τ ≠
        TwoBordism.Class.id (cylinder (circleManifold.sum (ClosedManifold.empty 1))) := by
  refine ⟨exists_collarDiffeo_ofDiffeo_ne_id (M := circleManifold)
    (fun p : Circle × Circle => p.1 * p.2)
    contMDiff_circle_mul (fun x : Circle => one_mul x)
    (fun z w (x : Circle) => (mul_assoc z w x).symm) id
    continuous_id (fun _ _ => rfl) (1 : Circle), ?_⟩
  let r : Circle ⊕ (ClosedManifold.empty 1).carrier → Circle := Sum.elim id isEmptyElim
  have hr : ContMDiff (𝓡 1) (𝓡 1) ∞ r :=
    ContMDiff.sumElim contMDiff_id fun x => isEmptyElim x
  refine exists_collarDiffeo_ofDiffeo_ne_id (M := circleManifold.sum (ClosedManifold.empty 1))
    (fun p : Circle × (Circle ⊕ (ClosedManifold.empty 1).carrier) => Sum.inl (p.1 * r p.2))
    (ContMDiff.inl.comp (contMDiff_circle_mul.comp (contMDiff_fst.prodMk (hr.comp contMDiff_snd))))
        ?_ ?_ r hr.continuous
    (fun _ _ => rfl) (Sum.inl (1 : Circle))
  · rintro (x | x)
    · exact congrArg Sum.inl (one_mul (M := Circle) x)
    · exact isEmptyElim x
  · exact fun z w x => congrArg Sum.inl (mul_assoc z w _).symm

end BordismB

end

end Unoriented
