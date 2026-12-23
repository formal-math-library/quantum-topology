/-
The collars of the sides matter for the equivalence of bordisms between bordisms.
-/
import Canon.Lemmas.Bordism.Unoriented.CylinderTwist

/-!
# The sides of a bordism between bordisms

Let `τ` be the turn of the cylinder over the circle once around.  Its mapping cylinder and the
cylinder are bordisms on the manifold `[0, 1] × ([0, 1] × S¹)`.  Turning the circle at `(u, v)` by
the profile at `u` times the profile at `v` carries one to the other and respects the collars of
the source, of the target and of the side at `v = 0`; turning it by the profile at `u` times the
profile at `v` less one respects the collar of the side at `v = 1` instead.  No diffeomorphism
respects all four collars.

## Main results

* `Unoriented.BordismB.exists_endsDiffeomorph`: the two diffeomorphisms.
* `Unoriented.BordismB.exists_sideDiffeomorph_not_equiv`: two bordisms, with non-empty ends,
  which are diffeomorphic relative to the source, the target and either one of the two sides, but
  are not equivalent.
* `Unoriented.BordismB.exists_endsDiffeomorph_not_equiv`: in particular they are diffeomorphic
  relative to source and target.
-/

open scoped Manifold ContDiff
open Set Manifold

namespace Unoriented

noncomputable section

namespace BordismB

open Surface.AnnulusTwist TwoBordism

variable {m : ℕ} {M : ClosedManifold m}

/-- The turn of the square times `M` by the profile of the first coordinate times the profile,
less `c`, of the second. -/
def squareTurn (rot : Circle × M.carrier → M.carrier)
    (hrot : ContMDiff ((𝓡 1).prod (𝓡 m)) (𝓡 m) ∞ rot)
    (hone : ∀ x, rot (1, x) = x) (hmul : ∀ z w x, rot (z, rot (w, x)) = rot (z * w, x)) (c : ℝ) :
    (Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × M.carrier))
      ≃ₘ^∞⟮(𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m)), (𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m))⟯
      (Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × M.carrier)) where
  toFun p := (p.1, p.2.1,
    rot (Circle.exp (2 * Real.pi * profile (p.1 : ℝ) * (profile (p.2.1 : ℝ) - c)), p.2.2))
  invFun p := (p.1, p.2.1,
    rot (Circle.exp (-(2 * Real.pi * profile (p.1 : ℝ)) * (profile (p.2.1 : ℝ) - c)), p.2.2))
  left_inv p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change rot (_, rot (_, p.2.2)) = p.2.2
    rw [hmul, ← Circle.exp_add, neg_mul, neg_add_cancel, Circle.exp_zero, hone]
  right_inv p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change rot (_, rot (_, p.2.2)) = p.2.2
    rw [hmul, ← Circle.exp_add, neg_mul, add_neg_cancel, Circle.exp_zero, hone]
  contMDiff_toFun := contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
    (hrot.comp ((contMDiff_circleExp.comp
      ((contMDiff_const.mul (contDiff_profile.contMDiff.comp
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst))).mul ((contDiff_profile.contMDiff.comp
        (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp contMDiff_snd))).sub
          contMDiff_const))).prodMk (contMDiff_snd.comp contMDiff_snd))))
  contMDiff_invFun := contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
    (hrot.comp ((contMDiff_circleExp.comp
      ((contMDiff_const.mul (contDiff_profile.contMDiff.comp
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst))).neg.mul ((contDiff_profile.contMDiff.comp
        (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp contMDiff_snd))).sub
          contMDiff_const))).prodMk (contMDiff_snd.comp contMDiff_snd))))

/-- The profile vanishes on the collar of the lower end of a cylinder. -/
theorem profile_cylinderInCollar {X : Type} {t : EuclideanHalfSpace 1} (ht : t.1 0 < 1) (x : X) :
    profile ((_root_.BordismB.cylinderInCollar X (t, x)).1 : ℝ) = 0 := by
  have h0 := halfLineCoord_nonneg t
  have ht' : halfLineCoord t < 1 := ht
  rw [_root_.BordismB.cylinderInCollar_fst, _root_.BordismB.collarProfile, profile_of_le]
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The profile is `1` on the collar of the upper end of a cylinder. -/
theorem profile_cylinderOutCollar {X : Type} {t : EuclideanHalfSpace 1} (ht : t.1 0 < 1) (x : X) :
    profile ((_root_.BordismB.cylinderOutCollar X (t, x)).1 : ℝ) = 1 := by
  have h0 := halfLineCoord_nonneg t
  have ht' : halfLineCoord t < 1 := ht
  rw [_root_.BordismB.cylinderOutCollar_fst, _root_.BordismB.collarProfile, profile_of_ge]
  rw [le_sub_comm, div_le_iff₀ (by linarith)]
  linarith

/-- The mapping cylinder of the turn of a cylinder is diffeomorphic to the cylinder by a map
which respects the collars of the source and of the target, and that of either one of the two
sides. -/
theorem exists_endsDiffeomorph (rot : Circle × M.carrier → M.carrier)
    (hrot : ContMDiff ((𝓡 1).prod (𝓡 m)) (𝓡 m) ∞ rot)
    (hone : ∀ x, rot (1, x) = x) (hmul : ∀ z w x, rot (z, rot (w, x)) = rot (z * w, x))
    {c : ℝ} (hc : Circle.exp (2 * Real.pi * c) = 1) :
    let τ := turnCollarDiffeo rot hrot hone hmul
    let W := TwoBordism.mappingCylinder τ.toDiffeomorph τ.inCollar τ.outCollar
    let W' := TwoBordism.cylinder (cylinder M)
    ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
      ∃ ε : ℝ, 0 < ε ∧
        (∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
          ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
        (∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
          ψ (W.targetCollar p) = W'.targetCollar p) ∧
        (c = 0 → ∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
          ψ (W.inCollar p) = W'.inCollar p) ∧
        (c = 1 → ∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
          ψ (W.outCollar p) = W'.outCollar p) := by
  intro τ W W'
  let D : (Icc (0 : ℝ) 1 × (cylinder M).carrier)
      ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m))⟯
      (Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × M.carrier)) :=
    { toEquiv := (_root_.Equiv.refl _).prodCongr (cylinderDiffeomorph M).toEquiv
      contMDiff_toFun := contMDiff_fst.prodMk
        ((cylinderDiffeomorph M).contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk
        ((cylinderDiffeomorph M).symm.contMDiff.comp contMDiff_snd) }
  refine ⟨D.trans ((squareTurn rot hrot hone hmul c).trans D.symm), 1, one_pos,
    fun p hp => ?_, fun p hp => ?_, fun h p hp => ?_, fun h p hp => ?_⟩
  all_goals
    refine Prod.ext rfl ((cylinderDiffeomorph M).injective ?_)
    refine ((cylinderDiffeomorph M).apply_symm_apply _).trans ?_
  · change (_, rot (Circle.exp (2 * Real.pi *
      profile ((_root_.BordismB.cylinderInCollar (cylinder M).carrier p).1 : ℝ) * _), _)) = _
    rw [profile_cylinderInCollar hp, mul_zero, zero_mul, Circle.exp_zero, hone]
    rfl
  · change (_, rot (Circle.exp (2 * Real.pi *
      profile ((_root_.BordismB.cylinderOutCollar (cylinder M).carrier p).1 : ℝ) * _), _)) = _
    rw [profile_cylinderOutCollar hp, mul_one, mul_sub, Circle.exp_sub, hc, div_one]
    exact congrArg (cylinderDiffeomorph M) (τ.toDiffeomorph.apply_symm_apply p.2)
  · change (_, rot (Circle.exp (_ * (profile ((_root_.BordismB.cylinderInCollar M.carrier
      (p.1, (cylinderDiffeomorph M p.2).2)).1 : ℝ) - c)), _)) = _
    rw [profile_cylinderInCollar hp, h, sub_zero, mul_zero, Circle.exp_zero, hone]
    rfl
  · change (_, rot (Circle.exp (_ * (profile ((_root_.BordismB.cylinderOutCollar M.carrier
      (p.1, (cylinderDiffeomorph M p.2).2)).1 : ℝ) - c)), _)) = _
    rw [profile_cylinderOutCollar hp, h, sub_self, mul_zero, Circle.exp_zero, hone]
    rfl

/-- Over the circle there are two bordisms between bordisms which are not equivalent, although
one diffeomorphism between them respects the collars of the source, of the target and of the first
side, and another respects those of the source, of the target and of the second side: neither of
the two clauses on the sides can be left out. -/
theorem exists_sideDiffeomorph_not_equiv :
    ∃ (M : ClosedManifold 1) (_ : Nonempty M.carrier) (S : BordismB M M)
      (W W' : TwoBordism S S),
      (∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ W'.carrier,
        ∃ ε : ℝ, 0 < ε ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.targetCollar p) = W'.targetCollar p) ∧
          ∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
            ψ (W.inCollar p) = W'.inCollar p) ∧
      (∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ W'.carrier,
        ∃ ε : ℝ, 0 < ε ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.targetCollar p) = W'.targetCollar p) ∧
          ∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
            ψ (W.outCollar p) = W'.outCollar p) ∧
      ¬ W.Equiv W' := by
  let rot : Circle × circleManifold.carrier → circleManifold.carrier :=
    fun p : Circle × Circle => p.1 * p.2
  have hone : ∀ x, rot (1, x) = x := fun x : Circle => one_mul x
  have hmul : ∀ z w x, rot (z, rot (w, x)) = rot (z * w, x) :=
    fun z w (x : Circle) => (mul_assoc z w x).symm
  obtain ⟨ψ, ε, hε, hs, ht, hin, -⟩ := exists_endsDiffeomorph rot contMDiff_circle_mul hone hmul
    (c := 0) (by rw [mul_zero, Circle.exp_zero])
  obtain ⟨ψ', ε', hε', hs', ht', -, hout⟩ := exists_endsDiffeomorph rot contMDiff_circle_mul hone
    hmul (c := 1) (by rw [mul_one, Circle.exp_two_pi])
  exact ⟨circleManifold, ⟨(1 : Circle)⟩, cylinder circleManifold, _, _,
    ⟨ψ, ε, hε, hs, ht, hin rfl⟩, ⟨ψ', ε', hε', hs', ht', hout rfl⟩, fun h =>
    ofDiffeo_turnCollarDiffeo_ne_id (M := circleManifold) rot contMDiff_circle_mul hone hmul id
      continuous_id (fun _ _ => rfl) (1 : Circle) (TwoBordism.Class.mk_eq_mk_iff.2 h)⟩

/-- Over the circle there are two bordisms between bordisms which some diffeomorphism carries
into one another respecting the collars of source and target, and which are not equivalent. -/
theorem exists_endsDiffeomorph_not_equiv :
    ∃ (M : ClosedManifold 1) (_ : Nonempty M.carrier) (S : BordismB M M)
      (W W' : TwoBordism S S),
      (∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ W'.carrier,
        ∃ ε : ℝ, 0 < ε ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
          ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.targetCollar p) = W'.targetCollar p) ∧
      ¬ W.Equiv W' :=
  let ⟨M, hM, S, W, W', ⟨ψ, ε, hε, hs, ht, _⟩, _, h⟩ := exists_sideDiffeomorph_not_equiv
  ⟨M, hM, S, W, W', ⟨ψ, ε, hε, hs, ht⟩, h⟩

end BordismB

end

end Unoriented
