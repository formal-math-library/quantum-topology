/-
The gluing of sectors after a half turn.
-/
import Canon.Lemmas.ConformalNet.Dual.HorizontalTurned
import Canon.Lemmas.ConformalNet.Dual.Rotated
import Canon.Lemmas.VonNeumann.TransposeBimodule.Basic
import Canon.Lemmas.VonNeumann.TransposeBimodule.Opposite

/-!
# Gluing after a half turn

A half turn exchanges the two sectors of a horizontal fusion, and the interval along which they
are glued is reflected about its middle, so the algebra there is read as the opposite one.  Connes
fusion over the opposite algebra is that in the opposite order, on the same space.

## Main results

* `ConformalNet.Sector.Gluing.exists_rotated`: the gluing of the rotated sectors, with the
  operators on the two factors exchanged.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Sector

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}

/-- After a half turn the gluing interval of the second sector acts from the right, reflected. -/
theorem rotated_firstBimodule_right (K : Sector D₂ E₂) (y : (B.alg gluingInterval).Elements) :
    (K.rotated.firstBimodule.right y).unop =
      K.secondBimodule.left (B.map gluingReflect y) := by
  show K.white _ _ (B.map _ (B.map toGluingBlack y)) =
    K.white _ _ (B.map toGluingWhite (B.map gluingReflect y))
  refine (K.white_incl isBlack_gluingBlack.isWhite_shifted isWhite_gluingWhite
    (by norm_num [gluingBlack, gluingWhite, Interval.shifted])
    (by norm_num [gluingBlack, gluingWhite, Interval.shifted]) _).symm.trans ?_
  rw [← B.map_comp, ← B.map_comp, ← B.map_comp]
  refine congrArg (fun g => K.white _ _ (B.map g y))
    (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
  show (1 - (t : ℝ)) + -2 = 0 - (t : ℝ) + -1
  ring

/-- After a half turn the gluing interval of the first sector acts from the left, reflected. -/
theorem rotated_secondBimodule_left (H : Sector D₁ E₁) (y : (B.alg gluingInterval).Elements) :
    H.rotated.secondBimodule.left y =
      (H.firstBimodule.right (B.map gluingReflect y)).unop := by
  show H.black _ _ (B.map _ (B.map toGluingWhite y)) =
    H.black _ _ (B.map toGluingBlack (B.map gluingReflect y))
  refine (H.black_incl isWhite_gluingWhite.isBlack_shifted isBlack_gluingBlack
    (by norm_num [gluingBlack, gluingWhite, Interval.shifted])
    (by norm_num [gluingBlack, gluingWhite, Interval.shifted]) _).symm.trans ?_
  rw [← B.map_comp, ← B.map_comp, ← B.map_comp]
  refine congrArg (fun g => H.black _ _ (B.map g y))
    (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
  show ((t : ℝ) + -1) + 2 = 1 - (0 - (t : ℝ))
  ring

variable {H : Sector D₁ E₁} {K : Sector D₂ E₂}

/-- **The gluing of two rotated sectors is theirs, in the opposite order.** An operator on the
first factor that commutes with the gluing interval is one on the second after the half turn, and
an operator on the second is one on the first. -/
theorem Gluing.exists_rotated (G : Gluing H K) :
    ∃ (G' : Gluing K.rotated H.rotated) (e : G'.space ≃ₗᵢ[ℂ] G.space),
      (∀ (a : H.space →L[ℂ] H.space) (T : G.space →L[ℂ] G.space)
          (T' : G'.space →L[ℂ] G'.space),
        (∀ y, a ∘L (H.firstBimodule.right y).unop = (H.firstBimodule.right y).unop ∘L a) →
        (∀ z, e (T' z) = T (e z)) → G.ActsOnFirst a T → G'.ActsOnSecond a T') ∧
      ∀ (b : K.space →L[ℂ] K.space) (T : G.space →L[ℂ] G.space)
          (T' : G'.space →L[ℂ] G'.space),
        (∀ z, e (T' z) = T (e z)) → G.ActsOnSecond b T → G'.ActsOnFirst b T' := by
  obtain ⟨R⟩ := (reflectedStandard G.std).nonempty_relativeTensorProduct
    K.rotated.firstBimodule H.rotated.secondBimodule
  set G' : Gluing K.rotated H.rotated := ⟨reflectedStandard G.std, R⟩
  have hb : Function.Bijective (B.map gluingReflect) :=
    Function.Involutive.bijective B.map_gluingReflect_map
  have hrep : ∀ y v, (reflectedStandard G.std).rep y v =
      (G.std.right (B.map gluingReflect y)).unop v := fun y v => by
    have hs : B.map gluingReflect (star y) = star (B.map gluingReflect y) := B.map_star ..
    have h : G.std.rep (B.map gluingReflect (star y)) (G.std.J v) =
        G.std.J ((reflectedStandard G.std).rep (star (star y)) (G.std.J (G.std.J v))) :=
      (reflectedStandard G.std).right_apply (star y) (G.std.J v)
    rw [star_star] at h
    have h' : G.std.J (G.std.rep (B.map gluingReflect (star y)) (G.std.J v)) =
        (reflectedStandard G.std).rep y v :=
      (congrArg (fun u : G.std.space => G.std.J u) h).trans ((G.std.J_J _).trans
        (congrArg (fun u : G.std.space => (reflectedStandard G.std).rep y u) (G.std.J_J v)))
    refine h'.symm.trans ?_
    exact ((G.std.right_apply (B.map gluingReflect y) v).trans
      (congrArg (fun x : (B.alg gluingInterval).Elements =>
        G.std.J (G.std.rep x (G.std.J v))) hs.symm)).symm
  obtain ⟨e, he⟩ := G.product.exists_opposite G'.product (B.map gluingReflect) hb.2
    (LinearIsometryEquiv.refl ℂ G.std.space) hrep (fun y v => rfl)
    (LinearIsometryEquiv.refl ℂ K.space)
    (fun y v => DFunLike.congr_fun (K.rotated_firstBimodule_right y) v)
    (LinearIsometryEquiv.refl ℂ H.space)
    (fun y v => DFunLike.congr_fun (H.rotated_secondBimodule_left y) v)
  have hleft : ∀ η : G'.std.boundedVectors K.rotated.firstBimodule, ∀ n,
      (η.1 : G.std.space →L[ℂ] K.space) ∘L G.std.rep n = K.secondBimodule.left n ∘L η.1 := by
    intro η n
    obtain ⟨y, rfl⟩ := hb.2 n
    refine ContinuousLinearMap.ext fun v => ?_
    refine (DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 η.2 y) v).trans ?_
    exact DFunLike.congr_fun (K.rotated_firstBimodule_right y) (η.1 v)
  refine ⟨G', e, fun a T T' ha hT hab η x => e.injective ?_,
    fun b T T' hT hab η η' x hη => e.injective ?_⟩
  · refine (hT _).trans ((congrArg T (he η η.1 (hleft η) (fun _ => rfl) x)).trans ?_)
    refine Eq.trans ?_ (he η η.1 (hleft η) (fun _ => rfl) (a x)).symm
    exact DFunLike.congr_fun (G.product.comp_pairing_of_first a ha T
      (fun ξ ξ' y h => hab ξ ξ' y h) η.1 (hleft η)) x
  · refine (hT _).trans ((congrArg T (he η η.1 (hleft η) (fun _ => rfl) x)).trans ?_)
    refine Eq.trans ?_ (he η' η'.1 (hleft η') (fun _ => rfl) x).symm
    exact DFunLike.congr_fun (G.product.comp_pairing_of_second b T hab η.1 η'.1 (hleft η)
      (hleft η') hη.symm) x

end Sector

end ConformalNet
