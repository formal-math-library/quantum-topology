import Canon.AlgebraicTopology.TQFT.FiniteGauge.PullPush

open CategoryTheory

noncomputable section

namespace PullPushWidening.PushforwardAtTheIntegers

open CategoryTheory.Groupoid

/-- The integers, written multiplicatively, are infinite. -/
theorem infinite_multiplicative_int : Infinite (Multiplicative ℤ) :=
  Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective

/-- The automorphisms of an object of the homotopy fibre of `BG → pt` are the elements of `G`:
an automorphism of `(h, t h ⟶ y)` is an automorphism of `h`, the triangle over the point
commuting of itself. -/
def fibreAutEquiv (G : Type) [Group G] (y : Discrete PUnit.{1})
    (b : CostructuredArrow (Functor.star (SingleObj G)) y) : (b ⟶ b) ≃ G where
  toFun m := m.left
  invFun α := CostructuredArrow.homMk (show b.left ⟶ b.left from α) (Subsingleton.elim _ _)
  left_inv _ := CostructuredArrow.hom_ext _ _ rfl
  right_inv _ := rfl

/-- The pushforward of the constant function `1` along `BG → pt` is `(Nat.card G)⁻¹`, for every
group `G`: the fibre has one class, with automorphism group `G`. For finite `G` this is the
printed `1/#G`; for infinite `G` it is `0`. -/
theorem pushforward_star_singleObj_one (G : Type) [Group G] (y) :
    pushforward (Functor.star (SingleObj G)) (fun _ => 1) y = (Nat.card G : ℂ)⁻¹ := by
  let t := Functor.star (SingleObj G)
  let a : CostructuredArrow t y.out := CostructuredArrow.mk (Y := SingleObj.star G) ⟨⟨rfl⟩⟩
  let _ : Unique (_root_.Quotient (isIsomorphicSetoid (CostructuredArrow t y.out))) :=
    { default := _root_.Quotient.mk _ a
      uniq := fun c => _root_.Quotient.inductionOn c fun b => _root_.Quotient.sound
        ⟨CostructuredArrow.isoMk (Iso.refl _ : b.left ≅ a.left) (Subsingleton.elim _ _)⟩ }
  have hcard (b : CostructuredArrow t y.out) : Nat.card (b ⟶ b) = Nat.card G :=
    Nat.card_congr (fibreAutEquiv G y.out b)
  rw [pushforward, tsum_fintype, Fintype.sum_unique, hcard, mul_one]

/-- The instance, fact one: the pushforward of `1` along `Bℤ → pt` (`ℤ` written
multiplicatively) is `0`. Outside Freed's hypothesis: the automorphism group `ℤ` of the one fibre
class is infinite and contributes `Nat.card = 0`. -/
theorem pushforward_star_singleObj_int_one (y) :
    pushforward (Functor.star (SingleObj (Multiplicative ℤ))) (fun _ => 1) y = 0 := by
  have := infinite_multiplicative_int
  rw [pushforward_star_singleObj_one, Nat.card_eq_zero_of_infinite, Nat.cast_zero, inv_zero]

/-- The instance, fact one for the pull-push: the span `Bℤ ← Bℤ → pt`, with legs the identity and
the functor to the point, sends the constant function `1` to `0`. -/
theorem pullPush_star_singleObj_int_one (y) :
    (⟨SingleObj (Multiplicative ℤ), 𝟭 _, Functor.star _⟩ :
        Correspondence (SingleObj (Multiplicative ℤ)) (Discrete PUnit.{1})).pullPush
      (fun _ => 1) y = 0 :=
  pushforward_star_singleObj_int_one y

/-- The same instance, fact two: Freed's hypothesis, as we formalise it, fails there. Every object of the homotopy
fibre of `Bℤ → pt` has an infinite automorphism group. -/
theorem infinite_fibreAut_star_singleObj_int (y : Discrete PUnit.{1})
    (b : CostructuredArrow (Functor.star (SingleObj (Multiplicative ℤ))) y) :
    Infinite (b ⟶ b) :=
  haveI := infinite_multiplicative_int
  Infinite.of_injective _ (fibreAutEquiv (Multiplicative ℤ) y b).symm.injective

/-- The printed case given back: for a group of order two the pushforward of `1` along
`BG → pt` is `1/2`. -/
theorem pushforward_star_singleObj_zmod_two_one (y) :
    pushforward (Functor.star (SingleObj (Multiplicative (ZMod 2)))) (fun _ => 1) y = 2⁻¹ := by
  rw [pushforward_star_singleObj_one, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  norm_num

end PullPushWidening.PushforwardAtTheIntegers
