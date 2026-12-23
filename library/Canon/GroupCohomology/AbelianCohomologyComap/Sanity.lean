import Canon.GroupCohomology.AbelianCohomologyComap
import Canon.Lemmas.AbelianCocycle.Cyclic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the functoriality of abelian cohomology

* The class of `(ω, c)` goes to the class of the pair whose scalars are those at the images.
* The identity induces the identity and the composite the composite in the opposite order; the
  trivial homomorphism induces the trivial map, and automorphisms give a right action.
* The class of the semion is not killed along the projection of the cyclic group of order four
  onto that of order two: the twist scalar at the generator stays a square root of `-1`.
-/

namespace groupCohomology

namespace AbelianCohomologyComapSanity

section General

variable {K H G A : Type*} [CommGroup K] [CommGroup H] [CommGroup G] [CommGroup A]

/-- The class of a cocycle goes to the class of any cocycle with the pulled back scalars. -/
theorem comap_mk_eq (f : H →* G) (x : mulAbelianCocycles₃ G A) (y : mulAbelianCocycles₃ H A)
    (hω : ∀ a b c, y.1.1 a b c = x.1.1 (f a) (f b) (f c))
    (hc : ∀ a b, y.1.2 a b = x.1.2 (f a) (f b)) :
    mulAbelianCohomology₃.comap f (QuotientGroup.mk x) =
      (QuotientGroup.mk y : mulAbelianCohomology₃ H A) := by
  refine congrArg QuotientGroup.mk (Subtype.ext (Prod.ext ?_ ?_))
  · exact funext fun a => funext fun b => funext fun c => (hω a b c).symm
  · exact funext fun a => funext fun b => (hc a b).symm

/-- The identity induces the identity. -/
theorem comap_id (x : mulAbelianCohomology₃ G A) :
    mulAbelianCohomology₃.comap (MonoidHom.id G) x = x := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  exact comap_mk_eq _ x x (fun _ _ _ => rfl) fun _ _ => rfl

/-- A composite induces the composite in the opposite order. -/
theorem comap_comp (f : H →* G) (g : K →* H) (x : mulAbelianCohomology₃ G A) :
    mulAbelianCohomology₃.comap (f.comp g) x =
      mulAbelianCohomology₃.comap g (mulAbelianCohomology₃.comap f x) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  exact rfl

/-- The product of two automorphisms acts as the first followed by the second: a right action. -/
theorem comap_mulAut_mul (f g : MulAut G) (x : mulAbelianCohomology₃ G A) :
    mulAbelianCohomology₃.comap (f * g).toMonoidHom x =
      mulAbelianCohomology₃.comap g.toMonoidHom (mulAbelianCohomology₃.comap f.toMonoidHom x) :=
  comap_comp f.toMonoidHom g.toMonoidHom x

/-- The trivial homomorphism kills every class. -/
theorem comap_one (x : mulAbelianCohomology₃ G A) :
    mulAbelianCohomology₃.comap (1 : H →* G) x = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  have hω : x.1.1 1 1 1 = 1 := IsAbelianMulCocycle₃.assoc_one_mid_one x.2 1
  have hc : x.1.2 1 1 = 1 := (IsAbelianMulCocycle₃.quad_one x.2 :)
  exact (comap_mk_eq 1 x 1 (fun _ _ _ => hω.symm) fun _ _ => hc.symm).trans
    (QuotientGroup.mk_one _)

end General

section Semion

/-- The square root `2` of `-1` in the units of `ZMod 5`. -/
def imag : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The semion with values in the units of `ZMod 5`. -/
def semion : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  mulAbelianCocycles₃.cyclic (n := 2) imag (by decide) (by decide)

/-- The projection of the cyclic group of order four onto that of order two. -/
def proj : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom.toMultiplicative

/-- Pulled back along the projection onto the group of order two, the class of the semion has
twist scalar `2`, a square root of `-1`, at the generator, and so is not trivial. -/
theorem comap_proj_semion :
    ∃ y : mulAbelianCocycles₃ (Multiplicative (ZMod 4)) (ZMod 5)ˣ,
      mulAbelianCohomology₃.comap proj (QuotientGroup.mk semion) = QuotientGroup.mk y ∧
        y.1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = imag ∧
        mulAbelianCohomology₃.comap proj (QuotientGroup.mk semion) ≠ 1 := by
  have hy : (mulAbelianCocycles₃.comap proj semion).1.2 (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) = imag := by decide
  refine ⟨mulAbelianCocycles₃.comap proj semion, rfl, hy, fun h => ?_⟩
  obtain ⟨κ, hκ⟩ := (QuotientGroup.eq_one_iff _).1
    (show (QuotientGroup.mk (mulAbelianCocycles₃.comap proj semion) :
      mulAbelianCohomology₃ _ _) = 1 from h)
  rw [← hκ] at hy
  change κ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) /
    κ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = imag at hy
  rw [div_self'] at hy
  exact absurd hy (by decide)

end Semion

end AbelianCohomologyComapSanity

end groupCohomology
