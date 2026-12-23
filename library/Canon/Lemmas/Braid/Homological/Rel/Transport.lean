import Canon.Lemmas.Braid.Homological.FractionRep
import Canon.Lemmas.Braid.Homological.Rel.DeckModule

/-!
# Relative classes as classes of the cover over the field of fractions

Let `B` be a set of configurations such that non-zero elements of the group ring `Λ` of the
covering group kill the homology of degrees `k` and `k + 1` of the part of the Lawrence–Krammer
cover above `B`.  Then the map from the homology `H` of degree `k + 1` of the cover to the
relative homology modulo the part above `B` becomes bijective over a field of fractions `F` of
`Λ` (`Braid.LKCover.bijective_baseChange_fromCover`), so that every relative class `e` has a
class `Braid.LKCover.fracClass F B (k + 1) e` in `F ⊗ H`.

The map `fracClass` is linear over `Λ`, it is compatible with the maps induced by the lifts of
homeomorphisms of the disc (`Braid.LKCover.fracClass_relMap_lift`) and with the enlargement of
`B` (`Braid.LKCover.fracClass_restrict`), and it kills exactly the torsion classes
(`Braid.LKCover.fracClass_eq_zero_iff`).  Hence an identity between relative classes in one
relative homology group gives the same identity in `F ⊗ H` for the homological representation
with coefficients in `F`.
-/

open TensorProduct

namespace Braid

namespace LKCover

variable {P : Finset (Metric.ball (0 : ℂ) 1)} (F : Type*) [Field F]
  [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]

/-- If non-zero elements of the group ring kill the homology of degrees `k` and `k + 1` of the
part of the cover above `B`, then the map from the homology of degree `k + 1` of the cover to
the relative homology modulo the part above `B` is bijective after extension of scalars to the
field of fractions. -/
theorem bijective_baseChange_fromCover
    [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] {B : Set (PairConfig P)}
    {k : ℕ} {lam lam' : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))} (hlam : lam ≠ 0)
    (hlam' : lam' ≠ 0)
    (h : ∀ y : subHomology P B k, lam • y = 0)
    (h' : ∀ y : subHomology P B (k + 1), lam' • y = 0) :
    Function.Bijective ((fromCover P B (k + 1)).baseChange F) :=
  ⟨baseChange_injective_of_torsion F _ hlam' fun _ hz =>
      smul_eq_zero_of_fromCover_eq_zero h' hz,
    baseChange_surjective_of_torsion F _ fun w =>
      (exists_fromCover_eq_smul h w).elim fun z hz => ⟨lam, hlam, z, hz⟩⟩

open Classical in
/-- The class in `F ⊗ H` of a relative class `e` of the cover modulo its part above `B`, for the
homology `H` of the cover and a field of fractions `F` of the group ring: the preimage of
`1 ⊗ e` under the extension of scalars of the map from `H` to the relative homology, when this
extension is bijective, and zero otherwise. -/
noncomputable def fracClass (B : Set (PairConfig P)) (k : ℕ) :
    relHomology P B k →ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
      F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology P k :=
  if h : Function.Bijective ((fromCover P B k).baseChange F) then
    ((LinearEquiv.ofBijective _ h).symm.toLinearMap.restrictScalars
        (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))) ∘ₗ
      TensorProduct.mk (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F (relHomology P B k) 1
  else 0

variable {F}

/-- The class `fracClass F B k e` is the preimage of `1 ⊗ e`. -/
theorem baseChange_fromCover_fracClass {B : Set (PairConfig P)} {k : ℕ}
    (hB : Function.Bijective ((fromCover P B k).baseChange F)) (e : relHomology P B k) :
    (fromCover P B k).baseChange F (fracClass F B k e) =
      (1 : F) ⊗ₜ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] e := by
  rw [fracClass, dif_pos hB]
  exact (LinearEquiv.ofBijective _ hB).apply_symm_apply _

/-- A vector of `F ⊗ H` whose image in the relative homology over `F` is `1 ⊗ e` is the class
of `e`. -/
theorem eq_fracClass {B : Set (PairConfig P)} {k : ℕ}
    (hB : Function.Bijective ((fromCover P B k).baseChange F)) {e : relHomology P B k}
    {x : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology P k}
    (hx : (fromCover P B k).baseChange F x =
      (1 : F) ⊗ₜ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] e) :
    x = fracClass F B k e :=
  hB.1 (hx.trans (baseChange_fromCover_fracClass hB e).symm)

/-- The class of a multiple of a relative class by an element of the group ring is the multiple
of its class by the image of this element in the field of fractions. -/
theorem fracClass_smul (B : Set (PairConfig P)) (k : ℕ)
    (a : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (e : relHomology P B k) :
    fracClass F B k (a • e) =
      algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F a • fracClass F B k e := by
  rw [map_smul, algebraMap_smul]

/-- The class of a relative class vanishes exactly when the relative class is a torsion
element. -/
theorem fracClass_eq_zero_iff [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    {B : Set (PairConfig P)} {k : ℕ}
    (hB : Function.Bijective ((fromCover P B k).baseChange F)) (e : relHomology P B k) :
    fracClass F B k e = 0 ↔
      ∃ a : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)), a ≠ 0 ∧ a • e = 0 := by
  rw [← one_tmul_eq_zero_iff F e, ← baseChange_fromCover_fracClass hB e,
    map_eq_zero_iff _ hB.1]

/-- The class of a relative class that is not a torsion element is not zero. -/
theorem fracClass_ne_zero [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    {B : Set (PairConfig P)} {k : ℕ}
    (hB : Function.Bijective ((fromCover P B k).baseChange F)) {e : relHomology P B k}
    (he : ∀ a : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)), a • e = 0 → a = 0) :
    fracClass F B k e ≠ 0 := fun h => by
  obtain ⟨a, ha, hae⟩ := (fracClass_eq_zero_iff hB e).1 h
  exact ha (he a hae)

/-- Over the field of fractions, the maps from the homology of the cover to the relative
homology groups are natural for the continuous self-maps of the cover that commute with the
covering transformations.  Here `L` is the map induced by `f` on the homology of the cover. -/
theorem baseChange_relMap_fromCover {B B' : Set (PairConfig P)} {k : ℕ}
    (f : C(LKCover P, LKCover P)) (hf : ∀ a x, f (deck P a x) = deck P a (f x))
    (hmaps : Set.MapsTo f (over P B) (over P B'))
    (L : coverHomology P k →ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology P k)
    (hL : ∀ z, L z = coverHomologyLinearMap P ℤ k f hf z)
    (x : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology P k) :
    (relMap P f hf hmaps k).baseChange F ((fromCover P B k).baseChange F x) =
      (fromCover P B' k).baseChange F (L.baseChange F x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a z =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, relMap_fromCover, hL]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Transport of the maps induced on relative homology.**  Let `f` be a continuous self-map
of the cover that commutes with the covering transformations and maps the part above `B` into
the part above `B'`, and let `L` be the map that `f` induces on the homology of the cover.  The
class of the image under `f` of a relative class modulo the part above `B` is the image of its
class under the extension of scalars of `L`. -/
theorem fracClass_relMap {B B' : Set (PairConfig P)} {k : ℕ}
    (hB : Function.Bijective ((fromCover P B k).baseChange F))
    (hB' : Function.Bijective ((fromCover P B' k).baseChange F)) (f : C(LKCover P, LKCover P))
    (hf : ∀ a x, f (deck P a x) = deck P a (f x))
    (hmaps : Set.MapsTo f (over P B) (over P B'))
    (L : coverHomology P k →ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology P k)
    (hL : ∀ z, L z = coverHomologyLinearMap P ℤ k f hf z) (e : relHomology P B k) :
    fracClass F B' k (relMap P f hf hmaps k e) = L.baseChange F (fracClass F B k e) := by
  refine (eq_fracClass hB' ?_).symm
  rw [← baseChange_relMap_fromCover f hf hmaps L hL, baseChange_fromCover_fracClass hB e,
    LinearMap.baseChange_tmul]

/-- **Transport of the action of a homeomorphism.**  Let the lift of a member `h` of the group
of the punctured disc map the part of the cover above `B` into the part above `B'`.  The class
of the image under the lift of a relative class modulo the part above `B` is the image of its
class under the action of the braid of `h` on `F ⊗ H`. -/
theorem fracClass_relMap_lift {B B' : Set (PairConfig P)} {k : ℕ}
    (hB : Function.Bijective ((fromCover P B k).baseChange F))
    (hB' : Function.Bijective ((fromCover P B' k).baseChange F)) (h : discHomeoGroup P)
    (hmaps : Set.MapsTo (lift P h) (over P B) (over P B')) (e : relHomology P B k) :
    fracClass F B' k (relMap P ((lift P h : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P))
        (lift_deck P h) hmaps k e) =
      coverHomologyRepBaseChange P k F (QuotientGroup.mk h) • fracClass F B k e :=
  fracClass_relMap hB hB' _ (lift_deck P h) hmaps
    (coverHomologyRep P k (QuotientGroup.mk h)).val (fun _ => rfl) e

/-- **The class of a relative class does not depend on the set.**  When the part of the cover
above `B` lies in the part above `B'`, a relative class modulo the part above `B` and its image
modulo the part above `B'` have the same class in `F ⊗ H`. -/
theorem fracClass_restrict {B B' : Set (PairConfig P)} {k : ℕ}
    (hB : Function.Bijective ((fromCover P B k).baseChange F))
    (hB' : Function.Bijective ((fromCover P B' k).baseChange F))
    (hid : ∀ a x, (ContinuousMap.id (LKCover P)) (deck P a x) =
      deck P a ((ContinuousMap.id (LKCover P)) x))
    (hmaps : Set.MapsTo (ContinuousMap.id (LKCover P)) (over P B) (over P B'))
    (e : relHomology P B k) :
    fracClass F B' k (relMap P (ContinuousMap.id (LKCover P)) hid hmaps k e) =
      fracClass F B k e := by
  refine (fracClass_relMap hB hB' _ hid hmaps LinearMap.id (fun z =>
    (LinearMap.congr_fun (coverHomologyMap_id P ℤ k) z).symm) e).trans ?_
  rw [LinearMap.baseChange_id, LinearMap.id_apply]

end LKCover

end Braid
