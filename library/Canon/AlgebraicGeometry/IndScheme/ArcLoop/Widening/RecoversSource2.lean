import Canon.AlgebraicGeometry.IndScheme.ArcLoop.Sanity

noncomputable section
universe u
open CategoryTheory Opposite HopfAlgebra
open scoped TensorProduct PowerSeries
namespace AlgebraicGeometry.ArcLoopSanity
section Alpha
variable {k : Type u} [CommRing k]
variable (L : CommAlgCat.{u} k ⥤ GrpCat.{u}) (P : ∀ R, Subgroup (L.obj R))
  (hP : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S), ∀ p ∈ P R, (L.map φ).hom p ∈ P S)
  (Xh X : CommAlgCat.{u} k ⥤ Type u) [∀ R, MulAction (L.obj R) (Xh.obj R)]
  (hact : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (a : L.obj R) (y : Xh.obj R),
    Xh.map φ (a • y) = (L.map φ).hom a • Xh.map φ y)
  (π : Xh ⟶ X) (hπ : ∀ R, ∀ p ∈ P R, ∀ y, π.app R (p • y) = π.app R y)
  (xh : Xh.obj (CommAlgCat.of k k))
attribute [local instance] selfAction

/-- The map from `formalCosetNeighborhood L P hP` at `R` to the naive quotient `P(R)\L(R)` of
all of `L(R)`, forgetting that a representative is near `1`.
See more: beilinson-drinfeld-hitchin, section 2.6.4, Remark.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
def toNaiveCosets (R : CommAlgCat.{u} k) :
    (formalCosetNeighborhood L P hP).obj R → Quotient (QuotientGroup.rightRel (P R)) :=
  Quotient.map' Subtype.val fun _ _ h => h

/-- In the source's regime `L_red = P` (on points: every
`a ∈ L(R)` lies in `P` modulo a nilpotent ideal), `formalCosetNeighborhood L P hP` at `R` is all
of the homogeneous space `P(R)\L(R)`: the near-one clause drops no coset.

The statement also assumes a hypothesis that the source does not make:
`P` lifts along nilpotent thickenings (`P(R) → P(R/J)` is onto). Where this holds the
statement agrees with the source; where it fails, the Lean definition keeps only the cosets with
a near-one representative, a part of the naive `P(R)\L(R)`, while the source's `P\L` is all of
it. The comparison is with the naive quotient of points, not
with the sheaf quotient or with `Spf O(l,P)`, which the library lacks.
See more: beilinson-drinfeld-hitchin, section 2.6.4, Remark.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
theorem formalCosetNeighborhood_toNaiveCosets_bijective (R : CommAlgCat.{u} k)
    (hred : ∀ a : L.obj R, ∃ J : Ideal R, IsNilpotent J ∧
      (L.map (quotMk R J)).hom a ∈ P (CommAlgCat.of k (R ⧸ J)))
    (hlift : ∀ J : Ideal R, IsNilpotent J → ∀ q ∈ P (CommAlgCat.of k (R ⧸ J)),
      ∃ p ∈ P R, (L.map (quotMk R J)).hom p = q) :
    Function.Bijective (toNaiveCosets L P hP R) := by
  refine ⟨fun z w h => ?_, fun z => ?_⟩
  · induction z using Quotient.inductionOn with
    | h a =>
    induction w using Quotient.inductionOn with
    | h b =>
      have h' : (Quotient.mk _ a.1 : Quotient (QuotientGroup.rightRel (P R))) =
          Quotient.mk _ b.1 := h
      have h'' : QuotientGroup.rightRel (P R) a.1 b.1 := Quotient.exact h'
      exact Quotient.sound h''
  · induction z using Quotient.inductionOn with
    | h a =>
      obtain ⟨J, hJ, ha⟩ := hred a
      obtain ⟨p, hp, hpa⟩ := hlift J hJ _ ha
      refine ⟨Quotient.mk _ ⟨p⁻¹ * a, J, hJ, ?_⟩, Quotient.sound ?_⟩
      · rw [map_mul, map_inv, hpa, inv_mul_cancel]
      · change QuotientGroup.rightRel (P R) (p⁻¹ * a) a
        rw [QuotientGroup.rightRel_apply, mul_inv_rev, inv_inv, mul_inv_cancel_left]
        exact hp

/-- BD's `α_{l x̂}(a) = α_{x̂}(a l)` for `l ∈ L(k)`:
`lpCoordinateMap` at `l·x̂` sends the coset of a near-one `a` where `lpCoordinateMap` at `x̂`
sends any near-one representative `b` of the coset `P·(a l)`. Such a `b` exists when
`l ∈ P(k)`, the source's regime `L(k) = P(k)`: take
`b = l⁻¹ a l`.
See more: beilinson-drinfeld-hitchin, section 2.6.4, Remark.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
theorem lpCoordinateMap_equivariant (l : L.obj (CommAlgCat.of k k)) (R : CommAlgCat.{u} k)
    (a b : {a : L.obj R // IsNearOne L R a})
    (hb : b.1 * (a.1 * (L.map (unitMap R)).hom l)⁻¹ ∈ P R) :
    (lpCoordinateMap L P hP Xh X hact π hπ (l • xh)).app R (Quotient.mk _ a) =
      (lpCoordinateMap L P hP Xh X hact π hπ xh).app R (Quotient.mk _ b) := by
  change π.app R (a.1 • Xh.map (unitMap R) (l • xh)) = π.app R (b.1 • Xh.map (unitMap R) xh)
  rw [hact, smul_smul, ← hπ R _ hb, smul_smul, inv_mul_cancel_right]

/-- The units `u` of `R` with `u - 1` nilpotent, the points of the formal multiplicative group.
See more: beilinson-drinfeld-hitchin, section 2.6.4, Remark.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
def nilUnits (R : Type*) [CommRing R] : Subgroup Rˣ where
  carrier := {u | IsNilpotent ((u : R) - 1)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have h : ((a * b : Rˣ) : R) - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by
      push_cast; ring
    change IsNilpotent (((a * b : Rˣ) : R) - 1)
    rw [h]
    exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_add
      ((Commute.all _ _).isNilpotent_mul_right ha) ha) hb
  inv_mem' {a} ha := by
    have h : ((a⁻¹ : Rˣ) : R) - 1 = -((a⁻¹ : Rˣ) * (a - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
    change IsNilpotent (((a⁻¹ : Rˣ) : R) - 1)
    rw [h]
    exact ((Commute.all _ _).isNilpotent_mul_left ha).neg

/-- The formal multiplicative group `R ↦ 1 + nil(R)`, a group ind-scheme of the pair
`(l, P) = (k, 1)`: `Lie = k`, reduced part `1`.
See more: beilinson-drinfeld-hitchin, section 2.6.4, Remark.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
def formalMulGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (nilUnits R)
  map {R S} φ := GrpCat.ofHom
    (((Units.map (φ.hom : R →* S)).comp (nilUnits R).subtype).codRestrict (nilUnits S) fun x => by
      change IsNilpotent ((φ.hom (x : Rˣ) : S) - 1)
      rw [← map_one φ.hom, ← map_sub]
      exact x.2.map φ.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- For the formal multiplicative group with `P = 1`, a case of the source's regime, every point
is near `1`: `formalCosetNeighborhood` at `R` is all of `L(R)`, and both hypotheses of
`formalCosetNeighborhood_toNaiveCosets_bijective` are met (the lifting one trivially, as `P = 1`).
See more: beilinson-drinfeld-hitchin, section 2.6.4, Remark.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
theorem formalCosetNeighborhood_formalMulGroup_bijective (R : CommAlgCat.{u} k) :
    Function.Bijective (toNaiveCosets formalMulGroup (fun _ => ⊥)
      (fun _ p hp => by rw [Subgroup.mem_bot.1 hp, map_one]; exact Subgroup.one_mem _) R) := by
  refine formalCosetNeighborhood_toNaiveCosets_bijective _ _ _ R (fun a => ?_)
    (fun J _ q hq => ?_)
  · obtain ⟨u, n, hn⟩ := a
    refine ⟨Ideal.span {(u : R) - 1}, ⟨n, ?_⟩, Subgroup.mem_bot.2 ?_⟩
    · rw [Ideal.span_singleton_pow, hn, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    · refine Subtype.ext (Units.ext ?_)
      change Ideal.Quotient.mk _ (u : R) = 1
      rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton_self _
  · exact ⟨1, Subgroup.one_mem _, by rw [map_one, (Subgroup.mem_bot.1 hq)]⟩

/-- Outside the source's regime the near-one clause matters:
for the constant functor `R ↦ ℤ/2` (the constant group `ℤ/2` on connected `R`; reduced, so
`L_red = L ≠ P = 1`), `formalCosetNeighborhood` misses the coset of the non-identity element, so
it is not all of the naive `P(R)\L(R)`, at `R = ℤ` over `ℤ`.
See more: beilinson-drinfeld-hitchin, section 2.6.4, Remark.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
theorem formalCosetNeighborhood_toNaiveCosets_not_surjective :
    ¬ Function.Surjective (toNaiveCosets
      ((Functor.const (CommAlgCat.{0} ℤ)).obj (GrpCat.of (Multiplicative (ZMod 2))))
      (fun _ => ⊥) (fun _ p hp => by rw [Subgroup.mem_bot.1 hp, map_one]; exact Subgroup.one_mem _)
      (CommAlgCat.of ℤ ℤ)) := by
  have key : ∀ (G : GrpCat.{0}) (g : G), g ≠ 1 → ¬ Function.Surjective (toNaiveCosets
      ((Functor.const (CommAlgCat.{0} ℤ)).obj G) (fun _ => ⊥)
      (fun _ p hp => by rw [Subgroup.mem_bot.1 hp, map_one]; exact Subgroup.one_mem _)
      (CommAlgCat.of ℤ ℤ)) := by
    intro G g hg hs
    obtain ⟨z, hz⟩ := hs (Quotient.mk _ g)
    induction z using Quotient.inductionOn with
    | h a =>
      obtain ⟨J, -, ha⟩ := a.2
      have h1 : a.1 = 1 := ha
      have h2 : (Quotient.mk _ a.1 : Quotient (QuotientGroup.rightRel (⊥ : Subgroup G))) =
          Quotient.mk _ g := hz
      have h3 : QuotientGroup.rightRel (⊥ : Subgroup G) a.1 g := Quotient.exact h2
      rw [QuotientGroup.rightRel_apply, h1, inv_one, mul_one, Subgroup.mem_bot] at h3
      exact hg h3
  exact key (GrpCat.of (Multiplicative (ZMod 2)))
    (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2))
    (show (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) ≠ 1 by decide)

end Alpha
end AlgebraicGeometry.ArcLoopSanity
end
