/-
Tests for Fox colourings of links of the 3-sphere.
-/
import Canon.Knot.FoxColouring
import Canon.Knot.HomCount
import Canon.Knot.Standard
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Knot.MeridianReflection
import Canon.Lemmas.Knot.GroupHomCount
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.FundamentalGroup.BasePoint

namespace Knot

namespace FoxColouringSanity

open scoped Manifold
open Metric FundamentalGroup

section Links

variable {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- The homomorphism that sends everything to the neutral element is not a colouring of a link
that has a component: the neutral element is not a reflection. -/
theorem not_isFoxColouring_one (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
    (p : ℕ) (x : L.complement) :
    ¬ L.IsFoxColouring p (1 : FundamentalGroup L.complement x →* DihedralGroup p) := by
  intro h
  obtain ⟨g, hg⟩ := L.exists_isMeridian_at 0 x
  obtain ⟨j, hj⟩ := h 0 g hg
  rw [MonoidHom.one_apply, DihedralGroup.one_def] at hj
  cases hj

/-- For a link without components every homomorphism is a colouring: there is no meridian. -/
theorem isFoxColouring_of_isEmpty (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (p : ℕ) {x : L.complement} (ρ : FundamentalGroup L.complement x →* DihedralGroup p) :
    L.IsFoxColouring p ρ :=
  fun i => i.elim0

/-- One meridian for each component is enough: a homomorphism is a colouring as soon as it sends
one chosen meridian of each component to a reflection. -/
theorem isFoxColouring_iff_of_isMeridian {p : ℕ} {x : L.complement}
    (ρ : FundamentalGroup L.complement x →* DihedralGroup p)
    (m : Fin n → FundamentalGroup L.complement x) (hm : ∀ i, L.IsMeridian i (m i)) :
    L.IsFoxColouring p ρ ↔
      ∀ i, ρ (m i) ∈ Set.range (DihedralGroup.sr : ZMod p → DihedralGroup p) :=
  ⟨fun h i => h i _ (hm i),
    fun h i _ hg => (L.map_mem_range_sr_iff_of_isMeridian ρ hg (hm i)).2 (h i)⟩

/-- A colouring sends every meridian to an element of order at most two. -/
theorem IsFoxColouring.map_mul_self {p : ℕ} {x : L.complement}
    {ρ : FundamentalGroup L.complement x →* DihedralGroup p} (h : L.IsFoxColouring p ρ)
    {i : Fin n} {g : FundamentalGroup L.complement x} (hg : L.IsMeridian i g) :
    ρ g * ρ g = 1 := by
  obtain ⟨a, ha⟩ := h i g hg
  rw [← ha]
  simp

/-- A colouring sends the product of two meridians to a rotation. -/
theorem IsFoxColouring.map_mul_mem_range_r {p : ℕ} {x : L.complement}
    {ρ : FundamentalGroup L.complement x →* DihedralGroup p} (h : L.IsFoxColouring p ρ)
    {i j : Fin n} {g g' : FundamentalGroup L.complement x} (hg : L.IsMeridian i g)
    (hg' : L.IsMeridian j g') :
    ρ (g * g') ∈ Set.range (DihedralGroup.r : ZMod p → DihedralGroup p) := by
  obtain ⟨a, ha⟩ := h i g hg
  obtain ⟨b, hb⟩ := h j g' hg'
  rw [map_mul, ← ha, ← hb, DihedralGroup.sr_mul_sr]
  exact ⟨_, rfl⟩

/-- The constant colourings: for every reflection of `D_p` there is a colouring that sends all
the meridians of the link to this reflection. -/
theorem exists_isFoxColouring_forall_eq_sr (p : ℕ) (x : L.complement) (j : ZMod p) :
    ∃ ρ : FundamentalGroup L.complement x →* DihedralGroup p, L.IsFoxColouring p ρ ∧
      ∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
        ρ g = DihedralGroup.sr j := by
  obtain ⟨ρ, hρ⟩ := L.exists_monoidHom_forall_isMeridian_eq (DihedralGroup.sr j) x
  exact ⟨ρ, fun i g hg => ⟨j, (hρ i g hg).symm⟩, hρ⟩

/-- Moving the base point along a path of the complement carries colourings to colourings. -/
theorem isFoxColouring_comp_path_iff {p : ℕ} {x y : L.complement} (γ : Path x y)
    (ρ : FundamentalGroup L.complement y →* DihedralGroup p) :
    L.IsFoxColouring p (ρ.comp (fundamentalGroupMulEquivOfPath γ).toMonoidHom) ↔
      L.IsFoxColouring p ρ := by
  constructor
  · intro h i g hg
    have h1 := h i _ (hg.map_path γ.symm)
    have h2 := fundamentalGroupMulEquivOfPath_symm_apply γ.symm g
    rw [Path.symm_symm] at h2
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h2] at h1
    exact h1
  · intro h i g hg
    exact h i _ (hg.map_path γ)

/-- Membership in the set of colourings is the property of being a colouring. -/
theorem mem_foxColourings_iff {p : ℕ} {x : L.complement}
    (ρ : FundamentalGroup L.complement x →* DihedralGroup p) :
    ρ ∈ L.foxColourings p x ↔ L.IsFoxColouring p ρ :=
  Iff.rfl

/-- The number of elements of the set of colourings is the number of the homomorphisms that are
colourings. -/
theorem ncard_foxColourings (p : ℕ) (x : L.complement) :
    (L.foxColourings p x).ncard =
      Nat.card {ρ : FundamentalGroup L.complement x →* DihedralGroup p // L.IsFoxColouring p ρ} :=
  (Nat.card_coe_set_eq (L.foxColourings p x)).symm

/-- The homomorphism that sends everything to the neutral element is not in the set of
colourings of a link that has a component. -/
theorem one_notMem_foxColourings
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) (p : ℕ)
    (x : L.complement) :
    (1 : FundamentalGroup L.complement x →* DihedralGroup p) ∉ L.foxColourings p x :=
  not_isFoxColouring_one L p x

/-- For a link without components the set of colourings is the set of all the homomorphisms,
the one that sends everything to the neutral element included. -/
theorem foxColourings_eq_univ_of_isEmpty
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (p : ℕ) (x : L.complement) :
    L.foxColourings p x = Set.univ :=
  Set.eq_univ_of_forall fun ρ => isFoxColouring_of_isEmpty L p ρ

/-- The set of colourings is carried to itself by the conjugations of `D_p`: a colouring followed
by a conjugation is a colouring. -/
theorem conj_comp_mem_foxColourings {p : ℕ} {x : L.complement}
    {ρ : FundamentalGroup L.complement x →* DihedralGroup p} (h : ρ ∈ L.foxColourings p x)
    (d : DihedralGroup p) :
    (MulAut.conj d).toMonoidHom.comp ρ ∈ L.foxColourings p x := by
  intro i g hg
  obtain ⟨a, ha⟩ := h i g hg
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← ha]
  cases d with
  | r b => exact ⟨_, by simp [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; rfl⟩
  | sr b => exact ⟨_, by simp [DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]; rfl⟩

/-- The number of colourings does not depend on the base point: the complement of a link of the
3-sphere is path-connected. -/
theorem ncard_foxColourings_eq (p : ℕ) (x y : L.complement) :
    (L.foxColourings p x).ncard = (L.foxColourings p y).ncard := by
  have := L.pathConnectedSpace_complement_sphere
  let γ : Path x y := PathConnectedSpace.somePath x y
  rw [ncard_foxColourings, ncard_foxColourings]
  refine Nat.card_congr (Equiv.symm ((MulEquiv.monoidHomCongrLeftEquiv
    (fundamentalGroupMulEquivOfPath γ)).symm.subtypeEquiv fun ρ => ?_))
  exact (isFoxColouring_comp_path_iff L γ ρ).symm

end Links

/-! ### The unknot -/

/-- The unknot of the 3-sphere has `p` colourings in `D_p`, the constant ones: its group is
generated by a meridian, which can go to any of the `p` reflections. -/
theorem ncard_foxColourings_unknot_toSphere (p : ℕ) (x : unknot.toSphere.complement) :
    (unknot.toSphere.foxColourings p x).ncard = p :=
  (ncard_foxColourings unknot.toSphere p x).trans
    ((card_monoidHom_unknot_forall_isMeridian x (DihedralGroup p)
      (· ∈ Set.range (DihedralGroup.sr : ZMod p → DihedralGroup p))).trans
      (DihedralGroup.card_range_sr p))

/-- The unknot has three colourings in `D₃` and five in `D₅`. -/
theorem ncard_foxColourings_unknot_toSphere_three_five (x : unknot.toSphere.complement) :
    (unknot.toSphere.foxColourings 3 x).ncard = 3 ∧
      (unknot.toSphere.foxColourings 5 x).ncard = 5 :=
  ⟨ncard_foxColourings_unknot_toSphere 3 x, ncard_foxColourings_unknot_toSphere 5 x⟩

/-! ### Knots -/

section Knots

variable (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- For a knot of the 3-sphere the colourings are the homomorphisms from the group of the knot to
`D_p` other than the `p` homomorphisms that send the meridians to a rotation: the number of
colourings plus `p` is the number `Knot.Link.homCount` of all the homomorphisms to `D_p`. -/
theorem ncard_foxColourings_add_eq_homCount (p : ℕ) [NeZero p] (x : K.complement) :
    (K.foxColourings p x).ncard + p = K.homCount x (DihedralGroup p) := by
  rw [ncard_foxColourings]
  have hfin : Finite (FundamentalGroup K.complement x →* DihedralGroup p) :=
    K.finite_monoidHom_fundamentalGroup_complement_knot x _
  have h := K.card_monoidHom_dihedralGroup_not_forall_isMeridian x p
  classical
  calc Nat.card {ρ : FundamentalGroup K.complement x →* DihedralGroup p //
            K.IsFoxColouring p ρ} + p
      = Nat.card {ρ : FundamentalGroup K.complement x →* DihedralGroup p //
            K.IsFoxColouring p ρ} +
          Nat.card {ρ : FundamentalGroup K.complement x →* DihedralGroup p //
            ¬ K.IsFoxColouring p ρ} := congrArg (Nat.card {ρ : FundamentalGroup K.complement x →*
              DihedralGroup p // K.IsFoxColouring p ρ} + ·) h.symm
    _ = Nat.card ({ρ : FundamentalGroup K.complement x →* DihedralGroup p //
            K.IsFoxColouring p ρ} ⊕
          {ρ : FundamentalGroup K.complement x →* DihedralGroup p //
            ¬ K.IsFoxColouring p ρ}) := Nat.card_sum.symm
    _ = K.homCount x (DihedralGroup p) := Nat.card_congr (Equiv.sumCompl _)

/-- A knot of the 3-sphere has at least the `p` constant colourings in `D_p`, `p ≥ 1`. -/
theorem le_ncard_foxColourings (p : ℕ) [NeZero p] (x : K.complement) :
    p ≤ (K.foxColourings p x).ncard := by
  rw [ncard_foxColourings]
  have hfin : Finite (FundamentalGroup K.complement x →* DihedralGroup p) :=
    K.finite_monoidHom_fundamentalGroup_complement_knot x _
  obtain ⟨m, hm⟩ := K.exists_isMeridian_at 0 x
  choose φ hφ hφm using exists_isFoxColouring_forall_eq_sr K p x
  have hinj : Function.Injective fun j : ZMod p =>
      (⟨φ j, hφ j⟩ : {ρ : FundamentalGroup K.complement x →* DihedralGroup p //
        K.IsFoxColouring p ρ}) := by
    intro j j' h
    have h1 : φ j m = φ j' m := congrArg (fun ρ => ρ.1 m) h
    rw [hφm j 0 m hm, hφm j' 0 m hm] at h1
    exact DihedralGroup.sr.inj h1
  have h := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_zmod] at h

/-- For a knot and `p ≥ 1` the set of colourings is finite, so that the number of its elements is
a genuine count. -/
theorem finite_foxColourings (p : ℕ) [NeZero p] (x : K.complement) :
    (K.foxColourings p x).Finite :=
  have := K.finite_monoidHom_fundamentalGroup_complement_knot x (DihedralGroup p)
  Set.toFinite _

/-- For `p = 0` the group `D_p` is infinite and a knot has infinitely many colourings, a constant
one for each integer. -/
theorem infinite_foxColourings_zero (x : K.complement) : (K.foxColourings 0 x).Infinite := by
  obtain ⟨m, hm⟩ := K.exists_isMeridian_at 0 x
  choose φ hφ hφm using exists_isFoxColouring_forall_eq_sr K 0 x
  have : Infinite (ZMod 0) := inferInstanceAs (Infinite ℤ)
  refine Set.infinite_of_injective_forall_mem (f := φ) (fun j j' h => ?_) hφ
  have h1 : φ j m = φ j' m := congrArg (fun ρ => ρ m) h
  rw [hφm j 0 m hm, hφm j' 0 m hm] at h1
  exact DihedralGroup.sr.inj h1

end Knots

/-! ### The trefoil -/

/-- The group of the left-handed trefoil of the 3-sphere is generated by two elements `a` and `b`
with the one relation `a⁻³ = b²`: its homomorphisms to a group `G` are counted by the pairs of
elements of `G` with this relation, at every base point. -/
theorem homCount_leftTrefoil_toSphere (x : leftTrefoil.toSphere.complement) (G : Type*)
    [Group G] :
    leftTrefoil.toSphere.homCount x G =
      Nat.card {g : G × G // g.1 ^ (-3 : ℤ) = g.2 ^ (2 : ℤ)} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ⟩ := (TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot
    (by decide)).coarseEquivalent_carrier_sphere
  have hc : φ '' leftTrefoil.toSphere.carrierᶜ = (torusKnot (-3) 2 (by decide)).carrierᶜ := by
    rw [Set.image_compl_eq φ.bijective, hφ]
  let f : ↥(leftTrefoil.toSphere.carrierᶜ) ≃ₜ ↥((torusKnot (-3) 2 (by decide)).carrierᶜ) :=
    (φ.image _).trans (Homeomorph.setCongr hc)
  rw [← card_monoidHom_fundamentalGroup_complement_torusKnot (-3) 2 (by decide) (f x) G]
  exact Nat.card_congr
    (FundamentalGroup.mulEquivOfHomotopyEquiv f.toHomotopyEquiv x).monoidHomCongrLeftEquiv

/-- The left-handed trefoil has nine colourings in `D₃`: the three constant ones and six
others. -/
theorem ncard_foxColourings_leftTrefoil_toSphere_three
    (x : leftTrefoil.toSphere.complement) :
    (leftTrefoil.toSphere.foxColourings 3 x).ncard = 9 := by
  have h := ncard_foxColourings_add_eq_homCount leftTrefoil.toSphere 3 x
  rw [homCount_leftTrefoil_toSphere] at h
  have hc : Nat.card {g : DihedralGroup 3 × DihedralGroup 3 //
      g.1 ^ (-3 : ℤ) = g.2 ^ (2 : ℤ)} = 12 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  omega

/-- The left-handed trefoil has only the five constant colourings in `D₅`. -/
theorem ncard_foxColourings_leftTrefoil_toSphere_five
    (x : leftTrefoil.toSphere.complement) :
    (leftTrefoil.toSphere.foxColourings 5 x).ncard = 5 := by
  have h := ncard_foxColourings_add_eq_homCount leftTrefoil.toSphere 5 x
  rw [homCount_leftTrefoil_toSphere, Nat.card_dihedralGroup_five_zpow_eq_zpow] at h
  omega

/-- The number of colourings in `D₃` tells the trefoil from the unknot. -/
theorem ncard_foxColourings_leftTrefoil_toSphere_ne_unknot_toSphere
    (x : leftTrefoil.toSphere.complement) (y : unknot.toSphere.complement) :
    (leftTrefoil.toSphere.foxColourings 3 x).ncard ≠ (unknot.toSphere.foxColourings 3 y).ncard := by
  rw [ncard_foxColourings_leftTrefoil_toSphere_three, ncard_foxColourings_unknot_toSphere]
  decide

end FoxColouringSanity

end Knot
