import Canon.Clasper.PureBraidsOne
import Canon.Clasper.StringLinkMonoid.Sanity

/-!
# Tests for `Clasper.StringLinkClass.pureBraidsOne`

The group `P₁(S, n)` is tested against the loops of the strands in the fundamental group of
`S`: a class of string links lies in `L₁(S, n)` just when the loop of each strand is trivial.
On a simply connected surface, such as the plane, every pure braid is homotopically trivial, and
the braid of two strands in which the second turns once around the first is an example, which is
not the unit: `P₁` of the plane with two points is not trivial.  On the torus the strand that
turns once around the first circle is a pure braid that is not homotopically trivial, and so is
each of its powers but the unit.
-/

namespace Clasper

open Set TorusStrand
open scoped Manifold ContDiff Topology Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : Fin n ↪ I.interior S}

/-! ### Homotopy to the trivial string link -/

namespace VerticalStringLink

/-- The loop of a strand used here is the loop of the strand in the tests of the monoid of string
links. -/
theorem strandLoop_eq_loop (γ : VerticalStringLink I x) (i : Fin n) :
    γ.strandLoop i = γ.loop i :=
  rfl

/-- Example: the trivial string link is homotopic to itself, by the constant homotopy. -/
theorem isHomotopicToTrivial_trivial (x : Fin n ↪ I.interior S) :
    (trivial x).IsHomotopicToTrivial :=
  fun i => ⟨fun p => ((x i : S), p.2), continuous_const.prodMk continuous_snd,
    fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- A string link is homotopic to the trivial string link with fixed end points, in the
thickened surface, if and only if the loop of each strand is homotopic to the constant loop, in
the surface. -/
theorem isHomotopicToTrivial_iff_loop (γ : VerticalStringLink I x) :
    γ.IsHomotopicToTrivial ↔ ∀ i, (γ.loop i).Homotopic (Path.refl (x i : S)) :=
  isHomotopicToTrivial_iff γ

/-- Two isotopic string links are homotopic: if one of them is homotopic to the trivial string
link, so is the other. -/
theorem Isotopic.isHomotopicToTrivial_iff {γ γ' : VerticalStringLink I x} (h : γ.Isotopic γ') :
    γ.IsHomotopicToTrivial ↔ γ'.IsHomotopicToTrivial := by
  rw [isHomotopicToTrivial_iff_loop, isHomotopicToTrivial_iff_loop]
  exact forall_congr' fun i => ⟨fun hi => (h.loop_homotopic i).symm.trans hi,
    fun hi => (h.loop_homotopic i).trans hi⟩

/-- The stack, at any height, of two string links that are homotopic to the trivial string link
is homotopic to the trivial string link. -/
theorem IsHomotopicToTrivial.stack {γ γ' : VerticalStringLink I x}
    (hγ : γ.IsHomotopicToTrivial) (hγ' : γ'.IsHomotopicToTrivial) {a : ℝ} (h0 : 0 < a)
    (h1 : a < 1) : (VerticalStringLink.stack a h0 h1 γ γ').IsHomotopicToTrivial := by
  rw [(isotopic_stack_stack h0 h1 one_half_pos one_half_lt_one γ γ').isHomotopicToTrivial_iff,
    isHomotopicToTrivial_iff_loop]
  intro i
  rw [loop_stack]
  exact (((isHomotopicToTrivial_iff_loop γ).1 hγ i).hcomp
    ((isHomotopicToTrivial_iff_loop γ').1 hγ' i)).trans
      ⟨Path.Homotopy.reflTrans (Path.refl (x i : S))⟩

/-- Value: over a simply connected surface, such as a disc, the plane or a sphere, every string
link is homotopic to the trivial string link. -/
theorem isHomotopicToTrivial_of_simplyConnected [SimplyConnectedSpace S]
    (γ : VerticalStringLink I x) : γ.IsHomotopicToTrivial :=
  (isHomotopicToTrivial_iff_loop γ).2 fun _ => SimplyConnectedSpace.paths_homotopic _ _

end VerticalStringLink

/-! ### The submonoid `L₁(S, n)` -/

namespace StringLinkClass

open VerticalStringLink

/-- A class lies in `homotopicallyTrivial` if and only if each of its string links, not just
one of them, is homotopic to the trivial string link. -/
theorem mk_mem_homotopicallyTrivial_iff (γ : VerticalStringLink I x) :
    mk γ ∈ homotopicallyTrivial ↔ γ.IsHomotopicToTrivial := by
  refine ⟨?_, fun h => ⟨γ, h, rfl⟩⟩
  rintro ⟨γ', h', e⟩
  exact (mk_eq_mk_iff.1 e).isHomotopicToTrivial_iff.1 h'

/-- A class lies in `homotopicallyTrivial` if and only if the loop of each strand is trivial in
the fundamental group of `S`. -/
theorem mem_homotopicallyTrivial_iff_loopClass (a : StringLinkClass I x) :
    a ∈ homotopicallyTrivial ↔ ∀ i, loopClass i a = 1 := by
  obtain ⟨γ, rfl⟩ := exists_mk_eq a
  rw [mk_mem_homotopicallyTrivial_iff, isHomotopicToTrivial_iff_loop]
  refine forall_congr' fun i => ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg FundamentalGroup.fromPath (Quotient.sound h)
  · exact Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath h)

/-- Example: the unit of the monoid of string links lies in `homotopicallyTrivial`. -/
theorem monoid_one_mem_homotopicallyTrivial :
    (monoid.one : StringLinkClass I x) ∈ homotopicallyTrivial :=
  homotopicallyTrivial.one_mem

/-- The product of two classes in `homotopicallyTrivial` lies in `homotopicallyTrivial`. -/
theorem monoid_mul_mem_homotopicallyTrivial {a b : StringLinkClass I x}
    (ha : a ∈ homotopicallyTrivial) (hb : b ∈ homotopicallyTrivial) :
    monoid.mul a b ∈ homotopicallyTrivial :=
  homotopicallyTrivial.mul_mem ha hb

/-- Value: over a simply connected surface, such as a disc or a sphere, every class of string
links lies in `homotopicallyTrivial`: `L(S, n) = L₁(S, n)`. -/
theorem homotopicallyTrivial_eq_top_of_simplyConnected [SimplyConnectedSpace S] :
    (homotopicallyTrivial : Submonoid (StringLinkClass I x)) = ⊤ :=
  top_unique fun a _ => by
    obtain ⟨γ, rfl⟩ := exists_mk_eq a
    exact (mk_mem_homotopicallyTrivial_iff γ).2 (isHomotopicToTrivial_of_simplyConnected γ)

/-! ### The group `P₁(S, n)` -/

/-- A class lies in `pureBraidsOne` if and only if it contains a pure braid and the loop of each
strand is trivial in the fundamental group of `S`. -/
theorem mem_pureBraidsOne_iff_loopClass (a : StringLinkClass I x) :
    a ∈ pureBraidsOne ↔ a ∈ pureBraids ∧ ∀ i, loopClass i a = 1 :=
  Submonoid.mem_inf.trans (and_congr_right fun _ => mem_homotopicallyTrivial_iff_loopClass a)

/-- The class of a pure braid lies in `pureBraidsOne` if and only if the pure braid is homotopic
to the trivial string link with fixed end points. -/
theorem mk_mem_pureBraidsOne_iff {γ : VerticalStringLink I x} (hγ : γ.IsPureBraid) :
    mk γ ∈ pureBraidsOne ↔ γ.IsHomotopicToTrivial :=
  Submonoid.mem_inf.trans ((and_iff_right ⟨γ, hγ, rfl⟩).trans (mk_mem_homotopicallyTrivial_iff γ))

/-- The class of a pure braid lies in `pureBraidsOne` if and only if the loop that each strand
follows in the surface is homotopic to the constant loop: a strand is homotopic to the vertical
arc in the thickened surface just when its loop can be contracted in the surface. -/
theorem mk_mem_pureBraidsOne_iff_loop {γ : VerticalStringLink I x} (hγ : γ.IsPureBraid) :
    mk γ ∈ pureBraidsOne ↔ ∀ i, (γ.loop i).Homotopic (Path.refl (x i : S)) :=
  (mk_mem_pureBraidsOne_iff hγ).trans (isHomotopicToTrivial_iff_loop γ)

/-- A class lies in `pureBraidsOne` if and only if it contains a pure braid and each of its
string links, not just one of them, is homotopic to the trivial string link with fixed end
points. -/
theorem mem_pureBraidsOne_iff_forall_mk (a : StringLinkClass I x) :
    a ∈ pureBraidsOne ↔
      a ∈ pureBraids ∧ ∀ γ : VerticalStringLink I x, mk γ = a → γ.IsHomotopicToTrivial := by
  refine Submonoid.mem_inf.trans (and_congr_right fun _ => ⟨fun h γ hγ => ?_, fun h => ?_⟩)
  · exact (mk_mem_homotopicallyTrivial_iff γ).1 (hγ ▸ h)
  · obtain ⟨γ, rfl⟩ := exists_mk_eq a
    exact (mk_mem_homotopicallyTrivial_iff γ).2 (h γ rfl)

/-- `P₁(S, n)` is a part of the pure braid group `P(S, n)`. -/
theorem pureBraidsOne_le_pureBraids :
    (pureBraidsOne : Submonoid (StringLinkClass I x)) ≤ pureBraids :=
  inf_le_left

/-- The formula `P₁(S, n) = P(S, n) ∩ L₁(S, n)`, on the sets of classes. -/
theorem coe_pureBraidsOne :
    ((pureBraidsOne : Submonoid (StringLinkClass I x)) : Set (StringLinkClass I x)) =
      ((pureBraids : Submonoid (StringLinkClass I x)) : Set (StringLinkClass I x)) ∩
        ((homotopicallyTrivial : Submonoid (StringLinkClass I x)) : Set (StringLinkClass I x)) :=
  rfl

/-- Example: the unit of the monoid of string links, the class of the trivial string link,
lies in `pureBraidsOne`. -/
theorem monoid_one_mem_pureBraidsOne : (monoid.one : StringLinkClass I x) ∈ pureBraidsOne :=
  pureBraidsOne.one_mem

/-- The product of two classes in `pureBraidsOne` lies in `pureBraidsOne`. -/
theorem monoid_mul_mem_pureBraidsOne {a b : StringLinkClass I x} (ha : a ∈ pureBraidsOne)
    (hb : b ∈ pureBraidsOne) : monoid.mul a b ∈ pureBraidsOne :=
  pureBraidsOne.mul_mem ha hb

/-- The inverse of the class of a pure braid is the class of a pure braid: `pureBraids` is a
group. -/
theorem exists_inv_mem_pureBraids {a : StringLinkClass I x} (ha : a ∈ pureBraids) :
    ∃ b ∈ pureBraids, monoid.mul a b = monoid.one ∧ monoid.mul b a = monoid.one := by
  obtain ⟨γ, hγ, rfl⟩ := ha
  obtain ⟨β, hγβ, hβ⟩ := hγ.exists_isotopic_height_eq
  obtain ⟨β', hβ', hs', hiso⟩ := exists_isotopic_stack_trivial β hβ
  obtain ⟨β'', hβ'', hs'', hiso'⟩ := exists_isotopic_stack_trivial β' hβ'
  have e : β'' = β := VerticalStringLink.ext
    (fun i t => by rw [hs'', hs', sub_sub_cancel]) fun i t => by rw [hβ'', hβ]
  rw [e] at hiso'
  rw [mk_eq_mk hγβ]
  exact ⟨mk β', ⟨β', isPureBraid_of_height_eq hβ', rfl⟩, mk_eq_mk hiso, mk_eq_mk hiso'⟩

/-- `P₁(S, n)` is a subgroup of the pure braid group: each class in `pureBraidsOne` has an
inverse in the monoid of string links, and the inverse lies in `pureBraidsOne`. -/
theorem exists_inv_mem_pureBraidsOne {a : StringLinkClass I x} (ha : a ∈ pureBraidsOne) :
    ∃ b ∈ pureBraidsOne, monoid.mul a b = monoid.one ∧ monoid.mul b a = monoid.one := by
  obtain ⟨haP, haL⟩ := (mem_pureBraidsOne_iff_loopClass a).1 ha
  obtain ⟨b, hb, hab, hba⟩ := exists_inv_mem_pureBraids haP
  refine ⟨b, (mem_pureBraidsOne_iff_loopClass b).2 ⟨hb, fun i => ?_⟩, hab, hba⟩
  have h := loopClass_monoid_mul i a b
  rw [hab, loopClass_monoid_one, haL i, mul_one] at h
  exact h.symm

/-- `P₁(S, n)` is a normal subgroup of the pure braid group: the conjugate of a class in
`pureBraidsOne` by the class of a pure braid lies in `pureBraidsOne`. -/
theorem monoid_mul_mul_mem_pureBraidsOne {a b c : StringLinkClass I x} (ha : a ∈ pureBraidsOne)
    (hb : b ∈ pureBraids) (hc : c ∈ pureBraids) (hbc : monoid.mul b c = monoid.one) :
    monoid.mul (monoid.mul b a) c ∈ pureBraidsOne := by
  obtain ⟨haP, haL⟩ := (mem_pureBraidsOne_iff_loopClass a).1 ha
  refine (mem_pureBraidsOne_iff_loopClass _).2
    ⟨pureBraids.mul_mem (pureBraids.mul_mem hb haP) hc, fun i => ?_⟩
  have h := loopClass_monoid_mul i b c
  rw [hbc, loopClass_monoid_one] at h
  rw [loopClass_monoid_mul, loopClass_monoid_mul, haL i, one_mul]
  exact h.symm

/-- Value: over a simply connected surface, such as a disc or a sphere, every pure braid is
homotopically trivial: `P₁(S, n) = P(S, n)`. -/
theorem pureBraidsOne_eq_pureBraids_of_simplyConnected [SimplyConnectedSpace S] :
    (pureBraidsOne : Submonoid (StringLinkClass I x)) = pureBraids := by
  rw [pureBraidsOne, homotopicallyTrivial_eq_top_of_simplyConnected, inf_top_eq]

/-- Edge case `n = 0`: the only class lies in `pureBraidsOne`. -/
theorem pureBraidsOne_eq_top_of_isEmpty (x : Fin 0 ↪ I.interior S) :
    (pureBraidsOne : Submonoid (StringLinkClass I x)) = ⊤ :=
  top_unique fun a _ => (eq_monoid_one_of_isEmpty x a).symm ▸ monoid_one_mem_pureBraidsOne

/-! ### One strand in the thickened torus -/

section Torus

variable (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle))

/-- The strand of a string link with one strand in the thickened torus whose class lies in
`homotopicallyTrivial` makes no turn around the first circle. -/
theorem torusWinding_eq_zero_of_mem_homotopicallyTrivial
    {a : StringLinkClass ((𝓡 1).prod (𝓡 1)) x} (ha : a ∈ homotopicallyTrivial) :
    torusWinding x a = 0 := by
  rw [torusWinding, (mem_homotopicallyTrivial_iff_loopClass a).1 ha 0, map_one, map_one,
    toAdd_one]

/-- Non-example: in the thickened torus the strand that turns once around the first circle is
not homotopic to the vertical arc with fixed end points, although it is isotopic to a pure
braid. -/
theorem not_isHomotopicToTrivial_torus {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 3 / 8) :
    ¬ (VerticalStringLink.torus x c hc0 hc).IsHomotopicToTrivial := fun h => by
  have h1 := torusWinding_mk_torus x hc0 hc
  rw [torusWinding_eq_zero_of_mem_homotopicallyTrivial x
    ((mk_mem_homotopicallyTrivial_iff _).2 h)] at h1
  exact zero_ne_one h1

/-- Non-example: the class of the strand that turns once around the first circle of the torus
lies in `pureBraids` and not in `pureBraidsOne`. -/
theorem mk_torus_not_mem_pureBraidsOne {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 3 / 8) :
    mk (VerticalStringLink.torus x c hc0 hc) ∉ pureBraidsOne := fun h =>
  not_isHomotopicToTrivial_torus x hc0 hc
    ((mk_mem_homotopicallyTrivial_iff _).1 (Submonoid.mem_inf.1 h).2)

/-- In the thickened torus `P₁` is smaller than the pure braid group, already for one strand:
some class of pure braids is not homotopically trivial. -/
theorem exists_mem_pureBraids_not_mem_pureBraidsOne :
    ∃ a ∈ (pureBraids : Submonoid (StringLinkClass ((𝓡 1).prod (𝓡 1)) x)),
      a ∉ pureBraidsOne :=
  ⟨_, mk_torus_mem_pureBraids x le_rfl (by norm_num),
    mk_torus_not_mem_pureBraidsOne x le_rfl (by norm_num)⟩

/-- Value: among the powers of the class of the strand that turns once around the first circle
of the torus, only the unit lies in `pureBraidsOne`. -/
theorem monoid_npow_mk_torus_mem_pureBraidsOne_iff (k : ℕ) :
    monoid.npow k (mk (VerticalStringLink.torus x 0 le_rfl (by norm_num))) ∈ pureBraidsOne ↔
      k = 0 := by
  constructor
  · intro h
    have h1 := torusWinding_eq_zero_of_mem_homotopicallyTrivial x (Submonoid.mem_inf.1 h).2
    rw [torusWinding_monoid_npow, torusWinding_mk_torus, mul_one] at h1
    exact_mod_cast h1
  · rintro rfl
    have h0 : monoid.npow 0 (mk (VerticalStringLink.torus x 0 le_rfl (by norm_num))) =
        monoid.one := pow_zero _
    rw [h0]
    exact monoid_one_mem_pureBraidsOne

end Torus

end StringLinkClass

/-! ### Two strands in the thickened plane -/

namespace VerticalStringLink

/-- Example: in the thickened plane, the vertical arc over `0` and a strand that turns once
around it, from the point `1` back to the point `1`, form a string link in vertical position. -/
theorem isVerticalStringLink_planeTwist (x : Fin 2 ↪ 𝓘(ℝ, ℂ).interior ℂ) (h0 : (x 0 : ℂ) = 0)
    (h1 : (x 1 : ℂ) = 1) :
    IsVerticalStringLink 𝓘(ℝ, ℂ) x
      (fun i t => if i = 0 then 0 else Complex.exp ((2 * π * ramp t : ℝ) * Complex.I))
      fun _ t => t := by
  refine ⟨fun i => ?_, fun _ => contDiff_id, ⟨1 / 4, by norm_num, fun i t ht => ⟨?_, rfl⟩⟩,
    fun i t => ?_, fun _ t k0 k1 => ⟨k0, k1⟩, fun i t => Or.inr ?_, fun i j t t' hs hh => ?_⟩
  · by_cases hi : i = 0
    · simp only [hi, if_true]
      exact contMDiff_const
    · simp only [hi, if_false]
      exact (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_ramp)).mul contDiff_const)).contMDiff
  · dsimp only
    by_cases hi : i = 0
    · rw [if_pos hi, hi, h0]
    · rw [if_neg hi, Fin.eq_one_of_ne_zero i hi, h1]
      rcases ht with ht | ht
      · rw [ramp_of_le ht, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      · rw [ramp_of_ge (by linarith), mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.exp_two_pi_mul_I]
  · rw [ModelWithCorners.interior_eq_univ]
    exact mem_univ _
  · show deriv (fun t : ℝ => t) t ≠ 0
    rw [deriv_id'']
    exact one_ne_zero
  · obtain rfl : t = t' := hh
    refine ⟨?_, rfl⟩
    dsimp only at hs
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [hi, hj]
    · rw [if_pos hi, if_neg hj] at hs
      exact absurd hs.symm (Complex.exp_ne_zero _)
    · rw [if_neg hi, if_pos hj] at hs
      exact absurd hs (Complex.exp_ne_zero _)
    · rw [Fin.eq_one_of_ne_zero i hi, Fin.eq_one_of_ne_zero j hj]

/-- The string link with two strands in the thickened plane whose first strand is the vertical
arc over `0` and whose second strand turns once around it, at the height `t`. -/
noncomputable def planeTwist (x : Fin 2 ↪ 𝓘(ℝ, ℂ).interior ℂ) (h0 : (x 0 : ℂ) = 0)
    (h1 : (x 1 : ℂ) = 1) : VerticalStringLink 𝓘(ℝ, ℂ) x :=
  ⟨(fun i t => if i = 0 then 0 else Complex.exp ((2 * π * ramp t : ℝ) * Complex.I),
    fun _ t => t), isVerticalStringLink_planeTwist x h0 h1⟩

/-- The two points of the example exist. -/
theorem exists_embedding_plane :
    ∃ x : Fin 2 ↪ 𝓘(ℝ, ℂ).interior ℂ, (x 0 : ℂ) = 0 ∧ (x 1 : ℂ) = 1 := by
  have hmem : ∀ z : ℂ, z ∈ 𝓘(ℝ, ℂ).interior ℂ := fun z => by
    rw [ModelWithCorners.interior_eq_univ]
    exact mem_univ z
  refine ⟨⟨![⟨0, hmem 0⟩, ⟨1, hmem 1⟩], fun i j h => ?_⟩, rfl, rfl⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (congrArg Subtype.val h) zero_ne_one
  · exact absurd (congrArg Subtype.val h) one_ne_zero
  · rfl

end VerticalStringLink

namespace StringLinkClass

open VerticalStringLink

/-- Example: the class of the braid of two strands in the thickened plane in which the second
strand turns once around the first lies in `pureBraidsOne`: it is a pure braid, and in the plane
every string link is homotopically trivial, by a homotopy in which the second strand passes
through the first. -/
theorem mk_planeTwist_mem_pureBraidsOne (x : Fin 2 ↪ 𝓘(ℝ, ℂ).interior ℂ) (h0 : (x 0 : ℂ) = 0)
    (h1 : (x 1 : ℂ) = 1) : mk (planeTwist x h0 h1) ∈ pureBraidsOne :=
  (mk_mem_pureBraidsOne_iff (isPureBraid_of_height_eq fun _ _ => rfl)).2
    (isHomotopicToTrivial_of_simplyConnected _)

open StringLinkClosure in
/-- Example: `P₁` is not the trivial group.  In the thickened plane the class of the twist, the
pure braid of two strands whose second strand runs once around the first, lies in
`pureBraidsOne`, the loops of its strands being trivial in the plane, and yet it is not the unit
of the monoid of string links: the Gauss linking integral of the closures of its two strands is
not that of the trivial string link.  So a homotopy from the twist to the trivial string link
exists, and each one passes the second strand through the first. -/
theorem mk_twist_mem_pureBraidsOne_and_ne_monoid_one :
    mk twist ∈ pureBraidsOne ∧ mk twist ≠ monoid.one :=
  ⟨(mem_pureBraidsOne_iff_loopClass _).2 ⟨mk_twist_mem_pureBraids_and_ne_monoid_one.1, fun i =>
    (mk_twist_mem_pureBraids_and_ne_monoid_one.2.1 i).trans (loopClass_monoid_one i)⟩,
    mk_twist_mem_pureBraids_and_ne_monoid_one.2.2⟩

end StringLinkClass

/-! ### Two strands in the thickened torus -/

namespace VerticalStringLink

variable (x : Fin 2 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle))

/-- Example: on the torus, a first strand that turns once around the first circle and a second
strand that is the vertical arc over a point with another second coordinate form a string link
in vertical position. -/
theorem isVerticalStringLink_torusPair (hx : (x 0).1.2 ≠ (x 1).1.2) :
    IsVerticalStringLink ((𝓡 1).prod (𝓡 1)) x
      (fun i t => if i = 0 then (turn (x 0).1.1 t, (x 0).1.2) else x 1) fun _ t => t := by
  refine ⟨fun i => ?_, fun _ => contDiff_id, ⟨1 / 4, by norm_num, fun i t ht => ⟨?_, rfl⟩⟩,
    fun i t => mem_interior_torus _, fun _ t k0 k1 => ⟨k0, k1⟩, fun i t => Or.inr ?_,
    fun i j t t' hs hh => ?_⟩
  · by_cases hi : i = 0
    · simp only [hi, if_true]
      exact contMDiff_torus (x 0).1
    · simp only [hi, if_false]
      exact contMDiff_const
  · dsimp only
    by_cases hi : i = 0
    · rw [if_pos hi, hi]
      rcases ht with ht | ht
      · rw [turn_of_le _ ht]
      · rw [turn_of_ge _ (by linarith)]
    · rw [if_neg hi, Fin.eq_one_of_ne_zero i hi]
  · show deriv (fun t : ℝ => t) t ≠ 0
    rw [deriv_id'']
    exact one_ne_zero
  · obtain rfl : t = t' := hh
    refine ⟨?_, rfl⟩
    dsimp only at hs
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [hi, hj]
    · rw [if_pos hi, if_neg hj] at hs
      exact absurd (congrArg Prod.snd hs) hx
    · rw [if_neg hi, if_pos hj] at hs
      exact absurd (congrArg Prod.snd hs).symm hx
    · rw [Fin.eq_one_of_ne_zero i hi, Fin.eq_one_of_ne_zero j hj]

/-- The string link with two strands on the torus whose first strand turns once around the
first circle and whose second strand is vertical, both at the height `t`. -/
noncomputable def torusPair (hx : (x 0).1.2 ≠ (x 1).1.2) :
    VerticalStringLink ((𝓡 1).prod (𝓡 1)) x :=
  ⟨(fun i t => if i = 0 then (turn (x 0).1.1 t, (x 0).1.2) else x 1, fun _ t => t),
    isVerticalStringLink_torusPair x hx⟩

/-- Two points of the torus with distinct second coordinates exist. -/
theorem exists_embedding_torusPair :
    ∃ x : Fin 2 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle), (x 0).1.2 ≠ (x 1).1.2 := by
  have hne : turn (1 : Circle) (1 / 2) ≠ 1 := turn_half_ne 1
  refine ⟨⟨![⟨(1, 1), mem_interior_torus _⟩, ⟨(1, turn 1 (1 / 2)), mem_interior_torus _⟩],
    fun i j h => ?_⟩, hne.symm⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (congrArg (fun p => p.1.2) h).symm hne
  · exact absurd (congrArg (fun p => p.1.2) h) hne
  · rfl

end VerticalStringLink

namespace StringLinkClass

open VerticalStringLink

variable (x : Fin 2 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle))

/-- The loop of the second strand of `torusPair` is trivial in the fundamental group of the
torus, and that of the first strand is not: pushed down to the first circle it turns once. -/
theorem loopClass_mk_torusPair (hx : (x 0).1.2 ≠ (x 1).1.2) :
    loopClass 1 (mk (torusPair x hx)) = 1 ∧ loopClass 0 (mk (torusPair x hx)) ≠ 1 := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (x 0).1.1
  have hΓ : Continuous fun t : unitInterval => a₀ + 2 * π * ramp t :=
    continuous_const.add (continuous_const.mul
      (contDiff_ramp.continuous.comp continuous_subtype_val))
  have key : Circle.fundamentalGroupEquiv (x 0).1.1 (FundamentalGroup.map
      ⟨Prod.fst, continuous_fst⟩ (x 0 : Circle × Circle) (loopClass 0 (mk (torusPair x hx)))) =
      Multiplicative.ofAdd 1 :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff
      (((torusPair x hx).loop 0).map continuous_fst) ⟨_, hΓ⟩ (fun t => by
        show Circle.exp (a₀ + 2 * π * ramp t) = turn (x 0).1.1 t
        rw [← ha₀, turn_exp]) 1).2 (by
        show a₀ + 2 * π * ramp ((1 : unitInterval) : ℝ) =
          a₀ + 2 * π * ramp ((0 : unitInterval) : ℝ) + ((1 : ℤ) : ℝ) * (2 * π)
        rw [Set.Icc.coe_one, Set.Icc.coe_zero, ramp_of_ge (by norm_num),
          ramp_of_le (by norm_num)]
        push_cast
        ring)
  rw [h, map_one, map_one] at key
  exact absurd (congrArg Multiplicative.toAdd key) (by decide)

/-- Non-example: the class of `torusPair` lies in `pureBraids` and not in `pureBraidsOne`,
although its second strand is vertical: every strand has to be homotopic to the vertical arc
over its point. -/
theorem mk_torusPair_not_mem_pureBraidsOne (hx : (x 0).1.2 ≠ (x 1).1.2) :
    mk (torusPair x hx) ∈ pureBraids ∧ mk (torusPair x hx) ∉ pureBraidsOne :=
  ⟨⟨_, isPureBraid_of_height_eq fun _ _ => rfl, rfl⟩, fun h =>
    (loopClass_mk_torusPair x hx).2 (((mem_pureBraidsOne_iff_loopClass _).1 h).2 0)⟩

/-- In the thickened torus a pure braid of two strands may have a vertical second strand and
still fail to be homotopically trivial. -/
theorem exists_isPureBraid_not_mem_pureBraidsOne (hx : (x 0).1.2 ≠ (x 1).1.2) :
    ∃ γ : VerticalStringLink ((𝓡 1).prod (𝓡 1)) x, γ.IsPureBraid ∧
      (∀ t, γ.strand 1 t = x 1) ∧ mk γ ∉ pureBraidsOne :=
  ⟨torusPair x hx, isPureBraid_of_height_eq fun _ _ => rfl, fun _ => rfl,
    (mk_torusPair_not_mem_pureBraidsOne x hx).2⟩

end StringLinkClass

end Clasper
