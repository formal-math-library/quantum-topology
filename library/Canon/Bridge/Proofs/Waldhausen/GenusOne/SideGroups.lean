/-
The fundamental groups of the two closed sides of a collared level in a simply connected space.
-/
import Canon.Bridge.Proofs.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# The closed sides of a level in a simply connected space

Let a compact two-sided level cut a simply connected space into two closed sides.  Homomorphisms
of the fundamental groups of the sides to a commutative group that agree on the group of the
level are trivial: pushing a thin collar onto the level gives open sets retracting onto the sides,
to which the theorem of Seifert and van Kampen applies.

* `WaldhausenSphere.exists_collarPush`: the push.
* `WaldhausenSphere.eq_one_of_agree_on_zeros`: the homomorphisms are trivial.
-/

open Set Filter Function Topology
open scoped unitInterval
open Path.Homotopic.Quotient (mk mk_trans mk_map mk_symm trans_assoc symm_trans trans_symm
  trans_refl refl_trans)

noncomputable section

namespace WaldhausenSphere

variable {S N : Type} [TopologicalSpace S] [TopologicalSpace N] {c : S × ℝ → N} {g : N → ℝ}

/-- The open set which a push of the collar carries into the nonnegative side. -/
def thickSide (c : S × ℝ → N) (g : N → ℝ) : Set N := {x | 0 < g x} ∪ c '' {q | |q.2| < 1}

/-- A collar of a compact level has a push: it carries a thickened side into the side, the thin
collar onto the level, and on the side it is homotopic to the identity relative to the level. -/
theorem exists_collarPush [CompactSpace S] [T2Space N] (hc : IsOpenEmbedding c)
    (hg : Continuous g) (hpos : ∀ p t, 0 < g (c (p, t)) ↔ 0 < t)
    (hzero : ∀ p t, g (c (p, t)) = 0 ↔ t = 0) (hz : {x | g x = 0} ⊆ range c) :
    ∃ H : I × N → N, ContinuousOn H (univ ×ˢ ({x | 0 < g x} ∪ range c)) ∧
      (∀ u x, 0 ≤ g x → 0 ≤ g (H (u, x))) ∧ (∀ x, H (0, x) = x) ∧
      (∀ u x, g x = 0 → H (u, x) = x) ∧ (∀ x ∈ thickSide c g, 0 ≤ g (H (1, x))) ∧
      ∀ p t, |t| < 1 → H (1, c (p, t)) = c (p, 0) := by
  classical
  set s : ℝ → ℝ := fun t => max 0 (min t (2 * (t - 1)))
  have hs : Continuous s := by fun_prop
  have hs1 : ∀ t, t ≤ 1 → s t = 0 := fun t ht =>
    max_eq_left (le_trans (min_le_right _ _) (by linarith))
  have hs2 : ∀ t, 2 ≤ t → s t = t := fun t ht => by
    simp only [s]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hnn : ∀ p t, 0 ≤ t → 0 ≤ g (c (p, t)) := fun p t ht =>
    ht.lt_or_eq.elim (fun h => ((hpos p t).2 h).le) fun h => ((hzero p t).2 h.symm).ge
  have hnn' : ∀ p t, 0 ≤ g (c (p, t)) → 0 ≤ t := fun p t ht =>
    ht.lt_or_eq.elim (fun h => ((hpos p t).1 h).le) fun h => ((hzero p t).1 h.symm).ge
  set H : I × N → N := fun y =>
    extend c (fun q => c (q.1, (1 - (y.1 : ℝ)) * q.2 + y.1 * s q.2)) id y.2
  have hHc : ∀ u p t, H (u, c (p, t)) = c (p, (1 - (u : ℝ)) * t + u * s t) := fun u p t =>
    hc.injective.extend_apply _ _ _
  have hHout : ∀ u x, x ∉ range c → H (u, x) = x := fun u x hx => extend_apply' _ _ _ hx
  refine ⟨H, ?_, fun u x hx => ?_, fun x => ?_, fun u x hx => ?_, fun x hx => ?_,
    fun p t ht => ?_⟩
  · rintro ⟨u, x⟩ ⟨-, hx⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxc : x ∈ range c
    · obtain ⟨q, rfl⟩ := hxc
      show ContinuousAt H (Prod.map id c (u, q))
      rw [← (IsOpenEmbedding.id.prodMap hc).continuousAt_iff]
      have hform : H ∘ Prod.map id c = fun y : I × S × ℝ =>
          c (y.2.1, (1 - (y.1 : ℝ)) * y.2.2 + y.1 * s y.2.2) := funext fun y => hHc _ _ _
      rw [hform]
      exact (hc.continuous.comp (by fun_prop)).continuousAt
    · have hxp : 0 < g x := hx.resolve_right hxc
      have hK : IsClosed (c '' (univ ×ˢ Icc (0 : ℝ) 2)) :=
        ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
      refine (continuousAt_snd (p := (u, x))).congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        (((isOpen_lt continuous_const hg).sdiff hK).mem_nhds
          ⟨hxp, fun ⟨q, _, hq⟩ => hxc ⟨q, hq⟩⟩)] with ⟨v, y⟩ ⟨(hyp : 0 < g y), hyK⟩
      show y = H (v, y)
      by_cases hyc : y ∈ range c
      · obtain ⟨⟨p, t⟩, rfl⟩ := hyc
        have h2 : 2 < t := lt_of_not_ge fun h => hyK ⟨(p, t), ⟨mem_univ _, ((hpos p t).1 hyp).le,
          h⟩, rfl⟩
        rw [hHc, hs2 t h2.le]
        ring_nf
      · rw [hHout v y hyc]
  · by_cases hxc : x ∈ range c
    · obtain ⟨⟨p, t⟩, rfl⟩ := hxc
      rw [hHc]
      have := hnn' p t hx
      exact hnn _ _ (add_nonneg (mul_nonneg (sub_nonneg.2 u.2.2) this)
        (mul_nonneg u.2.1 (le_max_left _ _)))
    · rwa [hHout u x hxc]
  · by_cases hxc : x ∈ range c
    · obtain ⟨⟨p, t⟩, rfl⟩ := hxc
      rw [hHc]
      simp
    · exact hHout 0 x hxc
  · obtain ⟨⟨p, t⟩, rfl⟩ := hz hx
    obtain rfl := (hzero p t).1 hx
    rw [hHc, hs1 0 zero_le_one]
    simp
  · by_cases hxc : x ∈ range c
    · obtain ⟨⟨p, t⟩, rfl⟩ := hxc
      rw [hHc]
      exact hnn _ _ (by simp [s])
    · rw [hHout 1 x hxc]
      rcases hx with hx | ⟨q, -, rfl⟩
      · exact le_of_lt hx
      · exact absurd (mem_range_self q) hxc
  · rw [hHc, hs1 t (abs_lt.1 ht).2.le]
    simp

section PathValue

variable {Y : Type} [TopologicalSpace Y] {A : Type} [CommGroup A]

/-- The value of a homomorphism on a path closed up by chosen paths from the base point. -/
def pathClassValue {y₀ : Y} (η : ∀ y, Path y₀ y) (φ : FundamentalGroup Y y₀ →* A) {a b : Y}
    (q : Path.Homotopic.Quotient a b) : A :=
  φ (FundamentalGroup.fromPath (((mk (η a)).trans q).trans (mk (η b)).symm))

/-- The value is multiplicative. -/
theorem pathClassValue_trans {y₀ : Y} (η : ∀ y, Path y₀ y) (φ : FundamentalGroup Y y₀ →* A)
    {a b d : Y} (q : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b d) :
    pathClassValue η φ (q.trans r) = pathClassValue η φ q * pathClassValue η φ r := by
  rw [mul_comm, pathClassValue, pathClassValue, pathClassValue, ← map_mul, FundamentalGroup.mul_def]
  refine congrArg (fun z => φ (FundamentalGroup.fromPath z)) ?_
  simp only [FundamentalGroup.fromPath, trans_assoc]
  rw [← trans_assoc (mk (η b)).symm, symm_trans, refl_trans]

/-- On a loop at the base point the value is that of the homomorphism. -/
theorem pathClassValue_loop {y₀ : Y} (η : ∀ y, Path y₀ y) (φ : FundamentalGroup Y y₀ →* A)
    (q : Path.Homotopic.Quotient y₀ y₀) :
    pathClassValue η φ q = φ (FundamentalGroup.fromPath q) := by
  have h : φ (FundamentalGroup.fromPath (mk (η y₀)).symm) *
      φ (FundamentalGroup.fromPath (mk (η y₀))) = 1 := by
    rw [mul_comm, ← map_mul, FundamentalGroup.mul_def]
    simp only [FundamentalGroup.fromPath]
    rw [symm_trans]
    exact map_one φ
  calc pathClassValue η φ q = φ (FundamentalGroup.fromPath (mk (η y₀)).symm) *
        (φ (FundamentalGroup.fromPath q) * φ (FundamentalGroup.fromPath (mk (η y₀)))) := by
        rw [pathClassValue, ← map_mul, ← map_mul, FundamentalGroup.mul_def,
          FundamentalGroup.mul_def]
    _ = φ (FundamentalGroup.fromPath q) := by rw [mul_left_comm, h, mul_one]

/-- Paths with the same points have the same value. -/
theorem pathClassValue_congr {y₀ : Y} (η : ∀ y, Path y₀ y) (φ : FundamentalGroup Y y₀ →* A)
    {a b a' b' : Y} (γ : Path a b) (δ : Path a' b') (h : ∀ t, γ t = δ t) :
    pathClassValue η φ (mk γ) = pathClassValue η φ (mk δ) := by
  obtain rfl : a = a' := by rw [← γ.source, h, δ.source]
  obtain rfl : b = b' := by rw [← γ.target, h, δ.target]
  rw [show γ = δ from Path.ext (funext h)]

/-- The value on the image of a path is the value of the pulled back homomorphism, when the
chosen paths are images too. -/
theorem pathClassValue_map {Z : Type} [TopologicalSpace Z] (j : C(Z, Y)) {z₀ : Z}
    (η : ∀ z, Path z₀ z) (η' : ∀ y, Path (j z₀) y) (hη : ∀ z, η' (j z) = (η z).map j.continuous)
    (φ : FundamentalGroup Y (j z₀) →* A) {a b : Z} (γ : Path a b) :
    pathClassValue η' φ (mk (γ.map j.continuous)) =
      pathClassValue η (φ.comp (FundamentalGroup.map j z₀)) (mk γ) := by
  rw [pathClassValue, pathClassValue, hη, hη, MonoidHom.comp_apply, ← mk_symm, ← mk_symm,
    ← mk_trans, ← mk_trans, ← mk_trans, ← mk_trans]
  refine congrArg φ ?_
  show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk (Path.map _ _)
  rw [Path.map_trans, Path.map_trans]
  rfl

end PathValue

/-- The inclusion of the zero set in the nonnegative side. -/
def zerosToNonneg (g : N → ℝ) : C({x // g x = 0}, {x // 0 ≤ g x}) :=
  ⟨fun x => ⟨x.1, x.2.ge⟩, by fun_prop⟩

/-- The inclusion of the zero set in the nonpositive side. -/
def zerosToNonpos (g : N → ℝ) : C({x // g x = 0}, {x // g x ≤ 0}) :=
  ⟨fun x => ⟨x.1, x.2.le⟩, by fun_prop⟩

/-- A loop of a closed side has the value of its push. -/
theorem map_push_homotopic {C U : Set N} {x₀ : C} (H : I × N → N) (hH : ContinuousOn H (univ ×ˢ U))
    (hCU : C ⊆ U) (hmaps : ∀ u, ∀ x ∈ C, H (u, x) ∈ C) (h0 : ∀ x, H (0, x) = x)
    (hfix : ∀ u, H (u, x₀) = x₀) (l : Path x₀ x₀) (l' : Path x₀ x₀)
    (hl' : ∀ t, (l' t : N) = H (1, l t)) : l.Homotopic l' := by
  refine ⟨{ toFun := fun y => ⟨H (y.1, l y.2), hmaps _ _ (l y.2).2⟩
            continuous_toFun := ?_
            map_zero_left := fun t => Subtype.ext (h0 _)
            map_one_left := fun t => Subtype.ext (hl' t).symm
            prop' := fun u t ht => Subtype.ext ?_ }⟩
  · exact (hH.comp_continuous (by fun_prop) fun y => ⟨mem_univ _, hCU (l y.2).2⟩).subtype_mk _
  · show H (u, l t) = l t
    rcases ht with rfl | rfl
    · rw [l.source, hfix]
    · rw [l.target, hfix]

/-- In a simply connected space cut along a compact collared level into two closed sides,
homomorphisms of the groups of the sides to a commutative group which agree on the level are
trivial. -/
theorem eq_one_of_agree_on_zeros [CompactSpace S] [T2Space N] [SimplyConnectedSpace N]
    (hnice : ∀ x : N, ∀ O ∈ 𝓝 x,
      ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ SimplyConnectedSpace U)
    (hc : IsOpenEmbedding c) (hg : Continuous g) (hpos : ∀ p t, 0 < g (c (p, t)) ↔ 0 < t)
    (hzero : ∀ p t, g (c (p, t)) = 0 ↔ t = 0) (hz : {x | g x = 0} ⊆ range c)
    (hS : IsPathConnected {x | g x = 0}) (hP : IsPathConnected {x | 0 ≤ g x})
    (hM : IsPathConnected {x | g x ≤ 0}) (x₀ : {x // g x = 0}) {A : Type} [CommGroup A]
    (φ : FundamentalGroup {x // 0 ≤ g x} (zerosToNonneg g x₀) →* A)
    (ψ : FundamentalGroup {x // g x ≤ 0} (zerosToNonpos g x₀) →* A)
    (hagree : φ.comp (FundamentalGroup.map (zerosToNonneg g) x₀) =
      ψ.comp (FundamentalGroup.map (zerosToNonpos g) x₀)) :
    φ = 1 ∧ ψ = 1 := by
  classical
  have : PathConnectedSpace {x // g x = 0} := isPathConnected_iff_pathConnectedSpace.1 hS
  have : PathConnectedSpace {x // 0 ≤ g x} := isPathConnected_iff_pathConnectedSpace.1 hP
  have : PathConnectedSpace {x // g x ≤ 0} := isPathConnected_iff_pathConnectedSpace.1 hM
  -- the same collar for the opposite side
  set c' : S × ℝ → N := fun q => c (q.1, -q.2)
  have hc' : IsOpenEmbedding c' :=
    hc.comp ((Homeomorph.refl S).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
  have hneg : ∀ p t, g (c (p, t)) < 0 ↔ t < 0 := fun p t => by
    rw [← not_le, ← not_le, le_iff_eq_or_lt, le_iff_eq_or_lt, eq_comm, hzero, hpos, eq_comm]
  have hpos' : ∀ p t, 0 < -g (c' (p, t)) ↔ 0 < t := fun p t => by
    rw [neg_pos, hneg, neg_lt_zero]
  have hzero' : ∀ p t, -g (c' (p, t)) = 0 ↔ t = 0 := fun p t => by
    rw [neg_eq_zero, hzero, neg_eq_zero]
  have hrange : range c' = range c := by
    refine Subset.antisymm (range_subset_iff.2 fun q => mem_range_self _) ?_
    rintro _ ⟨⟨p, t⟩, rfl⟩
    exact ⟨(p, -t), by simp [c']⟩
  obtain ⟨H, hH, hHC, hH0, hHfix, hH1, hHband⟩ := exists_collarPush hc hg hpos hzero hz
  obtain ⟨H', hH', hHC', hH0', hHfix', hH1', hHband'⟩ :=
    exists_collarPush (g := fun x => -g x) hc' hg.neg hpos' hzero'
      (hrange ▸ fun x (hx : -g x = 0) => hz (neg_eq_zero.1 hx))
  -- the two thickened sides
  set band := c '' {q | |q.2| < 1}
  have hband : IsOpen band :=
    hc.isOpenMap _ (isOpen_lt (continuous_snd.abs) continuous_const)
  have hband' : c' '' {q | |q.2| < 1} = band := by
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨⟨p, t⟩, ht, rfl⟩ <;>
      exact ⟨(p, -t), by simpa [c'] using ht, by simp [c']⟩
  set U : Bool → Set N := fun k =>
    cond k ({x | 0 < g x} ∪ band) ({x | g x < 0} ∪ band)
  have hU : ∀ k, IsOpen (U k) := fun k => by
    cases k
    · exact (isOpen_lt hg continuous_const).union hband
    · exact (isOpen_lt continuous_const hg).union hband
  have hU' : ∀ x ∈ U false, x ∈ thickSide c' fun x => -g x := fun x hx =>
    hx.imp (fun h => show 0 < -g x from neg_pos.2 h) fun h => hband' ▸ h
  let rPos : C(U true, {x // 0 ≤ g x}) :=
    ⟨fun x => ⟨H (1, x), hH1 _ x.2⟩, (hH.comp_continuous (by fun_prop) fun x =>
      ⟨mem_univ _, x.2.imp id fun h => image_subset_range _ _ h⟩).subtype_mk _⟩
  let rNeg : C(U false, {x // g x ≤ 0}) :=
    ⟨fun x => ⟨H' (1, x), neg_nonneg.1 (hH1' _ (hU' _ x.2))⟩,
      (hH'.comp_continuous (by fun_prop) fun x =>
        ⟨mem_univ _, (hU' _ x.2).imp id fun h => image_subset_range _ _ h⟩).subtype_mk _⟩
  -- the values of paths in the sides
  let η : ∀ x : {x // g x = 0}, Path x₀ x := PathConnectedSpace.somePath x₀
  let ηPos : ∀ y : {x // 0 ≤ g x}, Path (zerosToNonneg g x₀) y := fun y =>
    if hy : g y.1 = 0 then (η ⟨y.1, hy⟩).map (zerosToNonneg g).continuous
    else PathConnectedSpace.somePath _ _
  let ηNeg : ∀ y : {x // g x ≤ 0}, Path (zerosToNonpos g x₀) y := fun y =>
    if hy : g y.1 = 0 then (η ⟨y.1, hy⟩).map (zerosToNonpos g).continuous
    else PathConnectedSpace.somePath _ _
  let θ : ∀ k, ∀ ⦃x y : U k⦄, Path.Homotopic.Quotient x y → A := fun k =>
    match k with
    | true => fun x y q => pathClassValue ηPos φ (q.map rPos)
    | false => fun x y q => pathClassValue ηNeg ψ (q.map rNeg)
  have htrans : ∀ k (x y z : U k) (q : Path.Homotopic.Quotient x y)
      (r : Path.Homotopic.Quotient y z), θ k (q.trans r) = θ k q * θ k r := by
    intro k x y z q r
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    induction r using Path.Homotopic.Quotient.ind with | mk δ =>
    cases k <;>
    · simp only [θ, ← mk_trans, ← mk_map, Path.map_trans]
      rw [mk_trans, pathClassValue_trans]
  -- on the thin collar both values are that of the projection to the level
  have hkey : ∀ (a b : U true) (a' b' : U false) (γ : Path a b) (δ : Path a' b'),
      (∀ t, (γ t : N) = δ t) → θ true (mk γ) = θ false (mk δ) := by
    intro a b a' b' γ δ hγδ
    have hproj : ∀ t, g (rPos (γ t)).1 = 0 ∧ (rPos (γ t)).1 = (rNeg (δ t)).1 := fun t => by
      obtain ⟨⟨p, u⟩, hu, hx⟩ : (γ t : N) ∈ band :=
        (γ t).2.elim (fun h1 => (δ t).2.elim
          (fun h2 => absurd ((hγδ t).symm ▸ h2 : g (γ t : N) < 0) (not_lt.2 (le_of_lt h1)))
          fun h2 => hγδ t ▸ h2) id
      have e1 : (rPos (γ t)).1 = c (p, 0) := by
        show H (1, (γ t : N)) = _
        rw [← hx, hHband p u hu]
      have e2 : (rNeg (δ t)).1 = c (p, 0) := by
        show H' (1, (δ t : N)) = _
        rw [← hγδ, ← hx, show c (p, u) = c' (p, -u) by simp [c'],
          hHband' p (-u) (by simpa using hu)]
        simp [c']
      exact ⟨by rw [e1, hzero], e1.trans e2.symm⟩
    let β : Path (⟨(rPos (γ 0)).1, (hproj 0).1⟩ : {x // g x = 0}) ⟨(rPos (γ 1)).1, (hproj 1).1⟩ :=
      { toFun := fun t => ⟨(rPos (γ t)).1, (hproj t).1⟩
        continuous_toFun := (continuous_subtype_val.comp
          (rPos.continuous.comp γ.continuous)).subtype_mk _
        source' := rfl
        target' := rfl }
    calc θ true (mk γ) = pathClassValue ηPos φ (mk (β.map (zerosToNonneg g).continuous)) := by
          simp only [θ, ← mk_map]
          exact pathClassValue_congr _ _ _ _ fun t => rfl
      _ = pathClassValue ηNeg ψ (mk (β.map (zerosToNonpos g).continuous)) := by
          rw [pathClassValue_map (zerosToNonneg g) η ηPos (fun z => dif_pos z.2),
            pathClassValue_map (zerosToNonpos g) η ηNeg (fun z => dif_pos z.2), hagree]
      _ = θ false (mk δ) := by
          simp only [θ, ← mk_map]
          exact pathClassValue_congr _ _ _ _ fun t => Subtype.ext (hproj t).2
  have hcompat : ∀ k l (a b : U k) (a' b' : U l) (γ : Path a b) (δ : Path a' b'),
      (∀ t, (γ t : N) = δ t) → θ k (mk γ) = θ l (mk δ) := by
    intro k l a b a' b' γ δ hγδ
    cases k <;> cases l
    · obtain rfl : a = a' := Subtype.ext (by simpa using hγδ 0)
      obtain rfl : b = b' := Subtype.ext (by simpa using hγδ 1)
      rw [show γ = δ from Path.ext (funext fun t => Subtype.ext (hγδ t))]
    · exact (hkey _ _ _ _ δ γ fun t => (hγδ t).symm).symm
    · exact hkey _ _ _ _ γ δ hγδ
    · obtain rfl : a = a' := Subtype.ext (by simpa using hγδ 0)
      obtain rfl : b = b' := Subtype.ext (by simpa using hγδ 1)
      rw [show γ = δ from Path.ext (funext fun t => Subtype.ext (hγδ t))]
  have hcov : ∀ x, ∃ k, x ∈ U k := fun x => by
    rcases lt_trichotomy (g x) 0 with h | h | h
    · exact ⟨false, .inl h⟩
    · obtain ⟨⟨p, t⟩, rfl⟩ := hz h
      exact ⟨true, .inr ⟨(p, t), by simp [(hzero p t).1 h], rfl⟩⟩
    · exact ⟨true, .inl h⟩
  have hzero_band : ∀ {x}, g x = 0 → x ∈ band := fun {x} h => by
    obtain ⟨⟨p, t⟩, rfl⟩ := hz h
    exact ⟨(p, t), by simp [(hzero p t).1 h], rfl⟩
  constructor
  · refine MonoidHom.ext fun z => ?_
    induction z using Path.Homotopic.Quotient.ind with | mk l =>
    have hmem : ∀ y : {x // 0 ≤ g x}, y.1 ∈ U true := fun y =>
      y.2.lt_or_eq.elim Or.inl fun h => .inr (hzero_band h.symm)
    let l' := l.map (f := fun y : {x // 0 ≤ g x} => (⟨y.1, hmem y⟩ : U true)) (by fun_prop)
    have h1 := Canon.eq_one_of_transports hU hcov hnice θ htrans hcompat l'
      (SimplyConnectedSpace.paths_homotopic _ _)
    simp only [θ, ← mk_map] at h1
    have hbase : rPos ⟨x₀.1, hmem (zerosToNonneg g x₀)⟩ = zerosToNonneg g x₀ :=
      Subtype.ext (hHfix 1 _ x₀.2)
    have hh : l.Homotopic ((l'.map rPos.continuous).cast hbase.symm hbase.symm) :=
      map_push_homotopic (C := {x | 0 ≤ g x}) H hH
        (fun x (hx : 0 ≤ g x) => hx.lt_or_eq.imp id fun h => hz h.symm)
        (fun u x hx => hHC u x hx) hH0 (fun u => hHfix u _ x₀.2) l _ fun t => rfl
    rw [MonoidHom.one_apply, ← h1]
    refine (pathClassValue_loop ηPos φ (mk l)).symm.trans ?_
    rw [Path.Homotopic.Quotient.eq.2 hh]
    exact pathClassValue_congr _ _ _ _ fun t => rfl
  · refine MonoidHom.ext fun z => ?_
    induction z using Path.Homotopic.Quotient.ind with | mk l =>
    have hmem : ∀ y : {x // g x ≤ 0}, y.1 ∈ U false := fun y =>
      y.2.lt_or_eq.elim Or.inl fun h => .inr (hzero_band h)
    let l' := l.map (f := fun y : {x // g x ≤ 0} => (⟨y.1, hmem y⟩ : U false)) (by fun_prop)
    have h1 := Canon.eq_one_of_transports hU hcov hnice θ htrans hcompat l'
      (SimplyConnectedSpace.paths_homotopic _ _)
    simp only [θ, ← mk_map] at h1
    have hx₀ : -g x₀.1 = 0 := neg_eq_zero.2 x₀.2
    have hbase : rNeg ⟨x₀.1, hmem (zerosToNonpos g x₀)⟩ = zerosToNonpos g x₀ :=
      Subtype.ext (hHfix' 1 _ hx₀)
    have hh : l.Homotopic ((l'.map rNeg.continuous).cast hbase.symm hbase.symm) :=
      map_push_homotopic (C := {x | g x ≤ 0}) H' hH'
        (fun x (hx : g x ≤ 0) => hx.lt_or_eq.imp (fun h => show 0 < -g x from neg_pos.2 h)
          fun h => hrange.symm ▸ hz h)
        (fun u x hx => neg_nonneg.1 (hHC' u x (neg_nonneg.2 hx))) hH0'
        (fun u => hHfix' u _ hx₀) l _ fun t => rfl
    rw [MonoidHom.one_apply, ← h1]
    refine (pathClassValue_loop ηNeg ψ (mk l)).symm.trans ?_
    rw [Path.Homotopic.Quotient.eq.2 hh]
    exact pathClassValue_congr _ _ _ _ fun t => rfl

end WaldhausenSphere
