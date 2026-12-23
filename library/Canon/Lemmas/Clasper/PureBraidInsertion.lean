/-
Insertion of pure braids into links and links related by pure braids: first properties, and the
case of Euclidean space.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Braid.Representative
import Canon.Lemmas.Clasper.BraidCircles
import Canon.Lemmas.Clasper.BraidInsertionDimension
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Links related by pure braids: properties and examples

* In any oriented manifold: a link and the link obtained from it by the insertion of a braid are
  related by that braid (`Clasper.Link.IsBraidInsertion.isRelatedByBraid`), and the relation by a
  braid only depends on the links up to ambient isotopy
  (`Clasper.Link.IsRelatedByBraid.of_equivalent`).
* The insertion of a braid without strands changes a link only by changes of parameter
  (`Clasper.Link.IsBraidInsertion.reparam_of_zero`), and in Euclidean space the links without
  arcs so obtained from each other are exactly those that differ by orientation-preserving
  changes of parameter (`Clasper.Link.isBraidInsertion_zero_iff`); hence links of this kind are
  related by the braid without strands exactly when they are ambient isotopic
  (`Clasper.Link.isRelatedByBraid_zero_iff_equivalent`), and the reverse of such a link is not
  obtained from it in this way (`Clasper.Link.not_isBraidInsertion_zero_reverse`).
* Insertion of a braid: for a word `w` of a pure braid on `n` strands, `Clasper.braidCircles w`
  is a link of `n` circles around the vertical axis that contains the geometric braid of `w`,
  bent over half a turn by the map `Clasper.sectorMap`; for the empty word the circles are
  concentric. `Clasper.braidCircles w` is obtained from the concentric circles by the insertion
  of the braid of `w` (`Clasper.isBraidInsertion_braidCircles`).
-/

open scoped Manifold ContDiff

namespace Clasper

namespace Link

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- If two links agree parameter by parameter outside an embedded box, which the first meets in
the trivial braid and the second in the geometric braid of a word for `b`, then the second is
obtained from the first by the insertion of `b`. -/
theorem isBraidInsertion_of_word {γ γ' : Link I M P c} {n : ℕ} {b : Braid.PureBraidGroup n}
    (w : List (Fin (n - 1) × Bool)) (i : EuclideanSpace ℝ (Fin 3) → M)
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = b) (hi : ContMDiff (𝓡 3) I ∞ i)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o i)
    (hinj : Set.InjOn i (Braid.braidBox n))
    (h1 : γ.carrier ∩ i '' Braid.braidBox n =
      i '' Braid.geometricBraid ([] : List (Fin (n - 1) × Bool)))
    (h2 : γ'.carrier ∩ i '' Braid.braidBox n = i '' Braid.geometricBraid w)
    (harc : ∀ j t, γ.arc j t ∉ i '' Braid.braidBox n ∨ γ'.arc j t ∉ i '' Braid.braidBox n →
      γ.arc j t = γ'.arc j t)
    (hcirc : ∀ j s, γ.toFun j s ∉ i '' Braid.braidBox n ∨ γ'.toFun j s ∉ i '' Braid.braidBox n →
      γ.toFun j s = γ'.toFun j s) : γ.IsBraidInsertion o γ' b :=
  ⟨Braid.geometricBraid w, i, Braid.isGeometricBraidOf_of_mk_eq hw, hi, ho, hinj, h1, h2,
    fun j => ⟨Diffeomorph.refl _ _ _, rfl, fun t h => (harc j t h).symm⟩,
    fun j => ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun s h => (hcirc j s h).symm⟩⟩

/-- The insertion of a braid without strands changes a link by orientation-preserving changes
of parameter of its components only: nothing is replaced, and outside the cylinder the links
coincide. -/
theorem IsBraidInsertion.reparam_of_zero {γ γ' : Link I M P c} {b : Braid.PureBraidGroup 0}
    (h : γ.IsBraidInsertion o γ' b) :
    (∀ j, ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Set.Icc (0 : ℝ) 1,
      φ (0 : unitInterval) = (0 : unitInterval) ∧ ∀ t, γ'.arc j t = γ.arc j (φ t)) ∧
    ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧ ∀ s, γ'.toFun j s = γ.toFun j (φ s) := by
  obtain ⟨β, i, -, -, -, -, hb, -, harc, hcirc⟩ := h
  have hempty : i '' Braid.geometricBraid ([] : List (Fin (0 - 1) × Bool)) = ∅ := by
    rw [Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
    rintro p ⟨k, -⟩
    exact k.elim0
  rw [hempty] at hb
  have hout : ∀ x ∈ γ.carrier, x ∉ i '' Braid.braidBox 0 := fun x hx hx' =>
    Set.notMem_empty x (hb ▸ ⟨hx, hx'⟩)
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨φ, h0, hφ⟩ := harc j
    exact ⟨φ, h0, fun t => hφ t (Or.inl (hout _ (γ.arc_mem_carrier j _)))⟩
  · obtain ⟨φ, hper, hφ⟩ := hcirc j
    exact ⟨φ, hper, fun s => hφ s (Or.inl (hout _ (γ.circle_mem_carrier j _)))⟩

/-- The insertion of a braid without strands gives an equivalent link. -/
theorem IsBraidInsertion.equivalent_of_zero {γ γ' : Link I M P c} {b : Braid.PureBraidGroup 0}
    (h : γ.IsBraidInsertion o γ' b) : γ.Equivalent γ' := by
  obtain ⟨harc, hcirc⟩ := h.reparam_of_zero
  exact ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, rfl, fun _ _ => rfl, harc, hcirc⟩

omit [IsManifold I ∞ M] in
/-- Links that differ by changes of parameter of their components have the same image. -/
theorem carrier_eq_of_reparam {γ γ' : Link I M P c}
    (harc : ∀ j, ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Set.Icc (0 : ℝ) 1,
      φ (0 : unitInterval) = (0 : unitInterval) ∧ ∀ t, γ'.arc j t = γ.arc j (φ t))
    (hcirc : ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧ ∀ s, γ'.toFun j s = γ.toFun j (φ s)) :
    γ'.carrier = γ.carrier := by
  ext x
  rw [mem_carrier, mem_carrier]
  constructor
  · rintro (⟨j, t, rfl⟩ | ⟨j, s, rfl⟩)
    · obtain ⟨φ, -, hφ⟩ := harc j
      exact Or.inl ⟨j, φ t, (hφ t).symm⟩
    · obtain ⟨φ, -, hφ⟩ := hcirc j
      exact Or.inr ⟨j, φ s, (hφ s).symm⟩
  · rintro (⟨j, t, rfl⟩ | ⟨j, s, rfl⟩)
    · obtain ⟨φ, -, hφ⟩ := harc j
      exact Or.inl ⟨j, φ.symm t, by rw [hφ, φ.apply_symm_apply]⟩
    · obtain ⟨φ, -, hφ⟩ := hcirc j
      exact Or.inr ⟨j, φ.symm s, by rw [hφ, φ.apply_symm_apply]⟩

/-- The insertion of a braid without strands does not change the image of a link. -/
theorem IsBraidInsertion.carrier_eq_of_zero {γ γ' : Link I M P c} {b : Braid.PureBraidGroup 0}
    (h : γ.IsBraidInsertion o γ' b) : γ'.carrier = γ.carrier :=
  carrier_eq_of_reparam h.reparam_of_zero.1 h.reparam_of_zero.2

/-- A link and the link obtained from it by the insertion of a pure braid are related by that
braid. -/
theorem IsBraidInsertion.isRelatedByBraid {γ γ' : Link I M P c} {n : ℕ}
    {b : Braid.PureBraidGroup n} (h : γ.IsBraidInsertion o γ' b) : γ.IsRelatedByBraid o γ' b :=
  ⟨γ, γ', Equivalent.refl γ, Equivalent.refl γ', h⟩

/-- The relation by a pure braid only depends on the two links up to ambient isotopy. -/
theorem IsRelatedByBraid.of_equivalent {γ γ' γ₁ γ₁' : Link I M P c} {n : ℕ}
    {b : Braid.PureBraidGroup n} (h : γ.IsRelatedByBraid o γ' b) (h1 : γ.Equivalent γ₁)
    (h1' : γ'.Equivalent γ₁') : γ₁.IsRelatedByBraid o γ₁' b := by
  obtain ⟨γ₀, γ₀', h0, h0', hins⟩ := h
  exact ⟨γ₀, γ₀', h1.symm.trans h0, h1'.symm.trans h0', hins⟩

/-- Links related by a braid without strands are equivalent. -/
theorem IsRelatedByBraid.equivalent_of_zero {γ γ' : Link I M P c} {b : Braid.PureBraidGroup 0}
    (h : γ.IsRelatedByBraid o γ' b) : γ.Equivalent γ' := by
  obtain ⟨γ₀, γ₀', h0, h0', hins⟩ := h
  exact h0.trans (hins.equivalent_of_zero.trans h0'.symm)

end General

section Euclidean

variable {c : ℕ} {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- There is no geometric braid without strands. -/
theorem geometricBraid_zero (w : List (Fin (0 - 1) × Bool)) : Braid.geometricBraid w = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨k, -⟩
  exact k.elim0

/-- Far enough in the first direction, a translate of the box of the braids without strands
misses a given link without arcs. -/
theorem exists_translate_braidBox_zero_disjoint (γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) :
    ∃ v : EuclideanSpace ℝ (Fin 3), γ.carrier ∩ (fun x => x + v) '' Braid.braidBox 0 = ∅ := by
  obtain ⟨R, hR⟩ := γ.toLink.isCompact_carrier.isBounded.exists_norm_le
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (R + 2) with hv
  refine ⟨v, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx, q, hq, rfl⟩
  rw [carrier_eq_toLink_carrier] at hx
  have h1 := hR _ hx
  have h2 : ‖(q + v) 0‖ ≤ ‖q + v‖ := PiLp.norm_apply_le (q + v) 0
  have h3 : (q + v) 0 = q 0 + (R + 2) := by simp [hv]
  have h4 : -1 / 2 ≤ q 0 := hq.1
  rw [h3, Real.norm_eq_abs] at h2
  have h5 := (abs_le.1 (h2.trans h1)).2
  linarith

/-- In Euclidean space, a link without arcs is obtained from another one by the insertion of the
braid without strands exactly when it is obtained from it by orientation-preserving changes of
parameter of the components: the cylinder is a box away from the link, and nothing is
replaced. -/
theorem isBraidInsertion_zero_iff {γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c}
    (b : Braid.PureBraidGroup 0) :
    γ.IsBraidInsertion (Manifold.Orientation.euclidean 3) γ' b ↔
      ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
        (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧
          ∀ s, γ'.toFun j s = γ.toFun j (φ s) := by
  refine ⟨fun h => h.reparam_of_zero.2, fun h => ?_⟩
  obtain ⟨v, hv⟩ := exists_translate_braidBox_zero_disjoint γ
  have hcar : γ'.carrier = γ.carrier := carrier_eq_of_reparam (fun j => j.elim0) h
  have hsub : Subsingleton (Braid.BraidGroup 0) :=
    Braid.BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
  have hβ : Braid.IsGeometricBraidOf (b : Braid.BraidGroup 0) ∅ := by
    have h1 := Braid.isGeometricBraidOf_of_mk_eq (w := ([] : List (Fin (0 - 1) × Bool)))
      (b := (b : Braid.BraidGroup 0)) (Subsingleton.elim _ _)
    rwa [geometricBraid_zero] at h1
  refine ⟨∅, fun x => x + v, hβ, (contDiff_id.add contDiff_const).contMDiff,
    preserves_euclidean_add_const v, (add_left_injective v).injOn, ?_, ?_, fun j => j.elim0,
    fun j => ?_⟩
  · rw [hv, geometricBraid_zero, Set.image_empty]
  · rw [hcar, hv, Set.image_empty]
  · obtain ⟨φ, hper, hφ⟩ := h j
    exact ⟨φ, hper, fun s _ => hφ s⟩

/-- In Euclidean space, two links without arcs are related by the braid without strands exactly
when they are ambient isotopic: the second link is obtained from itself by the insertion of the
braid without strands, in a box away from it. -/
theorem isRelatedByBraid_zero_iff_equivalent
    {γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c} (b : Braid.PureBraidGroup 0) :
    γ.IsRelatedByBraid (Manifold.Orientation.euclidean 3) γ' b ↔ γ.Equivalent γ' :=
  ⟨fun h => h.equivalent_of_zero, fun h => ⟨γ', γ', h, Equivalent.refl γ',
    (isBraidInsertion_zero_iff b).2
      fun _ => ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- In Euclidean space the insertion of the braid without strands into a link without arcs gives
the same link with the parameters of its components shifted: the insertion does not see where
the parameter of a circle starts. -/
theorem isBraidInsertion_zero_of_shift {γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c}
    (b : Braid.PureBraidGroup 0) (d : Fin c → ℝ)
    (h : ∀ j s, γ'.toFun j s = γ.toFun j (s + d j)) :
    γ.IsBraidInsertion (Manifold.Orientation.euclidean 3) γ' b := by
  refine (isBraidInsertion_zero_iff b).2 fun j => ⟨
    { toEquiv := Equiv.addRight (d j)
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }, fun s => ?_, h j⟩
  show s + 2 * Real.pi + d j = s + d j + 2 * Real.pi
  ring

/-- In Euclidean space the reverse of a link without arcs that has a component is not obtained
from it by the insertion of the braid without strands: outside the cylinder the links coincide
with their orientations. -/
theorem not_isBraidInsertion_zero_reverse
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c) (j : Fin c)
    (b : Braid.PureBraidGroup 0) :
    ¬ (ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c).IsBraidInsertion
      (Manifold.Orientation.euclidean 3) (ofLink L.reverse) b := by
  intro h
  obtain ⟨φ, hper, hφ⟩ := h.reparam_of_zero.2 j
  have hmul : ∀ s : ℝ, ∃ k : ℤ, φ s + s = k * (2 * Real.pi) := by
    intro s
    have h1 : L j (-s) = L j (φ s) := hφ s
    obtain ⟨k, hk⟩ := (L.injective h1).2
    exact ⟨-k, by push_cast; linarith⟩
  have hcont : Continuous fun s : ℝ => φ s + s := φ.continuous.add continuous_id
  have hg : φ (2 * Real.pi) + 2 * Real.pi = φ 0 + 0 + 4 * Real.pi := by
    have h2 := hper 0
    rw [zero_add] at h2
    rw [h2]
    ring
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (a := 0) (b := 2 * Real.pi)
    (by positivity) hcont.continuousOn
    (show φ 0 + 0 + Real.pi ∈ Set.Icc (φ 0 + 0) (φ (2 * Real.pi) + 2 * Real.pi) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  obtain ⟨k, hk⟩ := hmul s
  obtain ⟨k0, hk0⟩ := hmul 0
  have h2 : (2 * ((k : ℝ) - k0) - 1) * Real.pi = 0 := by
    simp only at hs
    linarith
  have h3 : 2 * ((k : ℝ) - k0) - 1 = 0 := by
    rcases mul_eq_zero.1 h2 with h4 | h4
    · exact h4
    · exact absurd h4 Real.pi_ne_zero
  have h4 : (2 * (k - k0) : ℤ) = 1 := by
    have h5 : ((2 * (k - k0) : ℤ) : ℝ) = 1 := by
      push_cast
      linarith
    exact_mod_cast h5
  omega

/-- The points of the standard unknot have norm one. -/
theorem norm_unknot_apply (j : Fin 1) (s : ℝ) : ‖Knot.unknot j s‖ = 1 := by
  have e0 : Knot.unknot j s 0 = Real.cos s := rfl
  have e1 : Knot.unknot j s 1 = Real.sin s := rfl
  have e2 : Knot.unknot j s 2 = 0 := rfl
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three, e0, e1, e2]
  simp

/-- A vector by which the unit circle of the horizontal plane can be translated into the unit
sphere is zero. -/
theorem eq_zero_of_norm_unknot_add {v : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t, ‖Knot.unknot 0 t + v‖ = 1) : v = 0 := by
  have key : ∀ t : ℝ, (Real.cos t + v 0) ^ 2 + (Real.sin t + v 1) ^ 2 + v 2 ^ 2 = 1 := by
    intro t
    have e0 : Knot.unknot 0 t 0 = Real.cos t := rfl
    have e1 : Knot.unknot 0 t 1 = Real.sin t := rfl
    have e2 : Knot.unknot 0 t 2 = 0 := rfl
    have h1 := h t
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h1
    simp only [PiLp.add_apply, e0, e1, e2, zero_add, Real.norm_eq_abs, sq_abs] at h1
    exact h1
  have k0 := key 0
  have kπ := key Real.pi
  rw [Real.cos_zero, Real.sin_zero] at k0
  rw [Real.cos_pi, Real.sin_pi] at kπ
  have h0 : v 0 = 0 := by nlinarith
  rw [h0] at k0
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The left trefoil and the unknot, as links without arcs in Euclidean space, are not
equivalent. -/
theorem not_equivalent_ofLink_leftTrefoil_unknot :
    ¬ (ofLink Knot.leftTrefoil : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1).Equivalent
      (ofLink Knot.unknot) := by
  intro h
  obtain ⟨ψ, hψ⟩ := h.exists_image_carrier
  apply Knot.not_coarseEquivalent_leftTrefoil_unknot
  refine ⟨ψ.toHomeomorph, ?_⟩
  rw [carrier_eq_toLink_carrier, carrier_eq_toLink_carrier] at hψ
  exact hψ.symm

end Euclidean

end Link

/-! ### Insertion of a pure braid into concentric circles -/

section BraidInsertion

open Link Braid Braid.ClosedBraid
open scoped commutatorElement

variable {n : ℕ} {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- **Insertion of a pure braid.** The link of `n` circles that contains the geometric braid of
a word for the pure braid `b`, bent over half a turn, is obtained from the `n` concentric circles
by the insertion of `b`: the cylinder is the box of the braids, bent around the vertical
axis. -/
theorem isBraidInsertion_braidCircles {w : List (Fin (n - 1) × Bool)} {b : PureBraidGroup n}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = b) :
    (ofLink (braidCircles ([] : List (Fin (n - 1) × Bool)) strandPerm_nil) :
        Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n).IsBraidInsertion
      (Manifold.Orientation.euclidean 3)
      (ofLink (braidCircles w (strandPerm_eq_one_of_mk_eq hw))) b := by
  refine Link.isBraidInsertion_of_word w sectorMap hw
    contDiff_sectorMap.contMDiff preserves_sectorMap (injOn_sectorMap n) ?_ ?_
    (fun j => j.elim0) fun j s h => ?_
  · rw [carrier_eq_toLink_carrier]
    exact braidCircles_carrier_inter [] strandPerm_nil
  · rw [carrier_eq_toLink_carrier]
    exact braidCircles_carrier_inter w (strandPerm_eq_one_of_mk_eq hw)
  · exact braidCircles_eq_of_notMem w (strandPerm_eq_one_of_mk_eq hw) j s h

/-- The unknot is obtained from itself by the insertion of the trivial braid on one strand: the
cylinder is a box around an arc of the circle. -/
theorem isBraidInsertion_unknot_one :
    (ofLink Knot.unknot : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1).IsBraidInsertion
      (Manifold.Orientation.euclidean 3) (ofLink Knot.unknot) (1 : PureBraidGroup 1) := by
  have h := isBraidInsertion_braidCircles (P := P) (n := 1) (w := []) (b := 1) rfl
  simpa only [braidCircles_nil_one] using h

end BraidInsertion

end Clasper
