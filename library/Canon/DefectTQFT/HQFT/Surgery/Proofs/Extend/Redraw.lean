/-
A graph with bands redrawn as a closed braid.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.BraidTurns
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.Dummy
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.Exact
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.Loose
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.Straight
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph

/-!
# A graph with bands redrawn

The graph of a lift with bands along its link is, by an orientation preserving diffeomorphism of
the sphere, drawn as the closure of one braid with the coupons on one page, each band a loop
through its coupon of size one.

## Main definitions

* `ShortProofs.SurgeryHQFT.Redrawing`: the drawing and the diffeomorphism.

## Main results

* `ShortProofs.SurgeryHQFT.nonempty_redrawing`: a graph with bands can be redrawn.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

open Braid (strandPerm)

/-- Surgery on the link without components is the sphere moved by a diffeomorphism. -/
theorem exists_diffeomorph_sphereSurgery {n : ℕ} (hn : n = 0)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube K}
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphereBare.W}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1
      sphereBare.orientation.toOrientation g) :
    ∃ D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) D ∧
        ∀ y, g y = sphereSurgery (D y) := by
  subst hn
  let F := Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  have hF : SphereCobordism.orientation.Preserves (Manifold.sphereOrientation 3) F.symm :=
    Manifold.Orientation.Preserves.diffeomorph_symm
      (Manifold.ModelChange.preserves_equiv _ _ (Manifold.sphereOrientation 3))
  have ho : sphereBare.orientation.toOrientation = SphereCobordism.orientation :=
    SphereCobordism.toOrientation_ofOrientation _
  rw [ho] at hg
  set f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y => F.symm (g y)
  have hf : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1
      (Manifold.sphereOrientation 3) f := hg.comp_diffeomorph F.symm hF
  have hall : ∀ y, y ∈ K.complement := fun y => (K.mem_complement y).2 fun i => i.elim0
  have hfs : ∀ y, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y ∧
      (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) f y := fun y => by
    obtain ⟨-, -, h, -, -, -, hs, ⟨o, ho, ho'⟩, -⟩ := hf
    have h₁ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y :=
      contMDiffAt_subtype_iff.1 (hs (⟨y, hall y⟩ : K.complement))
    exact ⟨h₁, .of_comp_right (j := Subtype.val) (ho (⟨y, hall y⟩ : K.complement)) (ho' ⟨y, hall y⟩)
      (h₁.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))⟩
  have hi : Injective f := fun a b e => hf.injOn (hall a) (hall b) e
  have hsurj : Surjective f := fun y => by
    obtain ⟨-, -, h, -, -, -, -, -, -, -, hcov, -⟩ := hf
    rcases (hcov ▸ mem_univ y : y ∈ _ ∪ _) with ⟨z, hz⟩ | hy
    · exact ⟨z, hz⟩
    · obtain ⟨i, -⟩ := mem_iUnion.1 hy
      exact i.elim0
  obtain ⟨D, hD⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    (fun y => (hfs y).1) ⟨hi, hsurj⟩
    fun y => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hfs y).2
  refine ⟨D, fun y => ?_, fun y => ?_⟩
  · rw [hD]
    exact (hfs y).2
  · rw [hD]
    exact (F.apply_symm_apply _).symm

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  {L : GraphLift P}

/-- **A redrawing of a graph with bands**: a closed braid with the coupons of the graph on the
slots from `first` and a slot for each band, and a diffeomorphism of the sphere that takes every
box of the graph and of the bands to its drawn box. -/
structure Redrawing (B : LoopBands L) where
  /-- The number of slots. -/
  slots : ℕ
  /-- The braid word. -/
  word : List (Fin (slots - 1) × Bool)
  /-- The first slot of the coupons. -/
  first : ℕ
  first_add_ports : first + P.ports ≤ slots
  /-- The slot at which an arc starts. -/
  slot : P.graph.Arc → Fin slots
  slot_eq : ∀ a, (slot a : ℕ) = first + P.portStart a.1 + a.2
  /-- The number of turns of an arc. -/
  turns : P.graph.Arc → ℕ
  turns_pos : ∀ a, 0 < turns a
  turns_end : ∀ a, (strandPerm word ^ turns a) (slot a) = slot (P.graph.perm a)
  turns_between : ∀ a i, 0 < i → i < turns a →
    ∀ a', (strandPerm word ^ i) (slot a) ≠ slot a'
  /-- The slot of a band. -/
  componentSlot : Fin L.components → Fin slots
  componentSlot_off : ∀ c a, ¬(strandPerm word).SameCycle (componentSlot c) (slot a)
  componentSlot_unique : ∀ c c',
    (strandPerm word).SameCycle (componentSlot c) (componentSlot c') → c = c'
  cover : ∀ i : Fin slots, (∃ a j, j < turns a ∧ (strandPerm word ^ j) (slot a) = i) ∨
    ∃ c, (strandPerm word).SameCycle (componentSlot c) i
  /-- The diffeomorphism of the sphere. -/
  map : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  map_preserves : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) map
  coupon_eq : ∀ c, ∀ᶠ q in 𝓝ˢ box, map (Knot.stereoInv (L.coupon c q)) =
    Knot.stereoInv (drawnCoupon slots (first + P.portStart c) (P.graph.size c) q)
  /-- The box in space of an arc, drawn on the box. -/
  arc : P.graph.Arc → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  isSpaceBox_arc : ∀ a, IsSpaceBox (arc a)
  arc_eq : ∀ a, ∀ᶠ q in 𝓝ˢ box, map (Knot.stereoInv (L.arc a q)) = Knot.stereoInv (arc a q)
  arc_drawn : ∀ a, ∀ q ∈ box, arc a q = drawnArc word (slot a) (turns a) q
  bandCoupon_eq : ∀ c, ∀ q ∈ box, map (Knot.stereoInv (B.coupon c q)) =
    Knot.stereoInv (drawnCoupon slots (componentSlot c) 1 q)
  bandArc_eq : ∀ c, ∀ q ∈ box, map (Knot.stereoInv (B.arc c q)) =
    Knot.stereoInv
      (drawnArc word (componentSlot c) (minimalPeriod (strandPerm word) (componentSlot c)) q)

/-- The number of a port within its coupon of the graph with bands. -/
theorem bandedArcEquiv_snd (m : ℕ)
    (a : (c : Fin (P.graph.coupons + m)) × Fin (bandedSize P m (finSumFinEquiv.symm c))) :
    (a.2 : ℕ) = Sum.elim (fun d => (d.2 : ℕ)) (fun _ => 0) (bandedArcEquiv P m a) := by
  obtain ⟨c, i⟩ := a
  simp only [bandedArcEquiv, Equiv.trans_apply, Equiv.sigmaCongrLeft_apply]
  revert i
  generalize finSumFinEquiv.symm c = c'
  intro i
  rcases c' with d | b
  · rfl
  · have := i.isLt
    simp only [bandedSize, Sum.elim_inr] at this
    show (i : ℕ) = 0
    omega

/-- Coupons after the last one of a row do not move those of the row. -/
theorem firstSlot_map {P' : Filling S φ} (g : Fin P.graph.coupons ↪ Fin P'.graph.coupons)
    (hg : ∀ c, P'.graph.size (g c) = P.graph.size c) (c : Fin P.graph.coupons) :
    ∀ l : List (Fin P.graph.coupons),
      P'.firstSlot ((l.map g).map (Sum.inl (β := PUnit.{1}))) (g c) =
        P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c
  | [] => rfl
  | b :: l => by
    simp only [List.map_cons, Filling.firstSlot, g.injective.eq_iff, hg, firstSlot_map g hg c l]

/-- Among all coupons of the graph with bands those of the graph come first, in their places. -/
theorem portStart_castAdd (B : LoopBands L) (c : Fin P.graph.coupons) :
    (trivialFilling S φ (bandedGraph B)).portStart (Fin.castAdd L.components c) =
      P.portStart c := by
  have hsplit : List.finRange (P.graph.coupons + L.components) =
      (List.finRange P.graph.coupons).map (Fin.castAdd L.components) ++
        (List.finRange L.components).map (Fin.natAdd P.graph.coupons) := by
    rw [← List.ofFn_id, List.ofFn_add]
    simp [List.ofFn_eq_map]
    exact fun _ => rfl
  rw [Filling.portStart]
  change (trivialFilling S φ (bandedGraph B)).firstSlot
    ((List.finRange (P.graph.coupons + L.components)).map Sum.inl) _ = _
  rw [hsplit]
  refine (congrArg (fun l => (trivialFilling S φ (bandedGraph B)).firstSlot l
    (Fin.castAdd L.components c)) List.map_append).trans ?_
  refine (firstSlot_inl_append (trivialFilling S φ (bandedGraph B)) _ _
    (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩)).trans ?_
  exact firstSlot_map (P' := trivialFilling S φ (bandedGraph B))
    (Fin.castAddEmb L.components) (fun c => by
      show bandedSize P L.components (finSumFinEquiv.symm (Fin.castAdd _ c)) = _
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl) c _

/-- The ports of the graph with bands are those of the graph and one for each band. -/
theorem ports_trivialFilling (B : LoopBands L) :
    (trivialFilling S φ (bandedGraph B)).ports = P.ports + L.components := by
  show ∑ c : Fin (P.graph.coupons + L.components),
    bandedSize P L.components (finSumFinEquiv.symm c) = P.ports + L.components
  rw [Fin.sum_univ_add]
  simp [bandedSize, Filling.ports]

/-- **A graph with bands can be redrawn.** -/
theorem nonempty_redrawing (B : LoopBands L) (h : 0 < P.graph.coupons + L.components) :
    Nonempty (Redrawing B) := by
  classical
  obtain ⟨L', hL'0, -, -⟩ := nonempty_graphLift_bandedGraph (S := S) (φ := φ) B
  obtain ⟨L₁, d, η, hL₁, hst⟩ := exists_isStraight_components L'
  obtain ⟨R₁, hR₁, hloose⟩ := exists_graphBraid_isLoose h L₁ (hL₁.trans hL'0) hst
  obtain ⟨R, hR', hex⟩ := exists_isExact_components R₁ hloose
  have hR0 : R.components = 0 := hR'.trans hR₁
  obtain ⟨D, hDo, hD⟩ := exists_diffeomorph_sphereSurgery hR0 R.isSurgeryMap
  have hinj : Injective sphereSurgery :=
    (Manifold.OverHalfSpace.diffeomorph 3
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).injective
  have hmove : ∀ {y z}, spaceSphere y = R.surgery (Knot.stereoInv z) →
      D.symm (Knot.stereoInv y) = Knot.stereoInv z := fun {y z} e => by
    rw [hinj (e.trans (hD _)), Diffeomorph.symm_apply_apply]
  have hcoupon : ∀ c, ∀ᶠ q in 𝓝ˢ box, D.symm (Knot.stereoInv
      (bandedCoupon B (finSumFinEquiv.symm c) q)) =
      Knot.stereoInv (drawnCoupon R.slots
        (R.first + (trivialFilling S φ (bandedGraph B)).portStart c)
        (bandedSize P L.components (finSumFinEquiv.symm c)) q) := fun c =>
    (R.coupon_eq c).mono fun q hq => hmove hq.2
  have harc : ∀ a, ∀ᶠ q in 𝓝ˢ box, D.symm (Knot.stereoInv
      (bandedArc B (bandedArcEquiv P L.components a) q)) = Knot.stereoInv (R.arc a q) := fun a =>
    (R.arc_eq a).mono fun q hq => hmove hq.2
  set e := bandedArcEquiv P L.components
  have hperm : ∀ u, R.slot (bandedPerm P L.components (e.symm u)) =
      R.slot (e.symm (Sum.map P.graph.perm id u)) := fun u => by
    refine congrArg R.slot (e.injective ?_)
    rw [bandedArcEquiv_perm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  -- a turn of an arc or band is reached from no other start
  have hsame : ∀ (b : Fin L.components) u,
      (strandPerm R.word).SameCycle (R.slot (e.symm (.inr b))) (R.slot (e.symm u)) →
        u = .inr b := fun b u hs => by
    obtain ⟨j, hj⟩ := hs.exists_nat_pow_eq
    have hend := (R.turns_end (e.symm (.inr b))).trans (hperm (.inr b))
    rw [Equiv.Perm.coe_pow] at hend hj
    rw [← IsPeriodicPt.iterate_mod_apply hend, ← Equiv.Perm.coe_pow] at hj
    rcases Nat.eq_zero_or_pos (j % R.turns (e.symm (.inr b))) with h0 | h0
    · rw [h0, pow_zero, Equiv.Perm.one_apply] at hj
      exact (e.symm.injective (R.slot_injective hj)).symm
    · exact absurd hj (R.turns_between _ _ h0 (Nat.mod_lt _ (R.turns_pos _)) _)
  have hper : ∀ b : Fin L.components, minimalPeriod (strandPerm R.word)
      (R.slot (e.symm (.inr b))) = R.turns (e.symm (.inr b)) := fun b => by
    have hend := (R.turns_end (e.symm (.inr b))).trans (hperm (.inr b))
    rw [Equiv.Perm.coe_pow] at hend
    refine le_antisymm (IsPeriodicPt.minimalPeriod_le (R.turns_pos _) hend) (not_lt.1 fun hlt => ?_)
    refine R.turns_between _ _ (IsPeriodicPt.minimalPeriod_pos (R.turns_pos _) hend) hlt
      (e.symm (.inr b)) ?_
    rw [Equiv.Perm.coe_pow]
    exact isPeriodicPt_minimalPeriod _ _
  have hfst : ∀ u, finSumFinEquiv.symm (e.symm u).1 = Sum.map Sigma.fst id u := fun u => by
    rw [bandedArcEquiv_fst]
    exact congrArg _ (e.apply_symm_apply u)
  have hsnd : ∀ u, ((e.symm u).2 : ℕ) = Sum.elim (fun d => (d.2 : ℕ)) (fun _ => 0) u := fun u => by
    rw [bandedArcEquiv_snd]
    exact congrArg _ (e.apply_symm_apply u)
  refine ⟨{
    slots := R.slots
    word := R.word
    first := R.first
    first_add_ports := (Nat.add_le_add_left
      (by rw [ports_trivialFilling]; exact Nat.le_add_right _ _) _).trans R.first_add_ports
    slot := fun a => R.slot (e.symm (.inl a))
    slot_eq := fun a => ?_
    turns := fun a => R.turns (e.symm (.inl a))
    turns_pos := fun a => R.turns_pos _
    turns_end := fun a => (R.turns_end _).trans (hperm (.inl a))
    turns_between := fun a i hi hi' a' => R.turns_between _ i hi hi' _
    componentSlot := fun b => R.slot (e.symm (.inr b))
    componentSlot_off := fun b a hs => nomatch hsame b _ hs
    componentSlot_unique := fun b b' hs => (Sum.inr_injective (hsame b _ hs)).symm
    cover := fun i => ?_
    map := D.symm
    map_preserves := hDo.diffeomorph_symm
    coupon_eq := fun c => ?_
    arc := fun a => R.arc (e.symm (.inl a))
    isSpaceBox_arc := fun a => R.isSpaceBox_arc _
    arc_eq := fun a => ?_
    arc_drawn := fun a q hq => hex.2 _ q hq
    bandCoupon_eq := fun b q hq => ?_
    bandArc_eq := fun b q hq => ?_ }⟩
  · refine (R.slot_eq _).trans ?_
    show R.first + (trivialFilling S φ (bandedGraph B)).portStart (e.symm (.inl a)).1 +
      ((e.symm (.inl a)).2 : ℕ) = _
    rw [hsnd]
    have : (e.symm (.inl a)).1 = Fin.castAdd L.components a.1 :=
      finSumFinEquiv.symm.injective ((hfst _).trans (finSumFinEquiv_symm_apply_castAdd _).symm)
    rw [this, portStart_castAdd]
    rfl
  · rcases R.cover i with ⟨a, j, hj, rfl⟩ | ⟨c, -⟩
    · obtain ⟨u, rfl⟩ : ∃ u, e.symm u = a := e.symm.surjective a
      rcases u with d | b
      · exact Or.inl ⟨d, j, hj, rfl⟩
      · exact Or.inr ⟨b, Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)⟩
    · exact (hR0 ▸ c).elim0
  · have h := hcoupon (Fin.castAdd L.components c)
    rw [portStart_castAdd, finSumFinEquiv_symm_apply_castAdd] at h
    exact h
  · have h := harc (e.symm (.inl a))
    rw [Equiv.apply_symm_apply] at h
    exact h
  · have h := (hcoupon (e.symm (.inr b)).1).self_of_nhdsSet q hq
    rw [hfst] at h
    rw [show (R.slot (e.symm (.inr b)) : ℕ) = R.first +
      (trivialFilling S φ (bandedGraph B)).portStart (e.symm (.inr b)).1 from
        (R.slot_eq _).trans (congrArg (_ + ·) (hsnd _))]
    exact h
  · have h := (harc (e.symm (.inr b))).self_of_nhdsSet q hq
    rw [Equiv.apply_symm_apply] at h
    rw [hper]
    exact h.trans (congrArg Knot.stereoInv (hex.2 _ q hq))

end ShortProofs.SurgeryHQFT

end
