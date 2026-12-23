/-
The targets of the sections with three edges or more.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.FacialPartners
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.SectionChords
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.ThreeEdges
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.GapPartner
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Cells
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realises

/-!
# The targets of sections with three edges

Followed through the discs the sections with three edges run round a cylinder whose polygons hold
their edges, as three edges fix a component.  A facial chord at a gap in such a section is pure.
So a realisation has a component at each polygon with the edges and the gaps, joined in the balls
to the next one.

## Main results

* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_cylinder_of_three_edges`
* `SkeinStructure.Guts.DiscSystem.ThinPosition.pure_of_gap`
* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_target_of_three_edges`
-/

open Set Topology Metric Manifold3

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P C C₀ : Set X} {m : ℕ}
  {D : DiscSystem P m}

omit [T2Space X] in
/-- The edges beside a gap in a component are met by it. -/
theorem mem_meetingEdges_of_gap {i : Fin m} {j : Fin (D.sides i)} {z : closedBall (0 : ℂ) 1}
    (hgap : range (D.gapArc i j) ⊆ connectedComponentIn (D.middleTrace C i) z) :
    j ∈ D.meetingEdges C i z ∧ (D.nextSlot ⟨i, j⟩).2 ∈ D.meetingEdges C i z :=
  ⟨⟨_, hgap (mem_range_self 0), gapArc_zero_mem i j⟩,
    ⟨_, hgap (mem_range_self 1), gapArc_one_mem i j⟩⟩

omit [T2Space X] in
/-- Exchanging the ends keeps the sides of the partners. -/
theorem partners_swap (c : D.Chord) (b : Bool) : partners c.swap b = partners c b := by
  ext w
  constructor <;> rintro ⟨d, hd, hp, hw⟩
  · exact ⟨d.swap, swap_mem_chords hd, hp.swap, hw⟩
  · exact ⟨d.swap, swap_mem_chords hd, hp.swap, hw⟩

namespace ThinPosition

variable (T : D.ThinPosition C)
include T

/-- **A facial chord at a gap in a section with three edges is pure.** -/
theorem pure_of_gap (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m) (hD : D.IsPrime)
    (h2 : D.HasTwoSides) {c : D.Chord} {z : closedBall (0 : ℂ) 1}
    (hc : (c.snd : ℕ) = ((c.fst : ℕ) + 1) % D.sides c.disc)
    (hgap : range (D.gapArc c.disc c.fst) ⊆ connectedComponentIn (D.middleTrace C c.disc) z)
    (h3 : 3 ≤ (D.meetingEdges C c.disc z).ncard) : D.Pure c := by
  let Q : D.Chord → Prop := fun c => ∃ z, 3 ≤ (D.meetingEdges C c.disc z).ncard ∧
    ((c.snd : ℕ) = ((c.fst : ℕ) + 1) % D.sides c.disc ∧
        range (D.gapArc c.disc c.fst) ⊆ connectedComponentIn (D.middleTrace C c.disc) z ∨
      (c.fst : ℕ) = ((c.snd : ℕ) + 1) % D.sides c.disc ∧
        range (D.gapArc c.disc c.snd) ⊆ connectedComponentIn (D.middleTrace C c.disc) z)
  have hswap : ∀ c, Q c → Q c.swap := fun c ⟨z, h, hz⟩ => ⟨z, h, hz.symm⟩
  have hchord : ∀ c, Q c → c ∈ D.chords := by
    have key : ∀ (c : D.Chord) z, (c.snd : ℕ) = ((c.fst : ℕ) + 1) % D.sides c.disc →
        range (D.gapArc c.disc c.fst) ⊆ connectedComponentIn (D.middleTrace C c.disc) z →
        c ∈ D.chords := fun c z hc hgap => by
      obtain ⟨h0, h1⟩ := mem_meetingEdges_of_gap hgap
      rw [show (D.nextSlot ⟨c.disc, c.fst⟩).2 = c.snd from Fin.ext hc.symm] at h1
      exact T.mem_chords_of_meetingEdges hX hP hm hD h2 h0 h1
    rintro c ⟨z, -, ⟨h, hg⟩ | ⟨h, hg⟩⟩
    · exact key c z h hg
    · exact c.swap_swap ▸ swap_mem_chords (key c.swap z h hg)
  -- one partner on either side, again at a gap of such a section
  have hstep : ∀ c, Q c → ∀ b, (partners c b).Subsingleton ∧
      ∀ d ∈ D.chords, ∀ b', Partner c b d b' → Q d := by
    have key : ∀ (c : D.Chord) z, (c.snd : ℕ) = ((c.fst : ℕ) + 1) % D.sides c.disc →
        range (D.gapArc c.disc c.fst) ⊆ connectedComponentIn (D.middleTrace C c.disc) z →
        3 ≤ (D.meetingEdges C c.disc z).ncard → ∀ b, (partners c b).Subsingleton ∧
          ∀ d ∈ D.chords, ∀ b', Partner c b d b' → Q d := by
      intro c z hc hgap h3 b
      obtain ⟨i', b', z', hne, hR, h3', -, -⟩ := T.exists_next_section hX hP hm hD h2 b h3
      obtain ⟨hs, d₀, b₀, z₀, hw, hp₀, hR₀, hgap₀⟩ := T.partners_subsingleton_of_gap hX hP hm hD h2
        hc hgap h3 (i', b') fun i₁ b₁ z₁ hz₁ => or_iff_not_imp_left.2 fun h =>
          T.side_eq_of_three_edges hX hP hm hD h2 h3 (w := (i₁, b₁)) (w' := (i', b')) h hne hz₁ hR
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      have hQ₀ : Q d₀ := ⟨z₀, by
        rw [meetingEdges, connectedComponentIn_eq ((T.side_mem_region_iff hX hm hR).1 hR₀)] at h3'
        exact h3', hgap₀⟩
      exact ⟨hs, fun d hd b' hp =>
        (hp₀.eq_of_subsingleton hD hs (hchord _ hQ₀) hd hp).1 ▸ hQ₀⟩
    rintro c ⟨z, h3, ⟨h, hg⟩ | ⟨h, hg⟩⟩ b
    · exact key c z h hg h3 b
    · obtain ⟨hs, hd⟩ := key c.swap z h hg h3 b
      exact ⟨partners_swap c b ▸ hs, fun d hd' b' hp =>
        d.swap_swap ▸ hswap _ (hd d.swap (swap_mem_chords hd') b' hp.swap)⟩
  intro d hd b
  refine (hstep d ?_ b).1
  suffices key : ∀ x y, D.Joined x y → (Q x ↔ Q y) from
    (key c d hd).1 ⟨z, h3, Or.inl ⟨hc, hgap⟩⟩
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    obtain ⟨hx, hy, rfl | ⟨b, b', hp⟩⟩ := hxy
    · exact ⟨hswap x, fun h => x.swap_swap ▸ hswap _ h⟩
    · exact ⟨fun h => (hstep x h b).2 y hy b' hp, fun h => (hstep y h b').2 x hx b hp.symm⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A section with three edges lies in a cylinder**, with the section after it on the given
side: the polygons hold their edges. -/
theorem exists_cylinder_of_three_edges (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) {i : Fin m} (b : Bool) {z : closedBall (0 : ℂ) 1}
    (h3 : 3 ≤ (D.meetingEdges C i z).ncard) :
    ∃ γ, D.IsCylinder γ ∧ γ 0 = (i, b) ∧ Sigma.mk i '' D.meetingEdges C i z ⊆ D.slots γ 0 ∧
      ∀ i' b' z', (i', b') ≠ (i, b) → D.side i' b' z' ∈ D.region C (D.side i b z) →
        γ 1 = (i', !b') ∧ Sigma.mk i' '' D.meetingEdges C i' z' ⊆ D.slots γ 1 := by
  classical
  -- a state is a side with the edges of a section there
  let S := {p : (Fin m × Bool) × Set (Σ i, Fin (D.sides i)) //
    ∃ z, p.2 = Sigma.mk p.1.1 '' D.meetingEdges C p.1.1 z ∧
      3 ≤ (D.meetingEdges C p.1.1 z).ncard}
  choose zs hzs h3s using fun p : S => p.2
  choose i' b' z' hne hR h3' hfwd _hbwd using fun p : S =>
    T.exists_next_section hX hP hm hD h2 p.1.1.2 (h3s p)
  let next : S → S := fun p =>
    ⟨((i' p, !b' p), Sigma.mk (i' p) '' D.meetingEdges C (i' p) (z' p)), z' p, rfl, h3' p⟩
  have hsame : ∀ (i : Fin m) (b : Bool) z₁ z₂, 3 ≤ (D.meetingEdges C i z₁).ncard →
      D.meetingEdges C i z₁ = D.meetingEdges C i z₂ →
      D.side i b z₂ ∈ D.region C (D.side i b z₁) := fun i b z₁ z₂ h he => by
    have hc := T.component_eq_of_three_edges h Subset.rfl he.subset
    have hz₁ : z₁ ∈ D.middleTrace C i := connectedComponentIn_nonempty_iff.1
      ((nonempty_of_ncard_ne_zero (Nat.ne_zero_of_lt h)).choose_spec.mono inter_subset_left)
    refine T.side_mem_region_of_mem_component hz₁ (hc ▸ mem_connectedComponentIn ?_)
    exact connectedComponentIn_nonempty_iff.1 (hc ▸ ⟨z₁, mem_connectedComponentIn hz₁⟩)
  have hsym : ∀ {i i' : Fin m} {b b' : Bool} {v v'}, D.side i' b' v' ∈ D.region C (D.side i b v) →
      D.side i b v ∈ D.region C (D.side i' b' v') := fun {i i' b b' v v'} h => by
    rw [region, ← connectedComponentIn_eq h]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
  -- the section before another one is unique
  have hback : ∀ (w₀ w w' : Fin m × Bool) v v' u u', 3 ≤ (D.meetingEdges C w₀.1 v).ncard →
      D.meetingEdges C w₀.1 v = D.meetingEdges C w₀.1 v' → w₀ ≠ w → w₀ ≠ w' →
      D.side w₀.1 w₀.2 v ∈ D.region C (D.side w.1 w.2 u) →
      D.side w₀.1 w₀.2 v' ∈ D.region C (D.side w'.1 w'.2 u') →
      w = w' ∧ Sigma.mk w.1 '' D.meetingEdges C w.1 u =
        (Sigma.mk w'.1 '' D.meetingEdges C w'.1 u' : Set (Σ i, Fin (D.sides i))) := by
    intro w₀ w w' v v' u u' h he hw hw' hv hv'
    have hu := hsym hv
    have hu' := hsym hv'
    rw [region, ← connectedComponentIn_eq (hsame w₀.1 w₀.2 v v' h he)] at hu'
    obtain rfl := T.side_eq_of_three_edges hX hP hm hD h2 h hw.symm hw'.symm hu hu'
    refine ⟨rfl, ?_⟩
    simp only [meetingEdges, connectedComponentIn_eq ((T.side_mem_region_iff hX hm hu).1 hu')]
  have hinj : Function.Injective next := fun p q hpq => by
    have e1 : i' p = i' q := congrArg (fun r : S => r.1.1.1) hpq
    have e2 : b' p = b' q := Bool.not_inj (congrArg (fun r : S => r.1.1.2) hpq)
    have e3 : (Sigma.mk (i' p) '' D.meetingEdges C (i' p) (z' p) : Set (Σ i, Fin (D.sides i))) =
        Sigma.mk (i' q) '' D.meetingEdges C (i' q) (z' q) := congrArg (fun r : S => r.1.2) hpq
    have hq := hR q
    have hnq := hne q
    rw [← e1, ← e2] at hq hnq
    rw [← e1] at e3
    obtain ⟨e, e'⟩ := hback (i' p, b' p) p.1.1 q.1.1 _ _ _ _ (h3' p)
      ((sigma_mk_injective (β := fun i => Fin (D.sides i))).image_injective e3) (hne p) hnq (hR p)
      hq
    exact Subtype.ext (Prod.ext e ((hzs p).trans (e'.trans (hzs q).symm)))
  let σ : Equiv.Perm S := Equiv.ofBijective next (Finite.injective_iff_bijective.1 hinj)
  -- the edges go on through their faces
  have hnext : ∀ p : S, ∀ s ∈ p.1.2, ∃ t ∈ (next p).1.2, s.1 = p.1.1.1 ∧
      D.edgeFace s.1 p.1.1.2 s.2 = D.edgeFace t.1 (!(next p).1.1.2) t.2 := by
    intro p s hs
    rw [hzs p] at hs
    obtain ⟨j, hj, rfl⟩ := hs
    obtain ⟨l, hl, hf⟩ := hfwd p j hj
    exact ⟨⟨i' p, l⟩, mem_image_of_mem _ hl, rfl, by simp [next, hf]⟩
  choose tnext ht hdisc hface using hnext
  let U := {r : S × (Σ i, Fin (D.sides i)) // r.2 ∈ r.1.1.2}
  let nextU : U → U := fun r => ⟨(next r.1.1, tnext r.1.1 r.1.2 r.2), ht _ _ _⟩
  have hinjU : Function.Injective nextU := by
    rintro ⟨⟨p, s⟩, hs⟩ ⟨⟨q, t⟩, ht'⟩ hpq
    obtain rfl : p = q := hinj (congrArg (fun r : U => r.1.1) hpq)
    have e : tnext p s hs = tnext p t ht' := congrArg (fun r : U => r.1.2) hpq
    have h1 := hface p s hs
    rw [e, ← hface p t ht'] at h1
    have d1 := hdisc p s hs
    have d2 := hdisc p t ht'
    obtain ⟨si, sj⟩ := s
    obtain ⟨ti, tj⟩ := t
    obtain rfl : si = ti := d1.trans d2.symm
    obtain rfl := hD.edgeFace_injective si _ h1
    rfl
  let τ : Equiv.Perm U := Equiv.ofBijective nextU (Finite.injective_iff_bijective.1 hinjU)
  let s₀ : S := ⟨((i, b), Sigma.mk i '' D.meetingEdges C i z), z, rfl, h3⟩
  let γ : ℤ → Fin m × Bool := fun k => ((σ ^ k) s₀).1.1
  have hsucc : ∀ k : ℤ, (σ ^ (k + 1)) s₀ = next ((σ ^ k) s₀) := fun k => by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
    rfl
  have hsub : ∀ k, ((σ ^ k) s₀).1.2 ⊆ D.slots γ k := by
    intro k s hs
    let u : U := ⟨((σ ^ k) s₀, s), hs⟩
    have hτ : ∀ l, ((τ ^ l) u).1.1 = (σ ^ (l + k)) s₀ := fun l => by
      induction l using Int.induction_on with
      | zero => simp [u]
      | succ l ih =>
        rw [add_comm (l : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, add_assoc, zpow_one_add,
          Equiv.Perm.mul_apply, ← ih]
        rfl
      | pred l ih =>
        refine σ.injective ?_
        rw [← Equiv.Perm.mul_apply σ, ← zpow_one_add,
          show 1 + (-(l : ℤ) - 1 + k) = -(l : ℤ) + k by ring, ← ih,
          show -(l : ℤ) = 1 + (-(l : ℤ) - 1) by ring, zpow_one_add, Equiv.Perm.mul_apply]
        simp
        rfl
    refine mem_slots_iff.2 ⟨fun l => ((τ ^ (l - k)) u).1.2, by simp [u], fun l => ?_, fun l => ?_⟩
    · have h := hdisc _ _ ((τ ^ (l - k)) u).2
      rw [hτ, sub_add_cancel] at h
      exact h
    · have h := hface _ _ ((τ ^ (l - k)) u).2
      simp only
      rw [show l + 1 - k = 1 + (l - k) by ring, zpow_one_add, Equiv.Perm.mul_apply]
      have e := hτ (l - k)
      rw [sub_add_cancel] at e
      simp only [γ, hsucc, ← e]
      exact h
  have h0 : (σ ^ (0 : ℤ)) s₀ = s₀ := by simp
  have hγ0 : γ 0 = (i, b) := congrArg (fun p : S => p.1.1) h0
  have hA : Sigma.mk i '' D.meetingEdges C i z ⊆ D.slots γ 0 := by
    have h := hsub 0
    rwa [h0] at h
  have hloop : IsLoop γ := by
    refine ⟨⟨orderOf σ, orderOf_pos σ, fun k => ?_⟩, fun k hk => ?_⟩
    · simp [γ, zpow_add, pow_orderOf_eq_one]
    · simp only [γ, hsucc, next, Bool.not_not] at hk
      exact hne _ hk
  refine ⟨γ, ⟨hloop, ?_⟩, hγ0, hA, fun i₁ b₁ z₁ hs₁ hz₁ => ?_⟩
  · rw [← ncard_slots hD γ 0]
    refine le_trans ?_ (ncard_le_ncard hA)
    rwa [ncard_image_of_injective _ sigma_mk_injective]
  have hs : (σ ^ (1 : ℤ)) s₀ = next s₀ := by simp [σ]
  have hz₁' : D.side i₁ b₁ z₁ ∈ D.region C (D.side i b (zs s₀)) := by
    rw [region, ← connectedComponentIn_eq (hsame i b z (zs s₀) h3
      ((sigma_mk_injective (β := fun i => Fin (D.sides i))).image_injective (hzs s₀)))]
    exact hz₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (T.side_eq_of_three_edges hX hP hm hD h2 (h3s s₀)
    (w := (i₁, b₁)) (w' := (i' s₀, b' s₀)) hs₁ (hne s₀) hz₁' (hR s₀))
  refine ⟨by simp only [γ, hs, next], ?_⟩
  have h := hsub 1
  rw [hs] at h
  simp only [next, meetingEdges,
    connectedComponentIn_eq ((T.side_mem_region_iff hX hm (hR s₀)).1 hz₁')] at h
  exact h

/-- **The targets of a section with three edges.**  A realisation has a component with its edges
and gaps, and in the region on the side `b` one with the edges of the section there. -/
theorem exists_target_of_three_edges (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hr : Realises D C₀) {i : Fin m} (b : Bool)
    {z : closedBall (0 : ℂ) 1} (h3 : 3 ≤ (D.meetingEdges C i z).ncard) :
    ∃ u, D.meetingEdges C i z ⊆ D.meetingEdges C₀ i u ∧
      (∀ j, range (D.gapArc i j) ⊆ connectedComponentIn (D.middleTrace C i) z →
        range (D.gapArc i j) ⊆ connectedComponentIn (D.middleTrace C₀ i) u) ∧
      ∀ i' b' z', (i', b') ≠ (i, b) → D.side i' b' z' ∈ D.region C (D.side i b z) →
        ∃ u', D.meetingEdges C i' z' ⊆ D.meetingEdges C₀ i' u' ∧
          D.side i' b' u' ∈ D.region C₀ (D.side i b u) := by
  obtain ⟨a, -, -, hfacial, -, hcyl⟩ := hr
  obtain ⟨γ, hγ, hγ0, hA, hnext⟩ := T.exists_cylinder_of_three_edges hX hP hm hD h2 b h3
  obtain ⟨u, hu, hreg, hpure⟩ := hcyl γ hγ
  have hslot : ∀ n i j, (⟨i, j⟩ : Σ i, Fin (D.sides i)) ∈ D.slots γ n →
      j ∈ D.meetingEdges C₀ i (u n) := by
    rintro n i j ⟨e, he, h⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    exact hu n he
  have hmem : ∀ n (c : D.Chord), ⟨c.disc, c.fst⟩ ∈ D.slots γ n → ⟨c.disc, c.snd⟩ ∈ D.slots γ n →
      c ∈ D.chords → D.Pure c →
      a c ∈ connectedComponentIn (D.middleTrace C₀ c.disc) (u n) := by
    rintro n ⟨i, f, g, hne⟩ ⟨_, hf, e⟩ ⟨_, hg, e'⟩
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := eq_of_heq e
    obtain rfl := sigma_mk_injective e'
    exact hpure n _ hf _ hg hne
  refine ⟨u 0, fun j hj => hslot 0 i j (hA (mem_image_of_mem _ hj)), fun j hgap => ?_,
    fun i' b' z' hne hz' => ?_⟩
  · obtain ⟨hj, hj'⟩ := mem_meetingEdges_of_gap hgap
    set j' := (D.nextSlot ⟨i, j⟩).2
    have hval : (j' : ℕ) = ((j : ℕ) + 1) % D.sides i := rfl
    have hne : j ≠ j' := fun e => by
      have h : (j : ℕ) = ((j : ℕ) + 1) % D.sides i := (congrArg Fin.val e).trans hval
      have := hD.two_le_sides i
      have := j.isLt
      rcases (show (j : ℕ) + 1 ≤ D.sides i by omega).lt_or_eq with hl | hl
      · rw [Nat.mod_eq_of_lt hl] at h; omega
      · rw [hl, Nat.mod_self] at h; omega
    have hc := T.mem_chords_of_meetingEdges hX hP hm hD h2 (c := ⟨i, j, j', hne⟩) hj hj'
    have h := hmem 0 ⟨i, j, j', hne⟩ (hA (mem_image_of_mem _ hj)) (hA (mem_image_of_mem _ hj')) hc
      (T.pure_of_gap hX hP hm hD h2 (c := ⟨i, j, j', hne⟩) hval hgap h3)
    rw [connectedComponentIn_eq h]
    exact hfacial ⟨i, j, j', hne⟩ hc hval
  · obtain ⟨hγ1, hA'⟩ := hnext i' b' z' hne hz'
    refine ⟨u 1, fun j hj => hslot 1 i' j (hA' (mem_image_of_mem _ hj)), ?_⟩
    have h := hreg 0
    rw [zero_add, hγ0, hγ1] at h
    simpa using h

end ThinPosition

end SkeinStructure.Guts.DiscSystem

end
