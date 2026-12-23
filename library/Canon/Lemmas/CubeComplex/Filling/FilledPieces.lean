/-
The pieces of a class in the filled group.
-/
import Canon.Lemmas.CubeComplex.Filling.KernelStabiliser
import Canon.Lemmas.CubeComplex.Filling.Restrict
import Canon.Lemmas.CubeComplex.Filling.TreeCombination

/-!
# Pieces of a class in the filled group

A region of a class and each side of the carrier of a hyperplane are convex sets, cofinite under
the stabiliser of the region or hyperplane, and no hyperplane of that class separates two of their
vertices. The kernel of a deep family meets such a stabiliser in the kernel of the deep family of
the piece, so the image of the stabiliser in the filled group is the filled group of the piece.

## Main results

* `CubeComplex.Filling.Setting.IsPrepared.isPiece_region`, `isPiece_carrierSide`.
* `CubeComplex.Filling.Setting.IsPiece.kernel_eq`: the kernel of a piece, given that rotations
  keeping the piece have cores meeting it.
* `CubeComplex.Filling.Setting.IsPrepared.kernel_region_eq`, `kernel_carrierSide_eq`.
-/

open MulAction

universe u

namespace CubeComplex.Filling.Setting

open HalfspaceSystem

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι} {δ B R L n : ℕ} {N : ι → Subgroup G} {H : Subgroup G} {Z : Set V}

/-- The kernel of a piece is the kernel of the family in its group, when the group meets the
kernel in the rotations that keep it and each of these has a core meeting the piece. -/
theorem IsPiece.kernel_eq (hS : S.IsPrepared G δ B R) (hZ : S.IsPiece H Z)
    (hret : ∀ z ∈ Z, ∀ y ∈ ⨆ i, N i, y • z ∈ Z → y ∈ ⨆ i, N i ⊓ H)
    (hmeet : ∀ i, ∀ h ∈ N i, h ∈ H → h ≠ 1 → (S.core i ∩ Z).Nonempty) :
    (⨆ i, N i).subgroupOf H = ⨆ i : IsPiece.cores hS hZ, (N i.1).subgroupOf H := by
  refine le_antisymm (fun y hy => ?_)
    (iSup_le fun i => Subgroup.comap_mono (le_iSup N i.1))
  obtain ⟨z, hz⟩ := hZ.nonempty
  suffices (y : G) ∈
      (⨆ i : IsPiece.cores hS hZ, (N i.1).subgroupOf H).map H.subtype by
    obtain ⟨y', hy', e⟩ := this
    rwa [← Subtype.ext (a1 := y') (a2 := y) e]
  refine (iSup_le fun i h hh => ?_ : (⨆ i, N i ⊓ H) ≤ _)
    (hret z hz y (Subgroup.mem_subgroupOf.1 hy) (hZ.smul_mem y y.2 z hz))
  rcases eq_or_ne h 1 with rfl | h1
  · exact one_mem _
  · exact ⟨⟨h, hh.2⟩, Subgroup.mem_iSup_of_mem
      ⟨i, hmeet i h hh.1 hh.2 h1⟩ (Subgroup.mem_subgroupOf.2 hh.1), rfl⟩

namespace IsPrepared

variable (hS : S.IsPrepared G δ B R)
include hS

/-- A region is a piece for its stabiliser. -/
theorem isPiece_region (z : V) :
    letI := hS.classAction n
    S.IsPiece (stabilizer G (S.regionNode n z)) {v | S.regionNode n v = S.regionNode n z} := by
  classical
  let _ := hS.classAction n
  refine ⟨?_, ⟨z, rfl⟩, fun g hg v hv => ?_, ?_⟩
  · intro v hv w hw u hu
    exact congrArg Sum.inl (isConvex_region _ v (Sum.inl.inj hv) w (Sum.inl.inj hw) u hu)
  · exact ((hS.smul_regionNode g v).symm.trans (congrArg (g • ·) hv)).trans
      (mem_stabilizer_iff.1 hg)
  · have := hS.finite_orbits
    choose r hr using fun f : V => (⟨if h : ∃ g : G, S.regionNode n (g • f) = S.regionNode n z
      then h.choose else 1, fun h => by rw [dif_pos h]; exact h.choose_spec⟩ :
        ∃ r : G, (∃ g : G, S.regionNode n (g • f) = S.regionNode n z) →
          S.regionNode n (r • f) = S.regionNode n z)
    refine ⟨(fun f => r f • f) '' Set.range (Quotient.out : orbitRel.Quotient G V → V),
      (Set.finite_range _).image _, fun v hv => ?_⟩
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
    simp only at hg
    have hrv := hr (g • v) ⟨g⁻¹, by rw [inv_smul_smul]; exact hv⟩
    refine ⟨r (g • v) * g, ?_, g • v, ⟨⟦v⟧, hg.symm⟩, (mul_smul _ g v).symm⟩
    rw [mem_stabilizer_iff, ← hv, hS.smul_regionNode, mul_smul]
    exact hrv.trans hv.symm

/-- No hyperplane of a class separates two vertices next to one of them on one side. -/
theorem side_eq_of_mem_carrierSide {p q : P} {b : Bool} {v w : V} (hv : v ∈ S.X.carrierSide p b)
    (hw : w ∈ S.X.carrierSide p b) (hq : S.cls q = S.cls p) : S.X.side q v = S.X.side q w := by
  by_contra hne
  rcases eq_or_ne q p with rfl | hqp
  · exact hne (hv.1.trans hw.1.symm)
  · obtain ⟨x, x', hx, hxb, -⟩ := exists_step_between hne
    obtain ⟨y, hy⟩ := isConvex_carrier (X := S.X) p v hv.2 w hw.2 x hxb
    have := hS.far q p hqp hq x x' x y hx hy
    simp at this

/-- The stabiliser of a hyperplane keeps each side of its carrier. -/
theorem smul_mem_carrierSide {p : P} {b : Bool} {g : G} (hg : g • p = p) {v : V}
    (hv : v ∈ S.X.carrierSide p b) : g • v ∈ S.X.carrierSide p b := by
  obtain ⟨hvb, w, hs⟩ := hv
  have hs' : S.X.Step (g • v) p (g • w) := by simpa [hg] using hS.smul_step g hs
  refine ⟨?_, _, hs'⟩
  by_contra hne
  -- by parity a second hyperplane of the class separates the vertex from its translate
  obtain ⟨q, ⟨hq, hqv⟩, hqp⟩ : ∃ q, (S.cls q = S.cls p ∧ S.X.side q v ≠ S.X.side q (g • v)) ∧
      q ≠ p := by
    by_contra hno
    push Not at hno
    have he := hS.even g v (S.cls p)
    rw [show {q | S.cls q = S.cls p ∧ S.X.side q v ≠ S.X.side q (g • v)} = {p} from
      Set.eq_singleton_iff_unique_mem.2
        ⟨⟨rfl, fun e => hne (e.symm.trans hvb)⟩, fun q hq => hno q hq⟩] at he
    simp at he
  obtain ⟨x, x', hx, hxb, -⟩ := exists_step_between hqv
  obtain ⟨y, hy⟩ := isConvex_carrier (X := S.X) p v ⟨w, hs⟩ (g • v) ⟨_, hs'⟩ x hxb
  have := hS.far q p hqp hq x x' x y hx hy
  simp at this

/-- A side of the carrier of a hyperplane is a piece for its stabiliser. -/
theorem isPiece_carrierSide {p : P} {v w : V} (hp : S.X.Step v p w) :
    S.IsPiece (stabilizer G p) (S.X.carrierSide p (S.X.side p v)) := by
  classical
  refine ⟨isConvex_carrierSide p _, ⟨v, rfl, w, hp⟩, fun g hg x hx =>
    hS.smul_mem_carrierSide (mem_stabilizer_iff.1 hg) hx, ?_⟩
  have := hS.finite_orbits
  choose r hr using fun z : V × P => (⟨if h : ∃ g : G, g • z.2 = p then h.choose else 1,
    fun h => by rw [dif_pos h]; exact h.choose_spec⟩ :
      ∃ r : G, (∃ g : G, g • z.2 = p) → r • z.2 = p)
  refine ⟨⋃ f ∈ Set.range (Quotient.out : orbitRel.Quotient G V → V),
    ⋃ q ∈ {q | ∃ y, S.X.Step f q y}, {r (f, q) • f},
    (Set.finite_range _).biUnion fun f _ => (hS.finite_next f).biUnion fun _ _ =>
      Set.finite_singleton _, fun x hx => ?_⟩
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) x)
  simp only at hg
  obtain ⟨y, hy⟩ := hx.2
  refine ⟨r (g • x, g • p) * g, ?_, Set.mem_iUnion₂.2 ⟨g • x, ⟨⟦x⟧, hg.symm⟩,
    Set.mem_iUnion₂.2 ⟨g • p, ⟨g • y, hS.smul_step g hy⟩, mul_smul _ g x⟩⟩⟩
  rw [mem_stabilizer_iff, mul_smul]
  exact hr (g • x, g • p) ⟨g⁻¹, inv_smul_smul g p⟩

variable (hR : IsRadius δ B R) (hN : S.IsDeep G N L) (hL : 1000 * (δ + B + 1) ≤ L)
include hR hN hL

/-- The kernel in the stabiliser of a region is that of the region. -/
theorem kernel_region_eq (z : V) :
    letI := hS.classAction n
    (⨆ i, N i).subgroupOf (stabilizer G (S.regionNode n z)) =
      ⨆ i : IsPiece.cores hS (hS.isPiece_region (n := n) z),
        (N i.1).subgroupOf (stabilizer G (S.regionNode n z)) := by
  let _ := hS.classAction n
  refine IsPiece.kernel_eq hS _ (fun v hv y hy hyv => ?_) fun i h hh hH h1 => ?_
  · have := hS.mem_iSup_of_smul_mem_region hN (by omega) hR (n := n) (z := v) hy
      (hyv.trans hv.symm)
    rwa [show S.regionNode n v = S.regionNode n z from hv] at this
  · by_contra hno
    -- a hyperplane of the class separates the region from the core
    obtain ⟨u, hu⟩ := (hS.convex_core i).exists_isGate (hS.core_nonempty i) z
    obtain ⟨p, hp, hpu⟩ : ∃ p ∈ S.classSet n, S.X.side p u ≠ S.X.side p z := by
      by_contra hall
      push Not at hall
      exact hno ⟨u, hu.1, congrArg Sum.inl (regionOf_eq_iff.2 hall)⟩
    have hcut : ¬S.CutsCore p i := fun ⟨c, hc, d, hd, hne⟩ =>
      hpu (hu.side_eq_of_cuts hc hd hne)
    have hz : S.regionNode n (h • z) = S.regionNode n z :=
      (hS.smul_regionNode h z).symm.trans (mem_stabilizer_iff.1 hH)
    have hu' := hS.isGate_smul hN hh hu
    have hpu' : S.X.side p (h • u) ≠ S.X.side p (h • z) := by
      rw [regionOf_eq_iff.1 (Sum.inl.inj hz) p hp]
      exact fun e => hpu ((not_not.1 fun hne => hcut ⟨_, hu.1, _, hu'.1, hne⟩).trans e)
    obtain ⟨a, a', ha, hab, -⟩ := exists_step_between hpu.symm
    obtain ⟨c, c', hc, hcb, -⟩ := exists_step_between hpu'.symm
    have hd := hS.overlap_carrier i p hcut a a' c c' ha hc u (h • u) (hu.of_between hab)
      (hu'.of_between hcb)
    have := hN.le_dist i h hh h1 u hu.1
    omega

/-- The kernel in the stabiliser of a hyperplane is that of a side of its carrier. -/
theorem kernel_carrierSide_eq {p : P} {v w : V} (hp : S.X.Step v p w) :
    (⨆ i, N i).subgroupOf (stabilizer G p) =
      ⨆ i : IsPiece.cores hS (hS.isPiece_carrierSide hp),
        (N i.1).subgroupOf (stabilizer G p) := by
  refine IsPiece.kernel_eq hS _ (fun x hx y hy hyx => ?_) fun i h hh hH h1 => ?_
  · exact hS.mem_iSup_of_smul_mem_carrier hN (by omega) hR hx.2.choose_spec hy
      hyx.2.choose_spec
  by_cases hpi : S.CutsCore p i
  · obtain ⟨a, ha, a', ha', hs⟩ := exists_step_mem (hS.convex_core i) hpi
    by_cases hside : S.X.side p a = S.X.side p v
    · exact ⟨a, ha, hside, a', hs⟩
    · refine ⟨a', ha', ?_, a, hs.symm⟩
      have := hs.side_ne
      revert this hside
      cases S.X.side p a <;> cases S.X.side p a' <;> cases S.X.side p v <;> simp
  · exfalso
    obtain ⟨u, hu⟩ := (hS.convex_core i).exists_isGate (hS.core_nonempty i) v
    have hu' := hS.isGate_smul hN hh hu
    obtain ⟨-, c, hc⟩ := hS.smul_mem_carrierSide (mem_stabilizer_iff.1 hH)
      (b := S.X.side p v) ⟨rfl, w, hp⟩
    have hd := hS.overlap_carrier i p hpi v w (h • v) c hp hc u (h • u) hu hu'
    have := hN.le_dist i h hh h1 u hu.1
    omega

end IsPrepared

end CubeComplex.Filling.Setting
