/-
Subgroups acting by shifts inside orbits.
-/
import Canon.Lemmas.CubeComplex.ExactCover.Spread

/-!
# Shift groups

For spread colours and a subgroup `E` of the small subgroup, the elements whose shifts move every
vertex of the core inside its `E`-orbit form a subgroup of finite index. For the trivial subgroup
they also have finite index in the stabiliser of every core outside the orbit of the core, since
shifts move such cores a bounded way.

## Main results

* `CubeComplex.ExactCover.Spread.shiftGroup`, `finiteIndex_shiftGroup`.
* `Spread.coreBound`, `relIndex_coreBound_ne_zero`.
-/

open MulAction
open scoped Classical

universe u

namespace CubeComplex.ExactCover

/-- A map with finitely many values that tells classes apart gives finite index. -/
theorem relIndex_ne_zero_of_finite {G β : Type*} [Group G] [Finite β] {H L : Subgroup G}
    (f : G → β) (h : ∀ s ∈ H, ∀ t ∈ H, f s = f t → s⁻¹ * t ∈ L) : L.relIndex H ≠ 0 := by
  have : Finite (H ⧸ L.subgroupOf H) :=
    Finite.of_injective (fun q => f (q.out : H)) fun q q' e => by
      rw [← q.out_eq, ← q'.out_eq]
      exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (h _ q.out.2 _ q'.out.2 e))
  exact (Subgroup.finiteIndex_of_finite_quotient (H := L.subgroupOf H)).index_ne_zero

variable {G V P α : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G α]
  {X : HalfspaceSystem V P} {C : α → Set V} {K D : ℕ} {N : Subgroup G} {a : α}
  {J U : Subgroup G} {Ec : Set P → Subgroup G}

namespace Spread

variable (hS : Spread X C K D N a J U Ec) {M : Set (Set P)}
include hS

/-- The small subgroup commutes with the shifts. -/
theorem shift_smul {j : G} (hj : j ∈ J) (o o' x : V) :
    X.colourShift (C a) (spreadColour X C a J Ec M) o o' (j • x) =
      j • X.colourShift (C a) (spreadColour X C a J Ec M) o o' x := by
  have hfix : j • a = a := mem_stabilizer_iff.1 (hS.le_stabilizer hj)
  have hmem : ∀ v, j • v ∈ C a ↔ v ∈ C a := fun v => by
    simpa [hfix] using hS.family.smul_mem_iff j a v
  have hcol : ∀ p, spreadColour X C a J Ec M (j • p) = spreadColour X C a J Ec M p :=
    hS.colour_smul (hS.le_iInf_colour hj)
  have h := HalfspaceSystem.colourShift_smul hS.family.smul_step j hmem (hS.family.convex a)
    (hS.isColouring (M := M)) o o' x
  rw [hS.isColouring.shift_smul_ends hS.family.smul_step (hS.family.convex a) hcol] at h
  simpa only [hcol] using h

/-- A property of the shift at one base point holds at all. -/
theorem exists_shift_eq {E : Subgroup G} (hE : E ≤ J) {g : G} (hg : g ∈ ⨅ c, Ec c) (o : V)
    (h : ∀ x ∈ C a, ∃ e ∈ E,
      X.colourShift (C a) (spreadColour X C a J Ec M) o (g • o) x = e • x)
    (o' : V) {x : V} (hx : x ∈ C a) :
    ∃ e ∈ E, X.colourShift (C a) (spreadColour X C a J Ec M) o' (g • o') x = e • x := by
  have hC := hS.family.convex a
  have hcol := hS.isColouring (M := M)
  obtain ⟨e, he, hex⟩ := h _ (HalfspaceSystem.colourShift_mem
    (col := spreadColour X C a J Ec M) (a := o') (b := o) hx)
  refine ⟨e, he, ?_⟩
  rw [← hcol.shift_trans hC o' (g • o) (g • o'), ← hcol.shift_trans hC o' o (g • o), hex,
    hcol.shift_smul_ends hS.family.smul_step hC (hS.colour_smul hg), hS.shift_smul (hE he),
    hcol.shift_trans hC, hcol.shift_self hC]

/-- The elements whose shifts move the core inside the orbits of `E`. -/
def shiftGroup (E : Subgroup G) (hE : E ≤ J) (M : Set (Set P)) : Subgroup G where
  carrier := {g | g ∈ ⨅ c, Ec c ∧ ∀ o : V, ∀ x ∈ C a, ∃ e ∈ E,
    X.colourShift (C a) (spreadColour X C a J Ec M) o (g • o) x = e • x}
  one_mem' := ⟨one_mem _, fun o x _ => ⟨1, E.one_mem, by
    rw [one_smul, one_smul, hS.isColouring.shift_self (hS.family.convex a)]⟩⟩
  mul_mem' := by
    intro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨mul_mem hg hh, fun o x hx => ?_⟩
    obtain ⟨e, he, hex⟩ := hg' o x hx
    obtain ⟨e', he', hex'⟩ := hh' o x hx
    refine ⟨e * e', E.mul_mem he he', ?_⟩
    rw [← hS.isColouring.shift_trans (hS.family.convex a) o (g • o), hex, mul_smul g h o,
      hS.isColouring.shift_smul_ends hS.family.smul_step (hS.family.convex a) (hS.colour_smul hg),
      hS.shift_smul (hE he), hex', mul_smul]
  inv_mem' := by
    intro g ⟨hg, hg'⟩
    refine ⟨inv_mem hg, fun o x hx => ?_⟩
    obtain ⟨e, he, hex⟩ := hg' (g⁻¹ • o) _ (HalfspaceSystem.colourShift_mem
      (col := spreadColour X C a J Ec M) (a := o) (b := g⁻¹ • o) hx)
    rw [smul_inv_smul, hS.isColouring.shift_trans (hS.family.convex a),
      hS.isColouring.shift_self (hS.family.convex a)] at hex
    exact ⟨e⁻¹, E.inv_mem he, eq_inv_smul_iff.2 hex.symm⟩

variable {E : Subgroup G} {hE : E ≤ J}

/-- The shift at one base point decides membership. -/
theorem mem_shiftGroup_of_base {g : G} (hg : g ∈ ⨅ c, Ec c) (o : V)
    (h : ∀ x ∈ C a, ∃ e ∈ E,
      X.colourShift (C a) (spreadColour X C a J Ec M) o (g • o) x = e • x) :
    g ∈ hS.shiftGroup E hE M :=
  ⟨hg, fun o' _ hx => hS.exists_shift_eq hE hg o h o' hx⟩

/-- The kernel of the common subgroup is invariant under conjugation by it. -/
theorem conj_mem_shiftGroup {g d : G} (hg : g ∈ hS.shiftGroup E hE M) (hd : d ∈ ⨅ c, Ec c) :
    d⁻¹ * g * d ∈ hS.shiftGroup E hE M := by
  refine ⟨mul_mem (mul_mem (inv_mem hd) hg.1) hd, fun o x hx => ?_⟩
  obtain ⟨e, he, hex⟩ := hg.2 (d • o) x hx
  refine ⟨e, he, ?_⟩
  have h := congrFun (hS.isColouring.shift_smul_ends hS.family.smul_step (hS.family.convex a)
    (hS.colour_smul (M := M) hd) o ((d⁻¹ * g * d) • o)) x
  rw [smul_smul, show d * (d⁻¹ * g * d) = g * d by group, mul_smul, hex] at h
  exact h.symm

/-- Elements whose shifts agree modulo `E` on representatives of a subgroup normalising `E`
differ by an element of the shift group. -/
theorem inv_mul_mem_shiftGroup {s t : G} (hs : s ∈ ⨅ c, Ec c) (ht : t ∈ ⨅ c, Ec c) (o : V)
    {H : Subgroup G} (hH : H ≤ J) (hnorm : ∀ h ∈ H, ∀ e ∈ E, h * e * h⁻¹ ∈ E) {F : Set V}
    (hF : ∀ x ∈ C a, ∃ h ∈ H, h • x ∈ F)
    (h : ∀ x ∈ F, x ∈ C a → ∃ e ∈ E,
      X.colourShift (C a) (spreadColour X C a J Ec M) o (t • o) x =
        e • X.colourShift (C a) (spreadColour X C a J Ec M) o (s • o) x) :
    s⁻¹ * t ∈ hS.shiftGroup E hE M := by
  have hC := hS.family.convex a
  have hcol := hS.isColouring (M := M)
  refine hS.mem_shiftGroup_of_base (mul_mem (inv_mem hs) ht) o fun y hy => ?_
  set x := X.colourShift (C a) (spreadColour X C a J Ec M) (s • o) o y
  have hx : x ∈ C a := HalfspaceSystem.colourShift_mem hy
  obtain ⟨j, hj, hjx⟩ := hF x hx
  have hjC : j • x ∈ C a := hS.family.smul_mem_of_stabilizer (hS.le_stabilizer (hH hj)) hx
  obtain ⟨e, he, hex⟩ := h _ hjx hjC
  rw [hS.shift_smul (hH hj), hS.shift_smul (hH hj), hcol.shift_trans hC, hcol.shift_trans hC,
    hcol.shift_self hC] at hex
  refine ⟨j⁻¹ * e * j, by simpa using hnorm _ (inv_mem hj) e he, ?_⟩
  have h' := congrFun (hcol.shift_smul_ends hS.family.smul_step hC (hS.colour_smul hs)
    o ((s⁻¹ * t) • o)) y
  rw [smul_smul, mul_inv_cancel_left] at h'
  rw [← h', mul_smul, mul_smul, eq_inv_smul_iff, hex]

/-- The shift groups have finite index. -/
theorem finiteIndex_shiftGroup (hEi : E.relIndex (stabilizer G a) ≠ 0) :
    (hS.shiftGroup E hE M).FiniteIndex := by
  obtain ⟨o⟩ := hS.family.nonempty
  obtain ⟨F, hF, hFc⟩ := IsCoreFamily.exists_finite_of_relIndex hEi (hS.family.cofinite a)
  have := hF.to_subtype
  choose r hr hrF using hFc
  let f : G → F → Option F := fun g x =>
    if hx : (x : V) ∈ C a then
      some ⟨_, hrF (X.colourShift (C a) (spreadColour X C a J Ec M) o (g • o) x)
        (HalfspaceSystem.colourShift_mem hx)⟩
    else none
  have hle : hS.shiftGroup E hE M ≤ ⨅ c, Ec c := fun g hg => hg.1
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_mul_index hle]
  refine mul_ne_zero (relIndex_ne_zero_of_finite f fun s hs t ht hst => ?_)
    hS.finiteIndex.index_ne_zero
  refine hS.inv_mul_mem_shiftGroup hs ht o hE
    (fun h hh e he => E.mul_mem (E.mul_mem hh he) (E.inv_mem hh))
    (fun x hx => ⟨r x hx, hr x hx, hrF x hx⟩) fun x hx hxC => ?_
  have h := congrFun hst ⟨x, hx⟩
  simp only [f, dif_pos hxC, Option.some.injEq, Subtype.mk.injEq] at h
  have hmem : ∀ g : G, X.colourShift (C a) (spreadColour X C a J Ec M) o (g • o) x ∈ C a :=
    fun g => HalfspaceSystem.colourShift_mem hxC
  refine ⟨(r _ (hmem t))⁻¹ * r _ (hmem s), E.mul_mem (E.inv_mem (hr _ _)) (hr _ _), ?_⟩
  rw [mul_smul, eq_inv_smul_iff]
  exact h.symm

/-- The elements of the stabiliser of `b` that every translate outside the orbit of the core
sends into the kernel of the shifts. -/
noncomputable def coreBound (M : Set (Set P)) (b : α) : Subgroup G :=
  stabilizer G b ⊓ ⨅ h : G, Subgroup.comap (MulAut.conj h⁻¹).toMonoidHom
    (if ∃ u ∈ U, u • a = h⁻¹ • b then ⨅ c, Ec c else hS.shiftGroup ⊥ bot_le M)

theorem mem_coreBound {b : α} {t : G} : t ∈ hS.coreBound M b ↔ t • b = b ∧ ∀ h : G,
    h⁻¹ * t * h ∈ (if ∃ u ∈ U, u • a = h⁻¹ • b then ⨅ c, Ec c
      else hS.shiftGroup ⊥ bot_le M : Subgroup G) := by
  simp [coreBound, Subgroup.mem_iInf, mem_stabilizer_iff]

/-- The bounds translate. -/
theorem mem_coreBound_smul (g : G) (b : α) (t : G) :
    t ∈ hS.coreBound M (g • b) ↔ g⁻¹ * t * g ∈ hS.coreBound M b := by
  rw [mem_coreBound, mem_coreBound, mul_smul, mul_smul, inv_smul_eq_iff]
  refine and_congr Iff.rfl ⟨fun h k => ?_, fun h k => ?_⟩
  · have := h (g * k)
    rwa [show (g * k)⁻¹ • g • b = k⁻¹ • b by rw [mul_inv_rev, mul_smul, inv_smul_smul],
      show (g * k)⁻¹ * t * (g * k) = k⁻¹ * (g⁻¹ * t * g) * k by group] at this
  · have := h (g⁻¹ * k)
    rwa [show (g⁻¹ * k)⁻¹ • b = k⁻¹ • g • b by rw [mul_inv_rev, inv_inv, mul_smul],
      show (g⁻¹ * k)⁻¹ * (g⁻¹ * t * g) * (g⁻¹ * k) = k⁻¹ * t * k by group] at this

/-- The bounds have finite index in the stabilisers. -/
theorem relIndex_coreBound_ne_zero (hJi : J.relIndex (stabilizer G a) ≠ 0) (b : α) :
    (hS.coreBound M b).relIndex (stabilizer G b) ≠ 0 := by
  have := hS.family.nonempty
  have := hS.finiteIndex
  have := Subgroup.finite_quotient_of_finiteIndex (H := ⨅ c, Ec c)
  obtain ⟨F, hF, hFc⟩ := IsCoreFamily.exists_finite_of_relIndex hJi (hS.family.cofinite a)
  let T : Set V := ⋃ x ∈ F, {y | X.graph.dist x y ≤ (K + 2) * D}
  have hT : T.Finite :=
    hF.biUnion fun x _ => HalfspaceSystem.finite_setOf_dist_le hS.family.finite_next x _
  have := hF.to_subtype
  have := hT.to_subtype
  choose o ho using fun c : G ⧸ ⨅ c, Ec c => hS.family.core_nonempty (c.out⁻¹ • b)
  let f : G → (G ⧸ ⨅ c, Ec c) → F → Option T := fun t c x =>
    if h : X.colourShift (C a) (spreadColour X C a J Ec M) (o c)
      ((c.out⁻¹ * t * c.out) • o c) x ∈ T then some ⟨_, h⟩ else none
  set H := stabilizer G b ⊓ (⨅ c, Ec c).normalCore with hH
  have h1 : (hS.coreBound M b).relIndex H ≠ 0 := relIndex_ne_zero_of_finite f fun s hs t ht hst => by
    refine (hS.mem_coreBound).2
      ⟨mem_stabilizer_iff.1 (mul_mem (inv_mem hs.1) ht.1), fun h => ?_⟩
    have core : ∀ {x : G}, x ∈ H → ∀ h : G, h⁻¹ * x * h ∈ ⨅ c, Ec c := fun hx h =>
      Subgroup.normalCore_le _ (by
        simpa using (Subgroup.normalCore_normal _).conj_mem _ hx.2 h⁻¹)
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (⨅ c, Ec c) h
    set c : G := (QuotientGroup.mk h : G ⧸ ⨅ c, Ec c).out
    split_ifs with hb
    · exact core (mul_mem (inv_mem hs) ht) h
    have hbc : ¬∃ u ∈ U, u • a = c⁻¹ • b := by
      rintro ⟨u, hu, hua⟩
      refine hb ⟨(l : G) * u, mul_mem ((iInf_le Ec ∅).trans (hS.colour_le ∅) l.2) hu, ?_⟩
      rw [mul_smul, hua, hl, mul_inv_rev, mul_smul, smul_inv_smul]
    have key : (c⁻¹ * s * c)⁻¹ * (c⁻¹ * t * c) ∈ hS.shiftGroup ⊥ bot_le M := by
      refine hS.inv_mul_mem_shiftGroup (core hs c) (core ht c) (o (QuotientGroup.mk h)) le_rfl
        (fun _ _ e he => by simp [Subgroup.mem_bot.1 he]) hFc fun x hx hxC => ⟨1, one_mem _, ?_⟩
      have hfix : ∀ {g : G}, g ∈ H → (c⁻¹ * g * c) • o (QuotientGroup.mk h) ∈ C (c⁻¹ • b) :=
        fun hg => hS.family.smul_mem_of_stabilizer (mem_stabilizer_iff.2 (by
          rw [mul_smul, mul_smul, smul_inv_smul, mem_stabilizer_iff.1 hg.1])) (ho _)
      have hmem : ∀ {g : G}, g ∈ H → X.colourShift (C a) (spreadColour X C a J Ec M)
          (o (QuotientGroup.mk h)) ((c⁻¹ * g * c) • o (QuotientGroup.mk h)) x ∈ T := fun hg =>
        Set.mem_iUnion₂.2 ⟨x, hx, hS.dist_shift_le hbc (ho _) (hfix hg) hxC⟩
      have h := congrFun (congrFun hst (QuotientGroup.mk h)) ⟨x, hx⟩
      simp only [f, c, dif_pos (hmem hs), dif_pos (hmem ht), Option.some.injEq,
        Subtype.mk.injEq] at h
      rw [one_smul, h]
    rw [show (c⁻¹ * s * c)⁻¹ * (c⁻¹ * t * c) = c⁻¹ * (s⁻¹ * t) * c by group] at key
    have := hS.conj_mem_shiftGroup key (inv_mem l.2)
    rw [inv_inv, hl] at this
    simpa [mul_assoc] using this
  have h2 : H.relIndex (stabilizer G b) ≠ 0 := by
    rw [hH, Subgroup.inf_relIndex_left]
    exact fun h0 => (inferInstance : (⨅ c, Ec c).normalCore.FiniteIndex).index_ne_zero
      (Subgroup.index_eq_zero_of_relIndex_eq_zero h0)
  exact Subgroup.relIndex_ne_zero_trans h1 h2

end Spread

end CubeComplex.ExactCover
