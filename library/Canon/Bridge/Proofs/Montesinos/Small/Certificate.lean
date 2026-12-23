/-
Certificates that evaluate the dihedral shadow sums of an explicit code.
-/
import Canon.Bridge.Proofs.Montesinos.BaseChange
import Canon.Bridge.Proofs.Montesinos.Invariance
import Canon.Bridge.Proofs.Montesinos.Small.Dihedral

/-!
# Dihedral shadow sums of explicit codes

A shadow sum does not depend on the base point, so it is invariant under conjugation of the
colours.  A table of linear forms with a derivation for each slot shows that, up to conjugation,
every dihedral colouring of a code is a multiple of the table; a table of regions evaluates the
sums.  Two codes with tables are not Reidemeister equivalent when a value of the first table is
no value of the second.

## Main definitions

* `Montesinos.Dihedral.Certificate`, `Montesinos.Dihedral.tableValue`

## Main results

* `Canon.ShadowCocycle.value_withBase`
* `Montesinos.Dihedral.not_reidemeisterEquiv`
-/

namespace Canon.ShadowCocycle

open UnorientedDiagram

variable {G Y A : Type*} [Group G] [MulAction G Y] [AddCommGroup A] {M : InvolutionClass G}
  {D : UnorientedDiagram} (Φ : ShadowCocycle M Y A)

/-- A shadow sum does not depend on the base point. -/
theorem value_withBase (C : D.Colouring M) {R : Fin D.numCrossings × Fin 4 → G} (hR : C.IsRegion R)
    (y : Y) : (Φ.withBase y).value C = Φ.value C := by
  rw [(Φ.withBase y).value_eq C hR Φ.base, Φ.value_eq C hR Φ.base, ← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun j _ =>
    Φ.weight_change C hR Φ.base Φ.base Φ.base y j).trans ?_
  rw [← Fintype.sum_prod_type (f := fun x => Φ.shiftTerm Φ.base Φ.base Φ.base y (R x)
    (R x * (R (D.prevSlot x))⁻¹) - Φ.shiftTerm Φ.base Φ.base Φ.base y (R (D.prevSlot x))
      (R x * (R (D.prevSlot x))⁻¹))]
  refine Finset.sum_involution (fun x _ => D.edge x) (fun x _ => ?_) (fun x _ _ => D.edge_ne x)
    (fun x _ => Finset.mem_univ _) fun x _ => D.edge_edge x
  have e := hR.2 (D.edge x)
  rw [D.edge_edge] at e
  rw [hR.meridian_edge C x, hR.2 x, ← e]
  abel

end Canon.ShadowCocycle

namespace Montesinos.Dihedral

open DihedralGroup (r sr)
open Canon (UnorientedDiagram ShadowCocycle)

attribute [local instance] mulAction

variable {n : ℕ} {D D' : UnorientedDiagram}

/-- The number of a slot. -/
def slotCode (x : Fin D.numCrossings × Fin 4) : ℕ :=
  4 * x.1 + x.2

theorem slotCode_injective : Function.Injective (slotCode (D := D)) := by
  rintro ⟨i, s⟩ ⟨i', s'⟩ h
  simp only [slotCode] at h
  have := s.2
  have := s'.2
  exact Prod.ext (Fin.ext (show i.1 = i'.1 by omega)) (Fin.ext (show s.1 = s'.1 by omega))

/-- The entry of a table at a slot. -/
def entry {α : Type} [Inhabited α] (t : List α) (x : Fin D.numCrossings × Fin 4) : α :=
  t.getD (slotCode x) default

/-- The tables of a code: colours, the region colours with their parities, and derivations of the
colours from that of the slot `root`, by an edge (`0`), an upper strand (`1`), a lower strand
(`2`) or an upper strand from the two lower ones (`3`). -/
structure Table (n : ℕ) where
  /-- The colour at each slot for the parameter `1`. -/
  colour : List (ZMod n)
  /-- The colour of the region after each slot. -/
  region : List (ZMod n)
  /-- The parity of the region after each slot. -/
  odd : List Bool
  /-- A slot with colour `0`. -/
  root : ℕ
  /-- A slot with colour `1`. -/
  seed : ℕ
  /-- The derivations, in order. -/
  steps : List (ℕ × ℕ)

/-- One derivation from the known slots. -/
def Justified (D : UnorientedDiagram) (T : Table n) (known : List ℕ)
    (x : Fin D.numCrossings × Fin 4) : ℕ → Prop
  | 0 => slotCode (D.edge x) ∈ known ∧ entry T.colour x = entry T.colour (D.edge x)
  | 1 => (x.2 = 1 ∨ x.2 = 3) ∧ slotCode (D := D) (x.1, x.2 + 2) ∈ known ∧
      entry T.colour x = entry T.colour (x.1, x.2 + 2)
  | 2 => (x.2 = 0 ∨ x.2 = 2) ∧ slotCode (D := D) (x.1, x.2 + 2) ∈ known ∧
      slotCode (D := D) (x.1, 1) ∈ known ∧
      entry T.colour x = 2 * entry T.colour (x.1, 1) - entry T.colour (x.1, x.2 + 2)
  | _ => (x.2 = 1 ∨ x.2 = 3) ∧ slotCode (D := D) (x.1, 0) ∈ known ∧
      slotCode (D := D) (x.1, 2) ∈ known ∧
      2 * entry T.colour x = entry T.colour (D := D) (x.1, 0) + entry T.colour (D := D) (x.1, 2)

instance (D : UnorientedDiagram) (T : Table n) (known : List ℕ)
    (x : Fin D.numCrossings × Fin 4) : ∀ k, Decidable (Justified D T known x k)
  | 0 => inferInstanceAs (Decidable (_ ∧ _))
  | 1 => inferInstanceAs (Decidable (_ ∧ _))
  | 2 => inferInstanceAs (Decidable (_ ∧ _))
  | _ + 3 => inferInstanceAs (Decidable (_ ∧ _))

/-- The derivations reach every slot. -/
def derives (D : UnorientedDiagram) (T : Table n) : List (ℕ × ℕ) → List ℕ → Bool
  | [], known => decide (∀ x : Fin D.numCrossings × Fin 4, slotCode x ∈ known)
  | (i, k) :: rest, known =>
    (if h : i / 4 < D.numCrossings then
      decide (Justified D T known (⟨i / 4, h⟩, ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩) k)
    else false) && derives D T rest (i :: known)

/-- A table is a certificate for the code: every colour follows from the two seeds, the colours
satisfy the rules and the regions are those of the colours. -/
structure Certificate (D : UnorientedDiagram) (T : Table n) : Prop where
  derives_eq : derives D T T.steps [T.root, T.seed] = true
  seeds : ∀ x : Fin D.numCrossings × Fin 4,
    (slotCode x = T.root → entry T.colour x = 0) ∧ (slotCode x = T.seed → entry T.colour x = 1)
  exists_seeds : (∃ x : Fin D.numCrossings × Fin 4, slotCode x = T.root) ∧
    ∃ x : Fin D.numCrossings × Fin 4, slotCode x = T.seed
  colour_edge : ∀ x : Fin D.numCrossings × Fin 4, entry T.colour (D.edge x) = entry T.colour x
  colour_over : ∀ j : Fin D.numCrossings,
    entry T.colour (D := D) (j, 1) = entry T.colour (D := D) (j, 3)
  colour_under : ∀ j : Fin D.numCrossings, entry T.colour (D := D) (j, 2) =
    2 * entry T.colour (D := D) (j, 1) - entry T.colour (D := D) (j, 0)
  region_turn : ∀ x : Fin D.numCrossings × Fin 4,
    entry T.region x = entry T.colour x - entry T.region (D.prevSlot x) ∧
      entry T.odd x = !entry T.odd (D.prevSlot x)
  region_edge : ∀ x : Fin D.numCrossings × Fin 4,
    entry T.region (D.edge x) = entry T.region (D.prevSlot x) ∧
      entry T.odd (D.edge x) = entry T.odd (D.prevSlot x)

/-- The group element of a region. -/
def regionElement (i : ZMod n) : Bool → DihedralGroup n
  | true => sr i
  | false => r i

/-- The regions of the multiple `a` of a table. -/
def regions (D : UnorientedDiagram) (T : Table n) (a : ZMod n)
    (x : Fin D.numCrossings × Fin 4) : DihedralGroup n :=
  regionElement (a * entry T.region x) (entry T.odd x)

variable [NeZero n]

/-- The shadow sum of the multiple `a` of a table. -/
def tableValue (hn : Odd n) (D : UnorientedDiagram) (T : Table n) (a : ZMod n) : ZMod n :=
  ∑ j : Fin D.numCrossings, (shadow hn).weight 0 fun s => regions D T a (j, s)

omit [NeZero n] in
/-- The regions of a multiple of a table are regions of every colouring with those colours. -/
theorem Certificate.isRegion {T : Table n} (h : Certificate D T) {a : ZMod n}
    {C : D.Colouring (reflections n)} (hC : ∀ x, C.slot x = sr (a * entry T.colour x)) :
    C.IsRegion (regions D T a) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2⟩ := h.region_turn x
    rw [hC, regions, regions, h1, h2, mul_sub]
    cases entry T.odd (D.prevSlot x)
    · simp only [Bool.not_false, regionElement, DihedralGroup.r_mul_sr]
    · simp only [Bool.not_true, regionElement, DihedralGroup.sr_mul_sr]
  · rw [regions, regions, (h.region_edge x).1, (h.region_edge x).2]

omit [NeZero n] in
/-- The lower colour after an upper one. -/
theorem sr_mul_sr_mul_sr (i j : ZMod n) : sr j * sr i * sr j = sr (2 * j - i) := by
  rw [DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr, two_mul]
  congr 1
  ring

/-- The multiple `a` of a table as a colouring. -/
def Certificate.colouring {T : Table n} (h : Certificate D T) (a : ZMod n) :
    D.Colouring (reflections n) where
  slot x := sr (a * entry T.colour x)
  circle _ := sr 0
  slot_mem _ := ⟨_, rfl⟩
  circle_mem _ := ⟨_, rfl⟩
  slot_edge x := by rw [h.colour_edge]
  slot_over j := by rw [h.colour_over]
  slot_under j := by rw [h.colour_under, sr_mul_sr_mul_sr]; congr 1; ring

/-- A shadow sum of a colouring with the colours of a multiple of the table. -/
theorem Certificate.value_eq (hn : Odd n) {T : Table n} (h : Certificate D T) {a : ZMod n}
    {C : D.Colouring (reflections n)} (hC : ∀ x, C.slot x = sr (a * entry T.colour x)) :
    (shadow hn).value C = tableValue hn D T a :=
  (shadow hn).value_eq C (h.isRegion hC) 0

omit [NeZero n] in
/-- The derivations determine the colours. -/
theorem eq_mul_of_derives (hn : Odd n) {T : Table n} {c : Fin D.numCrossings × Fin 4 → ZMod n}
    {a : ZMod n}
    (he : ∀ x, c (D.edge x) = c x) (ho : ∀ j, c (j, 1) = c (j, 3))
    (hu : ∀ j, c (j, 2) = 2 * c (j, 1) - c (j, 0)) :
    ∀ (steps : List (ℕ × ℕ)) (known : List ℕ),
      (∀ x, slotCode x ∈ known → c x = a * entry T.colour x) →
      derives D T steps known = true → ∀ x, c x = a * entry T.colour x := by
  intro steps
  induction steps with
  | nil =>
    intro known hk hd x
    rw [derives, decide_eq_true_eq] at hd
    exact hk x (hd x)
  | cons st rest ih =>
    obtain ⟨i, k⟩ := st
    intro known hk hd
    rw [derives, Bool.and_eq_true] at hd
    obtain ⟨h₁, h₂⟩ := hd
    refine ih (i :: known) (fun x hx => ?_) h₂
    rcases List.mem_cons.1 hx with hx | hx
    swap
    · exact hk x hx
    split_ifs at h₁ with hlt
    obtain ⟨j, s⟩ := x
    have hjs : (⟨i / 4, hlt⟩, ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩) = ((j, s) : _ × Fin 4) := by
      simp only [slotCode] at hx
      have := s.2
      exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
    rw [decide_eq_true_eq, hjs] at h₁
    match k, h₁ with
    | 0, ⟨h1, h2⟩ => rw [h2, ← he, hk _ h1]
    | 1, ⟨hs, h1, h2⟩ =>
      rw [h2, ← hk _ h1]
      rcases hs with rfl | rfl
      exacts [ho j, (ho j).symm]
    | 2, ⟨hs, h1, h1', h2⟩ =>
      rw [h2, mul_sub, ← hk _ h1, mul_left_comm, ← hk _ h1']
      rcases hs with rfl | rfl
      · show c (j, 0) = 2 * c (j, 1) - c (j, 2)
        rw [hu]; ring
      · exact hu j
    | _ + 3, ⟨hs, h1, h1', h2⟩ =>
      have e1 : c (j, 1) = a * entry T.colour (j, s) := by
        have e2 := two_mul_half hn
        linear_combination -(((n + 1) / 2 : ℕ) : ZMod n) * hu j +
          (((n + 1) / 2 : ℕ) : ZMod n) * (hk _ h1) +
          (((n + 1) / 2 : ℕ) : ZMod n) * (hk _ h1') -
          (a * (((n + 1) / 2 : ℕ) : ZMod n)) * h2 - (c (j, 1) - a * entry T.colour (j, s)) * e2
      rcases hs with rfl | rfl
      · exact e1
      · exact (ho j).symm.trans e1

/-- Every colouring has, up to conjugation, the colours of a multiple of the table, with the same
shadow sum. -/
theorem Certificate.exists_value_eq (hn : Odd n) {T : Table n} (h : Certificate D T)
    (C : D.Colouring (reflections n)) :
    ∃ a, (shadow hn).value C = tableValue hn D T a := by
  obtain ⟨x₀, hx₀⟩ := h.exists_seeds.1
  obtain ⟨x₁, hx₁⟩ := h.exists_seeds.2
  choose c hc using fun x => C.slot_mem x
  set g : DihedralGroup n := r (c x₀ * (((n + 1) / 2 : ℕ) : ZMod n))
  have hg : ∀ m ∈ (reflections n).carrier, MulAut.conj g m ∈ (reflections n).carrier :=
    fun m hm => (reflections n).conj_mem m hm g
  set C' := C.map (N := reflections n) (MulAut.conj g).toMonoidHom hg with hC'
  set d : Fin D.numCrossings × Fin 4 → ZMod n := fun x => c x - c x₀
  have hslot : ∀ x, C'.slot x = sr (d x) := fun x => by
    show g * C.slot x * g⁻¹ = _
    rw [← hc x, DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r]
    congr 1
    linear_combination (-c x₀) * two_mul_half hn
  have inj : ∀ {i j : ZMod n}, (sr i : DihedralGroup n) = sr j → i = j := fun h => by
    injection h
  have hd : ∀ x, d x = d x₁ * entry T.colour x := by
    refine eq_mul_of_derives hn (fun x => inj ?_) (fun j => inj ?_) (fun j => inj ?_) T.steps
      [T.root, T.seed] (fun x hx => ?_) h.derives_eq
    · rw [← hslot, ← hslot, C'.slot_edge]
    · rw [← hslot, ← hslot, C'.slot_over]
    · rw [← sr_mul_sr_mul_sr, ← hslot, ← hslot, ← hslot, C'.slot_under]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · have : x = x₀ := slotCode_injective (hx.trans hx₀.symm)
        rw [this, (h.seeds x₀).1 hx₀, mul_zero]
        exact sub_self _
      · have : x = x₁ := slotCode_injective (hx.trans hx₁.symm)
        rw [this, (h.seeds x₁).2 hx₁, mul_one]
  have hC' : ∀ x, C'.slot x = sr (d x₁ * entry T.colour x) := fun x => by rw [hslot, ← hd]
  obtain ⟨R, hR⟩ : ∃ R, C.IsRegion R := by
    have hR' := h.isRegion hC'
    refine ⟨fun x => g⁻¹ * regions D T (d x₁) x * g, fun x => ?_, fun x => ?_⟩
    · have e : C.slot x = g⁻¹ * C'.slot x * g := by
        show _ = g⁻¹ * (g * C.slot x * g⁻¹) * g
        group
      show g⁻¹ * regions D T (d x₁) x * g = _
      rw [e, hR'.1 x]
      group
    · show g⁻¹ * _ * g = g⁻¹ * _ * g
      rw [hR'.2 x]
  have hval : (shadow hn).value C' = (shadow hn).value C := by
    rw [(shadow hn).value_eq C' (hR.map C (MulAut.conj g).toMonoidHom hg) (g • (shadow hn).base),
      ← ShadowCocycle.value_withBase (shadow hn) C hR (g⁻¹ • (shadow hn).base),
      ((shadow hn).withBase _).value_eq C hR (shadow hn).base]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm : ∀ u v, g * u * g⁻¹ * (g * v * g⁻¹)⁻¹ = g * (u * v⁻¹) * g⁻¹ := fun u v => by group
    have key : ∀ ρ u o : DihedralGroup n,
        u ∈ (reflections n).carrier → o ∈ (reflections n).carrier →
        (shadow hn).corner (g • (shadow hn).base) (g * ρ * g⁻¹) (g * u * g⁻¹) (g * o * g⁻¹) =
          ((shadow hn).withBase (g⁻¹ • (shadow hn).base)).corner (shadow hn).base ρ u o := by
      intro ρ u o hu ho
      show (shadow hn).cochain _ _ _ _ = (shadow hn).cochain _ _ _ _
      rw [(shadow hn).axisPoint_conj u hu, (shadow hn).axisPoint_conj o ho, mul_smul, mul_smul,
        (shadow hn).invariant]
      rfl
    have hu : R (j, 0) * (R (j, 3))⁻¹ ∈ (reflections n).carrier := (hR.meridian C (j, 0)).2
    have ho : R (j, 3) * (R (j, 2))⁻¹ ∈ (reflections n).carrier := (hR.meridian C (j, 3)).2
    have ho' : R (j, 1) * (R (j, 0))⁻¹ ∈ (reflections n).carrier := (hR.meridian C (j, 1)).2
    simp only [ShadowCocycle.weight, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, hm]
    rw [key _ _ _ hu ho, key _ _ _ hu ho, key _ _ _ hu ho', key _ _ _ hu ho']
  exact ⟨d x₁, hval.symm.trans (h.value_eq hn hC')⟩

/-- **Codes told apart by a shadow sum**: when a value of the first table is no value of the
second, the codes are not Reidemeister equivalent. -/
theorem not_reidemeisterEquiv (hn : Odd n) {T T' : Table n} (h : Certificate D T)
    (h' : Certificate D' T') (a : ZMod n)
    (hne : ∀ b, tableValue hn D' T' b ≠ tableValue hn D T a) : ¬ D.ReidemeisterEquiv D' := by
  intro he
  obtain ⟨τ⟩ := he.nonempty_colouringTransfer
  obtain ⟨b, hb⟩ := h'.exists_value_eq hn
    (τ.equiv (reflections n) (h.colouring a))
  rw [τ.value_equiv, h.value_eq hn fun x => rfl] at hb
  exact hne b hb.symm

end Montesinos.Dihedral
