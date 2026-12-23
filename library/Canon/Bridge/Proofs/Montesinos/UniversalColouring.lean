/-
The universal colouring of a closed row of rational tangles and its orbifold group.
-/
import Canon.Bridge.Proofs.Montesinos.Invariance
import Canon.Bridge.Proofs.Montesinos.TangleMontesinos
import Mathlib.GroupTheory.PresentedGroup

/-!
# The universal colouring of a closed row

A row of rational tangles with values `pⱼ/qⱼ` whose numerator is closed has a group on tops `tⱼ`,
one for each cut, and a twist `h`, with `tⱼ² = (tⱼh)² = 1` and `(tⱼtⱼ₊₁)^qⱼ = h^pⱼ` cyclically.
The colours `tⱼ`, `tⱼh` at the cuts extend to a colouring by odd involutions through which every
colouring of the closed row factors, and which generates the group.  So Reidemeister equivalent
closed rows have isomorphic groups, compatibly with the parities and with all shadow sums.

## Main definitions

* `Diagram.RowGroup`, `Diagram.RowGroup.parity`, `Diagram.RowGroup.oddInvolutions`
* `Diagram.IsUniversalRowColouring`

## Main results

* `Diagram.RowGroup.exists_hom`, `Diagram.RowGroup.hom_ext`
* `Diagram.exists_universalRowColouring`
* `Diagram.exists_rowGroup_equiv`
* `Diagram.exists_row_montesinosOfRat`
-/

noncomputable section

namespace Diagram

open Sum (inl inr)
open Canon (InvolutionClass ShadowCocycle)
open Canon.UnorientedDiagram (Colouring)

/-- The letters: a top for each cut of a closed row and the twist. -/
abbrev RowLetter (c : List (ℤ × ℤ)) : Type := Option (Fin c.length)

/-- The next cut, cyclically. -/
def rowSucc (c : List (ℤ × ℤ)) (j : Fin c.length) : Fin c.length :=
  ⟨(j + 1) % c.length, Nat.mod_lt _ j.pos⟩

/-- The relations `tⱼ²`, `(tⱼh)²` and `(tⱼtⱼ₊₁)^qⱼ h^(-pⱼ)`. -/
def rowRelations (c : List (ℤ × ℤ)) : Set (FreeGroup (RowLetter c)) :=
  {w | ∃ j : Fin c.length,
    w = FreeGroup.of (some j) * FreeGroup.of (some j) ∨
    w = (FreeGroup.of (some j) * FreeGroup.of none) * (FreeGroup.of (some j) * FreeGroup.of none) ∨
    w = (FreeGroup.of (some j) * FreeGroup.of (some (rowSucc c j))) ^ c[j].2 *
      (FreeGroup.of none ^ c[j].1)⁻¹}

/-- The group of a closed row of tangles with the values `c`. -/
abbrev RowGroup (c : List (ℤ × ℤ)) : Type := PresentedGroup (rowRelations c)

namespace RowGroup

variable {c : List (ℤ × ℤ)} {G : Type} [Group G]

/-- The top at a cut. -/
def top (j : Fin c.length) : RowGroup c := PresentedGroup.of (some j)

/-- The twist. -/
def twist (c : List (ℤ × ℤ)) : RowGroup c := PresentedGroup.of none

theorem top_mul_self (j : Fin c.length) : top j * top j = 1 :=
  PresentedGroup.one_of_mem (rels := rowRelations c) ⟨j, .inl rfl⟩

theorem top_mul_twist_mul_self (j : Fin c.length) :
    (top j * twist c) * (top j * twist c) = 1 :=
  PresentedGroup.one_of_mem (rels := rowRelations c) ⟨j, .inr (.inl rfl)⟩

theorem top_mul_top_zpow (j : Fin c.length) :
    (top j * top (rowSucc c j)) ^ c[j].2 = twist c ^ c[j].1 := by
  have h := PresentedGroup.one_of_mem (rels := rowRelations c)
    (x := (FreeGroup.of (some j) * FreeGroup.of (some (rowSucc c j))) ^ c[j].2 *
      (FreeGroup.of none ^ c[j].1)⁻¹) ⟨j, .inr (.inr rfl)⟩
  rw [map_mul, map_inv, map_zpow, map_zpow, map_mul, mul_inv_eq_one] at h
  exact h

/-- Elements that satisfy the relations give a homomorphism. -/
theorem exists_hom (t : Fin c.length → G) (h : G) (h₁ : ∀ j, t j * t j = 1)
    (h₂ : ∀ j, (t j * h) * (t j * h) = 1)
    (h₃ : ∀ j, (t j * t (rowSucc c j)) ^ c[j].2 = h ^ c[j].1) :
    ∃ f : RowGroup c →* G, (∀ j, f (top j) = t j) ∧ f (twist c) = h := by
  have H : ∀ r ∈ rowRelations c, FreeGroup.lift (fun o => o.elim h t) r = 1 := by
    rintro r ⟨j, rfl | rfl | rfl⟩
    · simp [h₁]
    · simp [h₂]
    · simpa [mul_inv_eq_one] using h₃ j
  exact ⟨PresentedGroup.toGroup H, fun j => PresentedGroup.toGroup.of H,
    PresentedGroup.toGroup.of H⟩

/-- Two homomorphisms that agree on the tops and the twist are equal. -/
theorem hom_ext {f g : RowGroup c →* G} (ht : ∀ j, f (top j) = g (top j))
    (hh : f (twist c) = g (twist c)) : f = g :=
  PresentedGroup.ext fun o => match o with
    | none => hh
    | some j => ht j

/-- The tops and the twist generate. -/
theorem eq_top_of_mem {K : Subgroup (RowGroup c)} (ht : ∀ j, top j ∈ K) (hh : twist c ∈ K) :
    K = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of (rowRelations c), Subgroup.closure_le]
  rintro _ ⟨_ | j, rfl⟩
  exacts [hh, ht j]

private theorem exists_parity (c : List (ℤ × ℤ)) :
    ∃ f : RowGroup c →* Multiplicative (ZMod 2),
      (∀ j, f (top j) = Multiplicative.ofAdd 1) ∧ f (twist c) = 1 :=
  exists_hom _ _ (fun _ => by decide) (fun _ => by decide) fun j => by
    rw [show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by decide, one_zpow,
      one_zpow]

/-- The parity: tops are odd and the twist is even. -/
def parity (c : List (ℤ × ℤ)) : RowGroup c →* Multiplicative (ZMod 2) := (exists_parity c).choose

theorem parity_top (j : Fin c.length) : parity c (top j) = Multiplicative.ofAdd 1 :=
  (exists_parity c).choose_spec.1 j

theorem parity_twist : parity c (twist c) = 1 := (exists_parity c).choose_spec.2

/-- The odd involutions. -/
def oddInvolutions (c : List (ℤ × ℤ)) : InvolutionClass (RowGroup c) where
  carrier := {x | x * x = 1 ∧ parity c x = Multiplicative.ofAdd 1}
  mul_self _ hx := hx.1
  ne_one x hx h := by
    have h' := hx.2
    rw [h, map_one] at h'
    exact absurd h' (by decide)
  conj_mem x hx g := ⟨by
      calc g * x * g⁻¹ * (g * x * g⁻¹) = g * (x * x) * g⁻¹ := by group
        _ = 1 := by rw [hx.1, mul_one, mul_inv_cancel],
    by rw [map_mul, map_mul, map_inv, hx.2, mul_comm (parity c g), mul_inv_cancel_right]⟩

theorem top_mem (j : Fin c.length) : top j ∈ (oddInvolutions c).carrier :=
  ⟨top_mul_self j, parity_top j⟩

theorem top_mul_twist_mem (j : Fin c.length) : top j * twist c ∈ (oddInvolutions c).carrier :=
  ⟨top_mul_twist_mul_self j, by rw [map_mul, parity_top, parity_twist, mul_one]⟩

/-- The colours at a cut. -/
def cutPair (hc : 0 < c.length) (j : ℕ) : RowGroup c × RowGroup c :=
  (top ⟨j % c.length, Nat.mod_lt _ hc⟩, top ⟨j % c.length, Nat.mod_lt _ hc⟩ * twist c)

theorem cutPair_mem (hc : 0 < c.length) (j : ℕ) :
    (cutPair hc j).1 ∈ (oddInvolutions c).carrier ∧ (cutPair hc j).2 ∈ (oddInvolutions c).carrier :=
  ⟨top_mem _, top_mul_twist_mem _⟩

theorem cutPair_length (hc : 0 < c.length) : cutPair hc c.length = cutPair hc 0 := by
  simp [cutPair]

end RowGroup

open RowGroup

/-- The values of the continued fractions of a row, up to a common sign of numerator and
denominator. -/
def IsRowValues (l : List (List ℤ)) (c : List (ℤ × ℤ)) : Prop :=
  List.Forall₂ (fun x v => fraction x = v ∨ fraction x = -v) l c

/-- A colouring of a closed row by odd involutions of its group: the colours at the cuts are the
tops and their products with the twist, the colours generate, and every colouring factors
through it. -/
structure IsUniversalRowColouring (l : List (List ℤ)) {c : List (ℤ × ℤ)} (hc : 0 < c.length)
    (C₀ : (closedRow l).toUnoriented.Colouring (oddInvolutions c)) : Prop where
  /-- Pushed along any homomorphism that carries odd involutions into involutions of a set, it
  comes from colourings of the tangles with the images of the pairs at the cuts. -/
  rowData : ∀ {G : Type} [Group G] {M : InvolutionClass G} (f : RowGroup c →* G)
    (hf : ∀ x ∈ (oddInvolutions c).carrier, f x ∈ M.carrier),
    ∃ cs, IsRowData M l (fun j => (f (cutPair hc j).1, f (cutPair hc j).2)) cs ∧
      ∀ j d, (C₀.map (N := M) f hf).slot ((closedRow l).slotMap.symm (rowDart l j d)) =
        cs j (inl d)
  closure_colours : Subgroup.closure C₀.colours = ⊤
  numFreeCircles_eq : (closedRow l).toUnoriented.numFreeCircles = 0
  universal : ∀ {G : Type} [Group G] {M : InvolutionClass G}
    (C : (closedRow l).toUnoriented.Colouring M), ∃ f : RowGroup c →* G,
      (∀ j, f (top j) ∈ M.carrier ∧ f (top j * twist c) ∈ M.carrier) ∧
        ∀ x, C.slot x = f (C₀.slot x)

/-- The relation of a tangle does not see the common sign. -/
private theorem zpow_eq_zpow_iff_of_sign {G : Type*} [Group G] {a b : G} {u v : ℤ × ℤ}
    (h : u = v ∨ u = -v) : a ^ u.2 = b ^ u.1 ↔ a ^ v.2 = b ^ v.1 := by
  rcases h with rfl | rfl
  · rfl
  · simp only [Prod.fst_neg, Prod.snd_neg, zpow_neg, inv_inj]

/-- A closed row whose values are finite and whose first value is not zero has a universal
colouring. -/
theorem exists_universalRowColouring {l : List (List ℤ)} {c : List (ℤ × ℤ)}
    (hv : IsRowValues l c) (hc : 0 < c.length) (hfirst : ∀ h : 0 < l.length, (fraction l[0]).1 ≠ 0)
    (hfin : ∀ x ∈ l, (fraction x).2 ≠ 0) :
    ∃ C₀, IsUniversalRowColouring l hc C₀ := by
  have hlen : l.length = c.length := hv.length_eq
  have hsign : ∀ j : Fin l.length, fraction l[j] = c[(Fin.cast hlen j)] ∨
      fraction l[j] = -c[(Fin.cast hlen j)] := fun j =>
    List.Forall₂.get hv j.2 (hlen ▸ j.2)
  obtain ⟨a, l', rfl⟩ : ∃ a l', l = a :: l' := by
    cases l with
    | nil => simp at hlen; omega
    | cons a l' => exact ⟨a, l', rfl⟩
  set l := a :: l'
  have hloops : (closedRow l).toUnoriented.numFreeCircles = 0 :=
    loops_closedRow (hfirst (Nat.succ_pos _)) hfin
  let P := cutPair (c := c) hc
  let next : Fin l.length → Fin c.length := fun j => rowSucc c (Fin.cast hlen j)
  have hP : ∀ j : Fin l.length, P j = (top (Fin.cast hlen j), top (Fin.cast hlen j) * twist c) ∧
      P (j + 1) = (top (next j), top (next j) * twist c) := fun j => by
    have hj : (⟨(j : ℕ) % c.length, Nat.mod_lt _ hc⟩ : Fin c.length) = Fin.cast hlen j :=
      Fin.ext (Nat.mod_eq_of_lt (hlen ▸ j.2))
    exact ⟨by simp only [P, cutPair, hj], rfl⟩
  choose N hN using fun j : Fin l.length => exists_isPattern_rationalTangle l[j]
  -- colourings of the tangles
  have hex : ∀ j : Fin l.length, ∃ cj : (rationalTangle l[j]).Dart → RowGroup c,
      IsTangleColouring (oddInvolutions c) (rationalTangle l[j]) cj ∧
      cj (inr endNW) = (P j).1 ∧ cj (inr endSW) = (P j).2 ∧
      cj (inr endNE) = (P (j + 1)).1 ∧ cj (inr endSE) = (P (j + 1)).2 := fun j => by
    obtain ⟨h₁, h₂⟩ := hP j
    refine IsPattern.exists_colouring (p := (fraction l[j]).1) (q := (fraction l[j]).2) (hN j)
      (cutPair_mem hc j).1 (cutPair_mem hc j).2 (cutPair_mem hc _).1 (cutPair_mem hc _).2 ?_ ?_
    · rw [h₁, h₂, ← mul_assoc, ← mul_assoc, top_mul_self, top_mul_self]
    · rw [h₁, h₂, ← mul_assoc, top_mul_self, one_mul]
      exact (zpow_eq_zpow_iff_of_sign (hsign j)).2 (top_mul_top_zpow _)
  choose cs hcs hNW hSW hNE hSE using hex
  have hd : IsRowData (oddInvolutions c) l P cs :=
    ⟨fun j _ => cutPair_mem hc j, hcs, fun j => ⟨hNW j, hSW j⟩, fun j => ⟨hNE j, hSE j⟩⟩
  obtain ⟨cT, hcT, hdart, f₁, f₂, f₃, f₄⟩ := hd.exists_colouring
  have hwrap : P l.length = P 0 := by rw [hlen]; exact cutPair_length hc
  obtain ⟨C₀, hC₀⟩ := hcT.exists_colouring_numerator
    (by rw [f₁, f₃, hwrap]) (by rw [f₂, f₄, hwrap])
  have hslot : ∀ j d, C₀.slot ((closedRow l).slotMap.symm (rowDart l j d)) = cs j (inl d) :=
    fun j d => (hC₀ _).trans (hdart j d)
  refine ⟨C₀, ⟨fun {G} _ {M} f hf => ?_, ?_, hloops, fun {G} _ {M} C => ?_⟩⟩
  · refine ⟨fun j => f ∘ cs j, ⟨fun j _ => ⟨hf _ (cutPair_mem hc j).1, hf _ (cutPair_mem hc j).2⟩,
      fun j => ⟨fun x => hf _ ((hcs j).mem x), fun x => congrArg f ((hcs j).edge x), fun k => ?_⟩,
      fun j => ⟨congrArg f (hNW j), congrArg f (hSW j)⟩,
      fun j => ⟨congrArg f (hNE j), congrArg f (hSE j)⟩⟩, fun j d => congrArg f (hslot j d)⟩
    obtain ⟨h₁, h₂⟩ := (hcs j).crossing k
    exact ⟨congrArg f h₁, by simpa using congrArg f h₂⟩
  · -- the colours generate
    set K := Subgroup.closure C₀.colours
    have hz : ∀ z, cT (inl z) ∈ K := fun z => hC₀ z ▸
      Subgroup.subset_closure (Or.inl (Set.mem_range_self _))
    have hend : ∀ (j : Fin l.length) (z : Fin 2 ⊕ Fin 2),
        cs j (inr z) ∈ K ∨ (fraction l[j]).1 = 0 ∧
          ((z = endNW ∨ z = endNE) → cs j (inr endNE) = cs j (inr endNW)) := fun j z => by
      rcases hS : (rationalTangle l[j]).edge (inr z) with d | z'
      · left
        rw [← (hcs j).edge, hS, ← hdart]
        exact hz _
      · rcases (rationalAux_arcs true l[j]).2 z z' hS with ⟨hzz, h0⟩ | ⟨-, h0⟩
        · refine .inr ⟨h0, fun hz' => ?_⟩
          have e : cs j (inr z') = cs j (inr z) := hS ▸ (hcs j).edge (inr z)
          rcases hzz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [e, e.symm, absurd hz' (by decide), absurd hz' (by decide)]
        · exact absurd h0 (hfin _ (List.getElem_mem j.2))
    let j₀ : Fin l.length := ⟨0, Nat.succ_pos _⟩
    have h0 : ∀ z, cs j₀ (inr z) ∈ K := fun z =>
      (hend j₀ z).resolve_right fun h => hfirst (Nat.succ_pos _) h.1
    have hcut : ∀ j ≤ l.length, (P j).1 ∈ K := by
      intro j
      induction j with
      | zero => exact fun _ => hNW j₀ ▸ h0 endNW
      | succ j ih =>
        intro hj
        rcases hend ⟨j, hj⟩ endNE with h | ⟨-, h⟩
        · rwa [hNE] at h
        · have h := h (.inr rfl)
          rw [hNE, hNW] at h
          exact h ▸ ih (Nat.le_of_succ_le hj)
    refine eq_top_of_mem (fun j => ?_) ?_
    · have h := hcut (Fin.cast hlen.symm j : Fin l.length)
        (Fin.cast hlen.symm j : Fin l.length).2.le
      rwa [(hP _).1] at h
    · have h := mul_mem (h0 endNW) (h0 endSW)
      rwa [hNW, hSW, (hP _).1, ← mul_assoc, top_mul_self, one_mul] at h
  · -- every colouring factors
    obtain ⟨d₀, hd₀⟩ : ∃ d, (rationalTangle l[0]).edge (inr endNW) = inl d := by
      rcases hS : (rationalTangle l[0]).edge (inr endNW) with d | z'
      · exact ⟨d, rfl⟩
      · rcases (rationalAux_arcs true l[0]).2 _ _ hS with ⟨-, h⟩ | ⟨-, h⟩
        exacts [absurd h (hfirst (Nat.succ_pos _)), absurd h (hfin _ List.mem_cons_self)]
    obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ M.carrier := ⟨_, C.slot_mem
      ((closedRow l).slotMap.symm (rowDart l ⟨0, Nat.succ_pos _⟩ d₀))⟩
    obtain ⟨cT', hcT', hN', hS', hC'⟩ := exists_tangleColouring_of_numerator C hx₀
    obtain ⟨P', cs', hd', hdart', g₁, g₂, g₃, g₄⟩ := hcT'.exists_rowData l
    let t : Fin c.length → G := fun j => (P' j).1
    let h : G := (P' 0).1 * (P' 0).2
    have hspec : ∀ j : Fin l.length,
        (P' (j + 1)).1 * (P' (j + 1)).2 = (P' j).1 * (P' j).2 ∧
        ((P' j).1 * (P' (j + 1)).1) ^ (fraction l[j]).2 =
          ((P' j).1 * (P' j).2) ^ (fraction l[j]).1 := fun j => by
      obtain ⟨e₁, e₂, -, -⟩ := IsPattern.colours_spec (p := (fraction l[j]).1)
        (q := (fraction l[j]).2) (hN j) (hd'.colouring j)
      rw [(hd'.west j).1, (hd'.west j).2, (hd'.east j).1, (hd'.east j).2] at e₁
      rw [(hd'.west j).1, (hd'.west j).2, (hd'.east j).1] at e₂
      exact ⟨e₁, e₂⟩
    have hh : ∀ j ≤ l.length, (P' j).1 * (P' j).2 = h := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih => exact fun hj => ((hspec ⟨j, hj⟩).1).trans (ih (Nat.le_of_succ_le hj))
    have hb : ∀ j ≤ l.length, (P' j).2 = (P' j).1 * h := fun j hj => by
      rw [← hh j hj, ← mul_assoc, M.mul_self _ (hd'.mem j hj).1, one_mul]
    have hwrap' : P' l.length = P' 0 := Prod.ext (g₃.symm.trans (hN'.symm.trans g₁))
      (g₄.symm.trans (hS'.symm.trans g₂))
    have hsucc : ∀ j : Fin l.length, t (next j) = (P' (j + 1)).1 := fun j => by
      show (P' (((j : ℕ) + 1) % c.length)).1 = _
      rcases Nat.lt_or_ge ((j : ℕ) + 1) l.length with h' | h'
      · rw [Nat.mod_eq_of_lt (hlen ▸ h')]
      · have : (j : ℕ) + 1 = l.length := le_antisymm j.2 h'
        rw [this, ← hlen, Nat.mod_self, hwrap']
    have hjl : ∀ j : Fin c.length, (j : ℕ) ≤ l.length := fun j => j.2.le.trans hlen.ge
    obtain ⟨f, hft, hfh⟩ := exists_hom (c := c) t h (fun j => M.mul_self _ (hd'.mem j (hjl j)).1)
      (fun j => by
        rw [← hb j (hjl j)]
        exact M.mul_self _ (hd'.mem j (hjl j)).2)
      fun j => by
        refine (zpow_eq_zpow_iff_of_sign (hsign (Fin.cast hlen.symm j))).1 ?_
        have := (hspec (Fin.cast hlen.symm j)).2
        rw [hh _ (Fin.cast hlen.symm j).2.le] at this
        rw [← hsucc] at this
        exact this
    refine ⟨f, fun j => ⟨(congrArg (· ∈ M.carrier) (hft j)).mpr (hd'.mem j (hjl j)).1, ?_⟩,
      fun x => ?_⟩
    · rw [map_mul, hft, hfh, ← hb j (hjl j)]
      exact (hd'.mem j (hjl j)).2
    · obtain ⟨z, rfl⟩ := (closedRow l).slotMap.symm.surjective x
      obtain ⟨j, d, rfl⟩ := rowDart_surjective l z
      -- beside the parity, both colourings of the tangle lie in one class of involutions
      let odd : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
      let M' : InvolutionClass (G × Multiplicative (ZMod 2)) :=
        { carrier := {y | y * y = 1 ∧ y.2 = odd}
          mul_self := fun _ hy => hy.1
          ne_one := fun y hy h => by
            have h' := hy.2
            rw [h] at h'
            change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 at h'
            exact absurd h' (by decide)
          conj_mem := fun y hy g => ⟨by
            calc g * y * g⁻¹ * (g * y * g⁻¹) = g * (y * y) * g⁻¹ := by group
              _ = 1 := by rw [hy.1, mul_one, mul_inv_cancel],
            by
              show g.2 * y.2 * g.2⁻¹ = odd
              rw [hy.2, mul_comm g.2, mul_inv_cancel_right]⟩ }
      let f' : RowGroup c →* G × Multiplicative (ZMod 2) := f.prod (parity c)
      have hodd : odd * odd * odd = odd := by decide
      have h₁ : IsTangleColouring M' (rationalTangle l[j]) fun y => (cs' j y, odd) :=
        ⟨fun y => ⟨Prod.ext (M.mul_self _ ((hd'.colouring j).mem y))
          (show odd * odd = 1 by decide), rfl⟩,
          fun y => Prod.ext ((hd'.colouring j).edge y) rfl,
          fun k => ⟨Prod.ext ((hd'.colouring j).crossing k).1 rfl,
            Prod.ext ((hd'.colouring j).crossing k).2 hodd.symm⟩⟩
      have h₂ : IsTangleColouring M' (rationalTangle l[j]) (f' ∘ cs j) :=
        ⟨fun y => ⟨by
            show f' _ * f' _ = 1
            rw [← map_mul, ((hcs j).mem y).1, map_one],
          ((hcs j).mem y).2⟩, fun y => congrArg f' ((hcs j).edge y), fun k =>
          ⟨congrArg f' ((hcs j).crossing k).1, by
            simpa using congrArg f' ((hcs j).crossing k).2⟩⟩
      have hcut : ∀ i ≤ l.length, f' (P i).1 = ((P' i).1, odd) ∧
          f' (P i).2 = ((P' i).2, odd) := fun i hi => by
        have hi' : t ⟨i % c.length, Nat.mod_lt _ hc⟩ = (P' i).1 := by
          show (P' (i % c.length)).1 = _
          rcases hi.lt_or_eq with h' | h'
          · rw [Nat.mod_eq_of_lt (hlen ▸ h')]
          · rw [h', ← hlen, Nat.mod_self, hwrap']
        refine ⟨Prod.ext ((hft _).trans hi') (parity_top _), Prod.ext ?_ ?_⟩
        · show f (top _ * twist c) = _
          rw [map_mul, hft, hfh, hi', ← hb i hi]
        · show parity c (top _ * twist c) = _
          rw [map_mul, parity_top, parity_twist, mul_one]
      obtain ⟨-, -, -, huniq⟩ := IsPattern.colours_spec (p := (fraction l[j]).1)
        (q := (fraction l[j]).2) (hN j) h₁
      have heq : f' ∘ cs j = fun y => (cs' j y, odd) := huniq h₂
        (by
          show f' (cs j _) = (cs' j _, odd)
          rw [hNW, (hd'.west j).1, (hcut j j.2.le).1])
        (by
          show f' (cs j _) = (cs' j _, odd)
          rw [hSW, (hd'.west j).2, (hcut j j.2.le).2])
        (by
          show f' (cs j _) = (cs' j _, odd)
          rw [hNE, (hd'.east j).1, (hcut (j + 1) j.2).1])
      rw [hslot j d]
      exact ((hC' _).trans (hdart' j d)).trans (congrArg Prod.fst (congrFun heq (inl d))).symm

/-- A homomorphism that keeps the parity carries odd involutions into odd involutions. -/
theorem RowGroup.map_mem_oddInvolutions {c c' : List (ℤ × ℤ)} {f : RowGroup c →* RowGroup c'}
    (hf : (parity c').comp f = parity c) :
    ∀ x ∈ (oddInvolutions c).carrier, f x ∈ (oddInvolutions c').carrier := fun x hx =>
  ⟨by rw [← map_mul, hx.1, map_one], (DFunLike.congr_fun hf x).trans hx.2⟩

namespace IsUniversalRowColouring

variable {l : List (List ℤ)} {c : List (ℤ × ℤ)} {hc : 0 < c.length}
  {C₀ : (closedRow l).toUnoriented.Colouring (oddInvolutions c)}

/-- Two homomorphisms with the same colours are equal. -/
theorem hom_ext (h : IsUniversalRowColouring l hc C₀) {G : Type*} [Group G]
    {f g : RowGroup c →* G} (hfg : ∀ x, f (C₀.slot x) = g (C₀.slot x)) : f = g := by
  refine MonoidHom.eq_of_eqOn_dense h.closure_colours ?_
  rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
  exacts [hfg x, (Fin.cast h.numFreeCircles_eq i).elim0]

/-- A colouring by odd involutions of another row group is an image of the universal one under a
homomorphism that keeps the parity. -/
theorem exists_map_eq (h : IsUniversalRowColouring l hc C₀) {c' : List (ℤ × ℤ)}
    (C : (closedRow l).toUnoriented.Colouring (oddInvolutions c')) :
    ∃ (f : RowGroup c →* RowGroup c') (hf : (parity c').comp f = parity c),
      C = C₀.map f (map_mem_oddInvolutions hf) := by
  obtain ⟨f, hf, hslot⟩ := h.universal C
  have hpar : (parity c').comp f = parity c := RowGroup.hom_ext
    (fun j => ((hf j).1.2).trans (parity_top j).symm) (by
      rw [show twist c = top ⟨0, hc⟩ * (top ⟨0, hc⟩ * twist c) by
        rw [← mul_assoc, top_mul_self, one_mul]]
      rw [map_mul, map_mul (parity c), MonoidHom.comp_apply, MonoidHom.comp_apply,
        (hf _).1.2, (hf _).2.2, parity_top, (top_mul_twist_mem _).2])
  exact ⟨f, hpar, Colouring.ext (funext hslot)
    (funext fun i => (Fin.cast h.numFreeCircles_eq i).elim0)⟩

end IsUniversalRowColouring

/-- Reidemeister equivalent closed rows have isomorphic groups, compatibly with the parities and
the shadow sums of all images of the universal colourings. -/
theorem exists_rowGroup_equiv {l l' : List (List ℤ)} {c c' : List (ℤ × ℤ)} {hc : 0 < c.length}
    {hc' : 0 < c'.length} {C₀ : (closedRow l).toUnoriented.Colouring (oddInvolutions c)}
    {C₁ : (closedRow l').toUnoriented.Colouring (oddInvolutions c')}
    (h₀ : IsUniversalRowColouring l hc C₀) (h₁ : IsUniversalRowColouring l' hc' C₁)
    (h : (closedRow l).toUnoriented.ReidemeisterEquiv (closedRow l').toUnoriented) :
    ∃ e : RowGroup c ≃* RowGroup c', (∀ x, parity c' (e x) = parity c x) ∧
      ∀ {G Y A : Type} [Group G] [MulAction G Y] [AddCommGroup A] {M : InvolutionClass G}
        (Φ : ShadowCocycle M Y A) (ρ : RowGroup c' →* G)
        (hρ : ∀ x ∈ (oddInvolutions c').carrier, ρ x ∈ M.carrier)
        (hρe : ∀ x ∈ (oddInvolutions c).carrier, ρ (e x) ∈ M.carrier),
        Φ.value (C₀.map (ρ.comp e.toMonoidHom) hρe) = Φ.value (C₁.map ρ hρ) := by
  obtain ⟨T⟩ := h.nonempty_colouringTransfer
  obtain ⟨f, hfp, hf⟩ := h₀.exists_map_eq ((T.equiv (oddInvolutions c')).symm C₁)
  obtain ⟨g, hgp, hg⟩ := h₁.exists_map_eq (T.equiv (oddInvolutions c) C₀)
  have hf' : T.equiv _ (C₀.map f (map_mem_oddInvolutions hfp)) = C₁ := by
    rw [← hf, Equiv.apply_symm_apply]
  rw [T.equiv_map, hg] at hf'
  have hfg : f.comp g = MonoidHom.id _ := h₁.hom_ext fun x =>
    congrFun (congrArg Colouring.slot hf') x
  have hg' : (T.equiv _).symm (C₁.map g (map_mem_oddInvolutions hgp)) = C₀ := by
    rw [← hg, Equiv.symm_apply_apply]
  have hsymm : (T.equiv (oddInvolutions c)).symm (C₁.map g (map_mem_oddInvolutions hgp)) =
      (C₀.map f (map_mem_oddInvolutions hfp)).map g (map_mem_oddInvolutions hgp) := by
    rw [Equiv.symm_apply_eq, T.equiv_map, ← hf, Equiv.apply_symm_apply]
  have hgf : g.comp f = MonoidHom.id _ := h₀.hom_ext fun x =>
    congrFun (congrArg Colouring.slot (hsymm.symm.trans hg')) x
  refine ⟨f.toMulEquiv g hgf hfg, DFunLike.congr_fun hfp, fun {G Y A} _ _ _ {M} Φ ρ hρ hρe => ?_⟩
  rw [show C₀.map (ρ.comp (f.toMulEquiv g hgf hfg).toMonoidHom) hρe =
      (C₀.map f (map_mem_oddInvolutions hfp)).map ρ hρ from rfl,
    ← T.value_equiv Φ, T.equiv_map, ← hf, Equiv.apply_symm_apply]

/-- The continued fraction of a rational has its value, up to a common sign. -/
theorem fraction_continuedFraction (x : ℚ) :
    fraction (continuedFraction x) = (x.num, (x.den : ℤ)) ∨
      fraction (continuedFraction x) = -(x.num, (x.den : ℤ)) := by
  obtain ⟨ε, rfl | rfl, h⟩ := fraction_continuedFraction_eq x
  · exact .inl (by simpa using h)
  · exact .inr (by simpa using h)

/-- The code of a Montesinos link is a closed row with the values of its parameters followed by
that of the band. -/
theorem exists_row_montesinosOfRat (e : ℤ) {r : List ℚ} (hr : r ≠ []) (hr' : ∀ x ∈ r, x ≠ 0) :
    ∃ l, montesinosOfRat e r = closedRow l ∧
      IsRowValues l (r.map (fun x : ℚ => (x.num, (x.den : ℤ))) ++ [(e, 1)]) ∧
      0 < (r.map (fun x : ℚ => (x.num, (x.den : ℤ))) ++ [(e, 1)]).length ∧
      (∀ h : 0 < l.length, (fraction l[0]).1 ≠ 0) ∧ ∀ x ∈ l, (fraction x).2 ≠ 0 := by
  have key := fraction_continuedFraction
  refine ⟨r.map continuedFraction ++ [[e]], rfl, ?_, by simp, fun _ => ?_, fun x hx => ?_⟩
  · refine List.rel_append ?_ (List.Forall₂.cons (.inl (by simp [fraction])) List.Forall₂.nil)
    exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun x _ => key x))
  · obtain ⟨x, r', rfl⟩ := List.exists_cons_of_ne_nil hr
    have hne : x.num ≠ 0 := Rat.num_ne_zero.2 (hr' x List.mem_cons_self)
    rcases key x with h | h <;> simp [h, hne]
  · rcases List.mem_append.1 hx with h | h
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 h
      rcases key y with h | h <;> simp [h]
    · rw [List.mem_singleton.1 h]; simp [fraction]

end Diagram

end
