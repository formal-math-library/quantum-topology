/-
The connected sum with the diagram with one crossing puts a curl on an arc.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.ConnectSum
import Canon.Lemmas.Diagram.PlaneExamples

/-!
# A curl put on an arc

The connected sum of a code with the one-crossing code `Diagram.Example.kinkCode`, cut on the arc
between the darts `0` and `1`, has a curl on the arc that is cut.  Erasing the curl gives the code
back, darts that bordered one face still do, and the pieces are those of the code.

## Main results

* `Diagram.PD.edge_connectSum_kink`: the arc of the curl.
* `Diagram.PD.erasesCarrying_connectSum_kink`: erasing the curl.
* `Diagram.PD.sameCycle_connectSum_kink`: faces.
* `Diagram.PD.reflTransGen_of_connectSum_kink`: pieces.
* `Diagram.PD.exists_colouring_connectSum_kink`: checkerboard colourings.
-/

namespace Diagram

namespace PD

open Relation

variable {D : PD} {a : D.Dart} {pos : Bool} {b : (Example.kinkCode pos).Dart}

/-- The arc of the curl joins the two darts away from the cut. -/
theorem edge_connectSum_kink (hb : b.2 = 0 ∨ b.2 = 1) :
    (D.connectSum a (Example.kinkCode pos) b).edge (sumInr a b (⟨0, Nat.one_pos⟩, 2)) =
      (D.connectSum a (Example.kinkCode pos) b).rot (sumInr a b (⟨0, Nat.one_pos⟩, 2)) := by
  rw [rot_sumInr]
  obtain ⟨c, i⟩ := b
  obtain rfl : c = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
  rcases hb with rfl | rfl <;> exact connectSum_edge_sumInr_of_ne (by cases pos <;> decide) (by cases pos <;> decide)

/-- Erasing the curl gives the code back, with its directions. -/
theorem erasesCarrying_connectSum_kink (hb : b.2 = 0 ∨ b.2 = 1) (o : D.Orientation)
    (oK : (Example.kinkCode pos).Orientation) (h : o.out a = oK.out b) :
    (D.connectSum a (Example.kinkCode pos) b).ErasesCarrying [(sumInr a b (⟨0, Nat.one_pos⟩, 2)).1] D
      (o.connectSum oK h).out o.out := by
  set Q := D.connectSum a (Example.kinkCode pos) b with hQ
  set c : Q.Crossing := (sumInr a b (⟨0, Nat.one_pos⟩, 2)).1 with hc
  have hat : ∀ i : ZMod 4, ((c, i) : Q.Dart) = sumInr a b (⟨0, Nat.one_pos⟩, i) := fun i => by
    rw [sumInr_mk]; rfl
  have hne : ∀ (d : D.Dart) (i : ZMod 4), sumInl a b d ≠ ((c, i) : Q.Dart) := fun d i => by
    rw [hat]; exact sumInl_ne_sumInr _ _
  have hl : Q.edge (c, 2) = (c, 3) := by
    rw [hat, hat]; exact edge_connectSum_kink hb
  obtain ⟨x, y, hxy, hx0, hy1⟩ : ∃ x y : D.Dart, D.edge x = y ∧
      Q.edge (c, 0) = sumInl a b x ∧ Q.edge (c, 1) = sumInl a b y := by
    obtain ⟨c₀, i⟩ := b
    obtain rfl : c₀ = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    rcases hb with rfl | rfl
    · refine ⟨D.edge a, a, D.edge_edge a, ?_, ?_⟩ <;> rw [hat]
      · exact connectSum_edge_sumInr_self
      · exact connectSum_edge_sumInr_edge
    · refine ⟨a, D.edge a, rfl, ?_, ?_⟩ <;> rw [hat]
      · exact connectSum_edge_sumInr_edge
      · exact connectSum_edge_sumInr_self
  have hl' : Q.edge (c, 3) = (c, 2) := by rw [← hl, Q.edge_edge]
  have hx : Q.edge (sumInl a b x) = (c, 0) := by rw [← hx0, Q.edge_edge]
  have hy : Q.edge (sumInl a b y) = (c, 1) := by rw [← hy1, Q.edge_edge]
  have h01 : ((c, 0) : Q.Dart) ≠ (c, 1) := fun e =>
    absurd (congrArg Prod.snd e) (by decide : (0 : ZMod 4) ≠ 1)
  have h03 : ((c, 0) : Q.Dart) ≠ (c, 3) := fun e =>
    absurd (congrArg Prod.snd e) (by decide : (0 : ZMod 4) ≠ 3)
  have h13 : ((c, 1) : Q.Dart) ≠ (c, 3) := fun e =>
    absurd (congrArg Prod.snd e) (by decide : (1 : ZMod 4) ≠ 3)
  have hxy' : x ≠ y := hxy ▸ (D.edge_ne x).symm
  -- the two detachments, at the darts of the sum
  have h1x : detach Q.edge (c, 0) (c, 2) (sumInl a b x) = (c, 3) := by
    simp only [detach, hl]
    rw [Equiv.swap_apply_of_ne_of_ne (hne _ _) (hne _ _), hx, Equiv.swap_apply_left]
  have h1y : detach Q.edge (c, 0) (c, 2) (sumInl a b y) = (c, 1) := by
    simp only [detach, hl]
    rw [Equiv.swap_apply_of_ne_of_ne (hne _ _) (hne _ _), hy,
      Equiv.swap_apply_of_ne_of_ne h01.symm h13]
  have h11 : detach Q.edge (c, 0) (c, 2) (c, 1) = sumInl a b y := by
    simp only [detach, hl]
    rw [Equiv.swap_apply_of_ne_of_ne h01.symm h13, hy1,
      Equiv.swap_apply_of_ne_of_ne (hne _ _) (hne _ _)]
  have h13' : detach Q.edge (c, 0) (c, 2) (c, 3) = sumInl a b x := by
    simp only [detach, hl]
    rw [Equiv.swap_apply_right, hx0, Equiv.swap_apply_of_ne_of_ne (hne _ _) (hne _ _)]
  have hstr : ∀ d, Q.straightened [c] (sumInl a b d) = sumInl a b (D.edge d) := by
    intro d
    show detach (detach Q.edge (c, 0) (c, 2)) (c, 1) (c, 3) (sumInl a b d) = _
    by_cases hdx : d = x
    · subst hdx
      rw [detach, h13', Equiv.swap_apply_right, h11, hxy,
        Equiv.swap_apply_of_ne_of_ne (hne _ _) (sumInl_injective.ne hxy'.symm)]
    by_cases hdy : d = y
    · subst hdy
      rw [detach, h13', Equiv.swap_apply_of_ne_of_ne (hne _ _) (sumInl_injective.ne hdx), h1y,
        Equiv.swap_apply_left, ← hxy, D.edge_edge]
    have hea : d ≠ a ∧ d ≠ D.edge a := by
      constructor <;> rintro rfl <;> obtain ⟨c₀, i⟩ := b <;>
        obtain rfl : c₀ = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
      · rcases hb with rfl | rfl
        · exact hdy (sumInl_injective ((connectSum_edge_sumInr_edge.symm.trans
            (by rw [← hy1, hat]; rfl))))
        · exact hdx (sumInl_injective ((connectSum_edge_sumInr_edge.symm.trans
            (by rw [← hx0, hat]; rfl))))
      · rcases hb with rfl | rfl
        · exact hdx (sumInl_injective ((connectSum_edge_sumInr_self.symm.trans
            (by rw [← hx0, hat]))))
        · exact hdy (sumInl_injective ((connectSum_edge_sumInr_self.symm.trans
            (by rw [← hy1, hat]))))
    have hed : Q.edge (sumInl a b d) = sumInl a b (D.edge d) :=
      connectSum_edge_sumInl_of_ne hea.1 hea.2
    have hex : D.edge d ≠ x := fun e => hdy (by rw [← hxy, ← e, D.edge_edge])
    have h1d : detach Q.edge (c, 0) (c, 2) (sumInl a b d) = sumInl a b (D.edge d) := by
      simp only [detach, hl]
      rw [Equiv.swap_apply_of_ne_of_ne (hne _ _) (hne _ _), hed,
        Equiv.swap_apply_of_ne_of_ne (hne _ _) (hne _ _)]
    rw [detach, h13', Equiv.swap_apply_of_ne_of_ne (hne _ _) (sumInl_injective.ne hdx), h1d,
      Equiv.swap_apply_of_ne_of_ne (hne _ _) (sumInl_injective.ne hex)]
  refine ⟨fun z => (sumInl a b (z, 0)).1, fun _ => 0, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show D.loops = D.loops + 0 + (0 + (if Q.edge (c, 0) = (c, 2) then 1 else 0) +
      (if detach Q.edge (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0))
    rw [hx0, h11, if_neg (hne _ _), if_neg (hne _ _)]
    rfl
  · exact fun u v e => Fin.castAdd_injective _ _ e
  · intro u
    rw [List.mem_singleton]
    constructor
    · rintro rfl z e
      exact hne (z, 0) 0 (Prod.ext e rfl)
    · intro hu
      rcases exists_castAdd_or_natAdd u with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact absurd rfl (hu z)
      · obtain rfl : z = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
        rfl
  · intro z i
    simp only [add_zero]
    exact hstr (z, i)
  · intro z i
    simp only [add_zero]
    exact connectSum_isOver_sumInl (z, i)
  · intro z i
    simp only [add_zero]
    exact Orientation.connectSum_out_sumInl (z, i)

/-- An arc from a crossing to itself away from the cut is a curl of the sum. -/
theorem isCurlAt_connectSum_kink {z : D.Crossing} {j : ZMod 4}
    (hj : D.edge (z, j) = (z, j + 1)) (ha : (D.edge a).1 ≠ a.1) :
    (D.connectSum a (Example.kinkCode pos) b).edge (sumInl a b (z, j)) =
      sumInl a b (z, j + 1) := by
  rw [connectSum_edge_sumInl_of_ne, hj]
  · rintro rfl
    exact ha (congrArg Prod.fst hj : _)
  · intro e
    refine ha ?_
    have h' := congrArg D.edge e
    rw [hj, D.edge_edge] at h'
    rw [← e, ← h']

/-- The face of the far end of the cut arc reaches the new dart next to the cut. -/
theorem sameCycle_connectSum_kink_edge :
    ((D.connectSum a (Example.kinkCode pos) b).rotPerm *
      (D.connectSum a (Example.kinkCode pos) b).edgePerm).SameCycle
      (sumInr a b ((Example.kinkCode pos).edge b)) (sumInl a b (D.rot a)) :=
  ⟨1, by
    rw [zpow_one]
    exact (congrArg (D.connectSum a (Example.kinkCode pos) b).rot
      connectSum_edge_sumInr_edge).trans (rot_sumInl a)⟩

/-- One step along a face of the code stays in one face of the sum. -/
theorem sameCycle_connectSum_kink_step (hb : b.2 = 0 ∨ b.2 = 1) (d : D.Dart) :
    ((D.connectSum a (Example.kinkCode pos) b).rotPerm *
      (D.connectSum a (Example.kinkCode pos) b).edgePerm).SameCycle
      (sumInl a b d) (sumInl a b (D.rot (D.edge d))) := by
  set Q := D.connectSum a (Example.kinkCode pos) b with hQ
  have st : ∀ {u v : Q.Dart}, Q.rot (Q.edge u) = v → (Q.rotPerm * Q.edgePerm).SameCycle u v :=
    fun h => ⟨1, by rw [zpow_one]; exact h⟩
  by_cases hda : d = a
  · subst hda
    have h1 : Q.rot (Q.edge (sumInl d b d)) =
        sumInr d b ((Example.kinkCode pos).rot ((Example.kinkCode pos).edge b)) :=
      (congrArg Q.rot connectSum_edge_sumInl_self).trans (rot_sumInr _)
    have h2 : Q.rot (Q.edge (sumInr d b b)) = sumInl d b (D.rot (D.edge d)) :=
      (congrArg Q.rot connectSum_edge_sumInr_self).trans (rot_sumInl _)
    refine (st h1).trans (Equiv.Perm.SameCycle.trans ?_ (st h2))
    obtain ⟨c₀, i⟩ := b
    obtain rfl : c₀ = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    rcases hb with rfl | rfl
    · exact st ((congrArg Q.rot (connectSum_edge_sumInr_of_ne (by cases pos <;> decide) (by cases pos <;> decide))).trans
        ((rot_sumInr _).trans (congrArg (sumInr _ _) (by cases pos <;> decide))))
    · exact Equiv.Perm.SameCycle.refl _ _
  by_cases hde : d = D.edge a
  · subst hde
    have h1 : Q.rot (Q.edge (sumInl a b (D.edge a))) =
        sumInr a b ((Example.kinkCode pos).rot b) :=
      (congrArg Q.rot connectSum_edge_sumInl_edge).trans (rot_sumInr _)
    rw [D.edge_edge]
    refine (st h1).trans (Equiv.Perm.SameCycle.trans ?_ sameCycle_connectSum_kink_edge)
    obtain ⟨c₀, i⟩ := b
    obtain rfl : c₀ = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    rcases hb with rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact st ((congrArg Q.rot (connectSum_edge_sumInr_of_ne (by cases pos <;> decide) (by cases pos <;> decide))).trans
        ((rot_sumInr _).trans (congrArg (sumInr _ _) (by cases pos <;> decide))))
  exact st ((congrArg Q.rot (connectSum_edge_sumInl_of_ne hda hde)).trans (rot_sumInl _))

/-- Darts on one face of the code are on one face of the sum. -/
theorem sameCycle_connectSum_kink (hb : b.2 = 0 ∨ b.2 = 1) {x y : D.Dart}
    (h : (D.rotPerm * D.edgePerm).SameCycle x y) :
    ((D.connectSum a (Example.kinkCode pos) b).rotPerm *
      (D.connectSum a (Example.kinkCode pos) b).edgePerm).SameCycle
      (sumInl a b x) (sumInl a b y) := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ k hk =>
    refine hk.trans ?_
    rw [add_comm ((k : ℤ)) 1, zpow_add, zpow_one]
    exact sameCycle_connectSum_kink_step hb _
  | pred k hk =>
    refine hk.trans (Equiv.Perm.SameCycle.symm ?_)
    have := sameCycle_connectSum_kink_step (a := a) hb
      (((D.rotPerm * D.edgePerm) ^ (-(k : ℤ) - 1)) x)
    convert this using 2
    conv_lhs => rw [show -(k : ℤ) = 1 + (-(k : ℤ) - 1) by ring, zpow_add, zpow_one]
    rfl

/-- Crossings joined by arcs in the sum come from crossings joined by arcs in the code, the new
crossing standing for that of the cut dart. -/
theorem reflTransGen_of_connectSum_kink {u v : (D.connectSum a (Example.kinkCode pos) b).Crossing}
    (h : ReflTransGen (fun c c' =>
      ∃ i, ((D.connectSum a (Example.kinkCode pos) b).edge (c, i)).1 = c') u v) :
    ReflTransGen (fun c c' => ∃ i, (D.edge (c, i)).1 = c')
      (Fin.addCases id (fun _ => a.1) u) (Fin.addCases id (fun _ => a.1) v) := by
  suffices hs : ∀ u i, ReflTransGen (fun c c' => ∃ i, (D.edge (c, i)).1 = c')
      (Fin.addCases id (fun _ => a.1) u)
      (Fin.addCases id (fun _ => a.1) ((D.connectSum a (Example.kinkCode pos) b).edge (u, i)).1) by
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨i, hi⟩ := h
      exact hi ▸ ih.trans (hs _ i)
  intro u i
  rcases exists_sumInl_or_sumInr (a := a) (b := b) (u, i) with ⟨d, hd⟩ | ⟨d, hd⟩
  · rw [hd, show u = (sumInl a b d).1 from congrArg Prod.fst hd]
    show ReflTransGen _ (Fin.addCases (motive := fun _ => D.Crossing) id _ (Fin.castAdd _ d.1)) _
    rw [Fin.addCases_left]
    by_cases hda : d = a
    · subst hda
      rw [connectSum_edge_sumInl_self]
      convert ReflTransGen.refl using 1
      exact Fin.addCases_right (motive := fun _ => D.Crossing) _
    by_cases hde : d = D.edge a
    · subst hde
      rw [connectSum_edge_sumInl_edge]
      show ReflTransGen _ _ (Fin.addCases (motive := fun _ => D.Crossing) id _ (Fin.natAdd _ _))
      rw [Fin.addCases_right]
      exact .single ⟨(D.edge a).2, congrArg Prod.fst (D.edge_edge a)⟩
    rw [connectSum_edge_sumInl_of_ne hda hde]
    show ReflTransGen _ _ (Fin.addCases (motive := fun _ => D.Crossing) id _ (Fin.castAdd _ _))
    rw [Fin.addCases_left]
    exact .single ⟨d.2, rfl⟩
  · rw [hd, show u = (sumInr a b d).1 from congrArg Prod.fst hd]
    show ReflTransGen _ (Fin.addCases (motive := fun _ => D.Crossing) id _ (Fin.natAdd _ d.1)) _
    rw [Fin.addCases_right]
    by_cases hda : d = b
    · subst hda
      rw [connectSum_edge_sumInr_self]
      show ReflTransGen _ _ (Fin.addCases (motive := fun _ => D.Crossing) id _ (Fin.castAdd _ _))
      rw [Fin.addCases_left]
      exact .single ⟨a.2, rfl⟩
    by_cases hde : d = (Example.kinkCode pos).edge b
    · subst hde
      rw [connectSum_edge_sumInr_edge]
      show ReflTransGen _ _ (Fin.addCases (motive := fun _ => D.Crossing) id _ (Fin.castAdd _ _))
      rw [Fin.addCases_left]
      exact .refl
    rw [connectSum_edge_sumInr_of_ne hda hde]
    convert ReflTransGen.refl using 1
    exact Fin.addCases_right (motive := fun _ => D.Crossing) _

/-- A checkerboard colouring of the code extends to the sum. -/
theorem exists_colouring_connectSum_kink {χ : D.Dart → Bool}
    (hf : ∀ d, χ (D.rot (D.edge d)) = χ d) (he : ∀ d, χ (D.edge d) = !χ d) :
    ∃ χ' : (D.connectSum a (Example.kinkCode pos) b).Dart → Bool,
      (∀ d, χ' ((D.connectSum a (Example.kinkCode pos) b).rot
        ((D.connectSum a (Example.kinkCode pos) b).edge d)) = χ' d) ∧
      (∀ d, χ' ((D.connectSum a (Example.kinkCode pos) b).edge d) = !χ' d) ∧
      (∀ d, χ' (sumInl a b d) = χ d) ∧
        χ' (sumInr a b ((Example.kinkCode pos).edge b)) = χ (D.edge a) := by
  let g : (Example.kinkCode pos).Dart → Bool := fun d => decide (d.2 = 1 ∨ d.2 = 3)
  have hg1 : ∀ d, g ((Example.kinkCode pos).rot d) = !g d := fun d =>
    (by decide : ∀ i : ZMod 4, decide (i + 1 = 1 ∨ i + 1 = 3) = !decide (i = 1 ∨ i = 3)) d.2
  have hg2 : ∀ d, g ((Example.kinkCode pos).edge d) = !g d := by
    cases pos <;> exact by decide
  obtain ⟨ψ, hψr, hψe, hψb⟩ : ∃ ψ : (Example.kinkCode pos).Dart → Bool,
      (∀ d, ψ ((Example.kinkCode pos).rot d) = !ψ d) ∧
      (∀ d, ψ ((Example.kinkCode pos).edge d) = !ψ d) ∧ ψ b = χ a := by
    refine ⟨fun d => g d != (g b != χ a), fun d => ?_, fun d => ?_, ?_⟩
    · simp only [hg1]; cases g d <;> cases (g b != χ a) <;> rfl
    · simp only [hg2]; cases g d <;> cases (g b != χ a) <;> rfl
    · simp only; cases g b <;> cases χ a <;> rfl
  have hr : ∀ d, χ (D.rot d) = !χ d := fun d => by
    have := hf (D.edge d)
    rwa [D.edge_edge, he] at this
  obtain ⟨χ', cl, cn⟩ : ∃ χ' : (D.connectSum a (Example.kinkCode pos) b).Dart → Bool,
      (∀ d, χ' (sumInl a b d) = χ d) ∧ ∀ d, χ' (sumInr a b d) = ψ d :=
    ⟨fun d => Sum.elim χ ψ ((sumDart D (Example.kinkCode pos)).symm d),
      fun d => congrArg (Sum.elim χ ψ) ((sumDart D _).symm_apply_apply (Sum.inl d)),
      fun d => congrArg (Sum.elim χ ψ) ((sumDart D _).symm_apply_apply (Sum.inr d))⟩
  have he' : ∀ d, χ' ((D.connectSum a (Example.kinkCode pos) b).edge d) = !χ' d := by
    intro d
    rcases exists_sumInl_or_sumInr (a := a) (b := b) d with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · by_cases h1 : d = a
      · rw [h1, connectSum_edge_sumInl_self, cn, cl, hψe, hψb]
      by_cases h2 : d = D.edge a
      · rw [h2, connectSum_edge_sumInl_edge, cn, cl, hψb, he, Bool.not_not]
      rw [connectSum_edge_sumInl_of_ne h1 h2, cl, cl, he]
    · by_cases h1 : d = b
      · rw [h1, connectSum_edge_sumInr_self, cl, cn, hψb, he]
      by_cases h2 : d = (Example.kinkCode pos).edge b
      · rw [h2, connectSum_edge_sumInr_edge, cl, cn, hψe, hψb, Bool.not_not]
      rw [connectSum_edge_sumInr_of_ne h1 h2, cn, cn, hψe]
  refine ⟨χ', fun d => ?_, he', cl, by rw [cn, hψe, hψb, he]⟩
  suffices h : ∀ d, χ' ((D.connectSum a (Example.kinkCode pos) b).rot d) = !χ' d by
    rw [h, he', Bool.not_not]
  intro d
  rcases exists_sumInl_or_sumInr (a := a) (b := b) d with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rw [rot_sumInl, cl, cl, hr]
  · rw [rot_sumInr, cn, cn, hψr]

end PD

end Diagram
