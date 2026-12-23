/-
A diagram with a curl added is the connected sum of the diagram and the diagram with one crossing.
-/
import Canon.Lemmas.Diagram.ConnectedSum
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.MoveSigns

/-!
# A diagram with a curl is a connected sum with the diagram with one crossing

Let the diagram `D'` be the diagram `D` with a curl added at the crossing `c`.  One of the two
arcs that start at `c` returns to `c` at the next dart; the other two darts of `c` are joined to
two darts `p`, `q` away from `c`, and pulling the strand straight through `c` joins `p` to `q`.
So `D'` is `D`, cut along the arc from `p` to `q`, with the diagram with one crossing inserted:
the connected sum of `D` and this diagram.

## Main result

* `Diagram.PD.AddsCurl.exists_isConnectedSum`: a diagram with a curl added is a connected sum
  with the one-crossing diagram `Diagram.Example.kinkCode` of the sign of the curl.
-/

namespace Diagram

namespace PD

open Sum

/-- Pulling the strands straight through one crossing keeps every arc that does not end at this
crossing. -/
theorem straightened_singleton_of_fst_ne (D : PD) {c : D.Crossing} {x : D.Dart} (hx : x.1 ≠ c)
    (hx' : (D.edge x).1 ≠ c) : D.straightened [c] x = D.edge x := by
  have ne1 : ∀ k : ZMod 4, x ≠ (c, k) := fun k h => hx (congrArg Prod.fst h)
  have ne2 : ∀ k : ZMod 4, D.edge x ≠ (c, k) := fun k h => hx' (congrArg Prod.fst h)
  have h1 : detach D.edge (c, 0) (c, 2) x = D.edge x :=
    detach_of_pair D.edge_edge rfl (ne1 0) (ne2 0) (ne1 2) (ne2 2)
  exact detach_of_pair (detach_detach D.edge_edge _ _) h1 (ne1 1) (ne2 1) (ne1 3) (ne2 3)

/-- A crossing whose four darts are joined in two pairs of consecutive darts is a component of
its own: a strand closes up when the strands are pulled straight through it. -/
theorem closedStrands_singleton_pos (D : PD) (c : D.Crossing) (i : ZMod 4)
    (h1 : D.edge (c, i) = (c, i + 1)) (h2 : D.edge (c, i + 2) = (c, i + 3)) :
    0 < D.closedStrands [c] := by
  have key : detach D.edge (c, 0) (c, 2) (c, 1) = (c, 3) := by
    have h02 : ((c, 0) : D.Dart) ≠ (c, 2) := mk_ne_mk_of_ne c (by decide)
    have hL := detach_partner D.edge_edge D.edge_ne h02
    have hR := detach_partner_right D.edge_edge D.edge_ne h02
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) i
    rcases hi with rfl | rfl | rfl | rfl
    · rw [show D.edge (c, 0) = (c, 1) from h1, show D.edge (c, 2) = (c, 3) from h2] at hL
      exact hL
    · have h1' : D.edge (c, 2) = (c, 1) := by
        rw [← show D.edge (c, 1) = (c, 2) from h1, D.edge_edge]
      have h2' : D.edge (c, 0) = (c, 3) := by
        rw [← show D.edge (c, 3) = (c, 0) from h2, D.edge_edge]
      rw [h1', h2'] at hR
      exact hR
    · rw [show D.edge (c, 0) = (c, 1) from h2, show D.edge (c, 2) = (c, 3) from h1] at hL
      exact hL
    · have h1' : D.edge (c, 0) = (c, 3) := by
        rw [← show D.edge (c, 3) = (c, 0) from h1, D.edge_edge]
      have h2' : D.edge (c, 2) = (c, 1) := by
        rw [← show D.edge (c, 1) = (c, 2) from h2, D.edge_edge]
      rw [h1', h2'] at hR
      exact hR
  show 0 < D.closedStrands [] + (if D.straightened [] (c, 0) = (c, 2) then 1 else 0) +
    (if detach (D.straightened []) (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0)
  rw [show D.straightened [] = D.edge from rfl, if_pos key]
  omega

/-- **A diagram with a curl added is a connected sum with the one-crossing diagram.**  Let `D'`
be the diagram `D` with a curl of a given sign added, `D` having no component without crossings,
and let `D'` be oriented.  Then, for suitable orientations of `D` and of the diagram with one
crossing of this sign, and for darts `d₁` of `D` and `d₂` of the one-crossing diagram at which
the strands leave their crossings, `D'` is the connected sum of the two diagrams along the arcs
at `d₁` and `d₂`. -/
theorem AddsCurl.exists_isConnectedSum {positive : Bool} {D D' : PD}
    (h : AddsCurl positive D D') (hl : D.loops = 0) (o' : D'.Orientation) :
    ∃ (o : D.Orientation) (oK : (Example.kinkCode positive).Orientation) (d₁ : D.Dart)
      (d₂ : (Example.kinkCode positive).Dart)
      (ψ : D.Dart ⊕ (Example.kinkCode positive).Dart ≃ D'.Dart),
      o.out d₁ = true ∧ oK.out d₂ = true ∧
        IsConnectedSum D (Example.kinkCode positive) D' o oK o' d₁ d₂ ψ := by
  obtain ⟨⟨c, i₀⟩, hd, hover, f, r, hEV⟩ := h
  replace hEV : D'.ErasesVia [c] D f r := hEV
  obtain ⟨o, ho⟩ := hEV.exists_orientation o'
  obtain ⟨hloops, hf, hcs, hstr, hisOver⟩ := hEV
  have key4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  -- the four darts of the crossing of the curl, counted from the dart of the curl
  obtain ⟨δ, hδ⟩ : ∃ δ : ZMod 4 → D'.Dart, ∀ j, δ j = (c, i₀ + j) := ⟨_, fun _ => rfl⟩
  have hδfst : ∀ j, (δ j).1 = c := fun j => by rw [hδ]
  have hδinj : ∀ a b, δ a = δ b → a = b := fun a b hab => by
    rw [hδ, hδ] at hab
    exact add_left_cancel (congrArg Prod.snd hab)
  have hat : ∀ x : D'.Dart, x.1 = c → ∃ j, x = δ j := fun x hx =>
    ⟨x.2 - i₀, by rw [hδ]; exact Prod.ext hx (add_sub_cancel i₀ x.2).symm⟩
  have hδ01 : D'.edge (δ 0) = δ 1 := by
    rw [hδ, hδ, add_zero]
    exact hd
  have hδ10 : D'.edge (δ 1) = δ 0 := by rw [← hδ01, D'.edge_edge]
  have hδrot : ∀ j, δ (j + 1) = ((δ j).1, (δ j).2 + 1) := fun j => by
    rw [hδ, hδ, add_assoc]
  have hδopp : ∀ j, δ (j + 2) = D'.opp (δ j) := fun j => by
    rw [hδ, hδ, ← add_assoc]
    rfl
  -- the erased crossing is the only one that is not in the image of `f`
  have hfc : ∀ x, f x ≠ c := (hcs c).1 (List.mem_singleton_self c)
  have hsurj : ∀ y, y ≠ c → ∃ x, f x = y := by
    intro y hy
    by_contra hne
    exact hy (List.mem_singleton.1 ((hcs y).2 fun x hx => hne ⟨x, hx⟩))
  have hcl : D'.closedStrands [c] = 0 := by omega
  have hl' : D'.loops = 0 := by omega
  -- the two arcs that leave the curl
  obtain ⟨p, hp⟩ : ∃ p, p = D'.edge (δ 2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = D'.edge (δ 3) := ⟨_, rfl⟩
  have hep : D'.edge p = δ 2 := by rw [hp, D'.edge_edge]
  have heq : D'.edge q = δ 3 := by rw [hq, D'.edge_edge]
  have hclosed : D'.edge (δ 2) ≠ δ 3 := by
    intro h23
    have h1 : D'.edge (c, i₀) = (c, i₀ + 1) := hd
    have h2 : D'.edge (c, i₀ + 2) = (c, i₀ + 3) := by
      rw [← hδ, ← hδ]
      exact h23
    have := D'.closedStrands_singleton_pos c i₀ h1 h2
    omega
  have hpc : p.1 ≠ c := by
    intro hc
    obtain ⟨j, hj⟩ := hat p hc
    rw [hj] at hep hp
    rcases key4 j with rfl | rfl | rfl | rfl
    · rw [hδ01] at hep
      exact absurd (hδinj _ _ hep) (by decide)
    · rw [hδ10] at hep
      exact absurd (hδinj _ _ hep) (by decide)
    · exact D'.edge_ne _ hep
    · exact hclosed hp.symm
  have hqc : q.1 ≠ c := by
    intro hc
    obtain ⟨j, hj⟩ := hat q hc
    rw [hj] at heq hq
    rcases key4 j with rfl | rfl | rfl | rfl
    · rw [hδ01] at heq
      exact absurd (hδinj _ _ heq) (by decide)
    · rw [hδ10] at heq
      exact absurd (hδinj _ _ heq) (by decide)
    · exact hclosed heq
    · exact D'.edge_ne _ heq
  -- away from the curl and from its two arcs, pulling straight changes nothing
  have hF3 : ∀ x : D'.Dart, x.1 ≠ c → x ≠ p → x ≠ q → D'.straightened [c] x = D'.edge x := by
    intro x hx hxp hxq
    refine D'.straightened_singleton_of_fst_ne hx fun hc => ?_
    obtain ⟨j, hj⟩ := hat _ hc
    have hx' : x = D'.edge (δ j) := by rw [← hj, D'.edge_edge]
    rcases key4 j with rfl | rfl | rfl | rfl
    · exact hx (by rw [hx', hδ01, hδfst])
    · exact hx (by rw [hx', hδ10, hδfst])
    · exact hxp (hx'.trans hp.symm)
    · exact hxq (hx'.trans hq.symm)
  -- pulling straight joins the two arcs of the curl
  have hF2 : D'.straightened [c] p = q := by
    by_contra hne
    have hp'c : (D'.straightened [c] p).1 ≠ c := fun hc =>
      D'.straightened_fst_not_mem (cs := [c]) (d := p) (by simpa using hpc) (by simp [hc])
    have h3 := hF3 _ hp'c (D'.straightened_ne [c] p) hne
    rw [D'.straightened_straightened [c] p] at h3
    have h4 := congrArg D'.edge h3
    rw [D'.edge_edge] at h4
    exact hp'c (by rw [← h4, hep, hδfst])
  -- the darts of `D` in `D'`
  obtain ⟨φ, hφ⟩ : ∃ φ : D.Dart → D'.Dart, ∀ d, φ d = (f d.1, d.2 + r d.1) := ⟨_, fun _ => rfl⟩
  have hφinj : ∀ a b, φ a = φ b → a = b := fun a b hab => by
    rw [hφ, hφ] at hab
    have h1 : a.1 = b.1 := hf (congrArg Prod.fst hab)
    have h2 := congrArg Prod.snd hab
    simp only [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  have hφfst : ∀ d, (φ d).1 ≠ c := fun d => by rw [hφ]; exact hfc d.1
  have hφsurj : ∀ y : D'.Dart, y.1 ≠ c → ∃ d, φ d = y := fun y hy => by
    obtain ⟨x, hx⟩ := hsurj y.1 hy
    exact ⟨(x, y.2 - r x), by rw [hφ]; exact Prod.ext hx (sub_add_cancel y.2 (r x))⟩
  have hφedge : ∀ d, D'.straightened [c] (φ d) = φ (D.edge d) := fun d => by
    rw [hφ, hφ]
    exact hstr d.1 d.2
  obtain ⟨P, hP⟩ := hφsurj p hpc
  obtain ⟨Q, hQ⟩ := hφsurj q hqc
  have hPQ : D.edge P = Q := hφinj _ _ (by rw [← hφedge, hP, hF2, hQ])
  have hQP : D.edge Q = P := by rw [← hPQ, D.edge_edge]
  -- the matching of the darts
  have hψinj : Function.Injective
      (Sum.elim φ fun d : (Example.kinkCode positive).Dart => δ d.2) := by
    rintro (a | a) (b | b) hab
    · exact congrArg inl (hφinj a b hab)
    · exact absurd (by rw [show φ a = δ b.2 from hab, hδfst]) (hφfst a)
    · exact absurd (by rw [← show δ a.2 = φ b from hab, hδfst]) (hφfst b)
    · exact congrArg inr (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (hδinj _ _ hab))
  have hψsurj : Function.Surjective
      (Sum.elim φ fun d : (Example.kinkCode positive).Dart => δ d.2) := by
    intro y
    by_cases hy : y.1 = c
    · obtain ⟨j, hj⟩ := hat y hy
      exact ⟨inr ((0 : Fin 1), j), hj.symm⟩
    · obtain ⟨d, hd⟩ := hφsurj y hy
      exact ⟨inl d, hd⟩
  obtain ⟨ψ, hψl, hψr⟩ : ∃ ψ : D.Dart ⊕ (Example.kinkCode positive).Dart ≃ D'.Dart,
      (∀ d, ψ (inl d) = φ d) ∧ ∀ d, ψ (inr d) = δ d.2 :=
    ⟨Equiv.ofBijective _ ⟨hψinj, hψsurj⟩, fun _ => rfl, fun _ => rfl⟩
  -- the orientation of the crossing of the curl
  have hout1 : o'.out (δ 1) = !o'.out (δ 0) := by rw [← hδ01, o'.out_edge]
  have hout2 : o'.out (δ 2) = !o'.out (δ 0) := by
    have := hδopp 0
    rw [zero_add] at this
    rw [this, o'.out_opp]
  have hout3 : o'.out (δ 3) = o'.out (δ 0) := by
    have := hδopp 1
    rw [show (1 : ZMod 4) + 2 = 3 from rfl] at this
    rw [this, o'.out_opp, hout1, Bool.not_not]
  have houtδ : ∀ j, o'.out (δ j) = if j = 0 ∨ j = 3 then o'.out (δ 0) else !o'.out (δ 0) := by
    intro j
    rcases key4 j with rfl | rfl | rfl | rfl
    · rfl
    · exact hout1
    · exact hout2
    · exact hout3
  have hK1 : ∀ (A : Bool) (d : Fin 1 × ZMod 4),
      (if (Example.kinkEdge d).2 = 0 ∨ (Example.kinkEdge d).2 = 3 then A else !A) =
        !(if d.2 = 0 ∨ d.2 = 3 then A else !A) := by decide
  have hK2 : ∀ (A : Bool) (j : ZMod 4),
      (if j + 2 = 0 ∨ j + 2 = 3 then A else !A) = !(if j = 0 ∨ j = 3 then A else !A) := by
    decide
  obtain ⟨oK, hoK⟩ : ∃ oK : (Example.kinkCode positive).Orientation,
      ∀ d, oK.out d = o'.out (δ d.2) :=
    ⟨{ out := fun d => o'.out (δ d.2)
       out_edge := fun d => by
        rw [houtδ ((Example.kinkCode positive).edge d).2, houtδ d.2]
        exact hK1 _ d
       out_opp := fun d => by
        rw [houtδ ((Example.kinkCode positive).opp d).2, houtδ d.2]
        exact hK2 _ d.2
       loopDir := fun _ => false }, fun _ => rfl⟩
  -- the labels of the crossing of the curl
  have hover0 : D'.isOver (δ 0) = !positive := by
    rw [hδ, add_zero]
    exact hover
  have hoverrot : ∀ j, D'.isOver (δ (j + 1)) = !D'.isOver (δ j) := fun j => by
    rw [hδrot]
    exact D'.isOver_rot _ _
  have hK3 : ∀ (b : Bool) (j : ZMod 4),
      (if j = 0 ∨ j = 2 then !b else b) = (decide (j = 1 ∨ j = 3) == b) := by decide
  have hoverδ : ∀ d : (Example.kinkCode positive).Dart,
      D'.isOver (δ d.2) = (Example.kinkCode positive).isOver d := by
    rintro ⟨k, j⟩
    have h1 := hoverrot 0
    have h2 := hoverrot 1
    have h3 := hoverrot 2
    rw [zero_add] at h1
    rw [show (1 : ZMod 4) + 1 = 2 from rfl] at h2
    rw [show (2 : ZMod 4) + 1 = 3 from rfl] at h3
    have h4 : D'.isOver (δ j) = if j = 0 ∨ j = 2 then !positive else positive := by
      rcases key4 j with rfl | rfl | rfl | rfl <;>
        simp only [h1, h2, h3, hover0, Bool.not_not] <;> rfl
    exact h4.trans (hK3 positive j)
  have hisOverψ : ∀ u, D'.isOver (ψ u) =
      Sum.elim D.isOver (Example.kinkCode positive).isOver u := by
    rintro (d | d)
    · rw [hψl, hφ]
      exact hisOver d.1 d.2
    · rw [hψr]
      exact hoverδ d
  have hsmooth : ∀ (b : Bool) u, D'.smooth (fun _ => b) (ψ u) =
      ψ (Sum.map (D.smooth fun _ => b) ((Example.kinkCode positive).smooth fun _ => b) u) := by
    intro b u
    have hu := hisOverψ u
    rcases u with d | d
    · simp only [Sum.elim_inl] at hu
      simp only [Sum.map_inl, smooth]
      rw [hu]
      split_ifs
      · rw [hψl, hψl, hφ, hφ, add_right_comm]
      · rw [hψl, hψl, hφ, hφ, sub_add_eq_add_sub]
    · simp only [Sum.elim_inr] at hu
      simp only [Sum.map_inr, smooth]
      rw [hu]
      split_ifs
      · rw [hψr, hψr, hδ, hδ, add_assoc]
      · rw [hψr, hψr, hδ, hδ, add_sub_assoc]
  have hout : ∀ u, o'.out (ψ u) = Sum.elim o.out oK.out u := by
    rintro (d | d)
    · rw [hψl, hφ]
      exact ho d.1 d.2
    · rw [hψr]
      exact (hoK d).symm
  have hedgeinl : ∀ d, d ≠ P → d ≠ Q → D'.edge (ψ (inl d)) = ψ (inl (D.edge d)) := by
    intro d hdP hdQ
    rw [hψl, hψl, ← hφedge]
    exact (hF3 _ (hφfst d) (fun h => hdP (hφinj _ _ (h.trans hP.symm)))
      fun h => hdQ (hφinj _ _ (h.trans hQ.symm))).symm
  have hedgeinr : ∀ d : (Example.kinkCode positive).Dart, d ≠ ((0 : Fin 1), (2 : ZMod 4)) →
      d ≠ ((0 : Fin 1), (3 : ZMod 4)) →
      D'.edge (ψ (inr d)) = ψ (inr ((Example.kinkCode positive).edge d)) := by
    rintro ⟨k, j⟩ h2 h3
    have hk : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
    subst hk
    rw [hψr, hψr]
    rcases key4 j with rfl | rfl | rfl | rfl
    · exact hδ01
    · exact hδ10
    · exact absurd rfl h2
    · exact absurd rfl h3
  have hloopsK : D'.loops = D.loops + (Example.kinkCode positive).loops := by
    rw [hl', hl]
    rfl
  have hoP : o.out Q = !o.out P := by rw [← hPQ, o.out_edge]
  have hoP' : o'.out p = o.out P := by rw [← hP, hφ]; exact ho P.1 P.2
  have hoQ' : o'.out q = o.out Q := by rw [← hQ, hφ]; exact ho Q.1 Q.2
  have hout_p : o'.out (δ 2) = !o.out P := by rw [← hep, o'.out_edge, hoP']
  have hout_q : o'.out (δ 3) = !o.out Q := by rw [← heq, o'.out_edge, hoQ']
  by_cases hdir : o.out P = true
  · refine ⟨o, oK, P, ((0 : Fin 1), (3 : ZMod 4)), ψ, hdir, ?_, hloopsK, hsmooth false,
      hsmooth true, hisOverψ, hout, ?_, ?_, ?_, ?_⟩
    · rw [hoK, hout_q, hoP, hdir]
      rfl
    · intro d h1 h2
      exact hedgeinl d h1 (by rwa [hPQ] at h2)
    · intro d h1 h2
      exact hedgeinr d h2 h1
    · rw [hψl, hP, hψr]
      exact hep
    · rw [hPQ, hψl, hQ, hψr]
      exact heq
  · have hdirQ : o.out Q = true := by
      rw [hoP]
      simpa using hdir
    refine ⟨o, oK, Q, ((0 : Fin 1), (2 : ZMod 4)), ψ, hdirQ, ?_, hloopsK, hsmooth false,
      hsmooth true, hisOverψ, hout, ?_, ?_, ?_, ?_⟩
    · rw [hoK, hout_p]
      simpa using hdir
    · intro d h1 h2
      exact hedgeinl d (by rwa [hQP] at h2) h1
    · intro d h1 h2
      exact hedgeinr d h1 h2
    · rw [hψl, hQ, hψr]
      exact heq
    · rw [hQP, hψl, hP, hψr]
      exact hep

end PD

end Diagram
