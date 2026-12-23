/-
A curl on a code whose darts carry the numbers of their curves.
-/
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.CurlMarking

/-!
# A curl on a numbered code

Let a code be marked on a plane diagram and let a code with one curl more have its darts numbered
compatibly, a curl that is a component by itself having the number of a curve without crossings.
Then the code with the curl is marked, with these numbers, on a diagram with the same links.

## Main results

* `Diagram.PD.erasesVia_of_curl_edges`: a code with one curl more, known by its arcs, erases to
  the code.
* `Diagram.PD.IsMarking.exists_curl_of_labels`: the diagram of the code with the curl.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {k : ℕ}

/-- **A curl known by its arcs.**  Let `Y` have one crossing `c` more than `P`, at which the darts
`0` and `1` bound a curl, and let it lie on the arc at `y`, the other arcs being those of `P`.
Then `P` is `Y` with the curl erased. -/
theorem erasesVia_of_curl_edges {P Y : PD} {f : P.Crossing → Y.Crossing} {c : Y.Crossing}
    (hinj : Function.Injective f) (hne : ∀ x, f x ≠ c) (hcover : ∀ b, b ≠ c → ∃ x, f x = b)
    (hloops : Y.loops = P.loops) (hover : ∀ a : P.Dart, Y.isOver (f a.1, a.2) = P.isOver a)
    (hcurl : Y.edge (c, 0) = (c, 1)) {y : P.Dart} (h2 : Y.edge (c, 2) = (f y.1, y.2))
    (h3 : Y.edge (c, 3) = (f (P.edge y).1, (P.edge y).2))
    (hother : ∀ a, a ≠ y → a ≠ P.edge y →
      Y.edge (f a.1, a.2) = (f (P.edge a).1, (P.edge a).2)) :
    Y.ErasesVia [c] P f fun _ => 0 := by
  have hold : ∀ a b : P.Dart, ((f a.1, a.2) : Y.Dart) = (f b.1, b.2) → a = b := fun a b e =>
    Prod.ext (hinj (congrArg (fun w : Y.Dart => w.1) e)) (congrArg (fun w : Y.Dart => w.2) e)
  have hnew : ∀ (a : P.Dart) i, ((f a.1, a.2) : Y.Dart) ≠ (c, i) := fun a i e =>
    hne a.1 (congrArg (fun w : Y.Dart => w.1) e)
  have h1 : Y.edge (c, 1) = (c, 0) := by rw [← hcurl, Y.edge_edge]
  have hy : P.edge y ≠ y := P.edge_ne y
  refine ⟨?_, hinj, fun b => ⟨fun hb x => ?_, fun hb => ?_⟩, fun x i => ?_, fun x i => ?_⟩
  · rw [← hloops]
    have z1 : ¬ Y.straightened [] (c, 0) = (c, 2) := fun e =>
      absurd (congrArg Prod.snd (hcurl.symm.trans e)) (by decide : (1 : ZMod 4) ≠ 2)
    have z2 : ¬ detach (Y.straightened []) (c, 0) (c, 2) (c, 1) = (c, 3) := by
      have e1 : ((c, 1) : Y.Dart) ≠ (c, 0) := fun e =>
        absurd (congrArg Prod.snd e) (by decide : (1 : ZMod 4) ≠ 0)
      simp [straightened, detach, h2, h1, Equiv.swap_apply_def, e1, (hnew y 1).symm, hnew y 3]
    simp only [closedStrands, if_neg z1, if_neg z2, add_zero]
  · rw [List.mem_singleton.1 hb]
    exact hne x
  · by_contra hbc
    obtain ⟨x, hx⟩ := hcover b fun e => hbc (List.mem_singleton.2 e)
    exact hb x hx
  · rw [add_zero, add_zero]
    show detach (detach Y.edge (c, 0) (c, 2)) (c, 1) (c, 3) (f (x, i).1, (x, i).2) = _
    generalize (x, i) = a
    have nc : ∀ {j j' : ZMod 4}, j ≠ j' → ((c, j) : Y.Dart) ≠ (c, j') := fun h e =>
      h (congrArg Prod.snd e)
    -- the arcs with the strand of the first two darts pulled straight
    have hE : ∀ w, detach Y.edge (c, 0) (c, 2) w =
        Equiv.swap (c, 0) (f y.1, y.2) (Y.edge (Equiv.swap (c, 0) (f y.1, y.2) w)) := fun w => by
      simp only [detach, h2]
    have e3 : detach Y.edge (c, 0) (c, 2) (c, 3) = (f (P.edge y).1, (P.edge y).2) := by
      rw [hE, Equiv.swap_apply_of_ne_of_ne (nc (by decide)) (hnew y 3).symm, h3,
        Equiv.swap_apply_of_ne_of_ne (hnew _ 0) fun e => hy (hold _ _ e)]
    have e1 : detach Y.edge (c, 0) (c, 2) (c, 1) = (f y.1, y.2) := by
      rw [hE, Equiv.swap_apply_of_ne_of_ne (nc (by decide)) (hnew y 1).symm, h1,
        Equiv.swap_apply_left]
    have ey : detach Y.edge (c, 0) (c, 2) (f y.1, y.2) = (c, 1) := by
      rw [hE, Equiv.swap_apply_right, hcurl,
        Equiv.swap_apply_of_ne_of_ne (nc (by decide)) (hnew y 1).symm]
    show Equiv.swap (c, 1) (detach Y.edge (c, 0) (c, 2) (c, 3))
      (detach Y.edge (c, 0) (c, 2) (Equiv.swap (c, 1) (detach Y.edge (c, 0) (c, 2) (c, 3))
        (f a.1, a.2))) = _
    rw [e3]
    by_cases hay : a = y
    · rw [hay, Equiv.swap_apply_of_ne_of_ne (hnew y 1) (fun e => hy (hold _ _ e).symm), ey,
        Equiv.swap_apply_left]
    by_cases hay' : a = P.edge y
    · rw [hay', P.edge_edge, Equiv.swap_apply_right, e1,
        Equiv.swap_apply_of_ne_of_ne (hnew y 1) (fun e => hy (hold _ _ e).symm)]
    rw [Equiv.swap_apply_of_ne_of_ne (hnew a 1) (fun e => hay' (hold _ _ e)), hE,
      Equiv.swap_apply_of_ne_of_ne (hnew a 0) (fun e => hay (hold _ _ e)), hother a hay hay',
      Equiv.swap_apply_of_ne_of_ne (hnew _ 0) (fun e => hay' (by
        rw [← hold _ _ e, P.edge_edge])),
      Equiv.swap_apply_of_ne_of_ne (hnew _ 1) (fun e => hay (by
        rw [← P.edge_edge a, hold _ _ e, P.edge_edge]))]
  · rw [add_zero]
    exact hover (x, i)

/-- **The plane diagram of a numbered code with a curl.**  Let the code `P` be marked on `D`, let
`Y` be `P` with a curl at `d` added, and let the darts of `Y` carry numbers that are constant
along arcs and strands and are those of the curves at the old darts; when the curl is a component
by itself let its number be that of a curve without crossings.  Then `Y` is marked with these
numbers on a diagram of every link of which `D` is a diagram. -/
theorem IsMarking.exists_curl_of_labels {P Y : PD} {o : P.Orientation} {o' : Y.Orientation}
    {D : PlaneDiagram k} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}
    (hm : P.IsMarking o D comp par)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : D.IsDiagramOf L) {d : Y.Dart} (hd : Y.edge d = Y.rot d)
    {f : P.Crossing → Y.Crossing} {r : P.Crossing → ZMod 4} (hE : Y.ErasesVia [d.1] P f r)
    (hout : ∀ z : P.Dart, o'.out (f z.1, z.2 + r z.1) = o.out z)
    {lab : Y.Dart → Fin k} (hedge : ∀ w, lab (Y.edge w) = lab w)
    (hopp : ∀ w, lab (Y.opp w) = lab w)
    (hold : ∀ z : P.Dart, lab (f z.1, z.2 + r z.1) = comp z)
    (hfree : Y.edge (Y.opp d) = Y.opp (Y.rot d) → ∀ z, comp z ≠ lab d) :
    ∃ (D' : PlaneDiagram k) (comp' : Y.Dart → Fin k) (par' : Y.Dart → ℝ),
      D'.IsDiagramOf L ∧ Y.IsMarking o' D' comp' par' ∧ ∀ w, comp' w = lab w := by
  classical
  -- the darts at the crossing of the curl lie on one component
  have hcurl : ∀ w : Y.Dart, w.1 = d.1 → Y.componentOf w = Y.componentOf d := by
    rintro ⟨c, j⟩ (rfl : c = d.1)
    have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 1 + 2 := by decide
    rcases key d.2 j with e | e | e | e <;> subst e
    · rfl
    · show Y.componentOf (Y.rot d) = _
      rw [← hd, Y.componentOf_edge]
    · show Y.componentOf (Y.opp d) = _
      rw [Y.componentOf_opp_eq]
    · show Y.componentOf (Y.opp (Y.rot d)) = _
      rw [Y.componentOf_opp_eq, ← hd, Y.componentOf_edge]
  -- an arc of `P` joins components of `Y` that coincide
  have hstep : ∀ z : P.Dart, Y.componentOf (f (P.edge z).1, (P.edge z).2 + r (P.edge z).1) =
      Y.componentOf (f z.1, z.2 + r z.1) := by
    rcases hE.curl_cases hd with ⟨-, -, he⟩ | ⟨y, hy, hy', -, he⟩
    · intro z
      rw [← he, Y.componentOf_edge]
    · have h2 : Y.componentOf (f (P.edge y).1, (P.edge y).2 + r (P.edge y).1) =
          Y.componentOf (f y.1, y.2 + r y.1) := by
        rw [← hy, ← hy', Y.componentOf_edge, Y.componentOf_edge]
        exact (hcurl (Y.opp (Y.rot d)) rfl).trans (hcurl (Y.opp d) rfl).symm
      intro z
      by_cases hz : z = y
      · rw [hz]
        exact h2
      by_cases hz' : z = P.edge y
      · rw [hz', P.edge_edge]
        exact h2.symm
      rw [← he z hz hz', Y.componentOf_edge]
  have hcomp : ∀ z z' : P.Dart, comp z = comp z' →
      Y.componentOf (f z.1, z.2 + r z.1) = Y.componentOf (f z'.1, z'.2 + r z'.1) := by
    intro z z' hzz
    refine Relation.EqvGen.rec ?_ (fun _ => rfl) (fun _ _ _ ih => ih.symm)
      (fun _ _ _ _ _ ih ih' => ih.trans ih') (hm.rel_of_comp_eq hzz)
    rintro a b (rfl | rfl)
    · exact (hstep a).symm
    · show _ = Y.componentOf (f a.1, a.2 + 2 + r a.1)
      rw [add_right_comm]
      exact (Y.componentOf_opp_eq (f a.1, a.2 + r a.1)).symm
  have hold' : ∀ w : Y.Dart, w.1 ≠ d.1 → ∃ z : P.Dart, w = (f z.1, z.2 + r z.1) := by
    intro w hw
    by_contra hne
    refine hw (List.mem_singleton.1 ((hE.2.2.1 w.1).2 fun x hx => hne ?_))
    exact ⟨(x, w.2 - r x), Prod.ext hx.symm (sub_add_cancel _ _).symm⟩
  -- so components with one number coincide
  have hinj : ∀ u v : Y.Dart, lab u = lab v → Y.componentOf u = Y.componentOf v := by
    have rep : (Y.edge (Y.opp d) = Y.opp (Y.rot d) ∧ ∀ z, comp z ≠ lab d) ∨
        ∀ u : Y.Dart, ∃ z : P.Dart,
          Y.componentOf u = Y.componentOf (f z.1, z.2 + r z.1) := by
      rcases hE.curl_cases hd with ⟨h23, -, -⟩ | ⟨y, hy, -, -, -⟩
      · exact Or.inl ⟨h23, hfree h23⟩
      · refine Or.inr fun u => ?_
        by_cases hu : u.1 = d.1
        · refine ⟨y, (hcurl u hu).trans ?_⟩
          rw [← hy, Y.componentOf_edge, Y.componentOf_opp_eq]
        · obtain ⟨z, rfl⟩ := hold' u hu
          exact ⟨z, rfl⟩
    intro u v huv
    rcases rep with ⟨-, hne⟩ | rep
    · have hcurl' : ∀ w : Y.Dart, w.1 = d.1 → lab w = lab d := fun w hw =>
        Y.eq_of_componentOf_eq lab hedge hopp (hcurl w hw)
      by_cases hu : u.1 = d.1 <;> by_cases hv : v.1 = d.1
      · rw [hcurl u hu, hcurl v hv]
      · obtain ⟨z, rfl⟩ := hold' v hv
        rw [hold, hcurl' u hu] at huv
        exact absurd huv.symm (hne z)
      · obtain ⟨z, rfl⟩ := hold' u hu
        rw [hold, hcurl' v hv] at huv
        exact absurd huv (hne z)
      · obtain ⟨z, rfl⟩ := hold' u hu
        obtain ⟨z', rfl⟩ := hold' v hv
        rw [hold, hold] at huv
        exact hcomp z z' huv
    · obtain ⟨z, hz⟩ := rep u
      obtain ⟨z', hz'⟩ := rep v
      rw [hz, hz']
      refine hcomp z z' ?_
      rw [← hold z, ← hold z', ← Y.eq_of_componentOf_eq lab hedge hopp hz, huv,
        Y.eq_of_componentOf_eq lab hedge hopp hz']
  -- a numbering of the components of `Y`
  obtain ⟨eP, -⟩ := hm.exists_componentEquiv
  have hk : Fintype.card Y.Component = k := by
    rw [Y.card_component, ← hE.numComponents_eq (List.nodup_singleton _), ← P.card_component]
    exact (Fintype.card_congr eP).trans (Fintype.card_fin k)
  let g : Quotient Y.componentSetoid → Fin k :=
    Quotient.lift lab fun a b hab => Y.eq_of_componentOf_eq lab hedge hopp (congrArg Sum.inl
      (Quotient.sound hab))
  have hg : Function.Injective g := by
    intro q q'
    induction q using Quotient.inductionOn with
    | h a =>
      induction q' using Quotient.inductionOn with
      | h b => exact fun hab => Sum.inl_injective (hinj a b hab)
  obtain ⟨e', he'⟩ : ∃ e' : Y.Component → Fin k, Function.Injective e' ∧
      ∀ w, e' (Y.componentOf w) = lab w := by
    let e₀ : Y.Component ≃ Fin k := Fintype.equivFinOfCardEq hk
    let E := ((Equiv.ofInjective (fun q => e₀ (Sum.inl q))
      (e₀.injective.comp Sum.inl_injective)).symm.trans (Equiv.ofInjective g hg)).extendSubtype
    refine ⟨fun C => E (e₀ C), E.injective.comp e₀.injective, fun w => ?_⟩
    show E (e₀ (Sum.inl (Quotient.mk Y.componentSetoid w))) = lab w
    simp only [E]
    rw [Equiv.extendSubtype_apply_of_mem _ _
      ⟨Quotient.mk Y.componentSetoid w, rfl⟩]
    simp [g]
  obtain ⟨eX, heX⟩ := hm.exists_componentEquiv
  obtain ⟨L₁, hiso, hproj⟩ := hL
  obtain ⟨D', comp', par', hiff, hm', hlab⟩ :=
    IsMarking.exists_curl_marking (X := ⟨P, o, eX, eX.injective⟩)
      (Y := ⟨Y, o', e', he'.1⟩) hm heX hproj hd hE fun z => Prod.ext (hout z)
        (((he'.2 _).trans (hold z)).trans (heX z).symm)
  exact ⟨D', comp', par', (hiff L).1 ⟨L₁, hiso, hproj⟩, hm',
    fun w => ((hlab w).symm).trans (he'.2 w)⟩

end PD

end Diagram
