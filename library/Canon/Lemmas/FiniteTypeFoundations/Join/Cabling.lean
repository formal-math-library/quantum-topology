import Canon.Lemmas.FiniteTypeFoundations.Join.KernelGluing
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GlueJoin
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.Mix
import Canon.Lemmas.StrandChord.LiftsCable

/-!
# Cabling, on spaces of diagrams

A map `f : X' → Option X` replaces the site `x` by copies of it, the sites `x'` over `x`. A
diagram goes to the sum over the ways of putting every leg on a copy of its site, the legs on a
copy keeping their order. On intervals this is the cabling of chord diagrams, on free legs it is
the replacement of a colour by the sum of its copies, and symmetrisation carries one to the other.

## Main definitions and results

* `FiniteTypeFoundations.cableSpace`: the map, on intervals or on free legs.
* `FiniteTypeFoundations.chordsToJacobi_pull`: cabling of chord diagrams.
* `FiniteTypeFoundations.intervalEquiv_cableSpace`: it commutes with the symmetrisation.
* `FiniteTypeFoundations.ofOpenSpace_cableSpace`: on free legs it is a linear change of colours.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.TangleDiagram

variable {X X' : Type} [DecidableEq X'] (f : X' → Option X)

/-- The legs of `D` put on the copies `g` of their sites. -/
def cableTangle (D : TangleDiagram X) (g : D.L → X') (hg : ∀ l, f (g l) = some (D.site l)) :
    TangleDiagram X' where
  V := D.V
  L := D.L
  graph := D.graph
  legs y := ((f y).elim [] D.legs).filter fun l => g l = y
  legs_nodup y := by
    cases f y with
    | none => exact List.nodup_nil
    | some x => exact (D.legs_nodup x).filter _
  legs_disjoint y z hyz a ha hb := hyz <| by
    have h1 : g a = y := by simpa using (List.mem_filter.mp ha).2
    have h2 : g a = z := by simpa using (List.mem_filter.mp hb).2
    exact h1.symm.trans h2
  legs_cover l := ⟨g l, List.mem_filter.mpr ⟨by rw [hg]; exact D.mem_legs_site l, by simp⟩⟩
  linked_leg := D.linked_leg

/-- The site of a leg on its copy. -/
theorem site_cableTangle (D : TangleDiagram X) (g : D.L → X')
    (hg : ∀ l, f (g l) = some (D.site l)) (l : D.L) : (cableTangle f D g hg).site l = g l :=
  (cableTangle f D g hg).site_eq_of_mem
    (List.mem_filter.mpr ⟨by rw [hg]; exact D.mem_legs_site l, by simp⟩)

/-- The class of the diagram on the copies `g`, or zero if these are no copies of the sites. -/
def cableTerm (κ' : X' → SiteKind) (D : TangleDiagram X) (g : D.L → X') :
    TangleSpace ℚ κ' :=
  open Classical in
  if hg : ∀ l, f (g l) = some (D.site l) then TangleSpace.of ℚ _ (cableTangle f D g hg) else 0

theorem cableTerm_eq (κ' : X' → SiteKind) (D : TangleDiagram X) {g : D.L → X'}
    (hg : ∀ l, f (g l) = some (D.site l)) :
    cableTerm f κ' D g = TangleSpace.of ℚ κ' (cableTangle f D g hg) :=
  dif_pos hg

theorem cableTerm_eq_zero (κ' : X' → SiteKind) (D : TangleDiagram X) {g : D.L → X'}
    (hg : ¬∀ l, f (g l) = some (D.site l)) : cableTerm f κ' D g = 0 :=
  dif_neg hg

variable [Fintype X']

/-- The sum over all ways of putting the legs on copies of their sites. -/
def cableSum (κ' : X' → SiteKind) (D : TangleDiagram X) : TangleSpace ℚ κ' :=
  ∑ g : D.L → X', cableTerm f κ' D g

variable {κ : X → SiteKind} {κ' : X' → SiteKind} (hκ : ∀ y x, f y = some x → κ' y = κ x)
  (hc : ∀ x, κ x = SiteKind.interval ∨ κ x = SiteKind.asterisk)

omit [DecidableEq X'] [Fintype X'] in
/-- The same legs at a site stay the same after a sieve. -/
theorem sameLegs_filter {c : SiteKind} (hc : c = SiteKind.interval ∨ c = SiteKind.asterisk)
    {α : Type}
    (p : α → Bool) {l l' : List α} (h : c.SameLegs l l') :
    c.SameLegs (l.filter p) (l'.filter p) := by
  rcases hc with rfl | rfl
  · exact congrArg (List.filter p) (h : l = l')
  · exact List.Perm.filter p h

include hκ hc in
/-- The sum respects the identification of diagrams. -/
theorem cableSum_iso (D E : TangleDiagram X) (h : Iso κ D E) :
    cableSum f κ' E = cableSum f κ' D := by
  obtain ⟨fV, e, hgraph, hlegs⟩ := h
  have hsite : ∀ l, E.site (e l) = D.site l := fun l =>
    E.site_eq_of_mem <| (hlegs (D.site l)).perm.mem_iff.mpr
      (List.mem_map_of_mem (D.mem_legs_site l))
  rw [cableSum, cableSum, ← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl X'))]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hval : ∀ l, (Equiv.arrowCongr e (Equiv.refl X') g) (e l) = g l := fun l => by simp
  by_cases hg : ∀ l, f (g l) = some (D.site l)
  · have hg' : ∀ l, f (Equiv.arrowCongr e (Equiv.refl X') g l) = some (E.site l) := fun l => by
      obtain ⟨l, rfl⟩ := e.surjective l
      rw [hval, hsite, hg]
    rw [cableTerm_eq f κ' E hg', cableTerm_eq f κ' D hg]
    refine TangleSpace.of_iso ⟨fV, e, hgraph, fun y => ?_⟩
    change (κ' y).SameLegs (((f y).elim [] E.legs).filter _)
      ((((f y).elim [] D.legs).filter _).map e)
    cases hy : f y with
    | none => exact SiteKind.SameLegs.of_eq _ rfl
    | some x =>
      rw [hκ y x hy]
      have h1 := sameLegs_filter (hc x)
        (fun l => decide (Equiv.arrowCongr e (Equiv.refl X') g l = y))
        (hlegs x)
      rw [List.filter_map] at h1
      simpa [Function.comp_def, hval] using h1
  · rw [cableTerm_eq_zero f κ' D hg, cableTerm_eq_zero f κ' E fun h' => hg fun l => by
      have h1 := h' (e l)
      rwa [hval, hsite] at h1]

/-- The sum respects the antisymmetry relation. -/
theorem cableSum_swapSlots (D : TangleDiagram X) (v : D.V) (i j : Fin 3) (hij : i ≠ j) :
    cableSum f κ' (D.swapSlots v i j) = -cableSum f κ' D := by
  rw [cableSum, cableSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun (g : D.L → X') _ => ?_
  by_cases hg : ∀ l, f (g l) = some (D.site l)
  · rw [cableTerm_eq f κ' D hg, cableTerm_eq f κ' (D.swapSlots v i j) (g := g) hg]
    exact TangleSpace.of_swapSlots (cableTangle f D g hg) v hij
  · rw [cableTerm_eq_zero f κ' D hg, cableTerm_eq_zero f κ' (D.swapSlots v i j) (g := g) hg,
      neg_zero]

/-- The sum respects the IHX relation. -/
theorem cableSum_ihx (D : TangleDiagram X) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    cableSum f κ' D = cableSum f κ' (D.ihxSwap v w 1 hD (by decide)) +
      cableSum f κ' (D.ihxSwap v w 2 hD (by decide)) := by
  simp only [cableSum]
  refine Eq.trans ?_ Finset.sum_add_distrib
  refine Finset.sum_congr rfl fun (g : D.L → X') _ => ?_
  by_cases hg : ∀ l, f (g l) = some (D.site l)
  · rw [cableTerm_eq f κ' D hg, cableTerm_eq f κ' (D.ihxSwap v w 1 hD (by decide)) (g := g) hg,
      cableTerm_eq f κ' (D.ihxSwap v w 2 hD (by decide)) (g := g) hg]
    exact TangleSpace.of_ihx (cableTangle f D g hg) hD hvw
  · rw [cableTerm_eq_zero f κ' D hg,
      cableTerm_eq_zero f κ' (D.ihxSwap v w 1 hD (by decide)) (g := g) hg,
      cableTerm_eq_zero f κ' (D.ihxSwap v w 2 hD (by decide)) (g := g) hg, add_zero]

include hκ in
/-- The sum respects STU: two legs next to each other on different copies may be exchanged. -/
theorem cableSum_stu (D : TangleDiagram X) (x : X) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hci : κ x = SiteKind.interval ∨ κ x = SiteKind.circle) (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    cableSum f κ' (D.fuse p q hpq) =
      cableSum f κ' D - cableSum f κ' (D.permLegs (Equiv.swap p q)) := by
  classical
  have hnd : (l₁ ++ p :: q :: l₂).Nodup := hl ▸ D.legs_nodup x
  have hpx : p ∈ D.legs x := hl ▸ List.mem_append_right _ List.mem_cons_self
  have hqx : q ∈ D.legs x :=
    hl ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hσsite : ∀ a, D.site (Equiv.swap p q a) = D.site a := fun a => by
    by_cases hap : a = p
    · rw [hap, Equiv.swap_apply_left, D.site_eq_of_mem hpx, D.site_eq_of_mem hqx]
    · by_cases haq : a = q
      · rw [haq, Equiv.swap_apply_right, D.site_eq_of_mem hpx, D.site_eq_of_mem hqx]
      · rw [Equiv.swap_apply_of_ne_of_ne hap haq]
  have hperm : ∀ a, (D.permLegs (Equiv.swap p q)).site a = D.site a := fun a => by
    refine (D.permLegs (Equiv.swap p q)).site_eq_of_mem (List.mem_map.mpr ⟨Equiv.swap p q a, ?_,
      Equiv.swap_apply_self _ _ _⟩)
    rw [← hσsite a]
    exact D.mem_legs_site _
  have hfuse : ∀ a : {a : D.L // a ≠ q}, (D.fuse p q hpq).site a = D.site a.1 := fun a =>
    (D.fuse p q hpq).site_eq_of_mem
      (List.mem_filterMap.mpr ⟨a.1, D.mem_legs_site _, dif_pos a.2⟩)
  have key : ∀ g : D.L → X',
      cableTerm f κ' D g - cableTerm f κ' (D.permLegs (Equiv.swap p q)) g =
        if g q = g p then cableTerm f κ' (D.fuse p q hpq) fun a => g a.1 else 0 := by
    intro g
    by_cases hg : ∀ a, f (g a) = some (D.site a)
    · rw [cableTerm_eq f κ' D hg, cableTerm_eq f κ' (D.permLegs (Equiv.swap p q)) (g := g)
        fun a => (hg a).trans (congrArg some (hperm a).symm)]
      by_cases hpq' : g q = g p
      · rw [if_pos hpq', cableTerm_eq f κ' (D.fuse p q hpq) (g := fun a => g a.1)
          fun a => (hg a.1).trans (congrArg some (hfuse a).symm)]
        have hσ : ∀ a, g (Equiv.swap p q a) = g a := fun a => by
          by_cases hap : a = p
          · rw [hap, Equiv.swap_apply_left, hpq']
          · by_cases haq : a = q
            · rw [haq, Equiv.swap_apply_right, hpq']
            · rw [Equiv.swap_apply_of_ne_of_ne hap haq]
        have e1 : cableTangle f (D.permLegs (Equiv.swap p q)) g
            (fun a => (hg a).trans (congrArg some (hperm a).symm)) =
              (cableTangle f D g hg).permLegs (Equiv.swap p q) := by
          refine mk_legs_congr _ (funext fun y => ?_) ..
          change (((f y).elim [] fun x => (D.legs x).map (Equiv.swap p q)).filter _) =
            (((f y).elim [] D.legs).filter _).map (Equiv.swap p q)
          cases f y with
          | none => rfl
          | some z =>
            simp only [Option.elim_some]
            exact (List.filter_map ..).trans
              (congrArg (List.map _) (List.filter_congr fun a _ => decide_eq_decide.mpr
                (Eq.congr_left (hσ a))))
        have e2 : (cableTangle f D g hg).fuse p q hpq =
            cableTangle f (D.fuse p q hpq) (fun a => g a.1)
              (fun a => (hg a.1).trans (congrArg some (hfuse a).symm)) := by
          refine mk_legs_congr _ (funext fun y => ?_) ..
          change (((f y).elim [] D.legs).filter _).filterMap
              (fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : D.L // a ≠ q}) else none) =
            ((f y).elim [] fun x => (D.legs x).filterMap
              fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : D.L // a ≠ q}) else none).filter
                fun a => g a.1 = y
          cases f y with
          | none => rfl
          | some z =>
            simp only [Option.elim_some]
            rw [List.filterMap_filter, List.filter_filterMap]
            refine List.filterMap_congr fun a _ => ?_
            by_cases ha : a = q
            · simp [ha]
            · by_cases hy : g a = y <;> simp [ha, hy, Option.filter]
        have hlegs : (cableTangle f D g hg).legs (g p) =
            (l₁.filter fun a => g a = g p) ++ p :: q :: (l₂.filter fun a => g a = g p) := by
          change ((f (g p)).elim [] D.legs).filter _ = _
          rw [hg, D.site_eq_of_mem hpx, Option.elim_some, hl, List.filter_append,
            List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simpa using hpq')]
        rw [e1, ← e2]
        exact (TangleSpace.of_stu (cableTangle f D g hg) hpq
          ((hκ (g p) x ((hg p).trans (congrArg some (D.site_eq_of_mem hpx)))).symm ▸ hci)
            hlegs).symm
      · rw [if_neg hpq']
        refine sub_eq_zero.mpr (congrArg _ ?_)
        refine mk_legs_congr _ (funext fun y => ?_) ..
        change ((f y).elim [] D.legs).filter (fun l : D.L => decide (g l = y)) =
          ((f y).elim [] fun x => (D.legs x).map (Equiv.swap p q)).filter
            fun l : D.L => decide (g l = y)
        cases f y with
        | none => rfl
        | some z =>
          simp only [Option.elim_some]
          by_cases hz : z = x
          · subst hz
            obtain ⟨-, h2, hdis⟩ := List.nodup_append.mp hnd
            rw [List.nodup_cons, List.nodup_cons] at h2
            have h1 : l₁.map (Equiv.swap p q) = l₁ := TangleDiagram.map_eq_self fun a ha =>
              Equiv.swap_apply_of_ne_of_ne (hdis a ha p (by simp)) (hdis a ha q (by simp))
            have h3 : l₂.map (Equiv.swap p q) = l₂ := TangleDiagram.map_eq_self fun a ha =>
              Equiv.swap_apply_of_ne_of_ne (fun e => h2.1 (List.mem_cons_of_mem _ (e ▸ ha)))
                (fun e => h2.2.1 (e ▸ ha))
            rw [hl, List.map_append, List.map_cons, List.map_cons, h1, h3, Equiv.swap_apply_left,
              Equiv.swap_apply_right, List.filter_append, List.filter_append]
            congr 1
            by_cases hp : g p = y
            · have hq : ¬ g q = y := fun hq => hpq' (hq.trans hp.symm)
              simp [hp, hq]
            · by_cases hq : g q = y <;> simp [hp, hq]
          · refine congrArg (List.filter _) (TangleDiagram.map_eq_self fun a ha => ?_).symm
            exact Equiv.swap_apply_of_ne_of_ne
              (fun e => D.legs_disjoint z x hz (e ▸ ha) hpx)
              (fun e => D.legs_disjoint z x hz (e ▸ ha) hqx)
    · rw [cableTerm_eq_zero f κ' D hg, cableTerm_eq_zero f κ' (D.permLegs (Equiv.swap p q)) (g := g)
        fun h => hg fun a => (h a).trans (congrArg some (hperm a)), sub_zero]
      split_ifs with hpq'
      · refine (cableTerm_eq_zero f κ' (D.fuse p q hpq) fun h => hg fun a => ?_).symm
        by_cases ha : a = q
        · rw [ha, hpq', D.site_eq_of_mem hqx, ← D.site_eq_of_mem hpx]
          exact (h ⟨p, hpq⟩).trans (congrArg some (hfuse _))
        · exact (h ⟨a, ha⟩).trans (congrArg some (hfuse _))
      · rfl
  simp only [cableSum]
  refine Eq.trans ?_ (Finset.sum_sub_distrib (s := Finset.univ)
    (fun g : D.L → X' => cableTerm f κ' D g)
    fun g => cableTerm f κ' (D.permLegs (Equiv.swap p q)) g)
  rw [Finset.sum_congr rfl fun g _ => key g]
  refine Eq.symm ((Fintype.sum_equiv
    (Equiv.piSplitAt q fun _ => X' : (D.L → X') ≃ X' × ((D.fuse p q hpq).L → X')) _
    (fun z : X' × ((D.fuse p q hpq).L → X') =>
      if z.1 = z.2 (⟨p, hpq⟩ : {a : D.L // a ≠ q}) then cableTerm f κ' (D.fuse p q hpq) z.2 else 0)
    (fun g => rfl)).trans ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => by simp

/-- **Cabling of diagrams**, on intervals or on free legs. -/
def cableSpace : TangleSpace ℚ κ →ₗ[ℚ] TangleSpace ℚ κ' :=
  TangleSpace.lift (cableSum f κ') (cableSum_iso f hκ hc) (cableSum_swapSlots f) (cableSum_ihx f)
    (fun D s l₁ l₂ p q hpq hs hl => cableSum_stu f hκ D s l₁ l₂ p q hpq hs hl)
    (fun _ s _ hs _ => by rcases hc s with h | h <;> rw [h] at hs <;> cases hs)

theorem cableSpace_of (D : TangleDiagram X) :
    cableSpace f hκ hc (TangleSpace.of ℚ _ D) = cableSum f κ' D :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- Cabling keeps the degree. -/
theorem cableSpace_mem_degreePart {d : ℕ} {u : TangleSpace ℚ κ}
    (hu : u ∈ TangleSpace.degreePart ℚ κ d) :
    cableSpace f hκ hc u ∈ TangleSpace.degreePart ℚ κ' d := by
  refine (Submodule.span_le (p := (TangleSpace.degreePart ℚ κ' d).comap
    (cableSpace f hκ hc))).mpr ?_ hu
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, cableSpace_of]
  refine Submodule.sum_mem _ fun g _ => ?_
  by_cases hg : ∀ l, f (g l) = some (D.site l)
  · rw [cableTerm_eq f κ' D hg]
    exact Submodule.subset_span ⟨_, hD, rfl⟩
  · rw [cableTerm_eq_zero f κ' D hg]
    exact Submodule.zero_mem _

/-- Cabling of open diagrams. -/
abbrev openCabling :
    TangleSpace ℚ (fun _ : X => SiteKind.asterisk) →ₗ[ℚ]
      TangleSpace ℚ (fun _ : X' => SiteKind.asterisk) :=
  cableSpace f (fun _ _ _ => rfl) fun _ => Or.inr rfl

omit [DecidableEq X'] [Fintype X'] in
/-- The copies of intervals are intervals. -/
theorem skeletonKinds_copy (y : X') (x : X) (_ : f y = some x) :
    skeletonKinds (fun _ : X' => false) y = skeletonKinds (fun _ : X => false) x :=
  rfl

omit [DecidableEq X'] [Fintype X'] in
/-- A skeleton of intervals has no other sites. -/
theorem skeletonKinds_interval_or_asterisk (x : X) :
    skeletonKinds (fun _ : X => false) x = SiteKind.interval ∨
      skeletonKinds (fun _ : X => false) x = SiteKind.asterisk :=
  Or.inl rfl

/-- Cabling on the skeleton of intervals. -/
abbrev intervalCabling :
    TangleSpace ℚ (skeletonKinds fun _ : X => false) →ₗ[ℚ]
      TangleSpace ℚ (skeletonKinds fun _ : X' => false) :=
  cableSpace f (skeletonKinds_copy f) skeletonKinds_interval_or_asterisk

section symmetrization

variable [Fintype X] [DecidableEq X]

omit [Fintype X'] [DecidableEq X'] [DecidableEq X] in
/-- Renamings that keep the sites keep them. -/
theorem site_permLegs_symm {D : TangleDiagram X} {π : Equiv.Perm D.L}
    (hπ : π ∈ legPerms D (Finset.univ : Finset X).toList) (a : D.L) :
    (D.permLegs π.symm).site a = D.site a := by
  refine (D.permLegs π.symm).site_eq_of_mem (List.mem_map.mpr ⟨π a, ?_, π.symm_apply_apply a⟩)
  have := D.mem_legs_site (π a)
  rwa [(mem_legPerms.mp hπ a).1] at this

omit [Fintype X'] [DecidableEq X'] in
/-- The number of the orderings of all legs. -/
theorem card_legPerms_mul (D : TangleDiagram X) :
    (∏ x, ((D.numLegs x).factorial : ℚ)⁻¹) *
      (legPerms D (Finset.univ : Finset X).toList).card = 1 := by
  have h := sum_map_reorderings (fun _ => (1 : ℚ)) (D := D)
    (Finset.nodup_toList (Finset.univ : Finset X))
  rw [List.map_const', List.sum_replicate, length_reorderings, Finset.prod_map_toList,
    Finset.sum_const, nsmul_one, nsmul_one] at h
  rw [← h, Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun x _ =>
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

omit [Fintype X'] [Fintype X] [DecidableEq X] in
/-- The orderings of a copy average those of the legs. -/
theorem permLegs_cableTangle {D : TangleDiagram X} (g : D.L → X') {π h : Equiv.Perm D.L}
    (hgh : ∀ a, g (h a) = g a) (hg : ∀ l, f (g l) = some ((D.permLegs π.symm).site l))
    (hg' : ∀ l, f (g l) = some ((D.permLegs (π * h).symm).site l)) :
    (cableTangle f (D.permLegs π.symm) g hg).permLegs h.symm =
      cableTangle f (D.permLegs (π * h).symm) g hg' := by
  refine mk_legs_congr _ (funext fun y => ?_) ..
  change (((f y).elim [] fun x => (D.legs x).map π.symm).filter
      fun l : D.L => decide (g l = y)).map h.symm =
    ((f y).elim [] fun x => (D.legs x).map (π * h).symm).filter fun l : D.L => decide (g l = y)
  cases f y with
  | none => rfl
  | some x =>
    have hh : ∀ a, g (h.symm a) = g a := fun a => by
      have := hgh (h.symm a)
      rwa [h.apply_symm_apply, eq_comm] at this
    rw [Option.elim_some, Option.elim_some, show (D.legs x).map (π * h).symm =
      ((D.legs x).map π.symm).map h.symm from (List.map_map (g := ⇑h.symm) (f := ⇑π.symm)
        (l := D.legs x)).symm]
    refine (Eq.trans (List.filter_map (f := ⇑h.symm) (p := fun l : D.L => decide (g l = y))
      (l := (D.legs x).map π.symm)) ?_).symm
    exact congrArg (List.map _) (List.filter_congr fun a _ => decide_eq_decide.mpr
      (Eq.congr_left (hh a)))

/-- **Cabling commutes with the symmetrisation.** -/
theorem intervalEquiv_cableSpace (u : TangleSpace ℚ (fun _ : X => SiteKind.asterisk)) :
    intervalEquiv (openCabling f u) = intervalCabling f (intervalEquiv u) := by
  induction u using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    set G := legPerms D (Finset.univ : Finset X).toList with hG
    have hmul : ∀ π ∈ G, ∀ h : Equiv.Perm D.L, (∀ a, D.site (h a) = D.site a) → π * h ∈ G :=
      fun π hπ h hh => mem_legPerms.mpr fun a => ⟨by
        rw [Equiv.Perm.mul_apply, (mem_legPerms.mp hπ _).1, hh],
        fun hx => absurd (Finset.mem_toList.mpr (Finset.mem_univ _)) hx⟩
    rw [cableSpace_of, intervalEquiv_of, map_smul, map_sum]
    simp only [cableSpace_of, cableSum, map_sum]
    refine Eq.trans ?_ (congrArg ((∏ x, ((D.numLegs x).factorial : ℚ)⁻¹) • ·)
      (Finset.sum_comm (s := G) (t := (Finset.univ : Finset (D.L → X')))
        (f := fun (π : Equiv.Perm D.L) (g : D.L → X') =>
          cableTerm f (skeletonKinds fun _ : X' => false) (D.permLegs π.symm) g))).symm
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun (g : D.L → X') _ => ?_
    by_cases hg : ∀ a, f (g a) = some (D.site a)
    · have hgπ : ∀ π ∈ G, ∀ a, f (g a) = some ((D.permLegs (Equiv.symm π)).site a) :=
        fun π hπ a => (hg a).trans (congrArg some (site_permLegs_symm hπ a).symm)
      set J := cableTangle f D g hg with hJ
      set H : Finset (Equiv.Perm D.L) := legPerms J (Finset.univ : Finset X').toList with hH
      have hgh : ∀ h ∈ H, ∀ a : D.L, g (h a) = g a := fun h hh a =>
        ((site_cableTangle f D g hg (h a)).symm.trans (mem_legPerms.mp hh a).1).trans
          (site_cableTangle f D g hg a)
      have hhsite : ∀ h ∈ H, ∀ a, D.site (h a) = D.site a := fun h hh a =>
        Option.some_injective _ (((hg _).symm.trans (congrArg f (hgh h hh a))).trans (hg a))
      -- each ordering of the legs gives the class of `J` after averaging over those of the copies
      have hterm : ∀ π ∈ G, intervalEquiv (TangleSpace.of ℚ (fun _ : X' => SiteKind.asterisk) J) =
          (∏ y, ((J.numLegs y).factorial : ℚ)⁻¹) •
            ∑ h ∈ H,
              cableTerm f (skeletonKinds fun _ : X' => false) (D.permLegs (π * h).symm) g := by
        intro π hπ
        have hiso : TangleSpace.of ℚ (fun _ : X' => SiteKind.asterisk)
            (cableTangle f (D.permLegs π.symm) g (hgπ π hπ)) =
              TangleSpace.of ℚ (fun _ : X' => SiteKind.asterisk) J := by
          refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair
            (D := J) (E := cableTangle f (D.permLegs π.symm) g (hgπ π hπ))
            (Equiv.refl D.V) (Equiv.refl D.L) (fun a => ?_) fun y => ?_)
          · have hid : ∀ z : HalfEdge D.V D.L,
                halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) z = z := fun z => by
              rcases z with ⟨_, _⟩ | _ <;> rfl
            exact (congrArg D.graph.pair (hid a)).trans (hid _).symm
          change (((f y).elim [] fun x => (D.legs x).map π.symm).filter _).Perm
            ((((f y).elim [] D.legs).filter _).map id)
          rw [List.map_id]
          cases f y with
          | none => exact List.Perm.refl _
          | some x => exact (map_legs_perm (symm_mem_legPerms hπ) x).filter _
        rw [← hiso, intervalEquiv_of]
        have hlegs : legPerms (cableTangle f (D.permLegs π.symm) g (hgπ π hπ))
            (Finset.univ : Finset X').toList = H := Finset.ext fun (h : Equiv.Perm D.L) => by
          refine mem_legPerms.trans (Iff.trans ?_ mem_legPerms.symm)
          refine forall_congr' fun a => ?_
          have e : ∀ b : D.L, (cableTangle f (D.permLegs π.symm) g (hgπ π hπ)).site b = J.site b :=
            fun b => (site_cableTangle f (D.permLegs π.symm) g (hgπ π hπ) b).trans
              (site_cableTangle f D g hg b).symm
          exact and_congr (Iff.of_eq (congrArg₂ Eq (e _) (e _)))
            (imp_congr_left (not_congr (Iff.of_eq (congrArg (· ∈ _) (e a)))))
        have hnum : ∀ y, (cableTangle f (D.permLegs π.symm) g (hgπ π hπ)).numLegs y =
            J.numLegs y := fun y => by
          change (((f y).elim [] fun x => (D.legs x).map π.symm).filter _).length =
            (((f y).elim [] D.legs).filter _).length
          cases f y with
          | none => rfl
          | some x => exact ((map_legs_perm (symm_mem_legPerms hπ) x).filter _).length_eq
        simp only [hnum]
        refine congrArg _ (Finset.sum_congr hlegs fun (h : Equiv.Perm D.L) hh => ?_)
        have hm := hgπ (π * h) (hmul π hπ h (hhsite h hh))
        exact (congrArg (TangleSpace.of ℚ _)
          (permLegs_cableTangle f g (hgh h hh) (hgπ π hπ) hm)).trans
            (cableTerm_eq f _ (D.permLegs (π * h).symm) (g := g) hm).symm
      rw [cableTerm_eq f _ D hg]
      have hcount : ∀ h ∈ H,
          ∑ π ∈ G, cableTerm f (skeletonKinds fun _ : X' => false) (D.permLegs (π * h).symm) g =
          ∑ π ∈ G, cableTerm f (skeletonKinds fun _ : X' => false) (D.permLegs π.symm) g :=
          fun h hh => by
        refine Finset.sum_bij' (fun π _ => π * h) (fun π _ => π * h⁻¹)
          (fun π hπ => hmul π hπ h (hhsite h hh)) (fun π hπ => hmul π hπ h⁻¹ fun a => ?_)
          (fun π _ => mul_inv_cancel_right π h) (fun π _ => inv_mul_cancel_right π h)
          fun π _ => rfl
        have := hhsite h hh (h⁻¹ a)
        rwa [show h (h⁻¹ a) = a from h.apply_symm_apply a, eq_comm] at this
      have h1 : (G.card : ℚ) •
          intervalEquiv (TangleSpace.of ℚ (fun _ : X' => SiteKind.asterisk) J) =
          ∑ π ∈ G, cableTerm f (skeletonKinds fun _ : X' => false) (D.permLegs π.symm) g := by
        rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const, Finset.sum_congr rfl hterm,
          ← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl hcount, Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        exact (congrArg (· • _) (card_legPerms_mul J)).trans (one_smul _ _)
      rw [← h1, smul_smul, hG, card_legPerms_mul, one_smul]
    · rw [cableTerm_eq_zero f _ D hg, map_zero,
        Finset.sum_eq_zero fun π hπ => cableTerm_eq_zero f _ (D.permLegs π.symm) (g := g)
          fun h => hg fun a => (h a).trans (congrArg some (site_permLegs_symm hπ a)),
        smul_zero]

end symmetrization

/-- **Free legs on copies are a linear change of colours.** -/
theorem ofOpenSpace_cableSpace [DecidableEq X]
    (u : TangleSpace ℚ (fun _ : X => SiteKind.asterisk)) :
    ofOpenSpace X' (openCabling f u) =
      DiagramSpace.mix (fun x y => if f y = some x then (1 : ℚ) else 0) (ofOpenSpace X u) := by
  induction u using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    rw [cableSpace_of, ofOpenSpace_of, cableSum, map_sum]
    rw [show ∀ (M : X → X' → ℚ), DiagramSpace.mix M (DiagramSpace.of ℚ D.graph D.site) =
      DiagramSpace.mixHom M (DiagramSpace.of ℚ D.graph D.site) from fun _ => rfl]
    rw [DiagramSpace.mixHom_of]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : ∀ a, f (g a) = some (D.site a)
    · rw [cableTerm_eq f _ D hg, ofOpenSpace_of,
        Finset.prod_eq_one fun a _ => if_pos (hg a), one_smul]
      exact congrArg (DiagramSpace.of ℚ D.graph) (funext (site_cableTangle f D g hg))
    · rw [cableTerm_eq_zero f _ D hg, map_zero]
      obtain ⟨a, ha⟩ := not_forall.mp hg
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha), zero_smul]

section chords

open StrandChord StrandChord.Diagram

variable [DecidableEq X]

/-- An end point moved to the copy chosen for it, at its height. -/
def copyKey (T : Finset (Sym2 (X × ℕ))) (g : {z // z ∈ Raw.points T} → X')
    (z : {z // z ∈ Raw.points T}) : X' × ℕ :=
  (g z, z.1.2)

/-- The chords over `T` given by a choice of a copy for every end point. -/
def copyChords (T : Finset (Sym2 (X × ℕ))) (g : {z // z ∈ Raw.points T} → X') :
    Finset (Sym2 (X' × ℕ)) :=
  Finset.univ.image fun z => s(copyKey T g z, copyKey T g (partner z))

omit [Fintype X'] in
/-- Its end points are the moved ones. -/
theorem exists_copyKey_eq {T : Finset (Sym2 (X × ℕ))} {g : {z // z ∈ Raw.points T} → X'}
    {w : X' × ℕ} (hw : w ∈ Raw.points (copyChords T g)) : ∃ z, copyKey T g z = w := by
  obtain ⟨d, hd, hwd⟩ := Raw.mem_points.mp hw
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hd
  rcases Sym2.mem_iff.mp hwd with rfl | rfl
  exacts [⟨z, rfl⟩, ⟨partner z, rfl⟩]

omit [DecidableEq X'] [Fintype X'] in
/-- Different end points go to different points. -/
theorem copyKey_injective {T : Finset (Sym2 (X × ℕ))} {g : {z // z ∈ Raw.points T} → X'}
    (hg : ∀ z, f (g z) = some z.1.1) : Function.Injective (copyKey T g) := fun a b h => by
  rw [copyKey, copyKey, Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext (Option.some_injective _
    (((hg a).symm.trans (congrArg f h.1)).trans (hg b))) h.2)

/-- These chords lie over `T`. -/
theorem copyChords_mem_rawLifts {T : Finset (Sym2 (X × ℕ))} (hT : Raw.IsValid T)
    {g : {z // z ∈ Raw.points T} → X'} (hg : ∀ z, f (g z) = some z.1.1) :
    copyChords T g ∈ rawLifts f T := by
  have hmap : ∀ z, Sym2.map (Prod.map f id) s(copyKey T g z, copyKey T g (partner z)) =
      Sym2.map (Prod.map some id) s(z.1, (partner z).1) := fun z => by
    simp only [Sym2.map_mk, copyKey, Prod.map_apply, hg, id_eq]
    rfl
  have himg : (copyChords T g).image (Sym2.map (Prod.map f id)) =
      T.image (Sym2.map (Prod.map some id)) := by
    ext e
    simp only [copyChords, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, mk_partner_mem z, (hmap z).symm⟩
    · rintro ⟨d, hd, rfl⟩
      induction d using Sym2.ind with
      | _ a b =>
        have ha : a ∈ Raw.points T := Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_left a b⟩
        have hb : b ∈ Raw.points T := Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_right a b⟩
        refine ⟨_, ⟨⟨a, ha⟩, rfl⟩, ?_⟩
        rw [hmap, partner_eq hT (z := ⟨a, ha⟩) (w := ⟨b, hb⟩) hd]
  have hinj : Set.InjOn (Sym2.map (Prod.map f id))
      (copyChords T g : Set (Sym2 (X' × ℕ))) := by
    intro e he e' he' h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he')
    rw [hmap, hmap] at h
    have h' := Sym2.map.injective
      (Function.Injective.prodMap (Option.some_injective X) Function.injective_id) h
    rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [Subtype.ext h1]
    · obtain rfl := Subtype.ext h1
      rw [partner_involutive hT b]
      exact Sym2.eq_swap
  rw [mem_rawLifts]
  refine ⟨?_, himg⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_image_of_injective _
    (Sym2.map.injective (Function.Injective.prodMap (Option.some_injective X)
      Function.injective_id))]

/-- The chords over `T` are the choices of a copy for every end point. -/
theorem sum_rawLifts {M : Type*} [AddCommMonoid M] {T : Finset (Sym2 (X × ℕ))}
    (hT : Raw.IsValid T) (F : Finset (Sym2 (X' × ℕ)) → M) :
    ∑ S ∈ rawLifts f T, F S =
      ∑ g : {z // z ∈ Raw.points T} → X' with ∀ z, f (g z) = some z.1.1,
        F (copyChords T g) := by
  symm
  refine Finset.sum_bij (fun g _ => copyChords T g)
    (fun g hg => copyChords_mem_rawLifts f hT (Finset.mem_filter.mp hg).2)
    (fun g hg g' hg' h => ?_) (fun S hS => ?_) (fun g _ => rfl)
  · rw [Finset.mem_filter] at hg hg'
    funext z
    have h1 : copyKey T g z ∈ Raw.points (copyChords T g') := h ▸
      Raw.mem_points.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ z), Sym2.mem_mk_left _ _⟩
    obtain ⟨a, haz⟩ := exists_copyKey_eq h1
    rw [copyKey, copyKey, Prod.mk.injEq] at haz
    obtain rfl : a = z := Subtype.ext (Prod.ext
      (Option.some_injective _ (((hg'.2 a).symm.trans (congrArg f haz.1)).trans (hg.2 z))) haz.2)
    exact haz.1.symm
  · have hex : ∀ z : {z // z ∈ Raw.points T}, ∃ w ∈ Raw.points S,
        Prod.map f id w = Prod.map some id z.1 := by
      rintro ⟨z, hz⟩
      obtain ⟨d, hd, hzd⟩ := Raw.mem_points.mp hz
      obtain ⟨e, he, hed⟩ := exists_over_of_mem f hS hd
      have hm : Prod.map some id z ∈ Sym2.map (Prod.map f id) e := by
        rw [hed]
        exact Sym2.mem_map.mpr ⟨z, hzd, rfl⟩
      obtain ⟨w, hw, hwz⟩ := Sym2.mem_map.mp hm
      exact ⟨w, Raw.mem_points.mpr ⟨e, he, hw⟩, hwz⟩
    choose w hw hwz using hex
    have hg : ∀ z, f (w z).1 = some z.1.1 := fun z => congrArg Prod.fst (hwz z)
    have hkey : ∀ z, copyKey T (fun z => (w z).1) z = w z := fun z =>
      Prod.ext rfl (congrArg Prod.snd (hwz z)).symm
    refine ⟨fun z => (w z).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, ?_⟩
    refine (Finset.eq_of_subset_of_card_le (fun e he => ?_) ?_).symm
    · obtain ⟨d, hd, hde⟩ := exists_of_mem_rawLifts f hS he
      have hpt : ∀ (z : {z // z ∈ Raw.points T}) (u : X' × ℕ), u ∈ Raw.points S →
          Prod.map some id z.1 = Prod.map f id u → w z = u := fun z u hu hzu =>
        injOn_points_of_mem_rawLifts f hT hS (Finset.mem_coe.mpr (hw z)) (Finset.mem_coe.mpr hu)
          ((hwz z).trans hzu)
      induction e using Sym2.ind with
      | _ u v =>
        induction d using Sym2.ind with
        | _ a b =>
          have ha : a ∈ Raw.points T := Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_left a b⟩
          have hb : b ∈ Raw.points T := Raw.mem_points.mpr ⟨_, hd, Sym2.mem_mk_right a b⟩
          have hu : u ∈ Raw.points S := Raw.mem_points.mpr ⟨_, he, Sym2.mem_mk_left u v⟩
          have hv : v ∈ Raw.points S := Raw.mem_points.mpr ⟨_, he, Sym2.mem_mk_right u v⟩
          refine Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, ?_⟩
          rw [partner_eq hT (z := ⟨a, ha⟩) (w := ⟨b, hb⟩) hd, hkey, hkey]
          rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hde
          rw [Sym2.eq_iff]
          rcases hde with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hpt ⟨a, ha⟩ u hu h1, hpt ⟨b, hb⟩ v hv h2⟩
          · exact Or.inr ⟨hpt ⟨a, ha⟩ v hv h1, hpt ⟨b, hb⟩ u hu h2⟩
    · rw [((mem_rawLifts f).mp (copyChords_mem_rawLifts f hT hg)).1, ((mem_rawLifts f).mp hS).1]

/-- The site of an end point is its strand. -/
theorem site_chordTangle (D : StrandChord.Diagram X) (z : {z // z ∈ Raw.points D.chords}) :
    (chordTangle D).site z = z.1.1 :=
  (chordTangle D).site_eq_of_mem
    ((mem_sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1)).mpr rfl)

/-- The diagram of a lifting is the diagram on copies. -/
theorem cableTangle_chordTangle_iso (D : StrandChord.Diagram X)
    (g : {z // z ∈ Raw.points D.chords} → X') (hg : ∀ z, f (g z) = some z.1.1) :
    TangleDiagram.Iso (fun _ : X' => SiteKind.interval)
      (cableTangle f (chordTangle D) g
        fun z => (hg z).trans (congrArg some (site_chordTangle D z).symm))
      (chordTangle (StrandChord.Diagram.ofRaw (copyChords D.chords g))) := by
  have hinj := copyKey_injective f hg
  refine TangleDiagram.Iso.trans ?_ (chordTangle_ofRaw_iso (partner_involutive D.isValid_chords)
    (partner_ne D.isValid_chords) hinj
    (isValid_of_mem_rawLifts f D.isValid_chords (copyChords_mem_rawLifts f D.isValid_chords hg))
    (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) (fun z hz => exists_copyKey_eq hz) _)
  refine TangleDiagram.Iso.of_pair
    (D := cableTangle f (chordTangle D) g
      fun z => (hg z).trans (congrArg some (site_chordTangle D z).symm))
    (E := placedTangle (copyKey D.chords g) partner (partner_involutive D.isValid_chords)
      (partner_ne D.isValid_chords))
    (Equiv.refl (Fin 0)) (Equiv.refl _) ?_ fun x => ?_
  · rintro (⟨v, _⟩ | (a : {z // z ∈ Raw.points D.chords}))
    · exact v.elim0
    · rfl
  · change sortByHeight (copyKey D.chords g) x = (((f x).elim []
      (sortByHeight fun z : {z // z ∈ Raw.points D.chords} => z.1)).filter
        fun z : {z // z ∈ Raw.points D.chords} => decide (g z = x)).map id
    rw [List.map_id]
    cases hx : f x with
    | none =>
      refine List.eq_nil_iff_forall_not_mem.mpr fun z hz => ?_
      have h1 := hg z
      rw [show g z = x from (mem_sortByHeight (copyKey D.chords g)).mp hz, hx] at h1
      cases h1
    | some j =>
      refine eq_of_increasing (key := copyKey D.chords g) (pairwise_sortByHeight hinj x)
        ((pairwise_sortByHeight Subtype.val_injective j).filter _) fun z => ?_
      rw [mem_sortByHeight, Option.elim_some, List.mem_filter, mem_sortByHeight]
      refine ⟨fun hz => ⟨?_, decide_eq_true hz⟩, fun hz => of_decide_eq_true hz.2⟩
      have h1 := hg z
      rw [show g z = x from hz, hx] at h1
      exact (Option.some_injective _ h1).symm

/-- **Cabling of chord diagrams is cabling of diagrams.** -/
theorem chordsToJacobi_pull (a : ChordAlgebra ℚ X) :
    chordsToJacobi ℚ (fun _ : X' => false) (ChordAlgebra.pull ℚ f a) =
      intervalCabling f (chordsToJacobi ℚ (fun _ : X => false) a) := by
  induction a using ChordAlgebra.induction_smul_of with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of r D =>
    rw [map_smul, map_smul, map_smul, map_smul, ChordAlgebra.pull_of, map_multiset_sum,
      Multiset.map_map, sum_map_lifts f D]
    refine congrArg (r • ·) ?_
    simp only [Function.comp_apply, chordsToJacobi_of]
    refine Eq.trans ?_ (cableSpace_of f _ _ (chordTangle D)).symm
    rw [sum_rawLifts f D.isValid_chords _, Finset.sum_filter]
    refine Finset.sum_congr rfl fun (g : {z // z ∈ Raw.points D.chords} → X') _ => ?_
    by_cases hg : ∀ z : {z // z ∈ Raw.points D.chords}, f (g z) = some z.1.1
    · rw [if_pos hg, cableTerm_eq f _ (chordTangle D) (g := g)
        fun z => (hg z).trans (congrArg some (site_chordTangle D z).symm)]
      exact TangleSpace.of_iso (cableTangle_chordTangle_iso f D g hg)
    · rw [if_neg hg, cableTerm_eq_zero f _ (chordTangle D) (g := g)
        fun h => hg fun z => (h z).trans (congrArg some (site_chordTangle D z))]

end chords

end FiniteTypeFoundations

end
