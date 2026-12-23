/-
The median graph of a hyperplane.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Equivariant
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Stabiliser

/-!
# The median graph of a hyperplane

The edges dual to a hyperplane `p`, with the hyperplanes crossing `p`, form a halfspace system.
The stabiliser of `p` acts on it properly, with finitely many orbits, and its cubes have one
dimension less. This is the step of an induction on the dimension.

## Main results

* `CubeComplex.HalfspaceSystem.exists_hyperplaneSystem`
* `CubeComplex.HalfspaceSystem.exists_cube_bound`: with finitely many orbits the cubes have
  bounded dimension.
-/

open MulAction

universe u v w

namespace CubeComplex.HalfspaceSystem

variable {G : Type u} {V : Type v} {P : Type w} [Group G] [MulAction G V] [MulAction G P]
  {X : HalfspaceSystem V P}

/-- Two vertices on one side of a hyperplane, both next to it, that agree on every hyperplane
crossing it are equal. -/
theorem eq_of_side_eq_of_crosses {v w : V} {p : P} (hv : ∃ x, X.Step v p x)
    (hw : ∃ x, X.Step w p x) (hside : X.side p v = X.side p w)
    (h : ∀ q, X.Crosses p q → X.side q v = X.side q w) : v = w := by
  obtain ⟨x, hx⟩ := hv
  obtain ⟨y, hy⟩ := hw
  obtain ⟨l, hl, hnd⟩ := X.exists_geodesic v w
  cases l with
  | nil => cases hl; rfl
  | cons q l =>
    exact absurd (h q (crosses_of_carrier hx hy hside hl hnd List.mem_cons_self))
      (hl.side_ne_of_mem hnd List.mem_cons_self)

/-- With finitely many orbits of vertices the cubes of a locally finite system have bounded
dimension. -/
theorem exists_cube_bound
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    [Finite (orbitRel.Quotient G V)] (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite) :
    ∃ d : ℕ, ∀ (v : V) (Q : Finset P), (∀ q ∈ Q, ∃ w, X.Step v q w) →
      (Q : Set P).Pairwise X.Crosses → Q.card ≤ d := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun ω : orbitRel.Quotient G V =>
    {p | ∃ w, X.Step ω.out p w}.ncard).bddAbove
  refine ⟨d, fun v Q hQ _ => le_trans ?_ (hd ⟨Quotient.mk _ v, rfl⟩)⟩
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G V) v))
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (g • ·) (fun q hq => ?_) (MulAction.injective g).injOn
    (hnext _)
  obtain ⟨w, hw⟩ := hQ q hq
  exact ⟨g • w, by rw [← hg]; exact hstep g hw⟩

/-- **The median graph of a hyperplane**: the stabiliser of a hyperplane `p` acts properly and
with finitely many orbits on a system whose cubes have dimension one less. -/
theorem exists_hyperplaneSystem [Finite (orbitRel.Quotient G V)]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) {d : ℕ}
    (hdim : ∀ (v : V) (Q : Finset P), (∀ q ∈ Q, ∃ w, X.Step v q w) →
      (Q : Set P).Pairwise X.Crosses → Q.card ≤ d + 1)
    {p : P} (hp : ∃ v w, X.Step v p w) :
    ∃ (V' : Type v) (P' : Type w) (_ : MulAction (stabilizer G p) V')
      (_ : MulAction (stabilizer G p) P') (X' : HalfspaceSystem V' P'),
      (∀ (g : stabilizer G p) {v q w}, X'.Step v q w → X'.Step (g • v) (g • q) (g • w)) ∧
      Nonempty V' ∧ Finite (orbitRel.Quotient (stabilizer G p) V') ∧
      (∀ v, {q | ∃ w, X'.Step v q w}.Finite) ∧
      (∀ v : V', (stabilizer (stabilizer G p) v : Set (stabilizer G p)).Finite) ∧
      (∀ q, ∃ v w, X'.Step v q w) ∧
      ∀ (v : V') (Q : Finset P'), (∀ q ∈ Q, ∃ w, X'.Step v q w) →
        (Q : Set P').Pairwise X'.Crosses → Q.card ≤ d := by
  classical
  -- the edges dual to `p`, as classes of their ends
  let car := {v : V // ∃ w, X.Step v p w}
  let s : Setoid car :=
    { r := fun v w => v = w ∨ X.Step v.1 p w.1
      iseqv :=
        { refl := fun v => Or.inl rfl
          symm := fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm
          trans := fun {a b c} hab hbc => by
            rcases hab with rfl | hab
            · exact hbc
            rcases hbc with rfl | hbc
            · exact Or.inr hab
            exact Or.inl (Subtype.ext (hab.symm.right_unique hbc)) } }
  let V' := Quotient s
  let P' := {q : P // X.Crosses p q}
  let side' : P' → V' → Bool := fun q => Quotient.lift (fun v => X.side q.1 v.1) fun a b hab => by
    rcases hab with rfl | hab
    · rfl
    · exact hab.side_eq q.2.ne.symm
  have hrep : ∀ (c : V') (a : Bool), ∃ v : car, Quotient.mk s v = c ∧ X.side p v.1 = a := by
    intro c a
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    obtain ⟨w, hw⟩ := v.2
    by_cases ha : X.side p v.1 = a
    · exact ⟨v, rfl, ha⟩
    · refine ⟨⟨w, v.1, hw.symm⟩, Quotient.sound (Or.inr hw.symm), ?_⟩
      have := hw.side_ne
      revert this ha
      cases X.side p v.1 <;> cases X.side p w <;> cases a <;> simp
  -- differences of two classes are seen on representatives on one side
  have hstep' : ∀ {v w : car} {q : P'}, X.side p v.1 = X.side p w.1 →
      (∀ r : P', side' r (Quotient.mk s v) ≠ side' r (Quotient.mk s w) ↔ r = q) →
      X.Step v.1 q.1 w.1 := by
    intro v w q hside h r
    constructor
    · intro hr
      obtain ⟨x, hx⟩ := v.2
      obtain ⟨y, hy⟩ := w.2
      obtain ⟨l, hl, hnd⟩ := X.exists_geodesic v.1 w.1
      exact congrArg Subtype.val
        ((h ⟨r, crosses_of_carrier hx hy hside hl hnd (hl.mem_of_side_ne hr)⟩).1 hr)
    · rintro rfl
      exact (h q).2 rfl
  let X' : HalfspaceSystem V' P' :=
    { side := side'
      ext_side := by
        intro c c' h
        obtain ⟨v, rfl, hv⟩ := hrep c true
        obtain ⟨w, rfl, hw⟩ := hrep c' true
        exact congrArg _ (Subtype.ext
          (eq_of_side_eq_of_crosses v.2 w.2 (hv.trans hw.symm) fun q hq => h ⟨q, hq⟩))
      finite_separating := by
        intro c c'
        obtain ⟨v, rfl⟩ := Quotient.exists_rep c
        obtain ⟨w, rfl⟩ := Quotient.exists_rep c'
        exact (X.finite_separating v.1 w.1).preimage Subtype.val_injective.injOn
      exists_step := by
        intro c c' hne
        obtain ⟨v, rfl, hv⟩ := hrep c true
        obtain ⟨w, rfl, hw⟩ := hrep c' true
        obtain ⟨l, hl, hnd⟩ := X.exists_geodesic v.1 w.1
        obtain ⟨x, hx⟩ := v.2
        obtain ⟨y, hy⟩ := w.2
        cases l with
        | nil =>
          generalize hvv : v.1 = a, hww : w.1 = b at hl
          cases hl
          exact absurd (congrArg _ (Subtype.ext (hvv.trans hww.symm))) hne
        | cons q l =>
          have hcr : ∀ r ∈ q :: l, X.Crosses p r := fun r hr =>
            crosses_of_carrier hx hy (hv.trans hw.symm) hl hnd hr
          have hsep := hl.side_ne_of_mem hnd List.mem_cons_self
          cases hl with
          | @cons _ z _ _ _ hvz hz =>
            have hz' : ∃ x, X.Step z p x := (IsPath.cons hvz (IsPath.nil z)).exists_step_parallel
              (fun r hr => by rw [List.mem_singleton.1 hr]; exact hcr q List.mem_cons_self) hx
            refine ⟨Quotient.mk s ⟨z, hz'⟩, ⟨q, hcr q List.mem_cons_self⟩, hsep,
              fun r => (hvz r.1).trans ⟨fun e => Subtype.ext e, congrArg Subtype.val⟩⟩
      exists_square := by
        intro a b c q r hab hbc hqr
        obtain ⟨u, rfl, hu⟩ := hrep a true
        obtain ⟨v, rfl, hv⟩ := hrep b true
        obtain ⟨w, rfl, hw⟩ := hrep c true
        have hX : X.Crosses q.1 r.1 := fun i j => by
          obtain ⟨c, hc₁, hc₂⟩ := hqr i j
          obtain ⟨z, rfl⟩ := Quotient.exists_rep c
          exact ⟨z.1, hc₁, hc₂⟩
        obtain ⟨x, hx⟩ := X.exists_square u.1 v.1 w.1 q.1 r.1 (hstep' (hu.trans hv.symm) hab)
          (hstep' (hv.trans hw.symm) hbc) hX
        obtain ⟨y, hy⟩ := u.2
        have hx' : ∃ z, X.Step x p z := (IsPath.cons (show X.Step u.1 r.1 x from hx)
          (IsPath.nil x)).exists_step_parallel
            (fun t ht => by rw [List.mem_singleton.1 ht]; exact r.2) hy
        exact ⟨Quotient.mk s ⟨x, hx'⟩,
          fun t => (hx t.1).trans ⟨fun e => Subtype.ext e, congrArg Subtype.val⟩⟩ }
  -- the stabiliser acts
  have hcar : ∀ (g : stabilizer G p) (v : car), ∃ w, X.Step ((g : G) • v.1) p w := fun g v =>
    v.2.elim fun w hw => ⟨(g : G) • w, by
      have := hstep (g : G) hw
      rwa [mem_stabilizer_iff.1 g.2] at this⟩
  have hP : ∀ (g : stabilizer G p) (q : P'), X.Crosses p ((g : G) • q.1) := fun g q => by
    have := q.2.smul hstep (g : G)
    rwa [mem_stabilizer_iff.1 g.2] at this
  let _ : MulAction (stabilizer G p) V' :=
    { smul := fun g => Quotient.map (fun v => ⟨(g : G) • v.1, hcar g v⟩) fun a b hab => by
        rcases hab with rfl | hab
        · exact Or.inl rfl
        · refine Or.inr ?_
          have := hstep (g : G) hab
          rwa [mem_stabilizer_iff.1 g.2] at this
      one_smul := fun c => Quotient.inductionOn c fun v =>
        congrArg (Quotient.mk s) (Subtype.ext (one_smul G v.1))
      mul_smul := fun g k c => Quotient.inductionOn c fun v =>
        congrArg (Quotient.mk s) (Subtype.ext (mul_smul (g : G) (k : G) v.1)) }
  let _ : MulAction (stabilizer G p) P' :=
    { smul := fun g q => ⟨(g : G) • q.1, hP g q⟩
      one_smul := fun q => Subtype.ext (one_smul G q.1)
      mul_smul := fun g k q => Subtype.ext (mul_smul (g : G) (k : G) q.1) }
  have hnext' : ∀ (v : car) (q : P'), (∃ c, X'.Step (Quotient.mk s v) q c) →
      ∃ z, X.Step v.1 q.1 z := by
    rintro v q ⟨c, hc⟩
    obtain ⟨w, rfl, hw⟩ := hrep c (X.side p v.1)
    exact ⟨w.1, hstep' hw.symm hc⟩
  refine ⟨V', P', inferInstance, inferInstance, X', ?_, ?_, ?_, fun c => ?_, fun c => ?_,
    fun q => ?_, fun c Q hQ hpw => ?_⟩
  · intro g a q b hab
    obtain ⟨u, rfl, hu⟩ := hrep a true
    obtain ⟨v, rfl, hv⟩ := hrep b true
    intro t
    have h := hstep (g : G) (hstep' (hu.trans hv.symm) hab) t.1
    exact h.trans ⟨fun e => Subtype.ext e, congrArg Subtype.val⟩
  · obtain ⟨v, w, hvw⟩ := hp
    exact ⟨Quotient.mk s ⟨v, w, hvw⟩⟩
  · obtain ⟨T, hT, hTp⟩ := exists_finite_carrier_orbits (G := G) hstep hnext p
    have : Finite {t : car // t.1 ∈ T} := by
      have := hT.to_subtype
      exact Finite.of_injective (fun t => (⟨t.1.1, t.2⟩ : T))
        fun a b e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
    refine Finite.of_surjective
      (fun t : {t : car // t.1 ∈ T} => Quotient.mk (orbitRel (stabilizer G p) V') (Quotient.mk s t.1))
      fun o => ?_
    obtain ⟨c, rfl⟩ := Quotient.exists_rep o
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    obtain ⟨g, hg, t, ht, htv⟩ := hTp v.1 v.2
    have htc : ∃ w, X.Step t p w := by
      obtain ⟨w, hw⟩ := v.2
      refine ⟨g⁻¹ • w, ?_⟩
      have := hstep g⁻¹ hw
      rwa [htv, inv_smul_smul, inv_smul_eq_iff.2 (mem_stabilizer_iff.1 hg).symm] at this
    exact ⟨⟨⟨t, htc⟩, ht⟩, Quotient.sound ⟨(⟨g, hg⟩ : stabilizer G p)⁻¹,
      congrArg (Quotient.mk s) (Subtype.ext (show (g⁻¹ : G) • v.1 = t by
        rw [htv, inv_smul_smul]))⟩⟩
  · obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    refine ((hnext v.1).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
    exact fun q hq => hnext' v q hq
  · obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    obtain ⟨w, hw⟩ := v.2
    have htrans : ∀ z : V, {g : G | g • v.1 = z}.Finite := by
      intro z
      rcases Set.eq_empty_or_nonempty {g : G | g • v.1 = z} with he | ⟨g₀, hg₀⟩
      · rw [he]; exact Set.finite_empty
      refine ((hstab v.1).image (g₀ * ·)).subset fun g hg =>
        ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
      rw [SetLike.mem_coe, mem_stabilizer_iff, mul_smul, hg, ← hg₀, inv_smul_smul]
    refine (((htrans v.1).union (htrans w)).preimage (f := Subtype.val)
      Subtype.val_injective.injOn).subset fun g hg => ?_
    rcases Quotient.exact (mem_stabilizer_iff.1 hg :
      Quotient.mk s (⟨(g : G) • v.1, hcar g v⟩ : car) = Quotient.mk s v) with e | e
    · exact Or.inl (congrArg Subtype.val e)
    · exact Or.inr (e.symm.right_unique hw)
  · obtain ⟨u, ⟨x, hx⟩, y, hy⟩ := q.2.symm.exists_nextTo
    have hx' : ∃ z, X.Step x p z := (IsPath.cons hx (IsPath.nil x)).exists_step_parallel
      (fun t ht => by rw [List.mem_singleton.1 ht]; exact q.2) hy
    exact ⟨Quotient.mk s ⟨u, y, hy⟩, Quotient.mk s ⟨x, hx'⟩,
      fun t => (hx t.1).trans ⟨fun e => Subtype.ext e, congrArg Subtype.val⟩⟩
  · obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    have hpQ : p ∉ Q.image Subtype.val := fun h => by
      obtain ⟨q, -, hq⟩ := Finset.mem_image.1 h
      exact q.2.ne hq.symm
    have hb := hdim v.1 (insert p (Q.image Subtype.val)) (fun r hr => ?_) ?_
    · rw [Finset.card_insert_of_notMem hpQ,
        Finset.card_image_of_injective _ Subtype.val_injective] at hb
      omega
    · rcases Finset.mem_insert.1 hr with rfl | hr
      · exact v.2
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hr
        exact hnext' v q (hQ q hq)
    · intro a ha b hb' hne
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at ha hb'
      rcases ha with rfl | ⟨a, ha, rfl⟩ <;> rcases hb' with rfl | ⟨b, hb', rfl⟩
      · exact absurd rfl hne
      · exact b.2
      · exact a.2.symm
      · intro i j
        obtain ⟨c, h₁, h₂⟩ := hpw ha hb' (fun e => hne (congrArg Subtype.val e)) i j
        obtain ⟨z, rfl⟩ := Quotient.exists_rep c
        exact ⟨z.1, h₁, h₂⟩

end CubeComplex.HalfspaceSystem
