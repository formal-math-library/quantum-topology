/-
The networks of layouts are assembled as the prescription asks.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Layout

/-!
# The rules of assembly for layouts

The ribbons of the network of a layout are the segments and the inner ribbons of the pieces; the
coupons have the shapes of their kinds and their ribbons run where the prescription asks.

## Main results

* `DefectTQFT.FRS.Layout.isAssembled`: the rules of assembly.
* `DefectTQFT.FRS.Layout.endsAsModule_iff`: the module ribbons.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
theorem CouponKind.not_isOnLine_bulkField (b : X.Bulk) :
    ¬ (CouponKind.bulkField b : CouponKind X).IsOnLine := by
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> simp at h

namespace Layout

variable {c : BoundaryCollar X.carrier} (L : Layout c)

/-- A coupon of a piece in the network. -/
abbrev coupon (i : L.Site) (d : (L.piece i).part.Coupon) : Fin L.network.graph.coupons :=
  L.gluing.couponEquiv ⟨i, d⟩

/-- A ribbon of the gluing in the network. -/
abbrev ribbon (x : L.gluing.Ribbon) : Fin L.network.graph.ribbons :=
  L.gluing.ribbonEquiv x

theorem exists_coupon (d : Fin L.network.graph.coupons) : ∃ i d', L.coupon i d' = d := by
  obtain ⟨⟨i, d'⟩, rfl⟩ := L.gluing.couponEquiv.surjective d
  exact ⟨i, d', rfl⟩

theorem kind_coupon (i : L.Site) (d : (L.piece i).part.Coupon) :
    L.network.kind (L.coupon i d) = (L.piece i).part.kind d :=
  L.gluing.network_kind i d

theorem legs_coupon (i : L.Site) (d : (L.piece i).part.Coupon) (top : Bool) :
    L.network.graph.legs (L.coupon i d) top =
      ((L.piece i).part.legs d top).map fun l => (L.ribbon (L.gluing.leg i l), !top) :=
  L.gluing.graph_legs i d top

theorem getElem?_legs {i : L.Site} {d : (L.piece i).part.Coupon} {top : Bool} {m : ℕ}
    {r : Fin L.network.graph.ribbons} {e : Bool}
    (h : (L.network.graph.legs (L.coupon i d) top)[m]? = some (r, e)) :
    ∃ l, ((L.piece i).part.legs d top)[m]? = some l ∧ r = L.ribbon (L.gluing.leg i l) ∧
      e = !top := by
  rw [legs_coupon, List.getElem?_map] at h
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.1 h
  exact ⟨l, hl, (Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩

theorem getElem?_legs' {i : L.Site} {d : (L.piece i).part.Coupon} {top : Bool} {m : ℕ}
    {l : (L.piece i).part.Inner ⊕ Fin (L.size i)}
    (h : ((L.piece i).part.legs d top)[m]? = some l) :
    (L.network.graph.legs (L.coupon i d) top)[m]? = some (L.ribbon (L.gluing.leg i l), !top) := by
  rw [legs_coupon, List.getElem?_map, h]
  rfl

theorem mem_legs {i : L.Site} {d : (L.piece i).part.Coupon} {top : Bool}
    {r : Fin L.network.graph.ribbons} {e : Bool}
    (h : (r, e) ∈ L.network.graph.legs (L.coupon i d) top) :
    ∃ l ∈ (L.piece i).part.legs d top, r = L.ribbon (L.gluing.leg i l) ∧ e = !top := by
  rw [legs_coupon] at h
  obtain ⟨l, hl, he⟩ := List.mem_map.1 h
  exact ⟨l, hl, (Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩

omit [RightRigidCategory C] in
/-- The field of a bulk insertion has inner ribbons only below it. -/
theorem inner_of_bulkField {i : L.Site} {d : (L.piece i).part.Coupon} {b : X.Bulk}
    (hd : (L.piece i).part.kind d = .bulkField b)
    {l : (L.piece i).part.Inner ⊕ Fin (L.size i)} (hl : l ∈ (L.piece i).part.legs d false) :
    ∃ r, l = .inl r := by
  rcases l with r | j
  · exact ⟨r, rfl⟩
  obtain ⟨d', h1, h2⟩ := (L.piece i).bottom_slot j
    ((L.piece i).part.legs_out d false j hl).symm
  by_cases hb : (L.disc i).rayCurve (L.angle i) j ((L.piece i).a j) ∈
      (𝓡∂ 2).boundary X.carrier
  · have e := (L.piece i).part.legs_unique d d' false _ hl (List.mem_of_getElem? (h1 hb).2)
    exact absurd (hd ▸ e ▸ (h1 hb).1) (CouponKind.not_isOnLine_bulkField b)
  · have e := (L.piece i).part.legs_unique d d' false _ hl (h2 hb).2
    exact absurd (hd.symm.trans (e ▸ (h2 hb).1)) (by simp)

omit [RightRigidCategory C] in
/-- The second ribbon below the field of a boundary insertion is an inner one. -/
theorem inner_of_boundaryField {i : L.Site} {d : (L.piece i).part.Coupon} {b : X.Bdry}
    (hd : (L.piece i).part.kind d = .boundaryField b)
    {l : (L.piece i).part.Inner ⊕ Fin (L.size i)}
    (hl : ((L.piece i).part.legs d false)[1]? = some l) : ∃ r, l = .inl r := by
  rcases l with r | j
  · exact ⟨r, rfl⟩
  obtain ⟨d', h1, h2⟩ := (L.piece i).bottom_slot j
    ((L.piece i).part.legs_out d false j (List.mem_of_getElem? hl)).symm
  by_cases hb : (L.disc i).rayCurve (L.angle i) j ((L.piece i).a j) ∈
      (𝓡∂ 2).boundary X.carrier
  · obtain rfl := (L.piece i).part.legs_unique d d' false _ (List.mem_of_getElem? hl)
      (List.mem_of_getElem? (h1 hb).2)
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hl
    obtain ⟨hlt', he'⟩ := List.getElem?_eq_some_iff.1 (h1 hb).2
    exact absurd ((List.Nodup.getElem_inj_iff ((L.piece i).part.legs_nodup d false)).1
      (he.trans he'.symm)) (by simp)
  · have e := (L.piece i).part.legs_unique d d' false _ (List.mem_of_getElem? hl) (h2 hb).2
    exact absurd (hd.symm.trans (e ▸ (h2 hb).1)) (by simp)

theorem isVertical_iff (p : X.Bulk) (above : Bool) (x : L.gluing.Ribbon) :
    L.network.IsVertical p above (L.ribbon x) ↔
      ∃ i r, x = .inl ⟨i, r⟩ ∧ (L.piece i).part.IsVertical p above r := by
  constructor
  · rintro ⟨d, hk, hget⟩
    obtain ⟨i, d, rfl⟩ := L.exists_coupon d
    rw [kind_coupon] at hk
    obtain ⟨l, hl, hx, -⟩ := L.getElem?_legs hget
    obtain ⟨r, rfl⟩ := L.inner_of_bulkField hk (List.mem_of_getElem? hl)
    exact ⟨i, r, L.gluing.ribbonEquiv.injective hx, d, hk, hl⟩
  · rintro ⟨i, r, rfl, d, hk, hget⟩
    exact ⟨L.coupon i d, (L.kind_coupon i d).trans hk, L.getElem?_legs' hget⟩

theorem isBoundaryLeg_iff (b : X.Bdry) (x : L.gluing.Ribbon) :
    L.network.IsBoundaryLeg b (L.ribbon x) ↔
      ∃ i r, x = .inl ⟨i, r⟩ ∧ (L.piece i).part.IsLeg b r := by
  constructor
  · rintro ⟨d, hk, hget⟩
    obtain ⟨i, d, rfl⟩ := L.exists_coupon d
    rw [kind_coupon] at hk
    obtain ⟨l, hl, hx, -⟩ := L.getElem?_legs hget
    obtain ⟨r, rfl⟩ := L.inner_of_boundaryField hk hl
    exact ⟨i, r, L.gluing.ribbonEquiv.injective hx, d, hk, hl⟩
  · rintro ⟨i, r, rfl, d, hk, hget⟩
    exact ⟨L.coupon i d, (L.kind_coupon i d).trans hk, L.getElem?_legs' hget⟩

/-- A segment runs into the coupon at its last end. -/
theorem exists_bottom (σ : L.Seg) : ∃ i d,
    ((∀ s ∈ Icc (0 : ℝ) 1, L.curve σ s ∈ (𝓡∂ 2).boundary X.carrier) →
      ((L.piece i).part.kind d).IsOnLine ∧
        (L.network.graph.legs (L.coupon i d) false)[0]? = some (L.ribbon (.inr σ), true)) ∧
    (¬ (∀ s ∈ Icc (0 : ℝ) 1, L.curve σ s ∈ (𝓡∂ 2).boundary X.carrier) →
      (L.piece i).part.kind d = .edge ∧
        (L.ribbon (.inr σ), true) ∈ L.network.graph.legs (L.coupon i d) false) := by
  set i := (L.ray (σ, true)).1
  set j := (L.ray (σ, true)).2
  have hend : L.rayEnd i j = (σ, true) := L.rayEnd_ray _
  have hleg : L.gluing.leg i (.inr j) = .inr σ := congrArg (Sum.inr ∘ Prod.fst) hend
  obtain ⟨d, h1, h2⟩ := (L.piece i).bottom_slot j (L.directed σ true)
  rw [L.rayCurve_mem_boundary_iff, hend] at h1 h2
  exact ⟨i, d, fun h => ⟨(h1 h).1, hleg ▸ L.getElem?_legs' (h1 h).2⟩, fun h => ⟨(h2 h).1, by
    rw [legs_coupon]
    exact List.mem_map.2 ⟨_, (h2 h).2, by rw [hleg]; rfl⟩⟩⟩

/-- **The module ribbons** are the segments on the boundary. -/
theorem endsAsModule_iff (x : L.gluing.Ribbon) :
    L.network.EndsAsModule (L.ribbon x) ↔
      ∃ σ, x = .inr σ ∧ ∀ s ∈ Icc (0 : ℝ) 1, L.curve σ s ∈ (𝓡∂ 2).boundary X.carrier := by
  constructor
  · rintro ⟨d, hk, hget⟩
    obtain ⟨i, d, rfl⟩ := L.exists_coupon d
    simp only [kind_coupon] at hk
    obtain ⟨l, hl, hx, -⟩ := L.getElem?_legs hget
    obtain ⟨j, hj, hb⟩ := (L.piece i).line_bottom d hk
    obtain rfl : l = .inr j := Option.some.inj (hl.symm.trans hj)
    exact ⟨_, L.gluing.ribbonEquiv.injective hx, (L.rayCurve_mem_boundary_iff i j).1 hb⟩
  · rintro ⟨σ, rfl, hσ⟩
    obtain ⟨i, d, h, -⟩ := L.exists_bottom σ
    exact ⟨L.coupon i d, by rw [L.kind_coupon]; exact (h hσ).1, (h hσ).2⟩

theorem hasShape (d : Fin L.network.graph.coupons) : L.network.HasShape d := by
  obtain ⟨i, d, rfl⟩ := L.exists_coupon d
  obtain ⟨h1, h2, h3⟩ := (L.piece i).shapes d
  have hcol : ∀ l, L.network.colouring.ribbon (L.ribbon (L.gluing.leg i l)) =
      Sum.elim (L.piece i).part.colour (L.piece i).col l := fun l =>
    (L.gluing.network_colour _).trans (L.gluing.colour_leg i l)
  refine ⟨((L.piece i).part.legs d false).map fun l => L.ribbon (L.gluing.leg i l),
    ((L.piece i).part.legs d true).map fun l => L.ribbon (L.gluing.leg i l),
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [legs_coupon, List.map_map]
    rfl
  · rw [legs_coupon, List.map_map]
    rfl
  · rw [kind_coupon, ← h1, List.map_map]
    exact List.map_congr_left fun l _ => hcol l
  · rw [kind_coupon, ← h2, List.map_map]
    exact List.map_congr_left fun l _ => hcol l
  · rw [kind_coupon, ← h3]
    exact L.gluing.network_coupon i d

theorem hasTarget_of_edge {d : Fin L.network.graph.coupons} {m : ℕ}
    {r : Fin L.network.graph.ribbons}
    (h : (L.network.kind d).RunsToEdge m) (he : L.network.EndsAtEdge r) :
    L.network.HasTarget d m r := by
  unfold Network.HasTarget
  revert h
  generalize L.network.kind d = K
  cases K <;> rcases m with _ | _ | m <;> simp [CouponKind.RunsToEdge, he]

theorem hasTarget_of_module {d : Fin L.network.graph.coupons} {m : ℕ}
    {r : Fin L.network.graph.ribbons}
    (h : ¬ (L.network.kind d).RunsToEdge m) (hp : ∀ b, ¬ (L.network.kind d = .pair b ∧ m = 0))
    (he : L.network.EndsAsModule r) : L.network.HasTarget d m r := by
  unfold Network.HasTarget
  revert h hp
  generalize L.network.kind d = K
  cases K <;> rcases m with _ | _ | m <;> simp [CouponKind.RunsToEdge, he]

theorem hasTarget {d : Fin L.network.graph.coupons} {m : ℕ} {r : Fin L.network.graph.ribbons}
    (h : (L.network.graph.legs d true)[m]? = some (r, false)) : L.network.HasTarget d m r := by
  obtain ⟨i, d, rfl⟩ := L.exists_coupon d
  obtain ⟨l, hl, rfl, -⟩ := L.getElem?_legs h
  rcases l with ρ | j
  · obtain ⟨b, hk, rfl, d', hk', hget⟩ := (L.piece i).top_inner d m ρ hl
    unfold Network.HasTarget
    rw [kind_coupon, hk]
    exact ⟨L.coupon i d', (L.kind_coupon i d').trans hk', L.getElem?_legs' hget⟩
  obtain ⟨hiff, hpair⟩ := (L.piece i).top_slot d m j hl
  rw [← L.kind_coupon] at hiff
  simp only [← L.kind_coupon] at hpair
  obtain ⟨i', d', h1, h2⟩ := L.exists_bottom (L.rayEnd i j).1
  by_cases hb : ∀ s ∈ Icc (0 : ℝ) 1, L.curve (L.rayEnd i j).1 s ∈ (𝓡∂ 2).boundary X.carrier
  · exact L.hasTarget_of_module (fun hr => hiff.1 hr ((L.rayCurve_mem_boundary_iff i j).2 hb))
      hpair ((L.endsAsModule_iff _).2 ⟨_, rfl, hb⟩)
  · exact L.hasTarget_of_edge (hiff.2 fun hr => hb ((L.rayCurve_mem_boundary_iff i j).1 hr))
      ⟨L.coupon i' d', (L.kind_coupon i' d').trans (h2 hb).1, (h2 hb).2⟩

theorem isFree_iff (r : Fin L.network.graph.ribbons) (e : Bool) : L.network.graph.IsFree (r, e) ↔
    e = false ∧
      ((∃ p above, L.network.IsVertical p above r) ∨ ∃ b, L.network.IsBoundaryLeg b r) := by
  obtain ⟨⟨i, ρ⟩ | σ, rfl⟩ := L.gluing.ribbonEquiv.surjective r
  · have hlocal : (∀ d, Sum.inl ρ ∉ (L.piece i).part.legs d (!e)) ↔
        L.network.graph.IsFree (L.ribbon (.inl ⟨i, ρ⟩), e) := by
      refine ⟨fun h => ⟨rfl, fun d top hmem => ?_⟩, fun h d hd => h.2 (L.coupon i d) (!e) ?_⟩
      · obtain ⟨i', d, rfl⟩ := L.exists_coupon d
        obtain ⟨l, hl, hx, rfl⟩ := L.mem_legs hmem
        rcases l with ρ' | j
        · obtain ⟨rfl, hρ⟩ := Sigma.mk.inj_iff.1
            (Sum.inl.inj (L.gluing.ribbonEquiv.injective hx))
          rw [Bool.not_not] at h
          exact h d (eq_of_heq hρ ▸ hl)
        · exact Sum.inl_ne_inr (L.gluing.ribbonEquiv.injective hx)
      · rw [legs_coupon, Bool.not_not]
        exact List.mem_map.2 ⟨_, hd, rfl⟩
    refine hlocal.symm.trans (((L.piece i).free ρ e).trans (and_congr_right fun _ => ?_))
    refine or_congr (exists₂_congr fun p above => ⟨fun h => ?_, fun h => ?_⟩)
      (exists_congr fun b => ⟨fun h => ?_, fun h => ?_⟩)
    · exact (L.isVertical_iff p above _).2 ⟨i, ρ, rfl, h⟩
    · obtain ⟨i', ρ', he, h⟩ := (L.isVertical_iff p above _).1 h
      obtain ⟨rfl, hρ⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj he)
      exact eq_of_heq hρ ▸ h
    · exact (L.isBoundaryLeg_iff b _).2 ⟨i, ρ, rfl, h⟩
    · obtain ⟨i', ρ', he, h⟩ := (L.isBoundaryLeg_iff b _).1 h
      obtain ⟨rfl, hρ⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj he)
      exact eq_of_heq hρ ▸ h
  · refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨d, hd⟩ := (L.piece (L.ray (σ, e)).1).part.slot_leg (L.ray (σ, e)).2
      rw [L.directed σ e] at hd
      refine absurd ?_ (h.2 (L.coupon (L.ray (σ, e)).1 d) (!e))
      rw [legs_coupon, Bool.not_not]
      refine List.mem_map.2 ⟨_, hd, ?_⟩
      show (L.ribbon (.inr (L.rayEnd _ _).1), e) = _
      rw [L.rayEnd_ray]
    · rintro ⟨-, ⟨p, above, h⟩ | ⟨b, h⟩⟩
      · obtain ⟨i, ρ, he, -⟩ := (L.isVertical_iff p above _).1 h
        exact absurd he Sum.inr_ne_inl
      · obtain ⟨i, ρ, he, -⟩ := (L.isBoundaryLeg_iff b _).1 h
        exact absurd he Sum.inr_ne_inl

/-- **The network of a layout is assembled.** -/
theorem isAssembled : L.network.IsAssembled := by
  have key : ∀ (K : CouponKind X) (i : L.Site),
      (∀ j d, (L.piece j).part.kind d = K → j = i) →
      (∃! d, (L.piece i).part.kind d = K) → ∃! d, L.network.kind d = K := by
    rintro K i hi ⟨d, hd, huniq⟩
    refine ⟨L.coupon i d, (L.kind_coupon i d).trans hd, fun d' hd' => ?_⟩
    obtain ⟨j, d', rfl⟩ := L.exists_coupon d'
    rw [kind_coupon] at hd'
    obtain rfl := hi j d' hd'
    rw [huniq d' hd']
  refine ⟨L.hasShape, fun b => ?_, fun b => ?_, fun b => ?_, fun d m r h => L.hasTarget h,
    L.isFree_iff⟩
  · obtain ⟨i, hi, huniq⟩ := L.bulk b
    exact key _ i (fun j d h => huniq j ((L.piece j).bulk_at b d (Or.inl h)))
      ((L.piece i).bulkField b hi)
  · obtain ⟨i, hi, huniq⟩ := L.bulk b
    exact key _ i (fun j d h => huniq j ((L.piece j).bulk_at b d (Or.inr h)))
      ((L.piece i).pair b hi)
  · obtain ⟨i, hi⟩ := L.bdry b
    exact key _ i (fun j d h => L.injective_point
      (((L.piece j).boundaryField_at b d h).symm.trans hi.symm))
      ((L.piece i).boundaryField b hi.symm)

end Layout

end DefectTQFT.FRS

end
