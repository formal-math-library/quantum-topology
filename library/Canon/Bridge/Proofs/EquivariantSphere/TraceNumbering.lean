/-
The numbered points of a trace on the edges and their times round a triangle.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Places
import Canon.Lemmas.Manifold3.EquivariantSphere.CellMaps
import Canon.Lemmas.Manifold3.EquivariantSphere.TraceCurves
import Canon.Lemmas.Manifold3.EquivariantSphere.TriangleRim

/-!
# Numbering the points of a trace

The points of a trace on the edges are numbered along each edge from the lesser to the greater
end.  The keys of such points on the rim of a triangle run as their times on the loop round it, so
two disjoint arcs between them do not interleave.

## Main results

* `EquivariantSphere.IsTrace.exists_numbering`: the numbering.
* `EquivariantSphere.sum_before_eq_zero`: disjoint arcs do not interleave.
-/

open Set

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {T : Set (Finset V)} {τ : Set (V → ℝ)}

/-- A place inside an edge has no vanishing coordinate at its ends. -/
theorem location_ne_zero {e : Finset V} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {v : V} (hv : v ∈ e) :
    location e t v ≠ 0 := by
  simp only [location, if_pos hv]
  split_ifs <;> linarith [ht.1, ht.2]

/-- The points of a trace on the edges, numbered along each edge. -/
theorem IsTrace.exists_numbering (hτ : IsTrace T τ) :
    ∃ (N : Finset (Finset V × ℤ)) (u : Finset V × ℤ → ℝ),
      (∀ x ∈ N, x.1.card = 2 ∧ (∃ s ∈ T, x.1 ⊆ s) ∧ u x ∈ Ioo 0 1) ∧
      (∀ x ∈ N, ∀ z ∈ N, x.1 = z.1 → x.2 < z.2 → u x < u z) ∧
      InjOn (place u) N ∧ place u '' N = τ ∩ skeleton T 2 := by
  classical
  have hex : ∀ p, ∃ t : ℝ, p ∈ τ ∩ skeleton T 2 → location (carrier p) t = p ∧
      (carrier p).card = 2 ∧ (∃ s ∈ T, carrier p ⊆ s) ∧ t ∈ Ioo 0 1 := fun p => by
    by_cases hp : p ∈ τ ∩ skeleton T 2
    · obtain ⟨hpτ, G, hG, ⟨s, hs, hGs⟩, hpG⟩ := hp
      have hpc := mem_cell_carrier hpG
      have hle := (Finset.card_le_card (carrier_subset hpG)).trans hG
      have h2 : (carrier p).card = 2 := by
        obtain ⟨v, hv⟩ := nonempty_of_mem_cell hpc
        by_contra hne
        obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show (carrier p).card = 1 by
          have := Finset.card_pos.2 ⟨v, hv⟩; omega)
        have := hpc.2.2
        rw [hw, Finset.sum_singleton] at this
        exact hτ.avoids_vertices p hpτ w this
      obtain ⟨a, b, hab, he⟩ := exists_lt_of_card_two h2
      refine ⟨p b, fun _ => ⟨?_, h2, ⟨s, hs, (carrier_subset hpG).trans hGs⟩,
        (hpc.2.1 b).lt_of_ne fun h => ?_,
        (le_one_of_mem_cell hpc b).lt_of_ne (hτ.avoids_vertices p hpτ b)⟩⟩
      · rw [he]
        exact (eq_location hab (he ▸ hpc)).symm
      · have hsub := carrier_subset ((mem_cell_erase_iff hpc).2 h.symm)
        exact Finset.notMem_erase b _ (hsub (by rw [he]; simp : b ∈ carrier p))
    · exact ⟨0, fun h => absurd h hp⟩
  choose t ht using hex
  set E := hτ.finite_edge_points.toFinset with hE
  have hEm : ∀ {p}, p ∈ E ↔ p ∈ τ ∩ skeleton T 2 := fun {p} => Set.Finite.mem_toFinset _
  let num : (V → ℝ) → ℤ := fun p => ((E.filter fun w => carrier w = carrier p ∧ t w < t p).card : ℤ)
  let f : (V → ℝ) → Finset V × ℤ := fun p => (carrier p, num p)
  have hteq : ∀ {p w}, p ∈ E → w ∈ E → carrier p = carrier w → t p = t w → p = w :=
    fun {p w} hp hw hc he => by rw [← (ht p (hEm.1 hp)).1, ← (ht w (hEm.1 hw)).1, hc, he]
  have hnum : ∀ {p w}, p ∈ E → carrier p = carrier w → t p < t w → num p < num w := by
    intro p w hp hc hlt
    simp only [num, Nat.cast_lt]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨p, ?_, ?_⟩)
    · simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.1.trans hc, hz.2.2.trans hlt⟩
    · simp [hp, hc, hlt]
    · simp
  have hfi : InjOn f E := fun p hp w hw he => by
    obtain ⟨hc, hn⟩ := Prod.mk.injEq .. ▸ he
    rcases lt_trichotomy (t p) (t w) with h | h | h
    · exact absurd hn (hnum hp hc h).ne
    · exact hteq hp hw hc h
    · exact absurd hn (hnum hw hc.symm h).ne'
  set u : Finset V × ℤ → ℝ := fun y => t (Function.invFunOn f E y) with hu
  have huf : ∀ p ∈ E, u (f p) = t p := fun p hp =>
    congrArg t (hfi.leftInvOn_invFunOn hp)
  have hpl : ∀ p ∈ E, place u (f p) = p := fun p hp => by
    rw [place, huf p hp]
    exact (ht p (hEm.1 hp)).1
  refine ⟨E.image f, u, fun x hx => ?_, fun x hx z hz he hlt => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    rw [huf p hp]
    exact (ht p (hEm.1 hp)).2
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    rw [huf p hp, huf w hw]
    rcases lt_trichotomy (t p) (t w) with h | h | h
    · exact h
    · exact absurd (congrArg f (hteq hp hw he h) ▸ hlt) (lt_irrefl _)
    · exact absurd (hnum hw he.symm h) hlt.not_gt
  · intro x hx z hz he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    rw [hpl p hp, hpl w hw] at he
    rw [he]
  · ext p
    simp only [mem_image, Finset.coe_image, exists_exists_and_eq_and, Finset.mem_coe]
    refine ⟨fun ⟨w, hw, h⟩ => h ▸ (hpl w hw).symm ▸ hEm.1 hw, fun hp => ⟨p, hEm.2 hp, hpl p (hEm.2 hp)⟩⟩

/-- The key of a point and its time on the loop round the triangle run the same way. -/
theorem exists_rimTime {a b c : V} (hab : a < b) (hbc : b < c) (u : Finset V × ℤ → ℝ)
    (N : Finset (Finset V × ℤ)) (hN : ∀ x ∈ N, x.1.card = 2 ∧ u x ∈ Ioo 0 1)
    (hmono : ∀ x ∈ N, ∀ z ∈ N, x.1 = z.1 → x.2 < z.2 → u x < u z) :
    ∃ θ : Finset V × ℤ → ℝ,
      (∀ x ∈ N, x.1 ⊆ {a, b, c} →
        θ x ∈ Ioo 0 3 ∧ planeOf b c (place u x) = rimLoop (θ x)) ∧
      ∀ x ∈ N, x.1 ⊆ {a, b, c} → ∀ z ∈ N, z.1 ⊆ {a, b, c} →
        (rimKey {a, b, c} x < rimKey {a, b, c} z ↔ θ x < θ z) := by
  have hac := hab.trans hbc
  have hside : ∀ e : Finset V, e.card = 2 → e ⊆ {a, b, c} →
      e = {a, b} ∨ e = {b, c} ∨ e = {a, c} := fun e he hsub => by
    obtain ⟨i, j, hij, rfl⟩ := exists_lt_of_card_two he
    have hi := hsub (Finset.mem_insert_self i {j})
    have hj := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)
        | exact absurd hij (lt_irrefl _)
        | exact absurd hij (lt_asymm (by assumption))
  let θ : Finset V × ℤ → ℝ := fun x =>
    if x.1 = {a, b} then u x else if x.1 = {b, c} then 1 + u x else 3 - u x
  have hne₁ : ({b, c} : Finset V) ≠ {a, b} := fun h => by
    have : c ∈ ({a, b} : Finset V) := h ▸ by simp
    simp [hac.ne', hbc.ne'] at this
  have hne₂ : ({a, c} : Finset V) ≠ {a, b} := fun h => by
    have : c ∈ ({a, b} : Finset V) := h ▸ by simp
    simp [hac.ne', hbc.ne'] at this
  have hne₃ : ({a, c} : Finset V) ≠ {b, c} := fun h => by
    have : a ∈ ({b, c} : Finset V) := h ▸ by simp
    simp [hac.ne, hab.ne] at this
  have hkey : ∀ x : Finset V × ℤ, x.1.card = 2 → x.1 ⊆ {a, b, c} →
      (x.1 = {a, b} ∧ rimKey {a, b, c} x = toLex (0, x.2) ∧ θ x = u x) ∨
      (x.1 = {b, c} ∧ rimKey {a, b, c} x = toLex (1, x.2) ∧ θ x = 1 + u x) ∨
      (x.1 = {a, c} ∧ rimKey {a, b, c} x = toLex (2, -x.2) ∧ θ x = 3 - u x) := fun x hx hsub => by
    rcases hside x.1 hx hsub with h | h | h
    · refine Or.inl ⟨h, ?_, if_pos h⟩
      rw [rimKey, if_pos]
      simp [h, hab.le, hbc.le, hac.le]
    · refine Or.inr (Or.inl ⟨h, ?_, by simp only [θ, h, if_neg hne₁, if_true]⟩)
      rw [rimKey, if_neg, if_pos]
      · simp [h, hab.le, hac.le]
      · simp [h, hab.ne, hac.ne, hab.not_ge]
    · refine Or.inr (Or.inr ⟨h, ?_, by simp only [θ, h, if_neg hne₂, if_neg hne₃]⟩)
      rw [rimKey, if_neg, if_neg]
      · simp [h, hab.ne', hbc.ne, hab.not_ge]
      · simp [h, hab.ne', hbc.ne, hbc.not_ge]
  refine ⟨θ, fun x hx hsub => ?_, fun x hx hxs z hz hzs => ?_⟩
  · obtain ⟨hu0, hu1⟩ := (hN x hx).2
    have hv : ∀ v, place u x v = location x.1 (u x) v := fun v => rfl
    rcases hkey x (hN x hx).1 hsub with ⟨h, -, hθ⟩ | ⟨h, -, hθ⟩ | ⟨h, -, hθ⟩ <;> rw [hθ] <;>
      refine ⟨⟨by linarith, by linarith⟩, Complex.ext ?_ ?_⟩
    all_goals simp only [planeOf, hv, h]
    · rw [rimLoop_of_mem_zero ⟨hu0.le, hu1.le⟩, location_upper hab]
    · rw [rimLoop_of_mem_zero ⟨hu0.le, hu1.le⟩,
        location_of_notMem _ (by simp [hac.ne', hbc.ne'])]
    · rw [rimLoop_of_mem_one ⟨by linarith, by linarith⟩, location_lower hbc]
      linarith
    · rw [rimLoop_of_mem_one ⟨by linarith, by linarith⟩, location_upper hbc]
      linarith
    · rw [rimLoop_of_mem_two ⟨by linarith, by linarith⟩,
        location_of_notMem _ (by simp [hab.ne', hbc.ne])]
    · rw [rimLoop_of_mem_two ⟨by linarith, by linarith⟩, location_upper hac]
      linarith
  · obtain ⟨hx0, hx1⟩ := (hN x hx).2
    obtain ⟨hz0, hz1⟩ := (hN z hz).2
    have hsame : x.1 = z.1 → (x.2 < z.2 ↔ u x < u z) := fun he => by
      refine ⟨hmono x hx z hz he, fun h => ?_⟩
      rcases lt_trichotomy x.2 z.2 with hl | hl | hl
      · exact hl
      · exact absurd (congrArg u (Prod.ext he hl)) h.ne
      · exact absurd (hmono z hz x hx he.symm hl) h.not_gt
    rcases hkey x (hN x hx).1 hxs with ⟨ex, kx, tx⟩ | ⟨ex, kx, tx⟩ | ⟨ex, kx, tx⟩ <;>
      rcases hkey z (hN z hz).1 hzs with ⟨ez, kz, tz⟩ | ⟨ez, kz, tz⟩ | ⟨ez, kz, tz⟩ <;>
        rw [kx, kz, tx, tz, Prod.Lex.toLex_lt_toLex]
    all_goals first
      | (simp only [Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.zero_lt_one, true_or, true_iff]; linarith)
      | (simp only [lt_self_iff_false, true_and, false_or]; rw [hsame (ex.trans ez.symm)]; done)
      | (simp only [lt_self_iff_false, true_and, false_or, neg_lt_neg_iff]
         constructor <;> intro h
         · linarith [hmono z hz x hx (ez.trans ex.symm) h]
         · rcases lt_trichotomy z.2 x.2 with hl | hl | hl
           · exact hl
           · linarith [congrArg u (Prod.ext (ez.trans ex.symm) hl : z = x)]
           · linarith [hmono x hx z hz (ex.trans ez.symm) hl])
      | (simp only [lt_self_iff_false, true_and, false_or]; constructor <;> intro h
         · linarith [(hsame (ex.trans ez.symm)).1 h]
         · exact (hsame (ex.trans ez.symm)).2 (by linarith))
      | (refine iff_of_false (by norm_num) ?_; linarith)

/-- The parity of a pair of numbers against another one. -/
private theorem sum_ite_lt_eq_zero {p q r t : ℝ} (hrp : r ≠ p) (hrq : r ≠ q) (htp : t ≠ p)
    (htq : t ≠ q) (h : r ∈ uIcc p q ↔ t ∈ uIcc p q) :
    ((if p < r then 1 else 0) + (if q < r then 1 else 0) + (if p < t then 1 else 0) +
      (if q < t then 1 else 0) : ZMod 2) = 0 := by
  rw [mem_uIcc, mem_uIcc] at h
  rcases hrp.lt_or_gt with h₁ | h₁ <;> rcases hrq.lt_or_gt with h₂ | h₂ <;>
    rcases htp.lt_or_gt with h₃ | h₃ <;> rcases htq.lt_or_gt with h₄ | h₄ <;>
      simp only [h₁, h₂, h₃, h₄, h₁.not_gt, h₂.not_gt, h₃.not_gt, h₄.not_gt, h₁.le, h₂.le,
        h₃.le, h₄.le, h₁.not_ge, h₂.not_ge, h₃.not_ge, h₄.not_ge] at * <;>
        first | decide | tauto

/-- **Noncrossing**: numbered points at the ends of two disjoint arcs across a triangle do not
interleave on its rim. -/
theorem sum_before_eq_zero {F : Finset V} (hF : F.card = 3) {N : Finset (Finset V × ℤ)}
    {u : Finset V × ℤ → ℝ} (hN : ∀ x ∈ N, x.1.card = 2 ∧ u x ∈ Ioo 0 1)
    (hmono : ∀ x ∈ N, ∀ z ∈ N, x.1 = z.1 → x.2 < z.2 → u x < u z)
    (hinj : InjOn (place u) N) {A B : Set (V → ℝ)} (hA : IsArcPiece F A) (hB : IsArcPiece F B)
    (hd : Disjoint A B) {x x' z z' : Finset V × ℤ} (hx : x ∈ N) (hx' : x' ∈ N) (hz : z ∈ N)
    (hz' : z' ∈ N) (hxA : place u x ∈ A ∩ rim F) (hxA' : place u x' ∈ A ∩ rim F)
    (hzB : place u z ∈ B ∩ rim F) (hzB' : place u z' ∈ B ∩ rim F) (hxne : x ≠ x') (hzne : z ≠ z') :
    before F x z + before F x' z + before F x z' + before F x' z' = 0 := by
  classical
  obtain ⟨γ, hγc, hγi, rfl, hγF, hγr⟩ := hA
  obtain ⟨δ, hδc, hδi, rfl, hδF, hδr⟩ := hB
  have hsub : ∀ {y}, y ∈ N → place u y ∈ rim F → y.1 ⊆ F := fun {y} hy h v hv =>
    by_contra fun hv' => location_ne_zero (hN y hy).2 hv (h.1.1 v hv')
  obtain ⟨a, b, c, hab, hbc, rfl⟩ : ∃ a b c, a < b ∧ b < c ∧ F = {a, b, c} := by
    refine ⟨F.orderEmbOfFin hF 0, F.orderEmbOfFin hF 1, F.orderEmbOfFin hF 2,
      (F.orderEmbOfFin hF).strictMono (by decide), (F.orderEmbOfFin hF).strictMono (by decide), ?_⟩
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ F hF]
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton, eq_comm]
    rfl
  obtain ⟨θ, hθ, hθk⟩ := exists_rimTime hab hbc u N hN hmono
  have hxs := hsub hx hxA.2
  have hxs' := hsub hx' hxA'.2
  have hzs := hsub hz hzB.2
  have hzs' := hsub hz' hzB'.2
  -- both ends of each arc, in one of the two orders
  have hends : ∀ {η : ℝ → V → ℝ}, (∀ s ∈ Icc (0 : ℝ) 1, η s ∈ rim {a, b, c} ↔ s = 0 ∨ s = 1) →
      ∀ {y y'}, y ∈ N → y' ∈ N → y ≠ y' → place u y ∈ η '' Icc 0 1 ∩ rim {a, b, c} →
      place u y' ∈ η '' Icc 0 1 ∩ rim {a, b, c} →
        (η 0 = place u y ∧ η 1 = place u y') ∨ (η 0 = place u y' ∧ η 1 = place u y) := by
    intro η hη y y' hy hy' hne ⟨⟨s, hs, hse⟩, hyr⟩ ⟨⟨s', hs', hse'⟩, hyr'⟩
    have hss : s ≠ s' := fun h => hne (hinj hy hy' (hse.symm.trans (h ▸ hse')))
    rcases (hη s hs).1 (hse ▸ hyr) with rfl | rfl <;>
      rcases (hη s' hs').1 (hse' ▸ hyr') with rfl | rfl
    exacts [absurd rfl hss, Or.inl ⟨hse, hse'⟩, Or.inr ⟨hse', hse⟩, absurd rfl hss]
  have hθp : ∀ {y}, y ∈ N → y.1 ⊆ {a, b, c} → ∀ {w}, w = place u y →
      planeOf b c w = rimLoop (θ y) := fun hy hys _ he => he ▸ (hθ _ hy hys).2
  have key : ∀ {p q r t}, p ∈ N → q ∈ N → r ∈ N → t ∈ N → p.1 ⊆ {a, b, c} → q.1 ⊆ {a, b, c} →
      r.1 ⊆ {a, b, c} → t.1 ⊆ {a, b, c} → γ 0 = place u p → γ 1 = place u q → δ 0 = place u r →
      δ 1 = place u t → (θ r ∈ uIcc (θ p) (θ q) ↔ θ t ∈ uIcc (θ p) (θ q)) :=
    fun hp hq hr ht hps hqs hrs hts e₀ e₁ f₀ f₁ =>
      mem_uIcc_iff_of_disjoint_arcs hab.ne (hab.trans hbc).ne hbc.ne hγc hγi rfl hγF hγr hδc hδi
        rfl hδF hδr hd (hθ _ hp hps).1 (hθ _ hq hqs).1 (hθ _ hr hrs).1 (hθ _ ht hts).1
        (hθp hp hps e₀) (hθp hq hqs e₁) (hθp hr hrs f₀) (hθp ht hts f₁)
  have hiff : θ z ∈ uIcc (θ x) (θ x') ↔ θ z' ∈ uIcc (θ x) (θ x') := by
    rcases hends hγr hx hx' hxne hxA hxA' with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;>
      rcases hends hδr hz hz' hzne hzB hzB' with ⟨f₀, f₁⟩ | ⟨f₀, f₁⟩
    · exact key hx hx' hz hz' hxs hxs' hzs hzs' e₀ e₁ f₀ f₁
    · exact (key hx hx' hz' hz hxs hxs' hzs' hzs e₀ e₁ f₀ f₁).symm
    · exact uIcc_comm (θ x) (θ x') ▸ key hx' hx hz hz' hxs' hxs hzs hzs' e₀ e₁ f₀ f₁
    · exact uIcc_comm (θ x) (θ x') ▸ (key hx' hx hz' hz hxs' hxs hzs' hzs e₀ e₁ f₀ f₁).symm
  -- ends of different arcs have different times
  have hne : ∀ {y w}, y ∈ N → y.1 ⊆ {a, b, c} → w ∈ N → w.1 ⊆ {a, b, c} →
      place u y ∈ δ '' Icc 0 1 → place u w ∈ γ '' Icc 0 1 → θ y ≠ θ w := by
    intro y w hy hys hw hws hyB hwA he
    have h : y = w := rimKey_inj hF hys (hN y hy).1 hws (hN w hw).1
      (le_antisymm (not_lt.1 fun h => ((hθk w hw hws y hy hys).1 h).ne he.symm)
        (not_lt.1 fun h => ((hθk y hy hys w hw hws).1 h).ne he))
    exact disjoint_left.1 hd (h ▸ hwA) hyB
  simp only [before, hθk x hx hxs z hz hzs, hθk x' hx' hxs' z hz hzs, hθk x hx hxs z' hz' hzs',
    hθk x' hx' hxs' z' hz' hzs']
  exact sum_ite_lt_eq_zero (hne hz hzs hx hxs hzB.1 hxA.1) (hne hz hzs hx' hxs' hzB.1 hxA'.1)
    (hne hz' hzs' hx hxs hzB'.1 hxA.1) (hne hz' hzs' hx' hxs' hzB'.1 hxA'.1) hiff

end EquivariantSphere

end
