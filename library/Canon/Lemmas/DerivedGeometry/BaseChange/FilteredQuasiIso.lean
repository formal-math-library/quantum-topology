import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso

/-!
# Quasi-isomorphisms of complexes with a triangular differential

A *monomial family* writes a complex `P` as a sum of shifted copies of a complex `M`, one for
each index, with a differential that is the shifted differential of `M` modulo copies of lower
weight.  A map between two such sums that is a given quasi-isomorphism `g` on every copy is a
quasi-isomorphism: this is proved by induction on the weight.

## Main definitions and results

* `DerivedGeometry.DGModule.IsMonomialFamily`: the decomposition.
* `DerivedGeometry.DGModule.IsMonomialFamily.quasiIso`: the criterion.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A A' B B' : DGAlgCat.{u} k} {M : DGModule A} {P : DGModule B}
  {N : DGModule A'} {Q : DGModule B'} {I : Type u}

/-- The families of coefficients of weight below `p` of an element of degree `n`. -/
def layer (M : DGModule A) (w : I → ℕ) (p : ℕ) (n : ℤ) : AddSubgroup (I →₀ M.carrier) where
  carrier := {v | ∀ e, v e ∈ M.deg (n - w e) ∧ (p ≤ w e → v e = 0)}
  zero_mem' e := ⟨zero_mem _, fun _ => rfl⟩
  add_mem' {v v'} h h' e := by
    refine ⟨add_mem (h e).1 (h' e).1, fun hp => ?_⟩
    rw [Finsupp.add_apply, (h e).2 hp, (h' e).2 hp, add_zero]
  neg_mem' {v} h e := by
    refine ⟨neg_mem (h e).1, fun hp => ?_⟩
    rw [Finsupp.neg_apply, (h e).2 hp, neg_zero]

theorem layer_mono {w : I → ℕ} {p p' : ℕ} (h : p ≤ p') {n : ℤ} :
    layer M w p n ≤ layer M w p' n :=
  fun _ hv e => ⟨(hv e).1, fun h' => (hv e).2 (h.trans h')⟩

/-- The sign of a weight. -/
def weightSign (w : ℕ) : ℤ := ((w : ℤ).negOnePow : ℤ)

theorem weightSign_mul_self (w : ℕ) : weightSign w * weightSign w = 1 := by
  rw [weightSign, ← Units.val_mul, Int.units_mul_self, Units.val_one]

theorem weightSign_smul_smul {G : Type*} [AddCommGroup G] (w : ℕ) (x : G) :
    weightSign w • weightSign w • x = x := by
  rw [smul_smul, weightSign_mul_self, one_smul]

/-- A sum of single values indexed by a finite set, evaluated. -/
theorem sum_attach_single_apply [DecidableEq I] {G : Type*} [AddCommMonoid G] (s : Finset I)
    (f : ∀ e ∈ s, G) (e : I) :
    (∑ i ∈ s.attach, Finsupp.single i.1 (f i.1 i.2)) e = if he : e ∈ s then f e he else 0 := by
  rw [Finsupp.finsetSum_apply]
  split_ifs with he
  · exact (Finset.sum_eq_single (⟨e, he⟩ : s)
      (fun i _ hne => Finsupp.single_eq_of_ne fun h => hne (Subtype.ext h.symm))
      fun h => absurd (Finset.mem_attach _ _) h).trans Finsupp.single_eq_same
  · exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun (h : e = i.1) => he (h ▸ i.2)

/-- `P` is the sum of the shifts of `M` by the weights, with the shifted differential modulo lower
weights. -/
structure IsMonomialFamily (w : I → ℕ) (j : I → M.carrier →+ P.carrier) : Prop where
  /-- A copy raises degrees by its weight. -/
  mem : ∀ e {m : ℤ} {x : M.carrier}, x ∈ M.deg m → j e x ∈ P.deg (m + w e)
  /-- The coefficients are unique. -/
  injective : Function.Injective (Finsupp.liftAddHom j)
  /-- Every homogeneous element has coefficients. -/
  exists_eq : ∀ {n : ℤ}, ∀ x ∈ P.deg n, ∃ v : I →₀ M.carrier,
    (∀ e, v e ∈ M.deg (n - w e)) ∧ Finsupp.liftAddHom j v = x
  /-- The differential of a copy is the shifted one modulo copies of lower weight. -/
  d_sub_mem : ∀ e {m : ℤ} {x : M.carrier}, x ∈ M.deg m → ∃ r ∈ layer M w (w e) (m + w e - 1),
    Finsupp.liftAddHom j r = P.d (j e x) - weightSign (w e) • j e (M.d x)

namespace IsMonomialFamily

variable {w : I → ℕ} {j : I → M.carrier →+ P.carrier} (h : IsMonomialFamily w j)
  {j' : I → N.carrier →+ Q.carrier} (h' : IsMonomialFamily w j')

include h

theorem liftAddHom_mem {p : ℕ} {n : ℤ} {v : I →₀ M.carrier} (hv : v ∈ layer M w p n) :
    Finsupp.liftAddHom j v ∈ P.deg n := by
  rw [Finsupp.liftAddHom_apply]
  refine sum_mem fun e _ => ?_
  have := h.mem e (hv e).1
  rwa [sub_add_cancel] at this

/-- The top coefficients of the differential are the signed differentials. -/
theorem exists_d_eq {p : ℕ} {n : ℤ} {v : I →₀ M.carrier} (hv : v ∈ layer M w (p + 1) n) :
    ∃ r ∈ layer M w (p + 1) (n - 1), Finsupp.liftAddHom j r = P.d (Finsupp.liftAddHom j v) ∧
      ∀ e, w e = p → r e = weightSign p • M.d (v e) := by
  classical
  choose r hr hrd using fun e => h.d_sub_mem e (hv e).1
  have hle : ∀ e ∈ v.support, w e ≤ p := fun e he =>
    not_lt.1 fun hlt => Finsupp.mem_support_iff.1 he ((hv e).2 hlt)
  have hterm : ∀ e ∈ v.support, r e ∈ layer M w p (n - 1) := fun e he => by
    have := hr e
    rw [sub_add_cancel] at this
    exact layer_mono (hle e he) this
  refine ⟨∑ e ∈ v.support, (Finsupp.single e (weightSign (w e) • M.d (v e)) + r e),
    sum_mem fun e he => add_mem (fun e' => ?_) (layer_mono p.le_succ (hterm e he)), ?_,
      fun e he => ?_⟩
  · rcases eq_or_ne e' e with rfl | hne
    · rw [Finsupp.single_eq_same]
      refine ⟨AddSubgroup.zsmul_mem _ ?_ _, fun hp => absurd hp (not_le.2 (Nat.lt_succ_of_le
        (hle e' he)))⟩
      have := M.d_mem (hv e').1
      rwa [sub_right_comm] at this
    · rw [Finsupp.single_eq_of_ne hne]
      exact ⟨zero_mem _, fun _ => rfl⟩
  · rw [map_sum, Finsupp.liftAddHom_apply j v, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_add, Finsupp.liftAddHom_apply_single, hrd, map_zsmul, add_sub_cancel]
  · subst he
    rw [Finsupp.finsetSum_apply]
    refine (Finset.sum_eq_single e (fun e' he' hne => ?_) fun h0 => ?_).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, zero_add]
      exact ((hterm e' he') e).2 le_rfl
    · rw [Finsupp.notMem_support_iff.1 h0, map_zero, smul_zero, Finsupp.single_zero, zero_add]
      exact (hr e e).2 le_rfl
    · rw [Finsupp.add_apply, Finsupp.single_eq_same, (hr e e).2 le_rfl, add_zero]

/-- The coefficients of an element have bounded weight. -/
theorem exists_layer {n : ℤ} {x : P.carrier} (hx : x ∈ P.deg n) :
    ∃ p, ∀ q, p ≤ q → ∃ v ∈ layer M w q n, Finsupp.liftAddHom j v = x := by
  obtain ⟨v, hv, rfl⟩ := h.exists_eq x hx
  refine ⟨v.support.sup w + 1, fun q hq => ⟨v, fun e => ⟨hv e, fun hqe => ?_⟩, rfl⟩⟩
  by_contra h0
  exact absurd (hq.trans hqe) (not_le.2 (Nat.lt_succ_of_le
    (Finset.le_sup (Finsupp.mem_support_iff.2 h0))))

include h'

omit h h' in
/-- A map that is `g` on every copy is `g` on the coefficients. -/
theorem liftAddHom_mapRange {g : M.carrier →+ N.carrier} {G : P.carrier →+ Q.carrier}
    (hG : ∀ e x, G (j e x) = j' e (g x)) (v : I →₀ M.carrier) :
    G (Finsupp.liftAddHom j v) = Finsupp.liftAddHom j' (v.mapRange g (map_zero g)) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, Finsupp.mapRange_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.mapRange_add (map_add g), map_add]
  | single e x =>
    rw [Finsupp.mapRange_single, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single,
      hG]

variable {g : M.carrier →+ N.carrier} {G : P.carrier →+ Q.carrier}
  (hg_mem : ∀ {n x}, x ∈ M.deg n → g x ∈ N.deg n) (hg_d : ∀ x, g (M.d x) = N.d (g x))
  (hg : ∀ n, (∀ y ∈ N.cycles n, ∃ x ∈ M.cycles n, g x - y ∈ N.boundaries n) ∧
    ∀ x ∈ M.cycles n, g x ∈ N.boundaries n → x ∈ M.boundaries n)
  (hG : ∀ e x, G (j e x) = j' e (g x)) (hG_d : ∀ x, G (P.d x) = Q.d (G x))

include hg_mem hg_d hg hG hG_d

/-- A relative cycle of weight below `p` is a relative boundary. -/
theorem exists_primitive : ∀ (p : ℕ) (n : ℤ) (v : I →₀ M.carrier) (y : I →₀ N.carrier),
    v ∈ layer M w p n → y ∈ layer N w p (n + 1) → P.d (Finsupp.liftAddHom j v) = 0 →
    G (Finsupp.liftAddHom j v) = Q.d (Finsupp.liftAddHom j' y) →
    ∃ a ∈ P.deg (n + 1), P.d a = Finsupp.liftAddHom j v ∧
      G a - Finsupp.liftAddHom j' y ∈ Q.boundaries (n + 1) := by
  classical
  intro p
  induction p with
  | zero =>
    intro n v y hv hy _ _
    obtain rfl : v = 0 := Finsupp.ext fun e => (hv e).2 (Nat.zero_le _)
    obtain rfl : y = 0 := Finsupp.ext fun e => (hy e).2 (Nat.zero_le _)
    exact ⟨0, zero_mem _, (map_zero _).trans (map_zero _).symm, by
      rw [map_zero, map_zero, sub_zero]
      exact zero_mem _⟩
  | succ p ih =>
    intro n v y hv hy hdv hGv
    obtain ⟨rv, -, hrv, hrv_top⟩ := h.exists_d_eq hv
    obtain ⟨ry, -, hry, hry_top⟩ := h'.exists_d_eq hy
    have hv0 : ∀ e, w e = p → M.d (v e) = 0 := fun e he => by
      have := hrv_top e he
      rw [h.injective ((hrv.trans hdv).trans (map_zero _).symm), Finsupp.zero_apply] at this
      rw [← weightSign_smul_smul p (M.d (v e)), ← this, smul_zero]
    have hy0 : ∀ e, w e = p → g (v e) = weightSign p • N.d (y e) := fun e he => by
      refine Eq.trans ?_ (hry_top e he)
      rw [h'.injective ((hry.trans hGv.symm).trans (liftAddHom_mapRange hG v)),
        Finsupp.mapRange_apply]
    have key : ∀ e, w e = p → ∃ a ∈ M.deg (n + 1 - w e), ∃ b ∈ N.deg (n + 1 + 1 - w e),
        weightSign p • M.d a = v e ∧ g a - y e = weightSign p • N.d b := fun e he => by
      have hy' := (hy e).1
      have hv' := (hv e).1
      rw [show n + 1 - (w e : ℤ) = n - w e + 1 by ring] at hy' ⊢
      rw [show n + 1 + 1 - (w e : ℤ) = n - w e + 1 + 1 by ring]
      obtain ⟨a₀, ha₀, hda₀⟩ := (hg _).2 _ ⟨hv', hv0 e he⟩ ⟨weightSign p • y e,
        AddSubgroup.zsmul_mem _ hy' _, (map_zsmul _ _ _).trans (hy0 e he).symm⟩
      obtain ⟨c, hc, b, hb, hdb⟩ := (hg _).1 (g a₀ - weightSign p • y e)
        ⟨(N.deg _).sub_mem (hg_mem ha₀) (AddSubgroup.zsmul_mem _ hy' _), by
          change N.d _ = 0
          rw [map_sub, map_zsmul, ← hg_d, hda₀, ← hy0 e he, sub_self]⟩
      refine ⟨weightSign p • (a₀ - c), AddSubgroup.zsmul_mem _ (sub_mem ha₀ hc.1) _, -b,
        neg_mem hb, ?_, ?_⟩
      · rw [map_zsmul, weightSign_smul_smul, map_sub, hda₀, show M.d c = 0 from hc.2, sub_zero]
      · rw [map_zsmul, map_sub, map_neg, hdb]
        nth_rw 1 [← weightSign_smul_smul p (y e)]
        rw [← smul_sub]
        exact congrArg (weightSign p • ·) (by abel)
    choose a ha b hb hab hgab using key
    let s : Finset I := (v.support ∪ y.support).filter fun e => w e = p
    have hs : ∀ e ∈ s, w e = p := fun e he => (Finset.mem_filter.1 he).2
    let a' : I →₀ M.carrier :=
      ∑ e ∈ s.attach, Finsupp.single e.1 (a e.1 (hs e.1 e.2))
    let b' : I →₀ N.carrier :=
      ∑ e ∈ s.attach, Finsupp.single e.1 (b e.1 (hs e.1 e.2))
    have ha'_apply : ∀ e, a' e = if he : e ∈ s then a e (hs e he) else 0 :=
      sum_attach_single_apply s fun e he => a e (hs e he)
    have hb'_apply : ∀ e, b' e = if he : e ∈ s then b e (hs e he) else 0 :=
      sum_attach_single_apply s fun e he => b e (hs e he)
    have ha' : a' ∈ layer M w (p + 1) (n + 1) := fun e => by
      rw [ha'_apply]
      split_ifs with he
      · exact ⟨ha e _, fun hp => absurd hp (not_le.2 (Nat.lt_succ_of_le (hs e he).le))⟩
      · exact ⟨zero_mem _, fun _ => rfl⟩
    have hb' : b' ∈ layer N w (p + 1) (n + 1 + 1) := fun e => by
      rw [hb'_apply]
      split_ifs with he
      · exact ⟨hb e _, fun hp => absurd hp (not_le.2 (Nat.lt_succ_of_le (hs e he).le))⟩
      · exact ⟨zero_mem _, fun _ => rfl⟩
    obtain ⟨ra, hra, hra_d, hra_top⟩ := h.exists_d_eq ha'
    obtain ⟨rb, hrb, hrb_d, hrb_top⟩ := h'.exists_d_eq hb'
    rw [add_sub_cancel_right] at hra hrb
    have hout : ∀ e, w e = p → e ∉ s → v e = 0 ∧ y e = 0 := fun e he hns => by
      by_contra hne
      refine hns (Finset.mem_filter.2 ⟨Finset.mem_union.2 ?_, he⟩)
      rw [not_and_or] at hne
      exact hne.imp Finsupp.mem_support_iff.2 Finsupp.mem_support_iff.2
    have hv₁ : v - ra ∈ layer M w p n := fun e => by
      refine ⟨sub_mem (hv e).1 (hra e).1, fun hp => ?_⟩
      rcases hp.eq_or_lt with he | hlt
      · rw [Finsupp.sub_apply, hra_top e he.symm, ha'_apply]
        split_ifs with hes
        · rw [hab, sub_self]
        · rw [map_zero, smul_zero, sub_zero, (hout e he.symm hes).1]
      · rw [Finsupp.sub_apply, (hv e).2 hlt, (hra e).2 hlt, sub_zero]
    let y₁ : I →₀ N.carrier := y - a'.mapRange g (map_zero g) + rb
    have hy₁ : y₁ ∈ layer N w p (n + 1) := fun e => by
      refine ⟨add_mem (sub_mem (hy e).1 (hg_mem (ha' e).1)) (hrb e).1, fun hp => ?_⟩
      simp only [y₁, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.mapRange_apply]
      rcases hp.eq_or_lt with he | hlt
      · rw [hrb_top e he.symm, ha'_apply, hb'_apply]
        split_ifs with hes
        · rw [← hgab, sub_add_sub_cancel, sub_self]
        · rw [map_zero, map_zero, smul_zero, sub_zero, add_zero, (hout e he.symm hes).2]
      · rw [(hy e).2 hlt, (ha' e).2 hlt, (hrb e).2 hlt, map_zero, sub_zero, add_zero]
    obtain ⟨a₁, ha₁, hda₁, c, hc, hdc⟩ := ih n (v - ra) y₁ hv₁ hy₁
      (by rw [map_sub, hra_d, map_sub, P.d_d, hdv, sub_zero])
      (by
        simp only [y₁, map_sub, map_add, ← liftAddHom_mapRange hG, hra_d, hrb_d, Q.d_d,
          hG_d, hGv, add_zero])
    refine ⟨Finsupp.liftAddHom j a' + a₁, add_mem (h.liftAddHom_mem ha') ha₁, ?_,
      Finsupp.liftAddHom j' b' + c, add_mem (h'.liftAddHom_mem hb') hc, ?_⟩
    · rw [map_add, hda₁, map_sub, hra_d, add_sub_cancel]
    · simp only [y₁, map_sub, map_add, ← liftAddHom_mapRange hG, hrb_d] at hdc
      rw [map_add, map_add, hdc]
      abel

/-- **A map that is a quasi-isomorphism on every copy is a quasi-isomorphism.** -/
theorem quasiIso (n : ℤ) :
    (∀ y ∈ Q.cycles n, ∃ x ∈ P.cycles n, G x - y ∈ Q.boundaries n) ∧
      ∀ x ∈ P.cycles n, G x ∈ Q.boundaries n → x ∈ P.boundaries n := by
  refine ⟨fun y hy => ?_, fun x hx hGx => ?_⟩
  · obtain ⟨p, hp⟩ := h'.exists_layer hy.1
    obtain ⟨v, hv, rfl⟩ := hp p le_rfl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (sub_add_cancel n 1).symm⟩
    obtain ⟨a, ha, hda, hb⟩ := h.exists_primitive h' hg_mem hg_d hg hG hG_d p m 0 v (zero_mem _) hv
      (by rw [map_zero, map_zero]) (by rw [map_zero, map_zero, show Q.d _ = 0 from hy.2])
    exact ⟨a, ⟨ha, hda.trans (map_zero _)⟩, hb⟩
  · obtain ⟨c, hc, hdc⟩ := hGx
    obtain ⟨p, hp⟩ := h.exists_layer hx.1
    obtain ⟨p', hp'⟩ := h'.exists_layer hc
    obtain ⟨v, hv, rfl⟩ := hp (max p p') (le_max_left _ _)
    obtain ⟨y, hy, rfl⟩ := hp' (max p p') (le_max_right _ _)
    obtain ⟨a, ha, hda, -⟩ := h.exists_primitive h' hg_mem hg_d hg hG hG_d _ n v y hv hy hx.2
      hdc.symm
    exact ⟨a, ha, hda⟩

end IsMonomialFamily

end DerivedGeometry.DGModule
