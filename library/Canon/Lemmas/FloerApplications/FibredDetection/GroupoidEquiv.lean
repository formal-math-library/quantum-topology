/-
Inclusions of subsets that are onto or bijective on fundamental groupoids, read by cocycles.
-/
import Canon.Lemmas.FundamentalGroup.CocycleUnion
import Canon.Lemmas.LinkHomotopy.HomotopicIn

/-!
# Inclusions that are equivalences of fundamental groupoids

An inclusion `A ⊆ B` is onto when every point of `B` is joined in `B` to `A` and every path in `B`
with ends in `A` is homotopic in `B` to a path in `A`; it is an equivalence when moreover every
cocycle on `A` extends to one on `B`.  Two cocycles on `B` that agree on the paths in `A` then
agree on all paths in `B` with ends in `A`, so nothing is said with base points, and the pieces
may be disconnected.  The rules needed to climb the stack of slabs in the cyclic cover of a
sheet are here: composition, gluing of two open sets, pushes, enlargement of `A` and increasing
unions.

## Main definitions

* `FarFloer.FibredDetection.IsGroupoidOnto`, `FarFloer.FibredDetection.IsGroupoidEquiv`

## Main results

* `IsGroupoidOnto.eq_of_eqOn`: uniqueness of extensions.
* `IsGroupoidEquiv.trans`, `IsGroupoidEquiv.union`, `IsGroupoidEquiv.of_push`,
  `IsGroupoidEquiv.of_subset`, `IsGroupoidEquiv.iUnion`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology unitInterval VanKampen

namespace Path

variable {X : Type*} [TopologicalSpace X] {S : Set X} {a b c : X}

namespace HomotopicIn

variable {p q : Path a b}

/-- Cocycles take one value on paths homotopic inside their set. -/
theorem cocycle_eq {H : Type*} [Group H] {Φ : ∀ a b : X, Path a b → H} (hΦ : IsCocycleOn S Φ)
    (h : p.HomotopicIn S q) : Φ _ _ p = Φ _ _ q :=
  hΦ.2 p q h.1 h.2.1 h.2.2

/-- The constant path at the source may be left out. -/
theorem refl_trans' (hp : ∀ t, p t ∈ S) : ((Path.refl a).trans p).HomotopicIn S p := by
  have ha : ∀ t, (Path.refl a) t ∈ S := fun _ => by simpa using hp 0
  refine ⟨trans_mem ha hp, hp, ?_⟩
  rw [subtypeMk_trans _ p ha hp, show (Path.refl a).subtypeMk ha = Path.refl _ from rfl,
    ← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans]
  simp

/-- The constant path at the target may be left out. -/
theorem trans_refl' (hp : ∀ t, p t ∈ S) : (p.trans (Path.refl b)).HomotopicIn S p := by
  have hb : ∀ t, (Path.refl b) t ∈ S := fun _ => by simpa using hp 1
  refine ⟨trans_mem hp hb, hp, ?_⟩
  rw [subtypeMk_trans p _ hp hb, show (Path.refl b).subtypeMk hb = Path.refl _ from rfl,
    ← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans]
  simp

/-- A path followed by its reverse is homotopic to the constant path. -/
theorem trans_symm' (hp : ∀ t, p t ∈ S) : (p.trans p.symm).HomotopicIn S (Path.refl a) := by
  refine ⟨trans_mem hp (symm_mem hp), fun _ => by simpa using hp 0, ?_⟩
  rw [subtypeMk_trans p _ hp (symm_mem hp), subtypeMk_symm p hp, ← Path.Homotopic.Quotient.eq,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm]
  rfl

/-- The reverse of a path followed by the path is homotopic to the constant path. -/
theorem symm_trans' (hp : ∀ t, p t ∈ S) : (p.symm.trans p).HomotopicIn S (Path.refl b) := by
  simpa using trans_symm' (p := p.symm) (symm_mem hp)

end HomotopicIn

/-- The piece of a path up to a later time is the piece up to an earlier one followed by the piece
between, inside any set that holds the path. -/
theorem homotopicIn_subpath_trans {p : Path a b} (hp : ∀ t, p t ∈ S) (u v w : I) :
    ((p.subpath u v).trans (p.subpath v w)).HomotopicIn S (p.subpath u w) := by
  have hs : ∀ s s' : I, ∀ t, p.subpath s s' t ∈ S := fun s s' t => hp _
  refine ⟨trans_mem (hs u v) (hs v w), hs u w, ?_⟩
  rw [subtypeMk_trans _ _ (hs u v) (hs v w)]
  exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
    ⟨Path.Homotopy.subpathTransSubpath (p.subtypeMk hp) u v w⟩

end Path

namespace FarFloer.FibredDetection

variable {X : Type*} [TopologicalSpace X] {A B C : Set X}

/-- The inclusion of `A` in `B` is onto on fundamental groupoids. -/
structure IsGroupoidOnto (A B : Set X) : Prop where
  subset : A ⊆ B
  joined : ∀ b ∈ B, ∃ a ∈ A, ∃ η : Path b a, ∀ t, η t ∈ B
  onto : ∀ {a a' : X}, a ∈ A → a' ∈ A → ∀ p : Path a a', (∀ t, p t ∈ B) →
    ∃ q : Path a a', (∀ t, q t ∈ A) ∧ p.HomotopicIn B q

/-- The inclusion of `A` in `B` is an equivalence of fundamental groupoids. -/
structure IsGroupoidEquiv (A B : Set X) : Prop extends IsGroupoidOnto A B where
  extends' : ∀ {H : Type} [Group H] {Φ : ∀ a b : X, Path a b → H}, IsCocycleOn A Φ →
    ∃ Ψ : ∀ a b : X, Path a b → H, IsCocycleOn B Ψ ∧
      ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ A) → Ψ _ _ p = Φ _ _ p

namespace IsGroupoidOnto

/-- Two cocycles on `B` that agree on the paths in `A` agree on the paths in `B` with ends in
`A`. -/
theorem eq_of_eqOn (h : IsGroupoidOnto A B) {H : Type*} [Group H]
    {Φ Ψ : ∀ a b : X, Path a b → H} (hΦ : IsCocycleOn B Φ) (hΨ : IsCocycleOn B Ψ)
    (he : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ A) → Φ _ _ p = Ψ _ _ p) {a a' : X} (ha : a ∈ A)
    (ha' : a' ∈ A) (p : Path a a') (hp : ∀ t, p t ∈ B) : Φ _ _ p = Ψ _ _ p := by
  obtain ⟨q, hq, hpq⟩ := h.onto ha ha' p hp
  rw [hpq.cocycle_eq hΦ, hpq.cocycle_eq hΨ, he q hq]

/-- The identity inclusion is onto. -/
theorem refl (A : Set X) : IsGroupoidOnto A A :=
  ⟨subset_rfl, fun b hb => ⟨b, hb, Path.refl b, fun _ => hb⟩,
    fun _ _ p hp => ⟨p, hp, Path.HomotopicIn.refl hp⟩⟩

/-- Composition. -/
theorem trans (h : IsGroupoidOnto A B) (h' : IsGroupoidOnto B C) : IsGroupoidOnto A C where
  subset := h.subset.trans h'.subset
  joined c hc := by
    obtain ⟨b, hb, η, hη⟩ := h'.joined c hc
    obtain ⟨a, ha, ξ, hξ⟩ := h.joined b hb
    exact ⟨a, ha, η.trans ξ, Path.trans_mem hη fun t => h'.subset (hξ t)⟩
  onto ha ha' p hp := by
    obtain ⟨q, hq, hpq⟩ := h'.onto (h.subset ha) (h.subset ha') p hp
    obtain ⟨r, hr, hqr⟩ := h.onto ha ha' q hq
    exact ⟨r, hr, hpq.trans (hqr.mono h'.subset)⟩

/-- If `A` is onto in each of two open sets, and each common point is joined in the intersection
to a point of `A`, then `A` is onto in their union. -/
theorem union {V₁ V₂ : Set X} (hA : A ⊆ V₁ ∪ V₂) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (h₁ : IsGroupoidOnto (A ∩ V₁) V₁) (h₂ : IsGroupoidOnto (A ∩ V₂) V₂)
    (h₁₂ : ∀ x ∈ V₁ ∩ V₂, ∃ a ∈ A, ∃ η : Path x a, ∀ t, η t ∈ V₁ ∩ V₂) :
    IsGroupoidOnto A (V₁ ∪ V₂) where
  subset := hA
  joined b hb := by
    rcases hb with hb | hb
    · obtain ⟨a, ha, η, hη⟩ := h₁.joined b hb
      exact ⟨a, ha.1, η, fun t => Or.inl (hη t)⟩
    · obtain ⟨a, ha, η, hη⟩ := h₂.joined b hb
      exact ⟨a, ha.1, η, fun t => Or.inr (hη t)⟩
  onto {a a'} ha ha' p hp := by
    classical
    let W : Bool → Set X := fun i => if i then V₁ else V₂
    have hW : ∀ i, W i ⊆ V₁ ∪ V₂ := fun i => by cases i <;> simp [W]
    have honto : ∀ i, IsGroupoidOnto (A ∩ W i) (W i) := fun i => by
      cases i
      exacts [h₂, h₁]
    have hmeet : ∀ i j, i ≠ j → ∀ x ∈ W i, x ∈ W j →
        ∃ c ∈ A, ∃ η : Path x c, (∀ t, η t ∈ W i) ∧ ∀ t, η t ∈ W j := by
      intro i j hij x hi hj
      obtain ⟨c, hc, η, hη⟩ := h₁₂ x (by cases i <;> cases j <;> simp_all [W])
      refine ⟨c, hc, η, fun t => ?_, fun t => ?_⟩ <;> [cases i; cases j] <;>
        first | exact (hη t).1 | exact (hη t).2
    obtain ⟨τ, hτ0, hτm, ⟨n, hn⟩, hτ⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => p ⁻¹' W i)
        (fun i => by cases i <;> simp only [W, Bool.false_eq_true, if_false, if_true] <;>
          [exact hV₂.preimage p.continuous; exact hV₁.preimage p.continuous])
        (fun t _ => mem_iUnion.2 ((hp t).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩))
    choose ι hι using hτ
    have hpiece : ∀ k t, p.subpath (τ k) (τ (k + 1)) t ∈ W (ι k) :=
      fun k => subpath_mem_of_le p (hτm (Nat.le_succ k)) fun x hx => hι k hx
    -- the invariant: a path in `A` followed by a tail in one of the sets
    have key : ∀ k, ∃ (i : Bool) (c : X) (q : Path (p 0) c) (r : Path c (p (τ k))),
        c ∈ A ∧ (∀ t, q t ∈ A) ∧ (∀ t, r t ∈ W i) ∧
          (p.subpath 0 (τ k)).HomotopicIn (V₁ ∪ V₂) (q.trans r) := by
      intro k
      induction k with
      | zero =>
        have h0 : p 0 ∈ A := by simpa using ha
        obtain ⟨i, hi⟩ : ∃ i, p 0 ∈ W i :=
          (hp 0).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
        rw [hτ0]
        refine ⟨i, p 0, Path.refl _, Path.refl _, h0, fun _ => h0, fun _ => hi, ?_⟩
        rw [Path.subpath_self]
        exact (Path.HomotopicIn.refl_trans' fun _ => hp 0).symm
      | succ k ih =>
        obtain ⟨i, c, q, r, hc, hq, hr, hhom⟩ := ih
        have hstep := (Path.homotopicIn_subpath_trans hp 0 (τ k) (τ (k + 1))).symm.trans
          (hhom.hcomp (Path.HomotopicIn.refl fun t => hW _ (hpiece k t)))
        have hqU : ∀ t, q t ∈ V₁ ∪ V₂ := fun t => hA (hq t)
        have hrU : ∀ t, r t ∈ V₁ ∪ V₂ := fun t => hW i (hr t)
        have heU : ∀ t, p.subpath (τ k) (τ (k + 1)) t ∈ V₁ ∪ V₂ := fun t => hW _ (hpiece k t)
        rcases eq_or_ne i (ι k) with rfl | hne
        · exact ⟨ι k, c, q, r.trans (p.subpath (τ k) (τ (k + 1))), hc, hq,
            Path.trans_mem hr (hpiece k), hstep.trans (Path.HomotopicIn.assoc hqU hrU heU)⟩
        have hmem : p (τ k) ∈ W i ∧ p (τ k) ∈ W (ι k) :=
          ⟨by simpa using hr 1, by simpa using hpiece k 0⟩
        obtain ⟨d, hd, η, hηi, hηj⟩ := hmeet i (ι k) hne _ hmem.1 hmem.2
        obtain ⟨q', hq', hqq'⟩ := (honto i).onto (a := c) (a' := d)
          ⟨hc, by simpa using hr 0⟩ ⟨hd, by simpa using hηi 1⟩ (r.trans η)
          (Path.trans_mem hr hηi)
        refine ⟨ι k, d, q.trans q', η.symm.trans (p.subpath (τ k) (τ (k + 1))), hd,
          Path.trans_mem hq fun t => (hq' t).1,
          Path.trans_mem (Path.symm_mem hηj) (hpiece k), hstep.trans ?_⟩
        have hηU : ∀ t, η t ∈ V₁ ∪ V₂ := fun t => hW i (hηi t)
        have hq'U : ∀ t, q' t ∈ V₁ ∪ V₂ := fun t => hA (hq' t).1
        -- (q r) e = q ((r η) (η⁻¹ e)) = (q q') (η⁻¹ e)
        refine (Path.HomotopicIn.assoc hqU hrU heU).trans ?_
        refine Path.HomotopicIn.trans ?_ (Path.HomotopicIn.assoc hqU hq'U
          (Path.trans_mem (Path.symm_mem hηU) heU)).symm
        refine (Path.HomotopicIn.refl hqU).hcomp ?_
        refine Path.HomotopicIn.trans ?_ ((hqq'.mono (hW i)).hcomp
          (Path.HomotopicIn.refl (Path.trans_mem (Path.symm_mem hηU) heU)))
        refine Path.HomotopicIn.trans ?_ (Path.HomotopicIn.assoc hrU hηU
          (Path.trans_mem (Path.symm_mem hηU) heU)).symm
        refine (Path.HomotopicIn.refl hrU).hcomp ?_
        refine Path.HomotopicIn.trans ?_
          (Path.HomotopicIn.assoc hηU (Path.symm_mem hηU) heU)
        exact (Path.HomotopicIn.refl_trans' heU).symm.trans
          ((Path.HomotopicIn.trans_symm' hηU).symm.hcomp (Path.HomotopicIn.refl heU))
    obtain ⟨i, c, q, r, hc, hq, hr, hhom⟩ := key n
    have h1 : p (τ n) = a' := by rw [hn n le_rfl, p.target]
    obtain ⟨r', hr', hrr'⟩ := (honto i).onto (a := c) (a' := p (τ n))
      ⟨hc, by simpa using hr 0⟩ ⟨by rw [h1]; exact ha', by simpa using hr 1⟩ r hr
    refine ⟨(q.trans r').cast p.source.symm h1.symm, fun t => ?_, ?_⟩
    · exact Path.trans_mem hq (fun t => (hr' t).1) t
    have hfin : (p.subpath 0 (τ n)).HomotopicIn (V₁ ∪ V₂) (q.trans r') :=
      hhom.trans ((Path.HomotopicIn.refl fun t => hA (hq t)).hcomp (hrr'.mono (hW i)))
    obtain ⟨g₁, g₂, g⟩ := hfin
    refine ⟨hp, g₂, Path.Homotopic.of_forall_eq (fun t => ?_)
      (fun t => ?_) g⟩
    · refine Subtype.ext ?_
      show p t = p (Icc.convexComb 0 (τ n) t)
      rw [hn n le_rfl, Icc.convexComb_zero_one]
    · exact Subtype.ext rfl

/-- If `A` is onto in `C` and each point of `B ⊆ C` is joined in `B` to a point of `A ⊆ B`, then
`B` is onto in `C`. -/
theorem of_between (h : IsGroupoidOnto A C) (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hj : ∀ b ∈ B, ∃ a ∈ A, ∃ η : Path b a, ∀ t, η t ∈ B) : IsGroupoidOnto B C where
  subset := hBC
  joined c hc := by
    obtain ⟨a, ha, η, hη⟩ := h.joined c hc
    exact ⟨a, hAB ha, η, hη⟩
  onto {b b'} hb hb' p hp := by
    obtain ⟨a, ha, η, hη⟩ := hj b hb
    obtain ⟨a', ha', η', hη'⟩ := hj b' hb'
    have hη₁ := fun t => hBC (hη t)
    have hη₂ := fun t => hBC (hη' t)
    obtain ⟨q, hq, hpq⟩ := h.onto ha ha' (η.symm.trans (p.trans η'))
      (Path.trans_mem (Path.symm_mem hη₁) (Path.trans_mem hp hη₂))
    refine ⟨η.trans (q.trans η'.symm), Path.trans_mem hη
      (Path.trans_mem (fun t => hAB (hq t)) (Path.symm_mem hη')), ?_⟩
    refine Path.HomotopicIn.trans ?_ ((Path.HomotopicIn.refl hη₁).hcomp
      (hpq.hcomp (Path.HomotopicIn.refl (Path.symm_mem hη₂))))
    have hpη := Path.trans_mem hp hη₂
    refine Path.HomotopicIn.trans ?_ ((Path.HomotopicIn.refl hη₁).hcomp
      (Path.HomotopicIn.assoc (Path.symm_mem hη₁) hpη (Path.symm_mem hη₂)).symm)
    refine Path.HomotopicIn.trans ?_ (Path.HomotopicIn.assoc hη₁ (Path.symm_mem hη₁)
      (Path.trans_mem hpη (Path.symm_mem hη₂)))
    refine Path.HomotopicIn.trans ?_ ((Path.HomotopicIn.trans_symm' hη₁).symm.hcomp
      (Path.HomotopicIn.refl (Path.trans_mem hpη (Path.symm_mem hη₂))))
    refine Path.HomotopicIn.trans ?_
      (Path.HomotopicIn.refl_trans' (Path.trans_mem hpη (Path.symm_mem hη₂))).symm
    refine Path.HomotopicIn.trans ?_ (Path.HomotopicIn.assoc hp hη₂ (Path.symm_mem hη₂)).symm
    exact (Path.HomotopicIn.trans_refl' hp).symm.trans
      ((Path.HomotopicIn.refl hp).hcomp (Path.HomotopicIn.trans_symm' hη₂).symm)

end IsGroupoidOnto

namespace IsGroupoidEquiv

/-- The identity inclusion. -/
theorem refl (A : Set X) : IsGroupoidEquiv A A :=
  { IsGroupoidOnto.refl A with extends' := fun {_ _ Φ} h => ⟨Φ, h, fun _ _ => rfl⟩ }

/-- Composition. -/
theorem trans (h : IsGroupoidEquiv A B) (h' : IsGroupoidEquiv B C) : IsGroupoidEquiv A C :=
  { h.toIsGroupoidOnto.trans h'.toIsGroupoidOnto with
    extends' := fun {_ _ _} hΦ => by
      obtain ⟨Ψ, hΨ, hΨe⟩ := h.extends' hΦ
      obtain ⟨Θ, hΘ, hΘe⟩ := h'.extends' hΨ
      exact ⟨Θ, hΘ, fun p hp => (hΘe p fun t => h.subset (hp t)).trans (hΨe p hp)⟩ }

/-- **Gluing.**  If the intersection of two open sets is an equivalence into the second, the first
is one into the union. -/
theorem union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (h : IsGroupoidEquiv (U ∩ V) V) :
    IsGroupoidEquiv U (U ∪ V) :=
  { IsGroupoidOnto.union subset_union_left hU hV (by rw [inter_self]; exact .refl U)
      h.toIsGroupoidOnto fun x hx => ⟨x, hx.1, Path.refl x, fun _ => hx⟩ with
    extends' := fun {_ _ Φ} hΦ => by
      obtain ⟨Ψ, hΨ, hΨe⟩ := h.extends' (hΦ.mono inter_subset_left)
      obtain ⟨Θ, hΘ, hΘU, -⟩ := exists_isCocycleOn_union_of_eq hU hV hΦ hΨ
        fun p hpU hpV => (hΨe p fun t => ⟨hpU t, hpV t⟩).symm
      exact ⟨Θ, hΘ, hΘU⟩ }

/-- **Enlargement.**  If `A` is an equivalence into `C` and onto in `B ⊆ C`, then `B` is an
equivalence into `C`. -/
theorem of_subset (h : IsGroupoidEquiv A C) (h' : IsGroupoidOnto A B) (hBC : B ⊆ C) :
    IsGroupoidEquiv B C where
  toIsGroupoidOnto := h.toIsGroupoidOnto.of_between h'.subset hBC h'.joined
  extends' {H} _ Φ hΦ := by
    classical
    obtain ⟨Ψ, hΨ, hΨe⟩ := h.extends' (hΦ.mono h'.subset)
    have hΨB := hΨ.mono hBC
    -- change the extension by a gauge that makes it `Φ` on `B`
    choose a ha η hη using h'.joined
    let u : X → H := fun x =>
      if hx : x ∈ B then Ψ _ _ (η x hx) * (Φ _ _ (η x hx))⁻¹ else 1
    refine ⟨_, hΨ.gauge u, fun {x y} p hp => ?_⟩
    have hx : x ∈ B := by simpa using hp 0
    have hy : y ∈ B := by simpa using hp 1
    have hmem : ∀ t, (η x hx).symm.trans (p.trans (η y hy)) t ∈ B :=
      Path.trans_mem (Path.symm_mem (hη x hx)) (Path.trans_mem hp (hη y hy))
    have key := h'.eq_of_eqOn hΨB hΦ (fun q hq => hΨe q hq) (ha x hx) (ha y hy) _ hmem
    have inv : ∀ {Θ : ∀ a b : X, Path a b → H}, IsCocycleOn B Θ →
        Θ _ _ ((η x hx).symm.trans (p.trans (η y hy))) =
          (Θ _ _ (η x hx))⁻¹ * (Θ _ _ p * Θ _ _ (η y hy)) := by
      intro Θ hΘ
      rw [hΘ.1 _ _ (Path.symm_mem (hη x hx)) (Path.trans_mem hp (hη y hy)),
        hΘ.1 _ _ hp (hη y hy)]
      congr 1
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← hΘ.1 _ _ (Path.symm_mem (hη x hx)) (hη x hx),
        (Path.HomotopicIn.symm_trans' (hη x hx)).cocycle_eq hΘ]
      exact hΘ.refl (by simpa using hη x hx 1)
    rw [inv hΨB, inv hΦ] at key
    simp only [u, dif_pos hx, dif_pos hy, mul_inv_rev, inv_inv]
    calc Φ _ _ (η x hx) * (Ψ _ _ (η x hx))⁻¹ * Ψ _ _ p * (Ψ _ _ (η y hy) * (Φ _ _ (η y hy))⁻¹)
        = Φ _ _ (η x hx) * ((Ψ _ _ (η x hx))⁻¹ * (Ψ _ _ p * Ψ _ _ (η y hy))) *
            (Φ _ _ (η y hy))⁻¹ := by group
      _ = Φ _ _ p := by rw [key]; group

/-- **Increasing unions.**  A countable increasing union of open sets into each of which `A` is
an equivalence. -/
theorem iUnion {Y : ℕ → Set X} (hY : Monotone Y) (hopen : ∀ k, IsOpen (Y k))
    (h₀ : IsGroupoidEquiv A (Y 0)) (hsucc : ∀ k, IsGroupoidEquiv (Y k) (Y (k + 1))) :
    IsGroupoidEquiv A (⋃ k, Y k) := by
  classical
  have hA : ∀ k, IsGroupoidEquiv A (Y k) := fun k => by
    induction k with
    | zero => exact h₀
    | succ k ih => exact ih.trans (hsucc k)
  have hbound : ∀ {K : Set X}, IsCompact K → K ⊆ ⋃ k, Y k → ∃ k, K ⊆ Y k := fun hK hsub =>
    hK.elim_directed_cover Y hopen hsub hY.directed_le
  refine ⟨⟨(hA 0).subset.trans (subset_iUnion Y 0), fun b hb => ?_, fun {a a'} ha ha' p hp => ?_⟩,
    fun {H} _ Φ hΦ => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hb
    obtain ⟨a, ha, η, hη⟩ := (hA k).joined b hk
    exact ⟨a, ha, η, fun t => mem_iUnion.2 ⟨k, hη t⟩⟩
  · obtain ⟨k, hk⟩ := hbound (isCompact_range p.continuous) (range_subset_iff.2 hp)
    obtain ⟨q, hq, hpq⟩ := (hA k).onto ha ha' p fun t => hk (mem_range_self t)
    exact ⟨q, hq, hpq.mono (subset_iUnion Y k)⟩
  choose next hnext hnexte using fun k (Ψ : {Ψ : ∀ a b : X, Path a b → H // IsCocycleOn (Y k) Ψ}) =>
    (hsucc k).extends' Ψ.2
  obtain ⟨Ψ₀, hΨ₀, hΨ₀e⟩ := h₀.extends' hΦ
  let Ψ : ∀ k, {Ψ : ∀ a b : X, Path a b → H // IsCocycleOn (Y k) Ψ} :=
    Nat.rec ⟨Ψ₀, hΨ₀⟩ fun k Ψ => ⟨next k Ψ, hnext k Ψ⟩
  have hcompat : ∀ {k l : ℕ}, k ≤ l → ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y k) →
      (Ψ l).1 _ _ p = (Ψ k).1 _ _ p := by
    intro k l hkl a b p hp
    induction hkl with
    | refl => rfl
    | step hkm ih => exact (hnexte _ (Ψ _) p fun t => hY hkm (hp t)).trans ih
  let Θ : ∀ a b : X, Path a b → H := fun _ _ p =>
    if h : ∃ k, range p ⊆ Y k then (Ψ (Nat.find h)).1 _ _ p else 1
  have hval : ∀ {k : ℕ} {a b : X} (p : Path a b), (∀ t, p t ∈ Y k) →
      Θ _ _ p = (Ψ k).1 _ _ p := by
    intro k a b p hp
    have h : ∃ j, range p ⊆ Y j := ⟨k, range_subset_iff.2 hp⟩
    simp only [Θ, dif_pos h]
    exact (hcompat (Nat.find_min' h (range_subset_iff.2 hp)) p
      fun t => Nat.find_spec h (mem_range_self t)).symm
  refine ⟨Θ, ⟨fun {a b c} p q hp hq => ?_, fun {a b} p q hp hq hpq => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨k, hk⟩ := hbound ((isCompact_range p.continuous).union (isCompact_range q.continuous))
      (union_subset (range_subset_iff.2 hp) (range_subset_iff.2 hq))
    have hp' : ∀ t, p t ∈ Y k := fun t => hk (.inl (mem_range_self t))
    have hq' : ∀ t, q t ∈ Y k := fun t => hk (.inr (mem_range_self t))
    rw [hval p hp', hval q hq', hval _ (Path.trans_mem hp' hq'), (Ψ k).2.1 p q hp' hq']
  · obtain ⟨F, hF⟩ := Path.HomotopicIn.exists_homotopy
      (⟨hp, hq, hpq⟩ : p.HomotopicIn (⋃ k, Y k) q)
    obtain ⟨k, hk⟩ := hbound (isCompact_range F.continuous) (range_subset_iff.2 hF)
    have hFk : p.HomotopicIn (Y k) q :=
      Path.HomotopicIn.of_homotopy F fun x => hk (mem_range_self x)
    rw [hval p hFk.mem_left, hval q hFk.mem_right, hFk.cocycle_eq (Ψ k).2]
  · exact (hval p fun t => (hA 0).subset (hp t)).trans (hΨ₀e p hp)

/-- **Pushes.**  A set is an equivalence into a larger one that is moved into it by a family of
maps of the larger set which keep the smaller one. -/
theorem of_push (hAB : A ⊆ B) (h : I × X → X) (hc : ContinuousOn h (univ ×ˢ B))
    (h0 : ∀ x ∈ B, h (0, x) = x) (hB : ∀ u, ∀ x ∈ B, h (u, x) ∈ B)
    (hA : ∀ u, ∀ x ∈ A, h (u, x) ∈ A) (h1 : ∀ x ∈ B, h (1, x) ∈ A) :
    IsGroupoidEquiv A B := by
  classical
  let track : ∀ x ∈ B, Path x (h (1, x)) := fun x hx =>
    { toFun := fun u => h (u, x)
      continuous_toFun := hc.comp_continuous (by fun_prop) fun u => ⟨mem_univ _, hx⟩
      source' := h0 x hx
      target' := rfl }
  let moved : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ B) → Path (h (1, a)) (h (1, b)) :=
    fun p hp =>
    { toFun := fun t => h (1, p t)
      continuous_toFun := hc.comp_continuous (by fun_prop) fun t => ⟨mem_univ _, hp t⟩
      source' := by simp
      target' := by simp }
  have hmov : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ B), ∀ t, moved p hp t ∈ A :=
    fun p hp t => h1 _ (hp t)
  -- the square between a path and its push
  have square : ∀ {S : Set X}, (∀ u, ∀ x ∈ S, h (u, x) ∈ S) → ∀ {a b : X} (p : Path a b)
      (hp : ∀ t, p t ∈ B) (ha : a ∈ B) (hb : b ∈ B), (∀ t, p t ∈ S) →
      ((track a ha).trans (moved p hp)).HomotopicIn S (p.trans (track b hb)) := by
    intro S hSi a b p hp ha hb hS
    let F : C(I × I, S) := ⟨fun z => ⟨h (z.1, p z.2), hSi _ _ (hS _)⟩, Continuous.subtype_mk
      (hc.comp_continuous (by fun_prop) fun z => ⟨mem_univ _, hp _⟩) _⟩
    let e₁ : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun u => (u, 0), by fun_prop⟩, rfl, rfl⟩
    let e₂ : Path ((1 : I), (0 : I)) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
    let e₃ : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
    let e₄ : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun u => (u, 1), by fun_prop⟩, rfl, rfl⟩
    have := unitInterval.simplyConnectedSpace_prod
    have g := (SimplyConnectedSpace.paths_homotopic (e₁.trans e₂) (e₃.trans e₄)).map F
    refine ⟨Path.trans_mem (fun u => hSi _ _ (by simpa using hS 0)) fun t => hSi _ _ (hS t),
      Path.trans_mem hS fun u => hSi _ _ (by simpa using hS 1),
      Path.Homotopic.of_forall_eq (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) g⟩
    · show ((track a ha).trans (moved p hp)) t = h (((e₁.trans e₂) t).1, p ((e₁.trans e₂) t).2)
      simp only [Path.trans_apply]
      split_ifs
      · exact congrArg (fun x => h (_, x)) p.source.symm
      · rfl
    · show (p.trans (track b hb)) t = h (((e₃.trans e₄) t).1, p ((e₃.trans e₄) t).2)
      simp only [Path.trans_apply]
      split_ifs
      · exact (h0 _ (hp _)).symm
      · exact congrArg (fun x => h (_, x)) p.target.symm
  refine ⟨⟨hAB, fun b hb => ⟨_, h1 b hb, track b hb, fun u => hB u b hb⟩,
    fun {a a'} ha ha' p hp => ?_⟩, fun {H} _ Φ hΦ => ?_⟩
  · have hT : ∀ t, track a (hAB ha) t ∈ A := fun u => hA u a ha
    have hT' : ∀ t, track a' (hAB ha') t ∈ A := fun u => hA u a' ha'
    have hm := hmov p hp
    refine ⟨_, Path.trans_mem hT (Path.trans_mem hm (Path.symm_mem hT')), ?_⟩
    have hTB := fun t => hAB (hT t)
    have hTB' := fun t => hAB (hT' t)
    have hmB := fun t => hAB (hm t)
    refine Path.HomotopicIn.trans ?_ (Path.HomotopicIn.assoc hTB hmB (Path.symm_mem hTB'))
    refine Path.HomotopicIn.trans ?_
      ((square hB p hp (hAB ha) (hAB ha') hp).symm.hcomp (.refl (Path.symm_mem hTB')))
    exact (Path.HomotopicIn.trans_refl' hp).symm.trans
      (((Path.HomotopicIn.refl hp).hcomp (Path.HomotopicIn.trans_symm' hTB').symm).trans
        (Path.HomotopicIn.assoc hp hTB' (Path.symm_mem hTB')).symm)
  · let Ψ₀ : ∀ a b : X, Path a b → H := fun _ _ p =>
      if hp : ∀ t, p t ∈ B then Φ _ _ (moved p hp) else 1
    have hΨ₀ : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ B),
        Ψ₀ _ _ p = Φ _ _ (moved p hp) := fun p hp => dif_pos hp
    have hcoc : IsCocycleOn B Ψ₀ := by
      refine ⟨fun {a b c} p q hp hq => ?_, fun {a b} p q hp hq hpq => ?_⟩
      · rw [hΨ₀ p hp, hΨ₀ q hq, hΨ₀ _ (Path.trans_mem hp hq),
          ← hΦ.1 _ _ (hmov p hp) (hmov q hq)]
        congr 1
        ext t
        show h (1, (p.trans q) t) = ((moved p hp).trans (moved q hq)) t
        simp only [Path.trans_apply]
        split_ifs <;> rfl
      · obtain ⟨F, hF⟩ :=
          Path.HomotopicIn.exists_homotopy (⟨hp, hq, hpq⟩ : p.HomotopicIn B q)
        let G : (moved p hp).Homotopy (moved q hq) :=
          { toFun := fun z => h (1, F z)
            continuous_toFun := hc.comp_continuous (by fun_prop) fun z => ⟨mem_univ _, hF z⟩
            map_zero_left := fun t => congrArg (fun x => h (1, x)) (F.apply_zero t)
            map_one_left := fun t => congrArg (fun x => h (1, x)) (F.apply_one t)
            prop' := fun t z hz => congrArg (fun x => h (1, x)) (F.eq_fst t hz) }
        rw [hΨ₀ p hp, hΨ₀ q hq]
        exact (Path.HomotopicIn.of_homotopy G fun z => h1 _ (hF z)).cocycle_eq hΦ
    let u : X → H := fun x => if hx : x ∈ A then Φ _ _ (track x (hAB hx)) else 1
    refine ⟨_, hcoc.gauge fun x => (u x)⁻¹, fun {a b} p hp => ?_⟩
    have ha : a ∈ A := by simpa using hp 0
    have hb : b ∈ A := by simpa using hp 1
    have hpB := fun t => hAB (hp t)
    have key := (square hA p hpB (hAB ha) (hAB hb) hp).cocycle_eq hΦ
    rw [hΦ.1 (track a (hAB ha)) (moved p hpB) (fun v => hA v a ha) (hmov p hpB),
      hΦ.1 p (track b (hAB hb)) hp (fun v => hA v b hb)] at key
    show (u a)⁻¹⁻¹ * Ψ₀ _ _ p * (u b)⁻¹ = Φ _ _ p
    rw [hΨ₀ p hpB, inv_inv, mul_inv_eq_iff_eq_mul]
    simpa only [u, dif_pos ha, dif_pos hb] using key

end IsGroupoidEquiv

end FarFloer.FibredDetection
