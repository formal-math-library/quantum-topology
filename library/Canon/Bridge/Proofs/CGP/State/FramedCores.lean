/-
Ribbon graphs with the same cores and squares whose framings can be joined by straight segments.
-/
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Cores
import Canon.Other.Proofs.Lemmas.Manifold.TangentLine
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Graphs on common cores

Two embedded ribbon graphs that have the same cores with the same colours and directions and the
same squares, run at possibly different horizontal speeds, have their arcs attached at
corresponding places.  If at each common point the segment between the two band vectors avoids
the velocity, and at free ends the vectors are positively proportional, the identity carries one
graph onto the other.

## Main definitions

* `CGP.IsLevelChange ρ`: `ρ` is a change of parameter of the square along its horizontal lines.
* `CGP.IsBaseChange ρ`: `ρ` is a change of parameter of the square that keeps the two bases and
  increases along them.

## Main results

* `CGP.isCarriedBy_id_of_segments`: the identity carries the one graph onto the other.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace CGP

open Canon (EmbeddedRibbonGraph CouponLabel TangleEnd lineBetween)

/-- The map `ρ` is a smooth bijection of the unit square that keeps heights and the two vertical
sides and increases along horizontal lines. -/
structure IsLevelChange (ρ : ℝ × ℝ → ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  bijOn : BijOn ρ (Icc 0 1) (Icc 0 1)
  level : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, (ρ q).2 = q.2
  side : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, q.1 = 0 ∨ q.1 = 1 → ρ q = q
  pos : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, 0 < (fderiv ℝ ρ q (1, 0)).1

/-- The map `ρ` is a smooth bijection of the unit square that keeps its corners and takes each of
the two horizontal sides to itself, increasing along it. -/
structure IsBaseChange (ρ : ℝ × ℝ → ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  bijOn : BijOn ρ (Icc 0 1) (Icc 0 1)
  level : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, q.2 = 0 ∨ q.2 = 1 → (ρ q).2 = q.2
  corner : ∀ q : ℝ × ℝ, (q.1 = 0 ∨ q.1 = 1) → (q.2 = 0 ∨ q.2 = 1) → ρ q = q
  pos : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, q.2 = 0 ∨ q.2 = 1 → 0 < (fderiv ℝ ρ q (1, 0)).1

/-- A change of parameter along horizontal lines keeps the two bases. -/
theorem IsLevelChange.isBaseChange {ρ : ℝ × ℝ → ℝ × ℝ} (h : IsLevelChange ρ) : IsBaseChange ρ :=
  ⟨h.contDiff, h.bijOn, fun q hq _ => h.level q hq, fun q h1 h2 => h.side q
    (by obtain ⟨x, y⟩ := q; rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [Prod.le_def]) h1,
    fun q hq _ => h.pos q hq⟩

namespace IsBaseChange

variable {ρ : ℝ × ℝ → ℝ × ℝ} (h : IsBaseChange ρ)
include h

/-- Along a horizontal side the change of parameter increases. -/
theorem strictMonoOn {y : ℝ} (hy : y = 0 ∨ y = 1) :
    StrictMonoOn (fun x => (ρ (x, y)).1) (Icc 0 1) := by
  have hy' : y ∈ Icc (0 : ℝ) 1 := by rcases hy with rfl | rfl <;> simp
  have hd : ∀ x, HasDerivAt (fun x => (ρ (x, y)).1) (fderiv ℝ ρ (x, y) (1, 0)).1 x := fun x => by
    have hl : HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : ℝ)) x :=
      HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y)
    exact (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, y)) x
      (h.contDiff.differentiable (by simp) (x, y)).hasFDerivAt hl).fst
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [(hd x).deriv]
  exact h.pos _ ⟨⟨(interior_subset hx).1, hy'.1⟩, (interior_subset hx).2, hy'.2⟩ hy

/-- On a horizontal side the derivative along the side is horizontal. -/
theorem fderiv_horizontal {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) (hb : q.2 = 0 ∨ q.2 = 1) :
    fderiv ℝ ρ q (1, 0) = ((fderiv ℝ ρ q (1, 0)).1, 0) := by
  refine Prod.ext rfl ?_
  have hy : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.2, hq.2.2⟩
  have hl : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2)
  have hd : HasDerivAt (fun x => (ρ (x, q.2)).2) (fderiv ℝ ρ q (1, 0)).2 q.1 :=
    (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, q.2)) q.1
      (h.contDiff.differentiable (by simp) q).hasFDerivAt hl).snd
  have hc : HasDerivWithinAt (fun x => (ρ (x, q.2)).2) 0 (Icc 0 1) q.1 :=
    (hasDerivWithinAt_const q.1 (Icc (0 : ℝ) 1) q.2).congr
      (fun x hx => h.level (x, q.2) ⟨⟨hx.1, hy.1⟩, hx.2, hy.2⟩ hb)
      (h.level q hq hb)
  exact (uniqueDiffOn_Icc zero_lt_one _ ⟨hq.1.1, hq.2.1⟩).eq_deriv _ hd.hasDerivWithinAt hc

end IsBaseChange

namespace IsLevelChange

variable {ρ : ℝ × ℝ → ℝ × ℝ} (h : IsLevelChange ρ)
include h

/-- Along a horizontal line the change of parameter increases. -/
theorem strictMonoOn {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun x => (ρ (x, y)).1) (Icc 0 1) := by
  have hd : ∀ x, HasDerivAt (fun x => (ρ (x, y)).1) (fderiv ℝ ρ (x, y) (1, 0)).1 x := fun x => by
    have hl : HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : ℝ)) x :=
      HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y)
    exact (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, y)) x
      (h.contDiff.differentiable (by simp) (x, y)).hasFDerivAt hl).fst
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [(hd x).deriv]
  exact h.pos _ ⟨⟨(interior_subset hx).1, hy.1⟩, (interior_subset hx).2, hy.2⟩

/-- On a horizontal line inside the square the derivative along the line is horizontal. -/
theorem fderiv_horizontal {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    fderiv ℝ ρ q (1, 0) = ((fderiv ℝ ρ q (1, 0)).1, 0) := by
  refine Prod.ext rfl ?_
  have hy : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.2, hq.2.2⟩
  have hl : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2)
  have hd : HasDerivAt (fun x => (ρ (x, q.2)).2) (fderiv ℝ ρ q (1, 0)).2 q.1 :=
    (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, q.2)) q.1
      (h.contDiff.differentiable (by simp) q).hasFDerivAt hl).snd
  have hc : HasDerivWithinAt (fun x => (ρ (x, q.2)).2) 0 (Icc 0 1) q.1 :=
    (hasDerivWithinAt_const q.1 (Icc (0 : ℝ) 1) q.2).congr
      (fun x hx => h.level (x, q.2) ⟨⟨hx.1, hy.1⟩, hx.2, hy.2⟩)
      (h.level q hq)
  exact (uniqueDiffOn_Icc zero_lt_one _ ⟨hq.1.1, hq.2.1⟩).eq_deriv _ hd.hasDerivWithinAt hc

end IsLevelChange

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T T' : EmbeddedRibbonGraph κ Coupon I M}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- An end attached to a square lies on it. -/
theorem end_mem_coupon (i : Fin T.numEdges) (b : Fin 2) {c : Fin T.numCoupons}
    {p : (T.label c).Port} (h : T.endpoint (i, b) = Sum.inl ⟨c, p⟩) :
    (T.edge i ((b : ℕ) : ℝ)).proj = T.coupon c ((T.label c).portPoint p) :=
  (T.attached i b c p h).2.2.1

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Every place of a coupon of the one graph is taken by the change of parameter to a place of
the corresponding coupon of the other, taken by the same end. -/
theorem exists_port {eE : Fin T.numEdges ≃ Fin T'.numEdges}
    (hend : ∀ i (b : Fin 2),
      (T'.edge (eE i) ((b : ℕ) : ℝ)).proj = (T.edge i ((b : ℕ) : ℝ)).proj)
    {eC : Fin T.numCoupons ≃ Fin T'.numCoupons} {ρ : Fin T.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hρ : ∀ c, IsBaseChange (ρ c))
    (hK : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c q = T'.coupon (eC c) (ρ c q))
    {i : Fin T.numEdges} {b : Fin 2} {c : Fin T.numCoupons} {p : (T.label c).Port}
    (h : T.endpoint (i, b) = Sum.inl ⟨c, p⟩) :
    ∃ p' : (T'.label (eC c)).Port, T'.endpoint (eE i, b) = Sum.inl ⟨eC c, p'⟩ ∧
      ρ c ((T.label c).portPoint p) = (T'.label (eC c)).portPoint p' := by
  have hp := (T.label c).portPoint_mem p
  have he : (T'.edge (eE i) ((b : ℕ) : ℝ)).proj =
      T'.coupon (eC c) (ρ c ((T.label c).portPoint p)) :=
    ((hend i b).trans (end_mem_coupon i b h)).trans (hK c _ hp)
  cases h' : T'.endpoint (eE i, b) with
  | inr e => exact absurd ⟨_, (hρ c).bijOn.mapsTo hp, he.symm⟩ (T'.end_notMem_coupon _ _ e h' _)
  | inl x =>
    obtain ⟨c', p'⟩ := x
    have := T'.injOn_coupon (x₁ := (c', (T'.label c').portPoint p'))
      (x₂ := (eC c, ρ c ((T.label c).portPoint p))) ((T'.label c').portPoint_mem p')
      ((hρ c).bijOn.mapsTo hp) ((end_mem_coupon _ b h').symm.trans he)
    obtain rfl : c' = eC c := congrArg Prod.fst this
    exact ⟨p', rfl, (congrArg Prod.snd this).symm⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Every place of a coupon of the other graph comes from one of the corresponding coupon. -/
theorem exists_port_symm {eE : Fin T.numEdges ≃ Fin T'.numEdges}
    (hend : ∀ i (b : Fin 2),
      (T'.edge (eE i) ((b : ℕ) : ℝ)).proj = (T.edge i ((b : ℕ) : ℝ)).proj)
    {eC : Fin T.numCoupons ≃ Fin T'.numCoupons} {ρ : Fin T.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hρ : ∀ c, IsBaseChange (ρ c))
    (hK : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c q = T'.coupon (eC c) (ρ c q))
    (c : Fin T.numCoupons) (p' : (T'.label (eC c)).Port) :
    ∃ p : (T.label c).Port, ρ c ((T.label c).portPoint p) = (T'.label (eC c)).portPoint p' := by
  obtain ⟨⟨i', b⟩, h'⟩ := T'.endpoint.surjective (Sum.inl ⟨eC c, p'⟩)
  obtain ⟨i, rfl⟩ := eE.surjective i'
  obtain ⟨q, hq, hq'⟩ := (hρ c).bijOn.surjOn ((T'.label (eC c)).portPoint_mem p')
  have he : (T.edge i ((b : ℕ) : ℝ)).proj = T.coupon c q := by
    rw [← hend i b, end_mem_coupon _ b h', hK c q hq, hq']
  cases h : T.endpoint (i, b) with
  | inr e => exact absurd ⟨q, hq, he.symm⟩ (T.end_notMem_coupon _ _ e h _)
  | inl x =>
    obtain ⟨c₁, p⟩ := x
    have := T.injOn_coupon (x₁ := (c₁, (T.label c₁).portPoint p)) (x₂ := (c, q))
      ((T.label c₁).portPoint_mem p) hq ((end_mem_coupon _ b h).symm.trans he)
    obtain rfl : c₁ = c := congrArg Prod.fst this
    exact ⟨p, (congrArg (ρ c₁) (congrArg Prod.snd this)).trans hq'⟩

/-- An increasing map between initial segments of the natural numbers that is onto keeps the
numbers. -/
theorem eq_of_strictMono_surjective {n m : ℕ} {f : Fin n → Fin m} (hf : StrictMono f)
    (hs : Surjective f) : n = m ∧ ∀ j, (f j : ℕ) = j := by
  obtain rfl : n = m := by simpa using Fintype.card_of_bijective (α := Fin n) ⟨hf.injective, hs⟩
  exact ⟨rfl, fun j => congrArg Fin.val (DFunLike.congr_fun
    (Subsingleton.elim (hf.orderIsoOfSurjective f hs) (OrderIso.refl _)) j)⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **The attached places correspond.**  The changes of parameter fix the places, and the labels
have the same ends. -/
theorem port_correspondence {eE : Fin T.numEdges ≃ Fin T'.numEdges}
    (hend : ∀ i (b : Fin 2),
      (T'.edge (eE i) ((b : ℕ) : ℝ)).proj = (T.edge i ((b : ℕ) : ℝ)).proj)
    (hcol : ∀ i, T'.edgeColour (eE i) = T.edgeColour i)
    {eC : Fin T.numCoupons ≃ Fin T'.numCoupons} {ρ : Fin T.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hρ : ∀ c, IsBaseChange (ρ c))
    (hK : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c q = T'.coupon (eC c) (ρ c q))
    (c : Fin T.numCoupons) :
    (∀ p, ρ c ((T.label c).portPoint p) = (T.label c).portPoint p) ∧
      (T'.label (eC c)).bottom = (T.label c).bottom ∧ (T'.label (eC c)).top = (T.label c).top := by
  set a := T.label c
  set a' := T'.label (eC c)
  have hx : ∀ (n : ℕ), StrictMono fun j : Fin n => (((j : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) :=
    fun n j k hjk => div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hjk 1)
      (by positivity)
  have hxI : ∀ (n : ℕ) (j : Fin n), (((j : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) ∈ Icc (0 : ℝ) 1 :=
    fun n j => ⟨by positivity, (div_le_one (by positivity)).2 (by
      exact_mod_cast Nat.succ_le_succ j.isLt.le)⟩
  have hfwd : ∀ p, ∃ p', ρ c (a.portPoint p) = a'.portPoint p' ∧
      ∃ i b, T.endpoint (i, b) = Sum.inl ⟨c, p⟩ ∧ T'.endpoint (eE i, b) = Sum.inl ⟨eC c, p'⟩ := by
    intro p
    obtain ⟨⟨i, b⟩, h⟩ := T.endpoint.surjective (Sum.inl ⟨c, p⟩)
    obtain ⟨p', h', e⟩ := exists_port hend hρ hK h
    exact ⟨p', e, i, b, h, h'⟩
  choose f hf hfi using hfwd
  have hlev : ∀ p, (a'.portPoint (f p)).2 = (a.portPoint p).2 := fun p => by
    rw [← hf]
    exact (hρ c).level _ (a.portPoint_mem p) (by rcases p with p | p <;> simp [CouponLabel.portPoint])
  have hbot : ∀ j, ∃ k, f (Sum.inl j) = Sum.inl k := fun j => by
    have h := hlev (Sum.inl j)
    rcases hk : f (Sum.inl j) with k | k <;> rw [hk] at h
    · exact ⟨k, rfl⟩
    · simp [CouponLabel.portPoint] at h
  have htop : ∀ j, ∃ k, f (Sum.inr j) = Sum.inr k := fun j => by
    have h := hlev (Sum.inr j)
    rcases hk : f (Sum.inr j) with k | k <;> rw [hk] at h
    · simp [CouponLabel.portPoint] at h
    · exact ⟨k, rfl⟩
  choose f₀ hf₀ using hbot
  choose f₁ hf₁ using htop
  -- along either side the places are taken increasingly onto the places
  have hmono₀ : StrictMono f₀ := fun j k hjk => by
    have h := (hρ c).strictMonoOn (Or.inl rfl) (hxI _ j) (hxI _ k) (hx _ hjk)
    have e : ∀ l : Fin a.bottom.length,
        (ρ c ((((l : ℕ) + 1 : ℝ) / ((a.bottom.length : ℝ) + 1)), 0)).1 =
        ((f₀ l : ℕ) + 1 : ℝ) / ((a'.bottom.length : ℝ) + 1) := fun l =>
      congrArg Prod.fst ((hf (Sum.inl l)).trans (congrArg a'.portPoint (hf₀ l)))
    simp only [e] at h
    exact (hx _).lt_iff_lt.1 h
  have hmono₁ : StrictMono f₁ := fun j k hjk => by
    have h := (hρ c).strictMonoOn (Or.inr rfl) (hxI _ j) (hxI _ k) (hx _ hjk)
    have e : ∀ l : Fin a.top.length,
        (ρ c ((((l : ℕ) + 1 : ℝ) / ((a.top.length : ℝ) + 1)), 1)).1 =
        ((f₁ l : ℕ) + 1 : ℝ) / ((a'.top.length : ℝ) + 1) := fun l =>
      congrArg Prod.fst ((hf (Sum.inr l)).trans (congrArg a'.portPoint (hf₁ l)))
    simp only [e] at h
    exact (hx _).lt_iff_lt.1 h
  have hinj : Injective a'.portPoint := by
    rintro (j | j) (k | k) h <;>
      simp only [CouponLabel.portPoint, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · exact congrArg Sum.inl ((hx _).injective h.1)
    · norm_num at h
    · norm_num at h
    · exact congrArg Sum.inr ((hx _).injective h.1)
  have hsurj : ∀ p', ∃ p, f p = p' := fun p' => by
    obtain ⟨p, hp⟩ := exists_port_symm hend hρ hK c p'
    exact ⟨p, hinj ((hf p).symm.trans hp)⟩
  obtain ⟨hn₀, hid₀⟩ := eq_of_strictMono_surjective hmono₀ fun k => by
    obtain ⟨p | p, hp⟩ := hsurj (Sum.inl k)
    · exact ⟨p, Sum.inl_injective ((hf₀ p).symm.trans hp)⟩
    · exact absurd ((hf₁ p).symm.trans hp) Sum.inr_ne_inl
  obtain ⟨hn₁, hid₁⟩ := eq_of_strictMono_surjective hmono₁ fun k => by
    obtain ⟨p | p, hp⟩ := hsurj (Sum.inr k)
    · exact absurd ((hf₀ p).symm.trans hp) Sum.inl_ne_inr
    · exact ⟨p, Sum.inr_injective ((hf₁ p).symm.trans hp)⟩
  -- corresponding ends have one colour and one direction
  have hport : ∀ p, a'.portEnd (f p) = a.portEnd p ∨
      (a'.portEnd (f p)).1 = (a.portEnd p).1 ∧ a'.arrives (f p) = a.arrives p := fun p => by
    obtain ⟨i, b, h, h'⟩ := hfi p
    obtain ⟨hc, ha, -⟩ := T.attached i b c p h
    obtain ⟨hc', ha', -⟩ := T'.attached (eE i) b (eC c) (f p) h'
    exact Or.inr ⟨hc'.symm.trans ((hcol i).trans hc), ha'.symm.trans ha⟩
  refine ⟨fun p => ?_, ?_, ?_⟩
  · rw [hf]
    rcases p with j | j
    · rw [hf₀ j]
      simp only [CouponLabel.portPoint, Sum.elim_inl, hid₀ j]
      rw [show (a'.bottom.length : ℝ) = a.bottom.length by exact_mod_cast hn₀.symm]
    · rw [hf₁ j]
      simp only [CouponLabel.portPoint, Sum.elim_inr, hid₁ j]
      rw [show (a'.top.length : ℝ) = a.top.length by exact_mod_cast hn₁.symm]
  · refine (List.ext_get hn₀ fun j h₁ h₂ => ?_).symm
    have e : f₀ ⟨j, h₁⟩ = ⟨j, h₂⟩ := Fin.ext (hid₀ _)
    rcases hport (Sum.inl ⟨j, h₁⟩) with h | ⟨h, h'⟩
    · rw [hf₀, e] at h
      exact h.symm
    · rw [hf₀, e] at h h'
      exact (Prod.ext h h').symm
  · refine (List.ext_get hn₁ fun j h₁ h₂ => ?_).symm
    have e : f₁ ⟨j, h₁⟩ = ⟨j, h₂⟩ := Fin.ext (hid₁ _)
    rcases hport (Sum.inr ⟨j, h₁⟩) with h | ⟨h, h'⟩
    · rw [hf₁, e] at h
      exact h.symm
    · rw [hf₁, e] at h h'
      exact (Prod.ext h (Bool.not_inj h')).symm

omit [FiniteDimensional ℝ E] in
/-- **Common cores and squares, framings joined by segments.**  The identity carries the one
graph onto the other. -/
theorem isCarriedBy_id_of_segments (h : T.CoresLie T') (h' : T'.CoresLie T)
    (eC : Fin T.numCoupons ≃ Fin T'.numCoupons) (ρ : Fin T.numCoupons → ℝ × ℝ → ℝ × ℝ)
    (hρ : ∀ c, IsBaseChange (ρ c))
    (hK : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c q = T'.coupon (eC c) (ρ c q))
    (hbox : ∀ c, (T'.label (eC c)).bottom = (T.label c).bottom →
      (T'.label (eC c)).top = (T.label c).top → T'.label (eC c) = T.label c)
    (hseg : ∀ (e : T.Strand) (t : ℝ) (e' : T'.Strand) (t' : ℝ), t ∈ T.domain e →
      t' ∈ T'.domain e' → T'.curve e' t' = T.curve e t → ∀ u ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![(T'.velocity e' t' : E),
          (1 - u) • (show E from (T.band e t).2) + u • (show E from (T'.band e' t').2)])
    (hfree : ∀ i b k, T.endpoint (i, b) = Sum.inr k → ∀ (j : Fin T'.numEdges) (b' : Fin 2),
      (T'.edge j ((b' : ℕ) : ℝ)).proj = (T.edge i ((b : ℕ) : ℝ)).proj →
      ∃ a : ℝ, 0 < a ∧
        ((T'.edge j ((b' : ℕ) : ℝ)).2 : E) = a • ((T.edge i ((b : ℕ) : ℝ)).2 : E)) :
    EmbeddedRibbonGraph.IsCarriedBy id T T' := by
  obtain ⟨eL, eE, φ, χ, -, hEc, hφ, hχ, hχm, hφb, hχb⟩ :=
    EmbeddedRibbonGraph.exists_strandParameters h h' h'.loop_ne_edge_zero h.loop_ne_edge_zero
  have hend : ∀ i (b : Fin 2),
      (T'.edge (eE i) ((b : ℕ) : ℝ)).proj = (T.edge i ((b : ℕ) : ℝ)).proj := fun i b => by
    have hb : χ i ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
      fin_cases b
      · simpa using (hχ i).2.1.1
      · simpa using (hχ i).2.1.2
    have := hχb i _ (Canon.arcEnd_mem_Icc b)
    rwa [hb] at this
  have hports := port_correspondence hend hEc hρ hK
  have hlab : ∀ c, T'.label (eC c) = T.label c := fun c => hbox c (hports c).2.1 (hports c).2.2
  -- the parameters and the straight deformation
  let π : T.Strand → T'.Strand := Sum.map eL eE
  let g : T.Strand → ℝ → ℝ := Sum.elim φ χ
  have hg : ∀ e, ∀ t ∈ T.domain e, g e t ∈ T'.domain (π e) ∧
      T'.curve (π e) (g e t) = T.curve e t := by
    rintro (i | i) t ht
    exacts [⟨mem_univ _, hφb i t⟩, ⟨hχm i ht, hχb i t ht⟩]
  have hgs : ∀ e, ContDiffOn ℝ ∞ (g e) (T.domain e) := by
    rintro (i | i)
    exacts [(hφ i).1.contDiffOn, (hχ i).1]
  let F : T.Strand → ℝ × ℝ → TangentBundle I M := fun e p =>
    lineBetween (T.band e p.2) (T'.band (π e) (g e p.2)) p.1
  have hid : ∀ (x : M) (w : E), (Canon.differential I I id x w : E) = w := fun x w => by
    rw [Canon.differential, mfderiv_id]
    rfl
  have hFsnd : ∀ e u t, ((F e (u, t)).2 : E) =
      (1 - u) • (show E from (T.band e t).2) + u • (show E from (T'.band (π e) (g e t)).2) :=
    fun e u t => Canon.lineBetween_snd _ _ _
  refine EmbeddedRibbonGraph.IsCarriedBy.of_cores contMDiff_id injective_id
    (fun x => by rw [mfderiv_id]; exact fun a b hab => hab) (fun e t ht => ?_) (fun e' t' ht' => ?_)
    eC hlab (fun c => ⟨ρ c, (hρ c).contDiff, (hρ c).bijOn, ?_, hK c⟩) F (fun e => ?_)
    (fun e u hu t ht => ?_) (fun e t ht => ?_) (fun e t ht e' t' ht' hc => ?_)
    (fun i u hu b hb => ?_) (fun i u t => ?_)
  · obtain ⟨e', t', ht', hc, hcl, k, hk, hv⟩ := h e t ht
    exact ⟨e', t', ht', hc, hcl, k, hk, (hid _ _).trans hv⟩
  · obtain ⟨e, t, ht, hc, -⟩ := h' e' t' ht'
    exact ⟨e, t, ht, hc⟩
  · rintro q (hq | ⟨p, rfl⟩)
    · simp only [mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact (hρ c).corner _ (by simp) (by simp)
    · exact (hports c).1 p
  · intro p hp
    have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
      contMDiff_iff_contDiff.2 contDiff_snd
    refine Canon.contMDiffWithinAt_lineBetween
      (((T.contMDiffOn_band e).comp hsnd.contMDiffOn fun q hq => hq.2) p hp)
      ((((T'.contMDiffOn_band (π e)).comp (hgs e).contMDiffOn fun t ht => (hg e t ht).1).comp
        hsnd.contMDiffOn fun q hq => hq.2) p hp)
      ((contMDiff_iff_contDiff.2 contDiff_fst) p).contMDiffWithinAt hp fun q hq => ?_
    exact (hg e q.2 hq.2).2
  · refine ⟨rfl, ?_⟩
    obtain ⟨ht', hc⟩ := hg e t ht
    obtain ⟨k, hk, hv⟩ := EmbeddedRibbonGraph.exists_velocity_eq_smul h ht ht' hc
    have hs := hseg e t (π e) (g e t) ht ht' hc u hu
    rw [hid, hv, hFsnd]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [smul_smul] at hab
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hs _ _ hab
    exact ⟨(mul_eq_zero.1 h1).resolve_right hk.ne', h2⟩
  · refine Eq.trans ?_ (hid _ _).symm
    refine (hFsnd e 0 t).trans ?_
    refine (congrArg₂ (fun x y : E => x + y) ?_ (zero_smul ℝ (_ : E))).trans (add_zero _)
    exact (congrArg (· • (show E from (T.band e t).2)) (sub_zero (1 : ℝ))).trans (one_smul ℝ _)
  · obtain ⟨ht₁, hc₁⟩ := hg e t ht
    have hb' : T'.band e' t' = T'.band (π e) (g e t) :=
      T'.band_eq_of_curve_eq ht' ht₁ (hc.trans hc₁.symm)
    rw [hb']
    refine (hFsnd e 1 t).trans ?_
    refine (congrArg₂ (fun x y : E => x + y) ?_ (one_smul ℝ (_ : E))).trans (zero_add _)
    exact (congrArg (· • (show E from (T.band e t).2)) (sub_self (1 : ℝ))).trans (zero_smul ℝ _)
  · obtain ⟨b, rfl⟩ : ∃ b' : Fin 2, ((b' : ℕ) : ℝ) = b := by
      rcases hb with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    have hb1 : χ i ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
      fin_cases b
      · simpa using (hχ i).2.1.1
      · simpa using (hχ i).2.1.2
    obtain ⟨l, hl, hlv⟩ : ∃ l : ℝ, 0 < l ∧ ((T'.edge (eE i) ((b : ℕ) : ℝ)).2 : E) =
        l • ((T.edge i ((b : ℕ) : ℝ)).2 : E) := by
      cases hx : T.endpoint (i, b) with
      | inr k => exact hfree i b k hx (eE i) b (hend i b)
      | inl x =>
        obtain ⟨c, p⟩ := x
        obtain ⟨p', hx', hρp⟩ := exists_port hend hρ hK hx
        obtain ⟨-, har, hP, a, e, ha, hae, hv, hf⟩ := T.attached i b c p hx
        obtain ⟨-, har', hP', a', e', ha', hae', hv', hf'⟩ := T'.attached (eE i) b (eC c) p' hx'
        set q := (T.label c).portPoint p
        have hq : q ∈ Icc (0 : ℝ × ℝ) 1 := (T.label c).portPoint_mem p
        have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ × ℝ) 1) q := by
          rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt, ← Set.Icc_prod_Icc]
          exact (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one) _
            ⟨⟨hq.1.1, hq.2.1⟩, hq.1.2, hq.2.2⟩
        have hρd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ρ c) q :=
          ((hρ c).contDiff.differentiable (by simp) q).mdifferentiableAt
        have hd : ∀ v : ℝ × ℝ, (Canon.differential 𝓘(ℝ, ℝ × ℝ) I (T.coupon c) q v : E) =
            Canon.differential 𝓘(ℝ, ℝ × ℝ) I (T'.coupon (eC c)) (ρ c q) (fderiv ℝ (ρ c) q v) :=
          fun v => by
            have e₁ : mfderiv 𝓘(ℝ, ℝ × ℝ) I (T.coupon c) q =
                mfderiv 𝓘(ℝ, ℝ × ℝ) I (T'.coupon (eC c) ∘ ρ c) q := by
              rw [← mfderivWithin_eq_mfderiv hu ((T.smooth_coupon c).mdifferentiable (by simp) q),
                ← mfderivWithin_eq_mfderiv hu
                  (((T'.smooth_coupon _).mdifferentiable (by simp) _).comp q hρd)]
              exact mfderivWithin_congr (fun x hx => hK c x hx) (hK c q hq)
            rw [Canon.differential, Canon.differential, e₁,
              mfderiv_comp q ((T'.smooth_coupon _).mdifferentiable (by simp) _) hρd,
              mfderiv_eq_fderiv]
            rfl
        rw [hρp] at hd
        set D' : ℝ × ℝ →L[ℝ] E :=
          Canon.differential 𝓘(ℝ, ℝ × ℝ) I (T'.coupon (eC c)) ((T'.label (eC c)).portPoint p')
        have hinj : Injective D' := T'.immersed_coupon _ _ ((T'.label (eC c)).portPoint_mem p')
        set d := (fderiv ℝ (ρ c) q (1, 0)).1
        have hqb : q.2 = 0 ∨ q.2 = 1 := by rcases p with p | p <;> simp [q, CouponLabel.portPoint]
        have hd0 : 0 < d := (hρ c).pos q hq hqb
        -- the two signs agree
        have hsign : 0 < e * e' := by
          have harr : (T'.label (eC c)).arrives p' = (T.label c).arrives p := har'.symm.trans har
          have hlev : ((T'.label (eC c)).portPoint p').2 = q.2 := hρp ▸ (hρ c).level q hq hqb
          have hup : ((T'.label (eC c)).portEnd p').2 = ((T.label c).portEnd p).2 := by
            rcases p with p | p <;> rcases p' with p' | p'
            · exact harr
            · simp [q, CouponLabel.portPoint] at hlev
            · simp [q, CouponLabel.portPoint] at hlev
            · exact Bool.not_inj harr
          rw [hup] at ha'
          cases hb2 : ((T.label c).portEnd p).2 <;> rw [hb2] at ha ha'
          · simp only [Bool.false_eq_true, if_false] at ha ha'
            have he : 0 < e := pos_of_mul_neg_right hae (by linarith)
            have he' : 0 < e' := pos_of_mul_neg_right hae' (by linarith)
            exact mul_pos he he'
          · simp only [if_true] at ha ha'
            have he : e < 0 := neg_of_mul_neg_right hae ha.le
            have he' : e' < 0 := neg_of_mul_neg_right hae' ha'.le
            exact mul_pos_of_neg_of_neg he he'
        have hed : 0 < e' / (e * d) := by
          have : e' / (e * d) = (e * e') / (e ^ 2 * d) := by
            field_simp
          rw [this]
          have he0 : e ≠ 0 := left_ne_zero_of_mul hsign.ne'
          exact div_pos hsign (mul_pos (by positivity) hd0)
        refine ⟨e' / (e * d), hed, hf'.trans ?_⟩
        rw [hf, hd, (hρ c).fderiv_horizontal hq hqb]
        refine (map_smul D' e' _).symm.trans ((congrArg D' ?_).trans
          ((map_smul D' _ _).trans (congrArg ((e' / (e * d)) • ·) (map_smul D' e _))))
        have he0 : e ≠ 0 := left_ne_zero_of_mul hsign.ne'
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk.injEq, and_true]
        field_simp
        rfl
    have hF : ∀ v, ((F (Sum.inr i) (v, ((b : ℕ) : ℝ))).2 : E) =
        ((1 - v) + v * l) • ((T.edge i ((b : ℕ) : ℝ)).2 : E) := fun v => by
      refine (hFsnd _ _ _).trans ?_
      show (1 - v) • (show E from (T.edge i ((b : ℕ) : ℝ)).2) +
        v • (show E from (T'.edge (eE i) (χ i ((b : ℕ) : ℝ))).2) = _
      rw [hb1]
      refine (congrArg (fun y : E => (1 - v) • (show E from (T.edge i ((b : ℕ) : ℝ)).2) + v • y)
        hlv).trans ?_
      exact (congrArg (fun y : E => (1 - v) • (show E from (T.edge i ((b : ℕ) : ℝ)).2) + y)
        (smul_smul v l _)).trans (add_smul _ _ _).symm
    refine ⟨(1 - u) + u * l, ?_, (hF u).trans ?_⟩
    · rcases hu.1.eq_or_lt with h0 | h0
      · simp [← h0]
      · nlinarith [hu.2, mul_pos h0 hl]
    · rw [hF 0]
      simp
      rfl
  · show lineBetween (T.band (Sum.inl i) (t + 1)) (T'.band (π (Sum.inl i)) (φ i (t + 1))) u =
      lineBetween (T.band (Sum.inl i) t) (T'.band (π (Sum.inl i)) (φ i t)) u
    rw [(hφ i).2.1]
    show lineBetween (T.loop i (t + 1)) (T'.loop (eL i) (φ i t + 1)) u = _
    rw [T.isFramedLinkBand.periodic, T'.isFramedLinkBand.periodic]
    rfl

end CGP

end
