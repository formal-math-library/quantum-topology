/-
Coordinates of the annulus and the square in which given rectangles are standard.
-/
import Canon.Lemmas.Surface.AnnulusRectangles
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Rectangles made sectors

Finitely many disjoint rectangles across the annulus, their interiors open, are some of the sectors
of equal angle in suitable coordinates, and so are such rectangles across the square some of the
columns of equal width.  The other rectangles are those between the sides of the given ones.

## Main definitions

* `SkeinStructure.Guts.sector`: the angle at a place counted in sectors.

## Main results

* `SkeinStructure.Guts.exists_fibred_annulus`, `SkeinStructure.Guts.exists_fibred_square`.
* `SkeinStructure.Guts.exists_profile`: a change of the interval of given speed in the middle.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- The point of the circle `y` sectors after `1`, a turn being `N` sectors. -/
def sector (N : ℕ) (y : ℝ) : Circle :=
  Circle.exp (2 * π * (y / N))

/-- The sectors follow each other continuously. -/
theorem continuous_sector (N : ℕ) : Continuous (sector N) := by
  unfold sector
  fun_prop

/-- Two places give one point when they differ by whole turns. -/
theorem sector_eq_iff {N : ℕ} (hN : 0 < N) {x y : ℝ} :
    sector N x = sector N y ↔ ∃ j : ℤ, x = y + j * N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [sector, sector, Circle.exp_eq_exp]
  refine exists_congr fun j => ?_
  constructor <;> intro h
  · field_simp at h
    linarith
  · rw [h]
    field_simp

/-- Moving on by an angle. -/
theorem sector_mul_exp {N : ℕ} (hN : 0 < N) (y t : ℝ) :
    sector N y * Circle.exp t = sector N (y + t * N / (2 * π)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [sector, sector, ← Circle.exp_add]
  congr 1
  field_simp

/-- A set across which `O` is open and closed off `C` holds every connected set off `C` which
meets it. -/
private theorem subset_of_piece {Y : Type*} [TopologicalSpace Y] {C K O W : Set Y}
    (hW : IsPreconnected W) (hK : IsClosed K) (hO : IsOpen O) (hWC : W ⊆ C) (hOK : O ∩ C ⊆ K)
    (hKO : K ∩ C ⊆ O) (hne : (W ∩ O).Nonempty) : W ⊆ O := by
  intro w hw
  by_contra hwO
  obtain ⟨y, hy, hy1, hy2⟩ := hW O Kᶜ hO hK.isOpen_compl
    (fun y hy => or_iff_not_imp_left.2 fun h h' => h (hKO ⟨h', hWC hy⟩)) hne
    ⟨w, hw, fun h => hwO (hKO ⟨h, hWC hw⟩)⟩
  exact hy2 (hOK ⟨hy1, hWC hy⟩)

/-- The next of the `N` places in cyclic order. -/
private theorem val_finRotate {N : ℕ} (k : Fin N) :
    ((finRotate N k : Fin N) : ℕ) = ((k : ℕ) + 1) % N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := k.2; omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- The open part of a rectangle. -/
private def openPart : Set (I × I) :=
  Ioo 0 1 ×ˢ univ

private theorem closure_openPart : closure openPart = univ := by
  have h : closure (Ioo (0 : I) 1) = univ := by
    rw [closure_Ioo (show (0 : I) ≠ 1 from zero_ne_one)]
    exact eq_univ_of_forall fun x => ⟨x.2.1, x.2.2⟩
  rw [openPart, closure_prod_eq, h, closure_univ, univ_prod_univ]

private theorem mem_openPart {p : I × I} : p ∈ openPart ↔ ¬(p.1 = 0 ∨ p.1 = 1) := by
  rw [openPart, mem_prod, mem_Ioo, unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one,
    not_or]
  simp

private theorem range_subset_closure {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : I × I → Y} (hf : Continuous f) : range f ⊆ closure (f '' openPart) := by
  rw [← image_univ, ← closure_openPart]
  exact image_closure_subset_closure_image hf

/-- Rectangles in cyclic order, meeting in their common sides only, are the sectors. -/
private theorem exists_homeomorph_sectors {N : ℕ} (G : Fin N → C(I × I, Circle × I))
    (hemb : ∀ k, IsEmbedding (G k)) (hnext : ∀ k u, G k (1, u) = G (finRotate N k) (0, u))
    (hlev : ∀ k p, ((G k p).2 = 0 ↔ p.2 = 0) ∧ ((G k p).2 = 1 ↔ p.2 = 1))
    (hcov : (⋃ k, range (G k)) = univ)
    (hmeet : ∀ k l p p', G k p = G l p' →
      (k = l ∧ p = p') ∨ ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1)))
    (hside : ∀ k l u u', G k (0, u) = G l (0, u') → k = l) :
    ∃ Φ : Circle × I ≃ₜ Circle × I, (∀ p, (Φ p).2 = 0 ↔ p.2 = 0) ∧
      (∀ p, (Φ p).2 = 1 ↔ p.2 = 1) ∧
      ∀ (k : Fin N) (x u : I), Φ (sector N ((k : ℝ) + x), u) = G k (x, u) := by
  classical
  obtain ⟨k₀, -⟩ := mem_iUnion.1 (hcov.ge (mem_univ ((1 : Circle), (0 : I))))
  have hN : 0 < N := k₀.pos
  let J : Fin N × (I × I) → Circle × I := fun q => (sector N ((q.1 : ℝ) + q.2.1), q.2.2)
  let G' : Fin N × (I × I) → Circle × I := fun q => G q.1 q.2
  let cls : Fin N × (I × I) → Fin N × (I × I) := fun q =>
    if q.2.1 = 1 then (finRotate N q.1, (0, q.2.2)) else q
  have hrot : ∀ k : Fin N, ((finRotate N k : Fin N) : ℕ) = ((k : ℕ) + 1) % N := val_finRotate
  have hclsG : ∀ q, G' (cls q) = G' q := by
    rintro ⟨k, x, u⟩
    by_cases h : x = 1
    · subst h
      simp [cls, G', hnext]
    · simp [cls, G', h]
  have hclsJ : ∀ q, J (cls q) = J q := by
    rintro ⟨k, x, u⟩
    by_cases h : x = 1
    · subst h
      simp only [cls, if_true, J]
      obtain ⟨d, h'⟩ : ∃ d : ℕ, ((k : ℕ) + 1) % N + N * d = (k : ℕ) + 1 :=
        ⟨_, Nat.mod_add_div _ _⟩
      rw [← hrot] at h'
      refine Prod.ext ((sector_eq_iff hN).2 ⟨-(d : ℤ), ?_⟩) rfl
      have h'' : ((finRotate N k : ℕ) : ℝ) + (N : ℝ) * d = (k : ℕ) + 1 := by exact_mod_cast h'
      simp only [Icc.coe_zero, Icc.coe_one, Int.cast_neg, Int.cast_natCast, add_zero]
      linarith
    · simp [cls, J, h]
  have hcls1 : ∀ q, (cls q).2.1 ≠ 1 := fun q => by
    by_cases h : q.2.1 = 1
    · simp [cls, h]
    · simp [cls, h]
  have hGi : ∀ q q', q.2.1 ≠ 1 → q'.2.1 ≠ 1 → G' q = G' q' → q = q' := by
    rintro ⟨k, p⟩ ⟨l, p'⟩ hq hq' h
    rcases hmeet k l p p' h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · rfl
    obtain ⟨x, u⟩ := p
    obtain ⟨x', u'⟩ := p'
    obtain rfl : x = 0 := h1.resolve_right hq
    obtain rfl : x' = 0 := h2.resolve_right hq'
    obtain rfl := hside k l u u' h
    obtain rfl : u = u' := congrArg Prod.snd ((hemb k).injective h)
    rfl
  have hJi : ∀ q q', q.2.1 ≠ 1 → q'.2.1 ≠ 1 → J q = J q' → q = q' := by
    rintro ⟨k, x, u⟩ ⟨l, x', u'⟩ hq hq' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨j, hj⟩ := (sector_eq_iff hN).1 h1
    have hx : (x : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hq
    have hx' : (x' : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hq'
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    have hl : ((l : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast l.2
    have hk0 := (Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ _)
    have hl0 := (Nat.cast_nonneg (l : ℕ) : (0 : ℝ) ≤ _)
    dsimp only at hj
    obtain rfl : j = 0 := by
      have a : (j : ℝ) < 1 := by nlinarith [x.2.1, x'.2.1]
      have b : (-1 : ℝ) < j := by nlinarith [x.2.1, x'.2.1]
      norm_cast at a b
      omega
    obtain rfl : k = l := by
      have hkl : ((k : ℤ) : ℝ) - (l : ℤ) = x' - x := by push_cast at hj ⊢; linarith
      have a : (((k : ℤ) - l : ℤ) : ℝ) < 1 := by push_cast at hkl ⊢; linarith [x.2.1]
      have b : (-1 : ℝ) < (((k : ℤ) - l : ℤ) : ℝ) := by push_cast at hkl ⊢; linarith [x'.2.1]
      have a' : (k : ℤ) - l < 1 := by exact_mod_cast a
      have b' : -1 < (k : ℤ) - l := by exact_mod_cast b
      exact Fin.ext (by omega)
    obtain rfl : x = x' := Subtype.ext (by push_cast at hj; linarith)
    obtain rfl : u = u' := h2
    rfl
  have hfib : ∀ q q', G' q = G' q' ↔ J q = J q' := fun q q' => by
    rw [← hclsG q, ← hclsG q', ← hclsJ q, ← hclsJ q']
    exact ⟨fun h => by rw [hGi _ _ (hcls1 q) (hcls1 q') h],
      fun h => by rw [hJi _ _ (hcls1 q) (hcls1 q') h]⟩
  have hJc : Continuous J := by
    have : Continuous fun k : Fin N => ((k : ℕ) : ℝ) := continuous_of_discreteTopology
    exact ((continuous_sector N).comp ((this.comp continuous_fst).add
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd)
  have hGc : Continuous G' := continuous_prod_of_discrete_left.2 fun k => (G k).continuous
  have hGs : Function.Surjective G' := fun y => by
    obtain ⟨k, p, rfl⟩ := mem_iUnion.1 (hcov.ge (mem_univ y))
    exact ⟨(k, p), rfl⟩
  have hJs : Function.Surjective J := by
    rintro ⟨z, u⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    set y := Int.fract (t / (2 * π)) * N
    have hy0 : 0 ≤ y := mul_nonneg (Int.fract_nonneg _) hN'.le
    have hyN : y < N := mul_lt_of_lt_one_left hN' (Int.fract_lt_one _)
    refine ⟨(⟨⌊y⌋₊, (Nat.floor_lt hy0).2 hyN⟩, ⟨y - ⌊y⌋₊, sub_nonneg.2 (Nat.floor_le hy0),
      by linarith [Nat.lt_floor_add_one y]⟩, u), ?_⟩
    refine Prod.ext ?_ rfl
    show sector N (⌊y⌋₊ + (y - ⌊y⌋₊)) = _
    rw [add_sub_cancel, sector, Circle.exp_eq_exp]
    refine ⟨-⌊t / (2 * π)⌋, ?_⟩
    simp only [y, mul_div_assoc, div_self hN'.ne', mul_one, Int.fract]
    push_cast
    field_simp
    ring
  let Φ₀ : Circle × I → Circle × I := fun y => G' (Function.surjInv hJs y)
  have hΦJ : ∀ q, Φ₀ (J q) = G' q := fun q => (hfib _ _).2 (Function.surjInv_eq hJs _)
  have hcont : Continuous Φ₀ := by
    rw [(hJc.isClosedMap.isQuotientMap hJc hJs).continuous_iff]
    exact hGc.congr fun q => (hΦJ q).symm
  have hbij : Function.Bijective Φ₀ := by
    refine ⟨fun y y' h => ?_, fun y => ?_⟩
    · obtain ⟨q, rfl⟩ := hJs y
      obtain ⟨q', rfl⟩ := hJs y'
      rw [hΦJ, hΦJ] at h
      exact (hfib _ _).1 h
    · obtain ⟨q, rfl⟩ := hGs y
      exact ⟨J q, hΦJ q⟩
  let Φ : Circle × I ≃ₜ Circle × I :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ₀ hbij) hcont
  refine ⟨Φ, fun y => ?_, fun y => ?_, fun k x u => hΦJ (k, x, u)⟩ <;>
    obtain ⟨⟨k, p⟩, rfl⟩ := hJs y
  · show (Φ₀ _).2 = 0 ↔ _
    rw [hΦJ]
    exact (hlev k p).1
  · show (Φ₀ _).2 = 1 ↔ _
    rw [hΦJ]
    exact (hlev k p).2

/-- Among the rectangles between all the sides of disjoint open rectangles are these. -/
private theorem exists_matching {n : ℕ} (S : Fin n → C(I × I, Circle × I))
    (hd : Pairwise fun s s' => Disjoint (range (S s)) (range (S s')))
    (hemb : ∀ s, IsEmbedding (S s)) (hopen : ∀ s, IsOpen (S s '' openPart))
    (α : Fin (n * 2) → C(I, Circle × I))
    (hα : ∀ s b u, α (finProdFinEquiv (s, b)) u = S s (if b = (0 : Fin 2) then 0 else 1, u))
    (ord : Fin (n * 2) ≃ Fin (n * 2)) (R : Fin (n * 2) → C(I × I, Circle × I))
    (hR : ∀ k, (∀ u, R k (0, u) = α (ord k) u ∧ R k (1, u) = α (ord (finRotate (n * 2) k)) u) ∧
      ∀ p j, R k p ∈ range (α j) → p.1 = 0 ∨ p.1 = 1)
    (hcov : (⋃ k, range (R k)) = univ)
    (hmeet : ∀ k l p p', R k p = R l p' →
      (k = l ∧ p = p') ∨ ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1))) :
    ∀ s, ∃ (k : Fin (n * 2)) (o : I → I), (o = id ∨ o = σ) ∧ range (S s) = range (R k) ∧
      ∀ u, R k (0, u) = S s (o 0, u) ∧ R k (1, u) = S s (o 1, u) := by
  classical
  let e : Fin n × Fin 2 ≃ Fin (n * 2) := finProdFinEquiv
  let c : Fin 2 → I := fun b => if b = 0 then 0 else 1
  have hc : ∀ b, c b = 0 ∨ c b = 1 := fun b => by simp only [c]; split_ifs <;> simp
  have hα' : ∀ j u, α j u = S (e.symm j).1 (c (e.symm j).2, u) := fun j u => by
    rw [← hα, Prod.mk.eta]
    exact congrArg (fun i => α i u) (e.apply_symm_apply j).symm
  have hmemS : ∀ s s' p p', S s p = S s' p' → s = s' ∧ p = p' := fun s s' p p' h => by
    obtain rfl : s = s' := by_contra fun hne =>
      disjoint_left.1 (hd hne) (mem_range_self p) (h ▸ mem_range_self p')
    exact ⟨rfl, (hemb s).injective h⟩
  have hrot : ∀ k, finRotate (n * 2) k ≠ k := fun k h => by
    have hval := val_finRotate k
    rw [h] at hval
    rcases Nat.lt_or_ge ((k : ℕ) + 1) (n * 2) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [show (k : ℕ) + 1 = n * 2 by have := k.2; omega, Nat.mod_self] at hval
      have := k.2
      omega
  let C : Set (Circle × I) := (⋃ j, range (α j))ᶜ
  have hSC : ∀ s, S s '' openPart ⊆ C := by
    rintro s _ ⟨p, hp, rfl⟩ hmem
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hmem
    rw [hα'] at hu
    obtain ⟨-, rfl⟩ := hmemS _ _ _ _ hu
    exact mem_openPart.1 hp (hc _)
  have hSK : ∀ s, range (S s) ∩ C ⊆ S s '' openPart := by
    rintro s _ ⟨⟨⟨x, u⟩, rfl⟩, hpC⟩
    refine ⟨_, mem_openPart.2 fun h => hpC ?_, rfl⟩
    rcases h with h | h <;> dsimp only at h <;> subst h
    exacts [mem_iUnion.2 ⟨e (s, 0), u, (hα s 0 u).trans (by simp)⟩,
      mem_iUnion.2 ⟨e (s, 1), u, (hα s 1 u).trans (by simp)⟩]
  have hRC : ∀ k, R k '' openPart ⊆ C := by
    rintro k _ ⟨p, hp, rfl⟩ hmem
    obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    exact mem_openPart.1 hp ((hR k).2 p j hj)
  have hRK : ∀ k, range (R k) ∩ C ⊆ R k '' openPart := by
    rintro k _ ⟨⟨⟨x, u⟩, rfl⟩, hpC⟩
    refine ⟨_, mem_openPart.2 fun h => hpC ?_, rfl⟩
    rcases h with h | h <;> dsimp only at h <;> subst h
    exacts [mem_iUnion.2 ⟨_, u, ((hR k).1 u).1.symm⟩, mem_iUnion.2 ⟨_, u, ((hR k).1 u).2.symm⟩]
  have hconn : ∀ f : C(I × I, Circle × I), IsPreconnected (f '' openPart) := fun f =>
    (((isPreconnected_Ioo : IsPreconnected (Ioo (0 : I) 1)).prod isPreconnected_univ)).image _
      f.continuous.continuousOn
  intro s
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : (half, (0 : I)) ∈ openPart :=
    ⟨⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 : ℝ) / 2 < 1 by norm_num⟩, mem_univ _⟩
  have hx := hSC s (mem_image_of_mem _ hhalf)
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov.ge (mem_univ (S s (half, 0))))
  have hxR := hRK k ⟨hk, hx⟩
  let O : Set (Circle × I) := (⋃ l : {l // l ≠ k}, range (R l.1))ᶜ
  have hO : IsOpen O := (isClosed_iUnion_of_finite fun l : {l // l ≠ k} =>
    (isCompact_range (R l.1).continuous).isClosed).isOpen_compl
  have hOsub : ∀ y ∈ O, y ∈ range (R k) := fun y hy => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hcov.ge (mem_univ y))
    by_contra hyk
    exact hy (mem_iUnion.2 ⟨⟨l, fun e => hyk (e ▸ hl)⟩, hl⟩)
  have hsubO : R k '' openPart ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩ hmem
    obtain ⟨l, p', hp'⟩ := mem_iUnion.1 hmem
    rcases hmeet _ _ _ _ hp' with ⟨e', -⟩ | ⟨-, h⟩
    exacts [l.2 e', mem_openPart.1 hp h]
  have h1 : R k '' openPart ⊆ S s '' openPart :=
    subset_of_piece (K := range (S s)) (hconn (R k)) (isCompact_range (S s).continuous).isClosed
      (hopen s) (hRC k) (inter_subset_left.trans (image_subset_range _ _)) (hSK s)
      ⟨_, hxR, mem_image_of_mem _ hhalf⟩
  have h2 : S s '' openPart ⊆ R k '' openPart := fun y hy =>
    hRK k ⟨hOsub _ (subset_of_piece (K := range (R k)) (hconn (S s))
      (isCompact_range (R k).continuous).isClosed hO (hSC s) (fun y hy => hOsub y hy.1)
      (fun y hy => hsubO (hRK k hy))
      ⟨_, mem_image_of_mem _ hhalf, hsubO hxR⟩ hy), hSC s hy⟩
  have hrange : range (S s) = range (R k) := by
    refine Subset.antisymm ?_ ?_
    · exact (range_subset_closure (S s).continuous).trans (closure_minimal
        (h2.trans (image_subset_range _ _)) (isCompact_range (R k).continuous).isClosed)
    · exact (range_subset_closure (R k).continuous).trans (closure_minimal
        (h1.trans (image_subset_range _ _)) (isCompact_range (S s).continuous).isClosed)
  have hside : ∀ j, α j 0 ∈ range (R k) → ∃ b, j = e (s, b) := fun j hj => by
    obtain ⟨p, hp⟩ := hrange.ge hj
    rw [hα'] at hp
    exact ⟨(e.symm j).2, by rw [(hmemS _ _ _ _ hp).1, Prod.mk.eta, e.apply_symm_apply]⟩
  obtain ⟨b₀, hb₀⟩ := hside (ord k) ⟨(0, 0), ((hR k).1 0).1⟩
  obtain ⟨b₁, hb₁⟩ := hside (ord (finRotate _ k)) ⟨(1, 0), ((hR k).1 0).2⟩
  have hne : b₀ ≠ b₁ := fun h => hrot k (ord.injective (hb₁.trans (h ▸ hb₀.symm)))
  have hval : ∀ b u, α (e (s, b)) u = S s (c b, u) := hα s
  refine ⟨k, if b₀ = 0 then id else σ, by split_ifs <;> simp, hrange, fun u => ?_⟩
  rw [((hR k).1 u).1, ((hR k).1 u).2, hb₀, hb₁, hval, hval]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (b₀ = 0 ∧ b₁ = 1) ∨ (b₀ = 1 ∧ b₁ = 0) := by omega
  · simp [c]
  · simp [c]

/-- **Disjoint rectangles across the annulus are sectors.** -/
theorem exists_fibred_annulus {n : ℕ} (hn : 0 < n) (S : Fin n → C(I × I, Circle × I))
    (hemb : ∀ s, IsEmbedding (S s))
    (hd : Pairwise fun s s' => Disjoint (range (S s)) (range (S s')))
    (hlev : ∀ s p, ((S s p).2 = 0 ↔ p.2 = 0) ∧ ((S s p).2 = 1 ↔ p.2 = 1))
    (hopen : ∀ s, IsOpen (S s '' (Ioo 0 1 ×ˢ univ))) :
    ∃ (Φ : Circle × I ≃ₜ Circle × I) (k : Fin n → Fin (n * 2)) (o : Fin n → I → I),
      (∀ s, o s = id ∨ o s = σ) ∧ Function.Injective k ∧
      (∀ p, (Φ p).2 = 0 ↔ p.2 = 0) ∧ (∀ p, (Φ p).2 = 1 ↔ p.2 = 1) ∧
      ∀ (s : Fin n) (x u : I), Φ (sector (n * 2) ((k s : ℝ) + x), u) = S s (o s x, u) := by
  classical
  let e : Fin n × Fin 2 ≃ Fin (n * 2) := finProdFinEquiv
  let c : Fin 2 → I := fun b => if b = 0 then 0 else 1
  let α : Fin (n * 2) → C(I, Circle × I) := fun j =>
    (S (e.symm j).1).comp ⟨fun u => (c (e.symm j).2, u), by fun_prop⟩
  have hci : Function.Injective c := fun b b' h => by
    fin_cases b <;> fin_cases b' <;> simp_all [c]
  have hmemS : ∀ s s' p p', S s p = S s' p' → s = s' ∧ p = p' := fun s s' p p' h => by
    obtain rfl : s = s' := by_contra fun hne =>
      disjoint_left.1 (hd hne) (mem_range_self p) (h ▸ mem_range_self p')
    exact ⟨rfl, (hemb s).injective h⟩
  have hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)) := fun i j hij =>
    disjoint_left.2 fun y ⟨u, hu⟩ ⟨u', hu'⟩ => by
      obtain ⟨h1, h2⟩ := hmemS _ _ _ _ (hu.trans hu'.symm)
      exact hij (e.symm.injective (Prod.ext h1 (hci (congrArg Prod.fst h2))))
  obtain ⟨ord, R, hR, hcov, hmeet⟩ := Surface.exists_rectangles_of_spanning_arcs (n := n * 2)
    (by omega) α (fun j u u' h => congrArg Prod.snd ((hemb _).injective h))
    (fun j u => (hlev _ (_, u)).1) (fun j u => (hlev _ (_, u)).2) hαd
  have key := exists_matching S hd hemb hopen α
    (fun s b u => by
      show S (e.symm (e (s, b))).1 (c (e.symm (e (s, b))).2, u) = _
      rw [e.symm_apply_apply]) ord R (fun k => ⟨(hR k).2.1, (hR k).2.2.2.2⟩) hcov hmeet
  choose k o ho hrange hends using key
  have hki : Function.Injective k := fun s s' h => by
    obtain ⟨p, hp⟩ := ((hrange s).trans (h ▸ (hrange s').symm)).le (mem_range_self (0, 0))
    exact (hmemS _ _ _ _ hp.symm).1
  have hoc : ∀ s, Continuous (o s) := fun s => by
    rcases ho s with h | h <;> rw [h]
    exacts [continuous_id, unitInterval.continuous_symm]
  have hoi : ∀ s, Function.Injective (o s) := fun s => by
    rcases ho s with h | h <;> rw [h]
    exacts [Function.injective_id, unitInterval.symm_bijective.injective]
  let S' : Fin n → C(I × I, Circle × I) := fun s =>
    (S s).comp ⟨fun p => (o s p.1, p.2), ((hoc s).comp continuous_fst).prodMk continuous_snd⟩
  have hS'i : ∀ s, Function.Injective (S' s) := fun s p p' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hemb s).injective h)
    exact Prod.ext (hoi s h1) h2
  have hS'r : ∀ s, range (S' s) = range (R (k s)) := fun s => by
    rw [← hrange s]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨p, rfl⟩
      refine ⟨(o s p.1, p.2), ?_⟩
      show S s (o s (o s p.1), p.2) = S s p
      rcases ho s with h | h <;> simp [h]
  let G : Fin (n * 2) → C(I × I, Circle × I) := fun j =>
    if h : ∃ s, k s = j then S' h.choose else R j
  have hGk : ∀ s, G (k s) = S' s := fun s => by
    have h : ∃ s', k s' = k s := ⟨s, rfl⟩
    show (if h : ∃ s', k s' = k s then S' h.choose else R (k s)) = _
    rw [dif_pos h, hki h.choose_spec]
  have hGc : ∀ j, (∃ s, k s = j ∧ G j = S' s) ∨ G j = R j := fun j => by
    by_cases h : ∃ s, k s = j
    · obtain ⟨s, rfl⟩ := h
      exact Or.inl ⟨s, rfl, hGk s⟩
    · exact Or.inr (by simp only [G, dif_neg h])
  have hGr : ∀ j, range (G j) = range (R j) ∧ Function.Injective (G j) ∧
      ∀ u, G j (0, u) = R j (0, u) ∧ G j (1, u) = R j (1, u) := fun j => by
    rcases hGc j with ⟨s, rfl, h⟩ | h <;> rw [h]
    · exact ⟨hS'r s, hS'i s, fun u => ⟨((hends s u).1).symm, ((hends s u).2).symm⟩⟩
    · exact ⟨rfl, (hR j).1.injective, fun u => ⟨rfl, rfl⟩⟩
  have hGside : ∀ j p, ∀ q : I × I, G j p = R j q → (q.1 = 0 ∨ q.1 = 1) → p = q := by
    rintro j p ⟨x, u⟩ h hx
    refine (hGr j).2.1 (h.trans ?_)
    rcases hx with hx | hx <;> dsimp only at hx <;> subst hx
    exacts [((hGr j).2.2 u).1.symm, ((hGr j).2.2 u).2.symm]
  obtain ⟨Φ, h0, h1, hΦ⟩ := exists_homeomorph_sectors G
    (fun j => ((G j).continuous.isClosedEmbedding (hGr j).2.1).isEmbedding)
    (fun j u => by
      rw [((hGr j).2.2 u).2, ((hGr (finRotate _ j)).2.2 u).1, ((hR j).2.1 u).2,
        ((hR (finRotate _ j)).2.1 u).1])
    (fun j p => by
      rcases hGc j with ⟨s, rfl, h⟩ | h <;> rw [h]
      · exact hlev s (_, p.2)
      · exact ⟨(hR j).2.2.1 p, (hR j).2.2.2.1 p⟩)
    (by rw [← hcov]; exact iUnion_congr fun j => (hGr j).1)
    (fun j l p p' h => by
      obtain ⟨q, hq⟩ := (hGr j).1.le (mem_range_self p)
      obtain ⟨q', hq'⟩ := (hGr l).1.le (mem_range_self p')
      rcases hmeet j l q q' (hq.trans (h.trans hq'.symm)) with ⟨rfl, -⟩ | ⟨h2, h3⟩
      · exact Or.inl ⟨rfl, (hGr j).2.1 h⟩
      · rw [← hGside j p q hq.symm h2] at h2
        rw [← hGside l p' q' hq'.symm h3] at h3
        exact Or.inr ⟨h2, h3⟩)
    (fun j l u u' h => by
      rw [((hGr j).2.2 u).1, ((hGr l).2.2 u').1, ((hR j).2.1 u).1, ((hR l).2.1 u').1] at h
      by_contra hne
      exact disjoint_left.1 (hαd (ord.injective.ne hne)) ⟨u, rfl⟩ ⟨u', h.symm⟩)
  refine ⟨Φ, k, o, ho, hki, h0, h1, fun s x u => ?_⟩
  rw [hΦ, hGk]
  rfl

/-- The square as the upper half of the annulus. -/
private def upperHalf : C(I × I, Circle × I) :=
  ⟨fun p => (Circle.exp (π * p.1), p.2), by fun_prop⟩

/-- The lower half of the annulus. -/
private def lowerHalf : C(I × I, Circle × I) :=
  ⟨fun p => (Circle.exp (π * (1 + p.1)), p.2), by fun_prop⟩

private theorem exp_half_eq {x y : ℝ} (h : Circle.exp (π * x) = Circle.exp (π * y))
    (hlt : |x - y| < 2) : x = y := by
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h
  have hxy : x - y = 2 * j := by
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    linear_combination hj
  obtain ⟨a, b⟩ := abs_lt.1 hlt
  have a' : (-1 : ℝ) < j := by linarith
  have b' : (j : ℝ) < 1 := by linarith
  norm_cast at a' b'
  obtain rfl : j = 0 := by omega
  simpa [sub_eq_zero] using hxy

private theorem injective_upperHalf : Function.Injective upperHalf := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext (Subtype.ext (exp_half_eq h1 ?_)) h2
  exact abs_lt.2 ⟨by linarith [p.1.2.1, q.1.2.2], by linarith [p.1.2.2, q.1.2.1]⟩

private theorem injective_lowerHalf : Function.Injective lowerHalf := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext (Subtype.ext ?_) h2
  linarith [exp_half_eq h1 (abs_lt.2 ⟨by linarith [p.1.2.1, q.1.2.2],
    by linarith [p.1.2.2, q.1.2.1]⟩)]

private theorem halves (y : Circle × I) : y ∈ range upperHalf ∨ y ∈ lowerHalf '' openPart := by
  obtain ⟨z, u⟩ := y
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  set a := Int.fract (t / (2 * π)) * 2
  have ha0 : 0 ≤ a := by positivity [Int.fract_nonneg (t / (2 * π))]
  have ha2 : a < 2 := by linarith [Int.fract_lt_one (t / (2 * π))]
  have he : Circle.exp t = Circle.exp (π * a) := Circle.exp_eq_exp.2 ⟨⌊t / (2 * π)⌋, by
    simp only [a, Int.fract]
    field_simp
    ring⟩
  rcases le_or_gt a 1 with h | h
  · exact Or.inl ⟨(⟨a, ha0, h⟩, u), Prod.ext he.symm rfl⟩
  · exact Or.inr ⟨(⟨a - 1, by linarith, by linarith⟩, u),
      ⟨⟨show (0 : ℝ) < a - 1 by linarith, show a - 1 < 1 by linarith⟩, mem_univ _⟩,
      Prod.ext (show Circle.exp (π * (1 + (a - 1))) = _ by rw [add_sub_cancel, he]) rfl⟩

private theorem eq_side_of_upper_eq_lower {p q : I × I} (h : upperHalf p = lowerHalf q) :
    p.2 = q.2 ∧ ((p.1 = 1 ∧ q.1 = 0) ∨ (p.1 = 0 ∧ q.1 = 1)) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine ⟨h2, ?_⟩
  by_cases hq : q.1 = 1
  · right
    refine ⟨Subtype.ext (exp_half_eq (x := p.1) (y := 0) ?_ ?_), hq⟩
    · refine (show Circle.exp (π * (p.1 : ℝ)) = Circle.exp (π * (1 + (q.1 : ℝ))) from h1).trans ?_
      exact Circle.exp_eq_exp.2 ⟨1, by simp [hq]; ring⟩
    · exact abs_lt.2 ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
  · left
    have hq' : (q.1 : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hq
    have e := exp_half_eq h1 (abs_lt.2 ⟨by linarith [p.1.2.1], by linarith [p.1.2.2, q.1.2.1]⟩)
    constructor <;> apply Subtype.ext <;> simp only [Icc.coe_zero, Icc.coe_one] <;>
      linarith [p.1.2.2, q.1.2.1]

/-- When the lower half of the annulus is one sector, the other sectors make up the upper half,
so they give parameters of the square. -/
private theorem exists_rest_homeomorph {n k₀ : ℕ} (Φ : Circle × I ≃ₜ Circle × I) {o : I → I}
    (ho : o = id ∨ o = σ)
    (hout : ∀ q : I × I, Φ (sector ((n + 1) * 2) ((k₀ : ℝ) + o q.1), q.2) = lowerHalf q)
    (h0 : ∀ p, (Φ p).2 = 0 ↔ p.2 = 0) (h1 : ∀ p, (Φ p).2 = 1 ↔ p.2 = 1) :
    ∃ e : I × I ≃ₜ I × I, (∀ p, (e p).2 = 0 ↔ p.2 = 0) ∧ (∀ p, (e p).2 = 1 ↔ p.2 = 1) ∧
      (∀ p, ((e p).1 = 0 ∨ (e p).1 = 1) ↔ (p.1 = 0 ∨ p.1 = 1)) ∧
      ∀ p : I × I, upperHalf (e p) =
        Φ (sector ((n + 1) * 2) ((k₀ : ℝ) + 1 + ((2 * n + 1 : ℕ) : ℝ) * p.1), p.2) := by
  set L : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hL
  have hL0 : (0 : ℝ) < L := by positivity
  have hNL : (((n + 1) * 2 : ℕ) : ℝ) = L + 1 := by rw [hL]; push_cast; ring
  have hout' : ∀ q : I × I, Φ (sector ((n + 1) * 2) ((k₀ : ℝ) + q.1), q.2) =
      lowerHalf (o q.1, q.2) := fun q => by
    rw [← hout]
    rcases ho with e' | e' <;> simp [e']
  let θ : I → Circle := fun x => sector ((n + 1) * 2) ((k₀ : ℝ) + 1 + L * x)
  have hN : 0 < (n + 1) * 2 := by omega
  have hθi : Function.Injective θ := fun x y h => by
    obtain ⟨i, hi⟩ := (sector_eq_iff hN).1 h
    rw [hNL] at hi
    have a : (i : ℝ) < 1 := by nlinarith [x.2.1, x.2.2, y.2.1, y.2.2]
    have b : (-1 : ℝ) < i := by nlinarith [x.2.1, x.2.2, y.2.1, y.2.2]
    norm_cast at a b
    obtain rfl : i = 0 := by omega
    refine Subtype.ext (mul_left_cancel₀ hL0.ne' ?_)
    push_cast at hi
    linarith
  have hrange : ∀ p : I × I, Φ (θ p.1, p.2) ∈ range upperHalf := by
    intro p
    refine (halves _).resolve_right ?_
    rintro ⟨q, hq, h⟩
    rw [← hout] at h
    obtain ⟨i, hi⟩ := (sector_eq_iff hN).1 (Prod.ext_iff.1 (Φ.injective h)).1
    rw [hNL] at hi
    set w := o q.1
    have hw : (0 : ℝ) < w ∧ (w : ℝ) < 1 := by
      have hq1 : (0 : ℝ) < q.1 ∧ (q.1 : ℝ) < 1 := hq.1
      simp only [w]
      rcases ho with e' | e' <;> rw [e']
      · exact hq1
      · simp only [unitInterval.coe_symm_eq]
        constructor <;> linarith [hq1.1, hq1.2]
    have a : (i : ℝ) < 0 := by nlinarith [p.1.2.1]
    have b : (-1 : ℝ) < i := by nlinarith [p.1.2.2]
    norm_cast at a b
    omega
  choose e₀ he₀ using hrange
  have hec : Continuous e₀ := by
    rw [(upperHalf.continuous.isClosedEmbedding injective_upperHalf).isEmbedding.continuous_iff]
    have hθc : Continuous θ := (continuous_sector _).comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val))
    exact (Φ.continuous.comp ((hθc.comp continuous_fst).prodMk continuous_snd)).congr
      fun p => (he₀ p).symm
  have hei : Function.Injective e₀ := fun p q h => by
    have := Φ.injective ((he₀ p).symm.trans ((congrArg upperHalf h).trans (he₀ q)))
    exact Prod.ext (hθi (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2
  have hlevel : ∀ p, ((e₀ p).2 = 0 ↔ p.2 = 0) ∧ ((e₀ p).2 = 1 ↔ p.2 = 1) := fun p => by
    have h : (e₀ p).2 = (Φ (θ p.1, p.2)).2 := congrArg Prod.snd (he₀ p)
    rw [h]
    exact ⟨h0 _, h1 _⟩
  have hsides : ∀ u, (({e₀ (0, u), e₀ (1, u)} : Set (I × I))) = {(0, u), (1, u)} := by
    intro u
    have hθ0 : θ 0 = sector ((n + 1) * 2) ((k₀ : ℝ) + 1) := by simp [θ]
    have hθ1 : θ 1 = sector ((n + 1) * 2) (k₀ : ℝ) :=
      (sector_eq_iff hN).2 ⟨1, by rw [hNL]; simp; ring⟩
    have f0 : upperHalf (e₀ (0, u)) = lowerHalf (o 1, u) := by
      rw [he₀, hθ0, ← hout]
      rcases ho with e' | e' <;> simp [e']
    have f1 : upperHalf (e₀ (1, u)) = lowerHalf (o 0, u) := by
      rw [he₀, hθ1, ← hout]
      rcases ho with e' | e' <;> simp [e']
    have g0 : upperHalf (0, u) = lowerHalf (1, u) := by
      refine Prod.ext (Circle.exp_eq_exp.2 ⟨-1, ?_⟩) rfl
      simp
      ring
    have g1 : upperHalf (1, u) = lowerHalf (0, u) := Prod.ext (by simp [upperHalf, lowerHalf]) rfl
    rcases ho with e' | e' <;> simp only [e', id_eq, unitInterval.symm_zero,
      unitInterval.symm_one, ← g0, ← g1] at f0 f1
    · rw [injective_upperHalf f0, injective_upperHalf f1]
    · rw [injective_upperHalf f0, injective_upperHalf f1, pair_comm]
  have hes : Function.Surjective e₀ := fun y => by
    obtain ⟨⟨z, u⟩, hzu⟩ := Φ.surjective (upperHalf y)
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    -- the place of `t`, counted from the end of the lower half
    set r := Int.fract ((t * ((n + 1) * 2 : ℕ) / (2 * π) - ((k₀ : ℝ) + 1)) /
      ((n + 1) * 2 : ℕ)) * ((n + 1) * 2 : ℕ)
    have hN' : (0 : ℝ) < ((n + 1) * 2 : ℕ) := Nat.cast_pos.2 hN
    have hr0 : 0 ≤ r := mul_nonneg (Int.fract_nonneg _) hN'.le
    have hrN : r < L + 1 := hNL ▸ mul_lt_of_lt_one_left hN' (Int.fract_lt_one _)
    have hz : Circle.exp t = sector ((n + 1) * 2 : ℕ) ((k₀ : ℝ) + 1 + r) := by
      rw [sector, Circle.exp_eq_exp]
      refine ⟨⌊(t * ((n + 1) * 2 : ℕ) / (2 * π) - ((k₀ : ℝ) + 1)) / ((n + 1) * 2 : ℕ)⌋, ?_⟩
      simp only [r, Int.fract]
      field_simp
      ring
    rcases le_or_gt r L with hle | hgt
    · refine ⟨(⟨r / L, div_nonneg hr0 hL0.le, (div_le_one hL0).2 hle⟩, u),
        injective_upperHalf ((he₀ _).trans ?_)⟩
      rw [← hzu, hz]
      simp only [θ]
      rw [mul_div_cancel₀ _ hL0.ne']
    · exfalso
      let x : I := ⟨r - L, by linarith, by linarith⟩
      have hx : x ≠ 0 ∧ x ≠ 1 := by
        constructor <;> intro h <;> have := congrArg Subtype.val h <;> simp [x] at this <;> linarith
      have hzx : sector ((n + 1) * 2) ((k₀ : ℝ) + 1 + r) =
          sector ((n + 1) * 2) ((k₀ : ℝ) + x) :=
        (sector_eq_iff hN).2 ⟨1, by simp only [x, hNL]; push_cast; ring⟩
      have h := hzu
      rw [hz, hzx, hout' (x, u)] at h
      rcases (eq_side_of_upper_eq_lower h.symm).2 with h' | h' <;>
        rcases ho with e' | e' <;> simp [e', hx.1, hx.2] at h'
  let e : I × I ≃ₜ I × I :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ ⟨hei, hes⟩) hec
  refine ⟨e, fun p => (hlevel p).1, fun p => (hlevel p).2, ?_, he₀⟩
  rintro ⟨x, u⟩
  show (e₀ (x, u)).1 = 0 ∨ (e₀ (x, u)).1 = 1 ↔ _
  constructor
  · intro h
    obtain ⟨x', u', he⟩ : ∃ x' u', e₀ (x, u) = (x', u') := ⟨_, _, rfl⟩
    rw [he] at h
    have hmem : e₀ (x, u) ∈ ({(0, u'), (1, u')} : Set (I × I)) := by
      rw [he]
      rcases h with h | h <;> dsimp only at h <;> subst h <;> simp
    rw [← hsides] at hmem
    rcases hmem with h | h <;> have := congrArg Prod.fst (hei h) <;> simp at this <;> simp [this]
  · intro h
    have hmem : e₀ (x, u) ∈ ({(0, u), (1, u)} : Set (I × I)) := by
      rw [← hsides]
      rcases h with h | h <;> dsimp only at h <;> subst h <;> simp
    rcases hmem with h | h <;> rw [h] <;> simp

/-- **Disjoint rectangles across the square are columns.** -/
theorem exists_fibred_square {n : ℕ} (S : Fin n → C(I × I, I × I))
    (hemb : ∀ s, IsEmbedding (S s))
    (hd : Pairwise fun s s' => Disjoint (range (S s)) (range (S s')))
    (hlev : ∀ s p, ((S s p).2 = 0 ↔ p.2 = 0) ∧ ((S s p).2 = 1 ↔ p.2 = 1))
    (hvert : ∀ s p, (S s p).1 ≠ 0 ∧ (S s p).1 ≠ 1)
    (hopen : ∀ s, IsOpen (S s '' (Ioo 0 1 ×ˢ univ))) :
    ∃ (e : I × I ≃ₜ I × I) (j : Fin n → ℕ) (o : Fin n → I → I),
      (∀ s, o s = id ∨ o s = σ) ∧ (∀ s, j s + 1 ≤ 2 * n + 1) ∧
      (∀ p, (e p).2 = 0 ↔ p.2 = 0) ∧ (∀ p, (e p).2 = 1 ↔ p.2 = 1) ∧
      (∀ p, ((e p).1 = 0 ∨ (e p).1 = 1) ↔ (p.1 = 0 ∨ p.1 = 1)) ∧
      ∀ (s : Fin n) (x u y : I), (y : ℝ) = ((j s : ℝ) + x) / (2 * n + 1 : ℕ) →
        e (y, u) = S s (o s x, u) := by
  classical
  let S₁ : Fin (n + 1) → C(I × I, Circle × I) :=
    Fin.snoc (fun s => upperHalf.comp (S s)) lowerHalf
  have hlast : S₁ (Fin.last n) = lowerHalf := by simp [S₁]
  have hcast : ∀ s : Fin n, S₁ s.castSucc = upperHalf.comp (S s) := fun s => by simp [S₁]
  have hsep : ∀ (s : Fin n) p q, upperHalf (S s p) ≠ lowerHalf q := fun s p q h => by
    rcases (eq_side_of_upper_eq_lower h).2 with h' | h'
    exacts [(hvert s p).2 h'.1, (hvert s p).1 h'.1]
  have hup : ∀ W : Set (I × I), IsOpen W → (∀ p ∈ W, p.1 ≠ 0 ∧ p.1 ≠ 1) →
      IsOpen (upperHalf '' W) := by
    intro W hW hWv
    have h : upperHalf '' W = (upperHalf '' Wᶜ ∪ range lowerHalf)ᶜ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩ (⟨q, hq, h⟩ | ⟨q, hq⟩)
        · exact hq (injective_upperHalf h ▸ hp)
        · rcases (eq_side_of_upper_eq_lower hq.symm).2 with h' | h'
          exacts [(hWv p hp).2 h'.1, (hWv p hp).1 h'.1]
      · intro y hy
        rcases halves y with ⟨p, rfl⟩ | hy'
        · exact ⟨p, by_contra fun h => hy (Or.inl ⟨p, h, rfl⟩), rfl⟩
        · exact absurd (Or.inr (image_subset_range _ _ hy')) hy
    rw [h]
    exact ((hW.isClosed_compl.isCompact.image upperHalf.continuous).isClosed.union
      (isCompact_range lowerHalf.continuous).isClosed).isOpen_compl
  obtain ⟨Φ, k, o, ho, hki, h0, h1, hΦ⟩ := exists_fibred_annulus (show 0 < n + 1 by omega) S₁
    (fun i => by
      induction i using Fin.lastCases with
      | last =>
        rw [hlast]
        exact (lowerHalf.continuous.isClosedEmbedding injective_lowerHalf).isEmbedding
      | cast s =>
        rw [hcast]
        exact (upperHalf.continuous.isClosedEmbedding injective_upperHalf).isEmbedding.comp
          (hemb s))
    (fun i i' hii => disjoint_left.2 fun y hy hy' => by
      induction i using Fin.lastCases with
      | last =>
        induction i' using Fin.lastCases with
        | last => exact hii rfl
        | cast s' =>
          rw [hlast] at hy
          rw [hcast] at hy'
          obtain ⟨q, rfl⟩ := hy
          obtain ⟨p, hp⟩ := hy'
          exact hsep s' p q hp
      | cast s =>
        rw [hcast] at hy
        obtain ⟨p, rfl⟩ := hy
        induction i' using Fin.lastCases with
        | last =>
          rw [hlast] at hy'
          obtain ⟨q, hq⟩ := hy'
          exact hsep s p q hq.symm
        | cast s' =>
          rw [hcast] at hy'
          obtain ⟨p', hp'⟩ := hy'
          exact disjoint_left.1 (hd fun e => hii (congrArg Fin.castSucc e)) ⟨p, rfl⟩
            ⟨p', injective_upperHalf hp'⟩)
    (fun i p => by
      induction i using Fin.lastCases with
      | last => rw [hlast]; exact ⟨Iff.rfl, Iff.rfl⟩
      | cast s => rw [hcast]; exact hlev s p)
    (fun i => by
      induction i using Fin.lastCases with
      | last =>
        rw [hlast]
        have h : lowerHalf '' openPart = (range upperHalf)ᶜ := by
          refine Subset.antisymm ?_ fun y hy => (halves y).resolve_left hy
          rintro _ ⟨q, hq, rfl⟩ ⟨p, hp⟩
          rcases (eq_side_of_upper_eq_lower hp).2 with h' | h'
          exacts [mem_openPart.1 hq (Or.inl h'.2), mem_openPart.1 hq (Or.inr h'.2)]
        exact h ▸ (isCompact_range upperHalf.continuous).isClosed.isOpen_compl
      | cast s =>
        rw [hcast, ContinuousMap.coe_comp, image_comp]
        exact hup _ (hopen s) (by rintro _ ⟨p, -, rfl⟩; exact hvert s p))
  set L : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hL
  have hL0 : (0 : ℝ) < L := by positivity
  have hN : 0 < (n + 1) * 2 := by omega
  obtain ⟨e, he2, he3, he1, he₀⟩ := exists_rest_homeomorph (n := n)
    (k₀ := k (Fin.last n)) Φ (ho (Fin.last n)) (fun q => by
      rw [hΦ, hlast]
      rcases ho (Fin.last n) with e' | e' <;> simp [e']) h0 h1
  set k₀ := k (Fin.last n)
  have hJ : ∀ s : Fin n, ∃ j : ℕ, j + 1 ≤ 2 * n + 1 ∧ ∃ q : ℤ,
      (k₀ : ℝ) + 1 + j = (k s.castSucc : ℕ) + q * (((n + 1) * 2 : ℕ) : ℝ) := fun s => by
    have hne : (k s.castSucc : ℕ) ≠ k₀ := fun h =>
      (Fin.castSucc_lt_last s).ne (hki (Fin.ext h))
    have hk := (k s.castSucc).2
    have hk₀ := k₀.2
    obtain ⟨j, q, hj, he⟩ : ∃ j q : ℕ, j + 1 ≤ 2 * n + 1 ∧
        (k₀ : ℕ) + 1 + j = k s.castSucc + q * ((n + 1) * 2) := by
      rcases hne.lt_or_gt with h | h
      · exact ⟨(k s.castSucc : ℕ) + (n + 1) * 2 - k₀ - 1, 1, by omega, by omega⟩
      · exact ⟨(k s.castSucc : ℕ) - k₀ - 1, 0, by omega, by omega⟩
    exact ⟨j, hj, q, by exact_mod_cast he⟩
  choose J hJle q hJ using hJ
  refine ⟨e, J, fun s => o s.castSucc, fun s => ho _, hJle, he2, he3, he1,
    fun s x u y hy => ?_⟩
  refine injective_upperHalf ((he₀ (y, u)).trans ?_)
  have hz : sector ((n + 1) * 2) ((k₀ : ℝ) + 1 + L * y) =
      sector ((n + 1) * 2) ((k s.castSucc : ℝ) + x) := by
    refine (sector_eq_iff hN).2 ⟨q s, ?_⟩
    rw [hy, mul_div_cancel₀ _ hL0.ne']
    linarith [hJ s]
  show Φ (sector ((n + 1) * 2) ((k₀ : ℝ) + 1 + L * y), u) = _
  rw [hz, hΦ, hcast]
  rfl

/-- A change of the interval onto itself with a given speed `κ ≥ 1` near the middle. -/
theorem exists_profile {κ : ℝ} (hκ : 1 ≤ κ) : ∃ g : C(I, I), Function.Injective g ∧ g 0 = 0 ∧
    g 1 = 1 ∧ ∀ x : I, κ * |(x : ℝ) - 1 / 2| ≤ 1 / 4 →
      (g x : ℝ) = 1 / 2 + κ * ((x : ℝ) - 1 / 2) := by
  set c := κ / (2 * κ - 1) with hc
  have hd : 0 < 2 * κ - 1 := by linarith
  have hc0 : 0 < c := div_pos (by linarith) hd
  have hc1 : c ≤ 1 := (div_le_one hd).2 (by linarith)
  have hcκ : c * (2 * κ - 1) = κ := div_mul_cancel₀ _ hd.ne'
  let G : ℝ → ℝ := fun y => max (min (κ * y) (1 + c * (y - 1))) (-1 + c * (y + 1))
  have hG : StrictMono G := fun x y hxy =>
    max_lt_max (min_lt_min (by nlinarith) (by nlinarith)) (by nlinarith)
  have hG1 : G 1 = 1 := by
    simp only [G, sub_self, mul_zero, add_zero, mul_one]
    rw [min_eq_right hκ, max_eq_left (by linarith)]
  have hGn : G (-1) = -1 := by
    simp only [G, mul_neg, mul_one, neg_add_cancel, mul_zero, add_zero]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hmem : ∀ x : I, (1 + G (2 * (x : ℝ) - 1)) / 2 ∈ Icc (0 : ℝ) 1 := fun x => by
    have h1 := hG.monotone (show -1 ≤ 2 * (x : ℝ) - 1 by linarith [x.2.1])
    have h2 := hG.monotone (show 2 * (x : ℝ) - 1 ≤ 1 by linarith [x.2.2])
    constructor <;> linarith
  refine ⟨⟨fun x => ⟨(1 + G (2 * (x : ℝ) - 1)) / 2, hmem x⟩, ?_⟩, fun x y h => ?_, ?_, ?_,
    fun x hx => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    simp only [G]
    fun_prop
  · have h' : (1 + G (2 * (x : ℝ) - 1)) / 2 = (1 + G (2 * (y : ℝ) - 1)) / 2 :=
      congrArg Subtype.val h
    exact Subtype.ext (by
      linarith [hG.injective (by linarith : G (2 * (x : ℝ) - 1) = G (2 * y - 1))])
  · refine Subtype.ext ?_
    show (1 + G _) / 2 = 0
    simp [hGn]
  · refine Subtype.ext ?_
    show (1 + G _) / 2 = 1
    rw [Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, hG1]
    norm_num
  · show (1 + G (2 * (x : ℝ) - 1)) / 2 = _
    set y := 2 * (x : ℝ) - 1 with hy
    have habs : |κ * y| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < κ), hy,
        show 2 * (x : ℝ) - 1 = 2 * ((x : ℝ) - 1 / 2) by ring, abs_mul, abs_two]
      linarith
    obtain ⟨hl, hr⟩ := abs_le.1 habs
    have e1 : κ * y ≤ 1 + c * (y - 1) := by nlinarith
    have e2 : -1 + c * (y + 1) ≤ κ * y := by nlinarith
    simp only [G, min_eq_left e1, max_eq_left e2]
    rw [hy]
    ring

end SkeinStructure.Guts

end
