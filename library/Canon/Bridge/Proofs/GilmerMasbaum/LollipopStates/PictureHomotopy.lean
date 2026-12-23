/-
Pictures of petals over a tangle below the cut, up to homotopy.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.PetalCells
import Canon.Lemmas.Skein.StripGraph.CellArcs
import Canon.Lemmas.Skein.StripGraph.CellHomotopy
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalRows
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.PlanarTangle

/-!
# Petals over a tangle

A system of loops in the planar region that lies in the rectangle below the cut and in the cells
over the holes, is a tangle into the legs of a row of petals below and goes round the holes from
the left legs to the nested right ones above, is a picture of petals over the tangle.  Two such
pictures of one matching and as many circles are homotopic in the region, the ends of the pieces
moving along the cut.

## Main definitions

* `Canon.BHMVPlanar.IsPetalPicture`

## Main results

* `Canon.BHMVPlanar.IsPetalPicture.exists_homotopy`
-/

noncomputable section

open Set Function Filter

namespace Canon.BHMVPlanar

open Canon.PlanarMatching (petalSize petalPlace)
open Canon.Skein (IsPlanarTangle stripEnd)

/-! ### General lemmas -/

section General

variable {F : Type*} [TopologicalSpace F]

/-- Homotopies of finitely many closed pieces that agree where pieces meet and end injectively
form one of their union. -/
theorem exists_homotopy_of_pieces {ι : Type*} [Finite ι] {J J' : ι → Set F} {W : Set F}
    {H : ι → ℝ × F → F} (hJ : ∀ i, IsClosed (J i))
    (hH : ∀ i, ContinuousOn (H i) (Icc 0 1 ×ˢ J i)) (hW : ∀ i, MapsTo (H i) (Icc 0 1 ×ˢ J i) W)
    (hH0 : ∀ i, ∀ x ∈ J i, H i (0, x) = x) (hH1 : ∀ i, InjOn (fun x => H i (1, x)) (J i))
    (hHJ : ∀ i, (fun x => H i (1, x)) '' J i = J' i)
    (hagree : ∀ i k, ∀ x ∈ J i, x ∈ J k → ∀ u ∈ Icc (0 : ℝ) 1, H i (u, x) = H k (u, x))
    (hmeet : ∀ i k, i ≠ k → ∀ w ∈ J' i, w ∈ J' k → ∃ x ∈ J i, x ∈ J k ∧ H i (1, x) = w) :
    ∃ φ : ℝ × F → F, ContinuousOn φ (Icc 0 1 ×ˢ ⋃ i, J i) ∧
      MapsTo φ (Icc 0 1 ×ˢ ⋃ i, J i) W ∧ (∀ x ∈ ⋃ i, J i, φ (0, x) = x) ∧
      InjOn (fun x => φ (1, x)) (⋃ i, J i) ∧ (fun x => φ (1, x)) '' (⋃ i, J i) = ⋃ i, J' i := by
  classical
  let φ : ℝ × F → F := fun p => if h : ∃ i, p.2 ∈ J i then H h.choose p else p.2
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hφ : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ J i, φ p = H i p := by
    rintro i ⟨u, x⟩ ⟨hu, hx⟩
    have h : ∃ i, x ∈ J i := ⟨i, hx⟩
    simp only [φ, dif_pos h]
    exact hagree _ _ x h.choose_spec hx u hu
  refine ⟨φ, ?_, ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [prod_iUnion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => isClosed_Icc.prod (hJ i)) fun i => (hH i).congr (hφ i)
  · rintro p ⟨hu, hp⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    rw [hφ i p ⟨hu, hi⟩]
    exact hW i ⟨hu, hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hφ i _ ⟨left_mem_Icc.2 zero_le_one, hi⟩]
    exact hH0 i x hi
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    simp only [hφ i (1, x) ⟨h1, hi⟩, hφ k (1, y) ⟨h1, hk⟩] at he
    rcases eq_or_ne i k with rfl | hik
    · exact hH1 i hi hk he
    · obtain ⟨z, hzi, hzk, hz⟩ := hmeet i k hik (H i (1, x)) (hHJ i ▸ mem_image_of_mem _ hi)
        (he ▸ hHJ k ▸ mem_image_of_mem (fun x => H k (1, x)) hk)
      obtain rfl : z = x := hH1 i hzi hi hz
      exact hH1 k hzk hk ((hagree k i z hzk hzi 1 h1).trans he)
  · rw [image_iUnion]
    exact iUnion_congr fun i =>
      (image_congr fun x hx => hφ i (1, x) ⟨h1, hx⟩).trans (hHJ i)

variable [T2Space F]

/-- Two arcs are carried onto one another, end to end. -/
theorem exists_arcMap {J J' : Set F} {a b a' b' : F} (hJ : Jordan.IsArc J a b)
    (hJ' : Jordan.IsArc J' a' b') :
    ∃ ψ : F → F, ContinuousOn ψ J ∧ InjOn ψ J ∧ ψ '' J = J' ∧ ψ a = a' ∧ ψ b = b' := by
  obtain ⟨g, hg, hgi, rfl, rfl, rfl⟩ := hJ
  obtain ⟨g', hg', hgi', rfl, rfl, rfl⟩ := hJ'
  set σ := invFunOn g (Icc (0 : ℝ) 1)
  have hσ : ∀ t ∈ Icc (0 : ℝ) 1, σ (g t) = t := fun t ht => hgi.leftInvOn_invFunOn ht
  refine ⟨g' ∘ σ, hg'.comp (Jordan.continuousOn_invFunOn isCompact_Icc hg hgi)
    (fun x hx => invFunOn_mem hx), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ he
    simp only [Function.comp_apply, hσ t ht, hσ t' ht'] at he
    rw [hgi' ht ht' he]
  · rw [image_image]
    exact image_congr fun t ht => by simp only [Function.comp_apply, hσ t ht]
  · simp only [Function.comp_apply, hσ 0 (left_mem_Icc.2 zero_le_one)]
  · simp only [Function.comp_apply, hσ 1 (right_mem_Icc.2 zero_le_one)]

/-- Two simple loops are carried onto one another. -/
theorem exists_loopMap {γ γ' : ℝ → F} (hγ : Continuous γ) (hγp : Periodic γ 1)
    (hγi : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) (hγ' : Continuous γ') (hγp' : Periodic γ' 1)
    (hγi' : ∀ s t, γ' s = γ' t → ∃ k : ℤ, t = s + k) :
    ∃ ψ : F → F, ContinuousOn ψ (range γ) ∧ InjOn ψ (range γ) ∧ ψ '' range γ = range γ' := by
  have hsame : ∀ s t, γ s = γ t → γ' s = γ' t := fun s t h => by
    obtain ⟨k, rfl⟩ := hγi s t h
    simpa using ((hγp'.int_mul k) s).symm
  have hsame' : ∀ s t, γ' s = γ' t → γ s = γ t := fun s t h => by
    obtain ⟨k, rfl⟩ := hγi' s t h
    simpa using ((hγp.int_mul k) s).symm
  set ψ : F → F := fun x => γ' (invFun γ x)
  have hψ : ∀ t, ψ (γ t) = γ' t := fun t => hsame _ _ (invFun_eq ⟨t, rfl⟩)
  refine ⟨ψ, continuousOn_iff_isClosed.2 fun S hS =>
    ⟨γ '' (Icc 0 1 ∩ γ' ⁻¹' S), ?_, ?_⟩, ?_, ?_⟩
  · exact ((isCompact_Icc.inter_right (hS.preimage hγ')).image hγ).isClosed
  · ext x
    constructor
    · rintro ⟨hxS, t, rfl⟩
      obtain ⟨t', ht', e⟩ := hγp.exists_mem_Ico₀ one_pos t
      refine ⟨⟨t', ⟨Ico_subset_Icc_self ht', ?_⟩, e.symm⟩, t, rfl⟩
      rw [mem_preimage, ← hψ t', ← e]
      exact hxS
    · rintro ⟨⟨t, ⟨-, ht⟩, rfl⟩, -⟩
      exact ⟨by rw [mem_preimage, hψ]; exact ht, t, rfl⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ he
    rw [hψ, hψ] at he
    exact hsame' s t he
  · ext y
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, (hψ t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨γ t, ⟨t, rfl⟩, hψ t⟩

/-- A piece of disjoint loops is an arc: they are two closed parts meeting in marked points only,
the piece is a component of one part with two marked points, and from one of these a nontrivial
connected set leaves in the other part. -/
theorem isArc_of_parts {n : ℕ} {γ : Fin n → ℝ → F} (hγ : ∀ i, Continuous (γ i))
    (hγp : ∀ i, Periodic (γ i) 1)
    (hγi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k) {C A B P : Set F}
    (hC : C = ⋃ i, range (γ i)) (hAB : C = A ∪ B) (hA : IsClosed A) (hB : IsClosed B)
    (hP : A ∩ B ⊆ P) (hfin : P.Finite) {x a b : F} (hne : a ≠ b)
    (hcomp : connectedComponentIn A x ∩ P = {a, b}) {T : Set F} (hT : IsPreconnected T)
    (haT : a ∈ T) (hTB : T ⊆ B) (hTn : T.Nontrivial) :
    Jordan.IsArc (connectedComponentIn A x) a b := by
  have hCA : C ∩ A = A := inter_eq_right.2 (hAB ▸ subset_union_left)
  rw [← hCA] at hcomp ⊢
  refine _root_.Skein.isArc_connectedComponentIn hγ hγp hγi hC hA (fun y hy hyP => ?_) hne hcomp
    hT haT (hTB.trans (hAB ▸ subset_union_right)) fun hTA => ?_
  · have hyB : y ∉ B := fun h => hyP (hP ⟨hy.2, h⟩)
    refine mem_of_superset (inter_mem_nhdsWithin C (hB.isOpen_compl.mem_nhds hyB)) ?_
    rintro z ⟨hzC, hzB⟩
    rw [hAB] at hzC
    exact hzC.resolve_right hzB
  · exact hT.infinite_of_nontrivial hTn (hfin.subset fun z hz => hP ⟨hTA hz, hTB hz⟩)

end General

/-! ### Pictures -/

variable {g : ℕ} {a : Fin g → ℕ}

/-- The point of the cut at a position of a row. -/
def cutPoint {n : ℕ} (x : Fin n → ℝ) (r : Fin n) : ℝ × ℝ := (x r, -(101 / 100))

/-- The other end of the arc of a matching of no points with a row at a point of the row. -/
def mate {n : ℕ} (M : PlanarMatching 0 n) (r : Fin n) : Fin n :=
  Sum.elim Fin.elim0 id (M.partner (.inr r))

theorem partner_inr {n : ℕ} (M : PlanarMatching 0 n) (r : Fin n) :
    M.partner (.inr r) = .inr (mate M r) := by
  unfold mate
  rcases M.partner (.inr r) with i | s
  exacts [i.elim0, rfl]

theorem mate_mate {n : ℕ} (M : PlanarMatching 0 n) (r : Fin n) : mate M (mate M r) = r := by
  have h := M.partner_partner (.inr r)
  rw [partner_inr, partner_inr] at h
  exact Sum.inr.inj h

theorem mate_ne {n : ℕ} (M : PlanarMatching 0 n) (r : Fin n) : mate M r ≠ r := fun h =>
  M.partner_ne (.inr r) (by rw [partner_inr, h])

/-- The left leg of a strand of a petal. -/
def leftLeg (p : Σ j, Fin (a j)) : Fin (petalSize a) := petalPlace a p.1 false p.2

/-- The right leg of a strand of a petal. -/
def rightLeg (p : Σ j, Fin (a j)) : Fin (petalSize a) := petalPlace a p.1 true p.2.rev

theorem exists_eq_leg (r : Fin (petalSize a)) :
    ∃ p : Σ j, Fin (a j), r = leftLeg p ∨ r = rightLeg p := by
  obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
  cases s
  exacts [⟨⟨j, i⟩, .inl rfl⟩, ⟨⟨j, i.rev⟩, .inr (by rw [rightLeg, Fin.rev_rev])⟩]

theorem leftLeg_ne_rightLeg (p : Σ j, Fin (a j)) : leftLeg p ≠ rightLeg p := fun h => by
  simpa using congrArg (fun z : Σ j, Bool × Fin (a j) => z.2.1)
    (PlanarMatching.petalPlace_injective a (a₁ := ⟨p.1, false, p.2⟩)
      (a₂ := ⟨p.1, true, p.2.rev⟩) h)

/-- The loops `C` are a picture of petals over a tangle of the matching `M` with `c` circles:
they lie below the cut and in the cells, form that tangle to the legs at `x` below, and in the
cell over each hole consist of pieces from the left legs to the nested right ones. -/
structure IsPetalPicture (a : Fin g → ℕ) (x : Fin (petalSize a) → ℝ)
    (M : PlanarMatching 0 (petalSize a)) (c : ℕ) (C : Set (ℝ × ℝ)) : Prop where
  /-- The legs are apart. -/
  injective : Injective x
  /-- The legs are on their sides of the holes. -/
  side : ∀ p : Σ j, Fin (a j),
    x (leftLeg p) < petalCentre p.1 ∧ petalCentre p.1 < x (rightLeg p)
  /-- The set consists of disjoint simple loops. -/
  loops : ∃ (n : ℕ) (γ : Fin n → ℝ → ℝ × ℝ), (∀ i, Continuous (γ i)) ∧
    (∀ i, Periodic (γ i) 1) ∧
    (∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k) ∧ C = ⋃ i, range (γ i)
  /-- It lies in the rectangle and the cells. -/
  subset : C ⊆ lowBox g ∪ ⋃ j : Fin g, petalCell (petalCentre j)
  /-- Below the cut it is the tangle. -/
  low : ∃ lo, IsPlanarTangle Fin.elim0 x lo (-(101 / 100)) (C ∩ lowBox g) M c
  /-- Over each hole it runs from the left legs to the right ones. -/
  high : ∀ j, ∃ H : Fin (a j) → Set (ℝ × ℝ), C ∩ petalCell (petalCentre j) = ⋃ i, H i ∧
    (∀ i, IsCompact (H i) ∧ IsConnected (H i) ∧ cutPoint x (leftLeg ⟨j, i⟩) ∈ H i ∧
      cutPoint x (rightLeg ⟨j, i⟩) ∈ H i ∧ ∀ q ∈ H i, q.2 = -(101 / 100) →
        q = cutPoint x (leftLeg ⟨j, i⟩) ∨ q = cutPoint x (rightLeg ⟨j, i⟩)) ∧
    Pairwise (Disjoint on H)

/-- The pieces of a picture: arcs below the cut, circles and arcs over the holes. -/
structure IsPicturePieces (a : Fin g → ℕ) (x : Fin (petalSize a) → ℝ)
    (M : PlanarMatching 0 (petalSize a)) {c : ℕ} (C : Set (ℝ × ℝ))
    (K : Fin (petalSize a) → Set (ℝ × ℝ)) (O : Fin c → Set (ℝ × ℝ))
    (H : (Σ j, Fin (a j)) → Set (ℝ × ℝ)) : Prop where
  eq_union : C = (⋃ r, K r) ∪ (⋃ i, O i) ∪ ⋃ p, H p
  lowArc : ∀ r, Jordan.IsArc (K r) (cutPoint x r) (cutPoint x (mate M r)) ∧ K r ⊆ lowBox g ∧
    K (mate M r) = K r ∧
    ∀ q ∈ K r, q.2 = -(101 / 100) → q = cutPoint x r ∨ q = cutPoint x (mate M r)
  circle : ∀ i, (∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ Periodic γ 1 ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) ∧ O i = range γ) ∧
    O i ⊆ lowBox g ∧ ∀ q ∈ O i, q.2 < -(101 / 100)
  highArc : ∀ p, Jordan.IsArc (H p) (cutPoint x (leftLeg p)) (cutPoint x (rightLeg p)) ∧
    H p ⊆ petalCell (petalCentre p.1) ∧ ∀ q ∈ H p, q.2 = -(101 / 100) →
      q = cutPoint x (leftLeg p) ∨ q = cutPoint x (rightLeg p)
  disjoint_low : ∀ r s, s ≠ r → s ≠ mate M r → Disjoint (K r) (K s)
  disjoint_low_circle : ∀ r i, Disjoint (K r) (O i)
  disjoint_circle : Pairwise (Disjoint on O)
  disjoint_high : Pairwise (Disjoint on H)

theorem eq_of_mem_petalCell {j j' : Fin g} {q : ℝ × ℝ} (h : q ∈ petalCell (petalCentre j))
    (h' : q ∈ petalCell (petalCentre j')) : j = j' :=
  eq_of_abs_sub_petalCentre_lt (lt_of_le_of_lt h.1 (by norm_num))
    (lt_of_le_of_lt h'.1 (by norm_num))

theorem injective_cutPoint {n : ℕ} {x : Fin n → ℝ} (h : Injective x) : Injective (cutPoint x) :=
  fun _ _ e => h (congrArg Prod.fst e)

/-- A picture has such pieces. -/
theorem IsPetalPicture.exists_pieces {x : Fin (petalSize a) → ℝ}
    {M : PlanarMatching 0 (petalSize a)} {c : ℕ} {C : Set (ℝ × ℝ)}
    (h : IsPetalPicture a x M c C) :
    ∃ K O H, IsPicturePieces a x M (c := c) C K O H := by
  obtain ⟨n, γ, hγ, hγp, hγi, hγC⟩ := h.loops
  obtain ⟨lo, hlow⟩ := h.low
  obtain ⟨K₀, O, hT, hK₀, hO, hKK, hKO, hOO⟩ := hlow.exists_pieces
  choose H₀ hcell hH₀ hHd using h.high
  let K : Fin (petalSize a) → Set (ℝ × ℝ) := fun r => K₀ (.inr r)
  let H : (Σ j, Fin (a j)) → Set (ℝ × ℝ) := fun p => H₀ p.1 p.2
  have hinj := injective_cutPoint h.injective
  have hKA : ∀ r, K r ⊆ C ∩ lowBox g := fun r =>
    hT ▸ (subset_iUnion K₀ (.inr r)).trans subset_union_left
  have hOA : ∀ i, O i ⊆ C ∩ lowBox g := fun i =>
    hT ▸ (subset_iUnion O i).trans subset_union_right
  have hHC : ∀ p, H p ⊆ C ∩ petalCell (petalCentre p.1) := fun p =>
    (hcell p.1).symm ▸ subset_iUnion (H₀ p.1) p.2
  have hKmate : ∀ r, K (mate M r) = K r := fun r => by
    have := (hK₀ (.inr r)).2.2.2.1
    rwa [partner_inr] at this
  have hKs : ∀ r, ∀ q ∈ K r, q.2 = -(101 / 100) →
      q = cutPoint x r ∨ q = cutPoint x (mate M r) := fun r q hq hq2 => by
    rcases ((hK₀ (.inr r)).2.2.2.2 q hq).2 (.inr hq2) with e | e
    · exact .inl e
    · rw [partner_inr] at e
      exact .inr e
  set A := C ∩ lowBox g with hAdef
  set B := ⋃ p, H p with hBdef
  have hAB : C = A ∪ B := by
    refine subset_antisymm (fun q hq => ?_)
      (union_subset inter_subset_left (iUnion_subset fun p => (hHC p).trans inter_subset_left))
    rcases h.subset hq with hl | hc
    · exact .inl ⟨hq, hl⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hc
      obtain ⟨i, hi⟩ := mem_iUnion.1 ((hcell j).subset ⟨hq, hj⟩)
      exact .inr (mem_iUnion.2 ⟨⟨j, i⟩, hi⟩)
  have hA : IsClosed A := by
    rw [hT]
    exact (isClosed_iUnion_of_finite fun z => (hK₀ z).1.isClosed).union
      (isClosed_iUnion_of_finite fun i => (hO i).1.isClosed)
  have hB : IsClosed B := isClosed_iUnion_of_finite fun p => (hH₀ p.1 p.2).1.isClosed
  have hlev : ∀ {p q}, q ∈ A → q ∈ H p → q.2 = -(101 / 100) := fun {p q} hqA hqH =>
    le_antisymm hqA.2.2.2 (hHC p hqH).2.2.1.1
  have hP : A ∩ B ⊆ range (cutPoint x) := fun q hq => by
    obtain ⟨p, hp⟩ := mem_iUnion.1 hq.2
    rcases (hH₀ p.1 p.2).2.2.2.2 q hp (hlev hq.1 hp) with e | e
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  have hnt : ∀ {S : Set (ℝ × ℝ)} {r s}, r ≠ s → cutPoint x r ∈ S → cutPoint x s ∈ S →
      S.Nontrivial := fun hrs h₁ h₂ => ⟨_, h₁, _, h₂, hinj.ne hrs⟩
  -- the components of the two parts
  have hcompA : ∀ r, connectedComponentIn A (cutPoint x r) = K r := fun r => by
    have hu : A = ⋃ w, Sum.elim K₀ O w := by
      rw [hT]
      ext q
      simp only [mem_union, mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr]
    rw [hu]
    refine _root_.Skein.connectedComponentIn_iUnion_eq
      (A := Sum.elim K₀ O) (i := .inl (.inr r)) (fun w => ?_) (fun w => ?_) (fun v w => ?_)
      (hK₀ (.inr r)).2.2.1
    · rcases w with z | i
      exacts [(hK₀ z).1.isClosed, (hO i).1.isClosed]
    · rcases w with z | i
      exacts [(hK₀ z).2.1.isPreconnected, (hO i).2.1.isPreconnected]
    · rcases v with z | i <;> rcases w with z' | i'
      · by_cases h1 : z' = z
        · exact .inl (by rw [h1])
        by_cases h2 : z' = M.partner z
        · exact .inl (by rw [h2]; exact (hK₀ z).2.2.2.1.symm)
        exact .inr (hKK z z' h1 h2)
      · exact .inr (hKO z i')
      · exact .inr (hKO z' i).symm
      · rcases eq_or_ne i i' with rfl | hne
        exacts [.inl rfl, .inr (hOO hne)]
  have hHdis : Pairwise (Disjoint on H) := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ hne
    by_cases hj : j = j'
    · subst hj
      exact hHd j fun e => hne (congrArg (Sigma.mk j) e)
    · exact Set.disjoint_left.2 fun q h1 h2 =>
        hj (eq_of_mem_petalCell (hHC ⟨j, i⟩ h1).2 (hHC ⟨j', i'⟩ h2).2)
  have hcompB : ∀ p, connectedComponentIn B (cutPoint x (leftLeg p)) = H p := fun p => by
    refine _root_.Skein.connectedComponentIn_iUnion_eq (A := H) (i := p)
      (fun q => (hH₀ q.1 q.2).1.isClosed)
      (fun q => (hH₀ q.1 q.2).2.1.isPreconnected) (fun q q' => ?_) (hH₀ p.1 p.2).2.2.1
    rcases eq_or_ne q q' with rfl | hne
    exacts [.inl rfl, .inr (hHdis hne)]
  refine ⟨K, O, H, ?_, fun r => ?_, fun i => ?_, fun p => ?_,
    fun r s h1 h2 => hKK _ _ (by simpa using h1) (by rw [partner_inr]; simpa using h2),
    fun r i => hKO _ i, hOO, hHdis⟩
  · rw [hAB, hT]
    congr 2
    refine subset_antisymm (iUnion_subset fun z => ?_)
      (iUnion_subset fun r => subset_iUnion K₀ (.inr r))
    rcases z with i | r
    exacts [i.elim0, subset_iUnion K r]
  · refine ⟨?_, (hKA r).trans inter_subset_right, hKmate r, hKs r⟩
    rw [← hcompA r]
    obtain ⟨p, hp⟩ := exists_eq_leg r
    refine isArc_of_parts hγ hγp hγi hγC hAB hA hB hP (finite_range _)
      (hinj.ne (mate_ne M r).symm) ?_ (T := H p) (hH₀ p.1 p.2).2.1.isPreconnected ?_
      (subset_iUnion H p) (hnt (leftLeg_ne_rightLeg p) (hH₀ p.1 p.2).2.2.1 (hH₀ p.1 p.2).2.2.2.1)
    · rw [hcompA r]
      refine subset_antisymm ?_ ?_
      · rintro q ⟨hq, s, rfl⟩
        exact hKs r _ hq rfl
      · rintro q (rfl | rfl)
        · exact ⟨(hK₀ (.inr r)).2.2.1, r, rfl⟩
        · exact ⟨hKmate r ▸ (hK₀ (.inr (mate M r))).2.2.1, mate M r, rfl⟩
    · rcases hp with rfl | rfl
      exacts [(hH₀ p.1 p.2).2.2.1, (hH₀ p.1 p.2).2.2.2.1]
  · obtain ⟨⟨q₀, hq₀⟩, hpre⟩ := (hO i).2.1
    have hsub : O i ⊆ ⋃ k, range (γ k) := hγC ▸ (hOA i).trans inter_subset_left
    obtain ⟨k, hk⟩ := _root_.Skein.exists_subset_range_of_isPreconnected hγ hγp hγi hpre hq₀ hsub
    refine ⟨⟨γ k, hγ k, hγp k, fun s t e => (hγi k k s t e).2, ?_⟩,
      (hOA i).trans inter_subset_right,
      fun q hq => ((hO i).2.2 q hq).2⟩
    refine subset_antisymm hk fun q hq => ?_
    by_contra hqO
    let R : Set (ℝ × ℝ) := (⋃ z, K₀ z) ∪ (⋃ i' : {i' // i' ≠ i}, O i') ∪ B
    have hR : IsClosed R := ((isClosed_iUnion_of_finite fun z => (hK₀ z).1.isClosed).union
      (isClosed_iUnion_of_finite fun i' : {i' // i' ≠ i} => (hO i').1.isClosed)).union hB
    have hcov : range (γ k) ⊆ O i ∪ R := fun w hw => by
      have hwC : w ∈ C := hγC ▸ mem_iUnion.2 ⟨k, hw⟩
      rw [hAB, hT] at hwC
      rcases hwC with (hz | hz) | hz
      · exact .inr (.inl (.inl hz))
      · obtain ⟨i', hi'⟩ := mem_iUnion.1 hz
        by_cases e : i' = i
        exacts [.inl (e ▸ hi'), .inr (.inl (.inr (mem_iUnion.2 ⟨⟨i', e⟩, hi'⟩)))]
      · exact .inr (.inr hz)
    obtain ⟨w, -, hwO, (hwK | hwO') | hwB⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range (hγ k)) _ _ (hO i).1.isClosed hR hcov ⟨q₀, hk hq₀, hq₀⟩
      ⟨q, hq, (hcov hq).resolve_left hqO⟩
    · obtain ⟨z, hz⟩ := mem_iUnion.1 hwK
      exact Set.disjoint_left.1 (hKO z i) hz hwO
    · obtain ⟨⟨i', hne⟩, hz⟩ := mem_iUnion.1 hwO'
      exact Set.disjoint_left.1 (hOO hne) hz hwO
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hwB
      exact ((hO i).2.2 w hwO).2.ne (hlev (hOA i hwO) hp)
  · refine ⟨?_, (hHC p).trans inter_subset_right, (hH₀ p.1 p.2).2.2.2.2⟩
    rw [← hcompB p]
    refine isArc_of_parts hγ hγp hγi hγC (hAB.trans (union_comm _ _)) hB hA
      (inter_comm B A ▸ hP) (finite_range _) (hinj.ne (leftLeg_ne_rightLeg p)) ?_
      (T := K (leftLeg p)) (hK₀ _).2.1.isPreconnected (hK₀ _).2.2.1 (hKA _)
      (hnt (mate_ne M (leftLeg p)).symm (hK₀ _).2.2.1
        (hKmate (leftLeg p) ▸ (hK₀ (.inr (mate M (leftLeg p)))).2.2.1))
    rw [hcompB p]
    refine subset_antisymm ?_ ?_
    · rintro q ⟨hq, s, rfl⟩
      exact (hH₀ p.1 p.2).2.2.2.2 _ hq rfl
    · rintro q (rfl | rfl)
      exacts [⟨(hH₀ p.1 p.2).2.2.1, _, rfl⟩, ⟨(hH₀ p.1 p.2).2.2.2.1, _, rfl⟩]

/-- Whether a position is an end of a piece. -/
def IsPieceEnd (M : PlanarMatching 0 (petalSize a)) {c : ℕ} :
    ({r // r < mate M r} ⊕ Fin c) ⊕ (Σ j, Fin (a j)) → Fin (petalSize a) → Prop
  | .inl (.inl z), r => r = z.1 ∨ r = mate M z.1
  | .inl (.inr _), _ => False
  | .inr p, r => r = leftLeg p ∨ r = rightLeg p

variable {x : Fin (petalSize a) → ℝ} {M : PlanarMatching 0 (petalSize a)} {c : ℕ}
  {C : Set (ℝ × ℝ)} {K : Fin (petalSize a) → Set (ℝ × ℝ)} {O : Fin c → Set (ℝ × ℝ)}
  {H : (Σ j, Fin (a j)) → Set (ℝ × ℝ)}

/-- The pieces, each arc below once. -/
abbrev allPieces (M : PlanarMatching 0 (petalSize a)) (K : Fin (petalSize a) → Set (ℝ × ℝ))
    (O : Fin c → Set (ℝ × ℝ)) (H : (Σ j, Fin (a j)) → Set (ℝ × ℝ)) :
    ({r // r < mate M r} ⊕ Fin c) ⊕ (Σ j, Fin (a j)) → Set (ℝ × ℝ) :=
  Sum.elim (Sum.elim (fun z => K z.1) O) H

theorem IsPicturePieces.iUnion_allPieces (h : IsPicturePieces a x M C K O H) :
    ⋃ i, allPieces M K O H i = C := by
  rw [h.eq_union, allPieces, iUnion_sum, iUnion_sum]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 2
  refine subset_antisymm (iUnion_subset fun z => subset_iUnion K z.1) (iUnion_subset fun r => ?_)
  rcases lt_or_gt_of_ne (mate_ne M r).symm with hr | hr
  · exact subset_iUnion_of_subset ⟨r, hr⟩ subset_rfl
  · exact subset_iUnion_of_subset ⟨mate M r, by rwa [mate_mate]⟩ (h.lowArc r).2.2.1.ge

theorem IsPicturePieces.cutPoint_mem (h : IsPicturePieces a x M C K O H) {i}
    {r : Fin (petalSize a)} (hi : IsPieceEnd M i r) : cutPoint x r ∈ allPieces M K O H i := by
  rcases i with (z | i) | p
  · rcases hi with rfl | rfl
    exacts [(h.lowArc z.1).1.left_mem, (h.lowArc z.1).1.right_mem]
  · exact hi.elim
  · rcases hi with rfl | rfl
    exacts [(h.highArc p).1.left_mem, (h.highArc p).1.right_mem]

/-- Two pieces meet only in a common end. -/
theorem IsPicturePieces.exists_end_of_mem (h : IsPicturePieces a x M C K O H)
    (hx : Injective x) {i k} (hik : i ≠ k) {w : ℝ × ℝ} (hi : w ∈ allPieces M K O H i)
    (hk : w ∈ allPieces M K O H k) :
    ∃ r, w = cutPoint x r ∧ IsPieceEnd M i r ∧ IsPieceEnd M k r := by
  have hinj := injective_cutPoint hx
  have hlh : ∀ {z : {r // r < mate M r}} {p}, w ∈ K z.1 → w ∈ H p →
      ∃ r, w = cutPoint x r ∧ IsPieceEnd M (c := c) (.inl (.inl z)) r ∧
        IsPieceEnd M (c := c) (.inr p) r := fun {z p} h1 h2 => by
    have hlev : w.2 = -(101 / 100) :=
      le_antisymm ((h.lowArc z.1).2.1 h1).2.2 ((h.highArc p).2.1 h2).2.1.1
    rcases (h.lowArc z.1).2.2.2 w h1 hlev with e | e <;>
      rcases (h.highArc p).2.2 w h2 hlev with e' | e'
    exacts [⟨_, e, .inl rfl, .inl (hinj (e ▸ e'))⟩, ⟨_, e, .inl rfl, .inr (hinj (e ▸ e'))⟩,
      ⟨_, e, .inr rfl, .inl (hinj (e ▸ e'))⟩, ⟨_, e, .inr rfl, .inr (hinj (e ▸ e'))⟩]
  have hoh : ∀ {o : Fin c} {p}, w ∈ O o → w ∈ H p → False := fun {o p} h1 h2 =>
    not_lt.2 ((h.highArc p).2.1 h2).2.1.1 ((h.circle o).2.2 w h1)
  rcases i with (z | o) | p <;> rcases k with (z' | o') | p'
  · have hne : (z' : Fin (petalSize a)) ≠ z := fun e => hik (by rw [Subtype.ext e])
    refine absurd hk (Set.disjoint_left.1 (h.disjoint_low z.1 z'.1 hne fun e => ?_) hi)
    have h2 := z'.2
    rw [e, mate_mate] at h2
    exact absurd z.2 h2.not_gt
  · exact absurd hk (Set.disjoint_left.1 (h.disjoint_low_circle z.1 o') hi)
  · exact hlh hi hk
  · exact absurd hi (Set.disjoint_left.1 (h.disjoint_low_circle z'.1 o) hk)
  · exact absurd hk (Set.disjoint_left.1 (h.disjoint_circle fun e => hik (by rw [e])) hi)
  · exact (hoh hi hk).elim
  · obtain ⟨r, e, h1, h2⟩ := hlh hk hi
    exact ⟨r, e, h2, h1⟩
  · exact (hoh hk hi).elim
  · exact absurd hk (Set.disjoint_left.1 (h.disjoint_high fun e => hik (by rw [e])) hi)

/-- **Pictures of one matching are homotopic.** -/
theorem IsPetalPicture.exists_homotopy (hg : 1 ≤ g) (h : IsPetalPicture a x M c C)
    {x' : Fin (petalSize a) → ℝ} {C' : Set (ℝ × ℝ)} (h' : IsPetalPicture a x' M c C') :
    ∃ φ : ℝ × (ℝ × ℝ) → ℝ × ℝ, ContinuousOn φ (Icc 0 1 ×ˢ C) ∧
      MapsTo φ (Icc 0 1 ×ˢ C) (planarRegion g : Set (ℝ × ℝ)) ∧ (∀ q ∈ C, φ (0, q) = q) ∧
      InjOn (fun q => φ (1, q)) C ∧ (fun q => φ (1, q)) '' C = C' := by
  obtain ⟨K, O, H, hp⟩ := h.exists_pieces
  obtain ⟨K', O', H', hp'⟩ := h'.exists_pieces
  choose ψK hψK hψKi hψKim hψKa hψKb using fun r => exists_arcMap (hp.lowArc r).1 (hp'.lowArc r).1
  choose ψH hψH hψHi hψHim hψHa hψHb using fun p =>
    exists_arcMap (hp.highArc p).1 (hp'.highArc p).1
  have hloop : ∀ i, ∃ ψ : ℝ × ℝ → ℝ × ℝ,
      ContinuousOn ψ (O i) ∧ InjOn ψ (O i) ∧ ψ '' O i = O' i := fun i => by
    obtain ⟨γ, hγ, hγp, hγi, e⟩ := (hp.circle i).1
    obtain ⟨γ', hγ', hγp', hγi', e'⟩ := (hp'.circle i).1
    rw [e, e']
    exact exists_loopMap hγ hγp hγi hγ' hγp' hγi'
  choose ψO hψO hψOi hψOim using hloop
  let line : ((ℝ × ℝ) → ℝ × ℝ) → ℝ × (ℝ × ℝ) → ℝ × ℝ := fun ψ p =>
    (1 - p.1) • p.2 + p.1 • ψ p.2
  let motion : ({r // r < mate M r} ⊕ Fin c) ⊕ (Σ j, Fin (a j)) → ℝ × (ℝ × ℝ) → ℝ × ℝ :=
    Sum.elim (Sum.elim (fun z => line (ψK z.1)) fun i => line (ψO i)) fun p w =>
      cellMotion (petalCentre p.1) w.1 w.2 (ψH p w.2)
  have hline : ∀ {ψ : ℝ × ℝ → ℝ × ℝ} {J J' : Set (ℝ × ℝ)}, ContinuousOn ψ J → ψ '' J = J' →
      J ⊆ lowBox g → J' ⊆ lowBox g → ContinuousOn (line ψ) (Icc 0 1 ×ˢ J) ∧
        MapsTo (line ψ) (Icc 0 1 ×ˢ J) (planarRegion g : Set (ℝ × ℝ)) := by
    intro ψ J J' hψ him hJ hJ'
    refine ⟨(((continuous_const.sub continuous_fst).smul continuous_snd).continuousOn).add
      (continuous_fst.continuousOn.smul (hψ.comp continuous_snd.continuousOn fun p hp => hp.2)),
      ?_⟩
    rintro ⟨u, q⟩ ⟨hu, hq⟩
    exact lowBox_subset hg (convex_lowBox g (hJ hq) (hJ' (him ▸ mem_image_of_mem ψ hq))
      (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u))
  have hend : ∀ i r, IsPieceEnd M (c := c) i r → ∀ u, motion i (u, cutPoint x r) =
      (1 - u) • cutPoint x r + u • cutPoint x' r := by
    rintro ((z | o) | p) r hi u
    · rcases hi with rfl | rfl
      · show (1 - u) • cutPoint x z.1 + u • ψK z.1 (cutPoint x z.1) = _
        rw [hψKa]
      · show (1 - u) • cutPoint x (mate M z.1) + u • ψK z.1 (cutPoint x (mate M z.1)) = _
        rw [hψKb]
    · exact hi.elim
    · have hx := h.side p
      have hx' := h'.side p
      rcases hi with rfl | rfl
      · show cellMotion _ u (cutPoint x (leftLeg p)) (ψH p (cutPoint x (leftLeg p))) = _
        rw [hψHa]
        exact cellMotion_of_cut ((hp.highArc p).2.1 (hp.highArc p).1.left_mem)
          ((hp'.highArc p).2.1 (hp'.highArc p).1.left_mem)
          (iff_of_false hx.1.not_gt hx'.1.not_gt)
      · show cellMotion _ u (cutPoint x (rightLeg p)) (ψH p (cutPoint x (rightLeg p))) = _
        rw [hψHb]
        exact cellMotion_of_cut ((hp.highArc p).2.1 (hp.highArc p).1.right_mem)
          ((hp'.highArc p).2.1 (hp'.highArc p).1.right_mem) (iff_of_true hx.2 hx'.2)
  have hcell : ∀ p, MapsTo (ψH p) (H p) (petalCell (petalCentre p.1)) := fun p q hq =>
    (hp'.highArc p).2.1 (hψHim p ▸ mem_image_of_mem _ hq)
  have hJ : ∀ i, IsClosed (allPieces M K O H i) := by
    rintro ((z | o) | p)
    · exact (hp.lowArc z.1).1.isCompact.isClosed
    · obtain ⟨γ, hγ, hγp, -, e⟩ := (hp.circle o).1
      show IsClosed (O o)
      rw [e]
      exact (hγp.compact_of_continuous one_ne_zero hγ).isClosed
    · exact (hp.highArc p).1.isCompact.isClosed
  have hmot : ∀ i, ContinuousOn (motion i) (Icc 0 1 ×ˢ allPieces M K O H i) ∧
      MapsTo (motion i) (Icc 0 1 ×ˢ allPieces M K O H i) (planarRegion g : Set (ℝ × ℝ)) := by
    rintro ((z | o) | p)
    · exact hline (hψK z.1) (hψKim z.1) (hp.lowArc z.1).2.1 (hp'.lowArc z.1).2.1
    · exact hline (hψO o) (hψOim o) (hp.circle o).2.1 (hp'.circle o).2.1
    · refine ⟨(continuous_cellPoint _).comp_continuousOn
        ((((continuous_const.sub continuous_fst).continuousOn).smul
          (((continuousOn_cellCoord _).mono (hp.highArc p).2.1).comp continuous_snd.continuousOn
            fun w hw => hw.2)).add (continuous_fst.continuousOn.smul
          (((continuousOn_cellCoord _).comp (hψH p) (hcell p)).comp continuous_snd.continuousOn
            fun w hw => hw.2))), ?_⟩
      rintro ⟨u, q⟩ ⟨hu, hq⟩
      exact petalCell_subset p.1 (cellMotion_mem hu ((hp.highArc p).2.1 hq) (hcell p hq))
  have h0 : ∀ i, ∀ q ∈ allPieces M K O H i, motion i (0, q) = q := by
    rintro ((z | o) | p) q hq
    · simp [motion, line]
    · simp [motion, line]
    · exact cellMotion_zero ((hp.highArc p).2.1 hq)
  have h1 : ∀ i, InjOn (fun q => motion i (1, q)) (allPieces M K O H i) ∧
      (fun q => motion i (1, q)) '' allPieces M K O H i = allPieces M K' O' H' i := by
    rintro ((z | o) | p)
    · simp only [motion, line, Sum.elim_inl, sub_self, zero_smul, zero_add, one_smul]
      exact ⟨hψKi z.1, hψKim z.1⟩
    · simp only [motion, line, Sum.elim_inl, Sum.elim_inr, sub_self, zero_smul, zero_add, one_smul]
      exact ⟨hψOi o, hψOim o⟩
    · have e : EqOn (fun q => motion (.inr p) (1, q)) (ψH p) (H p) := fun q hq =>
        cellMotion_one (hcell p hq)
      exact ⟨(hψHi p).congr e.symm, (e.image_eq).trans (hψHim p)⟩
  obtain ⟨φ, hφ, hφW, hφ0, hφ1, hφim⟩ := exists_homotopy_of_pieces hJ (fun i => (hmot i).1)
    (fun i => (hmot i).2) h0 (fun i => (h1 i).1) (fun i => (h1 i).2)
    (fun i k q hi hk u _ => by
      rcases eq_or_ne i k with rfl | hik
      · rfl
      · obtain ⟨r, rfl, h₁, h₂⟩ := hp.exists_end_of_mem h.injective hik hi hk
        rw [hend i r h₁, hend k r h₂])
    fun i k hik w hi hk => by
      obtain ⟨r, rfl, h₁, h₂⟩ := hp'.exists_end_of_mem h'.injective hik hi hk
      refine ⟨cutPoint x r, hp.cutPoint_mem h₁, hp.cutPoint_mem h₂, ?_⟩
      simp [hend i r h₁]
  rw [hp.iUnion_allPieces] at hφ hφW hφ0 hφ1 hφim
  exact ⟨φ, hφ, hφW, hφ0, hφ1, hφim.trans hp'.iUnion_allPieces⟩

end Canon.BHMVPlanar

end
