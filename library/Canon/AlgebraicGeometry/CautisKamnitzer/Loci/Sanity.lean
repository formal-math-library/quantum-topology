/-
Tests for the loci of caps and crossings.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Loci
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety.Sanity
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.AgreeScheme
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.CapScheme
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.LociExamples
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ScalingHom

/-!
# Tests for the loci of caps and crossings

In `Y_2` the chains ending in `⟨e₁, f₁⟩` form the locus of the only cap and those ending in
`⟨e₁, e₂⟩` lie outside; the condition with images of the source; `q` is a map with the projective
lines of the source as fibres; the crossing is the diagonal and the fibre square of the cap; the
schemes exist, have the dimensions of the source and are unique.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits Submodule

namespace CautisKamnitzer.LociSanity

open Chain

variable {A : Type} [CommRing A] {N n : ℕ}

/-! ### Values in `Y_2` for `N = 2` -/

/-- A chain through `⟨e₁⟩` or `⟨f₁⟩` ending in `⟨e₁, f₁⟩` lies in the locus. -/
theorem inCapLocus_kernel (L : Chain ℂ 2 2)
    (h : L.member 2 = span ℂ {Pi.single (0, 0) 1, Pi.single (1, 0) 1}) : L.InCapLocus 0 := by
  show L.member 2 = (L.member 0).comap (shift ℂ 2)
  rw [member_zero, comap_shift_bot_two, h]

/-- Both lines give such chains, which differ. -/
theorem exists_kernel_chains :
    ∃ L L' : Chain ℂ 2 2, L.InCapLocus 0 ∧ L'.InCapLocus 0 ∧ L ≠ L' ∧
      L.member 1 = span ℂ {Pi.single (0, 0) 1} ∧ L'.member 1 = span ℂ {Pi.single (1, 0) 1} := by
  obtain ⟨L, h1, h2⟩ := exists_chain_pair (u := Pi.single (0, 0) 1) (v := Pi.single (1, 0) 1)
    (linearIndependent_pair_of_coord (p := (0, 0)) (q := (1, 0)) (by simp) (by simp) (by simp))
    (shift_two_single_zero _) (by rw [shift_two_single_zero]; exact zero_mem _)
  obtain ⟨L', h1', h2'⟩ := exists_chain_pair (u := Pi.single (1, 0) 1) (v := Pi.single (0, 0) 1)
    (linearIndependent_pair_of_coord (p := (1, 0)) (q := (0, 0)) (by simp) (by simp) (by simp))
    (shift_two_single_zero _) (by rw [shift_two_single_zero]; exact zero_mem _)
  refine ⟨L, L', inCapLocus_kernel L h2, inCapLocus_kernel L' (by rw [h2', Set.pair_comm]),
    fun e => ?_, h1, h1'⟩
  have hm : (Pi.single (0, 0) 1 : Fin 2 × Fin 2 → ℂ) ∈ L'.member 1 := by
    rw [← e, h1]; exact subset_span rfl
  rw [h1', mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  simpa [Pi.single_apply] using congrFun hc (0, 0)

/-- The flag `⟨e₁⟩ ⊂ ⟨e₁, e₂⟩` lies outside the locus. -/
theorem exists_not_inCapLocus : ∃ L : Chain ℂ 2 2, ¬ L.InCapLocus 0 := by
  obtain ⟨L, h1, h2⟩ := exists_chain_pair (u := Pi.single (0, 0) 1) (v := Pi.single (0, 1) 1)
    (linearIndependent_pair_of_coord (p := (0, 0)) (q := (0, 1)) (by simp) (by simp) (by simp))
    (shift_two_single_zero _) (by rw [shift_two_single_one]; exact subset_span rfl)
  refine ⟨L, fun h => ?_⟩
  have hm : (Pi.single (0, 1) 1 : Fin 2 × Fin 2 → ℂ) ∈ (L.member 0).comap (shift ℂ 2) := by
    rw [← (show L.member 2 = (L.member 0).comap (shift ℂ 2) from h), h2]
    exact subset_span (by simp)
  rw [member_zero, mem_comap, mem_bot] at hm
  simpa [shift, Pi.single_apply] using congrFun hm (0, 0)

/-- The locus is the preimage of `Y_0`: every chain of it is related to the empty chain. -/
theorem inCapCorrespondence_empty (M : Chain ℂ 2 0) (L : Chain ℂ 2 2)
    (h : L.member 2 = span ℂ {Pi.single (0, 0) 1, Pi.single (1, 0) 1}) :
    InCapCorrespondence 0 M L := by
  refine ⟨fun k hk => ?_, fun k hk hk' => ?_⟩
  · obtain rfl : k = 0 := Nat.le_zero.1 hk
    rw [member_zero, member_zero]
  · obtain rfl : k = 0 := Nat.le_zero.1 hk'
    rw [member_zero, comap_shift_bot_two, h]

/-- The two chains differ only in their lines, so they form a point of the crossing. -/
theorem exists_inCrossingLocus_ne :
    ∃ L L' : Chain ℂ 2 2, L ≠ L' ∧ InCrossingLocus 0 L L' := by
  obtain ⟨L, L', h, h', hne, -, -⟩ := exists_kernel_chains
  refine ⟨L, L', hne, fun k hk hk' => ?_⟩
  simp only [Fin.val_zero, zero_add] at hk'
  obtain rfl | rfl : k = 0 ∨ k = 2 := by omega
  · rw [member_zero, member_zero]
  · rw [show L.member 2 = _ from h, show L'.member 2 = _ from h']
    simp [member_zero]

/-- Chains with different planes are not in the locus of the crossing. -/
theorem exists_not_inCrossingLocus : ∃ L L' : Chain ℂ 2 2, ¬ InCrossingLocus 0 L L' := by
  obtain ⟨L, hL⟩ := exists_not_inCapLocus
  obtain ⟨L', -, hL', -⟩ := exists_kernel_chains
  refine ⟨L, L', fun h => hL ?_⟩
  show L.member 2 = (L.member 0).comap (shift ℂ 2)
  rw [h 2 le_rfl (by simp), show L'.member 2 = _ from hL', Fin.val_zero, member_zero, member_zero]

/-! ### The locus and the map `q` of the source -/

/-- The locus is also where `z` sends the member above into the member below. -/
theorem inCapLocus_iff_map_le (hN : n + 2 ≤ N) (i : Fin (n + 1)) (L : Chain A N (n + 2)) :
    L.InCapLocus i ↔ (L.member (i + 2)).map (shift A N) ≤ L.member i :=
  (map_shift_member_le_iff L (Nat.le_of_lt_succ i.2) hN).symm

/-- The source's description inside the product: `M k = L k` up to `i` and `M k = z L (k+2)` from
`i` on, for `L` in the locus. -/
theorem inCapCorrespondence_iff (hN : n + 2 ≤ N) (i : Fin (n + 1)) (M : Chain A N n)
    (L : Chain A N (n + 2)) :
    InCapCorrespondence i M L ↔ L.InCapLocus i ∧ (∀ k ≤ (i : ℕ), M.member k = L.member k) ∧
      ∀ k, (i : ℕ) ≤ k → k ≤ n → M.member k = (L.member (k + 2)).map (shift A N) := by
  have hi := Nat.le_of_lt_succ i.2
  constructor
  · intro h
    exact ⟨CapRel.mem h hi, (eq_dropPair_iff L hi hN (CapRel.mem h hi) M).1
      ((CapRel.iff_eq_dropPair hi hN (CapRel.mem h hi)).1 h)⟩
  · rintro ⟨hL, h⟩
    exact (CapRel.iff_eq_dropPair hi hN hL).2 ((eq_dropPair_iff L hi hN hL M).2 h)

/-- On the locus `q` is a map. -/
theorem inCapLocus_iff_existsUnique (hN : n + 2 ≤ N) (i : Fin (n + 1)) (L : Chain A N (n + 2)) :
    L.InCapLocus i ↔ ∃! M : Chain A N n, InCapCorrespondence i M L := by
  have hi := Nat.le_of_lt_succ i.2
  refine ⟨fun h => ?_, fun ⟨M, hM, _⟩ => CapRel.mem hM hi⟩
  obtain ⟨M, hM⟩ := CapRel.exists_left hi hN h
  exact ⟨M, hM, fun M' hM' => CapRel.left_unique hM' hM hN⟩

/-- Each fibre of `q` consists of the possible members between `M i` and its preimage. -/
theorem existsUnique_over (hN : n + 2 ≤ N) (i : Fin (n + 1)) (M : Chain A N n)
    (Q : Chain A N (i + 1)) (hQ : Q.truncate = M.take (Nat.le_of_lt_succ i.2)) :
    ∃! L : Chain A N (n + 2),
      InCapCorrespondence i M L ∧ L.member (i + 1) = Q.member (i + 1) := by
  have hi := Nat.le_of_lt_succ i.2
  have he := member_eq_of_truncate_eq M Q hi hQ (le_refl (i : ℕ))
  obtain ⟨L, hL, h1⟩ := CapRel.exists_right M hi hN (Q.isMemberOfIndex_member le_rfl)
    (he ▸ Q.member_mono (Nat.le_succ _)) (he ▸ Q.map_shift_member (Nat.lt_succ_self _))
  exact ⟨L, ⟨hL, h1⟩, fun L' h => CapRel.right_unique h.1 hL (h.2.trans h1.symm)⟩

/-- The crossing is symmetric and contains the diagonal. -/
theorem inCrossingLocus_refl_symm (i : Fin (n + 1)) (L L' : Chain A N (n + 2)) :
    InCrossingLocus i L L ∧ (InCrossingLocus i L L' → InCrossingLocus i L' L) :=
  ⟨CrossRel.refl _ _, CrossRel.symm⟩

/-- Over `ℂ` the crossing consists of the diagonal and the fibre square of the cap. -/
theorem inCrossingLocus_iff (hN : n + 2 ≤ N) (i : Fin (n + 1)) (L L' : Chain ℂ N (n + 2)) :
    InCrossingLocus i L L' ↔
      L = L' ∨ ∃ M, InCapCorrespondence i M L ∧ InCapCorrespondence i M L' := by
  have hi := Nat.le_of_lt_succ i.2
  constructor
  · intro h
    rcases eq_or_mem_of_agree hi hN h with e | ⟨hL, hL'⟩
    · exact Or.inl e
    · exact Or.inr ⟨_, (CapRel.iff_eq_dropPair hi hN hL).2 rfl,
        (CapRel.iff_eq_dropPair hi hN hL').2 ((agree_iff_dropPair_eq hi hN hL hL').1 h)⟩
  · rintro (rfl | ⟨M, h, h'⟩)
    · exact CrossRel.refl _ _
    · refine (agree_iff_dropPair_eq hi hN (CapRel.mem h hi) (CapRel.mem h' hi)).2 ?_
      rw [← (CapRel.iff_eq_dropPair hi hN _).1 h, ← (CapRel.iff_eq_dropPair hi hN _).1 h']

/-- The scalings of the torus keep the locus and commute with `q`. -/
theorem inCapCorrespondence_scale {u : Fin 2 × Fin N → Aˣ} {c : Aˣ} (hu : IsShiftCompatible u c)
    (i : Fin (n + 1)) {M : Chain A N n} {L : Chain A N (n + 2)} (h : InCapCorrespondence i M L) :
    InCapCorrespondence i (M.scale hu) (L.scale hu) :=
  ⟨fun k hk => by rw [member_scale, member_scale, h.1 k hk],
    fun k hk hk' => by rw [member_scale, member_scale, h.2 k hk hk', map_scaleEquiv_comap_shift hu]⟩

/-! ### The schemes -/

variable {Y Y' X X' : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} {p' : Y' ⟶ Spec (.of ℂ)}

/-- The correspondence exists: it is smooth of dimension `n + 1`, `q` is smooth with fibres of
dimension one, and it is a closed subscheme of the product. -/
theorem exists_isCapCorrespondence (hN : n + 2 ≤ N) (P : PointsModel N n p)
    (P' : PointsModel N (n + 2) p') (i : Fin (n + 1)) :
    ∃ (X : Scheme.{0}) (ι : X ⟶ Y') (q : X ⟶ Y) (h : q ≫ p = ι ≫ p'),
      IsCapCorrespondence P P' i ι q ∧ SmoothOfRelativeDimension 1 q ∧
        SmoothOfRelativeDimension (n + 1) (ι ≫ p') ∧
        IsClosedImmersion (pullback.lift (f := p) (g := p') q ι h) := by
  have hi := Nat.le_of_lt_succ i.2
  obtain ⟨Yj, pj, ⟨Pj⟩, -⟩ := VarietySanity.exists_pointsModel (N := N) (n := i) (by omega)
  obtain ⟨Yj₁, pj₁, ⟨Pj₁⟩, -⟩ :=
    VarietySanity.exists_pointsModel (N := N) (n := i + 1) (by omega)
  obtain ⟨t, htp, ht⟩ := exists_take_hom hi P Pj
  obtain ⟨π, hπp, hπ⟩ := exists_hom_of_chainMap Pj₁ Pj (fun _ _ _ L => L.truncate)
    fun _ _ _ _ _ _ _ _ => rfl
  obtain ⟨X, ι, q, r, hι, hq, -, hsq, hsx, hpts⟩ := exists_capScheme hi hN P P' Pj Pj₁ htp ht hπp
    fun A _ _ g g' e => hπ A g' g e
  refine ⟨X, ι, q, hq, ⟨hι, hq, fun A _ _ g₀ g => ⟨?_, fun hrel => ?_⟩⟩, hsq, hsx,
    isClosedImmersion_capGraph (by omega) P ι q hq⟩
  · rintro ⟨h, h₀, h₁⟩
    have hL := (hpts A g).1.1 ⟨h, h₁.symm⟩
    exact (CapRel.iff_eq_dropPair hi hN hL).2 ((hpts A g).2 h h₁.symm hL g₀ h₀.symm)
  · have hL := CapRel.mem hrel hi
    obtain ⟨h, e⟩ := (hpts A g).1.2 hL
    let g₁ : complexAlgebraPoints p A := ⟨h ≫ q, by
      rw [Category.assoc, hq, ← Category.assoc, ← e, g.2]⟩
    have h₁ : g₁ = g₀ := (P.pointsEquiv A).injective (((hpts A g).2 h e hL g₁ rfl).trans
      ((CapRel.iff_eq_dropPair hi hN hL).1 hrel).symm)
    exact ⟨h, congrArg Subtype.val h₁, e.symm⟩

/-- On points, the inclusion has the locus as its image. -/
theorem exists_lift_iff (hN : n + 2 ≤ N) {P : PointsModel N n p} {P' : PointsModel N (n + 2) p'}
    {i : Fin (n + 1)} {ι : X ⟶ Y'} {q : X ⟶ Y} (hX : IsCapCorrespondence P P' i ι q) (A : Type)
    [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p' A) :
    (∃ h : Spec (.of A) ⟶ X, h ≫ ι = g.1) ↔ (P'.pointsEquiv A g).InCapLocus i := by
  have hi := Nat.le_of_lt_succ i.2
  constructor
  · rintro ⟨h, e⟩
    exact CapRel.mem ((hX.2.2 A ⟨h ≫ q, by
      rw [Category.assoc, hX.2.1, ← Category.assoc, e, g.2]⟩ g).1 ⟨h, rfl, e⟩) hi
  · intro hL
    obtain ⟨M, hM⟩ := CapRel.exists_left hi hN hL
    obtain ⟨h, -, e⟩ := (hX.2.2 A ((P.pointsEquiv A).symm M) g).2 (by
      rw [Equiv.apply_symm_apply]; exact hM)
    exact ⟨h, e⟩

/-- The correspondence is unique up to one isomorphism. -/
theorem exists_iso_of_isCapCorrespondence (hN : n + 2 ≤ N) {P : PointsModel N n p}
    {P' : PointsModel N (n + 2) p'} {i : Fin (n + 1)} {ι : X ⟶ Y'} {q : X ⟶ Y} {ι' : X' ⟶ Y'}
    {q' : X' ⟶ Y} (hX : IsCapCorrespondence P P' i ι q) (hX' : IsCapCorrespondence P P' i ι' q') :
    ∃ e : X ≅ X', e.hom ≫ ι' = ι ∧ e.hom ≫ q' = q := by
  have := hX.1
  have := hX'.1
  obtain ⟨a, ha⟩ := exists_lift_of_points (w := ι ≫ p') ι' ι rfl fun A _ _ h => by
    obtain ⟨g, hg⟩ := exists_point_comp ι rfl h
    obtain ⟨k, hk⟩ := (exists_lift_iff hN hX' A g).2 ((exists_lift_iff hN hX A g).1 ⟨h.1, hg.symm⟩)
    exact ⟨k, hg.symm.trans hk.symm⟩
  obtain ⟨b, hb⟩ := exists_lift_of_points (w := ι' ≫ p') ι ι' rfl fun A _ _ h => by
    obtain ⟨g, hg⟩ := exists_point_comp ι' rfl h
    obtain ⟨k, hk⟩ := (exists_lift_iff hN hX A g).2 ((exists_lift_iff hN hX' A g).1 ⟨h.1, hg.symm⟩)
    exact ⟨k, hg.symm.trans hk.symm⟩
  refine ⟨⟨a, b, (cancel_mono ι).1 (by rw [Category.assoc, hb, ha, Category.id_comp]),
    (cancel_mono ι').1 (by rw [Category.assoc, ha, hb, Category.id_comp])⟩, ha, ?_⟩
  refine eq_of_forall_complexAlgebraPoints (p := ι ≫ p') fun A _ _ h => ?_
  have hq : q ≫ p = ι ≫ p' := hX.2.1
  have hq' : (a ≫ q') ≫ p = ι ≫ p' := by rw [Category.assoc, hX'.2.1, ← Category.assoc, ha]
  obtain ⟨g, hg⟩ := exists_point_comp ι rfl h
  obtain ⟨g₀, h₀⟩ := exists_point_comp q hq h
  obtain ⟨g₁, h₁⟩ := exists_point_comp (a ≫ q') hq' h
  rw [← h₀, ← h₁]
  refine congrArg Subtype.val ((P.pointsEquiv A).injective ?_)
  exact CapRel.left_unique ((hX'.2.2 A g₁ g).1 ⟨h.1 ≫ a, by rw [h₁, Category.assoc], by
    rw [Category.assoc, ha, hg]⟩) ((hX.2.2 A g₀ g).1 ⟨h.1, h₀.symm, hg.symm⟩) hN

/-- The subscheme of a crossing exists. -/
theorem exists_isCrossingSubscheme (P : PointsModel N (n + 2) p) (i : Fin (n + 1)) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ pullback p p), IsCrossingSubscheme P i ι := by
  obtain ⟨Z, ι, hι, hpts⟩ := exists_agreeScheme P {k | (k : ℕ) ≠ i + 1}
  have hiff (A : Type) [CommRing A] [Algebra ℂ A] (g g' : complexAlgebraPoints p A) :
      InCrossingLocus i (P.pointsEquiv A g) (P.pointsEquiv A g') ↔
        ∀ k ∈ {k : Fin (n + 2 + 1) | (k : ℕ) ≠ i + 1},
          (P.pointsEquiv A g).space k = (P.pointsEquiv A g').space k := by
    refine ⟨fun h k hk => ?_, fun h k hk hk' => ?_⟩
    · simpa only [member_eq_space _ k.2] using h k (Nat.le_of_lt_succ k.2) hk
    · simpa only [member_eq_space _ (Nat.lt_succ_of_le hk)] using
        h ⟨k, Nat.lt_succ_of_le hk⟩ hk'
  refine ⟨Z, ι, hι, fun A _ _ g g' => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨h, e₁, e₂⟩
    exact (hiff A g g').2 ((hpts A ⟨h ≫ ι, by
      rw [← Category.assoc, Category.assoc h, e₁, g.2]⟩ g g'
      (e₁.symm.trans (Category.assoc _ _ _).symm) (e₂.symm.trans (Category.assoc _ _ _).symm)).1
      ⟨h, rfl⟩)
  · obtain ⟨k, hk⟩ := (hpts A ⟨pullback.lift g.1 g'.1 (g.2.trans g'.2.symm), by
      rw [pullback.lift_fst_assoc, g.2]⟩ g g' (pullback.lift_fst _ _ _).symm
      (pullback.lift_snd _ _ _).symm).2 ((hiff A g g').1 h)
    refine ⟨k, ?_, ?_⟩
    · rw [← Category.assoc, ← hk, pullback.lift_fst]
    · rw [← Category.assoc, ← hk, pullback.lift_snd]

/-- The subscheme of a crossing is unique up to one isomorphism. -/
theorem exists_iso_of_isCrossingSubscheme {Z Z' : Scheme.{0}} {P : PointsModel N (n + 2) p}
    {i : Fin (n + 1)} {ι : Z ⟶ pullback p p} {ι' : Z' ⟶ pullback p p}
    (hZ : IsCrossingSubscheme P i ι) (hZ' : IsCrossingSubscheme P i ι') :
    ∃ e : Z ≅ Z', e.hom ≫ ι' = ι := by
  have := hZ.1
  have := hZ'.1
  have key {W W' : Scheme.{0}} {f : W ⟶ pullback p p} {f' : W' ⟶ pullback p p} [Mono f']
      (hW : IsCrossingSubscheme P i f) (hW' : IsCrossingSubscheme P i f') :
      ∃ a : W ⟶ W', a ≫ f' = f := by
    refine exists_lift_of_points (w := f ≫ pullback.fst p p ≫ p) f' f rfl fun A _ _ h => ?_
    obtain ⟨g, hg⟩ := exists_point_comp (f ≫ pullback.fst p p) (Category.assoc _ _ _) h
    obtain ⟨g', hg'⟩ := exists_point_comp (f ≫ pullback.snd p p) (by
      rw [Category.assoc, ← pullback.condition]) h
    obtain ⟨k, k₁, k₂⟩ := (hW'.2 A g g').2 ((hW.2 A g g').1 ⟨h.1, hg.symm, hg'.symm⟩)
    refine ⟨k, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, ← hg, Category.assoc, k₁]
    · rw [Category.assoc, ← hg', Category.assoc, k₂]
  obtain ⟨a, ha⟩ := key hZ hZ'
  obtain ⟨b, hb⟩ := key hZ' hZ
  exact ⟨⟨a, b, (cancel_mono ι).1 (by rw [Category.assoc, hb, ha, Category.id_comp]),
    (cancel_mono ι').1 (by rw [Category.assoc, ha, hb, Category.id_comp])⟩, ha⟩

/-- For two points the correspondence of the only cap has points and is not all of `Y_2`. -/
theorem exists_capCorrespondence_two :
    ∃ (Y Y' X : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)) (p' : Y' ⟶ Spec (.of ℂ))
      (P : PointsModel 2 0 p) (P' : PointsModel 2 2 p') (ι : X ⟶ Y') (q : X ⟶ Y),
      IsCapCorrespondence P P' 0 ι q ∧ Nonempty X ∧ ¬ IsIso ι := by
  obtain ⟨Y, p, ⟨P⟩, -⟩ := VarietySanity.exists_pointsModel (N := 2) (n := 0) (by omega)
  obtain ⟨Y', p', ⟨P'⟩, -⟩ := VarietySanity.exists_pointsModel (N := 2) (n := 2) le_rfl
  obtain ⟨X, ι, q, -, hX, -⟩ := exists_isCapCorrespondence (n := 0) le_rfl P P' 0
  refine ⟨Y, Y', X, p, p', P, P', ι, q, hX, ?_, fun hiso => ?_⟩
  · obtain ⟨L, -, hL, -⟩ := exists_kernel_chains
    obtain ⟨h, -⟩ := (exists_lift_iff le_rfl hX ℂ ((P'.pointsEquiv ℂ).symm L)).2 (by
      rw [Equiv.apply_symm_apply]; exact hL)
    exact ⟨h (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)⟩
  · obtain ⟨L, hL⟩ := exists_not_inCapLocus
    have := (exists_lift_iff le_rfl hX ℂ ((P'.pointsEquiv ℂ).symm L)).1
      ⟨_ ≫ inv ι, by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
    rw [Equiv.apply_symm_apply] at this
    exact hL this

end CautisKamnitzer.LociSanity

end
