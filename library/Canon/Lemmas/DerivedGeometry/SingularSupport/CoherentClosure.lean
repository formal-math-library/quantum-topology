import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells.Homology
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeSupport

/-!
# Coherent modules are closed under retracts, shifts and cones

Finite generation of homology passes along maps that are surjective on homology, hence to retracts
and shifts; over an algebra with Noetherian homology of degree zero it passes to cones.  With the
bounds on the support this makes coherent modules with prescribed singular support a thick
subcategory.

## Main results

* `DerivedGeometry.DGModule.IsCoherent.of_retract`: retracts, of any degree.
* `DerivedGeometry.SemifreeModule.isCoherent_shift`, `DerivedGeometry.SemifreeModule.isCoherent_cone`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

namespace DGModule

variable {M P : DGModule R.obj} {d : ℤ}

/-- A cycle of the complex of maps sends cycles to cycles. -/
theorem apply_mem_cycles (f : homCycles M P d) {m : ℤ} {x : M.carrier} (hx : x ∈ M.cycles m) :
    f.1 x ∈ P.cycles (m + d) := by
  refine ⟨f.2.1.1 hx.1, ?_⟩
  have h := DFunLike.congr_fun (show homD M P d f.1 = 0 from f.2.2) x
  rwa [homD_apply, show M.d x = 0 from hx.2, map_zero, smul_zero, sub_zero] at h

/-- A cycle of the complex of maps sends boundaries to boundaries. -/
theorem apply_mem_boundaries (f : homCycles M P d) {m : ℤ} {x : M.carrier}
    (hx : x ∈ M.boundaries m) : f.1 x ∈ P.boundaries (m + d) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨(d.negOnePow : ℤ) • f.1 y, zsmul_mem ?_ _, ?_⟩
  · rw [show m + d + 1 = m + 1 + d by ring]
    exact f.2.1.1 hy
  · have h := DFunLike.congr_fun (show homD M P d f.1 = 0 from f.2.2) y
    rw [homD_apply, AddMonoidHom.zero_apply, sub_eq_zero] at h
    rw [map_zsmul, h, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

variable {b : ℤ}

/-- A cycle is a boundary away from the image of its image under the section. -/
theorem sub_apply_apply_mem_boundaries (hab : d + b = 0) (i : homCycles P M d)
    (r : homCycles M P b) (h : homComp hab (homClass r) (homClass i) = homId P) {n : ℤ}
    {y : P.carrier} (hy : y ∈ P.cycles n) : r.1 (i.1 y) - y ∈ P.boundaries n := by
  rw [homComp_homClass, homId, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf] at h
  obtain ⟨g, hg, hgd⟩ := AddSubgroup.mem_map.1 h
  refine ⟨g y, by simpa [add_assoc] using hg.1 hy.1, ?_⟩
  have e := DFunLike.congr_fun hgd y
  rw [homD_apply, show P.d y = 0 from hy.2, map_zero, smul_zero, sub_zero] at e
  exact e

/-- Vanishing of homology passes to a retract. -/
theorem HomologyVanishes.of_retract (hab : d + b = 0) (i : homCycles P M d) (r : homCycles M P b)
    (h : homComp hab (homClass r) (homClass i) = homId P) {n : ℤ}
    (hM : M.HomologyVanishes (n + d)) : P.HomologyVanishes n := fun y hy => by
  rw [← sub_sub_cancel (r.1 (i.1 y)) y]
  refine sub_mem ?_ (sub_apply_apply_mem_boundaries hab i r h hy)
  simpa [add_assoc, hab] using apply_mem_boundaries r (hM (apply_mem_cycles i hy))

/-- Finite generation of homology passes to a retract. -/
theorem HasFiniteHomology.of_retract (hab : d + b = 0) (i : homCycles P M d)
    (r : homCycles M P b) (h : homComp hab (homClass r) (homClass i) = homId P) {n : ℤ}
    (hM : M.HasFiniteHomology (n + d)) : P.HasFiniteHomology n := by
  classical
  obtain ⟨s, hs, hgen⟩ := hM
  refine ⟨s.image r.1, fun z hz => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    simpa [add_assoc, hab] using apply_mem_cycles r (hs hx)
  · have hle : M.zeroSpan s ⊔ M.boundaries (n + d) ≤
        (P.zeroSpan (s.image r.1) ⊔ P.boundaries n).comap r.1 := by
      refine sup_le ((AddSubgroup.closure_le _).2 ?_) fun x hx => ?_
      · rintro _ ⟨c, hc, hc', x, hx, rfl⟩
        refine AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
          ⟨c, hc, hc', r.1 x, Finset.mem_image_of_mem _ hx, ?_⟩)
        rw [r.2.1.2 hc, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      · exact AddSubgroup.mem_sup_right
          (by simpa [add_assoc, hab] using apply_mem_boundaries r hx)
    rw [← sub_sub_cancel (r.1 (i.1 y)) y]
    exact sub_mem (hle (hgen (apply_mem_cycles i hy)))
      (AddSubgroup.mem_sup_right (sub_apply_apply_mem_boundaries hab i r h hy))

/-- A retract, of any degree, of a coherent module is coherent. -/
theorem IsCoherent.of_retract (hM : M.IsCoherent) (hab : d + b = 0) (i : homCycles P M d)
    (r : homCycles M P b) (h : homComp hab (homClass r) (homClass i) = homId P) :
    P.IsCoherent := by
  obtain ⟨⟨p, q, hpq⟩, hfin⟩ := hM
  exact ⟨⟨p - d, q - d, fun n hn => (hpq _ (by omega)).of_retract hab i r h⟩,
    fun n => (hfin _).of_retract hab i r h⟩

end DGModule

namespace SemifreeModule

open DGModule

variable {M N : SemifreeModule R.obj}

/-- A shift of a coherent module is coherent. -/
theorem isCoherent_shift (hM : M.toDGModule.IsCoherent) (n : ℤ) :
    (M.shift n).toDGModule.IsCoherent := by
  obtain ⟨i, r, hri, -⟩ := exists_shiftCycles M n
  exact hM.of_retract (neg_add_cancel n) i r
    ((homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext (AddMonoidHom.ext hri))))

variable (f : M.toDGModule ⟶ N.toDGModule)

/-- The target in a cone, on underlying groups. -/
noncomputable def coneInl : N.toDGModule.carrier →+ (cone f).toDGModule.carrier :=
  Finsupp.mapDomain.addMonoidHom (M := R.obj.carrier) (Sum.inl : N.basis → N.basis ⊕ M.basis)

/-- The shifted source in a cone, on underlying groups. -/
noncomputable def coneInr : M.toDGModule.carrier →+ (cone f).toDGModule.carrier :=
  coneShift (N := N)

/-- The part of an element of a cone in the target. -/
noncomputable def coneFst : (cone f).toDGModule.carrier →+ N.toDGModule.carrier :=
  (AddMonoidHom.fst _ _).comp (Finsupp.sumFinsuppAddEquivProdFinsupp
    (α := N.basis) (β := M.basis) (M := R.obj.carrier)).toAddMonoidHom

/-- The part of an element of a cone in the shifted source. -/
noncomputable def coneSnd : (cone f).toDGModule.carrier →+ M.toDGModule.carrier :=
  (Finsupp.mapRange.addMonoidHom (Twist.twist R.obj)).comp ((AddMonoidHom.snd _ _).comp
    (Finsupp.sumFinsuppAddEquivProdFinsupp
      (α := N.basis) (β := M.basis) (M := R.obj.carrier)).toAddMonoidHom)

/-- The two parts of an element of a cone with given parts. -/
theorem coneFst_coneSnd (a : N.toDGModule.carrier) (b : M.toDGModule.carrier) :
    coneFst f (coneInl f a + coneInr f b) = a ∧ coneSnd f (coneInl f a + coneInr f b) = b := by
  have h : ∀ (a : N.basis →₀ R.obj.carrier) (b : M.basis →₀ R.obj.carrier)
      (y : N.basis ⊕ M.basis →₀ R.obj.carrier),
      y = Finsupp.mapDomain Sum.inl a + coneShift (N := N) b →
        (∀ j, y (Sum.inl j) = a j) ∧ ∀ i, Twist.twist R.obj (y (Sum.inr i)) = b i := by
    rintro a b y rfl
    exact ⟨fun j => by simp [coneShift, Finsupp.mapDomain_apply Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range],
      fun i => by simp [coneShift, Finsupp.mapDomain_apply Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range, Twist.twist_eq_twistPow,
        Twist.twistPow_twistPow_self]⟩
  exact ⟨Finsupp.ext (h a b _ rfl).1, Finsupp.ext (h a b _ rfl).2⟩

/-- An element of a cone is the sum of its two parts. -/
theorem coneInl_add_coneInr (x : (cone f).toDGModule.carrier) :
    coneInl f (coneFst f x) + coneInr f (coneSnd f x) = x := by
  have h : ∀ y : N.basis ⊕ M.basis →₀ R.obj.carrier,
      Finsupp.mapDomain Sum.inl (Finsupp.sumFinsuppAddEquivProdFinsupp y).1 +
        coneShift (N := N)
          ((Finsupp.sumFinsuppAddEquivProdFinsupp y).2.mapRange (Twist.twist R.obj)
            (map_zero _)) = y := fun y => by
    ext p
    rcases p with j | i
    · simp [coneShift, Finsupp.mapDomain_apply Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range]
    · simp [coneShift, Finsupp.mapDomain_apply Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range, Twist.twist_eq_twistPow, Twist.twistPow_twistPow_self]
  exact h x

theorem coneInl_mem {n : ℤ} {a : N.toDGModule.carrier} (ha : a ∈ N.toDGModule.deg n) :
    coneInl f a ∈ (cone f).toDGModule.deg n := by
  have h : ∀ (c : N.basis →₀ R.obj.carrier), (∀ j, c j ∈ R.obj.deg (n - N.degree j)) →
      ∀ p : N.basis ⊕ M.basis, Finsupp.mapDomain Sum.inl c p ∈
        R.obj.deg (n - Sum.elim N.degree (fun i => M.degree i + 1) p) := by
    rintro c hc (j | i)
    · rw [Finsupp.mapDomain_apply Sum.inl_injective]
      exact hc j
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      exact zero_mem _
  exact h a ha

theorem coneInr_mem {n : ℤ} {b : M.toDGModule.carrier} (hb : b ∈ M.toDGModule.deg (n - 1)) :
    coneInr f b ∈ (cone f).toDGModule.deg n := by
  have h : ∀ (c : M.basis →₀ R.obj.carrier), (∀ i, c i ∈ R.obj.deg (n - 1 - M.degree i)) →
      ∀ p : N.basis ⊕ M.basis, coneShift (N := N) c p ∈
        R.obj.deg (n - Sum.elim N.degree (fun i => M.degree i + 1) p) := by
    rintro c hc (j | i)
    · simp [coneShift, Finsupp.mapDomain_of_notMem_range]
    · rw [Sum.elim_inr, show n - (M.degree i + 1) = n - 1 - M.degree i by ring]
      simpa [coneShift, Finsupp.mapDomain_apply Sum.inr_injective] using Twist.twist_mem (hc i)
  exact h b hb

theorem coneFst_mem {n : ℤ} {x : (cone f).toDGModule.carrier}
    (hx : x ∈ (cone f).toDGModule.deg n) : coneFst f x ∈ N.toDGModule.deg n := fun j =>
  hx (Sum.inl j : N.basis ⊕ M.basis)

theorem coneSnd_mem {n : ℤ} {x : (cone f).toDGModule.carrier}
    (hx : x ∈ (cone f).toDGModule.deg n) : coneSnd f x ∈ M.toDGModule.deg (n - 1) := by
  have h : ∀ c : N.basis ⊕ M.basis →₀ R.obj.carrier,
      (∀ p, c p ∈ R.obj.deg (n - Sum.elim N.degree (fun i => M.degree i + 1) p)) →
      ∀ i, Twist.twist R.obj (c (Sum.inr i)) ∈ R.obj.deg (n - 1 - M.degree i) := fun c hc i => by
    rw [show n - 1 - M.degree i = n - (M.degree i + 1) by ring]
    exact Twist.twist_mem (hc (Sum.inr i))
  exact h x hx

theorem coneInl_smul (c : R.obj.carrier) (a : N.toDGModule.carrier) :
    coneInl f (c • a) = c • coneInl f a :=
  Finsupp.mapDomain_smul c (a : N.basis →₀ R.obj.carrier)

theorem coneSnd_smul {c : R.obj.carrier} (hc : c ∈ R.obj.deg 0)
    (x : (cone f).toDGModule.carrier) : coneSnd f (c • x) = c • coneSnd f x := by
  have h : ∀ (y : N.basis ⊕ M.basis →₀ R.obj.carrier) (i : M.basis),
      Twist.twist R.obj ((c • y) (Sum.inr i)) = c * Twist.twist R.obj (y (Sum.inr i)) :=
    fun y i => by simp [Twist.twist_mul, Twist.twist_apply hc]
  exact Finsupp.ext (h x)

theorem d_coneInl (a : N.toDGModule.carrier) :
    (cone f).toDGModule.d (coneInl f a) = coneInl f (N.toDGModule.d a) :=
  extendD_mapDomain (A := R.obj) (Sum.inl : N.basis → N.basis ⊕ M.basis) N.differential
    (coneDifferential f) (fun _ => rfl) a

theorem d_coneInr (b : M.toDGModule.carrier) :
    (cone f).toDGModule.d (coneInr f b) =
      coneInl f (f.toLinearMap b) - coneInr f (M.toDGModule.d b) :=
  extendD_coneShift f b

/-- The two parts of a cycle of a cone. -/
theorem cone_cycle_parts {n : ℤ} {x : (cone f).toDGModule.carrier}
    (hx : x ∈ (cone f).toDGModule.cycles n) :
    N.toDGModule.d (coneFst f x) + f.toLinearMap (coneSnd f x) = 0 ∧
      coneSnd f x ∈ M.toDGModule.cycles (n - 1) := by
  have h : (cone f).toDGModule.d x = coneInl f 0 + coneInr f 0 := by
    rw [map_zero, map_zero, add_zero]
    exact hx.2
  rw [← coneInl_add_coneInr f x, map_add, d_coneInl, d_coneInr, ← add_sub_assoc, ← map_add,
    sub_eq_add_neg, ← map_neg] at h
  have h₁ := congrArg (coneFst f) h
  have h₂ := congrArg (coneSnd f) h
  rw [(coneFst_coneSnd f _ _).1, (coneFst_coneSnd f _ _).1] at h₁
  rw [(coneFst_coneSnd f _ _).2, (coneFst_coneSnd f _ _).2, neg_eq_zero] at h₂
  exact ⟨h₁, coneSnd_mem f hx.1, h₂⟩

/-- A boundary of the target is a boundary of the cone. -/
theorem coneInl_mem_boundaries {n : ℤ} {a : N.toDGModule.carrier}
    (ha : a ∈ N.toDGModule.boundaries n) : coneInl f a ∈ (cone f).toDGModule.boundaries n := by
  obtain ⟨y, hy, rfl⟩ := ha
  exact ⟨coneInl f y, coneInl_mem f hy, d_coneInl f y⟩

/-- The homology of a cone vanishes where that of both ends does. -/
theorem homologyVanishes_cone {n : ℤ} (hM : M.toDGModule.HomologyVanishes (n - 1))
    (hN : N.toDGModule.HomologyVanishes n) : (cone f).toDGModule.HomologyVanishes n := by
  intro x hx
  obtain ⟨ha, hb⟩ := cone_cycle_parts f hx
  obtain ⟨e, he, hed⟩ := hM hb
  have hac : coneFst f x + f.toLinearMap e ∈ N.toDGModule.cycles n := by
    refine ⟨add_mem (coneFst_mem f hx.1) (by simpa using f.map_mem he), ?_⟩
    show N.toDGModule.d _ = 0
    rw [map_add, ← f.map_d, hed, ha]
  have hxe : x = coneInl f (coneFst f x + f.toLinearMap e) -
      (cone f).toDGModule.d (coneInr f e) := by
    rw [d_coneInr, hed, map_add]
    nth_rw 1 [← coneInl_add_coneInr f x]
    abel
  rw [hxe]
  exact sub_mem (coneInl_mem_boundaries f (hN hac))
    ⟨_, coneInr_mem f (by rwa [show n + 1 - 1 = n - 1 + 1 by ring]), rfl⟩

/-- Over an algebra with Noetherian homology of degree zero, a cone of modules with finitely
generated homology has finitely generated homology. -/
theorem hasFiniteHomology_cone [IsNoetherianRing (CommDGAlgCat.zeroHomology R)] {n : ℤ}
    (hM : M.toDGModule.HasFiniteHomology (n - 1)) (hN : N.toDGModule.HasFiniteHomology n) :
    (cone f).toDGModule.HasFiniteHomology n := by
  classical
  obtain ⟨s, hs, hsgen⟩ := hM
  obtain ⟨s', hs', hsgen'⟩ := hN
  -- the cycles of the source that die in the target
  let K : AddSubgroup M.toDGModule.carrier :=
    M.toDGModule.cycles (n - 1) ⊓
      (N.toDGModule.boundaries (n - 1)).comap f.toLinearMap.toAddMonoidHom
  obtain ⟨t, ht, htgen⟩ := exists_finset_generators hs (K := K) inf_le_left
    (fun c hc hc' x hx => ⟨smul_mem_cycles hc hc' hx.1, by
      show f.toLinearMap (c • x) ∈ N.toDGModule.boundaries (n - 1)
      rw [map_smul]
      exact smul_mem_boundaries hc hc' hx.2⟩)
    (inf_le_left.trans hsgen)
  have hlift : ∀ b : t, ∃ a : N.toDGModule.carrier, a ∈ N.toDGModule.deg n ∧
      N.toDGModule.d a = f.toLinearMap b.1 := fun b => by
    obtain ⟨a, ha, had⟩ := (ht b.2).2
    exact ⟨a, by simpa using ha, had⟩
  choose a ha had using hlift
  let pre : t → (cone f).toDGModule.carrier := fun b => coneInl f (-a b) + coneInr f b.1
  have hpre : ∀ b, pre b ∈ (cone f).toDGModule.cycles n := fun b => by
    refine ⟨add_mem (coneInl_mem f (neg_mem (ha b))) (coneInr_mem f (ht b.2).1.1), ?_⟩
    show (cone f).toDGModule.d _ = 0
    rw [map_add, d_coneInl, d_coneInr, map_neg, had, show M.toDGModule.d b.1 = 0 from
      (ht b.2).1.2, map_zero, sub_zero, map_neg, neg_add_cancel]
  let T : Finset (cone f).toDGModule.carrier := s'.image (coneInl f) ∪ Finset.univ.image pre
  have hT : (T : Set (cone f).toDGModule.carrier) ⊆ (cone f).toDGModule.cycles n := fun z hz => by
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hz) with h | h <;>
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    · refine ⟨coneInl_mem f (hs' hx).1, ?_⟩
      show (cone f).toDGModule.d _ = 0
      rw [d_coneInl, show N.toDGModule.d x = 0 from (hs' hx).2, map_zero]
    · exact hpre x
  refine ⟨T, hT, ?_⟩
  let W : AddSubgroup (cone f).toDGModule.carrier :=
    (cone f).toDGModule.zeroSpan T ⊔ (cone f).toDGModule.boundaries n
  have hWc : W ≤ (cone f).toDGModule.cycles n :=
    sup_le (zeroSpan_le_cycles hT) ((cone f).toDGModule.boundaries_le_cycles n)
  have hinl : N.toDGModule.zeroSpan s' ⊔ N.toDGModule.boundaries n ≤ W.comap (coneInl f) := by
    refine sup_le ((AddSubgroup.closure_le _).2 ?_) fun y hy =>
      AddSubgroup.mem_sup_right (coneInl_mem_boundaries f hy)
    rintro _ ⟨c, hc, hc', x, hx, rfl⟩
    exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
      ⟨c, hc, hc', _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx),
        (coneInl_smul f c x).symm⟩)
  have hsnd : M.toDGModule.zeroSpan t ⊔ M.toDGModule.boundaries (n - 1) ≤ W.map (coneSnd f) := by
    refine sup_le ((AddSubgroup.closure_le _).2 ?_) ?_
    · rintro _ ⟨c, hc, hc', b, hb, rfl⟩
      refine ⟨c • pre ⟨b, hb⟩, AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
        ⟨c, hc, hc', _, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          rfl⟩), ?_⟩
      rw [coneSnd_smul f hc, (coneFst_coneSnd f _ _).2]
    · rintro _ ⟨e, he, rfl⟩
      refine ⟨-(cone f).toDGModule.d (coneInr f e), neg_mem (AddSubgroup.mem_sup_right
        ⟨_, coneInr_mem f (n := n + 1)
          (by rwa [show n + 1 - 1 = n - 1 + 1 by ring]), rfl⟩), ?_⟩
      rw [d_coneInr, neg_sub, sub_eq_add_neg, ← map_neg, add_comm, (coneFst_coneSnd f _ _).2]
  intro x hx
  obtain ⟨hd, hb⟩ := cone_cycle_parts f hx
  have hbK : coneSnd f x ∈ K := ⟨hb, -coneFst f x,
    neg_mem (by simpa using coneFst_mem f hx.1), by
      rw [map_neg]
      exact neg_eq_of_add_eq_zero_right hd⟩
  obtain ⟨w, hw, hwx⟩ := hsnd (htgen hbK)
  rw [← sub_add_cancel x w]
  refine add_mem ?_ hw
  have hz : coneSnd f (x - w) = 0 := by rw [map_sub, hwx, sub_self]
  have hxw : x - w ∈ (cone f).toDGModule.cycles n := sub_mem hx (hWc hw)
  have h0 := (cone_cycle_parts f hxw).1
  rw [hz, map_zero, add_zero] at h0
  rw [← coneInl_add_coneInr f (x - w), hz, map_zero, add_zero]
  exact hinl (hsgen' ⟨coneFst_mem f hxw.1, h0⟩)

/-- Over an algebra with Noetherian homology of degree zero, a cone of coherent modules is
coherent. -/
theorem isCoherent_cone [IsNoetherianRing (CommDGAlgCat.zeroHomology R)]
    (hM : M.toDGModule.IsCoherent) (hN : N.toDGModule.IsCoherent) :
    (cone f).toDGModule.IsCoherent := by
  obtain ⟨⟨a, b, hM'⟩, hMf⟩ := hM
  obtain ⟨⟨a', b', hN'⟩, hNf⟩ := hN
  exact ⟨⟨min (a + 1) a', max (b + 1) b', fun n hn =>
    homologyVanishes_cone f (hM' _ (by omega)) (hN' _ (by omega))⟩,
    fun n => hasFiniteHomology_cone f (hMf _) (hNf _)⟩

end SemifreeModule

end DerivedGeometry
