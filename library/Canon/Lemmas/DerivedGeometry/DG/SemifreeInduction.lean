import Canon.Lemmas.DerivedGeometry.DG.SemifreeMultilinear
import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# Multilinear maps built by induction on the rank

For a tuple of generators of semifree modules the differential of the value of a multilinear map
is prescribed by the values on tuples of smaller rank, and it is a cycle.  So a multilinear map
with a property at each tuple of generators exists as soon as a value with the property can be
chosen over every such cycle.

## Main definitions and results

* `DerivedGeometry.Gens.rank`: the sum of the ranks of a tuple of generators.
* `DerivedGeometry.prescribedBoundary`: the prescribed differential of a value.
* `DerivedGeometry.IsGradedMultilinear.slot_boundary_eq_zero`: it only depends on smaller ranks.
* `DerivedGeometry.IsGradedMultilinear.map_prescribedBoundary_eq_zero`: it is a cycle.
* `DerivedGeometry.exists_multilinearMap_of_step`: the map built by induction.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul DerivedGeometry.SemifreeModule

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B : CommDGAlgCat.{u} k} {φ : A.obj ⟶ B.obj} {p : ℕ}
  {M : Fin p → SemifreeModule A.obj} {S : Finset (Fin p)} {N : DGModule B.obj} {c s : ℤ}
  {f : (∀ a, ((M a).toDGModule).Homog) → N.carrier}

/-- The rank of a tuple of generators: the sum of their ranks. -/
def Gens.rank (i : Gens M S) : ℕ :=
  ∑ a : S, (M a.1).rank (i a)

/-- The alternating sum of the values with the differential applied to one generator of a
tuple. -/
noncomputable def prescribedBoundary (f : (∀ a, ((M a).toDGModule).Homog) → N.carrier)
    (i : Gens M S) : N.carrier :=
  ∑ a ∈ S, ((before S a fun b => (genTuple i b).degree).negOnePow : ℤ) •
    f (DGModule.slot (genTuple i) a (genTuple i a).boundary)

/-- A graded multilinear map sends a tuple with a zero member to zero. -/
lemma IsGradedMultilinear.slot_zero
    (hf : IsGradedMultilinear φ (fun a => (M a).toDGModule) S N c s f)
    {a : Fin p} (ha : a ∈ S) (x : ∀ b, ((M b).toDGModule).Homog) (n : ℤ) :
    f (DGModule.slot x a ⟨n, 0, zero_mem _⟩) = 0 := by
  let F : (M a).toDGModule.deg n →+ N.carrier :=
    AddMonoidHom.mk' (fun w => f (DGModule.slot x a ⟨n, w.1, w.2⟩))
      fun w w' => hf.map_add ha x w.1 w'.1 w.2 w'.2
  exact F.map_zero

/-- A graded multilinear map that vanishes on the tuples of generators of rank less than that of
`i` vanishes on `i` with the differential applied to one of the generators. -/
theorem IsGradedMultilinear.slot_boundary_eq_zero
    (hf : IsGradedMultilinear φ (fun a => (M a).toDGModule) S N c s f) (i : Gens M S)
    (h : ∀ j : Gens M S, Gens.rank j < Gens.rank i → f (genTuple j) = 0) {a : Fin p}
    (ha : a ∈ S) : f (DGModule.slot (genTuple i) a (genTuple i a).boundary) = 0 := by
  classical
  let x := genTuple i
  have hl : ∀ j : (M a).basis, SemifreeModule.coeffs (x a).boundary j ≠ 0 →
      (M a).rank j < (M a).rank (i ⟨a, ha⟩) := by
    intro j hj
    refine (M a).rank_lt _ _ fun e => hj ?_
    rw [show x a = (M a).gen (i ⟨a, ha⟩) from genTuple_of_mem i ha]
    exact (congrArg (fun z : (M a).basis →₀ A.obj.carrier => z j)
      ((M a).d_gen (i ⟨a, ha⟩))).trans e
  let n := (x a).boundary.degree
  let F : (M a).toDGModule.deg n →+ N.carrier :=
    AddMonoidHom.mk' (fun w => f (DGModule.slot x a ⟨n, w.1, w.2⟩))
      fun w w' => hf.map_add ha x w.1 w'.1 w.2 w'.2
  let l := SemifreeModule.coeffs (x a).boundary
  have hlm : ∀ j, l j ∈ A.obj.deg (n - (M a).degree j) := SemifreeModule.coeffs_mem _
  have hdec : (⟨(x a).boundary.val, (x a).boundary.mem⟩ : (M a).toDGModule.deg n) =
      ∑ j ∈ l.support,
        ⟨Finsupp.single j (l j), (M a).single_mem (hlm j) (sub_add_cancel _ _)⟩ := by
    refine Subtype.ext ?_
    rw [AddSubgroup.val_finsetSum]
    exact l.sum_single.symm
  change F ⟨(x a).boundary.val, (x a).boundary.mem⟩ = 0
  rw [hdec, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  let i' : Gens M S := Function.update i ⟨a, ha⟩ j
  have hrank : Gens.rank i' < Gens.rank i := by
    refine Finset.sum_lt_sum (fun b _ => ?_) ⟨⟨a, ha⟩, Finset.mem_univ _, ?_⟩
    · rcases eq_or_ne b ⟨a, ha⟩ with rfl | hb
      · simpa [i'] using (hl j (Finsupp.mem_support_iff.1 hj)).le
      · simp [i', hb]
    · simpa [i'] using hl j (Finsupp.mem_support_iff.1 hj)
  have hy : ∀ b, genTuple i' b = DGModule.slot x a ((M a).gen j) b := by
    intro b
    rcases eq_or_ne b a with rfl | hb
    · rw [genTuple_of_mem i' ha, DGModule.slot, Function.update_self]
      simp [i']
    · rw [DGModule.slot, Function.update_of_ne hb]
      by_cases hbS : b ∈ S
      · rw [genTuple_of_mem i' hbS, show x b = _ from genTuple_of_mem i hbS]
        simp [i', hb]
      · rw [genTuple_of_notMem i' hbS, show x b = _ from genTuple_of_notMem i hbS]
  have e : DGModule.slot (genTuple i') a ((genTuple i' a).smul (l j) (hlm j)) =
      DGModule.slot x a ⟨n, Finsupp.single j (l j),
        (M a).single_mem (hlm j) (sub_add_cancel _ _)⟩ := by
    rw [funext hy, DGModule.slot, DGModule.slot, DGModule.slot, Function.update_self,
      Function.update_idem]
    refine congrArg (Function.update x a) (DGModule.Homog.ext (sub_add_cancel _ _) ?_)
    change l j • Finsupp.single j (1 : A.obj.carrier) = Finsupp.single j (l j)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  change f _ = 0
  rw [← e, hf.map_smul ha _ _ (hlm j), h i' hrank, smul_zero, smul_zero]

/-- The prescribed differential only depends on the values of smaller rank. -/
theorem IsGradedMultilinear.prescribedBoundary_congr
    (hf : IsGradedMultilinear φ (fun a => (M a).toDGModule) S N c s f)
    {g : (∀ a, ((M a).toDGModule).Homog) → N.carrier}
    (hg : IsGradedMultilinear φ (fun a => (M a).toDGModule) S N c s g) (i : Gens M S)
    (h : ∀ j : Gens M S, Gens.rank j < Gens.rank i → f (genTuple j) = g (genTuple j)) :
    prescribedBoundary f i = prescribedBoundary g i :=
  Finset.sum_congr rfl fun a ha => by
    rw [sub_eq_zero.1 ((hf.sub hg).slot_boundary_eq_zero i
      (fun j hj => sub_eq_zero.2 (h j hj)) ha)]

/-- The prescribed differential has degree one less than the tuple. -/
theorem IsGradedMultilinear.prescribedBoundary_mem
    (hf : IsGradedMultilinear φ (fun a => (M a).toDGModule) S N 0 s f) (i : Gens M S) :
    prescribedBoundary f i ∈ N.deg (∑ a : S, (M a.1).degree (i a) - 1) := by
  classical
  refine sum_mem fun a ha => zsmul_mem ?_ _
  have h := hf.mem (DGModule.slot (genTuple i) a (genTuple i a).boundary)
  rw [show (fun b => (DGModule.slot (genTuple i) a (genTuple i a).boundary b).degree) = _ from
    DGModule.degree_slot _ a _, Koszul.sum_update _ ha, DGModule.Homog.boundary_degree,
    sum_degree_genTuple] at h
  convert h using 2
  ring

/-- For a derivation of the target over that of the algebra, if the values of smaller rank
commute with the differentials, the prescribed differential is a cycle. -/
theorem IsGradedMultilinear.map_prescribedBoundary_eq_zero
    (hf : IsGradedMultilinear φ (fun a => (M a).toDGModule) S N 0 0 f) (dN : N.carrier →+ N.carrier)
    (hmem : ∀ {n : ℤ} {v : N.carrier}, v ∈ N.deg n → dN v ∈ N.deg (n - 1))
    (hd : ∀ {m : ℤ} {b : B.obj.carrier} (v : N.carrier), b ∈ B.obj.deg m →
      dN (b • v) = B.obj.d b • v + (m.negOnePow : ℤ) • (b • dN v))
    (i : Gens M S)
    (h : ∀ j : Gens M S, Gens.rank j < Gens.rank i →
      dN (f (genTuple j)) = prescribedBoundary f j) :
    dN (prescribedBoundary f i) = 0 := by
  classical
  let x := genTuple i
  let y (a : Fin p) := DGModule.slot x a (x a).boundary
  let β (a : Fin p) : ℤ := before S a fun b => (x b).degree
  have hy : ∀ a ∈ S, dN (f (y a)) = ∑ b ∈ S,
      ((before S b fun l => (y a l).degree).negOnePow : ℤ) •
        f (DGModule.slot (y a) b (y a b).boundary) := fun a ha =>
    sub_eq_zero.1 ((hf.multilinearDefect dN hmem hd).slot_boundary_eq_zero i
      (fun j hj => sub_eq_zero.2 (h j hj)) ha)
  have hdd : ∀ (b : Fin p) (z : ((M b).toDGModule).Homog),
      z.boundary.boundary = ⟨z.degree - 1 - 1, 0, zero_mem _⟩ := fun b z =>
    DGModule.Homog.ext rfl ((M b).toDGModule.d_d z.val)
  unfold prescribedBoundary
  rw [map_sum]
  rw [Finset.sum_congr rfl fun a ha => (map_zsmul dN _ _).trans
    (congrArg (((β a).negOnePow : ℤ) • ·) (hy a ha))]
  simp only [Finset.smul_sum, sign_smul_smul]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun z _ => (z.2, z.1)) ?_ ?_ (fun z hz => ?_) (fun z _ => rfl)
  · rintro ⟨a, b⟩ hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hz
    rcases eq_or_ne a b with rfl | hab
    · have hz : DGModule.slot (y a) a (y a a).boundary =
          DGModule.slot x a ⟨(x a).degree - 1 - 1, 0, zero_mem _⟩ := by
        simp only [y, DGModule.slot, Function.update_self, Function.update_idem, hdd]
      rw [hz, hf.slot_zero ha, smul_zero, add_zero]
    · have hz : DGModule.slot (y a) b (y a b).boundary =
          DGModule.slot (y b) a (y b a).boundary := by
        simp only [y, DGModule.slot, Function.update_of_ne hab.symm, Function.update_of_ne hab]
        exact Function.update_comm hab _ _ _
      have hbef : ∀ a b : Fin p, a ∈ S → before S b (fun l => (y a l).degree) =
          β b + if a < b then -1 else 0 := fun a b ha => by
        simp only [y, DGModule.degree_slot, Koszul.before_update b _ ha,
          DGModule.Homog.boundary_degree, β]
        split_ifs <;> ring
      rw [hz, hbef a b ha, hbef b a hb, ← add_smul]
      refine smul_eq_zero_of_left ?_ _
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [if_pos hlt, if_neg hlt.asymm, negOnePow_congr_of_eq
          (m := β a + (β b + -1)) (n := β b + (β a + 0) + 1) (-1) (by ring),
          Int.negOnePow_succ, Units.val_neg, neg_add_cancel]
      · rw [if_neg hlt.asymm, if_pos hlt, negOnePow_congr_of_eq
          (m := β b + (β a + -1)) (n := β a + (β b + 0) + 1) (-1) (by ring),
          Int.negOnePow_succ, Units.val_neg, add_neg_cancel]
  · rintro ⟨a, b⟩ hz hne heq
    obtain rfl : b = a := (Prod.ext_iff.1 heq).1
    refine hne ?_
    have e : DGModule.slot (y b) b (y b b).boundary =
        DGModule.slot x b ⟨(x b).degree - 1 - 1, 0, zero_mem _⟩ := by
      simp only [y, DGModule.slot, Function.update_self, Function.update_idem, hdd]
    rw [e, hf.slot_zero (Finset.mem_product.1 hz).1, smul_zero]
  · exact Finset.mem_product.2 ⟨(Finset.mem_product.1 hz).2, (Finset.mem_product.1 hz).1⟩

/-- A multilinear map out of semifree modules with a property at every tuple of generators exists
if, at every tuple whose prescribed differential is a cycle and in whose smaller ranks the values
have the property, there is a value with the property over that cycle. -/
theorem exists_multilinearMap_of_step (φ : A.obj ⟶ B.obj) (S : Finset (Fin p))
    (N : DGModule B.obj) (Q : Gens M S → N.carrier → Prop)
    (step : ∀ f : (∀ a, ((M a).toDGModule).Homog) → N.carrier,
      IsGradedMultilinear φ (fun a => (M a).toDGModule) S N 0 0 f → ∀ i : Gens M S,
      (∀ j : Gens M S, Gens.rank j < Gens.rank i → Q j (f (genTuple j))) →
      N.d (prescribedBoundary f i) = 0 →
      ∃ v ∈ N.deg (∑ a : S, (M a.1).degree (i a)), Q i v ∧ N.d v = prescribedBoundary f i) :
    ∃ g : MultilinearMap φ (fun a => (M a).toDGModule) S N,
      ∀ i, Q i (g.toFun (genTuple i)) := by
  classical
  let W : Type u := {w : Gens M S → N.carrier // ∀ i, w i ∈ N.deg (∑ a : S, (M a.1).degree (i a))}
  let F (w : W) := (exists_isGradedMultilinear φ S N 0 w.1 (fun i => by simpa using w.2 i)).choose
  have hF : ∀ w : W, IsGradedMultilinear φ (fun a => (M a).toDGModule) S N 0 0 (F w) ∧
      ∀ i, F w (genTuple i) = w.1 i := fun w =>
    (exists_isGradedMultilinear φ S N 0 w.1 (fun i => by simpa using w.2 i)).choose_spec
  let Next (w : W) (i : Gens M S) (v : N.carrier) : Prop :=
    v ∈ N.deg (∑ a : S, (M a.1).degree (i a)) ∧ Q i v ∧ N.d v = prescribedBoundary (F w) i
  let next (r : ℕ) (w : W) : W := ⟨fun i =>
    if h : Gens.rank i = r ∧ ∃ v, Next w i v then h.2.choose else w.1 i, fun i => by
      change dite _ _ _ ∈ _
      split_ifs with h
      exacts [h.2.choose_spec.1, w.2 i]⟩
  let w : ℕ → W := Nat.rec ⟨fun _ => 0, fun _ => zero_mem _⟩ next
  let wl : W := ⟨fun i => (w (Gens.rank i + 1)).1 i, fun i => (w (Gens.rank i + 1)).2 i⟩
  have hstable : ∀ (i : Gens M S) (r : ℕ), Gens.rank i < r → (w r).1 i = wl.1 i := by
    intro i r hr
    induction r with
    | zero => exact absurd hr (Nat.not_lt_zero _)
    | succ r ih =>
      rcases eq_or_ne (Gens.rank i) r with e | e
      · exact congrArg (fun t => (w t).1 i) (congrArg (· + 1) e.symm)
      · exact (dif_neg fun h => e h.1).trans
          (ih (lt_of_le_of_ne (Nat.le_of_lt_succ hr) e))
  have key : ∀ i, Q i (wl.1 i) ∧ N.d (wl.1 i) = prescribedBoundary (F wl) i := by
    intro i
    induction hi : Gens.rank i using Nat.strong_induction_on generalizing i with
    | h r ih =>
      subst hi
      set r := Gens.rank i with hr
      have hlow : ∀ j : Gens M S, Gens.rank j < r →
          F (w r) (genTuple j) = F wl (genTuple j) := fun j hj =>
        ((hF _).2 j).trans ((hstable j r hj).trans ((hF _).2 j).symm)
      have hP : ∀ j : Gens M S, Gens.rank j ≤ r →
          prescribedBoundary (F (w r)) j = prescribedBoundary (F wl) j := fun j hj =>
        (hF _).1.prescribedBoundary_congr (hF _).1 j fun l hl => hlow l (hl.trans_le hj)
      have hex : ∃ v, Next (w r) i v := by
        obtain ⟨v, hv, hQ, hd⟩ := step (F (w r)) (hF _).1 i
          (fun j hj => by rw [hlow j hj, (hF _).2]; exact (ih _ hj j rfl).1)
          ((hF _).1.map_prescribedBoundary_eq_zero N.d N.d_mem N.d_smul i fun j hj => by
            rw [hlow j hj, (hF _).2, (ih _ hj j rfl).2, hP j hj.le])
        exact ⟨v, hv, hQ, hd⟩
      have e : wl.1 i = (show r = r ∧ _ from ⟨rfl, hex⟩).2.choose := dif_pos ⟨rfl, hex⟩
      rw [e, ← hP i le_rfl]
      exact hex.choose_spec.2
  obtain ⟨g, hg⟩ := exists_multilinearMap φ S N wl.1 wl.2 fun f hf hfw i =>
    ((key i).2).trans ((hF wl).1.prescribedBoundary_congr hf i fun j _ =>
      ((hF wl).2 j).trans (hfw j).symm)
  exact ⟨g, fun i => by rw [hg]; exact (key i).1⟩

end DerivedGeometry
