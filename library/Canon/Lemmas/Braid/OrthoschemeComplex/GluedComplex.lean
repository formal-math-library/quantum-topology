import Canon.Lemmas.Braid.OrthoschemeComplex.NoncrossingBraid
import Canon.Lemmas.Braid.OrthoschemeComplex.QuotientMetric
import Canon.Lemmas.Braid.OrthoschemeComplex.UniversalCover
import Canon.Lemmas.FurtherTheory.OrthoschemeComplex.Segments
import Canon.Lemmas.Geometry.OrthoschemeComplex.LocalLipschitz
import Canon.Published2.OrderComplex

/-!
# The one-vertex complex of the braid group

The edge from `v` to `w` in a chain of noncrossing partitions has the label `v⁻¹ * w`, a product of
permutations.  When faces of the orthoscheme complex of the noncrossing partitions with the same
labels are identified, all vertices become one.  The orthoscheme complex of the braid group is the
universal cover of the resulting space: its quotient by the braid group is isometric to it.

## Main results

* `Braid.OrthoschemeComplex.mem_dualComplex_iff_exists_chain`: the simplices of the braid group are
  the translates of the chains of noncrossing partitions.
* `Braid.OrthoschemeComplex.GluedComplex`: the one-vertex complex.
* `Braid.OrthoschemeComplex.KeepsLabels.edist_eq`: the identifications of the faces are isometries.
* `Braid.OrthoschemeComplex.exists_image_eq_iff`: the simplices of two chains are in one orbit of
  the braid group exactly when the chains have the same labels.
* `Braid.OrthoschemeComplex.exists_isometryEquiv_gluedComplex`: the isometry with the quotient.
-/

open Equiv Geometry.OrthoschemeComplex Published2.Metric Published2.OrderComplex

namespace Braid.OrthoschemeComplex

variable {n : ℕ} {s t : Finset (NoncrossingPartition n)} {φ : s ≃o t}

/-! ### The gluing -/

/-- The orthoscheme complex of the noncrossing partitions of `n` points. -/
noncomputable abbrev NoncrossingComplex (n : ℕ) : CategoryTheory.Bundled PseudoEMetricSpace :=
  Geometry.OrthoschemeComplex (orderComplex (NoncrossingPartition n)) fun p => (p.rank : ℤ)

/-- An order isomorphism of two chains of noncrossing partitions keeps the labels of the edges.
The label of the edge from `v` to `w` is `v⁻¹ * w`, for the permutations of `v` and `w`. -/
def KeepsLabels (φ : s ≃o t) : Prop :=
  ∀ v w : s, (blockPerm v.1)⁻¹ * blockPerm w = (blockPerm (φ v).1)⁻¹ * blockPerm (φ w).1

/-- The linear extension of `φ` sends the point `p` of the face `s` to the point `q` of the face
`t`. -/
def Corresponds (φ : s ≃o t) (p q : NoncrossingComplex n) : Prop :=
  p.weight.support ⊆ s ∧ q.weight.support ⊆ t ∧ ∀ v : s, q.weight (φ v) = p.weight v

/-- Two points are identified when they correspond to each other in two faces with the same
labels. -/
def IsIdentified (p q : NoncrossingComplex n) : Prop :=
  ∃ s ∈ (orderComplex (NoncrossingPartition n)).faces,
    ∃ t ∈ (orderComplex (NoncrossingPartition n)).faces,
      ∃ φ : s ≃o t, KeepsLabels φ ∧ Corresponds φ p q

/-- The one-vertex complex: the faces of the orthoscheme complex of the noncrossing partitions are
identified when they have the same labels. -/
abbrev GluedComplex (n : ℕ) : Type :=
  QuotientSpace (Relation.EqvGen.setoid (IsIdentified (n := n)))

/-- The quotient of the orthoscheme complex by the braid group. -/
abbrev OrbitSpace (n : ℕ) : Type :=
  QuotientSpace (MulAction.orbitRel (BraidGroup n) (OrthoschemeComplex n))

/-! ### The points with simple vertices -/

/-- The simplices of the complex of the braid group are the translates of the simplices of the order
complex of the noncrossing partitions, each partition being read as a simple braid. -/
theorem mem_dualComplex_iff_exists_chain {t : Finset (BraidGroup n)} :
    t ∈ (dualComplex n).faces ↔ ∃ g : BraidGroup n,
      ∃ s ∈ (orderComplex (NoncrossingPartition n)).faces, (g * simpleBraid ·) '' s = t := by
  constructor
  · rintro ⟨htot, a, ha, b, -, hbet, hab⟩
    have hinj : Function.Injective fun p : NoncrossingPartition n => a * simpleBraid p :=
      (mul_right_injective a).comp simpleBraid_injective
    have hs : ∀ x ∈ t, ∃ p, a * simpleBraid p = x := fun x hx =>
      have ⟨p, hp⟩ := exists_simpleBraid_eq
        (mem_simples_of_between hab (dualPrefixLE_refl a) (hbet x hx).1 (hbet x hx).2)
      ⟨p, by rw [hp, mul_inv_cancel_left]⟩
    obtain ⟨p, hp⟩ := hs a ha
    refine ⟨a, t.preimage _ hinj.injOn, ⟨⟨p, by simpa [hp] using ha⟩, fun q hq r hr _ => ?_⟩, ?_⟩
    · simpa [dualPrefixLE, mul_assoc, ← simpleBraid_le_simpleBraid] using
        htot _ (Finset.mem_preimage.1 hq) _ (Finset.mem_preimage.1 hr)
    · rw [Finset.coe_preimage, Set.image_preimage_eq_iff]
      exact hs
  · rintro ⟨g, s, hs, h⟩
    refine mem_faces_iff.2 ⟨Finset.coe_nonempty.1 (h ▸ (Finset.coe_nonempty.2 hs.1).image _), ?_⟩
    simp only [← Finset.mem_coe, ← h, Set.forall_mem_image]
    refine fun p hp q hq => (hs.2.total hp hq).imp (fun h => ?_) fun h => ?_ <;>
      simpa [mul_assoc] using inv_mul_simpleBraid_mem h

/-- The simple braids of a chain of noncrossing partitions belong to a simplex. -/
theorem exists_face (s : Finset (NoncrossingPartition n))
    (hs : s ∈ (orderComplex (NoncrossingPartition n)).faces) :
    ∃ u ∈ (dualComplex n).faces, ∀ v ∈ s, simpleBraid v ∈ u := by
  classical
  exact ⟨s.image simpleBraid, mem_dualComplex_iff_exists_chain.2 ⟨1, s, hs, by simp⟩,
    fun v hv => Finset.mem_image_of_mem _ hv⟩

/-- The orthoscheme complex of the noncrossing partitions as the part of the orthoscheme complex of
the braid group with simple vertices. -/
noncomputable def ofNoncrossing : NoncrossingComplex n → OrthoschemeComplex n :=
  FurtherTheory.Orthoscheme.map simpleBraid exists_face

theorem weight_ofNoncrossing (p : NoncrossingComplex n) (v : NoncrossingPartition n) :
    (ofNoncrossing p).weight (simpleBraid v) = p.weight v :=
  Finsupp.mapDomain_apply simpleBraid_injective _ _

theorem mem_support_ofNoncrossing {p : NoncrossingComplex n} {x : BraidGroup n} :
    x ∈ (ofNoncrossing p).weight.support ↔ ∃ v ∈ p.weight.support, simpleBraid v = x := by
  classical
  exact (Finset.ext_iff.1 (Finsupp.mapDomain_support_of_injective simpleBraid_injective _) x).trans
    Finset.mem_image

theorem weight_smul (g : BraidGroup n) (x : OrthoschemeComplex n) :
    (g • x).weight = x.weight.mapDomain (g * ·) :=
  Finsupp.embDomain_eq_mapDomain _ _

theorem mem_support_smul {g : BraidGroup n} {x : OrthoschemeComplex n} {v : BraidGroup n} :
    v ∈ (g • x).weight.support ↔ ∃ w ∈ x.weight.support, g * w = v := by
  rw [support_smul]
  exact Finset.mem_map

theorem coordDist_ofNoncrossing (p q : NoncrossingComplex n) :
    coordDist (ofNoncrossing p) (ofNoncrossing q) = coordDist p q := by
  simp only [coordDist, ofNoncrossing,
    FurtherTheory.Orthoscheme.coord_map exists_face dualRank_simpleBraid]

/-- Distances in a face. -/
theorem edist_ofNoncrossing (hs : s ∈ (orderComplex (NoncrossingPartition n)).faces)
    {p q : NoncrossingComplex n} (hp : p.weight.support ⊆ s) (hq : q.weight.support ⊆ s) :
    edist (ofNoncrossing p) (ofNoncrossing q) = edist p q := by
  obtain ⟨u, hu, hsu⟩ := exists_face s hs
  have hsub : ∀ r : NoncrossingComplex n, r.weight.support ⊆ s →
      (ofNoncrossing r).weight.support ⊆ u := fun r hr x hx => by
    obtain ⟨v, hv, rfl⟩ := mem_support_ofNoncrossing.1 hx
    exact hsu v (hr hv)
  refine (edist_eq_coordDist_of_subset hu (hsub p hp) (hsub q hq)).trans ?_
  rw [edist_eq_coordDist_of_subset hs hp hq, ← coordDist_ofNoncrossing]

/-- Every point with simple vertices is in the image. -/
theorem exists_ofNoncrossing_eq {x : OrthoschemeComplex n} (hx : ∀ v ∈ x.weight.support,
    v ∈ Garside.simples (bandGenerators n) (dualGarside n)) : ∃ p, ofNoncrossing p = x := by
  have hx' := Finsupp.mapDomain_comapDomain simpleBraid simpleBraid_injective x.weight fun v hv =>
    exists_simpleBraid_eq (hx v hv)
  set c := x.weight.comapDomain simpleBraid simpleBraid_injective.injOn with hc
  have hsum : (c.sum fun _ r => r) = 1 := by
    rw [← x.sum_weight, ← hx', Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
  have hmem : ∀ v ∈ c.support, simpleBraid v ∈ x.weight.support := fun v hv => by
    rw [Finsupp.mem_support_iff] at hv ⊢
    exact hv
  refine ⟨⟨c, fun v => x.weight_nonneg _, hsum, Finsupp.support_nonempty_iff.2 fun h => ?_,
    fun v hv w hw _ => ?_⟩, Point.ext hx'⟩
  · rw [h, Finsupp.sum_zero_index] at hsum
    exact zero_ne_one hsum
  · exact (x.support_mem.1 _ (hmem v hv) _ (hmem w hw)).imp simpleBraid_le_simpleBraid.1
      simpleBraid_le_simpleBraid.1

/-- A braid moves any two points of a simplex to points with simple vertices, in one face. -/
theorem exists_smul_eq_ofNoncrossing {x y : OrthoschemeComplex n} {u : Finset (BraidGroup n)}
    (hu : u ∈ (dualComplex n).faces) (hx : x.weight.support ⊆ u) (hy : y.weight.support ⊆ u) :
    ∃ (g : BraidGroup n) (p q : NoncrossingComplex n), g • x = ofNoncrossing p ∧
      g • y = ofNoncrossing q ∧ edist p q = edist x y := by
  classical
  obtain ⟨htot, a, -, b, -, hbet, hab⟩ := hu
  have hs : ∀ z : OrthoschemeComplex n, z.weight.support ⊆ u →
      ∃ p : NoncrossingComplex n, ofNoncrossing p = a⁻¹ • z := fun z hz =>
    exists_ofNoncrossing_eq fun v hv => by
      obtain ⟨w, hw, rfl⟩ := mem_support_smul.1 hv
      exact mem_simples_of_between hab (dualPrefixLE_refl a) (hbet w (hz hw)).1 (hbet w (hz hw)).2
  have hmem : ∀ (z : OrthoschemeComplex n) (p : NoncrossingComplex n), z.weight.support ⊆ u →
      ofNoncrossing p = a⁻¹ • z → ∀ v ∈ p.weight.support, a * simpleBraid v ∈ u :=
    fun z p hz h v hv => by
      obtain ⟨w, hw, e⟩ := mem_support_smul.1 (h ▸ mem_support_ofNoncrossing.2 ⟨v, hv, rfl⟩)
      rw [← e, mul_inv_cancel_left]
      exact hz hw
  obtain ⟨p, hp⟩ := hs x hx
  obtain ⟨q, hq⟩ := hs y hy
  have hpq : ∀ v ∈ p.weight.support ∪ q.weight.support, a * simpleBraid v ∈ u := fun v hv =>
    (Finset.mem_union.1 hv).elim (hmem x p hx hp v) (hmem y q hy hq v)
  have hface : p.weight.support ∪ q.weight.support ∈
      (orderComplex (NoncrossingPartition n)).faces := by
    refine ⟨p.support_mem.1.mono Finset.subset_union_left, fun v hv w hw _ => ?_⟩
    have := htot _ (hpq v hv) _ (hpq w hw)
    rw [dualPrefixLE, dualPrefixLE, mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel_left] at this
    exact this.imp simpleBraid_le_simpleBraid.1 simpleBraid_le_simpleBraid.1
  refine ⟨a⁻¹, p, q, hp.symm, hq.symm, ?_⟩
  rw [← edist_ofNoncrossing hface Finset.subset_union_left Finset.subset_union_right, hp, hq]
  exact (isometry_smul a⁻¹).edist_eq x y

/-! ### Identified points and orbits -/

/-- An identification of two faces is left multiplication by a braid. -/
theorem KeepsLabels.exists_mul_eq (hφ : KeepsLabels φ)
    (hs : s ∈ (orderComplex (NoncrossingPartition n)).faces) :
    ∃ g : BraidGroup n, ∀ v : s, g * simpleBraid v.1 = simpleBraid (φ v).1 := by
  have key : ∀ v w : s, v ≤ w → (simpleBraid v.1)⁻¹ * simpleBraid w.1 =
      (simpleBraid (φ v).1)⁻¹ * simpleBraid (φ w).1 := fun v w h =>
    FurtherTheorems.BandWordProblem.toPerm_injOn_simples (inv_mul_simpleBraid_mem h)
      (inv_mul_simpleBraid_mem (φ.monotone h)) (by
        simpa only [map_mul, map_inv, toPerm_simpleBraid] using hφ v w)
  obtain ⟨v, hv⟩ := hs.1
  refine ⟨simpleBraid (φ ⟨v, hv⟩).1 * (simpleBraid v)⁻¹, fun w => ?_⟩
  rcases hs.2.total hv w.2 with h | h
  · rw [mul_assoc, key ⟨v, hv⟩ w h, mul_inv_cancel_left]
  · have := congrArg (·⁻¹) (key w ⟨v, hv⟩ h)
    simp only [mul_inv_rev, inv_inv] at this
    rw [mul_assoc, this, mul_inv_cancel_left]

/-- This braid moves the points of the one face to those of the other. -/
theorem KeepsLabels.exists_smul_eq (hφ : KeepsLabels φ)
    (hs : s ∈ (orderComplex (NoncrossingPartition n)).faces) :
    ∃ g : BraidGroup n, ∀ p q : NoncrossingComplex n, Corresponds φ p q →
      g • ofNoncrossing p = ofNoncrossing q := by
  obtain ⟨g, hg⟩ := hφ.exists_mul_eq hs
  refine ⟨g, fun p q ⟨hp, hq, h⟩ => Point.ext ((weight_smul _ _).trans ?_)⟩
  change (p.weight.mapDomain simpleBraid).mapDomain _ = q.weight.mapDomain simpleBraid
  rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain, Finsupp.mapDomain,
    Finsupp.sum_of_support_subset _ hp _ (by simp), Finsupp.sum_of_support_subset _ hq _ (by simp),
    ← Finset.sum_coe_sort, ← Finset.sum_coe_sort t]
  refine Fintype.sum_equiv φ.toEquiv _ _ fun v => ?_
  simp only [Function.comp_apply, hg, RelIso.coe_fn_toEquiv, h]

/-- **The identifications of the faces are isometries.** -/
theorem KeepsLabels.edist_eq (hφ : KeepsLabels φ)
    (hs : s ∈ (orderComplex (NoncrossingPartition n)).faces)
    (ht : t ∈ (orderComplex (NoncrossingPartition n)).faces) {p q p' q' : NoncrossingComplex n}
    (h : Corresponds φ p q) (h' : Corresponds φ p' q') : edist p p' = edist q q' := by
  obtain ⟨g, hg⟩ := hφ.exists_smul_eq hs
  rw [← edist_ofNoncrossing hs h.1 h'.1, ← edist_ofNoncrossing ht h.2.1 h'.2.1, ← hg p q h,
    ← hg p' q' h', (isometry_smul g).edist_eq]

/-- Left multiplication by a braid that moves the simplex of one face to that of another keeps the
labels. -/
theorem exists_keepsLabels {g : BraidGroup n}
    (h : (fun v => g * simpleBraid v) '' (s : Set (NoncrossingPartition n)) = simpleBraid '' t) :
    ∃ φ : s ≃o t, KeepsLabels φ ∧ ∀ v : s, simpleBraid (φ v).1 = g * simpleBraid v.1 := by
  have h1 : ∀ v : s, ∃ w : t, simpleBraid w.1 = g * simpleBraid v.1 := fun v => by
    obtain ⟨w, hw, e⟩ := h.subset ⟨v, v.2, rfl⟩
    exact ⟨⟨w, hw⟩, e⟩
  choose φ hφ using h1
  have hinj : Function.Injective φ := fun v w hvw => Subtype.ext (simpleBraid_injective
    (mul_left_cancel (by rw [← hφ, hvw, hφ])))
  have hsurj : Function.Surjective φ := fun w => by
    obtain ⟨v, hv, e⟩ := h.ge ⟨w, w.2, rfl⟩
    exact ⟨⟨v, hv⟩, Subtype.ext (simpleBraid_injective ((hφ _).trans e))⟩
  have hlabel : ∀ v w, (simpleBraid (φ v).1)⁻¹ * simpleBraid (φ w).1 =
      (simpleBraid v.1)⁻¹ * simpleBraid w.1 := fun v w => by rw [hφ, hφ]; group
  have hle : ∀ v w, φ v ≤ φ w ↔ v ≤ w := fun v w => by
    show (φ v).1 ≤ (φ w).1 ↔ v.1 ≤ w.1
    rw [← simpleBraid_le_simpleBraid, ← simpleBraid_le_simpleBraid, dualPrefixLE, dualPrefixLE,
      hlabel]
  refine ⟨⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, hle _ _⟩, fun v w => ?_, hφ⟩
  show _ = (blockPerm (φ v).1)⁻¹ * blockPerm (φ w).1
  simp only [← toPerm_simpleBraid, ← map_inv, ← map_mul, hlabel]

/-- **The simplices of the one-vertex complex are the orbits of the simplices of the braid group**:
the simplices of two chains are in one orbit exactly when the chains have the same labels. -/
theorem exists_image_eq_iff (hs : s ∈ (orderComplex (NoncrossingPartition n)).faces) :
    (∃ g : BraidGroup n, (fun v => g * simpleBraid v) '' (s : Set (NoncrossingPartition n)) =
      simpleBraid '' t) ↔ ∃ φ : s ≃o t, KeepsLabels φ := by
  refine ⟨fun ⟨g, h⟩ => ?_, fun ⟨φ, h⟩ => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := exists_keepsLabels h
    exact ⟨φ, hφ⟩
  · obtain ⟨g, hg⟩ := h.exists_mul_eq hs
    refine ⟨g, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨φ ⟨v, hv⟩, (φ ⟨v, hv⟩).2, (hg ⟨v, hv⟩).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨φ.symm ⟨w, hw⟩, (φ.symm ⟨w, hw⟩).2, by simp [hg]⟩

/-- Points moved to each other by a braid are identified. -/
theorem isIdentified_of_smul_eq {g : BraidGroup n} {p q : NoncrossingComplex n}
    (h : g • ofNoncrossing p = ofNoncrossing q) : IsIdentified p q := by
  obtain ⟨φ, hφ, hg⟩ := exists_keepsLabels (s := p.weight.support) (t := q.weight.support) (g := g)
    (Set.ext fun x => by
      have h1 := mem_support_ofNoncrossing (p := q) (x := x)
      rw [← h, mem_support_smul] at h1
      simp only [mem_support_ofNoncrossing, exists_exists_and_eq_and] at h1
      exact h1)
  refine ⟨_, p.support_mem, _, q.support_mem, φ, hφ, subset_rfl, subset_rfl, fun v => ?_⟩
  rw [← weight_ofNoncrossing, ← weight_ofNoncrossing, hg, ← h, weight_smul,
    Finsupp.mapDomain_apply (mul_right_injective g)]

/-- Points are glued together exactly when they are on one orbit. -/
theorem mk_eq_mk_iff {p q : NoncrossingComplex n} :
    (.mk _ p : GluedComplex n) = .mk _ q ↔
      (.mk _ (ofNoncrossing p) : OrbitSpace n) = .mk _ (ofNoncrossing q) := by
  rw [QuotientSpace.mk_eq_mk, QuotientSpace.mk_eq_mk]
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ => .symm _ _ (.rel _ _ (isIdentified_of_smul_eq hg))⟩
  induction h with
  | rel p q h =>
    obtain ⟨s, hs, t, -, φ, hφ, h⟩ := h
    obtain ⟨g, hg⟩ := hφ.exists_smul_eq hs
    exact Setoid.symm' _ ⟨g, hg p q h⟩
  | refl p => exact Setoid.refl' _ _
  | symm p q _ ih => exact Setoid.symm' _ ih
  | trans p q r _ _ ih ih' => exact Setoid.trans' _ ih ih'

theorem mk_smul (g : BraidGroup n) (x : OrthoschemeComplex n) :
    (.mk _ (g • x) : OrbitSpace n) = .mk _ x :=
  QuotientSpace.mk_eq_mk.2 ⟨g, rfl⟩

/-! ### The isometry -/

/-- The projection to the quotient with the quotient metric is a covering. -/
theorem isQuotientCoveringMap_mk (n : ℕ) :
    IsQuotientCoveringMap (QuotientSpace.mk _ : OrthoschemeComplex n → OrbitSpace n)
      (BraidGroup n) :=
  have : IsIsometricSMul (BraidGroup n) (OrthoschemeComplex n) := ⟨isometry_smul⟩
  have h := isQuotientCoveringMap n
  { QuotientSpace.isOpenMap_mk.isQuotientMap (LipschitzWith.continuous (K := 1) fun x y => by
      simpa using QuotientSpace.edist_mk_le x y) (QuotientSpace.mk_surjective _),
    h.toContinuousConstSMul with
    apply_eq_iff_mem_orbit := QuotientSpace.mk_eq_mk
    disjoint := h.disjoint }

/-- **The quotient of the orthoscheme complex by the braid group is the one-vertex complex.**  The
isometry is compatible with the projections: the orthoscheme complex of the braid group covers the
one-vertex complex, and on the part with simple vertices, which is the orthoscheme complex of the
noncrossing partitions, the covering is the identification of the faces.  All vertices become one,
and the braid group is the fundamental group. -/
theorem exists_isometryEquiv_gluedComplex (n : ℕ) :
    ∃ e : OrbitSpace n ≃ᵢ GluedComplex n,
      IsQuotientCoveringMap (fun x : OrthoschemeComplex n => e (.mk _ x)) (BraidGroup n) ∧
      (∀ p : NoncrossingComplex n, e (.mk _ (ofNoncrossing p)) = .mk _ p) ∧
      (∀ v w, (.mk _ (vertex _ _ v) : GluedComplex n) = .mk _ (vertex _ _ w)) ∧
      ∀ x, Nonempty (FundamentalGroup (GluedComplex n) x ≃* BraidGroup n) := by
  let e₀ : GluedComplex n → OrbitSpace n :=
    Quotient.lift (fun p => .mk _ (ofNoncrossing p)) fun p q h =>
      mk_eq_mk_iff.1 (QuotientSpace.mk_eq_mk.2 h)
  have he : Function.Bijective e₀ := by
    refine ⟨fun z w h => ?_, fun z => ?_⟩
    · obtain ⟨p, rfl⟩ := QuotientSpace.mk_surjective _ z
      obtain ⟨q, rfl⟩ := QuotientSpace.mk_surjective _ w
      exact mk_eq_mk_iff.2 h
    · obtain ⟨x, rfl⟩ := QuotientSpace.mk_surjective _ z
      obtain ⟨g, p, -, hp, -⟩ := exists_smul_eq_ofNoncrossing x.support_mem subset_rfl subset_rfl
      exact ⟨.mk _ p, by rw [← mk_smul g x, hp]; rfl⟩
  let e := (Equiv.ofBijective e₀ he).symm
  have h1 : ∀ p : NoncrossingComplex n, e (.mk _ (ofNoncrossing p)) = .mk _ p := fun p =>
    (Equiv.ofBijective e₀ he).symm_apply_apply (.mk _ p)
  have hle : ∀ z w, edist (e₀ z) (e₀ w) ≤ edist z w :=
    QuotientSpace.edist_le_of_comp_mk fun p q => (QuotientSpace.edist_mk_le _ _).trans
      (FurtherTheory.Orthoscheme.edist_map_le exists_face dualRank_simpleBraid p q)
  have hge : ∀ z w, edist (e z) (e w) ≤ edist z w :=
    QuotientSpace.edist_le_of_comp_mk fun x y =>
      edist_le_edist_of_segments (φ := fun x => e (.mk _ x)) (x := x) (R := ⊤)
        (fun x y _ _ ⟨u, hu, hx, hy⟩ => by
          obtain ⟨g, p, q, hp, hq, hpq⟩ := exists_smul_eq_ofNoncrossing hu hx hy
          rw [← mk_smul g x, ← mk_smul g y, hp, hq, h1, h1]
          exact (QuotientSpace.edist_mk_le p q).trans (hpq.le.trans (edist_le_coordDist hu hx hy)))
        (ENNReal.add_lt_top.2 ⟨edist_lt_top x x, edist_lt_top x y⟩)
  let e' : OrbitSpace n ≃ᵢ GluedComplex n := ⟨e, fun z w => (hge z w).antisymm <| by
    simpa only [show ∀ z, e₀ (e z) = z from (Equiv.ofBijective e₀ he).apply_symm_apply] using
      hle (e z) (e w)⟩
  have hcov := (isQuotientCoveringMap_mk n).homeomorph_comp e'.toHomeomorph
  refine ⟨e', hcov, h1, fun v w => ?_, fun x => ?_⟩
  · refine mk_eq_mk_iff.2 (QuotientSpace.mk_eq_mk.2
      ⟨simpleBraid v * (simpleBraid w)⁻¹, Point.ext ((weight_smul _ _).trans ?_)⟩)
    change ((Finsupp.single w 1).mapDomain simpleBraid).mapDomain _ =
      (Finsupp.single v 1).mapDomain simpleBraid
    simp only [Finsupp.mapDomain_single, inv_mul_cancel_right]
  · have := contractibleSpace n
    obtain ⟨y, rfl⟩ := hcov.surjective x
    exact ⟨(hcov.fundamentalGroupEquiv ⟨y, rfl⟩).trans (MulEquiv.inv' _).symm⟩

end Braid.OrthoschemeComplex
