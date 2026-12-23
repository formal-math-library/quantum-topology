import Canon.Bridge.Proofs.Export.Knot.PatternCurves
import Canon.Export.Knot.NormalPattern

/-!
# Arc patterns and the patterns of the older part of the library

The tetrahedra of a finite pseudomanifold form a complex of the older part of the library, with the same
triangles and edges, and a pattern of arcs on the one is a pattern on the other with the same
points and the same arcs. Under this correspondence the two notions of reduced and of acyclic
pattern agree, so the reduction theorem of the older part of the library carries over.

## Main results

* `Export.ArcPattern.exists_reduction`
-/

noncomputable section

open Finset

namespace Export

variable {V : Type*} {K : PreAbstractSimplicialComplex V}

/-- The tetrahedra of a finite complex, as a complex of the older part of the library. -/
def tetraComplexOf (hf : K.faces.Finite) : Canon.TetraComplex V where
  tets := hf.toFinset.filter (·.card = 4)
  card_of_mem _ h := (mem_filter.1 h).2

/-- The tetrahedra of the older complex are the tetrahedra of the complex. -/
theorem mem_tets_tetraComplexOf (hf : K.faces.Finite) {t : Finset V} :
    t ∈ (tetraComplexOf hf).tets ↔ t ∈ K.faces ∧ t.card = 4 := by
  simp [tetraComplexOf]

/-- The faces of a given size 2 or 3 of a pseudomanifold are those inside its tetrahedra. -/
theorem IsPseudomanifold.mem_face_iff (hK : IsPseudomanifold K) {n : ℕ} (hn : 0 < n)
    {s : Finset V} :
    (∃ t ∈ (tetraComplexOf hK.finite_faces).tets, s ⊆ t ∧ s.card = n) ↔
      s ∈ K.faces ∧ s.card = n := by
  constructor
  · rintro ⟨t, ht, hst, hs⟩
    exact ⟨K.isRelLowerSet_faces.mem_of_le ((mem_tets_tetraComplexOf _).1 ht).1 hst
      (card_pos.1 (hs ▸ hn)), hs⟩
  · rintro ⟨hs, hc⟩
    obtain ⟨t, ht, ht4, hst⟩ := hK.exists_tetrahedron s hs
    exact ⟨t, (mem_tets_tetraComplexOf _).2 ⟨ht, ht4⟩, hst, hc⟩

variable [LinearOrder V]

/-- The triangles of the older complex are the triangles of the pseudomanifold. -/
theorem IsPseudomanifold.mem_triangles_iff (hK : IsPseudomanifold K) {F : Finset V} :
    F ∈ (tetraComplexOf hK.finite_faces).triangles ↔ F ∈ K.faces ∧ F.card = 3 := by
  rw [Canon.TetraComplex.mem_triangles, hK.mem_face_iff (by norm_num)]

/-- The edges of the older complex are the edges of the pseudomanifold. -/
theorem IsPseudomanifold.mem_edges_iff (hK : IsPseudomanifold K) {e : Finset V} :
    e ∈ (tetraComplexOf hK.finite_faces).edges ↔ e ∈ K.faces ∧ e.card = 2 := by
  rw [Canon.TetraComplex.mem_edges, hK.mem_face_iff (by norm_num)]

/-- A pseudomanifold gives a pseudomanifold of the older part of the library. -/
theorem IsPseudomanifold.isPseudoManifold (hK : IsPseudomanifold K) :
    (tetraComplexOf hK.finite_faces).IsPseudoManifold := by
  refine Canon.TetraComplex.isPseudoManifold_of_eqvGen (fun F hF => ?_) fun e he s hs t ht => ?_
  · obtain ⟨hF, hF3⟩ := hK.mem_triangles_iff.1 hF
    rw [← Set.ncard_coe_finset]
    refine le_of_eq_of_le (congrArg Set.ncard (Set.ext fun u => ?_))
      (hK.ncard_tetrahedra_le F hF hF3)
    simp [Canon.TetraComplex.tetsAt, mem_tets_tetraComplexOf, and_assoc]
  · obtain ⟨he, he2⟩ := hK.mem_edges_iff.1 he
    simp only [Canon.TetraComplex.tetsAt, mem_filter, mem_tets_tetraComplexOf] at hs ht
    refine (hK.connected_at_edge e he he2 s hs.1.1 hs.1.2 hs.2 t ht.1.1 ht.1.2 ht.2).mono
      fun u w h => ?_
    obtain ⟨hu, hu4, hw, hw4, F, hF3, heF, hFu, hFw⟩ := h
    refine ⟨F, ?_, ?_, ?_⟩ <;>
      simp only [Canon.TetraComplex.tetsAt, Canon.TetraComplex.trianglesAt, mem_filter,
        mem_tets_tetraComplexOf, Canon.TetraComplex.mem_triangles]
    · exact ⟨⟨u, ⟨hu, hu4⟩, hFu, hF3⟩, heF⟩
    · exact ⟨⟨hu, hu4⟩, hFu⟩
    · exact ⟨⟨hw, hw4⟩, hFw⟩

/-- On the rim of a triangle the place and the key of the older part of the library agree. -/
theorem rimPlace_eq_rimKey {F : Finset V} (hF : F.card = 3) {x : Finset V × ℤ} (hx : x.1 ⊆ F)
    (hx2 : x.1.card = 2) : rimPlace F x = Canon.TetraComplex.rimKey F x := by
  obtain ⟨a, ha⟩ := card_eq_one.1 (show (F \ x.1).card = 1 by
    rw [card_sdiff_of_subset hx, hF, hx2])
  have ha' : ∀ c, c ∈ F ∧ c ∉ x.1 ↔ c = a := fun c => by
    rw [← mem_sdiff, ha, mem_singleton]
  have hne : F.Nonempty := card_pos.1 (by omega)
  have h0 : (∀ v ∈ x.1, ∃ w ∈ F, v < w) ↔ ∀ c ∈ F, c ∉ x.1 → ∀ b ∈ F, b ≤ c := by
    refine ⟨fun h c hc hcx b hb => ?_, fun h v hv => ⟨a, ((ha' a).2 rfl).1, ?_⟩⟩
    · have hm : F.max' hne = a := (ha' _).1 ⟨F.max'_mem hne, fun hm => by
        obtain ⟨w, hw, hlt⟩ := h _ hm
        exact (F.le_max' w hw).not_gt hlt⟩
      rw [(ha' c).1 ⟨hc, hcx⟩, ← hm]
      exact F.le_max' b hb
    · exact lt_of_le_of_ne (h a ((ha' a).2 rfl).1 ((ha' a).2 rfl).2 v (hx hv))
        fun he => ((ha' a).2 rfl).2 (he ▸ hv)
  have h1 : (∀ v ∈ x.1, ∃ w ∈ F, w < v) ↔ ∀ c ∈ F, c ∉ x.1 → ∀ b ∈ F, c ≤ b := by
    refine ⟨fun h c hc hcx b hb => ?_, fun h v hv => ⟨a, ((ha' a).2 rfl).1, ?_⟩⟩
    · have hm : F.min' hne = a := (ha' _).1 ⟨F.min'_mem hne, fun hm => by
        obtain ⟨w, hw, hlt⟩ := h _ hm
        exact (F.min'_le w hw).not_gt hlt⟩
      rw [(ha' c).1 ⟨hc, hcx⟩, ← hm]
      exact F.min'_le b hb
    · exact lt_of_le_of_ne (h a ((ha' a).2 rfl).1 ((ha' a).2 rfl).2 v (hx hv))
        fun he => ((ha' a).2 rfl).2 (he ▸ hv)
  unfold rimPlace Canon.TetraComplex.rimKey
  simp only [h0, h1]

/-- A pattern of the older part of the library and a pattern of arcs with the same points and arcs. -/
structure ArcPattern.Corresponds {hf : K.faces.Finite} (P : ArcPattern K)
    (Q : (tetraComplexOf hf).Pattern) : Prop where
  pts_eq : Q.pts = P.points
  partner_eq : ∀ F x, IsRimPoint K P.points F x → P.partner F x = Q.partner F x

namespace ArcPattern

/-- Rim points are the incidences of the older part of the library. -/
theorem isRimPoint_iff (hK : IsPseudomanifold K) {S : Finset (Finset V × ℤ)} {F : Finset V}
    {x : Finset V × ℤ} :
    IsRimPoint K S F x ↔ F ∈ (tetraComplexOf hK.finite_faces).triangles ∧ x ∈ S ∧ x.1 ⊆ F := by
  rw [hK.mem_triangles_iff, IsRimPoint, and_assoc]

/-- The rim condition in both senses: no two arcs interleave exactly when each arc has both ends
of every other arc on one side. -/
theorem crossing_iff {α : Type*} [LinearOrder α] {a b c d : α} (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) :
    ((if a < c then 1 else 0) + (if b < c then 1 else 0) + (if a < d then 1 else 0) +
        (if b < d then 1 else 0) : ZMod 2) = 0 ↔
      ((a < c ∧ c < b ∨ b < c ∧ c < a) ↔ (a < d ∧ d < b ∨ b < d ∧ d < a)) := by
  rcases hca.lt_or_gt with h1 | h1 <;> rcases hcb.lt_or_gt with h2 | h2 <;>
    rcases hda.lt_or_gt with h3 | h3 <;> rcases hdb.lt_or_gt with h4 | h4 <;>
    simp [h1, h2, h3, h4, h1.not_gt, h2.not_gt, h3.not_gt, h4.not_gt] <;> decide

/-- A pattern of arcs is a pattern of the older part of the library. -/
theorem exists_corresponds (hK : IsPseudomanifold K) (P : ArcPattern K) :
    ∃ Q : (tetraComplexOf hK.finite_faces).Pattern, P.Corresponds Q := by
  have hr : ∀ {F}, F ∈ (tetraComplexOf hK.finite_faces).triangles → ∀ x ∈ P.points, x.1 ⊆ F →
      IsRimPoint K P.points F x := fun hF x hx hxF => (isRimPoint_iff hK).2 ⟨hF, hx, hxF⟩
  refine ⟨⟨P.points, P.partner, fun x hx => hK.mem_edges_iff.2 (P.edge_mem x hx),
    fun F hF x hx hxF => (P.partner_mem F x (hr hF x hx hxF)).2.2.1,
    fun F hF x hx hxF => (P.partner_mem F x (hr hF x hx hxF)).2.2.2,
    fun F hF x hx hxF => P.partner_partner F x (hr hF x hx hxF),
    fun F hF x hx hxF => P.partner_ne F x (hr hF x hx hxF), ?_⟩, rfl, fun _ _ _ => rfl⟩
  intro F hF x hx hxF z hz hzF hzx hzp
  have hxr := hr hF x hx hxF
  have hzr := hr hF z hz hzF
  have hpx := P.partner_mem F x hxr
  have hpz := P.partner_mem F z hzr
  have key : ∀ {y}, IsRimPoint K P.points F y →
      rimPlace F y = Canon.TetraComplex.rimKey F y := fun {y} h =>
    rimPlace_eq_rimKey h.2.1 h.2.2.2 (P.edge_mem _ h.2.2.1).2
  have ne : ∀ {y w}, IsRimPoint K P.points F y → IsRimPoint K P.points F w → y ≠ w →
      rimPlace F y ≠ rimPlace F w := fun {y w} hy hw hne he =>
    hne (Canon.TetraComplex.rimKey_inj hy.2.1 hy.2.2.2 (P.edge_mem _ hy.2.2.1).2 hw.2.2.2
      (P.edge_mem _ hw.2.2.1).2 (by rwa [← key hy, ← key hw]))
  have hqx : P.partner F z ≠ x := fun h => hzp (by rw [← h, P.partner_partner F z hzr])
  have hqp : P.partner F z ≠ P.partner F x := fun h => hzx (by
    rw [← P.partner_partner F z hzr, h, P.partner_partner F x hxr])
  simp only [Canon.TetraComplex.before, ← key hxr, ← key hzr, ← key hpx, ← key hpz]
  refine (crossing_iff (ne hzr hxr hzx) (ne hzr hpx hzp) (ne hpz hxr hqx) (ne hpz hpx hqp)).2 ?_
  have inside : ∀ {w}, IsRimPoint K P.points F w →
      (rimPlace F x < rimPlace F w ∧ rimPlace F w < rimPlace F (P.partner F x) ∨
        rimPlace F (P.partner F x) < rimPlace F w ∧ rimPlace F w < rimPlace F x) →
      (rimPlace F x < rimPlace F (P.partner F w) ∧
          rimPlace F (P.partner F w) < rimPlace F (P.partner F x) ∨
        rimPlace F (P.partner F x) < rimPlace F (P.partner F w) ∧
          rimPlace F (P.partner F w) < rimPlace F x) := by
    rintro w hw (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (P.not_crossing F x w hxr hw h1 h2)
    · refine Or.inr ?_
      have := P.not_crossing F _ w hpx hw h1 (by rwa [P.partner_partner F x hxr])
      rwa [P.partner_partner F x hxr] at this
  exact ⟨inside hzr, fun h => by simpa [P.partner_partner F z hzr] using inside hpz h⟩

/-- A pattern of the older part of the library is a pattern of arcs. -/
theorem exists_corresponds_of_pattern (hK : IsPseudomanifold K)
    (Q : (tetraComplexOf hK.finite_faces).Pattern) : ∃ P : ArcPattern K, P.Corresponds Q := by
  classical
  have hi : ∀ {F x}, IsRimPoint K Q.pts F x → Q.IsIncidence F x := fun h => (isRimPoint_iff hK).1 h
  let p : Finset V → Finset V × ℤ → Finset V × ℤ := fun F x =>
    if IsRimPoint K Q.pts F x then Q.partner F x else x
  have hp : ∀ {F x}, IsRimPoint K Q.pts F x → p F x = Q.partner F x := fun h => if_pos h
  have hm : ∀ {F x}, IsRimPoint K Q.pts F x → IsRimPoint K Q.pts F (Q.partner F x) := fun h =>
    (isRimPoint_iff hK).2 (hi h).partner
  refine ⟨⟨Q.pts, fun x hx => hK.mem_edges_iff.1 (Q.mem_edges x hx), p,
    fun F x h => hp h ▸ hm h, fun F x h => hp h ▸ (hi h).partner_ne,
    fun F x h => by rw [hp h, hp (hm h), (hi h).partner_partner], fun F x h => if_neg h,
    fun F x z hx hz h1 h2 => ?_⟩, rfl, fun _ _ h => hp h⟩
  rw [hp hx] at h2 ⊢
  rw [hp hz]
  have key : ∀ {y}, IsRimPoint K Q.pts F y →
      rimPlace F y = Canon.TetraComplex.rimKey F y := fun {y} h =>
    rimPlace_eq_rimKey h.2.1 h.2.2.2 (Q.card_fst h.2.2.1)
  have hzx : z ≠ x := fun h => lt_irrefl _ (h ▸ h1)
  have hzp : z ≠ Q.partner F x := fun h => lt_irrefl _ (h ▸ h2)
  have hqx : Q.partner F z ≠ x := fun h => hzp (by rw [← h, (hi hz).partner_partner])
  have hqp : Q.partner F z ≠ Q.partner F x := fun h => hzx ((hi hz).partner_inj (hi hx) h)
  have ne : ∀ {y w}, IsRimPoint K Q.pts F y → IsRimPoint K Q.pts F w → y ≠ w →
      rimPlace F y ≠ rimPlace F w := fun {y w} hy hw hne he =>
    hne (Canon.TetraComplex.rimKey_inj hy.2.1 hy.2.2.2 (Q.card_fst hy.2.2.1) hw.2.2.2
      (Q.card_fst hw.2.2.1) (by rwa [← key hy, ← key hw]))
  have h := Q.noncrossing F (hi hx).1 x hx.2.2.1 hx.2.2.2 z hz.2.2.1 hz.2.2.2 hzx hzp
  simp only [Canon.TetraComplex.before, ← key hx, ← key hz, ← key (hm hx), ← key (hm hz)] at h
  have h' := ((crossing_iff (ne hz hx hzx) (ne hz (hm hx) hzp) (ne (hm hz) hx hqx)
    (ne (hm hz) (hm hx) hqp)).1 h).1 (Or.inl ⟨h1, h2⟩)
  exact h'.resolve_right fun hh => lt_asymm (h1.trans h2) (hh.1.trans hh.2)

variable {P : ArcPattern K}

/-- Reduced means the same on both sides. -/
theorem Corresponds.isReduced_iff (hK : IsPseudomanifold K)
    {Q : (tetraComplexOf hK.finite_faces).Pattern} (h : P.Corresponds Q) :
    Q.IsReduced ↔ P.IsReduced := by
  rw [Canon.TetraComplex.Pattern.isReduced_iff_eqvGen, h.pts_eq]
  have hrel : ∀ t : Finset V, (fun a b : Finset V × ℤ => a ∈ P.points ∧
      ∃ F ∈ (tetraComplexOf hK.finite_faces).triangles, F ⊆ t ∧ a.1 ⊆ F ∧ Q.partner F a = b) =
      fun a b => ∃ F, F ⊆ t ∧ IsRimPoint K P.points F a ∧ P.partner F a = b := by
    intro t
    funext a b
    refine propext ⟨fun ⟨ha, F, hF, hFt, haF, he⟩ => ⟨F, hFt, ?_⟩, fun ⟨F, hFt, hr, he⟩ => ?_⟩
    · have hr := (isRimPoint_iff hK).2 ⟨hF, ha, haF⟩
      exact ⟨hr, (h.partner_eq F a hr).trans he⟩
    · obtain ⟨hF, ha, haF⟩ := (isRimPoint_iff hK).1 hr
      exact ⟨ha, F, hF, hFt, haF, (h.partner_eq F a hr).symm.trans he⟩
  simp only [hrel, IsReduced, OnSameCurve, mem_tets_tetraComplexOf]
  exact ⟨fun H t ht h4 x hx y hy hxt hxy he => H t ⟨ht, h4⟩ x hx y hy hxt (he ▸ hxt) hxy he,
    fun H t ht x hx y hy hxt _ hxy he => H t ht.1 ht.2 x hx y hy hxt hxy he⟩

/-- The mod 2 chain of a set of arc ends. -/
def chainOf (A : Finset (Finset V × Finset V × ℤ)) (F : Finset V) (x : Finset V × ℤ) : ZMod 2 :=
  if (F, x) ∈ A then 1 else 0

/-- The chain of a set of arc ends takes the value one exactly on it. -/
theorem chainOf_eq_one {A : Finset (Finset V × Finset V × ℤ)} {F : Finset V}
    {x : Finset V × ℤ} : chainOf A F x = 1 ↔ (F, x) ∈ A := by
  unfold chainOf
  split_ifs with h <;> simp [h]

/-- Summing the chains of a family counts the members through an arc end mod 2. -/
theorem sum_chainOf (𝓑 : Finset (Finset (Finset V × Finset V × ℤ))) (F : Finset V)
    (x : Finset V × ℤ) :
    (∑ B ∈ 𝓑, chainOf B) F x = ({B ∈ 𝓑 | (F, x) ∈ B}.card : ZMod 2) := by
  simp [chainOf, Finset.sum_apply, Finset.sum_boole]

/-- The chain of a cycle is a cycle of the older part of the library, and conversely. -/
theorem Corresponds.isCycle_iff (hK : IsPseudomanifold K)
    {Q : (tetraComplexOf hK.finite_faces).Pattern} (h : P.Corresponds Q)
    (A : Finset (Finset V × Finset V × ℤ)) :
    P.IsCycle A ↔ chainOf A ∈ Q.cycles := by
  have hinc : ∀ F x, Q.IsIncidence F x ↔ IsRimPoint K P.points F x := fun F x => by
    rw [isRimPoint_iff hK, ← h.pts_eq]
    rfl
  have hsum : (∀ a ∈ A, IsRimPoint K P.points a.1 a.2) → ∀ x,
      Canon.TetraComplex.Pattern.boundary (K := tetraComplexOf hK.finite_faces) (chainOf A) x =
        ({a ∈ A | a.2 = x}.card : ZMod 2) := by
    intro hA x
    show ∑ F ∈ (tetraComplexOf hK.finite_faces).trianglesAt x.1, chainOf A F x = _
    simp only [chainOf, Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun F _ => (F, x)) (fun F hF => ?_) (fun _ _ _ _ he => congrArg Prod.fst he)
      fun a ha => ?_
    · simp only [mem_filter] at hF
      exact mem_filter.2 ⟨hF.2, rfl⟩
    · obtain ⟨haA, rfl⟩ := mem_filter.1 ha
      obtain ⟨hF, -, hxF⟩ := (isRimPoint_iff hK).1 (hA a haA)
      exact ⟨a.1, mem_filter.2 ⟨mem_filter.2 ⟨hF, hxF⟩, haA⟩, rfl⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun F x hn => if_neg fun hm => hn ((hinc F x).2 (h1 _ hm)), fun F x hi => ?_⟩, ?_⟩
    · have hr := (hinc F x).1 hi
      rw [← h.partner_eq F x hr]
      refine if_congr ⟨fun hm => ?_, fun hm => h2 _ hm⟩ rfl rfl
      have := h2 _ hm
      rwa [P.partner_partner F x hr] at this
    · refine LinearMap.mem_ker.2 (funext fun x => ?_)
      rw [hsum h1, Pi.zero_apply]
      exact (h3 x).natCast_zmod_two
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hA : ∀ a ∈ A, IsRimPoint K P.points a.1 a.2 := fun a ha => (hinc a.1 a.2).1 (by
      by_contra hn
      exact one_ne_zero ((chainOf_eq_one.2 ha).symm.trans (h1 a.1 a.2 hn)))
    refine ⟨hA, fun a ha => ?_, fun x => ?_⟩
    · rw [h.partner_eq _ _ (hA a ha)]
      exact chainOf_eq_one.1 ((h2 a.1 a.2 ((hinc _ _).2 (hA a ha))).trans (chainOf_eq_one.2 ha))
    · refine (ZMod.natCast_eq_zero_iff_even).1 ?_
      rw [← hsum hA]
      exact congrFun (LinearMap.mem_ker.1 h3) x

/-- Every chain of the older part of the library is the chain of a set of arc ends. -/
theorem exists_chainOf (hK : IsPseudomanifold K) {Q : (tetraComplexOf hK.finite_faces).Pattern}
    {c : Finset V → Finset V × ℤ → ZMod 2} (hc : c ∈ Q.chains) :
    ∃ A : Finset (Finset V × Finset V × ℤ), chainOf A = c := by
  refine ⟨((tetraComplexOf hK.finite_faces).triangles ×ˢ Q.pts).filter fun a => c a.1 a.2 = 1,
    funext fun F => funext fun x => ?_⟩
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases two (c F x) with h0 | h1
  · simp [chainOf, h0]
  · have hi : Q.IsIncidence F x := by
      by_contra hn
      exact one_ne_zero (h1.symm.trans (hc.1 F x hn))
    simp [chainOf, h1, hi.1, hi.2.1]

/-- Acyclic means the same on both sides. -/
theorem Corresponds.isAcyclic_iff (hK : IsPseudomanifold K)
    {Q : (tetraComplexOf hK.finite_faces).Pattern} (h : P.Corresponds Q) :
    Q.IsAcyclic ↔ P.IsAcyclic := by
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  constructor
  · intro H A hA
    let good : Finset (Finset (Finset V × Finset V × ℤ)) → Prop := fun 𝓑 =>
      ∀ B ∈ 𝓑, P.IsCycle B ∧ ∃ t ∈ K.faces, t.card = 4 ∧ ∀ a ∈ B, a.1 ⊆ t
    obtain ⟨𝓑, h𝓑, he⟩ : ∃ 𝓑, good 𝓑 ∧ chainOf A = ∑ B ∈ 𝓑, chainOf B := by
      have hm := H ((h.isCycle_iff hK A).1 hA)
      simp only [Canon.TetraComplex.Pattern.boundaries, iSup_subtype'] at hm
      refine Submodule.iSup_induction (motive := fun c => ∃ 𝓑, good 𝓑 ∧ c = ∑ B ∈ 𝓑, chainOf B)
        _ hm ?_ ⟨∅, fun B hB => absurd hB (notMem_empty B), rfl⟩ ?_
      · rintro ⟨t, ht⟩ c ⟨hc, hct⟩
        obtain ⟨B, rfl⟩ := exists_chainOf hK hc.1
        refine ⟨{B}, fun B' hB' => ?_, (sum_singleton _ _).symm⟩
        obtain rfl := mem_singleton.1 hB'
        obtain ⟨ht, ht4⟩ := (mem_tets_tetraComplexOf hK.finite_faces).1 ht
        refine ⟨(h.isCycle_iff hK _).2 hc, t, ht, ht4, fun a ha => ?_⟩
        by_contra hn
        exact one_ne_zero ((chainOf_eq_one.2 ha).symm.trans (hct a.1 a.2 hn))
      · rintro c d ⟨𝓒, h𝓒, rfl⟩ ⟨𝓓, h𝓓, rfl⟩
        refine ⟨symmDiff 𝓒 𝓓, fun B hB => ?_, ?_⟩
        · rcases mem_symmDiff.1 hB with ⟨hB, -⟩ | ⟨hB, -⟩
          exacts [h𝓒 B hB, h𝓓 B hB]
        · rw [symmDiff_def, sup_eq_union, sum_union disjoint_sdiff_sdiff,
            ← sum_inter_add_sum_sdiff 𝓒 𝓓, ← sum_inter_add_sum_sdiff 𝓓 𝓒, inter_comm 𝓓 𝓒]
          funext F x
          simp only [Pi.add_apply]
          exact (by decide : ∀ u v w : ZMod 2, u + v + (u + w) = v + w) _ _ _
    refine ⟨𝓑, h𝓑, fun a => ?_⟩
    rw [← ZMod.natCast_eq_one_iff_odd, ← sum_chainOf, ← he, chainOf_eq_one]
  · intro H c hc
    obtain ⟨A, rfl⟩ := exists_chainOf hK hc.1
    obtain ⟨𝓑, h𝓑, hA⟩ := H A ((h.isCycle_iff hK A).2 hc)
    have he : chainOf A = ∑ B ∈ 𝓑, chainOf B := funext fun F => funext fun x => by
      rw [sum_chainOf]
      rcases two ({B ∈ 𝓑 | (F, x) ∈ B}.card : ZMod 2) with h0 | h1
      · rw [h0]
        refine if_neg fun hm => ?_
        have := ZMod.natCast_eq_one_iff_odd.2 ((hA (F, x)).1 hm)
        exact one_ne_zero (this.symm.trans h0)
      · rw [h1]
        exact chainOf_eq_one.2 ((hA (F, x)).2 (ZMod.natCast_eq_one_iff_odd.1 h1))
    rw [he]
    refine Submodule.sum_mem _ fun B hB => ?_
    obtain ⟨hB, t, ht, ht4, hsub⟩ := h𝓑 B hB
    refine le_iSup₂ (f := fun s (_ : s ∈ (tetraComplexOf hK.finite_faces).tets) => Q.cyclesIn s) t
      ((mem_tets_tetraComplexOf _).2 ⟨ht, ht4⟩) ⟨(h.isCycle_iff hK B).1 hB, fun F x hF => ?_⟩
    exact if_neg fun hm => hF (hsub _ hm)

/-- An acyclic pattern on a pseudomanifold has a reduced acyclic pattern below it, with the parity
kept on every edge. -/
theorem exists_reduction (hK : IsPseudomanifold K) (P : ArcPattern K) (hP : P.IsAcyclic) :
    ∃ Q : ArcPattern K, Q.IsReduced ∧ Q.IsAcyclic ∧ Q.weight ≤ P.weight ∧
      (¬ P.IsReduced → Q.weight < P.weight) ∧
        ∀ m : Finset V, ∃ j : ℕ, Q.count m + 2 * j = P.count m := by
  obtain ⟨P', hP'⟩ := exists_corresponds hK P
  obtain ⟨Q', hr, ha, hw, hlt, hm⟩ := Canon.TetraComplex.Pattern.exists_isReduced
    hK.isPseudoManifold ((hP'.isAcyclic_iff hK).2 hP)
  obtain ⟨Q, hQ⟩ := exists_corresponds_of_pattern hK Q'
  simp only [Canon.TetraComplex.Pattern.weight, hP'.pts_eq, hQ.pts_eq,
    hP'.isReduced_iff hK] at hw hlt
  refine ⟨Q, (hQ.isReduced_iff hK).1 hr, (hQ.isAcyclic_iff hK).1 ha, hw, hlt, fun m => ?_⟩
  obtain ⟨j, hj⟩ := hm {m}
  refine ⟨j, ?_⟩
  simpa [Canon.TetraComplex.Pattern.countOn, count, hP'.pts_eq, hQ.pts_eq] using hj

end ArcPattern

end Export

end
