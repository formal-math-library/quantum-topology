/-
The weight of a level under sign changes and derived subdivision.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Derived

/-!
# The weight under sign changes and derived subdivision

Signs which are equal wherever the old ones are equal along an edge have no more crossed edges and
no more pieces.  A derived subdivision in which each centre has the sign of a vertex of its face
has no more crossed edges and no more pieces than the subdivision it comes from.

## Main results

* `Canon.Ends.crossedEdges_subset`, `Canon.Ends.pieceCount_le`: changed signs.
* `Canon.Ends.card_crossedEdges_derived_le`, `Canon.Ends.pieceCount_derived_le`: derived
  subdivisions.
* `Canon.Ends.weight_le_of_sameSign`: the weight of changed signs.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The number of pieces of one sign in a set. -/
def pieceCount (K : SimplicialComplex ℝ E) (P : E → ℝ) (A : Set E) [DecidableEq E] : ℕ :=
  Nat.card (Quot fun a b : VertexIn K A ↦ SameSignAdj K P A a b)

/-- The set lies in one of the segments from `v`. -/
def OnSegment (K₀ : SimplicialComplex ℝ E) (v : E) (e : Finset E) : Prop :=
  ∃ s ∈ K₀.faces, v ∈ s ∧ s.card = 2 ∧ (e : Set E) ⊆ convexHull ℝ (s : Set E)

variable [DecidableEq E] {K₀ K : SimplicialComplex ℝ E} {v : E} {P Q Q' : E → ℝ}
  {c : Finset E → E} {hK : K.faces.Finite} {A : Set E}

open Classical in
/-- The crossed edges on the segments from `v`. -/
def crossedEdges (K₀ : SimplicialComplex ℝ E) (v : E) (P : E → ℝ) (hK : K.faces.Finite) :
    Finset (Finset E) :=
  hK.toFinset.filter fun e : Finset E ↦
    e.card = 2 ∧ (∃ a ∈ e, 0 < P a) ∧ (∃ a ∈ e, P a < 0) ∧ OnSegment K₀ v e

/-- The weight in these terms. -/
theorem weight_eq (hK₀ : K₀.faces.Finite) :
    weight K₀ K v P hK₀ hK = toLex ((crossedEdges K₀ v P hK).card,
      ∑ s ∈ hK₀.toFinset.filter (fun s ↦ v ∈ s ∧ s.card = 3),
        pieceCount K P (convexHull ℝ (s : Set E))) := by
  simp only [weight, crossedEdges, pieceCount, OnSegment]
  congr!

omit [DecidableEq E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- An edge with nonzero values is crossed when the two signs differ. -/
theorem exists_pos_and_neg_iff {e : Finset E} (hP : ∀ a ∈ e, P a ≠ 0) :
    ((∃ a ∈ e, 0 < P a) ∧ ∃ a ∈ e, P a < 0) ↔ ∃ a ∈ e, ∃ b ∈ e, ¬ (0 < P a ↔ 0 < P b) := by
  constructor
  · rintro ⟨⟨a, ha, hpa⟩, b, hb, hpb⟩
    exact ⟨a, ha, b, hb, fun h ↦ (h.1 hpa).not_gt hpb⟩
  · rintro ⟨a, ha, b, hb, h⟩
    rcases lt_or_gt_of_ne (hP a ha) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hP b hb) with h2 | h2
    · exact absurd (iff_of_false h1.not_gt h2.not_gt) h
    · exact ⟨⟨b, hb, h2⟩, a, ha, h1⟩
    · exact ⟨⟨a, ha, h1⟩, b, hb, h2⟩
    · exact absurd (iff_of_true h1 h2) h

omit [DecidableEq E] in
/-- Membership among the crossed edges. -/
theorem mem_crossedEdges (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0) {e : Finset E} :
    e ∈ crossedEdges K₀ v P hK ↔ e ∈ K.faces ∧ e.card = 2 ∧ OnSegment K₀ v e ∧
      ∃ a ∈ e, ∃ b ∈ e, ¬ (0 < P a ↔ 0 < P b) := by
  simp only [crossedEdges, Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨he, h2, hp, hn, hs⟩ ↦ ⟨he, h2, hs, (exists_pos_and_neg_iff (hP e he)).1 ⟨hp, hn⟩⟩,
    fun ⟨he, h2, hs, h⟩ ↦
      ⟨he, h2, ((exists_pos_and_neg_iff (hP e he)).2 h).1,
        ((exists_pos_and_neg_iff (hP e he)).2 h).2, hs⟩⟩

omit [DecidableEq E] in
/-- Signs equal where the old ones are equal cross no new edge. -/
theorem crossedEdges_subset (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0)
    (hQ : ∀ s ∈ K.faces, ∀ w ∈ s, Q w ≠ 0)
    (h : ∀ e ∈ K.faces, OnSegment K₀ v e → ∀ a ∈ e, ∀ b ∈ e,
      (0 < P a ↔ 0 < P b) → (0 < Q a ↔ 0 < Q b)) :
    crossedEdges K₀ v Q hK ⊆ crossedEdges K₀ v P hK := fun e he ↦ by
  obtain ⟨he, h2, hs, a, ha, b, hb, hab⟩ := (mem_crossedEdges hQ).1 he
  exact (mem_crossedEdges hP).2 ⟨he, h2, hs, a, ha, b, hb, fun h' ↦ hab (h e he hs a ha b hb h')⟩

omit [DecidableEq E] in
/-- The vertices in a set are finitely many. -/
theorem finite_vertexIn (hK : K.faces.Finite) (A : Set E) : Finite (VertexIn K A) := by
  have : Set.Finite {a : E | ({a} : Finset E) ∈ K.faces ∧ a ∈ A} :=
    (hK.preimage Finset.singleton_injective.injOn).subset fun a ha ↦ ha.1
  exact this.to_subtype

/-- Signs equal where the old ones are equal have no more pieces. -/
theorem pieceCount_le (hK : K.faces.Finite)
    (h : ∀ a b, SameSignAdj K P A a b → (0 < Q a ↔ 0 < Q b)) :
    pieceCount K Q A ≤ pieceCount K P A := by
  have := finite_vertexIn hK A
  refine Nat.card_le_card_of_surjective (Quot.map id fun a b hab ↦
    ⟨hab.1, hab.2.1, hab.2.2.1, h a b hab⟩) fun q ↦ ?_
  obtain ⟨a, rfl⟩ := Quot.exists_rep q
  exact ⟨Quot.mk _ a, rfl⟩

/-- Signs equal where the old ones are equal, and at the ends of one more edge, have fewer
pieces. -/
theorem pieceCount_lt (hK : K.faces.Finite)
    (h : ∀ a b, SameSignAdj K P A a b → (0 < Q a ↔ 0 < Q b)) {a b : E}
    (hab : SameSignAdj K Q A a b) (hne : ¬ (0 < P a ↔ 0 < P b)) :
    pieceCount K Q A < pieceCount K P A := by
  have := finite_vertexIn hK A
  let r := fun x y : VertexIn K A ↦ SameSignAdj K P A x y
  let r' := fun x y : VertexIn K A ↦ SameSignAdj K Q A x y
  let f : Quot r → Quot r' := Quot.map id fun x y hxy ↦
    ⟨hxy.1, hxy.2.1, hxy.2.2.1, h x y hxy⟩
  have hf : Function.Surjective f := fun q ↦ by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact ⟨Quot.mk _ x, rfl⟩
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective f hf) fun he ↦ ?_
  have hbij : Function.Bijective f :=
    hf.bijective_of_nat_card_le (by rw [show Nat.card (Quot r') = _ from he]; rfl)
  have ha : ({a} : Finset E) ∈ K.faces :=
    K.down_closed hab.2.2.1 (by simp) (Finset.singleton_nonempty a)
  have hb : ({b} : Finset E) ∈ K.faces :=
    K.down_closed hab.2.2.1 (by simp) (Finset.singleton_nonempty b)
  have heq : Quot.mk r ⟨a, ha, hab.1⟩ = Quot.mk r ⟨b, hb, hab.2.1⟩ :=
    hbij.1 (Quot.sound (show r' ⟨a, ha, hab.1⟩ ⟨b, hb, hab.2.1⟩ from hab))
  have hinv := congrArg (Quot.lift (fun x : VertexIn K A ↦ (0 < P x : Prop))
    fun x y hxy ↦ propext hxy.2.2.2) heq
  exact hne hinv.to_iff

/-- Signs equal where the old ones are equal along the edges have at most the old weight. -/
theorem weight_le_of_sameSign (hK₀ : K₀.faces.Finite) (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0)
    (hQ : ∀ s ∈ K.faces, ∀ w ∈ s, Q w ≠ 0)
    (h : ∀ e ∈ K.faces, ∀ a ∈ e, ∀ b ∈ e, (0 < P a ↔ 0 < P b) → (0 < Q a ↔ 0 < Q b)) :
    weight K₀ K v Q hK₀ hK ≤ weight K₀ K v P hK₀ hK := by
  rw [weight_eq, weight_eq, Prod.Lex.toLex_le_toLex]
  have h1 := Finset.card_le_card
    (crossedEdges_subset (K₀ := K₀) (v := v) (hK := hK) hP hQ fun e he _ ↦ h e he)
  rcases h1.eq_or_lt with h1 | h1
  · exact .inr ⟨h1, Finset.sum_le_sum fun s _ ↦ pieceCount_le hK fun a b hab ↦
      h {a, b} hab.2.2.1 a (by simp) b (by simp) hab.2.2.2⟩
  · exact .inl h1

variable {hc : IsCentreMap K c}

omit [DecidableEq E] in
/-- A centre in a face of the cone puts its face there. -/
theorem subset_convexHull_of_centre_mem (hsub : IsSubdivision K K₀) (hc : IsCentreMap K c)
    {s t : Finset E} (hs : s ∈ K₀.faces) (ht : t ∈ K.faces)
    (hct : c t ∈ convexHull ℝ (s : Set E)) : (t : Set E) ⊆ convexHull ℝ (s : Set E) := by
  obtain ⟨ρ, hρ, htρ⟩ := hsub.exists_openFace_subset ht
  exact (subset_convexHull ℝ _).trans ((convexHull_subset_of_openFace_subset htρ).trans
    (convexHull_mono (Finset.coe_subset.2 (face_subset_of_mem hρ hs (htρ (hc t ht)) hct))))

omit [DecidableEq E] in
/-- A face of a subdivision on a face of the cone has no more vertices than it. -/
theorem card_le_of_subset_convexHull (hsub : IsSubdivision K K₀) {s t : Finset E}
    (hs : s ∈ K₀.faces) (ht : t ∈ K.faces) (hts : (t : Set E) ⊆ convexHull ℝ (s : Set E)) :
    t.card ≤ s.card := by
  obtain ⟨ρ, hρ, htρ⟩ := hsub.exists_openFace_subset ht
  obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces ht)
  exact (card_le_of_openFace_subset (K.indep ht) htρ).trans (Finset.card_le_card
    (face_subset_of_mem hρ hs (htρ hy) (convexHull_min hts (convex_convexHull ℝ _)
      (openFace_subset_convexHull t hy))))

/-- A derived subdivision with the sign of a vertex at each centre has no more crossed edges. -/
theorem card_crossedEdges_derived_le (hsub : IsSubdivision K K₀)
    (hQ : ∀ s ∈ K.faces, ∀ w ∈ s, Q w ≠ 0) (hQ' : ∀ s ∈ K.faces, Q' (c s) ≠ 0)
    (hsign : ∀ t ∈ K.faces, OnSegment K₀ v t → ∃ a ∈ t, (0 < Q' (c t) ↔ 0 < Q a))
    (hK' : (derived K c hc).faces.Finite) :
    (crossedEdges K₀ v Q' hK').card ≤ (crossedEdges K₀ v Q hK).card := by
  classical
  let φ : Finset E → Finset E := fun b ↦
    insert (c b) (b.filter fun x ↦ ¬ (0 < Q' (c b) ↔ 0 < Q x))
  refine (Finset.card_le_card fun e he ↦ ?_).trans
    (Finset.card_image_le (s := crossedEdges K₀ v Q hK) (f := φ))
  have hne' : ∀ x ∈ (derived K c hc).faces, ∀ w ∈ x, Q' w ≠ 0 := by
    rintro x ⟨C, hC, -, rfl⟩ w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
    exact hQ' t (hC.1 t ht)
  obtain ⟨he, h2, hseg, p, hp, q, hq, hpq⟩ := (mem_crossedEdges hne').1 he
  obtain ⟨C, hC, hCne, rfl⟩ := he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
  -- the smaller face first
  wlog hab : a ⊆ b generalizing a b
  · exact this b hb hq a ha hp (fun h ↦ hpq h.symm) ((hC.2 a ha b hb).resolve_left hab)
  have hne : c a ≠ c b := fun h ↦ hpq (by rw [h])
  have hCeq : C.image c = {c a, c b} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq))
    (by rw [h2, Finset.card_pair hne])).symm
  obtain ⟨s, hs, hvs, hs2, hes⟩ := hseg
  have hsub' : ∀ t ∈ C, (t : Set E) ⊆ convexHull ℝ (s : Set E) := fun t ht ↦
    subset_convexHull_of_centre_mem hsub hc hs (hC.1 t ht)
      (hes (Finset.mem_coe.2 (Finset.mem_image_of_mem c ht)))
  have hseg' : ∀ t ∈ C, OnSegment K₀ v t := fun t ht ↦ ⟨s, hs, hvs, hs2, hsub' t ht⟩
  have hb2 : b.card ≤ 2 := hs2 ▸ card_le_of_subset_convexHull hsub hs (hC.1 b hb) (hsub' b hb)
  have hlt : a.card < b.card := Finset.card_lt_card (hab.ssubset_of_ne fun h ↦ hne (by rw [h]))
  have := (K.nonempty_of_mem_faces (hC.1 a ha)).card_pos
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (show a.card = 1 by omega)
  have hcx : c {x} = x := hc.apply_singleton (hC.1 _ ha)
  obtain ⟨x', hx', hsx⟩ := hsign {x} (hC.1 _ ha) (hseg' _ ha)
  rw [Finset.mem_singleton.1 hx'] at hsx
  obtain ⟨z, hz, hsz⟩ := hsign b (hC.1 b hb) (hseg' b hb)
  have hxb : x ∈ b := Finset.singleton_subset_iff.1 hab
  have hxz : ¬ (0 < Q x ↔ 0 < Q z) := by rwa [← hsx, ← hsz]
  have hbeq : b = {x, z} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hxb (Finset.singleton_subset_iff.2 hz))
    (by rw [Finset.card_pair fun h : x = z ↦ hxz (by rw [h])]; omega)).symm
  refine Finset.mem_image.2 ⟨b, (mem_crossedEdges hQ).2
    ⟨hC.1 b hb, by omega, hseg' b hb, x, hxb, z, hz, hxz⟩, ?_⟩
  have hfilter : b.filter (fun y ↦ ¬ (0 < Q' (c b) ↔ 0 < Q y)) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton, hbeq, Finset.mem_insert]
    rw [← hbeq]
    exact ⟨fun ⟨hy, h⟩ ↦ hy.resolve_right fun h' ↦ h (h' ▸ hsz),
      fun hy ↦ ⟨.inl hy, hy ▸ fun h ↦ hxz (h.symm.trans hsz)⟩⟩
  rw [hCeq]
  simp only [φ, hfilter, hcx]
  exact Finset.pair_comm _ _

/-- A derived subdivision with the sign of a vertex at each centre has no more pieces. -/
theorem pieceCount_derived_le (hK : K.faces.Finite) (hsub : IsSubdivision K K₀) {s : Finset E}
    (hs : s ∈ K₀.faces)
    (hsign : ∀ t ∈ K.faces, (t : Set E) ⊆ convexHull ℝ (s : Set E) →
      ∃ a ∈ t, (0 < Q' (c t) ↔ 0 < Q a)) :
    pieceCount (derived K c hc) Q' (convexHull ℝ (s : Set E)) ≤
      pieceCount K Q (convexHull ℝ (s : Set E)) := by
  set A := convexHull ℝ (s : Set E)
  have := finite_vertexIn hK A
  have hvert : ∀ a : VertexIn K A, ({(a : E)} : Finset E) ∈ (derived K c hc).faces := fun a ↦
    singleton_mem_derived.2 ⟨{(a : E)}, a.2.1, hc.apply_singleton a.2.1⟩
  let r' := fun x y : VertexIn (derived K c hc) A ↦ SameSignAdj (derived K c hc) Q' A x y
  let ι : VertexIn K A → Quot r' := fun a ↦ Quot.mk r' ⟨a, hvert a, a.2.2⟩
  -- a centre is joined to each vertex of its face of the same sign
  have hjoin : ∀ t (ht : t ∈ K.faces) (htA' : (t : Set E) ⊆ A) a (ha : a ∈ t) (htA : c t ∈ A),
      (0 < Q' (c t) ↔ 0 < Q a) → ι ⟨a, K.down_closed ht (Finset.singleton_subset_iff.2 ha)
        (Finset.singleton_nonempty a), htA' (Finset.mem_coe.2 ha)⟩ =
        Quot.mk r' ⟨c t, singleton_mem_derived.2 ⟨t, ht, rfl⟩, htA⟩ := by
    intro t ht htA' a ha htA hiff
    have ha1 : ({a} : Finset E) ∈ K.faces :=
      K.down_closed ht (Finset.singleton_subset_iff.2 ha) (Finset.singleton_nonempty a)
    have haA : a ∈ A := htA' (Finset.mem_coe.2 ha)
    obtain ⟨a', ha', hsa⟩ := hsign {a} ha1 (by simpa using haA)
    rw [Finset.mem_singleton.1 ha', hc.apply_singleton ha1] at hsa
    exact Quot.sound ⟨haA, htA, by
      simpa [hc.apply_singleton ha1] using
        pair_mem_derived (hc := hc) ha1 ht (.inl (Finset.singleton_subset_iff.2 ha)),
      hsa.trans hiff.symm⟩
  refine Nat.card_le_card_of_surjective (Quot.lift ι ?_) fun q ↦ ?_
  · rintro a b ⟨ha, hb, hab, hiff⟩
    have habA : (({(a : E), (b : E)} : Finset E) : Set E) ⊆ A := by
      simp [Set.insert_subset_iff, ha, hb]
    obtain ⟨z, hz, hsz⟩ := hsign _ hab habA
    have htA : c {(a : E), (b : E)} ∈ A :=
      convexHull_min habA (convex_convexHull ℝ _) (openFace_subset_convexHull _ (hc _ hab))
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact (hjoin _ hab habA a (by simp) htA hsz).trans
        (hjoin _ hab habA b (by simp) htA (hsz.trans hiff)).symm
    · rw [Finset.mem_singleton.1 hz] at hsz
      exact (hjoin _ hab habA a (by simp) htA (hsz.trans hiff.symm)).trans
        (hjoin _ hab habA b (by simp) htA hsz).symm
  · obtain ⟨⟨y, hy, hyA⟩, rfl⟩ := Quot.exists_rep q
    obtain ⟨t, ht, rfl⟩ := singleton_mem_derived.1 hy
    have htA := subset_convexHull_of_centre_mem hsub hc hs ht hyA
    obtain ⟨z, hz, hsz⟩ := hsign t ht htA
    exact ⟨Quot.mk _ _, hjoin t ht htA z hz hyA hsz⟩

end Canon.Ends
