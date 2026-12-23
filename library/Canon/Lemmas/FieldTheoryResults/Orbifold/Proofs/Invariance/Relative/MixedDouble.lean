/-
The double of two triangulations of a space that agree on a full part.
-/
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.Realization
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# The mixed double

Two triangulations `T`, `S` of a space which have one triangulation on a subset, as a full
subcomplex of both, glue along it to a complex on the vertices of both.  Its realisation is two
copies of the space glued along the subset.  The sum of the coordinates at the vertices of `S`
alone less those at the vertices of `T` alone is linear, of one sign on each face, and cuts the
realisation into the two copies, its zeros being the subset.

## Main definitions

* `FieldTheoryResults.Orbifold.BoundaryMatch`: two triangulations equal on a full part.
* `FieldTheoryResults.Orbifold.MixedDouble`: numberings of the vertices of both for the glued complex.
* `FieldTheoryResults.Orbifold.MixedDouble.heightFun`: the function cutting the copies apart.

## Main results

* `FieldTheoryResults.Orbifold.MixedDouble.fst_eq_snd_iff`: the copies meet in the subset.
* `FieldTheoryResults.Orbifold.MixedDouble.range_fstPoint`, `range_sndPoint`: the copies are the parts of
  either sign.
-/

open Set Function Topology AbstractSimplicialComplex TriangulationB

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {X : Type} [TopologicalSpace X]

/-- Two triangulations of a space that carry the same triangulation of the subset `B` as full
subcomplexes, the vertices there being `left` and `right`. -/
structure BoundaryMatch (T S : TriangulationB X) (B : Set X) where
  /-- The number of common vertices. -/
  card : ℕ
  /-- The common vertices in the first. -/
  left : Fin card ↪ Fin T.numVertices
  /-- The common vertices in the second. -/
  right : Fin card ↪ Fin S.numVertices
  /-- The common faces are the same. -/
  mem_iff : ∀ s : Finset (Fin card), s.image left ∈ T.faces ↔ s.image right ∈ S.faces
  /-- The subset in the first: the points supported on the common vertices. -/
  mem_left : ∀ y : T.complex.stdRealization, T.toHomeomorph y ∈ B ↔
    ∀ i, (y : Fin T.numVertices → ℝ) i ≠ 0 → i ∈ range left
  /-- The subset in the second. -/
  mem_right : ∀ y : S.complex.stdRealization, S.toHomeomorph y ∈ B ↔
    ∀ i, (y : Fin S.numVertices → ℝ) i ≠ 0 → i ∈ range right
  /-- Points with the same common coordinates are the same point. -/
  apply_eq : ∀ (y : T.complex.stdRealization) (z : S.complex.stdRealization),
    (∀ i, (y : Fin T.numVertices → ℝ) i ≠ 0 → i ∈ range left) →
    (∀ i, (z : Fin S.numVertices → ℝ) i ≠ 0 → i ∈ range right) →
    (∀ u, (y : Fin T.numVertices → ℝ) (left u) = (z : Fin S.numVertices → ℝ) (right u)) →
    T.toHomeomorph y = S.toHomeomorph z

variable {T S : TriangulationB X} {B : Set X}

/-- The match of the same triangulations the other way round. -/
def BoundaryMatch.symm (D : BoundaryMatch T S B) : BoundaryMatch S T B where
  card := D.card
  left := D.right
  right := D.left
  mem_iff s := (D.mem_iff s).symm
  mem_left := D.mem_right
  mem_right := D.mem_left
  apply_eq y z hy hz h := (D.apply_eq z y hz hy fun u => (h u).symm).symm

/-- A match of the second triangulation with itself. -/
def BoundaryMatch.diag (D : BoundaryMatch T S B) : BoundaryMatch S S B where
  card := D.card
  left := D.right
  right := D.right
  mem_iff _ := Iff.rfl
  mem_left := D.mem_right
  mem_right := D.mem_right
  apply_eq y z hy hz h := congrArg S.toHomeomorph <| Subtype.ext <| funext fun i => by
    by_cases hi : i ∈ range D.right
    · obtain ⟨u, rfl⟩ := hi
      exact h u
    · rw [show (y : Fin S.numVertices → ℝ) i = 0 from by_contra fun h0 => hi (hy i h0),
        show (z : Fin S.numVertices → ℝ) i = 0 from by_contra fun h0 => hi (hz i h0)]

/-- A numbering of the vertices of both triangulations which identifies exactly the common
ones. -/
structure MixedDouble (D : BoundaryMatch T S B) where
  /-- The number of vertices. -/
  card : ℕ
  /-- The vertices of the first. -/
  fst : Fin T.numVertices ↪ Fin card
  /-- The vertices of the second. -/
  snd : Fin S.numVertices ↪ Fin card
  /-- The common vertices are identified. -/
  fst_left : ∀ u, fst (D.left u) = snd (D.right u)
  /-- No others are. -/
  eq_imp : ∀ {i j}, fst i = snd j → ∃ u, D.left u = i ∧ D.right u = j
  /-- There are no further vertices. -/
  cover : ∀ k, k ∈ range fst ∨ k ∈ range snd

namespace MixedDouble

/-- Such a numbering exists. -/
theorem nonempty (D : BoundaryMatch T S B) : Nonempty (MixedDouble D) := by
  classical
  let C := {j : Fin S.numVertices // j ∉ range D.right}
  let e := Fintype.equivFin (Fin T.numVertices ⊕ C)
  let g : Fin S.numVertices → Fin T.numVertices ⊕ C := fun j =>
    if h : j ∈ range D.right then Sum.inl (D.left h.choose) else Sum.inr ⟨j, h⟩
  have hg : ∀ u, g (D.right u) = Sum.inl (D.left u) := fun u => by
    have h : D.right u ∈ range D.right := mem_range_self u
    simp only [g, dif_pos h]
    rw [D.right.injective h.choose_spec]
  have hinl : ∀ i j, Sum.inl i = g j → ∃ u, D.left u = i ∧ D.right u = j := fun i j he => by
    by_cases h : j ∈ range D.right
    · exact ⟨h.choose, (Sum.inl_injective (he.trans (dif_pos h))).symm, h.choose_spec⟩
    · exact absurd (he.trans (dif_neg h)) Sum.inl_ne_inr
  have hginj : Injective g := fun j j' he => by
    by_cases h : j ∈ range D.right
    · obtain ⟨u, rfl⟩ := h
      obtain ⟨w, hw, hw'⟩ := hinl _ j' ((hg u).symm.trans he)
      rw [← hw', D.left.injective hw]
    · by_cases h' : j' ∈ range D.right
      · obtain ⟨u, rfl⟩ := h'
        obtain ⟨w, -, hw'⟩ := hinl _ j ((hg u).symm.trans he.symm)
        exact absurd ⟨w, hw'⟩ h
      · simp only [g, dif_neg h, dif_neg h'] at he
        exact congrArg Subtype.val (Sum.inr_injective he)
  exact ⟨{
    card := _
    fst := ⟨fun i => e (Sum.inl i), e.injective.comp Sum.inl_injective⟩
    snd := ⟨fun j => e (g j), e.injective.comp hginj⟩
    fst_left := fun u => congrArg e (hg u).symm
    eq_imp := fun {i j} h => hinl i j (e.injective h)
    cover := fun k => by
      rcases hk : e.symm k with i | ⟨j, hj⟩
      · exact Or.inl ⟨i, e.eq_symm_apply.1 hk.symm⟩
      · refine Or.inr ⟨j, ?_⟩
        show e (g j) = k
        rw [show g j = Sum.inr ⟨j, hj⟩ from dif_neg hj, ← hk, e.apply_symm_apply] }⟩

variable {D : BoundaryMatch T S B} (A : MixedDouble D)

open Classical in
/-- The glued complex. -/
def complex : AbstractSimplicialComplex (Fin A.card) where
  faces := {s | (∃ t ∈ T.faces, t.image A.fst = s) ∨ ∃ t ∈ S.faces, t.image A.snd = s}
  isRelLowerSet_faces := by
    have key : ∀ {m : ℕ} {R : Set (Finset (Fin m))} (φ : Fin m ↪ Fin A.card),
        (∀ t ∈ R, ∀ t', t' ⊆ t → t'.Nonempty → t' ∈ R) → ∀ t ∈ R, ∀ s ⊆ t.image φ, s.Nonempty →
          ∃ t' ∈ R, t'.image φ = s := fun φ hR t ht s hs hne => by
      obtain ⟨t', htt', rfl⟩ := Finset.subset_image_iff.1 hs
      exact ⟨t', hR t ht t' htt' (Finset.image_nonempty.1 hne), rfl⟩
    rintro s (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨(T.nonempty_of_mem t ht).image _,
        fun s hs hne => Or.inl (key A.fst T.down_closed t ht s hs hne)⟩
    · exact ⟨(S.nonempty_of_mem t ht).image _,
        fun s hs hne => Or.inr (key A.snd S.down_closed t ht s hs hne)⟩
  singleton_mem k := by
    rcases A.cover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨{i}, T.singleton_mem i, Finset.image_singleton _ _⟩
    · exact Or.inr ⟨{j}, S.singleton_mem j, Finset.image_singleton _ _⟩

/-- The glued space. -/
abbrev Space : Type := A.complex.stdRealization

/-- The glued complex in its space of coordinates. -/
def geometricComplex : Geometry.SimplicialComplex ℝ (Fin A.card → ℝ) :=
  (⟨A.card, A.complex, Homeomorph.refl _⟩ :
    Canon.Triangulation A.complex.stdRealization).geometricComplex

/-- Its space is the glued space. -/
theorem space_geometricComplex : A.geometricComplex.space = A.complex.stdRealization :=
  Canon.Triangulation.space_geometricComplex _

/-- It is finite. -/
theorem finite_faces_geometricComplex : A.geometricComplex.faces.Finite :=
  Canon.Triangulation.finite_faces_geometricComplex _

/-- A point of the first copy. -/
def fstPoint (y : T.complex.stdRealization) : A.Space :=
  ⟨extend A.fst y.1 0, by
    classical
    obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 y.2
    exact mem_iUnion₂.2 ⟨_, Or.inl ⟨t, ht, rfl⟩, extend_mem_closedFace A.fst.injective hy⟩⟩

/-- A point of the second copy. -/
def sndPoint (y : S.complex.stdRealization) : A.Space :=
  ⟨extend A.snd y.1 0, by
    classical
    obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 y.2
    exact mem_iUnion₂.2 ⟨_, Or.inr ⟨t, ht, rfl⟩, extend_mem_closedFace A.snd.injective hy⟩⟩

/-- Extension by zero along an embedding is continuous. -/
theorem continuous_extend_zero {m n : ℕ} (φ : Fin m ↪ Fin n) :
    Continuous fun y : Fin m → ℝ => extend φ y (0 : Fin n → ℝ) := by
  refine continuous_pi fun k => ?_
  by_cases h : ∃ i, φ i = k
  · obtain ⟨i, rfl⟩ := h
    exact (continuous_apply i).congr fun y => (φ.injective.extend_apply y 0 i).symm
  · exact continuous_const.congr fun y => (extend_apply' y (0 : Fin n → ℝ) k h).symm

/-- The first copy is embedded. -/
theorem isClosedEmbedding_fstPoint : IsClosedEmbedding A.fstPoint :=
  (((continuous_extend_zero A.fst).comp continuous_subtype_val).subtype_mk _).isClosedEmbedding
    fun y z h => Subtype.ext <| funext fun i => by
      have := congrFun (congrArg Subtype.val h) (A.fst i)
      simpa [fstPoint, A.fst.injective.extend_apply] using this

/-- The second copy is embedded. -/
theorem isClosedEmbedding_sndPoint : IsClosedEmbedding A.sndPoint :=
  (((continuous_extend_zero A.snd).comp continuous_subtype_val).subtype_mk _).isClosedEmbedding
    fun y z h => Subtype.ext <| funext fun i => by
      have := congrFun (congrArg Subtype.val h) (A.snd i)
      simpa [sndPoint, A.snd.injective.extend_apply] using this

/-- Every point is in one of the copies. -/
theorem mem_range_or (x : A.Space) : x ∈ range A.fstPoint ∨ x ∈ range A.sndPoint := by
  classical
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
  have key : ∀ {R : TriangulationB X} (φ : Fin R.numVertices ↪ Fin A.card) (t),
      t ∈ R.faces → t.image φ = s →
      ∃ y : R.complex.stdRealization, extend φ y.1 (0 : Fin A.card → ℝ) = x.1 := fun φ t ht e => by
    subst e
    refine ⟨⟨fun i => x.1 (φ i), mem_iUnion₂.2 ⟨t, ht,
      (comp_mem_closedFace_image φ.injective hx).1⟩⟩, funext fun k => ?_⟩
    by_cases h : ∃ i, φ i = k
    · obtain ⟨i, rfl⟩ := h
      exact φ.injective.extend_apply _ _ i
    · rw [extend_apply' _ _ _ h]
      exact (hx.2 k fun hk => h (let ⟨i, _, e⟩ := Finset.mem_image.1 hk; ⟨i, e⟩)).symm
  rcases hs with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
  · obtain ⟨y, hy⟩ := key A.fst t ht e
    exact Or.inl ⟨y, Subtype.ext hy⟩
  · obtain ⟨y, hy⟩ := key A.snd t ht e
    exact Or.inr ⟨y, Subtype.ext hy⟩

/-- **The copies meet in the subset**, with equal points. -/
theorem fst_eq_snd_iff {x y : X} :
    A.fstPoint (T.toHomeomorph.symm x) = A.sndPoint (S.toHomeomorph.symm y) ↔ x = y ∧ x ∈ B := by
  classical
  set a := T.toHomeomorph.symm x
  set b := S.toHomeomorph.symm y
  have hx : T.toHomeomorph a = x := T.toHomeomorph.apply_symm_apply x
  have hy : S.toHomeomorph b = y := S.toHomeomorph.apply_symm_apply y
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    have hsuppA : ∀ i, (a : Fin T.numVertices → ℝ) i ≠ 0 → i ∈ range D.left := fun i hi => by
      have h1 := congrFun hv (A.fst i)
      simp only [fstPoint, sndPoint, A.fst.injective.extend_apply] at h1
      by_contra hn
      refine hi (h1.trans (extend_apply' _ _ _ fun ⟨j, hj⟩ => ?_))
      obtain ⟨u, hu, -⟩ := A.eq_imp hj.symm
      exact hn ⟨u, hu⟩
    have hsuppB : ∀ i, (b : Fin S.numVertices → ℝ) i ≠ 0 → i ∈ range D.right := fun i hi => by
      have h1 := congrFun hv (A.snd i)
      simp only [fstPoint, sndPoint, A.snd.injective.extend_apply] at h1
      by_contra hn
      refine hi (h1.symm.trans (extend_apply' _ _ _ fun ⟨j, hj⟩ => ?_))
      obtain ⟨u, -, hu⟩ := A.eq_imp hj
      exact hn ⟨u, hu⟩
    have hxy := D.apply_eq a b hsuppA hsuppB fun u => by
      have h1 := congrFun hv (A.fst (D.left u))
      simp only [fstPoint, sndPoint, A.fst.injective.extend_apply] at h1
      rwa [A.fst_left, A.snd.injective.extend_apply] at h1
    rw [hx, hy] at hxy
    exact ⟨hxy, hx ▸ (D.mem_left a).2 hsuppA⟩
  · rintro ⟨rfl, hxB⟩
    have hsuppA := (D.mem_left a).1 (hx.symm ▸ hxB)
    -- the point with the transported coordinates
    obtain ⟨s, hs, ha⟩ := mem_iUnion₂.1 a.2
    let c : Fin S.numVertices → ℝ := extend D.right (fun u => a.1 (D.left u)) 0
    let s₀ := Finset.univ.filter fun u => a.1 (D.left u) ≠ 0
    have himg : s₀.image D.left ⊆ s := fun i hi => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
      exact by_contra fun h => (Finset.mem_filter.1 hu).2 (ha.2 _ h)
    have hne : s₀.Nonempty := by
      by_contra h0
      have h1 := ha.1.2
      rw [Finset.sum_eq_zero fun i _ => by_contra fun hi => ?_] at h1
      · exact zero_ne_one h1
      · obtain ⟨u, rfl⟩ := hsuppA i hi
        exact h0 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hi⟩⟩
    have hc : c ∈ closedFace (s₀.image D.right) := by
      refine extend_mem_closedFace D.right.injective ⟨⟨fun u => ha.1.1 _, ?_⟩, fun u hu => ?_⟩
      · refine Eq.trans ?_ ha.1.2
        rw [← Finset.sum_image (f := (a : Fin T.numVertices → ℝ)) D.left.injective.injOn]
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by_contra fun hne => hi ?_
        obtain ⟨u, rfl⟩ := hsuppA i hne
        exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      · exact by_contra fun h => hu (Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩)
    have hface : s₀.image D.right ∈ S.faces :=
      (D.mem_iff s₀).1 (T.down_closed s hs _ himg (hne.image _))
    let c' : S.complex.stdRealization := ⟨c, mem_iUnion₂.2 ⟨_, hface, hc⟩⟩
    have hcx : S.toHomeomorph c' = x := by
      rw [← hx]
      refine (D.apply_eq a c' hsuppA (fun i hi => ?_) fun u => ?_).symm
      · by_contra hn
        exact hi (show c i = 0 from extend_apply' _ _ _ hn)
      · exact (show c (D.right u) = a.1 (D.left u) from
          D.right.injective.extend_apply _ _ u).symm
    have hbc : b = c' := S.toHomeomorph.injective (hy.trans hcx.symm)
    rw [hbc]
    refine Subtype.ext (funext fun k => ?_)
    simp only [fstPoint, sndPoint, c', c]
    by_cases hk : ∃ i, A.fst i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [A.fst.injective.extend_apply]
      by_cases hi : i ∈ range D.left
      · obtain ⟨u, rfl⟩ := hi
        rw [A.fst_left, A.snd.injective.extend_apply, D.right.injective.extend_apply]
      · rw [show a.1 i = 0 from by_contra fun h => hi (hsuppA i h)]
        refine (extend_apply' (f := ⇑A.snd) _ (0 : Fin A.card → ℝ) (A.fst i)
          fun ⟨j, hj⟩ => ?_).symm
        obtain ⟨u, hu, -⟩ := A.eq_imp hj.symm
        exact hi ⟨u, hu⟩
    · rw [extend_apply' _ _ _ hk]
      by_cases hk' : ∃ j, A.snd j = k
      · obtain ⟨j, rfl⟩ := hk'
        rw [A.snd.injective.extend_apply]
        refine (extend_apply' (f := ⇑D.right) _ (0 : Fin S.numVertices → ℝ) j
          fun ⟨u, hu⟩ => hk ⟨D.left u, ?_⟩).symm
        rw [A.fst_left, hu]
      · rw [extend_apply' _ _ _ hk']

open Classical in
/-- The side of a vertex: positive for those of the second triangulation alone, negative for
those of the first alone. -/
def side (k : Fin A.card) : SignType :=
  if k ∉ range A.fst then 1 else if k ∉ range A.snd then -1 else 0

/-- The side of a vertex of the first triangulation alone is negative, of a common one zero. -/
theorem side_fst (i : Fin T.numVertices) :
    (i ∈ range D.left → A.side (A.fst i) = 0) ∧ (i ∉ range D.left → A.side (A.fst i) = -1) := by
  refine ⟨?_, fun hi => ?_⟩
  · rintro ⟨u, rfl⟩
    rw [side, if_neg (not_not.2 (mem_range_self _)),
      if_neg (not_not.2 ⟨D.right u, (A.fst_left u).symm⟩)]
  · rw [side, if_neg (not_not.2 (mem_range_self _)), if_pos]
    rintro ⟨j, hj⟩
    obtain ⟨u, hu, -⟩ := A.eq_imp hj.symm
    exact hi ⟨u, hu⟩

/-- The side of a vertex of the second triangulation alone is positive, of a common one zero. -/
theorem side_snd (j : Fin S.numVertices) :
    (j ∈ range D.right → A.side (A.snd j) = 0) ∧ (j ∉ range D.right → A.side (A.snd j) = 1) := by
  refine ⟨?_, fun hj => ?_⟩
  · rintro ⟨u, rfl⟩
    rw [side, if_neg (not_not.2 ⟨D.left u, A.fst_left u⟩), if_neg (not_not.2 (mem_range_self _))]
  · rw [side, if_pos]
    rintro ⟨i, hi⟩
    obtain ⟨u, -, hu⟩ := A.eq_imp hi
    exact hj ⟨u, hu⟩

/-- The coordinates at the positive vertices less those at the negative ones. -/
def heightFun : (Fin A.card → ℝ) →ᴬ[ℝ] ℝ :=
  (∑ k, (A.side k : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.card => ℝ) k :
    (Fin A.card → ℝ) →L[ℝ] ℝ).toContinuousAffineMap

/-- Its values. -/
theorem heightFun_apply (x : Fin A.card → ℝ) : A.heightFun x = ∑ k, (A.side k : ℝ) * x k := by
  simp [heightFun]

/-- At a unit vector it is the side. -/
theorem heightFun_unitVertex (k : Fin A.card) :
    A.heightFun (Canon.unitVertex k) = (A.side k : ℝ) := by
  simp [heightFun_apply, Canon.unitVertex_apply]

/-- **It is of one sign on each face.** -/
theorem heightFun_oneSided (s : Finset (Fin A.card → ℝ)) (hs : s ∈ A.geometricComplex.faces) :
    (∀ v ∈ s, 0 ≤ A.heightFun v) ∨ ∀ v ∈ s, A.heightFun v ≤ 0 := by
  classical
  obtain ⟨t, ht, rfl⟩ := (Canon.Triangulation.mem_faces_geometricComplex _).1 hs
  rcases ht with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
  · refine Or.inr fun v hv => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
    rw [heightFun_unitVertex]
    by_cases hi : i ∈ range D.left
    · simp [(A.side_fst i).1 hi]
    · simp [(A.side_fst i).2 hi]
  · refine Or.inl fun v hv => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
    rw [heightFun_unitVertex]
    by_cases hi : i ∈ range D.right
    · simp [(A.side_snd i).1 hi]
    · simp [(A.side_snd i).2 hi]

/-- The height of a point of the first copy. -/
theorem heightFun_fstPoint (y : T.complex.stdRealization) :
    A.heightFun (A.fstPoint y).1 ≤ 0 ∧
      (A.heightFun (A.fstPoint y).1 = 0 ↔ T.toHomeomorph y ∈ B) := by
  classical
  have hy : ∀ i, 0 ≤ (y : Fin T.numVertices → ℝ) i := fun i => by
    obtain ⟨t, -, hy⟩ := mem_iUnion₂.1 y.2
    exact hy.1.1 i
  have hval : A.heightFun (A.fstPoint y).1 =
      ∑ i, (A.side (A.fst i) : ℝ) * (y : Fin T.numVertices → ℝ) i := by
    rw [heightFun_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image A.fst)),
      Finset.sum_image A.fst.injective.injOn]
    · simp [fstPoint, A.fst.injective.extend_apply]
    · intro k _ hk
      simp only [fstPoint]
      rw [extend_apply' _ _ _ fun ⟨i, hi⟩ =>
        hk (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩), Pi.zero_apply, mul_zero]
  have hle : ∀ i ∈ Finset.univ, (A.side (A.fst i) : ℝ) * (y : Fin T.numVertices → ℝ) i ≤ 0 :=
    fun i _ => by
      by_cases hi : i ∈ range D.left
      · simp [(A.side_fst i).1 hi]
      · simp [(A.side_fst i).2 hi, hy i]
  refine ⟨hval ▸ Finset.sum_nonpos hle, ?_⟩
  rw [hval, Finset.sum_eq_zero_iff_of_nonpos hle, D.mem_left y]
  refine ⟨fun h i hi => by_contra fun hn => hi ?_, fun h i _ => ?_⟩
  · simpa [(A.side_fst i).2 hn] using h i (Finset.mem_univ i)
  · by_cases hi : i ∈ range D.left
    · simp [(A.side_fst i).1 hi]
    · simp [show (y : Fin T.numVertices → ℝ) i = 0 from by_contra fun h0 => hi (h i h0)]

/-- The height of a point of the second copy. -/
theorem heightFun_sndPoint (y : S.complex.stdRealization) :
    0 ≤ A.heightFun (A.sndPoint y).1 ∧
      (A.heightFun (A.sndPoint y).1 = 0 ↔ S.toHomeomorph y ∈ B) := by
  classical
  have hy : ∀ i, 0 ≤ (y : Fin S.numVertices → ℝ) i := fun i => by
    obtain ⟨t, -, hy⟩ := mem_iUnion₂.1 y.2
    exact hy.1.1 i
  have hval : A.heightFun (A.sndPoint y).1 =
      ∑ i, (A.side (A.snd i) : ℝ) * (y : Fin S.numVertices → ℝ) i := by
    rw [heightFun_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image A.snd)),
      Finset.sum_image A.snd.injective.injOn]
    · simp [sndPoint, A.snd.injective.extend_apply]
    · intro k _ hk
      simp only [sndPoint]
      rw [extend_apply' _ _ _ fun ⟨i, hi⟩ =>
        hk (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩), Pi.zero_apply, mul_zero]
  have hle : ∀ i ∈ Finset.univ, 0 ≤ (A.side (A.snd i) : ℝ) * (y : Fin S.numVertices → ℝ) i :=
    fun i _ => by
      by_cases hi : i ∈ range D.right
      · simp [(A.side_snd i).1 hi]
      · simp [(A.side_snd i).2 hi, hy i]
  refine ⟨hval ▸ Finset.sum_nonneg hle, ?_⟩
  rw [hval, Finset.sum_eq_zero_iff_of_nonneg hle, D.mem_right y]
  refine ⟨fun h i hi => by_contra fun hn => hi ?_, fun h i _ => ?_⟩
  · simpa [(A.side_snd i).2 hn] using h i (Finset.mem_univ i)
  · by_cases hi : i ∈ range D.right
    · simp [(A.side_snd i).1 hi]
    · simp [show (y : Fin S.numVertices → ℝ) i = 0 from by_contra fun h0 => hi (h i h0)]

/-- **The first copy is the part of height at most zero.** -/
theorem range_fstPoint : range A.fstPoint = {x | A.heightFun x.1 ≤ 0} := by
  refine subset_antisymm (range_subset_iff.2 fun y => (A.heightFun_fstPoint y).1) fun x hx => ?_
  rcases A.mem_range_or x with h | ⟨y, rfl⟩
  · exact h
  have hB := (A.heightFun_sndPoint y).2.1 (le_antisymm hx (A.heightFun_sndPoint y).1)
  refine ⟨T.toHomeomorph.symm (S.toHomeomorph y), ?_⟩
  conv_rhs => rw [← S.toHomeomorph.symm_apply_apply y]
  exact A.fst_eq_snd_iff.2 ⟨rfl, hB⟩

/-- **The second copy is the part of height at least zero.** -/
theorem range_sndPoint : range A.sndPoint = {x | 0 ≤ A.heightFun x.1} := by
  refine subset_antisymm (range_subset_iff.2 fun y => (A.heightFun_sndPoint y).1) fun x hx => ?_
  rcases A.mem_range_or x with ⟨y, rfl⟩ | h
  swap
  · exact h
  have hB := (A.heightFun_fstPoint y).2.1 (le_antisymm (A.heightFun_fstPoint y).1 hx)
  refine ⟨S.toHomeomorph.symm (T.toHomeomorph y), ?_⟩
  conv_rhs => rw [← T.toHomeomorph.symm_apply_apply y]
  exact (A.fst_eq_snd_iff.2 ⟨rfl, hB⟩).symm

end MixedDouble

end FieldTheoryResults.Orbifold
