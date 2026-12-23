/-
Bordisms of complexes from triangulations of manifolds with labelled strata.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Gluing
import Canon.Lemmas.DefectTQFT.Bord.Gluing
import Canon.Lemmas.DefectTQFT.Bord.SphereCone
import Canon.Lemmas.DefectTQFT.Polyhedral.Refinement
import Canon.Lemmas.DefectTQFT.SmoothBord.Triangulation
import Canon.Lemmas.DefectTQFT.SmoothBord.TwoCofaces
import Canon.Lemmas.DefectTQFT.SmoothSphere.NewLabels

/-!
# Bordisms of complexes from triangulations

A triangulation of a bordism with labelled strata, with constant labels on open simplices and with
the ends as subcomplexes, is one by a bordism of labelled complexes.

## Main results

* `TriangulationB.exists_isLabelledTriangulation`: from a triangulation to a labelled complex.
* `DefectTQFT.StratifiedComplex.IsLabelledTriangulation.exists_restrict`: closed parts.
* `DefectTQFT.Prebordism.exists_complexes`: a bordism and its ends.
* `DefectTQFT.Prebordism.isTriangulation_of_sub`: bordisms of complexes.
-/

open Set Topology AbstractSimplicialComplex
open DefectTQFT DefectTQFT.StratifiedComplex OrientedStratified
open FurtherTheory.PointDefects (support_eq_of_faces)

universe u v w

/-- The simplices of a triangulation form a complex with the same points. -/
theorem TriangulationB.exists_complex {X : Type w} [TopologicalSpace X] (T : TriangulationB X) :
    ∃ (P : StratifiedComplex (bulkLabels.{u} T.numVertices) 0) (h : P.Space ≃ₜ X),
      (∀ s, s ∈ P.faces ↔ ∃ t ∈ T.faces, t.map Fin.valEmbedding = s) ∧
        ∀ x (i : Fin T.numVertices), (h.symm x).1 i = (T.toHomeomorph.symm x).1 i := by
  classical
  let P : StratifiedComplex (bulkLabels.{u} T.numVertices) 0 :=
    { label := fun s => if ∃ t ∈ T.faces, t.map Fin.valEmbedding = s then
        some ⟨Fin.last _, ⟨⟨⟩, rfl⟩⟩ else none
      label_empty := if_neg fun ⟨t, ht, h⟩ =>
        (T.nonempty_of_mem t ht).ne_empty (Finset.map_eq_empty.1 h)
      finite_faces := by
        refine (finite_range fun t : Finset (Fin T.numVertices) => t.map Fin.valEmbedding).subset
          fun s hs => ?_
        by_contra h
        rw [mem_ofPred_eq, if_neg fun ⟨t, _, ht⟩ => h ⟨t, ht⟩] at hs
        simp at hs
      isSome_of_subset := fun s t hs hts ht => by
        by_cases h : ∃ t ∈ T.faces, t.map Fin.valEmbedding = s
        · obtain ⟨r, hr, rfl⟩ := h
          obtain ⟨q, hq, rfl⟩ := Finset.subset_map_iff.1 hts
          rw [if_pos ⟨q, T.down_closed r hr q hq (Finset.map_nonempty.1 ht), rfl⟩]
          rfl
        · rw [if_neg h] at hs
          simp at hs
      card_le := fun s x hx => by
        split_ifs at hx with h
        · obtain ⟨t, -, rfl⟩ := h
          rw [← Option.some_inj.1 hx, Finset.card_map]
          have := t.card_le_univ
          simp only [Fintype.card_fin] at this
          simp only [Fin.val_last]
          omega
      orient := 1
      orient_eq_one := fun _ _ => rfl }
  have hP (s) : s ∈ P.faces ↔ ∃ t ∈ T.faces, t.map Fin.valEmbedding = s := by
    rw [mem_faces]
    show (ite _ _ _ : Option _).isSome ↔ _
    split_ifs with h <;> simp [h]
  let ext (y : Fin T.numVertices → ℝ) (v : ℕ) : ℝ := if h : v < T.numVertices then y ⟨v, h⟩ else 0
  have hext (y) (i : Fin T.numVertices) : ext y i = y i := dif_pos i.2
  have hext' (y) {v : ℕ} (hv : v ∉ Finset.univ.map Fin.valEmbedding) : ext y v = 0 :=
    dif_neg fun h => hv (Finset.mem_map_of_mem _ (Finset.mem_univ (⟨v, h⟩ : Fin T.numVertices)))
  have hmem (x : P.Space) : (fun i : Fin T.numVertices => x.1 i) ∈ T.complex.stdRealization := by
    obtain ⟨t, ht, hts⟩ := (hP _).1 x.2.2.2.1
    have h0 (i : Fin T.numVertices) (hi : i ∉ t) : x.1 i = 0 := by
      by_contra h
      have := (ne_zero_iff_mem_support x _).1 h
      rw [← hts] at this
      exact hi ((Finset.mem_map' _).1 this)
    refine mem_iUnion₂.2 ⟨t, ht, ⟨fun i => x.2.1 i, ?_⟩, h0⟩
    rw [← sum_eq_one P x (subset_vertexFinset x.2.2.2.1) subset_rfl, ← hts, Finset.sum_map]
    exact (Finset.sum_subset (Finset.subset_univ t) fun i _ hi => h0 i hi).symm
  have hmem' (y : T.complex.stdRealization) : ext y.1 ∈ P.points := by
    obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 y.2
    refine mem_points_of_mem_faces ((hP _).2 ⟨t, ht, rfl⟩) (fun v => ?_) (fun v hv => ?_) ?_
    · by_cases h : v < T.numVertices
      exacts [(hy.1.1 ⟨v, h⟩).trans_eq (hext y.1 ⟨v, h⟩).symm, (dif_neg h : ext y.1 v = 0).ge]
    · by_cases h : v < T.numVertices
      exacts [(hext y.1 ⟨v, h⟩).trans (hy.2 _ fun h' => hv (Finset.mem_map_of_mem _ h')), dif_neg h]
    · rw [Finset.sum_map, ← hy.1.2]
      exact (Finset.sum_congr rfl fun i _ => hext _ i).trans
        (Finset.sum_subset (Finset.subset_univ t) fun i _ hi => hy.2 i hi)
  let h : P.Space ≃ₜ T.complex.stdRealization :=
    { toFun := fun x => ⟨_, hmem x⟩
      invFun := fun y => ⟨_, hmem' y⟩
      left_inv := fun x => Subtype.ext (funext fun v => by
        by_cases h : v < T.numVertices
        · exact dif_pos h
        · refine (dif_neg h).trans (x.2.2.1 v fun hv => h ?_).symm
          obtain ⟨t, -, ht⟩ := (hP _).1 (mem_vertexFinset.1 hv)
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (ht.ge (Finset.mem_singleton_self v))
          exact i.2)
      right_inv := fun y => Subtype.ext (funext fun i => hext _ i)
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact (continuous_apply i.val).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
        by_cases h : v < T.numVertices
        · simp only [ext, dif_pos h]
          exact (continuous_apply _).comp continuous_subtype_val
        · simp only [ext, dif_neg h]
          exact continuous_const }
  exact ⟨P, h.trans T.toHomeomorph, hP, fun x i => hext _ i⟩

/-- **Triangulations of labelled manifolds.**  A triangulation with constant labels on the open
simplices is a complex with labels and signs. -/
theorem TriangulationB.exists_isLabelledTriangulation {X : Type w} [TopologicalSpace X]
    (T : TriangulationB X) {n d c : ℕ} {L : Fin (n + 1) → Type u} {C : ∀ j, Set (Fin j → ℝ)}
    {S : Stratification C d X} {k : X → Σ i, L i}
    (hk : ∀ x, ∃ j, j + c = ((k x).1 : ℕ) ∧ x ∈ S.stratum j)
    (hT : T.InStrata fun l => {x | k x = l}) :
    ∃ (K : StratifiedComplex L c) (h : K.Space ≃ₜ X), K.IsLabelledTriangulation S k h ∧
      (∀ x (i : Fin T.numVertices), (h.symm x).1 i = (T.toHomeomorph.symm x).1 i) ∧
        ∀ s ∈ K.faces, ∃ t ∈ T.faces,
          ∀ x, K.support x.1 = s → (T.toHomeomorph.symm (h x)).1 ∈ openSimplex t := by
  obtain ⟨P, φ, hP, hφ⟩ := T.exists_complex
  have key (s) (hs : s ∈ P.faces) : ∃ t ∈ T.faces,
      ∀ x, P.support x.1 = s → (T.toHomeomorph.symm (φ x)).1 ∈ openSimplex t := by
    obtain ⟨t, ht, rfl⟩ := (hP s).1 hs
    refine ⟨t, ht, fun x hx => ?_⟩
    have h1 (i) : (T.toHomeomorph.symm (φ x)).1 i = x.1 i := by
      rw [← hφ, φ.symm_apply_apply]
    have h2 (i : Fin T.numVertices) : i ∈ t ↔ x.1 i ≠ 0 := by
      rw [ne_zero_iff_mem_support, hx]
      exact (Finset.mem_map' _).symm
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rw [h1]
      exact not_not.1 (mt (h2 i).2 hi)
    · rw [h1]
      exact (x.2.1 _).lt_of_ne' ((h2 i).1 hi)
    · have := sum_eq_one P x (subset_vertexFinset x.2.2.2.1) subset_rfl
      rw [hx, Finset.sum_map] at this
      exact (Finset.sum_congr rfl fun i _ => h1 i).trans this
  obtain ⟨K, hK, hh⟩ := exists_isLabelledTriangulation_of_support_eq (φ := φ) hk fun x y hxy => by
    obtain ⟨t, ht, hs⟩ := key _ x.2.2.2.1
    obtain ⟨l, hl⟩ := hT t ht
    exact (hl _ (hs x rfl)).trans (hl _ (hs y hxy.symm)).symm
  refine ⟨K, _, hh, fun x i => hφ x i, fun s hs => ?_⟩
  obtain ⟨t, ht, h⟩ := key s (hK ▸ hs)
  exact ⟨t, ht, fun x hx => h (congrSpace hK x) ((support_eq_of_faces hK _).symm.trans hx)⟩

namespace DefectTQFT

namespace StratifiedComplex

variable {n c c' : ℕ} {L : Fin (n + 1) → Type v} {P : StratifiedComplex L c} {X Y : Type w}
  [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed part of a triangulated space that is a union of open simplices is triangulated by a
subcomplex. -/
theorem exists_sub_of_isClosedEmbedding {j : Y → X} (hj : IsClosedEmbedding j) (φ : P.Space ≃ₜ X)
    (h : ∀ x y : P.Space, P.support x.1 = P.support y.1 → φ x ∈ range j → φ y ∈ range j) :
    ∃ (R : StratifiedComplex L c) (s : Sub R P) (ψ : R.Space ≃ₜ Y),
      ∀ x, j (ψ x) = φ (s.point x) := by
  let R : StratifiedComplex L c := P.restrict
    (fun s => ∃ x : P.Space, P.support x.1 = s ∧ φ x ∈ range j) (by
      rintro _ t hs ⟨x, rfl, hx⟩ hts ht
      obtain ⟨y, rfl⟩ := exists_support_eq (P.isSome_of_subset hs hts ht)
      refine ⟨y, rfl, (hj.isClosed_range.preimage φ.continuous).closure_subset
        (mem_closure_iff_frequently.2 ((frequently_support_eq hs hts).mono fun z hz => ?_))⟩
      exact h x z hz.symm hx)
  have s : Sub R P := sub_restrict _ _ _
  have hR (y : Y) : ∃ x : R.Space, s.point x = φ.symm (j y) := by
    have h1 : P.support (φ.symm (j y)).1 ∈ R.faces := mem_faces_restrict.2
      ⟨(φ.symm (j y)).2.2.2.1, _, rfl, by rw [φ.apply_symm_apply]; exact mem_range_self y⟩
    exact ⟨⟨_, s.mem_points_of_support (φ.symm (j y)) h1 subset_rfl⟩, rfl⟩
  choose f hf using hR
  have hφ (y : Y) : φ (s.point (f y)) = j y := by rw [hf, φ.apply_symm_apply]
  let e : Y ≃ R.Space := .ofBijective f
    ⟨fun y z hyz => hj.injective (by rw [← hφ, ← hφ, hyz]), fun x => by
      obtain ⟨hx, y, hy, hyj⟩ := mem_faces_restrict.1 x.2.2.2.1
      obtain ⟨z, hz⟩ := h y (s.point x) (hy.trans (s.support_point x).symm) hyj
      exact ⟨z, s.injective_point (φ.injective ((hφ z).trans hz))⟩⟩
  have he : IsInducing e := by
    have h1 : IsInducing (Subtype.val ∘ e) := by
      convert IsInducing.subtypeVal.comp (φ.symm.isInducing.comp hj.isInducing) using 1
      exact funext fun y => congrArg Subtype.val (hf y)
    exact .of_comp (continuous_induced_rng.2 h1.continuous) continuous_subtype_val h1
  refine ⟨R, s, (e.toHomeomorphOfIsInducing he).symm, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  exact (congrArg j (e.symm_apply_apply y)).trans (hφ y).symm

/-- **Triangulations of closed parts.**  A triangulation of a labelled manifold restricts to one of
a closed part that is a union of open simplices and a labelled manifold itself. -/
theorem IsLabelledTriangulation.exists_restrict {C C' : ∀ j, Set (Fin j → ℝ)} {d d' : ℕ}
    {S : Stratification C d X} {S' : Stratification C' d' Y} {k : X → Σ i, L i} {h : P.Space ≃ₜ X}
    (hh : P.IsLabelledTriangulation S k h) {j : Y → X} (hj : IsClosedEmbedding j)
    (hs : ∀ x y : P.Space, P.support x.1 = P.support y.1 → h x ∈ range j → h y ∈ range j)
    (hk : ∀ y, ∃ i, i + c' = ((k (j y)).1 : ℕ) ∧ y ∈ S'.stratum i) :
    ∃ (K : StratifiedComplex L c') (a : K.Space ≃ₜ Y),
      K.IsLabelledTriangulation S' (fun y => k (j y)) a ∧ (∀ x, (h.symm (j (a x))).1 = x.1) ∧
        ∀ s ∈ K.faces, P.label s = K.label s := by
  obtain ⟨R, s, ψ, hψ⟩ := exists_sub_of_isClosedEmbedding hj h hs
  have hl (x : R.Space) : R.labelAt x = some (k (j (ψ x))) := by
    rw [← s.labelAt_point, hh.labelAt_eq, hψ]
  obtain ⟨K, hK, ht⟩ := exists_isLabelledTriangulation_of_support_eq (P := R) (φ := ψ) hk
    fun x y hxy => Option.some_inj.1 ((hl x).symm.trans ((congrArg R.label hxy).trans (hl y)))
  have hx (x : K.Space) : (h.symm (j (((congrSpace hK).trans ψ) x))).1 = x.1 :=
    (congrArg (fun z => (h.symm z).1) (hψ _)).trans (congrArg Subtype.val (h.symm_apply_apply _))
  refine ⟨K, _, ht, hx, fun t ht' => ?_⟩
  obtain ⟨x, rfl⟩ := exists_support_eq ht'
  have h1 : P.support (h.symm (j (((congrSpace hK).trans ψ) x))).1 = K.support x.1 := by
    ext v
    rw [← ne_zero_iff_mem_support, ← ne_zero_iff_mem_support, hx]
  refine (congrArg P.label h1.symm).trans ?_
  exact (hh.labelAt_eq _).trans ((congrArg (fun z => some (k z)) (h.apply_symm_apply _)).trans
    (ht.labelAt_eq x).symm)

end StratifiedComplex

namespace Prebordism

section Complexes

variable {n m : ℕ} {L : Fin (n + 1) → Type v} {X Y : LabelledClosed.{w} (Σ i, L i) m}
  {B : LabelledBord X Y}

/-- **Triangulations of bordisms.**  A triangulation with constant labels on the open simplices,
each of which lies inside or outside of each end, is a complex with labels and signs, and so are its
parts at the ends. -/
theorem exists_complexes (T : TriangulationB B.carrier)
    (hB : ∀ x, ∃ i, i + 0 = ((B.label x).1 : ℕ) ∧ x ∈ B.strat.stratum i)
    (hX : ∀ x, ∃ i, i + 1 = ((X.label x).1 : ℕ) ∧ x ∈ X.strat.stratum i)
    (hY : ∀ x, ∃ i, i + 1 = ((Y.label x).1 : ℕ) ∧ x ∈ Y.strat.stratum i)
    (hT : T.InStrata fun l => {x | B.label x = l})
    (hi : T.InStrata fun p => {x | (x ∈ range fun y => B.inCollar.toFun (y, halfLineZero)) = p})
    (ho : T.InStrata fun p => {x | (x ∈ range fun y => B.outCollar.toFun (y, halfLineZero)) = p}) :
    ∃ (W : StratifiedComplex L 0) (h : W.Space ≃ₜ B.carrier) (K K' : StratifiedComplex L 1)
      (a : K.Space ≃ₜ X.carrier) (b : K'.Space ≃ₜ Y.carrier),
      W.IsLabelledTriangulation B.strat B.label h ∧ K.IsLabelledTriangulation X.strat X.label a ∧
        K'.IsLabelledTriangulation Y.strat Y.label b ∧
        (∀ x (i : Fin T.numVertices), (h.symm x).1 i = (T.toHomeomorph.symm x).1 i) ∧
        (∀ x, (h.symm (B.inCollar.toFun (a x, halfLineZero))).1 = x.1) ∧
        (∀ x, (h.symm (B.outCollar.toFun (b x, halfLineZero))).1 = x.1) ∧
        (∀ s ∈ K.faces, W.label s = K.label s) ∧ ∀ s ∈ K'.faces, W.label s = K'.label s := by
  obtain ⟨W, h, hh, hx, hs⟩ := T.exists_isLabelledTriangulation hB hT
  have key {Z : Type w} {j : Z → B.carrier} (hj : T.InStrata fun p => {x | (x ∈ range j) = p})
      (x y : W.Space) (hxy : W.support x.1 = W.support y.1) (hx : h x ∈ range j) :
      h y ∈ range j := by
    obtain ⟨t, ht, hs⟩ := hs _ x.2.2.2.1
    obtain ⟨p, hp⟩ := hj t ht
    exact ((hp _ (hs _ rfl)).trans (hp _ (hs y hxy.symm)).symm).mp hx
  obtain ⟨K, a, ha, hxa, hla⟩ := hh.exists_restrict (S' := X.strat) (c' := 1)
    (Gluing.isClosedEmbedding_inEnd B.toBord) (key hi) fun y => by
      obtain ⟨i, h1, h2⟩ := hX y
      exact ⟨i, h1.trans (congrArg (fun l => (l.1 : ℕ)) (B.label_in (y, halfLineZero)).symm), h2⟩
  obtain ⟨K', b, hb, hxb, hlb⟩ := hh.exists_restrict (S' := Y.strat) (c' := 1)
    (Gluing.isClosedEmbedding_outEnd B.toBord) (key ho) fun y => by
      obtain ⟨i, h1, h2⟩ := hY y
      exact ⟨i, h1.trans (congrArg (fun l => (l.1 : ℕ)) (B.label_out (y, halfLineZero)).symm), h2⟩
  refine ⟨W, h, K, K', a, b, hh, ?_, ?_, hx, hxa, hxb, hla, hlb⟩
  · convert ha using 1
    exact funext fun y => (B.label_in (y, halfLineZero)).symm
  · convert hb using 1
    exact funext fun y => (B.label_out (y, halfLineZero)).symm

end Complexes

variable {n m : ℕ} {D : DefectData.{v} n} {M N : DefectObj D}
  {X Y : LabelledClosed.{w} (Σ i, D.Label i) m} {B : LabelledBord X Y}

/-- **Triangulated bordisms.**  A complex that triangulates a labelled bordism, with subcomplexes
that triangulate the ends, is a bordism of complexes. -/
theorem isTriangulation_of_sub {W : StratifiedComplex D.Label 0} {h : W.Space ≃ₜ B.carrier}
    (hh : W.IsLabelledTriangulation B.strat B.label h) {a : M.complex.Space ≃ₜ X.carrier}
    (ha : ∀ x, (h.symm (B.inCollar.toFun (a x, halfLineZero))).1 = x.1)
    (la : ∀ s ∈ M.complex.faces, W.label s = M.complex.label s)
    {b : N.complex.Space ≃ₜ Y.carrier}
    (hb : ∀ x, (h.symm (B.outCollar.toFun (b x, halfLineZero))).1 = x.1)
    (lb : ∀ s ∈ N.complex.faces, W.label s = N.complex.label s) :
    (mk W id id : Prebordism M N).HasEnds ∧
      (mk W id id : Prebordism M N).IsTriangulation B a b h := by
  refine ⟨⟨Set.injOn_id _, Set.injOn_id _, fun s hs => ?_, fun s hs => ?_, ?_⟩, hh, fun x => ?_,
    fun x => ?_⟩
  · exact (congrArg W.label Finset.image_id).trans (la s hs)
  · exact (congrArg W.label Finset.image_id).trans (lb s hs)
  · rw [Set.image_id, Set.image_id, disjoint_left]
    intro v hv hv'
    exact disjoint_left.1 B.disjoint_range (mem_range_self _) ⟨_, h.symm.injective (Subtype.ext
      ((hb ⟨_, single_mem_points hv'⟩).trans (ha ⟨_, single_mem_points hv⟩).symm))⟩
  · exact (ha x).trans (markPoint_id_space x).symm
  · exact (hb x).trans (markPoint_id_space x).symm

end Prebordism

end DefectTQFT
