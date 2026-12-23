/-
The sum of a filling does not see gauge changes at its interior vertices.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.GaugeCompletion
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.VertexLink
import Canon.Lemmas.HQFT.StateSum.Relative.Moves

/-!
# Gauge changes at interior vertices

On the completion of a filling by a ghost cone over its bases a move that replaces an interior
vertex avoids the ghost.  Off the ghost the sum is that of a finite label model, and at degrees
that are flat on the five vertices and agree with those of the bases it satisfies the identities
of the moves.  So the gauge at an interior vertex does not change the sum.

## Main results

* `HQFT.StateSum.Filling.degSum_gaugeDeg_update`: the gauge at an interior vertex.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open StateSum (gaugeDeg IsFlatOn)
open Canon.Bistellar (vertexLink)
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} (φ : FundamentalGroup.Concat X x ≃* G)
  (R : Reps k γ) (F : Filling W m₀ m₁)

namespace Filling

/-- A vertex of a face of the completion is the ghost or a vertex of the filling. -/
theorem le_numVertices_of_mem_completion {s : Finset ℕ}
    (hs : s ∈ (F.completion F.baseComplex).faces) {a : ℕ} (ha : a ∈ s) :
    a ≤ F.T.numVertices := by
  by_contra h
  obtain ⟨t, -, ht⟩ := F.exists_image_eq_of_mem_completion F.baseComplex_le
    (((F.completion F.baseComplex).isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 ha)
      (Finset.singleton_nonempty a)) (by simp; omega)
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (ht ▸ Finset.mem_singleton_self a)
  exact h b.isLt.le

/-- A face of the bases spans a face of the completion with the ghost. -/
theorem insert_mem_completion {s : Finset (Fin F.T.numVertices)}
    (hs : s ∈ F.baseComplex.faces) :
    insert F.T.numVertices (s.image Fin.val) ∈ (F.completion F.baseComplex).faces := by
  refine (insert_mem_coneCompletion (fun h => F.numVertices_notMem_map h
    (Finset.mem_singleton_self F.T.numVertices)) (fun h => ?_)
    ((F.baseComplex.isRelLowerSet_faces hs).1.image _)).2 ⟨s, hs, rfl⟩
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
  exact a.isLt.ne ha

/-- Off the ghost a label of non-zero weight has the degree of its pair, if on pairs of base
vertices this is the degree of the filling. -/
theorem fst_eq_of_natWeight_ne_zero {c₀ : m₀.Col φ R} {c₁ : m₁.Col φ R} {j₀ j : R.Label}
    {a b : ℕ} (ha : a ≠ F.T.numVertices) (hb : b ≠ F.T.numVertices) {g : G}
    (hg : ∀ p q : Fin F.T.numVertices, (p : ℕ) = a → (q : ℕ) = b →
      p ∈ Set.range F.ι₀ ∪ Set.range F.ι₁ → q ∈ Set.range F.ι₀ ∪ Set.range F.ι₁ →
        g = F.deg φ p q)
    (hj : F.natWeight φ R c₀ c₁ j₀ a b g j ≠ 0) : j.1 = g := by
  classical
  unfold natWeight at hj
  by_cases h : ∃ p, F.pairVal p = (a, b)
  swap
  · rw [Function.extend_apply' _ _ _ h, if_neg (by simp [ha, hb])] at hj
    by_contra hne
    exact hj (if_neg hne)
  obtain ⟨⟨p, q⟩, hpq⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
  have hpv : (((p, q) : Fin F.T.numVertices × Fin F.T.numVertices).1.val,
      ((p, q) : Fin F.T.numVertices × Fin F.T.numVertices).2.val) = F.pairVal (p, q) := rfl
  rw [hpv, F.pairVal_injective.extend_apply] at hj
  unfold edgeWeightAt at hj
  by_cases he₀ : ∃ e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      (F.ι₀ e.1.1, F.ι₀ e.1.2) = (p, q)
  · obtain ⟨e, he⟩ := he₀
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hinj : Function.Injective
        fun e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
          (F.ι₀ e.1.1, F.ι₀ e.1.2) :=
      (F.injective₀.prodMap F.injective₀).comp Subtype.val_injective
    rw [hinj.extend_apply] at hj
    obtain rfl : j = m₀.label φ R c₀.1 e := by
      by_contra hne
      exact hj (if_neg hne)
    rw [hg _ _ rfl rfl (Or.inl ⟨_, rfl⟩) (Or.inl ⟨_, rfl⟩), F.deg_ι₀ φ e.2.2]
    rfl
  rw [Function.extend_apply' _ _ _ he₀] at hj
  by_cases he₁ : ∃ e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      (F.ι₁ e.1.1, F.ι₁ e.1.2) = (p, q)
  · obtain ⟨e, he⟩ := he₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hinj : Function.Injective
        fun e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
          (F.ι₁ e.1.1, F.ι₁ e.1.2) :=
      (F.injective₁.prodMap F.injective₁).comp Subtype.val_injective
    rw [hinj.extend_apply] at hj
    obtain rfl : j = m₁.label φ R c₁.1 e := by
      by_contra hne
      exact hj (if_neg hne)
    rw [hg _ _ rfl rfl (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩), F.deg_ι₁ φ e.2.2]
    rfl
  rw [Function.extend_apply' _ _ _ he₁] at hj
  by_contra hne
  exact hj (if_neg hne)

open Classical in
/-- A pair that spans no face with the ghost has the plain weights. -/
theorem natWeight_eq_ite (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (j₀ : R.Label) {a b : ℕ}
    (ha : a ≠ F.T.numVertices) (hb : b ≠ F.T.numVertices)
    (hab : insert F.T.numVertices {a, b} ∉ (F.completion F.baseComplex).faces) (g : G)
    (j : R.Label) :
    F.natWeight φ R c₀ c₁ j₀ a b g j = if j.1 = g then R.weight j else 0 := by
  unfold natWeight
  by_cases h : ∃ p, F.pairVal p = (a, b)
  swap
  · rw [Function.extend_apply' _ _ _ h, if_neg (by simp [ha, hb])]
  obtain ⟨⟨p, q⟩, hpq⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
  have hno : ({p, q} : Finset _) ∉ F.baseComplex.faces := fun h =>
    hab (by simpa [Finset.image_insert] using F.insert_mem_completion h)
  have hpv : ((p : ℕ), (q : ℕ)) = F.pairVal (p, q) := rfl
  rw [hpv, F.pairVal_injective.extend_apply]
  unfold edgeWeightAt
  rw [Function.extend_apply' _ _ _ ?_, Function.extend_apply' _ _ _ ?_]
  · rintro ⟨e, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hno (Or.inr ⟨_, e.2.2, by simp [Finset.image_insert]⟩)
  · rintro ⟨e, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hno (Or.inl ⟨_, e.2.2, by simp [Finset.image_insert]⟩)

/-- A triple that spans no face with the ghost has the weight one. -/
theorem natTriangleWeight_eq_one (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) {a b c : ℕ}
    (hn : F.T.numVertices ∉ ({a, b, c} : Finset ℕ))
    (habc : insert F.T.numVertices {a, b, c} ∉ (F.completion F.baseComplex).faces) :
    F.natTriangleWeight φ R c₀ c₁ a b c = 1 := by
  classical
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  funext i
  unfold natTriangleWeight
  by_cases h : ∃ p, F.tripleVal p = (a, b, c)
  swap
  · rw [Function.extend_apply' _ _ _ h, if_neg (by tauto)]
    rfl
  obtain ⟨⟨p, q, r⟩, hpqr⟩ := h
  simp only [tripleVal, Prod.mk.injEq] at hpqr
  obtain ⟨rfl, rfl, rfl⟩ := hpqr
  have hno : ({p, q, r} : Finset _) ∉ F.baseComplex.faces := fun h =>
    habc (by simpa [Finset.image_insert] using F.insert_mem_completion h)
  have hpv : ((p : ℕ), (q : ℕ), (r : ℕ)) = F.tripleVal (p, q, r) := rfl
  rw [hpv, F.tripleVal_injective.extend_apply]
  unfold triangleWeight
  rw [Function.extend_apply' _ _ _ ?_, Function.extend_apply' _ _ _ ?_]
  · rfl
  · rintro ⟨t, ht⟩
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    exact hno (Or.inr ⟨_, t.2.2.2, by simp [Finset.image_insert]⟩)
  · rintro ⟨t, ht⟩
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    exact hno (Or.inl ⟨_, t.2.2.2, by simp [Finset.image_insert]⟩)

variable {N : ℕ} {D : Finset G}
  (hN : ∀ a b c : R.FinLabel D, R.rank (R.incl D a) (R.incl D b) (R.incl D c) ≤ N)

/-- The sum on a completed complex is that of the finite label model on the deletion of the
ghost. -/
theorem positionalSum_eq_model_deletion {K : PreAbstractSimplicialComplex ℕ}
    {P : Set (Fin 4 → ℕ)} (hK : K.IsSingularManifold) (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R)
    (j₀ : R.Label) (H : ℕ → ℕ → G)
    (hde : ∀ e : (K.deletion F.T.numVertices).OrdEdge, ∀ j,
      F.natWeight φ R c₀ c₁ j₀ e.1.1 e.1.2 (H e.1.1 e.1.2) j ≠ 0 → j.1 ∈ D) :
    _root_.StateSum.positionalSum R.gp R.gn {F.T.numVertices}
        (fun a b => F.natWeight φ R c₀ c₁ j₀ a b (H a b)) (F.natTriangleWeight φ R c₀ c₁) K P =
      _root_.StateSum.positionalSum (R.model hN).gp (R.model hN).gn ∅
        (fun a b j => F.natWeight φ R c₀ c₁ j₀ a b (H a b) (R.incl D j))
        (fun a b c i => if F.T.numVertices ∈ ({a, b, c} : Finset ℕ) then 1 else
          F.natTriangleWeight φ R c₀ c₁ a b c i) (K.deletion F.T.numVertices) P := by
  classical
  set n := F.T.numVertices
  let wt₁ : ℕ → ℕ → ℕ → ℕ → k := fun a b c i =>
    if n ∈ ({a, b, c} : Finset ℕ) then 1 else F.natTriangleWeight φ R c₀ c₁ a b c i
  have hf : IsOrdEmbedding id (K.deletion n) K :=
    ⟨Function.injective_id, fun _ _ h _ => h, fun s hs => by simpa using hs.1⟩
  have hQ : ∀ σ : (K.deletion n).OrdTetrahedron, ∀ i, σ.toFun i ≠ n := fun σ i hi =>
    σ.verts_mem.2 (σ.image_toFun ▸ mem_image_univ_iff.2 ⟨i, hi⟩)
  refine ((_root_.StateSum.positionalSum_eq_of_isOrdEmbedding hf hK.1 (Q := {n}) (P := P)
    (de := fun a b => F.natWeight φ R c₀ c₁ j₀ a b (H a b)) (wt := wt₁) (fun y => Iff.rfl)
    (fun σ => Iff.rfl) (fun e => rfl) (fun t => ?_) (fun σ hσ => ?_) j₀ (fun e he => ?_) 0
    (fun t ht => ?_)).trans
      (R.positionalSum_eq_model hN (finite_faces_deletion hK.1) hde fun t => Or.inr ?_)).trans ?_
  · funext i
    exact (if_neg t.verts_mem.2).symm
  · by_contra hQ
    push Not at hQ
    refine hσ (hf.exists_push_tetrahedron σ (s := σ.verts) ⟨σ.verts_mem, fun h => ?_⟩
      Finset.image_id)
    obtain ⟨i, hi⟩ := mem_image_univ_iff.1 (σ.image_toFun ▸ h)
    exact hQ i hi
  · refine F.natWeight_ghost φ R c₀ c₁ j₀ ?_ _
    by_contra hn
    exact he (hf.exists_push_edge e (s := {e.1.1, e.1.2}) ⟨e.2.2, by simp; tauto⟩ (by simp))
  · refine F.natTriangleWeight_ghost φ R c₀ c₁ ?_
    by_contra hn
    exact ht (hf.exists_push_triangle t (s := t.verts) ⟨t.verts_mem, by
      simp [OrdTriangle.verts]; tauto⟩ (by simp [OrdTriangle.verts]))
  · obtain ⟨a, b, hab, hx⟩ := hK.exists_two_tetrahedra t.verts_mem.1 t.card_verts
    obtain ⟨c, hc, hcn⟩ : ∃ c, (c = a ∨ c = b) ∧ c ≠ n := by
      by_cases h : a = n
      · exact ⟨b, Or.inr rfl, fun hb => hab (h.trans hb.symm)⟩
      · exact ⟨a, Or.inl rfl, h⟩
    obtain ⟨hct, hcK⟩ := (hx c).2 hc
    obtain ⟨σ, -, hσ⟩ := exists_tetrahedron_of_insert t hct ⟨hcK, fun h =>
      (Finset.mem_insert.1 h).elim (fun h => hcn h.symm) t.verts_mem.2⟩
    exact ⟨σ, hQ σ, hσ⟩
  · simp only [_root_.StateSum.positionalSum, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      exists_false, if_false, if_neg (not_exists.2 (hQ _))]
    rfl

variable (hγ : γ.IsGFusion k)
  (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
    ∑ i, _root_.StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0)
include hγ hdim

/-- **The gauge at an interior vertex does not change the sum** of flat degrees that agree with
those of the filling on the vertices of the bases. -/
theorem degSum_gaugeDeg_update (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) {v : Fin F.T.numVertices}
    (h₀ : v ∉ Set.range F.ι₀) (h₁ : v ∉ Set.range F.ι₁)
    {h : Fin F.T.numVertices → Fin F.T.numVertices → G} (hh : ∀ f ∈ F.T.faces, IsFlatOn h f)
    (hbase : ∀ a b, a ∈ Set.range F.ι₀ ∪ Set.range F.ι₁ → b ∈ Set.range F.ι₀ ∪ Set.range F.ι₁ →
      h a b = F.deg φ a b) (g : G) :
    F.degSum φ R c₀ c₁ (gaugeDeg (Function.update 1 v g) h) = F.degSum φ R c₀ c₁ h := by
  classical
  have hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0 := R.categoryDim_ne_zero hdim
  obtain ⟨i₀⟩ : Nonempty (Fin (R.n 1)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hc (by rw [R.categoryDim_eq_sum, Finset.univ_eq_empty, Finset.sum_empty])
  set j₀ : R.Label := ⟨1, i₀⟩
  have hvB : v ∉ Set.range F.ι₀ ∪ Set.range F.ι₁ := fun h => h.elim h₀ h₁
  have hv : ({v} : Finset _) ∉ F.baseComplex.faces := by
    rintro (⟨s, -, hs⟩ | ⟨s, -, hs⟩)
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hs.symm.subset (Finset.mem_singleton_self v))
      exact h₀ ⟨a, ha⟩
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hs.symm.subset (Finset.mem_singleton_self v))
      exact h₁ ⟨a, ha⟩
  refine F.degSum_gaugeDeg_update_of_flips φ R F.baseComplex_le F.isManifoldPair
    F.isOrientation_signedOrderings_neg j₀ hc
    (fun S' hS' => F.isSphereTriangles_vertexLink Fin.val_injective (fun i => i.isLt.ne) hS' h₀ h₁)
    hv hh (fun S' H hS' hflat hag Y Z hY hYZ => ?_) g
  obtain ⟨hYs, hYo, s, t, hfl, hcard, -, -, ⟨f, hfS, hvf, hst⟩, rfl⟩ := id hYZ
  obtain ⟨X, P⟩ := Y
  -- the moves avoid the ghost
  have havoid : ∀ f ∈ S', (v : ℕ) ∈ f → F.T.numVertices ∉ insert (F.T.numVertices + 1) f := by
    intro f hf hvf h
    obtain ⟨t, -, -, rfl⟩ := F.exists_image_eq_of_mem_completion_of_mem F.baseComplex_le hv
      ((hS' f).1 hf).1 hvf
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1
      ((Finset.mem_insert.1 h).resolve_left (Nat.succ_ne_self F.T.numVertices).symm)
    exact a.isLt.ne ha
  have hcone : ∀ Y, Relation.ReflTransGen (IsVertexStarFlip S' (v : ℕ) (F.T.numVertices + 1))
      (F.completion F.baseComplex, F.completionOrientation F.baseComplex) Y →
      ∀ e : Finset ℕ, F.T.numVertices ∈ e →
        (e ∈ Y.1.faces ↔ e ∈ (F.completion F.baseComplex).faces) := by
    intro Y hY
    induction hY with
    | refl => exact fun _ _ => Iff.rfl
    | tail _ hstep ih =>
      obtain ⟨-, -, a, b, hab, -, -, -, ⟨f, hf, hvf, heq⟩, rfl⟩ := hstep
      exact fun e he => (hab.mem_flip_iff_of_mem (heq ▸ havoid f hf hvf) he).trans (ih e he)
  have hnst : F.T.numVertices ∉ s ∪ t := hst ▸ havoid f hfS hvf
  -- the vertices that occur
  have hlt : ∀ Y, Relation.ReflTransGen (IsVertexStarFlip S' (v : ℕ) (F.T.numVertices + 1))
      (F.completion F.baseComplex, F.completionOrientation F.baseComplex) Y →
      ∀ e ∈ Y.1.faces, ∀ a ∈ e, a < F.T.numVertices + 2 := by
    intro Y hY e he a ha
    rcases _root_.StateSum.mem_or_subset_of_reflTransGen hY e he with h | ⟨f, hf, -, hef⟩
    · have := F.le_numVertices_of_mem_completion h ha
      omega
    · rcases Finset.mem_insert.1 (hef ha) with rfl | h
      · omega
      · have := F.le_numVertices_of_mem_completion ((hS' f).1 hf).1 h
        omega
  have hltU : ∀ a ∈ s ∪ t, a < F.T.numVertices + 2 := by
    intro a ha
    rw [hst] at ha
    rcases Finset.mem_insert.1 ha with rfl | h
    · omega
    · have := F.le_numVertices_of_mem_completion ((hS' f).1 hfS).1 h
      omega
  -- the degrees in a finite set closed under inversion
  obtain ⟨D, hD1, hinv, hHD'⟩ :=
    exists_finset_degrees H (Set.finite_Iio (F.T.numVertices + 2))
  have hHD : ∀ a b, a < F.T.numVertices + 2 → b < F.T.numVertices + 2 → H a b ∈ D :=
    fun a b ha hb => hHD' a ha b hb
  obtain ⟨N, hN⟩ := R.exists_rank_le D
  obtain ⟨sd, hsd⟩ := R.exists_swapData hN hinv
  have hold : ∀ a b, a ≠ F.T.numVertices → b ≠ F.T.numVertices →
      ∀ j, F.natWeight φ R c₀ c₁ j₀ a b (H a b) j ≠ 0 → j.1 = H a b := fun a b ha hb j =>
    F.fst_eq_of_natWeight_ne_zero φ R ha hb fun p q hp hq hpB hqB => by
    subst hp hq
    rw [hag p q (fun e => hvB (Fin.val_injective e ▸ hpB)) (by omega)
      (fun e => hvB (Fin.val_injective e ▸ hqB)) (by omega), F.natDeg_val, hbase p q hpB hqB]
  have hmodel : ∀ (K : PreAbstractSimplicialComplex ℕ) (Q : Set (Fin 4 → ℕ)),
      Relation.ReflTransGen (IsVertexStarFlip S' (v : ℕ) (F.T.numVertices + 1))
        (F.completion F.baseComplex, F.completionOrientation F.baseComplex) (K, Q) →
      K.IsSingularManifold →
      _root_.StateSum.positionalSum R.gp R.gn {F.T.numVertices}
          (fun a b => F.natWeight φ R c₀ c₁ j₀ a b (H a b)) (F.natTriangleWeight φ R c₀ c₁) K Q =
        _root_.StateSum.positionalSum (R.model hN).gp (R.model hN).gn ∅
          (fun a b j => F.natWeight φ R c₀ c₁ j₀ a b (H a b) (R.incl D j))
          (fun a b c i => if F.T.numVertices ∈ ({a, b, c} : Finset ℕ) then 1 else
            F.natTriangleWeight φ R c₀ c₁ a b c i) (K.deletion F.T.numVertices) Q :=
    fun K Q hK hKs => F.positionalSum_eq_model_deletion φ R hN hKs c₀ c₁ j₀ H fun e j hj => by
      have hm := e.verts_mem
      simp only [OrdEdge.verts, mem_deletion, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hm
      rw [hold _ _ (Ne.symm hm.2.1) (Ne.symm hm.2.2) j hj]
      exact hHD _ _ (hlt _ hK _ hm.1 _ (by simp)) (hlt _ hK _ hm.1 _ (by simp))
  rw [hmodel X P hY hYs, hmodel _ _ (hY.tail hYZ) (hYs.flip hfl hcard)]
  refine (_root_.StateSum.LabelModel.normalized_positionalSum_flip sd
    (fun j => R.incl_injective D (by rw [hsd, hsd, R.star_star])) hYs hYo hfl hcard hnst
    (fun a b c _ _ habc => funext fun i => ?_) hc
    (R.hasMoveIdentities hN hγ hsd
      hD1 (H := H) (fun a ha b hb c hc =>
        hflat f hfS hvf a (hst ▸ ha) b (hst ▸ hb) c (hst ▸ hc))
      (fun a ha b hb _ => hHD a b (hltU a ha) (hltU b hb))
      (fun a ha b hb _ j hj => hold a b (fun e => hnst (e ▸ ha)) (fun e => hnst (e ▸ hb)) _ hj)
      fun a ha b hb _ hab j => F.natWeight_eq_ite φ R c₀ c₁ j₀ (fun e => hnst (e ▸ ha))
        (fun e => hnst (e ▸ hb)) (fun hm => ?_) _ _)).symm
  · show (if F.T.numVertices ∈ ({a, b, c} : Finset ℕ) then 1
      else F.natTriangleWeight φ R c₀ c₁ a b c i) = 1
    split_ifs with hm
    · rfl
    · rw [F.natTriangleWeight_eq_one φ R c₀ c₁ hm fun h' =>
        habc ((hcone _ hY _ (Finset.mem_insert_self F.T.numVertices _)).2 h')]
      rfl
  · have hmX := (hcone _ hY _ (Finset.mem_insert_self F.T.numVertices _)).2 hm
    rcases hab with hs | ht
    · exact hnst (hfl.subset_union_of_mem hmX (hs.trans (Finset.subset_insert F.T.numVertices _))
        (Finset.mem_insert_self F.T.numVertices _))
    · exact hfl.not_subset_of_mem hmX (ht.trans (Finset.subset_insert F.T.numVertices _))

end Filling

end HQFT.StateSum

end
