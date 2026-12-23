/-
Full triangulations of bordisms from arbitrary ones.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.Proofs.PL.BordismFilling
import Canon.DefectTQFT.Proofs.PL.Degree
import Canon.DefectTQFT.Proofs.PL.StarTriangulation
import Canon.DefectTQFT.Proofs.PL.Chains.Starring

/-!
# Making the ends of a triangulated bordism full

A triangulated bordism starred at a simplex off the ends is a triangulated bordism with the same
ends, and its fundamental signs fold back to the old ones, so the two fillings are joined by
oriented moves. Starring the simplices that spoil fullness one after another gives a triangulation
with full ends.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

* `DefectTQFT.BordismTriangulation.starred`: the starred triangulation, with its signs.
* `DefectTQFT.BordismTriangulation.exists_full`: the full triangulation and the moves.
-/

open Finset Function Pachner
open AbstractSimplicialComplex (closedFace stellarMap)
open Canon.Stellar (baseFaces push push_push)
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

/-- Sharing out the weight of a centre is linear. -/
theorem stellarMap_sum_smul {N k : ℕ} (f : Finset (Fin N)) (x : Fin k → ℝ)
    (v : Fin k → Fin (N + 1) → ℝ) :
    stellarMap f (∑ i, x i • v i) = ∑ i, x i • stellarMap f (v i) := by
  funext j
  simp only [stellarMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_add, sum_add_distrib, sum_div, mul_div_assoc]

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  (τ : BordismTriangulation W τ₁ τ₂)

namespace BordismTriangulation

/-- The two ends share no vertex. -/
theorem inVertex_ne_outVertex (a : Fin τ₁.toTriangulation.numVertices)
    (b : Fin τ₂.toTriangulation.numVertices) : τ.inVertex a ≠ τ.outVertex b := by
  classical
  intro e
  set p := AbstractSimplicialComplex.vertex τ.toTriangulation.complex (τ.inVertex a)
  let t : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩
  have h₁ := τ.inVertex_apply (τ₁.toTriangulation.complex.vertex a) p t rfl fun v => by
    simp [p, AbstractSimplicialComplex.coe_vertex, Pi.single_apply,
      τ.strictMono_inVertex.injective.eq_iff]
  have h₂ := τ.outVertex_apply (τ₂.toTriangulation.complex.vertex b) p t rfl fun v => by
    simp [p, e, AbstractSimplicialComplex.coe_vertex, Pi.single_apply,
      τ.strictMono_outVertex.injective.eq_iff]
  exact Set.disjoint_left.1 W.disjoint_range ⟨_, h₁.symm⟩ ⟨_, h₂.symm⟩

/-- Faces of the ends are simplices. -/
theorem endFaces_subset : τ.endFaces ⊆ τ.toTriangulation.faces := by
  rintro t (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
  exacts [τ.inVertex_mem r hr, τ.outVertex_mem r hr]

/-- A nonempty part of a face of the ends is one. -/
theorem mem_endFaces_of_subset {t s : Finset (Fin τ.toTriangulation.numVertices)}
    (ht : t ∈ τ.endFaces) (hst : s ⊆ t) (hs : s.Nonempty) : s ∈ τ.endFaces := by
  classical
  rcases ht with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · obtain ⟨r', hr', rfl⟩ := subset_image_iff.1 hst
    exact Or.inl ⟨r', τ₁.toTriangulation.down_closed r hr r' hr' (image_nonempty.1 hs), rfl⟩
  · obtain ⟨r', hr', rfl⟩ := subset_image_iff.1 hst
    exact Or.inr ⟨r', τ₂.toTriangulation.down_closed r hr r' hr' (image_nonempty.1 hs), rfl⟩

section Starred

variable (f : Finset (Fin τ.toTriangulation.numVertices)) (hf : f ∈ τ.toTriangulation.faces)
  (h2 : 1 < f.card) (hend : f ∉ τ.endFaces)

include hend in
/-- A face of an end stays a simplex. -/
theorem image_castSucc_mem {t : Finset (Fin τ.toTriangulation.numVertices)}
    (ht : t ∈ τ.endFaces) :
    t.image Fin.castSucc ∈ (starTriangulation τ.toTriangulation f hf h2).faces := by
  classical
  have hne := τ.toTriangulation.nonempty_of_mem t (τ.endFaces_subset ht)
  have e : oldPart (t.image Fin.castSucc) = t := by
    ext i
    simp [mem_oldPart]
  refine (mem_starComplex (K := τ.toTriangulation.complex) (f := f) (hf := hf) (h2 := h2)).2
    ⟨hne.image _, fun h => hend ?_, ?_⟩
  · exact τ.mem_endFaces_of_subset ht (e ▸ h) (card_pos.1 (by omega))
  · rw [if_neg (by simp [Fin.castSucc_ne_last]), e]
    exact Or.inr (τ.endFaces_subset ht)

/-- The centre has no weight at a point of an end. -/
theorem starHomeomorph_apply_of_end {n : ℕ} {ι : Fin n → Fin τ.toTriangulation.numVertices}
    (hι : Injective ι) {y : Fin n → ℝ} (hy : ∑ v, y v = 1)
    (y' : (starTriangulation τ.toTriangulation f hf h2).complex.stdRealization)
    (h : ∀ v, y'.1 ((ι v).castSucc) = y v) (v : Fin n) :
    (starHomeomorph τ.toTriangulation.complex f hf h2 y').1 (ι v) = y v :=
  starHomeomorph_apply_castSucc hι hy y' h v

include hend in
/-- The triangulated bordism starred at a simplex off the ends. -/
def starred : BordismTriangulation W τ₁ τ₂ where
  toTriangulation := starTriangulation τ.toTriangulation f hf h2
  isOfClass := isOfClass_starTriangulation τ.isOfClass hf h2
  sign := ((isOfClass_starTriangulation τ.isOfClass hf h2).exists_signedChain_isFundamentalCycle
    W.orientation finrank_euclideanSpace_fin).choose
  isFundamentalCycle :=
    ((isOfClass_starTriangulation τ.isOfClass hf h2).exists_signedChain_isFundamentalCycle
      W.orientation finrank_euclideanSpace_fin).choose_spec
  inVertex v := (τ.inVertex v).castSucc
  outVertex v := (τ.outVertex v).castSucc
  strictMono_inVertex := Fin.strictMono_castSucc.comp τ.strictMono_inVertex
  strictMono_outVertex := Fin.strictMono_castSucc.comp τ.strictMono_outVertex
  inVertex_mem s hs := by
    classical
    have := τ.image_castSucc_mem f hf h2 hend (Or.inl ⟨s, hs, rfl⟩)
    rwa [image_image] at this
  outVertex_mem s hs := by
    classical
    have := τ.image_castSucc_mem f hf h2 hend (Or.inr ⟨s, hs, rfl⟩)
    rwa [image_image] at this
  inVertex_apply y y' t ht h := τ.inVertex_apply y (starHomeomorph _ f hf h2 y') t ht
    (τ.starHomeomorph_apply_of_end f hf h2 τ.strictMono_inVertex.injective
      (let ⟨_, _, hy⟩ := Set.mem_iUnion₂.1 y.2; hy.1.2) y' h)
  outVertex_apply y y' t ht h := τ.outVertex_apply y (starHomeomorph _ f hf h2 y') t ht
    (τ.starHomeomorph_apply_of_end f hf h2 τ.strictMono_outVertex.injective
      (let ⟨_, _, hy⟩ := Set.mem_iUnion₂.1 y.2; hy.1.2) y' h)

/-- The faces of its ends are those of the ends. -/
theorem endFaces_starred :
    (τ.starred f hf h2 hend).endFaces =
      (fun t : Finset (Fin τ.toTriangulation.numVertices) => t.image Fin.castSucc) ''
        τ.endFaces := by
  classical
  simp only [endFaces, Set.image_union, Set.image_image, image_image]
  rfl

/-- The fold sending the centre to a vertex of the starred simplex. -/
def fold (x : Fin τ.toTriangulation.numVertices) :
    Fin (τ.toTriangulation.numVertices + 1) → Fin τ.toTriangulation.numVertices :=
  Fin.lastCases x id

theorem fold_castSucc (x i : Fin τ.toTriangulation.numVertices) :
    τ.fold x i.castSucc = i := by
  simp [fold]

theorem fold_last (x : Fin τ.toTriangulation.numVertices) : τ.fold x (Fin.last _) = x := by
  simp [fold]

/-- **The signs fold back.** -/
theorem push_fold_sign {x : Fin τ.toTriangulation.numVertices} (hx : x ∈ f) :
    push (τ.fold x) (signedTuples (starTriangulation τ.toTriangulation f hf h2)
      (τ.starred f hf h2 hend).sign) = signedTuples τ.toTriangulation τ.sign := by
  classical
  let N' := τ.toTriangulation.numVertices + 1
  let T := starTriangulation τ.toTriangulation f hf h2
  let z : (Fin (m + 2) → Fin N') →₀ ℤ := signedTuples T (τ.starred f hf h2 hend).sign
  have hfold : ∀ {S : Finset (Fin N')} {j : Fin N'}, j ∈ S →
      τ.fold x j ∈ carrierFace f S := by
    intro S j hj
    revert hj
    refine Fin.lastCases (fun hl => ?_) (fun i hi => ?_) j
    · rw [fold_last, carrierFace, if_pos hl]
      exact mem_union_left _ hx
    · rw [fold_castSucc, carrierFace]
      split_ifs
      exacts [mem_union_right _ (mem_oldPart.2 hi), mem_oldPart.2 hi]
  have hq : ∀ {S : Finset (Fin N')} {j : Fin N'}, j ∈ S →
      stellarMap f (Pi.single j 1) ∈ closedFace (carrierFace f S) := fun hj =>
    stellarMap_mem_closedFace (card_pos.1 (by omega))
      (AbstractSimplicialComplex.single_mem_closedFace hj)
  have hmem : ∀ r ∈ (z.mapDomain Fin.tail).support,
      univ.image r ∈ (τ.starred f hf h2 hend).endFaces := by
    intro r hr
    have hsum : (∑ᶠ v, z (Fin.cons v r)) ≠ 0 := by
      rw [finsum_cons_eq]
      exact Finsupp.mem_support_iff.1 hr
    by_contra hn
    refine hsum ?_
    have h := ((τ.starred f hf h2 hend).isOrientation (Embedding.refl (Fin N'))).boundary r
      fun ⟨u, hu, e⟩ => hn ?_
    · have e' : push (Embedding.refl (Fin N'))
          (signedTuples (τ.starred f hf h2 hend).toTriangulation
            (τ.starred f hf h2 hend).sign) = z := Finsupp.mapDomain_id
      exact (finsum_congr fun v => (DFunLike.congr_fun e'.symm _)).trans h
    · replace e : u.image id = univ.image r := e
      rw [image_id] at e
      exact e ▸ hu.resolve_left fun e' => (univ_nonempty.image r).ne_empty (e.symm.trans e')
  have key := push_eq_signedTuples_of_homotopicRel (T := T) (T' := τ.toTriangulation)
    (τ.starred f hf h2 hend).isFundamentalCycle τ.isFundamentalCycle (U := Fin N') (z := z)
    (fun i j hij => mapDomain_swap_signedTuples _ hij) (φ := id) (ψ := τ.fold x)
    (p := fun j => (Pi.single j 1 : Fin N' → ℝ))
    (q := fun j => stellarMap f (Pi.single j 1))
    (fun s hs => ⟨univ.image s, (mem_of_signedTuples_ne_zero (Finsupp.mem_support_iff.1 hs)).2,
      fun i => ⟨mem_image_of_mem s (mem_univ i),
        AbstractSimplicialComplex.single_mem_closedFace (mem_image_of_mem s (mem_univ i))⟩⟩)
    (fun s hs => ⟨carrierFace f (univ.image s),
      carrierFace_mem (hf := hf) (h2 := h2)
        (mem_of_signedTuples_ne_zero (Finsupp.mem_support_iff.1 hs)).2,
      fun i => ⟨hfold (mem_image_of_mem s (mem_univ i)), hq (mem_image_of_mem s (mem_univ i))⟩⟩)
    (fun r hr => ⟨univ.image r, fun y hy => ?_, fun i => ⟨mem_image_of_mem r (mem_univ i),
      AbstractSimplicialComplex.single_mem_closedFace (mem_image_of_mem r (mem_univ i))⟩⟩)
    (fun r hr => ⟨carrierFace f (univ.image r), fun y hy => ?_,
      fun i => ⟨hfold (mem_image_of_mem r (mem_univ i)), hq (mem_image_of_mem r (mem_univ i))⟩⟩)
    ⟨starHomeomorph τ.toTriangulation.complex f hf h2,
      (starHomeomorph τ.toTriangulation.complex f hf h2).continuous⟩
    (fun s _ w y hy => ?_) (ContinuousMap.HomotopicRel.refl _) Finsupp.mapDomain_id
  · exact key
  · refine ((τ.starred f hf h2 hend).isBoundarySet_endFaces y).2 ?_
    obtain ⟨S, hS, hyS⟩ := Set.mem_iUnion₂.1 y.2
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (hyS.1.2.trans_ne one_ne_zero)
    exact (τ.starred f hf h2 hend).mem_endFaces_of_subset (hmem r hr)
      (fun v hv => by_contra fun h => (mem_filter.1 hv).2 (hy.2 v h))
      ⟨v, mem_filter.2 ⟨mem_univ v, hv⟩⟩
  · refine (τ.isBoundarySet_endFaces y).2 ?_
    obtain ⟨u, hu, e⟩ := (τ.endFaces_starred f hf h2 hend) ▸ hmem r hr
    replace e : u.image Fin.castSucc = univ.image r := e
    have ec : carrierFace f (univ.image r) = u := by
      rw [← e, carrierFace, if_neg (by simp [Fin.castSucc_ne_last])]
      ext i
      simp [mem_oldPart]
    rw [ec] at hy
    obtain ⟨S, hS, hyS⟩ := Set.mem_iUnion₂.1 y.2
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (hyS.1.2.trans_ne one_ne_zero)
    exact τ.mem_endFaces_of_subset hu
      (fun v hv => by_contra fun h => (mem_filter.1 hv).2 (hy.2 v h))
      ⟨v, mem_filter.2 ⟨mem_univ v, hv⟩⟩
  · show stellarMap f y.1 = _
    refine (congrArg (stellarMap f) hy).trans ?_
    exact stellarMap_sum_smul f _ _

/-- Starring is a chain of oriented moves of the fillings. -/
theorem orientedMoves_starred :
    let V := fun σ : BordismTriangulation W τ₁ τ₂ =>
      (rename Fin.valEmbedding (baseFaces σ.toTriangulation.complex),
        ⇑(push Fin.valEmbedding (signedTuples σ.toTriangulation σ.sign)))
    Relation.ReflTransGen (OrientedMove (rename Fin.valEmbedding (insert ∅ τ.endFaces)) (m + 1))
        (V τ) (V (τ.starred f hf h2 hend)) ∧
      rename Fin.valEmbedding (insert ∅ (τ.starred f hf h2 hend).endFaces) =
        rename Fin.valEmbedding (insert ∅ τ.endFaces) := by
  classical
  intro V
  let N := τ.toTriangulation.numVertices
  set K : Set (Finset ℕ) := rename Fin.valEmbedding (baseFaces τ.toTriangulation.complex)
  have hA : (f.image (Fin.valEmbedding : Fin N ↪ ℕ)).Nonempty :=
    (card_pos.1 (show 0 < f.card by omega)).image _
  have hN : ∀ t ∈ K, N ∉ t := by
    rintro _ ⟨s, -, rfl⟩ h
    obtain ⟨i, -, hi⟩ := mem_image.1 h
    exact (ne_of_lt i.isLt) hi
  have eK : rename Fin.valEmbedding (baseFaces (τ.starred f hf h2 hend).toTriangulation.complex) =
      exchange K (f.image (Fin.valEmbedding : Fin N ↪ ℕ)) {N} := by
    show rename (Fin.val : Fin (N + 1) → ℕ)
      (baseFaces (starComplex τ.toTriangulation.complex f hf h2)) = _
    rw [baseFaces_starComplex, rename_exchange (U := Set.univ) Fin.val_injective.injOn
      (fun _ _ => Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _), rename_rename,
      image_image, image_singleton]
    rfl
  have eB : rename Fin.valEmbedding (insert ∅ (τ.starred f hf h2 hend).endFaces) =
      rename Fin.valEmbedding (insert ∅ τ.endFaces) := by
    rw [τ.endFaces_starred]
    unfold Pachner.rename
    erw [Set.image_insert_eq, Set.image_insert_eq, Set.image_image]
    congr 1
    exact Set.image_congr' fun t => image_image
  refine ⟨?_, eB⟩
  have hpush : ∀ x ∈ f.image (Fin.valEmbedding : Fin N ↪ ℕ),
      push (update id N x) (push Fin.valEmbedding
        (signedTuples (starTriangulation τ.toTriangulation f hf h2)
          (τ.starred f hf h2 hend).sign)) =
      push Fin.valEmbedding (signedTuples τ.toTriangulation τ.sign) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [← τ.push_fold_sign f hf h2 hend hi]
    refine (push_push _ _ _).trans (Eq.trans ?_ (push_push _ _ _).symm)
    congr 1
    funext (j : Fin (N + 1))
    refine Fin.lastCases ?_ (fun k => ?_) j
    · show update id N (i : ℕ) N = (τ.fold i (Fin.last _) : ℕ)
      rw [update_self, fold_last]
    · show update id N (i : ℕ) (k : ℕ) = (τ.fold i k.castSucc : ℕ)
      rw [update_of_ne (ne_of_lt k.isLt), fold_castSucc, id]
  have h := (τ.isFilling Fin.valEmbedding).orientedMoves_star (a := N) (by omega) hA
    ⟨f, Or.inr hf, rfl⟩
    (fun ⟨s, hs, e⟩ => hend (image_injective Fin.valEmbedding.injective e ▸
      hs.resolve_left fun e' => hA.ne_empty (e.symm.trans (by simp [e']))))
    hN (c := push Fin.valEmbedding (signedTuples τ.toTriangulation τ.sign))
    (c' := push Fin.valEmbedding (signedTuples (starTriangulation τ.toTriangulation f hf h2)
      (τ.starred f hf h2 hend).sign))
    (τ.isOrientation _)
    (eB ▸ eK ▸ (τ.starred f hf h2 hend).isOrientation Fin.valEmbedding) hpush
  rw [← eK] at h
  exact h

end Starred

/-- **Full ends.** Every triangulated bordism is joined by oriented moves to one with full ends
and the same numbers on the ends. -/
theorem exists_full : ∃ t : BordismTriangulation W τ₁ τ₂, t.IsFull ∧
    (∀ a, (t.inVertex a : ℕ) = τ.inVertex a) ∧ (∀ b, (t.outVertex b : ℕ) = τ.outVertex b) ∧
    rename Fin.valEmbedding (insert ∅ t.endFaces) =
      rename Fin.valEmbedding (insert ∅ τ.endFaces) ∧
    Relation.ReflTransGen (OrientedMove (rename Fin.valEmbedding (insert ∅ τ.endFaces)) (m + 1))
      (rename Fin.valEmbedding (baseFaces τ.toTriangulation.complex),
        ⇑(push Fin.valEmbedding (signedTuples τ.toTriangulation τ.sign)))
      (rename Fin.valEmbedding (baseFaces t.toTriangulation.complex),
        ⇑(push Fin.valEmbedding (signedTuples t.toTriangulation t.sign))) := by
  classical
  -- the simplices that spoil fullness
  let bad : ∀ σ : BordismTriangulation W τ₁ τ₂, Set (Finset (Fin σ.toTriangulation.numVertices)) :=
    fun σ => {t | t ∈ σ.toTriangulation.faces ∧ (∀ v ∈ t, {v} ∈ σ.endFaces) ∧ t ∉ σ.endFaces}
  obtain ⟨k, hk⟩ : ∃ k, (bad τ).ncard = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing τ with
  | _ k ih =>
  by_cases hbad : bad τ = ∅
  · refine ⟨τ, ⟨?_, ?_, τ.inVertex_ne_outVertex, ?_⟩, fun _ => rfl, fun _ => rfl, rfl, .refl⟩
    all_goals
      have hgood : ∀ t ∈ τ.toTriangulation.faces, (∀ v ∈ t, {v} ∈ τ.endFaces) → t ∈ τ.endFaces :=
        fun t ht hv => by_contra fun h => Set.eq_empty_iff_forall_notMem.1 hbad t ⟨ht, hv, h⟩
    · intro s hs
      obtain ⟨a, ha⟩ := image_nonempty.1 (τ.toTriangulation.nonempty_of_mem _ hs)
      rcases hgood _ hs fun v hv => by
        obtain ⟨c, -, rfl⟩ := mem_image.1 hv
        exact Or.inl ⟨{c}, τ₁.toTriangulation.singleton_mem c, image_singleton ..⟩ with
        ⟨r, hr, e⟩ | ⟨r, -, e⟩
      · exact image_injective τ.strictMono_inVertex.injective e ▸ hr
      · replace e : r.image τ.outVertex = s.image τ.inVertex := e
        obtain ⟨b, -, hb⟩ := mem_image.1 (e ▸ mem_image_of_mem τ.inVertex ha :
          τ.inVertex a ∈ r.image τ.outVertex)
        exact absurd hb.symm (τ.inVertex_ne_outVertex a b)
    · intro s hs
      obtain ⟨b, hb⟩ := image_nonempty.1 (τ.toTriangulation.nonempty_of_mem _ hs)
      rcases hgood _ hs fun v hv => by
        obtain ⟨c, -, rfl⟩ := mem_image.1 hv
        exact Or.inr ⟨{c}, τ₂.toTriangulation.singleton_mem c, image_singleton ..⟩ with
        ⟨r, -, e⟩ | ⟨r, hr, e⟩
      · replace e : r.image τ.inVertex = s.image τ.outVertex := e
        obtain ⟨a, -, ha⟩ := mem_image.1 (e ▸ mem_image_of_mem τ.outVertex hb :
          τ.outVertex b ∈ r.image τ.inVertex)
        exact absurd ha (τ.inVertex_ne_outVertex a b)
      · exact image_injective τ.strictMono_outVertex.injective e ▸ hr
    · intro a b hab
      rcases hgood _ hab fun v hv => by
        rcases mem_insert.1 hv with rfl | hv
        · exact Or.inl ⟨{a}, τ₁.toTriangulation.singleton_mem a, image_singleton ..⟩
        · exact mem_singleton.1 hv ▸
            Or.inr ⟨{b}, τ₂.toTriangulation.singleton_mem b, image_singleton ..⟩ with
        ⟨r, -, e⟩ | ⟨r, -, e⟩
      · replace e : r.image τ.inVertex = {τ.inVertex a, τ.outVertex b} := e
        obtain ⟨a', -, h⟩ := mem_image.1 (e ▸ mem_insert_of_mem (mem_singleton_self _) :
          τ.outVertex b ∈ r.image τ.inVertex)
        exact τ.inVertex_ne_outVertex a' b h
      · replace e : r.image τ.outVertex = {τ.inVertex a, τ.outVertex b} := e
        obtain ⟨b', -, h⟩ := mem_image.1 (e ▸ mem_insert_self _ _ :
          τ.inVertex a ∈ r.image τ.outVertex)
        exact τ.inVertex_ne_outVertex a b' h.symm
  obtain ⟨f, hf, hfv, hend⟩ := Set.nonempty_iff_ne_empty.2 hbad
  have h2 : 1 < f.card := by
    by_contra h
    obtain ⟨v, rfl⟩ := card_eq_one.1
      (le_antisymm (not_lt.1 h) (τ.toTriangulation.nonempty_of_mem f hf).card_pos)
    exact hend (hfv v (mem_singleton_self v))
  obtain ⟨hmoves, hB⟩ := τ.orientedMoves_starred f hf h2 hend
  have hlt : (bad (τ.starred f hf h2 hend)).ncard < k := by
    have hfin : (bad τ).Finite := Set.toFinite _
    refine lt_of_le_of_lt ?_ (hk ▸ Set.ncard_sdiff_singleton_lt_of_mem
      (show f ∈ bad τ from ⟨hf, hfv, hend⟩) hfin)
    have hlast : ∀ t ∈ bad (τ.starred f hf h2 hend), Fin.last _ ∉ t := fun t ht hl => by
      obtain ⟨u, -, e⟩ := τ.endFaces_starred f hf h2 hend ▸ ht.2.1 _ hl
      obtain ⟨i, -, hi⟩ := mem_image.1 ((show u.image Fin.castSucc = {Fin.last _} from e).symm ▸
        mem_singleton_self _)
      exact Fin.castSucc_ne_last i hi
    refine Set.ncard_le_ncard_of_injOn oldPart (fun t ht => ?_) (fun t ht t' ht' e => ?_)
      hfin.sdiff
    · have hl := hlast t ht
      obtain ⟨hne, hft, hm⟩ := (mem_starComplex (hf := hf) (h2 := h2)).1 ht.1
      split_ifs at hm with hl'
      · exact absurd hl' hl
      refine ⟨⟨hm.resolve_left ?_, fun v hv => ?_, fun h => ht.2.2 ?_⟩, fun h => hft ?_⟩
      · exact (image_nonempty.1 (show ((oldPart t).image Fin.castSucc).Nonempty by
          rwa [image_oldPart hl])).ne_empty
      · obtain ⟨u, hu, e⟩ := τ.endFaces_starred f hf h2 hend ▸ ht.2.1 _ (mem_oldPart.1 hv)
        exact image_injective (Fin.castSucc_injective _) (e.trans (image_singleton ..).symm) ▸ hu
      · rw [τ.endFaces_starred]
        exact ⟨_, h, image_oldPart hl⟩
      · exact (Set.mem_singleton_iff.1 h).ge
    · rw [← image_oldPart (hlast t ht), ← image_oldPart (hlast t' ht'), e]
  obtain ⟨t, ht, hin, hout, hBt, hch⟩ := ih _ hlt (τ.starred f hf h2 hend) rfl
  rw [hB] at hch hBt
  exact ⟨t, ht, hin, hout, hBt, hmoves.trans hch⟩

end BordismTriangulation

end DefectTQFT

end
