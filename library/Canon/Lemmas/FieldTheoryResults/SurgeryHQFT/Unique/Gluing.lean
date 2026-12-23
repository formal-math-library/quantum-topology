/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Elbows
import Canon.Lemmas.InstantonFloer.CylinderHalves

/-!
# A cylinder as two elbows

A cylinder is glued from a straight piece beside an elbow with both ends outgoing and an elbow
with both ends incoming beside a straight piece: cut it at the levels `1/4`, `1/2` and `3/4`.

## Main definitions

* `FieldTheoryResults.HQFTUnique.zigzag`: the gluing.
* `FieldTheoryResults.HQFTUnique.capUnion`, `FieldTheoryResults.HQFTUnique.cupUnion`: the bases of the elbows of a
  cylinder as disjoint unions.
-/

open Set Topology HQFT InstantonFloer InstantonFloer.OrientedCylinder Manifold.ProdOverHalfSpace
open scoped Manifold ContDiff

universe v

noncomputable section

namespace FieldTheoryResults.HQFTUnique

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- A composite of local diffeomorphisms is one. -/
theorem isLocalDiffeomorph_comp {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {A B N : Type} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace N]
    [ChartedSpace H N] {f : A → B} {g : B → N} (hg : IsLocalDiffeomorph I I ∞ g)
    (hf : IsLocalDiffeomorph I I ∞ f) : IsLocalDiffeomorph I I ∞ (g ∘ f) := by
  intro a
  obtain ⟨φ, ha, hφ⟩ := hf a
  obtain ⟨ψ, hb, hψ⟩ := hg (f a)
  refine ⟨φ.trans ψ, ⟨ha, (hφ ha ▸ hb : φ a ∈ ψ.source)⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  show g (f y) = ψ (φ y)
  rw [hφ hy]
  exact hψ hy'

/-- A disjoint union moved along an X-homeomorphism. -/
def transportUnion {M N L L' : XManifold.{0} X x n} (D : M.DisjointUnion N L)
    (e : L.XHomeomorph L') : M.DisjointUnion N L' where
  i := e.toDiffeomorph ∘ D.i
  j := e.toDiffeomorph ∘ D.j
  isLocalDiffeomorph_i :=
    isLocalDiffeomorph_comp e.toDiffeomorph.isLocalDiffeomorph D.isLocalDiffeomorph_i
  isLocalDiffeomorph_j :=
    isLocalDiffeomorph_comp e.toDiffeomorph.isLocalDiffeomorph D.isLocalDiffeomorph_j
  injective_i := e.toDiffeomorph.injective.comp D.injective_i
  injective_j := e.toDiffeomorph.injective.comp D.injective_j
  isPreserving_i := e.isPreserving.comp D.isPreserving_i
    (fun y => e.toDiffeomorph.mdifferentiable (by simp) y)
    fun y => (D.isLocalDiffeomorph_i.contMDiff y).mdifferentiableAt (by simp)
  isPreserving_j := e.isPreserving.comp D.isPreserving_j
    (fun y => e.toDiffeomorph.mdifferentiable (by simp) y)
    fun y => (D.isLocalDiffeomorph_j.contMDiff y).mdifferentiableAt (by simp)
  isCompl_range := by
    have h := D.isCompl_range
    rw [range_comp, range_comp]
    refine ⟨disjoint_image_of_injective e.toDiffeomorph.injective h.disjoint, ?_⟩
    refine codisjoint_iff.2 (eq_univ_of_forall fun y => ?_)
    obtain ⟨z, rfl⟩ := e.toDiffeomorph.surjective y
    have hu : range D.i ∪ range D.j = univ := h.sup_eq_top
    rcases (Set.ext_iff.1 hu z).2 trivial with hz | hz
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨z, hz, rfl⟩
  basepoints := by
    rw [← e.image_basepoints, D.basepoints, image_union, image_comp, image_comp]
  charMap_i m := (e.charMap_comp _).trans (D.charMap_i m)
  charMap_j m := (e.charMap_comp _).trans (D.charMap_j m)

variable (M : XManifold.{0} X x n)

/-- The outgoing base of the cup over the cylinder is the disjoint union of the reversed
X-manifold and the X-manifold. -/
def cupUnion : (reverseManifold M).DisjointUnion M (cup M.cylinderCobordism).xBase₁ where
  i := Sum.inl
  j := Sum.inr
  isLocalDiffeomorph_i := isLocalDiffeomorph_inl
  isLocalDiffeomorph_j := isLocalDiffeomorph_inr
  injective_i := Sum.inl_injective
  injective_j := Sum.inr_injective
  isPreserving_i := M.orientation.reverse.isPreserving_inl M.orientation
  isPreserving_j := M.orientation.reverse.isPreserving_inr M.orientation
  isCompl_range := isCompl_range_inl_range_inr
  basepoints := rfl
  charMap_i _ := rfl
  charMap_j _ := rfl

/-- The incoming base of the cap over the cylinder is the disjoint union of the X-manifold and
the reversed X-manifold. -/
def capUnion : M.DisjointUnion (reverseManifold M) (cap M.cylinderCobordism).xBase₀ where
  i := Sum.inl
  j := Sum.inr
  isLocalDiffeomorph_i := isLocalDiffeomorph_inl
  isLocalDiffeomorph_j := isLocalDiffeomorph_inr
  injective_i := Sum.inl_injective
  injective_j := Sum.inr_injective
  isPreserving_i := M.orientation.isPreserving_inl M.orientation.reverse
  isPreserving_j := M.orientation.isPreserving_inr M.orientation.reverse
  isCompl_range := isCompl_range_inl_range_inr
  basepoints := rfl
  charMap_i _ := rfl
  charMap_j _ := rfl

/-- A straight piece beside a cup. -/
abbrev zigzag₀ : XCobordism.{0} X x n :=
  sumCobordism M.cylinderCobordism (cup M.cylinderCobordism)

/-- A cap beside a straight piece. -/
abbrev zigzag₁ : XCobordism.{0} X x n :=
  sumCobordism (cap M.cylinderCobordism) M.cylinderCobordism

/-- The regrouping of the three copies in the middle. -/
def zigzagMiddle : (zigzag₀ M).xBase₁.XHomeomorph (zigzag₁ M).xBase₀ where
  toDiffeomorph := (Diffeomorph.sumAssoc (𝓡 n) M.M ∞ M.M M.M).symm
  isPreserving := by
    have hf : ((Diffeomorph.sumAssoc (𝓡 n) M.M ∞ M.M M.M).symm :
        M.M ⊕ (M.M ⊕ M.M) → (M.M ⊕ M.M) ⊕ M.M) =
        Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) := by
      funext p
      rcases p with a | a | a <;> rfl
    have hd : ∀ p, MDifferentiableAt (𝓡 n) (𝓡 n)
        (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) :
          M.M ⊕ (M.M ⊕ M.M) → (M.M ⊕ M.M) ⊕ M.M) p := fun p =>
      ((ContMDiff.sumElim (ContMDiff.inl.comp ContMDiff.inl)
        ((ContMDiff.inl.comp ContMDiff.inr).sumElim ContMDiff.inr)) p).mdifferentiableAt
        (n := ∞) (by simp)
    have hd' : ∀ p, MDifferentiableAt (𝓡 n) (𝓡 n)
        (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : M.M ⊕ M.M → (M.M ⊕ M.M) ⊕ M.M) p := fun p =>
      (((ContMDiff.inl.comp ContMDiff.inr).sumElim ContMDiff.inr) p).mdifferentiableAt
        (n := ∞) (by simp)
    have hl : ∀ p : M.M ⊕ M.M, MDifferentiableAt (𝓡 n) (𝓡 n)
        (Sum.inl : M.M ⊕ M.M → (M.M ⊕ M.M) ⊕ M.M) p := fun p =>
      (ContMDiff.inl (n := ∞) p).mdifferentiableAt (by simp)
    let o := M.orientation
    show (o.sum (o.reverse.sum o)).IsPreserving ((o.sum o.reverse).sum o)
      ((Diffeomorph.sumAssoc (𝓡 n) M.M ∞ M.M M.M).symm : M.M ⊕ (M.M ⊕ M.M) → _)
    rw [hf]
    exact isPreserving_sumElim hd
      (((o.sum o.reverse).isPreserving_inl o).comp (o.isPreserving_inl o.reverse) hl
        fun a => hasMFDerivAt_inl.mdifferentiableAt)
      (isPreserving_sumElim hd'
        (((o.sum o.reverse).isPreserving_inl o).comp (o.isPreserving_inr o.reverse) hl
          fun a => hasMFDerivAt_inr.mdifferentiableAt)
        ((o.sum o.reverse).isPreserving_inr o))
  image_basepoints := by
    let A := M.basepoints
    show (Equiv.sumAssoc M.M M.M M.M).symm '' (Sum.inl '' A ∪ Sum.inr '' (Sum.inl '' A ∪
      Sum.inr '' A)) = Sum.inl '' (Sum.inl '' A ∪ Sum.inr '' A) ∪ Sum.inr '' A
    simp only [image_union, image_image, union_assoc]
    rfl
  charMap_comp := by rintro (a | a | a) <;> rfl

/-- Forgetting an empty piece preserves orientations. -/
theorem isPreserving_sumEmpty {A B : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) A] [IsManifold (𝓡 n) ∞ A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B] [IsEmpty B]
    (o : ManifoldOrientation (𝓡 n) A) (o' : ManifoldOrientation (𝓡 n) B) :
    (o.sum o').IsPreserving o (Diffeomorph.sumEmpty (𝓡 n) A ∞ : A ⊕ B → A) := by
  have hf : (Diffeomorph.sumEmpty (𝓡 n) A ∞ : A ⊕ B → A) = Sum.elim id isEmptyElim := by
    funext p
    rcases p with a | a
    · rfl
    · exact isEmptyElim a
  have hd : ∀ p, MDifferentiableAt (𝓡 n) (𝓡 n) (Sum.elim id isEmptyElim : A ⊕ B → A) p := by
    rw [← hf]
    exact fun p => (Diffeomorph.sumEmpty (𝓡 n) A ∞).mdifferentiable (by simp) p
  rw [hf]
  exact isPreserving_sumElim hd o.isPreserving_id fun a => isEmptyElim a

/-- Forgetting an empty first piece preserves orientations. -/
theorem isPreserving_emptySum {A B : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) A] [IsManifold (𝓡 n) ∞ A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B] [IsEmpty B]
    (o : ManifoldOrientation (𝓡 n) A) (o' : ManifoldOrientation (𝓡 n) B) :
    (o'.sum o).IsPreserving o ((Diffeomorph.sumComm (𝓡 n) B ∞ A).trans
      (Diffeomorph.sumEmpty (𝓡 n) A ∞) : B ⊕ A → A) :=
  (isPreserving_sumEmpty o o').comp (o'.isPreserving_swap o)
    (fun p => (Diffeomorph.sumEmpty (𝓡 n) A ∞).mdifferentiable (by simp) p)
    fun p => (Diffeomorph.sumComm (𝓡 n) B ∞ A).mdifferentiable (by simp) p

/-- The incoming base of the first piece is the X-manifold. -/
def zigzagBot : (zigzag₀ M).xBase₀.XHomeomorph M.cylinderCobordism.xBase₀ where
  toDiffeomorph := Diffeomorph.sumEmpty (M' := (HQFT.Model.emptyX X x n).M) (𝓡 n) M.M ∞
  isPreserving := isPreserving_sumEmpty M.orientation (HQFT.Model.emptyX X x n).orientation
  image_basepoints := by
    show Equiv.sumEmpty M.M (HQFT.Model.emptyX X x n).M ''
      (Sum.inl '' M.basepoints ∪ Sum.inr '' (HQFT.Model.emptyX X x n).basepoints) = M.basepoints
    rw [image_union, image_image, image_image]
    simp [Set.eq_empty_of_isEmpty]
  charMap_comp := by
    rintro (a | a)
    · rfl
    · exact isEmptyElim (α := (HQFT.Model.emptyX X x n).M) a

/-- The outgoing base of the second piece is the X-manifold. -/
def zigzagTop : (zigzag₁ M).xBase₁.XHomeomorph M.cylinderCobordism.xBase₁ where
  toDiffeomorph := (Diffeomorph.sumComm (𝓡 n) (HQFT.Model.emptyX X x n).M ∞ M.M).trans
    (Diffeomorph.sumEmpty (𝓡 n) M.M ∞)
  isPreserving := isPreserving_emptySum M.orientation (HQFT.Model.emptyX X x n).orientation
  image_basepoints := by
    show ((Equiv.sumComm (HQFT.Model.emptyX X x n).M M.M).trans
        (Equiv.sumEmpty M.M (HQFT.Model.emptyX X x n).M)) ''
      (Sum.inl '' (HQFT.Model.emptyX X x n).basepoints ∪ Sum.inr '' M.basepoints) = M.basepoints
    rw [image_union, image_image, image_image]
    simp [Set.eq_empty_of_isEmpty]
  charMap_comp := by
    rintro (a | a)
    · exact isEmptyElim (α := (HQFT.Model.emptyX X x n).M) a
    · rfl

/-- The level of a point of a slice. -/
theorem level_slice (t : Icc (0 : ℝ) 1) (m : M.M) : ((toProd (M.slice t m)).1 : ℝ) = t := rfl

/-- A quarter of the segment starting at a quarter point stays in the segment. -/
theorem quarter_mem {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3 / 4) :
    ∀ t ∈ Icc (0 : ℝ) 1, a + 1 / 4 * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
  ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

/-- The level of a point in a quarter of the cylinder. -/
theorem level_quarter {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3 / 4) (p : Space n M.M) :
    ((toProd (affineMap a (1 / 4) p)).1 : ℝ) = a + 1 / 4 * ((toProd p).1 : ℝ) := by
  rw [toProd_affineMap, coe_segMap (quarter_mem ha ha')]

/-- Two quarters of the cylinder that are apart. -/
theorem quarters_ne {a b : ℝ} (ha : 0 ≤ a) (hb : a + 1 / 4 < b) (hb' : b ≤ 3 / 4)
    (p q : Space n M.M) : affineMap a (1 / 4) p ≠ affineMap b (1 / 4) q := fun e => by
  have h := congrArg (fun z : Space n M.M => ((toProd z).1 : ℝ)) e
  simp only [level_quarter M ha (by linarith), level_quarter M (by linarith : 0 ≤ b) hb'] at h
  have := (toProd p).1.2.2
  have := (toProd q).1.2.1
  linarith

/-- The two quarters that the first piece becomes. -/
def zigzagMap₀ : Space n M.M ⊕ Space n M.M → Space n M.M :=
  Sum.elim (affineMap 0 (1 / 4)) (affineMap (1 / 2) (1 / 4))

/-- The two quarters that the second piece becomes. -/
def zigzagMap₁ : Space n M.M ⊕ Space n M.M → Space n M.M :=
  Sum.elim (affineMap (1 / 4) (1 / 4)) (affineMap (3 / 4) (1 / 4))

/-- The image of two quarters. -/
theorem range_quarters {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3 / 4) (hb : 0 ≤ b) (hb' : b ≤ 3 / 4) :
    range (Sum.elim (affineMap a (1 / 4)) (affineMap b (1 / 4)) :
        Space n M.M ⊕ Space n M.M → Space n M.M) =
      {p | (a ≤ ((toProd p).1 : ℝ) ∧ ((toProd p).1 : ℝ) ≤ a + 1 / 4) ∨
        (b ≤ ((toProd p).1 : ℝ) ∧ ((toProd p).1 : ℝ) ≤ b + 1 / 4)} := by
  rw [Sum.elim_range, range_affineMap (by norm_num) (quarter_mem ha ha'),
    range_affineMap (by norm_num) (quarter_mem hb hb')]
  rfl

/-- A point of the cylinder at a given level is the image of the slice there. -/
theorem eq_slice (p : Space n M.M) {t : Icc (0 : ℝ) 1} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3 / 4)
    (h : ((toProd p).1 : ℝ) = a + 1 / 4 * t) :
    affineMap a (1 / 4) (M.slice t (toProd p).2) = p := by
  refine ext_toProd ?_ ?_
  · rw [level_quarter M ha ha', h]
    rfl
  · rw [toProd_affineMap]
    rfl

/-- The slice in a quarter lies in a quarter that contains its level. -/
theorem level_mem_quarter {a c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3 / 4) (t : Icc (0 : ℝ) 1)
    (h : c ≤ a + 1 / 4 * (t : ℝ)) (h' : a + 1 / 4 * (t : ℝ) ≤ c + 1 / 4) (m : M.M) :
    c ≤ ((toProd (affineMap a (1 / 4) (M.slice t m))).1 : ℝ) ∧
      ((toProd (affineMap a (1 / 4) (M.slice t m))).1 : ℝ) ≤ c + 1 / 4 := by
  rw [level_quarter M ha ha', level_slice]
  exact ⟨h, h'⟩

/-- The quarters of a piece embed. -/
theorem isClosedEmbedding_quarters {a b : ℝ} (ha : 0 ≤ a) (hb : a + 1 / 4 < b) (hb' : b ≤ 3 / 4) :
    IsClosedEmbedding (Sum.elim (affineMap a (1 / 4)) (affineMap b (1 / 4)) :
        Space n M.M ⊕ Space n M.M → Space n M.M) := by
  have : T2Space (Space n M.M) := inferInstanceAs (T2Space (Icc (0 : ℝ) 1 × M.M))
  have : CompactSpace (Space n M.M) := inferInstanceAs (CompactSpace (Icc (0 : ℝ) 1 × M.M))
  have h₁ := quarter_mem ha (by linarith : a ≤ 3 / 4)
  have h₂ := quarter_mem (by linarith : 0 ≤ b) hb'
  exact ((contMDiff_affineMap h₁).continuous.sumElim
    (contMDiff_affineMap h₂).continuous).isClosedEmbedding
    ((injective_affineMap (by norm_num) h₁).sumElim (injective_affineMap (by norm_num) h₂)
      fun p q => quarters_ne M ha hb hb' p q)

/-- The quarters of a piece preserve orientations. -/
theorem isPreserving_quarters {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3 / 4) (hb : 0 ≤ b)
    (hb' : b ≤ 3 / 4) :
    ((orientation M.orientation).sum (orientation M.orientation)).IsPreserving
      (orientation M.orientation)
      (Sum.elim (affineMap a (1 / 4)) (affineMap b (1 / 4)) :
        Space n M.M ⊕ Space n M.M → Space n M.M) :=
  isPreserving_sumElim
    (fun p => (((contMDiff_affineMap (quarter_mem ha ha')).sumElim
      (contMDiff_affineMap (quarter_mem hb hb'))) p).mdifferentiableAt (by simp))
    (isPreserving_affineMap _ (by norm_num) (quarter_mem ha ha'))
    (isPreserving_affineMap _ (by norm_num) (quarter_mem hb hb'))

/-- The quarters of a piece are smooth. -/
theorem contMDiff_quarters {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3 / 4) (hb : 0 ≤ b)
    (hb' : b ≤ 3 / 4) :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞
      (Sum.elim (affineMap a (1 / 4)) (affineMap b (1 / 4)) :
        Space n M.M ⊕ Space n M.M → Space n M.M) :=
  (contMDiff_affineMap (quarter_mem ha ha')).sumElim (contMDiff_affineMap (quarter_mem hb hb'))

/-- The image of the first piece. -/
theorem range_zigzagMap₀ : range (zigzagMap₀ M) =
    {p | (0 ≤ ((toProd p).1 : ℝ) ∧ ((toProd p).1 : ℝ) ≤ 0 + 1 / 4) ∨
      (1 / 2 ≤ ((toProd p).1 : ℝ) ∧ ((toProd p).1 : ℝ) ≤ 1 / 2 + 1 / 4)} :=
  range_quarters M le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- The image of the second piece. -/
theorem range_zigzagMap₁ : range (zigzagMap₁ M) =
    {p | (1 / 4 ≤ ((toProd p).1 : ℝ) ∧ ((toProd p).1 : ℝ) ≤ 1 / 4 + 1 / 4) ∨
      (3 / 4 ≤ ((toProd p).1 : ℝ) ∧ ((toProd p).1 : ℝ) ≤ 3 / 4 + 1 / 4)} :=
  range_quarters M (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The cylinder is glued from the two pieces.** -/
def zigzag : XCobordism.Gluing (zigzag₀ M) (zigzag₁ M) M.cylinderCobordism (zigzagMiddle M) where
  j₀ := zigzagMap₀ M
  j₁ := zigzagMap₁ M
  isClosedEmbedding₀ := isClosedEmbedding_quarters M le_rfl (by norm_num) (by norm_num)
  isClosedEmbedding₁ := isClosedEmbedding_quarters M (by norm_num) (by norm_num) (by norm_num)
  contMDiff₀ := contMDiff_quarters M le_rfl (by norm_num) (by norm_num) (by norm_num)
  contMDiff₁ := contMDiff_quarters M (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  isPreserving₀ := isPreserving_quarters M le_rfl (by norm_num) (by norm_num) (by norm_num)
  isPreserving₁ := isPreserving_quarters M (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  glue := by
    rintro (m | m | m) <;> refine ext_toProd ?_ rfl <;>
      refine (level_quarter M (by norm_num) (by norm_num) _).trans
        (Eq.trans ?_ (level_quarter M (by norm_num) (by norm_num) _).symm)
    · show 0 + 1 / 4 * ((⊤ : Icc (0 : ℝ) 1) : ℝ) = 1 / 4 + 1 / 4 * ((⊥ : Icc (0 : ℝ) 1) : ℝ)
      norm_num
    · show 1 / 2 + 1 / 4 * ((⊥ : Icc (0 : ℝ) 1) : ℝ) = 1 / 4 + 1 / 4 * ((⊤ : Icc (0 : ℝ) 1) : ℝ)
      norm_num
    · show 1 / 2 + 1 / 4 * ((⊤ : Icc (0 : ℝ) 1) : ℝ) = 3 / 4 + 1 / 4 * ((⊥ : Icc (0 : ℝ) 1) : ℝ)
      norm_num
  range_inter := by
    apply subset_antisymm
    · rintro p ⟨h0, h1⟩
      replace h0 := (Set.ext_iff.1 (range_zigzagMap₀ M) p).1 h0
      replace h1 := (Set.ext_iff.1 (range_zigzagMap₁ M) p).1 h1
      let q : Space n M.M := p
      rcases h0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h1 with ⟨c, d⟩ | ⟨c, d⟩
      · exact ⟨Sum.inl (toProd q).2, eq_slice M q (t := ⊤) (a := 0) le_rfl (by norm_num)
          (show ((toProd q).1 : ℝ) = 0 + 1 / 4 * (1 : ℝ) by linarith)⟩
      · exfalso
        linarith
      · exact ⟨Sum.inr (Sum.inl (toProd q).2), eq_slice M q (t := ⊥) (a := 1 / 2) (by norm_num)
          (by norm_num) (show ((toProd q).1 : ℝ) = 1 / 2 + 1 / 4 * (0 : ℝ) by linarith)⟩
      · exact ⟨Sum.inr (Sum.inr (toProd q).2), eq_slice M q (t := ⊤) (a := 1 / 2) (by norm_num)
          (by norm_num) (show ((toProd q).1 : ℝ) = 1 / 2 + 1 / 4 * (1 : ℝ) by linarith)⟩
    · rintro _ ⟨m, rfl⟩
      refine ⟨mem_range_self _, (Set.ext_iff.1 (range_zigzagMap₁ M) _).2 ?_⟩
      rcases m with m | m | m
      · exact Or.inl (level_mem_quarter M (a := 0) le_rfl (by norm_num) ⊤
          (show (1 / 4 : ℝ) ≤ 0 + 1 / 4 * 1 by norm_num)
          (show (0 : ℝ) + 1 / 4 * 1 ≤ 1 / 4 + 1 / 4 by norm_num) m)
      · exact Or.inl (level_mem_quarter M (a := 1 / 2) (by norm_num) (by norm_num) ⊥
          (show (1 / 4 : ℝ) ≤ 1 / 2 + 1 / 4 * 0 by norm_num)
          (show (1 / 2 : ℝ) + 1 / 4 * 0 ≤ 1 / 4 + 1 / 4 by norm_num) m)
      · exact Or.inr (level_mem_quarter M (a := 1 / 2) (by norm_num) (by norm_num) ⊤
          (show (3 / 4 : ℝ) ≤ 1 / 2 + 1 / 4 * 1 by norm_num)
          (show (1 / 2 : ℝ) + 1 / 4 * 1 ≤ 3 / 4 + 1 / 4 by norm_num) m)
  range_union := by
    refine eq_univ_of_forall fun p => ?_
    refine (?_ : p ∈ range (zigzagMap₀ M) ∪ range (zigzagMap₁ M))
    rw [range_zigzagMap₀, range_zigzagMap₁]
    let q : Space n M.M := p
    have h0 := (toProd q).1.2.1
    have h1 := (toProd q).1.2.2
    rcases le_total ((toProd q).1 : ℝ) (1 / 4) with h | h
    · exact Or.inl (Or.inl ⟨h0, show ((toProd q).1 : ℝ) ≤ 0 + 1 / 4 by linarith⟩)
    rcases le_total ((toProd q).1 : ℝ) (1 / 2) with h' | h'
    · exact Or.inr (Or.inl ⟨h, show ((toProd q).1 : ℝ) ≤ 1 / 4 + 1 / 4 by linarith⟩)
    rcases le_total ((toProd q).1 : ℝ) (3 / 4) with h'' | h''
    · exact Or.inl (Or.inr ⟨h', show ((toProd q).1 : ℝ) ≤ 1 / 2 + 1 / 4 by linarith⟩)
    · exact Or.inr (Or.inr ⟨h'', show ((toProd q).1 : ℝ) ≤ 3 / 4 + 1 / 4 by linarith⟩)
  base₀ := zigzagBot M
  base₁ := zigzagTop M
  incl₀_comp := by
    rintro (m | m)
    · refine ext_toProd ?_ rfl
      refine (level_quarter M le_rfl (by norm_num) _).trans ?_
      show 0 + 1 / 4 * ((⊥ : Icc (0 : ℝ) 1) : ℝ) = ((⊥ : Icc (0 : ℝ) 1) : ℝ)
      norm_num
    · exact isEmptyElim (α := (HQFT.Model.emptyX X x n).M) m
  incl₁_comp := by
    rintro (m | m)
    · exact isEmptyElim (α := (HQFT.Model.emptyX X x n).M) m
    · refine ext_toProd ?_ rfl
      refine (level_quarter M (by norm_num) (by norm_num) _).trans ?_
      show 3 / 4 + 1 / 4 * ((⊤ : Icc (0 : ℝ) 1) : ℝ) = ((⊤ : Icc (0 : ℝ) 1) : ℝ)
      norm_num
  charMap₀ := by
    rintro (w | w) <;> rfl
  charMap₁ := by
    rintro (w | w) <;> rfl

end FieldTheoryResults.HQFTUnique

end
