/-
A copy in a mixed double with the collar of the other.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.CollarPush
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.ComparisonMap
import Canon.Other.Proofs.Lemmas.Manifold.PL

/-!
# The first copy with a collar in the second

A collar of the second triangulation, read in a mixed double, is a shell about the core, the image
of the base.  The first copy together with the shell is the first triangulation raised over the
boundary, piecewise affinely, so it is the first triangulation once the collar is absorbed.

## Main definitions

* `FieldTheoryResults.Orbifold.MixedDouble.absorbMap`: the raised first triangulation into the double.
* `FieldTheoryResults.Orbifold.MixedDouble.core`, `coreEdge`: the core and its edge.

## Main results

* `FieldTheoryResults.Orbifold.MixedDouble.absorbMap_spec`: it is a piecewise affine bijection onto the
  double less the core, with the edge added.
-/

open Set Function Topology AbstractSimplicialComplex TriangulationB
open Canon (IsPiecewiseAffineOn IsPiecewiseAffineBijOn)

noncomputable section

namespace FieldTheoryResults.Orbifold.MixedDouble

variable {X : Type} [TopologicalSpace X] {T S : TriangulationB X} {B : Set X}
  {D : BoundaryMatch T S B} (A : MixedDouble D) (ε : ℝ)
  (g : (Fin S.numVertices → ℝ) × ℝ → Fin S.numVertices → ℝ)

/-- The core: the image of the base under the push of the second triangulation. -/
def core : Set (Fin A.card → ℝ) :=
  (fun y => extend A.snd (g (y, 0)) 0) '' S.complex.stdRealization

/-- The edge of the core: the image of the boundary. -/
def coreEdge : Set (Fin A.card → ℝ) :=
  (fun y => extend A.snd (g (y, 0)) 0) '' boundaryCoords S B

/-- The edge lies in the core. -/
theorem coreEdge_subset : A.coreEdge g ⊆ A.core g :=
  image_mono (Subtype.coe_image_subset _ _)

/-- The map of the raised first triangulation: the base to the first copy, the wall to the shell,
upside down. -/
def absorbMap (p : (Fin T.numVertices → ℝ) × ℝ) : Fin A.card → ℝ :=
  if p.2 = 0 then extend A.fst p.1 0
  else extend A.snd (g (relabelCLM D.left D.right p.1, ε - p.2)) 0

/-- A point of the subset has in the second triangulation the coordinates moved along the common
vertices. -/
theorem relabelCLM_boundary (y : T.complex.stdRealization) (hy : T.toHomeomorph y ∈ B) :
    relabelCLM D.left D.right y.1 = (S.toHomeomorph.symm (T.toHomeomorph y)).1 := by
  obtain ⟨A'⟩ := MixedDouble.nonempty D
  have h := (A'.fst_eq_snd_iff (x := T.toHomeomorph y) (y := T.toHomeomorph y)).2 ⟨rfl, hy⟩
  rw [T.toHomeomorph.symm_apply_apply] at h
  rw [relabelCLM_apply]
  funext j
  have hj := congrFun (congrArg Subtype.val h) (A'.snd j)
  simp only [fstPoint, sndPoint, A'.snd.injective.extend_apply] at hj
  rw [← hj]
  by_cases hu : ∃ u, D.right u = j
  · obtain ⟨u, rfl⟩ := hu
    rw [← A'.fst_left, A'.fst.injective.extend_apply, D.right.injective.extend_apply]
  · rw [extend_apply' _ _ _ hu]
    refine (extend_apply' (f := ⇑A'.fst) _ (0 : Fin A'.card → ℝ) _ fun ⟨i, hi⟩ => hu ?_).symm
    obtain ⟨u, -, e⟩ := A'.eq_imp hi
    exact ⟨u, e⟩

/-- On the subset the two extensions agree. -/
theorem extend_relabelCLM (y : T.complex.stdRealization) (hy : T.toHomeomorph y ∈ B) :
    extend A.snd (relabelCLM D.left D.right y.1) 0 = extend A.fst y.1 0 := by
  rw [relabelCLM_boundary y hy]
  have h := (A.fst_eq_snd_iff (x := T.toHomeomorph y) (y := T.toHomeomorph y)).2 ⟨rfl, hy⟩
  rw [T.toHomeomorph.symm_apply_apply] at h
  exact (congrArg Subtype.val h).symm

variable {ε g}

/-- The map on the base. -/
theorem absorbMap_base (y : Fin T.numVertices → ℝ) :
    A.absorbMap ε g (y, 0) = extend A.fst y 0 :=
  if_pos rfl

/-- The map on the wall. -/
theorem absorbMap_wall (htop : ∀ z ∈ boundaryCoords S B, g (z, ε) = z) {y : Fin T.numVertices → ℝ}
    (hy : y ∈ boundaryCoords T B) (t : ℝ) :
    A.absorbMap ε g (y, t) = extend A.snd (g (relabelCLM D.left D.right y, ε - t)) 0 := by
  by_cases ht : t = 0
  · obtain ⟨y, hy, rfl⟩ := hy
    subst ht
    rw [absorbMap_base, sub_zero, htop _ ?_, A.extend_relabelCLM y hy]
    rw [relabelCLM_boundary y hy, coe_mem_boundaryCoords, S.toHomeomorph.apply_symm_apply]
    exact hy
  · exact if_neg ht

/-- **The first copy with the shell.** -/
theorem absorbMap_spec (hε : 0 < ε) (hBc : IsClosed (boundaryCoords T B))
    (hg : IsPiecewiseAffineBijOn g (raisedSet S B ε) S.complex.stdRealization)
    (htop : ∀ z ∈ boundaryCoords S B, g (z, ε) = z) :
    IsPiecewiseAffineBijOn (A.absorbMap ε g) (raisedSet T B ε)
      (A.complex.stdRealization \ A.core g ∪ A.coreEdge g) := by
  have hcl : IsClosed T.complex.stdRealization :=
    (isCompact_iff_compactSpace.2 T.complex.compactSpace_realization).isClosed
  have hb : ∀ y ∈ boundaryCoords T B, relabelCLM D.left D.right y ∈ boundaryCoords S B := by
    rintro _ ⟨y, hy, rfl⟩
    rw [relabelCLM_boundary y hy, coe_mem_boundaryCoords, S.toHomeomorph.apply_symm_apply]
    exact hy
  have hraised : ∀ z ∈ boundaryCoords S B, ∀ t ∈ Icc 0 ε, (z, t) ∈ raisedSet S B ε := by
    rintro _ ⟨z, hz, rfl⟩ t ht
    exact (mem_raisedSet hε.le).2 ⟨z.2, ht.1, Or.inr ⟨mem_image_of_mem _ hz, ht.2⟩⟩
  have hbase : ∀ {z}, z ∈ S.complex.stdRealization → (z, (0 : ℝ)) ∈ raisedSet S B ε :=
    fun {z} hz => (mem_raisedSet hε.le).2 ⟨hz, le_rfl, Or.inl rfl⟩
  have hsnd : ∀ (z : Fin S.numVertices → ℝ) (w : Fin S.numVertices → ℝ),
      extend A.snd z (0 : Fin A.card → ℝ) = extend A.snd w 0 → z = w := fun z w h =>
    funext fun i => by
      have := congrFun h (A.snd i)
      rwa [A.snd.injective.extend_apply, A.snd.injective.extend_apply] at this
  -- the first copy meets the shell in the subset
  have hmeet : ∀ (y : T.complex.stdRealization) {p}, p ∈ raisedSet S B ε →
      extend A.fst y.1 (0 : Fin A.card → ℝ) = extend A.snd (g p) 0 →
      T.toHomeomorph y ∈ B ∧ p = (relabelCLM D.left D.right y.1, ε) := fun y p hp h => by
    have h' : A.fstPoint y = A.sndPoint ⟨g p, hg.bijOn.mapsTo hp⟩ := Subtype.ext h
    rw [← T.toHomeomorph.symm_apply_apply y,
      ← S.toHomeomorph.symm_apply_apply ⟨g p, hg.bijOn.mapsTo hp⟩, A.fst_eq_snd_iff] at h'
    refine ⟨h'.2, ?_⟩
    have hw := hb _ (mem_image_of_mem _ h'.2)
    refine hg.bijOn.injOn hp (hraised _ hw ε ⟨hε.le, le_rfl⟩) ?_
    rw [htop _ hw, relabelCLM_boundary y h'.2, h'.1, S.toHomeomorph.symm_apply_apply]
  refine ⟨?_, fun p hp => ?_, fun p hp q hq e => ?_, fun z hz => ?_⟩
  · -- piecewise affine on the base and on the wall
    have heq : raisedSet T B ε =
        T.complex.stdRealization ×ˢ {0} ∪ boundaryCoords T B ×ˢ Icc 0 ε := by
      ext ⟨y, t⟩
      rw [mem_raisedSet hε.le]
      constructor
      · rintro ⟨hy, h0, rfl | ⟨hyB, hle⟩⟩
        · exact Or.inl ⟨hy, rfl⟩
        · exact Or.inr ⟨hyB, h0, hle⟩
      · rintro (⟨hy, rfl : t = 0⟩ | ⟨hyB, h0, hle⟩)
        · exact ⟨hy, le_rfl, Or.inl rfl⟩
        · exact ⟨Subtype.coe_image_subset _ _ hyB, h0, Or.inr ⟨hyB, hle⟩⟩
    have hlin : ∀ {m : ℕ} (φ : Fin m ↪ Fin A.card), ∃ L : (Fin m → ℝ) →L[ℝ] (Fin A.card → ℝ),
        ∀ y, L y = extend φ y 0 := fun φ =>
      ⟨relabelCLM (Function.Embedding.refl _) φ, fun y => relabelCLM_apply _ _ y⟩
    obtain ⟨L₁, hL₁⟩ := hlin A.fst
    obtain ⟨L₂, hL₂⟩ := hlin A.snd
    rw [heq]
    refine IsPiecewiseAffineOn.union (hcl.prod isClosed_singleton) (hBc.prod isClosed_Icc) ?_ ?_
    · refine (Canon.isPiecewiseAffineOn_continuousAffineMap
        (L₁.comp (ContinuousLinearMap.fst ℝ _ ℝ)).toContinuousAffineMap _).congr ?_
      rintro ⟨y, t⟩ ⟨-, rfl : t = 0⟩
      rw [absorbMap_base]
      exact (hL₁ y).symm
    · let turn : ((Fin T.numVertices → ℝ) × ℝ) →ᴬ[ℝ] ((Fin S.numVertices → ℝ) × ℝ) :=
        ((relabelCLM D.left D.right).prodMap (-ContinuousLinearMap.id ℝ ℝ)).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ _ (0, ε)
      have hturn : ∀ y t, turn (y, t) = (relabelCLM D.left D.right y, ε - t) := fun y t => by
        simp [turn, sub_eq_neg_add]
      refine ((Canon.isPiecewiseAffineOn_continuousAffineMap L₂.toContinuousAffineMap univ).comp
        (hg.isPiecewiseAffineOn.comp (Canon.isPiecewiseAffineOn_continuousAffineMap turn _) ?_)
        (mapsTo_univ _ _)).congr ?_
      · rintro ⟨y, t⟩ ⟨hy, h0, hle⟩
        rw [hturn]
        exact hraised _ (hb y hy) _ ⟨by linarith, by linarith⟩
      · rintro ⟨y, t⟩ ⟨hy, -⟩
        rw [A.absorbMap_wall htop hy]
        show _ = L₂ (g (turn (y, t)))
        rw [hturn, hL₂]
  · -- it avoids the core but for the edge
    obtain ⟨y, t⟩ := p
    obtain ⟨hy, h0, rfl | ⟨hyB, hle⟩⟩ := (mem_raisedSet hε.le).1 hp
    · rw [absorbMap_base]
      refine Or.inl ⟨(A.fstPoint ⟨y, hy⟩).2, ?_⟩
      rintro ⟨z, hz, e⟩
      obtain ⟨-, h⟩ := hmeet ⟨y, hy⟩ (hbase hz) e.symm
      exact hε.ne (congrArg Prod.snd h)
    · rw [A.absorbMap_wall htop hyB]
      rcases hle.eq_or_lt with rfl | hlt
      · exact Or.inr ⟨_, hb y hyB, by rw [sub_self]⟩
      · have hp' := hraised _ (hb y hyB) (ε - t) ⟨by linarith, by linarith⟩
        refine Or.inl ⟨(A.sndPoint ⟨_, hg.bijOn.mapsTo hp'⟩).2, ?_⟩
        rintro ⟨z, hz, e⟩
        have := congrArg Prod.snd (hg.bijOn.injOn (hbase hz) hp' (hsnd _ _ e))
        linarith [show (0 : ℝ) = ε - t from this]
  · -- it is injective
    obtain ⟨y, t⟩ := p
    obtain ⟨z, u⟩ := q
    have hmix : ∀ {y z : Fin T.numVertices → ℝ} {u : ℝ}, y ∈ T.complex.stdRealization →
        z ∈ boundaryCoords T B → 0 ≤ u → u ≤ ε →
        A.absorbMap ε g (y, 0) = A.absorbMap ε g (z, u) → (y, (0 : ℝ)) = (z, u) := by
      intro y z u hy hzB h0 hle e
      rw [absorbMap_base, A.absorbMap_wall htop hzB] at e
      obtain ⟨hyB, h⟩ := hmeet ⟨y, hy⟩ (hraised _ (hb z hzB) (ε - u) ⟨by linarith, by linarith⟩) e
      have hu : u = 0 := by linarith [show ε - u = ε from congrArg Prod.snd h]
      subst hu
      obtain ⟨z, hzB, rfl⟩ := hzB
      rw [sub_zero, htop _ (hb _ (mem_image_of_mem _ hzB)), A.extend_relabelCLM z hzB] at e
      refine Prod.ext (funext fun i => ?_) rfl
      have := congrFun e (A.fst i)
      rwa [A.fst.injective.extend_apply, A.fst.injective.extend_apply] at this
    obtain ⟨hy, ht0, rfl | ⟨hyB, hle⟩⟩ := (mem_raisedSet hε.le).1 hp <;>
      obtain ⟨hz, hu0, rfl | ⟨hzB, hle'⟩⟩ := (mem_raisedSet hε.le).1 hq
    · refine Prod.ext (funext fun i => ?_) rfl
      have := congrFun e (A.fst i)
      rw [absorbMap_base, absorbMap_base, A.fst.injective.extend_apply,
        A.fst.injective.extend_apply] at this
      exact this
    · exact hmix hy hzB hu0 hle' e
    · exact (hmix hz hyB ht0 hle e.symm).symm
    · rw [A.absorbMap_wall htop hyB, A.absorbMap_wall htop hzB] at e
      have h := hg.bijOn.injOn (hraised _ (hb y hyB) (ε - t) ⟨by linarith, by linarith⟩)
        (hraised _ (hb z hzB) (ε - u) ⟨by linarith, by linarith⟩) (hsnd _ _ e)
      obtain ⟨y, hyB, rfl⟩ := hyB
      obtain ⟨z, hzB, rfl⟩ := hzB
      have h1 := congrArg (fun v => extend A.snd v (0 : Fin A.card → ℝ)) (congrArg Prod.fst h)
      simp only [A.extend_relabelCLM y hyB, A.extend_relabelCLM z hzB] at h1
      refine Prod.ext (funext fun i => ?_) (by
        linarith [show ε - t = ε - u from congrArg Prod.snd h])
      have := congrFun h1 (A.fst i)
      rwa [A.fst.injective.extend_apply, A.fst.injective.extend_apply] at this
  · -- it covers
    have hwall : ∀ w ∈ boundaryCoords S B, ∀ t ∈ Icc 0 ε,
        extend A.snd (g (w, t)) 0 ∈ A.absorbMap ε g '' raisedSet T B ε := by
      rintro _ ⟨w, hw, rfl⟩ t ht
      set y := T.toHomeomorph.symm (S.toHomeomorph w)
      have hyB : T.toHomeomorph y ∈ B := by
        rw [T.toHomeomorph.apply_symm_apply]
        exact hw
      refine ⟨(y.1, ε - t), (mem_raisedSet hε.le).2 ⟨y.2, by linarith [ht.2],
        Or.inr ⟨mem_image_of_mem _ hyB, by linarith [ht.1]⟩⟩, ?_⟩
      rw [A.absorbMap_wall htop (mem_image_of_mem _ hyB), sub_sub_cancel,
        relabelCLM_boundary y hyB, T.toHomeomorph.apply_symm_apply,
        S.toHomeomorph.symm_apply_apply]
    rcases hz with ⟨hz, hcore⟩ | ⟨w, hw, rfl⟩
    · rcases A.mem_range_or ⟨z, hz⟩ with ⟨y, hy⟩ | ⟨w, hw⟩
      · exact ⟨(y.1, 0), (mem_raisedSet hε.le).2 ⟨y.2, le_rfl, Or.inl rfl⟩,
          (absorbMap_base A _).trans (congrArg Subtype.val hy)⟩
      · obtain ⟨⟨v, t⟩, hp, hpw⟩ := hg.bijOn.surjOn w.2
        have hzw : z = extend A.snd (g (v, t)) 0 :=
          (congrArg Subtype.val hw).symm.trans (by rw [hpw]; rfl)
        obtain ⟨hv, h0, rfl | ⟨hvB, hle⟩⟩ := (mem_raisedSet hε.le).1 hp
        · exact absurd ⟨v, hv, hzw.symm⟩ hcore
        · exact hzw ▸ hwall v hvB t ⟨h0, hle⟩
    · exact hwall w hw 0 ⟨le_rfl, hε.le⟩

end FieldTheoryResults.Orbifold.MixedDouble
