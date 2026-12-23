/-
A cocycle on the labels of a list of tetrahedra as a two-sided pattern.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Level
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern
import Canon.Lemmas.LowDimensionalTopology.Tower.TrackedCount
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.JoinList
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.DualPattern
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral
import Mathlib.GroupTheory.Perm.Fin

/-!
# The pattern of a class

The tetrahedra of a list that embeds in space are ordered coherently, so they are the cells of
their complex.  An integral cocycle on the labels is one on the darts of this complex, and its
dual is a two-sided pattern with as many points on each dart as the value of the cocycle there.

## Main results

* `LowDimensionalTopology.Tower.exists_orientedLabels`: the coherent order.
* `LowDimensionalTopology.Tower.exists_classPattern`: the pattern.

This file contains auxiliary lemmas only.
-/

open Set Function Topology NormalSurfaces NormalSurfaces.Haken Manifold3
open NormalSurfaces.Knottedness StateCircles

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)}

/-- An order of the corners is odd or even as the places of the corners it matches, when it
keeps the order of the others. -/
private theorem sign_eq_of_strictMono {A B : Fin 4} {τ : Equiv.Perm (Fin 4)} (hA : τ A = B)
    (hmono : StrictMono (τ ∘ A.succAbove)) :
    Equiv.Perm.sign τ = (-1) ^ ((A : ℕ) + (B : ℕ)) := by
  have h : τ ∘ A.succAbove = B.succAbove := (hmono.range_inj (Fin.strictMono_succAbove B)).1 (by
    rw [range_comp, Fin.range_succAbove, Fin.range_succAbove, Equiv.image_compl, image_singleton,
      hA])
  have hτ : τ = B.cycleRange.symm * A.cycleRange := Equiv.ext fun x => by
    rcases Fin.eq_self_or_eq_succAbove A x with rfl | ⟨k, rfl⟩
    · simp [hA]
    · simpa using congrFun h k
  rw [hτ, map_mul, Equiv.Perm.sign_symm, Fin.sign_cycleRange, Fin.sign_cycleRange, pow_add,
    mul_comm]

open Canon in
/-- The sign of a face of an increasing quadruple is the place of the missing corner. -/
private theorem faceSign_image_erase {V : Type*} [LinearOrder V] {o : Fin 4 → V}
    (ho : StrictMono o) (A : Fin 4) :
    TetraComplex.faceSign (Finset.univ.image o) ((Finset.univ.erase A).image o) = (A : ℕ) := by
  rw [TetraComplex.faceSign, ← Finset.image_sdiff _ _ ho.injective,
    Finset.sdiff_erase_self (Finset.mem_univ _), Finset.image_singleton, Finset.sum_singleton,
    Finset.sum_image ho.injective.injOn, Finset.sum_boole,
    show (Finset.univ.erase A).filter (fun k => o k < o A) = Finset.Iio A by
      ext k
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio,
        ho.lt_iff_lt]
      exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩,
    Fin.card_Iio]

open Canon in
/-- Increasing quadruples on an oriented pseudomanifold, those of odd orientation with two
corners exchanged, are coherent. -/
private theorem exists_coherent_perm {V : Type*} [LinearOrder V] {n : ℕ} {w : Fin n → Fin 4 → V}
    {K : TetraComplex V} (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) (hw : ∀ t, StrictMono (w t))
    (hinj : Injective fun t => Finset.univ.image (w t))
    (hmem : ∀ t, Finset.univ.image (w t) ∈ K.tets) :
    ∃ σ : Fin n → Equiv.Perm (Fin 4), IsStageData fun t => w t ∘ σ t := by
  classical
  let σ : Fin n → Equiv.Perm (Fin 4) := fun t =>
    if ε (Finset.univ.image (w t)) = 0 then 1 else Equiv.swap 0 1
  refine ⟨σ, ?_⟩
  have hface : ∀ t a, Stage.faceSet (fun t => w t ∘ σ t) (t, a) =
      (Finset.univ.erase (σ t a)).image (w t) := fun t a => by
    rw [Stage.faceSet, ← Finset.image_image, Finset.image_erase (σ t).injective,
      Finset.image_univ_equiv]
  have htri : ∀ t a, (Finset.univ.erase a).image (w t) ∈ K.triangles := fun t a =>
    K.mem_triangles.2 ⟨_, hmem t, Finset.image_subset_image (Finset.erase_subset _ _), by
      rw [Finset.card_image_of_injective _ (hw t).injective,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]⟩
  have hat : ∀ t a u b, (Finset.univ.erase b).image (w u) = (Finset.univ.erase a).image (w t) →
      Finset.univ.image (w u) ∈ K.tetsAt ((Finset.univ.erase a).image (w t)) := fun t a u b h =>
    Finset.mem_filter.2 ⟨hmem u, h ▸ Finset.image_subset_image (Finset.erase_subset _ _)⟩
  refine ⟨fun t => (hw t).injective.comp (σ t).injective, ?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ ⟨hj, e⟩ ⟨hk, e'⟩
    rw [hface, hface] at e e'
    obtain rfl : j = k := hinj <| by_contra fun hne => by
      have h3 := (Finset.card_le_card (show ({Finset.univ.image (w i), Finset.univ.image (w j),
          Finset.univ.image (w k)} : Finset (Finset V)) ⊆ K.tetsAt _ by
        simp [Finset.insert_subset_iff, hat i (σ i a) i _ rfl, hat _ _ _ _ e,
          hat _ _ _ _ e'])).trans (hK.card_tetsAt_le _ (htri i (σ i a)))
      rw [Finset.card_insert_of_notMem (by simpa using ⟨hinj.ne hj.symm, hinj.ne hk.symm⟩),
        Finset.card_pair hne] at h3
      omega
    refine congrArg _ ((σ j).injective ?_)
    exact (Finset.erase_inj _ (Finset.mem_univ _)).1
      (Finset.image_injective (hw j).injective (e.trans e'.symm))
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨hne, e⟩ π (hπ : π a = b) hv
    rw [hface, hface] at e
    have hor := hε _ (htri i (σ i a)) _ (hat i (σ i a) i _ rfl) _ (hat _ _ _ _ e)
      (hinj.ne hne.symm)
    rw [faceSign_image_erase (hw i), ← e, faceSign_image_erase (hw j)] at hor
    have hτ := sign_eq_of_strictMono (τ := σ j * π * (σ i)⁻¹) (A := σ i a) (B := σ j b)
      (by simp [hπ]) fun x y hxy => (hw j).lt_iff_lt.1 <| by
        have h : ∀ z, w j ((σ j * π * (σ i)⁻¹) ((σ i a).succAbove z)) =
            w i ((σ i a).succAbove z) := fun z => by
          simpa using hv ((σ i)⁻¹ ((σ i a).succAbove z)) fun h =>
            Fin.succAbove_ne _ z ((Equiv.Perm.inv_eq_iff_eq.1 h))
        simp only [Function.comp_apply, h]
        exact hw i (Fin.strictMono_succAbove _ hxy)
    let χ : ZMod 2 → ℤˣ := fun z => if z = 0 then 1 else -1
    have hχ : ∀ x y, χ (x + y) = χ x * χ y := by decide
    have hnat : ∀ m : ℕ, χ (m : ZMod 2) = (-1) ^ m := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.cast_succ, hχ, ih, pow_succ]; rfl
    have hσ : ∀ t, Equiv.Perm.sign (σ t) = χ (ε (Finset.univ.image (w t))) := fun t => by
      simp only [σ, χ]
      split_ifs <;> simp
    rw [show π = (σ j)⁻¹ * (σ j * π * (σ i)⁻¹) * σ i by group]
    simp only [map_mul (Equiv.Perm.sign (α := Fin 4)) _ _, Equiv.Perm.sign_inv] at hτ ⊢
    rw [hτ, hσ, hσ, pow_add, ← hnat, ← hnat, ← hχ, ← hχ, ← hχ]
    calc χ _ = χ 1 := congrArg χ (by linear_combination hor)
      _ = -1 := rfl

/-- **The tetrahedra of a list in space are ordered coherently.** -/
theorem exists_orientedLabels (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e) :
    ∃ V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1), IsStageData V ∧
      (∀ t, ∃ σ : Equiv.Perm (Fin 4),
        ∀ a, (V t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (σ a)) ∧
      ∀ t, ∃ l ∈ d.2, ∀ a, (V t a : ℕ) ∈ l := by
  classical
  have := compactSpace_tetrahedraSpace (d := d)
  obtain ⟨V, hlab, hinj, hset, hmem, -⟩ := exists_memberLabels hd
  set T := listTriangulation d
  have hidx : ∀ t a, ∃ i, labelAt (d := d) i = V t a := fun t a => by
    obtain ⟨l, hl, h⟩ := hmem t
    exact exists_labelAt_eq hl ((h _).1 ⟨a, rfl⟩)
  choose w hw using hidx
  -- the numbers of the corners of a listed member
  have himage : ∀ (t : Fin (tetraList d).length) (l : List ℕ),
      (∀ v, v ∈ range (V t) ↔ (v : ℕ) ∈ l) →
      Finset.univ.image (w t) = (memberNumbers l : Finset (Fin (usedLabels d).length)) := by
    intro t l h
    ext i
    simp only [memberNumbers, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    rw [← h]
    exact ⟨fun ⟨a, e⟩ => ⟨a, by rw [← e, hw]⟩,
      fun ⟨a, e⟩ => ⟨a, strictMono_labelAt.injective ((hw t a).trans e)⟩⟩
  have hmono : ∀ t, StrictMono (w t) := fun t a b hab => by
    rw [← strictMono_labelAt.lt_iff_lt, hw, hw]
    exact strictMono_of_cornerLabel hd hlab t hab
  have hinjw : Injective fun t => Finset.univ.image (w t) := fun t u e => hset t u <| by
    have h := congrArg (fun s : Finset (Fin (usedLabels d).length) =>
      labelAt (d := d) '' (s : Set _)) e
    simpa [← range_comp, Function.comp_def, hw] using h
  have hmemw : ∀ t, Finset.univ.image (w t) ∈ T.tetraComplex.tets := fun t => by
    obtain ⟨l, hl, h⟩ := hmem t
    rw [mem_tets_listTriangulation hd]
    exact ⟨l, hl, (himage t l h).symm⟩
  obtain ⟨e, he⟩ := hemb
  obtain ⟨ε, hε⟩ := T.exists_isOrientation_of_injective
    Canon.isOrientableManifold_euclideanSpace he.continuous he.injective
  obtain ⟨σ, hc⟩ := exists_coherent_perm (T.isPseudoManifold_tetraComplex hman.toOther) hε
    hmono hinjw hmemw
  have hwlab : ∀ t a, labelAt (d := d) (w t (σ t a)) = V t (σ t a) := fun t a => hw t _
  have hmatch : ∀ p q, Stage.Matched (fun t a => V t (σ t a)) p q →
      Stage.Matched (fun t => w t ∘ σ t) p q := fun p q h => by
    refine ⟨h.1, Finset.image_injective strictMono_labelAt.injective ?_⟩
    simp only [Stage.faceSet, Finset.image_image] at h ⊢
    simp only [Function.comp_def, hwlab]
    exact h.2
  refine ⟨fun t a => V t (σ t a), ⟨fun t => (hinj t).comp (σ t).injective,
    fun p q q' h h' => hc.matched_unique p q q' (hmatch p q h) (hmatch p q' h'),
    fun p q h π hπ hv => hc.coherent p q (hmatch p q h) π hπ fun x hx =>
      strictMono_labelAt.injective ?_⟩, fun t => ⟨σ t, fun a => (hlab t _).symm⟩, fun t => ?_⟩
  · show labelAt (w q.1 (σ q.1 (π x))) = labelAt (w p.1 (σ p.1 x))
    rw [hwlab, hwlab]
    exact hv x hx
  · obtain ⟨l, hl, h⟩ := hmem t
    exact ⟨l, hl, fun a => (h _).1 ⟨_, rfl⟩⟩

/-- **A cocycle of labels is the signed number of the points of a two-sided pattern.** -/
theorem exists_classPattern (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    {z : Fin (d.1 + 1) → Fin (d.1 + 1) → ℤ}
    (hz : ∀ l ∈ d.2, ∀ u v w : Fin (d.1 + 1), (u : ℕ) ∈ l → (v : ℕ) ∈ l → (w : ℕ) ∈ l →
      z u v + z v w = z u w) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)) (h : IsStageData V)
      (P : h.simplicialComplex.Pattern) (s : PatternedComplex.Point P.count → Bool),
      (∀ t, ∃ σ : Equiv.Perm (Fin 4),
        ∀ a, (V t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (σ a)) ∧
      P.IsCoorientation s ∧
      (∀ e, P.count e = (z (h.vertexLabel (h.simplicialComplex.vertexOf e))
        (h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e)))).natAbs) ∧
      ∀ e, P.signedCount s e = z (h.vertexLabel (h.simplicialComplex.vertexOf e))
        (h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e))) := by
  classical
  obtain ⟨V, h, hV, hmem⟩ := exists_orientedLabels hd hman hemb
  set C := h.simplicialComplex
  set L : Fin C.size → Fin (d.1 + 1) := fun e => h.vertexLabel (C.vertexOf e) with hL
  let w : Fin C.size → ℤ := fun e => z (L e) (L (C.flip e))
  -- the labels of a cell are in one member
  have hcell : ∀ a b c, C.CellFill a b c →
      z (h.vertexLabel a) (h.vertexLabel b) + z (h.vertexLabel b) (h.vertexLabel c) =
        z (h.vertexLabel a) (h.vertexLabel c) := by
    intro a b c hf
    obtain ⟨t, i, j, k, ha, hb, hc⟩ := h.exists_corners_of_cellFill hf
    obtain ⟨l, hl, hlt⟩ := hmem t
    rw [ha, hb, hc]
    exact hz l hl _ _ _ (hlt i) (hlt j) (hlt k)
  have hself : ∀ a, z (h.vertexLabel a) (h.vertexLabel a) = 0 := fun a => by
    have := hcell a a a (PatternedComplex.cellFill_self a)
    linarith
  have hends : ∀ e e', C.cellSetoid e e' → ∀ f, C.cellSetoid e f →
      z (L e) (L e') + z (L e') (L f) = z (L e) (L f) := fun e e' he' f hf =>
    hcell _ _ _ ⟨e, PatternedComplex.vertexOf_mem_cellVertices (Setoid.refl' _ _),
      PatternedComplex.vertexOf_mem_cellVertices he',
      PatternedComplex.vertexOf_mem_cellVertices hf⟩
  have hflip : ∀ e, C.cellSetoid e (C.flip e) := fun e => circleSetoid_right C.rot C.flip e
  have hw : C.IsCocycle w := by
    refine ⟨fun e => ?_, fun e he => ?_, fun e => ?_⟩
    · show z (L (C.flip e)) (L (C.flip (C.flip e))) = -z (L e) (L (C.flip e))
      rw [C.flip_flip]
      have := hends e _ (hflip e) e (Setoid.refl' _ _)
      have := hself (C.vertexOf e)
      simp only [hL] at *
      linarith
    · show z (L (C.glue e)) (L (C.flip (C.glue e))) = -z (L e) (L (C.flip e))
      have h₁ : C.vertexOf (C.glue e) = C.vertexOf (C.flip e) := PatternedComplex.vertexOf_glue he
      have h₂ : C.vertexOf (C.flip (C.glue e)) = C.vertexOf e := by
        rw [← PatternedComplex.vertexOf_glue (by rwa [C.kind_glue]), C.glue_glue]
      have := hends e _ (hflip e) e (Setoid.refl' _ _)
      have := hself (C.vertexOf e)
      simp only [hL, h₁, h₂] at *
      linarith
    · have hnv : ∀ f, L (C.next f) = L (C.flip f) := fun f => by
        simp only [hL]
        rw [show C.vertexOf (C.next f) = C.vertexOf (C.flip f) from
          (Quotient.sound (show C.vertexSetoid (C.flip f) (C.next f) from
            Relation.EqvGen.rel (C.flip f) (C.next f) (Or.inl (C.next_apply f)))).symm]
      have hne : ∀ f, C.next f ≠ f := fun f e' => by
        have h₁ := h.vertexLabel_vertexOf f
        have h₂ := h.vertexLabel_vertexOf_flip f
        have h₃ := hnv f
        rw [e', hL] at h₃
        exact (Simplicial.ends_ne _).1 (h.injective _ (h₁.symm.trans (h₃.trans h₂)))
      have h3 := h.next_next_next_simplicialComplex
      have hset : C.regionDarts e = {e, C.next e, C.next (C.next e)} := by
        ext f
        simp only [PatternedComplex.mem_regionDarts, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hf => ?_, ?_⟩
        · obtain ⟨k, rfl⟩ := hf.exists_nat_pow_eq
          induction k with
          | zero => simp
          | succ k ih =>
            have hk := ih ⟨k, by simp⟩
            rw [pow_succ', Equiv.Perm.mul_apply]
            rcases hk with hk | hk | hk <;> rw [hk]
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl (h3 e)
        · rintro (rfl | rfl | rfl)
          · exact Equiv.Perm.SameCycle.refl _ _
          · exact ⟨1, by simp⟩
          · exact ⟨2, by rw [zpow_two]; rfl⟩
      rw [hset, Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hne e).symm, fun e' => hne e (by rw [e', h3, ← e'])⟩),
        Finset.sum_pair (hne (C.next e)).symm]
      show z (L e) (L (C.flip e)) + (z (L (C.next e)) (L (C.flip (C.next e))) +
        z (L (C.next (C.next e))) (L (C.flip (C.next (C.next e))))) = 0
      rw [← hnv e, ← hnv (C.next e), ← hnv (C.next (C.next e)), h3]
      have hc₁ : ∀ f, C.cellSetoid f (C.next f) := fun f => by
        rw [C.next_apply]
        exact Setoid.trans' _ (hflip f) (circleSetoid_left C.rot C.flip _)
      have := hends e _ (hc₁ e) _ (Setoid.trans' _ (hc₁ e) (hc₁ _))
      have := hends e _ (Setoid.trans' _ (hc₁ e) (hc₁ _)) e (Setoid.refl' _ _)
      have := hself (C.vertexOf e)
      simp only [hL] at *
      linarith
  obtain ⟨P, s, hs, hsw, hcount, -⟩ :=
    hw.exists_pattern h.isSpherical_simplicialComplex
      fun e he => absurd he (h.kind_simplicialComplex_ne_cap e)
  exact ⟨V, h, P, s, hV, hs, hcount, congrFun hsw⟩

end LowDimensionalTopology.Tower
