/-
Tests of the split union of finitely many knots of the 3-sphere.
-/
import Canon.Knot.SplitUnionOfKnots
import Canon.Knot.SplitUnion.Sanity
import Canon.Lemmas.Knot.LinkOfKnots
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Tests for split unions of knots

Any knots have a split union; its components are the knots, in their order, and have linking
numbers zero; for two knots the notion is the split union of two links of `ℝ³`; for one knot it
is isotopy; unlinks are split unions of unknots and the Hopf link is no split union.
-/

namespace Knot

open scoped Manifold
open Metric

namespace SplitUnionOfKnotsSanity

variable {n : ℕ}

/-- The relation depends only on the isotopy classes of the link and of the knots. -/
theorem isSplitUnionOfKnots_congr
    {k k' : Fin n → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hk : ∀ i, (k i).IsotopicB (k' i)) (h : L.IsotopicB K) :
    L.IsSplitUnionOfKnots k ↔ K.IsSplitUnionOfKnots k' := by
  constructor
  · rintro ⟨L', p, r, hiso, hd, hball⟩
    exact ⟨L', p, r, h.symm.trans hiso, hd, fun i => ⟨(hball i).1.trans (hk i), (hball i).2⟩⟩
  · rintro ⟨L', p, r, hiso, hd, hball⟩
    exact ⟨L', p, r, h.trans hiso, hd,
      fun i => ⟨(hball i).1.trans (hk i).symm, (hball i).2⟩⟩

/-- Existence: any finite family of knots has a split union. -/
theorem exists_isSplitUnionOfKnots
    (k : Fin n → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n, L.IsSplitUnionOfKnots k := by
  choose a ha using fun i => Link.exists_isotopic_toSphere (k i)
  choose b hb hmem using fun i : Fin n =>
    (a i).exists_isotopic_forall_mem_closedBall !₂[3 * ((i : ℕ) : ℝ), 0, 0] one_pos
  have hd : Pairwise fun i j : Fin n =>
      Disjoint (closedBall (!₂[3 * ((i : ℕ) : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) 1)
        (closedBall (!₂[3 * ((j : ℕ) : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) 1) := by
    intro i j hij
    apply closedBall_disjoint_closedBall
    refine lt_dist_of_sq_lt ?_
    have hne : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
      have := Fin.val_ne_of_ne hij
      omega
    have h1 : (1 : ℝ) ≤ (((i : ℕ) : ℝ) - (j : ℕ)) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hne)
    simp
    nlinarith
  have hdisj : Pairwise (Function.onFun Disjoint fun i => (b i).carrier) := by
    intro i j hij
    refine Set.disjoint_of_subset ?_ ?_ (hd hij) <;>
      exact Set.iUnion_subset fun l => Set.range_subset_iff.2 fun t => hmem _ l t
  refine ⟨(Link.ofKnots b hdisj).toSphere, Link.ofKnots b hdisj, _, fun _ => 1,
    Link.IsotopicB.refl _, hd, fun i => ⟨?_, fun t => hmem i 0 t⟩⟩
  have e : (Link.ofKnots b hdisj).component i = b i :=
    Link.ext fun l t => by rw [Subsingleton.elim l 0]; rfl
  rw [e]
  exact ((ha i).trans (hb i).toSphere).symm

/-- The components of a split union are the knots, in their order. -/
theorem component_isotopic_of_isSplitUnionOfKnots
    {k : Fin n → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsSplitUnionOfKnots k)
    (i : Fin n) : (L.component i).IsotopicB (k i) := by
  obtain ⟨L', p, r, hiso, -, hball⟩ := h
  exact (hiso.component i).trans (hball i).1

/-- A split union of some knots is the split union of its own components. -/
theorem isSplitUnionOfKnots_components
    {k : Fin n → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsSplitUnionOfKnots k) :
    L.IsSplitUnionOfKnots fun i => L.component i :=
  (isSplitUnionOfKnots_congr
    (fun i => (component_isotopic_of_isSplitUnionOfKnots h i).symm)
    (Link.IsotopicB.refl L)).1 h

/-- Different components of a split union have linking number zero. -/
theorem sphereLinkingNumber_eq_zero_of_isSplitUnionOfKnots
    {k : Fin n → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsSplitUnionOfKnots k)
    {i j : Fin n} (hij : i ≠ j) : L.sphereLinkingNumber i j = 0 := by
  obtain ⟨L', p, r, hiso, hd, hball⟩ := h
  let f : Fin (1 + 1) ↪ Fin n := ⟨![i, j], by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij, hij.symm]⟩
  rw [hiso.sphereLinkingNumber_eq, Link.sphereLinkingNumber_toSphere]
  have hs := SplitUnionSanity.linkingNumber_eq_zero_of_isSplitUnion
    (SplitUnionSanity.isSplitUnion_sublink (L'.sublink f) (p i) (p j) (r i) (r j) (hd hij)
      (fun a t => by fin_cases a; exact (hball i).2 t)
      (fun a t => by fin_cases a; exact (hball j).2 t)) 0 0
  rw [Link.linkingNumber_sublink] at hs
  exact hs

/-- For two knots the notion is the split union of two links of `ℝ³`. -/
theorem isSplitUnionOfKnots_two_iff
    (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (1 + 1)) :
    L.toSphere.IsSplitUnionOfKnots ![K₁.toSphere, K₂.toSphere] ↔ K₁.IsSplitUnion K₂ L := by
  have e₁ : ∀ M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (1 + 1),
      M.sublink (Fin.castAddEmb 1) = M.component 0 :=
    fun M => Link.ext fun l t => by rw [Subsingleton.elim l 0]; rfl
  have e₂ : ∀ M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (1 + 1),
      M.sublink (Fin.natAddEmb 1) = M.component 1 :=
    fun M => Link.ext fun l t => by rw [Subsingleton.elim l 0]; rfl
  constructor
  · rintro ⟨L', p, r, hiso, hd, hball⟩
    refine ⟨L', p 0, p 1, r 0, r 1, Link.isotopic_toSphere_iff.1 hiso,
      hd (by decide : (0 : Fin 2) ≠ 1), ⟨?_, fun a t => ?_⟩, ?_, fun a t => ?_⟩
    · rw [e₁]
      exact Link.isotopic_toSphere_iff.1 (hball 0).1
    · rw [Subsingleton.elim a 0]
      exact (hball 0).2 t
    · rw [e₂]
      exact Link.isotopic_toSphere_iff.1 (hball 1).1
    · rw [Subsingleton.elim a 0]
      exact (hball 1).2 t
  · rintro ⟨L', p₁, p₂, r₁, r₂, hiso, hd, ⟨ha, h₁⟩, hb, h₂⟩
    rw [e₁] at ha
    rw [e₂] at hb
    refine ⟨L', ![p₁, p₂], ![r₁, r₂], hiso.toSphere, fun a b hab => ?_, fun a => ?_⟩
    · fin_cases a <;> fin_cases b <;>
        first
          | exact absurd rfl hab
          | exact hd
          | exact hd.symm
    · fin_cases a
      · exact ⟨ha.toSphere, h₁ 0⟩
      · exact ⟨hb.toSphere, h₂ 0⟩

/-- Uniqueness for two knots of `ℝ³`: two split unions of them are isotopic. -/
theorem isotopic_of_isSplitUnionOfKnots_two
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (1 + 1)}
    (h : L.toSphere.IsSplitUnionOfKnots ![K₁.toSphere, K₂.toSphere])
    (h' : L'.toSphere.IsSplitUnionOfKnots ![K₁.toSphere, K₂.toSphere]) :
    L.toSphere.IsotopicB L'.toSphere :=
  (SplitUnionSanity.isotopic_of_isSplitUnion ((isSplitUnionOfKnots_two_iff K₁ K₂ L).1 h)
    ((isSplitUnionOfKnots_two_iff K₁ K₂ L').1 h')).toSphere

/-- A split union of one knot is a knot isotopic to it. -/
theorem isSplitUnionOfKnots_one_iff
    (k : Fin 1 → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    L.IsSplitUnionOfKnots k ↔ L.IsotopicB (k 0) := by
  have e : L.component 0 = L := Link.ext fun l t => by rw [Subsingleton.elim l 0]; rfl
  constructor
  · intro h
    exact e ▸ component_isotopic_of_isSplitUnionOfKnots h 0
  · intro h
    obtain ⟨L', hL'⟩ := exists_isSplitUnionOfKnots k
    have h' := component_isotopic_of_isSplitUnionOfKnots hL' 0
    have e' : L'.component 0 = L' := Link.ext fun l t => by rw [Subsingleton.elim l 0]; rfl
    rw [e'] at h'
    exact (isSplitUnionOfKnots_congr (fun i => Link.IsotopicB.refl _)
      (h.trans h'.symm)).2 hL'

/-- With no knots every link without components is a split union. -/
theorem isSplitUnionOfKnots_zero
    (k : Fin 0 → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) : L.IsSplitUnionOfKnots k := by
  obtain ⟨L', hL'⟩ := exists_isSplitUnionOfKnots k
  exact (isSplitUnionOfKnots_congr (fun i => i.elim0) (Link.isotopic_of_zero L L')).2 hL'

/-- The unlink with `n` components is the split union of `n` unknots. -/
theorem isSplitUnionOfKnots_unlink (n : ℕ) :
    (unlink n).toSphere.IsSplitUnionOfKnots fun _ => unknot.toSphere := by
  refine ⟨unlink n, fun i => !₂[3 * ((i : ℕ) : ℝ), 0, 0], fun _ => 1, Link.IsotopicB.refl _,
    fun i j hij => ?_, fun i => ⟨?_, fun t => ?_⟩⟩
  · apply closedBall_disjoint_closedBall
    refine lt_dist_of_sq_lt ?_
    have hne : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
      have := Fin.val_ne_of_ne hij
      omega
    have h1 : (1 : ℝ) ≤ (((i : ℕ) : ℝ) - (j : ℕ)) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hne)
    simp
    nlinarith
  · have e : (unlink n).component i = (unlink 1).translate !₂[3 * ((i : ℕ) : ℝ), 0, 0] :=
      Link.ext fun l t => by
        show unlink n i t = unlink 1 l t + _
        rw [unlink_apply, unlink_apply, Subsingleton.elim l 0]
        ext a
        fin_cases a <;> simp
        ring
    rw [e]
    exact ((Link.translate_isotopic _ _).trans
      (Link.IsotopicB.of_eq unlink_one_eq_unknot)).toSphere
  · rw [mem_closedBall]
    refine dist_le_of_sq_le zero_le_one ?_
    rw [unlink_apply]
    simp

/-- The Hopf link is no split union of knots. -/
theorem not_isSplitUnionOfKnots_hopfLink
    (k : Fin 2 → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ hopfLink.toSphere.IsSplitUnionOfKnots k := fun h => by
  have h0 := sphereLinkingNumber_eq_zero_of_isSplitUnionOfKnots h (i := 0) (j := 1) (by decide)
  rw [Link.sphereLinkingNumber_toSphere,
    Link.linkingNumber_hopfLink (i := 0) (j := 1) (by decide)] at h0
  exact absurd h0 (by norm_num)

/-- The unlink with two components is no split union of the unknot and a trefoil. -/
theorem not_isSplitUnionOfKnots_unlink_leftTrefoil :
    ¬ (unlink (1 + 1)).toSphere.IsSplitUnionOfKnots ![unknot.toSphere, leftTrefoil.toSphere] :=
  fun h => SplitUnionSanity.not_isSplitUnion_unknot_leftTrefoil
    ((isSplitUnionOfKnots_two_iff _ _ _).1 h)

/-- The sheared unlink is a split union of two unknots, though no two disjoint balls contain its
components as they lie. -/
theorem isSplitUnionOfKnots_shearedUnlink :
    (shearedUnlink : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (1 + 1)).toSphere.IsSplitUnionOfKnots ![unknot.toSphere, unknot.toSphere] :=
  (isSplitUnionOfKnots_two_iff _ _ _).2 SplitUnionSanity.isSplitUnion_shearedUnlink.1

end SplitUnionOfKnotsSanity

end Knot
