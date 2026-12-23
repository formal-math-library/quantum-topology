/-
Tests of `Knot.Link.IsBrunnian`: the reduction to links of `ℝ³` and to the deletion of one
component, the Hopf link, the trivial links and knots as examples, the Hopf link with a distant
circle as a non-example, and invariance under isotopy, relabelling and reversal of components.
-/
import Canon.Knot.Brunnian
import Canon.Knot.Basic.Sanity
import Canon.Knot.Standard.Sanity
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SplitExamples
import Canon.Lemmas.Knot.TrefoilKnotted

namespace Knot.Brunnian.Sanity

open scoped Manifold ContDiff
open Metric Knot.Link Knot.Standard.Sanity

variable {n : ℕ}

/-! ### Reductions -/

/-- For a link of `ℝ³` seen in the 3-sphere the condition can be checked in `ℝ³`: the link is
Brunnian exactly when each of its proper sublinks is isotopic in `ℝ³` to the standard trivial
link. -/
theorem isBrunnian_toSphere_iff (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toSphere.IsBrunnian ↔
      ∀ (m : ℕ) (f : Fin m ↪ Fin n), m < n → (L.sublink f).IsotopicB (trivialLink m) := by
  refine forall_congr' fun m => forall_congr' fun f => imp_congr_right fun _ => ?_
  rw [← Link.toSphere_sublink]
  exact Link.isotopic_toSphere_iff

/-- It is enough to delete one component: a link with `n + 1` components is Brunnian exactly when
each of the `n + 1` sublinks obtained by deleting one component is trivial, because the sublinks
of a trivial link are trivial.  This is the property by which the second source introduces the
Brunnian links. -/
theorem isBrunnian_iff_delete_one
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    L.IsBrunnian ↔ ∀ i : Fin (n + 1),
      (L.sublink (Fin.succAboveEmb i)).IsotopicB (trivialLink n).toSphere := by
  constructor
  · intro h i
    exact h n _ (Nat.lt_succ_self n)
  · intro h m f hm
    obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range f := by
      by_contra hall
      have hsurj : Function.Surjective f := fun i => by_contra fun h => hall ⟨i, h⟩
      have hcard := Fintype.card_le_of_surjective f hsurj
      simp only [Fintype.card_fin] at hcard
      omega
    have hg : ∀ j : Fin m, ∃ z : Fin n, i.succAbove z = f j := fun j =>
      Fin.exists_succAbove_eq fun h => hi ⟨j, h⟩
    choose g hg using hg
    have hginj : Function.Injective g := fun a b hab =>
      f.injective (by rw [← hg a, ← hg b, hab])
    have hsub : L.sublink f = (L.sublink (Fin.succAboveEmb i)).sublink ⟨g, hginj⟩ := by
      refine Link.ext fun j t => ?_
      show L (f j) t = L (i.succAbove (g j)) t
      rw [hg j]
    rw [hsub]
    have h1 := (h i).sublink ⟨g, hginj⟩
    rw [← Link.toSphere_sublink] at h1
    exact h1.trans (sublink_trivialLink_isotopic ⟨g, hginj⟩).toSphere

/-! ### Examples -/

/-- The Hopf link is Brunnian: each of its two components, taken alone, is an unknot.  It is not
a trivial link. -/
theorem isBrunnian_hopfLink :
    hopfLink.toSphere.IsBrunnian ∧ ¬ hopfLink.toSphere.IsotopicB (trivialLink 2).toSphere := by
  refine ⟨(isBrunnian_toSphere_iff _).2 fun m f hm => ?_, fun h =>
    Knot.not_isotopic_hopfLink_unlink (Link.isotopic_trivialLink_iff.1
      (Link.isotopic_toSphere_iff.1 h))⟩
  interval_cases m
  · have h0 : hopfLink.sublink f = trivialLink 0 := Link.ext fun i => i.elim0
    rw [h0]
    exact IsotopicB.refl _
  · have hf : hopfLink.sublink f = hopfLink.component (f 0) := by
      refine Link.ext fun i t => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    rw [hf]
    refine IsotopicB.trans ?_ trivialLink_one_isotopic_unknot.symm
    obtain h | h : f 0 = 0 ∨ f 0 = 1 := by omega
    · rw [h, component_hopfLink_zero]
      exact IsotopicB.refl _
    · rw [h]
      exact Knot.Link.Sanity.isotopic_component_hopfLink_one

/-- Every trivial link is Brunnian: the sublinks of a trivial link are trivial. -/
theorem isBrunnian_trivialLink (n : ℕ) : (trivialLink n).toSphere.IsBrunnian :=
  (isBrunnian_toSphere_iff _).2 fun _ f _ => sublink_trivialLink_isotopic f

/-- Every knot is Brunnian: its only proper sublink has no components. -/
theorem isBrunnian_of_knot (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    K.IsBrunnian := by
  intro m f hm
  obtain rfl : m = 0 := by omega
  have h0 : K.sublink f = (trivialLink 0).toSphere := Link.ext fun i => i.elim0
  rw [h0]
  exact IsotopicB.refl _

/-- A Brunnian link need not be trivial, even with one component: the trefoil is Brunnian and
knotted. -/
theorem isBrunnian_leftTrefoil :
    leftTrefoil.toSphere.IsBrunnian ∧
      ¬ leftTrefoil.toSphere.IsotopicB (trivialLink 1).toSphere :=
  ⟨isBrunnian_of_knot _, fun h => Knot.not_isotopic_leftTrefoil_unknot
    ((Link.isotopic_toSphere_iff.1 h).trans trivialLink_one_isotopic_unknot)⟩

/-- The link without components is Brunnian: it has no proper sublink. -/
theorem isBrunnian_of_no_components (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    L.IsBrunnian :=
  fun _ _ hm => absurd hm (Nat.not_lt_zero _)

/-! ### A non-example -/

/-- The Hopf link together with a distant circle is not Brunnian: after the distant circle is
deleted, the Hopf link is left. -/
theorem not_isBrunnian_hopfWithCircle : ¬ hopfWithCircle.toSphere.IsBrunnian := by
  intro h
  have h2 := (isBrunnian_toSphere_iff _).1 h 2 (Fin.castLEEmb (by norm_num)) (by norm_num)
  rw [hopfWithCircle_sublink] at h2
  exact Knot.not_isotopic_hopfLink_unlink (Link.isotopic_trivialLink_iff.1 h2)

/-! ### Properties -/

/-- The components of a Brunnian link with at least two components are unknots. -/
theorem IsBrunnian.component_isotopic {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsBrunnian) (hn : 2 ≤ n) (i : Fin n) :
    (L.component i).IsotopicB (trivialLink 1).toSphere :=
  h 1 _ (by omega)

/-- Any two components of a Brunnian link with at least three components have linking number
zero. -/
theorem linkingNumber_eq_zero_of_isBrunnian (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (h : L.toSphere.IsBrunnian) (hn : 3 ≤ n) (i j : Fin n) : L.linkingNumber i j = 0 := by
  by_cases hij : i = j
  · rw [hij, Link.linkingNumber_self]
  · let f : Fin 2 ↪ Fin n := ⟨![i, j], fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all⟩
    have h2 := (isBrunnian_toSphere_iff L).1 h 2 f (by omega)
    have h3 := (h2.trans (trivialLink_isotopic_unlink 2)).linkingNumber_eq 0 1
    rw [Link.linkingNumber_sublink, Link.linkingNumber_unlink] at h3
    exact h3

/-- Isotopic links are Brunnian together. -/
theorem isBrunnian_congr {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB L') : L.IsBrunnian ↔ L'.IsBrunnian :=
  ⟨fun hL m f hm => (h.sublink f).symm.trans (hL m f hm),
    fun hL m f hm => (h.sublink f).trans (hL m f hm)⟩

/-- The numbering of the components plays no role: a relabelled link is Brunnian exactly when the
link is. -/
theorem isBrunnian_reindex_iff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (σ : Equiv.Perm (Fin n)) : (L.reindex σ).IsBrunnian ↔ L.IsBrunnian := by
  constructor
  · intro h m f hm
    have hf : L.sublink f = (L.reindex σ).sublink (f.trans σ⁻¹.toEmbedding) := by
      refine Link.ext fun j t => ?_
      show L (f j) t = L (σ (σ⁻¹ (f j))) t
      simp
    rw [hf]
    exact h m _ hm
  · intro h m f hm
    exact h m (f.trans σ.toEmbedding) hm

/-- Reversing some components of a link of the 3-sphere does not change whether it is isotopic to
the trivial link. -/
theorem reorient_isotopic_trivialLink_iff
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (ε : Fin n → Bool) :
    (K.reorient ε).IsotopicB (trivialLink n).toSphere ↔ K.IsotopicB (trivialLink n).toSphere := by
  have hT : ((trivialLink n).toSphere.reorient ε).IsotopicB (trivialLink n).toSphere := by
    rw [← Link.toSphere_reorient]
    exact (reorient_trivialLink_isotopic n ε).toSphere
  constructor
  · intro h
    have h1 := h.reorient ε
    rw [Link.reorient_reorient_self] at h1
    exact h1.trans hT
  · intro h
    exact (h.reorient ε).trans hT

/-- The orientations of the components play no role: a link with some components reversed is
Brunnian exactly when the link is. -/
theorem isBrunnian_reorient_iff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (ε : Fin n → Bool) : (L.reorient ε).IsBrunnian ↔ L.IsBrunnian := by
  have hsub : ∀ (m : ℕ) (f : Fin m ↪ Fin n),
      (L.reorient ε).sublink f = (L.sublink f).reorient (ε ∘ f) := fun m f => rfl
  refine forall_congr' fun m => forall_congr' fun f => imp_congr_right fun _ => ?_
  rw [hsub]
  exact reorient_isotopic_trivialLink_iff _ _

/-- The proper sublinks may as well be compared with the trivial links as unoriented links with
unnumbered components. -/
theorem isBrunnian_iff_unorientedEquivalent
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    L.IsBrunnian ↔ ∀ (m : ℕ) (f : Fin m ↪ Fin n), m < n →
      (L.sublink f).UnorientedEquivalent (trivialLink m).toSphere := by
  refine forall_congr' fun m => forall_congr' fun f => imp_congr_right fun _ => ?_
  constructor
  · intro h
    exact h.equivalent.unorientedEquivalent
  · rintro ⟨σ, ε, h⟩
    have h1 := (reorient_isotopic_trivialLink_iff _ ε).1 h
    have h2 := h1.reindex σ⁻¹
    rw [Link.reindex_reindex, mul_inv_cancel, Link.reindex_one, ← Link.toSphere_reindex] at h2
    exact h2.trans (reindex_trivialLink_isotopic m σ⁻¹).toSphere

end Knot.Brunnian.Sanity
