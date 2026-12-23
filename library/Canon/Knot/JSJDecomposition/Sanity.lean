/-
Tests for the JSJ decomposition of a link complement.
-/
import Canon.Knot.JSJDecomposition
import Canon.Knot.CompactComplement.Sanity
import Canon.Knot.SplitLink
import Canon.Manifold3.GeometricDecomposition.Sanity
import Canon.Manifold3.JSJDecomposition.Sanity
import Canon.Lemmas.Kirby.HopfDisc
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SplitSphere
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.UnitUnlink
import Canon.Lemmas.Manifold3.BoundaryComponent
import Canon.Lemmas.Manifold3.EmptyFamily
import Canon.Lemmas.Topology.PuncturedPlaneLoop
import Canon.Lemmas.Topology.SphereProjectivization

/-!
# Tests for `Knot.Link.IsJSJDecomposition`

Split components. A sublink with at most one component is non-split, so a knot is its own split
component; a non-split link has one split component, the link itself; the split components of a
link are disjoint and cover it; a split link with two components has two, its components. A link
of `ℝ³` whose components lie on the two sides of a plane is split when it is carried to the
3-sphere, as it is in `ℝ³` (`Knot.Link.IsSplitLink`); the unlink of two circles is an example.

The numbering of a sublink is harmless: two numberings of the same components give the same
compact complements.

A non-split link with two components: the Hopf link, the great circles `(e^{it}, 0)` and
`(0, e^{it})`, each of which winds once around the other, so that no homeomorphism of the sphere
moves them to the two sides of a round 2-sphere. It is its own split component, and a JSJ
decomposition of its complement is a compact complement of the whole link with its JSJ tori.

Examples. The unknot, the great circle of the 3-sphere: a JSJ decomposition of its complement is
a compact complement of the knot, for instance the solid torus `x₂² + x₃² ≥ 1/2`, with no torus.
A split link, the unlink of two components: its JSJ decompositions consist of a compact
complement of each of the two circles, with no torus; the complement of the whole link plays no
role. The link without components: the whole sphere, with no torus.

Non-examples. A torus parallel to the boundary of the solid torus is not a JSJ torus of the
unknot; the sphere, or the sphere without the knot, is not the complement in a JSJ decomposition;
a compact complement of the unlink of two components, put at the whole link, is not a JSJ
decomposition.

Properties. For a non-split link, in particular for a knot, the notion is a compact complement
with a JSJ decomposition of it (`Manifold3.IsJSJDecomposition`) by essential tori; the JSJ
decomposition of a split link of two knots is the pair of the JSJ decompositions of the two
knots. At a split component the complement is compact, not empty and misses the sublink, the
tori are finitely many essential tori, they cut the complement into pieces that are Seifert
fibred or hyperbolic of finite volume, and none of them can be left out; nothing is put at the
other sets of components.

Minimality. No proper subfamily of the tori of a JSJ decomposition is admissible, an admissible
family with an admissible proper subfamily is not a JSJ decomposition, and no JSJ family properly
contains another one; the empty family is a JSJ decomposition as soon as it is admissible,
whatever other admissible families the complement has. The first fails for maximal admissible
families and the second and third fail for arbitrary admissible ones.
-/

namespace Knot

namespace Link

open Set Metric
open scoped Manifold Set.Notation Real

section Split

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A sublink with at most one component is non-split. -/
theorem not_isSplitOn_of_subsingleton {s : Set (Fin n)} (hs : s.Subsingleton) :
    ¬ L.IsSplitOn s := by
  rintro ⟨h, v, c, a, ⟨i, hi⟩, ⟨j, hj⟩, -, -⟩
  obtain rfl := hs hi.1 hj.1
  exact hj.2 hi.2

/-- The empty link and a knot are non-split, and so are all their sublinks. -/
theorem not_isSplitOn_of_le_one (hn : n ≤ 1) (s : Set (Fin n)) : ¬ L.IsSplitOn s := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  exact not_isSplitOn_of_subsingleton (subsingleton_of_subsingleton)

/-- In a split sublink there are two different components. -/
theorem IsSplitOn.exists_ne {s : Set (Fin n)} (h : L.IsSplitOn s) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j := by
  obtain ⟨-, -, -, a, ⟨i, hi⟩, ⟨j, hj⟩, -, -⟩ := h
  exact ⟨i, hi.1, j, hj.1, fun hij => hj.2 (hij ▸ hi.2)⟩

/-- A set of components that is split stays split when components that were not in it change:
being split is a property of the sublink alone. -/
theorem isSplitOn_congr {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {s : Set (Fin n)} (h : ∀ i ∈ s, L i = L' i) : L.IsSplitOn s ↔ L'.IsSplitOn s := by
  constructor
  · rintro ⟨g, v, c, a, h1, h2, h3, h4⟩
    exact ⟨g, v, c, a, h1, h2, fun i hi t => by rw [← h i hi.1]; exact h3 i hi t,
      fun i hi t => by rw [← h i hi.1]; exact h4 i hi t⟩
  · rintro ⟨g, v, c, a, h1, h2, h3, h4⟩
    exact ⟨g, v, c, a, h1, h2, fun i hi t => by rw [h i hi.1]; exact h3 i hi t,
      fun i hi t => by rw [h i hi.1]; exact h4 i hi t⟩

/-- A non-split link has exactly one split component: the set of all its components. -/
theorem isSplitComponent_iff_of_not_isSplitOn_univ (h : ¬ L.IsSplitOn univ) (s : Set (Fin n)) :
    L.IsSplitComponent s ↔ s = univ := by
  constructor
  · intro hs
    exact eq_univ_of_univ_subset (hs.2 h (subset_univ s))
  · rintro rfl
    exact ⟨h, fun t _ _ => subset_univ t⟩

/-- The split component of a knot is the knot. -/
theorem isSplitComponent_iff_of_eq_one {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (s : Set (Fin 1)) : K.IsSplitComponent s ↔ s = univ :=
  isSplitComponent_iff_of_not_isSplitOn_univ (not_isSplitOn_of_le_one le_rfl univ) s

/-- The empty link has one split component, without components; it is non-split. -/
theorem isSplitComponent_empty_of_eq_zero
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) : L.IsSplitComponent ∅ := by
  rw [isSplitComponent_iff_of_not_isSplitOn_univ (not_isSplitOn_of_le_one (by norm_num) univ)]
  exact (Subsingleton.elim _ _)

/-- A split component is non-split, and it is not empty when the link has a component. -/
theorem IsSplitComponent.not_isSplitOn_and_nonempty {s : Set (Fin n)} (hs : L.IsSplitComponent s)
    (hn : 0 < n) : ¬ L.IsSplitOn s ∧ s.Nonempty := by
  refine ⟨hs.1, nonempty_iff_ne_empty.2 ?_⟩
  rintro rfl
  exact hs.2 (not_isSplitOn_of_subsingleton (subsingleton_singleton (a := (⟨0, hn⟩ : Fin n))))
    (empty_subset _) rfl

/-- Two different split components have no component in common: the union of two non-split
sublinks with a common component is non-split. -/
theorem IsSplitComponent.eq_of_not_disjoint {s t : Set (Fin n)} (hs : L.IsSplitComponent s)
    (ht : L.IsSplitComponent t) (hst : ¬ Disjoint s t) : s = t := by
  obtain ⟨k, hks, hkt⟩ := not_disjoint_iff.1 hst
  have hu : ¬ L.IsSplitOn (s ∪ t) := by
    rintro ⟨g, v, c, a, ⟨i, hi, hia⟩, ⟨j, hj, hja⟩, h3, h4⟩
    by_cases hka : k ∈ a
    · rcases hj with hj | hj
      · exact hs.1 ⟨g, v, c, a, ⟨k, hks, hka⟩, ⟨j, hj, hja⟩,
          fun i hi t => h3 i ⟨Or.inl hi.1, hi.2⟩ t, fun i hi t => h4 i ⟨Or.inl hi.1, hi.2⟩ t⟩
      · exact ht.1 ⟨g, v, c, a, ⟨k, hkt, hka⟩, ⟨j, hj, hja⟩,
          fun i hi t => h3 i ⟨Or.inr hi.1, hi.2⟩ t, fun i hi t => h4 i ⟨Or.inr hi.1, hi.2⟩ t⟩
    · rcases hi with hi | hi
      · exact hs.1 ⟨g, v, c, a, ⟨i, hi, hia⟩, ⟨k, hks, hka⟩,
          fun i hi t => h3 i ⟨Or.inl hi.1, hi.2⟩ t, fun i hi t => h4 i ⟨Or.inl hi.1, hi.2⟩ t⟩
      · exact ht.1 ⟨g, v, c, a, ⟨i, hi, hia⟩, ⟨k, hkt, hka⟩,
          fun i hi t => h3 i ⟨Or.inr hi.1, hi.2⟩ t, fun i hi t => h4 i ⟨Or.inr hi.1, hi.2⟩ t⟩
  exact subset_antisymm ((hs.2 hu subset_union_left).trans' subset_union_right |> fun h => by
      exact (ht.2 hu subset_union_right).trans' subset_union_left)
    ((hs.2 hu subset_union_left).trans' subset_union_right)

/-- Every component of a link lies in a split component: the split components cover the link. -/
theorem exists_isSplitComponent_mem (i : Fin n) : ∃ s, L.IsSplitComponent s ∧ i ∈ s := by
  obtain ⟨s, hs, hmax⟩ := (Set.toFinite {s : Set (Fin n) | ¬ L.IsSplitOn s}).exists_le_maximal
    (a := {i}) (not_isSplitOn_of_subsingleton subsingleton_singleton)
  exact ⟨s, hmax, hs rfl⟩

/-- The split components of a split link with two components are its two components. -/
theorem isSplitComponent_iff_of_isSplitOn_univ
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} (h : L.IsSplitOn univ)
    (s : Set (Fin 2)) : L.IsSplitComponent s ↔ s = {0} ∨ s = {1} := by
  have key : ∀ i : Fin 2, L.IsSplitComponent {i} := by
    intro i
    refine ⟨not_isSplitOn_of_subsingleton subsingleton_singleton, fun t ht hit x hx => ?_⟩
    by_contra hxi
    apply ht
    have : t = univ := by
      refine eq_univ_of_forall fun y => ?_
      have hi : i ∈ t := hit rfl
      fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all
    rw [this]
    exact h
  constructor
  · intro hs
    obtain ⟨i, hi⟩ := (hs.not_isSplitOn_and_nonempty (by norm_num)).2
    have := (key i).eq_of_not_disjoint hs (not_disjoint_iff.2 ⟨i, rfl, hi⟩)
    subst this
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact key 0
    · exact key 1

end Split

section Sphere

theorem inner_stereoInv_sub (v x : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    inner ℝ (!₂[v 0, v 1, v 2, c] : EuclideanSpace ℝ (Fin 4))
        (stereoInv x : EuclideanSpace ℝ (Fin 4)) - c =
      2 * (inner ℝ v x - c) / (‖x‖ ^ 2 + 1) := by
  have h : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  rw [stereoInv_apply]
  simp only [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  simp
  field_simp
  ring

theorem isSplitOn_univ_toSphere_of_forall_inner_lt {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (S : Set (Fin n)) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (h1 : ∀ i ∈ S, ∀ t, inner ℝ v (L i t) < c) (h2 : ∀ i ∉ S, ∀ t, c < inner ℝ v (L i t)) :
    L.toSphere.IsSplitOn univ ∧ L.IsSplitLink := by
  refine ⟨⟨Homeomorph.refl _, !₂[v 0, v 1, v 2, c], c, S, by simpa using hS,
    by simpa [sdiff_eq] using hS', fun i hi t => ?_, fun i hi t => ?_⟩,
    isSplitLink_of_forall_inner_lt v c S hS hS' h1 h2⟩
  · have h := inner_stereoInv_sub v (L i t) c
    have hpos : (0 : ℝ) < ‖L i t‖ ^ 2 + 1 := by positivity
    have h3 : 2 * (inner ℝ v (L i t) - c) / (‖L i t‖ ^ 2 + 1) < 0 :=
      div_neg_of_neg_of_pos (by linarith [h1 i hi.2 t]) hpos
    rw [Homeomorph.refl_apply, toSphere_apply, id_eq]
    linarith
  · have h := inner_stereoInv_sub v (L i t) c
    have hpos : (0 : ℝ) < ‖L i t‖ ^ 2 + 1 := by positivity
    have h3 : 0 < 2 * (inner ℝ v (L i t) - c) / (‖L i t‖ ^ 2 + 1) :=
      div_pos (by linarith [h2 i hi.2 t]) hpos
    rw [Homeomorph.refl_apply, toSphere_apply, id_eq]
    linarith

/-- The unlink of two components, two unit circles of a plane with centres at distance `3`, is
split in the 3-sphere: the plane `x₀ = 3/2` separates the circles. -/
theorem isSplitOn_univ_unlink_two : (Knot.unlink 2).toSphere.IsSplitOn univ := by
  refine (isSplitOn_univ_toSphere_of_forall_inner_lt (Knot.unlink 2)
    (EuclideanSpace.single 0 1) (3 / 2) {0} ⟨0, rfl⟩ ⟨1, by simp⟩ ?_ ?_).1
  · rintro i rfl t
    have : (Knot.unlink 2) 0 t = unlinkCurve 0 t := rfl
    rw [this, EuclideanSpace.inner_single_left]
    simp [unlinkCurve]
    linarith [Real.cos_le_one t]
  · intro i hi t
    have hi1 : i = 1 := by
      fin_cases i
      · exact absurd rfl hi
      · rfl
    subst hi1
    have : (Knot.unlink 2) 1 t = unlinkCurve 1 t := rfl
    rw [this, EuclideanSpace.inner_single_left]
    simp [unlinkCurve]
    linarith [Real.neg_one_le_cos t]

end Sphere

section General

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {X : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- Link with `Manifold3.IsJSJDecomposition`. A family of tori of a space is a minimal admissible
family, as in `Knot.Link.IsJSJDecomposition`, exactly when it is a JSJ decomposition of the space
and its tori are essential. -/
theorem minimal_admissible_iff {Y : Type*} [TopologicalSpace Y] {𝒮 : Set (Set Y)} :
    Minimal (fun 𝒮 : Set (Set Y) => Manifold3.IsGeometricDecomposition 𝒮 ∧
        ∀ A ∈ 𝒮, Manifold3.IsEssentialTorus A) 𝒮 ↔
      Manifold3.IsJSJDecomposition 𝒮 ∧ ∀ A ∈ 𝒮, Manifold3.IsEssentialTorus A := by
  constructor
  · intro h
    refine ⟨⟨h.1.1, fun 𝒮' h' hg => ?_⟩, h.1.2⟩
    exact h'.2 (h.2 ⟨hg, fun A hA => h.1.2 A (h'.1 hA)⟩ h'.1)
  · rintro ⟨⟨hg, hm⟩, he⟩
    refine ⟨⟨hg, he⟩, fun 𝒮' h' hle => ?_⟩
    by_contra hne
    exact hm 𝒮' ⟨hle, hne⟩ h'.1

/-- The choice of the numbering is harmless, one direction: the solid tori of a tube of a
sublink, taken in the order of another numbering of the same components, form a tube of the
sublink in that numbering, with the same exterior. -/
theorem IsCompactComplement.of_range_subset {m m' : ℕ} {f : Fin m ↪ Fin n} {g : Fin m' ↪ Fin n}
    (h : (L.sublink f).IsCompactComplement X) (hfg : range f ⊆ range g)
    (hgf : range g ⊆ range f) : (L.sublink g).IsCompactComplement X := by
  obtain ⟨T, rfl⟩ := h
  choose τ hτ using fun j => hgf (mem_range_self j)
  have hinj : Function.Injective τ := fun a b hab => g.injective (by rw [← hτ a, ← hτ b, hab])
  have hsurj : Function.Surjective τ := fun j => by
    obtain ⟨j', hj'⟩ := hfg (mem_range_self j)
    exact ⟨j', f.injective (by rw [hτ, hj'])⟩
  refine ⟨{ toFun := fun j => T (τ j)
            contMDiff' := fun j => T.contMDiff _
            periodic' := fun j => T.periodic _
            mfderiv_injective' := fun j => T.mfderiv_injective _
            injective' := fun i j s t w w' h => ⟨hinj (T.injective h).1, (T.injective h).2⟩
            core' := fun j t => by
              rw [T.core]
              change L (f (τ j)) t = L (g j) t
              rw [hτ] }, ?_⟩
  simp only [Tube.exterior, Tube.openTube]
  congr 1
  exact (hsurj.iUnion_comp fun j => T j '' (univ ×ˢ ball (0 : ℂ) 1)).symm

/-- The choice of the numbering is harmless: two numberings of the same set of components of a
link give sublinks with the same compact complements. -/
theorem isCompactComplement_sublink_iff_of_range_eq {m m' : ℕ} (f : Fin m ↪ Fin n)
    (g : Fin m' ↪ Fin n) (h : range f = range g) :
    (L.sublink f).IsCompactComplement X ↔ (L.sublink g).IsCompactComplement X :=
  ⟨fun hf => hf.of_range_subset h.subset h.superset,
    fun hg => hg.of_range_subset h.superset h.subset⟩

/-- The sublink of all the components, however numbered, has the compact complements of the
link. -/
theorem exists_sublink_univ_iff :
    (∃ (m : ℕ) (f : Fin m ↪ Fin n), range f = univ ∧ (L.sublink f).IsCompactComplement X) ↔
      L.IsCompactComplement X := by
  constructor
  · rintro ⟨m, f, hf, h⟩
    exact (isCompactComplement_sublink_iff_of_range_eq f (Function.Embedding.refl _)
      (hf.trans range_id.symm)).1 h
  · intro h
    exact ⟨n, Function.Embedding.refl _, range_id, h⟩

/-- The sublink of one component is that component, as a knot. -/
theorem exists_sublink_singleton_iff (i : Fin n) :
    (∃ (m : ℕ) (f : Fin m ↪ Fin n), range f = {i} ∧ (L.sublink f).IsCompactComplement X) ↔
      (L.component i).IsCompactComplement X := by
  constructor
  · rintro ⟨m, f, hf, h⟩
    have hfi : ∀ j, f j = i := fun j => by
      have h1 : f j ∈ range f := mem_range_self j
      rwa [hf] at h1
    have hm : m = 1 := by
      have h1 : m ≤ 1 := Fin.subsingleton_iff_le_one.1
        ⟨fun a b => f.injective ((hfi a).trans (hfi b).symm)⟩
      obtain ⟨j, -⟩ : i ∈ range f := hf ▸ rfl
      have := j.pos
      omega
    subst hm
    have : L.sublink f = L.component i := Link.ext fun j t => by
      change L (f j) t = L i t
      rw [hfi]
    rwa [this] at h
  · intro h
    refine ⟨1, ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩, ?_, h⟩
    ext j
    exact ⟨fun ⟨_, hy⟩ => hy.symm, fun hj => ⟨0, hj.symm⟩⟩


/-- The notion of the source for a non-split link, and the link with
`Manifold3.IsJSJDecomposition`. A JSJ decomposition of the complement of a non-split link is a
compact complement `M univ` of the link with a JSJ decomposition of it by essential tori, and
nothing at the other sets of components. -/
theorem isJSJDecomposition_iff_of_not_isSplitOn_univ (h : ¬ L.IsSplitOn univ)
    (M : Set (Fin n) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (𝒯 : Set (Fin n) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    L.IsJSJDecomposition M 𝒯 ↔
      L.IsCompactComplement (M univ) ∧ (∀ A ∈ 𝒯 univ, A ⊆ M univ) ∧
        Manifold3.IsJSJDecomposition ((fun A => M univ ↓∩ A) '' 𝒯 univ) ∧
        (∀ A ∈ 𝒯 univ, Manifold3.IsEssentialTorus (M univ ↓∩ A)) ∧
        ∀ s, s ≠ univ → M s = ∅ ∧ 𝒯 s = ∅ := by
  unfold IsJSJDecomposition
  simp only [isSplitComponent_iff_of_not_isSplitOn_univ h]
  constructor
  · intro H
    obtain ⟨h1, h2, h3⟩ := (H univ).1 rfl
    rw [minimal_admissible_iff] at h3
    exact ⟨exists_sublink_univ_iff.1 h1, h2, h3.1, fun A hA => h3.2 _ (mem_image_of_mem _ hA),
      fun s hs => (H s).2 hs⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ s
    refine ⟨?_, h5 s⟩
    rintro rfl
    refine ⟨exists_sublink_univ_iff.2 h1, h2, minimal_admissible_iff.2 ⟨h3, ?_⟩⟩
    rintro _ ⟨A, hA, rfl⟩
    exact h4 A hA

/-- A JSJ decomposition of the complement of a knot: a compact complement of the knot with a JSJ
decomposition of it by essential tori. A knot has two sets of components, the empty one and the
knot, and nothing is put at the empty one. -/
theorem isJSJDecomposition_knot_iff {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (M : Set (Fin 1) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (𝒯 : Set (Fin 1) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    K.IsJSJDecomposition M 𝒯 ↔
      K.IsCompactComplement (M univ) ∧ (∀ A ∈ 𝒯 univ, A ⊆ M univ) ∧
        Manifold3.IsJSJDecomposition ((fun A => M univ ↓∩ A) '' 𝒯 univ) ∧
        (∀ A ∈ 𝒯 univ, Manifold3.IsEssentialTorus (M univ ↓∩ A)) ∧ M ∅ = ∅ ∧ 𝒯 ∅ = ∅ := by
  rw [isJSJDecomposition_iff_of_not_isSplitOn_univ (not_isSplitOn_of_le_one le_rfl univ)]
  have key : (∀ s : Set (Fin 1), s ≠ univ → M s = ∅ ∧ 𝒯 s = ∅) ↔ M ∅ = ∅ ∧ 𝒯 ∅ = ∅ := by
    constructor
    · intro H
      exact H ∅ (empty_ne_univ)
    · intro H s hs
      have : s = ∅ := by
        rcases s.eq_empty_or_nonempty with h0 | ⟨i, hi⟩
        · exact h0
        · exact absurd (eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi) hs
      rw [this]
      exact H
  rw [key]

/-- Degenerate case: the link without components. It is non-split, its complement is the whole
sphere, which is Seifert fibred, and there is no torus. -/
theorem isJSJDecomposition_fin_zero_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (M : Set (Fin 0) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (𝒯 : Set (Fin 0) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    L.IsJSJDecomposition M 𝒯 ↔ M univ = univ ∧ 𝒯 univ = ∅ := by
  have hgeo : ∀ X : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), X = univ →
      Manifold3.IsGeometricDecomposition (∅ : Set (Set ↥X)) := by
    rintro _ rfl
    have h0 : Manifold3.IsGeometricDecomposition (∅ : Set (Set Manifold3.sphere3)) :=
      ((Manifold3.minimal_isGeometricDecomposition_sphere3_iff ∅).1.2 rfl).1
    have e : Manifold3.sphere3 ≃ₜ ↥(univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
      (Homeomorph.Set.univ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).symm
    have := h0.image_homeomorph e
    rwa [image_empty] at this
  rw [isJSJDecomposition_iff_of_not_isSplitOn_univ (not_isSplitOn_of_le_one (by norm_num) univ),
    CompactComplementSanity.isCompactComplement_fin_zero_iff]
  constructor
  · rintro ⟨h1, -, h3, -, -⟩
    exact ⟨h1, image_eq_empty.1
      ((Manifold3.isJSJDecomposition_iff_eq_empty (hgeo _ h1) _).1 h3)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, by simp [h2], ?_, by simp [h2], fun s hs => absurd (Subsingleton.elim s univ) hs⟩
    rw [h2, image_empty]
    exact (Manifold3.isJSJDecomposition_iff_eq_empty (hgeo _ h1) _).2 rfl

end General

section Unknot

open SphereTube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {X : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A compact complement of an unknot is a solid torus, which is Seifert fibred: the empty family
is a geometric decomposition of it. -/
theorem isGeometricDecomposition_empty_of_isotopicB_greatCircle (hK : K.IsotopicB greatCircle)
    (hX : K.IsCompactComplement X) :
    Manifold3.IsGeometricDecomposition (∅ : Set (Set ↥X)) := by
  obtain ⟨e⟩ := CompactComplementSanity.nonempty_homeomorph_of_isotopicB hK hX
    CompactComplementSanity.isCompactComplement_greatCircle
  obtain ⟨e'⟩ := CompactComplementSanity.nonempty_homeomorph_of_isCompactComplement_greatCircle
    CompactComplementSanity.isCompactComplement_greatCircle
  have h0 : Manifold3.IsGeometricDecomposition
      (∅ : Set (Set (closedBall (0 : ℂ) 1 × Circle))) :=
    ((Manifold3.minimal_isGeometricDecomposition_solidTorus_iff ∅).2 rfl).1
  have := h0.image_homeomorph (e'.trans e.symm)
  rwa [image_empty] at this

/-- Example of the source's kind: the unknot. The JSJ decompositions of the complement of an
unknot are the compact complements of the knot, which are solid tori, without any torus. -/
theorem isJSJDecomposition_iff_of_isotopicB_greatCircle (hK : K.IsotopicB greatCircle)
    (M : Set (Fin 1) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (𝒯 : Set (Fin 1) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    K.IsJSJDecomposition M 𝒯 ↔ K.IsCompactComplement (M univ) ∧ M ∅ = ∅ ∧ ∀ s, 𝒯 s = ∅ := by
  rw [isJSJDecomposition_knot_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h5, fun s => ?_⟩
    have h7 : (fun A => M univ ↓∩ A) '' 𝒯 univ = ∅ :=
      (Manifold3.isJSJDecomposition_iff_eq_empty
        (isGeometricDecomposition_empty_of_isotopicB_greatCircle hK h1) _).1 h3
    rcases s.eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · rw [h0, h6]
    · have hs : s = univ := eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi
      rw [hs]
      exact image_eq_empty.1 h7
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by simp [h3], ?_, by simp [h3], h2, h3 ∅⟩
    rw [h3, image_empty]
    exact (Manifold3.isJSJDecomposition_iff_eq_empty
      (isGeometricDecomposition_empty_of_isotopicB_greatCircle hK h1) _).2 rfl

/-- Example of the source's kind, in coordinates: the complement of the great circle
`x₂ = x₃ = 0` of the 3-sphere, taken as the solid torus `x₂² + x₃² ≥ 1/2`, with no torus, is a
JSJ decomposition of the complement of the unknot. -/
theorem isJSJDecomposition_greatCircle :
    greatCircle.IsJSJDecomposition (fun s => {y | s = univ ∧ 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2})
      (fun _ => ∅) := by
  rw [isJSJDecomposition_iff_of_isotopicB_greatCircle (IsotopicB.refl _)]
  refine ⟨?_, ?_, fun _ => rfl⟩
  · have : {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (univ : Set (Fin 1)) = univ ∧ 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} =
        {y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} := by
      ext y
      simp
    rw [this]
    exact CompactComplementSanity.isCompactComplement_greatCircle
  · ext y
    simp [empty_ne_univ]

/-- Non-example: a torus too many. The torus `x₂² + x₃² = 3/4`, which is parallel to the boundary
of the solid torus `x₂² + x₃² ≥ 1/2`, is not a JSJ torus of the complement of the unknot. -/
theorem not_isJSJDecomposition_greatCircle_singleton :
    ¬ greatCircle.IsJSJDecomposition (fun s => {y | s = univ ∧ 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2})
      (fun _ => {{y | y.1 2 ^ 2 + y.1 3 ^ 2 = 3 / 4}}) := by
  rw [isJSJDecomposition_iff_of_isotopicB_greatCircle (IsotopicB.refl _)]
  rintro ⟨-, -, h⟩
  exact singleton_ne_empty _ (h univ)

/-- Non-example: the complement must be compact. The whole sphere, or the sphere without the
knot, with no torus, is not a JSJ decomposition of the complement of the unknot. -/
theorem not_isJSJDecomposition_greatCircle_compl :
    ¬ greatCircle.IsJSJDecomposition (fun _ => univ) (fun _ => ∅) ∧
      ¬ greatCircle.IsJSJDecomposition (fun s => {y | s = univ ∧ y ∉ greatCircle.carrier})
        (fun _ => ∅) := by
  constructor
  · rw [isJSJDecomposition_iff_of_isotopicB_greatCircle (IsotopicB.refl _)]
    rintro ⟨-, h, -⟩
    exact (Set.Nonempty.ne_empty ⟨greatCircle 0 0, mem_univ _⟩) h
  · rw [isJSJDecomposition_iff_of_isotopicB_greatCircle (IsotopicB.refl _)]
    rintro ⟨h, -, -⟩
    have : {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (univ : Set (Fin 1)) = univ ∧ y ∉ greatCircle.carrier} = greatCircle.carrierᶜ := by
      ext y
      simp
    rw [this] at h
    exact CompactComplementSanity.not_isCompactComplement_compl_carrier one_pos h

/-- A JSJ decomposition of the complement of a knot `K` that is given by a set `X` and a family
`𝒮` put at the knot: `X` is a compact complement of `K` and `𝒮` is a JSJ decomposition of `X` by
essential tori. -/
theorem isJSJDecomposition_knot_iff_of_eq
    {M : Set (Fin 1) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {𝒯 : Set (Fin 1) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
    {𝒮 : Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))} (hM : M univ = X)
    (h𝒯 : 𝒯 univ = 𝒮) (hM0 : M ∅ = ∅) (h𝒯0 : 𝒯 ∅ = ∅) :
    K.IsJSJDecomposition M 𝒯 ↔
      K.IsCompactComplement X ∧ (∀ A ∈ 𝒮, A ⊆ X) ∧
        Manifold3.IsJSJDecomposition ((fun A => X ↓∩ A) '' 𝒮) ∧
        ∀ A ∈ 𝒮, Manifold3.IsEssentialTorus (X ↓∩ A) := by
  subst hM h𝒯
  rw [isJSJDecomposition_knot_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, -, -⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4, hM0, h𝒯0⟩

end Unknot

section SplitLink

open SphereTube

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}

/-- The sets of components of a link with two components. -/
theorem eq_empty_or_singleton_or_univ (s : Set (Fin 2)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = univ := by
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · refine Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun x => ?_)))
    fin_cases x
    · exact h0
    · exact h1
  · refine Or.inr (Or.inl ?_)
    ext x
    fin_cases x
    · simpa using h0
    · simpa using h1
  · refine Or.inr (Or.inr (Or.inl ?_))
    ext x
    fin_cases x
    · simpa using h0
    · simpa using h1
  · refine Or.inl (eq_empty_of_forall_notMem fun x => ?_)
    fin_cases x
    · exact h0
    · exact h1

/-- The notion of the source for a split link, here of two knots: a JSJ decomposition of the
complement of a split link with two components is a pair of JSJ decompositions, one of the
complement of each of the two knots, put at the sets `{0}` and `{1}`, and nothing at the other
sets of components. The complement of the link itself does not occur. -/
theorem isJSJDecomposition_iff_of_isSplitOn_univ (h : L.IsSplitOn univ)
    (M : Set (Fin 2) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (𝒯 : Set (Fin 2) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    L.IsJSJDecomposition M 𝒯 ↔
      (∀ i : Fin 2, (L.component i).IsJSJDecomposition (fun s => {y | s = univ ∧ y ∈ M {i}})
        (fun s => {A | s = univ ∧ A ∈ 𝒯 {i}})) ∧
      M ∅ = ∅ ∧ 𝒯 ∅ = ∅ ∧ M univ = ∅ ∧ 𝒯 univ = ∅ := by
  have hk : ∀ i : Fin 2, (L.component i).IsJSJDecomposition (fun s => {y | s = univ ∧ y ∈ M {i}})
      (fun s => {A | s = univ ∧ A ∈ 𝒯 {i}}) ↔
      (L.component i).IsCompactComplement (M {i}) ∧ (∀ A ∈ 𝒯 {i}, A ⊆ M {i}) ∧
        Manifold3.IsJSJDecomposition ((fun A => M {i} ↓∩ A) '' 𝒯 {i}) ∧
        ∀ A ∈ 𝒯 {i}, Manifold3.IsEssentialTorus (M {i} ↓∩ A) := fun i =>
    isJSJDecomposition_knot_iff_of_eq (by ext; simp) (by ext; simp)
      (by ext; simp [empty_ne_univ]) (by ext; simp [empty_ne_univ])
  have h0 : ¬ ((∅ : Set (Fin 2)) = {0} ∨ (∅ : Set (Fin 2)) = {1}) := by
    rintro (h | h) <;> exact singleton_ne_empty _ h.symm
  have h1 : ¬ ((univ : Set (Fin 2)) = {0} ∨ (univ : Set (Fin 2)) = {1}) := by
    rintro (h | h)
    · have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ mem_univ _
      simp at this
    · have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ mem_univ _
      simp at this
  simp only [hk]
  unfold IsJSJDecomposition
  simp only [isSplitComponent_iff_of_isSplitOn_univ h]
  constructor
  · intro H
    refine ⟨fun i => ?_, ((H ∅).2 h0).1, ((H ∅).2 h0).2, ((H univ).2 h1).1, ((H univ).2 h1).2⟩
    obtain ⟨h2, h3, h4⟩ := (H {i}).1 (by fin_cases i <;> simp)
    rw [minimal_admissible_iff] at h4
    exact ⟨(exists_sublink_singleton_iff i).1 h2, h3, h4.1,
      fun A hA => h4.2 _ (mem_image_of_mem _ hA)⟩
  · rintro ⟨H, h2, h3, h4, h5⟩ s
    have key : ∀ i : Fin 2, (∃ (m : ℕ) (f : Fin m ↪ Fin 2), range f = {i} ∧
        (L.sublink f).IsCompactComplement (M {i})) ∧ (∀ A ∈ 𝒯 {i}, A ⊆ M {i}) ∧
        Minimal (fun 𝒮 : Set (Set ↥(M {i})) => Manifold3.IsGeometricDecomposition 𝒮 ∧
          ∀ A ∈ 𝒮, Manifold3.IsEssentialTorus A) ((fun A => M {i} ↓∩ A) '' 𝒯 {i}) := by
      intro i
      obtain ⟨h6, h7, h8, h9⟩ := H i
      refine ⟨(exists_sublink_singleton_iff i).2 h6, h7, minimal_admissible_iff.2 ⟨h8, ?_⟩⟩
      rintro _ ⟨A, hA, rfl⟩
      exact h9 A hA
    rcases eq_empty_or_singleton_or_univ s with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h h0, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨fun _ => key 0, fun h => absurd (Or.inl rfl) h⟩
    · exact ⟨fun _ => key 1, fun h => absurd (Or.inr rfl) h⟩
    · exact ⟨fun h => absurd h h1, fun _ => ⟨h4, h5⟩⟩

/-- Example of the source's kind: a split link of two unknots. Its JSJ decompositions consist of
a compact complement of each of the two knots, a solid torus in which the other knot lies,
without any torus. -/
theorem isJSJDecomposition_iff_of_isSplitOn_univ_of_isotopicB (h : L.IsSplitOn univ)
    (hK : ∀ i, (L.component i).IsotopicB greatCircle)
    (M : Set (Fin 2) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (𝒯 : Set (Fin 2) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    L.IsJSJDecomposition M 𝒯 ↔
      (∀ i : Fin 2, (L.component i).IsCompactComplement (M {i})) ∧ M ∅ = ∅ ∧ M univ = ∅ ∧
        ∀ s, 𝒯 s = ∅ := by
  rw [isJSJDecomposition_iff_of_isSplitOn_univ h]
  have hk : ∀ i : Fin 2, (L.component i).IsJSJDecomposition (fun s => {y | s = univ ∧ y ∈ M {i}})
      (fun s => {A | s = univ ∧ A ∈ 𝒯 {i}}) ↔
      (L.component i).IsCompactComplement (M {i}) ∧ 𝒯 {i} = ∅ := by
    intro i
    rw [isJSJDecomposition_iff_of_isotopicB_greatCircle (hK i)]
    have e1 : {y | (univ : Set (Fin 1)) = univ ∧ y ∈ M {i}} = M {i} := by ext; simp
    have e2 : {y | (∅ : Set (Fin 1)) = univ ∧ y ∈ M {i}} = ∅ := by ext; simp [empty_ne_univ]
    rw [e1]
    constructor
    · rintro ⟨h1, -, h3⟩
      refine ⟨h1, ?_⟩
      have := h3 univ
      simpa using this
    · rintro ⟨h1, h3⟩
      refine ⟨h1, e2, fun s => ?_⟩
      simp [h3]
  simp only [hk]
  constructor
  · rintro ⟨H, h2, h3, h4, h5⟩
    refine ⟨fun i => (H i).1, h2, h4, fun s => ?_⟩
    rcases eq_empty_or_singleton_or_univ s with rfl | rfl | rfl | rfl
    · exact h3
    · exact (H 0).2
    · exact (H 1).2
    · exact h5
  · rintro ⟨H, h2, h4, h5⟩
    exact ⟨fun i => ⟨H i, h5 _⟩, h2, h5 _, h4, h5 _⟩

/-- The two components of the unlink of two unit circles are unknots of the 3-sphere. -/
theorem component_unlink_two_isotopicB (i : Fin 2) :
    ((Knot.unlink 2).toSphere.component i).IsotopicB greatCircle := by
  rw [Kirby.greatCircle_eq_unlink_one_toSphere, ← toSphere_component]
  apply IsotopicB.toSphere
  fin_cases i
  · have : (Knot.unlink 2).component 0 = Knot.unlink 1 := Link.ext fun j t => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
    change ((Knot.unlink 2).component 0).IsotopicB (Knot.unlink 1)
    rw [this]
    exact IsotopicB.refl _
  · have : (Knot.unlink 2).component 1 = (Knot.unlink 1).translate !₂[3, 0, 0] :=
      Link.ext fun j t => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rw [translate_apply]
        change unlinkCurve 1 t = unlinkCurve 0 t + !₂[3, 0, 0]
        ext k
        fin_cases k <;> simp [unlinkCurve]
        ring
    change ((Knot.unlink 2).component 1).IsotopicB (Knot.unlink 1)
    rw [this]
    exact translate_isotopic _ _

/-- Example of the source's kind, a split link: the unlink of two components. Its JSJ
decompositions consist of a compact complement of each of the two circles and no torus; at the
whole link, which is not a split component, there is nothing. -/
theorem isJSJDecomposition_unlink_two_iff
    (M : Set (Fin 2) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (𝒯 : Set (Fin 2) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    (Knot.unlink 2).toSphere.IsJSJDecomposition M 𝒯 ↔
      (∀ i : Fin 2, ((Knot.unlink 2).toSphere.component i).IsCompactComplement (M {i})) ∧
        M ∅ = ∅ ∧ M univ = ∅ ∧ ∀ s, 𝒯 s = ∅ :=
  isJSJDecomposition_iff_of_isSplitOn_univ_of_isotopicB isSplitOn_univ_unlink_two
    component_unlink_two_isotopicB M 𝒯

/-- Example of the source's kind, a split link: compact complements `X₀` and `X₁` of the two
circles of the unlink of two components, put at the two circles, with no torus, form a JSJ
decomposition of the complement of the unlink. -/
theorem isJSJDecomposition_unlink_two_of_isCompactComplement
    {X₀ X₁ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h₀ : ((Knot.unlink 2).toSphere.component 0).IsCompactComplement X₀)
    (h₁ : ((Knot.unlink 2).toSphere.component 1).IsCompactComplement X₁) :
    (Knot.unlink 2).toSphere.IsJSJDecomposition
      (fun s => {y | s = {0} ∧ y ∈ X₀ ∨ s = {1} ∧ y ∈ X₁}) (fun _ => ∅) := by
  refine (isJSJDecomposition_unlink_two_iff _ _).2 ⟨fun i => ?_, ?_, ?_, fun _ => rfl⟩
  · fin_cases i
    · have : {y | ({0} : Set (Fin 2)) = {0} ∧ y ∈ X₀ ∨ ({0} : Set (Fin 2)) = {1} ∧ y ∈ X₁} =
          X₀ := by
        ext y
        simp
      rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, this]
      exact h₀
    · have : {y | ({1} : Set (Fin 2)) = {0} ∧ y ∈ X₀ ∨ ({1} : Set (Fin 2)) = {1} ∧ y ∈ X₁} =
          X₁ := by
        ext y
        simp
      rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, this]
      exact h₁
  · ext y
    simp [(singleton_ne_empty _).symm]
  · have h1 : ¬ ((univ : Set (Fin 2)) = {0}) := fun h => by
      have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ mem_univ _
      simp at this
    have h2 : ¬ ((univ : Set (Fin 2)) = {1}) := fun h => by
      have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ mem_univ _
      simp at this
    ext y
    simp [h1, h2]

/-- The complement of the unlink of two components has a JSJ decomposition. -/
theorem exists_isJSJDecomposition_unlink_two :
    ∃ M 𝒯, (Knot.unlink 2).toSphere.IsJSJDecomposition M 𝒯 := by
  obtain ⟨X₀, h₀⟩ := CompactComplementSanity.exists_isCompactComplement
    ((Knot.unlink 2).toSphere.component 0)
  obtain ⟨X₁, h₁⟩ := CompactComplementSanity.exists_isCompactComplement
    ((Knot.unlink 2).toSphere.component 1)
  exact ⟨_, _, isJSJDecomposition_unlink_two_of_isCompactComplement h₀ h₁⟩

/-- Example of the source's kind, with the feature of a split link: the complement of a split
component is that of the sublink, not of the link. In a JSJ decomposition of the complement of
the unlink of two components, the complement of the first circle may contain the second
circle. -/
theorem exists_isJSJDecomposition_unlink_two_subset :
    ∃ M 𝒯, (Knot.unlink 2).toSphere.IsJSJDecomposition M 𝒯 ∧
      range ((Knot.unlink 2).toSphere 1) ⊆ M {0} := by
  have hd : Disjoint (range ((Knot.unlink 2).toSphere 1))
      ((Knot.unlink 2).toSphere.component 0).carrier := by
    have := disjoint_carrier_component (Knot.unlink 2).toSphere (show (1 : Fin 2) ≠ 0 by decide)
    rwa [carrier_component] at this
  obtain ⟨X₀, h₀, hsub⟩ := CompactComplementSanity.exists_isCompactComplement_superset
    ((Knot.unlink 2).toSphere.component 0) (range ((Knot.unlink 2).toSphere 1))
    (isCompact_range_component _ 1).isClosed hd
  obtain ⟨X₁, h₁⟩ := CompactComplementSanity.exists_isCompactComplement
    ((Knot.unlink 2).toSphere.component 1)
  refine ⟨_, _, isJSJDecomposition_unlink_two_of_isCompactComplement h₀ h₁, fun y hy => ?_⟩
  exact Or.inl ⟨rfl, hsub hy⟩

/-- Non-example: a split link is not treated as a whole. A compact complement of the unlink of
two components, put at the whole link, is not part of a JSJ decomposition of its complement. -/
theorem not_isJSJDecomposition_unlink_two_univ
    {X : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hX : (Knot.unlink 2).toSphere.IsCompactComplement X) :
    ¬ (Knot.unlink 2).toSphere.IsJSJDecomposition (fun s => {y | s = univ ∧ y ∈ X})
      (fun _ => ∅) := by
  rw [isJSJDecomposition_unlink_two_iff]
  rintro ⟨-, -, h, -⟩
  obtain ⟨y, hy⟩ := CompactComplementSanity.IsCompactComplement.nonempty hX
  have : y ∈ ({y | (univ : Set (Fin 2)) = univ ∧ y ∈ X} : Set _) := ⟨rfl, hy⟩
  rw [h] at this
  exact this

end SplitLink

section Hopf

open Kirby

/-- A winding obstruction to splitting in the 3-sphere. Let `γ` be a closed curve of period `2π`
in the sphere, `B` a set and `f` a continuous complex function on the sphere that vanishes only
on `B` and is `t ↦ r e^{it}` on the curve: the curve winds once around `B`. Then no
homeomorphism `h` of the sphere carries the curve into a cap `c < ⟪v, y⟫` with `0 ≤ c`, at most
a hemisphere, and `B` off that cap: in the cap the curve would contract to a point. -/
theorem not_exists_homeomorph_cap_of_winding
    {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hγ : Continuous γ)
    (hper : Function.Periodic γ (2 * π)) {B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} (hf : Continuous f)
    (hfB : ∀ x, f x = 0 → x ∈ B) {r : ℂ}
    (hwind : ∀ t : ℝ, f (γ t) = r * Complex.exp (t * Complex.I))
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v : EuclideanSpace ℝ (Fin 4)) {c : ℝ} (hc : 0 ≤ c)
    (hγU : ∀ t, c < inner ℝ v (h (γ t) : EuclideanSpace ℝ (Fin 4)))
    (hBU : ∀ x ∈ B, inner ℝ v (h x : EuclideanSpace ℝ (Fin 4)) ≤ c) : False := by
  let cl : ℝ → ℝ := fun s => (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hclmem : ∀ s, cl s ∈ Set.Icc (0 : ℝ) 1 := fun s => (Set.projIcc (0 : ℝ) 1 zero_le_one s).2
  have hcl0 : cl 0 = 0 := by simp [cl]
  have hcl1 : cl 1 = 1 := by simp [cl]
  let x : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun p =>
    (1 - cl p.1) • (h (γ (2 * π * p.2)) : EuclideanSpace ℝ (Fin 4)) +
      cl p.1 • (h (γ 0) : EuclideanSpace ℝ (Fin 4))
  have hxc : Continuous x := by
    have h1 : Continuous fun p : ℝ × ℝ => (h (γ (2 * π * p.2)) : EuclideanSpace ℝ (Fin 4)) :=
      continuous_subtype_val.comp (h.continuous.comp (hγ.comp (by fun_prop)))
    have h2 : Continuous fun p : ℝ × ℝ => cl p.1 := hcl.comp continuous_fst
    exact ((continuous_const.sub h2).smul h1).add (h2.smul continuous_const)
  have hxv : ∀ p, c < inner ℝ v (x p) := fun p =>
    (convex_halfSpace_gt (innerSL ℝ v).isLinear c) (hγU (2 * π * p.2)) (hγU 0)
      (sub_nonneg.2 (hclmem p.1).2) (hclmem p.1).1 (sub_add_cancel 1 _)
  have hx0 : ∀ p, x p ≠ 0 := fun p hp => by
    have := hxv p
    rw [hp, inner_zero_right] at this
    linarith
  have hxn : ∀ p, ‖x p‖ ≤ 1 := fun p => by
    have h1 : ‖(1 - cl p.1) • (h (γ (2 * π * p.2)) : EuclideanSpace ℝ (Fin 4))‖ = 1 - cl p.1 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hclmem p.1).2),
        mem_sphere_zero_iff_norm.1 (h (γ (2 * π * p.2))).2, mul_one]
    have h2 : ‖cl p.1 • (h (γ 0) : EuclideanSpace ℝ (Fin 4))‖ = cl p.1 := by
      rw [norm_smul, Real.norm_of_nonneg (hclmem p.1).1,
        mem_sphere_zero_iff_norm.1 (h (γ 0)).2, mul_one]
    calc ‖x p‖ ≤ _ + _ := norm_add_le _ _
      _ = 1 := by rw [h1, h2]; ring
  let N : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    Projectivization.normalize ⟨x p, hx0 p⟩
  have hN : Continuous N := Projectivization.continuous_normalize.comp (hxc.subtype_mk _)
  have hNv : ∀ p, c < inner ℝ v (N p : EuclideanSpace ℝ (Fin 4)) := fun p => by
    have h1 : (N p : EuclideanSpace ℝ (Fin 4)) = ‖x p‖⁻¹ • x p := rfl
    rw [h1, inner_smul_right]
    have h2 : 0 < ‖x p‖ := norm_pos_iff.2 (hx0 p)
    have h3 : 1 ≤ ‖x p‖⁻¹ := (one_le_inv₀ h2).2 (hxn p)
    have h4 := hxv p
    nlinarith
  have hN0 : ∀ t, N (0, t) = h (γ (2 * π * t)) := fun t => by
    apply Subtype.ext
    change ‖x (0, t)‖⁻¹ • x (0, t) = _
    have : x (0, t) = (h (γ (2 * π * t)) : EuclideanSpace ℝ (Fin 4)) := by
      simp only [x, hcl0, sub_zero, one_smul, zero_smul, add_zero]
    rw [this, mem_sphere_zero_iff_norm.1 (h (γ (2 * π * t))).2, inv_one, one_smul]
  have hN1 : ∀ t, N (1, t) = h (γ 0) := fun t => by
    apply Subtype.ext
    change ‖x (1, t)‖⁻¹ • x (1, t) = _
    have : x (1, t) = (h (γ 0) : EuclideanSpace ℝ (Fin 4)) := by
      simp only [x, hcl1, sub_self, one_smul, zero_smul, zero_add]
    rw [this, mem_sphere_zero_iff_norm.1 (h (γ 0)).2, inv_one, one_smul]
  refine Complex.not_exists_circle_contraction r (fun p => f (h.symm (N p)))
    (hf.comp (h.symm.continuous.comp hN)) ?_ ?_ ?_ ?_
  · intro p h0
    have := hBU _ (hfB _ h0)
    rw [Homeomorph.apply_symm_apply] at this
    exact absurd (hNv p) (not_lt.2 this)
  · intro s t
    have : γ (2 * π * (t + 1)) = γ (2 * π * t) := by
      rw [mul_add, mul_one]
      exact hper _
    simp only [N, x, this]
  · intro t
    simp only [hN0, Homeomorph.symm_apply_apply]
    rw [hwind]
    congr 2
    push_cast
    ring
  · intro t
    simp only [hN1]

/-- The squares of the coordinates of a point of the 3-sphere add up to `1`. -/
theorem sum_sq_coe_eq_one (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (y : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (y : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (y : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (y : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 y.2
  have h2 : ‖(y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h2
  simpa [Fin.sum_univ_four] using h2

/-- Example of the source's kind: a non-split link with two components. The Hopf link, the two
great circles `(e^{it}, 0)` and `(0, e^{it})` of the 3-sphere in `ℂ²`, is non-split: each of the
two circles winds once around the other. -/
theorem not_isSplitOn_univ_complexHopf : ¬ complexHopf.IsSplitOn univ := by
  have hcont : ∀ i, Continuous (complexHopf i) := fun i => (complexHopf.contMDiff i).continuous
  -- the first two coordinates vanish only on the second circle, and conversely
  have key0 : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ((y : EuclideanSpace ℝ (Fin 4)) 0 : ℂ) + ((y : EuclideanSpace ℝ (Fin 4)) 1 : ℂ) * Complex.I
        = 0 → y ∈ range (complexHopf 1) := fun y hy => by
    have h0 : (y : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by simpa using congrArg Complex.re hy
    have h1 : (y : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by simpa using congrArg Complex.im hy
    have hs := sum_sq_coe_eq_one y
    rw [h0, h1] at hs
    obtain ⟨t, ht2, ht3⟩ := exists_cos_sin_of_sq_add_sq (a := (y : EuclideanSpace ℝ (Fin 4)) 2)
      (b := (y : EuclideanSpace ℝ (Fin 4)) 3) (by linarith)
    refine ⟨t, Subtype.ext ?_⟩
    rw [coe_complexHopf_one]
    ext k
    fin_cases k <;> simp [h0, h1, ht2, ht3]
  have key1 : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ((y : EuclideanSpace ℝ (Fin 4)) 2 : ℂ) + ((y : EuclideanSpace ℝ (Fin 4)) 3 : ℂ) * Complex.I
        = 0 → y ∈ range (complexHopf 0) := fun y hy => by
    have h2 : (y : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by simpa using congrArg Complex.re hy
    have h3 : (y : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by simpa using congrArg Complex.im hy
    have hs := sum_sq_coe_eq_one y
    rw [h2, h3] at hs
    obtain ⟨t, ht0, ht1⟩ := exists_cos_sin_of_sq_add_sq (a := (y : EuclideanSpace ℝ (Fin 4)) 0)
      (b := (y : EuclideanSpace ℝ (Fin 4)) 1) (by linarith)
    refine ⟨t, Subtype.ext ?_⟩
    rw [coe_complexHopf_zero]
    ext k
    fin_cases k <;> simp [h2, h3, ht0, ht1]
  have hc0 : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ((y : EuclideanSpace ℝ (Fin 4)) 0 : ℂ) +
        ((y : EuclideanSpace ℝ (Fin 4)) 1 : ℂ) * Complex.I := by
    fun_prop
  have hc1 : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ((y : EuclideanSpace ℝ (Fin 4)) 2 : ℂ) +
        ((y : EuclideanSpace ℝ (Fin 4)) 3 : ℂ) * Complex.I := by
    fun_prop
  have hw0 : ∀ t : ℝ, (((complexHopf 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) 0 : ℂ) + (((complexHopf 0 t :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 1 : ℂ) * Complex.I =
      1 * Complex.exp (t * Complex.I) := fun t => by
    rw [coe_complexHopf_zero, one_mul, Complex.exp_mul_I]
    simp
  have hw1 : ∀ t : ℝ, (((complexHopf 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) 2 : ℂ) + (((complexHopf 1 t :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 3 : ℂ) * Complex.I =
      1 * Complex.exp (t * Complex.I) := fun t => by
    rw [coe_complexHopf_one, one_mul, Complex.exp_mul_I]
    simp
  -- the curve `k` winds once around the other curve `k'`
  have wind : ∀ k k' : Fin 2, k ≠ k' →
      ∀ (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (v : EuclideanSpace ℝ (Fin 4)) (c : ℝ), 0 ≤ c →
        (∀ t, c < inner ℝ v (h (complexHopf k t) : EuclideanSpace ℝ (Fin 4))) →
        (∀ t, inner ℝ v (h (complexHopf k' t) : EuclideanSpace ℝ (Fin 4)) ≤ c) → False := by
    intro k k' hkk' h v c hc h1 h2
    fin_cases k <;> fin_cases k'
    · exact hkk' rfl
    · exact not_exists_homeomorph_cap_of_winding (hcont 0) (complexHopf.periodic 0) hc0 key0 hw0
        h v hc h1 (by rintro _ ⟨t, rfl⟩; exact h2 t)
    · exact not_exists_homeomorph_cap_of_winding (hcont 1) (complexHopf.periodic 1) hc1 key1 hw1
        h v hc h1 (by rintro _ ⟨t, rfl⟩; exact h2 t)
    · exact hkk' rfl
  rintro ⟨h, v, c, a, ⟨i, -, hia⟩, ⟨j, -, hja⟩, h1, h2⟩
  have hij : i ≠ j := fun hij => hja (hij ▸ hia)
  rcases le_or_gt 0 c with hc | hc
  · exact wind j i hij.symm h v c hc (h2 j ⟨mem_univ _, hja⟩)
      (fun t => (h1 i ⟨mem_univ _, hia⟩ t).le)
  · refine wind i j hij h (-v) (-c) (by linarith) (fun t => ?_) (fun t => ?_)
    · rw [inner_neg_left]
      linarith [h1 i ⟨mem_univ _, hia⟩ t]
    · rw [inner_neg_left]
      linarith [h2 j ⟨mem_univ _, hja⟩ t]

/-- The Hopf link is its own and only split component. -/
theorem isSplitComponent_complexHopf_iff (s : Set (Fin 2)) :
    complexHopf.IsSplitComponent s ↔ s = univ :=
  isSplitComponent_iff_of_not_isSplitOn_univ not_isSplitOn_univ_complexHopf s

/-- The JSJ decomposition of the complement of the Hopf link, a non-split link with two
components: a compact complement of the whole link, put at the link, with a JSJ decomposition of
it by essential tori; at its two circles and at the empty sublink there is nothing, unlike for
the unlink of two circles. -/
theorem isJSJDecomposition_complexHopf_iff
    (M : Set (Fin 2) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (𝒯 : Set (Fin 2) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    complexHopf.IsJSJDecomposition M 𝒯 ↔
      complexHopf.IsCompactComplement (M univ) ∧ (∀ A ∈ 𝒯 univ, A ⊆ M univ) ∧
        Manifold3.IsJSJDecomposition ((fun A => M univ ↓∩ A) '' 𝒯 univ) ∧
        (∀ A ∈ 𝒯 univ, Manifold3.IsEssentialTorus (M univ ↓∩ A)) ∧
        ∀ s, s ≠ univ → M s = ∅ ∧ 𝒯 s = ∅ :=
  isJSJDecomposition_iff_of_not_isSplitOn_univ not_isSplitOn_univ_complexHopf M 𝒯

/-- The Hopf link is not split, and so every JSJ decomposition of its complement has a compact
complement of the whole link at the set of both components. -/
theorem complexHopf_not_isSplitOn_and_isCompactComplement :
    ¬ complexHopf.IsSplitOn univ ∧
      ∀ (M : Set (Fin 2) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (𝒯 : Set (Fin 2) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))),
        complexHopf.IsJSJDecomposition M 𝒯 → complexHopf.IsCompactComplement (M univ) :=
  ⟨not_isSplitOn_univ_complexHopf,
    fun M 𝒯 h => ((isJSJDecomposition_complexHopf_iff M 𝒯).1 h).1⟩

end Hopf

section Properties

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {M : Set (Fin n) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {𝒯 : Set (Fin n) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))} {s : Set (Fin n)}

/-- Property: at a split component the complement is compact and not empty. -/
theorem IsJSJDecomposition.isCompact_and_nonempty (h : L.IsJSJDecomposition M 𝒯)
    (hs : L.IsSplitComponent s) : IsCompact (M s) ∧ (M s).Nonempty := by
  obtain ⟨⟨m, f, -, hf⟩, -, -⟩ := (h s).1 hs
  exact ⟨CompactComplementSanity.IsCompactComplement.isCompact hf,
    CompactComplementSanity.IsCompactComplement.nonempty hf⟩

/-- Property: at a split component the complement misses the components of the sublink. -/
theorem IsJSJDecomposition.disjoint_range (h : L.IsJSJDecomposition M 𝒯)
    (hs : L.IsSplitComponent s) {i : Fin n} (hi : i ∈ s) : Disjoint (M s) (range (L i)) := by
  obtain ⟨⟨m, f, hfs, hf⟩, -, -⟩ := (h s).1 hs
  obtain ⟨j, rfl⟩ : i ∈ range f := hfs ▸ hi
  exact (CompactComplementSanity.IsCompactComplement.disjoint_carrier hf).mono_right
    (subset_iUnion (fun j => range (L.sublink f j)) j)

/-- Property: the tori of a split component form a JSJ decomposition of the compact complement
of that sublink, in the sense of `Manifold3.IsJSJDecomposition`: they are finitely many disjoint
incompressible tori that cut it into Seifert fibred and hyperbolic pieces, and no proper
subfamily does so. -/
theorem IsJSJDecomposition.isJSJDecomposition (h : L.IsJSJDecomposition M 𝒯)
    (hs : L.IsSplitComponent s) :
    Manifold3.IsJSJDecomposition ((fun A => M s ↓∩ A) '' 𝒯 s) :=
  (minimal_admissible_iff.1 ((h s).1 hs).2.2).1

/-- Property: the tori of a JSJ decomposition are essential tori of the compact complement. -/
theorem IsJSJDecomposition.isEssentialTorus (h : L.IsJSJDecomposition M 𝒯)
    (hs : L.IsSplitComponent s) {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hA : A ∈ 𝒯 s) : Manifold3.IsEssentialTorus (M s ↓∩ A) :=
  (minimal_admissible_iff.1 ((h s).1 hs).2.2).2 _ (mem_image_of_mem _ hA)

/-- Property: a JSJ decomposition has finitely many tori. -/
theorem IsJSJDecomposition.finite (h : L.IsJSJDecomposition M 𝒯) (s : Set (Fin n)) :
    (𝒯 s).Finite := by
  by_cases hs : L.IsSplitComponent s
  · refine Set.Finite.of_finite_image (h.isJSJDecomposition hs).1.1 fun A hA B hB hAB => ?_
    have hA' := ((h s).1 hs).2.1 A hA
    have hB' := ((h s).1 hs).2.1 B hB
    have h1 : M s ∩ A = M s ∩ B := by
      rw [← Subtype.image_preimage_coe, ← Subtype.image_preimage_coe]
      exact congrArg _ hAB
    rwa [inter_eq_right.2 hA', inter_eq_right.2 hB'] at h1
  · rw [((h s).2 hs).2]
    exact finite_empty

/-- Property: no torus can be left out. The family obtained from a JSJ decomposition by leaving
out one of its tori is not a JSJ decomposition. -/
theorem IsJSJDecomposition.not_isJSJDecomposition_diff (h : L.IsJSJDecomposition M 𝒯)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hA : A ∈ 𝒯 s) :
    ¬ L.IsJSJDecomposition M (fun t => {B | B ∈ 𝒯 t ∧ (t = s → B ≠ A)}) := by
  intro h'
  have hs : L.IsSplitComponent s := by
    by_contra hs
    rw [((h s).2 hs).2] at hA
    exact hA
  have h1 := ((h s).1 hs).2.2
  have h2 := ((h' s).1 hs).2.2
  have hsub : (fun B => M s ↓∩ B) '' {B | B ∈ 𝒯 s ∧ (s = s → B ≠ A)} ⊆
      (fun B => M s ↓∩ B) '' 𝒯 s := image_mono fun B hB => hB.1
  obtain ⟨B, ⟨hB, hBA⟩, hBA'⟩ := h1.2 h2.1 hsub (mem_image_of_mem _ hA)
  have hA' := ((h s).1 hs).2.1 A hA
  have hB' := ((h s).1 hs).2.1 B hB
  have h3 : M s ∩ B = M s ∩ A := by
    rw [← Subtype.image_preimage_coe, ← Subtype.image_preimage_coe]
    exact congrArg _ hBA'
  rw [inter_eq_right.2 hA', inter_eq_right.2 hB'] at h3
  exact hBA rfl h3

/-- Property: minimality, in full. No proper subfamily of the tori of a JSJ decomposition is
admissible: a family of essential tori of the compact complement of a split component that is a
geometric decomposition of it and consists of tori of the JSJ decomposition contains all of
them. This fails for a family that is only maximal among the admissible ones. -/
theorem IsJSJDecomposition.subset_of_isGeometricDecomposition (h : L.IsJSJDecomposition M 𝒯)
    (hs : L.IsSplitComponent s) {𝒮 : Set (Set ↥(M s))}
    (h𝒮 : Manifold3.IsGeometricDecomposition 𝒮) (hess : ∀ A ∈ 𝒮, Manifold3.IsEssentialTorus A)
    (hsub : 𝒮 ⊆ (fun A => M s ↓∩ A) '' 𝒯 s) : (fun A => M s ↓∩ A) '' 𝒯 s ⊆ 𝒮 :=
  ((h s).1 hs).2.2.2 ⟨h𝒮, hess⟩ hsub

/-- Property: an admissible family that is not minimal is not a JSJ decomposition. If a proper
subfamily of the tori placed at a split component is a geometric decomposition of the compact
complement by essential tori, the pair is not a JSJ decomposition, whatever the family is. So
the notion is not "some admissible family". -/
theorem not_isJSJDecomposition_of_ssubset (hs : L.IsSplitComponent s) {𝒮 : Set (Set ↥(M s))}
    (h𝒮 : Manifold3.IsGeometricDecomposition 𝒮) (hess : ∀ A ∈ 𝒮, Manifold3.IsEssentialTorus A)
    (hsub : 𝒮 ⊂ (fun A => M s ↓∩ A) '' 𝒯 s) : ¬ L.IsJSJDecomposition M 𝒯 := fun h =>
  hsub.2 (h.subset_of_isGeometricDecomposition hs h𝒮 hess hsub.1)

/-- Property: two JSJ decompositions with the same complements, one of whose families of tori
is contained in the other, are equal. No JSJ family of tori properly contains another one. -/
theorem IsJSJDecomposition.eq_of_subset
    {𝒯' : Set (Fin n) → Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
    (h : L.IsJSJDecomposition M 𝒯) (h' : L.IsJSJDecomposition M 𝒯') (hsub : ∀ s, 𝒯' s ⊆ 𝒯 s) :
    𝒯' = 𝒯 := by
  funext s
  by_cases hs : L.IsSplitComponent s
  · refine subset_antisymm (hsub s) fun A hA => ?_
    have h2 := ((h' s).1 hs).2.2
    obtain ⟨B, hB, hBA⟩ := h.subset_of_isGeometricDecomposition hs h2.1.1 h2.1.2
      (image_mono (hsub s)) (mem_image_of_mem _ hA)
    have hA' := ((h s).1 hs).2.1 A hA
    have hB' := ((h s).1 hs).2.1 B (hsub s hB)
    have h3 : M s ∩ B = M s ∩ A := by
      rw [← Subtype.image_preimage_coe, ← Subtype.image_preimage_coe]
      exact congrArg _ hBA
    rw [inter_eq_right.2 hA', inter_eq_right.2 hB'] at h3
    exact h3 ▸ hB
  · rw [((h s).2 hs).2, ((h' s).2 hs).2]

/-- Property: the empty family. The pair of the complements `M` with no tori is a JSJ
decomposition exactly when, at every split component, `M s` is a compact complement of the
sublink of which the empty family is a geometric decomposition, that is, every component of
which is Seifert fibred or hyperbolic, and `M s` is empty elsewhere. No condition on the other
admissible families enters: the empty family is minimal as soon as it is admissible, while it
is maximal only if the complement has no admissible family of tori at all. -/
theorem isJSJDecomposition_empty_iff :
    L.IsJSJDecomposition M (fun _ => ∅) ↔
      ∀ s : Set (Fin n),
        (L.IsSplitComponent s →
          (∃ (m : ℕ) (f : Fin m ↪ Fin n), range f = s ∧
            (L.sublink f).IsCompactComplement (M s)) ∧
          Manifold3.IsGeometricDecomposition (∅ : Set (Set ↥(M s)))) ∧
        (¬ L.IsSplitComponent s → M s = ∅) := by
  refine forall_congr' fun s => and_congr (imp_congr_right fun _ => and_congr_right fun _ => ?_)
    (imp_congr_right fun _ => and_iff_left rfl)
  rw [image_empty]
  constructor
  · exact fun h => h.2.1.1
  · exact fun h => ⟨fun A hA => absurd hA (notMem_empty A),
      ⟨⟨h, fun A hA => absurd hA (notMem_empty A)⟩, fun 𝒮 _ _ => empty_subset _⟩⟩

/-- The boundary of a compact complement of a link consists of tori: every connected component
of the boundary is homeomorphic to the torus `S¹ × S¹`. -/
theorem IsCompactComplement.nonempty_homeomorph_boundary_component
    {X : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hX : L.IsCompactComplement X)
    {y : ↥X} (hy : y ∈ TopManifold.boundary 3 ↥X) :
    Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 ↥X) y) ≃ₜ Circle × Circle) := by
  obtain ⟨T, rfl⟩ := hX
  rw [T.boundary_exterior] at hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨e⟩ := T.nonempty_homeomorph_boundaryTorus i
  let φ : Circle × Circle → ↥T.exterior := fun p =>
    ⟨(e.symm p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      T.boundaryTorus_subset_exterior i (e.symm p).2⟩
  have hφ : Continuous φ := (continuous_subtype_val.comp e.symm.continuous).subtype_mk _
  have hinj : Function.Injective φ := fun p q h =>
    e.symm.injective (Subtype.ext (congrArg (fun z : ↥T.exterior =>
      (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) h))
  have hsub : range φ ⊆ TopManifold.boundary 3 ↥T.exterior := by
    rintro _ ⟨p, rfl⟩
    exact T.mem_boundary_exterior (i := i) (e.symm p).2
  obtain ⟨x, -, hx⟩ := Manifold3.exists_eq_component_of_torus hφ hinj hsub
  have hyφ : y ∈ range φ := ⟨e ⟨y, hi⟩, Subtype.ext (by simp [φ])⟩
  have hcomp : connectedComponentIn (TopManifold.boundary 3 ↥T.exterior) y = range φ := by
    rw [hx]
    exact (connectedComponentIn_eq (hx ▸ hyφ)).symm
  rw [hcomp]
  exact ⟨((hφ.isClosedEmbedding hinj).isEmbedding.toHomeomorph).symm⟩

/-- Property: the pieces. At a split component every piece cut off by the tori is Seifert fibred
or its interior carries a complete hyperbolic structure of finite volume: the boundary of a
compact complement consists of tori, so the volume is finite. -/
theorem IsJSJDecomposition.seifertFibration_or_volume_lt_top (h : L.IsJSJDecomposition M 𝒯)
    (hs : L.IsSplitComponent s) {x : ↥(M s)} (hx : x ∉ ⋃₀ ((fun A => M s ↓∩ A) '' 𝒯 s)) :
    Nonempty (Manifold3.SeifertFibration
        (connectedComponentIn (⋃₀ ((fun A => M s ↓∩ A) '' 𝒯 s))ᶜ x)) ∨
      ∃ S : Hyperbolic.CompleteStructure
          ↥(connectedComponentIn (⋃₀ ((fun A => M s ↓∩ A) '' 𝒯 s))ᶜ x \
            TopManifold.boundary 3 ↥(M s)), S.volume < ⊤ := by
  obtain ⟨⟨m, f, -, hf⟩, -, -⟩ := (h s).1 hs
  exact ((Manifold3.isGeometricDecomposition_iff_exists_volume_lt_top
    fun _ y hy => hf.nonempty_homeomorph_boundary_component hy).1
      (h.isJSJDecomposition hs).1).2.2.2 x hx

/-- Property: nothing is put at a set of components that is not a split component. -/
theorem IsJSJDecomposition.eq_empty (h : L.IsJSJDecomposition M 𝒯) (hs : ¬ L.IsSplitComponent s) :
    M s = ∅ ∧ 𝒯 s = ∅ :=
  (h s).2 hs

end Properties

end Link

end Knot
