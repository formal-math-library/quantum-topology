/-
Tests for equivalence of links of the 3-sphere under orientation-preserving homeomorphisms.
-/
import Canon.Knot.OrientationPreservingEquivalence
import Canon.Knot.Ambient
import Canon.Knot.HomCount.Sanity
import Canon.Knot.Sphere
import Canon.Knot.TameLink
import Canon.Lemmas.FurtherTheory.OrientedCurveDirection
import Canon.Lemmas.Knot.HopfOpenBook
import Canon.Lemmas.Knot.HopfPairDirections
import Canon.Lemmas.Knot.LinkAmbient
import Canon.Lemmas.Knot.LinkAmbientOrient
import Canon.Lemmas.Knot.OrientedEquivalenceLink
import Canon.Lemmas.Knot.UnknotGroup
import Canon.Lemmas.Topology.ConeExtension
import Canon.Lemmas.Topology.SphereDegree
import Canon.Lemmas.Topology.SphereIsotopyOrientation
import Canon.Lemmas.Topology.SphereOrientationHomotopy

/-!
# Tests for links up to orientation-preserving homeomorphisms of the 3-sphere

* the relations are equivalence relations, implied by ambient isotopy and, for the unoriented one,
  implying coarse equivalence;
* a reflection does not preserve the orientation, the antipodal map (two half turns) does;
* a diffeomorphism preserving the orientation that maps each component onto a component, velocity
  to positive multiple of velocity, gives equivalent oriented links;
* components may be permuted, and their directions count: reversing one component of the Hopf
  link gives an inequivalent link on the same set of points, reversing both an equivalent one;
* smoothly isotopic oriented links are equivalent, and a positive change of parameter is
  immaterial;
* three fibres of the Hopf fibration are coarsely equivalent to their mirror image and not
  equivalent to it; the oriented Hopf link is not equivalent to its mirror image.
-/

namespace Knot

namespace OrientationPreservingEquivalenceSanity

open scoped Manifold
open Metric

/-- The 3-sphere, the unit sphere of `ℝ⁴`. -/
abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The identity preserves the orientation. -/
theorem preservesSphereOrientation_refl : PreservesSphereOrientation (Homeomorph.refl S3) :=
  Sphere.isOrientationPreserving_id

/-- A composite of homeomorphisms preserving the orientation preserves it. -/
theorem preservesSphereOrientation_trans {g g' : S3 ≃ₜ S3} (h : PreservesSphereOrientation g)
    (h' : PreservesSphereOrientation g') : PreservesSphereOrientation (g.trans g') :=
  Sphere.IsOrientationPreserving.comp isOpen_univ h' h

/-- The inverse of a homeomorphism preserving the orientation preserves it. -/
theorem preservesSphereOrientation_symm {g : S3 ≃ₜ S3} (h : PreservesSphereOrientation g) :
    PreservesSphereOrientation g.symm :=
  Sphere.IsOrientationPreserving.symm (f := (Homeomorph.Set.univ S3).trans
    (g.trans (Homeomorph.Set.univ S3).symm)) isOpen_univ isOpen_univ h

/-- Non-example: a reflection of the 3-sphere does not preserve its orientation. -/
theorem not_preservesSphereOrientation_reflection (g : S3 ≃ₜ S3)
    (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0)
    (hg : ∀ x : S3, (g x : EuclideanSpace ℝ (Fin 4)) =
      (ℝ ∙ v)ᗮ.reflection (x : EuclideanSpace ℝ (Fin 4))) :
    ¬ PreservesSphereOrientation g := by
  intro h
  have hne : (interior (Set.univ : Set S3)).Nonempty :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩
  have h1 := Sphere.det_eq_one_of_isOrientationPreserving _ hne (fun p => hg p) h
  rw [SphereDegree.det_reflection_orthogonal_singleton hv] at h1
  norm_num at h1

/-- Example: the antipodal map of the 3-sphere, a half turn in two orthogonal planes at once,
preserves its orientation. -/
theorem preservesSphereOrientation_neg : PreservesSphereOrientation (Homeomorph.neg S3) := by
  refine Sphere.isOrientationPreserving_of_det_eq_one (LinearIsometryEquiv.neg ℝ) ?_
    fun p => rfl
  rw [LinearIsometryEquiv.det_neg, finrank_euclideanSpace_fin]
  norm_num

/-- The end of an ambient isotopy preserves the orientation. -/
theorem preservesSphereOrientation_of_isotopy (h : unitInterval → S3 ≃ₜ S3)
    (hc : Continuous fun p : unitInterval × S3 => h p.1 p.2) (h0 : h 0 = Homeomorph.refl S3) :
    PreservesSphereOrientation (h 1) :=
  Sphere.isOrientationPreserving_of_isotopy isOpen_univ (h := fun p => h p.2 p.1)
    (hc.comp continuous_swap) (fun t => (h t).injective) (fun x => by simp [h0]) fun _ => rfl

/-- Ambient isotopic links are equivalent. -/
theorem equivalent_of_ambientIsotopic {L L' : Set S3} (h : AmbientIsotopic L L') :
    OrientationPreservingEquivalent L L' := by
  obtain ⟨F, hc, h0, h1⟩ := h
  exact ⟨F 1, preservesSphereOrientation_of_isotopy F hc h0, h1⟩

/-- Equivalent links are coarsely equivalent. -/
theorem coarseEquivalent_of_equivalent {L L' : Set S3} (h : OrientationPreservingEquivalent L L') :
    CoarseEquivalent L L' := by
  obtain ⟨g, -, hg⟩ := h
  exact ⟨g, hg⟩

/-- Equivalent links have homeomorphic complements. -/
theorem nonempty_homeomorph_compl_of_equivalent {L L' : Set S3}
    (h : OrientationPreservingEquivalent L L') : Nonempty (↥Lᶜ ≃ₜ ↥L'ᶜ) := by
  obtain ⟨g, -, rfl⟩ := h
  exact ⟨(g.image Lᶜ).trans (Homeomorph.setCongr (Set.image_compl_eq g.bijective))⟩

/-- Equivalence of unoriented links is an equivalence relation. -/
theorem equivalence_orientationPreservingEquivalent :
    Equivalence (OrientationPreservingEquivalent : Set S3 → Set S3 → Prop) where
  refl L := ⟨Homeomorph.refl S3, preservesSphereOrientation_refl, by simp⟩
  symm := by
    rintro L L' ⟨g, hg, rfl⟩
    exact ⟨g.symm, preservesSphereOrientation_symm hg, by simp [Set.image_image]⟩
  trans := by
    rintro L L' L'' ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    exact ⟨g.trans g', preservesSphereOrientation_trans hg hg', (Set.image_image g' g L).symm⟩

/-- The empty link is equivalent to no other link. -/
theorem eq_empty_of_equivalent {L' : Set S3}
    (h : OrientationPreservingEquivalent (∅ : Set S3) L') : L' = ∅ := by
  obtain ⟨g, -, hg⟩ := h
  simpa using hg.symm

/-- Non-example: the left trefoil is not equivalent to the trivial knot. -/
theorem not_equivalent_leftTrefoil_unknot :
    ¬ OrientationPreservingEquivalent leftTrefoil.toSphere.carrier unknot.toSphere.carrier := by
  intro h
  obtain ⟨φ, hφ⟩ := coarseEquivalent_of_equivalent h
  obtain ⟨x, hx⟩ : ∃ x, x ∉ leftTrefoil.toSphere.carrier := by
    obtain ⟨y, hy⟩ := exists_notMem_carrier_unknot_toSphere
    refine ⟨φ.symm y, fun hmem => hy ?_⟩
    rw [← hφ]
    exact ⟨φ.symm y, hmem, φ.apply_symm_apply y⟩
  obtain ⟨y, -, hy⟩ := Link.homCount_eq_of_homeomorph leftTrefoil.toSphere unknot.toSphere φ hφ
    ⟨x, hx⟩ (Equiv.Perm (Fin 3))
  exact Link.homCount_leftTrefoil_toSphere_ne_unknot_toSphere.1 _ _ hy

variable {l l' l'' : ℕ}

/-- Every oriented link is equivalent to itself. -/
theorem orientedLinkEquivalent_refl (K : Link (𝓡 3) S3 l) : OrientedLinkEquivalent K K :=
  ⟨Homeomorph.refl S3, 1, fun _ => OrderIso.refl ℝ, preservesSphereOrientation_refl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Oriented links that are ambient isotopic as oriented links are equivalent. -/
theorem orientedLinkEquivalent_of_ambientIsotopic {K K' : Link (𝓡 3) S3 l}
    (h : OrientedLinkAmbientIsotopic K.toFun K'.toFun) : OrientedLinkEquivalent K K' := by
  obtain ⟨g, σ, θ, hg, hθ, hγ⟩ := h
  obtain ⟨F⟩ := hg
  refine ⟨g, σ, θ, ?_, hθ, hγ⟩
  let H : unitInterval → S3 ≃ₜ S3 := fun t => (F.prop t).homeomorph _
  have hH : ∀ t x, H t x = F (t, x) := fun _ _ => rfl
  have h1 : H 1 = g := Homeomorph.ext fun x => (hH 1 x).trans (F.apply_one x)
  rw [← h1]
  exact preservesSphereOrientation_of_isotopy H F.continuous
    (Homeomorph.ext fun x => (hH 0 x).trans (F.apply_zero x))

/-- Equivalence of oriented links is symmetric. -/
theorem orientedLinkEquivalent_symm {K : Link (𝓡 3) S3 l} {K' : Link (𝓡 3) S3 l'}
    (h : OrientedLinkEquivalent K K') : OrientedLinkEquivalent K' K := by
  obtain ⟨g, σ, θ, hg, hθ, hγ⟩ := h
  refine ⟨g.symm, σ.symm, fun i => (θ (σ.symm i)).symm, preservesSphereOrientation_symm hg,
    fun i t => (θ (σ.symm i)).injective (by simp [hθ]), fun i t => g.injective ?_⟩
  simp [hγ]

/-- Equivalence of oriented links is transitive. -/
theorem orientedLinkEquivalent_trans {K : Link (𝓡 3) S3 l} {K' : Link (𝓡 3) S3 l'}
    {K'' : Link (𝓡 3) S3 l''} (h : OrientedLinkEquivalent K K')
    (h' : OrientedLinkEquivalent K' K'') : OrientedLinkEquivalent K K'' := by
  obtain ⟨g, σ, θ, hg, hθ, hγ⟩ := h
  obtain ⟨g', σ', θ', hg', hθ', hγ'⟩ := h'
  exact ⟨g.trans g', σ.trans σ', fun i => (θ i).trans (θ' (σ i)),
    preservesSphereOrientation_trans hg hg', fun i t => by simp [hθ, hθ'],
    fun i t => by simp [hγ, hγ']⟩

/-- Equivalent oriented links have equally many components. -/
theorem eq_of_orientedLinkEquivalent {K : Link (𝓡 3) S3 l} {K' : Link (𝓡 3) S3 l'}
    (h : OrientedLinkEquivalent K K') : l = l' := by
  obtain ⟨-, σ, -⟩ := h
  simpa using Fintype.card_congr σ

/-- Relabelling the components along a bijection of index sets gives an equivalent oriented
link. -/
theorem orientedLinkEquivalent_relabel (K : Link (𝓡 3) S3 l') (σ : Fin l ≃ Fin l') :
    OrientedLinkEquivalent (K.sublink σ.toEmbedding) K :=
  ⟨Homeomorph.refl S3, σ, fun _ => OrderIso.refl ℝ, preservesSphereOrientation_refl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Permuting the components gives an equivalent oriented link. -/
theorem orientedLinkEquivalent_perm (K : Link (𝓡 3) S3 l) (σ : Equiv.Perm (Fin l)) :
    OrientedLinkEquivalent (K.reindex σ) K :=
  orientedLinkEquivalent_relabel K σ

/-! ### The two relations -/

/-- Oriented links that are equivalent have equivalent sets of points: the homeomorphism maps the
one link onto the other. -/
theorem equivalent_carrier_of_orientedLinkEquivalent {K : Link (𝓡 3) S3 l}
    {K' : Link (𝓡 3) S3 l'} (h : OrientedLinkEquivalent K K') :
    OrientationPreservingEquivalent K.carrier K'.carrier := by
  obtain ⟨g, σ, θ, hg, -, hγ⟩ := h
  refine ⟨g, hg, Set.ext fun x => ?_⟩
  simp only [Set.mem_image, Link.mem_carrier]
  constructor
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨σ i, θ i t, (hγ i t).symm⟩
  · rintro ⟨i, t, rfl⟩
    refine ⟨_, ⟨σ.symm i, (θ (σ.symm i)).symm t, rfl⟩, ?_⟩
    rw [hγ, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]

/-- The relation of unoriented links is given back by forgetting directions: two links are mapped
onto one another exactly when they are equivalent as oriented links for some choice of the
directions of the components of the second. -/
theorem equivalent_carrier_iff_exists_reorient (K : Link (𝓡 3) S3 l) (K' : Link (𝓡 3) S3 l') :
    OrientationPreservingEquivalent K.carrier K'.carrier ↔
      ∃ ε : Fin l' → Bool, OrientedLinkEquivalent K (K'.reorient ε) := by
  constructor
  · rintro ⟨g, hg, himg⟩
    have hrange : ∀ {n : ℕ} (L : Link (𝓡 3) S3 n) i, IsConnected (Set.range (L i)) ∧
        IsClosed (Set.range (L i)) := fun L i =>
      ⟨isConnected_range (L.contMDiff i).continuous, by
        rw [← (L.periodic i).image_Icc Real.two_pi_pos 0]
        exact (isCompact_Icc.image (L.contMDiff i).continuous).isClosed⟩
    have hdisj : ∀ {n : ℕ} (L : Link (𝓡 3) S3 n),
        Pairwise (Function.onFun Disjoint fun i => Set.range (L i)) := fun L i j hij =>
      Set.disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ => hij (L.injective (hs.trans ht.symm)).1
    have hc : ∀ {n : ℕ} (L : Link (𝓡 3) S3 n), L.carrier = ⋃ i, Set.range (L i) := fun L =>
      Set.ext fun x => by simp [Link.mem_carrier, eq_comm]
    rw [hc, hc] at himg
    obtain ⟨σ, hσ⟩ := exists_equiv_image_eq_of_image_iUnion (fun i => (hrange K i).1)
      (fun i => (hrange K i).2) (hdisj K) (fun i => (hrange K' i).1) (fun i => (hrange K' i).2)
      (hdisj K') g himg
    have key : ∀ i, ∃ (ε : Bool) (θ : ℝ ≃o ℝ),
        (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
          ∀ t, g (K i t) = K' (σ i) (Link.flip ε (θ t)) := fun i => by
      refine Circle.exists_orderIso_flip_of_range_eq
        (g.continuous.comp (K.contMDiff i).continuous) (K'.contMDiff (σ i)).continuous
        (fun t => congrArg g (K.periodic i t)) (K'.periodic (σ i))
        (fun s t hst => (K.injective (g.injective hst)).2) (fun s t hst => (K'.injective hst).2) ?_
      rw [← hσ i]
      exact Set.range_comp g (K i)
    choose ε θ hθ hγ using key
    refine ⟨fun j => ε (σ.symm j), g, σ, θ, hg, hθ, fun i t => ?_⟩
    rw [hγ i t]
    simp
  · rintro ⟨ε, h⟩
    have h' := equivalent_carrier_of_orientedLinkEquivalent h
    rwa [Link.carrier_reorient] at h'

/-- Respecting the orientation of a component is being carried onto its image by a circle map of
degree one. -/
theorem orientedLinkEquivalent_iff_carriesOrientation
    {k k' : Circle → S3} {K K' : Link (𝓡 3) S3 1}
    (hK : ∀ t, K 0 t = k (Circle.exp t)) (hK' : ∀ t, K' 0 t = k' (Circle.exp t)) :
    OrientedLinkEquivalent K K' ↔ ∃ g, PreservesSphereOrientation g ∧ CarriesOrientation g k k' :=
  orientedLinkEquivalent_comp_exp_iff hK hK'

/-- Equivalence of oriented links contains the smooth form: an orientation-preserving
diffeomorphism of the sphere that maps every component onto a component, with velocities going to
positive multiples of velocities, makes the oriented links equivalent. -/
theorem orientedLinkEquivalent_of_diffeomorph {K : Link (𝓡 3) S3 l} {K' : Link (𝓡 3) S3 l'}
    (D : Diffeomorph (𝓡 3) (𝓡 3) S3 S3 ((⊤ : ℕ∞) : WithTop ℕ∞))
    (hD : PreservesSphereOrientation D.toHomeomorph) (σ : Fin l ≃ Fin l')
    (himg : ∀ i, D '' Set.range (K i) = Set.range (K' (σ i)))
    (hdir : ∀ i s u, D (K i s) = K' (σ i) u → ∃ c : ℝ, 0 < c ∧
      deriv (fun t => (D (K i t) : EuclideanSpace ℝ (Fin 4))) s =
        c • deriv (fun t => (K' (σ i) t : EuclideanSpace ℝ (Fin 4))) u) :
    OrientedLinkEquivalent K K' := by
  have key : ∀ i, ∃ θ : ℝ ≃o ℝ, (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      ∀ t, D (K i t) = K' (σ i) (θ t) := fun i => by
    obtain ⟨ε, θ, hθ, hγ⟩ := Circle.exists_orderIso_flip_of_range_eq
      (D.continuous.comp (K.contMDiff i).continuous) (K'.contMDiff (σ i)).continuous
      (fun t => congrArg D (K.periodic i t)) (K'.periodic (σ i))
      (fun s t hst => (K.injective (D.injective hst)).2) (fun s t hst => (K'.injective hst).2)
      ((Set.range_comp D (K i)).trans (himg i))
    cases ε
    · exact ⟨θ, hθ, hγ⟩
    · exfalso
      have hF : Differentiable ℝ fun t => (D (K i t) : EuclideanSpace ℝ (Fin 4)) := by
        have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
          ⟨finrank_euclideanSpace_fin⟩
        exact (contMDiff_iff_contDiff.1 (((contMDiff_coe_sphere (n := 3)).comp
          D.contMDiff).comp (K.contMDiff i))).differentiable (by simp)
      obtain ⟨c, hc, hd⟩ := hdir i 0 (-θ 0) (hγ 0)
      exact FurtherTheory.not_strictAnti_of_deriv_eq_smul (u := fun t => -θ t) θ.continuous.neg
        (fun t => congrArg Subtype.val (hγ t)) (hF 0)
        (FurtherTheory.differentiable_coe_link K' (σ i) _)
        (FurtherTheory.deriv_coe_link_ne_zero K' (σ i) _) hc hd
        (fun a b hab => neg_lt_neg (θ.strictMono hab))
  choose θ hθ hγ using key
  exact ⟨D.toHomeomorph, σ, θ, hD, hθ, hγ⟩

/-- Non-example: the oriented left trefoil is not equivalent to the oriented trivial knot. -/
theorem not_orientedLinkEquivalent_leftTrefoil_unknot :
    ¬ OrientedLinkEquivalent leftTrefoil.toSphere unknot.toSphere := fun h =>
  not_equivalent_leftTrefoil_unknot (equivalent_carrier_of_orientedLinkEquivalent h)

/-! ### Chirality -/

open HopfPair in
/-- The reflection `(z, w) ↦ (z, conj w)` of the sphere, as a homeomorphism. -/
noncomputable def mirror : S3 ≃ₜ S3 where
  toFun := conjSecond
  invFun := conjSecond
  left_inv := conjSecond_conjSecond
  right_inv := conjSecond_conjSecond
  continuous_toFun := conjSecond.continuous
  continuous_invFun := conjSecond.continuous

/-- Vectors spanning the complex lines of three fibres of the Hopf fibration. -/
def fibreVector : Fin 3 → HopfPair.NonzeroPair :=
  ![HopfPair.firstAxis, HopfPair.secondAxis, ⟨(1, 1), by simp⟩]

/-- The link of three fibres of the Hopf fibration: any two of them form a Hopf link. -/
def threeFibres : Set S3 := ⋃ i, Set.range (HopfPair.fibrePoint (fibreVector i))

theorem fibreVector_det {i j : Fin 3} (h : i ≠ j) :
    (fibreVector i).1.1 * (fibreVector j).1.2 - (fibreVector i).1.2 * (fibreVector j).1.1 ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [fibreVector, HopfPair.firstAxis, HopfPair.secondAxis] at h ⊢

open HopfPair in
/-- Non-example with chirality: the three fibres are carried onto their mirror image by a
homeomorphism of the sphere, and by none that preserves the orientation. -/
theorem coarseEquivalent_and_not_equivalent_threeFibres_mirror :
    CoarseEquivalent threeFibres (mirror '' threeFibres) ∧
      ¬ OrientationPreservingEquivalent threeFibres (mirror '' threeFibres) := by
  refine ⟨⟨mirror, rfl⟩, ?_⟩
  rintro ⟨g, hg, hgL⟩
  let h : C(S3, S3) := conjSecond.comp (g : C(S3, S3))
  have hinj : Function.Injective h :=
    (Function.LeftInverse.injective conjSecond_conjSecond).comp g.injective
  have hh : h.Homotopic conjSecond := by
    have := (ContinuousMap.Homotopic.refl conjSecond).comp
      (Sphere.homotopic_id_of_isOrientationPreserving (g : C(S3, S3)) g.injective
        (fun _ => rfl) hg)
    rwa [ContinuousMap.comp_id] at this
  have himage : h '' threeFibres = threeFibres := by
    have hmm : ∀ x, conjSecond (mirror x) = x := conjSecond_conjSecond
    change (conjSecond ∘ g) '' threeFibres = threeFibres
    rw [Set.image_comp, hgL, Set.image_image]
    simp [hmm]
  let fib : Fin 3 → Set S3 := fun i => Set.range (fibrePoint (fibreVector i))
  have hdisj : ∀ {i j}, i ≠ j → Disjoint (fib i) (fib j) := fun hij =>
    disjoint_range_fibrePoint (fibreVector_det hij)
  have huniq : ∀ {x i j}, x ∈ fib i → x ∈ fib j → i = j := fun hi hj => by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) hi hj
  have hmem : ∀ i, ∃ j, ∀ t, h (fibrePoint (fibreVector i) t) ∈ fib j := by
    intro i
    have hsub : ∀ t, h (fibrePoint (fibreVector i) t) ∈ threeFibres := fun t => by
      rw [← himage]
      exact ⟨_, Set.mem_iUnion.2 ⟨i, ⟨t, rfl⟩⟩, rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hsub 0)
    refine ⟨j, fun t => ?_⟩
    let rest : Set S3 := ⋃ k ∈ {k : Fin 3 | k ≠ j}, fib k
    have hc : IsClosed rest :=
      Set.toFinite _ |>.isClosed_biUnion fun k _ => isClosed_range_fibrePoint _
    have hcases := isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_range (h.continuous.comp (fibrePoint (fibreVector i)).continuous))
      (fib j) rest (isClosed_range_fibrePoint _) hc
      (by
        rintro _ ⟨s, rfl⟩
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hsub s)
        by_cases hkj : k = j
        · exact Or.inl (hkj ▸ hk)
        · exact Or.inr (Set.mem_biUnion hkj hk))
      (by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨-, hx1, hx2⟩
        obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hx2
        exact hk (huniq hxk hx1))
    rcases hcases with hc | hc
    · exact hc ⟨t, rfl⟩
    · obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (hc ⟨0, rfl⟩)
      exact absurd (huniq hxk hj) hk
  choose π' hπ' using hmem
  have hsurj : Function.Surjective π' := by
    intro k
    obtain ⟨x, hx, he⟩ : fibrePoint (fibreVector k) 0 ∈ h '' threeFibres := by
      rw [himage]
      exact Set.mem_iUnion.2 ⟨k, ⟨0, rfl⟩⟩
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨i, huniq (he ▸ hπ' i t) ⟨0, rfl⟩⟩
  have hlift : ∀ i, ∃ (θ : ℝ → ℝ) (ε : ℤ), Continuous θ ∧
      (∀ t, h (fibrePoint (fibreVector i) t) = fibrePoint (fibreVector (π' i)) (θ t)) ∧
      (ε = 1 ∨ ε = -1) ∧ ∀ t, θ (t + 2 * Real.pi) = θ t + ε * (2 * Real.pi) := fun i =>
    exists_lift (fibreVector (π' i)) (f := fun t => h (fibrePoint (fibreVector i) t))
      (h.continuous.comp (fibrePoint _).continuous)
      ((fibrePoint_periodic (fibreVector i)).comp h) (hπ' i)
      fun _ _ he => (fibrePoint_eq_iff _).1 (hinj he)
  choose θ ε hθc hθ hε hθp using hlift
  obtain ⟨i, j, hij, hεij⟩ : ∃ i j, i ≠ j ∧ ε i = ε j := by
    rcases hε 0 with a | a <;> rcases hε 1 with b | b <;> rcases hε 2 with c | c <;>
      first
        | exact ⟨0, 1, by decide, a.trans b.symm⟩
        | exact ⟨0, 2, by decide, a.trans c.symm⟩
        | exact ⟨1, 2, by decide, b.trans c.symm⟩
  have hd := fibreVector_det hij
  have hd' : (fibreVector (π' i)).1.1 * (fibreVector (π' j)).1.2 -
      (fibreVector (π' i)).1.2 * (fibreVector (π' j)).1.1 ≠ 0 :=
    fibreVector_det fun e => hij ((Finite.injective_iff_surjective.2 hsurj) e)
  let u := fibreVector (π' i)
  let w := fibreVector (π' j)
  let d := u.1.1 * w.1.2 - u.1.2 * w.1.1
  have hinv : (w.1.2 / d, -u.1.2 / d).1 * (-w.1.1 / d, u.1.1 / d).2 -
      (w.1.2 / d, -u.1.2 / d).2 * (-w.1.1 / d, u.1.1 / d).1 ≠ 0 := by
    have hdd : d ≠ 0 := hd'
    change w.1.2 / d * (u.1.1 / d) - -u.1.2 / d * (-w.1.1 / d) ≠ 0
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div,
      show w.1.2 * u.1.1 - -u.1.2 * -w.1.1 = d by simp only [d]; ring]
    exact div_ne_zero hdd (mul_ne_zero hdd hdd)
  have hu : combine (w.1.2 / d, -u.1.2 / d) (-w.1.1 / d, u.1.1 / d) u.1 = (1, 0) := by
    have hdd : d ≠ 0 := hd'
    simp only [combine, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.ext_iff]
    constructor <;> field_simp <;> simp only [d] <;> ring
  have hw : combine (w.1.2 / d, -u.1.2 / d) (-w.1.1 / d, u.1.1 / d) w.1 = (0, 1) := by
    have hdd : d ≠ 0 := hd'
    simp only [combine, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.ext_iff]
    constructor <;> field_simp <;> simp only [d] <;> ring
  let B := linearMap (w.1.2 / d, -u.1.2 / d) (-w.1.1 / d, u.1.1 / d) hinv
  let A := linearMap (fibreVector i).1 (fibreVector j).1 hd
  let k : C(S3, S3) := B.comp (h.comp A)
  have hkh : k.Homotopic conjSecond := by
    have := (linearMap_homotopic_id _ _ hinv).comp
      (hh.comp (linearMap_homotopic_id (fibreVector i).1 (fibreVector j).1 hd))
    simpa only [ContinuousMap.id_comp, ContinuousMap.comp_id] using this
  have hk : Function.Injective k := by
    change Function.Injective (⇑B ∘ ⇑h ∘ ⇑A)
    refine Function.Injective.comp ?_ (hinj.comp ?_)
    · refine Function.LeftInverse.injective (g := linearMap u.1 w.1 hd') fun x => ?_
      refine linearMap_linearMap hinv hd' ?_ ?_ x
      all_goals
        have hdd : d ≠ 0 := hd'
        simp only [combine, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        constructor <;> field_simp <;> simp only [d] <;> ring
    · let e := (fibreVector i).1.1 * (fibreVector j).1.2 -
        (fibreVector i).1.2 * (fibreVector j).1.1
      have he : e ≠ 0 := hd
      refine Function.LeftInverse.injective
        (g := linearMap ((fibreVector j).1.2 / e, -(fibreVector i).1.2 / e)
          (-(fibreVector j).1.1 / e, (fibreVector i).1.1 / e) (by
            change (fibreVector j).1.2 / e * ((fibreVector i).1.1 / e) -
                -(fibreVector i).1.2 / e * (-(fibreVector j).1.1 / e) ≠ 0
            rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, show (fibreVector j).1.2 *
                (fibreVector i).1.1 - -(fibreVector i).1.2 * -(fibreVector j).1.1 = e by
              simp only [e]; ring]
            exact div_ne_zero he (mul_ne_zero he he))) fun x => ?_
      refine linearMap_linearMap hd _ ?_ ?_ x
      all_goals
        simp only [combine, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        constructor <;> field_simp <;> simp only [e] <;> ring
  have h₁ : ∀ t, k (fibrePoint firstAxis t) = fibrePoint firstAxis (θ i t) := fun t => by
    change B (h (A (fibrePoint firstAxis t))) = _
    rw [linearMap_fibrePoint hd firstAxis (fibreVector i) (by simp [combine, firstAxis]), hθ]
    exact linearMap_fibrePoint hinv u firstAxis hu.symm _
  have h₂ : ∀ t, k (fibrePoint secondAxis t) = fibrePoint secondAxis (θ j t) := fun t => by
    change B (h (A (fibrePoint secondAxis t))) = _
    rw [linearMap_fibrePoint hd secondAxis (fibreVector j) (by simp [combine, secondAxis]), hθ]
    exact linearMap_fibrePoint hinv w secondAxis hw.symm _
  refine not_homotopic_id_conjSecond (hkh.symm.trans ?_)
  rcases hε i with e | e
  · exact homotopic_id_of_axes k hk (hθc i) (hθc j) (fun t => by simp [hθp, e])
      (fun t => by simp [hθp, ← hεij, e]) h₁ h₂
  · exact homotopic_id_of_axes_neg k hk (hθc i) (hθc j)
      (fun t => by simp [hθp, e, sub_eq_add_neg])
      (fun t => by simp [hθp, ← hεij, e, sub_eq_add_neg]) h₁ h₂

open HopfPair in
/-- The oriented Hopf link `(e^{it}, 0)`, `(0, e^{it})`. -/
noncomputable def hopfCurves : Fin 2 → ℝ → S3 := ![fibrePoint firstAxis, fibrePoint secondAxis]

open HopfPair in
/-- The smooth Hopf link of the sign `1` runs along the two axes. -/
theorem hopfLink_one_eq (i : Fin 2) (t : ℝ) : HopfBook.link 1 i t = hopfCurves i t := by
  refine coord_injective (Subtype.ext ?_)
  change complexPair _ = _
  rw [HopfBook.link_apply]
  fin_cases i <;>
    simp [hopfCurves, coord_fibrePoint_firstAxis, coord_fibrePoint_secondAxis, complexPair,
      HopfBook.curve, Complex.ext_iff, Complex.exp_re, Complex.exp_im]

open HopfPair in
/-- The smooth Hopf link of the sign `-1` runs along the second axis backwards. -/
theorem hopfLink_neg_one_eq (i : Fin 2) (t : ℝ) :
    HopfBook.link (-1) i t = (![hopfCurves 0, fun u => hopfCurves 1 (-u)] : Fin 2 → ℝ → S3) i t := by
  refine coord_injective (Subtype.ext ?_)
  change complexPair _ = _
  rw [HopfBook.link_apply]
  fin_cases i <;>
    simp [hopfCurves, coord_fibrePoint_firstAxis, coord_fibrePoint_secondAxis, complexPair,
      HopfBook.curve, Complex.ext_iff, Complex.exp_re, Complex.exp_im]

open HopfPair in
/-- The reflection carries each Hopf link to the other, parameters kept. -/
theorem mirror_hopfLink (i : Fin 2) (t : ℝ) :
    mirror (HopfBook.link 1 i t) = HopfBook.link (-1) i t := by
  rw [hopfLink_one_eq, hopfLink_neg_one_eq]
  fin_cases i
  · exact conjSecond_firstAxis t
  · exact conjSecond_secondAxis t

open HopfPair in
/-- Non-example: the oriented Hopf link is not equivalent to its mirror image, which is also the
Hopf link with one component run backwards. So directions and chirality both count. -/
theorem not_orientedLinkEquivalent_hopf_mirror :
    ¬ OrientedLinkEquivalent (HopfBook.link 1) (HopfBook.link (-1)) := by
  rintro ⟨g, σ, θ, hg, hθ, hγ⟩
  simp only [hopfLink_one_eq, hopfLink_neg_one_eq] at hγ
  have hc : ∀ i, Continuous (θ i) := fun i => (θ i).continuous
  have hid := Sphere.homotopic_id_of_isOrientationPreserving (g : C(S3, S3)) g.injective
    (fun _ => rfl) hg
  have h0 := hγ 0
  have h1 := hγ 1
  rcases (show σ 0 = 0 ∨ σ 0 = 1 by generalize σ 0 = a; revert a; decide) with e | e
  · have e' : σ 1 = 1 := by
      rcases (show σ 1 = 0 ∨ σ 1 = 1 by generalize σ 1 = a; revert a; decide) with x | x
      · exact absurd (σ.injective (x.trans e.symm)) (by decide)
      · exact x
    exact not_homotopic_id_of_axes (g : C(S3, S3)) g.injective (θ := θ 0)
      (φ := fun t => -θ 1 t) (hc 0) (hc 1).neg (hθ 0) (fun t => by simp [hθ 1 t]; ring)
      (fun t => by simpa [e, hopfCurves] using h0 t)
      (fun t => by simpa [e', hopfCurves] using h1 t) hid
  · have e' : σ 1 = 0 := by
      rcases (show σ 1 = 0 ∨ σ 1 = 1 by generalize σ 1 = a; revert a; decide) with x | x
      · exact x
      · exact absurd (σ.injective (x.trans e.symm)) (by decide)
    refine not_homotopic_id_of_axes ((g : C(S3, S3)).comp swapAxes)
      (g.injective.comp (Function.LeftInverse.injective swapAxes_swapAxes)) (θ := θ 1)
      (φ := fun t => -θ 0 t) (hc 1) (hc 0).neg (hθ 1) (fun t => by simp [hθ 0 t]; ring)
      (fun t => by simpa [e', hopfCurves, swapAxes_firstAxis] using h1 t)
      (fun t => by simpa [e, hopfCurves, swapAxes_secondAxis] using h0 t) ?_
    have := hid.comp (linearMap_homotopic_id (0, 1) (1, 0) (by norm_num) :
      swapAxes.Homotopic (ContinuousMap.id S3))
    rwa [ContinuousMap.id_comp] at this

/-- Reversing one component of the Hopf link gives its mirror image. -/
theorem hopfLink_one_reorient :
    (HopfBook.link 1).reorient ![false, true] = HopfBook.link (-1) := by
  refine Link.ext fun i t => ?_
  apply Subtype.ext
  change (HopfBook.link 1 i (Link.flip (![false, true] i) t) : EuclideanSpace ℝ (Fin 4)) =
    (HopfBook.link (-1) i t : EuclideanSpace ℝ (Fin 4))
  rw [HopfBook.link_apply, HopfBook.link_apply]
  ext j
  fin_cases i <;> fin_cases j <;> simp [HopfBook.curve, Link.flip]

/-- The two relations differ: the Hopf link and the Hopf link with one component run backwards
have the same set of points, and they are not equivalent as oriented links. -/
theorem equivalent_carrier_and_not_orientedLinkEquivalent_reorient :
    OrientationPreservingEquivalent (HopfBook.link 1).carrier
        ((HopfBook.link 1).reorient ![false, true]).carrier ∧
      ¬ OrientedLinkEquivalent (HopfBook.link 1) ((HopfBook.link 1).reorient ![false, true]) := by
  rw [hopfLink_one_reorient, HopfBook.carrier_link, HopfBook.carrier_link]
  exact ⟨⟨Homeomorph.refl S3, preservesSphereOrientation_refl, by simp⟩,
    not_orientedLinkEquivalent_hopf_mirror⟩

open HopfPair in
/-- Example: the Hopf link with both components run backwards is equivalent to the Hopf link, by
the half turn `(z, w) ↦ (conj z, conj w)` of the sphere. -/
theorem orientedLinkEquivalent_hopf_reverse :
    OrientedLinkEquivalent (HopfBook.link 1) (HopfBook.link 1).reverse := by
  have hinv : ∀ x, conjBoth (conjBoth x) = x := fun x => coord_injective (Subtype.ext (by
    simp [conjBoth, coord_swapAxes, coord_conjSecond]))
  let g : S3 ≃ₜ S3 :=
    { toFun := conjBoth
      invFun := conjBoth
      left_inv := hinv
      right_inv := hinv
      continuous_toFun := conjBoth.continuous
      continuous_invFun := conjBoth.continuous }
  refine ⟨g, 1, fun _ => OrderIso.refl ℝ, ?_, fun _ _ => rfl, fun i t => ?_⟩
  · let R := (SphereDegree.coordReflection (1 : Fin 4)).trans
      (SphereDegree.coordReflection (3 : Fin 4))
    refine Sphere.isOrientationPreserving_of_det_eq_one R ?_ fun p => ?_
    · change LinearMap.det
        (((SphereDegree.coordReflection (3 : Fin 4)).toLinearEquiv :
            EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).comp
          ((SphereDegree.coordReflection (1 : Fin 4)).toLinearEquiv :
            EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) = 1
      rw [LinearMap.det_comp, SphereDegree.det_coordReflection, SphereDegree.det_coordReflection]
      norm_num
    · have hp : (coord (conjBoth p.1)).1 = (starRingEnd ℂ (coord p.1).1.1,
          starRingEnd ℂ (coord p.1).1.2) := by
        simp [conjBoth, coord_swapAxes, coord_conjSecond]
      simp [coord, complexPair, Complex.ext_iff] at hp
      obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hp
      change (conjBoth p.1 : EuclideanSpace ℝ (Fin 4)) = R (p.1 : EuclideanSpace ℝ (Fin 4))
      ext j
      fin_cases j <;> simp [R, SphereDegree.coordReflection_apply, h0, h1, h2, h3]
  · change conjBoth (HopfBook.link 1 i t) = HopfBook.link 1 i (-t)
    rw [hopfLink_one_eq, hopfLink_one_eq]
    fin_cases i
    · simp [hopfCurves, conjBoth, conjSecond_firstAxis, conjSecond_secondAxis, swapAxes_firstAxis,
        swapAxes_secondAxis]
    · simp [hopfCurves, conjBoth, conjSecond_firstAxis, conjSecond_secondAxis, swapAxes_firstAxis,
        swapAxes_secondAxis]

/-! ### Comparison with the other equivalences of oriented links -/

/-- Oriented links that are smoothly isotopic, components renumbered, are equivalent: isotopy of
oriented links (`Knot.Link.Equivalent`) refines the relation. -/
theorem orientedLinkEquivalent_of_linkEquivalent {K K' : Link (𝓡 3) S3 l} (h : K.Equivalent K') :
    OrientedLinkEquivalent K K' :=
  orientedLinkEquivalent_of_ambientIsotopic h.orientedLinkAmbientIsotopic_sphere

/-- The directions alone count, not the parametrizations: two links that differ component by
component by increasing changes of parameter of the circle are equivalent. -/
theorem orientedLinkEquivalent_of_reparam {K K' : Link (𝓡 3) S3 l} (θ : Fin l → ℝ ≃o ℝ)
    (hθ : ∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi)
    (hK : ∀ i t, K' i t = K i (θ i t)) : OrientedLinkEquivalent K' K :=
  ⟨Homeomorph.refl S3, 1, θ, preservesSphereOrientation_refl, hθ, hK⟩

/-- Any two oriented links without components are equivalent. -/
theorem orientedLinkEquivalent_empty (K K' : Link (𝓡 3) S3 0) : OrientedLinkEquivalent K K' :=
  ⟨Homeomorph.refl S3, 1, fun i => i.elim0, preservesSphereOrientation_refl, fun i => i.elim0,
    fun i => i.elim0⟩

end OrientationPreservingEquivalenceSanity

end Knot
