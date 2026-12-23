import Canon.AlgebraicTopology.InstantonFloer.Singular.BundleMap.Sanity
import Canon.AlgebraicTopology.InstantonFloer.Singular.MarkedBundle
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.AdaptedFrames
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.Instanton
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.PuncturedSpace
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.UnitQuaternion

/-!
# Tests for marked bundles

The adapted frames form a reduction to `O(2)` over the double cover of the surface.  The bundle data
are marked by the identity, and a mark may be restricted to the complement of a larger finite set.
Isomorphic marks differ by an equivariant map to the unit quaternions, and a rotation that does not
lift to such a map is no isomorphism.  An instanton at the origin of four-space marks the trivial
bundle in a way that does not extend over the origin.  Over the four-sphere the trivial bundle and
the bundle of one instanton are different marked bundles.
-/

namespace ComplementaryLemmas

open Set MulOpposite Bundle Manifold InstantonFloer Metric Published2.Rotation
open scoped ContDiff Quaternion

attribute [local instance] SurfaceBundleData.topE SurfaceBundleData.normedPlane
  SurfaceBundleData.innerPlane EmptySurface.chartedSpace PuncturedSpace.metric

section General

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {F : Type} [TopologicalSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 4) x)] {o : TangentOrientation (𝓡 4) X 4}
  {i : C^∞⟮𝓡 2, F; 𝓡 4, X⟯}
  {t : quotientNormalBundle.Space (𝓡 4) i (quotientNormalBundle (𝓡 2) (𝓡 4) i).1 → X}
  {ht : IsNormalTube i t} {P : SurfaceBundleData o ht}

/-- **The adapted frames form a reduction to `O(2)`.** -/
theorem op_smul_mem_adaptedFrames_iff {r : P.bundle.E} (hr : r ∈ adaptedFrames P) (k : SO3) :
    op k • r ∈ adaptedFrames P ↔ k ∈ lineStabilizer := by
  obtain ⟨x, e, hr, h⟩ := hr
  rw [← AdaptedFrames.forall_transpose_mulVec_eq_zero_iff (AdaptedFrames.finrank_plane e.1)
    (P.embed e 0 (by simp) r hr) h k]
  simp only [← AdaptedFrames.embed_op_smul]
  refine ⟨?_, fun h' => ⟨x, e, _, h'⟩⟩
  rintro ⟨x', ⟨e', he'⟩, hr', h'⟩
  obtain ⟨e, he⟩ := e
  have h0 := congrArg NonHausdorffDouble.toSum
    (hr'.symm.trans ((P.bundle.proj_smul _ _).trans hr))
  rw [AdaptedFrames.toSum_ofSection ⟨e', he'⟩, AdaptedFrames.toSum_ofSection ⟨e, he⟩] at h0
  obtain rfl : e' = e := Sum.inr_injective h0
  obtain rfl : x' = x := he'.symm.trans he
  exact h'

/-- **There are adapted frames at each point of the double cover.** -/
theorem exists_mem_adaptedFrames (e : P.E) :
    ∃ r ∈ adaptedFrames P, (P.bundle.proj r).toSum = .inr e := by
  obtain ⟨r, hr⟩ := P.bundle.surjective_proj (NonHausdorffDouble.ofSection (fun _ => e)
    (t (quotientNormalBundle.mk (𝓡 4) i _ (P.cover e) (0 : normalSpace (𝓡 2) (𝓡 4) i _).1)))
  obtain ⟨k, hk⟩ := AdaptedFrames.exists_transpose_mulVec_eq_zero (AdaptedFrames.finrank_plane e)
    (P.embed ⟨e, rfl⟩ 0 (by simp) r hr)
  refine ⟨op k • r, ⟨P.cover e, ⟨e, rfl⟩, (P.bundle.proj_smul _ _).trans hr, fun w => ?_⟩, ?_⟩
  · rw [AdaptedFrames.embed_op_smul]
    exact hk w
  · rw [P.bundle.proj_smul, hr]
    exact AdaptedFrames.toSum_ofSection (⟨e, rfl⟩ : P.cover ⁻¹' {P.cover e})

/-- The marked bundle of data `P'` with an identification `g` off the finite set `x`. -/
def IsMarking.toMarkedBundle {P' : SurfaceBundleData o ht} {x : Set X}
    {g : P'.bundle.E → P.bundle.E} (h : IsMarking P P' x g) : MarkedBundle P :=
  Quot.mk _ ⟨⟨P', x, g⟩, h⟩

/-- The bundle data themselves are marked by the identity. -/
theorem isMarking_id (P : SurfaceBundleData o ht) : IsMarking P P ∅ id :=
  ⟨finite_empty, isBundleDataMap_id _ _ _⟩

/-- The identity is an isomorphism of marked bundles. -/
theorem isMarkingIso_refl {P' : SurfaceBundleData o ht} (U : Set X)
    (g : P'.bundle.E → P.bundle.E) : IsMarkingIso U g g id :=
  ⟨isBundleDataMap_id _ _ _, fun _ => 1, continuousOn_const, fun q _ =>
    (one_smul SO3ᵐᵒᵖ (g q)).symm.trans (by rw [map_one, op_one])⟩

/-- **The mark may be restricted** to the complement of a larger finite set. -/
theorem IsMarking.exists_toMarkedBundle_union_eq {P' : SurfaceBundleData o ht} {x : Set X}
    {g : P'.bundle.E → P.bundle.E} (h : IsMarking P P' x g) {s : Set X} (hs : s.Finite) :
    ∃ h' : IsMarking P P' (x ∪ s) g, h'.toMarkedBundle = h.toMarkedBundle :=
  ⟨⟨h.1.union hs, h.2.mono (compl_subset_compl.2 subset_union_left)⟩,
    Quot.sound ⟨id, isMarkingIso_refl _ _⟩⟩

/-- **Isomorphic marks differ by a gauge transformation of determinant `1`**: the map to the unit
quaternions is equivariant. -/
theorem IsMarkingIso.exists_equivariant {P' P'' : SurfaceBundleData o ht} {x' x'' : Set X}
    {g' : P'.bundle.E → P.bundle.E} {g'' : P''.bundle.E → P.bundle.E}
    {h : P'.bundle.E → P''.bundle.E} (hg' : IsMarking P P' x' g') (hg'' : IsMarking P P'' x'' g'')
    (hh : IsMarkingIso (x' ∪ x'')ᶜ g' g'' h) :
    ∃ γ : P'.bundle.E → sphere (0 : ℍ[ℝ]) 1,
      ContinuousOn γ {q | (P'.bundle.proj q).proj ∈ (x' ∪ x'')ᶜ} ∧
      ∀ q, (P'.bundle.proj q).proj ∈ (x' ∪ x'')ᶜ →
        g'' (h q) = op (ofUnitQuaternion (γ q)) • g' q ∧
        ∀ k, γ (op (ofUnitQuaternion k) • q) = k⁻¹ * γ q * k := by
  obtain ⟨⟨-, h2, h3, -⟩, γ, hγ, hγq⟩ := hh
  refine ⟨γ, hγ, fun q hq => ⟨hγq q hq, ?_⟩⟩
  have hq' : (P''.bundle.proj (h q)).proj ∈ x''ᶜ := by
    rw [h3 q trivial]
    exact fun h => hq (.inr h)
  have hproj (k : sphere (0 : ℍ[ℝ]) 1) :
      (P'.bundle.proj (op (ofUnitQuaternion k) • q)).proj ∈ (x' ∪ x'')ᶜ := by
    rwa [PrincipalBundle.proj_smul]
  have hsign (k : sphere (0 : ℍ[ℝ]) 1) : k⁻¹ * γ q * k = γ (op (ofUnitQuaternion k) • q) ∨
      k⁻¹ * γ q * k = -γ (op (ofUnitQuaternion k) • q) := by
    refine ofUnitQuaternion_eq_iff.1 ?_
    have h4 := hγq _ (hproj k)
    rw [h2 _ _ (mem_univ _), hg''.2.2.1 _ _ hq', hg'.2.2.1 _ _ fun h => hq (.inl h), hγq q hq,
      smul_smul, smul_smul, ← op_mul, ← op_mul] at h4
    have h5 : op (ofUnitQuaternion (γ q) * ofUnitQuaternion k * (ofUnitQuaternion k *
        ofUnitQuaternion (γ (op (ofUnitQuaternion k) • q)))⁻¹) • g' q = g' q := by
      rw [op_mul, mul_smul, h4, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
    have h6 := mul_inv_eq_one.1 (P.bundle.eq_one_of_smul_eq h5)
    rw [map_mul, map_mul, map_inv, mul_assoc, h6, inv_mul_cancel_left]
  have hc : Continuous fun k : sphere (0 : ℍ[ℝ]) 1 => γ (op (ofUnitQuaternion k) • q) :=
    hγ.comp_continuous ((continuous_op.comp AddedInstanton.continuous_ofUnitQuaternion).smul
      continuous_const) hproj
  have hc' : Continuous fun k : sphere (0 : ℍ[ℝ]) 1 => k⁻¹ * γ q * k := by fun_prop
  have : PreconnectedSpace (sphere (0 : ℍ[ℝ]) 1) :=
    isPreconnected_iff_preconnectedSpace.1 <| isPreconnected_sphere
      (by rw [Quaternion.rank_eq_four]; norm_num) _ _
  have hA : IsClopen {k | k⁻¹ * γ q * k = γ (op (ofUnitQuaternion k) • q)} := by
    refine ⟨isClosed_eq hc' hc, isClosed_compl_iff.1 ?_⟩
    convert isClosed_eq hc' hc.neg using 1
    ext k
    refine ⟨(hsign k).resolve_left, fun h h' => ?_⟩
    exact ne_neg_of_mem_unit_sphere ℝ _ (h'.symm.trans h)
  have h1 := hA.eq_univ ⟨1, by simp⟩
  exact fun k => (h1.ge (mem_univ k)).symm

/-- **Which automorphisms of the trivial bundle count.**  Without a surface, a map `u` to `SO(3)` is
an isomorphism from the trivial bundle, marked by the identity, to itself if and only if it lifts to
the unit quaternions. -/
theorem isMarkingIso_mulLeft_iff (o : TangentOrientation (𝓡 4) X 4) {u : X → SO3}
    (hu : Continuous u) :
    IsMarkingIso (P := EmptySurface.trivialData o) univ id id (EmptySurface.mulLeft u) ↔
      ∃ c : X → sphere (0 : ℍ[ℝ]) 1, Continuous c ∧ ∀ x, ofUnitQuaternion (c x) = u x := by
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  constructor
  · rintro ⟨-, γ, hγ, hγq⟩
    refine ⟨fun x => γ (EmptySurface.point x, 1), hγ.comp_continuous
      (EmptySurface.continuous_point.prodMk continuous_const) fun x => mem_univ _, fun x => ?_⟩
    have h := congrArg Prod.snd (hγq (EmptySurface.point x, 1) (mem_univ _))
    change u x * 1 = 1 * _ at h
    rw [mul_one, one_mul] at h
    exact h.symm
  · rintro ⟨c, hc, hcu⟩
    refine ⟨EmptySurface.isBundleDataMap_mulLeft o hu.continuousOn _ _,
      fun q => AddedInstanton.adjoint (q : EmptySurface.Doubled X × SO3).2⁻¹
        (c (q : EmptySurface.Doubled X × SO3).1.proj), ?_, fun q _ => Prod.ext rfl ?_⟩
    · exact (AddedInstanton.continuous_adjoint.comp (continuous_snd.inv.prodMk
        (hc.comp (EmptySurface.continuous_proj.comp continuous_fst)))).continuousOn
    · change u _ * _ = (q : EmptySurface.Doubled X × SO3).2 * ofUnitQuaternion _
      rw [AddedInstanton.ofUnitQuaternion_adjoint, hcu]
      group

end General

/-- **The condition on the determinant is not empty.**  On the complement of a plane in four-space
there is an automorphism of the trivial bundle that is no isomorphism of marked bundles. -/
theorem not_isMarkingIso_rotation :
    ¬ IsMarkingIso (P := EmptySurface.trivialData PuncturedSpace.orientation) univ id id
      (EmptySurface.mulLeft PuncturedSpace.rotation) := fun h =>
  PuncturedSpace.not_exists_lift
    ((isMarkingIso_mulLeft_iff _ PuncturedSpace.continuous_rotation).1 h)

/-- The mark is defined at most points: the second bundle is not arbitrary. -/
theorem IsMarking.ne_univ {P' : SurfaceBundleData PlaneSurface.orientation _} {x : Set _} {g}
    (h : IsMarking (EmptySurface.trivialData PlaneSurface.orientation) P' x g) : x ≠ univ :=
  fun hx => infinite_univ (hx ▸ h.1)

/-- **An instanton at the origin of four-space.**  The trivial bundle is marked by itself off the
origin, in a way that does not extend over the origin. -/
theorem exists_instanton : ∃ P' x g,
    IsMarking (EmptySurface.trivialData PlaneSurface.orientation) P' x g ∧
      ∀ Φ : P'.bundle.E → (EmptySurface.trivialData PlaneSurface.orientation).bundle.E,
        Continuous Φ → ∃ q, (P'.bundle.proj q).proj ∉ x ∧ Φ q ≠ g q := by
  have hu : ContinuousOn (fun x => ofUnitQuaternion (AddedInstanton.direction x)) {0}ᶜ :=
    AddedInstanton.continuous_ofUnitQuaternion.comp_continuousOn
      AddedInstanton.continuousOn_direction
  refine ⟨EmptySurface.trivialData PlaneSurface.orientation, {0}, EmptySurface.mulLeft _,
    ⟨finite_singleton 0, EmptySurface.isBundleDataMap_mulLeft _ hu _ _⟩, fun Φ hΦ => ?_⟩
  obtain ⟨x, hx, hne⟩ := AddedInstanton.exists_ne_ofUnitQuaternion_direction
    (c := fun x => (Φ (EmptySurface.point x, 1) : EmptySurface.Doubled _ × SO3).2)
    (continuous_snd.comp (hΦ.comp (EmptySurface.continuous_point.prodMk continuous_const)))
  refine ⟨(EmptySurface.point x, 1), hx, fun h => hne ?_⟩
  exact (congrArg Prod.snd h).trans (mul_one _)

section NoSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [RiemannianBundle (fun x : X => TangentSpace (𝓡 4) x)]
  {o : TangentOrientation (𝓡 4) X 4}

/-- Isomorphic marked bundles both have a section, or neither, if there is no surface. -/
theorem IsMarkingIso.exists_section_iff {P P' P'' : SurfaceBundleData o EmptySurface.isNormalTube}
    {U : Set X} {g' : P'.bundle.E → P.bundle.E} {g'' : P''.bundle.E → P.bundle.E}
    {h : P'.bundle.E → P''.bundle.E} (hh : IsMarkingIso U g' g'' h) :
    (∃ σ : X → P'.bundle.E, Continuous σ ∧ ∀ x, (P'.bundle.proj (σ x)).proj = x) ↔
      ∃ σ : X → P''.bundle.E, Continuous σ ∧ ∀ x, (P''.bundle.proj (σ x)).proj = x :=
  EmptySurface.exists_section_iff hh.1

/-- Whether a marked bundle has a section, if there is no surface. -/
def HasSection {P : SurfaceBundleData o EmptySurface.isNormalTube} : MarkedBundle P → Prop :=
  Quot.lift
    (fun b => ∃ σ : X → b.1.1.bundle.E, Continuous σ ∧ ∀ x, (b.1.1.bundle.proj (σ x)).proj = x)
    fun b b' h => by
      obtain ⟨h', hh⟩ := h
      exact propext hh.exists_section_iff

theorem IsMarking.hasSection_iff {P P' : SurfaceBundleData o EmptySurface.isNormalTube} {x : Set X}
    {g : P'.bundle.E → P.bundle.E} (h : IsMarking P P' x g) : HasSection h.toMarkedBundle ↔
      ∃ σ : X → P'.bundle.E, Continuous σ ∧ ∀ x, (P'.bundle.proj (σ x)).proj = x :=
  Iff.rfl

end NoSurface

/-- **An instanton on the four-sphere gives a different marked bundle.**  Without a surface, the
trivial bundle over the four-sphere with an instanton added at a point has no section. -/
theorem nontrivial_markedBundle_sphere
    [RiemannianBundle fun x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 => TangentSpace (𝓡 4) x]
    (o : TangentOrientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) 4) :
    Nontrivial (MarkedBundle (EmptySurface.trivialData o)) := by
  let a : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨P, g, hg, hP⟩ := EmptySurface.exists_instanton a
  have hm : IsMarking (EmptySurface.trivialData o) (EmptySurface.data o P) {a} g :=
    ⟨finite_singleton a, hg _ _⟩
  refine ⟨(isMarking_id _).toMarkedBundle, hm.toMarkedBundle, fun h => hP ?_⟩
  refine hm.hasSection_iff.1 (h ▸ (isMarking_id _).hasSection_iff.2
    ⟨fun x => (EmptySurface.point x, 1), ?_, fun _ => rfl⟩)
  exact EmptySurface.continuous_point.prodMk continuous_const

end ComplementaryLemmas
