/-
Tests for the enhanced Teichmüller space.
-/
import Canon.Hyperbolic.EnhancedTeichmullerSpace
import Canon.Lemmas.Hyperbolic.AnnulusDegeneration

/-!
# Tests for `Hyperbolic.EnhancedTeichmullerSpace`

On the sphere with three punctures, with its metric of finite area, the convex core is everything,
so there is no boundary geodesic, the only enhancement is the empty one and it gives one class.
On the annulus with a metric of infinite area the convex core is the core circle, which has two
orientations: the two enhanced metrics have the same metric and different classes, and no other
enhancement of that metric exists.  Isotopy is an equivalence relation; an isotopy applied to the
metric and to the orientations keeps the class, and so does a change of the projection by an
isometry of the half-plane.  The signed lengths tell the two enhancements apart, while both tend
to a metric with a cusp when the closed geodesic of the annulus shrinks.  A point carries no
metric.
-/

noncomputable section

namespace Hyperbolic

open UpperHalfPlane Topology
open scoped MatrixGroups

namespace EnhancedTeichmullerSpaceSanity

open PlaneConvexity

universe u

variable {S : Type u} [TopologicalSpace S]

/-! ### Isotopy -/

/-- The inverse of a homeomorphism isotopic to the identity is isotopic to the identity. -/
theorem isotopicB_symm {h : S ≃ₜ S} (hh : h.IsotopicB (Homeomorph.refl S)) :
    h.symm.IsotopicB (Homeomorph.refl S) := by
  obtain ⟨F⟩ := hh
  refine ContinuousMap.HomotopicWith.symm ⟨{
    toFun := fun q => F (q.1, h.symm q.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => (F.apply_zero _).trans (h.apply_symm_apply x)
    map_one_left := fun x => F.apply_one _
    prop' := fun t => (F.prop' t).comp h.symm.isHomeomorph }⟩

/-- The composite of two homeomorphisms isotopic to the identity is isotopic to the identity. -/
theorem isotopicB_trans {h h' : S ≃ₜ S} (hh : h.IsotopicB (Homeomorph.refl S))
    (hh' : h'.IsotopicB (Homeomorph.refl S)) : (h.trans h').IsotopicB (Homeomorph.refl S) := by
  obtain ⟨F⟩ := hh'
  refine ContinuousMap.HomotopicWith.trans ?_ hh
  exact ⟨{
    toFun := fun q => F (q.1, h q.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => F.apply_zero _
    map_one_left := fun x => F.apply_one _
    prop' := fun t => (F.prop' t).comp h.isHomeomorph }⟩

/-- Property: isotopy of enhanced metrics is an equivalence relation. -/
theorem equivalence_isIsotopic : Equivalence (EnhancedMetric.IsIsotopic (S := S)) := by
  refine ⟨fun m => ?_, ?_, ?_⟩
  · exact ⟨Homeomorph.refl S, IsometryEquiv.refl ℍ,
      ContinuousMap.HomotopicWith.refl _ (Homeomorph.refl S).isHomeomorph, rfl,
      by simp⟩
  · rintro m m' ⟨h, g, hh, hp, ho⟩
    refine ⟨h.symm, g.symm, isotopicB_symm hh, funext fun z => ?_, ?_⟩
    · apply h.injective
      have := congrFun hp (g.symm z)
      simp only [Function.comp_apply, IsometryEquiv.apply_symm_apply] at this ⊢
      rw [this, h.apply_symm_apply]
    · rw [← ho, Set.image_image]
      simp [Function.comp_def]
  · rintro m m' m'' ⟨h, g, hh, hp, ho⟩ ⟨h', g', hh', hp', ho'⟩
    refine ⟨h.trans h', g.trans g', isotopicB_trans hh hh', funext fun z => ?_, ?_⟩
    · have e := congrFun hp z
      have e' := congrFun hp' (g z)
      simp only [Function.comp_apply] at e e'
      simp [e, e']
    · rw [← ho', ← ho, Set.image_image]
      rfl

/-- Two enhanced metrics give one point exactly when they are isotopic. -/
theorem mk_eq_mk_iff {m m' : EnhancedMetric S} :
    (Quot.mk _ m : EnhancedTeichmullerSpace S) = Quot.mk _ m' ↔ m.IsIsotopic m' := by
  rw [Quot.eq]
  exact ⟨fun h => (Equivalence.eqvGen_iff equivalence_isIsotopic).1 h,
    Relation.EqvGen.rel _ _⟩

/-! ### Convexity under changes of the projection -/

/-- Convexity for a metric moved by a homeomorphism. -/
theorem isConvexFor_comp_homeomorph (h : S ≃ₜ S) (p : ℍ → S) (C : Set S) :
    IsConvexFor (h ∘ p) C ↔ IsConvexFor p (h ⁻¹' C) :=
  Iff.rfl

/-- Property: a homeomorphism moves the convex core with the metric. -/
theorem metricCore_comp_homeomorph (h : S ≃ₜ S) (p : ℍ → S) :
    metricCore (h ∘ p) = h '' metricCore p := by
  ext x
  refine ⟨fun hx => ⟨h.symm x, fun C hC => ?_, h.apply_symm_apply x⟩, ?_⟩
  · have := hx (h '' C) ⟨h.isClosed_image.2 hC.1, hC.2.1.image h,
      fun z w u hz hw hu => by
        simp only [Function.comp_apply, h.injective.mem_set_image] at hz hw ⊢
        exact hC.2.2 z w u hz hw hu⟩
    obtain ⟨y, hy, rfl⟩ := this
    rwa [h.symm_apply_apply]
  · rintro ⟨y, hy, rfl⟩ C hC
    exact hy (h ⁻¹' C) ⟨hC.1.preimage h.continuous, hC.2.1.preimage h.surjective,
      (isConvexFor_comp_homeomorph h p C).1 hC.2.2⟩

/-- Property: the convex core of a metric does not depend on the projection, which may be changed
by an isometry of the half-plane. -/
theorem metricCore_comp_isometryEquiv (e : ℍ ≃ᵢ ℍ) (p : ℍ → S) :
    metricCore (p ∘ e) = metricCore p := by
  have he : ∀ C : Set S, IsConvexFor (p ∘ e) C ↔ IsConvexFor p C := fun C =>
    ⟨fun h z w u hz hw hu => by
      simpa using h (e.symm z) (e.symm w) (e.symm u) (by simpa using hz) (by simpa using hw)
        (by simpa [e.symm.isometry.dist_eq] using hu),
    fun h z w u hz hw hu => h (e z) (e w) (e u) hz hw (by simpa [e.isometry.dist_eq] using hu)⟩
  simp only [metricCore, he]

/-- The boundary geodesics of a metric moved by a homeomorphism. -/
theorem comp_mem_coreBoundaryGeodesics (h : S ≃ₜ S) (p : ℍ → S) (γ : ℝ → S) :
    h ∘ γ ∈ coreBoundaryGeodesics (h ∘ p) ↔ γ ∈ coreBoundaryGeodesics p := by
  simp only [coreBoundaryGeodesics, Set.mem_ofPred_eq, metricCore_comp_homeomorph,
    ← h.image_frontier, Set.range_comp, Set.image_subset_image_iff h.injective, Function.comp_assoc,
    (h.injective.comp_left).eq_iff]

/-- The enhanced metric moved by a homeomorphism, orientations included. -/
def pushforward (h : S ≃ₜ S) (m : EnhancedMetric S) : EnhancedMetric S where
  proj := h ∘ m.proj
  isUniformization := by
    obtain ⟨Δ, hd, hq, hl, hf⟩ := m.isUniformization
    exact ⟨Δ, hd, h.isQuotientMap.comp hq, h.isLocalHomeomorph.comp hl, fun z w => by
      simp [← hf z w]⟩
  orientation := (fun γ : ℝ → S => h ∘ γ) '' m.orientation
  subset_boundary := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact (comp_mem_coreBoundaryGeodesics h _ γ).2 (m.subset_boundary hγ)
  shift_mem := by
    rintro _ ⟨γ, hγ, rfl⟩ s
    exact ⟨_, m.shift_mem γ hγ s, rfl⟩
  mem_iff_reverse_not_mem := by
    intro γ hγ
    obtain ⟨δ, rfl⟩ : ∃ δ, h ∘ δ = γ := ⟨h.symm ∘ γ, funext fun t => h.apply_symm_apply (γ t)⟩
    have key := m.mem_iff_reverse_not_mem δ ((comp_mem_coreBoundaryGeodesics h _ δ).1 hγ)
    have e : (fun t => (h ∘ δ) (-t)) = h ∘ fun t => δ (-t) := rfl
    have hinj : Function.Injective fun γ : ℝ → S => h ∘ γ := h.injective.comp_left
    rw [e, hinj.mem_set_image, hinj.mem_set_image, key]

/-- Property: an isotopy applied to the metric and to its orientations keeps the point. -/
theorem exists_moved_mk_eq (m : EnhancedMetric S) (h : S ≃ₜ S)
    (hh : h.IsotopicB (Homeomorph.refl S)) :
    ∃ m' : EnhancedMetric S, m'.proj = h ∘ m.proj ∧
      (Quot.mk _ m : EnhancedTeichmullerSpace S) = Quot.mk _ m' :=
  ⟨pushforward h m, rfl, Quot.sound ⟨h, IsometryEquiv.refl ℍ, hh, rfl, rfl⟩⟩

/-- Property: the projection may be changed by an isometry of the half-plane. -/
theorem mk_eq_mk_of_isometry (m m' : EnhancedMetric S) (g : ℍ ≃ᵢ ℍ) (hp : m.proj = m'.proj ∘ g)
    (ho : m.orientation = m'.orientation) :
    (Quot.mk _ m : EnhancedTeichmullerSpace S) = Quot.mk _ m' :=
  Quot.sound ⟨Homeomorph.refl S, g,
    ContinuousMap.HomotopicWith.refl _ (Homeomorph.refl S).isHomeomorph,
    by simp [hp, Function.comp_def], by simp [ho]⟩

/-! ### The sphere with three punctures -/

open Pleated Surface

open FareySet.Modular (sanov)

/-- Value: the convex core of the metric of finite area of the sphere with three punctures is the
whole sphere. -/
theorem metricCore_sphereProj :
    metricCore (sphereProj : ℍ → IdealRealization sphereSide) = Set.univ :=
  sInter_convex_sphereProj

/-- Value: the convex core of the sphere with three punctures has no boundary geodesic. -/
theorem coreBoundaryGeodesics_sphereProj :
    coreBoundaryGeodesics (sphereProj : ℍ → IdealRealization sphereSide) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro γ ⟨c, -, -, hr⟩
  rw [metricCore_sphereProj, frontier_univ] at hr
  exact hr (Set.mem_range_self 0)

/-- The sphere with three punctures with its metric of finite area and the empty enhancement. -/
def sphereMetric : EnhancedMetric (IdealRealization sphereSide) where
  proj := sphereProj
  isUniformization := ⟨_, isUniformization_sphereProj⟩
  orientation := ∅
  subset_boundary := Set.empty_subset _
  shift_mem := fun _ h => h.elim
  mem_iff_reverse_not_mem := fun _ hγ => absurd hγ (coreBoundaryGeodesics_sphereProj ▸ not_false)

/-- Example of the source's kind: the enhanced Teichmüller space of the sphere with three
punctures is not empty. -/
theorem nonempty_sphere : Nonempty (EnhancedTeichmullerSpace (IdealRealization sphereSide)) :=
  ⟨Quot.mk _ sphereMetric⟩

/-- Value: the metric of finite area has a single enhancement, which orients nothing, and gives a
single point. -/
theorem mk_eq_sphereMetric (m : EnhancedMetric (IdealRealization sphereSide))
    (hm : m.proj = sphereProj) :
    m.orientation = ∅ ∧
      (Quot.mk _ m : EnhancedTeichmullerSpace (IdealRealization sphereSide)) =
        Quot.mk _ sphereMetric := by
  have ho : m.orientation = ∅ :=
    Set.subset_eq_empty m.subset_boundary (hm ▸ coreBoundaryGeodesics_sphereProj)
  exact ⟨ho, mk_eq_mk_of_isometry m sphereMetric (IsometryEquiv.refl ℍ) hm ho⟩

/-! ### The annulus -/

/-- Value: the convex core of the annulus with one closed geodesic is that geodesic. -/
theorem metricCore_annulusProj : metricCore annulusProj = {q | q.2 = 0} :=
  sInter_convex_annulusProj

/-- Value: the boundary geodesics of the annulus are the parametrisations of the core circle in
the two directions. -/
theorem coreBoundaryGeodesics_annulusProj :
    coreBoundaryGeodesics annulusProj = Set.range coreUp ∪ Set.range coreDown := by
  rw [coreBoundaryGeodesics, metricCore_annulusProj, lines_over_core_circle]

/-- Value: the core circle is a boundary geodesic of the core. -/
theorem coreUp_mem_coreBoundaryGeodesics : coreUp 0 ∈ coreBoundaryGeodesics annulusProj :=
  coreBoundaryGeodesics_annulusProj ▸ Or.inl (Set.mem_range_self 0)

/-- The annulus with its closed geodesic oriented in the positive direction. -/
def upMetric : EnhancedMetric (Circle × ℝ) where
  proj := annulusProj
  isUniformization := ⟨_, isUniformization_annulusProj⟩
  orientation := Set.range coreUp
  subset_boundary := coreBoundaryGeodesics_annulusProj ▸ Set.subset_union_left
  shift_mem := by
    rintro _ ⟨a, rfl⟩ s
    exact ⟨s + a, funext fun t => by simp [coreUp, add_assoc]⟩
  mem_iff_reverse_not_mem := by
    intro γ hγ
    rw [coreBoundaryGeodesics_annulusProj] at hγ
    rcases hγ with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact iff_of_true (Set.mem_range_self a) fun ⟨b, hb⟩ => coreUp_ne_coreDown b a hb
    · refine iff_of_false (fun ⟨b, hb⟩ => coreUp_ne_coreDown b a hb) (not_not.2 ⟨a, ?_⟩)
      exact funext fun t => Prod.ext (congrArg Circle.exp (by ring)) rfl

/-- The annulus with its closed geodesic oriented in the negative direction. -/
def downMetric : EnhancedMetric (Circle × ℝ) where
  proj := annulusProj
  isUniformization := ⟨_, isUniformization_annulusProj⟩
  orientation := Set.range coreDown
  subset_boundary := coreBoundaryGeodesics_annulusProj ▸ Set.subset_union_right
  shift_mem := by
    rintro _ ⟨a, rfl⟩ s
    exact ⟨a - s, funext fun t => Prod.ext (congrArg Circle.exp (by ring)) rfl⟩
  mem_iff_reverse_not_mem := by
    intro γ hγ
    rw [coreBoundaryGeodesics_annulusProj] at hγ
    rcases hγ with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine iff_of_false (fun ⟨b, hb⟩ => coreUp_ne_coreDown a b hb.symm) (not_not.2 ⟨a, ?_⟩)
      exact funext fun t => Prod.ext (congrArg Circle.exp (by ring)) rfl
    · exact iff_of_true (Set.mem_range_self a) fun ⟨b, hb⟩ =>
        coreUp_ne_coreDown a b ((show coreUp a = fun t => coreDown a (-t) from
          funext fun t => Prod.ext (congrArg Circle.exp (by ring)) rfl).trans hb.symm)

/-- Value: a boundary geodesic is not oriented in both directions. -/
theorem down_not_mem (m : EnhancedMetric (Circle × ℝ)) (hm : m.proj = annulusProj)
    (h : coreUp 0 ∈ m.orientation) : (fun t => coreUp 0 (-t)) ∉ m.orientation :=
  (m.mem_iff_reverse_not_mem _ (hm ▸ coreBoundaryGeodesics_annulusProj ▸
    Or.inl (Set.mem_range_self 0))).1 h

/-- Value: the metric of the annulus has exactly two enhancements. -/
theorem orientation_eq (m : EnhancedMetric (Circle × ℝ)) (hm : m.proj = annulusProj) :
    m.orientation = Set.range coreUp ∨ m.orientation = Set.range coreDown := by
  have hsub : m.orientation ⊆ Set.range coreUp ∪ Set.range coreDown :=
    coreBoundaryGeodesics_annulusProj ▸ hm ▸ m.subset_boundary
  have hup : ∀ a, coreUp a ∈ coreBoundaryGeodesics m.proj := fun a =>
    hm ▸ coreBoundaryGeodesics_annulusProj ▸ Or.inl (Set.mem_range_self a)
  have hrev : ∀ a, (fun t => coreUp a (-t)) = coreDown a := fun a => rfl
  have hiff : ∀ a, coreUp a ∈ m.orientation ↔ coreDown a ∉ m.orientation := fun a =>
    hrev a ▸ m.mem_iff_reverse_not_mem _ (hup a)
  have hshift : ∀ a b, coreUp a ∈ m.orientation → coreUp b ∈ m.orientation := fun a b h => by
    have e : (fun t => coreUp a (t + (b - a))) = coreUp b :=
      funext fun t => Prod.ext (congrArg Circle.exp (by ring)) rfl
    exact e ▸ m.shift_mem _ h (b - a)
  by_cases h : coreUp 0 ∈ m.orientation
  · refine Or.inl (Set.Subset.antisymm (fun γ hγ => ?_) ?_)
    · rcases hsub hγ with h' | ⟨a, rfl⟩
      · exact h'
      · exact absurd hγ ((hiff a).1 (hshift 0 a h))
    · rintro _ ⟨a, rfl⟩
      exact hshift 0 a h
  · refine Or.inr (Set.Subset.antisymm (fun γ hγ => ?_) ?_)
    · rcases hsub hγ with ⟨a, rfl⟩ | h'
      · exact absurd (hshift a 0 hγ) h
      · exact h'
    · rintro _ ⟨a, rfl⟩
      exact not_not.1 fun h' => h (hshift a 0 ((hiff a).2 h'))

/-- Failure: orienting no geodesic is not an enhancement of this metric. -/
theorem orientation_ne_empty (m : EnhancedMetric (Circle × ℝ)) (hm : m.proj = annulusProj) :
    m.orientation ≠ ∅ := by
  rcases orientation_eq m hm with h | h <;> rw [h] <;> exact (Set.range_nonempty _).ne_empty

/-- Value: no isotopy turns the core circle round. -/
theorem not_isIsotopic_up_down (m m' : EnhancedMetric (Circle × ℝ))
    (ho : m.orientation = Set.range coreUp) (ho' : m'.orientation = Set.range coreDown) :
    ¬ m.IsIsotopic m' := by
  rintro ⟨h, g, ⟨F⟩, -, him⟩
  obtain ⟨a, ha⟩ : h ∘ coreUp 0 ∈ Set.range coreDown :=
    ho' ▸ him ▸ ⟨_, ho ▸ Set.mem_range_self 0, rfl⟩
  refine false_of_isotopy_reversing F.toHomotopy.toContinuousMap a (fun t => ?_)
    (fun q => F.apply_one q)
  have e := congrFun ha t
  change (F (0, (Circle.exp t, 0))).1 = _
  rw [F.apply_zero]
  simp only [coreUp, coreDown, Function.comp_apply, add_zero] at e
  simp [← e]

/-- Value: the two enhancements of one metric are two points of the space. -/
theorem mk_upMetric_ne_mk_downMetric :
    (Quot.mk _ upMetric : EnhancedTeichmullerSpace (Circle × ℝ)) ≠ Quot.mk _ downMetric :=
  fun h => not_isIsotopic_up_down _ _ rfl rfl (mk_eq_mk_iff.1 h)

/-- The same, stated for all enhanced metrics of the annulus. -/
theorem exists_two_points : ∃ m m' : EnhancedMetric (Circle × ℝ), m.proj = m'.proj ∧
    (Quot.mk _ m : EnhancedTeichmullerSpace (Circle × ℝ)) ≠ Quot.mk _ m' :=
  ⟨upMetric, downMetric, rfl, mk_upMetric_ne_mk_downMetric⟩

/-- Property: the classes remember the direction, whatever homeomorphism relates the metrics. -/
theorem mk_ne_of_up_of_down (m m' : EnhancedMetric (Circle × ℝ)) (hm : m.proj = annulusProj)
    (hm' : m'.proj = annulusProj) (h : coreUp 0 ∈ m.orientation)
    (h' : coreDown 0 ∈ m'.orientation) :
    (Quot.mk _ m : EnhancedTeichmullerSpace (Circle × ℝ)) ≠ Quot.mk _ m' := by
  have ho : m.orientation = Set.range coreUp := (orientation_eq m hm).resolve_right fun e => by
    obtain ⟨b, hb⟩ := e ▸ h
    exact coreUp_ne_coreDown 0 b hb.symm
  have ho' : m'.orientation = Set.range coreDown := (orientation_eq m' hm').resolve_left fun e => by
    obtain ⟨b, hb⟩ := e ▸ h'
    exact coreUp_ne_coreDown b 0 hb
  exact fun e => not_isIsotopic_up_down m m' ho ho' (mk_eq_mk_iff.1 e)

/-- Property: an isotopy applied to an enhanced metric of the annulus keeps the point. -/
theorem exists_moved_mk_eq_annulus :
    ∀ (m : EnhancedMetric (Circle × ℝ)) (h : Circle × ℝ ≃ₜ Circle × ℝ),
      h.IsotopicB (Homeomorph.refl (Circle × ℝ)) →
      ∃ m' : EnhancedMetric (Circle × ℝ), m'.proj = h ∘ m.proj ∧
        (Quot.mk _ m : EnhancedTeichmullerSpace (Circle × ℝ)) = Quot.mk _ m' :=
  exists_moved_mk_eq

/-! ### The topology -/

/-- The lengths of closed geodesics are moved along an isotopy. -/
theorem closedLengths_image {h : S ≃ₜ S} (hh : h.IsotopicB (Homeomorph.refl S))
    (o : Set (ℝ → S)) (ℓ : C(Circle, S)) :
    closedLengths ((fun γ : ℝ → S => h ∘ γ) '' o) ℓ = closedLengths o ℓ := by
  have hmap : ∀ {g : S ≃ₜ S}, g.IsotopicB (Homeomorph.refl S) → ∀ c : C(Circle, S),
      c.Homotopic ℓ → ((g : C(S, S)).comp c).Homotopic ℓ := by
    intro g hg c hc
    obtain ⟨F⟩ := hg
    exact (ContinuousMap.Homotopic.comp ⟨F.toHomotopy⟩ (.refl c)).trans
      (by simpa using hc)
  ext L
  constructor
  · rintro ⟨hL, _, ⟨γ, hγ, rfl⟩, c, hc, hcℓ⟩
    exact ⟨hL, γ, hγ, (h.symm : C(S, S)).comp c, fun t => by simp [hc],
      hmap (isotopicB_symm hh) c hcℓ⟩
  · rintro ⟨hL, γ, hγ, c, hc, hcℓ⟩
    exact ⟨hL, _, ⟨γ, hγ, rfl⟩, (h : C(S, S)).comp c, fun t => by simp [hc], hmap hh c hcℓ⟩

/-- Property: isotopic enhanced metrics have the same signed lengths. -/
theorem signedLength_eq_of_isIsotopic {m m' : EnhancedMetric S} (h : m.IsIsotopic m') :
    m.signedLength = m'.signedLength := by
  obtain ⟨f, g, hf, -, ho⟩ := h
  funext ℓ
  have e : (fun γ : ℝ → S => f ∘ γ) '' ((fun (γ : ℝ → S) t => γ (-t)) '' m.orientation) =
      (fun (γ : ℝ → S) t => γ (-t)) '' m'.orientation := by
    rw [← ho, Set.image_image, Set.image_image]
    rfl
  rw [EnhancedMetric.signedLength, EnhancedMetric.signedLength, ← ho, ← closedLengths_image hf,
    ← closedLengths_image hf ((fun (γ : ℝ → S) t => γ (-t)) '' m.orientation) ℓ, e, ho]

/-- Property: reversing all orientations changes the signs of all signed lengths. -/
theorem signedLength_reverse {m m' : EnhancedMetric S}
    (h : m'.orientation = (fun (γ : ℝ → S) t => γ (-t)) '' m.orientation) :
    m'.signedLength = -m.signedLength := by
  funext ℓ
  rw [Pi.neg_apply, EnhancedMetric.signedLength, EnhancedMetric.signedLength, h, Set.image_image]
  simp [neg_neg]

/-- Property: forgetting the orientations is continuous. -/
theorem continuous_projMap : Continuous (EnhancedMetric.projMap (S := S)) :=
  continuous_fst.comp
    (continuous_induced_dom (f := fun m : EnhancedMetric S => (m.projMap, m.signedLength)))

/-- The signed length of a loop on the space. -/
def signedLengthMap (ℓ : C(Circle, S)) : EnhancedTeichmullerSpace S → ℝ :=
  Quot.lift (fun m => m.signedLength ℓ) fun _ _ h =>
    congrFun (signedLength_eq_of_isIsotopic h) ℓ

/-- Property: the signed length of each loop is continuous on the space. -/
theorem continuous_signedLengthMap (ℓ : C(Circle, S)) : Continuous (signedLengthMap ℓ) :=
  continuous_coinduced_dom.2
    (((continuous_apply ℓ).comp continuous_snd).comp
      (continuous_induced_dom (f := fun m : EnhancedMetric S => (m.projMap, m.signedLength))))

/-- Two loops of the circle that are homotopic lift with the same gain over one period. -/
theorem lift_gain_eq {L : ℝ} {f₀ f₁ : C(ℝ, ℝ)} (G : C(unitInterval × ℝ, Circle))
    (hper : ∀ s t, G (s, t + L) = G (s, t)) (h₀ : ∀ t, G (0, t) = Circle.exp (f₀ t))
    (h₁ : ∀ t, G (1, t) = Circle.exp (f₁ t)) : f₀ L - f₀ 0 = f₁ L - f₁ 0 := by
  set K := Circle.isCoveringMap_exp.liftHomotopy G f₀ h₀
  have hK : ∀ q, Circle.exp (K q) = G q := fun q =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G f₀ h₀) q
  have hconst : ∀ {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (F : X → ℝ),
      Continuous F → (∀ x, ∃ k : ℤ, F x = k * (2 * Real.pi)) → ∀ x y, F x = F y := by
    intro X _ _ F hF hk x y
    choose k hk using hk
    have hkc : Continuous k := by
      refine Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_
      refine (hF.div_const (2 * Real.pi)).congr fun x => ?_
      rw [hk x, mul_div_cancel_right₀ _ (by positivity)]
      rfl
    rw [hk x, hk y, PreconnectedSpace.constant ‹_› hkc (x := x) (y := y)]
  have hshift := hconst (fun s : unitInterval => K (s, L) - K (s, 0)) (by fun_prop) (fun s => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp (K (s, L)) = Circle.exp (K (s, 0)) by
      rw [hK, hK, ← hper s 0, zero_add])
    exact ⟨k, by rw [hk]; ring⟩) 0 1
  have hend := hconst (fun t : ℝ => K (1, t) - f₁ t) (by fun_prop) (fun t => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp (K (1, t)) = Circle.exp (f₁ t) by
      rw [hK, h₁])
    exact ⟨k, by rw [hk]; ring⟩) L 0
  have h0 : ∀ t, K (0, t) = f₀ t := Circle.isCoveringMap_exp.liftHomotopy_zero G f₀ h₀
  simp only [h0] at hshift
  linarith

/-- The core loop of the annulus. -/
def coreLoop : C(Circle, Circle × ℝ) := ⟨fun z => (z, 0), by fun_prop⟩

/-- A closed line over the core circle in the class of the core loop runs through it once. -/
theorem eq_of_homotopic_coreLoop {L ε a : ℝ} (hL : 0 < L) {c : C(Circle, Circle × ℝ)}
    (hc : ∀ t, c (Circle.exp (2 * Real.pi * t / L)) = (Circle.exp (ε * t + a), 0))
    (hh : c.Homotopic coreLoop) : ε * L = 2 * Real.pi := by
  obtain ⟨F⟩ := hh
  let G : C(unitInterval × ℝ, Circle) :=
    ⟨fun q => (F (q.1, Circle.exp (2 * Real.pi * q.2 / L))).1, by fun_prop⟩
  have key := lift_gain_eq (L := L) (f₀ := ⟨fun t => ε * t + a, by fun_prop⟩)
    (f₁ := ⟨fun t => 2 * Real.pi * t / L, by fun_prop⟩) G
    (fun s t => by
      show (F (s, Circle.exp (2 * Real.pi * (t + L) / L))).1 =
        (F (s, Circle.exp (2 * Real.pi * t / L))).1
      rw [show 2 * Real.pi * (t + L) / L = 2 * Real.pi * t / L + 2 * Real.pi by field_simp,
        Circle.exp_add, Circle.exp_two_pi, mul_one])
    (fun t => by simp [G, hc])
    (fun t => by
      show (F (1, Circle.exp (2 * Real.pi * t / L))).1 = _
      rw [F.apply_one]
      rfl)
  simp only [ContinuousMap.coe_mk, mul_zero, zero_div, sub_zero] at key
  rw [mul_div_assoc, div_self hL.ne', mul_one] at key
  linarith

/-- The loop `coreLoop` has only the length `2π` in the positive direction. -/
theorem closedLengths_coreUp : closedLengths (Set.range coreUp) coreLoop = {2 * Real.pi} := by
  ext L
  constructor
  · rintro ⟨hL, _, ⟨a, rfl⟩, c, hc, hh⟩
    simpa using eq_of_homotopic_coreLoop (ε := 1) (a := a) hL
      (fun t => (hc t).trans (by simp [coreUp])) hh
  · intro h
    obtain rfl : L = 2 * Real.pi := h
    refine ⟨by positivity, coreUp 0, Set.mem_range_self 0, coreLoop, fun t => ?_, .refl _⟩
    rw [show 2 * Real.pi * t / (2 * Real.pi) = t by field_simp]
    simp [coreLoop, coreUp]

/-- The loop `coreLoop` has no length in the negative direction. -/
theorem closedLengths_coreDown : closedLengths (Set.range coreDown) coreLoop = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun L ⟨hL, γ, ⟨a, ha⟩, c, hc, hh⟩ => ?_
  subst ha
  have h := eq_of_homotopic_coreLoop (ε := -1) (a := a) hL
    (fun t => (hc t).trans (by simp [coreDown])) hh
  linarith [Real.pi_pos]

/-- Value: the core circle is a closed geodesic of length `2π` in the class of the core loop. -/
theorem two_pi_mem_closedLengths : ∀ c : C(Circle, Circle × ℝ), (∀ z, c z = (z, 0)) →
    2 * Real.pi ∈ closedLengths (Set.range coreUp) c := by
  intro c hc
  rw [show c = coreLoop from ContinuousMap.ext hc, closedLengths_coreUp]
  rfl

/-- Value: the signed length of the core loop is `2π` when it is oriented positively and `-2π`
when negatively. -/
theorem signedLength_annulus : upMetric.signedLength coreLoop = 2 * Real.pi ∧
    downMetric.signedLength coreLoop = -(2 * Real.pi) := by
  have e₁ : (fun (γ : ℝ → Circle × ℝ) t => γ (-t)) '' Set.range coreUp = Set.range coreDown :=
    (Set.range_comp _ _).symm
  have e₂ : (fun (γ : ℝ → Circle × ℝ) t => γ (-t)) '' Set.range coreDown = Set.range coreUp := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun a => funext fun t =>
      Prod.ext (congrArg Circle.exp (by simp [neg_neg])) rfl)
  constructor
  · rw [EnhancedMetric.signedLength, show upMetric.orientation = Set.range coreUp from rfl, e₁,
      closedLengths_coreUp, closedLengths_coreDown, csSup_singleton, Real.sSup_empty, sub_zero]
  · rw [EnhancedMetric.signedLength, show downMetric.orientation = Set.range coreDown from rfl,
      e₂, closedLengths_coreUp, closedLengths_coreDown, csSup_singleton, Real.sSup_empty, zero_sub]

/-- Value: the topology keeps the two orientations of a geodesic of positive length apart: the
two enhancements of one metric of the annulus have disjoint neighbourhoods, and the projection
forgetting the orientations does not tell them apart. -/
theorem exists_separated_enhancements : ∃ m m' : EnhancedMetric (Circle × ℝ), m.proj = m'.proj ∧
    ∃ U : Set (EnhancedTeichmullerSpace (Circle × ℝ)), IsOpen U ∧
      Quot.mk _ m ∈ U ∧ Quot.mk _ m' ∉ U := by
  refine ⟨upMetric, downMetric, rfl, signedLengthMap coreLoop ⁻¹' Set.Ioi 0,
    isOpen_Ioi.preimage (continuous_signedLengthMap coreLoop), ?_, ?_⟩
  · show 0 < upMetric.signedLength coreLoop
    rw [signedLength_annulus.1]
    positivity
  · show ¬ 0 < downMetric.signedLength coreLoop
    rw [signedLength_annulus.2]
    linarith [Real.pi_pos]

/-- The translation of the annulus along its axis. -/
def axisShift (t : ℝ) : Circle × ℝ ≃ₜ Circle × ℝ :=
  (Homeomorph.refl Circle).prodCongr (Homeomorph.addRight t)

/-- A translation along the axis is isotopic to the identity. -/
theorem isotopicB_axisShift (t : ℝ) :
    (axisShift t).IsotopicB (Homeomorph.refl (Circle × ℝ)) :=
  ⟨{ toFun := fun q => (q.2.1, q.2.2 + t * (1 - (q.1 : ℝ)))
     continuous_toFun := by fun_prop
     map_zero_left := fun x => by
       show (x.1, x.2 + t * (1 - ((0 : unitInterval) : ℝ))) = (x.1, x.2 + t)
       simp
     map_one_left := fun x => by
       show (x.1, x.2 + t * (1 - ((1 : unitInterval) : ℝ))) = x
       simp
     prop' := fun s => (axisShift (t * (1 - (s : ℝ)))).isHomeomorph }⟩

/-- Property: an enhanced metric of the annulus that is moved along the axis depends continuously
on the amount of the motion. -/
theorem continuous_pushforward_axisShift (m : EnhancedMetric (Circle × ℝ)) :
    Continuous fun t : ℝ => pushforward (axisShift t) m := by
  have hs : ∀ t, (pushforward (axisShift t) m).signedLength = m.signedLength := fun t =>
    (signedLength_eq_of_isIsotopic
      ⟨axisShift t, IsometryEquiv.refl ℍ, isotopicB_axisShift t, rfl, rfl⟩).symm
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun q : ℝ × ℍ => ((m.proj q.2).1, (m.proj q.2).2 + q.1)
    have hp : Continuous m.proj := m.projMap.continuous
    fun_prop
  · exact continuous_const.congr fun t => (hs t).symm

/-- Property: the topology is not discrete, as metrics can be moved continuously. -/
theorem not_isOpen_singleton_metric : ∀ m : EnhancedMetric (Circle × ℝ),
    m.proj = annulusProj → ¬ IsOpen ({m} : Set (EnhancedMetric (Circle × ℝ))) := by
  intro m _ h
  have h0 : pushforward (axisShift 0) m = m := by
    obtain ⟨p, _, o, _, _, _⟩ := m
    have hid : ⇑(axisShift 0) = id := funext fun q => Prod.ext rfl (add_zero q.2)
    simp [pushforward, hid]
  have e : (fun t : ℝ => pushforward (axisShift t) m) ⁻¹' {m} = {0} := by
    ext t
    refine ⟨fun ht => ?_, fun ht => by rw [Set.mem_singleton_iff.1 ht]; exact h0⟩
    have := congrArg (fun q : EnhancedMetric (Circle × ℝ) => (q.proj UpperHalfPlane.I).2) ht
    simpa [pushforward, axisShift] using this
  exact not_isOpen_singleton 0 (e ▸ h.preimage (continuous_pushforward_axisShift m))

/-- Value: with no boundary geodesic all signed lengths are zero. -/
theorem signedLength_sphereMetric (ℓ : C(Circle, IdealRealization sphereSide)) :
    sphereMetric.signedLength ℓ = 0 := by
  simp [EnhancedMetric.signedLength, closedLengths, sphereMetric]

/-! ### A geodesic that shrinks to a cusp -/

/-- The reversal of a boundary geodesic is one. -/
theorem reverse_mem_coreBoundaryGeodesics {p : ℍ → S} {γ : ℝ → S}
    (h : γ ∈ coreBoundaryGeodesics p) : (fun t => γ (-t)) ∈ coreBoundaryGeodesics p := by
  obtain ⟨c, hc, rfl, hr⟩ := h
  exact ⟨fun t => c (-t), hc.comp (IsometryEquiv.neg ℝ).isometry, rfl,
    Set.range_subset_iff.2 fun t => hr (Set.mem_range_self _)⟩

/-- The same metric with all orientations reversed. -/
def reverse (m : EnhancedMetric S) : EnhancedMetric S where
  proj := m.proj
  isUniformization := m.isUniformization
  orientation := (fun (γ : ℝ → S) t => γ (-t)) '' m.orientation
  subset_boundary := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact reverse_mem_coreBoundaryGeodesics (m.subset_boundary hγ)
  shift_mem := by
    rintro _ ⟨γ, hγ, rfl⟩ s
    exact ⟨_, m.shift_mem γ hγ (-s), funext fun t => congrArg γ (by ring)⟩
  mem_iff_reverse_not_mem := by
    intro γ hγ
    have hinv : Function.Involutive fun (δ : ℝ → S) t => δ (-t) :=
      fun δ => funext fun t => by simp
    rw [Set.mem_image_iff_of_inverse hinv.leftInverse hinv.rightInverse,
      Set.mem_image_iff_of_inverse hinv.leftInverse hinv.rightInverse,
      m.mem_iff_reverse_not_mem _ (reverse_mem_coreBoundaryGeodesics hγ)]

open AnnulusDegeneration

/-- The convex core of the `n`-th annulus is its core circle. -/
theorem metricCore_funnelProj (n : ℕ) : metricCore (funnelProj n) = {q | q.2 = height n} :=
  (metricCore_comp_isometryEquiv (IsometryEquiv.constSMul (moveTo n)) (annulus n)).trans
    (sInter_convex_annulus n)

/-- The boundary geodesics of the `n`-th annulus. -/
theorem coreBoundaryGeodesics_funnelProj (n : ℕ) : coreBoundaryGeodesics (funnelProj n) =
    Set.range (up n) ∪ Set.range fun a t => up n a (-t) := by
  rw [← lines_over_core, coreBoundaryGeodesics, metricCore_funnelProj]
  ext γ
  constructor
  · rintro ⟨c, hc, rfl, hr⟩
    exact ⟨fun t => moveTo n • c t, (isometry_smul ℍ (moveTo n)).comp hc, rfl, hr⟩
  · rintro ⟨c, hc, rfl, hr⟩
    exact ⟨fun t => (moveTo n)⁻¹ • c t, (isometry_smul ℍ (moveTo n)⁻¹).comp hc,
      funext fun t => by simp [funnelProj], hr⟩

/-- The `n`-th annulus with its closed geodesic oriented in the positive direction. -/
def funnelMetric (n : ℕ) : EnhancedMetric (Circle × ℝ) where
  proj := funnelProj n
  isUniformization := isUniformization_funnelProj n
  orientation := Set.range (up n)
  subset_boundary := coreBoundaryGeodesics_funnelProj n ▸ Set.subset_union_left
  shift_mem := by
    rintro _ ⟨a, rfl⟩ s
    exact ⟨s + a, funext fun t => by simp [up, add_assoc]⟩
  mem_iff_reverse_not_mem := by
    intro γ hγ
    rw [coreBoundaryGeodesics_funnelProj] at hγ
    rcases hγ with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact iff_of_true (Set.mem_range_self a) fun ⟨b, hb⟩ => up_ne_reverse n b a hb
    · exact iff_of_false (fun ⟨b, hb⟩ => up_ne_reverse n b a hb)
        (not_not.2 ⟨a, funext fun t => by simp⟩)

/-- The annulus with a cusp, which has no boundary geodesic. -/
theorem coreBoundaryGeodesics_cuspProj : coreBoundaryGeodesics cuspProj = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro γ ⟨c, -, -, hr⟩
  rw [show metricCore cuspProj = ∅ from sInter_convex_cuspProj, frontier_empty] at hr
  exact hr (Set.mem_range_self 0)

/-- The annulus with a cusp and the empty enhancement. -/
def cuspMetric : EnhancedMetric (Circle × ℝ) where
  proj := cuspProj
  isUniformization := ⟨_, isUniformization_cuspProj⟩
  orientation := ∅
  subset_boundary := Set.empty_subset _
  shift_mem := fun _ h => h.elim
  mem_iff_reverse_not_mem := fun _ hγ => absurd hγ (coreBoundaryGeodesics_cuspProj ▸ not_false)

/-- A lift of the first coordinate of a loop of the annulus. -/
theorem exists_lift (ℓ : C(Circle, Circle × ℝ)) :
    ∃ f : C(ℝ, ℝ), ∀ s, Circle.exp (f s) = (ℓ (Circle.exp s)).1 := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (ℓ (Circle.exp 0)).1
  let G : C(unitInterval × ℝ, Circle) := ⟨fun q => (ℓ (Circle.exp (q.1 * q.2))).1, by fun_prop⟩
  let K := Circle.isCoveringMap_exp.liftHomotopy G ⟨fun _ => e₀, continuous_const⟩
    fun s => by simp [G, he₀]
  refine ⟨⟨fun s => K (1, s), by fun_prop⟩, fun s => ?_⟩
  simpa [G] using congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G _ _) ((1 : unitInterval), s)

/-- The closed lines of the `n`-th core circle in the class of one loop all have the same length,
which tends to zero with `n`. -/
theorem closedLengths_funnel_le (ℓ : C(Circle, Circle × ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ o ⊆ coreBoundaryGeodesics (funnelProj n),
      ∀ L ∈ closedLengths o ℓ, L ≤ B / (n + 1) := by
  obtain ⟨f, hf⟩ := exists_lift ℓ
  refine ⟨|f (2 * Real.pi) - f 0|, abs_nonneg _, fun n o ho L ⟨hL, γ, hγ, c, hc, ⟨F⟩⟩ => ?_⟩
  obtain ⟨ε, a, hε, hγe⟩ : ∃ ε a : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ t, (γ t).1 = Circle.exp ((n + 1) * (ε * t + a)) := by
    have h := ho hγ
    rw [coreBoundaryGeodesics_funnelProj] at h
    rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨1, a, Or.inl rfl, fun t => by simp [up]⟩
    · exact ⟨-1, a, Or.inr rfl, fun t => by simp [up]⟩
  let G : C(unitInterval × ℝ, Circle) :=
    ⟨fun q => (F (q.1, Circle.exp (2 * Real.pi * q.2 / L))).1, by fun_prop⟩
  have key := lift_gain_eq (L := L) (f₀ := ⟨fun t => (n + 1) * (ε * t + a), by fun_prop⟩)
    (f₁ := f.comp ⟨fun t => 2 * Real.pi * t / L, by fun_prop⟩) G
    (fun s t => by
      show (F (s, Circle.exp (2 * Real.pi * (t + L) / L))).1 =
        (F (s, Circle.exp (2 * Real.pi * t / L))).1
      rw [show 2 * Real.pi * (t + L) / L = 2 * Real.pi * t / L + 2 * Real.pi by field_simp,
        Circle.exp_add, Circle.exp_two_pi, mul_one])
    (fun t => by simp [G, hc, hγe])
    (fun t => by
      show (F (1, Circle.exp (2 * Real.pi * t / L))).1 = _
      rw [F.apply_one]
      exact (hf _).symm)
  simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, mul_zero, zero_div, zero_add] at key
  rw [mul_div_assoc, div_self hL.ne', mul_one] at key
  rw [le_div_iff₀ (by positivity), ← key]
  rcases hε with rfl | rfl
  · exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inr (by linarith))

/-- The signed lengths of the `n`-th annulus tend to zero. -/
theorem tendsto_signedLength_funnel (ℓ : C(Circle, Circle × ℝ)) :
    Filter.Tendsto (fun n => (funnelMetric n).signedLength ℓ) Filter.atTop (𝓝 0) := by
  obtain ⟨B, hB, hle⟩ := closedLengths_funnel_le ℓ
  refine squeeze_zero_norm (fun n => ?_)
    ((tendsto_const_nhds (x := B)).div_atTop
      (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
  have hbound : ∀ o ⊆ coreBoundaryGeodesics (funnelProj n),
      sSup (closedLengths o ℓ) ∈ Set.Icc 0 (B / (n + 1)) := fun o ho =>
    ⟨Real.sSup_nonneg fun L hL => hL.1.le, Real.sSup_le (hle n o ho) (by positivity)⟩
  obtain ⟨hu, hu'⟩ := hbound _ (funnelMetric n).subset_boundary
  obtain ⟨hd, hd'⟩ := hbound _ (reverse (funnelMetric n)).subset_boundary
  rw [Real.norm_eq_abs, abs_le, EnhancedMetric.signedLength]
  change _ ≤ _ - sSup (closedLengths (reverse (funnelMetric n)).orientation ℓ) ∧
    _ - sSup (closedLengths (reverse (funnelMetric n)).orientation ℓ) ≤ _
  constructor <;> linarith

/-- The core loop is positive for the positive orientation of every annulus. -/
theorem signedLength_funnel_pos (n : ℕ) : 0 < (funnelMetric n).signedLength coreLoop := by
  let c : C(Circle, Circle × ℝ) := ⟨fun z => (z, height n), by fun_prop⟩
  have hcl : c.Homotopic coreLoop := ⟨{
    toFun := fun q => (q.2, (1 - (q.1 : ℝ)) * height n)
    continuous_toFun := by fun_prop
    map_zero_left := fun z => by
      show (z, (1 - ((0 : unitInterval) : ℝ)) * height n) = (z, height n)
      simp
    map_one_left := fun z => by
      show (z, (1 - ((1 : unitInterval) : ℝ)) * height n) = (z, 0)
      simp }⟩
  have hmem : 2 * Real.pi / (n + 1) ∈ closedLengths (Set.range (up n)) coreLoop := by
    refine ⟨by positivity, up n 0, Set.mem_range_self 0, c, fun t => ?_, hcl⟩
    simp only [c, up, ContinuousMap.coe_mk, add_zero]
    congr 2
    field_simp
  have hdown : closedLengths (reverse (funnelMetric n)).orientation coreLoop = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun L ⟨hL, γ, hγ, d, hd, hh⟩ => ?_
    obtain ⟨δ, ⟨a, rfl⟩, rfl⟩ := hγ
    let d' : C(Circle, Circle × ℝ) := ⟨fun z => ((d z).1, 0), by fun_prop⟩
    have hd' : d'.Homotopic d := ⟨{
      toFun := fun q => ((d q.2).1, (q.1 : ℝ) * (d q.2).2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by
        show ((d z).1, ((0 : unitInterval) : ℝ) * (d z).2) = ((d z).1, 0)
        simp
      map_one_left := fun z => by
        show ((d z).1, ((1 : unitInterval) : ℝ) * (d z).2) = d z
        simp }⟩
    have h := eq_of_homotopic_coreLoop (c := d') (ε := -((n : ℝ) + 1)) (a := (n + 1) * a) hL
      (fun t => Prod.ext (show (d (Circle.exp (2 * Real.pi * t / L))).1 = _ by
        rw [hd t]
        exact congrArg Circle.exp (by ring)) rfl) (hd'.trans hh)
    nlinarith [Real.pi_pos, mul_pos hL (show (0 : ℝ) < n + 1 by positivity)]
  obtain ⟨B, -, hle⟩ := closedLengths_funnel_le coreLoop
  rw [EnhancedMetric.signedLength]
  change 0 < _ - sSup (closedLengths (reverse (funnelMetric n)).orientation coreLoop)
  rw [hdown, Real.sSup_empty, sub_zero]
  exact lt_of_lt_of_le (by positivity)
    (le_csSup ⟨B / (n + 1), hle n _ (funnelMetric n).subset_boundary⟩ hmem)

/-- The `n`-th annulus tends to the annulus with a cusp, with either orientation. -/
theorem tendsto_funnelMetric :
    Filter.Tendsto funnelMetric Filter.atTop (𝓝 cuspMetric) ∧
      Filter.Tendsto (fun n => reverse (funnelMetric n)) Filter.atTop (𝓝 cuspMetric) := by
  let Φ : ℝ → C(ℍ, Circle × ℝ) :=
    fun ε => ⟨fun z => family (ε, z), continuous_family.comp (by fun_prop)⟩
  have hΦ : Continuous Φ := ContinuousMap.continuous_of_continuous_uncurry _ continuous_family
  have hproj : Filter.Tendsto (fun n => (funnelMetric n).projMap) Filter.atTop
      (𝓝 cuspMetric.projMap) := by
    rw [show cuspMetric.projMap = Φ 0 from ContinuousMap.ext fun z => (family_zero z).symm,
      show (fun n => (funnelMetric n).projMap) = Φ ∘ step from
        funext fun n => ContinuousMap.ext fun z => (family_step n z).symm]
    exact (hΦ.tendsto 0).comp tendsto_step
  have h0 : cuspMetric.signedLength = 0 := funext fun ℓ => by
    simp [EnhancedMetric.signedLength, closedLengths, cuspMetric]
  have hlim : ∀ m : ℕ → EnhancedMetric (Circle × ℝ), (∀ n, (m n).proj = funnelProj n) →
      (∀ ℓ, Filter.Tendsto (fun n => (m n).signedLength ℓ) Filter.atTop (𝓝 0)) →
      Filter.Tendsto m Filter.atTop (𝓝 cuspMetric) := by
    intro m hm hl
    rw [nhds_induced, Filter.tendsto_comap_iff]
    refine Filter.Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.2 fun ℓ => by rw [h0]; exact hl ℓ)
    exact hproj.congr fun n => ContinuousMap.ext fun z => (congrFun (hm n) z).symm
  refine ⟨hlim _ (fun n => rfl) tendsto_signedLength_funnel, hlim _ (fun n => rfl) fun ℓ => ?_⟩
  simpa [show ∀ n, (reverse (funnelMetric n)).signedLength = -(funnelMetric n).signedLength
    from fun n => signedLength_reverse rfl] using (tendsto_signedLength_funnel ℓ).neg

/-- Value: forgetting the orientations branches where a closed geodesic shrinks to a cusp: two
sequences of enhancements of the same metrics, of opposite signed lengths, have one limit. -/
theorem exists_cusp_limit : ∃ (m m' : ℕ → EnhancedMetric (Circle × ℝ))
    (m₀ : EnhancedMetric (Circle × ℝ)) (ℓ : C(Circle, Circle × ℝ)),
    (∀ n, (m n).proj = (m' n).proj ∧ 0 < (m n).signedLength ℓ ∧ (m' n).signedLength ℓ < 0) ∧
      Filter.Tendsto m Filter.atTop (𝓝 m₀) ∧ Filter.Tendsto m' Filter.atTop (𝓝 m₀) := by
  refine ⟨funnelMetric, fun n => reverse (funnelMetric n), cuspMetric, coreLoop,
    fun n => ⟨rfl, signedLength_funnel_pos n, ?_⟩, tendsto_funnelMetric⟩
  rw [signedLength_reverse (m := funnelMetric n) rfl, Pi.neg_apply, Left.neg_neg_iff]
  exact signedLength_funnel_pos n

/-- Value: the two enhancements are two points of the space, and both tend to one point. -/
theorem exists_cusp_limit_classes :
    ∃ (x y : ℕ → EnhancedTeichmullerSpace (Circle × ℝ))
      (z : EnhancedTeichmullerSpace (Circle × ℝ)), (∀ n, x n ≠ y n) ∧
      Filter.Tendsto x Filter.atTop (𝓝 z) ∧ Filter.Tendsto y Filter.atTop (𝓝 z) := by
  obtain ⟨m, m', m₀, ℓ, hne, hm, hm'⟩ := exists_cusp_limit
  refine ⟨fun n => Quot.mk _ (m n), fun n => Quot.mk _ (m' n), Quot.mk _ m₀, fun n h => ?_,
    (continuous_quot_mk.tendsto m₀).comp hm, (continuous_quot_mk.tendsto m₀).comp hm'⟩
  have := congrFun (signedLength_eq_of_isIsotopic (mk_eq_mk_iff.1 h)) ℓ
  linarith [(hne n).2.1, (hne n).2.2]

/-! ### A space without metrics -/

/-- Failure: a point has no enhanced metric, so its enhanced Teichmüller space is empty. -/
theorem isEmpty_point : IsEmpty (EnhancedTeichmullerSpace PUnit) := by
  refine ⟨fun x => Quot.ind (β := fun _ => False) (fun m => ?_) x⟩
  obtain ⟨Δ, -, -, hl, -⟩ := m.isUniformization
  obtain ⟨U, hU, hI, hinj⟩ := hl.isLocallyInjective UpperHalfPlane.I
  obtain ⟨u, hu, hne⟩ := Teichmuller.exists_ne_mem_nhds UpperHalfPlane.I U (hU.mem_nhds hI)
  exact hne (hinj hu hI rfl)

end EnhancedTeichmullerSpaceSanity

end Hyperbolic

end
