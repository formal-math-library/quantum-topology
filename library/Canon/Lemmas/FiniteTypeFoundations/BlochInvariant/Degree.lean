/-
The local degree of maps between open sets of `ℝ³`.
-/
import Canon.Lemmas.FiniteTypeFoundations.LocalDegree.Carries
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Hyperbolic.BlochInvariant
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.Rigidity.Parabolic

/-!
# Local degrees in `ℝ³`

A fixed family of generators of the local homology of `ℝ³` gives a map that is continuous and
injective on a connected open set a degree `±1` there. Degrees multiply under composition, the
sign of a singular tetrahedron is such a degree, and a reflection has degree `-1`.

## Main results

* `Hyperbolic.exists_mapDegree`
* `Hyperbolic.preservesStandardOrientation_iff`
* `Hyperbolic.carries_simplexSign`
* `Hyperbolic.carries_of_semiconj_reflect`
* `Hyperbolic.carries_moebius`: isometries of Möbius transformations have degree `1`.
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree Filter

namespace Hyperbolic

/-- The coordinate space `ℝ³` of hyperbolic space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A fixed family of generators of the local homology of `ℝ³`. -/
def stdClass : ClassFamily 3 E3 :=
  (homologyAlong.exists_isLocallyConsistent_euclideanSpace ℤ 3).choose

/-- The standard class is locally consistent. -/
theorem isLocallyConsistent_stdClass : IsLocallyConsistent ℤ 3 stdClass :=
  (homologyAlong.exists_isLocallyConsistent_euclideanSpace ℤ 3).choose_spec.2

/-- The standard class generates at every point. -/
theorem span_stdClass (u : E3) : Submodule.span ℤ {stdClass u} = ⊤ := by
  have hb := (homologyAlong.exists_isLocallyConsistent_euclideanSpace ℤ 3).choose_spec.1 u
  refine Submodule.eq_top_iff'.2 fun z => Submodule.mem_span_singleton.2 ?_
  obtain ⟨r, hr⟩ := hb.2 z
  exact ⟨r, hr⟩

/-- Every point of `ℝ³` is interior. -/
theorem manifoldInterior_space : manifoldInterior 3 E3 = univ :=
  eq_univ_of_forall fun u => fun {_} hu => by
    have : u ∈ TopManifold.boundary 3 E3 := hu
    rw [TopManifold.boundary_euclideanSpace] at this
    exact this

/-- The standard class is a family of generators. -/
theorem isFamilyOn_stdClass : IsFamilyOn stdClass univ := by
  obtain ⟨ω, hω⟩ := homologyAlong.exists_map_eq (R := ℤ) (Subtype.val : ↥(univ : Set E3) → E3)
    isOpen_univ.isOpenEmbedding_subtypeVal stdClass
  refine ⟨isOpen_univ, fun u _ => ⟨(OpenPartialHomeomorph.refl E3).trans
    Homeomorph.ulift.symm.toOpenPartialHomeomorph, by simp⟩, ω,
    isLocallyConsistent_stdClass.of_map_eq _ isOpen_univ.isOpenEmbedding_subtypeVal hω, fun p => ?_,
    hω⟩
  refine (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ _
    isOpen_univ.isOpenEmbedding_subtypeVal p 3) _).1 ?_
  rw [hω]
  exact span_stdClass _

/-- The standard class is nowhere its negative. -/
theorem stdClass_ne_neg (u : E3) : stdClass u ≠ -stdClass u :=
  isFamilyOn_stdClass.ne_neg (mem_univ u)

/-- Signs are seen on the standard class. -/
theorem eq_of_smul_stdClass {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) {u : E3}
    (h : a • stdClass u = b • stdClass u) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first
    | rfl
    | exact absurd (by simpa using h) (stdClass_ne_neg u)
    | exact absurd (by simpa using h.symm) (stdClass_ne_neg u)

/-- A continuous injective map of an open set of `ℝ³` is an open embedding there. -/
theorem isOpenEmbedding_domRestrict {U : Set E3} (hU : IsOpen U) {g : E3 → E3}
    (hc : ContinuousOn g U) (hi : InjOn g U) : IsOpenEmbedding (U.domRestrict g) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc.domRestrict hi.injective
    fun V hV => ?_
  rw [show U.domRestrict g '' V = g '' (Subtype.val '' V) from by
    rw [← image_comp]; rfl]
  refine Brouwer.isOpen_image_of_injOn (hU.isOpenEmbedding_subtypeVal.isOpenMap V hV)
    (hc.mono ?_) (hi.mono ?_) <;> exact Subtype.coe_image_subset _ _

variable {Y : Type} [TopologicalSpace Y] {μ : ClassFamily 3 E3} {ν : ClassFamily 3 Y}

/-- Multiples of a family are carried to multiples. -/
theorem Carries.zsmul {f : E3 → Y} {x : E3} (h : Carries μ ν f x) (k : ℤ) :
    Carries (k • μ) (k • ν) f x := by
  obtain ⟨U, hU, p, hp, hc, hi, α, hα, hfα⟩ := h
  exact ⟨U, hU, p, hp, hc, hi, k • α, by rw [map_zsmul, hα]; rfl, by rw [map_zsmul, hfα]; rfl⟩

/-- Degrees multiply. -/
theorem carries_comp_degree {f g : E3 → E3} {x : E3} {a b : ℤ}
    (hf : Carries stdClass (a • stdClass) f x) (hg : Carries stdClass (b • stdClass) g (f x)) :
    Carries stdClass ((a * b) • stdClass) (g ∘ f) x := by
  have := hf.comp (Carries.zsmul hg a)
  rwa [smul_smul] at this

/-- A map has only one degree at a point. -/
theorem degree_unique {g : E3 → E3} {x : E3} {a b : ℤ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (h : Carries stdClass (a • stdClass) g x)
    (h' : Carries stdClass (b • stdClass) g x) : a = b :=
  eq_of_smul_stdClass ha hb (h.unique h')

/-- **A continuous injective map of a connected open set has one degree.** -/
theorem exists_mapDegree {U : Set E3} (hU : IsOpen U) (hUc : IsPreconnected U) {g : E3 → E3}
    (hc : ContinuousOn g U) (hi : InjOn g U) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ u ∈ U, Carries stdClass (d • stdClass) g u := by
  have hμ := isFamilyOn_stdClass.mono hU (subset_univ U)
  rcases carries_or_carries_neg hμ isFamilyOn_stdClass hUc (isOpenEmbedding_domRestrict hU hc hi)
    (mapsTo_univ g U) with h | h
  · exact ⟨1, .inl rfl, fun u hu => by rw [one_smul]; exact h u hu⟩
  · exact ⟨-1, .inr rfl, fun u hu => by rw [neg_one_smul]; exact h u hu⟩

/-- **Preservation of the standard orientation is degree one at every point.** -/
theorem preservesStandardOrientation_iff {U : Set E3} (hU : IsOpen U) {g : E3 → E3}
    (hc : ContinuousOn g U) (hi : InjOn g U) :
    PreservesStandardOrientation g U ↔ ∀ u ∈ U, Carries stdClass stdClass g u := by
  have hM := IsTopologicalManifold.of_chartedSpace_euclideanSpace (X := E3) (n := 3)
  have hf := isOpenEmbedding_domRestrict hU hc hi
  have hint : ∀ u : E3, u ∈ manifoldInterior 3 E3 := fun u => by
    rw [manifoldInterior_space]; trivial
  refine ⟨fun h u hu => ?_, fun h o => ?_⟩
  · obtain ⟨o, ho⟩ := exists_orientation hM (μ := stdClass)
      (by rw [manifoldInterior_space]; exact isFamilyOn_stdClass)
    have e : localClass o = stdClass := funext fun v => ho v (hint v)
    have h' := (preservesOn_iff hM hM hU hf).1 (h o) u hu (hint u)
    rwa [e] at h'
  refine (preservesOn_iff hM hM hU hf).2 fun u hu _ => ?_
  have hμ : IsFamilyOn (localClass o) univ := by
    have := isFamilyOn_localClass o hM
    rwa [manifoldInterior_space] at this
  have hid : IsOpenEmbedding ((univ : Set E3).domRestrict id) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  rcases carries_or_carries_neg hμ isFamilyOn_stdClass isPreconnected_univ hid
    (mapsTo_univ _ _) with h' | h'
  · rw [show localClass o = stdClass from
      funext fun v => (Carries.self (localClass o) v).unique (h' v trivial)]
    exact h u hu
  · rw [show localClass o = -stdClass from
      funext fun v => (Carries.self (localClass o) v).unique (h' v trivial)]
    exact (h u hu).neg

/-- The open tetrahedron is open. -/
theorem isOpen_openSimplex : IsOpen openSimplex := by
  rw [show openSimplex = (⋂ i, {u : E3 | 0 < u i}) ∩ {u : E3 | ∑ i, u i < 1} from by
    ext u; simp [openSimplex]]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt (by fun_prop) continuous_const)

/-- The open tetrahedron is convex. -/
theorem convex_openSimplex : Convex ℝ openSimplex := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := hu.1 i
    have h2 := hv.1 i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · rw [show b = 1 by linarith]; simpa using h2
    · positivity
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rcases ha.eq_or_lt with rfl | ha
    · rw [show b = 1 by linarith]; simpa using hv.2
    · nlinarith [mul_lt_mul_of_pos_left hu.2 ha, mul_le_mul_of_nonneg_left hv.2.le hb]

/-- The map read by the sign of a singular tetrahedron. -/
def simplexMap (σ : stdSimplex ℝ (Fin 4) → E3) (u : E3) : E3 :=
  open Classical in if h : u ∈ openSimplex then σ (openSimplex.toStdSimplex ⟨u, h⟩) else u

/-- **The sign of a tetrahedron is its degree.** -/
theorem carries_simplexSign {σ : stdSimplex ℝ (Fin 4) → E3}
    (hc : ContinuousOn (simplexMap σ) openSimplex) (hi : InjOn (simplexMap σ) openSimplex) :
    (simplexSign σ = 1 ∨ simplexSign σ = -1) ∧
      ∀ u ∈ openSimplex, Carries stdClass (simplexSign σ • stdClass) (simplexMap σ) u := by
  have hiff := preservesStandardOrientation_iff isOpen_openSimplex hc hi
  obtain ⟨d, hd, h⟩ := exists_mapDegree isOpen_openSimplex convex_openSimplex.isPreconnected hc hi
  by_cases hp : PreservesStandardOrientation (simplexMap σ) openSimplex
  · have e : simplexSign σ = 1 := if_pos hp
    refine ⟨.inl e, fun u hu => ?_⟩
    rw [e, one_smul]
    exact hiff.1 hp u hu
  · have e : simplexSign σ = -1 := if_neg hp
    refine ⟨.inr e, fun u hu => ?_⟩
    rcases hd with rfl | rfl
    · exact absurd (hiff.2 fun v hv => by simpa using h v hv) hp
    · rw [e]; exact h u hu

/-- The reflection has degree `-1`. -/
theorem carries_reflect (u : E3) :
    Carries stdClass ((-1 : ℤ) • stdClass) (DoubleModels.reflect 3) u := by
  refine Carries.intro (f := DoubleModels.reflect 3) (e := id) IsOpenEmbedding.id u
    (DoubleModels.continuous_reflect 3) (AlgebraicTopology.reflect_injective 3) (stdClass u)
    (homologyAlong.map_eq_of_eq_id ℤ id _ _ (fun _ => rfl) stdClass u) ?_
  exact (isLocallyConsistent_stdClass.map_reflect u).trans (neg_one_zsmul _).symm

/-- **An involution that becomes the reflection in affine coordinates has degree `-1`.** -/
theorem carries_of_semiconj_reflect {s : E3 → E3} (h : E3 ≃ₜ E3)
    (hs : ∀ v, s (h v) = h (DoubleModels.reflect 3 v)) (u : E3) :
    Carries stdClass ((-1 : ℤ) • stdClass) s u := by
  obtain ⟨d, hd, hh⟩ := exists_mapDegree isOpen_univ isPreconnected_univ h.continuous.continuousOn
    h.injective.injOn
  obtain ⟨e, he, he'⟩ := exists_mapDegree isOpen_univ isPreconnected_univ
    h.symm.continuous.continuousOn h.symm.injective.injOn
  have h1 : d * e = 1 := by
    refine degree_unique (x := u) (g := id) ?_ (.inl rfl) ?_ (by
      rw [one_smul]; exact Carries.self _ u)
    · rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> simp
    · have := carries_comp_degree (he' u trivial) (hh (h.symm u) trivial)
      rw [mul_comm] at this
      rwa [show h ∘ h.symm = id from funext h.apply_symm_apply] at this
  have key := carries_comp_degree (carries_comp_degree (he' u trivial) (carries_reflect (h.symm u)))
    (hh _ trivial)
  rw [show e * -1 * d = -1 by rw [mul_comm] at h1; linarith [mul_comm e d]] at key
  refine key.congr (Eventually.of_forall fun v => ?_)
  simpa using (hs (h.symm v)).symm

/-- The coordinates are injective. -/
theorem coordinates_injective : Function.Injective UpperHalfSpace.coordinates := fun p q h => by
  have h0 := congrArg (fun v => v 0) h
  have h1 := congrArg (fun v => v 1) h
  have h2 := congrArg (fun v => v 2) h
  simp [UpperHalfSpace.coordinates] at h0 h1 h2
  exact UpperHalfSpace.ext (Complex.ext h0 h1) h2

/-- The coordinates fill the upper half of `ℝ³`. -/
theorem range_coordinates : range UpperHalfSpace.coordinates = {v : E3 | 0 < v 2} := by
  ext v
  refine ⟨?_, fun h => ⟨UpperHalfSpace.mk ⟨v 0, v 1⟩ (v 2) h, ?_⟩⟩
  · rintro ⟨p, rfl⟩
    simpa [UpperHalfSpace.coordinates] using p.t_pos
  · ext i
    fin_cases i <;> simp [UpperHalfSpace.coordinates]

/-- The coordinates are continuous. -/
theorem continuous_coordinates : Continuous UpperHalfSpace.coordinates := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)
  · exact Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val)
  · exact continuous_snd.comp continuous_subtype_val

/-- The coordinates form an open embedding. -/
theorem isOpenEmbedding_coordinates : IsOpenEmbedding UpperHalfSpace.coordinates := by
  let e : UpperHalfSpace ≃ₜ {v : E3 // 0 < v 2} :=
    { toFun := fun p => ⟨p.coordinates, range_coordinates.le ⟨p, rfl⟩⟩
      invFun := fun v => UpperHalfSpace.mk ⟨v.1 0, v.1 1⟩ (v.1 2) v.2
      left_inv := fun p => UpperHalfSpace.ext (by simp [UpperHalfSpace.coordinates]) (by
        simp [UpperHalfSpace.coordinates])
      right_inv := fun v => Subtype.ext (by
        ext i; fin_cases i <;> simp [UpperHalfSpace.coordinates])
      continuous_toFun := continuous_coordinates.subtype_mk _
      continuous_invFun := by
        have hc : ∀ i : Fin 3, Continuous fun v : {v : E3 // 0 < v 2} => v.1 i := fun i =>
          (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
        refine Continuous.subtype_mk (Continuous.prodMk ?_ (hc 2)) _
        exact Complex.equivRealProdCLM.symm.continuous.comp ((hc 0).prodMk (hc 1)) }
  exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)).isOpenEmbedding_subtypeVal.comp
    e.isOpenEmbedding

/-- The upper half of `ℝ³` is connected. -/
theorem isPreconnected_range_coordinates : IsPreconnected (range UpperHalfSpace.coordinates) :=
  isPreconnected_range continuous_coordinates

/-- A map of hyperbolic space in coordinates. -/
def coordMap (f : UpperHalfSpace → UpperHalfSpace) : E3 → E3 :=
  Function.extend UpperHalfSpace.coordinates (fun p => (f p).coordinates) id

/-- The map in coordinates. -/
theorem coordMap_apply (f : UpperHalfSpace → UpperHalfSpace) (p : UpperHalfSpace) :
    coordMap f p.coordinates = (f p).coordinates :=
  coordinates_injective.extend_apply _ _ _

/-- An injective continuous map is continuous and injective in coordinates. -/
theorem continuousOn_injOn_coordMap {f : UpperHalfSpace → UpperHalfSpace} (hf : Continuous f)
    (hi : Function.Injective f) :
    ContinuousOn (coordMap f) (range UpperHalfSpace.coordinates) ∧
      InjOn (coordMap f) (range UpperHalfSpace.coordinates) := by
  constructor
  · rintro _ ⟨p, rfl⟩
    refine ((isOpenEmbedding_coordinates.continuousAt_iff).1 ?_).continuousWithinAt
    rw [show coordMap f ∘ UpperHalfSpace.coordinates = fun p => (f p).coordinates from
      funext (coordMap_apply f)]
    exact (continuous_coordinates.comp hf).continuousAt
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    rw [coordMap_apply, coordMap_apply] at h
    rw [hi (coordinates_injective h)]

/-- Composites in coordinates. -/
theorem coordMap_comp_eventuallyEq (f g : UpperHalfSpace → UpperHalfSpace) (p : UpperHalfSpace) :
    coordMap f ∘ coordMap g =ᶠ[𝓝 p.coordinates] coordMap (f ∘ g) := by
  filter_upwards [isOpenEmbedding_coordinates.isOpen_range.mem_nhds ⟨p, rfl⟩]
  rintro _ ⟨q, rfl⟩
  simp [coordMap_apply]

/-- **The isometry of a Möbius transformation has degree `1`.** -/
theorem carries_moebius (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    Carries stdClass stdClass (coordMap (moebius A)) p.coordinates := by
  have hsq : ∀ B : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      Carries stdClass stdClass (coordMap (moebius (B * B))) p.coordinates := fun B => by
    obtain ⟨hc, hi⟩ := continuousOn_injOn_coordMap (moebius B).continuous (moebius B).injective
    obtain ⟨d, hd, h⟩ := exists_mapDegree isOpenEmbedding_coordinates.isOpen_range
      isPreconnected_range_coordinates hc hi
    have h2 := carries_comp_degree (h _ ⟨p, rfl⟩) (h _ (by rw [coordMap_apply]; exact ⟨_, rfl⟩))
    rw [show d * d = 1 by rcases hd with rfl | rfl <;> rfl, one_smul] at h2
    refine h2.congr ?_
    rw [map_mul]
    exact coordMap_comp_eventuallyEq (moebius B) (moebius B) p
  have hroot : ∀ M : Matrix.SpecialLinearGroup (Fin 2) ℂ, M.1 0 0 + M.1 1 1 + 2 ≠ 0 →
      Carries stdClass stdClass (coordMap (moebius M)) p.coordinates := fun M hM => by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (M.1 0 0 + M.1 1 1 + 2) two_pos
    have hs0 : s ≠ 0 := fun h => hM (by rw [← hs, h]; simp)
    have hdet := M.det_coe
    rw [Matrix.det_fin_two] at hdet
    let B : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨s⁻¹ • (M.1 + 1), by
      rw [Matrix.det_smul, Matrix.det_fin_two, Fintype.card_fin, inv_pow, hs]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true,
        Matrix.one_apply_ne]
      rw [inv_mul_eq_iff_eq_mul₀ hM]
      linear_combination hdet⟩
    convert hsq B using 4
    refine Subtype.ext ?_
    show M.1 = (s⁻¹ • (M.1 + 1)) * (s⁻¹ • (M.1 + 1))
    rw [smul_mul_smul_comm, ← sq, inv_pow, hs]
    ext i j
    rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ hM]
    fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination hdet | ring
  by_cases hA : A.1 0 0 + A.1 1 1 + 2 = 0
  · rw [← moebius_neg_matrix A]
    refine hroot (-A) ?_
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    intro h0
    exact absurd (show (4 : ℂ) = 0 by linear_combination hA + h0) (by norm_num)
  · exact hroot A hA

end Hyperbolic
