/-
Tests for the signs of simplices and orientation-preserving maps.
-/
import Canon.Hyperbolic.SimplexSign
import Canon.RingTheory.KTheory.PreBloch
import Canon.TopManifold.OrientationPreserving.Sanity
import Canon.Hyperbolic.Manifold.Sanity
import Canon.Lemmas.Hyperbolic.ConjugacyTrace
import Canon.Lemmas.Hyperbolic.ConjugateStructures
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.SignCoherence
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.JacobianDegree
import Canon.Lemmas.Hyperbolic.MoebiusHeight
import Canon.Lemmas.Hyperbolic.Orientation.Local
import Canon.Lemmas.Hyperbolic.Orientation.Manifold
import Canon.Lemmas.Hyperbolic.Whitehead.Group
import Canon.Lemmas.Supplements.Hyperbolic.OrientableStructure

/-!
# Tests for orientation signs

The sign of a straight tetrahedron is that of the determinant of its edge vectors and, for one
standing over three points of `ℂ`, that of the imaginary part of the cross-ratio of the ideal
tetrahedron with the fourth vertex at `∞`; the standard simplex is positive and its mirror image
negative, as is a constant one. A curved tetrahedron has the sign of its Jacobian determinant,
which its vertices need not have, and the signed sum of the tetrahedra of a triangulated hyperbolic
manifold is a cycle. An isometry of hyperbolic space preserves the standard orientation
exactly when it is that of a Möbius transformation, so a hyperbolic manifold is oriented exactly
when its deck transformations preserve orientation, and exactly when it is orientable as a
topological manifold; its group then comes from a discrete subgroup of `SL(2, ℂ)` without elliptic
elements. The identity, the projection from hyperbolic space, composites and
`(z, t) ↦ (exp z, t)` preserve orientation, whatever the lift chosen, and a mirror image of
hyperbolic space does not. The solid torus of a screw motion and its mirror image are not
conjugate.
-/

namespace SimplexSignSanity

open Hyperbolic TopManifold

/-- The standard simplex with vertices `(0, 0, c)` and its translates by the unit vectors. -/
noncomputable def standard (c : ℝ) (x : stdSimplex ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x.1 1, x.1 2, x.1 3 + c]

/-- The open simplex is open and has the barycentre. -/
theorem openSimplex_spec :
    IsOpen openSimplex ∧ (!₂[1 / 4, 1 / 4, 1 / 4] : EuclideanSpace ℝ (Fin 3)) ∈ openSimplex := by
  constructor
  · have h1 : IsOpen {u : EuclideanSpace ℝ (Fin 3) | ∑ i, u i < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen (⋂ i, {u : EuclideanSpace ℝ (Fin 3) | 0 < u i}) :=
      isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
    convert h2.inter h1 using 1
    ext u
    simp [openSimplex]
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]; norm_num

/-- The coordinates of the open simplex are the last three barycentric coordinates. -/
theorem toStdSimplex_coord (u : openSimplex) :
    (openSimplex.toStdSimplex u).1 0 = 1 - ∑ i, u.1 i ∧
      ∀ i : Fin 3, (openSimplex.toStdSimplex u).1 i.succ = u.1 i := by
  simp [openSimplex.toStdSimplex]

theorem standard_toStdSimplex (u : openSimplex) :
    standard 0 (openSimplex.toStdSimplex u) = u.1 := by
  ext i
  fin_cases i <;> simp [standard, openSimplex.toStdSimplex] <;> rfl

/-- The standard simplex is positive. -/
theorem simplexSign_standard : simplexSign (standard 0) = 1 := by
  refine if_pos fun o => PreservesOn.congr (preservesOn_id o openSimplex)
    fun u hu => ?_
  rw [dif_pos hu, standard_toStdSimplex]
  rfl

/-- The sign has the convention of the shapes: the standard simplex is positive and the ideal
simplex over it, with vertices `0, 1, i, ∞` in the same order, has its shape in the upper half
plane. -/
theorem simplexSign_standard_shape : simplexSign (standard 0) = 1 ∧
    0 < (PreBloch.crossRatio ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
      ((Complex.I : ℂ) : OnePoint ℂ) OnePoint.infty).im := by
  refine ⟨simplexSign_standard, ?_⟩
  simp [PreBloch.crossRatio, PreBloch.det, PreBloch.coord, Complex.div_im, Complex.normSq_apply]

/-- The reflection of a coordinate does not preserve the standard orientation on the open
simplex. -/
theorem not_preservesStandardOrientation_reflect :
    ¬ PreservesStandardOrientation (DoubleModels.reflect 3) openSimplex := by
  intro h
  obtain ⟨o⟩ := nonempty_orientation_euclideanSpace 3
  obtain ⟨o₁, ho₁⟩ := exists_orientation_neg o
  let x : ↥(manifoldInterior 3 (EuclideanSpace ℝ (Fin 3))) :=
    ⟨!₂[1 / 4, 1 / 4, 1 / 4], by rw [manifoldInterior_euclideanSpace]; trivial⟩
  obtain ⟨hy, e⟩ := PreservesOn.val_eq_val (h o)
    (PreservesOn.mono (preservesOn_reflect ho₁) (Set.subset_univ _))
    openSimplex_spec.1 x openSimplex_spec.2
  obtain ⟨φ, hφ⟩ := exists_chart_of_orientation o ⟨_, hy⟩
  exact neg_localOrientation_int_ne φ hφ (o.toFun ⟨_, hy⟩) ((ho₁ _).symm.trans e.symm)

/-- Its mirror image in a coordinate plane is negative. -/
theorem simplexSign_reflect :
    simplexSign (fun x => DoubleModels.reflect 3 (standard 0 x)) = -1 := by
  refine if_neg fun h => not_preservesStandardOrientation_reflect fun o => ?_
  refine PreservesOn.congr (h o) fun u hu => ?_
  simp only [dif_pos hu, standard_toStdSimplex]

/-- A constant tetrahedron is not positive. -/
theorem simplexSign_const : simplexSign (fun _ => 0) = -1 := by
  refine if_neg fun h => ?_
  obtain ⟨o⟩ := nonempty_orientation_euclideanSpace 3
  obtain ⟨hm, hc, hi, -⟩ := h o
  let p : EuclideanSpace ℝ (Fin 3) := !₂[1 / 4, 1 / 4, 1 / 4]
  let q : EuclideanSpace ℝ (Fin 3) := !₂[1 / 8, 1 / 4, 1 / 4]
  have hq : q ∈ openSimplex := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num [q]
    · simp [q, Fin.sum_univ_three]; norm_num
  have hint : ∀ v : EuclideanSpace ℝ (Fin 3), v ∈ manifoldInterior 3 (EuclideanSpace ℝ (Fin 3)) :=
    fun v => by rw [manifoldInterior_euclideanSpace]; trivial
  have := @hi ⟨⟨p, hint p⟩, openSimplex_spec.1.interior_eq.symm ▸ openSimplex_spec.2⟩
    ⟨⟨q, hint q⟩, openSimplex_spec.1.interior_eq.symm ▸ hq⟩ (Subtype.ext (by
    simp [dif_pos openSimplex_spec.2, dif_pos hq, p]))
  have h0 := congrArg (fun v => v.1.1 0) this
  norm_num [p, q] at h0

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The identity of an oriented hyperbolic manifold preserves orientation. -/
theorem preservesOrientation_id (hS : S.IsOriented) : S.PreservesOrientation S id := by
  refine ⟨ContinuousMap.id _, fun _ => rfl,
    locally_preservesStandardOrientation fun o => ?_, hS, hS⟩
  refine PreservesOn.congr (preservesOn_id o (Set.range UpperHalfSpace.coordinates)) fun v hv => ?_
  obtain ⟨p, rfl⟩ := hv
  rw [coordinates_injective.extend_apply]
  rfl

/-- The mirror image `(z, t) ↦ (-conj z, t)` of hyperbolic space. -/
noncomputable def mirror : C(UpperHalfSpace, UpperHalfSpace) :=
  ⟨fun p => UpperHalfSpace.mk (-(starRingEnd ℂ p.z)) p.t p.t_pos, by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (Complex.continuous_conj.comp (continuous_fst.comp continuous_subtype_val)).neg
    · exact continuous_snd.comp continuous_subtype_val⟩

theorem mirror_apply (p : UpperHalfSpace) :
    mirror p = UpperHalfSpace.mk (-(starRingEnd ℂ p.z)) p.t p.t_pos :=
  rfl

/-- On hyperbolic space itself, with the trivial group, the mirror image does not preserve
orientation. -/
theorem not_preservesOrientation_mirror (T : CompleteStructure UpperHalfSpace)
    (hT : T.Γ = ⊥) (h : UpperHalfSpace → UpperHalfSpace)
    (hh : ∀ p, h (T.proj p) = T.proj (mirror p)) : ¬ T.PreservesOrientation T h := by
  rintro ⟨f, hf, hpos, -, -⟩
  have hfm : ∀ p, f p = mirror p := fun p => by
    have e := (hf p).trans (hh p)
    obtain ⟨γ, hγ, he⟩ := (CompleteStructure.proj_eq_proj_iff T).1 e
    rw [hT, Subgroup.mem_bot] at hγ
    subst hγ
    simpa using he.symm
  have hmi : Function.Injective mirror := Function.Involutive.injective fun p =>
    UpperHalfSpace.ext (by simp [mirror_apply]) (by simp [mirror_apply])
  have hglob := preservesStandardOrientation_coordMap f.continuous
    (funext hfm ▸ hmi) hpos
  refine not_preservesStandardOrientation_reflect fun o => ?_
  have hsub : openSimplex ⊆ Set.range UpperHalfSpace.coordinates := by
    rw [range_coordinates]; exact fun u hu => hu.1 2
  refine PreservesOn.congr
    (PreservesOn.mono (hglob o) hsub) fun u hu => ?_
  obtain ⟨p, rfl⟩ := hsub hu
  rw [coordMap_apply, hfm]
  ext i
  fin_cases i
  · simp [DoubleModels.reflect_apply_zero, UpperHalfSpace.coordinates, mirror_apply]
  · simp [DoubleModels.reflect_apply_of_ne, UpperHalfSpace.coordinates, mirror_apply]
  · simp [DoubleModels.reflect_apply_of_ne, UpperHalfSpace.coordinates, mirror_apply]

/-- Some homeomorphism of an oriented hyperbolic manifold reverses orientation. -/
theorem exists_not_preservesOrientation : ∃ (T : CompleteStructure UpperHalfSpace)
    (h : UpperHalfSpace → UpperHalfSpace), T.IsOriented ∧ Function.Bijective h ∧
      ¬ T.PreservesOrientation T h := by
  obtain ⟨T⟩ := CompleteStructure.nonempty_upperHalfSpace
  have : SimplyConnectedSpace UpperHalfSpace := inferInstance
  have hT : T.Γ = ⊥ := CompleteStructure.Γ_eq_bot_of_simplyConnectedSpace T
  obtain ⟨e, he⟩ := isHomeomorph_iff_exists_homeomorph.1
    (CompleteStructure.isHomeomorph_proj_of_Γ_eq_bot T hT)
  have hm : Function.Bijective mirror := by
    refine Function.Involutive.bijective fun p => ?_
    exact UpperHalfSpace.ext (by simp [mirror_apply]) (by simp [mirror_apply])
  refine ⟨T, fun x => T.proj (mirror (e.symm x)),
    fun γ hγ => ⟨1, by rw [hT, Subgroup.mem_bot] at hγ; simp [hγ]⟩,
    (he ▸ e.bijective).comp (hm.comp e.symm.bijective),
    not_preservesOrientation_mirror T hT _ fun p => ?_⟩
  simp [← he]

/-- The orientation condition holds for the trivial group and says that each element comes from a
matrix. -/
theorem isOriented_of_eq_bot (h : S.Γ = ⊥) : S.IsOriented := by
  intro γ hγ
  rw [h, Subgroup.mem_bot] at hγ
  exact hγ ▸ ⟨1, map_one _⟩

/-- **The orientation-preserving isometries.**  An isometry of hyperbolic space preserves the
standard orientation exactly when it is the isometry of a Möbius transformation. -/
theorem preservesStandardOrientation_isometry_iff (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    PreservesStandardOrientation
        (Function.extend UpperHalfSpace.coordinates (fun p => (γ p).coordinates) id)
        (Set.range UpperHalfSpace.coordinates) ↔
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ, moebius A = γ :=
  Hyperbolic.preservesStandardOrientation_isometry_iff γ

/-- **A hyperbolic manifold is oriented exactly when every deck transformation of its covering by
hyperbolic space preserves the standard orientation.** -/
theorem isOriented_iff_deck : S.IsOriented ↔ ∀ f : C(UpperHalfSpace, UpperHalfSpace),
    (∀ p, S.proj (f p) = S.proj p) → PreservesStandardOrientation
      (Function.extend UpperHalfSpace.coordinates (fun p => (f p).coordinates) id)
      (Set.range UpperHalfSpace.coordinates) := by
  refine ⟨fun hS f hf => ?_, fun h γ hγ => (preservesStandardOrientation_isometry_iff γ).1
    (h ⟨γ, γ.continuous⟩ fun p => S.proj_apply_of_mem hγ p)⟩
  let p := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨γ, hγ, hp⟩ := S.proj_eq_iff_exists_mem.1 (hf p).symm
  have hfγ : (f : UpperHalfSpace → UpperHalfSpace) = γ :=
    S.proj_isCoveringMap.eq_of_comp_eq f.continuous γ.continuous
      (funext fun q => (hf q).trans (S.proj_apply_of_mem hγ q).symm) p hp.symm
  rw [hfγ]
  exact (preservesStandardOrientation_isometry_iff γ).2 (hS hγ)

/-- **A hyperbolic manifold is oriented exactly when it is orientable** as a topological
manifold. -/
theorem isOriented_iff_orientable : ∀ {Y : Type} [TopologicalSpace Y] (T : CompleteStructure Y),
    T.IsOriented ↔ Nonempty (TopManifold.Orientation 3 Y) :=
  fun T => T.isOriented_iff_nonempty_orientation

/-- A structure whose group has an element that comes from no matrix is not oriented. -/
theorem not_isOriented_of_mem (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (h : γ ∈ S.Γ)
    (hγ : ∀ g, moebius g ≠ γ) : ¬ S.IsOriented :=
  fun hS => (hS h).elim fun g hg => hγ g hg

/-- The orbit space of the glide reflection `(z, t) ↦ (conj z + 1, t)` has a structure that is
not oriented. -/
theorem exists_not_isOriented_glide :
    ∃ S : CompleteStructure (MulAction.orbitRel.Quotient (Subgroup.zpowers glide) UpperHalfSpace),
      ¬ S.IsOriented := by
  obtain ⟨S, -, hS⟩ := CompleteStructure.exists_Γ_eq_zpowers_glide_not_isOriented
  exact ⟨S, hS⟩

/-- The identity preserves orientation exactly when the manifold is oriented. -/
theorem preservesOrientation_id_iff :
    S.PreservesOrientation S id ↔ S.IsOriented :=
  ⟨fun ⟨_, _, _, hS, _⟩ => hS, preservesOrientation_id S⟩

/-- The orbit space of the glide reflection has no orientation for its identity to preserve. -/
theorem exists_not_preservesOrientation_id :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : CompleteStructure X),
      ¬ S.PreservesOrientation S id := by
  obtain ⟨S, hS⟩ := exists_not_isOriented_glide
  exact ⟨_, _, S, fun h => hS ((preservesOrientation_id_iff S).1 h)⟩

/-- The Whitehead link complement, whose group has elements of non-real matrices, is oriented. -/
theorem isOriented_whitehead : Whitehead.model.IsOriented := by
  change Subgroup.closure _ ≤ moebius.range
  rw [Subgroup.closure_le]
  rintro γ (rfl | rfl)
  · exact ⟨_, moebius_translationMatrix 1⟩
  · exact ⟨_, rfl⟩

/-- A structure is conjugate to itself, and being oriented passes to conjugates. -/
theorem isConjugate_refl_and_isOriented {Y : Type*} [TopologicalSpace Y]
    (T : CompleteStructure Y) : S.IsConjugate S ∧
      (S.IsConjugate T → S.IsOriented → T.IsOriented) := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · ext γ
    simp
  · rintro ⟨g, hg⟩ hS γ hγ
    rw [hg] at hγ
    obtain ⟨δ, hδ, rfl⟩ := hγ
    obtain ⟨k, rfl⟩ := hS hδ
    exact ⟨g * k * g⁻¹, by simp⟩

/-- Conjugate structures have isomorphic groups, so the trivial group is only conjugate to
itself. -/
theorem eq_bot_of_isConjugate {Y : Type*} [TopologicalSpace Y] (T : CompleteStructure Y)
    (h : S.IsConjugate T) (hS : S.Γ = ⊥) : T.Γ = ⊥ := by
  obtain ⟨g, hg⟩ := h
  rw [hg, hS, Subgroup.map_bot]

/-- The trivial group is conjugate to no nontrivial one. -/
theorem not_isConjugate_bot : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : CompleteStructure X) (T : CompleteStructure Y), S.Γ = ⊥ → T.Γ ≠ ⊥ →
      ¬ S.IsConjugate T :=
  fun S T hS hT h => hT (eq_bot_of_isConjugate S T h hS)

/-- Conjugacy is symmetric and transitive, and conjugate structures are oriented at the same
time. -/
theorem isConjugate_equivalence {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (T : CompleteStructure Y) (U : CompleteStructure Z) :
    (S.IsConjugate T → T.IsConjugate S) ∧
      (S.IsConjugate T → T.IsConjugate U → S.IsConjugate U) ∧
      (S.IsConjugate T → (S.IsOriented ↔ T.IsOriented)) :=
  ⟨fun h => h.symm, fun h h' => h.trans h', fun h => h.isOriented_iff⟩

/-- Conjugate structures need not have the same group: a congruence subgroup of the Picard group
and its conjugate by a dilation. -/
theorem exists_isConjugate_ne : ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
    (S : CompleteStructure X) (T : CompleteStructure Y), S.IsConjugate T ∧ T.Γ ≠ S.Γ :=
  CompleteStructure.exists_isConjugate_ne

/-- **A cusp of rank one has no shape:** the groups generated by any two translations are
conjugate. -/
theorem isConjugate_translation (w : ℂ) (hw : w ≠ 0) {Y : Type} [TopologicalSpace Y]
    (T : CompleteStructure Y) (hT : T.Γ = Subgroup.zpowers (translation w)) :
    rankOneModel.IsConjugate T := by
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
  have hs : s ≠ 0 := fun h => hw (by simp [h])
  let A : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![s, 0; 0, s⁻¹], by simp [Matrix.det_fin_two, hs]⟩
  have key : MulAut.conj (moebius A) (translation 1) = translation (s ^ 2) := by
    rw [MulAut.conj_apply, ← moebius_translationMatrix, ← moebius_translationMatrix, ← map_inv,
      ← map_mul, ← map_mul]
    obtain ⟨h0, h1, h2, h3⟩ := conj_translationMatrix_apply A 1
    refine congrArg _ (Subtype.ext ((Matrix.eta_fin_two _).trans ?_))
    rw [h0, h1, h2, h3]
    simp [A, translationMatrix]
  exact ⟨A, hT.trans ((MonoidHom.map_zpowers _ _).trans (congrArg Subgroup.zpowers key)).symm⟩

/-- The diagonal matrices of determinant one. -/
noncomputable def diagonalMatrix : ℂˣ →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun u := ⟨!![(u : ℂ), 0; 0, (u : ℂ)⁻¹], by simp [Matrix.det_fin_two]⟩
  map_one' := Subtype.ext (by simp [Matrix.one_fin_two])
  map_mul' u v := Subtype.ext (by
    show _ = !![(u : ℂ), 0; 0, (u : ℂ)⁻¹] * !![(v : ℂ), 0; 0, (v : ℂ)⁻¹]
    simp [mul_comm])

theorem diagonalMatrix_apply (u : ℂˣ) :
    (diagonalMatrix u : Matrix (Fin 2) (Fin 2) ℂ) = !![(u : ℂ), 0; 0, (u : ℂ)⁻¹] :=
  rfl

/-- A screw motion along the vertical axis multiplies heights by the square modulus of its
multiplier. -/
theorem height_screw (u : ℂˣ) (p : UpperHalfSpace) :
    (moebius (diagonalMatrix u) p).t = Complex.normSq (u : ℂ) * p.t :=
  smul_t_of_lower_left_eq_zero _ rfl p

/-- The quotient by the powers of a screw motion: an open solid torus. -/
noncomputable def screwStructure (u : ℂˣ) (hu : Complex.normSq (u : ℂ) ≠ 1) :
    CompleteStructure (MulAction.orbitRel.Quotient
      (Subgroup.zpowers (moebius (diagonalMatrix u))) UpperHalfSpace) where
  Γ := Subgroup.zpowers (moebius (diagonalMatrix u))
  free := by
    rintro _ ⟨n, rfl⟩ p hp
    beta_reduce at hp ⊢
    rw [← map_zpow, ← map_zpow] at hp ⊢
    have h := congrArg (fun q => Real.log q.t) hp
    simp only [height_screw, Units.val_zpow_eq_zpow_val, map_zpow₀] at h
    have hpos : 0 < Complex.normSq (u : ℂ) := Complex.normSq_pos.2 u.ne_zero
    rw [Real.log_mul (zpow_ne_zero n hpos.ne') p.t_pos.ne', Real.log_zpow, add_eq_right,
      mul_eq_zero] at h
    rcases h.resolve_right (Real.log_ne_zero_of_pos_of_ne_one hpos hu) |> Int.cast_eq_zero.1
      with rfl
    simp
  properlyDiscontinuous c r := by
    have hpos : 0 < Complex.normSq (u : ℂ) := Complex.normSq_pos.2 u.ne_zero
    set L := |Real.log (Complex.normSq (u : ℂ))|
    have hL : 0 < L := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hpos hu)
    refine (((Set.finite_Icc (-⌈2 * r / L⌉) ⌈2 * r / L⌉).image
      fun n : ℤ => moebius (diagonalMatrix u) ^ n)).subset ?_
    rintro g ⟨⟨n, rfl⟩, q, ⟨p, hp, rfl⟩, hq⟩
    refine ⟨n, Set.mem_Icc.2 (abs_le.1 ?_), rfl⟩
    beta_reduce at hq
    have hd : dist ((moebius (diagonalMatrix u) ^ n) p) p ≤ 2 * r := by
      rw [Metric.mem_closedBall] at hp hq
      linarith [dist_triangle_right ((moebius (diagonalMatrix u) ^ n) p) p c]
    have h := (UpperHalfSpace.abs_log_t_sub_log_t_le _ p).trans hd
    rw [← map_zpow, ← map_zpow, height_screw, Units.val_zpow_eq_zpow_val, map_zpow₀,
      Real.log_mul (zpow_ne_zero n hpos.ne') p.t_pos.ne', Real.log_zpow, add_sub_cancel_right,
      abs_mul, ← le_div_iff₀ hL] at h
    exact_mod_cast (h.trans (Int.le_ceil _) : |(n : ℝ)| ≤ (⌈2 * r / L⌉ : ℤ))
  homeomorph := Homeomorph.refl _

/-- The multiplier `1 + i`. -/
noncomputable def multiplier : ℂˣ := Units.mk0 (1 + Complex.I) (by simp [Complex.ext_iff])

/-- Its complex conjugate, the multiplier of the mirror image. -/
noncomputable def mirrorMultiplier : ℂˣ := Units.mk0 (1 - Complex.I) (by simp [Complex.ext_iff])

theorem normSq_multipliers : Complex.normSq (multiplier : ℂ) ≠ 1 ∧
    Complex.normSq (mirrorMultiplier : ℂ) ≠ 1 := by
  norm_num [multiplier, mirrorMultiplier, Complex.normSq_apply]

/-- No power of the screw motion by `1 + i` has the trace of its mirror image, up to sign. -/
theorem trace_power_ne (n : ℤ) :
    ((mirrorMultiplier : ℂ) + (mirrorMultiplier : ℂ)⁻¹ ≠
        (multiplier : ℂ) ^ n + ((multiplier : ℂ) ^ n)⁻¹) ∧
      ((mirrorMultiplier : ℂ) + (mirrorMultiplier : ℂ)⁻¹ ≠
        -((multiplier : ℂ) ^ n + ((multiplier : ℂ) ^ n)⁻¹)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (multiplier : ℂ) ^ n + ((multiplier : ℂ) ^ n)⁻¹ =
      (multiplier : ℂ) ^ m + ((multiplier : ℂ) ^ m)⁻¹ := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact ⟨m, by rw [zpow_natCast]⟩
    · exact ⟨m, by rw [zpow_neg, zpow_natCast, inv_inv, add_comm]⟩
  rw [hm]
  have hs : Complex.normSq ((mirrorMultiplier : ℂ) + (mirrorMultiplier : ℂ)⁻¹) = 5 / 2 := by
    norm_num [mirrorMultiplier, Complex.normSq_apply]
  have big : 3 ≤ m → 5 / 2 < Complex.normSq ((multiplier : ℂ) ^ m + ((multiplier : ℂ) ^ m)⁻¹) := by
    intro hm3
    have ha : 8 ≤ ‖(multiplier : ℂ) ^ m‖ ^ 2 := by
      rw [Complex.sq_norm, map_pow, show Complex.normSq (multiplier : ℂ) = 2 by
        norm_num [multiplier, Complex.normSq_apply]]
      exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hm3)
    have hb := norm_sub_norm_le ((multiplier : ℂ) ^ m) (-((multiplier : ℂ) ^ m)⁻¹)
    rw [norm_neg, norm_inv, sub_neg_eq_add] at hb
    have hpos : 1 < ‖(multiplier : ℂ) ^ m‖ := by nlinarith [norm_nonneg ((multiplier : ℂ) ^ m)]
    have hx : ‖(multiplier : ℂ) ^ m‖ * ‖(multiplier : ℂ) ^ m‖⁻¹ = 1 :=
      mul_inv_cancel₀ (by linarith)
    rw [← Complex.sq_norm]
    have hle := pow_le_pow_left₀ (sub_nonneg.2 ((inv_le_one_of_one_le₀ hpos.le).trans hpos.le)) hb 2
    nlinarith [sq_nonneg ‖(multiplier : ℂ) ^ m‖⁻¹]
  constructor <;> intro h <;> rcases le_or_gt 3 m with hm3 | hm3
  · exact absurd (big hm3) (by rw [← h, hs]; norm_num)
  · interval_cases m <;>
      norm_num [multiplier, mirrorMultiplier, Complex.ext_iff, pow_two, Complex.inv_re,
        Complex.inv_im, Complex.normSq_apply] at h
  · exact absurd (big hm3) (by rw [← Complex.normSq_neg, ← h, hs]; norm_num)
  · interval_cases m <;>
      norm_num [multiplier, mirrorMultiplier, Complex.ext_iff, pow_two, Complex.inv_re,
        Complex.inv_im, Complex.normSq_apply] at h

/-- The solid torus of the screw motion by `1 + i` is not conjugate to its mirror image: the
trace of a Möbius transformation, up to sign, is unchanged by conjugation in `PSL(2, ℂ)`. -/
theorem not_isConjugate_screw :
    ¬ (screwStructure multiplier normSq_multipliers.1).IsConjugate
      (screwStructure mirrorMultiplier normSq_multipliers.2) := by
  rintro ⟨g, hg⟩
  have hmem : moebius (diagonalMatrix mirrorMultiplier) ∈
      (screwStructure mirrorMultiplier normSq_multipliers.2).Γ := Subgroup.mem_zpowers _
  rw [hg] at hmem
  obtain ⟨γ, ⟨n, rfl⟩, e⟩ := hmem
  rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e
  beta_reduce at e
  rw [← map_zpow, ← map_zpow] at e
  have := trace_eq_or_of_moebius_eq_conj e.symm
  simp only [Matrix.trace_fin_two, diagonalMatrix_apply, Units.val_zpow_eq_zpow_val] at this
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
    Matrix.cons_val_fin_one] at this
  obtain ⟨h1, h2⟩ := trace_power_ne n
  rcases this with h | h
  · exact h1 h
  · exact h2 h

open FiniteTypeFoundations.LocalDegree

/-- The edge vectors from the vertex `0` of an ordered tetrahedron, as the columns of a matrix. -/
noncomputable def edgeMatrix (v : Fin 4 → E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => v j.succ i - v 0 i

/-- The straight tetrahedron with given ordered vertices. -/
noncomputable def straight (v : Fin 4 → E3) (x : stdSimplex ℝ (Fin 4)) : E3 :=
  ∑ i, x.1 i • v i

theorem straight_toStdSimplex (v : Fin 4 → E3) (u : openSimplex) :
    straight v (openSimplex.toStdSimplex u) =
      v 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) (edgeMatrix v) (u.1 - 0) := by
  ext i
  simp [straight, openSimplex.toStdSimplex, edgeMatrix, Fin.sum_univ_succ, Matrix.mulVec,
    dotProduct]
  ring

theorem det_toEuclideanCLM (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).det = M.det := by
  rw [ContinuousLinearMap.det]
  exact LinearMap.det_toLin _ _

/-- **The sign of a straight tetrahedron is the sign of the determinant of its edge vectors.** -/
theorem simplexSign_straight (v : Fin 4 → E3) (hv : (edgeMatrix v).det ≠ 0) :
    simplexSign (straight v) = (SignType.sign (edgeMatrix v).det : ℤ) := by
  set L := Matrix.toEuclideanCLM (𝕜 := ℝ) (edgeMatrix v) with hL
  have hdet : L.det ≠ 0 := by rwa [hL, det_toEuclideanCLM]
  have hm : Set.EqOn (simplexMap (straight v)) (fun x => v 0 + L (x - 0)) openSimplex := by
    intro u hu
    rw [simplexMap, dif_pos hu]
    exact straight_toStdSimplex v ⟨u, hu⟩
  have hinj : Function.Injective fun x => v 0 + L (x - 0) := fun x y h => by
    simpa using (L.toContinuousLinearEquivOfDetNeZero hdet).injective (add_left_cancel h)
  have hc : ContinuousOn (simplexMap (straight v)) openSimplex :=
    ContinuousOn.congr (f := fun x => v 0 + L (x - 0)) (by fun_prop) hm
  have hi : Set.InjOn (simplexMap (straight v)) openSimplex := fun x hx y hy h =>
    hinj (by rwa [hm hx, hm hy] at h)
  obtain ⟨hd, hdeg⟩ := carries_simplexSign hc hi
  have hu := openSimplex_spec.2
  have ha := carries_affine hdet 0 (v 0) !₂[1 / 4, 1 / 4, 1 / 4]
  rw [det_toEuclideanCLM] at ha
  refine degree_unique hd ?_ (hdeg _ hu)
    (ha.congr (Filter.eventuallyEq_of_mem (isOpen_openSimplex.mem_nhds hu) hm.symm))
  rcases lt_or_gt_of_ne hv with h | h <;> simp [h]

/-- **The sign is that of an ideal tetrahedron.**  A straight tetrahedron that stands over the
points `z₀, z₁, z₂` of `ℂ` with its fourth vertex at a height above `z₀` is positive exactly when
the ideal tetrahedron with vertices `z₀, z₁, z₂, ∞` has its shape in the upper half plane. -/
theorem simplexSign_ideal (z₀ z₁ z₂ : ℂ) (h : ((z₂ - z₁) / (z₂ - z₀)).im ≠ 0) {T : ℝ}
    (hT : 0 < T) :
    simplexSign (straight
        ![!₂[z₀.re, z₀.im, 0], !₂[z₁.re, z₁.im, 0], !₂[z₂.re, z₂.im, 0], !₂[z₀.re, z₀.im, T]]) = 1 ↔
      0 < (PreBloch.crossRatio (z₀ : OnePoint ℂ) (z₁ : OnePoint ℂ) (z₂ : OnePoint ℂ)
        OnePoint.infty).im := by
  set v : Fin 4 → E3 :=
    ![!₂[z₀.re, z₀.im, 0], !₂[z₁.re, z₁.im, 0], !₂[z₂.re, z₂.im, 0], !₂[z₀.re, z₀.im, T]]
  have hne : z₂ - z₀ ≠ 0 := fun e => h (by simp [e])
  have hn : (0 : ℝ) < Complex.normSq (z₂ - z₀) := Complex.normSq_pos.2 hne
  have hdet : (edgeMatrix v).det =
      T * Complex.normSq (z₂ - z₀) * ((z₂ - z₁) / (z₂ - z₀)).im := by
    rw [Complex.div_im, Matrix.det_fin_three]
    field_simp
    simp [edgeMatrix, v, Complex.normSq_apply]
    ring
  have hne' : (edgeMatrix v).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero hT.ne' hn.ne') h
  have hcr : PreBloch.crossRatio (z₀ : OnePoint ℂ) (z₁ : OnePoint ℂ) (z₂ : OnePoint ℂ)
      OnePoint.infty = (z₂ - z₁) / (z₂ - z₀) := by
    simp [PreBloch.crossRatio, PreBloch.det, PreBloch.coord]
  rw [simplexSign_straight v hne', hcr, hdet]
  rcases lt_or_gt_of_ne h with h' | h'
  · have : T * Complex.normSq (z₂ - z₀) * ((z₂ - z₁) / (z₂ - z₀)).im < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hT hn) h'
    simp [this, h'.not_gt]
  · have : 0 < T * Complex.normSq (z₂ - z₀) * ((z₂ - z₁) / (z₂ - z₀)).im := by positivity
    simp [this, h']

/-- Exchanging the vertices `1` and `2` changes the sign. -/
theorem simplexSign_straight_swap (v : Fin 4 → E3) (hv : (edgeMatrix v).det ≠ 0) :
    simplexSign (straight (v ∘ Equiv.swap 1 2)) = -simplexSign (straight v) := by
  have e : (edgeMatrix (v ∘ Equiv.swap 1 2)).det = -(edgeMatrix v).det := by
    simp [Matrix.det_fin_three, edgeMatrix, Equiv.swap_apply_def]
    ring
  rw [simplexSign_straight _ (by rwa [e, neg_ne_zero]), simplexSign_straight _ hv, e,
    Left.sign_neg, SignType.coe_neg]

/-- **A curved tetrahedron has the sign of its Jacobian determinant**, at any interior point where
this is not zero. Every singular tetrahedron of `ℝ³` is of the form `F ∘ standard 0`. -/
theorem simplexSign_comp_standard {F : E3 → E3} (hc : ContinuousOn F openSimplex)
    (hi : Set.InjOn F openSimplex) {u : E3} (hu : u ∈ openSimplex) {L : E3 →L[ℝ] E3}
    (hL : HasFDerivAt F L u) (hd : L.det ≠ 0) :
    simplexSign (fun x => F (standard 0 x)) = (SignType.sign L.det : ℤ) := by
  have hm : Set.EqOn (simplexMap fun x => F (standard 0 x)) F openSimplex := fun v hv => by
    rw [simplexMap, dif_pos hv, standard_toStdSimplex]
  obtain ⟨hs, hdeg⟩ := carries_simplexSign (hc.congr hm) (hi.congr hm.symm)
  refine degree_unique hs ?_ (hdeg u hu)
    ((carries_of_hasFDerivAt isOpen_openSimplex hc hi hu hL hd).congr
      (Filter.eventuallyEq_of_mem (isOpen_openSimplex.mem_nhds hu) hm.symm))
  rcases lt_or_gt_of_ne hd with h | h <;> simp [h]

/-- A curved tetrahedron: the shear `(a, b, c) ↦ (a, b, c - 2 a b)` of the straight one with the
vertices `0`, `(1, 0, 0)`, `(0, 1, 0)` and `(1, 1, 1)`. -/
noncomputable def curved (x : stdSimplex ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x.1 1 + x.1 3, x.1 2 + x.1 3, x.1 3 - 2 * ((x.1 1 + x.1 3) * (x.1 2 + x.1 3))]

/-- **The vertices do not decide the sign.** The curved tetrahedron is positive, although the
straight one with the same vertices is negative. -/
theorem simplexSign_curved : simplexSign curved = 1 ∧
    simplexSign (straight fun i => curved (stdSimplex.vertex i)) = -1 := by
  constructor
  · let F : E3 → E3 := fun v =>
      !₂[v 0 + v 2, v 1 + v 2, v 2 - 2 * ((v 0 + v 2) * (v 1 + v 2))]
    have hF : curved = fun x => F (standard 0 x) := by
      funext x
      ext i
      fin_cases i <;> simp [curved, F, standard]
    have hi : Function.Injective F := fun v w h => by
      have h0 : v 0 + v 2 = w 0 + w 2 := congrArg (fun v : E3 => v 0) h
      have h1 : v 1 + v 2 = w 1 + w 2 := congrArg (fun v : E3 => v 1) h
      have h2 : v 2 - 2 * ((v 0 + v 2) * (v 1 + v 2)) = w 2 - 2 * ((w 0 + w 2) * (w 1 + w 2)) :=
        congrArg (fun v : E3 => v 2) h
      rw [h0, h1] at h2
      ext i
      fin_cases i <;> simp <;> linarith
    set u : E3 := !₂[1 / 4, 1 / 4, 1 / 4]
    set J : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 1; -1, -1, -1]
    have hJ : HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) J) u := by
      refine HasStrictFDerivAt.hasFDerivAt ((hasStrictFDerivAt_piLp 2).2 fun i => ?_)
      have h0 := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 u (0 : Fin 3)
      have h1 := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 u (1 : Fin 3)
      have h2 := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 u (2 : Fin 3)
      fin_cases i
      · refine (h0.add h2).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
        simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
        simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · refine (h2.sub (((h0.add h2).mul (h1.add h2)).const_mul 2)).congr_fderiv
          (ContinuousLinearMap.ext fun w => ?_)
        simp [J, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
    have hd : J.det = 1 := by simp [J, Matrix.det_fin_three]
    rw [hF, simplexSign_comp_standard (F := F) (by fun_prop) hi.injOn openSimplex_spec.2 hJ
      (by rw [det_toEuclideanCLM, hd]; exact one_ne_zero), det_toEuclideanCLM, hd]
    simp
  · have hd : (edgeMatrix fun i => curved (stdSimplex.vertex i)).det = -1 := by
      simp [Matrix.det_fin_three, edgeMatrix, curved]
      norm_num
    rw [simplexSign_straight _ (by rw [hd]; norm_num), hd]
    simp

/-- **The signed sum is a cycle.** In a triangulation of an oriented hyperbolic manifold, with the
cusps filled in by points, the signs of the lifted tetrahedra are those of an orientation: they
are `1` or `-1`, and the two sides of each triangle cancel in the boundary of the signed sum. -/
theorem simplexSign_lift_partner {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (D : AdmissibleData Γ) (ε : Fin D.gluing.numTet → ℤ)
    (hε : ∀ t, ε t = simplexSign fun x => (D.idealization.lift t x).coordinates) :
    (∀ t, ε t = 1 ∨ ε t = -1) ∧ ∀ a : Fin D.gluing.numTet × Fin 4,
      ε a.1 * (-1) ^ (a.2 : ℕ) +
        ε (D.gluing.partner a).1 * (-1) ^ ((D.gluing.partner a).2 : ℕ) = 0 := by
  obtain rfl : ε = D.sign := funext hε
  exact ⟨D.isOrientation_sign.1, fun a => by rw [D.isOrientation_sign.2 a]; ring⟩

/-- A map of hyperbolic space has degree one near a point where it is injective. -/
theorem carries_of_locally {f : UpperHalfSpace → UpperHalfSpace} {p : UpperHalfSpace}
    {U : Set E3} (hU : IsOpen U) (hp : p.coordinates ∈ U)
    (h : PreservesStandardOrientation (coordMap f) U) :
    Carries stdClass stdClass (coordMap f) p.coordinates := by
  obtain ⟨hc, hi⟩ := h.continuousOn_injOn hU
  exact (preservesStandardOrientation_iff hU hc hi).1 h _ hp

/-- **The choice of the lift is harmless.**  If some lift shows that a map preserves orientation,
every continuous lift of it preserves the standard orientation near every point. -/
theorem preserves_of_lift {Y : Type*} [TopologicalSpace Y]
    (T : CompleteStructure Y) (h : X → Y) (hp : S.PreservesOrientation T h)
    (g : C(UpperHalfSpace, UpperHalfSpace)) (hg : ∀ p, T.proj (g p) = h (S.proj p))
    (p : UpperHalfSpace) : ∃ U ⊆ Set.range UpperHalfSpace.coordinates, IsOpen U ∧
      p.coordinates ∈ U ∧ PreservesStandardOrientation (coordMap g) U := by
  obtain ⟨f, hf, hpos, -, hT⟩ := hp
  obtain ⟨γ, hγ, he⟩ := (CompleteStructure.proj_eq_proj_iff T).1 ((hg p).trans (hf p).symm)
  have : SimplyConnectedSpace UpperHalfSpace := inferInstance
  have hgf : (g : UpperHalfSpace → UpperHalfSpace) = fun q => γ (f q) :=
    T.proj_isCoveringMap.eq_of_comp_eq g.continuous (γ.continuous.comp f.continuous)
      (funext fun q => by
        show T.proj (g q) = T.proj (γ (f q))
        rw [hg, ← hf]
        exact ((CompleteStructure.proj_eq_proj_iff T).2 ⟨γ, hγ, rfl⟩).symm) p he.symm
  obtain ⟨A, rfl⟩ := hT hγ
  obtain ⟨U, hUr, hU, hpU, hU'⟩ := hpos p
  change PreservesStandardOrientation (coordMap f) U at hU'
  obtain ⟨hc, hi⟩ := hU'.continuousOn_injOn hU
  obtain ⟨hAc, hAi⟩ := continuousOn_injOn_coordMap (moebius A).continuous (moebius A).injective
  have hm : Set.MapsTo (coordMap f) U (Set.range UpperHalfSpace.coordinates) := fun v hv => by
    obtain ⟨q, rfl⟩ := hUr hv
    exact ⟨_, (coordMap_apply f q).symm⟩
  have heq : Set.EqOn (coordMap g) (coordMap (moebius A) ∘ coordMap f) U := fun v hv => by
    obtain ⟨q, rfl⟩ := hUr hv
    simp [coordMap_apply, hgf]
  refine ⟨U, hUr, hU, hpU, (preservesStandardOrientation_iff hU ((hAc.comp hc hm).congr heq)
    ((hAi.comp hi hm).congr heq.symm)).2 fun v hv => ?_⟩
  obtain ⟨q, hq⟩ := hm hv
  have hA := carries_moebius A q
  rw [hq] at hA
  exact (((preservesStandardOrientation_iff hU hc hi).1 hU' v hv).comp hA).congr
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hv) heq.symm)

/-- **Composites preserve orientation.** -/
theorem preservesOrientation_comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (T : CompleteStructure Y) (R : CompleteStructure Z) (h : X → Y) (k : Y → Z)
    (h₁ : S.PreservesOrientation T h) (h₂ : T.PreservesOrientation R k) :
    S.PreservesOrientation R (k ∘ h) := by
  obtain ⟨f, hf, hfp, hS, -⟩ := h₁
  obtain ⟨g, hg, hgp, -, hR⟩ := h₂
  refine ⟨g.comp f, fun p => ?_, fun p => ?_, hS, hR⟩
  · simp [hg, hf]
  obtain ⟨U, hUr, hU, hpU, hU'⟩ := hfp p
  obtain ⟨V, hVr, hV, hpV, hV'⟩ := hgp (f p)
  change PreservesStandardOrientation (coordMap f) U at hU'
  change PreservesStandardOrientation (coordMap g) V at hV'
  obtain ⟨hfc, hfi⟩ := hU'.continuousOn_injOn hU
  obtain ⟨hgc, hgi⟩ := hV'.continuousOn_injOn hV
  have hW : IsOpen (U ∩ coordMap f ⁻¹' V) := hfc.isOpen_inter_preimage hU hV
  have heq : Set.EqOn (coordMap (g ∘ f)) (coordMap g ∘ coordMap f) (U ∩ coordMap f ⁻¹' V) := by
    intro v hv
    obtain ⟨q, rfl⟩ := hUr hv.1
    simp [coordMap_apply]
  refine ⟨U ∩ coordMap f ⁻¹' V, Set.inter_subset_left.trans hUr, hW,
    ⟨hpU, by simpa [coordMap_apply] using hpV⟩, ?_⟩
  refine (preservesStandardOrientation_iff hW
    ((hgc.comp (hfc.mono Set.inter_subset_left) fun v hv => hv.2).congr heq)
    (fun x hx y hy e => hfi hx.1 hy.1 (hgi hx.2 hy.2 (by rwa [heq hx, heq hy] at e)))).2
    fun v hv => ?_
  have h₁ := (preservesStandardOrientation_iff hU hfc hfi).1 hU' v hv.1
  have h₂ := (preservesStandardOrientation_iff hV hgc hgi).1 hV' _ hv.2
  exact (h₁.comp h₂).congr (Filter.eventuallyEq_of_mem (hW.mem_nhds hv) heq.symm)

/-- The map `(z, t) ↦ (exp z, t)`, a local homeomorphism that is not injective. -/
noncomputable def expMap : C(UpperHalfSpace, UpperHalfSpace) :=
  ⟨fun p => UpperHalfSpace.mk (Complex.exp p.z) p.t p.t_pos, by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Complex.continuous_exp.comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_snd.comp continuous_subtype_val⟩

theorem expMap_apply (p : UpperHalfSpace) :
    expMap p = UpperHalfSpace.mk (Complex.exp p.z) p.t p.t_pos :=
  rfl

/-- It preserves orientation near every point. -/
theorem expMap_preserves (p : UpperHalfSpace) :
    ∃ U ⊆ Set.range UpperHalfSpace.coordinates, IsOpen U ∧ p.coordinates ∈ U ∧
      PreservesStandardOrientation (coordMap expMap) U := by
  let G : E3 → E3 := fun v =>
    !₂[Real.exp (v 0) * Real.cos (v 1), Real.exp (v 0) * Real.sin (v 1), v 2]
  let U : Set E3 := Set.range UpperHalfSpace.coordinates ∩ {v | |v 1 - p.z.im| < Real.pi}
  have hU : IsOpen U := isOpenEmbedding_coordinates.isOpen_range.inter
    (isOpen_lt (by fun_prop) continuous_const)
  have hG : Set.EqOn (coordMap expMap) G (Set.range UpperHalfSpace.coordinates) := by
    rintro _ ⟨q, rfl⟩
    rw [coordMap_apply]
    ext i
    fin_cases i <;>
      simp [G, expMap_apply, UpperHalfSpace.coordinates, Complex.exp_re, Complex.exp_im]
  have hcG : Continuous G := by fun_prop
  have hiG : Set.InjOn G U := by
    rintro x ⟨-, hx⟩ y ⟨-, hy⟩ e
    have e0 := congrArg (fun v => v 0) e
    have e1 := congrArg (fun v => v 1) e
    have e2 := congrArg (fun v => v 2) e
    simp [G] at e0 e1 e2
    have hc : Complex.exp ⟨x 0, x 1⟩ = Complex.exp ⟨y 0, y 1⟩ :=
      Complex.ext (by simpa [Complex.exp_re] using e0) (by simpa [Complex.exp_im] using e1)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
    have hre := congrArg Complex.re hn
    have him := congrArg Complex.im hn
    simp at hre him
    have hx' := abs_lt.1 (show |x 1 - p.z.im| < Real.pi from hx)
    have hy' := abs_lt.1 (show |y 1 - p.z.im| < Real.pi from hy)
    have hn0 : n = 0 := by
      rw [← Int.abs_lt_one_iff]
      have : |(n : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> nlinarith [Real.pi_pos]
      exact_mod_cast this
    subst hn0
    simp at him
    ext i
    fin_cases i
    exacts [hre, him, e2]
  refine ⟨U, Set.inter_subset_left, hU, ⟨⟨p, rfl⟩, by
    simp [UpperHalfSpace.coordinates, Real.pi_pos]⟩, ?_⟩
  refine (preservesStandardOrientation_iff hU
    (hcG.continuousOn.congr (hG.mono Set.inter_subset_left))
    fun x hx y hy e => hiG hx hy (by rwa [hG hx.1, hG hy.1] at e)).2 fun v hv => ?_
  have hJ : HasFDerivAt G (Matrix.toEuclideanCLM (𝕜 := ℝ)
      !![Real.exp (v 0) * Real.cos (v 1), -(Real.exp (v 0) * Real.sin (v 1)), 0;
         Real.exp (v 0) * Real.sin (v 1), Real.exp (v 0) * Real.cos (v 1), 0;
         0, 0, 1]) v := by
    refine HasStrictFDerivAt.hasFDerivAt ((hasStrictFDerivAt_piLp 2).2 fun i => ?_)
    have h0 := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 v (0 : Fin 3)
    have h1 := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 v (1 : Fin 3)
    have h2 := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 v (2 : Fin 3)
    fin_cases i
    · refine (h0.exp.mul h1.cos).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · refine (h0.exp.mul h1.sin).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hd : 0 < (Matrix.toEuclideanCLM (𝕜 := ℝ)
      !![Real.exp (v 0) * Real.cos (v 1), -(Real.exp (v 0) * Real.sin (v 1)), 0;
         Real.exp (v 0) * Real.sin (v 1), Real.exp (v 0) * Real.cos (v 1), 0;
         0, 0, 1]).det := by
    rw [det_toEuclideanCLM, Matrix.det_fin_three]
    simp
    nlinarith [Real.sin_sq_add_cos_sq (v 1), Real.exp_pos (v 0),
      mul_pos (Real.exp_pos (v 0)) (Real.exp_pos (v 0))]
  have h := carries_of_hasFDerivAt hU hcG.continuousOn hiG hv hJ hd.ne'
  rw [sign_pos hd, SignType.coe_one, one_smul] at h
  exact h.congr (Filter.eventuallyEq_of_mem (hU.mem_nhds hv)
    (hG.mono Set.inter_subset_left).symm)

/-- An orientation-preserving local homeomorphism need not have an injective lift: on hyperbolic
space with the trivial group `(z, t) ↦ (exp z, t)` preserves orientation. -/
theorem preservesOrientation_expMap : ∀ {Y : Type} [TopologicalSpace Y] (T : CompleteStructure Y),
    T.Γ = ⊥ → ∀ h : Y → Y, (∀ p, h (T.proj p) = T.proj (expMap p)) →
      T.PreservesOrientation T h :=
  fun T hT h hh => ⟨expMap, fun p => (hh p).symm, expMap_preserves, isOriented_of_eq_bot T hT,
    isOriented_of_eq_bot T hT⟩

end SimplexSignSanity

namespace Supplements.SimplexSign

open _root_.Hyperbolic

/-- **The groups of the source.** A space with a complete hyperbolic structure is an orientable
3-manifold exactly when the group of the structure is that of the Möbius transformations of a
discrete subgroup of `SL(2, ℂ)` without elliptic elements, those with a real trace of absolute value
less than `2`. -/
theorem nonempty_orientation_iff {X : Type} [TopologicalSpace X] (S : CompleteStructure X) :
    Nonempty (TopManifold.Orientation 3 X) ↔
      ∃ G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ), DiscreteTopology G ∧
        (∀ g ∈ G, ¬ ((g 0 0 + g 1 1).im = 0 ∧ |(g 0 0 + g 1 1).re| < 2)) ∧
        S.Γ = G.map moebius :=
  Supplements.Hyperbolic.nonempty_orientation_iff_exists_discrete S

end Supplements.SimplexSign
