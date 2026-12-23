/-
Tests for the finite-volume hyperbolic 3-manifolds up to isometry and the set of their classes.
-/
import Canon.Hyperbolic.ManifoldSpace
import Canon.Hyperbolic.FiniteVolume.Sanity
import Canon.Hyperbolic.Volume.Sanity
import Canon.Lemmas.Hyperbolic.ConjugateModel
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Knot.BorromeanVolume

/-!
# Tests for finite-volume hyperbolic 3-manifolds up to isometry

* Examples: the orbit space of the congruence subgroup of level `2 + i` of the Picard group, and
  the complement of the Borromean rings in the 3-sphere, are complete hyperbolic 3-manifolds of
  finite volume. Non-examples: hyperbolic 3-space itself, or any space homeomorphic to it, is not
  the space of such a manifold, and no such manifold has a trivial or a cyclic group. The
  manifolds whose groups preserve orientation are, up to homeomorphism, the spaces that carry a
  complete hyperbolic structure of finite volume.
* Isometry: two manifolds are isometric exactly when their groups are conjugate by an isometry of
  hyperbolic 3-space; manifolds with the same group are isometric; isometric manifolds are
  homeomorphic; the two examples are not isometric. The orbit space of the conjugate of the
  group of the first example by the dilation `(z, t) ↦ (z / 2, t / 2)` is a third manifold: its
  group is another group, since it contains the translation by `1 + i / 2`, and it is isometric
  to the first example.
* Volumes: the volume of a manifold is positive, the first example has volume `40 Λ(π/4)` and
  the second `16 Λ(π/4)`, for the Lobachevsky function `Λ`, the volume is multiplied by the index
  on passing to a subgroup of finite index, and it bounds the infimum `Hyperbolic.volume` of the
  volumes of the structures on the space of a manifold.
* The set `H`: two manifolds give the same point exactly when they are isometric, every point is
  the class of a manifold, the two examples are different points, and the first example and its
  conjugate, which are different manifolds, are one point.
-/

namespace Hyperbolic

open scoped ENNReal

namespace FiniteVolumeManifold

/-! ### Examples and non-examples of manifolds -/

/-- The orbit space of hyperbolic 3-space by the congruence subgroup of level `2 + i` of the
Picard group is a complete hyperbolic 3-manifold of finite volume. -/
noncomputable def picard : FiniteVolumeManifold where
  Carrier := MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace
  hyperbolicStructure := picardModel
  volume_lt_top := by
    rw [picardModel.volume_eq_forty_mul_lobachevsky_of_Γ_eq_isomGamma rfl]
    exact ENNReal.ofReal_lt_top

/-- The complement of the Borromean rings in the 3-sphere, with a complete hyperbolic structure
whose group is the Borromean group, is a complete hyperbolic 3-manifold of finite volume. -/
noncomputable def borromean : FiniteVolumeManifold where
  Carrier := ↥Knot.borromeanRings.complement
  hyperbolicStructure := Knot.exists_completeStructure_complement_borromeanRings_volume_eq.choose
  volume_lt_top := by
    rw [Knot.exists_completeStructure_complement_borromeanRings_volume_eq.choose_spec.2.1]
    exact ENNReal.ofReal_lt_top

/-- The group of the first example is the congruence subgroup. -/
theorem picard_Γ : picard.hyperbolicStructure.Γ = Picard.isomGamma :=
  rfl

/-- The group of the second example is the Borromean group. -/
theorem borromean_Γ : borromean.hyperbolicStructure.Γ = Borromean.group :=
  Knot.exists_completeStructure_complement_borromeanRings_volume_eq.choose_spec.1

/-- The orbit space of hyperbolic 3-space by the conjugate of the congruence subgroup of level
`2 + i` of the Picard group by the dilation `(z, t) ↦ (z / 2, t / 2)` is a complete hyperbolic
3-manifold of finite volume. -/
noncomputable def picardConj : FiniteVolumeManifold where
  Carrier := MulAction.orbitRel.Quotient
    (picardModel.Γ.map (MulAut.conj Picard.halve).toMonoidHom) UpperHalfSpace
  hyperbolicStructure := picardModel.conjugate Picard.halve
  volume_lt_top := by
    rw [CompleteStructure.conjugate_volume]
    exact picard.volume_lt_top

/-- The group of the third example is the conjugate of the congruence subgroup by the
dilation. -/
theorem picardConj_Γ :
    picardConj.hyperbolicStructure.Γ =
      Picard.isomGamma.map (MulAut.conj Picard.halve).toMonoidHom :=
  rfl

/-- The group of the third example is not the group of the first: it contains the translation by
`1 + i / 2`, and the congruence subgroup does not. -/
theorem picardConj_Γ_ne :
    picardConj.hyperbolicStructure.Γ ≠ picard.hyperbolicStructure.Γ :=
  Picard.map_conj_halve_isomGamma_ne

/-- The first and the third example are different manifolds. -/
theorem picard_ne_picardConj : picard ≠ picardConj := fun h =>
  picardConj_Γ_ne (congrArg (fun M : FiniteVolumeManifold => M.hyperbolicStructure.Γ) h).symm

/-- The group of a complete hyperbolic 3-manifold of finite volume is not trivial. -/
theorem Γ_ne_bot (M : FiniteVolumeManifold) : M.hyperbolicStructure.Γ ≠ ⊥ := fun h =>
  M.volume_lt_top.ne (M.hyperbolicStructure.volume_eq_top_of_Γ_eq_bot h)

/-- Hyperbolic 3-space is not a manifold of finite volume: no complete hyperbolic 3-manifold of
finite volume is homeomorphic to it. -/
theorem isEmpty_homeomorph_upperHalfSpace (M : FiniteVolumeManifold) :
    IsEmpty (M.Carrier ≃ₜ UpperHalfSpace) :=
  ⟨fun e => M.volume_lt_top.ne
    ((M.hyperbolicStructure.transport e.symm).volume_upperHalfSpace)⟩

/-- The group of a complete hyperbolic 3-manifold of finite volume is not cyclic: the orbit space
of hyperbolic 3-space by a cyclic group, such as a cusp of rank one or a tube about a geodesic,
has infinite volume. -/
theorem not_isCyclic_Γ (M : FiniteVolumeManifold) : ¬ IsCyclic M.hyperbolicStructure.Γ :=
  fun _ => M.volume_lt_top.ne M.hyperbolicStructure.volume_eq_top_of_isCyclic

/-- The orientable case gives back the spaces that carry a complete hyperbolic structure of
finite volume, `Hyperbolic.CarriesFiniteVolumeStructure`: a space carries such a structure
exactly when it is homeomorphic to a complete hyperbolic 3-manifold of finite volume whose group
consists of orientation-preserving isometries. -/
theorem carriesFiniteVolumeStructure_iff_exists_homeomorph (Y : Type) [TopologicalSpace Y] :
    CarriesFiniteVolumeStructure Y ↔ ∃ M : FiniteVolumeManifold,
      M.hyperbolicStructure.Γ ≤ orientationPreserving ∧ Nonempty (Y ≃ₜ M.Carrier) := by
  rw [carriesFiniteVolumeStructure_iff]
  constructor
  · rintro ⟨S, h1, h2⟩
    exact ⟨⟨Y, S, h2⟩, h1, ⟨Homeomorph.refl Y⟩⟩
  · rintro ⟨M, h1, ⟨e⟩⟩
    exact ⟨M.hyperbolicStructure.transport e, h1, M.volume_lt_top⟩

/-! ### Isometric manifolds -/

/-- Two complete hyperbolic 3-manifolds of finite volume are isometric exactly when the group of
the second is the conjugate of the group of the first by an isometry of hyperbolic 3-space. -/
theorem isometric_iff_exists_conj (M N : FiniteVolumeManifold) :
    M.Isometric N ↔ ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      N.hyperbolicStructure.Γ = M.hyperbolicStructure.Γ.map (MulAut.conj g).toMonoidHom := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨g, hg⟩ := M.hyperbolicStructure.exists_isometryEquiv_proj_comp_eq
      N.hyperbolicStructure he e.surjective
    exact ⟨g, CompleteStructure.Γ_eq_map_conj_of_proj_comp_eq _ _ e.injective hg⟩
  · rintro ⟨g, hg⟩
    obtain ⟨e, -, he⟩ := M.hyperbolicStructure.exists_equiv_of_Γ_eq_map_conj
      N.hyperbolicStructure g hg
    exact ⟨e, he⟩

/-- An isometry between two manifolds is covered by an isometry of hyperbolic 3-space. -/
theorem exists_isometryEquiv_of_isometry (M N : FiniteVolumeManifold)
    (e : M.Carrier ≃ N.Carrier)
    (he : ∀ x y, N.hyperbolicStructure.manifoldDist (e x) (e y) =
      M.hyperbolicStructure.manifoldDist x y) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      ∀ p, N.hyperbolicStructure.proj (g p) = e (M.hyperbolicStructure.proj p) :=
  M.hyperbolicStructure.exists_isometryEquiv_proj_comp_eq N.hyperbolicStructure he e.surjective

/-- Manifolds with the same group are isometric, whatever their spaces. -/
theorem isometric_of_Γ_eq (M N : FiniteVolumeManifold)
    (h : N.hyperbolicStructure.Γ = M.hyperbolicStructure.Γ) : M.Isometric N := by
  refine (isometric_iff_exists_conj M N).2 ⟨1, ?_⟩
  rw [h]
  ext γ
  simp

/-- A manifold is isometric to the manifold whose structure is carried along a homeomorphism to
another space. -/
theorem isometric_transport (M : FiniteVolumeManifold) {Y : Type} [TopologicalSpace Y]
    (e : Y ≃ₜ M.Carrier) :
    M.Isometric ⟨Y, M.hyperbolicStructure.transport e, M.volume_lt_top⟩ :=
  isometric_of_Γ_eq M _ rfl

/-- The first and the third example are isometric, although their groups differ: the dilation
conjugates the one group onto the other. -/
theorem isometric_picard_picardConj : picard.Isometric picardConj :=
  (isometric_iff_exists_conj picard picardConj).2 ⟨Picard.halve, rfl⟩

/-- Isometric manifolds have groups that are isomorphic. -/
theorem Isometric.nonempty_mulEquiv {M N : FiniteVolumeManifold} (h : M.Isometric N) :
    Nonempty (M.hyperbolicStructure.Γ ≃* N.hyperbolicStructure.Γ) := by
  obtain ⟨g, hg⟩ := (isometric_iff_exists_conj M N).1 h
  exact ⟨((MulAut.conj g).subgroupMap M.hyperbolicStructure.Γ).trans
    (MulEquiv.subgroupCongr hg.symm)⟩

/-- Isometric manifolds are homeomorphic. -/
theorem Isometric.nonempty_homeomorph {M N : FiniteVolumeManifold} (h : M.Isometric N) :
    Nonempty (M.Carrier ≃ₜ N.Carrier) := by
  obtain ⟨g, hg⟩ := (isometric_iff_exists_conj M N).1 h
  obtain ⟨e, he, -⟩ := M.hyperbolicStructure.exists_equiv_of_Γ_eq_map_conj
    N.hyperbolicStructure g hg
  have hM : Topology.IsQuotientMap M.hyperbolicStructure.proj :=
    M.hyperbolicStructure.proj_isOpenMap.isQuotientMap M.hyperbolicStructure.proj_continuous
      M.hyperbolicStructure.proj_surj
  have hN : Topology.IsQuotientMap N.hyperbolicStructure.proj :=
    N.hyperbolicStructure.proj_isOpenMap.isQuotientMap N.hyperbolicStructure.proj_continuous
      N.hyperbolicStructure.proj_surj
  have he' : ∀ q, e.symm (N.hyperbolicStructure.proj q) = M.hyperbolicStructure.proj (g⁻¹ q) :=
    fun q => by
      rw [Equiv.symm_apply_eq, he, IsometryEquiv.apply_inv_self]
  refine ⟨⟨e, ?_, ?_⟩⟩
  · refine hM.continuous_iff.2 ?_
    have : (e : M.Carrier → N.Carrier) ∘ M.hyperbolicStructure.proj =
        N.hyperbolicStructure.proj ∘ g := funext he
    change Continuous ((e : M.Carrier → N.Carrier) ∘ M.hyperbolicStructure.proj)
    rw [this]
    exact N.hyperbolicStructure.proj_continuous.comp g.continuous
  · refine hN.continuous_iff.2 ?_
    have : (e.symm : N.Carrier → M.Carrier) ∘ N.hyperbolicStructure.proj =
        M.hyperbolicStructure.proj ∘ (g⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) := funext he'
    change Continuous ((e.symm : N.Carrier → M.Carrier) ∘ N.hyperbolicStructure.proj)
    rw [this]
    exact M.hyperbolicStructure.proj_continuous.comp
      (g⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace).continuous

/-- The two examples are not isometric: their volumes `40 Λ(π/4)` and `16 Λ(π/4)` differ. -/
theorem not_isometric_picard_borromean : ¬ picard.Isometric borromean := fun h => by
  have h1 := h.volume_eq
  have h2 : picard.hyperbolicStructure.volume =
      ENNReal.ofReal (40 * lobachevsky (Real.pi / 4)) :=
    picardModel.volume_eq_forty_mul_lobachevsky_of_Γ_eq_isomGamma rfl
  have h3 : borromean.hyperbolicStructure.volume =
      ENNReal.ofReal (16 * lobachevsky (Real.pi / 4)) :=
    Knot.exists_completeStructure_complement_borromeanRings_volume_eq.choose_spec.2.1
  rw [h2, h3] at h1
  have h4 := (ENNReal.ofReal_eq_ofReal_iff
    (by linarith [forty_mul_lobachevsky_pi_div_four_bounds.1])
    (by linarith [Borromean.sixteen_mul_lobachevsky_pi_div_four_bounds.1])).1 h1
  linarith [forty_mul_lobachevsky_pi_div_four_bounds.1,
    Borromean.sixteen_mul_lobachevsky_pi_div_four_bounds.2]

/-! ### The volume of a manifold -/

/-- The volume of a complete hyperbolic 3-manifold of finite volume is positive. -/
theorem volume_pos (M : FiniteVolumeManifold) : 0 < M.hyperbolicStructure.volume :=
  M.hyperbolicStructure.volume_pos

/-- A computed value: a manifold whose group is the congruence subgroup of level `2 + i` of the
Picard group has volume `40 Λ(π/4)`. -/
theorem volume_of_Γ_eq_isomGamma (M : FiniteVolumeManifold)
    (h : M.hyperbolicStructure.Γ = Picard.isomGamma) :
    M.hyperbolicStructure.volume = ENNReal.ofReal (40 * lobachevsky (Real.pi / 4)) :=
  M.hyperbolicStructure.volume_eq_forty_mul_lobachevsky_of_Γ_eq_isomGamma h

/-- The volume of the first example is `40 Λ(π/4)`. -/
theorem volume_picard :
    picard.hyperbolicStructure.volume = ENNReal.ofReal (40 * lobachevsky (Real.pi / 4)) :=
  volume_of_Γ_eq_isomGamma picard rfl

/-- The volume of the third example is that of the first, `40 Λ(π/4)`. -/
theorem volume_picardConj :
    picardConj.hyperbolicStructure.volume = ENNReal.ofReal (40 * lobachevsky (Real.pi / 4)) :=
  isometric_picard_picardConj.volume_eq.symm.trans volume_picard

/-- A computed value: every complete hyperbolic structure of finite volume on the complement of
the Borromean rings in the 3-sphere has volume `16 Λ(π/4)`. -/
theorem volume_of_carrier_eq_complement_borromeanRings
    (S : CompleteStructure ↥Knot.borromeanRings.complement) (hS : S.volume < ⊤) :
    (⟨↥Knot.borromeanRings.complement, S, hS⟩ : FiniteVolumeManifold).hyperbolicStructure.volume =
      ENNReal.ofReal (16 * lobachevsky (Real.pi / 4)) :=
  Knot.volume_eq_of_completeStructure_complement_borromeanRings S

/-- The volume of the second example is `16 Λ(π/4)`. -/
theorem volume_borromean :
    borromean.hyperbolicStructure.volume = ENNReal.ofReal (16 * lobachevsky (Real.pi / 4)) :=
  volume_of_carrier_eq_complement_borromeanRings _ borromean.volume_lt_top

/-- The volume is multiplicative in finite coverings: if the group of `N` is a subgroup of finite
index `n` of the group of `M`, then the volume of `N` is `n` times the volume of `M`. -/
theorem volume_eq_relIndex_mul (M N : FiniteVolumeManifold)
    (hle : N.hyperbolicStructure.Γ ≤ M.hyperbolicStructure.Γ)
    (hfin : N.hyperbolicStructure.Γ.relIndex M.hyperbolicStructure.Γ ≠ 0) :
    N.hyperbolicStructure.volume =
      (N.hyperbolicStructure.Γ.relIndex M.hyperbolicStructure.Γ : ℝ≥0∞) *
        M.hyperbolicStructure.volume :=
  M.hyperbolicStructure.volume_eq_relIndex_mul N.hyperbolicStructure hle hfin

/-- The volume of a manifold bounds the hyperbolic volume of its space, the infimum of the
volumes of the complete hyperbolic structures on the space. -/
theorem volume_carrier_le (M : FiniteVolumeManifold) :
    Hyperbolic.volume M.Carrier ≤ M.hyperbolicStructure.volume :=
  volume_le M.hyperbolicStructure

end FiniteVolumeManifold

namespace ManifoldSpace

open FiniteVolumeManifold

/-! ### The set of isometry classes -/

/-- Two manifolds give the same point of `H` exactly when they are isometric. -/
theorem mk_eq_mk_iff (M N : FiniteVolumeManifold) : mk M = mk N ↔ M.Isometric N :=
  Quotient.eq

/-- Every point of `H` is the class of a manifold. -/
theorem mk_surjective : Function.Surjective mk :=
  Quotient.mk_surjective

/-- Two manifolds give the same point of `H` exactly when their groups are conjugate by an
isometry of hyperbolic 3-space. -/
theorem mk_eq_mk_iff_exists_conj (M N : FiniteVolumeManifold) :
    mk M = mk N ↔ ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      N.hyperbolicStructure.Γ = M.hyperbolicStructure.Γ.map (MulAut.conj g).toMonoidHom :=
  (mk_eq_mk_iff M N).trans (isometric_iff_exists_conj M N)

/-- The two examples are different points of `H`. -/
theorem mk_picard_ne_mk_borromean : mk picard ≠ mk borromean := fun h =>
  not_isometric_picard_borromean ((mk_eq_mk_iff _ _).1 h)

/-- The first and the third example, two different manifolds with different groups, are one
point of `H`. -/
theorem mk_picardConj : mk picardConj = mk picard :=
  ((mk_eq_mk_iff picard picardConj).2 isometric_picard_picardConj).symm

end ManifoldSpace

end Hyperbolic
