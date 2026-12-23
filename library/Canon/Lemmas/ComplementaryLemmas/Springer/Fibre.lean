import Canon.AlgebraicGeometry.FlagVariety.Springer
import Canon.Lemmas.ComplementaryLemmas.Springer.GlTwo
import Canon.Lemmas.ComplementaryLemmas.Springer.RegularNilpotent

/-!
# The fibres of the Springer resolution of `GL₂(ℂ)`

The fibre over zero is the projective line, and the fibre over another nilpotent matrix is a point.
Over a small neighbourhood of such a matrix the resolution of all matrices has the homology of the
fibre.
-/

open Matrix Topology FlagVariety

noncomputable section

namespace ComplementaryLemmas.Springer

/-- The Weyl group acts by its sign, that is, by `1` and `-1`. -/
def signRep (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Representation R
    (Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)) ⧸
      torus.subgroupOf (Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)))) M :=
  (Algebra.lsmul R R M).toMonoidHom.comp ((Int.castRingHom R : ℤ →* R).comp
    ((Units.coeHom ℤ).comp sign))

theorem signRep_apply (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (n : Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ))) (hn : (n : GL (Fin 2) ℂ) ∉ torus)
    (c : M) : signRep R M n c = -c := by
  classical
  have h : sign n = -1 := if_neg hn
  change (((sign n : ℤˣ) : ℤ) : R) • c = -c
  rw [h]
  simp

theorem map_signRep {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (w) (c : M) : f (signRep R M w c) = signRep R N w (f c) :=
  f.map_smul _ c

/-- Zero has a neighbourhood which stays in a given one when it is shrunk. -/
theorem exists_nhd_zero {V : Set GlTwo} (hV : IsOpen V) (h0 : 0 ∈ V) :
    ∃ U ⊆ V, IsOpen U ∧ 0 ∈ U ∧ ∀ y ∈ U, ∀ t : unitInterval, GlTwo.mk ((t : ℝ) • y.mat) ∈ V := by
  have hc : Continuous fun p : unitInterval × GlTwo => GlTwo.mk ((p.1 : ℝ) • p.2.mat) :=
    GlTwo.continuous_mk ((continuous_subtype_val.comp continuous_fst).smul
      (GlTwo.continuous_mat.comp continuous_snd))
  obtain ⟨u, U, -, hU, hu, hU0, h⟩ := generalized_tube_lemma (isCompact_univ (X := unitInterval))
    (isCompact_singleton (x := (0 : GlTwo))) (hV.preimage hc) (by
      rintro ⟨t, y⟩ ⟨-, hy⟩
      rw [Set.mem_singleton_iff] at hy
      subst hy
      change GlTwo.mk ((t : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ V
      rwa [smul_zero])
  have h1 : ∀ y ∈ U, ∀ t : unitInterval, GlTwo.mk ((t : ℝ) • y.mat) ∈ V := fun y hy t =>
    h (Set.mk_mem_prod (hu (Set.mem_univ t)) hy)
  refine ⟨U, fun y hy => ?_, hU, hU0 rfl, h1⟩
  have := h1 y hy 1
  rwa [Set.Icc.coe_one, one_smul] at this

/-- A map to the resolution over a star-shaped neighbourhood of zero is homotopic to the map with
the same lines over zero. -/
theorem map_eq_zero_section {X : Type} [TopologicalSpace X] {V : Set GlTwo}
    (κ : C(FlagVariety borel, ↥(springerResolution borel borelAlgebra V)))
    (hκ : ∀ a, (κ a : FlagVariety borel × GlTwo) = (a, 0))
    (pr : C(↥(springerResolution borel borelAlgebra V), FlagVariety borel))
    (hpr : ∀ y, pr y = y.1.1) (f : C(X, ↥(springerResolution borel borelAlgebra V)))
    (hf : ∀ x, ∀ t : unitInterval, GlTwo.mk ((t : ℝ) • (f x).1.2.mat) ∈ V) (i : ℕ)
    (z : (TopCat.singularHomology ℤ i).obj (TopCat.of X)) :
    (TopCat.singularHomology ℤ i).map (TopCat.ofHom f) z =
      (TopCat.singularHomology ℤ i).map (TopCat.ofHom κ)
        ((TopCat.singularHomology ℤ i).map (TopCat.ofHom (pr.comp f)) z) := by
  have h : (κ.comp (pr.comp f)).Homotopic f := ⟨{
    toFun := fun y => ⟨((f y.2).1.1, GlTwo.mk ((y.1 : ℝ) • (f y.2).1.2.mat)), by
      obtain ⟨⟨g, hg, h⟩, -⟩ := (f y.2).2
      refine ⟨⟨g, hg, ?_⟩, hf y.2 y.1⟩
      have h' : (((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * (f y.2).1.2.mat *
        (g⁻¹⁻¹ : GL (Fin 2) ℂ)) 1 0 = 0 := h
      change (((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * ((y.1 : ℝ) • (f y.2).1.2.mat) *
        (g⁻¹⁻¹ : GL (Fin 2) ℂ)) 1 0 = 0
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, h', smul_zero]⟩
    continuous_toFun := by
      have h1 : Continuous fun y : unitInterval × X => (f y.2).1 :=
        continuous_subtype_val.comp (f.continuous.comp continuous_snd)
      exact ((continuous_fst.comp h1).prodMk (GlTwo.continuous_mk
        ((continuous_subtype_val.comp continuous_fst).smul
          (GlTwo.continuous_mat.comp (continuous_snd.comp h1))))).subtype_mk _
    map_zero_left := fun y => Subtype.ext (by
      change ((f y).1.1, GlTwo.mk ((0 : ℝ) • (f y).1.2.mat)) = (κ (pr (f y))).1
      rw [hκ, hpr, zero_smul]
      rfl)
    map_one_left := fun y => Subtype.ext (by
      change ((f y).1.1, GlTwo.mk ((1 : ℝ) • (f y).1.2.mat)) = (f y).1
      rw [one_smul]) }⟩
  rw [← map_comp_apply]
  exact (map_eq_of_homotopic i h z).symm

/-- Maps to the resolution over a small neighbourhood of a nilpotent matrix that is not zero are
homotopic. -/
theorem exists_nhd_nilpotent {x : GlTwo} (hx : x ∈ nilpotentCone) (hx0 : x ≠ 0) {V : Set GlTwo}
    (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ U ⊆ V, IsOpen U ∧ x ∈ U ∧ ∀ {X : Type} [TopologicalSpace X]
      (f g : C(X, ↥(springerResolution borel borelAlgebra V))),
      (∀ y, (f y).1.2 ∈ U) → (∀ y, (g y).1.2 ∈ U) → f.Homotopic g := by
  obtain ⟨U, hUV, hU, hxU, hc⟩ := exists_contractibleSpace_pairs mem_borel (x := x.mat) hx
    (fun h => hx0 (GlTwo.ext h)) ((hV.preimage (GlTwo.continuous_mk continuous_id)).mem_nhds hxV)
  refine ⟨GlTwo.mat ⁻¹' U, fun y hy => hUV hy, hU.preimage GlTwo.continuous_mat, hxU,
    fun {X} _ f g hf hg => ?_⟩
  have he : ∀ (k : GL (Fin 2) ℂ) (y : GlTwo), k⁻¹ • y ∈ borelAlgebra ↔
      (((k⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * y.mat * k) 1 0 = 0 := fun k y => by
    change (((k⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * y.mat *
      (k⁻¹⁻¹ : GL (Fin 2) ℂ)) 1 0 = 0 ↔ _
    rw [inv_inv]
  let ι : C(pairs borel U, ↥(springerResolution borel borelAlgebra V)) :=
    ⟨fun y => ⟨(y.1.1, ⟨y.1.2⟩), by
      obtain ⟨hy, k, hk, h⟩ := y.2
      exact ⟨⟨k, hk, (he k _).2 h⟩, hUV hy⟩⟩, by
      exact ((continuous_fst.comp continuous_subtype_val).prodMk (GlTwo.continuous_mk
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  let l : ∀ f : C(X, ↥(springerResolution borel borelAlgebra V)), (∀ y, (f y).1.2.mat ∈ U) →
      C(X, pairs borel U) := fun f hf =>
    ⟨fun y => ⟨((f y).1.1, (f y).1.2.mat), hf y, by
      obtain ⟨⟨k, hk, h⟩, -⟩ := (f y).2
      exact ⟨k, hk, (he k _).1 h⟩⟩, by
      have h1 : Continuous fun y => (f y).1 := continuous_subtype_val.comp f.continuous
      exact ((continuous_fst.comp h1).prodMk
        (GlTwo.continuous_mat.comp (continuous_snd.comp h1))).subtype_mk _⟩
  obtain ⟨y0, hy0⟩ := id_nullhomotopic (pairs borel U)
  have h : ∀ f' : C(X, pairs borel U), f'.Homotopic (ContinuousMap.const X y0) := fun f' =>
    hy0.comp (ContinuousMap.Homotopic.refl f')
  exact (ContinuousMap.Homotopic.refl ι).comp ((h (l f hf)).trans (h (l g hg)).symm)

/-- A line preserved by a nilpotent matrix lies in its kernel. -/
theorem column_mem_ker {x : GlTwo} (hx : x ∈ nilpotentCone) {g : GL (Fin 2) ℂ}
    (hg : g⁻¹ • x ∈ borelAlgebra) :
    x.mat 0 0 * g 0 0 + x.mat 0 1 * g 1 0 = 0 ∧ x.mat 1 0 * g 0 0 + x.mat 1 1 * g 1 0 = 0 := by
  have h1 : x.mat 0 0 + x.mat 1 1 = 0 := by
    have := (isNilpotent_trace_of_isNilpotent hx).eq_zero
    rwa [trace_fin_two] at this
  have h2 : x.mat 0 0 * x.mat 1 1 - x.mat 0 1 * x.mat 1 0 = 0 := by
    obtain ⟨n, hn⟩ := hx
    have := congrArg det hn
    rw [det_pow, det_zero] at this
    rw [← det_fin_two]
    exact eq_zero_of_pow_eq_zero this
  have h3 : (((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * (x.mat * g)) 1 0 = 0 := by
    have : (((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * x.mat *
      (g⁻¹⁻¹ : GL (Fin 2) ℂ)) 1 0 = 0 := hg
    rwa [inv_inv, Matrix.mul_assoc] at this
  rw [inv_mul_apply_eq_zero_iff, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two] at h3
  constructor <;> refine (pow_eq_zero_iff two_ne_zero).1 ?_
  · linear_combination -x.mat 0 1 * h3 +
      (x.mat 0 0 * g 0 0 ^ 2 + x.mat 0 1 * g 0 0 * g 1 0) * h1 - g 0 0 ^ 2 * h2
  · linear_combination x.mat 1 0 * h3 +
      (x.mat 1 0 * g 0 0 * g 1 0 + x.mat 1 1 * g 1 0 ^ 2) * h1 - g 1 0 ^ 2 * h2

/-- A nilpotent matrix that is not zero preserves one line at most. -/
theorem subsingleton_fibre {x : GlTwo} (hx0 : x ≠ 0) :
    Subsingleton ↥{y : FlagVariety borel |
      (y, x) ∈ springerResolution borel borelAlgebra nilpotentCone} := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  obtain ⟨⟨g, hga, hg⟩, hx⟩ := a.2
  obtain ⟨⟨h, hhb, hh⟩, -⟩ := b.2
  obtain ⟨g0, g1⟩ := column_mem_ker hx hg
  obtain ⟨h0, h1⟩ := column_mem_ker hx hh
  refine hga.symm.trans (Eq.trans (QuotientGroup.eq.2 ((inv_mul_mem_iff mem_borel g h).2 ?_)) hhb)
  by_contra hD
  have hD' : g 0 0 * h 1 0 - h 0 0 * g 1 0 ≠ 0 := sub_ne_zero.2 hD
  refine hx0 (GlTwo.ext ?_)
  ext i j
  refine (mul_eq_zero.1 ?_).resolve_right hD'
  fin_cases i <;> fin_cases j
  · change x.mat 0 0 * _ = 0
    linear_combination h 1 0 * g0 - g 1 0 * h0
  · change x.mat 0 1 * _ = 0
    linear_combination g 0 0 * h0 - h 0 0 * g0
  · change x.mat 1 0 * _ = 0
    linear_combination h 1 0 * g1 - g 1 0 * h1
  · change x.mat 1 1 * _ = 0
    linear_combination g 0 0 * h1 - h 0 0 * g1

/-- The lines, as the fibre over zero. -/
def toZeroFibre : C(FlagVariety borel,
    ↥{y : FlagVariety borel | (y, 0) ∈ springerResolution borel borelAlgebra nilpotentCone}) where
  toFun a := ⟨a, ⟨a.out, QuotientGroup.out_eq' a, by
    rw [(GlTwo.smul_eq_zero_iff _ _).2 rfl]
    rfl⟩, IsNilpotent.zero⟩

/-- The lines that belong to the points of the fibre over zero. -/
def ofZeroFibre : C(↥{y : FlagVariety borel |
    (y, 0) ∈ springerResolution borel borelAlgebra nilpotentCone}, FlagVariety borel) where
  toFun := Subtype.val

theorem map_toZeroFibre (i : ℕ) (c) :
    (TopCat.singularHomology ℤ i).map (TopCat.ofHom toZeroFibre)
      ((TopCat.singularHomology ℤ i).map (TopCat.ofHom ofZeroFibre) c) = c := by
  rw [← map_comp_apply]
  exact map_id_apply i c

theorem map_ofZeroFibre (i : ℕ) (c) :
    (TopCat.singularHomology ℤ i).map (TopCat.ofHom ofZeroFibre)
      ((TopCat.singularHomology ℤ i).map (TopCat.ofHom toZeroFibre) c) = c := by
  rw [← map_comp_apply]
  exact map_id_apply i c

/-- The second homology of the fibre over zero has a class which is not its own negative. -/
theorem exists_ne_neg : ∃ c : (TopCat.singularHomology ℤ 2).obj (TopCat.of ↥{y : FlagVariety borel |
    (y, 0) ∈ springerResolution borel borelAlgebra nilpotentCone}), c ≠ -c := by
  obtain ⟨e⟩ := nonempty_homology_quotient_equiv mem_borel
  refine ⟨(TopCat.singularHomology ℤ 2).map (TopCat.ofHom toZeroFibre) (e.symm 1), fun h => ?_⟩
  have h1 := congrArg ((TopCat.singularHomology ℤ 2).map (TopCat.ofHom ofZeroFibre)) h
  rw [map_neg, map_ofZeroFibre] at h1
  have h2 := congrArg e h1
  rw [map_neg, e.apply_symm_apply] at h2
  omega

/-- The normaliser of the torus has an element outside the torus: the permutation matrix. -/
theorem exists_notMem_torus :
    ∃ n : Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)), (n : GL (Fin 2) ℂ) ∉ torus := by
  let s : GL (Fin 2) ℂ :=
    ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  have hs : s⁻¹ = s := rfl
  refine ⟨⟨s, Subgroup.mem_normalizer_iff.2 fun h => ?_⟩, fun h => one_ne_zero (α := ℂ) h.1⟩
  change h ∈ torus ↔ s * h * s⁻¹ ∈ torus
  rw [mem_torus, mem_torus, hs]
  simp [s, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  tauto

end ComplementaryLemmas.Springer
