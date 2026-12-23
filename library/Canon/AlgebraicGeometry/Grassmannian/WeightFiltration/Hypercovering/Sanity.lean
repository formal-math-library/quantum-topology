/-
Tests for compactified hypercoverings.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Hypercovering
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Projective.Sanity
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Existence
import Canon.Models.FurtherNotions.CechHypercovering
import Canon.Models.FurtherNotions.DoubleCoverHypercovering
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.GroupTheory.CosetCover
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Tests for compactified hypercoverings

* The coordinate hyperplanes of a projective space, some or all of them, form a normal crossings
  divisor; for example two lines that cross in the plane.  A plane cubic that crosses itself is one,
  too.
* A variety with a normal crossings divisor is nonsingular, and the empty set is such a divisor.
  The whole variety is none, and neither are three lines through one point of the plane.
* The maps of a hypercovering to the variety are proper and come from a map of its realisation.
  Their fibres are Zariski closed, with the points over infinity, and the points over the variety
  are dense.
* A variety with finitely many points in level `0` is finite.  If the two faces of each point of
  level `1` agree, level `0` maps injectively to the variety.
* The projective line with its two ends is a hypercovering of the punctured line, the same in every
  level.  The three sides of a triangle in the plane give one of the triangle, in which a corner has
  `2 ^ (p + 1)` points in the level `p`.
* Every variety has hypercoverings with any number of levels.
* Points over infinity that fit together need not be the faces of a point: over the ends of the
  double cover `z ↦ z²` of the punctured line the two sheets come together.
* Different points of a level can have the same faces.
-/

namespace FurtherNotions.HypercoveringSanity

open ComplexVariety (hyperplanes)
open Module Module.Grassmannian Set Topology

attribute [local instance] Grassmannian.classicalTopology

/-! ## Normal crossings divisors -/

/-- Different coordinate hyperplanes of a projective space form a normal crossings divisor. -/
theorem isNormalCrossing_hyperplanes {n s : ℕ} {e : Fin s → Fin n} (he : Function.Injective e) :
    IsNormalCrossing (hyperplanes e) :=
  FurtherNotions.isNormalCrossing_hyperplanes he

section Divisor

variable {n a b : ℕ} {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- A variety with a normal crossings divisor is nonsingular. -/
theorem isNonsingularPair_of_isNormalCrossing {D : Set S} (hD : IsNormalCrossing D) :
    IsNonsingularPair S :=
  hD.isNonsingularPair

/-- In a nonsingular variety the empty set is a normal crossings divisor. -/
theorem isNormalCrossing_empty (hS : IsNonsingularPair S) : IsNormalCrossing (∅ : Set S) :=
  FurtherNotions.isNormalCrossing_empty hS fun _ => not_false

/-- A normal crossings divisor is not the whole variety. -/
theorem not_isNormalCrossing_univ (hS : S.Nonempty) : ¬ IsNormalCrossing (univ : Set S) := by
  intro h
  have := hS.to_subtype
  simpa using h.interior_eq_empty

end Divisor

/-- The cubic `y² z = x² (x + z)`, which crosses itself in one point, is a normal crossings divisor
of the plane. -/
theorem isNormalCrossing_nodal :
    IsNormalCrossing {W : ComplexVariety.Points 3 | W.1 ∈ FurtherTheory.hypersurface
      (.X 1 ^ 2 * .X 2 - .X 0 ^ 2 * (.X 0 + .X 2) : MvPolynomial (Fin 3) ℂ)} := by
  set F : MvPolynomial (Fin 3) ℂ := .X 1 ^ 2 * .X 2 - .X 0 ^ 2 * (.X 0 + .X 2)
  have hF : F.IsHomogeneous 3 :=
    ((MvPolynomial.isHomogeneous_X_pow 1 2).mul (MvPolynomial.isHomogeneous_X ℂ 2)).sub
      ((MvPolynomial.isHomogeneous_X_pow 0 2).mul
        ((MvPolynomial.isHomogeneous_X ℂ 0).add (MvPolynomial.isHomogeneous_X ℂ 2)))
  have hFx (x) : MvPolynomial.eval x F = x 1 ^ 2 * x 2 - x 0 ^ 2 * (x 0 + x 2) := by simp [F]
  refine isNormalCrossing_of_isCrossingAt fun A hA => ?_
  -- only the row of a coframe matters
  let q : (Fin 1 ⊕ Fin 0 → Fin 3 → ℂ) →L[ℂ] Fin 3 → ℂ := ContinuousLinearMap.proj (.inl 0)
  rw [show Subtype.val '' {W : ComplexVariety.Points 3 | W.1 ∈ FurtherTheory.hypersurface F} =
      FurtherTheory.hypersurface F by ext; simp,
    show coframeSpace (ComplexVariety.Points 3) = q ⁻¹' {0}ᶜ from
      ext ComplexVariety.mem_coframeSpace_points_iff,
    show coframeSpace (FurtherTheory.hypersurface F) = q ⁻¹' {x | x ≠ 0 ∧ MvPolynomial.eval x F = 0}
      from ext (FurtherTheory.mem_coframeSpace_hypersurface_iff hF)]
  refine WeightFiltration.IsCrossingAt.preimage ?_ fun x => ⟨fun _ => x, rfl⟩
  have hx : q A ≠ 0 := (ComplexVariety.mem_coframeSpace_points_iff A).1 hA
  generalize q A = x at hx
  have hne : ∀ᶠ y : Fin 3 → ℂ in 𝓝 x, y ∈ ({0}ᶜ : Set (Fin 3 → ℂ)) ↔ (0 : Fin 0 → ℂ) = 0 :=
    (eventually_ne_nhds hx).mono fun y hy => by simpa using hy
  by_cases h : x 0 = 0 ∧ x 1 = 0
  · -- two branches
    have hx2 : x 2 ≠ 0 := fun h2 => hx (funext fun i => by fin_cases i; exacts [h.1, h.2, h2])
    let r (y : Fin 3 → ℂ) : ℂ := Complex.exp (Complex.log (1 + y 0 / y 2) / 2)
    have hr : ContDiffAt ℂ 1 r x :=
      (((Complex.contDiffAt_log (by simp [h.1])).comp x (contDiffAt_const.add
        ((contDiff_apply ℂ ℂ 0).contDiffAt.div (contDiff_apply ℂ ℂ 2).contDiffAt hx2))).div_const
          2).cexp
    have hrx : r x = 1 := by simp [r, h.1]
    let ε : Fin 2 → ℂ := ![1, -1]
    let P (i : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hd (k : Fin 2) : HasFDerivAt (fun y => y 1 + ε k * (y 0 * r y)) (P 1 + ε k • P 0) x := by
      have h1 := ((P 0).hasFDerivAt (x := x)).mul (hr.differentiableAt one_ne_zero).hasFDerivAt
      exact ((P 1).hasFDerivAt.add (h1.const_mul (ε k))).congr_fderiv (by simp [P, h.1, hrx])
    refine ⟨2, fun k y => y 1 + ε k * (y 0 * r y), fun k => ?_, ⟨0, 0, contDiffAt_const, hne,
      fun a b => ?_⟩, ?_⟩
    · exact (contDiff_apply ℂ ℂ 1).contDiffAt.add
        (contDiffAt_const.mul ((contDiff_apply ℂ ℂ 0).contDiffAt.mul hr))
    · refine ⟨![(b 0 - b 1) / 2, (b 0 + b 1) / 2, 0], Subsingleton.elim _ _, fun k _ => ?_⟩
      rw [(hd k).fderiv]
      fin_cases k <;> simp [P, ε] <;> ring
    · have h2 : ∀ᶠ y : Fin 3 → ℂ in 𝓝 x, y 2 ≠ 0 :=
        (continuous_apply 2).continuousAt.eventually_ne hx2
      have h1 : ∀ᶠ y : Fin 3 → ℂ in 𝓝 x, 1 + y 0 / y 2 ≠ 0 :=
        ContinuousAt.eventually_ne (by fun_prop (disch := assumption)) (by simp [h.1])
      filter_upwards [h1, h2] with y h1 h2 hy
      have hr2 : r y ^ 2 = 1 + y 0 / y 2 := by
        rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
          Complex.exp_log h1]
      have hfac : MvPolynomial.eval y F =
          y 2 * ((y 1 + ε 0 * (y 0 * r y)) * (y 1 + ε 1 * (y 0 * r y))) := by
        rw [hFx]
        simp only [ε, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (y 2 * y 0 ^ 2) * hr2 + y 0 ^ 3 * mul_inv_cancel₀ h2
      simp [hfac, h2, Fin.exists_fin_two, show y ≠ 0 from hy]
  · -- near the other points the cubic is smooth
    obtain ⟨D, hD, hDj⟩ := FurtherTheory.exists_hasFDerivAt_eval F x
    refine ⟨1, fun _ y => MvPolynomial.eval y F,
      fun _ => (FurtherTheory.contDiff_eval F).contDiffAt, ⟨0, 0, contDiffAt_const, hne,
      fun a b => ?_⟩, .of_forall fun y hy => by simp [show y ≠ 0 from hy]⟩
    obtain ⟨j, hj⟩ : ∃ j, D (Pi.single j 1) ≠ 0 := by
      by_contra! hj
      obtain ⟨h0, h2 | h1, h3⟩ : x 0 * (3 * x 0 + 2 * x 2) = 0 ∧ (x 2 = 0 ∨ x 1 = 0) ∧
          x 1 ^ 2 = x 0 ^ 2 := by
        simp only [hDj, Fin.forall_fin_succ] at hj
        simp [F, MvPolynomial.pderiv_X] at hj
        exact ⟨by linear_combination -hj.1, hj.2.1, by linear_combination hj.2.2⟩
      · obtain h0 : x 0 = 0 := by simpa [h2] using h0
        exact h ⟨h0, by simpa [h0] using h3⟩
      · exact h ⟨by simpa [h1] using h3.symm, h1⟩
    refine ⟨(b 0 / D (Pi.single j 1)) • Pi.single j 1, Subsingleton.elim _ _, fun k _ => ?_⟩
    rw [hD.fderiv, map_smul, smul_eq_mul, div_mul_cancel₀ _ hj, Subsingleton.elim k 0]

/-- Three lines through one point of the plane form no normal crossings divisor: each of them is
smooth, but their differentials are linearly dependent. -/
theorem not_isNormalCrossing_concurrent :
    ¬ IsNormalCrossing {W : ComplexVariety.Points 3 | W.1 ∈ FurtherTheory.hypersurface
      (.X 0 * .X 1 * (.X 0 + .X 1) : MvPolynomial (Fin 3) ℂ)} := by
  intro h
  have hF : (.X 0 * .X 1 * (.X 0 + .X 1) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 3 :=
    ((MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1)).mul
      ((MvPolynomial.isHomogeneous_X ℂ 0).add (MvPolynomial.isHomogeneous_X ℂ 1))
  let A : Fin 1 ⊕ Fin 0 → Fin 3 → ℂ := fun _ => Pi.single 2 1
  obtain ⟨U, r, s, g, hU, hA, hg, hd, -, hD⟩ :=
    h A ((ComplexVariety.mem_coframeSpace_points_iff _).2 (by simp [A]))
  -- a space of directions in which the cubic vanishes is in the kernel of one of the differentials
  have key (P : Submodule ℂ (Fin 1 ⊕ Fin 0 → Fin 3 → ℂ)) (hP : ∀ v ∈ P,
      v (.inl 0) 0 * v (.inl 0) 1 * (v (.inl 0) 0 + v (.inl 0) 1) = 0) :
      ∃ j, ∀ v ∈ P, (fderiv ℂ g A v).2 j = 0 := by
    let L (j : Fin s) : (Fin 1 ⊕ Fin 0 → Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
      LinearMap.proj j ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ (fderiv ℂ g A).toLinearMap
    have hcov : ⋃ j, ((LinearMap.ker (L j)).comap P.subtype : Set P) = univ := by
      refine eq_univ_of_forall fun v => mem_iUnion.2 ?_
      by_contra! hv
      have hc : Continuous fun t : ℂ => A + t • (v : Fin 1 ⊕ Fin 0 → Fin 3 → ℂ) := by fun_prop
      have hl : HasDerivAt (fun t : ℂ => A + t • (v : Fin 1 ⊕ Fin 0 → Fin 3 → ℂ)) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
          (v : Fin 1 ⊕ Fin 0 → Fin 3 → ℂ)).const_add A
      have hgA : HasFDerivAt g (fderiv ℂ g A) (A + (0 : ℂ) • (v : Fin 1 ⊕ Fin 0 → Fin 3 → ℂ)) := by
        simpa using
          ((hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hA)).hasFDerivAt
      have hgl := hgA.comp_hasDerivAt (0 : ℂ) hl
      have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ j, (g (A + t • v)).2 j ≠ 0 := Filter.eventually_all.2
        fun j => (hasDerivAt_pi.1 hgl.snd j).eventually_ne (hv j)
      have hin : ∀ᶠ t in 𝓝[≠] (0 : ℂ), A + t • (v : Fin 1 ⊕ Fin 0 → Fin 3 → ℂ) ∈
          U ∩ {B | B (.inl 0) ≠ 0} := nhdsWithin_le_nhds (hc.continuousAt.eventually
        ((hU.inter (isOpen_ne_fun (by fun_prop) continuous_const)).mem_nhds
          (by simpa [A] using hA)))
      obtain ⟨t, ht, htU, htA⟩ := (hne.and hin).exists
      have hmem := hD.le ⟨?_, htU⟩
      · exact Finset.prod_ne_zero_iff.2 (fun j _ => ht j) hmem.2.2
      · rw [show Subtype.val '' {W : ComplexVariety.Points 3 | _} =
            FurtherTheory.hypersurface (.X 0 * .X 1 * (.X 0 + .X 1)) by ext; simp,
          FurtherTheory.mem_coframeSpace_hypersurface_iff hF]
        refine ⟨htA, ?_⟩
        have hv0 := hP v v.2
        simp only [map_mul, map_add, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, A,
          Pi.single_apply, smul_eq_mul]
        simp only [Fin.reduceEq, if_false, zero_add]
        linear_combination t ^ 3 * hv0
    obtain ⟨j, hj⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
    exact ⟨j, fun v hv => (hj.ge (Submodule.mem_top (x := ⟨v, hv⟩)) :)⟩
  let l (k : Fin 3) : (Fin 1 ⊕ Fin 0 → Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.proj k ∘ₗ LinearMap.proj (.inl 0)
  obtain ⟨i, hi⟩ := key (LinearMap.ker (l 0)) fun v hv => by
    simp [show v (.inl 0) 0 = 0 from hv]
  obtain ⟨j, hj⟩ := key (LinearMap.ker (l 1)) fun v hv => by
    simp [show v (.inl 0) 1 = 0 from hv]
  obtain ⟨k, hk⟩ := key (LinearMap.ker (l 0 + l 1)) fun v hv => by
    simp [show v (.inl 0) 0 + v (.inl 0) 1 = 0 from hv]
  -- a differential that vanishes on the kernel of `m` vanishes nowhere else
  have hz (m : (Fin 1 ⊕ Fin 0 → Fin 3 → ℂ) →ₗ[ℂ] ℂ) (i : Fin s)
      (hi : ∀ v ∈ LinearMap.ker m, (fderiv ℂ g A v).2 i = 0) (v : Fin 1 ⊕ Fin 0 → Fin 3 → ℂ)
      (hv : (fderiv ℂ g A v).2 i = 0) : m v = 0 := by
    by_contra hmv
    obtain ⟨w, hw⟩ := hd A hA (0, Pi.single i 1)
    have := hi (w - (m w / m v) • v) (by simp [hmv])
    simp [hw, hv] at this
  let v : Fin 1 ⊕ Fin 0 → Fin 3 → ℂ := fun _ => ![1, -1, 0]
  have hkv : (fderiv ℂ g A v).2 k = 0 := hk v (by simp [l, v])
  have hik : i ≠ k := fun h => one_ne_zero (hz _ i hi v (h ▸ hkv))
  have hjk : j ≠ k := fun h => neg_ne_zero.2 one_ne_zero (hz _ j hj v (h ▸ hkv))
  obtain ⟨w, hw⟩ := hd A hA (0, Pi.single k 1)
  have h0 := hz _ i hi w (by simp [hw, hik])
  have h1 := hz _ j hj w (by simp [hw, hjk])
  have := hk w (by simp [h0, h1])
  simp [hw] at this

/-! ## Maps and faces -/

section Hypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  (H : CompactifiedHypercovering X r)

/-- The maps of the levels to the variety come from a continuous map of the realisation. -/
theorem exists_realisationMap : ∃ g : C(H.levels.Realisation, OnePoint M),
    ∀ p x t, g (Quot.mk H.levels.Glue ⟨p, x, t⟩) = H.toBase p x :=
  ⟨⟨Quot.lift (fun u => H.toBase u.1 u.2.1) (by
      rintro _ _ ⟨p, hp, i, x, t, rfl, rfl⟩
      exact (H.toBase_face p hp i x).symm),
    continuous_quot_lift _ (continuous_sigma fun p =>
      (H.continuous_toBase p).comp continuous_fst)⟩, fun _ _ _ => rfl⟩

/-- The part of a level over the variety maps to it by a proper map. -/
theorem isProperMap_toBase (p : Fin (r + 1)) {f : {x // H.toBase p x ≠ OnePoint.infty} → M}
    (hf : ∀ x, (f x : OnePoint M) = H.toBase p x) : IsProperMap f := by
  have := X.t2Space
  have := ComplexVarietySanity.locallyCompactSpace X
  have := (H.levels.obj p).isZariskiClosed.compactSpace
  refine isProperMap_iff_isCompact_preimage.2 ⟨?_, fun K hK => ?_⟩
  · exact OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2
      (((H.continuous_toBase p).comp continuous_subtype_val).congr fun x => (hf x).symm)
  · have h1 : IsClosed (H.toBase p ⁻¹' ((↑) '' K)) :=
      (hK.image OnePoint.continuous_coe).isClosed.preimage (H.continuous_toBase p)
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    convert h1.isCompact using 1
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, hx, hf x⟩
    · rintro ⟨y, hy, h⟩
      refine ⟨⟨x, h ▸ OnePoint.coe_ne_infty y⟩, ?_, rfl⟩
      rwa [mem_preimage, OnePoint.coe_injective ((hf _).trans h.symm)]

/-- The points of a level over a given point of the variety or over infinity are a Zariski closed
set. -/
theorem isZariskiClosedPair_fibre (p : Fin (r + 1)) (x : M) : IsZariskiClosedPair
    (Subtype.val '' {s | H.toBase p s = x ∨ H.toBase p s = OnePoint.infty}) :=
  ProjectiveSanity.isZariskiClosedPair_fibre X _ (H.isRegularMap_toBase p) x

/-- The points of a level that lie over the variety are dense in it. -/
theorem dense_toBase_ne_infty (p : Fin (r + 1)) : Dense {s | H.toBase p s ≠ OnePoint.infty} :=
  interior_eq_empty_iff_dense_compl.1 (H.isNormalCrossing p).interior_eq_empty

/-- Only a finite variety has finitely many points in level `0`. -/
theorem finite_of_finite [Finite (H.levels.obj 0).points] : Finite M := by
  choose f hf using H.exists_toBase_eq
  exact Finite.of_injective f fun x y hxy => OnePoint.coe_injective (by rw [← hf, hxy, hf])

/-- If the two faces of each point of level `1` agree, the part of level `0` over the variety maps
to it injectively. -/
theorem eq_of_toBase_eq (h : 1 < r + 1) (hface : ∀ x, H.levels.face 0 h 0 x = H.levels.face 0 h 1 x)
    {y y' : (H.levels.obj 0).points} (hy : H.toBase 0 y = H.toBase 0 y')
    (h0 : H.toBase _ y ≠ OnePoint.infty) : y = y' := by
  obtain ⟨x, hx⟩ := H.exists_face_zero_eq h ![y, y'] hy h0
  exact (hx 0).symm.trans ((hface x).trans (hx 1))

/-- If the first two faces of each point of level `2` agree, a point of level `1` over the variety
is given by its faces. -/
theorem eq_of_face_eq (h : 2 < r + 1) (hface : ∀ x, H.levels.face 1 h 0 x = H.levels.face 1 h 1 x)
    {y y' : (H.levels.obj ⟨1, Nat.lt_of_succ_lt h⟩).points}
    (hy : ∀ i, H.levels.face 0 _ i y = H.levels.face 0 _ i y')
    (h0 : H.toBase _ y ≠ OnePoint.infty) : y = y' := by
  obtain ⟨z, hz⟩ := H.exists_face_zero_eq (Nat.lt_of_succ_lt h)
    (fun _ => H.levels.face 0 (Nat.lt_of_succ_lt h) 1 y) rfl
    (ne_of_eq_of_ne (H.toBase_face 0 _ 1 y) h0)
  obtain ⟨x, hx⟩ := H.exists_face_succ_eq 0 h ![y, y', z] (fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact (hy 0).symm
    · exact hz 0
    · simp at hij
    · exact (hz 1).trans (hy 1)) h0
  exact (hx 0).symm.trans ((hface x).trans (hx 1))

/-- Three points of level `0` over the same point of the variety are the corners of a point of
level `2`. -/
theorem exists_corners_eq (h : 2 < r + 1) (v : Fin 3 → (H.levels.obj 0).points) (m : M)
    (hv : ∀ i, H.toBase 0 (v i) = m) :
    ∃ x, H.levels.face 0 (Nat.lt_of_succ_lt h) 1 (H.levels.face 1 h 2 x) = v 0 ∧
      H.levels.face 0 (Nat.lt_of_succ_lt h) 0 (H.levels.face 1 h 2 x) = v 1 ∧
      H.levels.face 0 (Nat.lt_of_succ_lt h) 0 (H.levels.face 1 h 0 x) = v 2 := by
  have he (i j : Fin 3) := H.exists_face_zero_eq (Nat.lt_of_succ_lt h) ![v j, v i]
    ((hv j).trans (hv i).symm) (ne_of_eq_of_ne (hv j) (OnePoint.coe_ne_infty m))
  choose e he using he
  obtain ⟨x, hx⟩ := H.exists_face_succ_eq 0 h ![e 1 2, e 0 2, e 0 1] (fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact (he 0 2 0).trans (he 1 2 0).symm
    · exact (he 0 1 0).trans (he 1 2 1).symm
    · simp at hij
    · exact (he 0 1 1).trans (he 0 2 1).symm)
    (ne_of_eq_of_ne ((H.toBase_face 0 _ 0 (e 1 2)).symm.trans
      ((congrArg _ (he 1 2 0)).trans (hv 2))) (OnePoint.coe_ne_infty m))
  exact ⟨x, (congrArg _ (hx 2)).trans (he 0 1 1), (congrArg _ (hx 2)).trans (he 0 1 0),
    (congrArg _ (hx 0)).trans (he 1 2 0)⟩

end Hypercovering

/-! ## Examples -/

/-- The punctured line has a hypercovering whose levels are all the projective line, with the two
ends over infinity. -/
theorem exists_puncturedLine (r : ℕ) :
    ∃ H : CompactifiedHypercovering ComplexVariety.puncturedLine r, ∀ p,
      H.levels.obj p = CompactifiedHypercovering.projectiveLine :=
  ⟨.puncturedLine r, fun _ => rfl⟩

/-- The triangle of lines in the plane has a hypercovering by its sides and their intersections: a
point that lies on `s` sides has `s ^ (p + 1)` points of the level `p` over it. -/
theorem exists_triangle (r : ℕ) :
    ∃ H : CompactifiedHypercovering (ComplexVariety.ofPair isZariskiClosedPair_triangle) r,
      ∀ p (x : triangle), Nat.card {y // H.toBase p y = x} =
        Nat.card {k // x.1 ∈ FurtherTheory.side k} ^ (p.1 + 1) :=
  FurtherNotions.exists_triangle r

/-- Every variety has hypercoverings with any number of levels. -/
theorem nonempty_compactifiedHypercovering {M : Type} [TopologicalSpace M] (X : ComplexVariety M)
    (r : ℕ) : Nonempty (CompactifiedHypercovering X r) :=
  X.nonempty_compactifiedHypercovering r

/-- Points of level `1` over infinity that fit together like the faces of a simplex need not be the
faces of a point. -/
theorem exists_matching_infty :
    ∃ (H : CompactifiedHypercovering ComplexVariety.puncturedLine 2)
      (y : Fin 3 → (H.levels.obj 1).points),
      (∀ i j : Fin 2, i ≤ j → H.levels.face 0 (by decide) i (y j.succ) =
        H.levels.face 0 (by decide) j (y i.castSucc)) ∧
        ∀ x, ∃ i, H.levels.face 1 (by decide) i x ≠ y i :=
  FurtherNotions.exists_matching_infty

/-- Different points of a level over the variety can have the same faces: the levels need not be
the fibre products of level `0`. -/
theorem exists_face_eq_face (r : ℕ) :
    ∃ (H : CompactifiedHypercovering ComplexVariety.puncturedLine (r + 1))
      (y y' : (H.levels.obj (Fin.last (r + 1))).points), y ≠ y' ∧
        H.toBase _ y ≠ OnePoint.infty ∧
          ∀ i, H.levels.face r (Nat.lt_succ_self _) i y =
            H.levels.face r (Nat.lt_succ_self _) i y' :=
  FurtherNotions.exists_face_eq_face r

end FurtherNotions.HypercoveringSanity
