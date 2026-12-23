/-
Homomorphisms of the group of a 3-manifold bounded by two tori and the distances of slopes.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.BoundaryPeriods
import Canon.Lemmas.Manifold3.Hyperbolisation.ClassVanishingOnTorus
import Canon.Manifold3.BoundarySlope
import Canon.Manifold3.SlopeDistance
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Slopes which no homomorphism tells apart

In a compact oriented 3-manifold bounded by two tori the rational classes of degree one restrict to
a Lagrangian subspace of the classes of the boundary.  So if two combinations of a curve of either
torus are killed by all homomorphisms to `ℤ`, the distances of the curves on the two tori are
proportional.

## Main results

* `Manifold3.CyclicSurgery.det_add_det_eq_zero_of_isotropic`: the linear algebra.
* `Manifold3.CyclicSurgery.slopeDistance_eq_of_forall_hom`
-/

noncomputable section

open Set Topology Module AlgebraicTopology
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

namespace Manifold3.CyclicSurgery

/-- **Lagrangians in two planes.** Two vectors orthogonal to a subspace of dimension two on which
a sum of multiples of the determinants of two planes vanishes are isotropic for the inverse
multiples. -/
theorem det_add_det_eq_zero_of_isotropic {K : Type*} [Field K]
    {L : Submodule K ((K × K) × (K × K))} (hL : 2 ≤ finrank K L) {μ ν : K} (hμ : μ ≠ 0)
    (hν : ν ≠ 0) (hiso : ∀ f ∈ L, ∀ g ∈ L, μ * (f.1.1 * g.1.2 - f.1.2 * g.1.1) +
      ν * (f.2.1 * g.2.2 - f.2.2 * g.2.1) = 0) (x y : (K × K) × (K × K))
    (hx : ∀ f ∈ L, f.1.1 * x.1.1 + f.1.2 * x.1.2 + (f.2.1 * x.2.1 + f.2.2 * x.2.2) = 0)
    (hy : ∀ f ∈ L, f.1.1 * y.1.1 + f.1.2 * y.1.2 + (f.2.1 * y.2.1 + f.2.2 * y.2.2) = 0) :
    μ⁻¹ * (x.1.1 * y.1.2 - x.1.2 * y.1.1) + ν⁻¹ * (x.2.1 * y.2.2 - x.2.2 * y.2.1) = 0 := by
  let D : LinearMap.BilinForm K ((K × K) × (K × K)) :=
    LinearMap.mk₂ K (fun f g => f.1.1 * g.1.1 + f.1.2 * g.1.2 + (f.2.1 * g.2.1 + f.2.2 * g.2.2))
      (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun a b c => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun a b c => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  have hD : D.Nondegenerate := by
    have key : ∀ f, (∀ g, D f g = 0) → f = 0 := fun f hf => by
      have h1 := hf ((1, 0), (0, 0))
      have h2 := hf ((0, 1), (0, 0))
      have h3 := hf ((0, 0), (1, 0))
      have h4 := hf ((0, 0), (0, 1))
      simp [D] at h1 h2 h3 h4
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
    refine ⟨key, fun f hf => key f fun g => ?_⟩
    rw [← hf g]
    simp only [D, LinearMap.mk₂_apply]
    ring
  let J : ((K × K) × (K × K)) →ₗ[K] ((K × K) × (K × K)) :=
    { toFun := fun g => ((μ * g.1.2, -(μ * g.1.1)), (ν * g.2.2, -(ν * g.2.1)))
      map_add' := fun a b => by ext <;> simp <;> ring
      map_smul' := fun a b => by ext <;> simp <;> ring }
  have hJ : Function.Injective J := by
    refine (injective_iff_map_eq_zero J).2 fun g hg => ?_
    simp [J, Prod.ext_iff, hμ, hν] at hg
    exact Prod.ext (Prod.ext hg.1.2 hg.1.1) (Prod.ext hg.2.2 hg.2.1)
  have hle : L.map J ≤ D.orthogonal L := by
    rintro _ ⟨g, hg, rfl⟩ f hf
    show D f (J g) = 0
    rw [← hiso f hf g hg]
    simp [D, J]
    ring
  have heq : L.map J = D.orthogonal L := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [LinearMap.BilinForm.finrank_orthogonal hD,
      (Submodule.equivMapOfInjective J hJ L).finrank_eq.symm]
    simp only [finrank_prod, finrank_self]
    omega
  obtain ⟨g, hg, rfl⟩ : x ∈ L.map J := heq ▸ hx
  obtain ⟨g', hg', rfl⟩ : y ∈ L.map J := heq ▸ hy
  refine Eq.trans ?_ (hiso g hg g' hg')
  simp [J]
  field_simp
  ring

end Manifold3.CyclicSurgery

namespace Manifold3

/-- The curve of coefficients `(p, q)` on the product of two circles. -/
def circlesCurve (p q : ℤ) : C(Circle, Circle × Circle) :=
  (Circle.zpowMap p).prodMk (Circle.zpowMap q)

/-- The coordinates of a class of the product of two circles are its periods. -/
theorem singularCohomologyOneCircle_map_circlesCurve (p q : ℤ)
    (c : singularCohomologyB ℚ (Circle × Circle) ℚ 1) :
    singularCohomologyOneCircle ℚ ℚ (singularCohomologyB.map ℚ ℚ 1 (circlesCurve p q) c) =
      (p : ℚ) * (singularCohomologyOneTorusEquiv ℚ ℚ c).1 +
        (q : ℚ) * (singularCohomologyOneTorusEquiv ℚ ℚ c).2 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (singularCohomologyOneProdEquiv ℚ ℚ).surjective c
  rw [singularCohomologyOneTorusEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  show singularCohomologyOneCircle ℚ ℚ (singularCohomologyB.map ℚ ℚ 1 (circlesCurve p q)
    (singularCohomologyOneProdMap ℚ ℚ (a, b))) = _
  rw [singularCohomologyOneProdMap, LinearMap.coprod_apply, map_add, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    show (ContinuousMap.fst : C(Circle × Circle, Circle)).comp (circlesCurve p q) =
      Circle.zpowMap p from rfl,
    show (ContinuousMap.snd : C(Circle × Circle, Circle)).comp (circlesCurve p q) =
      Circle.zpowMap q from rfl,
    map_add, singularCohomologyOneCircle_map_zpow, singularCohomologyOneCircle_map_zpow]
  simp [zsmul_eq_mul]

/-- The intersection form of the flat torus, read in the coordinates of the product of two
circles. -/
theorem exists_periodForm_map_flatTorusCircles :
    ∃ s : ℚ, s ≠ 0 ∧ ∀ c c' : singularCohomologyB ℚ (Circle × Circle) ℚ 1,
      Manifold.FlatTorus.periodForm ℚ
          (singularCohomologyB.map ℚ ℚ 1
            (flatTorusCircles : C(Manifold.FlatTorus 2, Circle × Circle)) c)
          (singularCohomologyB.map ℚ ℚ 1
            (flatTorusCircles : C(Manifold.FlatTorus 2, Circle × Circle)) c') =
        s * ((singularCohomologyOneTorusEquiv ℚ ℚ c).1 *
            (singularCohomologyOneTorusEquiv ℚ ℚ c').2 -
          (singularCohomologyOneTorusEquiv ℚ ℚ c).2 *
            (singularCohomologyOneTorusEquiv ℚ ℚ c').1) := by
  let e := singularCohomologyOneTorusEquiv ℚ ℚ
  let H := singularCohomologyB.map ℚ ℚ 1
    (flatTorusCircles : C(Manifold.FlatTorus 2, Circle × Circle))
  let P := Manifold.FlatTorus.periodForm ℚ
  have hexp : ∀ c c', P (H c) (H c') =
      P (H (e.symm (1, 0))) (H (e.symm (0, 1))) *
        ((e c).1 * (e c').2 - (e c).2 * (e c').1) := by
    intro c c'
    have hdec : ∀ c, c = (e c).1 • e.symm (1, 0) + (e c).2 • e.symm (0, 1) := fun c =>
      e.injective (by simp)
    conv_lhs => rw [hdec c, hdec c']
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, P,
      Manifold.FlatTorus.periodForm_apply]
    ring
  refine ⟨_, fun h0 => ?_, hexp⟩
  have hsurj : ∀ v, ∃ c, H c = v := fun v =>
    ⟨singularCohomologyB.map ℚ ℚ 1
      (flatTorusCircles.symm : C(Circle × Circle, Manifold.FlatTorus 2)) v, by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show (flatTorusCircles.symm : C(Circle × Circle, Manifold.FlatTorus 2)).comp
          (flatTorusCircles : C(Manifold.FlatTorus 2, Circle × Circle)) = ContinuousMap.id _ from
          ContinuousMap.ext flatTorusCircles.symm_apply_apply, singularCohomologyB.map_id]
      rfl⟩
  obtain ⟨c₁, hc₁⟩ := hsurj (Manifold.FlatTorus.windingClassOne ℚ)
  obtain ⟨c₂, hc₂⟩ := hsurj (Manifold.FlatTorus.windingClassTwo ℚ)
  have h := hexp c₁ c₂
  rw [hc₁, hc₂, h0, zero_mul] at h
  exact one_ne_zero
    ((Manifold.FlatTorus.periodForm_windingClassOne_windingClassTwo ℚ).symm.trans h)

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- The coordinates of the restrictions of a class to two boundary tori. -/
def BoundaryTori.restrictTwo (T : BoundaryTori N 2) :
    singularCohomologyB ℚ N ℚ 1 →ₗ[ℚ] (ℚ × ℚ) × (ℚ × ℚ) :=
  ((singularCohomologyOneTorusEquiv ℚ ℚ).toLinearMap ∘ₗ
      singularCohomologyB.map ℚ ℚ 1 ⟨T.torus 0, (T.isEmbedding 0).continuous⟩).prod
    ((singularCohomologyOneTorusEquiv ℚ ℚ).toLinearMap ∘ₗ
      singularCohomologyB.map ℚ ℚ 1 ⟨T.torus 1, (T.isEmbedding 1).continuous⟩)

/-- The classes of a manifold bounded by two tori restrict to a space of dimension at least two. -/
theorem BoundaryTori.two_le_finrank_range_restrictTwo (o : Manifold.Orientation (𝓡∂ 3) N)
    (T : BoundaryTori N 2) : 2 ≤ finrank ℚ (LinearMap.range T.restrictTwo) := by
  obtain ⟨hhalf, hfd⟩ := T.finrank_le_two_mul_finrank_range_restrict o
  let e := singularCohomologyOneTorusEquiv ℚ ℚ
  let Ψ : singularCohomologyB ℚ (Fin 2 × (Circle × Circle)) ℚ 1 →ₗ[ℚ] (ℚ × ℚ) × (ℚ × ℚ) :=
    (e.toLinearMap ∘ₗ singularCohomologyB.map ℚ ℚ 1 (finTorusIncl 0)).prod
      (e.toLinearMap ∘ₗ singularCohomologyB.map ℚ ℚ 1 (finTorusIncl 1))
  have hinj : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).2 fun x hx =>
    eq_zero_of_forall_map_finTorusIncl <| Fin.forall_fin_two.2
      ⟨e.map_eq_zero_iff.1 (congrArg Prod.fst hx), e.map_eq_zero_iff.1 (congrArg Prod.snd hx)⟩
  have hsurj : Function.Surjective Ψ := fun v => by
    obtain ⟨x, hx⟩ : ∃ x, LinearMap.pi (fun i : Fin 2 => singularCohomologyB.map ℚ ℚ 1
        (finTorusIncl i)) x = ![e.symm v.1, e.symm v.2] :=
      LinearMap.range_eq_top.1 (range_restrict_finTori_eq_top 2) _
    refine ⟨x, Prod.ext ?_ ?_⟩
    · show e (singularCohomologyB.map ℚ ℚ 1 (finTorusIncl 0) x) = _
      rw [show singularCohomologyB.map ℚ ℚ 1 (finTorusIncl 0) x = e.symm v.1 from congrFun hx 0,
        e.apply_symm_apply]
    · show e (singularCohomologyB.map ℚ ℚ 1 (finTorusIncl 1) x) = _
      rw [show singularCohomologyB.map ℚ ℚ 1 (finTorusIncl 1) x = e.symm v.2 from congrFun hx 1,
        e.apply_symm_apply]
  have hfour := (LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩).finrank_eq
  have hR : LinearMap.range T.restrictTwo =
      (LinearMap.range (singularCohomologyB.map ℚ ℚ 1 T.toriMap)).map Ψ := by
    rw [← LinearMap.range_comp]
    congr 1
    refine LinearMap.ext fun c => ?_
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    rfl
  rw [hR, ← (Submodule.equivMapOfInjective Ψ hinj _).finrank_eq]
  simp only [finrank_prod, finrank_self] at hfour
  omega

namespace CyclicSurgery

omit [SecondCountableTopology N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N] [T2Space N]
  [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] in
/-- The value of a class on a loop carried to the base point along a path is its value on the
loop. -/
theorem singularCohomologyOneEquivHom_conj [PathConnectedSpace N] (x0 : N) {g : C(Circle, N)}
    (a : singularCohomologyB ℚ N ℚ 1) (p : Path x0 (g (Circle.exp 0))) :
    singularCohomologyOneEquivHom ℚ N ℚ x0 a (Additive.ofMul (FundamentalGroup.fromPath
        (qmk ((p.trans ((Circle.loop 0 1).map g.continuous)).trans p.symm)))) =
      singularCohomologyOneCircle ℚ ℚ (singularCohomologyB.map ℚ ℚ 1 g a) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  have hφ : φ.1 ∈ SingularCochain.oneCocycles N ℚ := (SingularCochain.mem_oneCocyclesSubmodule ℚ).1
    (singularCocycles_one_eq ℚ N ℚ ▸ φ.2)
  rw [singularCohomologyOneEquivHom_mk, singularCohomologyB.map_mk, singularCohomologyOneCircle_mk,
    coe_singularCocycleMap, singularCochainMap_apply, SingularCochain.map_ofPath_trans hφ,
    SingularCochain.map_ofPath_trans hφ, SingularCochain.map_ofPath_symm hφ]
  show _ = φ.1 ((TopCat.toSSet.map (TopCat.ofHom g)).app _ _)
  rw [SingularSimplex.toSSet_map_ofPath]
  ring

/-- **Slopes which no homomorphism tells apart.** In a compact oriented 3-manifold bounded by two
tori, if for `i = 0, 1` every homomorphism to `ℤ` kills `w i` times the curve `r i` of the first
torus plus the curve `c i` of the second, then the distance of `c 0` and `c 1` is `|w 0 w 1|`
times the distance of `r 0` and `r 1`. -/
theorem slopeDistance_eq_of_forall_hom (hor : Manifold.IsOrientableB (𝓡∂ 3) N)
    (T : BoundaryTori N 2) (x0 : N) (r c : Fin 2 → ℤ × ℤ) (w : Fin 2 → ℤ)
    (h : ∀ i, ∀ φ : FundamentalGroup N x0 →* Multiplicative ℤ,
      ∀ (hr : Continuous (T.curve 0 (r i).1 (r i).2))
        (hc : Continuous (T.curve 1 (c i).1 (c i).2))
        (p : Path x0 (T.curve 0 (r i).1 (r i).2 (Circle.exp 0)))
        (q : Path x0 (T.curve 1 (c i).1 (c i).2 (Circle.exp 0))),
      φ (FundamentalGroup.fromPath
          (qmk ((p.trans ((Circle.loop 0 1).map hr)).trans p.symm))) ^ w i *
        φ (FundamentalGroup.fromPath
          (qmk ((q.trans ((Circle.loop 0 1).map hc)).trans q.symm))) = 1) :
    slopeDistance (c 0) (c 1) = (w 0 * w 1).natAbs * slopeDistance (r 0) (r 1) := by
  obtain ⟨o⟩ := hor
  have hN : TopManifold.IsTopologicalManifold 3 N :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hN.pathConnectedSpace
  have := hN.locallyPathConnectedSpace
  have : Group.FG (FundamentalGroup N x0) := hN.semilocallySimplyConnected.fundamentalGroup_fg _
  obtain ⟨u, hu⟩ := T.exists_signs_sum_periodForm_eq_zero o
  obtain ⟨s, hs0, hs⟩ := exists_periodForm_map_flatTorusCircles
  let e := singularCohomologyOneTorusEquiv ℚ ℚ
  let incl : Fin 2 → C(Circle × Circle, N) := fun i => ⟨T.torus i, (T.isEmbedding i).continuous⟩
  -- the signed determinants cancel
  have hiso : ∀ f ∈ LinearMap.range T.restrictTwo, ∀ g ∈ LinearMap.range T.restrictTwo,
      ((u 0 : ℤ) : ℚ) * (f.1.1 * g.1.2 - f.1.2 * g.1.1) +
        ((u 1 : ℤ) : ℚ) * (f.2.1 * g.2.2 - f.2.2 * g.2.1) = 0 := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have hab := hu a b
    simp only [Fin.sum_univ_two, show ∀ i, T.flatMap i = (incl i).comp
        (flatTorusCircles : C(Manifold.FlatTorus 2, Circle × Circle)) from fun i => rfl,
      singularCohomologyB.map_comp, LinearMap.comp_apply, hs] at hab
    refine (mul_eq_zero.1 (Eq.trans ?_ hab)).resolve_left hs0
    simp only [BoundaryTori.restrictTwo, LinearMap.prod_apply, Function.prod_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, incl]
    ring
  -- the combinations are orthogonal to the restrictions
  have hann : ∀ i, ∀ f ∈ LinearMap.range T.restrictTwo,
      f.1.1 * ((w i * (r i).1 : ℤ) : ℚ) + f.1.2 * ((w i * (r i).2 : ℤ) : ℚ) +
        (f.2.1 * (((c i).1 : ℤ) : ℚ) + f.2.2 * (((c i).2 : ℤ) : ℚ)) = 0 := by
    rintro i _ ⟨a, rfl⟩
    obtain ⟨n, g, hn, hg⟩ := (singularCohomologyOneEquivHom ℚ N ℚ x0 a).exists_int_of_rat
    let gr : C(Circle, N) := (incl 0).comp (circlesCurve (r i).1 (r i).2)
    let gc : C(Circle, N) := (incl 1).comp (circlesCurve (c i).1 (c i).2)
    obtain ⟨p⟩ : Nonempty (Path x0 (gr (Circle.exp 0))) := PathConnectedSpace.joined _ _
    obtain ⟨q⟩ : Nonempty (Path x0 (gc (Circle.exp 0))) := PathConnectedSpace.joined _ _
    have h1 : w i * g (Additive.ofMul (FundamentalGroup.fromPath
          (qmk ((p.trans ((Circle.loop 0 1).map gr.continuous)).trans p.symm)))) +
        g (Additive.ofMul (FundamentalGroup.fromPath
          (qmk ((q.trans ((Circle.loop 0 1).map gc.continuous)).trans q.symm)))) = 0 := by
      have := congrArg Multiplicative.toAdd
        (h i g.toMultiplicativeRight gr.continuous gc.continuous p q)
      rw [toAdd_mul, toAdd_zpow, smul_eq_mul] at this
      exact this
    have h2 := congrArg (Int.cast : ℤ → ℚ) h1
    push_cast at h2
    rw [hg, hg, singularCohomologyOneEquivHom_conj x0 a p,
      singularCohomologyOneEquivHom_conj x0 a q] at h2
    simp only [gr, gc, singularCohomologyB.map_comp, LinearMap.comp_apply,
      singularCohomologyOneCircle_map_circlesCurve] at h2
    refine (mul_eq_zero.1 (Eq.trans ?_ h2)).resolve_left (Nat.cast_ne_zero.2 hn)
    simp only [BoundaryTori.restrictTwo, LinearMap.prod_apply, Function.prod_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, incl]
    push_cast
    ring
  have key := det_add_det_eq_zero_of_isotropic (T.two_le_finrank_range_restrictTwo o)
    (Int.cast_ne_zero.2 (u 0).ne_zero) (Int.cast_ne_zero.2 (u 1).ne_zero) hiso
    ((((w 0 * (r 0).1 : ℤ) : ℚ), ((w 0 * (r 0).2 : ℤ) : ℚ)),
      (((c 0).1 : ℚ), ((c 0).2 : ℚ)))
    ((((w 1 * (r 1).1 : ℤ) : ℚ), ((w 1 * (r 1).2 : ℤ) : ℚ)),
      (((c 1).1 : ℚ), ((c 1).2 : ℚ))) (hann 0) (hann 1)
  set A := w 0 * w 1 * ((r 0).1 * (r 1).2 - (r 0).2 * (r 1).1) with hA
  set B := (c 0).1 * (c 1).2 - (c 0).2 * (c 1).1 with hB
  suffices hAB : A.natAbs = B.natAbs by
    rw [slopeDistance, slopeDistance, ← hB, ← hAB, hA, Int.natAbs_mul]
  have hu' : ∀ v : ℤˣ, ((v : ℤ) : ℚ)⁻¹ = ((v : ℤ) : ℚ) := fun v => by
    rcases Int.units_eq_one_or v with rfl | rfl <;> norm_num
  rw [hu', hu'] at key
  have hz : (u 0 : ℤ) * A + (u 1 : ℤ) * B = 0 := by
    refine Int.cast_injective (α := ℚ) ?_
    push_cast [hA, hB] at key ⊢
    linear_combination key
  have := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left hz)
  simpa [Int.natAbs_mul] using this

end CyclicSurgery

end Manifold3
