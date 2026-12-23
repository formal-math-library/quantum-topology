import Canon.Homfly.ProjectedLink
import Canon.Homfly.FramedAnnulus
import Canon.Homfly.FramedSkeinMap
import Canon.Models.FurtherTheory.Homfly.HomologyGrading.Product
import Canon.Lemmas.FurtherTheory.ProjectedLink.CoreClasses
import Canon.Lemmas.FurtherTheory.ProjectedLink.LinksInSpace
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegreeHom
import Canon.Lemmas.Homfly.FramedSkein.DegreeGrading
import Canon.Lemmas.Homfly.FramedSkein.Kink
import Canon.Lemmas.Homfly.FramedSkein.Reversal
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Plane
import Canon.Lemmas.Homfly.SpaceValue.Functional
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.RealiseCurves
import Canon.Lemmas.SkeinStructure.TorusCurves.Commutator
import Canon.Surface.Torus

/-!
# Links with given projections: tests

The class of a link depends on its isotopy class alone and satisfies the three relations, and every
function with these relations comes from one linear map.  No link vanishes at `(i, 2 i, 1)` over a
surface whose thickening lies in space.  Embeddings take classes of links to classes of links, and a
diffeomorphism induces an isomorphism.  The empty link is the unit, the class of a stack is the
product, and the algebra is graded by the first homology of the surface.  In the annulus the core,
the core run backwards and the empty link have independent classes.  On a link with a component
`z δ` is `a - a⁻¹`, over the plane every link has one value, its framed HOMFLYPT polynomial, and the
commutator of two curves of the torus that meet once is `z` times a third curve.

The empty link is the unit and the only link without components; components may be listed in any
order and loops changed by free homotopy; stacking appends the loops; the circle of the plane is
the projection of a knot, and that knot is not the unit; the core of the annulus represents its
curve, not its reverse and no null-homotopic one, and twice the core is no knot.  Every link has
curves, so links with given projections span the skein; every finite list of loops of a surface,
however crossed, is represented by a link; a class determines the homology class of its curves, and
at `(1, 0, δ)` their free homotopy classes.
-/

noncomputable section

namespace Homfly

namespace ProjectedLinkSanity

open scoped Manifold ContDiff
open Set Skein Real
open Braid Braid.ClosedBraid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {R : Type*} [CommRing R]
  {o : Manifold.Orientation I F} {a z δ : R}

/-- Isotopic links have one class. -/
theorem linkClass_eq_of_isotopic {L L' : OrientedFramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : L.Isotopic L') : linkClass o a z δ L.2.1 L.2.2 = linkClass o a z δ L'.2.1 L'.2.2 :=
  FramedSkein.mk_congr _ a z δ (Quotient.sound h)

/-- The classes of the links of a skein triple satisfy `L₊ - L₋ = z L₀`. -/
theorem linkClass_sub_linkClass {n m : ℕ} {bp bm : Fin n → ℝ × ℝ → F × ℝ}
    {bz : Fin m → ℝ × ℝ → F × ℝ} (hp : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) bp)
    (hm : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) bm) (hz : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) bz)
    (h : IsFramedSkeinTriple (thickenedOrientation o) bp bm bz) :
    linkClass o a z δ bp hp - linkClass o a z δ bm hm = z • linkClass o a z δ bz hz :=
  FramedSkein.mk_triple hp hm hz h

/-- One more positive twist in the framing of a component multiplies the class by `a`. -/
theorem linkClass_twist {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ} {k : Fin n} {c : ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (Function.update b k c))
    (h : IsFramingTwistAt (thickenedOrientation o) b k c) :
    linkClass o a z δ (Function.update b k c) hc = a • linkClass o a z δ b hb :=
  FramedSkein.mk_twist hb hc h

/-- A flat circle in a ball beside the link multiplies the class by `δ`. -/
theorem linkClass_circle {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (Fin.append b (circleBand φ)))
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hd : Disjoint (φ '' standardBall) (bandSet b)) :
    linkClass o a z δ (Fin.append b (circleBand φ)) hb' = δ • linkClass o a z δ b hb :=
  FramedSkein.mk_circle hb hb' hφ hd

/-- The three relations of the skein, for a function of isotopy classes of links. -/
def IsSkeinFunction (o : Manifold.Orientation I F) (a z δ : R) {P : Type*} [AddCommGroup P]
    [Module R P] (f : OrientedLinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → P) : Prop :=
  (∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → F × ℝ) (bz : Fin m → ℝ × ℝ → F × ℝ)
      (hp : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) bp) (hm : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) bm)
      (hz : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) bz),
      IsFramedSkeinTriple (thickenedOrientation o) bp bm bz →
      f (OrientedLinkClass.mk bp hp) - f (OrientedLinkClass.mk bm hm) =
        z • f (OrientedLinkClass.mk bz hz)) ∧
  (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (k : Fin n) (c : ℝ × ℝ → F × ℝ)
      (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
      (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (Function.update b k c)),
      IsFramingTwistAt (thickenedOrientation o) b k c →
      f (OrientedLinkClass.mk (Function.update b k c) hc) = a • f (OrientedLinkClass.mk b hb)) ∧
  ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ)
      (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
      (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (Fin.append b (circleBand φ))),
      IsOrientedBall (thickenedOrientation o) φ → Disjoint (φ '' standardBall) (bandSet b) →
      f (OrientedLinkClass.mk (Fin.append b (circleBand φ)) hb') = δ • f (OrientedLinkClass.mk b hb)

/-- The classes of links satisfy no other relations, and they generate: every function of isotopy
classes of links with the three relations is given on classes by exactly one linear map. -/
theorem existsUnique_linearMap_linkClass {P : Type*} [AddCommGroup P] [Module R P]
    {f : OrientedLinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → P} (hf : IsSkeinFunction o a z δ f) :
    ∃! g : FramedSkein (thickenedOrientation o) a z δ →ₗ[R] P,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
        g (linkClass o a z δ b hb) = f (OrientedLinkClass.mk b hb) :=
  ⟨FramedSkein.lift f hf.1 hf.2.1 hf.2.2, fun _ b hb => FramedSkein.lift_mk f _ _ _ b hb,
    fun _ hg => FramedSkein.hom_ext fun n b hb =>
      (hg n b hb).trans (FramedSkein.lift_mk f hf.1 hf.2.1 hf.2.2 b hb).symm⟩

/-- The map that an embedding of thickened surfaces induces takes the class of a link to the class
of its image. -/
theorem map_linkClass {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H' G] [IsManifold J ∞ G]
    {o' : Manifold.Orientation J G} {j : F × ℝ → G × ℝ}
    (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞ j) (hinj : Function.Injective j)
    (ho : (thickenedOrientation o).Preserves (thickenedOrientation o') j) {n : ℕ}
    {b : Fin n → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) :
    FramedSkein.map a z δ hj hinj ho (linkClass o a z δ b hb) =
      linkClass o' a z δ (fun i p => j (b i p)) (hb.comp_of_preserves hj hinj ho) :=
  FramedSkein.map_mk a z δ hj hinj ho b hb

/-- At `(a, z, δ) = (i, 2 i, 1)` no link vanishes over a surface whose thickening lies in space. -/
theorem linkClass_ne_zero {j : F × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) (hinj : Function.Injective j)
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) j) {n : ℕ}
    {b : Fin n → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) :
    linkClass o Complex.I (2 * Complex.I) 1 b hb ≠ 0 :=
  FramedSkein.mk_ne_zero_of_embedding hj hinj ho hb

variable [T2Space F]

/-- An orientation-preserving diffeomorphism of thickened surfaces induces an isomorphism of their
skeins, which takes the class of a link to the class of its image. -/
theorem exists_linearEquiv_linkClass {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H' G] [IsManifold J ∞ G]
    {o' : Manifold.Orientation J G} (j : (F × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), J.prod 𝓘(ℝ, ℝ)⟯ (G × ℝ))
    (ho : (thickenedOrientation o).Preserves (thickenedOrientation o') j) :
    ∃ Φ : FramedSkein (thickenedOrientation o) a z δ ≃ₗ[R]
        FramedSkein (thickenedOrientation o') a z δ,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
        Φ (linkClass o a z δ b hb) = linkClass o' a z δ (fun i p => j (b i p))
          (hb.comp_of_preserves j.contMDiff j.injective ho) := by
  have ho' := ho.diffeomorph_symm
  refine ⟨LinearEquiv.ofLinearMap (FramedSkein.map a z δ j.contMDiff j.injective ho)
    (FramedSkein.map a z δ j.symm.contMDiff j.symm.injective ho') ?_ ?_, fun n b hb =>
      map_linkClass j.contMDiff j.injective ho hb⟩ <;>
  · refine FramedSkein.hom_ext fun n b hb => ?_
    rw [LinearMap.comp_apply, FramedSkein.map_mk, FramedSkein.map_mk]
    exact FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => by simp)

/-- The class of the empty link is the unit. -/
theorem linkClass_empty :
    linkClass o a z δ Fin.elim0 (IsBandFamily.of_fin_zero _) = (1 : FramedSkeinAlgebra o a z δ) :=
  rfl

/-- The product of the classes of two links is the class of the first placed above the second. -/
theorem linkClass_mul_linkClass {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) {b' : Fin n' → ℝ × ℝ → F × ℝ}
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') :
    (linkClass o a z δ b hb * linkClass o a z δ b' hb' : FramedSkeinAlgebra o a z δ) =
      linkClass o a z δ _ (hb.stack hb') :=
  FramedSkeinAlgebra.mul_mk o a z δ b hb b' hb'

open FirstHomology FurtherTheory.SkeinHomology in
/-- The combinations of the links whose projected components have the total class `h` in the first
homology of the surface. -/
def homologySpan {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) (a z δ : R) (h : H1 ℤ S) :
    Submodule R (FramedSkeinAlgebra o a z δ) :=
  Submodule.span R {x | ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → S × ℝ)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
      ∑ i, clsMap ℤ (ContinuousMap.fst.comp (hb.coreLoop i)) = h ∧ x = linkClass o a z δ b hb}

open FirstHomology FurtherTheory.SkeinHomology in
/-- The skein algebra is graded by the first homology of the surface: it is the direct sum of the
spans of the links of each class, the empty link has class zero, and products add the classes. -/
theorem gradedMonoid_homologySpan {S : Type} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [T2Space S] [DecidableEq (H1 ℤ S)] (o : Manifold.Orientation I S)
    (a z δ : R) : SetLike.GradedMonoid (homologySpan o a z δ) ∧
      DirectSum.IsInternal (homologySpan o a z δ) :=
  ⟨{ one_mem := mk_elim0_mem_homologyPiece _
     mul_mem := fun _ _ _ _ hx hy => mul_mem_homologyPiece hx hy },
    isInternal_homologyPiece ContinuousMap.fst⟩

/-- The class of a closed braid of the annulus is that of its bands. -/
theorem linkClass_braidBands {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    linkClass Skein.annulusOrientation a z δ (FramedAnnulus.braidBands w)
      (FramedAnnulus.isBandFamily_braidBands w) = FramedAnnulus.closure a z δ w :=
  rfl

/-- At `(a, z, δ) = (1, 0, 0)` the core of the annulus, the core run backwards and the empty link
have linearly independent classes. -/
theorem linkClass_core_independent (r s t : ℚ)
    (h : r • linkClass Skein.annulusOrientation (1 : ℚ) 0 0
          (FramedAnnulus.braidBands ([] : List (Fin (1 - 1) × Bool)))
          (FramedAnnulus.isBandFamily_braidBands _) +
        s • linkClass Skein.annulusOrientation (1 : ℚ) 0 0
          (fun i p => FramedAnnulus.braidBands ([] : List (Fin (1 - 1) × Bool)) i (-p.1, p.2))
          (FramedAnnulus.isBandFamily_braidBands _).comp_reverse +
        t • (1 : FramedSkeinAlgebra Skein.annulusOrientation (1 : ℚ) 0 0) = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 := by
  have key : ∀ g : ℤ → ℚ, g 0 = 0 → r * g 1 + s * g (-1) + t = 0 := fun g hg => by
    obtain ⟨Φ, hΦ⟩ := FramedAnnulus.exists_degree_algHom (1 : ℚ) 0 0 g rfl rfl hg.symm
    have h' := congrArg Φ h
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_one, map_zero,
      hΦ _ _ _ _ (FramedAnnulus.hasDegree_braidBands _),
      hΦ _ _ _ _ fun i => (FramedAnnulus.hasDegree_braidBands _ i).neg,
      (FramedAnnulus.prod_degree_core g).1, (FramedAnnulus.prod_degree_core g).2] at h'
    simpa using h'
  have h0 := key 0 rfl
  have h1 := key (fun k => if k = 1 then 1 else 0) (by simp)
  have h2 := key (fun k => if k = -1 then 1 else 0) (by simp)
  norm_num at h0 h1 h2
  exact ⟨by linarith, by linarith, h0⟩

/-- Over a surface the value of the circle is forced: `z δ L = (a - a⁻¹) L` for every link `L` with
a component. -/
theorem smul_linkClass_of_pos (hE : Module.finrank ℝ E = 2) (a : Rˣ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hn : 0 < n) :
    (z * δ) • linkClass o (a : R) z δ b hb = ((a : R) - ↑a⁻¹) • linkClass o (a : R) z δ b hb := by
  obtain ⟨b₁, φ, hb₁, hb₂, hcl, hφ, hd, h⟩ :=
    FramedSkein.exists_smul_mk_circle_eq (o := thickenedOrientation o) (z := z) (δ := δ) (a := a)
      (by rw [Module.finrank_prod, hE, Module.finrank_self]) hb ⟨0, hn⟩
  rw [linkClass, ← smul_smul, ← hcl, ← FramedSkein.mk_circle hb₁ hb₂ hφ hd, h, hcl]

/-- On the torus the curves `(p, q)` and `(r, w)` with `p w - q r = 1` do not commute unless the
curve `(p + r, q + w)` vanishes: the commutator of their classes is `z` times its class. -/
theorem linkClass_torus_commutator (a z δ : R) {p q r w : ℤ} (h : p * w - q * r = 1)
    (hx : IsCoprime p q) (hy : IsCoprime r w) (hxy : IsCoprime (p + r) (q + w)) :
    let P := fun {m n : ℤ} (h : IsCoprime m n) =>
      (linkClass Surface.torusOrientation a z δ (slopeBand m n) (isBandFamily_slopeBand h) :
        FramedSkeinAlgebra Surface.torusOrientation a z δ)
    P hx * P hy - P hy * P hx = z • P hxy :=
  SkeinStructure.slopeBand_commutator a z δ h

/-- Over the plane every link has one value, the framed HOMFLYPT polynomial: at the sources'
parameters its class is a unique multiple of that of the empty link. -/
theorem existsUnique_linkClass_eq_smul_one (v : Rˣ) (hz : IsUnit z) (hδ : z * δ = (↑v⁻¹ : R) - v)
    {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b) :
    ∃! c : R, linkClass (Manifold.Orientation.euclidean 2) (↑v⁻¹ : R) z δ b hb =
      c • (1 : FramedSkeinAlgebra (Manifold.Orientation.euclidean 2) (↑v⁻¹ : R) z δ) := by
  let Ψ := (spaceValue v hz hδ).comp (FramedSkein.map (↑v⁻¹ : R) z δ contMDiff_joinEuclidean
    injective_joinEuclidean preserves_joinEuclidean)
  have h1 : Ψ (1 : FramedSkeinAlgebra (Manifold.Orientation.euclidean 2) (↑v⁻¹ : R) z δ) = 1 := by
    rw [LinearMap.comp_apply, show (1 : FramedSkeinAlgebra (Manifold.Orientation.euclidean 2)
      (↑v⁻¹ : R) z δ) = FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _) from rfl,
      FramedSkein.map_mk]
    exact spaceValue_empty v hz hδ _ _
  obtain ⟨c, hc⟩ := FramedSkein.exists_mk_eq_smul_empty (z := z) (δ := δ) v⁻¹.isUnit
    (hb.comp_of_preserves contMDiff_joinEuclidean injective_joinEuclidean preserves_joinEuclidean)
  have h := congrArg (FramedSkein.map (↑v⁻¹ : R) z δ contMDiff_splitEuclidean
    injective_splitEuclidean preserves_splitEuclidean) hc
  rw [map_smul, FramedSkein.map_mk, FramedSkein.map_mk] at h
  have h2 : linkClass (Manifold.Orientation.euclidean 2) (↑v⁻¹ : R) z δ b hb =
      c • (1 : FramedSkeinAlgebra (Manifold.Orientation.euclidean 2) (↑v⁻¹ : R) z δ) := by
    refine (FramedSkein.mk_congr _ _ z δ (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _)
      fun i => funext fun p => (split_joinEuclidean (b i p)).symm)).trans (h.trans ?_)
    exact congrArg _ (FramedSkein.mk_congr _ _ z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0))
  refine ⟨c, h2, fun c' hc' => ?_⟩
  have e := congrArg Ψ (h2.symm.trans hc')
  rw [map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at e
  exact e.symm

/-- The unit is the link without components, and no other element is. -/
theorem isLinkWithProjection_zero_iff (x : FramedSkeinAlgebra o a z δ)
    (c : Fin 0 → C(Circle, F)) : IsLinkWithProjection o a z δ x c ↔ x = 1 := by
  constructor
  · rintro ⟨b, hb, -, -, -, rfl⟩
    obtain rfl : b = Fin.elim0 := funext fun i => i.elim0
    rfl
  · rintro rfl
    exact ⟨Fin.elim0, IsBandFamily.of_fin_zero _, c, fun i => i.elim0, fun i => i.elim0, rfl⟩

omit [T2Space F] in
/-- The components may be listed in any order. -/
theorem isLinkWithProjection_comp {n n' : ℕ} {x : FramedSkeinAlgebra o a z δ}
    {c : Fin n → C(Circle, F)} (h : IsLinkWithProjection o a z δ x c) (σ : Fin n' ≃ Fin n) :
    IsLinkWithProjection o a z δ x (c ∘ σ) := by
  obtain ⟨b, hb, γ, hc, hγ, rfl⟩ := h
  have hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun i => b (σ i)) :=
    ⟨fun i => hb.1 _, fun i => hb.2.1 _, fun i => hb.2.2.1 _,
      fun i j s t s' t' ht ht' he =>
        ⟨σ.injective (hb.2.2.2.1 _ _ s t s' t' ht ht' he).1,
          (hb.2.2.2.1 _ _ s t s' t' ht ht' he).2⟩,
      fun i => hb.2.2.2.2 _⟩
  exact ⟨_, hb', γ ∘ σ, fun i => hc (σ i), fun i => hγ (σ i), FramedSkein.mk_congr _ a z δ
    (OrientedLinkClass.mk_eq_of_reindex hb' hb σ fun _ => rfl).symm⟩

/-- Stacking appends the loops. -/
theorem isLinkWithProjection_mul {n n' : ℕ} {x x' : FramedSkeinAlgebra o a z δ}
    {c : Fin n → C(Circle, F)} {c' : Fin n' → C(Circle, F)}
    (h : IsLinkWithProjection o a z δ x c) (h' : IsLinkWithProjection o a z δ x' c') :
    IsLinkWithProjection o a z δ (x * x') (Fin.append c c') := by
  obtain ⟨b, hb, γ, hc, hγ, rfl⟩ := h
  obtain ⟨b', hb', γ', hc', hγ', rfl⟩ := h'
  refine ⟨_, hb.stack hb', Fin.append γ γ', fun i s => ?_, fun i => ?_,
    FramedSkeinAlgebra.mul_mk o a z δ b hb b' hb'⟩
  · induction i using Fin.addCases with
    | left i => simpa using hc i s
    | right i => simpa using hc' i s
  · induction i using Fin.addCases with
    | left i => simpa using hγ i
    | right i => simpa using hγ' i

/-- The unit circle of the plane as a loop. -/
def unitLoop : C(Circle, ℂ) := ⟨fun z => (z : ℂ), continuous_subtype_val⟩

/-- The circle of the plane, run counterclockwise, is the projection of a knot. -/
theorem exists_isLinkWithProjection_unitLoop (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (a z δ : R) :
    ∃ x, IsLinkWithProjection o a z δ x (fun _ : Fin 1 => unitLoop) := by
  have hb : IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand CircleBand.curve (fun _ => 0) 1 := by
    refine isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => CircleBand.curve)
      (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos)
      (fun _ => contMDiff_iff_contDiff.2 CircleBand.contDiff_curve)
      (fun _ t => CircleBand.periodic_curve t) (fun _ t => CircleBand.mfderiv_curve_ne_zero t)
      (fun _ t t' h => CircleBand.curve_eq_imp h)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ t => BoundarylessManifold.isInteriorPoint)
  exact ⟨_, _, hb, fun _ => unitLoop, fun i s => by
    show ((Circle.exp (2 * π * s) : Circle) : ℂ) = _
    simp [verticalBand, CircleBand.curve], fun _ => ContinuousMap.Homotopic.refl _, rfl⟩

/-- With `(a, z, δ) = (1, 0, 0)` the unit is no knot over the circle of the plane. -/
theorem not_isLinkWithProjection_one :
    ¬ ∀ o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ, IsLinkWithProjection o (1 : ℚ) 0 0 1
      fun _ : Fin 1 => (⟨fun z => (z : ℂ), continuous_subtype_val⟩ : C(Circle, ℂ)) := by
  intro hall
  let o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
    (Module.finBasis ℝ ℂ).orientation
  obtain ⟨b, hb, -, -, -, h⟩ := hall o
  obtain ⟨Ψ, hΨ⟩ := FramedSkein.exists_coreLoop_functional (thickenedOrientation o) (0 : ℚ)
    (fun _ => (0 : ℚ)) (fun _ _ _ => rfl) fun _ => rfl
  have h1 := congrArg Ψ h
  rw [hΨ 1 b hb, show (1 : FramedSkeinAlgebra o (1 : ℚ) 0 0) =
    FramedSkein.mk _ 1 0 0 Fin.elim0 (IsBandFamily.of_fin_zero _) from rfl, hΨ] at h1
  norm_num at h1

/-- The closed braid on one strand has for its projection the core of the annulus run
counterclockwise, as the strand runs. -/
theorem isLinkWithProjection_core : ∀ c : Fin 1 → C(Circle, Circle × ℝ), (∀ w, c 0 w = (w, -1)) →
    IsLinkWithProjection Skein.annulusOrientation (1 : ℚ) 0 0
      (FramedAnnulus.closure (1 : ℚ) 0 0 ([] : List (Fin (1 - 1) × Bool))) c := by
  intro c hc
  have hn : numCycles (strandPerm ([] : List (Fin (1 - 1) × Bool))) = 1 := by decide
  have hb := FramedAnnulus.isBandFamily_braidBands ([] : List (Fin (1 - 1) × Bool))
  let b := fun i : Fin 1 =>
    FramedAnnulus.braidBands ([] : List (Fin (1 - 1) × Bool)) (finCongr hn.symm i)
  have hb' : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b :=
    ⟨fun i => hb.1 _, fun i => hb.2.1 _, fun i => hb.2.2.1 _,
      fun i j s t s' t' ht ht' he =>
        ⟨(finCongr hn.symm).injective (hb.2.2.2.1 _ _ s t s' t' ht ht' he).1,
          (hb.2.2.2.1 _ _ s t s' t' ht ht' he).2⟩,
      fun i => hb.2.2.2.2 _⟩
  refine ⟨b, hb', c, fun i s => ?_, fun _ => ContinuousMap.Homotopic.refl _,
    FramedSkein.mk_congr _ _ _ _
      (OrientedLinkClass.mk_eq_of_reindex hb' hb (finCongr hn.symm) fun _ => rfl).symm⟩
  have h : ∀ k, Function.minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool))) k = 1 :=
    fun k => Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
  rw [Subsingleton.elim i 0, hc]
  simp [b, FramedAnnulus.braidBands, ClosedBraidBand.band, ClosedBraidBand.angle, h,
    strandPos, strand, pagePos]

omit [T2Space F] in
/-- The curves count up to free homotopy. -/
theorem isLinkWithProjection_of_homotopic {n : ℕ} {x : FramedSkeinAlgebra o a z δ}
    {c c' : Fin n → C(Circle, F)} (h : IsLinkWithProjection o a z δ x c)
    (hc : ∀ i, (c i).Homotopic (c' i)) : IsLinkWithProjection o a z δ x c' := by
  obtain ⟨b, hb, γ, hγ, hγc, rfl⟩ := h
  exact ⟨b, hb, γ, hγ, fun i => (hγc i).trans (hc i), rfl⟩

/-- Homotopic loops have one degree under a map to the circle. -/
theorem hasDegree_unique_of_homotopic {X : Type*} [TopologicalSpace X] {γ γ' : C(Circle, X)}
    (h : γ.Homotopic γ') (p : C(X, Circle)) {k l : ℤ}
    (hk : HasDegree (fun s => p (γ (Circle.exp (2 * π * s)))) k)
    (hl : HasDegree (fun s => p (γ' (Circle.exp (2 * π * s)))) l) : k = l := by
  obtain ⟨H⟩ := h
  refine HasDegree.of_family
    (G := fun q => p (H (Set.projIcc (0 : ℝ) 1 zero_le_one q.1, Circle.exp (2 * π * q.2))))
    (by fun_prop) (fun u s => ?_) (by simpa using hk) (by simpa using hl)
  simp [mul_add]

/-- The element determines the class of the curves in homology, for all parameters: two lists of
curves which one element other than zero represents have the same total degree under every map of
the surface to the circle. -/
theorem sum_degree_eq_of_isLinkWithProjection {x : FramedSkeinAlgebra o a z δ} (hx : x ≠ 0)
    {n n' : ℕ} {c : Fin n → C(Circle, F)} {c' : Fin n' → C(Circle, F)}
    (h : IsLinkWithProjection o a z δ x c) (h' : IsLinkWithProjection o a z δ x c')
    (p : C(F, Circle)) {d : Fin n → ℤ} {d' : Fin n' → ℤ}
    (hd : ∀ i, HasDegree (fun s => p (c i (Circle.exp (2 * π * s)))) (d i))
    (hd' : ∀ i, HasDegree (fun s => p (c' i (Circle.exp (2 * π * s)))) (d' i)) :
    ∑ i, d i = ∑ i, d' i := by
  obtain ⟨D, hD⟩ := FramedSkein.exists_degree_decomposition (o := thickenedOrientation o) (a := a)
    (z := z) (δ := δ) (p := fun q : F × ℝ => p q.1) (by fun_prop)
  have key : ∀ {m : ℕ} {c : Fin m → C(Circle, F)} {d : Fin m → ℤ},
      IsLinkWithProjection o a z δ x c →
      (∀ i, HasDegree (fun s => p (c i (Circle.exp (2 * π * s)))) (d i)) →
        D x = Finsupp.single (∑ i, d i) x := by
    rintro m c d ⟨b, hb, γ, hγ, hc, rfl⟩ hd
    refine hD _ b hb d fun i => ?_
    obtain ⟨k, hk⟩ := exists_hasDegree (γ := fun s => p (γ i (Circle.exp (2 * π * s))))
      (by fun_prop) (fun s => by simp [mul_add])
    obtain rfl : k = d i := hasDegree_unique_of_homotopic (hc i) p hk (hd i)
    simpa [hγ] using hk
  exact Finsupp.single_left_injective hx ((key h hd).symm.trans (key h' hd'))

/-- The closed braid on one strand does not represent a null-homotopic curve of the annulus. -/
theorem not_isLinkWithProjection_core_const :
    ¬ IsLinkWithProjection Skein.annulusOrientation (1 : ℚ) 0 0
      (FramedAnnulus.closure (1 : ℚ) 0 0 ([] : List (Fin (1 - 1) × Bool)))
      (fun _ : Fin 1 => ContinuousMap.const Circle ((1, 0) : Circle × ℝ)) := by
  rintro ⟨b, hb, γ, hγ, hc, h⟩
  obtain ⟨Φ, hΦ⟩ := FramedAnnulus.exists_degree_algHom (1 : ℚ) 0 0 (fun k : ℤ => (k : ℚ))
    rfl rfl (by simp)
  have hd : ∀ i, HasDegree (fun u => (b i (u, 0)).1.1) 0 := fun i => by
    obtain ⟨k, hk⟩ := exists_hasDegree (γ := fun s => (γ i (Circle.exp (2 * π * s))).1)
      (by fun_prop) (fun s => by simp [mul_add])
    obtain rfl : k = 0 := hasDegree_unique_of_homotopic (hc i) ContinuousMap.fst hk
      ⟨fun _ => 0, continuous_const, fun _ => by simp, fun _ => by simp⟩
    simpa [hγ] using hk
  have h₁ := congrArg Φ h
  rw [FramedAnnulus.closure, hΦ _ _ _ _ (FramedAnnulus.hasDegree_braidBands _),
    hΦ _ _ _ _ hd, (FramedAnnulus.prod_degree_core fun k : ℤ => (k : ℚ)).1] at h₁
  norm_num at h₁

omit [T2Space F] in
/-- The curves are those of the components in some order: the list of components and the list of
curves are matched by some permutation. -/
theorem isLinkWithProjection_iff_exists_perm {n : ℕ} (x : FramedSkeinAlgebra o a z δ)
    (c : Fin n → C(Circle, F)) : IsLinkWithProjection o a z δ x c ↔
      ∃ (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (σ : Fin n ≃ Fin n),
        (∀ i, (ContinuousMap.fst.comp (hb.coreLoop i)).Homotopic (c (σ i))) ∧
          x = linkClass o a z δ b hb := by
  constructor
  · rintro ⟨b, hb, γ, hγ, hc, rfl⟩
    refine ⟨b, hb, Equiv.refl _, fun i => ?_, rfl⟩
    have e : ContinuousMap.fst.comp (hb.coreLoop i) = γ i := by
      ext w
      obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul w
      simp [IsBandFamily.coreLoop_exp, hγ]
    rw [e]
    exact hc i
  · rintro ⟨b, hb, σ, hc, rfl⟩
    have h : IsLinkWithProjection o a z δ (linkClass o a z δ b hb) (c ∘ σ) :=
      ⟨b, hb, _, fun i s => by simp [IsBandFamily.coreLoop_exp], hc, rfl⟩
    simpa [Function.comp_assoc] using isLinkWithProjection_comp h σ.symm

omit [T2Space F] in
/-- Every link represents the projections of its own components. -/
theorem isLinkWithProjection_mk {n : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) :
    IsLinkWithProjection o a z δ (linkClass o a z δ b hb)
      fun i => ContinuousMap.fst.comp (hb.coreLoop i) :=
  ⟨b, hb, _, fun i s => by simp [IsBandFamily.coreLoop_exp],
    fun _ => ContinuousMap.Homotopic.refl _, rfl⟩

/-- The links with given projections span the whole skein module. -/
theorem span_isLinkWithProjection_eq_top : Submodule.span R
    {x : FramedSkeinAlgebra o a z δ | ∃ (n : ℕ) (c : Fin n → C(Circle, F)),
      IsLinkWithProjection o a z δ x c} = ⊤ := by
  set W := Submodule.span R {x : FramedSkeinAlgebra o a z δ | ∃ (n : ℕ) (c : Fin n → C(Circle, F)),
    IsLinkWithProjection o a z δ x c}
  have h : W.mkQ = 0 := FramedSkein.hom_ext fun n b hb =>
    (Submodule.Quotient.mk_eq_zero W).2
      (Submodule.subset_span ⟨n, _, isLinkWithProjection_mk b hb⟩)
  exact Submodule.eq_top_iff'.2 fun x =>
    (Submodule.Quotient.mk_eq_zero W).1 (LinearMap.congr_fun h x)

/-- On a surface every finite list of loops, also constant, singular or crossing ones, is
represented by a link. -/
theorem exists_isLinkWithProjection (hE : Module.finrank ℝ E = 2) {n : ℕ}
    (c : Fin n → C(Circle, F)) : ∃ x, IsLinkWithProjection o a z δ x c := by
  have hE' : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  obtain ⟨L, κ, ⟨b, hb, -, hbκ⟩, hκ⟩ :=
    Skein.Homotopy.exists_hasCores_homotopic (I := I.prod 𝓘(ℝ, ℝ)) hE'
      fun i => ContinuousMap.prodMk (c i) (ContinuousMap.const Circle (0 : ℝ))
  exact ⟨_, b, hb, fun i => ContinuousMap.fst.comp (κ i), fun i s => congrArg Prod.fst (hbκ i s),
    fun i => (ContinuousMap.Homotopic.refl ContinuousMap.fst).comp (hκ i), rfl⟩

/-- The curve of the torus that goes `m` times around the first circle and `n` times around the
second. -/
def torusCurve (m n : ℤ) : C(Circle, Circle × Circle) :=
  ⟨fun w => (w ^ m, w ^ n), by fun_prop⟩

/-- On the torus every curve `(m, n)` is represented by a knot, and no element other than zero
represents two of these curves. -/
theorem exists_isLinkWithProjection_torusCurve (m n : ℤ) :
    (∃ x, IsLinkWithProjection Surface.torusOrientation a z δ x fun _ : Fin 1 => torusCurve m n) ∧
      ∀ x ≠ 0, ∀ m' n',
        (IsLinkWithProjection Surface.torusOrientation a z δ x fun _ : Fin 1 => torusCurve m n) →
        (IsLinkWithProjection Surface.torusOrientation a z δ x fun _ : Fin 1 => torusCurve m' n') →
          m = m' ∧ n = n' := by
  have hpow : ∀ k : ℤ, HasDegree (fun s => Circle.exp (2 * π * s) ^ k) k := fun k =>
    ⟨fun u => k * (2 * π * u), by fun_prop, fun u => by simp, fun u => by ring⟩
  refine ⟨exists_isLinkWithProjection (by simp [Module.finrank_prod]) _, fun x hx m' n' h h' => ?_⟩
  constructor
  · simpa using sum_degree_eq_of_isLinkWithProjection hx h h' ContinuousMap.fst
      (fun _ => hpow m) fun _ => hpow m'
  · simpa using sum_degree_eq_of_isLinkWithProjection hx h h' ContinuousMap.snd
      (fun _ => hpow n) fun _ => hpow n'

/-- A constant loop of the plane is represented by a knot, though it is no projection of one. -/
theorem exists_isLinkWithProjection_const : ∀ o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ,
    ∃ x, IsLinkWithProjection o (1 : ℚ) 0 0 x fun _ : Fin 1 => ContinuousMap.const Circle (0 : ℂ) :=
  fun _ => exists_isLinkWithProjection Complex.finrank_real_complex _

/-- The winding about the core of the projection of a knot of the annulus depends only on the
class of the knot. -/
theorem hasDegree_eq_of_isLinkWithProjection
    {x : FramedSkeinAlgebra Skein.annulusOrientation (1 : ℚ) 0 0}
    {c c' : Fin 1 → C(Circle, Circle × ℝ)}
    (h : IsLinkWithProjection Skein.annulusOrientation (1 : ℚ) 0 0 x c)
    (h' : IsLinkWithProjection Skein.annulusOrientation (1 : ℚ) 0 0 x c') {k l : ℤ}
    (hk : HasDegree (fun s => (c 0 (Circle.exp (2 * π * s))).1) k)
    (hl : HasDegree (fun s => (c' 0 (Circle.exp (2 * π * s))).1) l) : k = l := by
  obtain ⟨Φ, hΦ⟩ := FramedAnnulus.exists_degree_algHom (1 : ℚ) 0 0 (fun k : ℤ => (k : ℚ))
    rfl rfl (by simp)
  have key : ∀ {c : Fin 1 → C(Circle, Circle × ℝ)} {m : ℤ},
      IsLinkWithProjection Skein.annulusOrientation (1 : ℚ) 0 0 x c →
        HasDegree (fun s => (c 0 (Circle.exp (2 * π * s))).1) m → Φ x = m := by
    rintro c m ⟨b, hb, γ, hγ, hc, rfl⟩ hm
    have hd : ∀ i, HasDegree (fun u => (b i (u, 0)).1.1) m := fun i => by
      obtain ⟨k, hk⟩ := exists_hasDegree (γ := fun s => (γ i (Circle.exp (2 * π * s))).1)
        (by fun_prop) (fun s => by simp [mul_add])
      obtain rfl : k = m := hasDegree_unique_of_homotopic (hc i) ContinuousMap.fst hk
        (by rwa [Subsingleton.elim i 0])
      simpa [hγ] using hk
    rw [hΦ _ _ _ _ hd]
    simp
  exact_mod_cast (key h hk).symm.trans (key h' hl)

/-- The closed braid on one strand does not represent the core run backwards. -/
theorem not_isLinkWithProjection_core_reversed : ∀ c : Fin 1 → C(Circle, Circle × ℝ),
    (∀ w, c 0 w = (w⁻¹, -1)) → ¬ IsLinkWithProjection Skein.annulusOrientation (1 : ℚ) 0 0
      (FramedAnnulus.closure (1 : ℚ) 0 0 ([] : List (Fin (1 - 1) × Bool))) c := by
  intro c hc h
  have h1 : (1 : ℤ) = -1 := hasDegree_eq_of_isLinkWithProjection
    (isLinkWithProjection_core (fun _ => ⟨fun w => (w, -1), by fun_prop⟩) fun _ => rfl) h
    ⟨fun u => 2 * π * u, by fun_prop, fun u => by simp, fun u => by push_cast; ring⟩
    ⟨fun u => -(2 * π * u), by fun_prop, fun u => by simp [hc],
      fun u => by push_cast; ring⟩
  norm_num at h1

/-- Twice the core of the annulus is no knot over the core: only a link itself counts, no multiple
of it. -/
theorem not_isLinkWithProjection_core_double : ∀ c : Fin 1 → C(Circle, Circle × ℝ),
    (∀ w, c 0 w = (w, -1)) → ¬ IsLinkWithProjection Skein.annulusOrientation (1 : ℚ) 0 0
      ((2 : ℚ) • FramedAnnulus.closure (1 : ℚ) 0 0 ([] : List (Fin (1 - 1) × Bool))) c := by
  rintro c hcore ⟨b, hb, γ, hγ, hc, h⟩
  obtain ⟨Φ, hΦ⟩ := FramedAnnulus.exists_degree_algHom (1 : ℚ) 0 0 (fun k : ℤ => (k : ℚ))
    rfl rfl (by simp)
  have hd : ∀ i, HasDegree (fun u => (b i (u, 0)).1.1) 1 := fun i => by
    obtain ⟨k, hk⟩ := exists_hasDegree (γ := fun s => (γ i (Circle.exp (2 * π * s))).1)
      (by fun_prop) (fun s => by simp [mul_add])
    obtain rfl : k = 1 := hasDegree_unique_of_homotopic (hc i) ContinuousMap.fst hk (by
      rw [Subsingleton.elim i 0]
      exact ⟨fun u => 2 * π * u, by fun_prop, fun u => by simp [hcore],
        fun u => by push_cast; ring⟩)
    simpa [hγ] using hk
  have h₁ := congrArg Φ h
  rw [map_smul, FramedAnnulus.closure, hΦ _ _ _ _ (FramedAnnulus.hasDegree_braidBands _),
    hΦ _ _ _ _ hd, (FramedAnnulus.prod_degree_core fun k : ℤ => (k : ℚ)).1] at h₁
  norm_num at h₁

/-- The element determines the free homotopy classes of the curves: at `(1, 0, δ)` two lists of
curves which one element represents agree up to order and free homotopy, if no curve is
null-homotopic. -/
theorem exists_equiv_of_isLinkWithProjection [Nontrivial R] {x : FramedSkeinAlgebra o (1 : R) 0 δ}
    {n n' : ℕ} {c : Fin n → C(Circle, F)} {c' : Fin n' → C(Circle, F)}
    (h : IsLinkWithProjection o 1 0 δ x c) (h' : IsLinkWithProjection o 1 0 δ x c')
    (hc : ∀ i p, ¬ (c i).Homotopic (ContinuousMap.const Circle p))
    (hc' : ∀ i p, ¬ (c' i).Homotopic (ContinuousMap.const Circle p)) :
    ∃ σ : Fin n ≃ Fin n', ∀ i, (c i).Homotopic (c' (σ i)) := by
  have hfst : ∀ {κ κ' : C(Circle, F × ℝ)}, κ.Homotopic κ' →
      (ContinuousMap.fst.comp κ).Homotopic (ContinuousMap.fst.comp κ') :=
    fun hκ => (ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hκ
  have hcore : ∀ {m : ℕ} {b : Fin m → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
      {γ d : Fin m → C(Circle, F)}, (∀ i s, γ i (Circle.exp (2 * π * s)) = (b i (s, 0)).1) →
      (∀ i, (γ i).Homotopic (d i)) →
        ∀ i, (ContinuousMap.fst.comp (hb.coreLoop i)).Homotopic (d i) := by
    intro m b hb γ d hγ hd i
    have e : ContinuousMap.fst.comp (hb.coreLoop i) = γ i := by
      ext w
      obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul w
      simp [IsBandFamily.coreLoop_exp, hγ]
    exact e ▸ hd i
  obtain ⟨b, hb, γ, hγ, hd, rfl⟩ := h
  obtain ⟨b', hb', γ', hγ', hd', hx⟩ := h'
  obtain ⟨σ, hσ⟩ := FramedSkein.exists_equiv_coreLoop_homotopic _ hx
    (fun i p hp => hc i p.1 ((hcore hb hγ hd i).symm.trans (hfst hp)))
    fun i p hp => hc' i p.1 ((hcore hb' hγ' hd' i).symm.trans (hfst hp))
  exact ⟨σ, fun i => (hcore hb hγ hd i).symm.trans ((hfst (hσ i)).trans (hcore hb' hγ' hd' (σ i)))⟩

omit [T2Space F] in
/-- For one curve this is the source's notion: `x` is the class of a knot `K_α` representing `α`. -/
theorem isLinkWithProjection_fin_one_iff (x : FramedSkeinAlgebra o a z δ) (α : C(Circle, F)) :
    IsLinkWithProjection o a z δ x (fun _ : Fin 1 => α) ↔
      ∃ (K : Fin 1 → ℝ × ℝ → F × ℝ) (hK : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) K),
        (ContinuousMap.fst.comp (hK.coreLoop 0)).Homotopic α ∧
          x = linkClass o a z δ K hK := by
  rw [isLinkWithProjection_iff_exists_perm]
  exact ⟨fun ⟨K, hK, _, h, hx⟩ => ⟨K, hK, h 0, hx⟩,
    fun ⟨K, hK, h, hx⟩ => ⟨K, hK, Equiv.refl _, fun i => by rwa [Subsingleton.elim i 0], hx⟩⟩

/-- Knots `K_α`, `K_β` representing any two curves of a surface exist, and their two products are
links representing `α` and `β`. -/
theorem exists_knots_representing (hE : Module.finrank ℝ E = 2) (α β : C(Circle, F)) :
    ∃ x y : FramedSkeinAlgebra o a z δ, IsLinkWithProjection o a z δ x (fun _ : Fin 1 => α) ∧
      IsLinkWithProjection o a z δ y (fun _ : Fin 1 => β) ∧
      IsLinkWithProjection o a z δ (x * y) ![α, β] ∧
      IsLinkWithProjection o a z δ (y * x) ![α, β] := by
  obtain ⟨x, hx⟩ := exists_isLinkWithProjection (o := o) (a := a) (z := z) (δ := δ) hE
    fun _ : Fin 1 => α
  obtain ⟨y, hy⟩ := exists_isLinkWithProjection (o := o) (a := a) (z := z) (δ := δ) hE
    fun _ : Fin 1 => β
  refine ⟨x, y, hx, hy, ?_, ?_⟩
  · convert isLinkWithProjection_mul hx hy using 1
    ext i w
    fin_cases i <;> rfl
  · convert isLinkWithProjection_comp (isLinkWithProjection_mul hy hx)
      (Equiv.swap (0 : Fin 2) 1) using 1
    ext i w
    fin_cases i <;> rfl

end ProjectedLinkSanity

end Homfly

end
