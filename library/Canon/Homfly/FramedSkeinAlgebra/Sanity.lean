/-
Tests for the framed HOMFLYPT skein algebra of an oriented surface.
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Homfly.FramedSkein.Sanity
import Canon.Lemmas.FurtherTheory.Homfly.TwoRelations
import Canon.Lemmas.Skein.FramedSkein.UnlinkLinking
import Canon.Lemmas.Homfly.FramedSkein.AnnulusCommute
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegreeHom
import Canon.Lemmas.Homfly.FramedSkein.DegreeGrading
import Canon.Lemmas.Homfly.FramedSkein.SlopeBracket
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Plane
import Canon.Lemmas.Homfly.FramedSkein.SlopePowerSums
import Canon.Lemmas.Homfly.FramedSkein.StackedSlopes
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.PictureNonempty
import Canon.Lemmas.Skein.ThickTorusEmbedding
import Canon.Lemmas.SkeinStructure.TorusCurves.Commutator
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum
import Canon.Models.FurtherTheory.Homfly.HomologyGrading.Product

/-!
# Tests for `Homfly.FramedSkeinAlgebra` and its product

On a connected surface, at `z δ = a - a⁻¹` with `z` and `δ` units, the two relations which Morton
and Samuelson print define the algebra; they leave the empty link open, and its value is added by
that of one small unknot.

The product puts the first link above the second, the empty link is the unit, and at `z = 0`,
`a = 1` the number of components makes the product multiplicative.  On the torus the meridian
above the longitude is a Hopf link in space and the longitude above the meridian is split, so
the product is not commutative; the commutator of two curves which meet once is `z` times the
curve of the sum of their classes.  An embedding of surfaces induces a homomorphism, and on the
annulus the product is commutative and adds the degrees around the core; on any surface it adds the
degrees of the projections along a map to the circle, and the classes in the first homology of the
surface grade the algebra at all scalars.
Diffeomorphic surfaces have isomorphic algebras, with a split circle equal to `δ`.  In the plane
a flat circle is `δ` and a band with one right-handed turn more is `a` times the band, so the
orientation of the thickened surface is seen.  At the parameters of Morton and Samuelson on the
torus, `SL₂(ℤ)` acts by automorphisms permuting the elements `P_x`, and these satisfy the bracket
`[P_x, P_y] = (s^D - s^(-D)) P_(x+y)` in the algebra itself.
-/

namespace Homfly.FramedSkeinAlgebra

open scoped Manifold ContDiff
open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] {R : Type*} [CommRing R]
  (o : Manifold.Orientation I F) (a z δ : R)

/-- The unit of the algebra is the class of the empty link. -/
theorem one_def : (1 : FramedSkeinAlgebra o a z δ) =
    FramedSkein.mk _ a z δ Fin.elim0 (IsBandFamily.of_fin_zero _) :=
  rfl

/-- At any `δ` the algebra has the sources' value of the circle on non-empty links:
`z δ L = (a - a⁻¹) L`, by a kink on a component of `L`. -/
theorem smul_mk_eq_of_pos (hE : Module.finrank ℝ E = 2) (a : Rˣ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hn : 0 < n) :
    ofLinks o (a : R) z δ (Finsupp.single (OrientedLinkClass.mk b hb) (z * δ)) =
      ofLinks o (a : R) z δ (Finsupp.single (OrientedLinkClass.mk b hb) ((a : R) - ↑a⁻¹)) := by
  rw [ofLinks_single, ofLinks_single]
  exact FramedSkein.smul_smul_mk_eq_of_pos
    (by rw [Module.finrank_prod, hE, Module.finrank_self]) hb hn

/-- A flat circle split from a link is `δ` times the link. -/
theorem mk_append_circleBand {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (Fin.append b (circleBand φ)))
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hd : Disjoint (φ '' standardBall) (bandSet b)) :
    (FramedSkein.mk _ a z δ _ hb' : FramedSkeinAlgebra o a z δ) =
      δ • FramedSkein.mk _ a z δ b hb :=
  FramedSkein.mk_circle hb hb' hφ hd

/-- A small unknot is the scalar `δ` times the unit, the value `ev(P₁) 1` of the source. -/
theorem mk_circleBand_eq_smul_one {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (circleBand φ))
    (hφ : IsOrientedBall (thickenedOrientation o) φ) :
    FramedSkein.mk (thickenedOrientation o) a z δ (circleBand φ) hb = δ • 1 := by
  have h0 : IsBandFamily (I.prod 𝓘(ℝ, ℝ))
      (Fin.append (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) (circleBand φ)) :=
    (IsBandFamily.of_fin_zero _).append hb (Set.disjoint_left.2 fun x ⟨i, _⟩ => i.elim0)
  rw [one_def, ← FramedSkein.mk_circle (IsBandFamily.of_fin_zero _) h0 hφ
    (Set.disjoint_right.2 fun x ⟨i, _⟩ => i.elim0)]
  exact FramedSkein.mk_congr _ a z δ
    (OrientedLinkClass.mk_eq_of_reindex _ _ (finCongr (Nat.zero_add 1).symm) fun i => by
      simp [Fin.elim0_append])

omit [T2Space F] in
/-- The two relations that Morton and Samuelson print, for a function of the links in the thickened
surface: switch and smooth, `f L₊ - f L₋ = z f L₀`, and framing change, `f L' = a f L`. -/
def HasPrintedRelations {P : Type*} [AddCommGroup P] [Module R P]
    (f : OrientedLinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → P) : Prop :=
  (∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → F × ℝ) (bz : Fin m → ℝ × ℝ → F × ℝ)
    (hp : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) bp) (hm : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) bm)
    (hz : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) bz), IsFramedSkeinTriple (thickenedOrientation o) bp bm bz →
      f (OrientedLinkClass.mk bp hp) - f (OrientedLinkClass.mk bm hm) =
        z • f (OrientedLinkClass.mk bz hz)) ∧
  ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (k : Fin n) (c : ℝ × ℝ → F × ℝ)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (Function.update b k c)),
    IsFramingTwistAt (thickenedOrientation o) b k c →
      f (OrientedLinkClass.mk (Function.update b k c) hc) = a • f (OrientedLinkClass.mk b hb)

omit [T2Space F] in
variable {o a z} in
/-- The two printed relations say nothing about the empty link: a function which has them may take
any other value there. -/
theorem HasPrintedRelations.congr {P : Type*} [AddCommGroup P] [Module R P]
    {f f' : OrientedLinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → P} (h : HasPrintedRelations o a z f)
    (hf : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b), 0 < n →
      f' (OrientedLinkClass.mk b hb) = f (OrientedLinkClass.mk b hb)) :
    HasPrintedRelations o a z f' := by
  refine ⟨fun n m bp bm bz hp hm hz h' => ?_, fun n b k c hb hc h' => ?_⟩
  · have hn : 0 < n := by
      obtain ⟨-, -, -, -, -, ⟨i, -⟩, -⟩ := h'
      exact i.pos
    have hm' : 0 < m := by
      obtain ⟨φ, -, -, -, -, -, -, -, -, hz', -⟩ := h'
      obtain ⟨-, i, -⟩ := nonempty_of_inter_image_eq hz' zeroSmoothing_inter_standardBall_nonempty
      exact i.pos
    rw [hf _ _ hp hn, hf _ _ hm hn, hf _ _ hz hm', h.1 n m bp bm bz hp hm hz h']
  · rw [hf _ _ hc k.pos, hf _ _ hb k.pos, h.2 n b k c hb hc h']

/-- On a connected surface without boundary, at `z δ = a - a⁻¹` with `z` a unit, the functions of
links which extend to the algebra are those with the two printed relations which also give one
small unknot `δ` times the value of the empty link. -/
theorem exists_linearMap_iff_hasPrintedRelations [BoundarylessManifold I F] [ConnectedSpace F]
    (hE : Module.finrank ℝ E = 2) {a z : Rˣ} {δ : R} (hδ : (z : R) * δ = (a : R) - ↑a⁻¹)
    {P : Type*} [AddCommGroup P] [Module R P]
    (f : OrientedLinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → P)
    {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hO : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (circleBand φ)) :
    (∃ L : FramedSkeinAlgebra o (a : R) z δ →ₗ[R] P, ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ)
      (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
      L (FramedSkein.mk _ _ _ _ b hb) = f (OrientedLinkClass.mk b hb)) ↔
    HasPrintedRelations o (a : R) z f ∧ f (OrientedLinkClass.mk (circleBand φ) hO) =
      δ • f (OrientedLinkClass.mk Fin.elim0 (IsBandFamily.of_fin_zero _)) :=
  (FurtherTheory.SplitCircle.exists_linearMap_iff
    (by rw [Module.finrank_prod, hE, Module.finrank_self]) hδ hφ hO f).trans and_assoc.symm

/-- **The skein of Morton and Samuelson.** On a connected surface without boundary, at
`z δ = a - a⁻¹` with `z` and `δ` units, the two printed relations alone define the algebra: every
function of links with these relations agrees on the non-empty links with exactly one linear map. -/
theorem existsUnique_linearMap_of_hasPrintedRelations [BoundarylessManifold I F] [ConnectedSpace F]
    (hE : Module.finrank ℝ E = 2) {a z δ : Rˣ} (hδ : (z : R) * δ = (a : R) - ↑a⁻¹)
    {P : Type*} [AddCommGroup P] [Module R P]
    {f : OrientedLinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → P} (h : HasPrintedRelations o (a : R) z f) :
    ∃! L : FramedSkeinAlgebra o (a : R) z δ →ₗ[R] P, ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ)
      (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b), 0 < n →
      L (FramedSkein.mk _ _ _ _ b hb) = f (OrientedLinkClass.mk b hb) := by
  have hE' : Module.finrank ℝ (E × ℝ) = 3 := by rw [Module.finrank_prod, hE, Module.finrank_self]
  obtain ⟨φ, hφ, -⟩ := exists_isOrientedBall (thickenedOrientation o) hE'
    (BoundarylessManifold.isInteriorPoint (x := (Classical.arbitrary F, (0 : ℝ)))) Filter.univ_mem
  have hO := (FurtherTheory.SplitCircle.isBandFamily_append (IsBandFamily.of_fin_zero Fin.elim0) hφ
    (Set.disjoint_right.2 fun x ⟨i, _⟩ => i.elim0)).of_append_right
  let f' : OrientedLinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → P := fun L =>
    if componentCount L = 0 then (↑δ⁻¹ : R) • f (OrientedLinkClass.mk (circleBand φ) hO) else f L
  have hf' : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b), 0 < n →
      f' (OrientedLinkClass.mk b hb) = f (OrientedLinkClass.mk b hb) := fun n b hb hn =>
    if_neg hn.ne'
  obtain ⟨L, hL⟩ := (exists_linearMap_iff_hasPrintedRelations o hE hδ f' hφ hO).2
    ⟨h.congr hf', by
      rw [hf' 1 _ hO one_pos, show f' (OrientedLinkClass.mk Fin.elim0 _) = _ from if_pos rfl,
        smul_smul, Units.mul_inv, one_smul]⟩
  have hone : ∀ L : FramedSkeinAlgebra o (a : R) z δ →ₗ[R] P,
      L 1 = (↑δ⁻¹ : R) • L (FramedSkein.mk _ _ _ _ (circleBand φ) hO) := fun L => by
    rw [mk_circleBand_eq_smul_one o _ _ _ hO hφ, map_smul, smul_smul, Units.inv_mul, one_smul]
  have hL₁ := fun n b hb hn => (hL n b hb).trans (hf' n b hb hn)
  refine ⟨L, hL₁, fun L' hL' => FramedSkein.hom_ext fun n b hb => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl : b = Fin.elim0 := funext fun i => i.elim0
    exact (hone L').trans ((congrArg _ ((hL' 1 _ hO one_pos).trans (hL₁ 1 _ hO one_pos).symm)).trans
      (hone L).symm)
  · exact (hL' n b hb hn).trans (hL₁ n b hb hn).symm

/-- The product of the algebra is the stacking product. -/
theorem mul_def (x y : FramedSkeinAlgebra o a z δ) : x * y = mul o a z δ x y :=
  rfl

/-- The product of two links is the stack of the first above the second. -/
theorem mk_mul_mk {n n' : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (b' : Fin n' → ℝ × ℝ → F × ℝ)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') :
    ∃ (c : Fin (n + n') → ℝ × ℝ → F × ℝ) (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c),
      mul o a z δ (FramedSkein.mk (thickenedOrientation o) a z δ b hb)
          (FramedSkein.mk (thickenedOrientation o) a z δ b' hb') =
        FramedSkein.mk (thickenedOrientation o) a z δ c hc ∧
      (∀ i p, 0 < (c (Fin.castAdd n' i) p).2 ∧ (c (Fin.castAdd n' i) p).1 = (b i p).1) ∧
      ∀ i p, (c (Fin.natAdd n i) p).2 < 0 ∧ (c (Fin.natAdd n i) p).1 = (b' i p).1 := by
  refine ⟨_, hb.stack hb', mul_mk o a z δ b hb b' hb', fun i p => ?_, fun i p => ?_⟩
  · simp [Height.up, Real.exp_pos]
  · simp [Height.down, Real.exp_pos]

/-- Products of classes are classes, and the component count is multiplicative. -/
theorem component_functional_mul (c : R) {n n' : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (b' : Fin n' → ℝ × ℝ → F × ℝ)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') :
    ∃ Ψ : FramedSkeinAlgebra o 1 0 c →ₗ[R] R,
      Ψ (FramedSkein.mk (thickenedOrientation o) 1 0 c b hb *
          FramedSkein.mk (thickenedOrientation o) 1 0 c b' hb') = c ^ n * c ^ n' ∧
      Ψ 1 = 1 := by
  obtain ⟨Ψ, hΨ⟩ := FramedSkein.exists_component_functional (thickenedOrientation o) c
  refine ⟨Ψ, ?_, (hΨ 0 Fin.elim0 (IsBandFamily.of_fin_zero _)).trans (pow_zero c)⟩
  show Ψ (mul o 1 0 c _ _) = _
  rw [mul_mk, hΨ, pow_add]

/-- The meridian band above the longitude band is, seen in space, a link of total linking
number `2`. -/
theorem linking_mul_meridian_longitude :
    ∀ Ψ : FramedSkein (Manifold.Orientation.euclidean 3) Complex.I (2 * Complex.I) 1 →ₗ[ℂ] ℂ,
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (k : ℤ),
        totalLinkingIntegral b = 4 * Real.pi * k →
        Ψ (FramedSkein.mk (Manifold.Orientation.euclidean 3) Complex.I (2 * Complex.I) 1 b hb) =
          Complex.I ^ k) →
      Ψ (FramedSkein.map (o := thickenedOrientation Surface.torusOrientation)
          (o' := Manifold.Orientation.euclidean 3) Complex.I (2 * Complex.I) 1
          TorusChart.contMDiff_thickTorusEmbedding TorusChart.injective_thickTorusEmbedding
          TorusChart.preserves_thickTorusEmbedding
          (mul Surface.torusOrientation Complex.I (2 * Complex.I) 1
            (FramedSkein.mk _ _ _ _ (slopeBand 1 0) (isBandFamily_slopeBand isCoprime_one_left))
            (FramedSkein.mk _ _ _ _ (slopeBand 0 1)
              (isBandFamily_slopeBand isCoprime_one_right)))) = -1 := by
  intro Ψ hΨ
  rw [mul_mk]
  erw [FramedSkein.map_mk]
  refine (hΨ _ _ _ 2 ?_).trans (by simp)
  exact (totalLinkingIntegral_stack_slopeBands 1 0 0 1).trans (by norm_num)

/-- The product of the torus is not commutative: meridian and longitude differ. -/
theorem mul_meridian_longitude_ne :
    mul Surface.torusOrientation Complex.I (2 * Complex.I) 1
        (FramedSkein.mk _ _ _ _ (slopeBand 1 0) (isBandFamily_slopeBand isCoprime_one_left))
        (FramedSkein.mk _ _ _ _ (slopeBand 0 1) (isBandFamily_slopeBand isCoprime_one_right)) ≠
      mul Surface.torusOrientation Complex.I (2 * Complex.I) 1
        (FramedSkein.mk _ _ _ _ (slopeBand 0 1) (isBandFamily_slopeBand isCoprime_one_right))
        (FramedSkein.mk _ _ _ _ (slopeBand 1 0) (isBandFamily_slopeBand isCoprime_one_left)) := by
  intro h
  obtain ⟨Ψ, hΨ⟩ := FramedSkein.exists_linking_functional
  have h1 := linking_mul_meridian_longitude Ψ hΨ
  rw [h, mul_mk] at h1
  erw [FramedSkein.map_mk] at h1
  have h2 := (hΨ _ _ _ 0
    (by exact (totalLinkingIntegral_stack_slopeBands 0 1 1 0).trans (by norm_num))).symm.trans h1
  norm_num at h2

/-- The commutator of meridian and longitude is seen in space as `z` times the diagonal. -/
theorem linking_commutator_meridian_longitude :
    ∀ Ψ : FramedSkein (Manifold.Orientation.euclidean 3) Complex.I (2 * Complex.I) 1 →ₗ[ℂ] ℂ,
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (k : ℤ),
        totalLinkingIntegral b = 4 * Real.pi * k →
        Ψ (FramedSkein.mk (Manifold.Orientation.euclidean 3) Complex.I (2 * Complex.I) 1 b hb) =
          Complex.I ^ k) →
      let T := FramedSkein.map (o := thickenedOrientation Surface.torusOrientation)
          (o' := Manifold.Orientation.euclidean 3) Complex.I (2 * Complex.I) 1
          TorusChart.contMDiff_thickTorusEmbedding TorusChart.injective_thickTorusEmbedding
          TorusChart.preserves_thickTorusEmbedding
      let m : FramedSkeinAlgebra Surface.torusOrientation Complex.I (2 * Complex.I) 1 :=
        FramedSkein.mk _ _ _ _ (slopeBand 1 0) (isBandFamily_slopeBand isCoprime_one_left)
      let l : FramedSkeinAlgebra Surface.torusOrientation Complex.I (2 * Complex.I) 1 :=
        FramedSkein.mk _ _ _ _ (slopeBand 0 1) (isBandFamily_slopeBand isCoprime_one_right)
      Ψ (T (m * l)) - Ψ (T (l * m)) = 2 * Complex.I *
        Ψ (T (FramedSkein.mk _ _ _ _ (slopeBand 1 1)
          (isBandFamily_slopeBand isCoprime_one_left))) := by
  intro Ψ hΨ T m l
  have h1 : Ψ (T (m * l)) = -1 := linking_mul_meridian_longitude Ψ hΨ
  have h2 : Ψ (T (l * m)) = 1 := by
    show Ψ (T (mul _ _ _ _ l m)) = 1
    rw [mul_mk]
    erw [FramedSkein.map_mk]
    exact (hΨ _ _ _ 0
      (by exact (totalLinkingIntegral_stack_slopeBands 0 1 1 0).trans (by norm_num))).trans
      (zpow_zero _)
  have h3 : totalLinkingIntegral
      (fun i x => TorusChart.thickTorusEmbedding (slopeBand 1 1 i x)) =
        4 * Real.pi * ((1 : ℤ) : ℝ) := by
    have e : ∀ t : ℝ, edgeCurve (fun i x => TorusChart.thickTorusEmbedding (slopeBand 1 1 i x))
        0 t = fun u => GaussLinking.torusPoint (TorusChart.radius t) ((1 : ℤ) * (2 * Real.pi * u))
          ((1 : ℤ) * (2 * Real.pi * u)) := fun t => by
      funext u
      simp only [edgeCurve, slopeBand, Torus.slopeParam, TorusChart.thickTorusEmbedding_exp,
        Knot.coords3_apply, GaussLinking.torusPoint]
      simp
    rw [totalLinkingIntegral, Fin.sum_univ_one, Fin.sum_univ_one, e, e,
      (gaussLinking_unit_slope 1 1 1 1 (by norm_num : (-1 : ℝ) < 1)).1]
    push_cast
    ring
  have h4 : Ψ (T (FramedSkein.mk _ _ _ _ (slopeBand 1 1)
      (isBandFamily_slopeBand isCoprime_one_left))) = Complex.I := by
    erw [FramedSkein.map_mk]
    exact (hΨ _ _ _ 1 h3).trans (zpow_one _)
  rw [h1, h2, h4, mul_assoc, Complex.I_mul_I]
  norm_num

/-- **The order of the product**, seen in space: the linking functional exists, and it sends the
meridian of the torus above the longitude, a Hopf link in space, to `-1` and the longitude above
the meridian, which is split, to `1`. -/
theorem exists_linking_mul :
    ∃ Ψ : FramedSkein (Manifold.Orientation.euclidean 3) Complex.I (2 * Complex.I) 1 →ₗ[ℂ] ℂ,
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (k : ℤ),
        totalLinkingIntegral b = 4 * Real.pi * k →
        Ψ (FramedSkein.mk (Manifold.Orientation.euclidean 3) Complex.I (2 * Complex.I) 1 b hb) =
          Complex.I ^ k) ∧
      ∀ (m l : FramedSkeinAlgebra Surface.torusOrientation Complex.I (2 * Complex.I) 1),
        m = FramedSkein.mk _ _ _ _ (slopeBand 1 0) (isBandFamily_slopeBand isCoprime_one_left) →
        l = FramedSkein.mk _ _ _ _ (slopeBand 0 1) (isBandFamily_slopeBand isCoprime_one_right) →
        Ψ (FramedSkein.map (o := thickenedOrientation Surface.torusOrientation)
          (o' := Manifold.Orientation.euclidean 3) Complex.I (2 * Complex.I) 1
          TorusChart.contMDiff_thickTorusEmbedding TorusChart.injective_thickTorusEmbedding
          TorusChart.preserves_thickTorusEmbedding (mul _ _ _ _ m l)) = -1 ∧
        Ψ (FramedSkein.map (o := thickenedOrientation Surface.torusOrientation)
          (o' := Manifold.Orientation.euclidean 3) Complex.I (2 * Complex.I) 1
          TorusChart.contMDiff_thickTorusEmbedding TorusChart.injective_thickTorusEmbedding
          TorusChart.preserves_thickTorusEmbedding (mul _ _ _ _ l m)) = 1 := by
  obtain ⟨Ψ, hΨ⟩ := FramedSkein.exists_linking_functional
  refine ⟨Ψ, hΨ, ?_⟩
  rintro m l rfl rfl
  refine ⟨linking_mul_meridian_longitude Ψ hΨ, ?_⟩
  rw [mul_mk]
  erw [FramedSkein.map_mk]
  exact (hΨ _ _ _ 0
    (by exact (totalLinkingIntegral_stack_slopeBands 0 1 1 0).trans (by norm_num))).trans
    (zpow_zero _)

/-- **The commutator of two curves of the torus which meet once**, at all scalars: for vectors
`(p, q)` and `(r, w)` of determinant `1` the first curve above the second, less the second above the
first, is `z` times the curve of the class `(p + r, q + w)`.  With the other order of stacking the
right side would change its sign. -/
theorem mul_sub_mul_slopeBand (a z δ : R) {p q r w : ℤ} (h : p * w - q * r = 1)
    (hx : IsCoprime p q) (hy : IsCoprime r w) (hxy : IsCoprime (p + r) (q + w)) :
    mul Surface.torusOrientation a z δ
        (FramedSkein.mk _ _ _ _ (slopeBand p q) (isBandFamily_slopeBand hx))
        (FramedSkein.mk _ _ _ _ (slopeBand r w) (isBandFamily_slopeBand hy)) -
      mul Surface.torusOrientation a z δ
        (FramedSkein.mk _ _ _ _ (slopeBand r w) (isBandFamily_slopeBand hy))
        (FramedSkein.mk _ _ _ _ (slopeBand p q) (isBandFamily_slopeBand hx)) =
      z • FramedSkein.mk _ _ _ _ (slopeBand (p + r) (q + w)) (isBandFamily_slopeBand hxy) :=
  SkeinStructure.slopeBand_commutator a z δ h

/-- An embedding of surfaces induces a map which respects products. -/
theorem map_mul_of_embedding {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F'] [T2Space F']
    (o' : Manifold.Orientation I' F') {f : F → F'} (hf : ContMDiff I I' ∞ f)
    (hinj : Function.Injective f) (ho : o.Preserves o' f) (x y : FramedSkeinAlgebra o a z δ) :
    let f' := FramedSkein.map (o := thickenedOrientation o) (o' := thickenedOrientation o')
      a z δ (contMDiff_prodMap_id hf) (hinj.prodMap Function.injective_id)
      (preserves_prodMap_id_of_contMDiff hf ho)
    f' (x * y) = f' x * f' y ∧ f' 1 = 1 := by
  intro f'
  refine ⟨LinearMap.congr_fun (LinearMap.congr_fun
    (?_ : (mul o a z δ).compr₂ f' = (mul o' a z δ).compl₁₂ f' f') x) y, ?_⟩
  · refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun n' b' hb' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, f']
    erw [mul_mk, FramedSkein.map_mk, FramedSkein.map_mk, FramedSkein.map_mk, mul_mk]
    refine FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_)
    induction i using Fin.addCases <;> simp [Prod.map]
  · show f' (FramedSkein.mk _ a z δ Fin.elim0 (IsBandFamily.of_fin_zero _)) = _
    erw [FramedSkein.map_mk]
    exact FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0)

/-- Diffeomorphic oriented surfaces have isomorphic skein algebras. -/
theorem exists_algEquiv_of_diffeomorph {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F'] [T2Space F']
    (o' : Manifold.Orientation I' F') (f : F ≃ₘ⟮I, I'⟯ F') (ho : o.Preserves o' f)
    (ho' : o'.Preserves o f.symm) :
    ∃ Φ : FramedSkeinAlgebra o a z δ ≃ₐ[R] FramedSkeinAlgebra o' a z δ,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
        Φ (FramedSkein.mk _ a z δ b hb) = FramedSkein.mk _ a z δ
          (fun i p => (f (b i p).1, (b i p).2))
          (hb.comp_of_preserves (contMDiff_prodMap_id f.contMDiff)
            (f.injective.prodMap Function.injective_id)
            (preserves_prodMap_id_of_contMDiff f.contMDiff ho)) := by
  let g := FramedSkein.map (o := thickenedOrientation o) (o' := thickenedOrientation o') a z δ
    (contMDiff_prodMap_id f.contMDiff) (f.injective.prodMap Function.injective_id)
    (preserves_prodMap_id_of_contMDiff f.contMDiff ho)
  let g' := FramedSkein.map (o := thickenedOrientation o') (o' := thickenedOrientation o) a z δ
    (contMDiff_prodMap_id f.symm.contMDiff) (f.symm.injective.prodMap Function.injective_id)
    (preserves_prodMap_id_of_contMDiff f.symm.contMDiff ho')
  have h : g.comp g' = LinearMap.id := by
    refine FramedSkein.hom_ext fun n b hb => ?_
    simp only [g, g', LinearMap.comp_apply, LinearMap.id_apply]
    rw [FramedSkein.map_mk, FramedSkein.map_mk]
    exact FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => by simp [Prod.map])
  have h' : g'.comp g = LinearMap.id := by
    refine FramedSkein.hom_ext fun n b hb => ?_
    simp only [g, g', LinearMap.comp_apply, LinearMap.id_apply]
    rw [FramedSkein.map_mk, FramedSkein.map_mk]
    exact FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => by simp [Prod.map])
  refine ⟨AlgEquiv.ofLinearEquiv (LinearEquiv.ofLinearMap g g' h h')
    (map_mul_of_embedding o a z δ o' f.contMDiff f.injective ho 0 0).2
    (fun x y => (map_mul_of_embedding o a z δ o' f.contMDiff f.injective ho x y).1),
    fun n b hb => FramedSkein.map_mk a z δ (contMDiff_prodMap_id f.contMDiff)
      (f.injective.prodMap Function.injective_id)
      (preserves_prodMap_id_of_contMDiff f.contMDiff ho) b hb⟩

/-- The grading by homology, at `a = 1`, `z = 0`, `δ = 1`: for a map of the surface to the circle
a homomorphism sends a link to a power of the unit `u`, the exponent being the sum over its
components of the degrees of their projections.  So the product adds the degrees. -/
theorem exists_grading {q : F → Circle} (hq : Continuous q) (u : Rˣ) :
    ∃ Φ : FramedSkeinAlgebra o (1 : R) 0 1 →ₐ[R] R,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
        (d : Fin n → ℤ), (∀ i, HasDegree (fun s => q (b i (s, 0)).1) (d i)) →
          Φ (FramedSkein.mk _ 1 0 1 b hb) = ((u ^ ∑ i, d i : Rˣ) : R) := by
  have hp : Continuous fun x : F × ℝ => q x.1 := hq.comp continuous_fst
  have hex : ∀ c : R, c = ((u ^ (0 : ℤ) : Rˣ) : R) → ∃ Ψ : FramedSkeinAlgebra o 1 0 c →ₗ[R] R,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
        (d : Fin n → ℤ), (∀ i, HasDegree (fun s => q (b i (s, 0)).1) (d i)) →
          Ψ (FramedSkein.mk _ 1 0 c b hb) = ∏ i, ((u ^ d i : Rˣ) : R) := by
    rintro c rfl
    exact FramedSkein.exists_degree_functional (o := thickenedOrientation o) hp
      fun k => ((u ^ k : Rˣ) : R)
  obtain ⟨Ψ, hΨ⟩ := hex 1 (by simp)
  have key : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
      (d : Fin n → ℤ), (∀ i, HasDegree (fun s => q (b i (s, 0)).1) (d i)) →
        Ψ (FramedSkein.mk _ 1 0 1 b hb) = ((u ^ ∑ i, d i : Rˣ) : R) := fun n b hb d hd => by
    rw [hΨ n b hb d hd, ← Units.coe_prod]
    congr 1
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
  refine ⟨AlgHom.ofLinearMap Ψ
    ((key 0 _ (IsBandFamily.of_fin_zero _) Fin.elim0 fun i => i.elim0).trans (by simp))
    fun x y => ?_, key⟩
  have hm : (mul o 1 0 1).compr₂ Ψ = (LinearMap.mul R R).compl₁₂ Ψ Ψ := by
    refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun m c hc => ?_
    choose d hd using fun i => exists_hasDegree_band (p := fun x : F × ℝ => q x.1) hp hb i
    choose d' hd' using fun i => exists_hasDegree_band (p := fun x : F × ℝ => q x.1) hp hc i
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    rw [mul_mk, key _ _ _ (Fin.append d d') fun i => ?_, key _ _ _ d hd, key _ _ _ d' hd',
      Fin.sum_univ_add, ← Units.val_mul, ← zpow_add]
    · simp
    · induction i using Fin.addCases with
      | left i => simpa using hd i
      | right i => simpa using hd' i
  exact LinearMap.congr_fun (LinearMap.congr_fun hm x) y

/-- The grading by homology, at all scalars: for a map of the surface to the circle every element
is the sum of its parts, a link lies in the degree that is the sum of the degrees of the
projections of its components, and the product adds the degrees. -/
theorem exists_homology_grading {q : F → Circle} (hq : Continuous q) :
    ∃ D : FramedSkeinAlgebra o a z δ →ₐ[R] AddMonoidAlgebra (FramedSkeinAlgebra o a z δ) ℤ,
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
        (d : Fin n → ℤ), (∀ i, HasDegree (fun s => q (b i (s, 0)).1) (d i)) →
          D (FramedSkein.mk _ a z δ b hb) =
            AddMonoidAlgebra.single (∑ i, d i) (FramedSkein.mk _ a z δ b hb)) ∧
      ∀ x, (D x).coeff.sum (fun _ y => y) = x := by
  have hp : Continuous fun x : F × ℝ => q x.1 := hq.comp continuous_fst
  obtain ⟨D₀, hD₀⟩ := FramedSkein.exists_degree_decomposition (o := thickenedOrientation o)
    (a := a) (z := z) (δ := δ) hp
  let D : FramedSkeinAlgebra o a z δ →ₗ[R] AddMonoidAlgebra (FramedSkeinAlgebra o a z δ) ℤ :=
    (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap.comp D₀
  have hD : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
        (d : Fin n → ℤ), (∀ i, HasDegree (fun s => q (b i (s, 0)).1) (d i)) →
          D (FramedSkein.mk _ a z δ b hb) =
            AddMonoidAlgebra.single (∑ i, d i) (FramedSkein.mk _ a z δ b hb) := fun n b hb d hd =>
    congrArg AddMonoidAlgebra.ofCoeff (hD₀ n b hb d hd)
  have hm : (mul o a z δ).compr₂ D =
      (LinearMap.mul R (AddMonoidAlgebra (FramedSkeinAlgebra o a z δ) ℤ)).compl₁₂ D D := by
    refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun m c hc => ?_
    choose d hd using fun i => exists_hasDegree_band (p := fun x : F × ℝ => q x.1) hp hb i
    choose d' hd' using fun i => exists_hasDegree_band (p := fun x : F × ℝ => q x.1) hp hc i
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    rw [mul_mk, hD _ _ _ (Fin.append d d') fun i => ?_, hD _ _ _ d hd, hD _ _ _ d' hd',
      Fin.sum_univ_add, AddMonoidAlgebra.single_mul_single]
    · simp only [Fin.append_left, Fin.append_right]
      exact congrArg _ (mul_mk o a z δ b hb c hc).symm
    · induction i using Fin.addCases with
      | left i => simpa using hd i
      | right i => simpa using hd' i
  refine ⟨AlgHom.ofLinearMap D
    ((hD 0 _ (IsBandFamily.of_fin_zero _) Fin.elim0 fun i => i.elim0).trans rfl)
    fun x y => LinearMap.congr_fun (LinearMap.congr_fun hm x) y, hD, fun x => ?_⟩
  have hs : (Finsupp.lsum R fun _ : ℤ => (LinearMap.id : FramedSkeinAlgebra o a z δ →ₗ[R] _)).comp
      D₀ = LinearMap.id := FramedSkein.hom_ext fun n b hb => by
    choose d hd using fun i => exists_hasDegree_band (p := fun x : F × ℝ => q x.1) hp hb i
    simp [hD₀ n b hb d hd]
  exact LinearMap.congr_fun hs x

/-- **The grading by the first homology of the surface**, at all scalars: the algebra is the direct
sum of pieces `A h`, for `h` in `H₁(F; ℤ)`; a link lies in the piece of the sum of the classes of
its components, and the product of elements of `A h` and `A h'` lies in `A (h + h')`. -/
theorem exists_grading_firstHomology {F : Type} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F)
    [DecidableEq (FirstHomology.H1 ℤ F)] :
    ∃ A : FirstHomology.H1 ℤ F → Submodule R (FramedSkeinAlgebra o a z δ),
      DirectSum.IsInternal A ∧
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
        FramedSkein.mk _ a z δ b hb ∈
          A (∑ i, FirstHomology.clsMap ℤ (ContinuousMap.fst.comp (hb.coreLoop i)))) ∧
      ∀ h h' x y, x ∈ A h → y ∈ A h' → mul o a z δ x y ∈ A (h + h') :=
  ⟨FurtherTheory.SkeinHomology.homologyPiece _ a z δ ContinuousMap.fst,
    FurtherTheory.SkeinHomology.isInternal_homologyPiece _,
    fun n b hb => Submodule.subset_span ⟨n, b, hb, rfl, rfl⟩,
    fun _ _ _ _ => FurtherTheory.SkeinHomology.mul_mem_homologyPiece⟩

section Torus

variable {K : Type*} [Field K] (v s : Kˣ)

/-- At the sources' parameters `(v⁻¹, s - s⁻¹, (v⁻¹ - v) / (s - s⁻¹))` the elements `P_x` of
the torus satisfy the bracket of Morton and Samuelson in the algebra. -/
theorem commutator_slopePowerSum (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) {x y : ℤ × ℤ}
    {A B S : TorusAlgebra v s} (hA : TorusAlgebra.IsSlopePowerSum v s x A)
    (hB : TorusAlgebra.IsSlopePowerSum v s y B)
    (hS : TorusAlgebra.IsSlopePowerSum v s (x + y) S) :
    A * B - B * A = (((s ^ (x.1 * y.2 - x.2 * y.1) : Kˣ) : K) -
      ((s ^ (-(x.1 * y.2 - x.2 * y.1)) : Kˣ) : K)) • S :=
  (TorusAlgebra.IsSlopePowerSum.commutator hs hA hB).2 S hS

/-- **The bracket of Morton and Samuelson.**  Where `s` has infinite order the torus has elements
`P_x`, the curve itself for a primitive vector, and `P_x P_y - P_y P_x` is
`(s^D - s^(-D)) P_(x + y)` for `D = det (x, y)`.  So the curves of the classes `(1, 0)` and `(0, 1)`
have the commutator `(s - s⁻¹) P_(1, 1)`. -/
theorem exists_mul_sub_mul_eq (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) :
    ∃ P : ℤ × ℤ → TorusAlgebra v s,
      (∀ x, x ≠ 0 → TorusAlgebra.IsSlopePowerSum v s x (P x)) ∧
      (∀ p q (h : IsCoprime p q),
        P (p, q) = FramedSkein.mk _ _ _ _ (slopeBand p q) (isBandFamily_slopeBand h)) ∧
      ∀ x y, mul _ _ _ _ (P x) (P y) - mul _ _ _ _ (P y) (P x) =
        (((s ^ (x.1 * y.2 - x.2 * y.1) : Kˣ) : K) -
          ((s ^ (-(x.1 * y.2 - x.2 * y.1)) : Kˣ) : K)) • P (x + y) := by
  obtain ⟨P, h0, hP⟩ := TorusAlgebra.exists_slopeFamily (v := v) hs
  refine ⟨P, hP, fun p q h => SkeinStructure.isSlopePowerSum_eq_slopeBand v s h (hP _ ?_),
    TorusAlgebra.satisfiesBracket_slopeFamily hs h0 hP⟩
  rintro h0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
  exact not_isCoprime_zero_zero h

/-- `SL₂(ℤ)` acts on the algebra of the torus by automorphisms which permute the `P_x`. -/
theorem exists_algEquiv_of_matrix (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ Φ : TorusAlgebra v s ≃ₐ[K] TorusAlgebra v s,
      (∀ e, Φ e = TorusAlgebra.mappingClassMap _ _ _ γ e) ∧
      ∀ (x : ℤ × ℤ) (P : TorusAlgebra v s), TorusAlgebra.IsSlopePowerSum v s x P →
        TorusAlgebra.IsSlopePowerSum v s
          (γ 0 0 * x.1 + γ 0 1 * x.2, γ 1 0 * x.1 + γ 1 1 * x.2) (Φ P) :=
  TorusAlgebra.exists_algEquiv_mappingClassMap v s γ

end Torus

/-- The skein algebra of the annulus is commutative. -/
theorem annulus_mul_comm (x y : FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    x * y = y * x :=
  mul_comm_annulus a z δ x y

/-- At `a = 1`, `z = 0`, `δ = 1` the degree around the core is a grading: a homomorphism sends a
link to the power of a unit `u` by its total degree, so the product adds degrees. -/
theorem exists_degree_grading (u : Rˣ) :
    ∃ Φ : FramedSkeinAlgebra Skein.annulusOrientation (1 : R) 0 1 →ₐ[R] R,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (d : Fin n → ℤ),
        (∀ i, HasDegree (fun s => (b i (s, 0)).1.1) (d i)) →
          Φ (FramedSkein.mk _ 1 0 1 b hb) = ((u ^ ∑ i, d i : Rˣ) : R) := by
  obtain ⟨Φ, hΦ⟩ := FramedAnnulus.exists_degree_algHom (1 : R) 0 1 (fun k => ((u ^ k : Rˣ) : R))
    rfl rfl (by simp)
  refine ⟨Φ, fun n b hb d hd => ?_⟩
  rw [hΦ n b hb d hd, ← Units.coe_prod]
  congr 1
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-- The splitting of three-space as the thickened plane induces a surjection of skeins, with the
empty link going to the unit. -/
theorem surjective_map_planeSplit :
    let Φ := FramedSkein.map (o := Manifold.Orientation.euclidean 3)
      (o' := thickenedOrientation PlaneSpanning.planeProd) a z δ
      PlaneSpanning.contMDiff_planeSplit PlaneSpanning.injective_planeSplit
      PlaneSpanning.preserves_planeSplit
    Function.Surjective Φ ∧ Φ (FramedSkein.mk (Manifold.Orientation.euclidean 3) a z δ Fin.elim0
      (IsBandFamily.of_fin_zero _)) = (1 : FramedSkeinAlgebra PlaneSpanning.planeProd a z δ) := by
  intro Φ
  refine ⟨LinearMap.range_eq_top.1 (top_le_iff.1 fun y _ => ?_),
    (FramedSkein.map_mk ..).trans (FramedSkein.mk_congr _ _ z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0))⟩
  have hq : (LinearMap.range Φ).mkQ = 0 := FramedSkein.hom_ext fun n b hb => by
    set e : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => !₂[q.1.1, q.1.2, q.2]
    have he : ∀ q, PlaneSpanning.planeSplit (e q) = q := fun q => by
      simp [PlaneSpanning.planeSplit, e]
    have hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p => e (b i p) := fun i => by
      have h := hb.1 i
      exact (Skein.contDiff_vec3 (contMDiff_iff_contDiff.1 h.fst.fst)
        (contMDiff_iff_contDiff.1 h.fst.snd) (contMDiff_iff_contDiff.1 h.snd)).contMDiff
    have hb' : IsBandFamily (𝓡 3) fun i p => e (b i p) := by
      refine ⟨hs, fun i s t => congrArg e (hb.2.1 i s t), fun i s t ht u w huw => ?_,
        fun i j s t s' t' ht ht' h => hb.2.2.2.1 i j s t s' t' ht ht'
          ((he _).symm.trans ((congrArg PlaneSpanning.planeSplit h).trans (he _))),
        fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
      have hcomp := mfderiv_comp (I'' := (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (g := PlaneSpanning.planeSplit) (f := fun p => e (b i p)) (s, t)
        (PlaneSpanning.contMDiff_planeSplit.mdifferentiableAt (by simp))
        ((hs i).mdifferentiableAt (by simp))
      rw [show (PlaneSpanning.planeSplit ∘ fun p => e (b i p)) = b i from
        funext fun p => he _] at hcomp
      refine hb.2.2.1 i s t ht ?_
      rw [hcomp]
      exact congrArg (fun w => mfderiv _ _ PlaneSpanning.planeSplit _ w) huw
    exact (Submodule.Quotient.mk_eq_zero _).2
      ⟨FramedSkein.mk (Manifold.Orientation.euclidean 3) _ z δ _ hb', (FramedSkein.map_mk ..).trans
        (FramedSkein.mk_congr _ _ z δ (OrientedLinkClass.mk_eq_of_reindex _ hb (Equiv.refl _)
          fun i => funext fun p => he _))⟩
  exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hq y)

/-- At the parameters of the sources, `a = v⁻¹`, `z` a unit and `z δ = v⁻¹ - v`, the algebra of
the plane is the ring of scalars: every element is one multiple of the unit, and the unit is free.
Without the circle relation beside the empty link a small unknot would be a second free
generator. -/
theorem existsUnique_algebraMap_plane (v : Rˣ) {z δ : R} (hz : IsUnit z)
    (hδ : z * δ = (↑v⁻¹ : R) - v)
    (x : FramedSkeinAlgebra PlaneSpanning.planeProd (↑v⁻¹ : R) z δ) :
    ∃! c : R, x = c • (1 : FramedSkeinAlgebra PlaneSpanning.planeProd (↑v⁻¹ : R) z δ) := by
  obtain ⟨hΦ, hone⟩ := surjective_map_planeSplit (↑v⁻¹ : R) z δ
  let G : FramedSkeinAlgebra PlaneSpanning.planeProd (↑v⁻¹ : R) z δ →ₗ[R] R :=
    (spaceValue v hz hδ).comp ((FramedSkein.map
      (o := thickenedOrientation Skein.annulusOrientation)
      (o' := Manifold.Orientation.euclidean 3) (↑v⁻¹ : R) z δ contMDiff_unknotTube
      injective_unknotTube preserves_unknotTube).comp PlaneSpanning.planeToAnnulus)
  have hG : G 1 = 1 :=
    (congrArg (spaceValue v hz hδ)
      ((congrArg _ (map_one PlaneSpanning.planeAlgHom)).trans (FramedSkein.map_mk
        (o := thickenedOrientation Skein.annulusOrientation)
        (o' := Manifold.Orientation.euclidean 3) (↑v⁻¹ : R) z δ contMDiff_unknotTube
        injective_unknotTube preserves_unknotTube Fin.elim0
        (IsBandFamily.of_fin_zero _)))).trans (spaceValue_empty v hz hδ _ _)
  obtain ⟨w, rfl⟩ := hΦ x
  have hex : ∃ c : R, w = c • FramedSkein.mk (Manifold.Orientation.euclidean 3) _ z δ Fin.elim0
      (IsBandFamily.of_fin_zero _) :=
    (FramedSkein.existsUnique_smul_empty z δ v hz hδ w).exists
  obtain ⟨c, rfl⟩ := hex
  refine ⟨c, (map_smul _ c _).trans (congrArg (c • ·) hone), fun c' hc' => ?_⟩
  have h1 := congrArg G (((map_smul _ c _).trans (congrArg (c • ·) hone)).symm.trans hc')
  erw [map_smul, map_smul, hG] at h1
  simpa using h1.symm

/-- The value of the unknot, `ev(P₁) 1` in the source: in the plane the flat circle about the
origin is `δ` times the empty link, whatever `δ` is, so it is neither erased nor left free; if
`z δ = v⁻¹ - v` then `z` times it is `v⁻¹ - v` times the empty link. -/
theorem circle_plane (a z δ : R) :
    ∃ (hb : IsBandFamily ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (circleBand fun p : EuclideanSpace ℝ (Fin 3) => ((p 0, p 1), p 2)))
      (he : IsBandFamily ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (Fin.elim0 : Fin 0 → ℝ × ℝ → (ℝ × ℝ) × ℝ)),
      ofLinks (Manifold3.realLine.prod Manifold3.realLine) a z δ
          (Finsupp.single (OrientedLinkClass.mk _ hb) 1) =
        ofLinks (Manifold3.realLine.prod Manifold3.realLine) a z δ
          (Finsupp.single (OrientedLinkClass.mk _ he) δ) ∧
      ∀ v : Rˣ, z * δ = (↑v⁻¹ : R) - v →
        ofLinks (Manifold3.realLine.prod Manifold3.realLine) a z δ
            (Finsupp.single (OrientedLinkClass.mk _ hb) z) =
          ofLinks (Manifold3.realLine.prod Manifold3.realLine) a z δ
            (Finsupp.single (OrientedLinkClass.mk _ he) ((↑v⁻¹ : R) - v)) := by
  have hb : IsBandFamily ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (circleBand PlaneSpanning.planeSplit) :=
    (FramedSkein.mk_flat_circle (R := ℤ) 0 0 0).1.of_append_right.comp_of_preserves
      PlaneSpanning.contMDiff_planeSplit PlaneSpanning.injective_planeSplit
      PlaneSpanning.preserves_planeSplit
  have h : FramedSkein.mk (thickenedOrientation PlaneSpanning.planeProd) a z δ _ hb = δ • 1 :=
    mk_circleBand_eq_smul_one _ _ z δ hb ⟨PlaneSpanning.contMDiff_planeSplit,
      PlaneSpanning.preserves_planeSplit, PlaneSpanning.injective_planeSplit.injOn⟩
  refine ⟨hb, IsBandFamily.of_fin_zero _, ?_, fun v hv => ?_⟩
  · exact (ofLinks_single ..).trans
      ((one_smul R _).trans (h.trans (ofLinks_single PlaneSpanning.planeProd a z δ _ _ δ).symm))
  · rw [← hv]
    exact (ofLinks_single ..).trans ((congrArg (z • ·) h).trans ((smul_smul z δ _).trans
      (ofLinks_single PlaneSpanning.planeProd a z δ _ _ (z * δ)).symm))

open KauffmanSphere.Unlink in
/-- Crossings and framings are read with the orientation of the surface followed by the height:
in the plane a flat band about a circle with one right-handed turn more is `a` times the flat
band, and not `a⁻¹` times it. -/
theorem twist_plane (a z δ : R) {j : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ}
    (hj : ∀ p, j p = ((p 0, p 1), p 2)) :
    ∃ (hb : IsBandFamily ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i x => j (flatBands 1 i x))
      (hc : IsBandFamily ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        fun i x => j (Function.update (flatBands 1) 0 (turnedBand 0) i x)),
      ofLinks (Manifold3.realLine.prod Manifold3.realLine) a z δ
          (Finsupp.single (OrientedLinkClass.mk _ hc) 1) =
        ofLinks (Manifold3.realLine.prod Manifold3.realLine) a z δ
          (Finsupp.single (OrientedLinkClass.mk _ hb) a) := by
  obtain rfl : j = PlaneSpanning.planeSplit := funext hj
  have hE : IsFramingTwistAt (Manifold.Orientation.euclidean 3) (flatBands 1) 0 (turnedBand 0) :=
    ⟨isBandFamily_flatBands 1, isBandFamily_update_flatBands 1 0,
      ⟨id, strictMono_id, fun s => turnedBand_zero 1 0 s⟩,
      ⟨_, 1, _, isBandFamily_flatBands 1, rfl⟩, ⟨_, 1, _, isBandFamily_update_flatBands 1 0, rfl⟩,
      rfl, rfl, isFramingTwist_update_flatBands 1 0 rfl rfl⟩
  have hpos := PlaneSpanning.preserves_planeSplit
  refine ⟨hE.1.comp_of_preserves PlaneSpanning.contMDiff_planeSplit
      PlaneSpanning.injective_planeSplit hpos,
    hE.2.1.comp_of_preserves PlaneSpanning.contMDiff_planeSplit
      PlaneSpanning.injective_planeSplit hpos, ?_⟩
  have h := congrArg (FramedSkein.map (o' := thickenedOrientation PlaneSpanning.planeProd) a z δ
    PlaneSpanning.contMDiff_planeSplit PlaneSpanning.injective_planeSplit hpos)
    (FramedSkein.mk_twist (a := a) (z := z) (δ := δ) hE.1 hE.2.1 hE)
  rw [map_smul, FramedSkein.map_mk, FramedSkein.map_mk] at h
  exact (ofLinks_single ..).trans ((one_smul R _).trans
    (h.trans (ofLinks_single PlaneSpanning.planeProd a z δ _ _ a).symm))

end Homfly.FramedSkeinAlgebra
