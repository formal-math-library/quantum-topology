/-
Tests for the knots that Berge enumerated.
-/
import Canon.Knot.DoublyPrimitive.Sanity
import Canon.Knot.Framing.Sanity
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.Kirby.PositiveCores.Reorient
import Canon.Lemmas.Kirby.TrefoilSphere
import Canon.Lemmas.Knot.DoublyPrimitiveMap
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Links2.DualKnot.Generator
import Canon.Lemmas.Links2.DualKnot.Unknot
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.UnitFramedBracket
import Canon.Lemmas.FurtherTheorems.BergeKnots.DualFraming
import Canon.Lemmas.FurtherTheorems.BergeKnots.HomologyClass
import Canon.Lemmas.FurtherTheorems.BergeKnots.Loops
import Canon.Lemmas.FurtherTheorems.BergeKnots.SurgeryCore
import Canon.Lemmas.FurtherTheorems.BergeKnots.SurgeryReversal
import Canon.Lemmas.FurtherTheorems.BergeKnots.Trefoil
import Canon.Lemmas.FurtherTheorems.BergeKnots.Unknot
import Canon.Lemmas.ShortProofs.SurgeryHQFT.SurgeryMapSource
import Canon.Manifold3.LensSpace.Sanity
import Canon.FurtherTheorems.BergeKnots
import Canon.FurtherTheorems.BergePair.Sanity

/-!
# Tests for the Berge knots

* A loop in a lens space has one class modulo `p`, which is its class in the first homology.  The
  core of one solid torus has class `1` and the core of the other one class `q`.  The reversed loop
  has the opposite class, and a loop that is run through `n` times has `n` times the class.
* The lens space `L(18, 11)` of the pretzel knot `P(-2, 3, 7)` has a class on Berge's list, and
  `L(10, 1)` has none.
* Every knot with a framing has a dual knot, and only one up to diffeomorphism.  The two knots have
  homeomorphic complements, so that the trefoil is not dual to the unknot.  An integral surgery on
  the dual knot gives the sphere back, and with the orientation reversed its slope is positive if
  the framing is.  The dual knot generates the first homology of its manifold, which has the
  absolute value of the framing as order, so that the sphere contains no dual knot of a zero-framed
  knot.  The dual knot of the unknot with framing `p` is a core of `L(p, -1)`.
* The unknot and the trefoil are Berge knots, and a connected sum of eight trefoils is not.
* A Berge knot is doubly primitive, and a surgery on it gives a lens space with a class on Berge's
  list.
* Being a Berge knot depends on the unoriented isotopy class only.  The mirror image of a Berge knot
  is one.
-/

namespace FurtherTheorems.BergeKnots.BergeKnotsSanity

open scoped Manifold ContDiff unitInterval
open Knot Manifold3

/-- The unit sphere of four-dimensional Euclidean space. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-! ### The class of a loop -/

section Class

open Manifold3.ComplexSphere

variable {p : ℕ} {q : ℤ}

/-- A loop whose line is moved by the `a`-th deck transformation has the class `q a`. -/
theorem hasCoreClass_iff (hp : 0 < p) (hq : IsCoprime (p : ℤ) q)
    {Γ : ℝ → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (hΓ : Continuous Γ) {a : ℤ}
    (h : ∀ t, Γ (t + 2 * Real.pi) = turn p q a (Γ t)) (k : ℤ) :
    HasCoreClass (fun t => LensSpace.mk p q (Γ t)) k ↔ q * a ≡ k [ZMOD p] :=
  hasCoreClass_iff_of_line hp hq hΓ h k

/-- **The class of a closed curve is its class in the first homology**, counted in multiples of the
class of the core `b`. -/
theorem hasCoreClass_iff_curveClass (hp : 0 < p) (hq : IsCoprime (p : ℤ) q)
    {b : C(Circle, LensSpace p q)}
    (hb : ∀ t : ℝ, b (Circle.exp t) = LensSpace.mk p q (corePoint (t / p)))
    (c : C(Circle, LensSpace p q)) (k : ℤ) : HasCoreClass (fun t => c (Circle.exp t)) k ↔
      StandardForms.Blanchfield.curveClass c = k • StandardForms.Blanchfield.curveClass b :=
  BergeKnots.hasCoreClass_iff_curveClass hp hq hb c k

/-- The core `z = 0` has class `1`. -/
theorem hasCoreClass_core (hp : 0 < p) (hq : IsCoprime (p : ℤ) q)
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hγ : ∀ t : ℝ, (γ t : EuclideanSpace ℂ (Fin 2)) = !₂[0, Complex.exp (t / p * Complex.I)]) :
    HasCoreClass (fun t => LensSpace.mk p q (γ t)) 1 := by
  obtain ⟨u, v, huv⟩ := id hq
  have hv : q * v ≡ 1 [ZMOD p] := Int.modEq_iff_dvd.2 ⟨u, by linear_combination -huv⟩
  obtain rfl : γ = fun t => rightPoint ((1 : ℤ) * t / p) :=
    funext fun t => Subtype.ext ((hγ t).trans (by simp [rightPoint]))
  exact (hasCoreClass_iff hp hq (by fun_prop) (rightPoint_add hv) 1).2 hv

/-- The other core, `w = 0`, has class `q`. -/
theorem hasCoreClass_otherCore (hp : 0 < p) (hq : IsCoprime (p : ℤ) q)
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hγ : ∀ t : ℝ, (γ t : EuclideanSpace ℂ (Fin 2)) = !₂[Complex.exp (t / p * Complex.I), 0]) :
    HasCoreClass (fun t => LensSpace.mk p q (γ t)) q := by
  obtain rfl : γ = fun t => leftPoint ((1 : ℤ) * t / p) :=
    funext fun t => Subtype.ext ((hγ t).trans (by simp [leftPoint]))
  exact (hasCoreClass_iff hp hq (by fun_prop) (leftPoint_add 1) q).2 (by rw [mul_one])

/-- Every loop has a class. -/
theorem exists_class (hp : 0 < p) (hq : IsCoprime (p : ℤ) q) {γ : ℝ → LensSpace p q}
    (hγ : Continuous γ) (hper : ∀ t, γ (t + 2 * Real.pi) = γ t) : ∃ k, HasCoreClass γ k := by
  obtain ⟨Γ, a, hΓ, h, ha⟩ := exists_line hp hq hγ hper
  obtain rfl : (fun t => LensSpace.mk p q (Γ t)) = γ := funext h
  exact ⟨q * a, (hasCoreClass_iff hp hq hΓ ha _).2 rfl⟩

/-- The class of a loop is a number modulo `p`. -/
theorem hasCoreClass_iff_modEq (hp : 0 < p) (hq : IsCoprime (p : ℤ) q) {γ : ℝ → LensSpace p q}
    {k l : ℤ} (hk : HasCoreClass γ k) : HasCoreClass γ l ↔ k ≡ l [ZMOD p] := by
  have ⟨F, h0, h1, hF⟩ := hk
  have hγ : Continuous γ := (F.continuous.comp (by fun_prop : Continuous fun t : ℝ =>
    ((0 : I), t))).congr h0
  obtain ⟨Γ, a, hΓ, h, ha⟩ := exists_line hp hq hγ fun t => by rw [← h0, hF, h0]
  obtain rfl : (fun t => LensSpace.mk p q (Γ t)) = γ := funext h
  rw [hasCoreClass_iff hp hq hΓ ha] at hk ⊢
  exact ⟨hk.symm.trans, hk.trans⟩

/-- The reversed loop has the opposite class. -/
theorem hasCoreClass_reverse {γ : ℝ → LensSpace p q} {k : ℤ} (h : HasCoreClass γ k) :
    HasCoreClass (fun t => γ (-t)) (-k) := by
  obtain ⟨F, h0, h1, hF⟩ := h
  refine ⟨F.comp (.prodMap (.id I) ⟨fun t => -t, by fun_prop⟩), fun t => h0 _, fun t => ?_,
    fun s t => ?_⟩
  · refine (h1 (-t)).trans (congrArg (fun x => LensSpace.mk p q (corePoint x)) ?_)
    push_cast
    ring
  · refine (hF s (-(t + 2 * Real.pi))).symm.trans (congrArg (fun x => F (s, x)) ?_)
    show -(t + 2 * Real.pi) + 2 * Real.pi = -t
    ring

/-- A loop that is run through `n` times has `n` times the class. -/
theorem hasCoreClass_multiple {γ : ℝ → LensSpace p q} {k : ℤ} (h : HasCoreClass γ k) (n : ℕ) :
    HasCoreClass (fun t => γ (n * t)) (n * k) := by
  obtain ⟨F, h0, h1, hF⟩ := h
  refine ⟨F.comp (.prodMap (.id I) ⟨fun t => n * t, by fun_prop⟩), fun t => h0 _, fun t => ?_,
    fun s t => ?_⟩
  · refine (h1 (n * t)).trans (congrArg (fun x => LensSpace.mk p q (corePoint x)) ?_)
    push_cast
    ring
  · show F (s, n * (t + 2 * Real.pi)) = F (s, n * t)
    rw [mul_add]
    exact Function.Periodic.nat_mul (f := fun t => F (s, t)) (hF s) n _

/-! ### The classes on the list -/

/-- The lens space `L(18, 11)` of the pretzel knot `P(-2, 3, 7)` has the class `5` on the list. -/
theorem isBergeClass_pretzel : IsBergeClass 18 11 5 :=
  ⟨IsBergePairSanity.pretzel_eighteen, by decide⟩

/-- The lens space `L(10, 1)` has no class on the list. -/
theorem not_isBergeClass_ten (k : ℤ) : ¬ IsBergeClass 10 1 k := fun h =>
  IsBergePairSanity.not_dvd_ten h.1 (add_comm (k ^ 2) 1 ▸ h.2)

/-- The numbers of a lens space with a class on the list are coprime, so that it is a manifold. -/
theorem isCoprime_of_isBergeClass {k : ℤ} (h : IsBergeClass p q k) : IsCoprime (p : ℤ) q := by
  obtain ⟨c, hc⟩ := h.2
  obtain ⟨u, v, huv⟩ := (IsBergePairSanity.isCoprime h.1).pow_right (n := 2)
  exact ⟨u + v * c, -v, by linear_combination huv - v * hc⟩

end Class

/-! ### The dual knot -/

section Dual

variable {K : Link (𝓡 3) S3 1} {T : Tube K}

/-- A knot with a framing has a dual knot. -/
theorem exists_isDualKnot (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (K' : Link (𝓡 3) M 1), IsDualKnot T K' := by
  obtain ⟨M, _, _, _, oM, h⟩ := exists_isOrientedDehnSurgery_sphere T hT (p := ![0]) (q := ![1])
    fun i => by fin_cases i; exact isCoprime_one_right
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 h
  have := hg.1
  obtain ⟨K', -, -, hK', -⟩ := exists_dual_surgery hg
  exact ⟨M, inferInstance, inferInstance, inferInstance, K', oM, g, hg, hK'⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K' : Link (𝓡 3) M 1}

/-- A knot and its dual knot have homeomorphic complements. -/
theorem nonempty_homeomorph_complement (h : IsDualKnot T K') :
    Nonempty (↥K.carrierᶜ ≃ₜ ↥K'.carrierᶜ) := by
  obtain ⟨oM, g, ⟨-, -, -, -, -, hg, -⟩, hK'⟩ := h
  have hr : Set.range (fun y : K.complement => g y) = K'.carrierᶜ := by
    rw [hK', compl_compl]
    exact Set.ext fun x => ⟨fun ⟨y, hy⟩ => ⟨y, y.2, hy⟩, fun ⟨y, hy, hx⟩ => ⟨⟨y, hy⟩, hx⟩⟩
  exact ⟨hg.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- The reversed knot is dual too. -/
theorem isDualKnot_reverse (h : IsDualKnot T K') : IsDualKnot T K'.reverse := by
  obtain ⟨oM, g, hg, hK'⟩ := h
  exact ⟨oM, g, hg, by rw [Link.carrier_reverse, hK']⟩

/-- **The dual knot is determined by the knot and its framing.**  Any two dual knots correspond
under a diffeomorphism of their manifolds. -/
theorem exists_diffeomorph_image_eq (h : IsDualKnot T K') {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {C : Link (𝓡 3) N 1}
    (hC : IsDualKnot T C) : ∃ φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, φ '' K'.carrier = C.carrier := by
  obtain ⟨oM, g, ⟨hM, -, k, r, s, he, hes, heo, hks, hko, hcov, hdet, hglue, -⟩, hK'⟩ := h
  obtain ⟨oN, g', ⟨hN, -, k', r', s', he', hes', heo', hks', hko', hcov', hdet', hglue', -⟩, hC'⟩ :=
    hC
  obtain ⟨φ, -, hφ⟩ := SurgeryData.exists_diffeomorph he hes heo hks
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hko i x)) hcov hdet hglue he' hes'
    heo' hks' (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hko' i x)) hcov' hdet'
    hglue'
  refine ⟨φ, ?_⟩
  rw [hK', hC', Set.image_compl_eq (f := ⇑φ) φ.bijective, Set.image_image]
  exact congrArg compl (Set.image_congr fun y hy => hφ ⟨y, hy⟩)

/-- An integral surgery on the dual knot gives the sphere back. -/
theorem exists_integral_surgery_sphere (h : IsDualKnot T K') :
    ∃ (_ : T2Space M) (oM : Manifold.Orientation (𝓡 3) M) (C : Link (𝓡 3) M 1) (T' : Tube C)
      (n : ℤ), C.carrier = K'.carrier ∧
        IsOrientedDehnSurgery oM T' ![n] ![1] (Manifold.sphereOrientation 3) := by
  obtain ⟨oM, g, hg, hK'⟩ := h
  have := hg.1
  obtain ⟨C, T', s, hC, -, hs⟩ := exists_dual_surgery hg
  exact ⟨hg.1, oM, C, T', -s 0, hC.trans hK'.symm,
    hs.neg_coefficients fun i => Or.inr (by fin_cases i; simp)⟩

/-- **A positive surgery on the dual knot gives the sphere back.**  Let the knot have the framing
`n`.  With all orientations reversed, the surgery on the dual knot that undoes the surgery on the
knot is framed by a parallel of which `n` times is homologous to the meridian.  So the slope `1 / n`
of the dual knot is positive if `n` is. -/
theorem exists_positive_surgery_sphere (h : IsDualKnot T K') {n : ℤ} (hn : T.HasFraming 0 n) :
    ∃ (_ : T2Space M) (oM : Manifold.Orientation (𝓡 3) M) (C : Link (𝓡 3) M 1) (U : Tube C),
      C.carrier = K'.carrier ∧ U.meridianHomology 0 = U.parallelHomology 0 ^ n ∧
        IsOrientedDehnSurgery oM U ![0] ![1] (-Manifold.sphereOrientation 3) := by
  obtain ⟨oM, g, hg, hK'⟩ := h
  have h0 : (fun i => -(![0] : Fin 1 → ℤ) i) = ![0] := funext fun i => by fin_cases i; rfl
  obtain ⟨hM, C, U, hC, hU, hs⟩ := exists_dual_framing (h0 ▸ isSurgeryMap_reversed hg)
    ((T.hasFraming_conj_iff 0 (-n)).2 ((neg_neg n).symm ▸ hn))
  exact ⟨hM, -oM, C, U, hC.trans hK'.symm, neg_neg n ▸ hU, hs⟩

/-- The dual knot generates the first homology of its manifold: every closed curve is homologous to
a multiple of it. -/
theorem exists_zsmul_curveClass {M : Type} [TopologicalSpace M] [PathConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {K' : Link (𝓡 3) M 1}
    (h : IsDualKnot T K') {c : C(Circle, M)} (hc : ∀ t : ℝ, c (Circle.exp t) = K' 0 t)
    (d : C(Circle, M)) : ∃ m : ℤ,
      StandardForms.Blanchfield.curveClass d = m • StandardForms.Blanchfield.curveClass c := by
  obtain ⟨oM, g, hg, hK'⟩ := h
  exact Published2.Links.DualKnot.exists_zsmul hg hK' hc d

/-- The manifold of the dual knot has cyclic first homology, of order the absolute value of the
framing, which is the linking number of the knot with the parallel of the tube. -/
theorem nonempty_abelianization_mulEquiv_zmod (h : IsDualKnot T K') (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃*
      Multiplicative (ZMod ((T.corePair 0).sphereLinkingNumber 0 1).natAbs)) := by
  obtain ⟨oM, g, hg, -⟩ := h
  refine IsSurgeryMap.nonempty_abelianization_mulEquiv_zmod (oM := oM) (g := g) ?_ x
  convert hg using 1 <;> exact funext fun i => by fin_cases i; rfl

/-- The sphere contains no dual knot of a zero-framed knot. -/
theorem not_isDualKnot_of_isZeroFramed (hT : T.IsZeroFramed) (C : Link (𝓡 3) S3 1) :
    ¬ IsDualKnot T C := by
  intro h
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨e⟩ := nonempty_abelianization_mulEquiv_zmod h (C 0 0)
  rw [(Tube.isZeroFramed_iff_sphereLinkingNumber_corePair T).1 hT 0] at e
  have : Subsingleton (Abelianization (FundamentalGroup S3 (C 0 0))) :=
    (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup S3 (C 0 0)))).subsingleton
  exact not_subsingleton ℤ (e.toEquiv.trans Multiplicative.toAdd).symm.subsingleton

/-- Example.  The dual knot of the unknot with framing `p` is a core of the lens space `L(p, -1)`,
the image of the circle `w = 0`. -/
theorem exists_isDualKnot_unknot {p : ℕ} (hp : 0 < p) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p (-1)))
      (_ : IsManifold (𝓡 3) ∞ (LensSpace p (-1))) (K' : Link (𝓡 3) (LensSpace p (-1)) 1),
      IsDualKnot (SphereTube.tube p) K' ∧
        ∀ (t : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
          (x : EuclideanSpace ℂ (Fin 2)) = !₂[Complex.exp (t / p * Complex.I), 0] →
            K' 0 t = LensSpace.mk p (-1) x := by
  obtain ⟨cs, hM, o, g, C, hg, hC, h⟩ := Published2.Links.DualKnot.exists_isSurgeryMap_core hp
  exact ⟨cs, hM, C, ⟨o, g, hg, hC⟩, h⟩

/-- Non-example.  The trefoil is not dual to the unknot, whatever the framing is. -/
theorem not_isDualKnot_trefoil (T : Tube SphereTube.greatCircle) :
    ¬ IsDualKnot T (torusKnot 3 2 (by decide)) := fun h => by
  obtain ⟨e⟩ := nonempty_homeomorph_complement h
  rw [Link.carrier_eq_range, Link.carrier_eq_range, SphereTube.range_greatCircle,
    Kirby.range_torusKnot_three_two] at e
  obtain ⟨x, a, b, hab⟩ := SphereTrefoil.exists_mul_ne_mul_fundamentalGroup_compl_range_curve
  exact hab (FundamentalGroup.commute_of_homeomorph e.symm
    SphereTrefoil.mul_comm_fundamentalGroup_compl_greatCircle x a b)

end Dual

/-! ### Berge knots -/

/-- The trefoil is a Berge knot. -/
theorem isBergeKnot_trefoil : IsBergeKnot (torusKnot 2 3 (by decide)) :=
  isBergeKnot_torusKnot_two_three

/-- The unknot is a Berge knot. -/
theorem isBergeKnot_unknot : IsBergeKnot unknot.toSphere :=
  BergeKnots.isBergeKnot_unknot

/-- A Berge knot is doubly primitive. -/
theorem isDoublyPrimitive_of_isBergeKnot {K : Link (𝓡 3) S3 1} (h : IsBergeKnot K) :
    IsDoublyPrimitive K := by
  obtain ⟨H₁, H₂, k, -, hH, hk, h₁, h₂, -⟩ := h
  exact ⟨H₁, H₂, k, hH, hk, h₁, h₂⟩

/-- **A Berge knot has a lens space surgery.**  An integral surgery on it gives the lens space
`L(p, q)` of a class on Berge's list, and the coefficient is `p` or `-p`. -/
theorem exists_lensSpace_surgery {K : Link (𝓡 3) S3 1} (hK : IsBergeKnot K) :
    ∃ (p : ℕ) (q c a : ℤ) (U : Tube K) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (oM : Manifold.Orientation (𝓡 3) M), IsBergeClass p q c ∧ a.natAbs = p ∧ U.IsZeroFramed ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![a] ![1] oM ∧
        Nonempty (M ≃ₜ LensSpace p q) := by
  obtain ⟨H₁, H₂, k, T, -, ⟨τ, ε, hiso⟩, -, -, -, M, _, _, _, K', p, q, c, h, ⟨oM, g, hg, -⟩, -,
    hc⟩ := hK
  have hτ : (K.reindex τ).reorient ε = K.reorient ε := Link.ext fun i t =>
    congrArg (fun j => K j (Link.flip (ε i) t)) (Subsingleton.elim (τ i) i)
  have hK : (K.reorient ε).reorient ε = K := Link.ext fun i t => by
    change K i (Link.flip (ε i) (Link.flip (ε i) t)) = K i t
    cases ε i <;> simp [Link.flip]
  rw [hτ] at hiso
  have hiso' : (k.reorient ε).IsotopicB K := hK ▸ (hiso.reorient ε).symm
  have h0 : (![0] : Fin 1 → ℤ) = 0 := funext fun i => by fin_cases i; rfl
  have h1 : (![1] : Fin 1 → ℤ) = 1 := funext fun i => by fin_cases i; rfl
  rw [h0, h1] at hg
  have hs := (hg.reorient ε).isOrientedDehnSurgery
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨κ, hκ⟩ := Tube.exists_isZeroFramed_twist
    ((T.relabel (Equiv.refl (Fin 1)).toEmbedding ε).copy (k.reorient ε) fun _ _ => rfl)
  obtain ⟨U, hU, hUs⟩ := (IsOrientedDehnSurgery.twist (k := κ) (p := -κ) (q := 1)
    (by convert hs using 1; simp; rfl)).exists_of_isotopicB hκ hiso'
  refine ⟨p, q, c, -κ 0, U, M, inferInstance, inferInstance, inferInstance, oM, hc, ?_, hU, ?_, ⟨h⟩⟩
  · have hp := IsBergePairSanity.pos hc.1
    have hpq : IsCoprime (p : ℤ) q := by
      obtain ⟨d, hd⟩ := hc.2
      have h2 := (IsBergePairSanity.isCoprime hc.1).pow_right (n := 2)
      rw [eq_sub_of_add_eq hd, sub_eq_neg_add]
      exact h2.neg_right.add_mul_left_right d
    have := hUs.pathConnectedSpace_of_sphere
    obtain ⟨x⟩ : Nonempty M := PathConnectedSpace.nonempty
    have hcard := hUs.card_abelianization (U.isZeroFramed_iff_forall_hasFraming_zero.1 hU 0) x
    obtain ⟨e⟩ := LensSpace.Sanity.nonempty_fundamentalGroup_mulEquiv p hp q hpq (h x)
    have hbij : Function.Bijective (FundamentalGroup.map (h : C(M, LensSpace p q)) x) :=
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv h.toHomotopyEquiv).fullyFaithfulFunctor
        |>.map_bijective _ _
    have hcard' := Nat.card_congr ((MulEquiv.abelianizationCongr
      ((MulEquiv.ofBijective _ hbij).trans e)).trans Abelianization.equivOfComm.symm).toEquiv
    rw [hcard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hcard'
    simpa using hcard'
  · convert hUs using 1
    · funext i; fin_cases i; rfl

/-- Being a Berge knot is a property of the unoriented isotopy class. -/
theorem isBergeKnot_congr {K K' : Link (𝓡 3) S3 1} (hKK : K.UnorientedEquivalent K') :
    IsBergeKnot K ↔ IsBergeKnot K' := by
  constructor
  · rintro ⟨H₁, H₂, k, T, hH, hk, h⟩
    exact ⟨H₁, H₂, k, T, hH, hKK.symm.trans hk, h⟩
  · rintro ⟨H₁, H₂, k, T, hH, hk, h⟩
    exact ⟨H₁, H₂, k, T, hH, hKK.trans hk, h⟩

/-- A diffeomorphism of the sphere carries Berge knots to Berge knots.  In particular the mirror
image of a Berge knot is one. -/
theorem isBergeKnot_mapDiffeo {K : Link (𝓡 3) S3 1} (hK : IsBergeKnot K)
    (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) : IsBergeKnot (K.mapDiffeo Φ) := by
  obtain ⟨H₁, H₂, k, T, hH, hk, h₁, h₂, hT, M, _, _, _, K', p, q, c, h, ⟨oM, g, hg, hK'⟩, hc⟩ := hK
  have key : ∃ (T' : Tube (k.mapDiffeo Φ)) (oM' : Manifold.Orientation (𝓡 3) M),
      (∀ t s : ℝ, T' 0 (t, s) = Φ (T 0 (t, s))) ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) T' ![0] ![1] oM' (g ∘ Φ.symm) := by
    rcases Link.preserves_or_reverses_sphereOrientation Φ with hΦ | hΦ
    · exact ⟨T.mapDiffeo Φ, oM, fun t s => rfl, hg.mapDiffeo Φ hΦ⟩
    · refine ⟨T.conj.mapDiffeo Φ, -oM, fun t s => by simp, ?_⟩
      convert (isSurgeryMap_reversed hg).mapDiffeo Φ (oY' := Manifold.sphereOrientation 3) ?_ using 1
      · exact funext fun i => by fin_cases i; rfl
      · intro x
        have := (hΦ x).neg_neg
        rwa [Manifold.Orientation.neg_neg] at this
  obtain ⟨T', oM', hT', hg'⟩ := key
  refine ⟨Φ '' H₁, Φ '' H₂, k.mapDiffeo Φ, T', hH.image Φ, hk.map _ _ _ _, h₁.mapDiffeo Φ,
    h₂.mapDiffeo Φ, fun t s => ?_, M, inferInstance, inferInstance, inferInstance, K', p, q, c, h,
    ⟨oM', g ∘ Φ.symm, hg', ?_⟩, hc⟩
  · rw [hT']
    exact ⟨⟨_, (hT t s).1, rfl⟩, ⟨_, (hT t s).2, rfl⟩⟩
  · rw [hK', Link.carrier_mapDiffeo, ← Set.image_compl_eq (f := ⇑Φ) Φ.bijective,
      Set.image_image]
    simp

/-- A connected sum of eight trefoils is not a Berge knot. -/
theorem not_isBergeKnot_trefoilSum
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : IsIteratedConnectedSum (List.replicate 8 leftTrefoil) K) :
    ¬ IsBergeKnot K.toSphere :=
  fun h => DoublyPrimitiveSanity.not_isDoublyPrimitive_trefoilSum K hK
    (isDoublyPrimitive_of_isBergeKnot h)

/-- Some knot of the 3-sphere is not a Berge knot. -/
theorem exists_not_isBergeKnot : ∃ K : Link (𝓡 3) S3 1, ¬ IsBergeKnot K :=
  DoublyPrimitiveSanity.exists_not_isDoublyPrimitive.imp fun _ hK h =>
    hK (isDoublyPrimitive_of_isBergeKnot h)

end FurtherTheorems.BergeKnots.BergeKnotsSanity
