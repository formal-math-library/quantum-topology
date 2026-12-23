/-
Necessity in Schubert's classification of two-bridge links.
-/
import Canon.Bridge.Proofs.Knot.TwoBridgeSufficiency
import Canon.Bridge.Proofs.Manifold3.LensExponentTopological
import Canon.Knot.OrientationPreservingEquivalence
import Canon.Lemmas.BranchedCover.UniqueSimplyConnected
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold3.ComplexSphere.Degree
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Topology.SphereOrientationHomotopy
import Canon.Lemmas.TwoBridgeCover.JoinDegree

/-!
# Lens spaces tell two-bridge links apart

A link drawn by the numerator closure of a rational tangle with value `p / q` is carried onto a
plat over which a lens space `L(p, m)`, `m q ≡ 1`, is the double branched covering.  Composed with
the projection of the sphere, all these coverings are homotopic for one `p`, of a degree that is
not zero.  So an orientation-preserving homeomorphism between two such links lifts to a map of
degree one between their lens spaces, and the classification of lens spaces with orientations
gives the necessity of Schubert's conditions.

## Main results

* `Knot.TwoBridgeCover.exists_lift`
* `Knot.TwoBridgeCover.eq_and_modEq_of_image_carrier`
-/

open scoped Manifold
open Metric Set Function Canon Canon.PlatModel
open Manifold3

noncomputable section

namespace Knot.TwoBridgeCover

/-- The unit sphere of `ℂ²`. -/
private abbrev 𝕊 : Type := ↥(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)

/-- The unit sphere of `ℝ³`. -/
private abbrev 𝕊₂ : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev 𝕊₃ : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- A covering of the sphere that carries the two solid tori into the hemispheres and the torus by
the pillowcase after `(v, u) ↦ (s v u ^ a, s' u ^ n)` is homotopic, after the projection of the
sphere, to the join of `(v, u) ↦ pillow (v, u ^ n)`. -/
theorem homotopic_cover {n : ℕ} (hn : 0 < n) {m a : ℤ} {Ψ : LensSpace n m → 𝕊₃}
    (hΨ : Continuous Ψ)
    (hu : ∀ x : 𝕊, ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ →
      0 ≤ (Ψ (LensSpace.mk n m x)).1 2)
    (hl : ∀ x : 𝕊, ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ →
      (Ψ (LensSpace.mk n m x)).1 2 ≤ 0)
    {s s' : Circle} (ht : ∀ (x : 𝕊) (u v : Circle),
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ →
      (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ) * v = (x : EuclideanSpace ℂ (Fin 2)) 0 →
      (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) * u = (x : EuclideanSpace ℂ (Fin 2)) 1 →
        Ψ (LensSpace.mk n m x) = equator (pillow (s * (v * u ^ a), s' * u ^ n))) :
    (⟨fun x => Ψ (LensSpace.mk n m x), hΨ.comp continuous_quotient_mk'⟩ : C(𝕊, 𝕊₃)).Homotopic
      (joinMap (pillowMap (shearPower n 0))) := by
  set T : C(Circle × Circle, Circle × Circle) :=
    ⟨fun x => (s * (shearPower n a x).1, s' * (shearPower n a x).2), by fun_prop⟩
  have h1 := homotopic_join_of_mapsTo
    ⟨fun x => Ψ (LensSpace.mk n m x), hΨ.comp continuous_quotient_mk'⟩ (pillowMap T) hu hl
    fun x hx => ht x _ _ hx (norm_mul_dir _) (norm_mul_dir _)
  refine h1.trans (homotopic_joinMap (ContinuousMap.Homotopic.trans ?_
    (homotopic_pillow_shear hn a)))
  exact (homotopic_translate (pillowMap (ContinuousMap.id _)) s s' (shearPower n a)).symm

/-- The map `Ψ` of the lens space `L(p, m)`, `m q ≡ 1`, is a double covering of the sphere
branched along `B` whose fibres are the orbits of the conjugation, with the fixed points over `B`,
and which carries the two solid tori over the hemispheres and the torus between them over the
pillowcase by `(v, u) ↦ (v u ^ (-q), u ^ p)` and a translation. -/
structure IsPlatCover {p : ℕ} (q m : ℤ) (Ψ : LensSpace p m → 𝕊₃) (B : Set 𝕊₃) : Prop where
  continuous : Continuous Ψ
  modEq : m * q ≡ 1 [ZMOD p]
  isDoubleBranchedCover : IsDoubleBranchedCover Ψ B
  eq_iff : ∀ x y : 𝕊, Ψ (LensSpace.mk p m x) = Ψ (LensSpace.mk p m y) ↔
    LensSpace.mk p m y = LensSpace.mk p m x ∨ LensSpace.mk p m y = LensSpace.mk p m (conjBoth x)
  mem_iff : ∀ x : 𝕊, Ψ (LensSpace.mk p m x) ∈ B ↔
    LensSpace.mk p m (conjBoth x) = LensSpace.mk p m x
  upper : ∀ x : 𝕊, ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ →
    0 ≤ (Ψ (LensSpace.mk p m x)).1 2
  lower : ∀ x : 𝕊, ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ →
    (Ψ (LensSpace.mk p m x)).1 2 ≤ 0
  torus : ∃ s s' : Circle, ∀ (x : 𝕊) (u v : Circle),
    ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ →
    (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ) * v = (x : EuclideanSpace ℂ (Fin 2)) 0 →
    (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) * u = (x : EuclideanSpace ℂ (Fin 2)) 1 →
      Ψ (LensSpace.mk p m x) = equator (pillow (s * (v * u ^ (-q)), s' * u ^ p))

namespace IsPlatCover

variable {p : ℕ} {q m : ℤ} {Ψ : LensSpace p m → 𝕊₃} {B : Set 𝕊₃}

/-- The exponent of the lens space of a covering is prime to the order. -/
theorem isCoprime (hc : IsPlatCover q m Ψ B) : IsCoprime (p : ℤ) m := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 hc.modEq
  exact ⟨t, q, by linarith⟩

/-- The composite with the projection of the sphere, as a continuous map. -/
def proj (hc : IsPlatCover q m Ψ B) : C(𝕊, 𝕊₃) :=
  ⟨fun x => Ψ (LensSpace.mk p m x), hc.continuous.comp continuous_quotient_mk'⟩

/-- The composite with the projection of the sphere depends on `p` alone up to homotopy. -/
theorem homotopic_proj (hp : 0 < p) (hc : IsPlatCover q m Ψ B) :
    hc.proj.Homotopic (joinMap (pillowMap (shearPower p 0))) := by
  obtain ⟨s, s', ht⟩ := hc.torus
  exact homotopic_cover hp hc.continuous hc.upper hc.lower ht

end IsPlatCover

/-- The plat of a twist word with fraction `-q / p`, up to a common sign, is, in shrunk coordinates,
doubly covered by a lens space `L(p, m)` with `m q ≡ 1`. -/
theorem exists_cover_twistWord {p : ℕ} (hp : 0 < p) {q : ℤ} {σ : ℤˣ} {l : List ℤ}
    (hl : continuedFractionPair l = ((σ : ℤ) * -q, (σ : ℤ) * p)) :
    ∃ (m : ℤ) (Ψ : LensSpace p m → 𝕊₃), IsPlatCover q m Ψ
      ((stereoInv ∘ shrink) '' platSet (twistWord true l)) := by
  obtain ⟨F, g, b, d, hF, hFg, hg⟩ := exists_extension_twistWord true l
  simp only [if_true, hl] at hg
  -- the sign is absorbed by the matrix
  obtain ⟨b', d', hg'⟩ : ∃ b' d', IsTorusMap g (-q) b' p d' := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact ⟨b, d, by simpa using hg⟩
    · exact ⟨-b, -d, by simpa using hg.neg⟩
  obtain ⟨Ψ, hΨ, hΨc, hfib, hfix, hu, hd, ht⟩ := exists_cover_shrink_platSet hp hF hFg hg'
  refine ⟨-d', Ψ, hΨc, Int.modEq_iff_dvd.2 ⟨-b', by linarith [hg'.1]⟩, hΨ,
    fun x y => hfib _ _, fun x => ?_, hu, hd, ht⟩
  rw [← hfix]
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨e, he, h⟩
  rcases (hfib _ _).1 h with h' | h'
  · rw [← h'] at he
    exact he
  · rw [show lensConj p (-d') e = e from he] at h'
    rw [← h'] at he
    exact he

/-- The plat of the twist word of the reflected tangle with value `p / q` is, in shrunk
coordinates, doubly covered by a lens space `L(p, m)` with `m q ≡ 1`. -/
theorem exists_cover_of_fraction {p : ℕ} (hp : 0 < p) {q : ℤ} {σ : ℤˣ} {l : List ℤ}
    (hl : Diagram.fraction l = ((σ : ℤ) * p, (σ : ℤ) * q)) :
    ∃ (m : ℤ) (Ψ : LensSpace p m → 𝕊₃), IsPlatCover q m Ψ
      ((stereoInv ∘ shrink) '' platSet (twistWord true (0 :: l.map Neg.neg))) := by
  obtain ⟨ε, e1, e2⟩ := continuedFractionPair_zero_cons_neg l
  refine exists_cover_twistWord hp (σ := ε * σ) (Prod.ext ?_ ?_)
  · rw [e2, hl]
    push_cast
    ring
  · rw [e1, hl]
    push_cast
    ring

/-- A composite of orientation-preserving homeomorphisms of the sphere preserves the orientation. -/
theorem preservesSphereOrientation_trans {g g' : 𝕊₃ ≃ₜ 𝕊₃} (h : PreservesSphereOrientation g)
    (h' : PreservesSphereOrientation g') : PreservesSphereOrientation (g.trans g') :=
  Sphere.IsOrientationPreserving.comp isOpen_univ h' h

/-- The inverse of an orientation-preserving homeomorphism of the sphere preserves the
orientation. -/
theorem preservesSphereOrientation_symm {g : 𝕊₃ ≃ₜ 𝕊₃} (h : PreservesSphereOrientation g) :
    PreservesSphereOrientation g.symm :=
  Sphere.IsOrientationPreserving.symm (f := (Homeomorph.Set.univ 𝕊₃).trans
    (g.trans (Homeomorph.Set.univ 𝕊₃).symm)) isOpen_univ isOpen_univ h

/-- An orientation-preserving homeomorphism of the sphere is homotopic to the identity. -/
theorem homotopic_id_of_preservesSphereOrientation {g : 𝕊₃ ≃ₜ 𝕊₃}
    (hg : PreservesSphereOrientation g) : (g : C(𝕊₃, 𝕊₃)).Homotopic (ContinuousMap.id _) :=
  Sphere.homotopic_id_of_isOrientationPreserving (g : C(𝕊₃, 𝕊₃)) g.injective (fun _ => rfl) hg

/-- An orientation-preserving homeomorphism of the sphere, read in coordinates that differ by
orientation-preserving homeomorphisms, is homotopic to the identity. -/
theorem homotopic_id_conj {g gK gK' : 𝕊₃ ≃ₜ 𝕊₃} (D : 𝕊₃ ≃ₜ 𝕊₃)
    (hg : PreservesSphereOrientation g) (hgK : PreservesSphereOrientation gK)
    (hgK' : PreservesSphereOrientation gK') :
    (D.symm.trans (gK.symm.trans (g.trans (gK'.trans D))) : C(𝕊₃, 𝕊₃)).Homotopic
      (ContinuousMap.id _) := by
  have h1 := (ContinuousMap.Homotopic.refl (D : C(𝕊₃, 𝕊₃))).comp
    ((homotopic_id_of_preservesSphereOrientation (preservesSphereOrientation_trans
      (preservesSphereOrientation_symm hgK) (preservesSphereOrientation_trans hg hgK'))).comp
        (ContinuousMap.Homotopic.refl (D.symm : C(𝕊₃, 𝕊₃))))
  rw [show (D : C(𝕊₃, 𝕊₃)).comp ((ContinuousMap.id _).comp (D.symm : C(𝕊₃, 𝕊₃))) =
    ContinuousMap.id _ from ContinuousMap.ext fun x => D.apply_symm_apply x] at h1
  exact h1

/-- The image of a link has path-connected complement. -/
theorem pathConnectedSpace_compl_image {k : ℕ} (K : Link (𝓡 3) 𝕊₃ k) (c : 𝕊₃ ≃ₜ 𝕊₃) :
    PathConnectedSpace ↥(c '' K.carrier)ᶜ := by
  have : PathConnectedSpace 𝕊₃ :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨T⟩ := Tube.nonempty_sphere K
  have h := (T.isPathConnected_complementOf Finset.univ).image c.continuous
  rw [Link.complementOf_univ] at h
  rw [← c.image_compl]
  exact isPathConnected_iff_pathConnectedSpace.1 h

/-- A homeomorphism of the sphere that carries the branch set of one plat covering onto that of
another lifts to a homeomorphism of the lens spaces, whose orders therefore agree. -/
theorem exists_homeomorph_over {p p' : ℕ} {q q' m m' : ℤ} {Ψ : LensSpace p m → 𝕊₃}
    {Ψ' : LensSpace p' m' → 𝕊₃} {B B' : Set 𝕊₃} (hp : 0 < p) (hp' : 0 < p')
    (hc : IsPlatCover q m Ψ B) (hc' : IsPlatCover q' m' Ψ' B') {G : 𝕊₃ ≃ₜ 𝕊₃}
    (hGB : G '' B = B') (hne : B'.Nonempty) [PathConnectedSpace ↥B'ᶜ] :
    p = p' ∧ ∃ φ : LensSpace p m ≃ₜ LensSpace p' m', ∀ e, Ψ' (φ e) = G (Ψ e) := by
  have hcl : IsClosed B' :=
    BranchedCover.isClosed_of_isDoubleBranchedCover hc'.isDoubleBranchedCover
  have : LocallyPathConnectedSpace 𝕊₃ :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyPathConnectedSpace ↥B'ᶜ := hcl.isOpen_compl.locallyPathConnectedSpace
  have : SimplyConnectedSpace 𝕊₃ :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨φ, hφ⟩ := BranchedCover.exists_homeomorph_of_simplyConnected
    (hGB ▸ BranchedCover.isDoubleBranchedCover_homeomorph_comp hc.isDoubleBranchedCover G)
    hc'.isDoubleBranchedCover hne hcl.isCompact
  refine ⟨?_, φ, hφ⟩
  by_contra h
  exact (ComplexSphere.isEmpty_homeomorph_of_cyclic_of_ne (f := LensSpace.mk p m)
    (f' := LensSpace.mk p' m') isQuotientMap_quotient_mk'
    (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne') hp hc.isCoprime
    (LensSpace.mk_eq_mk_iff p m) isQuotientMap_quotient_mk'
    (Circle.isPrimitiveRoot_exp_two_pi_div p' hp'.ne') hp' hc'.isCoprime
    (LensSpace.mk_eq_mk_iff p' m') h).false φ

/-- A map of the sphere acts on the third homology by its degree. -/
theorem homologyThree_eq_degree_smul (f : C(𝕊, 𝕊))
    (c : (AlgebraicTopology.singularChainComplexB ℤ 𝕊).homology 3) :
    homologyThree f c = ComplexSphere.degree f • c := by
  rw [homologyMap_three_eq_of_homotopic
    (ComplexSphere.homotopic_iff_degree_eq.2 (ComplexSphere.degree_powerMap _).symm :
      f.Homotopic (ComplexSphere.powerMap (ComplexSphere.degree f))),
    ComplexSphere.homologyMap_powerMap]

/-- The join of `(v, u) ↦ pillow (v, u ^ p)` has a degree that is not zero. -/
theorem degree_joinMap_pillow_ne_zero {p : ℕ} (hp : 0 < p) :
    ComplexSphere.degree ((toComplexSphere : C(𝕊₃, 𝕊)).comp
      (joinMap (pillowMap (shearPower p 0)))) ≠ 0 := fun h => by
  obtain ⟨D, hD0, hD⟩ := exists_degree_joinMap_pillow hp
  obtain ⟨e⟩ := ComplexSphere.nonempty_homology_three_linearEquiv
  have h1 := congrArg e ((homologyThree_eq_degree_smul _ (e.symm 1)).symm.trans (hD (e.symm 1)))
  simp [h] at h1
  exact hD0 h1.symm

/-- The possible exponents of a map of degree one between two lens spaces, in terms of `q`. -/
theorem exponent_cases {p : ℕ} (hp : 0 < p) {q q' m m' : ℤ} (hm : m * q ≡ 1 [ZMOD p])
    (hm' : m' * q' ≡ 1 [ZMOD p]) {k : ℕ} (hd : 1 * m ≡ (k : ℤ) ^ 2 * m' [ZMOD p])
    (hk : 3 ≤ p → (k : ℤ) ≡ 1 [ZMOD p] ∨ (k : ℤ) ≡ -1 [ZMOD p] ∨ m' * k ≡ 1 [ZMOD p] ∨
      m' * k ≡ -1 [ZMOD p]) :
    ((k : ℤ) ≡ 1 [ZMOD p] ∨ (k : ℤ) ≡ -1 [ZMOD p]) ∧ q' ≡ q [ZMOD p] ∨
      ((k : ℤ) ≡ q' [ZMOD p] ∨ (k : ℤ) ≡ -q' [ZMOD p]) ∧ q * q' ≡ 1 [ZMOD p] := by
  have hZ : ∀ {a b : ℤ}, a ≡ b [ZMOD p] ↔ (a : ZMod p) = b := fun {a b} =>
    (ZMod.intCast_eq_intCast_iff a b p).symm
  simp only [hZ, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, one_mul] at *
  generalize ((k : ℤ) : ZMod p) = k at *
  generalize (q : ZMod p) = q, (q' : ZMod p) = q', (m : ZMod p) = m, (m' : ZMod p) = m' at *
  rcases Nat.lt_or_ge p 3 with hp3 | hp3
  · interval_cases p
    · exact Or.inl ⟨Or.inl (Subsingleton.elim _ _), Subsingleton.elim _ _⟩
    · revert q q' m m' k
      decide
  · rcases hk hp3 with h | h | h | h
    · exact Or.inl ⟨Or.inl h, by grind⟩
    · exact Or.inl ⟨Or.inr h, by grind⟩
    · exact Or.inr ⟨Or.inl (by grind), by grind⟩
    · exact Or.inr ⟨Or.inr (by grind), by grind⟩

/-- **The lift.**  A homeomorphism `G` of the sphere homotopic to the identity that carries the
branch set of one plat covering of order `p` onto that of another is covered by a homeomorphism
`H` of the sphere of degree one.  It carries the first rotation to the `k`-th power of the second,
where `k ≡ ± 1` and `q' ≡ q`, or `k ≡ ± q'` and `q q' ≡ 1`, and it commutes with the conjugation
up to a rotation. -/
theorem exists_lift {p : ℕ} {q q' m m' : ℤ} {Ψ : LensSpace p m → 𝕊₃}
    {Ψ' : LensSpace p m' → 𝕊₃} {B B' : Set 𝕊₃} (hp : 0 < p) (hc : IsPlatCover q m Ψ B)
    (hc' : IsPlatCover q' m' Ψ' B') {G : 𝕊₃ ≃ₜ 𝕊₃}
    (hG : (G : C(𝕊₃, 𝕊₃)).Homotopic (ContinuousMap.id _)) (hGB : G '' B = B')
    (φ : LensSpace p m ≃ₜ LensSpace p m') (hφ : ∀ e, Ψ' (φ e) = G (Ψ e)) :
    ∃ (H : 𝕊 ≃ₜ 𝕊) (k : ℕ), (∀ x, Ψ' (LensSpace.mk p m' (H x)) = G (Ψ (LensSpace.mk p m x))) ∧
      (∀ x, H (ComplexSphere.rot (Circle.exp (2 * Real.pi / p))
          (Circle.exp (2 * Real.pi / p) ^ m) x) =
        (ComplexSphere.rot (Circle.exp (2 * Real.pi / p))
          (Circle.exp (2 * Real.pi / p) ^ m') ^ k) (H x)) ∧
      ComplexSphere.degree (H : C(𝕊, 𝕊)) = 1 ∧
      (∃ i : ℤ, ∀ x, H (conjBoth x) = ComplexSphere.rot (Circle.exp (2 * Real.pi / p) ^ i)
        (Circle.exp (2 * Real.pi / p) ^ (m' * i)) (conjBoth (H x))) ∧
      (((k : ℤ) ≡ 1 [ZMOD p] ∨ (k : ℤ) ≡ -1 [ZMOD p]) ∧ q' ≡ q [ZMOD p] ∨
        ((k : ℤ) ≡ q' [ZMOD p] ∨ (k : ℤ) ≡ -q' [ZMOD p]) ∧ q * q' ≡ 1 [ZMOD p]) := by
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne'
  have hq : ∀ r : ℤ, Topology.IsQuotientMap (LensSpace.mk p r) :=
    fun r => isQuotientMap_quotient_mk'
  set ζ := Circle.exp (2 * Real.pi / p)
  obtain ⟨H, k, hH, hrot⟩ := ComplexSphere.exists_homeomorph_lift_of_cyclic (hq m) (hq m') hζ hp
    hc.isCoprime hc'.isCoprime (LensSpace.mk_eq_mk_iff p m) (LensSpace.mk_eq_mk_iff p m') φ
  have hcomm : ∀ x, Ψ' (LensSpace.mk p m' (H x)) = G (Ψ (LensSpace.mk p m x)) := fun x =>
    (congrArg Ψ' (hH x)).trans (hφ _)
  -- the degree
  have hdeg : ComplexSphere.degree (H : C(𝕊, 𝕊)) = 1 := by
    set T := (toComplexSphere : C(𝕊₃, 𝕊))
    set J := joinMap (pillowMap (shearPower p 0))
    have h2 := hG.comp (hc.homotopic_proj hp)
    rw [ContinuousMap.id_comp, show (G : C(𝕊₃, 𝕊₃)).comp hc.proj = hc'.proj.comp (H : C(𝕊, 𝕊))
      from ContinuousMap.ext fun x => (hcomm x).symm] at h2
    have h1 : (T.comp (J.comp (H : C(𝕊, 𝕊)))).Homotopic (T.comp J) :=
      (ContinuousMap.Homotopic.refl T).comp
        (((hc'.homotopic_proj hp).symm.comp (ContinuousMap.Homotopic.refl _)).trans h2)
    rw [← ContinuousMap.comp_assoc, ComplexSphere.homotopic_iff_degree_eq,
      ComplexSphere.degree_comp] at h1
    exact mul_left_cancel₀ (degree_joinMap_pillow_ne_zero hp) (h1.trans (mul_one _).symm)
  refine ⟨H, k, hcomm, hrot, hdeg, ?_, ?_⟩
  · -- the conjugations
    have hsame : ∀ x, LensSpace.mk p m' (H (conjBoth x)) =
        LensSpace.mk p m' (conjBoth (H x)) := fun x => by
      have h1 : Ψ' (LensSpace.mk p m' (H x)) = Ψ' (LensSpace.mk p m' (H (conjBoth x))) := by
        rw [hcomm, hcomm, (hc.eq_iff x (conjBoth x)).2 (Or.inr rfl)]
      rcases (hc'.eq_iff _ _).1 h1 with h | h
      · have hfix : LensSpace.mk p m (conjBoth x) = LensSpace.mk p m x :=
          φ.injective (by rw [← hH, ← hH, h])
        have h2 : Ψ' (LensSpace.mk p m' (H x)) ∈ B' :=
          hGB ▸ ⟨_, (hc.mem_iff x).2 hfix, (hcomm x).symm⟩
        exact h.trans ((hc'.mem_iff _).1 h2).symm
      · exact h
    have hcov := ComplexSphere.isCoveringMap_of_cyclic (hq m') hζ hp hc'.isCoprime
      (LensSpace.mk_eq_mk_iff p m')
    obtain ⟨i, hi⟩ :=
      (LensSpace.mk_eq_mk_iff p m' _ _).1 (hsame ComplexSphere.samplePoint).symm
    have := ComplexSphere.connectedSpace
    refine ⟨i, congrFun (hcov.eq_of_comp_eq (H.continuous.comp continuous_conjBoth)
      ((ComplexSphere.rot (ζ ^ i) (ζ ^ (m' * i))).continuous.comp
        (continuous_conjBoth.comp H.continuous)) (funext fun x => ?_)
      ComplexSphere.samplePoint (ComplexSphere.rot_eq_iff.2 hi).symm)⟩
    exact (hsame x).trans ((LensSpace.mk_eq_mk_iff p m' _ _).2 ⟨i, rfl, rfl⟩)
  · -- the exponent
    have hd : 1 * m ≡ (k : ℤ) ^ 2 * m' [ZMOD p] := ComplexSphere.modEq_of_intertwining hζ hp
      (H : C(𝕊, 𝕊)) k hrot fun c => (homologyThree_eq_degree_smul _ c).trans (by rw [hdeg])
    refine exponent_cases hp hc.modEq hc'.modEq hd fun hp3 => ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) ≡ m [ZMOD p] :=
      ⟨(m % p).toNat,
        (congrArg (· % (p : ℤ)) (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)))).trans
          (Int.mod_modEq _ _)⟩
    have hnc : IsCoprime (p : ℤ) n := by
      obtain ⟨c, hc0⟩ := Int.modEq_iff_dvd.1 hn.symm
      rw [show (n : ℤ) = m + p * c by linear_combination hc0]
      exact hc.isCoprime.add_mul_left_right c
    obtain ⟨e, he⟩ : ∃ e : LensSpace p n ≃ₜ LensSpace p m,
        ∀ x, e (LensSpace.mk p n x) = LensSpace.mk p m x :=
      ComplexSphere.exists_homeomorph_of_modEq (hq n) (hq m) hζ.pow_eq_one
        (LensSpace.mk_eq_mk_iff p n) (LensSpace.mk_eq_mk_iff p m) hn
    exact LensClassification.modEq_of_lift hp3 hnc hc'.isCoprime (e.trans φ) H
      (fun x => (hH x).trans (congrArg φ (he x)).symm) fun x => by
        rw [ComplexSphere.zpow_eq_zpow_of_modEq hζ.pow_eq_one hn]
        exact hrot x

/-- **Necessity in Schubert's classification.**  If an orientation-preserving homeomorphism
carries a link drawn by the numerator closure of a rational tangle with value `p / q` onto one
with value `p' / q'`, then `p = p'` and `q' ≡ q` or `q q' ≡ 1` modulo `p`. -/
theorem eq_and_modEq_of_image_carrier {k k' : ℕ} {l l' : List ℤ} {p p' : ℕ} {q q' : ℤ}
    (hp : 0 < p) (hp' : 0 < p') (hq : q ≠ 0) (hq' : q' ≠ 0) {σ σ' : ℤˣ}
    (hl : Diagram.fraction l = ((σ : ℤ) * p, (σ : ℤ) * q))
    (hl' : Diagram.fraction l' = ((σ' : ℤ) * p', (σ' : ℤ) * q'))
    {o : (Diagram.numerator (Diagram.rationalTangle l)).Orientation}
    {o' : (Diagram.numerator (Diagram.rationalTangle l')).Orientation}
    {K : Link (𝓡 3) 𝕊₃ k} {K' : Link (𝓡 3) 𝕊₃ k'}
    (h : (Diagram.numerator (Diagram.rationalTangle l)).IsDiagramOfSphere o K)
    (h' : (Diagram.numerator (Diagram.rationalTangle l')).IsDiagramOfSphere o' K')
    {g : 𝕊₃ ≃ₜ 𝕊₃} (hg : PreservesSphereOrientation g) (hgi : g '' K.carrier = K'.carrier) :
    p = p' ∧ (q' ≡ q [ZMOD p] ∨ q * q' ≡ 1 [ZMOD p]) := by
  obtain ⟨gK, hgK, hK⟩ := exists_isotopicB_refl_image_carrier_platSet
    (Diagram.loops_numerator_rationalTangle (by simp [hl, hp.ne']) (by simp [hl, hq])) h
  obtain ⟨gK', hgK', hK'⟩ := exists_isotopicB_refl_image_carrier_platSet
    (Diagram.loops_numerator_rationalTangle (by simp [hl', hp'.ne']) (by simp [hl', hq'])) h'
  obtain ⟨m, Ψ, hc⟩ := exists_cover_of_fraction hp hl
  obtain ⟨m', Ψ', hc'⟩ := exists_cover_of_fraction hp' hl'
  obtain ⟨D, hD, -⟩ := exists_homeomorph_sphere_stereoInv shrink
  have hDS : ∀ P, (stereoInv ∘ shrink) '' P = D '' (stereoInv '' P) := fun P => by
    rw [image_image]
    exact image_congr fun x _ => (hD x).symm
  set G := D.symm.trans (gK.symm.trans (g.trans (gK'.trans D)))
  have hGB : G '' ((stereoInv ∘ shrink) '' platSet (twistWord true (0 :: l.map Neg.neg))) =
      (stereoInv ∘ shrink) '' platSet (twistWord true (0 :: l'.map Neg.neg)) := by
    rw [hDS, hDS, ← hK, ← hK', ← hgi]
    simp only [image_image]
    simp [G]
  have hne : ((stereoInv ∘ shrink) '' platSet (twistWord true (0 :: l'.map Neg.neg))).Nonempty :=
    Set.Nonempty.image _ ⟨straighten (vec 0 1 1),
      Or.inl ⟨vec 0 1 1, ⟨by simp [cups], by simp⟩, rfl⟩⟩
  have : PathConnectedSpace
      ↥((stereoInv ∘ shrink) '' platSet (twistWord true (0 :: l'.map Neg.neg)))ᶜ := by
    rw [hDS, ← hK', image_image]
    exact pathConnectedSpace_compl_image K' (gK'.trans D)
  obtain ⟨rfl, φ, hφ⟩ := exists_homeomorph_over hp hp' hc hc' hGB hne
  obtain ⟨_, _, _, _, _, _, hk⟩ :=
    exists_lift hp hc hc' (homotopic_id_conj D hg
      (isOrientationPreserving_of_isotopicB_refl hgK isOpen_univ fun _ => rfl)
      (isOrientationPreserving_of_isotopicB_refl hgK' isOpen_univ fun _ => rfl)) hGB φ hφ
  exact ⟨rfl, hk.imp And.right And.right⟩

end Knot.TwoBridgeCover

end
