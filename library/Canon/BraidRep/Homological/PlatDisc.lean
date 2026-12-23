import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Braid.Homological.HalfTwist
import Canon.Lemmas.Braid.Homological.Config.Connected
import Canon.Lemmas.SingularHomology.LoopSimplex
import Canon.Lemmas.Topology.ChordRescaling
import Mathlib.RepresentationTheory.Basic

/-!
# Bigelow's covering space for a plat closure

The unit disc with `2n` punctures on the real axis and `n` points on the lower half of its
boundary, the covering space of the unordered `n`-tuples of its points that counts the turns
about the punctures and about each other, and the action of the braid group on the homology of
that covering space.

## Main definitions

* `Braid.PlatDisc n`: the punctures and the boundary points.
* `Braid.PlatDisc.generator D i`: the half twist of the punctures `i` and `i + 1`, as a braid.
* `Braid.PlatDisc.wordBraid D w`: the braid of a word in the half twists.
* `Braid.PlatDisc.Cover D`: the covering space, with the action of `ℤ × ℤ`.
* `Braid.PlatDisc.BaseLift D`: the points of the cover over the boundary points.
* `Braid.PlatDisc.lift D c`: the lifts of homeomorphisms that fix such a point.
* `Braid.PlatDisc.braidAction D c`: the action of braids on the homology of degree `n`.
-/

open CategoryTheory Set Metric AlgebraicTopology

namespace Braid

/-- The data that Bigelow fixes for braids on `2n` strands: real numbers
`-1 < p_0 < ⋯ < p_{2n-1} < 1`, the puncture points of the unit disc, and `n` points
`d_0, …, d_{n-1}` of the lower half of the boundary circle, ordered from left to right.

See more: bigelow-homological-definition-jones p.3
See more: bigelow-homological-definition-jones p.4
Convention: the punctures and the boundary points are numbered from 0; lower half means negative imaginary part, and left to right means by increasing real part. -/
structure PlatDisc (n : ℕ) where
  /-- The puncture points. -/
  point : Fin (2 * n) → ℝ
  /-- They increase. -/
  strictMono_point : StrictMono point
  /-- They lie strictly between `-1` and `1`. -/
  point_mem : ∀ j, point j ∈ Ioo (-1 : ℝ) 1
  /-- The boundary points. -/
  bdry : Fin n → ℂ
  /-- They lie on the unit circle. -/
  norm_bdry : ∀ i, ‖bdry i‖ = 1
  /-- They lie below the real axis. -/
  bdry_im_neg : ∀ i, (bdry i).im < 0
  /-- They are ordered from left to right. -/
  strictMono_bdry_re : StrictMono fun i => (bdry i).re

namespace PlatDisc

variable {n : ℕ} (D : PlatDisc n)

/-- A puncture point, as a point of the open disc. -/
def interiorPoint : Fin (2 * n) ↪ ball (0 : ℂ) 1 where
  toFun j := ⟨(D.point j : ℂ), by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact D.point_mem j⟩
  inj' _ _ h := D.strictMono_point.injective (by simpa using h)

/-- The set of the puncture points `p_0, …, p_{2n-1}` in the open unit disc, those that are taken
out of the disc.

See more: bigelow-homological-definition-jones p.3 -/
def marked : Finset (ball (0 : ℂ) 1) :=
  Finset.univ.map D.interiorPoint

/-- A complex number is a puncture exactly when it is one of the `p_j`. -/
theorem mem_punctures_marked {w : ℂ} :
    w ∈ punctures D.marked ↔ ∃ j, (D.point j : ℂ) = w := by
  simp only [punctures, marked, Finset.coe_map, Finset.coe_univ, Set.image_univ, ← Set.range_comp,
    Set.mem_range]
  rfl

/-- The standard coordinates increase. -/
theorem strictMono_standardCoord (m : ℕ) : StrictMono fun j : Fin m => standardCoord m j :=
  fun a b h => by
    have h' : ((a : ℕ) : ℝ) < b := by exact_mod_cast h
    show standardCoord m a < standardCoord m b
    unfold standardCoord
    gcongr

/-- The piecewise linear function that carries `-1, p_0, …, p_{2n-1}, 1` to the same knots of
the standard punctures has the properties that define a homeomorphism of the disc. -/
theorem knots_spec :
    Knots.interpolate (Knots.withEnds D.point)
        (Knots.withEnds fun j : Fin (2 * n) => standardCoord (2 * n) j) (-1) = -1 ∧
      Knots.interpolate (Knots.withEnds D.point)
          (Knots.withEnds fun j : Fin (2 * n) => standardCoord (2 * n) j) 1 = 1 ∧
      StrictMonoOn (Knots.interpolate (Knots.withEnds D.point)
          (Knots.withEnds fun j : Fin (2 * n) => standardCoord (2 * n) j)) (Icc (-1) 1) ∧
      ∀ j, Knots.interpolate (Knots.withEnds D.point)
          (Knots.withEnds fun j : Fin (2 * n) => standardCoord (2 * n) j) (D.point j) =
        standardCoord (2 * n) j :=
  Knots.interpolate_withEnds D.strictMono_point (strictMono_standardCoord _) D.point_mem
    fun j => abs_lt.1 (abs_standardCoord_lt j.isLt)

/-- The homeomorphism of the disc, orientation preserving and carrying vertical chords to
vertical chords, that takes `p_j` to the `j`-th standard puncture. -/
noncomputable def toStandard : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  Complex.chordHomeomorph (Knots.continuous_interpolate _ _) D.knots_spec.1 D.knots_spec.2.1
    D.knots_spec.2.2.1

/-- The homeomorphism carries each puncture to the standard one with the same number. -/
theorem toStandard_point (j : Fin (2 * n)) :
    ((D.toStandard ⟨(D.point j : ℂ), ball_subset_closedBall (D.interiorPoint j).2⟩) : ℂ) =
      standardCoord (2 * n) j := by
  simp [toStandard, Complex.chordMap, Complex.ext_iff, D.knots_spec.2.2.2 j]

/-- The homeomorphism carries exactly the punctures to standard punctures. -/
theorem toStandard_mem_iff (z : closedBall (0 : ℂ) 1) :
    (D.toStandard z : ℂ) ∈ punctures (standardPunctures (2 * n)) ↔
      (z : ℂ) ∈ punctures D.marked := by
  rw [mem_punctures_standardPunctures, mem_punctures_marked]
  refine exists_congr fun j => ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg Subtype.val
      (D.toStandard.injective (Subtype.ext ((D.toStandard_point j).trans h)))
  · rw [← D.toStandard_point j]
    exact congrArg (fun w => (D.toStandard w : ℂ)) (Subtype.ext h)

/-- Conjugation by `toStandard`, from the homeomorphisms of the disc with the standard punctures
to those of the disc with the punctures `p_j`. -/
noncomputable def transport :
    discHomeoGroup (standardPunctures (2 * n)) →* discHomeoGroup D.marked where
  toFun h := ⟨D.toStandard.trans (h.1.trans D.toStandard.symm), by
    refine ⟨fun z hz => ?_, fun z => ?_⟩
    · show D.toStandard.symm (h.1 (D.toStandard z)) = z
      rw [h.2.1 _ ?_, Homeomorph.symm_apply_apply]
      exact Complex.norm_chordMap_eq_one D.knots_spec.1 D.knots_spec.2.1 D.knots_spec.2.2.1 hz
    · show ((D.toStandard.symm (h.1 (D.toStandard z))) : ℂ) ∈ _ ↔ _
      rw [← D.toStandard_mem_iff, Homeomorph.apply_symm_apply, h.2.2, D.toStandard_mem_iff]⟩
  map_one' := Subtype.ext (Homeomorph.ext fun z => D.toStandard.symm_apply_apply z)
  map_mul' h g := Subtype.ext (Homeomorph.ext fun z => by
    show D.toStandard.symm (h.1 (g.1 (D.toStandard z))) =
      D.toStandard.symm (h.1 (D.toStandard (D.toStandard.symm (g.1 (D.toStandard z)))))
    rw [Homeomorph.apply_symm_apply])

/-- The generator `σ_i` of the braid group of the disc with the punctures `p_j`, for
`i = 0, …, 2n - 2`: the isotopy class of a counterclockwise half twist that exchanges `p_i` and
`p_{i+1}` and is supported near the segment between them.

See more: bigelow-homological-definition-jones p.3
See more: bigelow-homological-definition-jones p.8
Convention: generators are numbered from 0 and turn counterclockwise; the representative is the half twist of equally spaced punctures conjugated by the homeomorphism that is piecewise linear in the real part and linear on each vertical chord. -/
noncomputable def generator (i : Fin (2 * n - 1)) : DiscBraidGroup D.marked :=
  QuotientGroup.mk (D.transport (halfTwist (2 * n) i))

/-- The braid of a word in the generators and their inverses: the product in the order of the
word, the last letter acting first on the disc, a letter with the flag `true` standing for the
generator and one with `false` for its inverse.

See more: bigelow-homological-definition-jones p.3
Convention: braids act from the left and the first letter is at the top, as in `Braid.platClosure`. -/
noncomputable def wordBraid (w : List (Fin (2 * n - 1) × Bool)) : DiscBraidGroup D.marked :=
  (w.map fun x => if x.2 then D.generator x.1 else (D.generator x.1)⁻¹).prod

/-! ### The covering space -/

/-- The two functions whose logarithms make the covering space: the first turns with the winding
about the punctures, the second with the winding of the points about each other. -/
noncomputable abbrev coverFuns : Fin 2 → Config.Space D.marked n → ℂ :=
  Config.funs

/-- The covering space `C̃` of the space `C` of unordered `n`-tuples of distinct points of the
punctured disc that belongs to the homomorphism `Φ = q^a t^b`: a point is a configuration `{x_k}`
with a logarithm of `∏_k ∏_j (x_k - p_j)`, whose turns count `a`, and a logarithm of
`∏_{k < l} (x_k - x_l) ^ 2`, whose turns count `b`.

See more: bigelow-homological-definition-jones p.4
Convention: `b` counts a counterclockwise exchange of two points as `1`; where `Φ` is not onto, as for `n = 1`, this is the covering with group `ℤ × ℤ`, which is then not connected. -/
abbrev Cover : Type :=
  LogCover.Total D.coverFuns

/-- The exponents `(a, b)` of a covering transformation, as a vector. -/
def exponents (g : Multiplicative (ℤ × ℤ)) : Fin 2 → ℤ :=
  ![(Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2]

/-- The exponents add under multiplication. -/
theorem exponents_mul (g h : Multiplicative (ℤ × ℤ)) :
    exponents (g * h) = exponents g + exponents h :=
  funext fun k => by fin_cases k <;> rfl

/-- The covering transformations: `q ^ a * t ^ b`, that is `Multiplicative.ofAdd (a, b)`, adds
`a` turns to the first logarithm and `b` turns to the second. -/
noncomputable instance : MulAction (Multiplicative (ℤ × ℤ)) D.Cover where
  smul g x := LogCover.deck (exponents g) x
  one_smul x := by
    show LogCover.deck (exponents 1) x = x
    rw [show exponents 1 = 0 from funext fun k => by fin_cases k <;> rfl]
    exact LogCover.deck_zero x
  mul_smul g h x := by
    show LogCover.deck (exponents (g * h)) x = LogCover.deck _ (LogCover.deck _ x)
    rw [exponents_mul]
    exact LogCover.deck_add _ _ x

/-- The covering transformations are continuous. -/
instance : ContinuousConstSMul (Multiplicative (ℤ × ℤ)) D.Cover :=
  ⟨fun g => LogCover.continuous_deck (exponents g)⟩

/-- A covering transformation in the coordinates of the logarithms. -/
theorem deck_eq_smul (a : Fin 2 → ℤ) (x : D.Cover) :
    LogCover.deck a x = Multiplicative.ofAdd (a 0, a 1) • x :=
  congrArg (fun b => LogCover.deck b x) (funext fun k => by fin_cases k <;> rfl)

/-- The tuple of the boundary points. -/
def baseTuple : Config.Tuples D.marked n :=
  ⟨fun i => ⟨⟨D.bdry i, mem_closedBall_zero_iff.2 (D.norm_bdry i).le⟩, fun h => by
      obtain ⟨j, hj⟩ := D.mem_punctures_marked.1 h
      have := congrArg Complex.im hj
      simp only [Complex.ofReal_im] at this
      exact (D.bdry_im_neg i).ne this.symm⟩,
    fun _ _ h => D.strictMono_bdry_re.injective
      (congrArg (fun z : UnmarkedPoint D.marked => (z.1 : ℂ).re) h)⟩

/-- A point of the covering space over the configuration `𝐜 = {d_0, …, d_{n-1}}`, the choice of
`c̃` that fixes the lifts.

See more: bigelow-homological-definition-jones p.4 -/
abbrev BaseLift : Type :=
  {x : D.Cover // LogCover.proj x = UnorderedConfigurationSpace.mk D.baseTuple}

variable (c : D.BaseLift)

/-- A self-map `F` of the cover is the lift of `h` fixing `c` when it is continuous, lies above
the action of `h` on configurations, commutes with the covering transformations and fixes `c`. -/
def IsLift (h : discHomeoGroup D.marked) (F : D.Cover → D.Cover) : Prop :=
  Continuous F ∧ (∀ x, LogCover.proj (F x) = Config.mapFun h (LogCover.proj x)) ∧
    (∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x)) ∧ F c.1 = c.1

/-- Every homeomorphism has a lift. -/
theorem exists_isLift (h : discHomeoGroup D.marked) : ∃ F, D.IsLift c h F :=
  Config.exists_lift h
    (by rw [c.2]; exact Config.mapFun_of_norm_eq_one h D.baseTuple D.norm_bdry)

variable {D c}

/-- There is only one lift. -/
theorem IsLift.unique {h : discHomeoGroup D.marked} {F F' : D.Cover → D.Cover}
    (hF : D.IsLift c h F) (hF' : D.IsLift c h F') : F = F' :=
  Config.lift_unique hF.1 hF'.1 (fun x => (hF.2.1 x).trans (hF'.2.1 x).symm) hF.2.2.1 hF'.2.2.1
    (hF.2.2.2.trans hF'.2.2.2.symm)

/-- Lifts compose. -/
theorem IsLift.comp {h g : discHomeoGroup D.marked} {F G : D.Cover → D.Cover}
    (hF : D.IsLift c h F) (hG : D.IsLift c g G) : D.IsLift c (h * g) (F ∘ G) := by
  refine ⟨hF.1.comp hG.1, fun x => ?_, fun a x => ?_, ?_⟩
  · show LogCover.proj (F (G x)) = _
    rw [hF.2.1, hG.2.1, Config.mapFun_mul]
  · show F (G (LogCover.deck a x)) = _
    rw [hG.2.2.1, hF.2.2.1]
    rfl
  · show F (G c.1) = c.1
    rw [hG.2.2.2, hF.2.2.2]

variable (D c)

/-- The lift of `h` fixing `c`, as a map. -/
noncomputable def liftFun (h : discHomeoGroup D.marked) : D.Cover → D.Cover :=
  Classical.choose (D.exists_isLift c h)

/-- It is the lift. -/
theorem isLift_liftFun (h : discHomeoGroup D.marked) : D.IsLift c h (D.liftFun c h) :=
  Classical.choose_spec (D.exists_isLift c h)

/-- The lift of a product. -/
theorem liftFun_mul (h g : discHomeoGroup D.marked) (x : D.Cover) :
    D.liftFun c (h * g) x = D.liftFun c h (D.liftFun c g x) :=
  congrFun ((D.isLift_liftFun c (h * g)).unique
    ((D.isLift_liftFun c h).comp (D.isLift_liftFun c g))) x

/-- The lift of the identity. -/
theorem liftFun_one (x : D.Cover) : D.liftFun c 1 x = x :=
  congrFun ((D.isLift_liftFun c 1).unique
    ⟨continuous_id, fun _ => (Config.mapFun_one _).symm, fun _ _ => rfl, rfl⟩) x

/-- The lift to the covering space of the action of a homeomorphism on configurations: the one
continuous map over that action that fixes `c̃` and commutes with the covering transformations.
Lifting is a homomorphism of groups.

See more: bigelow-homological-definition-jones p.5
Convention: commuting with the covering transformations is asked besides fixing `c̃`; it pins the lift down also when the cover is not connected. -/
noncomputable def lift : discHomeoGroup D.marked →* (D.Cover ≃ₜ D.Cover) where
  toFun h :=
    { toFun := D.liftFun c h
      invFun := D.liftFun c h⁻¹
      left_inv := fun x => by rw [← liftFun_mul, inv_mul_cancel, liftFun_one]
      right_inv := fun x => by rw [← liftFun_mul, mul_inv_cancel, liftFun_one]
      continuous_toFun := (D.isLift_liftFun c h).1
      continuous_invFun := (D.isLift_liftFun c h⁻¹).1 }
  map_one' := Homeomorph.ext (D.liftFun_one c)
  map_mul' h g := Homeomorph.ext (D.liftFun_mul c h g)

/-- The singular homology of the covering space in degree `n`, over `ℤ`. -/
noncomputable def homologyModule : ModuleCat ℤ :=
  (singularChainComplexB ℤ D.Cover).homology n

/-- The endomorphism of the homology induced by a self-map of the cover. -/
noncomputable def homologyEnd (f : C(D.Cover, D.Cover)) : Module.End ℤ D.homologyModule :=
  (HomologicalComplex.homologyMap (singularChainMap ℤ f) n).hom

/-- The covering transformations on the homology, `q ^ a * t ^ b` acting by the map that it
induces. -/
noncomputable def deckRep : Representation ℤ (Multiplicative (ℤ × ℤ)) D.homologyModule where
  toFun g := D.homologyEnd ⟨fun x => g • x, continuous_const_smul g⟩
  map_one' := by
    have e : (⟨fun x => (1 : Multiplicative (ℤ × ℤ)) • x, continuous_const_smul _⟩ :
        C(D.Cover, D.Cover)) = ContinuousMap.id _ :=
      ContinuousMap.ext fun x => one_smul _ x
    rw [e, homologyEnd, singularChainMap_id, HomologicalComplex.homologyMap_id]
    rfl
  map_mul' g g' := by
    have e : (⟨fun x => (g * g') • x, continuous_const_smul _⟩ : C(D.Cover, D.Cover)) =
        (⟨fun x => g • x, continuous_const_smul g⟩ : C(D.Cover, D.Cover)).comp
          ⟨fun x => g' • x, continuous_const_smul g'⟩ :=
      ContinuousMap.ext fun x => mul_smul g g' x
    rw [e, homologyEnd, singularChainMap_comp, HomologicalComplex.homologyMap_comp]
    rfl

/-- The module `H_n(C̃)` over `ℤ[q^±1, t^±1]`: singular homology of the covering space in degree
`n` with integer coefficients, a covering transformation acting by the map that it induces.

See more: bigelow-homological-definition-jones p.7
Convention: absolute singular homology over `ℤ`; the ring `ℤ[q^±1, t^±1]` is the group ring of `Multiplicative (ℤ × ℤ)`, with `q` the element `(1, 0)` and `t` the element `(0, 1)`. -/
def Homology : Type :=
  D.deckRep.asModule

noncomputable instance : AddCommGroup D.Homology :=
  inferInstanceAs (AddCommGroup D.homologyModule)

noncomputable instance : Module ℤ D.Homology :=
  inferInstanceAs (Module ℤ D.homologyModule)

noncomputable instance : Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) D.Homology :=
  inferInstanceAs (Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) D.deckRep.asModule)

/-- The map induced on `H_n(C̃)` by a self-map of the cover, a map linear over `ℤ`. -/
noncomputable def induced (f : C(D.Cover, D.Cover)) : D.Homology →ₗ[ℤ] D.Homology :=
  D.homologyEnd f

/-- The action of the homeomorphisms on the homology, through their lifts. -/
noncomputable def homeoAction : discHomeoGroup D.marked →* Module.End ℤ D.Homology where
  toFun h := D.induced (D.lift c h : C(D.Cover, D.Cover))
  map_one' := by
    have e : ((D.lift c 1 : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) =
        ContinuousMap.id _ := by
      rw [map_one]
      rfl
    rw [e, induced, homologyEnd, singularChainMap_id, HomologicalComplex.homologyMap_id]
    rfl
  map_mul' h g := by
    have e : ((D.lift c (h * g) : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) =
        ((D.lift c h : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)).comp
          (D.lift c g : D.Cover ≃ₜ D.Cover) := by
      rw [map_mul]
      rfl
    rw [e, induced, homologyEnd, singularChainMap_comp, HomologicalComplex.homologyMap_comp]
    rfl

/-- A homeomorphism isotopic to the identity through the group acts as the identity. -/
theorem homeoAction_eq_one {h : discHomeoGroup D.marked}
    (hh : h ∈ Homeomorph.isotopicToOne (discHomeoGroup D.marked)) : D.homeoAction c h = 1 := by
  obtain ⟨Φ, hΦ, hΦ0, hΦp, hΦd, hΦc⟩ := Config.exists_homotopy_of_isotopicThrough (n := n) h
    (Homeomorph.mem_isotopicToOne.1 hh).symm (x₀ := c.1) (w := D.baseTuple) D.norm_bdry c.2
  have heq : ∀ x, Φ (1, x) = D.lift c h x := fun x => congrFun
    (IsLift.unique (c := c) ⟨hΦ.comp (continuous_const.prodMk continuous_id), hΦp, hΦd, hΦc⟩
      (D.isLift_liftFun c h)) x
  have hhom : (ContinuousMap.id D.Cover).Homotopic
      ((D.lift c h : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) :=
    ⟨{ toFun := Φ
       continuous_toFun := hΦ
       map_zero_left := hΦ0
       map_one_left := heq }⟩
  show D.induced _ = 1
  rw [induced, homologyEnd, ← homologyMap_singularChainMap_eq_of_homotopic ℤ hhom, singularChainMap_id,
    HomologicalComplex.homologyMap_id]
  rfl

/-- The action of the braid group of the punctured disc on `H_n` of the covering space: the
class of a homeomorphism acts by the map induced by its lift fixing `c̃`.  Isotopic
homeomorphisms act alike.

See more: bigelow-homological-definition-jones p.5 -/
noncomputable def braidAction : DiscBraidGroup D.marked →* (Module.End ℤ D.Homology)ˣ :=
  QuotientGroup.lift (Homeomorph.isotopicToOne (discHomeoGroup D.marked))
    (D.homeoAction c).toHomUnits fun _ hh => Units.ext (D.homeoAction_eq_one c hh)

end PlatDisc

end Braid
