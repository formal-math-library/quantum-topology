/-
Tests for Heegaard diagrams with analytic data and for the total Floer groups.
-/
import Canon.HeegaardFloer.Hat.Sanity
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.HeegaardFloer.Holomorphic.Flavour.Sanity
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.HeegaardFloer.Holomorphic.HatComplex.Sanity
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface.Sanity
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple.Sanity
import Canon.HeegaardFloer.Invariance
import Canon.HeegaardFloer.SpinClass.Sanity
import Canon.Lemmas.FloerTheory.HatBoundary.Witnesses.Values
import Canon.Lemmas.FloerAnalysis.Diagram.Basepoint
import Canon.Lemmas.FloerAnalysis.Diagram.TorusData
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.HeegaardFloer.AnalyticOverDiagram
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.SphereSpinClass
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.HeegaardFloer.TorusShear
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Canon.Lemmas.HeegaardFloer.VanishingDifferential
import Canon.Lemmas.FurtherNotions.SpinAdmissible.WoundDiagram
import Mathlib.Tactic
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainDouble
import Canon.Lemmas.FurtherProofs.AnalyticDiagrams.Splitting
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.LensDomains
import Canon.Lemmas.FloerTheory.HatBoundary.LensGenerators
import Canon.Lemmas.FloerTheory.HatBoundary.StraightCircles
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedOfFrame
import Canon.Lemmas.HeegaardFloer.FlavourValues
import Canon.Lemmas.StatementNotions.LensInvolution.ConjugateClass
import Canon.Models.FurtherNotions.LensField.CompatibleField

/-!
# Tests for `HeegaardFloer.AnalyticDiagram` and the total Floer groups

* The standard diagram of genus one of the 3-sphere on the torus of two angles is an admissible
  diagram with analytic data: the torus has no non-constant holomorphic sphere, by Liouville.
* The total hat group of the 3-sphere is the field with two elements, and its total plus group
  has a surjective `U`, every element of which is killed by a power of `U`, and is not zero.
* Every total hat group is finite, so a space of infinite dimension is none; every element of a
  total plus group is killed by a power of `U`, so the free module `F₂[U]` is none.
* The hat flavour of a diagram is the hat homology of the total hat group, and where the
  differential squares to zero hat, plus and `U` form an exact triangle, as on the 3-sphere; so do
  minus, infinity and plus.
* A manifold that is not compact has no diagram and no total group.
* The surface is oriented as the boundary of the lower handlebody: circles cross in the oriented
  manifold with the sign of their velocities.
* A holomorphic sphere of the symmetric product that meets a generator anywhere is constant.
* That some structure is nearly symmetric says no more than that the marked points, the open set
  and the metric are data for such structures, for then `Sym^g(j)` is one.
* The metric of a diagram is that of a Kähler form for the complex structure of its surface, its
  open set contains the diagonal, and its tori are totally real for each nearly symmetric path.
* A generic path: what every nearly symmetric path has holds, what none has does not; two generic
  properties hold together, so a property and its negation are not both generic; a generic
  path may be asked to lie in any open neighbourhood of the complex structure, and what holds
  for a generic one of all nearly symmetric paths holds in the sense of the diagram.
* The set of the triple is open and contains the diagonal and the tuples through the basepoint, and
  every generator has a neighbourhood that misses it.  Near the diagonal every structure of the
  diagram is `Sym^g(j)`, and for a set that is not open there are none.
* The homology on the generators of a `Spin^c` structure is the source's `HF(α, β, s)`: on the
  diagram of genus zero of the 3-sphere `ĤF` is `F₂` and `HF⁻` is free of rank one over `F₂[U]`.
* On an admissible diagram of `S² × S¹` two discs from one generator to the other cancel, and `ĤF`
  has four elements; with the basepoint in one of the discs `ĤF` vanishes for the complex structure,
  and does not for a family without discs.
* Without generators every flavour vanishes; `ĤF` of the flavours vanishes with the hat complex
  and with `HF⁺`, and `U` acts on it as zero.
* In every genus each pointed Heegaard diagram with a complex structure on its surface carries
  analytic data, on the same splitting, circles and basepoint; after an isotopy of its upper circles
  it carries them as an admissible diagram.  Every closed connected oriented three-manifold has an
  admissible one of positive genus (`FloerAnalysis.exists_analyticDiagram_genus_pos`).
* With a circle of each kind a diagram is a pointed diagram on an abstract surface with analytic
  data, on the same circles and basepoint; the two senses of admissible agree, and what holds for
  a generic path of all those for the data holds for a generic path of the diagram.
* A fixed path is not generic: on a diagram of the 3-sphere a generic path is not the complex
  structure, although the complex structure is one of the paths.
-/

namespace HeegaardFloer

namespace AnalyticDiagramSanity

open scoped Manifold ContDiff Topology Polynomial Real
open Metric Set AngleTorus TorusSphereMaps

/-! ### The standard diagram of the 3-sphere -/

section Clifford

variable {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The classes of the points of the torus whose first angle has positive cosine and whose second
angle has sine less than minus one half. -/
def cliffordNeighbourhood : Set (SymmetricProductSpace AngleTorus 1) :=
  (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) ''
    {p | 0 < ((p 0).1 : ℂ).re ∧ ((p 0).2 : ℂ).im < -(1 / 2)}

/-- The point `(1, -i)`, its neighbourhood and the flat metric are data for nearly symmetric
structures of the standard curves, the closure of the neighbourhood off the tori. -/
theorem data_clifford :
    (∃ J, IsNearlySymmetric (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle)
      {AngleTorus.mk 1 (Circle.exp (-(π / 2)))} cliffordNeighbourhood AngleTorus.flatMetric J) ∧
    MeetsEveryRegion (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle)
      {AngleTorus.mk 1 (Circle.exp (-(π / 2)))} ∧
    Disjoint (closure cliffordNeighbourhood)
      (torus (Set.range ∘ lowerCircle) ∪ torus (Set.range ∘ upperCircle)) := by
  have hc₁ : Continuous fun p : Fin 1 → AngleTorus => ((p 0).1 : ℂ).re :=
    Complex.continuous_re.comp
      (continuous_subtype_val.comp (AngleTorus.continuous_fst.comp (continuous_apply 0)))
  have hc₂ : Continuous fun p : Fin 1 → AngleTorus => ((p 0).2 : ℂ).im :=
    Complex.continuous_im.comp
      (continuous_subtype_val.comp (AngleTorus.continuous_snd.comp (continuous_apply 0)))
  refine FloerAnalysis.TorusData.data_of_subset
    (P := {p | 0 ≤ ((p 0).1 : ℂ).re ∧ ((p 0).2 : ℂ).im ≤ -(1 / 2)})
    ((isOpen_lt continuous_const hc₁).inter (isOpen_lt hc₂ continuous_const))
    ((isClosed_le continuous_const hc₁).inter (isClosed_le hc₂ continuous_const))
    (fun p hp => ⟨hp.1.le, hp.2.le⟩) ?_ (fun p hp h => ?_) fun p hp h => ?_
  · refine ⟨?_, ?_⟩
    · show (0 : ℝ) < ((1 : Circle) : ℂ).re
      norm_num
    · show ((Circle.exp (-(π / 2)) : Circle) : ℂ).im < -(1 / 2)
      simp [Circle.coe_exp]
      norm_num
  · have := hp.1
    rw [h, FloerAnalysis.TorusData.coe_exp_pi] at this
    norm_num at this
  · have := hp.2
    rw [h, FloerAnalysis.TorusData.coe_exp_pi] at this
    norm_num at this

/-- Example: the standard pointed diagram of genus one of the unit sphere of `ℝ⁴`, with the
basepoint as marked point, its neighbourhood and the flat metric. -/
noncomputable def cliffordDiagram (hι : IsCliffordEmbedding ι) :
    AnalyticDiagram (Manifold.sphereOrientation 3) where
  genus := 1
  lowerBody := solidTorusLe
  upperBody := solidTorusGe
  Surface := AngleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  inclusion := ι
  lower := lowerCircle
  upper := upperCircle
  basepoint := AngleTorus.mk 1 (Circle.exp (-(π / 2)))
  isDiagram := by
    refine (congrArg (fun w => IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1
      solidTorusLe solidTorusGe (fun i => ι ∘ lowerCircle i) (fun i => ι ∘ upperCircle i) w ι)
      ?_).mpr (isComplexHeegaardDiagram_clifford hι (α := fun i => ι ∘ lowerCircle i)
        (β := fun i => ι ∘ upperCircle i) (w := ι (AngleTorus.mk 1 (Circle.exp (-(π / 2)))))
        (fun i u => ?_) (fun i u => ?_) ?_)
    · funext i
      fin_cases i
      rfl
    · show (ι (AngleTorus.mk u (Circle.exp π)) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hι]
      simp [Circle.coe_exp]
    · show (ι (AngleTorus.mk (Circle.exp π) u) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hι]
      simp [Circle.coe_exp]
    · show (ι (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hι]
      simp [Circle.coe_exp]
  sphere_eq_const u v hu hv huv _ := sphere_eq_const hu hv huv
  marked := {AngleTorus.mk 1 (Circle.exp (-(π / 2)))}
  nearDiagonal := cliffordNeighbourhood
  metric := AngleTorus.flatMetric
  exists_isNearlySymmetric := data_clifford.1
  meetsEveryRegion := data_clifford.2.1
  basepoint_mem_marked := rfl
  disjoint_closure := data_clifford.2.2

variable (hι : IsCliffordEmbedding ι)

/-- The union of the lower circles of the standard diagram. -/
abbrev cliffordLower :=
  Manifold3.circleSet fun i => (cliffordDiagram hι).inclusion ∘ (cliffordDiagram hι).lower i

/-- The union of the upper circles of the standard diagram. -/
abbrev cliffordUpper :=
  Manifold3.circleSet fun i => (cliffordDiagram hι).inclusion ∘ (cliffordDiagram hι).upper i

/-- Every periodic domain of the standard diagram is zero: its one region contains the
basepoint. -/
theorem periodicDomain_eq_zero_cliffordDiagram (φ : _ → ℤ)
    (h : Manifold3.IsPeriodicDomain
      ((cliffordDiagram hι).lowerBody ∩ (cliffordDiagram hι).upperBody)
      (cliffordLower hι) (cliffordUpper hι)
      {(cliffordDiagram hι).inclusion (cliffordDiagram hι).basepoint} φ)
    (y) (hy : y ∈ ((cliffordDiagram hι).lowerBody ∩ (cliffordDiagram hι).upperBody) \
      (cliffordLower hι ∪ cliffordUpper hι)) : φ y = 0 := by
  obtain ⟨hφ, hb, _⟩ := h
  have hsc := (cliffordDiagram hι).isDiagram.complexStructure
  obtain ⟨p, rfl⟩ : y ∈ Set.range ι := hsc.range_eq ▸ hy.1
  let O : Set AngleTorus := (⋃ k, (Set.range ∘ lowerCircle) k ∪ (Set.range ∘ upperCircle) k)ᶜ
  have hoff : ∀ q : AngleTorus, q ∈ O → ι q ∈ (solidTorusLe ∩ solidTorusGe) \
      (Manifold3.circleSet (fun i => ι ∘ lowerCircle i) ∪
        Manifold3.circleSet fun i => ι ∘ upperCircle i) := by
    intro q hq
    refine ⟨hsc.range_eq ▸ Set.mem_range_self q, ?_⟩
    rintro (h | h) <;> obtain ⟨k, u, hu⟩ := Set.mem_iUnion.1 h <;>
      obtain rfl := hsc.isEmbedding.injective hu
    · exact hq (Set.mem_iUnion_of_mem k (Or.inl ⟨u, rfl⟩))
    · exact hq (Set.mem_iUnion_of_mem k (Or.inr ⟨u, rfl⟩))
  have hp : p ∈ O := by
    intro h
    obtain ⟨k, ⟨u, hu⟩ | ⟨u, hu⟩⟩ := Set.mem_iUnion.1 h
    · exact hy.2 (Or.inl (Set.mem_iUnion_of_mem k ⟨u, congrArg ι hu⟩))
    · exact hy.2 (Or.inr (Set.mem_iUnion_of_mem k ⟨u, congrArg ι hu⟩))
  have hwO : AngleTorus.mk 1 (Circle.exp (-(π / 2))) ∈ O := by
    intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
    rw [range_lowerCircle, range_upperCircle] at hk
    rcases hk with hk | hk
    · have := congrArg (fun u : Circle => (u : ℂ).re)
        (show Circle.exp (-(π / 2)) = Circle.exp π from hk)
      simp [Circle.coe_exp] at this
    · have := congrArg (fun u : Circle => (u : ℂ).re) (show (1 : Circle) = Circle.exp π from hk)
      simp [Circle.coe_exp] at this
      norm_num at this
  obtain ⟨m, hm, hmp⟩ := (cliffordDiagram hι).meetsEveryRegion p hp
  obtain ⟨m', hm', hmw⟩ := (cliffordDiagram hι).meetsEveryRegion _ hwO
  obtain rfl : m = m' := (Set.mem_singleton_iff.1 hm).trans (Set.mem_singleton_iff.1 hm').symm
  have hwp : AngleTorus.mk 1 (Circle.exp (-(π / 2))) ∈ connectedComponentIn O p := by
    have h₁ : m ∈ connectedComponentIn O p := hmp
    have h₂ : m ∈ connectedComponentIn O (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) := hmw
    exact (Set.ext_iff.1 ((connectedComponentIn_eq h₁).trans (connectedComponentIn_eq h₂).symm)
      _).2 (mem_connectedComponentIn hwO)
  have hmem := (isPreconnected_connectedComponentIn.image ι
    hsc.isEmbedding.continuous.continuousOn).subset_connectedComponentIn
      ⟨p, mem_connectedComponentIn hp, rfl⟩
      (by rintro _ ⟨q, hq, rfl⟩; exact hoff q (connectedComponentIn_subset _ _ hq))
      ⟨_, hwp, rfl⟩
  exact (hφ _ (hoff p hp) _ hmem).symm.trans (hb _ rfl)

/-- The standard diagram is admissible. -/
theorem isAdmissible_cliffordDiagram : (cliffordDiagram hι).IsAdmissible :=
  fun φ h _ y hy => periodicDomain_eq_zero_cliffordDiagram hι φ h y hy

/-- The two tori meet in one point. -/
theorem nonempty_unique_generator : Nonempty (Unique (cliffordDiagram hι).Generator) := by
  have h : torus (Set.range ∘ lowerCircle) ∩ torus (Set.range ∘ upperCircle) =
      {SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.mk (Circle.exp π) (Circle.exp π)} := by
    rw [range_lowerCircle, range_upperCircle]
    exact TorusModel.torus_inter_torus
  exact ⟨{ default := ⟨_, (Set.ext_iff.1 h _).2 rfl⟩
           uniq := fun x => Subtype.ext ((Set.ext_iff.1 h _).1 x.2) }⟩

/-- No class of disks between generators has Maslov index one. -/
theorem not_hasClassMaslovIndex_one (x y : (cliffordDiagram hι).Generator)
    (φ : WhitneyClass (torus (Set.range ∘ (cliffordDiagram hι).lower))
      (torus (Set.range ∘ (cliffordDiagram hι).upper))
      x.1 y.1) :
    ¬ HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
      (Set.range ∘ (cliffordDiagram hι).upper) φ 1 := by
  suffices ∀ (a b : Fin 1 → Set AngleTorus) (x y : SymmetricProductSpace AngleTorus 1),
      a = TorusModel.meridian (Circle.exp π) → b = TorusModel.longitude (Circle.exp π) →
      x ∈ torus a ∩ torus b → y ∈ torus a ∩ torus b →
      ∀ φ : WhitneyClass (torus a) (torus b) x y,
        ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 from
    this _ _ _ _ range_lowerCircle range_upperCircle x.2 y.2 φ
  rintro _ _ x y rfl rfl hx hy φ hφ
  exact one_ne_zero ((TorusModel.isMaslovIndex_iff hx hy φ 1).1 hφ)

/-- No disk of the standard diagram is counted. -/
theorem levelCount_eq_zero (J : (cliffordDiagram hι).StructurePath)
    (x y : (cliffordDiagram hι).Generator) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
      (Set.range ∘ (cliffordDiagram hι).upper)
      (cliffordDiagram hι).basepoint J x.1
      y.1 n = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · exact VanishingDifferential.diskCount_eq_zero J (not_hasClassMaslovIndex_one hι x y) _

/-- The homology of every flavour of the standard diagram is that of the zero differential. -/
theorem homology_cliffordDiagram (J : (cliffordDiagram hι).StructurePath) (f : Flavour) :
    (cliffordDiagram hι).homology J f Set.univ =
      levelHomology (fun (_ _ : ↥(Set.univ : Set (cliffordDiagram hι).Generator)) (_ : ℤ) =>
        (0 : ZMod 2)) f.levels :=
  congrArg (fun c => levelHomology c f.levels)
    (funext fun x => funext fun y => funext fun n => levelCount_eq_zero hι J x.1 y.1 n)

end Clifford

/-! ### The triple -/

section Triple

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- Some structure is nearly symmetric exactly when `B`, `V` and the metric meet the conditions
on a triple: finitely many points off the curves, an open set around the diagonal and the tuples
through those points that misses the tori, and a Hermitian metric. -/
theorem exists_isNearlySymmetric_iff_data :
    (∃ J, IsNearlySymmetric a b B V g J) ↔
      IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g :=
  ⟨fun ⟨_, h, _⟩ => h, fun h =>
    ⟨_, h, ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.2.2.2.1 g⟩⟩

/-- The triple of a diagram makes the complex structure of the symmetric product nearly
symmetric. -/
theorem isNearlySymmetric_complexStructure {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) :
    IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
      D.metric (complexStructure D.SymProduct) :=
  have h := exists_isNearlySymmetric_iff_data.1 D.exists_isNearlySymmetric
  ⟨h, ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.2.2.2.1 D.metric⟩

end Triple

/-! ### General properties of the diagrams and of generic paths -/

section General

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A manifold with a diagram is compact. -/
theorem compactSpace_of_diagram (D : AnalyticDiagram o) : CompactSpace M :=
  D.isDiagram.isPointed.isHeegaardSplitting.compactSpace

/-- The Heegaard surface is oriented as the boundary of the lower handlebody: a lower and an upper
circle cross in the oriented manifold with the sign of the frame of their velocities. -/
theorem crossing_sign_eq (D : AnalyticDiagram o) {i j : Fin (D.genus + 1 - 1)} {s t : Circle}
    {ε : ℤˣ} (hs : velocity (D.lower i) s ≠ 0) (ht : velocity (D.upper j) t ≠ 0)
    (h : Manifold3.IsHeegaardCrossing o D.lowerBody D.upperBody (D.inclusion ∘ D.lower i)
      (D.inclusion ∘ D.upper j) s t ε) :
    (ε : ℤ) = SignType.sign
      ((starRingEnd ℂ) (velocity (D.lower i) s) * velocity (D.upper j) t).im := by
  have h0 := D.isDiagram.complexStructure.frame _ _ s t ε hs ht h
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [sign_pos (by simpa using h0)]
    rfl
  · rw [sign_neg (by simpa using h0)]
    rfl

/-- A manifold that is not compact has no diagram and no total group. -/
theorem not_isTotal_of_noncompact [NoncompactSpace M] :
    IsEmpty (AnalyticDiagram o) ∧ (∀ V, ¬ IsTotalHatHomology o V) ∧
      ∀ V, ¬ IsTotalPlusHomology o V :=
  ⟨⟨fun D => not_compactSpace_iff.2 inferInstance (compactSpace_of_diagram D)⟩,
    fun _ ⟨D, _⟩ => not_compactSpace_iff.2 inferInstance (compactSpace_of_diagram D),
    fun _ ⟨D, _⟩ => not_compactSpace_iff.2 inferInstance (compactSpace_of_diagram D)⟩

variable (D : AnalyticDiagram o) {P : D.StructurePath → Prop}

/-- A holomorphic sphere that meets a generator anywhere, not only at `0`, is constant. -/
theorem eq_of_apply_eq_generator (u v : ℂ → D.SymProduct)
    (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) u)
    (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) v)
    (huv : ∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) (x : D.Generator) (z₀ : ℂ) (h : u z₀ = x) (z : ℂ) :
    u z = x := by
  classical
  let v' : ℂ → D.SymProduct := fun w => if w = 0 then v 0 else u (w⁻¹ + z₀)
  have hu' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) fun z => u (z + z₀) :=
    hu.comp (differentiable_id.add_const z₀).mdifferentiable
  have hv' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) v' := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · have hd : DifferentiableAt ℂ (fun w : ℂ => w / (1 + z₀ * w)) 0 :=
        differentiableAt_id.div (by fun_prop) (by simp)
      refine ((hv _).comp 0 hd.mdifferentiableAt).congr_of_eventuallyEq ?_
      have hne : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + z₀ * w ≠ 0 :=
        ContinuousAt.eventually_ne (by fun_prop) (by simp)
      filter_upwards [hne] with w hw
      by_cases h0 : w = 0
      · simp [v', h0]
      · have h1 : w⁻¹ + z₀ = (w / (1 + z₀ * w))⁻¹ := by field_simp
        have h2 : w / (1 + z₀ * w) ≠ 0 := div_ne_zero h0 hw
        simp only [v', if_neg h0, Function.comp_apply, h1]
        rw [huv _ (inv_ne_zero h2), inv_inv]
    · refine ((hu _).comp w ((differentiableAt_inv hw).add_const z₀).mdifferentiableAt)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with w hw
      exact if_neg hw
  have key := D.sphere_eq_const _ v' hu' hv' (fun z hz => by simp [v', hz])
    (by simp only [zero_add, h]; exact x.2) (z - z₀)
  simpa [h] using key

/-- With no generator chosen, as for a `Spin^c` structure without generators, the homology of
every flavour vanishes. -/
theorem subsingleton_homology_empty (J : D.StructurePath) (f : Flavour) :
    Subsingleton (D.homology J f ∅) := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨b, rfl⟩ := (Module.AEval'.of _).surjective a
  obtain rfl : b = 0 := Finsupp.ext fun p => absurd p.1.2 (Set.notMem_empty _)
  exact (Submodule.Quotient.mk_eq_zero _).2 (by simp [Submodule.submoduleOf])

/-- The source declares the action of `U` on the hat complex trivial: `U` acts as zero on the hat
homology of every diagram, on the generators of any set. -/
theorem X_smul_homology_hat (J : D.StructurePath) (G : Set D.Generator)
    (v : D.homology J .hat G) : (Polynomial.X : (ZMod 2)[X]) • v = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have h : (Polynomial.X : (ZMod 2)[X]) • a = 0 := Subtype.ext <|
    (Module.AEval'.X_smul_of _ ((Module.AEval'.of _).symm a.1)).trans <|
      (congrArg (Module.AEval'.of _) (LinearMap.congr_fun FlavourSanity.lowerLevel_hat _)).trans
        (map_zero _)
  exact congrArg Submodule.Quotient.mk h

/-- The hat flavour is the hat complex of the diagram: one homology vanishes exactly when the
other does. -/
theorem subsingleton_homology_hat_iff [Finite D.Generator] (J : D.StructurePath) :
    Subsingleton (D.homology J .hat Set.univ) ↔
      Subsingleton (hatFloerHomology (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        (fun _ : Fin 1 => D.basepoint) J) :=
  have : Finite ↥(torus.model (SymmetricProductSpace.mk : _ → D.SymProduct) (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) := ‹Finite D.Generator›
  FlavourSanity.hat_subsingleton_iff _ _ _ _ J

/-- The exact sequence of `0 → ĈF → CF⁺ → CF⁺ → 0` on a diagram: on the generators of a set, as
those of one `Spin^c` structure, `HF⁺` vanishes exactly when `ĤF` does, for a differential of
`CF⁺` of square zero. -/
theorem subsingleton_homology_hat_iff_plus (J : D.StructurePath) (G : Set D.Generator) [Finite G]
    (hsq : FlavourSanity.SquaresToZero (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J G
      .plus) :
    Subsingleton (D.homology J .hat G) ↔ Subsingleton (D.homology J .plus G) :=
  @FlavourSanity.subsingleton_hat_iff_plus (ZMod 2) _ _ (inferInstanceAs (Finite G)) _
    (fun _ _ _ hn => if_pos hn) hsq

/-- The open set of the triple contains `{z} × Sym^{g-1}(Σ)` for the basepoint `z`: every tuple
through the basepoint. -/
theorem mk_mem_nearDiagonal {p : Fin (D.genus + 1 - 1) → D.Surface}
    {k : Fin (D.genus + 1 - 1)} (hk : p k = D.basepoint) :
    SymmetricProductSpace.mk p ∈ D.nearDiagonal := by
  obtain ⟨J, ⟨-, -, -, -, hB, -⟩, -⟩ := D.exists_isNearlySymmetric
  exact hB ⟨p, ⟨k, hk.symm ▸ D.basepoint_mem_marked⟩, rfl⟩

/-- The set `V` of the triple of a diagram is open, and it is a neighbourhood of the diagonal of the
symmetric product: every unordered tuple in which two entries agree lies in it.  So on an open set
around the diagonal every nearly symmetric structure of the diagram is the complex structure
`Sym^g(j)`. -/
theorem nearDiagonal_mem_nhds :
    IsOpen D.nearDiagonal ∧ ∀ p : Fin (D.genus + 1 - 1) → D.Surface, (∃ i j, i ≠ j ∧ p i = p j) →
      D.nearDiagonal ∈ nhds (SymmetricProductSpace.mk p) := by
  obtain ⟨hV, hdiag, -⟩ := (exists_isNearlySymmetric_iff_data.1 D.exists_isNearlySymmetric).2.2
  exact ⟨hV, fun p ⟨i, j, hij, h⟩ => hV.mem_nhds (hdiag ⟨p, fun hp => hij (hp h), rfl⟩)⟩

/-- Every generator has a neighbourhood that misses the open set of the triple, so that the paths
may be perturbed arbitrarily near it. -/
theorem exists_isOpen_disjoint_nearDiagonal (x : D.Generator) :
    ∃ W : Set D.SymProduct, IsOpen W ∧ (x : D.SymProduct) ∈ W ∧ Disjoint W D.nearDiagonal :=
  ⟨(closure D.nearDiagonal)ᶜ, isClosed_closure.isOpen_compl,
    fun h => Set.disjoint_left.1 D.disjoint_closure h (Or.inl x.2.1),
    Set.disjoint_left.2 fun _ hy h => hy (subset_closure h)⟩

/-- The triple of a diagram is as in the source: finitely many marked points off the circles, and an
open set that contains the diagonal and every tuple through a marked point. -/
theorem triple_conditions :
    D.marked.Finite ∧ (∀ z ∈ D.marked, ∀ k, z ∉ range (D.lower k) ∧ z ∉ range (D.upper k)) ∧
      IsOpen D.nearDiagonal ∧
      ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
        (¬ Function.Injective p ∨ ∃ k, p k ∈ D.marked) →
          SymmetricProductSpace.mk p ∈ D.nearDiagonal := by
  obtain ⟨J, ⟨hfin, hoff, hV, hdiag, hB, -⟩, -⟩ := D.exists_isNearlySymmetric
  refine ⟨hfin, fun z hz k => ⟨fun h => ?_, fun h => ?_⟩, hV, fun p hp => ?_⟩
  · exact Set.disjoint_left.1 hoff hz (Set.mem_iUnion_of_mem k (Or.inl h))
  · exact Set.disjoint_left.1 hoff hz (Set.mem_iUnion_of_mem k (Or.inr h))
  · exact hp.elim (fun h => hdiag ⟨p, h, rfl⟩) fun h => hB ⟨p, h, rfl⟩

/-- Every region of the diagram, a component of the surface without the circles, contains a marked
point, and every tuple through it lies in the open set of the triple: there the structures of the
diagram are `Sym^g(j)`, so that disks meet it with non-negative multiplicity. -/
theorem exists_marked_mem_region {x : D.Surface}
    (hx : ∀ k, x ∉ range (D.lower k) ∧ x ∉ range (D.upper k)) :
    ∃ z ∈ D.marked, z ∈ connectedComponentIn (⋃ k, range (D.lower k) ∪ range (D.upper k))ᶜ x ∧
      ∀ p : Fin (D.genus + 1 - 1) → D.Surface, (∃ k, p k = z) →
        SymmetricProductSpace.mk p ∈ D.nearDiagonal := by
  obtain ⟨z, hz, hzx⟩ := D.meetsEveryRegion x fun h => by
    obtain ⟨k, hk | hk⟩ := mem_iUnion.1 h
    · exact (hx k).1 hk
    · exact (hx k).2 hk
  exact ⟨z, hz, hzx, fun p ⟨k, hk⟩ => (triple_conditions D).2.2.2 p (Or.inr ⟨k, hk ▸ hz⟩)⟩

/-- **Integrability near the diagonal and the divisors.**  Every nearly symmetric structure of the
diagram is the complex structure `Sym^g(j)`, multiplication by `i`, at all points near a tuple that
has a repeated entry or contains a marked point, and not only at the tuple itself. -/
theorem eventually_eq_complexStructure {J : ∀ x : D.SymProduct,
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
    (hJ : IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
      D.metric J) {p : Fin (D.genus + 1 - 1) → D.Surface}
    (hp : ¬ Function.Injective p ∨ ∃ k, p k ∈ D.marked) :
    ∀ᶠ x in nhds (SymmetricProductSpace.mk p), ∀ v : Fin (D.genus + 1 - 1) → ℂ,
      J x v = Complex.I • v := by
  obtain ⟨-, -, hV, hmem⟩ := triple_conditions D
  filter_upwards [hV.mem_nhds (hmem p hp)] with x hx v using hJ.2.2.1 0 (by simp) x hx v

/-- The metric of a diagram is that of a Kähler form for the complex structure of its surface: the
pairing `η(v, w) = g(i v, w)` is alternating, and positive on complex lines. -/
theorem kahlerForm (p : D.Surface) (v w : ℂ) :
    D.metric.inner p (Complex.I * v) w = -D.metric.inner p (Complex.I * w) v ∧
      (v ≠ 0 → 0 < D.metric.inner p (Complex.I * v) (Complex.I * v)) := by
  have h := exists_isNearlySymmetric_iff_data.1 D.exists_isNearlySymmetric
  exact ⟨NearlySymmetricTripleSanity.kahlerForm_antisymm h p v w,
    NearlySymmetricTripleSanity.kahlerForm_pos h p⟩

/-- The source's remark on these structures: the two tori are totally real for every nearly
symmetric path `J`.  At a tuple `p` let `v` and `w` be tangent vectors of one of the tori, so that
their entries are tangent to its circles.  If `J` sends `v` to `w`, then `v` is zero. -/
theorem tori_totallyReal {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hc : c = D.lower ∨ c = D.upper) {p : Fin (D.genus + 1 - 1) → D.Surface}
    {v w : Fin (D.genus + 1 - 1) → ℂ}
    (hv : ∀ k, IsTangentVector (range (c k)) (p k) (v k))
    (hw : ∀ k, IsTangentVector (range (c k)) (p k) (w k))
    (hvw : mfderiv (ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ))
        𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) SymmetricProductSpace.mk p w =
      J s (SymmetricProductSpace.mk p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ))
          𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) SymmetricProductSpace.mk p v)) :
    v = 0 := by
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hcf : CurveFamily.IsCurveFamily c := hc.elim (· ▸ ha) (· ▸ hb)
  have hmem : ∀ k, ∃ u, c k u = p k := fun k => by
    obtain ⟨γ, h0, hγ, -⟩ := hv k
    exact h0 ▸ hγ 0
  choose u hu using hmem
  have hreal : ∀ k z, IsTangentVector (range (c k)) (p k) z →
      ∃ r : ℝ, z = r * velocity (c k) (u k) := fun k z hz =>
    (CurveFamily.isTangentVector_range_iff (hcf.contMDiff k) (hcf.injective k)
      (hcf.velocity_ne_zero k)).1 (hu k ▸ hz)
  choose r hr using fun k => hreal k _ (hv k)
  choose t ht using fun k => hreal k _ (hw k)
  have hdata := exists_isNearlySymmetric_iff_data.1 D.exists_isNearlySymmetric
  refine SymmetricProductSanity.eq_zero_of_isNearlySymmetricPathFor hJ hs (fun hV => ?_) hr ht
    hdata.2.2.2.2.2.2 hvw
  refine Set.disjoint_left.1 D.disjoint_closure (subset_closure hV) ?_
  rcases hc with rfl | rfl
  · exact Or.inl ⟨p, fun k => ⟨u k, hu k⟩, rfl⟩
  · exact Or.inr ⟨p, fun k => ⟨u k, hu k⟩, rfl⟩

/-- What every nearly symmetric path has holds for a generic path. -/
theorem holdsForGenericPath_of_forall
    (h : ∀ J, IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J → P J) :
    D.HoldsForGenericPath P :=
  ⟨Set.univ, isOpen_univ, trivial, GenericPathSanity.holdsForGenericPath_of_forall h⟩

/-- The complex structure is a nearly symmetric path of the diagram in every neighbourhood. -/
theorem complexStructurePath_mem {U : Set (EndomorphismField
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)} (hU : complexStructure D.SymProduct ∈ U) :
    complexStructurePath D.SymProduct ∈ nearlySymmetricPaths SymmetricProductSpace.mk
      D.nearDiagonal D.metric ({F | IsNearlySymmetric (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.marked D.nearDiagonal D.metric F} ∩ U) :=
  ⟨GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath D.exists_isNearlySymmetric,
    fun s hs => ⟨((GenericPathSanity.isNearlySymmetricPathFor_iff_forall_isNearlySymmetric
      D.exists_isNearlySymmetric).1
        (GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath
          D.exists_isNearlySymmetric)).2 s hs, hU⟩⟩

/-- What holds for a generic path holds for some nearly symmetric path. -/
theorem exists_of_holdsForGenericPath (h : D.HoldsForGenericPath P) :
    ∃ J, IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧ P J := by
  obtain ⟨U, -, hU, hP⟩ := h
  obtain ⟨J, hJ, hPJ⟩ :=
    GenericPathSanity.exists_of_holdsForGenericPath hP ⟨_, complexStructurePath_mem D hU⟩
  exact ⟨J, hJ.1, hPJ⟩

/-- What no path has does not hold for a generic path. -/
theorem not_holdsForGenericPath_false : ¬ D.HoldsForGenericPath fun _ => False := fun h =>
  (exists_of_holdsForGenericPath D h).elim fun _ h => h.2

/-- A generic path may be asked to lie in any open set that contains the complex structure. -/
theorem holdsForGenericPath_mem {U : Set (EndomorphismField
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)} (hUo : IsOpen U)
    (hU : complexStructure D.SymProduct ∈ U) :
    D.HoldsForGenericPath fun J => ∀ s ∈ Set.Icc (0 : ℝ) 1, J s ∈ U :=
  ⟨U, hUo, hU, GenericPathSanity.holdsForGenericPath_of_forall_mem fun _ hJ s hs => (hJ.2 s hs).2⟩

/-- Generic properties are closed under conjunction with one that holds on a dense open set of
the paths of every neighbourhood of the complex structure, and under weakening. -/
theorem holdsForGenericPath_and_isOpen {Q R : D.StructurePath → Prop}
    (h : D.HoldsForGenericPath P)
    (hQ : ∀ U, IsOpen U → complexStructure D.SymProduct ∈ U →
      ∃ W : Set (nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
        ({F | IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked
          D.nearDiagonal D.metric F} ∩ U)), IsOpen W ∧ Dense W ∧ ∀ J ∈ W, Q J.1)
    (hR : ∀ J, P J → Q J → R J) : D.HoldsForGenericPath R := by
  obtain ⟨U, hUo, hU, hP⟩ := h
  obtain ⟨W, hWo, hWd, hW⟩ := hQ U hUo hU
  exact ⟨U, hUo, hU, GenericPathSanity.holdsForGenericPath_mono (fun J _ hJ => hR J hJ.1 hJ.2)
    (GenericPathSanity.holdsForGenericPath_and_isOpen hP hWo hWd hW)⟩

/-- What holds for a generic one of all the nearly symmetric paths holds for a generic path of
the diagram. -/
theorem holdsForGenericPath_of_generic
    (h : HeegaardFloer.HoldsForGenericPath D.exists_isNearlySymmetric P) :
    D.HoldsForGenericPath P := by
  refine ⟨Set.univ, isOpen_univ, trivial, ?_⟩
  rw [Set.inter_univ]
  exact h

/-- The total groups depend on the modules only up to isomorphism, and are realised by a nearly
symmetric path. -/
theorem exists_of_isTotalHatHomology {V : ModuleCat (ZMod 2)} (h : IsTotalHatHomology o V) :
    ∃ (D : AnalyticDiagram o) (J : D.StructurePath), D.IsAdmissible ∧
      Nonempty (hatFloerHomology (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        (fun _ : Fin 1 => D.basepoint) J ≃ₗ[ZMod 2] V) := by
  obtain ⟨D, hD, hP⟩ := h
  obtain ⟨J, -, hJ⟩ := exists_of_holdsForGenericPath D hP
  exact ⟨D, J, hD, hJ⟩

end General

/-! ### Generic properties together -/

section Together

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {P Q : D.StructurePath → Prop}

/-- Two properties that hold for a generic path hold together for a generic path. -/
theorem holdsForGenericPath_and (hP : D.HoldsForGenericPath P) (hQ : D.HoldsForGenericPath Q) :
    D.HoldsForGenericPath fun J => P J ∧ Q J :=
  AnalyticDiagram.holdsForGenericPath_and hP hQ

/-- A property and its negation do not both hold for a generic path, although each may hold on a
dense set of paths. -/
theorem not_holdsForGenericPath_not (hP : D.HoldsForGenericPath P) :
    ¬ D.HoldsForGenericPath fun J => ¬ P J := fun hQ =>
  (exists_of_holdsForGenericPath D (holdsForGenericPath_and hP hQ)).elim fun _ h => h.2.2 h.2.1

/-- A total plus group is computed by an admissible diagram, for paths of structures as near to its
complex structure as one likes. -/
theorem exists_of_isTotalPlusHomology {V : ModuleCat (ZMod 2)[X]} (h : IsTotalPlusHomology o V) :
    ∃ D : AnalyticDiagram o, D.IsAdmissible ∧
      ∀ U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct), IsOpen U →
        complexStructure D.SymProduct ∈ U →
        ∃ J : D.StructurePath, (∀ s ∈ Set.Icc (0 : ℝ) 1, J s ∈ U) ∧
          Nonempty (D.homology J .plus Set.univ ≃ₗ[(ZMod 2)[X]] V) := by
  obtain ⟨D, hD, hP⟩ := h
  refine ⟨D, hD, fun U hUo hU => ?_⟩
  obtain ⟨J, -, hJ, hV⟩ := exists_of_holdsForGenericPath D
    (holdsForGenericPath_and (holdsForGenericPath_mem D hUo hU) hP)
  exact ⟨J, hJ, hV⟩

end Together

/-! ### The total groups -/

section TotalGroups

open FloerAnalysis.FlavourLevels

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (J : D.StructurePath)

/-- A diagram has finitely many generators. -/
theorem finite_generator : Finite D.Generator := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  exact (FloerAnalysis.finite_generators ha hb hab).to_subtype

/-- The hat flavour of a diagram on all generators is the hat homology by which the total hat
group is defined. -/
theorem nonempty_homology_hat_addEquiv :
    Nonempty (D.homology J .hat Set.univ ≃+
      hatFloerHomology (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        (fun _ : Fin 1 => D.basepoint) J) :=
  have : Finite ↥(torus.model (SymmetricProductSpace.mk :
      (Fin (D.genus + 1 - 1) → D.Surface) → D.SymProduct) (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) := finite_generator D
  FlavourSanity.nonempty_hat_addEquiv _ _ _ _ J

/-- The hat homology of a diagram is finite. -/
theorem finite_hatFloerHomology :
    Finite (hatFloerHomology (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      (fun _ : Fin 1 => D.basepoint) J) := by
  have : Finite ↥(torus.model (SymmetricProductSpace.mk :
      (Fin (D.genus + 1 - 1) → D.Surface) → D.SymProduct) (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) := finite_generator D
  have : Finite (↥(torus.model (SymmetricProductSpace.mk :
      (Fin (D.genus + 1 - 1) → D.Surface) → D.SymProduct) (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) →₀ ZMod 2) :=
    Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
  rw [hatFloerHomology, HatComplexSanity.hatFloerHomology_eq_differentialHomology]
  exact Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)

/-- A total hat group is finite, of whichever manifold. -/
theorem finite_of_isTotalHatHomology {V : ModuleCat (ZMod 2)} (h : IsTotalHatHomology o V) :
    Finite V := by
  obtain ⟨D, J, -, ⟨e⟩⟩ := exists_of_isTotalHatHomology h
  have := finite_hatFloerHomology D J
  exact Finite.of_equiv _ e.toEquiv

/-- A vector space of infinite dimension is the total hat group of no manifold. -/
theorem not_isTotalHatHomology_finsupp (o : Manifold.Orientation (𝓡 3) M) :
    ¬ IsTotalHatHomology o (ModuleCat.of (ZMod 2) (ℕ →₀ ZMod 2)) := fun h =>
  have : Finite (ℕ →₀ ZMod 2) := finite_of_isTotalHatHomology h
  not_finite (ℕ →₀ ZMod 2)

/-- Every element of a total plus group is killed by a power of `U`. -/
theorem exists_pow_smul_eq_zero_of_isTotalPlusHomology {V : ModuleCat (ZMod 2)[X]}
    (h : IsTotalPlusHomology o V) (v : V) :
    ∃ n : ℕ, (Polynomial.X : (ZMod 2)[X]) ^ n • v = 0 := by
  obtain ⟨D, -, hP⟩ := h
  obtain ⟨J, -, ⟨e⟩⟩ := exists_of_holdsForGenericPath D hP
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (Polynomial.X : (ZMod 2)[X]) ^ n • e.symm v = 0 :=
    exists_pow_smul_eq_zero (bddBelow_Ici : BddBelow Flavour.plus.levels) _
  exact ⟨n, e.symm.injective (by rw [map_smul, hn, map_zero])⟩

/-- The free module `F₂[U]`, the group `HF⁻` of the 3-sphere, is the total plus group of no
manifold. -/
theorem not_isTotalPlusHomology_polynomial (o : Manifold.Orientation (𝓡 3) M) :
    ¬ IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X] (ZMod 2)[X]) := fun h => by
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_isTotalPlusHomology h (1 : (ZMod 2)[X])
  simp at hn

/-- When the differential of `CF⁺` of a diagram squares to zero, hat, `+` and `U` form an exact
triangle, linear over `F₂[U]`, on the generators of any set. -/
theorem homology_exact_hat_plus (G : Set D.Generator)
    (hsq : FlavourSanity.SquaresToZero (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J G
      .plus) :
    ∃ (i : D.homology J .hat G →ₗ[(ZMod 2)[X]] D.homology J .plus G)
      (k : D.homology J .plus G →ₗ[(ZMod 2)[X]] D.homology J .hat G),
      Function.Exact i (fun v => (Polynomial.X : (ZMod 2)[X]) • v) ∧
        Function.Exact (fun v => (Polynomial.X : (ZMod 2)[X]) • v) k ∧ Function.Exact k i :=
  have := finite_generator D
  FlavourSanity.floerHomology_exact_hat_plus _ _ _ _ G hsq

/-- When the differential of `CF^∞` of a diagram is a finite sum with square zero, `HF⁻`, `HF^∞` and
`HF⁺` form an exact triangle, linear over `F₂[U]`, on the generators of any set. -/
theorem homology_exact_minus_infinity_plus (G : Set D.Generator)
    (hf : ∀ x y : G, {n | FlavourSanity.counts (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      D.basepoint J G x y n ≠ 0}.Finite)
    (hsq : FlavourSanity.SquaresToZero (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J G
      .infinity) :
    ∃ (i : D.homology J .minus G →ₗ[(ZMod 2)[X]] D.homology J .infinity G)
      (p : D.homology J .infinity G →ₗ[(ZMod 2)[X]] D.homology J .plus G)
      (k : D.homology J .plus G →ₗ[(ZMod 2)[X]] D.homology J .minus G),
      Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i := by
  have := finite_generator D
  obtain ⟨i, p, k, -, h₁, h₂, h₃, -⟩ := FlavourSanity.floerHomology_kernel_and_image_of_pow
    (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J G hf hsq
  exact ⟨i, p, k, h₁, h₂, h₃⟩

/-- If an admissible diagram computes `V` as total plus group and `W` as total hat group with
differentials of square zero, then `W`, `V` and `U` form an exact triangle, and `V` vanishes
exactly when `W` does. -/
theorem exact_of_computed {V : ModuleCat (ZMod 2)[X]} {W : ModuleCat (ZMod 2)}
    (h : D.HoldsForGenericPath fun J =>
      FlavourSanity.SquaresToZero (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J
          Set.univ .plus ∧
        Nonempty (D.homology J .plus Set.univ ≃ₗ[(ZMod 2)[X]] V) ∧
        Nonempty (hatFloerHomology (Set.range ∘ D.lower) (Set.range ∘ D.upper)
          (fun _ : Fin 1 => D.basepoint) J ≃ₗ[ZMod 2] W)) :
    (∃ (i : W →+ V) (k : V →+ W), Function.Exact i (fun v => (Polynomial.X : (ZMod 2)[X]) • v) ∧
      Function.Exact (fun v => (Polynomial.X : (ZMod 2)[X]) • v) k ∧ Function.Exact k i) ∧
    (Subsingleton V ↔ Subsingleton W) := by
  obtain ⟨J, -, hsq, ⟨e⟩, ⟨f⟩⟩ := exists_of_holdsForGenericPath D h
  obtain ⟨i, k, h₁, h₂, h₃⟩ := homology_exact_hat_plus D J Set.univ hsq
  obtain ⟨g⟩ := nonempty_homology_hat_addEquiv D J
  let φ := g.trans f.toAddEquiv
  have hX : ∀ v, (Polynomial.X : (ZMod 2)[X]) • v = e ((Polynomial.X : (ZMod 2)[X]) • e.symm v) :=
    fun v => by rw [map_smul, e.apply_symm_apply]
  refine ⟨⟨e.toAddEquiv.toAddMonoidHom.comp (i.toAddMonoidHom.comp φ.symm.toAddMonoidHom),
    φ.toAddMonoidHom.comp (k.toAddMonoidHom.comp e.symm.toAddEquiv.toAddMonoidHom),
    fun v => ?_, fun w => ?_, fun w => ?_⟩, ?_⟩
  · change (Polynomial.X : (ZMod 2)[X]) • v = 0 ↔ ∃ w, e (i (φ.symm w)) = v
    rw [hX, e.map_eq_zero_iff, h₁]
    exact ⟨fun ⟨a, ha⟩ => ⟨φ a, by rw [φ.symm_apply_apply, ha, e.apply_symm_apply]⟩,
      fun ⟨w, hw⟩ => ⟨φ.symm w, by rw [← hw, e.symm_apply_apply]⟩⟩
  · change φ (k (e.symm w)) = 0 ↔ ∃ v, (Polynomial.X : (ZMod 2)[X]) • v = w
    rw [φ.map_eq_zero_iff, h₂]
    exact ⟨fun ⟨a, ha⟩ => ⟨e a, e.symm.injective (by rw [map_smul, e.symm_apply_apply]; exact ha)⟩,
      fun ⟨v, hv⟩ => ⟨e.symm v, by rw [← hv, map_smul]⟩⟩
  · change e (i (φ.symm w)) = 0 ↔ ∃ v, φ (k (e.symm v)) = w
    rw [e.map_eq_zero_iff, h₃]
    exact ⟨fun ⟨a, ha⟩ => ⟨e a, by rw [e.symm_apply_apply, ha, φ.apply_symm_apply]⟩,
      fun ⟨v, hv⟩ => ⟨e.symm v, by rw [← hv, φ.symm_apply_apply]⟩⟩
  · have := finite_generator D
    rw [← e.toEquiv.subsingleton_congr, ← φ.toEquiv.subsingleton_congr]
    exact FlavourSanity.subsingleton_floerHomology_plus_iff _ _ _ _ _ hsq

end TotalGroups

/-! ### The 3-sphere -/

/-- The hat homology of the standard diagram is the field with two elements, for every path. -/
theorem nonempty_hatFloerHomology_cliffordDiagram
    {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hι : IsCliffordEmbedding ι)
    (J : (cliffordDiagram hι).StructurePath) :
    Nonempty (hatFloerHomology (Set.range ∘ (cliffordDiagram hι).lower)
      (Set.range ∘ (cliffordDiagram hι).upper) (fun _ : Fin 1 => (cliffordDiagram hι).basepoint) J
        ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨e⟩ := HatComplexSanity.hatFloerHomology_of_forall_not_hasClassMaslovIndex
    (SymmetricProductSpace.mk : (Fin ((cliffordDiagram hι).genus + 1 - 1) →
      (cliffordDiagram hι).Surface) → (cliffordDiagram hι).SymProduct)
    (Set.range ∘ (cliffordDiagram hι).lower) (Set.range ∘ (cliffordDiagram hι).upper)
    (fun _ : Fin 1 => (cliffordDiagram hι).basepoint) J
    (not_hasClassMaslovIndex_one hι)
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  have : Subsingleton ↥(torus.model (SymmetricProductSpace.mk :
      (Fin ((cliffordDiagram hι).genus + 1 - 1) → (cliffordDiagram hι).Surface) →
        (cliffordDiagram hι).SymProduct) (Set.range ∘ (cliffordDiagram hι).lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).upper)) :=
    ⟨fun x y => (hU.uniq x).trans (hU.uniq y).symm⟩
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) hU.default)⟩

/-- The total hat group of the 3-sphere is the field with two elements. -/
theorem isTotalHatHomology_sphere :
    IsTotalHatHomology (Manifold.sphereOrientation 3) (ModuleCat.of (ZMod 2) (ZMod 2)) := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  exact ⟨cliffordDiagram hι, isAdmissible_cliffordDiagram hι,
    holdsForGenericPath_of_forall _ fun J _ => nonempty_hatFloerHomology_cliffordDiagram hι J⟩

/-- For the 3-sphere the hat group that counts holomorphic disks and the one that counts bigons and
squares in a nice diagram, `HeegaardFloer.IsHatHomology`, are the same. -/
theorem isTotalHatHomology_and_isHatHomology_sphere :
    IsTotalHatHomology (Manifold.sphereOrientation 3) (ModuleCat.of (ZMod 2) (ZMod 2)) ∧
      IsHatHomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (ModuleCat.of (ZMod 2) (ZMod 2)) :=
  ⟨isTotalHatHomology_sphere, isHatHomology_sphere⟩

/-- On the 3-sphere one diagram computes both total groups with differentials of square zero, so
the field with two elements, the total plus group and `U` form an exact triangle. -/
theorem exact_sphere :
    ∃ V : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology (Manifold.sphereOrientation 3) V ∧
      ¬ Subsingleton V ∧ ∃ (i : ZMod 2 →+ V) (k : V →+ ZMod 2),
        Function.Exact i (fun v => (Polynomial.X : (ZMod 2)[X]) • v) ∧
          Function.Exact (fun v : V => (Polynomial.X : (ZMod 2)[X]) • v) k ∧
            Function.Exact k i := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  let D := cliffordDiagram hι
  let V := levelHomology (fun (_ _ : ↥(Set.univ : Set D.Generator)) (_ : ℤ) => (0 : ZMod 2))
    Flavour.plus.levels
  have hV : ∀ J : D.StructurePath, Nonempty (D.homology J .plus Set.univ ≃ₗ[(ZMod 2)[X]] V) :=
    fun J => by
      rw [homology_cliffordDiagram]
      exact ⟨LinearEquiv.refl _ _⟩
  have hc : ∀ J : D.StructurePath, FlavourSanity.SquaresToZero (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint J Set.univ .plus := fun J => by
    refine Finsupp.lhom_ext fun p r => ?_
    simp [levelDifferential, FlavourSanity.counts, levelCount_eq_zero hι, D]
  obtain ⟨h, hiff⟩ := exact_of_computed D (V := V) (W := ModuleCat.of (ZMod 2) (ZMod 2))
    (holdsForGenericPath_of_forall _ fun J _ =>
      ⟨hc J, hV J, nonempty_hatFloerHomology_cliffordDiagram hι J⟩)
  exact ⟨V, ⟨D, isAdmissible_cliffordDiagram hι,
    holdsForGenericPath_of_forall _ fun J _ => hV J⟩,
    fun hs => not_subsingleton (ZMod 2) (hiff.1 hs), h⟩

/-- The total plus group of the 3-sphere: `U` is onto, every element is killed by a power of
`U`, and there is a non-zero element killed by `U`. -/
theorem isTotalPlusHomology_sphere :
    ∃ V : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology (Manifold.sphereOrientation 3) V ∧
      (∀ v : V, ∃ w : V, (Polynomial.X : (ZMod 2)[X]) • w = v) ∧
      (∀ v : V, ∃ n : ℕ, (Polynomial.X : (ZMod 2)[X]) ^ n • v = 0) ∧
      ∃ v : V, v ≠ 0 ∧ (Polynomial.X : (ZMod 2)[X]) • v = 0 := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  let G := ↥(Set.univ : Set (cliffordDiagram hι).Generator)
  let L := Flavour.plus.levels
  let δ := levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) L
  have hδ : δ = 0 := FlavourSanity.levelDifferential_zero
  have h : lowerLevel (ZMod 2) G L * δ = δ * lowerLevel (ZMod 2) G L := by
    rw [hδ, mul_zero, zero_mul]
  have hc : ∀ w, δ w = 0 := fun w => by rw [hδ]; rfl
  refine ⟨levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) L,
    ⟨cliffordDiagram hι, isAdmissible_cliffordDiagram hι,
      holdsForGenericPath_of_forall _ fun J _ => ?_⟩, fun v => ?_, fun v => ?_, ?_⟩
  · rw [homology_cliffordDiagram]
    exact ⟨LinearEquiv.refl _ _⟩
  · obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective a
    let up : G × L → G × L := fun p => (p.1, ⟨(p.2 : ℤ) + 1,
      show (0 : ℤ) ≤ p.2 + 1 by have : (0 : ℤ) ≤ p.2 := p.2.2; omega⟩)
    refine ⟨FlavourSanity.cls h (Finsupp.mapDomain up w) (hc _),
      (FlavourSanity.X_smul_cls h _ (hc _) (hc _)).trans ?_⟩
    suffices hw : lowerLevel (ZMod 2) G L (Finsupp.mapDomain up w) = w from
      congrArg Submodule.Quotient.mk
        (Subtype.ext (congrArg (fun u => Module.AEval'.of (lowerLevel (ZMod 2) G L) u) hw))
    clear ha
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, ha, hb]
    | single p r =>
      rw [Finsupp.mapDomain_single, show Finsupp.single (up p) r = r • Finsupp.single (up p) 1 by
        simp, map_smul, FlavourSanity.lowerLevel_single (up p).1 (up p).2 p.2 (by simp [up])]
      simp [up]
  · obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective a
    have key : ∀ (n : ℕ) (p : G × L), (p.2 : ℤ) < n →
        (lowerLevel (ZMod 2) G L ^ n) (Finsupp.single p 1) = 0 := by
      intro n
      induction n with
      | zero => exact fun p hp => absurd p.2.2 (not_le.2 hp)
      | succ n ih =>
        rintro ⟨x, i⟩ hi
        rw [pow_succ, Module.End.mul_apply]
        by_cases hm : (i : ℤ) - 1 ∈ L
        · rw [FlavourSanity.lowerLevel_single x i ⟨_, hm⟩ rfl]
          exact ih _ (by simp only at hi ⊢; omega)
        · rw [FlavourSanity.lowerLevel_single_eq_zero x i hm, map_zero]
    refine ⟨w.support.sup fun p => (p.2 : ℤ).toNat + 1, ?_⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have hw : (lowerLevel (ZMod 2) G L ^ (w.support.sup fun p => (p.2 : ℤ).toNat + 1)) w = 0 := by
      rw [congrArg (lowerLevel (ZMod 2) G L ^ (w.support.sup fun p => (p.2 : ℤ).toNat + 1))
        (Finsupp.sum_single w).symm, Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [show Finsupp.single p (w p) = w p • Finsupp.single p (1 : ZMod 2) by simp, map_smul,
        key _ p ?_, smul_zero]
      have := Finset.le_sup (f := fun p => (p.2 : ℤ).toNat + 1) hp
      omega
    have : (Polynomial.X ^ (w.support.sup fun p => (p.2 : ℤ).toNat + 1) : (ZMod 2)[X]) •
        Module.AEval'.of (lowerLevel (ZMod 2) G L) w = 0 := by
      apply (Module.AEval'.of (lowerLevel (ZMod 2) G L)).symm.injective
      rw [FlavourSanity.of_symm_smul, map_pow, Polynomial.aeval_X, hw, map_zero]
    have h0 : (fun x => (Polynomial.X ^ (w.support.sup fun p => (p.2 : ℤ).toNat + 1) :
        (ZMod 2)[X]) • x) (⟨Module.AEval'.of (lowerLevel (ZMod 2) G L) w, ha⟩ :
          ↥(stableCycles (lowerLevel (ZMod 2) G L)
            (levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) L))) = 0 :=
      Subtype.ext this
    rw [h0]
    exact zero_mem _
  · obtain ⟨hU⟩ := nonempty_unique_generator hι
    obtain ⟨_, v, hv, hXv, _⟩ := FlavourSanity.plus_zero_differential (R := ZMod 2)
      (⟨hU.default, trivial⟩ : G)
    exact ⟨v, hv, hXv⟩

/-- The total plus group of the 3-sphere is the tower `T⁺ = F₂[U, U⁻¹] / U F₂[U]`: additively
free over `F₂` on the levels `i ≥ 0`, `U` carrying the level `i + 1` to the level `i` and killing
the level `0`.  In particular the kernel of `U` is one-dimensional: it has two elements. -/
theorem isTotalPlusHomology_sphere_tower :
    ∃ V : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology (Manifold.sphereOrientation 3) V ∧
      (∃ Φ : V ≃+ (Flavour.plus.levels →₀ ZMod 2), ∀ (v : V) (i : Flavour.plus.levels),
        Φ ((Polynomial.X : (ZMod 2)[X]) • v) i =
          Φ v ⟨(i : ℤ) + 1, show (0 : ℤ) ≤ i + 1 by have : (0 : ℤ) ≤ i := i.2; omega⟩) ∧
      Nat.card {v : V // (Polynomial.X : (ZMod 2)[X]) • v = 0} = 2 := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  obtain ⟨hG⟩ := nonempty_unique_generator hι
  let G := ↥(Set.univ : Set (cliffordDiagram hι).Generator)
  have : Unique G :=
    { default := ⟨hG.default, trivial⟩, uniq := fun x => Subtype.ext (hG.uniq x.1) }
  obtain ⟨Φ, -, hX⟩ := FlavourValues.exists_addEquiv (G := G) (L := Flavour.plus.levels)
    (c := fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) fun _ _ _ => rfl
  have hΦ := fun v (i : Flavour.plus.levels) => (hX v i).1
    (show (0 : ℤ) ≤ i + 1 by have : (0 : ℤ) ≤ i := i.2; omega)
  refine ⟨levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) Flavour.plus.levels,
    ⟨cliffordDiagram hι, isAdmissible_cliffordDiagram hι,
      holdsForGenericPath_of_forall _ fun J _ => ?_⟩, ⟨Φ, hΦ⟩, ?_⟩
  · rw [homology_cliffordDiagram]
    exact ⟨LinearEquiv.refl _ _⟩
  let zero : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩
  let f : {v : levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2)) Flavour.plus.levels //
      (Polynomial.X : (ZMod 2)[X]) • v = 0} → ZMod 2 := fun v => Φ v.1 zero
  have hf : Function.Bijective f := by
    refine ⟨fun v w h => Subtype.ext (Φ.injective (Finsupp.ext fun ⟨i, hi⟩ => ?_)), fun r =>
      ⟨⟨Φ.symm (Finsupp.single zero r), Φ.injective ((map_zero Φ).symm ▸ Finsupp.ext fun i =>
        (hΦ _ i).trans ?_)⟩, ?_⟩⟩
    · have hi' : (0 : ℤ) ≤ i := hi
      by_cases h0 : i = 0
      · subst h0; exact h
      · have hpred : i - 1 ∈ Flavour.plus.levels := show (0 : ℤ) ≤ i - 1 by omega
        have key : ∀ u : {v : levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : ZMod 2))
            Flavour.plus.levels // (Polynomial.X : (ZMod 2)[X]) • v = 0}, Φ u.1 ⟨i, hi⟩ = 0 := by
          intro u
          have := hΦ u.1 ⟨i - 1, hpred⟩
          rw [u.2, map_zero, Finsupp.zero_apply] at this
          exact (congrArg (Φ u.1) (Subtype.ext (by simp))).trans this.symm
        rw [key v, key w]
    · have : (0 : ℤ) ≤ i := i.2
      rw [AddEquiv.apply_symm_apply, Finsupp.single_eq_of_ne, Finsupp.zero_apply]
      simp only [ne_eq, zero, Subtype.ext_iff]
      omega
    · simp [f]
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_zmod]

/-! ### The group of one `Spin^c` structure -/

/-- Value: the group `HF(α, β, s)` of the source, the homology on the generators `x` with
`s_z(x) = s`.  For the diagram of genus zero of the 3-sphere and the class `s` of a constant field
of the quaternion frame there is one such generator, so `ĤF` is the field with two elements, with
`U = 0`, and `HF⁻` is free of rank one over `F₂[U]`. -/
theorem homology_spinGenerators_genusZero :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3))
      (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      D.genus = 0 ∧ (D.spinGenerators s).Nonempty ∧ ∀ J,
        Nonempty (D.homology J .hat (D.spinGenerators s) ≃+ ZMod 2) ∧
        (∀ v : D.homology J .hat (D.spinGenerators s), (Polynomial.X : (ZMod 2)[X]) • v = 0) ∧
        Nonempty (D.homology J .minus (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]] (ZMod 2)[X]) := by
  let s := Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single
  let D := SphereDiagram.analyticDiagram
  have he : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 1 ↔ x ∈ Manifold3.UnknotDiagram.lower) ∧
        ((x : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0 ↔ x ∈ Manifold3.UnknotDiagram.upper) := fun x => by
    simp [Manifold3.UnknotDiagram.lower, Manifold3.UnknotDiagram.upper,
      EuclideanSpace.inner_single_right]
  have hsub := SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  let x₀ : D.Generator := ⟨SymmetricProductSpace.mk fun k => k.elim0,
    ⟨fun k => k.elim0, fun k => k.elim0, hsub.elim _ _⟩,
    ⟨fun k => k.elim0, fun k => k.elim0, hsub.elim _ _⟩⟩
  have hs : D.spinGenerators s = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ⟨fun k => k.elim0, hsub.elim _ _, ?_⟩
    have hb : SpinClassSanity.basepoint = SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ) := by
      rw [SphereDiagram.embed_zero]
      refine Subtype.ext ?_
      rw [SphereDiagram.coe_wPt]
      ext i
      fin_cases i <;> simp [SpinClassSanity.basepoint, SpinClassSanity.pole]
    have h := SpinClassSanity.sphere_isGeneratorSpinClass
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (D.inclusion ∘ fun k : Fin 0 => k.elim0)
      (c := fun _ => EuclideanSpace.single 0 (1 : ℝ)) continuous_const (fun _ => by simp)
      Manifold3.isRelativeVectorField_quatFrame_single
    rw [show SpinClassSanity.upperHemisphere = Manifold3.UnknotDiagram.lower from
        Set.ext fun x => (he x).1,
      show SpinClassSanity.lowerHemisphere = Manifold3.UnknotDiagram.upper from
        Set.ext fun x => (he x).2, hb] at h
    exact h
  refine ⟨D, s, rfl, hs ▸ ⟨x₀, trivial⟩, fun J => ?_⟩
  rw [hs]
  let _ : Unique ↥(Set.univ : Set D.Generator) :=
    { default := ⟨x₀, trivial⟩, uniq := fun x => Subtype.ext (Subtype.ext (hsub.elim _ _)) }
  have hc : ∀ (x y : (Set.univ : Set D.Generator)) (n : ℤ), levelCount SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
      (y.1 : D.SymProduct) n = 0 := by
    intro x y n
    unfold levelCount
    split_ifs
    · rfl
    · have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
          [Nonempty S] (a b : Fin 0 → Set S) (u v : SymmetricProductSpace S 0)
          (φ : WhitneyClass (torus a) (torus b) u v),
          ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 :=
        fun S _ _ _ _ a b u v φ h => by
          have := SphereDiagram.subsingleton_symmetricProduct S
          exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
      exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
        key D.Surface _ _ _ _ φ h.1
  obtain ⟨Φ, -, hX⟩ := FlavourValues.exists_addEquiv
    (G := ↥(Set.univ : Set D.Generator)) (L := Flavour.hat.levels) hc
  let _ : Unique Flavour.hat.levels :=
    { default := ⟨0, rfl⟩, uniq := fun i => Subtype.ext i.2 }
  refine ⟨⟨Φ.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default).toAddEquiv⟩,
    fun v => Φ.injective ((map_zero Φ).symm ▸ Finsupp.ext fun i => (hX v i).2 ?_),
    FlavourValues.exists_linearEquiv_minus (G := ↥(Set.univ : Set D.Generator)) hc⟩
  have hi : (i : ℤ) = 0 := i.2
  intro h
  have h' : (i : ℤ) + 1 = 0 := h
  omega

/-! ### Discs on a diagram of the product of a sphere and a circle -/

section SphereCircle

open FloerAnalysis FloerTheory.BoundaryGenerators FloerTheory.HatBoundary

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- When a diagram with two generators counts no disc off the basepoint, `ĤF` has four elements. -/
theorem card_homology_hat_eq_four {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (J : D.StructurePath)
    (hG : Nat.card D.Generator = 2)
    (h : hatFloerDifferential SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      (fun _ : Fin 1 => D.basepoint) (fun _ => D.basepoint) J = 0) :
    Nat.card (D.homology J .hat Set.univ) = 4 := by
  obtain ⟨e⟩ := nonempty_homology_hat_addEquiv D J
  obtain ⟨f⟩ := HatComplexSanity.hatFloerHomology_of_differential_eq_zero _ _ _ _ _ h
  have := finite_generator D
  have := Fintype.ofFinite D.Generator
  refine (Nat.card_congr ((e.toEquiv.trans f.toEquiv).trans
    (Finsupp.equivFunOnFinite (α := D.Generator) (M := ZMod 2)))).trans ?_
  rw [Nat.card_fun, hG, Nat.card_zmod]
  norm_num

/-- A differential that carries one of two generators to the other has no homology. -/
theorem subsingleton_differentialHomology_pair {G : Type*} {x y : G} (hne : x ≠ y)
    (hall : ∀ u, u = x ∨ u = y) {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    (hx : δ (Finsupp.single x 1) = Finsupp.single y 1) (hy : δ (Finsupp.single y 1) = 0) :
    Subsingleton (differentialHomology δ) := by
  refine (HatComplexSanity.subsingleton_differentialHomology_iff δ).2 fun v hv => ?_
  have hv' : v = v x • Finsupp.single x 1 + v y • Finsupp.single y 1 := by
    ext u
    rcases hall u with rfl | rfl <;> simp [hne, hne.symm]
  have h0 : v x = 0 := by
    have h := LinearMap.mem_ker.1 hv
    rw [hv', map_add, map_smul, map_smul, hx, hy, smul_zero, add_zero] at h
    simpa using DFunLike.congr_fun h y
  refine ⟨v y • Finsupp.single x 1, ?_⟩
  rw [map_smul, hx]
  conv_rhs => rw [hv', h0, zero_smul, zero_add]

variable {a b : Fin 1 → Set AngleTorus}

/-- The diagram of `S² × S¹` has two generators. -/
theorem card_generator_sphereCircle (ha : a = range ∘ TorusSlopes.flat)
    (hb : b = range ∘ SineBigon.wave 1) : Nat.card ↥(torus a ∩ torus b) = 2 := by
  obtain ⟨x, y, hne, hall, -⟩ := hatFloerDifferential_lowerPoint ha hb
  exact Nat.card_eq_two_iff.2 ⟨x, y, hne, eq_univ_of_forall hall⟩

/-- Value: the admissible diagram of `S² × S¹` with two generators.  The two discs from one to the
other cancel modulo two, so `ĤF` has four elements. -/
theorem exists_isAdmissible_card_homology :
    ∃ D : AnalyticDiagram SphereCircleModel.orientation, D.IsAdmissible ∧
      Nat.card (D.homology (complexStructurePath D.SymProduct) .hat univ) = 4 := by
  refine ⟨SphereCircleFinger.diagram inclusion_outerPoint_mem, isAdmissible_diagram,
    card_homology_hat_eq_four _ _
      (card_generator_sphereCircle range_comp_lowerCurve range_comp_upperCurve) ?_⟩
  exact Finsupp.lhom_ext' fun x => LinearMap.ext_ring
    (hatFloerDifferential_outerPoint range_comp_lowerCurve range_comp_upperCurve x)

/-- With the basepoint in one of the two discs the hat homology for the complex structure vanishes,
and for the family zero, which is no path of almost complex structures, nothing is counted. -/
theorem hatFloer_bigon (ha : a = range ∘ TorusSlopes.flat) (hb : b = range ∘ SineBigon.wave 1) :
    Subsingleton (hatFloerHomology a b (fun _ : Fin 1 => SineBigon.lowerPoint)
      (complexStructurePath (SymmetricProductSpace AngleTorus 1))) ∧
    hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => SineBigon.lowerPoint)
      (fun _ => SineBigon.lowerPoint) (fun _ (x : SymmetricProductSpace AngleTorus 1) =>
        (0 : TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)) = 0 := by
  obtain ⟨x, y, hne, hall, hx, hy⟩ := hatFloerDifferential_lowerPoint ha hb
  have hG : Finite ↥(torus a ∩ torus b) :=
    Nat.finite_of_card_ne_zero (by rw [card_generator_sphereCircle ha hb]; decide)
  constructor
  · refine (congrArg (fun V : ModuleCat (ZMod 2) => Subsingleton V)
      (HatComplexSanity.hatFloerHomology_eq_differentialHomology SymmetricProductSpace.mk a b _
        _)).mpr (subsingleton_differentialHomology_pair hne hall hx hy)
  · have hJ : ¬ IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ (x : SymmetricProductSpace AngleTorus 1) =>
        (0 : TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)) := fun h => by
      have h1 : (0 : ℂ) = -1 := congrFun (h.1 0 ⟨le_rfl, zero_le_one⟩ x.1 (1 : Fin 1 → ℂ)) 0
      norm_num at h1
    refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
    refine (levelCount_zero_eq _ _ _ _ u v).symm.trans ?_
    exact FlavourSanity.levelCount_eq_zero_of_not_path _ _ _ _ _ hJ _ _ _

/-- The path enters the homology.  On the diagram of `S² × S¹` with the basepoint in one of the two
discs the other one makes `ĤF` vanish for the complex structure; for a family that is no path of
almost complex structures no disc is counted, and there are four elements. -/
theorem exists_homology_path_ne :
    ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (J : D.StructurePath),
      Subsingleton (D.homology (complexStructurePath D.SymProduct) .hat univ) ∧
        Nat.card (D.homology J .hat univ) = 4 := by
  let D := SphereCircleFinger.diagram SphereCircleFinger.inclusion_bigonBasepoint_mem
  have : Finite D.Generator := finite_generator D
  have h := hatFloer_bigon range_comp_lowerCurve range_comp_upperCurve
  rw [← bigonBasepoint_eq_lowerPoint] at h
  exact ⟨D, _, (subsingleton_homology_hat_iff D _).2 h.1, card_homology_hat_eq_four D _
    (card_generator_sphereCircle range_comp_lowerCurve range_comp_upperCurve) h.2⟩

end SphereCircle

/-! ### A fixed path is not generic -/

section FixedPath

open TorusShear

/-- The classes of the points of the torus whose first angle has negative cosine and both of
whose angles have sine more than one half. -/
def obtuseNeighbourhood : Set (SymmetricProductSpace AngleTorus 1) :=
  (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) ''
    {p | (((p 0).1 : ℂ).re < 0 ∧ 1 / 2 < ((p 0).1 : ℂ).im) ∧ 1 / 2 < ((p 0).2 : ℂ).im}

/-- The point with both angles two thirds of `π`. -/
noncomputable def obtusePoint : AngleTorus :=
  AngleTorus.mk (Circle.exp (2 * π / 3)) (Circle.exp (2 * π / 3))

/-- The cosine of two thirds of `π` is negative and its sine is more than one half. -/
theorem re_neg_and_half_lt_im :
    ((Circle.exp (2 * π / 3) : Circle) : ℂ).re < 0 ∧
      1 / 2 < ((Circle.exp (2 * π / 3) : Circle) : ℂ).im := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, h,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have : (1 : ℝ) < √3 := Real.lt_sqrt (by norm_num) |>.2 (by norm_num)
  constructor <;> linarith

/-- The point with both angles two thirds of `π` is off the curves of the standard diagram. -/
theorem obtusePoint_notMem :
    obtusePoint ∉ ⋃ k,
      TorusModel.meridian (Circle.exp π) k ∪ TorusModel.longitude (Circle.exp π) k := by
  intro h
  obtain ⟨k, h | h⟩ := Set.mem_iUnion.1 h <;>
    · have h' : ((Circle.exp (2 * π / 3) : Circle) : ℂ).im = ((Circle.exp π : Circle) : ℂ).im :=
        congrArg (fun u : Circle => (u : ℂ).im) h
      rw [Circle.coe_exp π, Complex.exp_ofReal_mul_I_im, Real.sin_pi] at h'
      linarith [re_neg_and_half_lt_im.2]

/-- The point and its neighbourhood, with the flat metric, are data for nearly symmetric
structures of the standard curves, the closure of the neighbourhood off the tori. -/
theorem data_obtuse :
    (∃ J, IsNearlySymmetric (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle)
      {obtusePoint} obtuseNeighbourhood AngleTorus.flatMetric J) ∧
    MeetsEveryRegion (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) {obtusePoint} ∧
    Disjoint (closure obtuseNeighbourhood)
      (torus (Set.range ∘ lowerCircle) ∪ torus (Set.range ∘ upperCircle)) := by
  have h₁ : Continuous fun p : Fin 1 → AngleTorus => ((p 0).1 : ℂ) :=
    continuous_subtype_val.comp (AngleTorus.continuous_fst.comp (continuous_apply 0))
  have h₂ : Continuous fun p : Fin 1 → AngleTorus => ((p 0).2 : ℂ) :=
    continuous_subtype_val.comp (AngleTorus.continuous_snd.comp (continuous_apply 0))
  refine FloerAnalysis.TorusData.data_of_subset
    (P := {p | (((p 0).1 : ℂ).re ≤ 0 ∧ 1 / 2 ≤ ((p 0).1 : ℂ).im) ∧ 1 / 2 ≤ ((p 0).2 : ℂ).im})
    (((isOpen_lt (Complex.continuous_re.comp h₁) continuous_const).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp h₁))).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp h₂)))
    (((isClosed_le (Complex.continuous_re.comp h₁) continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_im.comp h₁))).inter
      (isClosed_le continuous_const (Complex.continuous_im.comp h₂)))
    (fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.le⟩)
    ⟨re_neg_and_half_lt_im, re_neg_and_half_lt_im.2⟩ (fun p hp h => ?_) fun p hp h => ?_
  · have := hp.1.2
    rw [h, FloerAnalysis.TorusData.coe_exp_pi] at this
    norm_num at this
  · have := hp.2
    rw [h, FloerAnalysis.TorusData.coe_exp_pi] at this
    norm_num at this

variable {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Example: the standard diagram of the 3-sphere with basepoint and marked point at two thirds
of `π`, near which the weight of the shears is zero. -/
noncomputable def obtuseDiagram (hι : IsCliffordEmbedding ι) :
    AnalyticDiagram (Manifold.sphereOrientation 3) :=
  { cliffordDiagram hι with
    basepoint := obtusePoint
    isDiagram := FloerAnalysis.isComplexHeegaardDiagram_basepoint (cliffordDiagram hι).isDiagram
      fun i => by
        constructor
        · intro h
          refine obtusePoint_notMem (Set.mem_iUnion_of_mem i (Or.inl ?_))
          rw [← range_lowerCircle]
          exact h
        · intro h
          refine obtusePoint_notMem (Set.mem_iUnion_of_mem i (Or.inr ?_))
          rw [← range_upperCircle]
          exact h
    marked := {obtusePoint}
    nearDiagonal := obtuseNeighbourhood
    exists_isNearlySymmetric := data_obtuse.1
    meetsEveryRegion := data_obtuse.2.1
    basepoint_mem_marked := rfl
    disjoint_closure := data_obtuse.2.2 }

/-- The shears vanish near the marked point. -/
theorem shearGenerator_eq_zero_obtuse {x : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ obtuseNeighbourhood) (v : Fin 1 → ℂ) : shearGenerator x v = 0 := by
  obtain ⟨p, ⟨⟨h1, -⟩, -⟩, rfl⟩ := hx
  have hp : realMk.symm (SymmetricProductSpace.mk p) = p := realMk.symm_apply_apply p
  have hν : torusNil (realMk.symm (SymmetricProductSpace.mk p)) = 0 := by
    rw [hp, torusNil, weight, Real.smoothTransition.zero_of_nonpos h1.le]
    exact zero_smul ℝ nilMap
  show dMk _ (torusNil _ _) = _
  rw [hν]
  exact map_zero _

/-- A property is not generic because some path has it: on a diagram of the 3-sphere the complex
structure is a nearly symmetric path, and to be this fixed path for `0 ≤ s ≤ 1` does not hold
for a generic path, while not to be it does. -/
theorem exists_not_holdsForGenericPath_eq :
    ∃ D : AnalyticDiagram (Manifold.sphereOrientation 3),
      (∃ J, IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, J s = complexStructure D.SymProduct) ∧
      ¬ D.HoldsForGenericPath (fun J =>
        ∀ s ∈ Set.Icc (0 : ℝ) 1, J s = complexStructure D.SymProduct) ∧
      D.HoldsForGenericPath fun J =>
        ¬ ∀ s ∈ Set.Icc (0 : ℝ) 1, J s = complexStructure D.SymProduct := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  let D := obtuseDiagram hι
  let X := SymmetricProductSpace AngleTorus 1
  let c : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) X := complexStructurePath X
  let seq : ℕ → EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) X :=
    fun n => shearedPath (fun _ => 1 / ((n : ℝ) + 1)) c
  let S : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) X) :=
    {F | IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
      D.metric F}
  have hc : IsNearlySymmetricPathFor SymmetricProductSpace.mk obtuseNeighbourhood
      AngleTorus.flatMetric c :=
    GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath D.exists_isNearlySymmetric
  have hseq : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk obtuseNeighbourhood
      AngleTorus.flatMetric (seq n) := fun n =>
    isNearlySymmetricPathFor_shearedPath contDiff_const
      (fun _ hx v => shearGenerator_eq_zero_obtuse hx v) AngleTorus.flatMetric_mul_I hc
  have htend : Filter.Tendsto seq Filter.atTop (𝓝 c) :=
    GenericPathSanity.tendsto_shearedPath
      (ComplexStructurePath.isNearlySymmetricPathFor_smul_I
        isNearlySymmetricData_cornerSet.2.1 AngleTorus.flatMetric)
  have hne : ∀ n, ¬ ∀ v : Fin 1 → ℂ, seq n 0 crossing v = Complex.I • v := fun n =>
    shearedPath_ne (by positivity) fun _ => rfl
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem : ∀ {U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) X)}, IsOpen U →
      complexStructure X ∈ U → ∀ᶠ n in Filter.atTop,
        seq n ∈ nearlySymmetricPaths SymmetricProductSpace.mk obtuseNeighbourhood
          AngleTorus.flatMetric (S ∩ U) := by
    intro U hUo hU
    have hns : ∀ n, seq n ∈ nearlySymmetricPaths SymmetricProductSpace.mk obtuseNeighbourhood
        AngleTorus.flatMetric Set.univ := fun n => ⟨hseq n, fun _ _ => Set.mem_univ _⟩
    have ht : Filter.Tendsto (fun n => (⟨seq n, hns n⟩ : nearlySymmetricPaths
        SymmetricProductSpace.mk obtuseNeighbourhood AngleTorus.flatMetric Set.univ))
        Filter.atTop (𝓝 ⟨c, hc, fun _ _ => Set.mem_univ _⟩) := tendsto_subtype_rng.2 htend
    refine (ht.eventually ((GenericPathSanity.isOpen_nearlySymmetricPaths hUo).mem_nhds
      ⟨hc, fun _ _ => hU⟩)).mono fun n hn => ⟨hseq n, fun s hs => ⟨?_, hn.2 s hs⟩⟩
    exact ((GenericPathSanity.isNearlySymmetricPathFor_iff_forall_isNearlySymmetric
      D.exists_isNearlySymmetric).1 (hseq n)).2 s hs
  refine ⟨D, ⟨c, hc, fun _ _ => rfl⟩, fun h => ?_, ?_⟩
  · obtain ⟨U, hUo, hU, hP⟩ := h
    obtain ⟨n, hn⟩ := (hmem hUo hU).exists
    refine hne n fun v => ?_
    have hclosed : IsClosed {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) X |
        J 0 crossing v = Complex.I • v} :=
      isClosed_eq (X := Fin 1 → ℂ) (((ContinuousLinearMap.apply ℝ (Fin 1 → ℂ) v).continuous).comp
        (GenericPathSanity.continuous_apply_point (E := Fin 1 → ℂ) (X := X) h0 crossing))
        continuous_const
    refine closure_minimal ?_ hclosed (GenericPathSanity.mem_closure_of_holdsForGenericPath hP hn)
    intro J hJ
    exact congrArg (fun F : EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) X => F crossing v) (hJ.2 0 h0)
  · refine ⟨Set.univ, isOpen_univ, trivial,
      GenericPathSanity.holdsForGenericPath_of_isOpen
        (G := {J | ¬ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (x : X) (v : Fin 1 → ℂ),
          J s x v = Complex.I • v}) ?_ (fun J hJ => ?_) fun J hJ he => hJ.2 fun s hs x v =>
            congrArg (fun F : EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) X => F x v) (he s hs)⟩
    · refine isOpen_compl_iff.2 (?_ : IsClosed {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) X |
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (x : X) (v : Fin 1 → ℂ), J s x v = Complex.I • v})
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun hs => isClosed_iInter fun x =>
        isClosed_iInter fun v =>
          isClosed_eq (X := Fin 1 → ℂ)
            (((ContinuousLinearMap.apply ℝ (Fin 1 → ℂ) v).continuous).comp
            (GenericPathSanity.continuous_apply_point (E := Fin 1 → ℂ) (X := X) hs x))
            continuous_const
    · by_cases hJc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (x : X) (v : Fin 1 → ℂ),
          J s x v = Complex.I • v
      · have hins : Inseparable c J := GenericPathSanity.inseparable_of_eqOn _ fun s hs =>
          funext fun x => ContinuousLinearMap.ext fun v => (hJc s hs x v).symm
        refine (hins.mem_closed_iff isClosed_closure).1
          (mem_closure_of_tendsto htend ((hmem isOpen_univ trivial).mono fun n hn => ?_))
        exact ⟨hn, fun he => hne n (he 0 h0 crossing)⟩
      · exact subset_closure ⟨hJ, hJc⟩

end FixedPath

/-! ### Analytic data over a pointed diagram -/

section Existence

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}

/-- Example: every pointed Heegaard diagram with a complex structure on its surface, of any genus,
carries analytic data, with the same handlebodies, circles and basepoint. -/
theorem exists_diagram_over {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M}
    (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ α β w ι) :
    ∃ D : AnalyticDiagram o, D.lowerBody = H₁ ∧ D.upperBody = H₂ ∧
      (⟨D.genus, fun i => D.inclusion ∘ D.lower i, fun i => D.inclusion ∘ D.upper i⟩ :
        (n : ℕ) × (Fin (n + 1 - 1) → Circle → M) × (Fin (n + 1 - 1) → Circle → M)) = ⟨g, α, β⟩ ∧
      D.inclusion D.basepoint = w 0 :=
  h.exists_analyticDiagram

/-- Example: the splitting of every pointed Heegaard diagram, of any genus, has an admissible
diagram with analytic data and the same lower circles and basepoint. -/
theorem exists_isAdmissible_over {a b : Fin (g + 1 - 1) → Circle → S} {z : S}
    (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι z) ι) :
    ∃ D : AnalyticDiagram o, D.IsAdmissible ∧ D.lowerBody = H₁ ∧ D.upperBody = H₂ ∧
      (⟨D.genus, fun i => D.inclusion ∘ D.lower i⟩ :
        (n : ℕ) × (Fin (n + 1 - 1) → Circle → M)) = ⟨g, fun i => ι ∘ a i⟩ ∧
      D.inclusion D.basepoint = ι z := by
  obtain ⟨Φ, hΦ, had⟩ := h.exists_isotopy_isAdmissible (w := fun _ => z)
  obtain ⟨D, rfl, rfl, hD, hz⟩ := exists_diagram_over hΦ
  refine ⟨D, ?_, rfl, rfl, ?_, hz⟩
  · have hr : range (ι ∘ fun _ : Fin 1 => z) = {D.inclusion D.basepoint} := by
      rw [hz]
      exact range_const
    rw [hr] at had
    exact (congrArg (fun p : (n : ℕ) × (Fin (n + 1 - 1) → Circle → M) ×
      (Fin (n + 1 - 1) → Circle → M) => Manifold3.IsAdmissibleDiagram (D.lowerBody ∩ D.upperBody)
        p.2.1 p.2.2 {D.inclusion D.basepoint}) hD).mpr had
  · exact congrArg (fun p : (n : ℕ) × (Fin (n + 1 - 1) → Circle → M) ×
      (Fin (n + 1 - 1) → Circle → M) =>
        (⟨p.1, p.2.1⟩ : (n : ℕ) × (Fin (n + 1 - 1) → Circle → M))) hD

end Existence

/-! ### The abstract pointed diagram with analytic data of a diagram -/

section Pointed

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

open FloerAnalysis in
/-- With a circle of each kind the diagram is a pointed diagram with analytic data on the same
circles, basepoint and triple; the two senses of admissible agree, and what holds for a generic
path for the data holds for a generic path of the diagram. -/
theorem pointedDiagram_data (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1) :
    (AnalyticBridge.pointed D hd).lower = D.lower ∧ (AnalyticBridge.pointed D hd).upper = D.upper ∧
      Set.range (AnalyticBridge.pointed D hd).w = {D.basepoint} ∧
      (AnalyticBridge.data D hd).marked = D.marked ∧
      (AnalyticBridge.data D hd).nearDiagonal = D.nearDiagonal ∧
      ((AnalyticBridge.pointed D hd).IsAdmissible ↔ D.IsAdmissible) ∧
      ∀ P : D.StructurePath → Prop,
        (AnalyticBridge.data D hd).HoldsForGenericPath P → D.HoldsForGenericPath P := by
  refine ⟨rfl, rfl, Set.range_const, rfl, rfl, ?_,
    fun P => AnalyticBridge.holdsForGenericPath_of_data D hd⟩
  refine (PointedDiagram.isAdmissible_ofComplex_iff D.isDiagram hd (fun _ _ => ⟨rfl, rfl⟩)
    fun _ => rfl).trans ?_
  rw [AnalyticDiagram.IsAdmissible, Set.range_const]

end Pointed

end AnalyticDiagramSanity

end HeegaardFloer

/-! ### The open set of the triple -/

namespace Supplements.AnalyticDiagram

open HeegaardFloer

open scoped Manifold ContDiff Topology

/-- **Near the diagonal the structures of a diagram are integrable**: each is `Sym^g(j)` on a
neighbourhood of every tuple with two equal points or with a marked point. -/
theorem eventually_eq_complexStructure {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)
    {J : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hJ : IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
      D.metric J) {p : Fin (D.genus + 1 - 1) → D.Surface}
    (hp : ¬ Function.Injective p ∨ ∃ k, p k ∈ D.marked) :
    ∀ᶠ x in 𝓝 (SymmetricProductSpace.mk p), J x = complexStructure D.SymProduct x := by
  obtain ⟨⟨-, -, hV, hdiag, hB, -⟩, -, hJV, -⟩ := hJ
  have hpV : SymmetricProductSpace.mk p ∈ D.nearDiagonal :=
    hp.elim (fun h => hdiag ⟨p, h, rfl⟩) fun h => hB ⟨p, h, rfl⟩
  filter_upwards [hV.mem_nhds hpV] with x hx
  exact ContinuousLinearMap.ext fun v => hJV 0 ⟨le_rfl, zero_le_one⟩ x hx v

/-- **The set of a triple is open and contains the diagonal**: for any other set there are no nearly
symmetric structures, hence no diagrams. -/
theorem not_exists_isNearlySymmetric {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : ¬ IsOpen V ∨ ∃ p : Fin d → S, ¬ Function.Injective p ∧ SymmetricProductSpace.mk p ∉ V) :
    ¬ ∃ J, IsNearlySymmetric a b B V g J := fun ⟨_, ⟨_, _, hV, hdiag, _⟩, _⟩ =>
  h.elim (fun h => h hV) fun ⟨p, hp, hpV⟩ => hpV (hdiag ⟨p, hp, rfl⟩)

end Supplements.AnalyticDiagram

/-! ### Diagrams on every smooth splitting -/

namespace AdditionalLemmas.AnalyticDiagram

open HeegaardFloer Manifold3.GenusBound

open scoped Manifold ContDiff

/-- Example: every smooth Heegaard splitting of an oriented manifold, of any genus, is the splitting
of an admissible diagram with analytic data. -/
theorem exists_isAdmissible_of_splitting {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M}
    (o : Manifold.Orientation (𝓡 3) M) (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ D : AnalyticDiagram o, D.IsAdmissible ∧ D.genus = g ∧ D.lowerBody = H₁ ∧ D.upperBody = H₂ :=
  FurtherProofs.AnalyticDiagrams.exists_isAdmissible o h

/-- Example: for every `g` the double of the standard handlebody of genus `g`, a closed oriented
manifold, has an admissible diagram with analytic data of genus `g`. -/
theorem exists_isAdmissible_genus (g : ℕ) :
    ∃ D : AnalyticDiagram (isDefining_profileFun g Finset.univ).orientation,
      D.IsAdmissible ∧ D.genus = g := by
  obtain ⟨_, _, -, h, -⟩ := exists_double_splitting g
  obtain ⟨D, hD, hg, -⟩ := exists_isAdmissible_of_splitting
    (isDefining_profileFun g Finset.univ).orientation h
  exact ⟨D, hD, hg⟩

end AdditionalLemmas.AnalyticDiagram
