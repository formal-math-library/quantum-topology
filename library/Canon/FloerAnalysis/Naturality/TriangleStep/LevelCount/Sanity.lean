/-
Tests for the Spin^c-equivalence of triangles and for the counts by structure and multiplicity.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount.Witnesses.StraightTriangles
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerTheory.TriangleStepTests.CornerCount
import Canon.Lemmas.FloerTheory.TriangleStepTests.LevelValues
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTriangle.Count
import Canon.Lemmas.FloerAnalysis.Naturality.SpinClassFinite
import Canon.Lemmas.FloerAnalysis.Naturality.StraightSpinClasses
import Canon.Lemmas.FloerAnalysis.TRI.MarkedMultiplicity
import Mathlib.Tactic

/-!
# Tests for `Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount`

* Disks spliced at the corners keep the class of a triangle, and with three or more curves nothing
  else does.  Triangles with the same corners are equivalent exactly when their domains differ by
  doubly periodic domains and copies of the surface.
* Values: without curves there is one class, without a crossing of two families none, and three
  straight circles of the torus have one for every integer.
* The count of one structure of the straight circles is one at one multiplicity; over all of them
  the counts cancel.  A finite count in all structures is the sum of those in the single ones.
* Only classes of index zero with the given multiplicity count, with the given corners in order.
-/

noncomputable section

namespace FloerAnalysis.LevelCountSanity

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-! ### `Spin^c`-equivalence classes -/

section Classes

variable {a b c : Fin d → Set S} {x y v x' y' v' : SymmetricProductSpace S d}

/-- Disks spliced at the three corners keep the class of a triangle. -/
theorem mk_splice (ψ : TriangleClass (torus a) (torus b) (torus c) x y v)
    (φ₁ : WhitneyClass (torus a) (torus b) x' x) (φ₂ : WhitneyClass (torus b) (torus c) y' y)
    (φ₃ : WhitneyClass (torus a) (torus c) v v') :
    TriangleSpinClass.mk (spliceThird (spliceFirst φ₁ (spliceSecond φ₂ ψ)) φ₃) =
      TriangleSpinClass.mk ψ :=
  ((TriangleSpinClass.mk_eq_mk_iff _ _).2 ⟨φ₁, φ₂, φ₃, isTriangleSum_splice ψ φ₁ φ₂ φ₃⟩).symm

/-- The corners of equivalent triangles are joined by disks, so they have the same `Spin^c`
structures on the three boundary components. -/
theorem exists_disks (ψ : TriangleClass (torus a) (torus b) (torus c) x y v)
    (ψ' : TriangleClass (torus a) (torus b) (torus c) x' y' v')
    (h : TriangleSpinClass.mk ψ = TriangleSpinClass.mk ψ') :
    Nonempty (WhitneyClass (torus a) (torus b) x x') ∧
      Nonempty (WhitneyClass (torus b) (torus c) y y') ∧
      Nonempty (WhitneyClass (torus a) (torus c) v v') := by
  obtain ⟨φ₁, φ₂, φ₃, -⟩ := (TriangleSpinClass.mk_eq_mk_iff _ _).1 h.symm
  obtain ⟨-, -, hv⟩ := corners_mem ψ
  obtain ⟨-, -, hv'⟩ := corners_mem ψ'
  exact ⟨⟨φ₁⟩, ⟨φ₂⟩, ⟨(exists_class_neg hv' hv φ₃).choose⟩⟩

omit [RiemannSurface S] [Nonempty S] in
/-- With two families whose tori do not meet there is no class. -/
theorem isEmpty_of_disjoint (h : Disjoint (torus a) (torus b)) :
    IsEmpty (TriangleSpinClass a b c) :=
  ⟨fun s => by
    obtain ⟨⟨x, y, v, ψ⟩, rfl⟩ := Quot.exists_rep s
    exact disjoint_left.1 h (corners_mem ψ).1.1 (corners_mem ψ).1.2⟩

omit [RiemannSurface S] [Nonempty S] in
/-- Without curves there is exactly one class: the complement of three balls in the four-sphere, the
manifold of this triple for the two-sphere, has one `Spin^c` structure. -/
theorem nonempty_unique_zero (a b c : Fin 0 → Set S) :
    Nonempty (Unique (TriangleSpinClass a b c)) := by
  have h : Subsingleton (SymmetricProductSpace S 0) :=
    SymmetricProductSpace.mk_surjective.subsingleton
  let p : SymmetricProductSpace S 0 := SymmetricProductSpace.mk Fin.elim0
  have hp : ∀ e : Fin 0 → Set S, p ∈ torus e := fun e => ⟨Fin.elim0, fun i => i.elim0, rfl⟩
  refine ⟨⟨⟨TriangleSpinClass.mk (x := p) (y := p) (v := p) (Quot.mk _ ⟨ContinuousMap.const _ p,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hp a, fun _ _ _ _ => hp b,
    fun _ _ _ _ => hp c⟩)⟩, fun s => ?_⟩⟩
  obtain ⟨⟨x, y, v, ψ⟩, rfl⟩ := Quot.exists_rep s
  obtain rfl := Subsingleton.elim x p
  obtain rfl := Subsingleton.elim y p
  obtain rfl := Subsingleton.elim v p
  induction ψ using Quot.ind with
  | mk u => exact congrArg TriangleSpinClass.mk (congrArg (Quot.mk _) (Subtype.ext
      (ContinuousMap.ext fun _ => Subsingleton.elim _ _)))

end Classes

section Pointed

variable {a b c : Fin d → Circle → S} {z : S} {x y v x' y' v' : SymmetricProductSpace S d}

/-- The source's relation: for a pointed triple with at least three curves in each family two
classes of triangles are equivalent exactly when one is the other with disks spliced at its
corners. -/
theorem mk_eq_mk_iff_splice (hT : IsPointedTriple a b c z) (hd : 3 ≤ d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' y' v') :
    TriangleSpinClass.mk ψ = TriangleSpinClass.mk ψ' ↔
      ∃ φ₁ φ₂ φ₃, ψ' = spliceThird (spliceFirst φ₁ (spliceSecond φ₂ ψ)) φ₃ :=
  TriangleSpinClass.mk_eq_mk_iff_splice hT hd ψ ψ'

/-- Triangles with the same corners are equivalent exactly when their domains differ by a sum of
doubly periodic domains and a multiple of the surface: spheres do not change the structure, and
neither do the closed surfaces of the boundary. -/
theorem mk_eq_mk_iff_isPeriodicDomain (hT : IsPointedTriple a b c z) (hd : 2 ≤ d)
    (ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    TriangleSpinClass.mk ψ = TriangleSpinClass.mk ψ' ↔ ∃ (P Q R : S → ℤ) (k : ℤ),
      IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P ∧
      IsPeriodicDomain univ (circleSet b) (circleSet c) {z} Q ∧
      IsPeriodicDomain univ (circleSet a) (circleSet c) {z} R ∧
      ∀ p ∈ offTriple a b c, ∃ n, IsTriangleMultiplicity p ψ n ∧
        IsTriangleMultiplicity p ψ' (n + (P p + Q p + R p) + k) :=
  TriangleSpinClass.mk_eq_mk_iff_isPeriodicDomain hT hd ψ ψ'

/-- Lemma 8.9: when no sum of doubly periodic domains is positive somewhere and negative nowhere,
finitely many classes with given corners, structure and multiplicity at the basepoint have
holomorphic triangles, for a family over the triangle whose marked points meet every region. -/
theorem finite_holomorphic (hT : IsPointedTriple a b c z) (hd : 3 ≤ d)
    (hadm : ∀ P Q R : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P →
      IsPeriodicDomain univ (circleSet b) (circleSet c) {z} Q →
      IsPeriodicDomain univ (circleSet a) (circleSet c) {z} R →
      (∀ p ∈ offTriple a b c, 0 ≤ P p + Q p + R p) → ∀ p ∈ offTriple a b c, P p + Q p + R p = 0)
    {B : Set S} (hB : B.Finite)
    (hmeet : ∀ p ∈ offTriple a b c, (B ∩ connectedComponentIn (offTriple a b c) p).Nonempty)
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun q : S => TangentSpace 𝓘(ℝ, ℂ) q}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {T : ℝ}
    {J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) B V g Jab Jbc Jac T J)
    (s : TriangleSpinClass (range ∘ a) (range ∘ b) (range ∘ c)) (k : ℤ) :
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v |
      TriangleSpinClass.mk ψ = s ∧ IsTriangleMultiplicity z ψ k ∧
      (triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ).Nonempty}.Finite := by
  refine (TriangleSpinClass.finite_nonneg hT hd hadm (hB.subset inter_subset_left)
    (inter_subset_right (s := B)) (fun p hp => ?_) s k).subset ?_
  · obtain ⟨q, hqB, hq⟩ := hmeet p hp
    exact ⟨q, ⟨hqB, connectedComponentIn_subset _ _ hq⟩, hq⟩
  · rintro ψ ⟨h, hk, u, hu⟩
    exact ⟨h, hk, fun p hp n hn => nonneg_of_isTriangleFamily hJ hp.1 hu hn⟩

end Pointed

section Straight

open ScaledTriangle TorusTriple TriangleModel

/-- Three straight circles of the torus that cross each other once: the manifold is the complex
projective plane without three balls, and there is one class for every integer. -/
theorem bijective_mk_scaledClass :
    Function.Bijective fun m : ℤ => TriangleSpinClass.mk (scaledClass m) :=
  ScaledTriangle.bijective_mk_scaledClass

/-- The count for one structure of the straight circles, for the complex structure: the `m`-th
triangle covers the basepoint `m (m + 1) / 2` times and is the only one of its structure. -/
theorem triangleLevelCount_scaledClass (m n : ℤ) :
    triangleLevelCount (range ∘ curveA) (range ∘ curveB) (range ∘ curveC) basepoint
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1))
      (torusPt 0) (torusPt (Real.pi * Complex.I)) (torusPt Real.pi) n
      (some (TriangleSpinClass.mk (scaledClass m))) = if 2 * n = m * (m + 1) then 1 else 0 := by
  obtain ⟨u, hu⟩ := exists_triangleModuli_eq m
  have hm := isTriangleMultiplicity_basepoint_iff m
  have key : ∀ ψ, TriangleSpinClass.mk ψ = TriangleSpinClass.mk (scaledClass m) →
      ψ = scaledClass m := fun ψ h => by
    obtain ⟨m', rfl⟩ := exists_eq_scaledClass ψ
    exact congrArg scaledClass (bijective_mk_scaledClass.1 h)
  unfold triangleLevelCount
  split_ifs with hn
  · convert Nat.cast_one (R := ZMod 2)
    convert Set.ncard_singleton u using 2
    refine Subset.antisymm (fun u' ⟨ψ, hψ, _, _, hu'⟩ => ?_) (singleton_subset_iff.2
      ⟨scaledClass m, rfl, isTriangleIndex_iff m, fun k => (hm k).trans (by omega), hu ▸ rfl⟩)
    rw [← hu, ← key ψ hψ]
    exact hu'
  · convert Nat.cast_zero (R := ZMod 2)
    refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans (ncard_empty _)
    rintro u' ⟨ψ, hψ, -, hk, -⟩
    rw [key ψ hψ] at hk
    exact hn ((hm n).1 ((hk n).2 rfl))

/-- Over all structures the triangles come in pairs with the same multiplicity, the `m`-th and the
one of `-1 - m`, so the sum vanishes: the map of the projective plane without three balls. -/
theorem triangleLevelCount_straight (n : ℤ) :
    triangleLevelCount (range ∘ curveA) (range ∘ curveB) (range ∘ curveC) basepoint
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1))
      (torusPt 0) (torusPt (Real.pi * Complex.I)) (torusPt Real.pi) n = 0 :=
  natCast_ncard_eq_zero n

end Straight

/-! ### Counts -/

section Counts

variable {a b c : Fin d → Set S} {p : S}
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {x y v : SymmetricProductSpace S d} {n : ℤ}

/-- Formula (21) summed over the structures: a finite count in all structures is the sum of the
counts in the single ones. -/
theorem triangleLevelCount_eq_finsum
    (hfin : {u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ k, IsTriangleMultiplicity p ψ k ↔ k = n) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ}.Finite) :
    triangleLevelCount a b c p J x y v n = ∑ᶠ s, triangleLevelCount a b c p J x y v n (some s) := by
  let V : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
    {u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ k, IsTriangleMultiplicity p ψ k ↔ k = n) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ}
  let U (s : TriangleSpinClass a b c) :
      Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
    {u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
      TriangleSpinClass.mk ψ = s ∧ (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧
      (∀ k, IsTriangleMultiplicity p ψ k ↔ k = n) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ}
  have hdis : Pairwise fun s t => Disjoint (U s) (U t) := fun s t hst => disjoint_left.2 <| by
    rintro u ⟨ψ, rfl, -, -, hu⟩ ⟨φ, rfl, -, -, hu'⟩
    exact hst (congrArg _ (hu.choose_spec.1.symm.trans hu'.choose_spec.1))
  have hsub : ∀ s, U s ⊆ V := by
    rintro s u ⟨ψ, -, h⟩
    exact ⟨ψ, h⟩
  set I : Set (TriangleSpinClass a b c) := {s | (U s).Nonempty}
  have hU : V = ⋃ s ∈ I, U s := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun s _ => hsub s)
    rintro u ⟨ψ, h⟩
    exact mem_biUnion (x := TriangleSpinClass.mk ψ) ⟨u, ψ, rfl, h⟩ ⟨ψ, rfl, h⟩
  have hI : I.Finite := by
    choose f hf using fun s : I => s.2
    have := hfin.to_subtype
    refine Set.finite_coe_iff.1 (Finite.of_injective
      (fun s => (⟨f s, hsub s (hf s)⟩ : V)) fun s t h => ?_)
    by_contra hst
    have e : f s = f t := congrArg Subtype.val h
    exact disjoint_left.1 (hdis (Subtype.coe_injective.ne hst)) (hf s) (e ▸ hf t)
  have h0 : ∑ᶠ s, triangleLevelCount a b c p J x y v n (some s) =
      ∑ᶠ s ∈ I, triangleLevelCount a b c p J x y v n (some s) := by
    rw [← finsum_mem_univ]
    refine finsum_mem_inter_support_eq' _ _ _ fun s hs => ⟨fun _ => ?_, fun _ => mem_univ s⟩
    by_contra he
    refine hs (show ((U s).ncard : ZMod 2) = 0 from ?_)
    rw [Set.not_nonempty_iff_eq_empty.1 he, ncard_empty, Nat.cast_zero]
  rw [h0]
  change (V.ncard : ZMod 2) = ∑ᶠ s ∈ I, ((U s).ncard : ZMod 2)
  rw [hU, hI.ncard_biUnion (fun s _ => hfin.subset (hsub s)) fun s _ t _ h => hdis h,
    Nat.cast_finsum_mem hI]

/-- At multiplicity zero the count is that of the rigid triangles that are free of the point, as in
the map of hat complexes. -/
theorem triangleLevelCount_zero_eq :
    triangleLevelCount a b c p J x y v 0 =
      (rigidTriangles a b c (fun _ : Fin 1 => p) J x y v).ncard := by
  rw [triangleLevelCount_univ]
  refine congrArg (fun U => ((Set.ncard U : ℕ) : ZMod 2))
    (Set.ext fun u => exists_congr fun ψ => ?_)
  exact ⟨fun ⟨h, h', hu⟩ => ⟨fun _ => h', h, hu⟩, fun ⟨h', h, hu⟩ => ⟨h, h' 0, hu⟩⟩

/-- For a family over the triangle and a marked point no holomorphic triangle has a negative
multiplicity: the count vanishes there. -/
theorem triangleLevelCount_eq_zero_of_neg {B : Set S} {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun q : S => TangentSpace 𝓘(ℝ, ℂ) q}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {T : ℝ}
    (hJ : IsTriangleFamily a b c B V g Jab Jbc Jac T J) (hp : p ∈ B) (hn : n < 0)
    (s : Option (TriangleSpinClass a b c)) : triangleLevelCount a b c p J x y v n s = 0 := by
  cases s <;> refine (congrArg Nat.cast ((congrArg Set.ncard
    (Set.eq_empty_of_forall_notMem ?_)).trans (ncard_empty _))).trans Nat.cast_zero
  · rintro u ⟨ψ, -, hψ, hu⟩
    exact absurd (nonneg_of_isTriangleFamily hJ hp hu ((hψ n).2 rfl)) (not_le.2 hn)
  · rintro u ⟨ψ, -, -, hψ, hu⟩
    exact absurd (nonneg_of_isTriangleFamily hJ hp hu ((hψ n).2 rfl)) (not_le.2 hn)

/-- With a corner off the tori of its two edges nothing is counted. -/
theorem triangleLevelCount_eq_zero_of_notMem
    (h : x ∉ torus a ∩ torus b ∨ y ∉ torus b ∩ torus c ∨ v ∉ torus a ∩ torus c) :
    triangleLevelCount a b c p J x y v n = 0 :=
  FloerTheory.TriangleStepTests.triangleLevelCount_eq_zero_of_notMem h n

end Counts

section Values

open PlaneModel ModelDisk QuarterDisc TriangleModel

/-- Values: between the two arcs on the axes and the round one, with the point outside the quarter
of the disc, the count is one at multiplicity zero and zero at all others. -/
theorem triangleLevelCount_quarter {w : ℂ} (hw : w ∈ QuarterDisc.outside) (n : ℤ) :
    triangleLevelCount (single realArc) (single imagArc) (single roundArc) w complexFamily
      (pt 0) (pt Complex.I) (pt 1) n = if n = 0 then 1 else 0 := by
  obtain ⟨u, ψ, hu, hfree, hmem⟩ := exists_wFree_quarterTriangle (k := 1) (w := fun _ => w)
    fun _ => hw
  have huniq : ∀ {φ} {u'}, u' ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily φ → u' = u :=
    fun h => ContinuousMap.ext fun z => (eq_quarterTriangle h z).trans (hu z).symm
  rw [triangleLevelCount_univ]
  split_ifs with hn
  · subst hn
    convert Nat.cast_one (R := ZMod 2)
    convert Set.ncard_singleton u using 2
    exact Set.eq_singleton_iff_unique_mem.2 ⟨⟨ψ, isTriangleIndex_iff ψ, hfree 0, hmem⟩,
      fun _ ⟨_, _, _, h⟩ => huniq h⟩
  · convert Nat.cast_zero (R := ZMod 2)
    refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans (ncard_empty _)
    rintro u' ⟨φ, -, hφ, hu'⟩
    obtain rfl := huniq hu'
    rw [hu'.choose_spec.1.symm.trans hmem.choose_spec.1] at hφ
    exact hn ((hfree 0 n).1 ((hφ n).2 rfl))

/-- In the structure of the one holomorphic triangle the count is the same. -/
theorem triangleLevelCount_quarter_some {w : ℂ} (hw : w ∈ QuarterDisc.outside) (n : ℤ)
    {ψ : TriangleClass (torus (single realArc)) (torus (single imagArc)) (torus (single roundArc))
      (pt 0) (pt Complex.I) (pt 1)}
    (hψ : (triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ).Nonempty) :
    triangleLevelCount (single realArc) (single imagArc) (single roundArc) w complexFamily
      (pt 0) (pt Complex.I) (pt 1) n (some (TriangleSpinClass.mk ψ)) = if n = 0 then 1 else 0 := by
  refine Eq.trans ?_ (triangleLevelCount_quarter hw n)
  obtain ⟨u₀, h₀⟩ := hψ
  refine congrArg (fun U => ((Set.ncard U : ℕ) : ZMod 2)) (Set.ext fun u => ⟨?_, ?_⟩)
  · rintro ⟨φ, -, h⟩
    exact ⟨φ, h⟩
  · rintro ⟨φ, h, h', hu⟩
    obtain rfl : u = u₀ := by
      obtain ⟨v, -, hv, -⟩ := exists_quarterTriangle
      exact ContinuousMap.ext fun z => (eq_quarterTriangle hu z).trans (eq_quarterTriangle h₀ z).symm
    obtain rfl : φ = ψ := hu.choose_spec.1.symm.trans h₀.choose_spec.1
    exact ⟨φ, rfl, h, h', hu⟩

/-- Values: with the point inside the quarter of the disc the count is one at multiplicity one, with
this sign, and zero at all others. -/
theorem triangleLevelCount_quarter_inside {w : ℂ} (hw : w ∈ openQuarter) (n : ℤ) :
    triangleLevelCount (single realArc) (single imagArc) (single roundArc) w complexFamily
      (pt 0) (pt Complex.I) (pt 1) n = if n = 1 then 1 else 0 :=
  FloerTheory.TriangleStepTests.triangleLevelCount_quarter_inside hw n

/-- Only classes of index zero count: at the common point of three lines the count is zero at every
multiplicity, though the constant triangle there is holomorphic. -/
theorem triangleLevelCount_triplePoint (w : ℂ) (n : ℤ) :
    triangleLevelCount (single PlaneTriangle.horizontal) (single PlaneTriangle.vertical)
      (single ConstantTriangle.diagonal) w complexFamily (pt 0) (pt 0) (pt 0) n = 0 :=
  FloerTheory.TriangleStepTests.triangleLevelCount_triplePoint w n

open FloerTheory.FingerTriangle CliffordFinger TorusSphereMaps in
/-- Value in genus one, for the complex structure of the torus: for a finger move of the longitude
the count is one at multiplicity zero, with the crossing of the standard circles in the first corner
and the top crossing next to the finger in the second, and zero at the others. So the map of the
move sends the generator of the one diagram to that of the other. -/
theorem triangleLevelCount_fingerMove (n : ℤ) :
    triangleLevelCount (range ∘ lowerCircle) (range ∘ upperCircle) (range ∘ finger) point
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1))
      xCorner thetaCorner vCorner n = if n = 0 then 1 else 0 :=
  FloerTheory.FingerTriangle.triangleLevelCount_finger n

end Values

end FloerAnalysis.LevelCountSanity

end
