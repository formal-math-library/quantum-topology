/-
Tests for the pairing with the first Chern class and admissibility for a Spin^c structure.
-/
import Canon.HeegaardFloer.SpinAdmissible
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram.Sanity
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.Additive
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleAll
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.SphereCircleVolume
import Canon.Lemmas.HeegaardFloer.ChernPairingNeg
import Canon.Lemmas.HeegaardFloer.ChernPairingUnique
import Canon.Lemmas.HeegaardFloer.SphereCircleDegree
import Canon.Lemmas.HeegaardFloer.SphereCirclePairing
import Canon.Lemmas.Manifold.TorusHelix
import Canon.Lemmas.Manifold.TorusSlab
import Canon.Lemmas.FurtherNotions.SpinAdmissible.StronglyWound
import Canon.Models.FloerAnalysis.SphereCircleFingerAdmissible
import Mathlib.Tactic

/-!
# Tests for admissibility for a `Spin^c` structure

* The value of the pairing is one on every pointed Heegaard diagram, whatever frame, field, discs,
  lifts and dual map compute it; for diagrams without circles whatever the two closed pieces; and
  zero on a simply connected manifold, where the class `H(φ)` is zero.  It exists for every class
  as soon as the domain has a dual map and the manifold a positive frame, it is zero for the
  class of a field of the frame, it is additive in the domain, and only periodic domains have one.
* Remark 4.11: for a torsion class the two conditions agree, and the strong one gives weak
  admissibility for every class.  Lemma 4.12: weak admissibility for every class is admissibility
  of the diagram, that is positive areas of the regions with every periodic domain of area zero.
* Winding: the upper circles of every pointed diagram can be isotoped off the basepoint so that the
  diagram is strongly admissible for a given class and weakly admissible for every class.
* `S² × S¹` cut along the torus over the equator, the lower and upper circle equators over `1`
  and `-1`: the annulus between them is periodic, its class pairs to zero with that of a field of
  a frame, every class has one value on it whatever the discs, and for the frame the diagram is
  neither weakly nor strongly admissible.  For the class of the radial field the sphere of the
  annulus has the value two, its Euler characteristic, and the diagram is weakly admissible.
* The same splitting with the upper circle isotoped to cross the lower one twice: with the
  basepoint outside the two bigons their difference is periodic, so the diagram is weakly and
  strongly admissible for the torsion class of the frame and weakly for every class, and the
  bigons of equal area give the volume form; for the radial class the `m`-fold domain has pairing
  `2 m` and largest multiplicity `|m|`, so the diagram is not strongly admissible.  With the
  basepoint in a bigon the largest multiplicity is `2 m` for `m > 0`, so it is strongly admissible
  for the radial class, and not weakly for the frame.
* The pairing is odd in the domain, so strong admissibility implies weak admissibility.
* The three-torus cut into the slabs `0 ≤ q₂ ≤ 1/2` and `1/2 ≤ q₂ ≤ 1`, without circles and with
  the basepoint on the level zero: the domain `m` on the level one half has pairing `0` with the
  class of a coordinate field and `4 m` with the class of the pillowcase field, whose direction
  has degree two on that torus.  So the data are weakly but not strongly admissible for the
  second class, and neither for the first.
* A loop twice around the third coordinate, cut into two arcs: the domain `a` on the middle point
  has pairing `2 a` with the pillowcase class, so every such domain with pairing `2 n ≥ 0` has
  multiplicity `n` and no more, and the data are not strongly admissible.
* The standard diagram of genus one of the sphere is weakly and strongly admissible for every
  class.
-/

namespace HeegaardFloer

namespace SpinAdmissibleSanity

open scoped Manifold ContDiff Real
open Set Manifold Manifold.FlatTorus Module AnalyticDiagramSanity

section General

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}

/-- The pairing changes sign with the domain. -/
theorem hasChernPairing_neg {φ : M → ℤ} {s : Manifold.VectorFieldClass (𝓡 3) M} {k : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s k) :
    HasChernPairing o H₁ H₂ α β (fun y => -φ y) s (-k) :=
  h.neg

/-- Strong admissibility implies weak admissibility. -/
theorem isWeaklyAdmissible_of_isStronglyAdmissible {z : M}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (h : IsStronglyAdmissible o H₁ H₂ α β z s) :
    IsWeaklyAdmissible o H₁ H₂ α β z s := by
  intro φ hφ hne hk
  refine ⟨by simpa using h φ hφ hne 0 (by simpa using hk), ?_⟩
  obtain ⟨y, hy, hy'⟩ := h (fun y => -φ y) (isPeriodicDomain_neg hφ)
    (by obtain ⟨y, hy, hy'⟩ := hne; exact ⟨y, hy, neg_ne_zero.2 hy'⟩) 0
    (by simpa using hasChernPairing_neg hk)
  exact ⟨y, hy, by simpa using hy'⟩

/-- The value of the pairing of a diagram without circles is one, whatever frame, field and dual
map compute it. -/
theorem hasChernPairing_unique_noCircles {α β : Fin 0 → Circle → M} {φ : M → ℤ}
    {s : Manifold.VectorFieldClass (𝓡 3) M} {k k' : ℤ} (h₁ : IsClosed H₁) (h₂ : IsClosed H₂)
    (hcover : H₁ ∪ H₂ = univ) (h : HasChernPairing o H₁ H₂ α β φ s k)
    (h' : HasChernPairing o H₁ H₂ α β φ s k') : k = k' :=
  h.eq_of_noCircles h' h₁ h₂ hcover

/-- On a simply connected manifold the pairing is zero, as `H₂` is. -/
theorem hasChernPairing_eq_zero_of_simplyConnected [SimplyConnectedSpace M] {φ : M → ℤ}
    {s : Manifold.VectorFieldClass (𝓡 3) M} {k : ℤ} (h : HasChernPairing o H₁ H₂ α β φ s k) :
    k = 0 :=
  h.eq_zero_of_simplyConnected

/-- On every pointed Heegaard diagram, of any genus, the value of the pairing is one, whatever
frame, field, discs, lifts and dual map compute it. -/
theorem hasChernPairing_unique_pointed {n k : ℕ} {α β : Fin (n + k - 1) → Circle → M}
    {w : Fin k → M} (hD : Manifold3.IsPointedHeegaardDiagram n k H₁ H₂ α β w) {φ : M → ℤ}
    {s : Manifold.VectorFieldClass (𝓡 3) M} {a a' : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s a) (h' : HasChernPairing o H₁ H₂ α β φ s a') : a = a' :=
  FloerAnalysis.SpinAdmissible.hasChernPairing_unique hD h h'

/-- The value exists and is unique: on a pointed diagram in a manifold with a positive frame,
each class has exactly one integer on each domain that has a continuous dual map. -/
theorem existsUnique_hasChernPairing {n k : ℕ} {α β : Fin (n + k - 1) → Circle → M}
    {w : Fin k → M} (hD : Manifold3.IsPointedHeegaardDiagram n k H₁ H₂ α β w)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {φ : M → ℤ} {θ : M → ℂ} (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (h : HasChernPairing.IsDual H₁ H₂ α β φ θ) (s : Manifold.VectorFieldClass (𝓡 3) M) :
    ∃! a : ℤ, HasChernPairing o H₁ H₂ α β φ s a := by
  obtain ⟨a, ha⟩ := FloerAnalysis.SpinAdmissible.exists_hasChernPairing o he ho hθ hθ1 h s
  exact ⟨a, ha, fun a' ha' => hasChernPairing_unique_pointed hD ha' ha⟩

/-- A domain with a value for one class has one for every class, whatever the pieces. -/
theorem exists_hasChernPairing_of_class {φ : M → ℤ} {s : Manifold.VectorFieldClass (𝓡 3) M}
    {a : ℤ} (h : HasChernPairing o H₁ H₂ α β φ s a) (s' : Manifold.VectorFieldClass (𝓡 3) M) :
    ∃ a' : ℤ, HasChernPairing o H₁ H₂ α β φ s' a' := by
  obtain ⟨e, he, u, hu, θ, ho, -, -, hθ, hθ1, hd, -⟩ := h
  exact FloerAnalysis.SpinAdmissible.exists_hasChernPairing o he ho hθ.continuous hθ1 hd s'

/-- The pairing is a homomorphism in the domain, as `H` is: on a pointed diagram the value on a
sum is the sum of the values. -/
theorem hasChernPairing_add {n k : ℕ} {α β : Fin (n + k - 1) → Circle → M} {w : Fin k → M}
    (hD : Manifold3.IsPointedHeegaardDiagram n k H₁ H₂ α β w) {φ ψ : M → ℤ}
    {s : Manifold.VectorFieldClass (𝓡 3) M} {a b c : ℤ} (h : HasChernPairing o H₁ H₂ α β φ s a)
    (h' : HasChernPairing o H₁ H₂ α β ψ s b)
    (h'' : HasChernPairing o H₁ H₂ α β (fun y => φ y + ψ y) s c) : c = a + b :=
  FloerAnalysis.SpinAdmissible.hasChernPairing_add hD h h' h''

/-- Only periodic domains have a value: the multiplicities are constant on the regions and the
corner rule holds. -/
theorem isPeriodicDomain_of_hasChernPairing {φ : M → ℤ} {s : Manifold.VectorFieldClass (𝓡 3) M}
    {a : ℤ} {z : M} (h : HasChernPairing o H₁ H₂ α β φ s a) (hz : φ z = 0) :
    Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β) {z} φ := by
  obtain ⟨e, he, u, hu, θ, ho, -, -, hθ, hθ1, hd, -⟩ := h
  exact FloerAnalysis.SpinAdmissible.isPeriodicDomain_of_isDual hθ.continuous hθ1 hd
    fun y hy => by rw [mem_singleton_iff.1 hy, hz]

/-- The circles of each handlebody bound disjoint discs: where a domain has a value, the lower
circles are pairwise disjoint, and so are the upper ones. -/
theorem pairwise_disjoint_of_hasChernPairing {φ : M → ℤ} {s : Manifold.VectorFieldClass (𝓡 3) M}
    {a : ℤ} (h : HasChernPairing o H₁ H₂ α β φ s a) :
    (Pairwise fun i j => Disjoint (range (α i)) (range (α j))) ∧
      Pairwise fun i j => Disjoint (range (β i)) (range (β j)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨F₁, F₂, -, -, h₁, h₂, -⟩, -⟩ := h
  have hsub : ∀ {H H' : Set M} {c : Fin g → Circle → M}
      {F : Fin g → Metric.closedBall (0 : ℂ) 1 → M}, HasChernPairing.IsDiscSystem H H' c F →
        ∀ i, range (c i) ⊆ range (F i) := fun hF i =>
    range_subset_iff.2 fun u =>
      ⟨⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, (hF.1 i).2.2.2 _ u rfl⟩
  exact ⟨fun i j hij => (h₁.2 hij).mono (hsub h₁ i) (hsub h₁ j),
    fun i j hij => (h₂.2 hij).mono (hsub h₂ i) (hsub h₂ j)⟩

/-- The class of a field of a positive frame, whose orthogonal plane bundle is trivial, has no
value but zero on a pointed diagram: its Chern class is torsion. -/
theorem hasChernPairing_frameField_eq_zero {n k : ℕ} {α β : Fin (n + k - 1) → Circle → M}
    {w : Fin k → M} (hD : Manifold3.IsPointedHeegaardDiagram n k H₁ H₂ α β w)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {φ : M → ℤ} {a : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ (Manifold.VectorFieldClass.mk (e 0)
      (SmoothEulerStructure.isRelativeVectorField_frame he 0)) a) : a = 0 :=
  FloerAnalysis.SpinAdmissible.eq_zero_of_hasChernPairing_frame hD he ho h

/-- Remark 4.11: for a class with all values zero, weak and strong admissibility coincide, and
either gives weak admissibility for every class. -/
theorem isStronglyAdmissible_iff_of_torsion {z : M} {s : Manifold.VectorFieldClass (𝓡 3) M}
    (ht : ∀ (φ : M → ℤ) (a : ℤ), HasChernPairing o H₁ H₂ α β φ s a → a = 0) :
    (IsStronglyAdmissible o H₁ H₂ α β z s ↔ IsWeaklyAdmissible o H₁ H₂ α β z s) ∧
      (IsStronglyAdmissible o H₁ H₂ α β z s → ∀ s', IsWeaklyAdmissible o H₁ H₂ α β z s') :=
  ⟨FloerAnalysis.SpinAdmissible.isStronglyAdmissible_iff_isWeaklyAdmissible_torsion ht,
    fun h _ => FloerAnalysis.SpinAdmissible.isWeaklyAdmissible_of_isStronglyAdmissible_torsion
      ht h⟩

/-- Lemma 4.12: on a manifold with a positive frame, when each periodic domain has a dual map and
`p` has a point in each region, the diagram is weakly admissible for every class exactly when
the regions have positive areas `w` for which every periodic domain has signed area zero. -/
theorem forall_isWeaklyAdmissible_iff_exists_areas {z : M}
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hdual : ∀ φ : M → ℤ, Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α)
      (Manifold3.circleSet β) {z} φ →
      ∃ θ : M → ℂ, Continuous θ ∧ (∀ x, ‖θ x‖ = 1) ∧ HasChernPairing.IsDual H₁ H₂ α β φ θ)
    {ι : Type*} [Fintype ι] (p : ι → M)
    (hp : ∀ i, p i ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β))
    (hcover : ∀ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β),
      ∃ i, y ∈ connectedComponentIn
        ((H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β)) (p i)) :
    (∀ s, IsWeaklyAdmissible o H₁ H₂ α β z s) ↔
      ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ φ : M → ℤ,
        Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β)
          {z} φ → ∑ i, w i * (φ (p i) : ℝ) = 0 :=
  (FloerAnalysis.SpinAdmissible.forall_isWeaklyAdmissible_iff_isAdmissibleDiagram he ho
    hdual).trans
    (FloerAnalysis.SpinAdmissible.isAdmissibleDiagram_iff_exists_weights p hp hcover)

/-- **Winding**: an isotopy of the Heegaard surface that fixes the basepoint carries the upper
circles of a pointed diagram to circles with which the diagram, on the same splitting, is strongly
admissible for a given class and weakly admissible for every class. -/
theorem exists_isotopy_isStronglyAdmissible {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {n : ℕ} {a b : Fin (n + 1 - 1) → Circle → S} {z : S} {ι : S → M}
    (h : IsComplexHeegaardDiagram o n 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι z) ι) (s : Manifold.VectorFieldClass (𝓡 3) M) :
    ∃ Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) {z},
      IsComplexHeegaardDiagram o n 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ Φ.map 1 ∘ b i)
        (fun _ => ι z) ι ∧
      IsStronglyAdmissible o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ Φ.map 1 ∘ b i) (ι z) s ∧
      ∀ s', IsWeaklyAdmissible o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ Φ.map 1 ∘ b i) (ι z) s' :=
  let ⟨Φ, hΦ, had, hs⟩ := h.exists_isotopy_isStronglyAdmissible s
  ⟨Φ, hΦ, hs, FloerAnalysis.SpinAdmissible.isWeaklyAdmissible_of_isAdmissibleDiagram had⟩

end General

section SphereCircle

open SphereCircleModel Manifold3.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Example with circles: the equators over `1` and `-1` form a pointed Heegaard diagram of genus
one of `S² × S¹`; the annulus between them is a periodic domain that is not zero, and the class of
the frame has pairing zero with it. -/
theorem sphereCircle_annulus :
    Manifold3.IsPointedHeegaardDiagram 1 1 lower upper lowerCircles upperCircles
        (fun _ => SphereCircleModel.basepoint) ∧
    Manifold3.IsPeriodicDomain (lower ∩ upper) (Manifold3.circleSet lowerCircles)
        (Manifold3.circleSet upperCircles) {SphereCircleModel.basepoint} annulus ∧
      (∃ y ∈ (lower ∩ upper) \ (Manifold3.circleSet lowerCircles ∪
        Manifold3.circleSet upperCircles), annulus y ≠ 0) ∧
      HasChernPairing SphereCircleModel.orientation lower upper lowerCircles upperCircles annulus
        SphereCircleModel.frameClass 0 :=
  ⟨Manifold3.isPointedHeegaardDiagram_sphereCircle (a := 1) (b := Circle.exp π) (fun h => by
      have := congrArg (fun u : Circle => (u : ℂ).re) h
      simp [Circle.coe_exp] at this
      norm_num at this) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      ⟨by simp [SphereCircleModel.basepoint, coe_equator_fst], fun h => by
        have := congrArg (fun u : Circle => (u : ℂ).im) h
        simp [equator_snd, Circle.coe_exp] at this, fun h => by
        have := congrArg (fun u : Circle => (u : ℂ).im) h
        simp [equator_snd, Circle.coe_exp] at this⟩,
    isPeriodicDomain_annulus, exists_annulus_ne_zero, hasChernPairing_annulus_frame⟩

/-- On that diagram of genus one each class has one value on each domain, whatever discs, frame,
field and dual map compute it. -/
theorem sphereCircle_unique {o : Manifold.Orientation (𝓡 3) Space}
    {s : Manifold.VectorFieldClass (𝓡 3) Space} {φ : Space → ℤ} {k k' : ℤ}
    (h : HasChernPairing o lower upper lowerCircles upperCircles φ s k)
    (h' : HasChernPairing o lower upper lowerCircles upperCircles φ s k') : k = k' :=
  SphereCircleModel.hasChernPairing_unique h h'

/-- Non-example with circles: for the class of the frame the diagram of `S² × S¹` with two
parallel equators is neither weakly nor strongly admissible. -/
theorem not_isAdmissible_sphereCircle :
    ¬ IsWeaklyAdmissible SphereCircleModel.orientation lower upper lowerCircles upperCircles
        SphereCircleModel.basepoint SphereCircleModel.frameClass ∧
      ¬ IsStronglyAdmissible SphereCircleModel.orientation lower upper lowerCircles upperCircles
        SphereCircleModel.basepoint SphereCircleModel.frameClass :=
  ⟨not_isWeaklyAdmissible_frame, not_isStronglyAdmissible_frame⟩

/-- Example with circles and a periodic domain that is not zero: for the class of the radial
field, the same diagram is weakly admissible, as no multiple of the annulus pairs to zero. -/
theorem isWeaklyAdmissible_sphereCircle :
    IsWeaklyAdmissible SphereCircleModel.orientation lower upper lowerCircles upperCircles
      SphereCircleModel.basepoint radialClass :=
  isWeaklyAdmissible_radialClass

/-- The value: for the radial field, outward on the sphere of the annulus, which is oriented as
the surface, the pairing is `2`, the Euler number of the sphere, and no other integer. -/
theorem hasChernPairing_sphereCircle_two :
    HasChernPairing SphereCircleModel.orientation lower upper lowerCircles upperCircles annulus
        radialClass 2 ∧
      ∀ k : ℤ, HasChernPairing SphereCircleModel.orientation lower upper lowerCircles upperCircles
        annulus radialClass k → k = 2 := by
  have hd : HasChernPairing.IsDual lower upper lowerCircles upperCircles annulus
      (circlePow 1) := by
    rw [show circlePow 1 = fun p : Space => (p.2 : ℂ) from funext fun p => by simp [circlePow]]
    exact isDual_annulus
  have h : HasChernPairing SphereCircleModel.orientation lower upper lowerCircles upperCircles
      annulus radialClass 2 := by
    refine ⟨SphereCircleModel.frame, SphereCircleModel.isLocalFrameOn_frame, radialField, _, _,
      fun _ => rfl, rfl, contMDiff_radialField, contMDiff_circlePow 1,
      fun p => Circle.norm_coe _, hd, ?_⟩
    rw [FloerAnalysis.SpinAdmissible.degree_circlePow_radialField]
    norm_num
  exact ⟨h, fun k hk => SphereCircleModel.hasChernPairing_unique hk h⟩

/-- The sign of the value: for the radial field, outward on the sphere of the annulus, which is
oriented as the surface, the pairing is positive, as that of an Euler number `2`. -/
theorem hasChernPairing_sphereCircle_pos {k : ℤ}
    (hk : HasChernPairing SphereCircleModel.orientation lower upper lowerCircles upperCircles
      annulus radialClass k) : 0 < k :=
  pos_of_hasChernPairing_annulus_radialClass hk

end SphereCircle

section Finger

open SphereCircleModel Manifold3.SphereCircle FloerAnalysis.SphereCircleFinger

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The diagram with two crossings is a pointed Heegaard diagram of genus one of `S² × S¹`, for
the basepoint outside the bigons and for one in a bigon, and each of its periodic domains has
exactly one value with each class. -/
theorem finger_isPointedHeegaardDiagram :
    Manifold3.IsPointedHeegaardDiagram 1 1 lower upper lowerCircle upperCircle
        (fun _ => outerPoint) ∧
      Manifold3.IsPointedHeegaardDiagram 1 1 lower upper lowerCircle upperCircle
        (fun _ => bigonPoint) ∧
      ∀ (φ : Space → ℤ) (b : Set Space), Manifold3.IsPeriodicDomain (lower ∩ upper)
        (Manifold3.circleSet lowerCircle) (Manifold3.circleSet upperCircle) b φ →
        ∀ s, ∃! k : ℤ, HasChernPairing SphereCircleModel.orientation lower upper lowerCircle
          upperCircle φ s k := by
  refine ⟨isPointedHeegaardDiagram bigons_outerPoint.1,
    isPointedHeegaardDiagram bigons_bigonPoint.1, fun φ b hφ s => ?_⟩
  obtain ⟨a, m, h⟩ := exists_eq_of_isPeriodicDomain hφ
  exact existsUnique_hasChernPairing (isPointedHeegaardDiagram bigons_outerPoint.1)
    SphereCircleModel.isLocalFrameOn_frame (fun _ => rfl)
    (SphereCircleModel.contMDiff_circlePow m).continuous (fun p => Circle.norm_coe _)
    (isDual_circlePow a m h) s

/-- Example with a periodic domain that is not zero and pairs to zero: for the torsion class of
the frame and the basepoint outside the bigons, the diagram with two crossings is weakly and
strongly admissible. -/
theorem isAdmissible_finger_frame :
    (Manifold3.IsPeriodicDomain (lower ∩ upper) (Manifold3.circleSet lowerCircle)
        (Manifold3.circleSet upperCircle) {outerPoint} bigons ∧
      bigons bigonPoint = -1 ∧
      HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle bigons
        SphereCircleModel.frameClass 0) ∧
    IsWeaklyAdmissible SphereCircleModel.orientation lower upper lowerCircle upperCircle
        outerPoint SphereCircleModel.frameClass ∧
      IsStronglyAdmissible SphereCircleModel.orientation lower upper lowerCircle upperCircle
        outerPoint SphereCircleModel.frameClass :=
  ⟨⟨bigons_periodic_pairing.1, bigons_periodic_pairing.2.1, bigons_periodic_pairing.2.2.2⟩,
    isWeaklyAdmissible_frame, isStronglyAdmissible_frame⟩

/-- Lemma 4.12 on that diagram: it is weakly admissible for every class, and with bigons of one
area every periodic domain has area zero, whatever the area of the outer region. -/
theorem isWeaklyAdmissible_finger_all :
    (∀ s, IsWeaklyAdmissible SphereCircleModel.orientation lower upper lowerCircle upperCircle
      outerPoint s) ∧
    ∀ (φ : Space → ℤ) (t : ℝ), Manifold3.IsPeriodicDomain (lower ∩ upper)
      (Manifold3.circleSet lowerCircle) (Manifold3.circleSet upperCircle) {outerPoint} φ →
      (φ bigonPoint : ℝ) + φ (point (-(π / 2)) (-(1 / 2))) + t * φ outerPoint = 0 := by
  refine ⟨fun s φ hφ hne _ => exists_pos_and_neg hφ hne, fun φ t hφ => ?_⟩
  obtain ⟨m, hm⟩ := exists_eq_mul_bigons hφ
  rw [hm _ bigons_bigonPoint.1, hm _ bigons_lowPoint.1, hm _ bigons_outerPoint.1,
    bigons_bigonPoint.2, bigons_lowPoint.2, bigons_outerPoint.2]
  push_cast
  ring

/-- Value: the domain `a` times the surface plus `m` times the difference of the bigons has
pairing `2 m` with the class of the radial field. -/
theorem hasChernPairing_finger_radial (a m : ℤ) {φ : Space → ℤ}
    (hφ : ∀ y ∈ offCircles, φ y = a + m * bigons y) :
    HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle φ
      radialClass (2 * m) :=
  hasChernPairing_radial a m hφ

/-- Example of strong admissibility with positive pairings: with the basepoint in a bigon and
the class of the radial field the diagram is strongly admissible, and it has a periodic domain
of pairing `2`, that is `n = 1`, whose largest multiplicity is `2`; so a bound above `n + 1`
would fail. -/
theorem isStronglyAdmissible_finger_radial :
    IsStronglyAdmissible SphereCircleModel.orientation lower upper lowerCircle upperCircle
        bigonPoint radialClass ∧
      ∃ φ : Space → ℤ, Manifold3.IsPeriodicDomain (lower ∩ upper)
          (Manifold3.circleSet lowerCircle) (Manifold3.circleSet upperCircle) {bigonPoint} φ ∧
        HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle φ
          radialClass 2 ∧ (∃ y ∈ offCircles, φ y = 2) ∧ ∀ y, φ y ≤ 2 :=
  ⟨isStronglyAdmissible_radial_bigonPoint, exists_pairing_two_le_two⟩

/-- Non-example: with the basepoint outside the bigons the difference of the bigons has pairing
two with that class and no multiplicity above one, though the diagram is weakly admissible. -/
theorem not_isStronglyAdmissible_finger_radial :
    IsWeaklyAdmissible SphereCircleModel.orientation lower upper lowerCircle upperCircle
        outerPoint radialClass ∧
      ¬ IsStronglyAdmissible SphereCircleModel.orientation lower upper lowerCircle upperCircle
        outerPoint radialClass :=
  isWeaklyAdmissible_not_isStronglyAdmissible_radial

/-- Non-example: with the basepoint in a bigon it is not weakly admissible for the class of the
frame, so not for every class. -/
theorem not_isWeaklyAdmissible_finger_frame :
    ¬ IsWeaklyAdmissible SphereCircleModel.orientation lower upper lowerCircle upperCircle
      bigonPoint SphereCircleModel.frameClass :=
  not_isWeaklyAdmissible_frame_bigonPoint

end Finger

section Slab

/-- The surface of the splitting by slabs, off the circles, is the two tori. -/
theorem surface_eq :
    (lowerSlab ∩ upperSlab) \ (Manifold3.circleSet noCircles ∪ Manifold3.circleSet noCircles) =
      levelTorus 0 ∪ levelTorus (1 / 2) := by
  simp [Manifold3.circleSet, lowerSlab_inter_upperSlab]

/-- The dual map of the domain `m`. -/
theorem isDual_slabDomain (m : ℤ) :
    HasChernPairing.IsDual lowerSlab upperSlab noCircles noCircles (slabDomain m)
      (torusPhase (Pi.single (2 : Fin 3) m)) := by
  refine ⟨Fin.elim0, Fin.elim0, fun q => m * levelDist q, fun q => -(m * levelDist q),
    ⟨fun i => i.elim0, fun i => i.elim0⟩, ⟨fun i => i.elim0, fun i => i.elim0⟩,
    (continuous_const.mul continuous_levelDist).continuousOn,
    (continuous_const.mul continuous_levelDist).neg.continuousOn,
    fun y hy => (torusPhase_single_eq_exp m).1 hy.1,
    fun y hy => (torusPhase_single_eq_exp m).2 hy.1, fun y hy => ?_⟩
  rw [surface_eq] at hy
  rcases hy with hy | hy
  · have e := levelDist_eq_of_mem (by norm_num) hy
    simp [slabDomain, e]
  · have e := levelDist_eq_of_mem (by norm_num) hy
    simp [slabDomain, e]
    ring

/-- Value: the domain `m` has pairing zero with the class of a coordinate field. -/
theorem hasChernPairing_slab_frame (m : ℤ) :
    HasChernPairing (FlatTorus.orientation 3) lowerSlab upperSlab noCircles noCircles
      (slabDomain m) frameClass 0 := by
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (torusPhase (Pi.single (2 : Fin 3) m)) :=
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)
  refine ⟨torusFrame, isLocalFrameOn_torusFrame, torusFrame 0, _, _, orientation_torusFrame 3,
    rfl, contMDiff_torusFrame 0, hθ, norm_torusPhase _, isDual_slabDomain m, ?_⟩
  rw [degree_of_homologous_frame isLocalFrameOn_torusFrame (orientation_torusFrame 3) hθ
    (norm_torusPhase _) (contMDiff_torusFrame 0)
    (SmoothEulerStructure.isRelativeVectorField_frame isLocalFrameOn_torusFrame 0).2.1 0
    (SmoothEulerStructure.Homologous.of_isRelativeVectorField
      (SmoothEulerStructure.isRelativeVectorField_frame isLocalFrameOn_torusFrame 0))]
  simp

/-- Value: the domain `m` has pairing `4 m` with the class of the pillowcase field: the Euler
number of the plane bundle orthogonal to the field on the level one half is four. -/
theorem hasChernPairing_slab_pillow (m : ℤ) :
    HasChernPairing (FlatTorus.orientation 3) lowerSlab upperSlab noCircles noCircles
      (slabDomain m) pillowClass (4 * m) := by
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (torusPhase (Pi.single (2 : Fin 3) m)) :=
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)
  refine ⟨torusFrame, isLocalFrameOn_torusFrame, SeibergWitten.pillowField, _, _,
    orientation_torusFrame 3, rfl, SeibergWitten.contMDiff_pillowField, hθ, norm_torusPhase _, isDual_slabDomain m,
    ?_⟩
  rw [degree_of_homologous_pillowField isLocalFrameOn_torusFrame (orientation_torusFrame 3) hθ
    (norm_torusPhase _) SeibergWitten.contMDiff_pillowField SeibergWitten.pillowField_ne_zero
    (SmoothEulerStructure.Homologous.of_isRelativeVectorField isRelativeVectorField_pillowField)
    (f₁ := fun q => (m : ℝ) * levelDist q) (f₂ := fun q => -((m : ℝ) * levelDist q))
    (continuous_const.mul continuous_levelDist).continuousOn
    (continuous_const.mul continuous_levelDist).neg.continuousOn
    (fun y hy => (torusPhase_single_eq_exp m).1 hy)
    (fun y hy => (torusPhase_single_eq_exp m).2 hy)]
  rw [levelDist_eq_of_mem (by norm_num) single_mem_levelTorus,
    levelDist_eq_of_mem (by norm_num) zero_mem_levelTorus]
  push_cast
  ring

/-- The value for the pillowcase class is the only one, whatever frame, field and dual map. -/
theorem hasChernPairing_slab_pillow_unique {φ : FlatTorus 3 → ℤ} {k : ℤ}
    (h : HasChernPairing (FlatTorus.orientation 3) lowerSlab upperSlab noCircles noCircles φ
      pillowClass k) : k = 4 * (φ (proj (EuclideanSpace.single 2 (1 / 2 : ℝ))) - φ (proj 0)) := by
  obtain ⟨e, he, u, hu, θ, ho, hs, hus, hθ, hθ1,
    ⟨F₁, F₂, f₁, f₂, -, -, hc₁, hc₂, h₁, h₂, hj⟩, hk⟩ := h
  simp only [iUnion_of_empty, sdiff_empty] at hc₁ hc₂ h₁ h₂
  rw [degree_of_homologous_pillowField he ho hθ hθ1 hus hu.2.1 (Quotient.exact hs) hc₁ hc₂
    (fun q hq => h₁ q hq) (fun q hq => h₂ q hq)] at hk
  rw [hj (proj (EuclideanSpace.single 2 (1 / 2 : ℝ))) (surface_eq ▸ Or.inr single_mem_levelTorus),
    hj (proj 0) (surface_eq ▸ Or.inl zero_mem_levelTorus)] at hk
  have hk' : (k : ℝ) = ((4 * (φ (proj (EuclideanSpace.single 2 (1 / 2 : ℝ))) - φ (proj 0)) : ℤ) : ℝ) := by
    rw [hk]
    push_cast
    ring
  exact_mod_cast hk'

/-- The domain `m` is periodic. -/
theorem isPeriodicDomain_slabDomain (m : ℤ) :
    Manifold3.IsPeriodicDomain (lowerSlab ∩ upperSlab) (Manifold3.circleSet noCircles)
      (Manifold3.circleSet noCircles) {proj 0} (slabDomain m) := by
  refine ⟨fun x hx y hy => ?_, ?_, fun p hp => ?_⟩
  · rw [surface_eq] at hx hy
    have hc : IsPreconnected (levelDist '' connectedComponentIn (levelTorus 0 ∪ levelTorus (1 / 2)) x) :=
      isPreconnected_connectedComponentIn.image _ continuous_levelDist.continuousOn
    have hsub : levelDist '' connectedComponentIn (levelTorus 0 ∪ levelTorus (1 / 2)) x ⊆
        {0, 1 / 2} := by
      rintro _ ⟨q, hq, rfl⟩
      rcases connectedComponentIn_subset _ _ hq with h | h
      · exact Or.inl (levelDist_eq_of_mem (by norm_num) h)
      · exact Or.inr (levelDist_eq_of_mem (by norm_num) h)
    have e := (((toFinite ({0, 1 / 2} : Set ℝ)).subset hsub).countable.isTotallyDisconnected
      _ subset_rfl hc) (mem_image_of_mem _ (mem_connectedComponentIn hx)) (mem_image_of_mem _ hy)
    simp only [slabDomain, e]
  · rintro y rfl
    simp [slabDomain, levelDist_eq_of_mem (by norm_num) zero_mem_levelTorus]
  · simp [Manifold3.circleSet] at hp

/-- For the class of the pillowcase field the slabs are weakly admissible: a domain with pairing
zero is zero. -/
theorem isWeaklyAdmissible_slab_pillow :
    IsWeaklyAdmissible (FlatTorus.orientation 3) lowerSlab upperSlab noCircles noCircles (proj 0)
      pillowClass := by
  rintro φ ⟨hc, hz, -⟩ ⟨y, hy, hne⟩ hk
  rw [surface_eq] at hy hc
  have h0 : φ (proj 0) = 0 := hz (proj 0) rfl
  have hm : φ (proj (EuclideanSpace.single 2 (1 / 2 : ℝ))) = 0 := by
    have := hasChernPairing_slab_pillow_unique hk
    omega
  rcases hy with hy | hy
  · exact absurd ((hc (proj 0) (Or.inl zero_mem_levelTorus) y ((isPreconnected_levelTorus 0
      ).subset_connectedComponentIn zero_mem_levelTorus subset_union_left hy)).trans h0) hne
  · exact absurd ((hc (proj (EuclideanSpace.single 2 (1 / 2 : ℝ))) (Or.inr single_mem_levelTorus) y ((isPreconnected_levelTorus (1 / 2)
      ).subset_connectedComponentIn single_mem_levelTorus subset_union_right hy)).trans hm) hne

/-- Non-example: for the same class they are not strongly admissible, as the domain `1` has
pairing four and no multiplicity above two. -/
theorem not_isStronglyAdmissible_slab_pillow :
    ¬ IsStronglyAdmissible (FlatTorus.orientation 3) lowerSlab upperSlab noCircles noCircles
      (proj 0) pillowClass := by
  intro h
  have hm : slabDomain 1 (proj (EuclideanSpace.single 2 (1 / 2 : ℝ))) = 1 :=
    if_neg (by rw [levelDist_eq_of_mem (by norm_num) single_mem_levelTorus]; norm_num)
  obtain ⟨y, -, hy⟩ := h (slabDomain 1) (isPeriodicDomain_slabDomain 1)
    ⟨proj (EuclideanSpace.single 2 (1 / 2 : ℝ)), surface_eq ▸ Or.inr single_mem_levelTorus, by rw [hm]; exact one_ne_zero⟩ 2
    (by simpa using hasChernPairing_slab_pillow 1)
  simp only [slabDomain] at hy
  split_ifs at hy <;> simp at hy

/-- Non-example: for the class of a coordinate field they are not weakly admissible. -/
theorem not_isWeaklyAdmissible_slab_frame :
    ¬ IsWeaklyAdmissible (FlatTorus.orientation 3) lowerSlab upperSlab noCircles noCircles
      (proj 0) frameClass := by
  intro h
  have hm : slabDomain 1 (proj (EuclideanSpace.single 2 (1 / 2 : ℝ))) = 1 :=
    if_neg (by rw [levelDist_eq_of_mem (by norm_num) single_mem_levelTorus]; norm_num)
  obtain ⟨-, y, -, hy⟩ := h (slabDomain 1) (isPeriodicDomain_slabDomain 1)
    ⟨proj (EuclideanSpace.single 2 (1 / 2 : ℝ)), surface_eq ▸ Or.inr single_mem_levelTorus, by rw [hm]; exact one_ne_zero⟩
    (hasChernPairing_slab_frame 1)
  simp only [slabDomain] at hy
  split_ifs at hy <;> simp at hy

/-- Non-example: nor strongly, as the domain `-1` has pairing zero and no positive
multiplicity. -/
theorem not_isStronglyAdmissible_slab_frame :
    ¬ IsStronglyAdmissible (FlatTorus.orientation 3) lowerSlab upperSlab noCircles noCircles
      (proj 0) frameClass :=
  fun h => not_isWeaklyAdmissible_slab_frame (isWeaklyAdmissible_of_isStronglyAdmissible h)

end Slab

section Helix

/-- The two common points of the arcs. -/
theorem helix_surface_eq :
    (firstHalf ∩ secondHalf) \ (Manifold3.circleSet noCircles ∪ Manifold3.circleSet noCircles) =
      {proj (helix 0), proj (helix (1 / 2))} := by
  simp [Manifold3.circleSet, firstHalf_inter_secondHalf]

/-- Value: the domain `2 w` on the middle point of the loop has pairing `4 w` with the class of
the pillowcase field. -/
theorem hasChernPairing_helix_pillow (w : ℤ) :
    HasChernPairing (FlatTorus.orientation 3) firstHalf secondHalf noCircles noCircles
      (helixDomain (2 * w)) pillowClass (4 * w) := by
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (torusPhase (Pi.single (2 : Fin 3) w)) :=
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)
  have h0 : helixAngle (proj (helix 0)) = 0 := helixAngle_proj_of_le (by norm_num)
  have h2 : helixAngle (proj (helix (1 / 2))) = 1 / 2 := helixAngle_proj_of_le (by norm_num)
  refine ⟨torusFrame, isLocalFrameOn_torusFrame, SeibergWitten.pillowField, _, _,
    orientation_torusFrame 3, rfl, SeibergWitten.contMDiff_pillowField, hθ,
    norm_torusPhase _, ⟨Fin.elim0, Fin.elim0, fun q => 2 * w * helixAngle q, fun q => -(2 * w * helixAngle q),
      ⟨fun i => i.elim0, fun i => i.elim0⟩, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      (continuous_const.mul continuous_helixAngle).continuousOn,
      (continuous_const.mul continuous_helixAngle).neg.continuousOn,
      fun y hy => (torusPhase_single_eq_exp_helix w).1 y hy.1,
      fun y hy => (torusPhase_single_eq_exp_helix w).2 y hy.1, fun y hy => ?_⟩, ?_⟩
  · rw [helix_surface_eq] at hy
    rcases hy with rfl | rfl
    · simp [helixDomain, h0]
    · simp only [helixDomain, h2]
      norm_num
      ring
  · rw [degree_of_homologous_pillowField_helix isLocalFrameOn_torusFrame
      (orientation_torusFrame 3) hθ (norm_torusPhase _) SeibergWitten.contMDiff_pillowField
      SeibergWitten.pillowField_ne_zero
      (SmoothEulerStructure.Homologous.of_isRelativeVectorField isRelativeVectorField_pillowField)
      (f₁ := fun q => 2 * (w : ℝ) * helixAngle q) (f₂ := fun q => -(2 * (w : ℝ) * helixAngle q))
      (continuous_const.mul continuous_helixAngle).continuousOn
      (continuous_const.mul continuous_helixAngle).neg.continuousOn
      (torusPhase_single_eq_exp_helix w).1 (torusPhase_single_eq_exp_helix w).2]
    simp only [h0, h2]
    push_cast
    ring

/-- Non-example: the arcs are not strongly admissible for the class of the pillowcase field, as
the domain `2` has pairing four: a multiplicity equal to `n` is not enough. -/
theorem not_isStronglyAdmissible_helix :
    ¬ IsStronglyAdmissible (FlatTorus.orientation 3) firstHalf secondHalf noCircles noCircles
      (proj (helix 0)) pillowClass := by
  intro h
  have h0 : helixAngle (proj (helix 0)) = 0 := helixAngle_proj_of_le (by norm_num)
  have h2 : helixAngle (proj (helix (1 / 2))) = 1 / 2 := helixAngle_proj_of_le (by norm_num)
  have hφ : Manifold3.IsPeriodicDomain (firstHalf ∩ secondHalf) (Manifold3.circleSet noCircles)
      (Manifold3.circleSet noCircles) {proj (helix 0)} (helixDomain 2) := by
    refine ⟨fun x hx y hy => ?_, ?_, fun p hp => ?_⟩
    · rw [helix_surface_eq] at hx hy
      have hc : IsPreconnected (helixAngle '' connectedComponentIn
          {proj (helix 0), proj (helix (1 / 2))} x) :=
        isPreconnected_connectedComponentIn.image _ continuous_helixAngle.continuousOn
      have hsub : helixAngle '' connectedComponentIn {proj (helix 0), proj (helix (1 / 2))} x ⊆
          {0, 1 / 2} := by
        rintro _ ⟨q, hq, rfl⟩
        rcases connectedComponentIn_subset _ _ hq with rfl | rfl
        · exact Or.inl h0
        · exact Or.inr h2
      have e := (((toFinite ({0, 1 / 2} : Set ℝ)).subset hsub).countable.isTotallyDisconnected
        _ subset_rfl hc) (mem_image_of_mem _ (mem_connectedComponentIn hx))
          (mem_image_of_mem _ hy)
      simp only [helixDomain, e]
    · rintro y rfl
      simp [helixDomain, h0]
    · simp [Manifold3.circleSet] at hp
  obtain ⟨y, -, hy⟩ := h (helixDomain 2) hφ
    ⟨proj (helix (1 / 2)), helix_surface_eq ▸ Or.inr rfl, by simp only [helixDomain, h2]; norm_num⟩ 2
    (by simpa using hasChernPairing_helix_pillow 1)
  simp only [helixDomain] at hy
  split_ifs at hy <;> simp at hy

end Helix

/-- Example: the standard diagram of genus one of the sphere is weakly and strongly admissible
for every class. -/
theorem exists_isAdmissible_sphere :
    ∃ D : AnalyticDiagram (Manifold.sphereOrientation 3), D.genus = 1 ∧
      ∀ s, IsWeaklyAdmissible (Manifold.sphereOrientation 3) D.lowerBody D.upperBody
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (D.inclusion D.basepoint) s ∧
        IsStronglyAdmissible (Manifold.sphereOrientation 3) D.lowerBody D.upperBody
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (D.inclusion D.basepoint) s := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  exact ⟨cliffordDiagram hι, rfl, fun s =>
    ⟨fun φ hφ ⟨y, hy, hne⟩ => absurd (periodicDomain_eq_zero_cliffordDiagram hι φ hφ y hy) hne,
      fun φ hφ ⟨y, hy, hne⟩ => absurd (periodicDomain_eq_zero_cliffordDiagram hι φ hφ y hy) hne⟩⟩

end SpinAdmissibleSanity

end HeegaardFloer
