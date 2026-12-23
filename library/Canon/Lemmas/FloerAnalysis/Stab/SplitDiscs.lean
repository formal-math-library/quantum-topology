/-
The counted discs of a split pair of diagrams correspond.
-/
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs.Core
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.Stab.GlueDisk
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs.Basic

/-!
# Discs of a split pair

Let the curves of a surface `S'` be the images of those of `S` together with one pair of curves
in `W`, whose holomorphic discs are constant when their corners are equal, for example curves that
meet once, and let every point outside the image of `S` and outside `W` lie in the
region of a basepoint.  When the structures on the new symmetric product are split on the product
piece and are the complex structure near the divisors of the other points, the orbits of
holomorphic discs counted by the two hat differentials correspond, so the differentials have the
same coefficients.

## Main results

* `FloerAnalysis.Stab.IsSplitAlong.bijOn_image_glueDisk`: the orbits correspond.
* `FloerAnalysis.Stab.IsSplitAlong.single_apply_eq`: equal coefficients.
* `FloerAnalysis.Stab.IsSplitPair.isSplitAlong`: a split pair is such a pair.
-/

open Set Metric SymmetricProductSpace Filter HeegaardFloer

open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Stab

/-- The translates of a disc with values in the tuples of a set have values there. -/
theorem forall_mem_of_isTranslate {S : Type*} [TopologicalSpace S] {d : ℕ} {U : Set S}
    {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z, ∀ p ∈ points (u z), p ∈ U) (h : IsTranslate u v) :
    ∀ z, ∀ p ∈ points (v z), p ∈ U := by
  obtain ⟨r, hr, hv⟩ := h
  intro z
  rw [hv z (diskTranslation r hr z) ((eq_diskTranslation_iff hr z _).1 rfl)]
  exact hu _

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} {x y : SymmetricProductSpace S d}

/-- The class is counted by the hat differential: its only index is one and its only multiplicity
at each basepoint is zero. -/
def IsCounted (a b : Fin d → Set S) (w : Fin k → S)
    (φ : WhitneyClass (torus a) (torus b) x y) : Prop :=
  HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 ∧
    (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
    ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = 0

end Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d k : ℕ}

/-- The data of a diagram on `S` with structures `J` and of a diagram on `S'` with structures `J'`
that is split along the image of `e` and the open set `W` with a pair of new curves `A`, `B`: the
holomorphic discs of the new pair stay in `C`, where the structures on the old factor are `J`, and
are constant when their corners are equal.  This is a local copy of the fields of the imported
`IsSplitAlong`, which the results below use. -/
private structure IsSplitAlongData (e : OpenPartialHomeomorph S S') (W A B C : Set S')
    (a b : Fin d → Set S) (w : Fin k → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (a' b' : Fin (d + 1) → Set S') (w' : Fin k → S')
    (J' : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
  disjoint : Disjoint e.target W
  isOpen : IsOpen W
  lower_new : A ⊆ W
  upper_new : B ⊆ W
  disc : ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, ∀ f : C(closedBall (0 : ℂ) 1, S'), (∀ z, f z ∈ W) →
    IsWhitneyDisk A B p q f →
    (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension f) z) →
      (∀ z, f z ∈ C) ∧ (p = q → ∀ z, f z = p)
  inter_subset : A ∩ B ⊆ C
  lower_source : ∀ i, a i ⊆ e.source
  upper_source : ∀ i, b i ⊆ e.source
  torus_lower : torus a' = torus (Fin.cons A fun i => e '' a i)
  torus_upper : torus b' = torus (Fin.cons B fun i => e '' b i)
  isClosed_lower : ∀ i, IsClosed (a i)
  isClosed_upper : ∀ i, IsClosed (b i)
  isClosed_lower' : ∀ i, IsClosed (a' i)
  isClosed_upper' : ∀ i, IsClosed (b' i)
  w_off : ∀ i j, w i ∉ a j ∧ w i ∉ b j
  w_off' : ∀ i j, w' i ∉ a' j ∧ w' i ∉ b' j
  w_source : ∀ i, w i ∈ e.source
  w_eq : ∀ i, w' i = e (w i)
  standard_w : ∀ i, IsStandardNear J (w i)
  standard_w' : ∀ i, IsStandardNear J' (w' i)
  isAlmostComplexPath : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J
  isAlmostComplexPath' : IsAlmostComplexPath 𝓘(ℝ, Fin (d + 1) → ℂ) J'
  exists_split : ∃ K, IsSplit e W K J' ∧ ∀ q ∈ C, ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ x : SymmetricProductSpace S d, (∀ p ∈ points x, p ∈ e.source) → K s q x = J s x
  neck : ∀ p, p ∉ e.source →
    (∃ i, p ∈ connectedComponentIn (⋃ j, a j ∪ b j)ᶜ (w i)) ∧ IsStandardNear J p
  neck' : ∀ p, p ∉ e.target ∪ W →
    (∃ i, p ∈ connectedComponentIn (⋃ j, a' j ∪ b' j)ᶜ (w' i)) ∧ IsStandardNear J' p

namespace IsSplitAlong

variable {e : OpenPartialHomeomorph S S'} {W A B C : Set S'} {c : S'} {a b : Fin d → Set S}
  {w : Fin k → S} {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {a' b' : Fin (d + 1) → Set S'} {w' : Fin k → S'}
  {J' : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x}
  (h : IsSplitAlong e W A B C a b w J a' b' w' J')

include h

/-- The values of a holomorphic disc of the new tori of multiplicity zero at the basepoints lie
in the product piece. -/
theorem forall_mem_target {x y : SymmetricProductSpace S' (d + 1)}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))}
    (hv : IsWhitneyDisk (torus a') (torus b') x y v)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin (d + 1) → ℂ) J' v)
    (h0 : ∀ i, HasClassMultiplicity SymmetricProductSpace.mk a' b' (w' i)
      (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus a') (torus b') x y) 0) :
    ∀ z, ∀ p ∈ points (v z), p ∈ e.target ∪ W :=
  forall_mem_of_multiplicity_zero h.isClosed_lower' h.isClosed_upper' h.neck' hv hol h0

/-- The values of an old disc of a counted class lie in the domain of `e`. -/
theorem forall_mem_source {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus a) (torus b) x y} (hφ : IsCounted a b w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ) :
    ∀ z, ∀ p ∈ points (u z), p ∈ e.source := by
  obtain ⟨-, hu, rfl, hol⟩ := hu
  exact forall_mem_of_multiplicity_zero h.isClosed_lower h.isClosed_upper h.neck hu hol
    fun i => (hφ.2.2 i 0).2 rfl

variable (hc : c ∈ A ∩ B)

include hc

/-- A glued disc is a Whitney disc of the new tori. -/
theorem isWhitneyDisk {x y : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : ∀ z, ∀ p ∈ points (u z), p ∈ e.source) (hu : IsWhitneyDisk (torus a) (torus b) x y u) :
    IsWhitneyDisk (torus a') (torus b') (gluePoint e (x, c)) (gluePoint e (y, c))
      (glueDisk e c u) := by
  rw [h.torus_lower, h.torus_upper]
  exact isWhitneyDisk_glueDisk hc.1 hc.2 hs hu

omit h hc [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] in
/-- Gluing takes an orbit of translations to the orbit of the glued disc. -/
theorem image_orbit {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : ∀ z, ∀ p ∈ points (u z), p ∈ e.source) :
    glueDisk e c '' {v | IsTranslate u v} = {v | IsTranslate (glueDisk e c u) v} := by
  ext v'
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨r, hr, hr'⟩ := hv
    refine ⟨r, hr, fun z z' hz => ?_⟩
    rw [glueDisk_apply (forall_mem_of_isTranslate hs ⟨r, hr, hr'⟩), glueDisk_apply hs,
      hr' z z' hz]
  · rintro ⟨r, hr, hr'⟩
    have hv : IsTranslate u (u.comp (diskTranslation r hr)) := ⟨r, hr, fun z z' hz => by
      rw [ContinuousMap.comp_apply, (eq_diskTranslation_iff hr z z').2 hz]⟩
    refine ⟨_, hv, ContinuousMap.ext fun z => ?_⟩
    rw [glueDisk_apply (forall_mem_of_isTranslate hs hv), ContinuousMap.comp_apply,
      hr' z _ ((eq_diskTranslation_iff hr z _).1 rfl), glueDisk_apply hs]

variable {x y : SymmetricProductSpace S d}
  (hindex : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (hu : IsWhitneyDisk (torus a) (torus b) x y u)
    (hu' : IsWhitneyDisk (torus a') (torus b') (gluePoint e (x, c)) (gluePoint e (y, c))
      (glueDisk e c u)),
    (∀ z, ∀ p ∈ points (u z), p ∈ e.source) → ∀ μ,
    (HasClassMaslovIndex SymmetricProductSpace.mk a' b'
      (Quot.mk _ ⟨_, hu'⟩ : WhitneyClass (torus a') (torus b') (gluePoint e (x, c))
        (gluePoint e (y, c))) μ ↔
      HasClassMaslovIndex SymmetricProductSpace.mk a b
        (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y) μ))

include hindex

/-- The class of a glued holomorphic disc is counted exactly when the class of the old one is. -/
theorem isCounted_iff {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : ∀ z, ∀ p ∈ points (u z), p ∈ e.source) (hu : IsWhitneyDisk (torus a) (torus b) x y u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hu' : IsWhitneyDisk (torus a') (torus b') (gluePoint e (x, c)) (gluePoint e (y, c))
      (glueDisk e c u))
    (hol' : IsHolomorphicDisk 𝓘(ℝ, Fin (d + 1) → ℂ) J' (glueDisk e c u)) :
    IsCounted a' b' w' (Quot.mk _ ⟨_, hu'⟩ : WhitneyClass (torus a') (torus b')
        (gluePoint e (x, c)) (gluePoint e (y, c))) ↔
      IsCounted a b w (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y) := by
  have hcW : c ∈ W := h.lower_new hc.1
  have key : ∀ i z, w' i ∈ points (glueDisk e c u z) ↔ w i ∈ points (u z) := fun i z => by
    rw [h.w_eq, glueDisk_apply hs]
    exact mem_points_gluePoint_iff (q := (u z, c)) h.disjoint ⟨hs z, hcW⟩ (h.w_source i)
  unfold IsCounted
  refine and_congr (hindex u hu hu' hs 1)
    (and_congr (forall_congr' fun μ => imp_congr_left (hindex u hu hu' hs μ)) ?_)
  constructor
  · intro hn i n
    have hz : HasClassMultiplicity SymmetricProductSpace.mk a b (w i)
        (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y) 0 :=
      hasClassMultiplicity_zero_of_notMem_points hu fun z hz =>
        notMem_points_of_multiplicity_zero (fun j => (h.w_off' i j).1) (fun j => (h.w_off' i j).2)
          (h.standard_w' i) hu' hol' ((hn i 0).2 rfl) z ((key i z).2 hz)
    exact ⟨fun hm => DiagramClasses.hasClassMultiplicity_unique (fun j => (h.w_off i j).1)
      (fun j => (h.w_off i j).2) hm hz, fun he => he ▸ hz⟩
  · intro hn i n
    have hz : HasClassMultiplicity SymmetricProductSpace.mk a' b' (w' i)
        (Quot.mk _ ⟨_, hu'⟩ : WhitneyClass (torus a') (torus b') (gluePoint e (x, c))
          (gluePoint e (y, c))) 0 :=
      hasClassMultiplicity_zero_of_notMem_points hu' fun z hz =>
        notMem_points_of_multiplicity_zero (fun j => (h.w_off i j).1) (fun j => (h.w_off i j).2)
          (h.standard_w i) hu hol ((hn i 0).2 rfl) z ((key i z).1 hz)
    exact ⟨fun hm => DiagramClasses.hasClassMultiplicity_unique (fun j => (h.w_off' i j).1)
      (fun j => (h.w_off' i j).2) hm hz, fun he => he ▸ hz⟩

/-- **The orbits of the counted discs correspond**: gluing the new crossing is a bijection of
them. -/
theorem bijOn_image_glueDisk (hx : x ∈ torus a) (hy : y ∈ torus a) :
    BijOn (fun O => glueDisk e c '' O)
      {O | ∃ φ, IsCounted a b w φ ∧
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ}
      {O | ∃ φ, IsCounted a' b' w' φ ∧
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin (d + 1) → ℂ) J' (torus a') (torus b')
          (gluePoint e (x, c)) (gluePoint e (y, c)) φ} := by
  have hcW : c ∈ W := h.lower_new hc.1
  obtain ⟨K, hK, hKc⟩ := h.exists_split
  have hglue : ∀ {u}, (∀ z, ∀ p ∈ points (u z), p ∈ e.source) →
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
      IsHolomorphicDisk 𝓘(ℝ, Fin (d + 1) → ℂ) J' (glueDisk e c u) := fun hs hol =>
    isHolomorphicDisk_glueDisk h.contMDiffOn h.contMDiffOn_symm hK hcW
      (hKc c (h.inter_subset hc)) hs hol
  refine ⟨?_, ?_, ?_⟩
  · rintro - ⟨φ, hφ, u, hu, rfl⟩
    have hs := h.forall_mem_source hφ hu
    obtain ⟨-, hu, rfl, hol⟩ := hu
    exact ⟨_, (h.isCounted_iff hc hindex hs hu hol (h.isWhitneyDisk hc hs hu) (hglue hs hol)).2 hφ,
      glueDisk e c u, ⟨h.isAlmostComplexPath', _, rfl, hglue hs hol⟩, image_orbit hs⟩
  · rintro - ⟨φ, hφ, u, hu, rfl⟩ - ⟨ψ, hψ, v, hv, rfl⟩ heq
    have hsu := h.forall_mem_source hφ hu
    have hsv := h.forall_mem_source hψ hv
    refine Subset.antisymm (fun f hf => ?_) fun f hf => ?_
    · obtain ⟨g, hg, hgf⟩ := (Set.ext_iff.1 heq (glueDisk e c f)).1 ⟨f, hf, rfl⟩
      exact glueDisk_injective h.disjoint hcW (forall_mem_of_isTranslate hsv hg)
        (forall_mem_of_isTranslate hsu hf) hgf ▸ hg
    · obtain ⟨g, hg, hgf⟩ := (Set.ext_iff.1 heq (glueDisk e c f)).2 ⟨f, hf, rfl⟩
      exact glueDisk_injective h.disjoint hcW (forall_mem_of_isTranslate hsu hg)
        (forall_mem_of_isTranslate hsv hf) hgf ▸ hg
  · rintro - ⟨φ, hφ, v, ⟨-, hv, rfl, hol⟩, rfl⟩
    have hmem := h.forall_mem_target hv hol fun i => (hφ.2.2 i 0).2 rfl
    have hv' : IsWhitneyDisk (torus (Fin.cons A fun i => e '' a i))
        (torus (Fin.cons B fun i => e '' b i)) (gluePoint e (x, c)) (gluePoint e (y, c)) v := by
      rw [← h.torus_lower, ← h.torus_upper]; exact hv
    obtain ⟨u, e₂, hu, hu₂, hcomp⟩ := exists_isComponents h.contMDiffOn h.contMDiffOn_symm hK
      h.disjoint h.isOpen h.lower_new h.upper_new hc.1 hc.1 h.lower_source h.upper_source hx hy
      hv' hol hmem
    have hconst := (h.disc c hc c hc e₂ (fun z => (hcomp.mem_piece z).2) hu₂
      hcomp.mdifferentiableAt).2 rfl
    have hol₁ : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u := hcomp.isHolomorphicDisk_old
      fun z s hs x hx => by rw [hconst z]; exact hKc c (h.inter_subset hc) s hs x hx
    have hs : ∀ z, ∀ p ∈ points (u z), p ∈ e.source := fun z => (hcomp.mem_piece z).1
    obtain rfl : glueDisk e c u = v := ContinuousMap.ext fun z => by
      rw [glueDisk_apply hs, hcomp.eq_gluePoint, hconst]
    exact ⟨{f | IsTranslate u f}, ⟨_, (h.isCounted_iff hc hindex hs hu hol₁ hv hol).1 hφ, u,
      ⟨h.isAlmostComplexPath, hu, rfl, hol₁⟩, rfl⟩, image_orbit hs⟩

/-- **The hat differentials have the same coefficients** at corresponding generators, when the
counted discs of the old diagram are finite in number. -/
theorem single_apply_eq [Finite ↥(torus a ∩ torus b)] [Finite ↥(torus a' ∩ torus b')]
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b)
    (hx' : gluePoint e (x, c) ∈ torus a' ∩ torus b')
    (hy' : gluePoint e (y, c) ∈ torus a' ∩ torus b')
    (hfin : Finite (Σ φ : {φ : WhitneyClass (torus a) (torus b) x y // IsCounted a b w φ},
      unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ.1)) :
    hatFloerDifferential SymmetricProductSpace.mk a' b' w' w' J'
        (Finsupp.single ⟨gluePoint e (x, c), hx'⟩ 1) ⟨gluePoint e (y, c), hy'⟩ =
      hatFloerDifferential SymmetricProductSpace.mk a b w w J
        (Finsupp.single ⟨x, hx⟩ 1) ⟨y, hy⟩ := by
  obtain ⟨f⟩ := nonempty_sigma_equiv (J := J)
    (IsCounted a b w : WhitneyClass (torus a) (torus b) x y → Prop)
  obtain ⟨g⟩ := nonempty_sigma_equiv (J := J')
    (IsCounted a' b' w' : WhitneyClass (torus a') (torus b') (gluePoint e (x, c))
      (gluePoint e (y, c)) → Prop)
  have F := f.trans ((h.bijOn_image_glueDisk hc hindex hx.1 hy.1).equiv.trans g.symm)
  have hfin' := Finite.of_equiv _ F
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  have : Finite
      ↥(torus.model SymmetricProductSpace.mk a' ∩ torus.model SymmetricProductSpace.mk b') :=
    ‹Finite ↥(torus a' ∩ torus b')›
  refine (HatDifferential.single_apply (q := SymmetricProductSpace.mk) (a := a') (b := b')
    (w := w') (J := J') ⟨_, hx'⟩ ⟨_, hy'⟩).trans ?_
  refine Eq.trans ?_ (HatDifferential.single_apply (q := SymmetricProductSpace.mk) (a := a)
    (b := b) (w := w) (J := J) ⟨x, hx⟩ ⟨y, hy⟩).symm
  exact (HatDifferential.diskCount_eq_natCard hfin').trans
    ((congrArg Nat.cast (Nat.card_congr F.symm)).trans
      (HatDifferential.diskCount_eq_natCard hfin).symm)

end IsSplitAlong

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [Nonempty S'] in
/-- Curves with one crossing and a thin connected punctured piece carry only constant discs. -/
theorem disc_of_punctured {W A B : Set S'} {c : S'} (hAB : A ∩ B = {c})
    (hint : interior (A ∪ B) = ∅) (hconn : IsPreconnected (W \ (A ∪ B)))
    (hcpt : ∀ C ⊆ W, IsCompact C → ¬ W \ (A ∪ B) ⊆ C) :
    ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, ∀ f : C(closedBall (0 : ℂ) 1, S'), (∀ z, f z ∈ W) →
      IsWhitneyDisk A B p q f →
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension f) z) →
        (∀ z, f z ∈ ({c} : Set S')) ∧ (p = q → ∀ z, f z = p) := by
  intro p hp q _ f hf hw hol
  rw [hAB, mem_singleton_iff] at hp
  subst hp
  have := eq_const_of_mapsTo_punctured hint hconn hcpt hf hw hol
  exact ⟨this, fun _ => this⟩

namespace IsSplitPair

variable {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'} {a b : Fin d → Set S}
  {w : Fin k → S} {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {a' b' : Fin (d + 1) → Set S'} {w' : Fin k → S'}
  {J' : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x}
  (h : IsSplitPair e W A B c a b w J a' b' w' J')

include h

/-- A split pair is split along its one crossing. -/
theorem isSplitAlong : IsSplitAlong e W A B {c} a b w J a' b' w' J' where
  __ := h
  inter_subset := h.inter_eq.le
  disc := disc_of_punctured h.inter_eq h.interior_eq h.isPreconnected h.not_subset_compact
  exists_split := by
    obtain ⟨K, hK, hKc⟩ := h.exists_split
    exact ⟨K, hK, fun q hq => (mem_singleton_iff.1 hq).symm ▸ hKc⟩

end IsSplitPair

end FloerAnalysis.Stab
