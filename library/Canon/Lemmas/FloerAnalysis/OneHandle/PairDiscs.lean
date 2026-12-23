/-
The counted discs of a diagram split along two curves with two crossings.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs
import Canon.Lemmas.FloerAnalysis.TR.TranslationAction
import Mathlib.Topology.Separation.Connected

/-!
# A summand with two crossings

Let a diagram be split along a pair of new curves with the two crossings `θ`, `θ'`, such that the
holomorphic discs of the pair are constant or run from `θ` to `θ'`.  Then no counted disc runs
from a generator with `θ'` to one with `θ`.  Let a holomorphic involution of the new piece keep
the two curves, fix the crossings and have finitely many fixed points.  It acts freely on the
orbits of the counted discs from a generator with `θ` to one with `θ'`, so their number is even.

## Main definitions

* `FloerAnalysis.OneHandle.IsTwoPointPair`: such a pair.
* `FloerAnalysis.OneHandle.turnDisk`: the image of a disc under the involution.

## Main results

* `FloerAnalysis.OneHandle.IsTwoPointPair.single_apply_top_bottom`: the even coefficients.
* `FloerAnalysis.OneHandle.IsTwoPointPair.single_apply_bottom_top`: the empty coefficients.
-/

open Set Metric SymmetricProductSpace Filter HeegaardFloer

open scoped Manifold ContDiff Topology

namespace FloerAnalysis.OneHandle

open Stab

section Turn

variable {S' : Type*} [TopologicalSpace S'] {n : ℕ}

/-- The disc with the image under `h` of every point of every value; it is the disc itself when a
value has a point outside the domain of `h`. -/
noncomputable def turnDisk (h : OpenPartialHomeomorph S' S')
    (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' n)) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' n) :=
  open Classical in
  if hv : ∀ z, v z ∈ (mapPoints n h).source then
    ⟨fun z => mapPoints n h (v z),
      (mapPoints n h).continuousOn.comp_continuous v.continuous hv⟩
  else v

/-- The values of the turned disc. -/
theorem turnDisk_apply {h : OpenPartialHomeomorph S' S'}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' n)}
    (hv : ∀ z, v z ∈ (mapPoints n h).source) (z : closedBall (0 : ℂ) 1) :
    turnDisk h v z = mapPoints n h (v z) := by
  rw [turnDisk, dif_pos hv]
  rfl

/-- Turning takes an orbit of translations to the orbit of the turned disc. -/
theorem image_turnDisk_orbit {h : OpenPartialHomeomorph S' S'}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' n)}
    (hv : ∀ z, v z ∈ (mapPoints n h).source) :
    turnDisk h '' {f | IsTranslate v f} = {f | IsTranslate (turnDisk h v) f} := by
  ext f'
  constructor
  · rintro ⟨f, ⟨r, hr, hr'⟩, rfl⟩
    refine ⟨r, hr, fun z z' hz => ?_⟩
    rw [turnDisk_apply (forall_mem_of_isTranslate (U := h.source) hv ⟨r, hr, hr'⟩),
      turnDisk_apply hv, hr' z z' hz]
  · rintro ⟨r, hr, hr'⟩
    have hf : IsTranslate v (v.comp (diskTranslation r hr)) := ⟨r, hr, fun z z' hz => by
      rw [ContinuousMap.comp_apply, (eq_diskTranslation_iff hr z z').2 hz]⟩
    refine ⟨_, hf, ContinuousMap.ext fun z => ?_⟩
    rw [turnDisk_apply (forall_mem_of_isTranslate (U := h.source) hv hf),
      ContinuousMap.comp_apply, hr' z _ ((eq_diskTranslation_iff hr z _).1 rfl),
      turnDisk_apply hv]

/-- A finite type with an involution free of fixed points has an even number of elements. -/
theorem natCard_cast_eq_zero_of_involutive {α : Type*} [Finite α] {f : α → α}
    (hf : Function.Involutive f) (hfree : ∀ a, f a ≠ a) : (Nat.card α : ZMod 2) = 0 := by
  have := Fintype.ofFinite α
  have h := Finset.sum_involution (s := Finset.univ) (f := fun _ : α => (1 : ZMod 2))
    (fun a _ => f a) (fun _ _ => by decide) (fun a _ _ => hfree a) (fun _ _ => Finset.mem_univ _)
    fun a _ => hf a
  simpa [Nat.card_eq_fintype_card] using h

end Turn

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d k : ℕ}

/-- A turn of the new piece: a holomorphic involution `h` of `W`, the identity on the old piece,
that keeps `A`, `B` and `C`, fixes the two crossings and has finitely many fixed points in `W`. -/
structure IsTurn (h : OpenPartialHomeomorph S' S') (e : OpenPartialHomeomorph S S')
    (W A B C : Set S') (θ θ' : S') : Prop where
  source_eq : h.source = e.target ∪ W
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω h h.source
  apply_old : ∀ p ∈ e.target, h p = p
  mapsTo_piece : MapsTo h W W
  mapsTo_lower : MapsTo h A A
  mapsTo_upper : MapsTo h B B
  mapsTo_core : MapsTo h C C
  apply_apply : ∀ p ∈ W, h (h p) = p
  apply_top : h θ = θ
  apply_bottom : h θ' = θ'
  finite_fixed : {p ∈ W | h p = p}.Finite

/-- The data of a diagram split along a pair of curves with the two crossings `θ`, `θ'` whose
holomorphic discs do not run from `θ'` to `θ`. -/
structure IsTwoPointPair (e : OpenPartialHomeomorph S S') (W A B C : Set S') (θ θ' : S')
    (a b : Fin d → Set S) (w : Fin k → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (a' b' : Fin (d + 1) → Set S') (w' : Fin k → S')
    (J' : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x) :
    Prop extends IsSplitAlong e W A B C a b w J a' b' w' J' where
  inter_eq : A ∩ B = {θ, θ'}
  ne : θ ≠ θ'
  no_disc : ∀ f : C(closedBall (0 : ℂ) 1, S'), (∀ z, f z ∈ W) → IsWhitneyDisk A B θ' θ f →
    ¬ ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension f) z

namespace IsTwoPointPair

variable {e : OpenPartialHomeomorph S S'} {W A B C : Set S'} {θ θ' : S'} {a b : Fin d → Set S}
  {w : Fin k → S} {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {a' b' : Fin (d + 1) → Set S'} {w' : Fin k → S'}
  {J' : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x}
  (hp : IsTwoPointPair e W A B C θ θ' a b w J a' b' w' J')

include hp

theorem top_mem : θ ∈ A ∩ B := hp.inter_eq ▸ mem_insert _ _

theorem bottom_mem : θ' ∈ A ∩ B := hp.inter_eq ▸ mem_insert_of_mem _ rfl

/-- The components of a counted disc between generators with crossings of the pair. -/
theorem exists_components {x y : SymmetricProductSpace S d} {p q : S'} (hpA : p ∈ A)
    (hqA : q ∈ A) (hx : x ∈ torus a) (hy : y ∈ torus a)
    {φ : WhitneyClass (torus a') (torus b') (gluePoint e (x, p)) (gluePoint e (y, q))}
    (hφ : IsCounted a' b' w' φ) {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin (d + 1) → ℂ) J' (torus a') (torus b') (gluePoint e (x, p))
      (gluePoint e (y, q)) φ) :
    ∃ K, (IsSplit e W K J' ∧ ∀ r ∈ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : SymmetricProductSpace S d,
        (∀ t ∈ points z, t ∈ e.source) → K s r z = J s z) ∧
      ∃ u₁ e₂, IsWhitneyDisk A B p q e₂ ∧ IsComponents e W K u₁ e₂ v := by
  obtain ⟨-, hw, rfl, hol⟩ := hv
  obtain ⟨K, hK, hKC⟩ := hp.exists_split
  have hmem := hp.forall_mem_target hw hol fun i => (hφ.2.2 i 0).2 rfl
  have hw' := hw
  rw [hp.torus_lower, hp.torus_upper] at hw'
  obtain ⟨u₁, e₂, -, h2, hc⟩ := exists_isComponents hp.contMDiffOn hp.contMDiffOn_symm hK
    hp.disjoint hp.isOpen hp.lower_new hp.upper_new hpA hqA hp.lower_source hp.upper_source hx hy
    hw' hol hmem
  exact ⟨K, ⟨hK, hKC⟩, u₁, e₂, h2, hc⟩

/-- **No coefficient from the bottom to the top.** -/
theorem single_apply_bottom_top [Finite ↥(torus a' ∩ torus b')]
    {x y : SymmetricProductSpace S d} (hx : x ∈ torus a) (hy : y ∈ torus a)
    (hx' : gluePoint e (x, θ') ∈ torus a' ∩ torus b')
    (hy' : gluePoint e (y, θ) ∈ torus a' ∩ torus b') :
    hatFloerDifferential SymmetricProductSpace.mk a' b' w' w' J'
        (Finsupp.single ⟨gluePoint e (x, θ'), hx'⟩ 1) ⟨gluePoint e (y, θ), hy'⟩ = 0 := by
  have : Finite
      ↥(torus.model SymmetricProductSpace.mk a' ∩ torus.model SymmetricProductSpace.mk b') :=
    ‹Finite ↥(torus a' ∩ torus b')›
  refine (HatDifferential.single_apply (q := SymmetricProductSpace.mk) (a := a') (b := b')
    (w := w') (J := J') ⟨_, hx'⟩ ⟨_, hy'⟩).trans ?_
  by_contra h0
  obtain ⟨φ, h1, h2, O, v, hv, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h0
  obtain ⟨K, -, u₁, e₂, he₂, hc⟩ :=
    hp.exists_components hp.bottom_mem.1 hp.top_mem.1 hx hy ⟨h1, h2⟩ hv
  exact hp.no_disc e₂ (fun z => (hc.mem_piece z).2) he₂ hc.mdifferentiableAt

variable {h : OpenPartialHomeomorph S' S'} (ht : IsTurn h e W A B C θ θ')

include ht

omit [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S] [RiemannSurface S'] [Nonempty S']
  hp in
/-- Turning a glued tuple turns the added point. -/
theorem mapPoints_gluePoint {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W) :
    mapPoints (d + 1) h (gluePoint e q) = gluePoint e (q.1, h q.2) := by
  obtain ⟨q, r⟩ := q
  obtain ⟨s, rfl⟩ := SymmetricProductSpace.mk_surjective q
  show SymmetricProductSpace.map h (gluePoint e (SymmetricProductSpace.mk s, r)) = _
  rw [gluePoint_mk, gluePoint_mk, map_mk]
  congr 1
  funext i
  refine i.cases (by simp) fun j => ?_
  simpa using ht.apply_old _ (e.map_source (hq.1 _ (mem_points_mk.2 ⟨j, rfl⟩)))

variable {x y : SymmetricProductSpace S d}

/-- The turned disc of a counted disc from the top to the bottom is one, and it is not a
translate of the disc. -/
theorem turnDisk_spec (hx : x ∈ torus a) (hy : y ∈ torus a)
    (hindex : ∀ (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1)))
      (hv : IsWhitneyDisk (torus a') (torus b') (gluePoint e (x, θ)) (gluePoint e (y, θ')) v)
      (hv' : IsWhitneyDisk (torus a') (torus b') (gluePoint e (x, θ)) (gluePoint e (y, θ'))
        (turnDisk h v)),
      (∀ z, v z ∈ (mapPoints (d + 1) h).source) → ∀ μ,
      (HasClassMaslovIndex SymmetricProductSpace.mk a' b'
        (Quot.mk _ ⟨_, hv'⟩ : WhitneyClass (torus a') (torus b') (gluePoint e (x, θ))
          (gluePoint e (y, θ'))) μ ↔
        HasClassMaslovIndex SymmetricProductSpace.mk a' b'
          (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus a') (torus b') (gluePoint e (x, θ))
            (gluePoint e (y, θ'))) μ))
    {φ : WhitneyClass (torus a') (torus b') (gluePoint e (x, θ)) (gluePoint e (y, θ'))}
    (hφ : IsCounted a' b' w' φ) {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin (d + 1) → ℂ) J' (torus a') (torus b') (gluePoint e (x, θ))
      (gluePoint e (y, θ')) φ) :
    (∀ z, v z ∈ (mapPoints (d + 1) h).source) ∧ turnDisk h (turnDisk h v) = v ∧
      ¬ IsTranslate v (turnDisk h v) ∧ ∃ ψ, IsCounted a' b' w' ψ ∧
        turnDisk h v ∈ moduliSpace 𝓘(ℝ, Fin (d + 1) → ℂ) J' (torus a') (torus b')
          (gluePoint e (x, θ)) (gluePoint e (y, θ')) ψ := by
  obtain ⟨K, ⟨hK, hKC⟩, u₁, e₂, he₂, hc⟩ :=
    hp.exists_components hp.top_mem.1 hp.bottom_mem.1 hx hy hφ hv
  obtain ⟨-, hv, rfl, hol⟩ := hv
  have hmem := hp.forall_mem_target hv hol fun i => (hφ.2.2 i 0).2 rfl
  have hsrc : ∀ z, v z ∈ (mapPoints (d + 1) h).source := fun z r hr =>
    ht.source_eq.symm ▸ hmem z r hr
  have hturn : ∀ z, turnDisk h v z = gluePoint e (u₁ z, h (e₂ z)) := fun z => by
    rw [turnDisk_apply hsrc, hc.eq_gluePoint, mapPoints_gluePoint ht (hc.mem_piece z)]
  have hmem₂ : ∀ z, (u₁ z, h (e₂ z)) ∈ piece d e W := fun z =>
    ⟨(hc.mem_piece z).1, ht.mapsTo_piece (hc.mem_piece z).2⟩
  have hsrc₂ : ∀ z, turnDisk h v z ∈ (mapPoints (d + 1) h).source := fun z r hr => by
    rw [hturn, points_gluePoint, Multiset.mem_cons, Multiset.mem_map] at hr
    rw [ht.source_eq]
    rcases hr with rfl | ⟨r', hr', rfl⟩
    · exact Or.inr (hmem₂ z).2
    · exact Or.inl (e.map_source ((hmem₂ z).1 r' hr'))
  -- the Whitney disc
  have himage : ∀ {a₀ : Fin d → Set S} {A₀ : Set S'}, (∀ i, a₀ i ⊆ e.source) → A₀ ⊆ W →
      MapsTo h A₀ A₀ → ∀ z, v z ∈ torus (Fin.cons A₀ fun i => e '' a₀ i) →
      turnDisk h v z ∈ torus (Fin.cons A₀ fun i => e '' a₀ i) := by
    intro a₀ A₀ ha₀ hA₀ hm z hz
    rw [turnDisk_apply hsrc]
    rw [torus_cons] at hz ⊢
    obtain ⟨⟨s, r⟩, ⟨hs, hr⟩, hsr⟩ := hz
    exact ⟨(s, h r), ⟨hs, hm hr⟩, by
      rw [← hsr, mapPoints_gluePoint ht (mem_piece_of_mem_torus ha₀ hs (hA₀ hr))]⟩
  have hv' : IsWhitneyDisk (torus a') (torus b') (gluePoint e (x, θ)) (gluePoint e (y, θ'))
      (turnDisk h v) := by
    obtain ⟨h1, h2, h3, h4⟩ := hv
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
    · rw [turnDisk_apply hsrc, h1 z hz, mapPoints_gluePoint ht
        (mem_piece_of_mem_torus hp.lower_source hx (hp.lower_new hp.top_mem.1)), ht.apply_top]
    · rw [turnDisk_apply hsrc, h2 z hz, mapPoints_gluePoint ht
        (mem_piece_of_mem_torus hp.lower_source hy (hp.lower_new hp.bottom_mem.1)),
        ht.apply_bottom]
    · have h' := h3 z hz hre
      rw [hp.torus_lower] at h' ⊢
      exact himage hp.lower_source hp.lower_new ht.mapsTo_lower z h'
    · have h' := h4 z hz hre
      rw [hp.torus_upper] at h' ⊢
      exact himage hp.upper_source hp.upper_new ht.mapsTo_upper z h'
  -- the turned disc is holomorphic
  have hcore := (hp.disc θ hp.top_mem θ' hp.bottom_mem e₂ (fun z => (hc.mem_piece z).2) he₂
    hc.mdifferentiableAt).1
  let f₂ : C(closedBall (0 : ℂ) 1, S') := ⟨fun z => h (e₂ z),
    h.continuousOn.comp_continuous e₂.continuous fun z =>
      ht.source_eq.symm ▸ Or.inr (hc.mem_piece z).2⟩
  have hext : diskExtension f₂ = fun z => h (diskExtension e₂ z) := by
    funext z
    simp only [diskExtension]
    split_ifs <;> rfl
  have hcf : IsComponents e W K u₁ f₂ (turnDisk h v) := by
    refine ⟨hmem₂, hturn, fun z hz => ?_, fun z hz => ?_⟩
    all_goals
      have hz' := ball_subset_closedBall hz
      have he : diskExtension e₂ z = e₂ ⟨z, hz'⟩ := by rw [diskExtension, dif_pos hz']
      have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω h (diskExtension e₂ z) := by
        rw [he]
        exact ht.contMDiffOn.contMDiffAt
          (h.open_source.mem_nhds (ht.source_eq.symm ▸ Or.inr (hc.mem_piece _).2))
    · rw [hext]
      exact (hc.contMDiffAt z hz).fst.prodMk
        (((Stab.contMDiffOn_real ht.contMDiffOn).contMDiffAt (h.open_source.mem_nhds (by
          rw [he]; exact ht.source_eq.symm ▸ Or.inr (hc.mem_piece _).2))).comp z
          (hc.contMDiffAt z hz).snd)
    · obtain ⟨h1, h2⟩ := hc.equation z hz
      have hs : ∀ r ∈ points (diskExtension u₁ z), r ∈ e.source := by
        rw [diskExtension, dif_pos hz']
        exact (hc.mem_piece _).1
      have hst := HeegaardFloer.MultiplicityPositive.stripCoordinate_mem_Icc hz
      refine ⟨?_, ?_⟩
      · rw [h1, hKC _ (he ▸ hcore _) _ hst _ hs, hext,
          hKC _ (ht.mapsTo_core (he ▸ hcore _)) _ hst _ hs]
      · have hm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension f₂) z := by
          rw [hext]
          exact MDifferentiableAt.comp z (hd.mdifferentiableAt (by simp))
            (hc.mdifferentiableAt z hz)
        have hI := ModuliTransport.mfderiv_real_smul_I hm (1 : ℂ)
        have e1 : ∀ v : ℂ, ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
            ℂ →L[ℝ] ℂ) v = Complex.I * v := fun _ => rfl
        exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension f₂) z)
          ((e1 1).trans (mul_one _)).symm).trans (hI.trans (e1 _))
  have hol' := hcf.isHolomorphicDisk hp.contMDiffOn hp.contMDiffOn_symm hK
  -- it is counted
  have hcount : IsCounted a' b' w'
      (Quot.mk _ ⟨_, hv'⟩ : WhitneyClass (torus a') (torus b') (gluePoint e (x, θ))
        (gluePoint e (y, θ'))) := by
    refine ⟨(hindex v hv hv' hsrc 1).2 hφ.1,
      fun μ hμ => hφ.2.1 μ ((hindex v hv hv' hsrc μ).1 hμ), fun i n => ?_⟩
    have hz : HasClassMultiplicity SymmetricProductSpace.mk a' b' (w' i)
        (Quot.mk _ ⟨_, hv'⟩ : WhitneyClass (torus a') (torus b') (gluePoint e (x, θ))
          (gluePoint e (y, θ'))) 0 := by
      refine hasClassMultiplicity_zero_of_notMem_points hv' fun z hz => ?_
      refine notMem_points_of_multiplicity_zero (fun j => (hp.w_off' i j).1)
        (fun j => (hp.w_off' i j).2) (hp.standard_w' i) hv hol ((hφ.2.2 i 0).2 rfl) z ?_
      rw [hp.w_eq] at hz ⊢
      rw [hturn, mem_points_gluePoint_iff hp.disjoint (hmem₂ z) (hp.w_source i)] at hz
      rw [hc.eq_gluePoint]
      exact (mem_points_gluePoint_iff hp.disjoint (hc.mem_piece z) (hp.w_source i)).2 hz
    exact ⟨fun hm => DiagramClasses.hasClassMultiplicity_unique (fun j => (hp.w_off' i j).1)
      (fun j => (hp.w_off' i j).2) hm hz, fun he => he ▸ hz⟩
  have hinv : turnDisk h (turnDisk h v) = v := ContinuousMap.ext fun z => by
    rw [turnDisk_apply hsrc₂, hturn, mapPoints_gluePoint ht (hmem₂ z),
      ht.apply_apply _ (hc.mem_piece z).2, hc.eq_gluePoint]
  refine ⟨hsrc, hinv, fun htr => ?_, _, hcount, ?_⟩
  · obtain ⟨r, hr, hr'⟩ := htr
    set τ := -(2 / Real.pi) * Real.artanh r with hτ
    have hτr : turnDisk h v = v.comp (diskShift τ) := by
      ext1 z
      rw [hr' z _ ((eq_diskTranslation_iff hr z _).1 rfl), ContinuousMap.comp_apply, diskShift]
      congr 2
      simp only [τ, shiftParam_artanh hr]
    have h2 : v.comp (diskShift (τ + τ)) = v := by
      refine ContinuousMap.ext fun z => ?_
      have hval := congrArg (fun f => f (diskShift τ z)) hτr
      rw [diskShift_add, ← ContinuousMap.comp_assoc]
      simp only [ContinuousMap.comp_apply] at hval ⊢
      rw [← hval, turnDisk_apply hsrc, show v (diskShift τ z) = turnDisk h v z by
        rw [hτr, ContinuousMap.comp_apply], ← turnDisk_apply hsrc₂, hinv]
    let zm : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
    let zp : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
    have hnc : ∃ z z', v z ≠ v z' := by
      refine ⟨zm, zp, fun he => hp.ne ?_⟩
      rw [hv.1 zm rfl, hv.2.1 zp rfl] at he
      exact congrArg Prod.snd (injOn_gluePoint hp.disjoint
        (mem_piece_of_mem_torus hp.lower_source hx (hp.lower_new hp.top_mem.1))
        (mem_piece_of_mem_torus hp.lower_source hy (hp.lower_new hp.bottom_mem.1)) he)
    have hτ0 : τ = 0 := by linarith [eq_zero_of_comp_diskShift_eq hnc h2]
    rw [hτ0, diskShift_zero, ContinuousMap.comp_id] at hτr
    have hfix : ∀ z, e₂ z ∈ {p ∈ W | h p = p} := fun z => by
      refine ⟨(hc.mem_piece z).2, ?_⟩
      have hz := congrArg (fun f => f z) hτr
      simp only [hturn, hc.eq_gluePoint] at hz
      exact congrArg Prod.snd (injOn_gluePoint hp.disjoint (hmem₂ z) (hc.mem_piece z) hz)
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    refine IsPreconnected.infinite_of_nontrivial (isPreconnected_range e₂.continuous)
      ⟨e₂ zm, mem_range_self zm, e₂ zp, mem_range_self zp, fun he => hp.ne ?_⟩
      (ht.finite_fixed.subset (range_subset_iff.2 hfix))
    rw [← he₂.1 zm rfl, ← he₂.2.1 zp rfl, he]
  · exact ⟨hp.isAlmostComplexPath', hv', rfl, hol'⟩

/-- **The coefficients from the top to the bottom are even**, when the discs are finite in
number. -/
theorem single_apply_top_bottom [Finite ↥(torus a' ∩ torus b')]
    (hx : x ∈ torus a) (hy : y ∈ torus a)
    (hx' : gluePoint e (x, θ) ∈ torus a' ∩ torus b')
    (hy' : gluePoint e (y, θ') ∈ torus a' ∩ torus b')
    (hindex : ∀ (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1)))
      (hv : IsWhitneyDisk (torus a') (torus b') (gluePoint e (x, θ)) (gluePoint e (y, θ')) v)
      (hv' : IsWhitneyDisk (torus a') (torus b') (gluePoint e (x, θ)) (gluePoint e (y, θ'))
        (turnDisk h v)),
      (∀ z, v z ∈ (mapPoints (d + 1) h).source) → ∀ μ,
      (HasClassMaslovIndex SymmetricProductSpace.mk a' b'
        (Quot.mk _ ⟨_, hv'⟩ : WhitneyClass (torus a') (torus b') (gluePoint e (x, θ))
          (gluePoint e (y, θ'))) μ ↔
        HasClassMaslovIndex SymmetricProductSpace.mk a' b'
          (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus a') (torus b') (gluePoint e (x, θ))
            (gluePoint e (y, θ'))) μ))
    (hfin : Finite (Σ φ : {φ : WhitneyClass (torus a') (torus b') (gluePoint e (x, θ))
        (gluePoint e (y, θ')) // IsCounted a' b' w' φ},
      unparametrizedModuli 𝓘(ℝ, Fin (d + 1) → ℂ) J' (torus a') (torus b')
        (gluePoint e (x, θ)) (gluePoint e (y, θ')) φ.1)) :
    hatFloerDifferential SymmetricProductSpace.mk a' b' w' w' J'
        (Finsupp.single ⟨gluePoint e (x, θ), hx'⟩ 1) ⟨gluePoint e (y, θ'), hy'⟩ = 0 := by
  have : Finite
      ↥(torus.model SymmetricProductSpace.mk a' ∩ torus.model SymmetricProductSpace.mk b') :=
    ‹Finite ↥(torus a' ∩ torus b')›
  refine (HatDifferential.single_apply (q := SymmetricProductSpace.mk) (a := a') (b := b')
    (w := w') (J := J') ⟨_, hx'⟩ ⟨_, hy'⟩).trans ?_
  refine (HatDifferential.diskCount_eq_natCard hfin).trans ?_
  obtain ⟨F⟩ := nonempty_sigma_equiv (J := J')
    (IsCounted a' b' w' : WhitneyClass (torus a') (torus b') (gluePoint e (x, θ))
      (gluePoint e (y, θ')) → Prop)
  have := Finite.of_equiv _ F
  refine (congrArg Nat.cast (Nat.card_congr F)).trans ?_
  set X := {O | ∃ φ, IsCounted a' b' w' φ ∧
    O ∈ unparametrizedModuli 𝓘(ℝ, Fin (d + 1) → ℂ) J' (torus a') (torus b')
      (gluePoint e (x, θ)) (gluePoint e (y, θ')) φ}
  have hstep : ∀ O ∈ X, turnDisk h '' O ∈ X ∧ turnDisk h '' (turnDisk h '' O) = O ∧
      turnDisk h '' O ≠ O := by
    rintro O ⟨φ, hφ, v, hv, rfl⟩
    obtain ⟨hsrc, hinv, hfree, ψ, hψ, hv'⟩ := hp.turnDisk_spec ht hx hy hindex hφ hv
    obtain ⟨hsrc', -⟩ := hp.turnDisk_spec ht hx hy hindex hψ hv'
    rw [image_turnDisk_orbit hsrc]
    refine ⟨⟨ψ, hψ, _, hv', rfl⟩, by rw [image_turnDisk_orbit hsrc', hinv], fun he => hfree ?_⟩
    have hmem : turnDisk h v ∈ {f | IsTranslate (turnDisk h v) f} := ⟨0, by simp, fun z z' hz => by
      congr 1
      exact Subtype.ext (by simpa using hz.symm)⟩
    rwa [he] at hmem
  refine natCard_cast_eq_zero_of_involutive
    (f := fun O : X => (⟨turnDisk h '' O.1, (hstep _ O.2).1⟩ : X))
    (fun O => Subtype.ext (hstep _ O.2).2.1) fun O he => (hstep _ O.2).2.2 ?_
  exact congrArg Subtype.val he

end IsTwoPointPair

end FloerAnalysis.OneHandle
