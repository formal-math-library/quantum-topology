/-
Families of almost complex structures that give all jets of the curves near a given one.
-/
import Canon.Lemmas.BareCurves.ImmersedPoints
import Canon.Lemmas.BareCurves.Jets
import Canon.Lemmas.BareCurves.Linear.SheetForms
import Canon.Lemmas.BareCurves.Templates

/-!
# Templates for jets

The structures near a curve can be moved so that the linearised equation is onto and has solutions
with all first-order jets at finitely many points.

## Main results

* `BareCurves.exists_isOpen_injective_curveDeriv`: the immersed inner points off the threefold.
* `BareCurves.exists_templates_of_injective`: finitely many fields of endomorphisms near such points
  are enough for this, for finitely many compact sets of points.
* `BareCurves.exists_templates`: the same for one compact set, without conditions on the points.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X} {u : BareMap (range i)} {J : u.carrier → EndoField E X}
  {O : Set u.carrier} {W : u.carrier → Set X}

/-- On each open set that meets all components a holomorphic curve has such a set of inner points
where it is immersed and not on the threefold. -/
theorem exists_isOpen_injective_curveDeriv (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hJ : ∀ p, IsAlmostComplexStructure (J p))
    (hJ' : ∀ p, ∀ᶠ q in 𝓝 (p, u.toFun p), J q.1 q.2 = J p q.2)
    (hr : ∀ p m v v', threefoldDeriv (E := E) i m v =
      structureAt (J p) (i m) (threefoldDeriv i m v') → v = 0) (hu : u.IsHolomorphic J)
    (hO : IsOpen O) (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) (hc : IsClosed (range i)) :
    ∃ O' ⊆ O, IsOpen O' ∧ (∀ p, (connectedComponent p ∩ O').Nonempty) ∧ ∀ q ∈ O',
      q ∈ (𝓡∂ 2).interior u.carrier ∧ Function.Injective (curveDeriv (E := E) u.toFun q) ∧
        u.toFun q ∉ range i := by
  refine ⟨{q | q ∈ O ∧ q ∈ (𝓡∂ 2).interior u.carrier ∧
    Function.Injective (curveDeriv (E := E) u.toFun q) ∧ u.toFun q ∉ range i}, fun q hq => hq.1,
      isOpen_iff_mem_nhds.2 fun q hq => ?_, fun p => ?_, fun q hq => hq.2⟩
  · filter_upwards [hO.mem_nhds hq.1, ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds hq.2.1,
      eventually_injective_curveDeriv (P := ℝ) (K := 𝓡∂ 2) (y := fun _ => u.toFun) (e := fun _ => 0)
        (p := id) (q₁ := q) (hu.1.contMDiffAt.comp _ contMDiffAt_snd) hq.2.2.1 contMDiffAt_const
        contMDiffAt_id, (hc.isOpen_compl.preimage u.continuous_toFun).mem_nhds hq.2.2.2]
      with r h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  · obtain ⟨q, hq, h1, h2, h3⟩ := exists_mem_injective_curveDeriv hJ hu hJ' hi hr
      ((BorderedRiemannSurface.isOpen_connectedComponent p).inter hO) (hne p)
    exact ⟨q, hq.1, hq.2, h1, h2, h3⟩

/-- **Templates.** There are finitely many fields `R j` of endomorphisms with support in given
windows such that, when the structure is moved by them on one sheet each, the linearised equation is
onto and all jets at `m s` points occur, for all `m s` points in the compact sets `K s`. -/
theorem exists_templates_of_injective {ι : Type} [Finite ι] [Nonempty ι] {m : ι → ℕ}
    {K : ∀ s, Set (Fin (m s) → u.carrier)} {B : ∀ s, Set (Fin (m s))}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hK : ∀ s, IsCompact (K s))
    (hKB : ∀ s, ∀ Q ∈ K s, Function.Injective Q ∧
      ∀ k, Q k ∈ (𝓡∂ 2).boundary u.carrier ↔ k ∈ B s)
    (hJ : ∀ p, IsAlmostComplexStructure (J p))
    (hJ' : ∀ p, ∀ᶠ q in 𝓝 (p, u.toFun p), J q.1 q.2 = J p q.2)
    (hr : ∀ p m v v', threefoldDeriv (E := E) i m v =
      structureAt (J p) (i m) (threefoldDeriv i m v') → v = 0) (hu : u.IsHolomorphic J)
    (hO : IsOpen O) (hO' : ∀ q ∈ O, q ∈ (𝓡∂ 2).interior u.carrier ∧
      Function.Injective (curveDeriv (E := E) u.toFun q) ∧ u.toFun q ∉ range i)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) (hc : IsClosed (range i))
    (hW : ∀ q ∈ O, IsOpen (W q) ∧ u.toFun q ∈ W q ∧
      InjOn u.toFun (connectedComponentIn (u.toFun ⁻¹' W q) q)) :
    ∃ (N : ℕ) (q : Fin N → u.carrier) (R : Fin N → EndoField E X),
      (∀ j, q j ∈ O ∧ (∀ x, IsSmoothEndoAt (R j) x) ∧
        ∃ C, IsCompact C ∧ C ⊆ W (q j) \ range i ∧ ∀ x ∉ C, R j x = 0) ∧
      ∀ l : Fin N → u.carrier → ℝ, (∀ j p, u.toFun p ∈ W (q j) →
        l j p = (connectedComponentIn (u.toFun ⁻¹' W (q j)) (q j)).indicator 1 p) →
      ∀ J' : P → u.carrier → EndoField E X, J' 0 = J → IsSheetFamily J' 0 u.toFun →
        let J₁ : P × (Fin N → ℝ) → u.carrier → EndoField E X := fun e p x =>
          let a : E →L[ℝ] E := 1 + ∑ j, (e.2 j * l j p) • structureAt (R j) x
          a * structureAt (J' e.1 p) x * Ring.inverse a
        IsSheetFamily J₁ 0 u.toFun ∧ J₁ 0 = J ∧ IsOntoFor i J₁ 0 u.toFun ∧
          ∀ s, ∀ Q ∈ K s, HasJets i J₁ 0 u.toFun (range Q) := by
  classical
  have := Fintype.ofFinite ι
  choose n h hh honto hjet using fun s =>
    exists_sheetForms_jet hi (hK s) (hKB s) hJ hJ' hr hu hO hne
  -- all these forms in one list
  let e := (Fintype.equivFin (Σ s, Fin (n s))).symm
  have hsum (s) (c : Fin (n s) → ℝ) (p) :
      ∑ j, (Pi.single s c : ∀ s, Fin (n s) → ℝ) (e j).1 (e j).2 • h (e j).1 (e j).2 p =
        ∑ j, c j • h s j p := by
    rw [e.sum_comp fun x => (Pi.single s c : ∀ s, Fin (n s) → ℝ) x.1 x.2 • h x.1 x.2 p,
      Fintype.sum_sigma, Finset.sum_eq_single s (fun s' _ hs => by simp [hs]) (by simp)]
    simp
  obtain ⟨N, q, R, hR, hR'⟩ := exists_templates_forms (P := P) hc hJ hu hO' hW
    (h := fun j => h (e j).1 (e j).2) fun j => hh _ _
  refine ⟨N, q, R, hR, fun l hl J' hJ'0 hJ's => ?_⟩
  obtain ⟨hs, h0, key⟩ := hR' l hl J' hJ'0 hJ's
  refine ⟨hs, h0, fun f hf hfJ => ?_, fun s Q hQ ξ hξ hξQ => ?_⟩
  · obtain ⟨c, ξ, hξ, h1⟩ := honto (Classical.arbitrary ι) f hf fun p b => by rw [hfJ, h0]
    obtain ⟨c', hc'⟩ := key fun j => (Pi.single _ c : ∀ s, Fin (n s) → ℝ) (e j).1 (e j).2
    refine ⟨(0, c'), ξ, hξ, fun p b => ?_⟩
    rw [hc', ← h1, ← hsum]
    simp
  · obtain ⟨c, ζ, hζ, h1, h2⟩ := hjet s Q hQ ξ hξ fun k => by
      rw [← h0, hξQ _ (mem_range_self k)]
    obtain ⟨c', hc'⟩ := key fun j => (Pi.single s c : ∀ s, Fin (n s) → ℝ) (e j).1 (e j).2
    refine ⟨(0, c'), ζ, hζ, fun p b => ?_, forall_mem_range.2 h2⟩
    rw [hc']
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L b) (h1 p)
    rw [← hsum] at h3
    simpa using h3

/-- **Templates.** There are finitely many fields `R j` of endomorphisms with support in given
windows such that, when the structure is moved by them on one sheet each, the linearised equation is
onto and all jets at `m` points occur, for all `m` points in the compact set `K`. -/
theorem exists_templates {m : ℕ} {K : Set (Fin m → u.carrier)} {B : Set (Fin m)}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hK : IsCompact K)
    (hKB : ∀ Q ∈ K, Function.Injective Q ∧ ∀ k, Q k ∈ (𝓡∂ 2).boundary u.carrier ↔ k ∈ B)
    (hJ : ∀ p, IsAlmostComplexStructure (J p))
    (hJ' : ∀ p, ∀ᶠ q in 𝓝 (p, u.toFun p), J q.1 q.2 = J p q.2)
    (hr : ∀ p m v v', threefoldDeriv (E := E) i m v =
      structureAt (J p) (i m) (threefoldDeriv i m v') → v = 0)
    (hu : u.IsHolomorphic J) (hO : IsOpen O) (hne : ∀ p, (connectedComponent p ∩ O).Nonempty)
    (hc : IsClosed (range i)) (hW : ∀ q ∈ O, IsOpen (W q) ∧ u.toFun q ∈ W q ∧
      InjOn u.toFun (connectedComponentIn (u.toFun ⁻¹' W q) q)) :
    ∃ (N : ℕ) (q : Fin N → u.carrier) (R : Fin N → EndoField E X),
      (∀ j, q j ∈ O ∧ (∀ x, IsSmoothEndoAt (R j) x) ∧
        ∃ C, IsCompact C ∧ C ⊆ W (q j) \ range i ∧ ∀ x ∉ C, R j x = 0) ∧
      ∀ l : Fin N → u.carrier → ℝ, (∀ j p, u.toFun p ∈ W (q j) →
        l j p = (connectedComponentIn (u.toFun ⁻¹' W (q j)) (q j)).indicator 1 p) →
      ∀ J' : P → u.carrier → EndoField E X, J' 0 = J → IsSheetFamily J' 0 u.toFun →
        let J₁ : P × (Fin N → ℝ) → u.carrier → EndoField E X := fun e p x =>
          let a : E →L[ℝ] E := 1 + ∑ j, (e.2 j * l j p) • structureAt (R j) x
          a * structureAt (J' e.1 p) x * Ring.inverse a
        IsSheetFamily J₁ 0 u.toFun ∧ IsOntoFor i J₁ 0 u.toFun ∧
          ∀ Q ∈ K, HasJets i J₁ 0 u.toFun (range Q) := by
  obtain ⟨O', hOO, h1, h2, h3⟩ := exists_isOpen_injective_curveDeriv hi hJ hJ' hr hu hO hne hc
  obtain ⟨N, q, R, hR, h⟩ := exists_templates_of_injective (ι := Unit) (P := P) (K := fun _ => K)
    (B := fun _ => B) hi (fun _ => hK) (fun _ => hKB) hJ hJ' hr hu h1 h3 h2 hc
      fun q hq => hW q (hOO hq)
  exact ⟨N, q, R, fun j => ⟨hOO (hR j).1, (hR j).2⟩, fun l hl J' h4 h5 =>
    ⟨(h l hl J' h4 h5).1, (h l hl J' h4 h5).2.2.1, (h l hl J' h4 h5).2.2.2 ()⟩⟩

end BareCurves
