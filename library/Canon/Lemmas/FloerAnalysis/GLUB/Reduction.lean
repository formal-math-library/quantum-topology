/-
The ends of an index two moduli space from gluing, breaking and charts.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Juxtaposition
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.GLUB.Assembly
import Canon.Lemmas.FloerAnalysis.GLUB.Gap
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient

/-!
# Reduction of the ends theorem

The disks of a moduli space are read through an injective continuous map `e` of the target into a
metric space and the coordinates of the strip.  A pair of disks is gluable when it has two centre
functionals and, for every large `T`, exactly one orbit of disks spliced from it and centred at
`(-T, T)`.  When the orbit space has charts on the line, there are finitely many pairs, all of
them gluable, and every sequence subconverges or breaks along one of them, the orbit space is the
interior of a compact one-manifold whose boundary points are the pairs.

## Main results

* `FloerAnalysis.GLUB.IsGluable`: gluing for one pair of disks.
* `FloerAnalysis.GLUB.exists_compactification_of_pairs`: the reduction for any target and any
  finite family of pairs.
* `FloerAnalysis.GLUB.exists_compactification_of_gluing_data`: the reduction with the boundary
  indexed by the pairs of index one orbits of a pointed diagram, as in the ends theorem.
-/

open Metric Set Filter Topology
open scoped Manifold ContDiff

open HeegaardFloer (IsWhitneyDisk WhitneyClass moduliSpace unparametrizedModuli IsTranslate torus
  IsMaslovIndex)

namespace FloerAnalysis.GLUB

section Curves

variable {X W : Type*} [TopologicalSpace X]

/-- A map of the disk read through `e` in the coordinates of the strip. -/
noncomputable def stripCurve (e : X → W) (u : C(closedBall (0 : ℂ) 1, X)) :
    Icc (0 : ℝ) 1 → ℝ → W :=
  fun s t => e (u (stripPointIn s t))

/-- Two maps of the disk which agree on the strip are equal. -/
theorem eq_of_forall_stripPointIn [T2Space X] {u v : C(closedBall (0 : ℂ) 1, X)}
    (h : ∀ s t, u (stripPointIn s t) = v (stripPointIn s t)) : u = v :=
  DFunLike.ext' (StripPath.denseRange_stripPoint.equalizer u.continuous v.continuous
    (funext fun p => h p.2 p.1))

/-- A non-constant map leaves every value somewhere on the strip. -/
theorem exists_stripCurve_ne [T2Space X] {e : X → W} (he : Function.Injective e)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : ∃ p q, u p ≠ u q) (c : X) :
    ∃ s t, stripCurve e u s t ≠ e c := by
  by_contra h
  push Not at h
  have hc : u = ContinuousMap.const _ c := eq_of_forall_stripPointIn fun s t => he (h s t)
  obtain ⟨p, q, hpq⟩ := hu
  exact hpq (by rw [hc]; rfl)

/-- Curves which differ by a translation come from translated maps. -/
theorem isTranslate_of_stripCurve_eq [T2Space X] {e : X → W} (he : Function.Injective e)
    {u v : C(closedBall (0 : ℂ) 1, X)} {τ : ℝ}
    (h : ∀ s t, stripCurve e u s t = stripCurve e v s (t - τ)) : IsTranslate v u := by
  have huv : translate (-τ) v = u := eq_of_forall_stripPointIn fun s t => by
    rw [translate_stripPointIn]
    exact (he (h s t)).symm
  exact huv ▸ isTranslate_translate (-τ) v

/-- A continuous curve. -/
theorem continuous_stripCurve [TopologicalSpace W] {e : X → W} (he : Continuous e)
    (u : C(closedBall (0 : ℂ) 1, X)) :
    Continuous fun p : Icc (0 : ℝ) 1 × ℝ => stripCurve e u p.1 p.2 :=
  he.comp (u.continuous.comp continuous_stripPointIn)

/-- Each line of the curve of a continuous map is continuous. -/
theorem continuous_stripCurve_apply [TopologicalSpace W] {e : X → W} (he : Continuous e)
    (u : C(closedBall (0 : ℂ) 1, X)) (s : Icc (0 : ℝ) 1) : Continuous (stripCurve e u s) :=
  he.comp (u.continuous.comp
    (StripPath.stripPoint.continuous.comp (continuous_id.prodMk continuous_const) :
      Continuous fun t => stripPointIn s t))

/-- The curve of a Whitney disk has its limits. -/
theorem hasLimits_stripCurve [MetricSpace W] {e : X → W} (he : Continuous e) {Tα Tβ : Set X}
    {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u) :
    HasLimits (stripCurve e u) (e x) (e y) :=
  hasLimits_apply_stripPointIn (Tα := e '' Tα) (Tβ := e '' Tβ)
    (u := (⟨e, he⟩ : C(X, W)).comp u)
    ⟨fun p hp => congrArg e (hu.1 p hp), fun p hp => congrArg e (hu.2.1 p hp),
      fun p hn hr => mem_image_of_mem e (hu.2.2.1 p hn hr),
      fun p hn hr => mem_image_of_mem e (hu.2.2.2 p hn hr)⟩

end Curves

section Gluable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
  {Tα Tβ : Set X} {x z : X} (φ : WhitneyClass Tα Tβ x z) {W : Type*} [MetricSpace W] (e : X → W)

/-- The pair of disks `u₁`, `u₂` can be glued in the class `φ`: it has two centre functionals,
and for every large `T` there is exactly one orbit of holomorphic disks of the class close to the
splice at `(-T, T)` with these centres. -/
def IsGluable (u₁ u₂ : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ Φ₁ Φ₂ : moduliSpace I J Tα Tβ x z φ → ℝ → ℝ,
    IsCentre (fun u => stripCurve e u.1) (stripCurve e u₁) (stripCurve e u₂) (fun a _ => a) Φ₁ ∧
    IsCentre (fun u => stripCurve e u.1) (stripCurve e u₁) (stripCurve e u₂) (fun _ b => b) Φ₂ ∧
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : moduliSpace I J Tα Tβ x z φ,
      IsSplicedAt (stripCurve e u₁) (stripCurve e u₂) ε (-T) T (stripCurve e u.1) ∧
        Φ₁ u (-T) = 0 ∧ Φ₂ u T = 0) ∧
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u v : moduliSpace I J Tα Tβ x z φ,
      IsSplicedAt (stripCurve e u₁) (stripCurve e u₂) ε (-T) T (stripCurve e u.1) →
        Φ₁ u (-T) = 0 → Φ₂ u T = 0 →
      IsSplicedAt (stripCurve e u₁) (stripCurve e u₂) ε (-T) T (stripCurve e v.1) →
        Φ₁ v (-T) = 0 → Φ₂ v T = 0 →
      UnparametrizedModuliSpace.mk I J Tα Tβ x z φ u =
        UnparametrizedModuliSpace.mk I J Tα Tβ x z φ v

end Gluable

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {Tα Tβ : Set X} {x z : X} {φ : WhitneyClass Tα Tβ x z} {W : Type*} [MetricSpace W] {e : X → W}

/-- **The ends from finitely many gluable pairs.**  If the orbit space of a class of non-constant
disks has charts on the line and finitely many pairs of non-constant disks, no two of them
translates, are gluable, and every sequence subconverges or breaks along one of them, then the
orbit space is the interior of a compact one-manifold with boundary in bijection with the
pairs. -/
theorem exists_compactification_of_pairs (he : Continuous e) (hinj : Function.Injective e)
    (hne : ∀ u ∈ moduliSpace I J Tα Tβ x z φ, ∃ p q, u p ≠ u q)
    (hM : ∀ p : UnparametrizedModuliSpace I J Tα Tβ x z φ,
      ∃ Φ : OpenPartialHomeomorph (UnparametrizedModuliSpace I J Tα Tβ x z φ) ℝ, p ∈ Φ.source)
    {ι : Type} [Finite ι] {y : ι → X} {w₁ w₂ : ι → C(closedBall (0 : ℂ) 1, X)}
    (h₁ : ∀ i, IsWhitneyDisk Tα Tβ x (y i) (w₁ i)) (h₂ : ∀ i, IsWhitneyDisk Tα Tβ (y i) z (w₂ i))
    (hne₁ : ∀ i, ∃ p q, w₁ i p ≠ w₁ i q) (hne₂ : ∀ i, ∃ p q, w₂ i p ≠ w₂ i q)
    (hdiff : Pairwise fun i j => ¬(IsTranslate (w₁ i) (w₁ j) ∧ IsTranslate (w₂ i) (w₂ j)))
    (hglue : ∀ i, IsGluable I J φ e (w₁ i) (w₂ i))
    (hbreak : ∀ w : ℕ → moduliSpace I J Tα Tβ x z φ,
      (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n => UnparametrizedModuliSpace.mk I J Tα Tβ x z φ (w (k n))) atTop (𝓝 p)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        IsNearBroken (stripCurve e (w₁ i)) (stripCurve e (w₂ i)) ε (stripCurve e (w (k n)).1)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (_ : ChartedSpace (EuclideanHalfSpace 1) P),
      Nonempty (UnparametrizedModuliSpace I J Tα Tβ x z φ ≃ₜ ↥((𝓡∂ 1).interior P)) ∧
        Nonempty (↥((𝓡∂ 1).boundary P) ≃ ι) := by
  have := t2Space_unparametrized hne
  have := secondCountableTopology_unparametrized (φ := φ) (I := I) (J := J)
  let ev : moduliSpace I J Tα Tβ x z φ → C(closedBall (0 : ℂ) 1, W) :=
    fun u => (⟨e, he⟩ : C(X, W)).comp u.1
  have hev : Continuous ev :=
    (ContinuousMap.continuous_postcomp ⟨e, he⟩).comp continuous_subtype_val
  have htrans : ∀ u v : moduliSpace I J Tα Tβ x z φ,
      UnparametrizedModuliSpace.mk I J Tα Tβ x z φ u =
        UnparametrizedModuliSpace.mk I J Tα Tβ x z φ v →
      ∃ c : ℝ, ∀ s t, ev u (stripPointIn s t) = ev v (stripPointIn s (t + c)) := fun u v h => by
    obtain ⟨c, hc⟩ := exists_eq_shift_of_mk_eq h
    exact ⟨c, fun s t => congrArg e (hc s t)⟩
  have hshift : ∀ (u : moduliSpace I J Tα Tβ x z φ) (c : ℝ), ∃ v,
      UnparametrizedModuliSpace.mk I J Tα Tβ x z φ v =
        UnparametrizedModuliSpace.mk I J Tα Tβ x z φ u ∧
      ∀ s t, ev v (stripPointIn s t) = ev u (stripPointIn s (t + c)) := fun u c => by
    obtain ⟨v, hv, hvc⟩ := exists_mk_eq_shift u c
    exact ⟨v, hv, fun s t => congrArg e (hvc s t)⟩
  have hl₁ := fun i => hasLimits_stripCurve he (h₁ i)
  have hl₂ := fun i => hasLimits_stripCurve he (h₂ i)
  have hn₁ := fun i => exists_stripCurve_ne hinj (hne₁ i) x
  have hn₂ := fun i => exists_stripCurve_ne hinj (hne₂ i) z
  choose Φ₁ Φ₂ hΦ₁ hΦ₂ hex huniq using hglue
  choose gap ε₀ hε₀ hgapc hgapq hgap hgex hguniq using fun i =>
    exists_gap hev htrans hshift (hl₁ i) (hl₂ i) (hn₁ i) (hn₂ i)
      (continuous_stripCurve he (w₁ i)) (continuous_stripCurve he (w₂ i))
      (hΦ₁ i) (hΦ₂ i) (hex i) (huniq i)
  have hlim : ∀ u : moduliSpace I J Tα Tβ x z φ,
      HasLimits (fun s t => ev u (stripPointIn s t)) (e x) (e z) := fun u => by
    obtain ⟨-, hu, -, -⟩ := u.2
    exact hasLimits_stripCurve he hu
  refine (exists_isEndSystem_of_gluing hM hev stripPointIn
    (q := UnparametrizedModuliSpace.mk I J Tα Tβ x z φ) isOpenQuotientMap_mk.isOpenMap
    isOpenQuotientMap_mk.surjective htrans hlim hl₁ hl₂
    (fun i => continuous_stripCurve_apply he (w₁ i))
    (fun i => continuous_stripCurve_apply he (w₂ i))
    hn₁ hn₂ (fun i j hij h => hdiff hij.symm ?_) (C := 1) hε₀ hgapc hgapq hgap hgex hguniq
    fun w => ?_).elim fun l h => h.elim fun _ h => h.1.exists_chartedSpace hM
  · obtain ⟨⟨τ₁, hτ₁⟩, τ₂, hτ₂⟩ := h
    exact ⟨isTranslate_of_stripCurve_eq hinj hτ₁, isTranslate_of_stripCurve_eq hinj hτ₂⟩
  · refine (hbreak w).imp_right ?_
    rintro ⟨i, k, hk, hnear⟩
    obtain ⟨l, hl, hln⟩ := extraction_forall_of_eventually fun n : ℕ =>
      hnear (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    exact ⟨i, k ∘ l, fun n => 1 / ((n : ℝ) + 1), hk.comp hl,
      tendsto_one_div_add_atTop_nhds_zero_nat,
      fun n => ⟨Nat.one_div_pos_of_nat, hln n⟩⟩

end General

section Diagram

variable (D : PointedDiagram)
  (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

/-- The boundary index of the ends theorem: a generator, two `w`-free classes of index one with
juxtaposition `φ`, and a pair of their orbits. -/
abbrev BrokenPair {x z : D.Generator}
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 z.1) :
    Type :=
  Σ (y : D.Generator)
    (φ₁ : {φ₁ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        x.1 y.1 //
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ₁ ∧
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ₁ 1})
    (φ₂ : {φ₂ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        y.1 z.1 //
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ₂ ∧
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ₂ 1 ∧
      juxtapose φ₁.1 φ₂ = φ}),
    ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) x.1 y.1 φ₁.1) ×
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) y.1 z.1 φ₂.1)

/-- **The ends theorem from gluing and breaking.**  For one path `J` and one class: if the disks
of the class and of the classes of index one are non-constant, the orbit space has charts on the
line, there are finitely many broken pairs, every pair of disks representing one is gluable, and
every sequence subconverges or breaks along such a pair of disks, then the orbit space is the
interior of a compact one-manifold with boundary the broken pairs. -/
theorem exists_compactification_of_gluing_data {x z : D.Generator}
    {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 z.1}
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W} (he : Continuous e)
    (hinj : Function.Injective e)
    (hne : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ x.1 z.1 φ, ∃ p q, u p ≠ u q)
    (hne₁ : ∀ (a b : D.Generator)
      (ψ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) a.1 b.1),
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) ψ 1 →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ a.1 b.1 ψ, ∃ p q, u p ≠ u q)
    (hM : ∀ p : UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) x.1 z.1 φ,
      ∃ Φ : OpenPartialHomeomorph (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J
        (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 z.1 φ) ℝ, p ∈ Φ.source)
    (hfin : Finite (BrokenPair D J φ))
    (hglue : ∀ b : BrokenPair D J φ, ∀ u₁ ∈ b.2.2.2.1.1, ∀ u₂ ∈ b.2.2.2.2.1,
      IsGluable 𝓘(ℝ, Fin D.d → ℂ) J φ e u₁ u₂)
    (hbreak : ∀ w : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) x.1 z.1 φ,
      (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n => UnparametrizedModuliSpace.mk
        𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        x.1 z.1 φ (w (k n))) atTop (𝓝 p)) ∨
      ∃ b : BrokenPair D J φ, ∃ u₁ ∈ b.2.2.2.1.1, ∃ u₂ ∈ b.2.2.2.2.1, ∃ k : ℕ → ℕ,
        StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
          IsNearBroken (stripCurve e u₁) (stripCurve e u₂) ε (stripCurve e (w (k n)).1)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (_ : ChartedSpace (EuclideanHalfSpace 1) P),
      Nonempty (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
          (torus (Set.range ∘ D.upper)) x.1 z.1 φ ≃ₜ ↥((𝓡∂ 1).interior P)) ∧
        Nonempty (↥((𝓡∂ 1).boundary P) ≃ BrokenPair D J φ) := by
  have := secondCountableTopology_symmetricProduct D
  choose w₁ hw₁ hO₁ using fun b : BrokenPair D J φ => b.2.2.2.1.2
  choose w₂ hw₂ hO₂ using fun b : BrokenPair D J φ => b.2.2.2.2.2
  have hm₁ : ∀ b : BrokenPair D J φ, w₁ b ∈ b.2.2.2.1.1 := fun b =>
    (hO₁ b).symm ▸ HeegaardFloer.IsTranslate.refl (w₁ b)
  have hm₂ : ∀ b : BrokenPair D J φ, w₂ b ∈ b.2.2.2.2.1 := fun b =>
    (hO₂ b).symm ▸ HeegaardFloer.IsTranslate.refl (w₂ b)
  have hW₁ : ∀ b : BrokenPair D J φ, IsWhitneyDisk _ _ x.1 b.1.1 (w₁ b) := fun b =>
    (hw₁ b).2.1
  have hW₂ : ∀ b : BrokenPair D J φ, IsWhitneyDisk _ _ b.1.1 z.1 (w₂ b) := fun b =>
    (hw₂ b).2.1
  refine exists_compactification_of_pairs he hinj hne hM (y := fun b => b.1.1) hW₁ hW₂
    (fun b => hne₁ _ _ _ b.2.1.2.2 _ (hw₁ b)) (fun b => hne₁ _ _ _ b.2.2.1.2.2.1 _ (hw₂ b))
    ?_ (fun b => hglue b _ (hm₁ b) _ (hm₂ b)) fun w => ?_
  · rintro b c hbc ⟨ht₁, ht₂⟩
    apply hbc
    have hyy : b.1 = c.1 := by
      refine Subtype.ext ?_
      obtain ⟨τ, hτ⟩ := exists_translate_eq ht₁
      have h' := (hW₁ c).2.1 ⟨Complex.I, by simp⟩ rfl
      rw [← hτ] at h'
      refine ((hW₁ b).2.1 _ ?_).symm.trans h'
      exact HeegaardFloer.diskTranslationFun_I (abs_shiftParam_lt τ)
    have hO : b.2.2.2.1.1 = c.2.2.2.1.1 := by
      have hmem : w₁ c ∈ b.2.2.2.1.1 := by rw [hO₁ b]; exact ht₁
      exact (eq_setOf_isTranslate b.2.2.2.1.2 hmem).1.trans
        (hO₁ c).symm
    have hO' : b.2.2.2.2.1 = c.2.2.2.2.1 := by
      have hmem : w₂ c ∈ b.2.2.2.2.1 := by rw [hO₂ b]; exact ht₂
      exact (eq_setOf_isTranslate b.2.2.2.2.2 hmem).1.trans
        (hO₂ c).symm
    obtain ⟨y, ⟨φ₁, hφ₁⟩, ⟨φ₂, hφ₂⟩, ⟨O₁, hmO₁⟩, ⟨O₂, hmO₂⟩⟩ := b
    obtain ⟨y', ⟨φ₁', hφ₁'⟩, ⟨φ₂', hφ₂'⟩, ⟨O₁', hmO₁'⟩, ⟨O₂', hmO₂'⟩⟩ := c
    dsimp only at hyy hO hO'
    subst hyy hO hO'
    have hcls : ∀ {a a' : SymmetricProductSpace D.Surface D.d}
        {ψ ψ' : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) a a'}
        {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J _ _ a a' ψ →
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J _ _ a a' ψ' → ψ = ψ' := by
      intro a a' ψ ψ' O hO hO'
      obtain ⟨v, hv⟩ : O.Nonempty := by
        obtain ⟨w, -, rfl⟩ := id hO
        exact ⟨w, HeegaardFloer.IsTranslate.refl w⟩
      obtain ⟨-, h, hψ, -⟩ := (eq_setOf_isTranslate hO hv).2
      obtain ⟨-, h', hψ', -⟩ := (eq_setOf_isTranslate hO' hv).2
      exact hψ.symm.trans hψ'
    obtain rfl := hcls hmO₁ hmO₁'
    obtain rfl := hcls hmO₂ hmO₂'
    rfl
  · refine (hbreak w).imp_right ?_
    rintro ⟨b, u₁, hu₁, u₂, hu₂, k, hk, hnear⟩
    rw [hO₁ b] at hu₁
    rw [hO₂ b] at hu₂
    obtain ⟨r₁, hr₁⟩ := exists_translate_eq hu₁
    obtain ⟨r₂, hr₂⟩ := exists_translate_eq hu₂
    have hsh : ∀ {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {r : ℝ},
        stripCurve e (translate r u) = fun s t => stripCurve e u s (t + r) := fun {u r} =>
      funext fun s => funext fun t => congrArg e (translate_stripPointIn r u s t)
    refine ⟨b, k, hk, fun ε hε => ?_⟩
    obtain ⟨ε', hε', hsub⟩ := exists_isNearBroken_of_shift (hasLimits_stripCurve he (hW₁ b))
      (hasLimits_stripCurve he (hW₂ b)) r₁ r₂ hε
    filter_upwards [hnear ε' hε'] with n hn
    rw [← hr₁, ← hr₂, hsh, hsh] at hn
    exact hsub _ hn

end Diagram

end FloerAnalysis.GLUB
