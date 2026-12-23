/-
One path of the knot's diagram for all middle hooks of a narrow frame.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowFrameClasses
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SignedKnotComplex
import Canon.Lemmas.FloerApplications.LensSpace.Integral.StaircaseField
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SplitData

/-!
# One path for all middle hooks

Each middle label of a narrow frame has its class in the winding diagram of some split of the
slope.  The triples of the finitely many splits have data with one set of marked points, one open
set and one metric, so their knot diagrams have one space of paths: a generic path near the
complex structure serves all the middle labels at once.

## Main results

* `FarFloer.LensSpace.analyticData_eq`: data are given by their points, open set and metric.
* `FarFloer.LensSpace.regionDim_transfer`: a condition on a hook of the outer families does
  not see the middle family.
* `FarFloer.LensSpace.exists_hook_path`: one path for all middle hooks.
-/

open scoped Manifold ContDiff Topology
open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Surgery KnotFloer

noncomputable section

namespace FarFloer.LensSpace

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d)

/-- Data of a pointed diagram are given by their points, open set and metric. -/
theorem analyticData_eq {D : PointedDiagram} {A A' : AnalyticData D} (h : A.marked = A'.marked)
    (hV : A.nearDiagonal = A'.nearDiagonal) (hg : A.metric = A'.metric) : A = A' := by
  obtain ⟨⟨B, V, g, h₁, h₂⟩, h₃, h₄⟩ := A
  obtain ⟨⟨B', V', g', h₁', h₂'⟩, h₃', h₄'⟩ := A'
  subst h hV hg
  rfl

/-- **A condition on a hook does not see the middle family.**  Two triples that differ in the
middle family give one diagram of the outer families, so with the same data one space of paths and
one signed complex. -/
theorem regionDim_transfer {h2 : 2 ≤ 3} {g₁ k : ℕ} {hd : d + 1 = g₁ + k} {hd0 : 0 < d}
    {hT : _root_.Surface.IsOfType S g₁ 0 0} {l co c c' : Fin d → Circle → S} {w : Fin k → S}
    {hwi} {e₁ f₁ t₁ n₁ x₁ y₁ e₂ f₂ t₂ n₂ x₂ y₂}
    (Δ : MultiAnalyticData
      (MultiDiagram.mk (n := 3) h2 g₁ k d hd hd0 S hT ![l, c, co] w e₁ f₁ t₁ n₁ hwi x₁ y₁))
    (Δ' : MultiAnalyticData
      (MultiDiagram.mk (n := 3) h2 g₁ k d hd hd0 S hT ![l, c', co] w e₂ f₂ t₂ n₂ hwi x₂ y₂))
    {B : Set S} {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hΔ : Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g)
    (hΔ' : Δ'.marked = B ∧ Δ'.nearDiagonal = V ∧ Δ'.metric = g)
    (Q : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop)
    (O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
    (A : SymmetricProductSpace S d → ℤ) (Hk : Set (ℤ × ℤ))
    (h : ∀ J ∈ O, (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath J → Q J →
      ∀ (o : CoherentOrientation {R : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath R}
        (torus (range ∘ l)) (torus (range ∘ co))) (q : ℕ) [Fact q.Prime],
        regionDim (signedKnotDifferential
          (D := (MultiDiagram.mk (n := 3) h2 g₁ k d hd hd0 S hT ![l, c, co] w e₁ f₁ t₁ n₁ hwi
            x₁ y₁).pair 0 2 (by decide)) o J (ZMod q)) (fun v => A v.1) Hk = 1) :
    ∀ J ∈ O, (Δ'.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath J → Q J →
      ∀ (o : CoherentOrientation {R : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          (Δ'.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath R}
        (torus (range ∘ l)) (torus (range ∘ co))) (q : ℕ) [Fact q.Prime],
        regionDim (signedKnotDifferential
          (D := (MultiDiagram.mk (n := 3) h2 g₁ k d hd hd0 S hT ![l, c', co] w e₂ f₂ t₂ n₂ hwi
            x₂ y₂).pair 0 2 (by decide)) o J (ZMod q)) (fun v => A v.1) Hk = 1 := by
  have e : (Δ'.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide) :
      AnalyticData ((MultiDiagram.mk (n := 3) h2 g₁ k d hd hd0 S hT ![l, c, co] w e₁ f₁ t₁ n₁ hwi
        x₁ y₁).pair 0 2 (by decide))) =
        Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide) :=
    analyticData_eq (hΔ'.1.trans hΔ.1.symm) (hΔ'.2.1.trans hΔ.2.1.symm)
      (hΔ'.2.2.trans hΔ.2.2.symm)
  intro J hJ hJp hQ
  have := h J hJ (e ▸ hJp) hQ
  rw [← e] at this
  exact this

variable {Hb H : Fin d → ℝ → ℝ}

/-- **One path for all middle hooks.**  If each class of a middle label gives a generic condition
near the complex structure under which the hook at the label has one dimension of homology, then
one path with any further generic property does so for all middle labels. -/
theorem exists_hook_path
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hC : H F.μ 0 = Hb F.μ F.s₀)
    (hbase : ∀ σ, IsCrossingTuple (range ∘ F.lower) F.core σ →
      baseTurns F.s₀ F.μ Hb σ ∈ Icc (1 - (d : ℤ)) 0)
    (hlong : ∀ τ, IsCrossingTuple (range ∘ F.lower) F.longFamily τ →
      longTurns H τ ∈ Icc (1 - (d : ℤ)) 0)
    (hodd : Odd (Nat.card ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))) {n : ℕ}
    (hn : d < n)
    (hmid : ∀ (a b : ℕ), a + b + 1 = n → ∀ (Δ : MultiAnalyticData (F.tripleW a b)),
      F.zPoint ∈ Δ.marked → ∀ lab : (F.tripleW a b).Generator 0 1 → ZMod (a + b + 1),
      (∀ x y, Nonempty (WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
        x.1 y.1) → lab y = lab x) →
      (∀ l, Odd (Nat.card {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))})) →
      ∀ (r : ZMod (a + b + 1)) (t : ℤ)
        (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
          {x // lab x ∈ ({r} : Set (ZMod (a + b + 1)))}),
      (∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
        v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
        t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
        (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
          (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
      ∃ (O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))),
        O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) ∧
        ∃ P : (F.tripleW a b).PathOn → Prop,
          (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P ∧
          ∀ J₂ ∈ O, (Δ.pairData 0 2 (by decide)).IsPath J₂ → P J₂ →
            ∀ (o₂ : CoherentOrientation {Q : (F.tripleW a b).PathOn |
                (Δ.pairData 0 2 (by decide)).IsPath Q}
              (torus (range ∘ F.lower)) (torus (range ∘ F.core))) (l : ℕ) [Fact l.Prime],
              regionDim (signedKnotDifferential (D := (F.tripleW a b).pair 0 2 (by decide))
                o₂ J₂ (ZMod l)) (fun v => F.coreGrading Hb v.1)
                {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} = 1) :
    ∃ Δ₀ : MultiAnalyticData (F.tripleW 0 0), F.zPoint ∈ Δ₀.marked ∧
      ∀ P : (F.tripleW 0 0).PathOn → Prop,
        (Δ₀.pairData 0 2 (by decide)).HoldsForGenericPath P →
        ∃ J₂, (Δ₀.pairData 0 2 (by decide)).IsPath J₂ ∧ P J₂ ∧
          ∀ t ∈ Icc 0 ((d : ℤ) - 1),
            ∀ (o₂ : CoherentOrientation {Q : (F.tripleW 0 0).PathOn |
                (Δ₀.pairData 0 2 (by decide)).IsPath Q}
              (torus (range ∘ F.lower)) (torus (range ∘ F.core))) (l : ℕ) [Fact l.Prime],
              regionDim (signedKnotDifferential (D := (F.tripleW 0 0).pair 0 2 (by decide))
                o₂ J₂ (ZMod l)) (fun v => F.coreGrading Hb v.1)
                {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} = 1 := by
  classical
  have hcls := fun u : Fin d => exists_frame_class F hW hC hbase hlong hodd
    (n := (n : ℤ)) (t := (u : ℤ)) (by exact_mod_cast hn)
    ⟨Int.natCast_nonneg _, by have := u.isLt; omega⟩
  choose a b hab lab hlab hoddl r E hE using hcls
  obtain ⟨Δ, hz, ⟨B, V, g, hsame⟩, hpath⟩ :=
    exists_split_data F (κ := Option (Fin d)) (fun i => i.elim 0 a) (fun i => i.elim 0 b)
  refine ⟨Δ none, hz none, fun P hP => ?_⟩
  -- each winding gives the knot's diagram the same data
  have key : ∀ u : Fin d,
      ∃ (O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))),
      O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) ∧
      ∃ Q : (F.tripleW (a u) (b u)).PathOn → Prop,
        ((Δ (some u)).pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).HoldsForGenericPath Q ∧
        ∀ J₂ ∈ O, ((Δ none).pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath J₂ → Q J₂ →
          ∀ (o₂ : CoherentOrientation {R : (F.tripleW 0 0).PathOn |
              ((Δ none).pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath R}
            (torus (range ∘ F.lower)) (torus (range ∘ F.core))) (l : ℕ) [Fact l.Prime],
            regionDim (signedKnotDifferential (D := (F.tripleW 0 0).pair 0 2 (by decide))
              o₂ J₂ (ZMod l)) (fun v => F.coreGrading Hb v.1)
              {p : ℤ × ℤ | max p.1 (p.2 - (u : ℤ)) = 0} = 1 := fun u => by
    obtain ⟨O, hO, Q, hQ, hh⟩ := hmid (a u) (b u) (by exact_mod_cast hab u) (Δ (some u))
      (hz (some u)) (lab u) (hlab u) (hoddl u) (r u) u (E u) (hE u)
    exact ⟨O, hO, Q, hQ, regionDim_transfer (Δ (some u)) (Δ none) (hsame _) (hsame _) Q O
      (fun v => F.coreGrading Hb v) _ hh⟩
  choose O hO Q hQ hhook using key
  obtain ⟨J₂, hJO, hJ⟩ := hpath (fun i => i.elim P Q)
    (fun i => by cases i <;> [exact hP; exact hQ _]) _ (Filter.iInter_mem.2 hO)
  refine ⟨J₂, (hJ none).1, (hJ none).2, fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : Fin d, (u : ℤ) = t :=
    ⟨⟨t.toNat, by have := ht.1; have := ht.2; omega⟩, by have := ht.1; simp; omega⟩
  exact hhook u J₂ (mem_iInter.1 hJO u) (hJ none).1 (hJ (some u)).2

end FarFloer.LensSpace
