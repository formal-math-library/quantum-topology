/-
Sequences of disks of index two either subconverge up to translation or break into two disks.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain
import Canon.Lemmas.FloerAnalysis.GLUA.BrokenChain
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient

/-!
# Breaking of disks of index two

Let `φ` be a class of Maslov index two that avoids the basepoints and suppose that every sequence
of its holomorphic disks has a subsequence converging to a chain of non-constant disks, each of
index at least one and of non-negative multiplicities at the basepoints.  Then the chain has one
member, and the orbits subconverge, or two members of index one, and the subsequence enters every
neighbourhood of their broken pair.  This is the breaking hypothesis of
`FloerAnalysis.GLUB.exists_isEndSystem_of_gluing`.

## Main results

* `FloerAnalysis.GLUA.exists_tendsto_or_isNearBroken`: the alternative.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.GLUA

open GLUB (stripPointIn translate_stripPointIn apply_stripPointIn IsNearBroken)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d k : ℕ}

/-- **Breaking in index two.**  If every sequence of disks of a `w`-free class of index two
subconverges to a chain of non-constant disks, disks have non-negative multiplicities at the
basepoints and non-constant ones index at least one, then the orbits of every sequence subconverge
or come arbitrarily near a pair of disks of `w`-free classes of index one that juxtapose to the
class. -/
theorem exists_tendsto_or_isNearBroken {a b : Fin d → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) {w : Fin k → S}
    (hw : ∀ i, w i ∈ offCurves (range ∘ a) (range ∘ b))
    {J : ℝ → ∀ p : SymmetricProductSpace S d, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {x z : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x z}
    (hfree : IsWFree (range ∘ a) (range ∘ b) w φ)
    (h2 : IsMaslovIndex (range ∘ a) (range ∘ b) φ 2)
    (hpos : ∀ (p q : SymmetricProductSpace S d)
      (ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) p q),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) p q ψ,
        ∀ l n, IsClassMultiplicity (range ∘ a) (range ∘ b) (w l) ψ n → 0 ≤ n)
    (h1 : ∀ p ∈ torus (range ∘ a) ∩ torus (range ∘ b),
      ∀ q ∈ torus (range ∘ a) ∩ torus (range ∘ b),
      ∀ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) p q,
      IsWFree (range ∘ a) (range ∘ b) w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) p q ψ,
        (∃ c c', u c ≠ u c') → ∀ μ, IsMaslovIndex (range ∘ a) (range ∘ b) ψ μ → 1 ≤ μ)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace S d → W} (he : IsEmbedding e)
    (hchain : ∀ u : ℕ →
        moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) x z φ,
      ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ (m : ℕ) (p : Fin (m + 1) → SymmetricProductSpace S d)
        (v : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (c : ℕ → Fin m → ℝ),
        (∀ i, p i ∈ torus (range ∘ a) ∩ torus (range ∘ b)) ∧ p 0 = x ∧ p (Fin.last m) = z ∧
        (∀ i, (∃ ψ, v i ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b))
          (p i.castSucc) (p i.succ) ψ) ∧ ∃ c c', v i c ≠ v i c') ∧
        IsChainLimit (fun n q => e (stripForm (u (j n)).1 q)) m (e ∘ p)
          (fun i q => e (stripForm (v i) q)) c)
    (u : ℕ → moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) x z φ) :
    (∃ p, ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (fun n => UnparametrizedModuliSpace.mk
        𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) x z φ (u (j n))) atTop (𝓝 p)) ∨
      ∃ y, y ∈ torus (range ∘ a) ∩ torus (range ∘ b) ∧
        ∃ (ψ₁ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y)
          (ψ₂ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y z),
        (IsWFree (range ∘ a) (range ∘ b) w ψ₁ ∧ IsMaslovIndex (range ∘ a) (range ∘ b) ψ₁ 1) ∧
        (IsWFree (range ∘ a) (range ∘ b) w ψ₂ ∧ IsMaslovIndex (range ∘ a) (range ∘ b) ψ₂ 1 ∧
          juxtapose ψ₁ ψ₂ = φ) ∧
        ∃ u₁ ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) x y ψ₁,
        ∃ u₂ ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) y z ψ₂,
        ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ ε > 0, ∀ᶠ n in atTop,
          IsNearBroken (fun s t => e (u₁ (stripPointIn s t)))
            (fun s t => e (u₂ (stripPointIn s t))) ε
            fun s t => e ((u (j n)).1 (stripPointIn s t)) := by
  have : CompactSpace (SymmetricProductSpace S d) := ⟨by
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous⟩
  obtain ⟨P⟩ : Nonempty (CPT.ShortPaths (torus (range ∘ a)) (torus (range ∘ b))) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) ha hb
  obtain ⟨j, hj, m, p, v, c, hp, rfl, rfl, hv, hlim⟩ := hchain u
  choose ψ hψ using fun i => (hv i).1
  choose hW hclass hhol using fun i => (hψ i).2
  have hu : ∀ n, ∃ h : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) (p 0) (p (Fin.last m))
      (u (j n)).1, Quot.mk _ ⟨_, h⟩ = φ := fun n =>
    let ⟨h, h', _⟩ := (u (j n)).2.2
    ⟨h, h'⟩
  choose hWu hφu using hu
  match m with
  | 0 =>
    -- the index would be zero
    obtain ⟨n, hn⟩ := (hlim.eventually_classEquiv_eq P he.continuous he.injective hp
      (fun n => ⟨_, hWu n⟩) fun i => ⟨v i, hW i⟩).exists
    rw [hφu, Path.concat_zero, Path.Homotopic.Quotient.mk_refl] at hn
    obtain ⟨μ, -, huniq⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
    have h0 := MaslovSplice.maslovIndex_refl ha hb hab (hp 0)
    rw [← hn, Equiv.symm_apply_apply] at h0
    exact absurd ((huniq 2 h2).trans (huniq 0 h0).symm) (by norm_num)
  | 1 =>
    -- the translates converge to the member, which lies in the class
    obtain ⟨n, hn⟩ := (hlim.eventually_mk_eq P he.continuous he.injective hp
      (fun n => ⟨_, hWu n⟩) fun i => ⟨v i, hW i⟩).exists
    have hvφ : v 0 ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b))
        (p 0) (p (Fin.last 1)) φ :=
      ⟨(hψ 0).1, hW 0, hn.symm.trans (hφu n), hhol 0⟩
    refine Or.inl ⟨UnparametrizedModuliSpace.mk _ J _ _ _ _ φ ⟨v 0, hvφ⟩, j, hj, ?_⟩
    refine ((GLUB.isOpenQuotientMap_mk.continuous.tendsto _).comp
      (tendsto_subtype_rng.2 (hlim.tendsto_translate he.isInducing) :
        Tendsto (fun n => (⟨translate (c n 0) (u (j n)).1,
          translate_mem_moduliSpace (u (j n)).2 _⟩ :
            moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b))
              (p 0) (p (Fin.last 1)) φ)) atTop (𝓝 ⟨v 0, hvφ⟩))).congr fun n => ?_
    exact ((GLUB.mk_eq_mk_iff _ _).2 (GLUB.isTranslate_translate _ _)).symm
  | m + 2 =>
    -- two members, both of index one
    obtain ⟨n, hn⟩ := (hlim.eventually_eq_juxtaposeChain P he.continuous he.injective hp
      (fun n => ⟨_, hWu n⟩) fun i => ⟨v i, hW i⟩).exists
    have hchainφ : φ = juxtaposeChain p ψ := (hφu n).symm.trans (hn.trans
      (congrArg (juxtaposeChain p) (funext hclass)))
    subst hchainφ
    have hψfree : ∀ i, IsWFree (range ∘ a) (range ∘ b) w (ψ i) :=
      isWFree_of_juxtaposeChain hw hp hfree fun i => hpos _ _ _ _ (hψ i)
    have hge : ∀ i μ, IsMaslovIndex (range ∘ a) (range ∘ b) (ψ i) μ → 1 ≤ μ := fun i =>
      h1 _ (hp _) _ (hp _) _ (hψfree i) _ (hψ i) (hv i).2
    obtain rfl : m = 0 := by
      have := length_le_two_of_index_two ha hb hab hp h2 hge
      omega
    have hone := isMaslovIndex_one_of_two ha hb hab hp h2 hge
    refine Or.inr ⟨p 1, hp 1, ψ 0, ψ 1, ⟨hψfree 0, hone 0⟩, ⟨hψfree 1, hone 1, rfl⟩,
      v 0, hψ 0, v 1, hψ 1, j, hj, fun ε hε => ?_⟩
    simpa only [apply_stripPointIn] using eventually_isNearBroken_of_isChainLimit hlim
      (f₁ := fun s t => e (v 0 (stripPointIn s t))) (f₂ := fun s t => e (v 1 (stripPointIn s t)))
      (r₁ := 0) (r₂ := 0) (fun s t => by rw [add_zero, apply_stripPointIn])
      (fun s t => by rw [add_zero, apply_stripPointIn]) hε

end FloerAnalysis.GLUA
