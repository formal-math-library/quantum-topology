/-
A split path makes two diagrams a split pair.
-/
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath

/-!
# Split pairs from split paths

The split path of a nearly symmetric path whose cut-off is one at the new crossing, between a
diagram on `S` and one on `S'` whose points off the product piece lie in the regions of
basepoints, makes the two a split pair, so that their counted discs correspond.

## Main results

* `FloerAnalysis.Stab.isSplitAlong_splitPath`: the split diagrams.
* `FloerAnalysis.Stab.isSplitPair_splitPath`: the split pair.
-/

open Set Metric SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Stab

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d k : ℕ}
  {f : OpenPartialHomeomorph S S'} {W : Set S'} {hW : IsOpen W} {hd : Disjoint f.target W}
  {K₀ : Set S} {K₁ : Set S'} {V : Set (SymmetricProductSpace S d)} {χ : S' → ℝ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {A B C : Set S'} {c : S'} {a b : Fin d → Set S} {w : Fin k → S}
  {a' b' : Fin (d + 1) → Set S'} {w' : Fin k → S'}

/-- **The split path makes the two diagrams split along the new curves**, when its cut-off is one
where their discs are and every point off the product piece lies in the region of a basepoint. -/
theorem isSplitAlong_splitPath (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
    (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
    (hK₀ : IsCompact K₀) (hK₀f : K₀ ⊆ f.source) (hK₁ : IsCompact K₁) (hK₁W : K₁ ⊆ W)
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hVo : IsOpen V) (hVK : ∀ x, (∃ p ∈ points x, p ∉ K₀) → x ∈ V)
    (hVw : ∀ i x, w i ∈ points x → x ∈ V)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ p ∉ K₁, χ p = 0) (hχC : ∀ q ∈ C, χ q = 1)
    (hA : A ⊆ W) (hB : B ⊆ W) (hinter : A ∩ B ⊆ C)
    (hdisc : ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, ∀ F : C(closedBall (0 : ℂ) 1, S'), (∀ z, F z ∈ W) →
      IsWhitneyDisk A B p q F →
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension F) z) →
        (∀ z, F z ∈ C) ∧ (p = q → ∀ z, F z = p))
    (ha : ∀ i, a i ⊆ f.source) (hb : ∀ i, b i ⊆ f.source)
    (hTa : torus a' = torus (Fin.cons A fun i => f '' a i))
    (hTb : torus b' = torus (Fin.cons B fun i => f '' b i))
    (hac : ∀ i, IsClosed (a i)) (hbc : ∀ i, IsClosed (b i))
    (hac' : ∀ i, IsClosed (a' i)) (hbc' : ∀ i, IsClosed (b' i))
    (hw : ∀ i j, w i ∉ a j ∧ w i ∉ b j) (hw' : ∀ i j, w' i ∉ a' j ∧ w' i ∉ b' j)
    (hws : ∀ i, w i ∈ f.source) (hwe : ∀ i, w' i = f (w i))
    (hneck : ∀ p, p ∉ f.source → ∃ i, p ∈ connectedComponentIn (⋃ j, a j ∪ b j)ᶜ (w i))
    (hneck' : ∀ p, p ∉ f.target ∪ W →
      ∃ i, p ∈ connectedComponentIn (⋃ j, a' j ∪ b' j)ᶜ (w' i)) :
    IsSplitAlong f W A B C a b w J a' b' w' (splitPath f hW hd χ J) := by
  have happly := fun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) y hy u =>
    splitPath_apply_of_mem f hW hd hf hf' hVK hJ hχ0 (s := s) hs (y := y) hy u
  have hopen := isOpen_splitNearDiagonal f hW hd hK₀ hK₀f hK₁ hK₁W hVo
  refine
    { contMDiffOn := hf
      contMDiffOn_symm := hf'
      disjoint := hd
      isOpen := hW
      lower_new := hA
      upper_new := hB
      disc := hdisc
      inter_subset := hinter
      lower_source := ha
      upper_source := hb
      torus_lower := hTa
      torus_upper := hTb
      isClosed_lower := hac
      isClosed_upper := hbc
      isClosed_lower' := hac'
      isClosed_upper' := hbc'
      w_off := hw
      w_off' := hw'
      w_source := hws
      w_eq := hwe
      standard_w := fun i => ⟨V, hVo, hVw i, fun s hs x hx v => hJ.2.1 s hs x hx v⟩
      standard_w' := fun i => ⟨_, hopen, fun y hy => ?_, fun s hs y hy v => happly s hs y hy v⟩
      isAlmostComplexPath := hJ.1
      isAlmostComplexPath' := isAlmostComplexPath_splitPath f hW hd hf hf' hK₀ hK₀f hK₁ hK₁W
        hV hVK hg hJ hχ hχI hχ0
      exists_split := ⟨fun s p x => Scaling.scaleToI (χ p) (Scaling.modelMap (J s x)),
        fun s _ q hq v τ => ?_, fun q hq s hs x _ => ?_⟩
      neck := fun p hp => ⟨hneck p hp, V, hVo,
        fun x hx => hVK x ⟨p, hx, fun h => hp (hK₀f h)⟩, fun s hs x hx v => hJ.2.1 s hs x hx v⟩
      neck' := fun p hp => ⟨hneck' p hp, _, hopen, fun y hy => Or.inl ?_,
        fun s hs y hy v => happly s hs y hy v⟩ }
  · by_cases hcore : y ∈ splitChart (d := d) f hW hd '' ({x | ∀ p ∈ points x, p ∈ K₀} ×ˢ K₁)
    · obtain ⟨⟨x, p⟩, ⟨hx, hp⟩, rfl⟩ := hcore
      have hq : ((x, p) : SymmetricProductSpace S d × S') ∈ piece d f W :=
        ⟨fun q h => hK₀f (hx q h), hK₁W hp⟩
      rw [hwe, coe_splitChart, mem_points_gluePoint_iff hd hq (hws i)] at hy
      exact Or.inr ⟨(x, p), ⟨⟨hVw i x hy, mem_univ _⟩, (mem_splitChart_source f hW hd).2 hq⟩, rfl⟩
    · exact Or.inl hcore
  · exact splitPath_apply f hW hd hf hf' (χ := χ) (J := J) s
      (x := q.1) (e := q.2) ((mem_splitChart_source f hW hd).2 hq) v τ
  · show Scaling.scaleToI (χ q) (Scaling.modelMap (J s x)) = _
    rw [hχC q hq]
    exact Scaling.scaleToI_one
      (ContinuousLinearMap.ext fun v => hJ.1.1 s hs x v)
      (isUnit_scaling hV hg hJ hs (t := 1) ⟨zero_le_one, le_rfl⟩ x).1
  · rintro ⟨⟨x, q⟩, ⟨hx, hq⟩, rfl⟩
    rw [coe_splitChart, points_gluePoint, Multiset.mem_cons, Multiset.mem_map] at hy
    rcases hy with rfl | ⟨r, hr, rfl⟩
    · exact hp (Or.inr (hK₁W hq))
    · exact hp (Or.inl (f.map_source (hK₀f (hx r hr))))

/-- **The split path makes the two diagrams a split pair**, when its cut-off is one at the new
crossing and every point off the product piece lies in the region of a basepoint. -/
theorem isSplitPair_splitPath (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
    (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
    (hK₀ : IsCompact K₀) (hK₀f : K₀ ⊆ f.source) (hK₁ : IsCompact K₁) (hK₁W : K₁ ⊆ W)
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hVo : IsOpen V) (hVK : ∀ x, (∃ p ∈ points x, p ∉ K₀) → x ∈ V)
    (hVw : ∀ i x, w i ∈ points x → x ∈ V)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ p ∉ K₁, χ p = 0) (hχc : χ c = 1)
    (hA : A ⊆ W) (hB : B ⊆ W) (hAB : A ∩ B = {c}) (hint : interior (A ∪ B) = ∅)
    (hconn : IsPreconnected (W \ (A ∪ B)))
    (hcpt : ∀ C ⊆ W, IsCompact C → ¬ W \ (A ∪ B) ⊆ C)
    (ha : ∀ i, a i ⊆ f.source) (hb : ∀ i, b i ⊆ f.source)
    (hTa : torus a' = torus (Fin.cons A fun i => f '' a i))
    (hTb : torus b' = torus (Fin.cons B fun i => f '' b i))
    (hac : ∀ i, IsClosed (a i)) (hbc : ∀ i, IsClosed (b i))
    (hac' : ∀ i, IsClosed (a' i)) (hbc' : ∀ i, IsClosed (b' i))
    (hw : ∀ i j, w i ∉ a j ∧ w i ∉ b j) (hw' : ∀ i j, w' i ∉ a' j ∧ w' i ∉ b' j)
    (hws : ∀ i, w i ∈ f.source) (hwe : ∀ i, w' i = f (w i))
    (hneck : ∀ p, p ∉ f.source → ∃ i, p ∈ connectedComponentIn (⋃ j, a j ∪ b j)ᶜ (w i))
    (hneck' : ∀ p, p ∉ f.target ∪ W →
      ∃ i, p ∈ connectedComponentIn (⋃ j, a' j ∪ b' j)ᶜ (w' i)) :
    IsSplitPair f W A B c a b w J a' b' w' (splitPath f hW hd χ J) := by
  have h := isSplitAlong_splitPath (hW := hW) (hd := hd) (C := {c}) hf hf' hK₀ hK₀f hK₁ hK₁W hV
    hVo hVK hVw hg hJ hχ hχI hχ0 (fun q hq => by rw [mem_singleton_iff.1 hq]; exact hχc) hA hB
    hAB.le (disc_of_punctured hAB hint hconn hcpt) ha hb hTa hTb hac hbc hac' hbc' hw hw' hws hwe
    hneck hneck'
  exact
    { h with
      inter_eq := hAB
      interior_eq := hint
      isPreconnected := hconn
      not_subset_compact := hcpt
      exists_split := by
        obtain ⟨K, hK, hKc⟩ := h.exists_split
        exact ⟨K, hK, hKc c rfl⟩ }

end FloerAnalysis.Stab
