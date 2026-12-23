/-
The hat complex of a finger model is that of the smaller diagram tensored with `V`.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.TensorV
import Canon.Lemmas.FloerAnalysis.BP.FingerDifferential

/-!
# The hat complex of a finger model

A copy of the hat complex of a nice diagram, tensored with `V` and shifted by one in both
gradings, is a copy of that of its finger model with the new point of the filtration in the half
moon: the generator `x₀` is the upper one and `y₀` the lower one.

## Main definitions

* `FloerAnalysis.BP.PairData.IsFingerMarking`: the position of the filtering points.

## Main results

* `FloerAnalysis.BP.PairData.IsFingerModel.degree_eq`,
  `FloerAnalysis.BP.PairData.IsFingerModel.level_eq`: the two gradings.
* `FloerAnalysis.BP.PairData.IsFingerModel.isHatComplex_tensor`: the copy.
-/

open Set Filter Topology Manifold3 HeegaardFloer GridConcordance
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP.PairData

variable {D : PointedDiagram} (P : PairData D) {H V L : Set D.Surface} {j : Fin D.k}
  {x₀ y₀ : D.Surface}

/-- The filtering points: the old ones are off all circles, exactly one lies in the finger, none
in the half moon or the lens, and the new one is in the half moon. -/
structure IsFingerMarking (H V L : Set D.Surface) (z : Finset D.Surface) (zn q : D.Surface) :
    Prop where
  /-- The old point in the finger. -/
  q_mem : q ∈ z ∧ q ∈ V
  /-- No other old point is in the three pieces. -/
  others : ∀ r ∈ z, r ∉ H ∧ r ∉ L ∧ (r ≠ q → r ∉ V)
  /-- The new point is in the half moon. -/
  new_mem : zn ∈ H
  /-- The new point is not in the lens. -/
  new_notMem : zn ∉ L
  /-- The new point is off all circles. -/
  new_off : zn ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper)
  /-- The old points are off all circles. -/
  off : ∀ r ∈ z, r ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper)

variable {P}

/-- The classes between two generators of a finger model, read in the smaller diagram, with the
multiplicities at the basepoints. -/
theorem IsFingerModel.exists_smaller_multiplicities (h : P.IsFingerModel H V L j x₀ y₀)
    (hd2 : 2 ≤ D.d) (hfF : HasIndexFormula P.addPair) {t t' : D.Generator}
    {u v : ↥(range P.a ∩ range P.b)}
    {φ : WhitneyClass (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
      (P.generatorEquiv (t, u) : SymmetricProductSpace D.Surface (D.d + 1))
      (P.generatorEquiv (t', v))}
    {f : D.Surface → ℤ} {μ : ℤ}
    (hf : IsDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) φ f)
    (hμ : IsMaslovIndex (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) φ μ) :
    ∃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (t : SymmetricProductSpace D.Surface D.d) t') (g : D.Surface → ℤ) (ν m : ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ g ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ ν ∧
        (∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) ∧ g u = f (D.w j) ∧
        (∀ i, g (D.w i) = f (D.w i)) ∧
        (∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper),
          f x = g x + m * fingerDomain H V x +
            (f P.p - f (D.w j)) * (L.indicator 1 + H.indicator 1 : D.Surface → ℤ) x +
            (height x₀ u - height x₀ v) * H.indicator 1 x) ∧
        μ = ν + 2 * f (D.w j) + (height x₀ u - height x₀ v) + 2 * (f P.p - f (D.w j)) := by
  obtain ⟨g, ν, m, ⟨ψ, hψ, hν⟩, hgc, hgu, heq, hμeq⟩ :=
    h.exists_smaller_class hd2 hfF.indexDeterminedByDomain u.2 v.2 ⟨φ, hf, hμ⟩
  refine ⟨ψ, g, ν, m, hψ, hν, hgc, hgu, fun i => ?_, heq, hμeq⟩
  have hw := heq _ (by simpa [offCurves, curveUnion] using P.addPair.w_notMem i.succ)
  have hn := h.w_notMem i
  rw [mem_union, not_or] at hn
  simpa [fingerDomain, hn, h.w_notMem_lens i] using hw.symm

/-- **The degree** in a finger model is the smaller one plus the change of height. -/
theorem IsFingerModel.degree_eq (h : P.IsFingerModel H V L j x₀ y₀) (hd2 : 2 ≤ D.d)
    (hfF : HasIndexFormula P.addPair) {t t' : D.Generator} {u v : ↥(range P.a ∩ range P.b)}
    {m : ℤ}
    (hm : P.addPair.HasDegreeDifference (P.generatorEquiv (t, u)) (P.generatorEquiv (t', v)) m) :
    D.HasDegreeDifference t t' (m - (height x₀ u - height x₀ v)) := by
  obtain ⟨φ, μ, nw, hμ, hnw, rfl⟩ := hm
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨ψ, g, ν, -, hψ, hν, -, -, hgw, -, hμeq⟩ :=
    h.exists_smaller_multiplicities hd2 hfF hf hμ
  refine ⟨ψ, ν, fun i => g (D.w i), hν, fun i => (hψ _ (D.w_notMem i) _).2 rfl, ?_⟩
  have hn : ∀ i, nw i = f (P.addPair.w i) := fun i => (hf _ (P.addPair.w_notMem i) _).1 (hnw i)
  simp only [maslovDifference, Fin.sum_univ_succ, hn, Fin.cons_zero, Fin.cons_succ, hgw, hμeq]
  ring

open Classical in
/-- **The levels** of a finger model are the smaller ones plus the height. -/
theorem IsFingerModel.level_eq (h : P.IsFingerModel H V L j x₀ y₀) (hd2 : 2 ≤ D.d)
    (hfF : HasIndexFormula P.addPair) {z : Finset D.Surface} {zn q : D.Surface}
    (hz : P.IsFingerMarking H V L z zn q) {A : D.Generator → ℤ} (hA : D.IsLevel z A) :
    P.addPair.IsLevel (insert zn z)
      (fun g => A (P.generatorEquiv.symm g).1 + height x₀ ((P.generatorEquiv.symm g).2 : D.Surface))
    := by
  intro x y φ c n hw hn
  obtain ⟨⟨t, u⟩, rfl⟩ := P.generatorEquiv.surjective x
  obtain ⟨⟨t', v⟩, rfl⟩ := P.generatorEquiv.surjective y
  simp only [Equiv.symm_apply_apply, Int.cast_id]
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨μ, hμ, -⟩ := (hfF _ _ φ).1
  obtain ⟨ψ, g, ν, m, hψ, -, hgc, hgu, hgw, heq, -⟩ :=
    h.exists_smaller_multiplicities hd2 hfF hf hμ
  have hfw : ∀ i, f (P.addPair.w i) = c := fun i =>
    ((hf _ (P.addPair.w_notMem i) _).1 (hw i)).symm
  have hp : f P.p = c := by simpa using hfw 0
  have hwc : ∀ i, f (D.w i) = c := fun i => by simpa using hfw i.succ
  rw [hwc j] at hgu
  simp only [hp, hwc j, sub_self, zero_mul, add_zero] at heq
  have hAg : A t - A t' = ∑ r ∈ z, (g r - c) := by
    simpa using hA t t' ψ c g (fun i => (hψ _ (D.w_notMem i) _).2 ((hgw i).trans (hwc i)).symm)
      fun r hr => (hψ _ (P.offCurves_subset (hz.off r hr)) _).2 rfl
  have hznz : zn ∉ z := fun hm => (hz.others zn hm).1 hz.new_mem
  have hznV : zn ∉ V := fun hm => disjoint_left.1 h.disjoint hz.new_mem hm
  have hnzn : n zn = c + m + (height x₀ u - height x₀ v) := by
    rw [(hf _ hz.new_off _).1 (hn zn (Finset.mem_insert_self _ _)), heq zn hz.new_off,
      (h.apply_half u.2 hgc hz.new_mem).trans hgu]
    simp [fingerDomain, hz.new_mem, hznV]
  have hnr : ∀ r ∈ z, n r - c = (g r - c) - if r = q then m else 0 := by
    intro r hr
    obtain ⟨hrH, hrL, hrV⟩ := hz.others r hr
    rw [(hf _ (hz.off r hr) _).1 (hn r (Finset.mem_insert_of_mem hr)), heq r (hz.off r hr)]
    by_cases hrq : r = q
    · subst hrq
      simp [fingerDomain, hrH, hz.q_mem.2]
      ring
    · simp [fingerDomain, hrH, hrV hrq, hrq]
  rw [Finset.sum_insert hznz, hnzn, Finset.sum_congr rfl hnr, Finset.sum_sub_distrib, ← hAg,
    Finset.sum_ite_eq' z q, if_pos hz.q_mem.1]
  ring

open Classical in
/-- The upper generator of `V` is `x₀` and the lower one `y₀`. -/
def IsFingerModel.pointEquiv (h : P.IsFingerModel H V L j x₀ y₀) :
    (Fin 1 → Bool) ≃ ↥(range P.a ∩ range P.b) where
  toFun b := if b 0 then ⟨y₀, h.mem_inter.2⟩ else ⟨x₀, h.mem_inter.1⟩
  invFun u _ := decide ((u : D.Surface) = y₀)
  left_inv b := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    by_cases hb : b 0 <;> simp [hb, h.ne]
  right_inv u := by
    obtain ⟨u, hu⟩ := u
    have := h.range_inter ▸ hu
    rcases this with rfl | rfl <;> simp [h.ne]

/-- The height of a generator of `V`. -/
theorem IsFingerModel.height_pointEquiv (h : P.IsFingerModel H V L j x₀ y₀) (b : Fin 1 → Bool) :
    height x₀ (h.pointEquiv b : D.Surface) = 1 - (lowCount b : ℤ) := by
  obtain ⟨e1, e0⟩ := h.height_eq
  by_cases hb : b 0 <;> simp [pointEquiv, lowCount, hb, e1, e0, Finset.filter_singleton]

/-- The generators of `C ⊗ V` and those of the finger model. -/
def IsFingerModel.vEquiv (h : P.IsFingerModel H V L j x₀ y₀) {G : Type*} (e : G ≃ D.Generator) :
    G × (Fin 1 → Bool) ≃ P.addPair.Generator :=
  (Equiv.prodCongr e h.pointEquiv).trans P.generatorEquiv

open Classical in
/-- **The hat complex of a finger model** is that of the smaller diagram tensored with `V`,
shifted by one in both gradings. -/
theorem IsFingerModel.isHatComplex_tensor (h : P.IsFingerModel H V L j x₀ y₀)
    (hd2 : 2 ≤ D.d) (hfD : HasIndexFormula D) (hfF : HasIndexFormula P.addPair)
    (hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (hbigon : ∀ t : D.Generator, ∀ G ∈ ({H, V} : Set (Set D.Surface)),
      IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (G.indicator 1))
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : CountsAsNice D J)
    {J' : ℝ → ∀ p : SymmetricProductSpace P.addPair.Surface P.addPair.d,
      TangentSpace 𝓘(ℝ, Fin P.addPair.d → ℂ) p →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin P.addPair.d → ℂ) p}
    (hJ' : CountsAsNice P.addPair J') {z : Finset D.Surface} {zn q : D.Surface}
    (hz : P.IsFingerMarking H V L z zn q) {C : FilteredComplex} (hC : IsHatComplex D J z C) :
    IsHatComplex P.addPair J' (insert zn z) (shift (C.tensor (vPower 1)) 1 1) := by
  obtain ⟨e, hdeg, hlev, hd⟩ := hC
  refine ⟨h.vEquiv e, ?_, ?_, ?_⟩
  · rintro ⟨x, (b : Fin 1 → Bool)⟩ ⟨y, (c : Fin 1 → Bool)⟩ m hm
    have hD := hdeg x y _ (h.degree_eq hd2 hfF (u := h.pointEquiv b) (v := h.pointEquiv c) hm)
    rw [h.height_pointEquiv, h.height_pointEquiv] at hD
    change C.maslov x + -(lowCount b : ℤ) + 1 - (C.maslov y + -(lowCount c : ℤ) + 1) = m
    linarith
  · convert h.level_eq hd2 hfF hz hlev using 1
    funext g
    obtain ⟨⟨x, b⟩, rfl⟩ := (h.vEquiv e).surjective g
    change C.level ((h.vEquiv e).symm _).1 + -(lowCount ((h.vEquiv e).symm _).2 : ℤ) + 1 =
      C.level (e.symm (P.generatorEquiv.symm (P.generatorEquiv (e x, h.pointEquiv b))).1) +
        height x₀ ((P.generatorEquiv.symm (P.generatorEquiv (e x, h.pointEquiv b))).2 : D.Surface)
    simp only [Equiv.symm_apply_apply, h.height_pointEquiv]
    ring
  · rintro ⟨x, (b : Fin 1 → Bool)⟩ ⟨y, (c : Fin 1 → Bool)⟩
    refine (tensor_wPower_entry C 1 (x, b) (y, c)).trans ?_
    refine Eq.trans ?_ (h.hatDifferential_apply hd2 hfD hfF hnice hbigon hJ hJ' (e x) (e y)
      (h.pointEquiv b) (h.pointEquiv c)).symm
    exact if_congr h.pointEquiv.injective.eq_iff.symm (hd x y) rfl

end FloerAnalysis.BP.PairData
