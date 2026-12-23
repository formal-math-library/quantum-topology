/-
The link minus complexes of two pairs of a quadruple are equivalent.
-/
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Canon.Lemmas.FloerAnalysis.HS.SlideReduction
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Lemmas.FloerAnalysis.LINK.Triangle.Equivalence
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Quadruple
import Mathlib.Data.Finsupp.Weight

/-!
# The link minus complexes of two pairs of a quadruple

Let a quadruple with numbered pairs `w i`, `z i` have, at the set of all further points, the facts
that give the equivalence of the hat complexes of its pairs `(0, 1)` and `(0, 2)`, and let the
triangles of the first three families count into the minus complexes with `θ` a cycle.  An entry
at zero variables does not raise the level of any component, so it keeps the sum of the levels
exactly when it keeps each.  So the triangle map is bijective on the homology of the associated
graded complexes and the minus complexes of the two pairs are equivalent up to shifts.  If `θ` has
periodic classes of all jumps whose multiplicities vanish on every component, the classes of
triangles are rigid when the pairs are valid.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.ofPair`: two families of a multi-diagram with numbered pairs.

## Main results

* `FloerAnalysis.Link.LinkPointed.triangle_rigid`: rigidity.
* `FloerAnalysis.Link.LinkPointed.triangle_maslov_rigid_of_joined`: the index at every corner.
* `FloerAnalysis.Link.LinkPointed.areRelativelyEquivalent_of_quadruple`: the equivalence.
* `FloerAnalysis.Link.LinkPointed.areRelativelyEquivalent_of_validQuadruple`: for valid pairs.
-/

open scoped Manifold ContDiff TensorProduct

open HeegaardFloer Set

noncomputable section

namespace FloerAnalysis.Link

/-- Two families of a multi-diagram with numbered basepoints and further points. -/
abbrev LinkPointed.ofPair {n k : ℕ} (Q : MultiDiagram n) (w z : Fin k → Q.Surface)
    (hinj : Function.Injective w) (hrange : range w = range Q.w) (i j : Fin n) (h : i ≠ j) :
    LinkPointed k :=
  ⟨Q.pair i j h, w, z, hinj, hrange⟩

section Congr

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k l : ℕ} {w : Fin k → S} {w' : Fin l → S}

/-- The hat differential sees only the set of the basepoints. -/
theorem hatFloerDifferential_congr_range (hr : range w = range w') (a b : Fin d → Set S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    hatFloerDifferential SymmetricProductSpace.mk a b w w J =
      hatFloerDifferential SymmetricProductSpace.mk a b w' w' J := by
  unfold hatFloerDifferential
  refine congrArg _ (funext fun x => finsum_congr fun y => congrArg _ ?_)
  congr 1
  funext φ
  refine propext (and_congr_right fun _ => ?_)
  simp only [and_self]
  refine Iff.intro (fun h i => ?_) fun h i => ?_
  · obtain ⟨m, hm⟩ : w' i ∈ range w := hr ▸ mem_range_self i
    exact hm ▸ h m
  · obtain ⟨m, hm⟩ : w i ∈ range w' := hr ▸ mem_range_self i
    exact hm ▸ h m

/-- The triangle map sees only the set of the basepoints. -/
theorem triangleMap_congr_range (hr : range w = range w') (a b c : Fin d → Set S)
    (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    triangleMap a b c w K = triangleMap a b c w' K := by
  have h : rigidTriangles a b c w K = rigidTriangles a b c w' K := by
    refine funext₃ fun x y v => Set.ext fun u => exists_congr fun ψ => and_congr_left fun _ => ?_
    refine Iff.intro (fun h i => ?_) fun h i => ?_
    · obtain ⟨m, hm⟩ : w' i ∈ range w := hr ▸ mem_range_self i
      exact hm ▸ h m
    · obtain ⟨m, hm⟩ : w i ∈ range w' := hr ▸ mem_range_self i
      exact hm ▸ h m
  rw [triangleMap, triangleMap, h]

end Congr

/-- Non-negative numbers at the further points sum to zero on every component exactly when they
sum to zero over the set of these points. -/
theorem forall_componentSum_eq_zero_iff {S : Type*} [DecidableEq S] {k r : ℕ}
    (comp : Fin k → Fin r) (z : Fin k → S) {f : S → ℤ} (hf : ∀ i, 0 ≤ f (z i)) :
    (∀ j, ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (f (z i) : ℚ) = 0) ↔
      ∑ p ∈ Finset.univ.image z, (f p : ℚ) = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun p hp => ?_]
  swap
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    exact Int.cast_nonneg (hf i)
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun h i => ?_, fun h j => Finset.sum_eq_zero fun i _ => h i⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Int.cast_nonneg (hf i)).1 (h (comp i)) i
    (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)

namespace LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r} {Q : MultiDiagram 4} {w z : Fin k → Q.Surface}
  {hinj : Function.Injective w} {hrange : range w = range Q.w}
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}

/-- At zero variables the minus differential of a pair is its hat differential. -/
theorem constantPart_differential_ofPair {i j : Fin 4} (h : i ≠ j)
    {M : Q.Generator i j → ℤ} {A : Q.Generator i j → Fin r → ℚ}
    (hg : (ofPair Q w z hinj hrange i j h).IsRelativeGrading comp M A) :
    constantPart ((ofPair Q w z hinj hrange i j h).differential (J i j)) =
      (Q.pair i j h).hatDifferential (J i j) := by
  have : Finite ↥(torus (range ∘ Q.curve i) ∩ torus (range ∘ Q.curve j)) :=
    (Q.pair i j h).finite_generator
  refine (constantPart_minusDifferential _ _ w (J i j) fun x y => ?_).trans
    (hatFloerDifferential_congr_range hrange _ _ _)
  refine (Finsupp.finite_of_degree_le (M y - M x + 1).toNat).subset fun c hc => ?_
  obtain ⟨φ, h1, ⟨-, hc'⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hc
  have h2 := hg.1 x y φ 1 (fun i => (c i : ℤ)) h1 fun i => (hc' i _).2 rfl
  have h3 : ((c.degree : ℕ) : ℤ) = ∑ i, (c i : ℤ) := by
    rw [Finsupp.degree_eq_sum]
    push_cast
    rfl
  simp only [maslovDifference, ← h3] at h2
  change c.degree ≤ _
  omega

variable {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {θ : Q.Generator 1 2}

/-- Along the entries of a hat differential whose discs are non-negative at the further points
a level of a system at the set of these points and the Alexander gradings are equal together. -/
theorem level_eq_iff_ofPair [DecidableEq Q.Surface] {i j : Fin 4} (h : i < j)
    {M : Q.Generator i j → ℤ} {A : Q.Generator i j → Fin r → ℚ}
    (hg : (ofPair Q w z hinj hrange i j h.ne).IsRelativeGrading comp M A)
    {L : ∀ i j, Q.Generator i j → ℚ} (hL : Q.IsLevelSystem (Finset.univ.image z) L)
    (hz : ∀ a, z a ∈ offCurves (range ∘ Q.curve i) (range ∘ Q.curve j))
    (hnn : ∀ (x y : Q.Generator i j)
      (φ : WhitneyClass (torus (range ∘ Q.curve i)) (torus (range ∘ Q.curve j)) x.1 y.1),
      IsMaslovIndex (range ∘ Q.curve i) (range ∘ Q.curve j) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin Q.d → ℂ) (J i j) (torus (range ∘ Q.curve i))
        (torus (range ∘ Q.curve j)) x.1 y.1 φ).Nonempty →
      ∀ a n, IsClassMultiplicity (range ∘ Q.curve i) (range ∘ Q.curve j) (z a) φ n → 0 ≤ n)
    {x y : Q.Generator i j}
    (hy : (Q.pair i j h.ne).hatDifferential (J i j) (Finsupp.single x 1) y ≠ 0) :
    A y = A x ↔ L i j y = L i j x := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ Q.curve i) ∩
      torus.model SymmetricProductSpace.mk (range ∘ Q.curve j)) :=
    (Q.pair i j h.ne).finite_generator
  obtain ⟨φ, h1, ⟨-, hw⟩, hne⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne hy)
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hn : ∀ a, IsClassMultiplicity (range ∘ Q.curve i) (range ∘ Q.curve j) (z a) φ (f (z a)) :=
    fun a => (hf (z a) (hz a) _).2 rfl
  have hf0 : ∀ a, 0 ≤ f (z a) := fun a => hnn x y φ h1 hne a _ (hn a)
  have hw0 : ∀ a, IsClassMultiplicity (range ∘ Q.curve i) (range ∘ Q.curve j) (w a) φ 0 :=
    fun a => by
      obtain ⟨m, hm⟩ : w a ∈ range Q.w := hrange ▸ mem_range_self a
      exact hm ▸ (hw m 0).2 rfl
  have e := fun c => hg.2 x y φ c (fun _ => 0) (fun a => f (z a)) (fun a _ => hw0 a)
    fun a _ => hn a
  have e' := hL.1 i j h x y φ (fun m => hw m) f fun p hp => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
    exact hn a
  simp only [alexanderDifference, Int.cast_zero, sub_zero] at e
  have key := forall_componentSum_eq_zero_iff comp z hf0
  simp only [← e] at key
  rw [← e'] at key
  rw [funext_iff]
  exact ⟨fun hA => (sub_eq_zero.1 (key.1 fun c => sub_eq_zero.2 (hA c).symm)).symm,
    fun hL' c => (sub_eq_zero.1 (key.2 (sub_eq_zero.2 hL'.symm) c)).symm⟩

/-- **The minus complexes of the pairs `(0, 1)` and `(0, 2)` of a quadruple.**  They are equivalent
up to shifts of the gradings, if the quadruple has the facts of the hat complexes at the further
points and ranks do not grow from the first pair to the second, the triangles count into the
minus complexes at both kinds of points, `θ` is a cycle, both complexes are filtered, generators
are joined and triangle classes through `θ` with the same corners have the same changes of the
gradings. -/
theorem areRelativelyEquivalent_of_quadruple [DecidableEq Q.Surface]
    (hz : ∀ a i c, z a ∉ range (Q.curve i c))
    (hf : HS.QuadrupleFacts Q (Finset.univ.image z) J K θ)
    (hv : (Q.pair 0 1 (by decide)).VanishesOnPeriodic (Finset.univ.image z))
    (hrev : HS.RankLE (Q.pair 0 2 (by decide)) (J 0 2) (Finset.univ.image z)
      (Q.pair 0 1 (by decide)) (J 0 1) (Finset.univ.image z))
    (hends : MinusTriangle.Ends (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2)
      (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) (Fin.append w z))
    (hθ : minusDifferential (range ∘ Q.curve 1) (range ∘ Q.curve 2) w (J 1 2)
      (Finsupp.single θ 1) = 0)
    (hc : ∀ M A, (ofPair Q w z hinj hrange 0 1 (by decide)).IsRelativeGrading comp M A →
      Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
        (alexanderLevel comp A)
        ((ofPair Q w z hinj hrange 0 1 (by decide)).differential (J 0 1)))
    (hc' : ∀ M A, (ofPair Q w z hinj hrange 0 2 (by decide)).IsRelativeGrading comp M A →
      Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
        (alexanderLevel comp A)
        ((ofPair Q w z hinj hrange 0 2 (by decide)).differential (J 0 2)))
    (hjoin : ∀ x y : Q.Generator 0 1,
      Nonempty (WhitneyClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1)) x.1 y.1))
    (hjoin' : ∀ x y : Q.Generator 0 2,
      Nonempty (WhitneyClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 2)) x.1 y.1))
    (hrigid : ∀ (x : Q.Generator 0 1) (v : Q.Generator 0 2)
      (ψ ψ' : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 2)) x.1 θ.1 v.1) (μ μ' : ℤ) (nw nw' nz nz' : Fin k → ℤ),
      IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ μ →
      IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ' μ' →
      (∀ i, IsTriangleMultiplicity (w i) ψ (nw i)) →
      (∀ i, IsTriangleMultiplicity (w i) ψ' (nw' i)) →
      (∀ i, IsTriangleMultiplicity (z i) ψ (nz i)) →
      (∀ i, IsTriangleMultiplicity (z i) ψ' (nz' i)) →
      maslovDifference μ nw = maslovDifference μ' nw' ∧
        ∀ j, alexanderDifference comp nw nz j = alexanderDifference comp nw' nz' j) :
    AreRelativelyEquivalent comp (ofPair Q w z hinj hrange 0 1 (by decide)) (J 0 1)
      (ofPair Q w z hinj hrange 0 2 (by decide)) (J 0 2) := by
  intro M A hg M' A' hg'
  have : Finite (Q.Generator 0 1) := (Q.pair 0 1 (by decide)).finite_generator
  have : Finite (Q.Generator 0 2) := (Q.pair 0 2 (by decide)).finite_generator
  have hv' := hrev.2.1.2 hv
  have hzo : ∀ a i j, z a ∈ offCurves (range ∘ Q.curve i) (range ∘ Q.curve j) := fun a i j =>
    HS.mem_offCurves_of_forall (hz a i) (hz a j)
  have hwc : ∀ a c, w a ∉ range (Q.curve 0 c) ∧ w a ∉ range (Q.curve 1 c) ∧
      w a ∉ range (Q.curve 2 c) := fun a c => by
    obtain ⟨m, hm⟩ : w a ∈ range Q.w := hrange ▸ mem_range_self a
    exact hm ▸ ⟨HS.w_notMem_range m 0 c, HS.w_notMem_range m 1 c, HS.w_notMem_range m 2 c⟩
  have hw' : MinusTriangle.Ends (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2)
      (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) w := by
    rw [show w = Fin.append w z ∘ Fin.castAdd k from funext fun i => (Fin.append_left w z i).symm]
    exact hends.comp _
  have hz' : MinusTriangle.Ends (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2)
      (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) z := by
    rw [show z = Fin.append w z ∘ Fin.natAdd k from funext fun i => (Fin.append_right w z i).symm]
    exact hends.comp _
  refine Triangle.exists_filteredHomotopyEquivalent_shift (α := Q.curve 0) (β := Q.curve 1)
    (γ := Q.curve 2) (w := w) (z := z)
    (Q.pair 0 1 (by decide)).isCurveFamily_lower (Q.pair 1 2 (by decide)).isCurveFamily_lower
    (Q.pair 0 2 (by decide)).isCurveFamily_upper (Q.pair 0 1 (by decide)).crosses
    (Q.pair 1 2 (by decide)).crosses (Q.pair 0 2 (by decide)).crosses hwc
    (fun a c => ⟨hz a 0 c, hz a 1 c, hz a 2 c⟩) hw' θ hθ hg.1 hg.2 hg'.1 hg'.2 (hc M A hg)
    (hc' M' A' hg') hjoin hjoin' hrigid
    (fun x v ψ h0 hne => hz'.nonneg x θ v ψ h0 hne)
    fun t ht hcomm => ?_
  obtain ⟨L, hL, hq, -, -⟩ := hf.filtered hv
  have hS : HS.slot (triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2)
      w (K 0 1 2)) θ = HS.slot (HS.tri Q K 0 1 2) θ := by
    rw [HS.tri, triangleMap_congr_range hrange]
  have h₁ : HS.sameLevel A A (constantPart
        ((ofPair Q w z hinj hrange 0 1 (by decide)).differential (J 0 1))) =
      HS.sameLevel (L 0 1) (L 0 1) ((Q.pair 0 1 (by decide)).hatDifferential (J 0 1)) := by
    rw [constantPart_differential_ofPair _ hg]
    exact HS.projEntries_congr fun x y hy =>
      level_eq_iff_ofPair (i := 0) (j := 1) (by decide) hg hL (fun a => hzo a 0 1)
        hz'.nonneg_ab hy
  have h₂ : HS.sameLevel (fun v => A' v - t) (fun v => A' v - t) (constantPart
        ((ofPair Q w z hinj hrange 0 2 (by decide)).differential (J 0 2))) =
      HS.sameLevel (fun v => L 0 2 v - L 1 2 θ) (fun v => L 0 2 v - L 1 2 θ)
        ((Q.pair 0 2 (by decide)).hatDifferential (J 0 2)) := by
    rw [constantPart_differential_ofPair _ hg']
    refine HS.projEntries_congr fun x y hy => ?_
    rw [sub_left_inj, sub_left_inj]
    exact level_eq_iff_ofPair (i := 0) (j := 2) (by decide) hg' hL (fun a => hzo a 0 2)
      hz'.nonneg_ac hy
  have h₃ : HS.sameLevel A (fun v => A' v - t) (HS.slot (HS.tri Q K 0 1 2) θ) =
      HS.sameLevel (L 0 1) (fun v => L 0 2 v - L 1 2 θ) (HS.slot (HS.tri Q K 0 1 2) θ) := by
    refine HS.projEntries_congr fun x v hxv => ?_
    rw [HS.slot_apply] at hxv
    obtain ⟨u, ψ, hψ, h0, hu⟩ := HS.topJoined_of_mem_support (Finsupp.mem_support_iff.2 hxv)
    obtain ⟨f, hfm⟩ := HS.exists_isTriangleMultiplicities ψ
    have hp : ∀ a, IsTriangleMultiplicity (z a) ψ (f (z a)) := fun a =>
      hfm _ (hz a 0) (hz a 1) (hz a 2)
    have hp0 : ∀ a, 0 ≤ f (z a) := fun a =>
      hz'.nonneg x θ v ψ ((h0 0).2 rfl) ⟨u, hu⟩ a _ (hp a)
    have e := ht x v ψ (fun _ => 0) (fun a => f (z a)) (fun a => by
      obtain ⟨m, hm⟩ : w a ∈ range Q.w := hrange ▸ mem_range_self a
      exact hm ▸ (hψ m 0).2 rfl) hp
    have e' := hL.2 0 1 2 (by decide) (by decide) x θ v ψ hψ f fun p hp' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp'
      exact hp a
    have key := forall_componentSum_eq_zero_iff comp z hp0
    have e : ∀ c, ∑ i ∈ Finset.univ.filter (fun i => comp i = c), (f (z i) : ℚ) =
        A x c - (A' v - t) c := fun c => by
      have := e c
      simp only [alexanderDifference, Int.cast_zero, sub_zero, Pi.sub_apply] at this ⊢
      linarith
    simp only [e] at key
    rw [← e'] at key
    rw [funext_iff]
    constructor
    · intro hA
      have := key.1 fun c => sub_eq_zero.2 (hA c).symm
      linarith
    · intro hL' c
      exact (sub_eq_zero.1 (key.2 (by linarith) c)).symm
  suffices h : ∀ (f : (Q.Generator 0 1 →₀ ZMod 2) →ₗ[ZMod 2] (Q.Generator 0 2 →₀ ZMod 2))
      (d : (Q.Generator 0 1 →₀ ZMod 2) →ₗ[ZMod 2] (Q.Generator 0 1 →₀ ZMod 2))
      (d' : (Q.Generator 0 2 →₀ ZMod 2) →ₗ[ZMod 2] (Q.Generator 0 2 →₀ ZMod 2)),
      f = HS.sameLevel (L 0 1) (fun v => L 0 2 v - L 1 2 θ) (HS.slot (HS.tri Q K 0 1 2) θ) →
      d = HS.sameLevel (L 0 1) (L 0 1) ((Q.pair 0 1 (by decide)).hatDifferential (J 0 1)) →
      d' = HS.sameLevel (fun v => L 0 2 v - L 1 2 θ) (fun v => L 0 2 v - L 1 2 θ)
        ((Q.pair 0 2 (by decide)).hatDifferential (J 0 2)) →
      ∀ hfd : f ∘ₗ d = d' ∘ₗ f, Function.Bijective (homologyMap f hfd) from
    h _ _ _ ((congrArg (HS.sameLevel A _) hS).trans h₃) h₁ h₂ hcomm
  rintro f d d' rfl rfl rfl hfd
  refine bijective_homologyMap_of_finrank_le hq.injective ?_
  obtain ⟨B, hB⟩ := PointedDiagram.exists_isLevel hv (Γ := ℤ)
  obtain ⟨B', hB'⟩ := PointedDiagram.exists_isLevel hv' (Γ := ℤ)
  have e₁ := HS.sameLevel_eq_of_difference fun x y hy =>
    HS.cast_sub_eq_of_mem_support (J := J) (i := 0) (j := 1) (by decide) hL
      (fun q hq => hv.mem_offCurves hq) hB hy
  have e₂ := HS.sameLevel_eq_of_difference (L := fun v => L 0 2 v - L 1 2 θ)
    (L' := fun v => L 0 2 v - L 1 2 θ) (A := B') (A' := B')
    (F := (Q.pair 0 2 (by decide)).hatDifferential (J 0 2)) fun x y hy => by
      rw [HS.cast_sub_eq_of_mem_support (J := J) (i := 0) (j := 2) (by decide) hL
        (fun q hq => hv'.mem_offCurves hq) hB' hy, sub_sub_sub_cancel_right]
  rw [← e₁, ← e₂]
  exact hrev.2.2 hv' B' B hB' hB

/-- Two classes of triangles through `θ` with the same corners differ, after a periodic class
`π` with all jumps is added to the second, by a loop at the third corner. -/
theorem exists_loop_difference (hθ : HS.HasPrescribedJumps Q θ) {x : Q.Generator 0 1}
    {v : Q.Generator 0 2}
    {ψ ψ' : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) x.1 θ.1 v.1} {μ μ' : ℤ}
    (hμ : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ' μ') :
    ∃ (π : WhitneyClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2)) θ.1 θ.1)
      (g : Q.Surface → ℤ)
      (φ : WhitneyClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 2)) v.1 v.1),
      IsDomain (range ∘ Q.curve 1) (range ∘ Q.curve 2) π g ∧ (∀ m, g (Q.w m) = 0) ∧
      IsMaslovIndex (range ∘ Q.curve 0) (range ∘ Q.curve 2) φ (μ' - μ) ∧
      ∀ q, (∀ i c, q ∉ range (Q.curve i c)) → ∀ {a a' : ℤ}, IsTriangleMultiplicity q ψ a →
        IsTriangleMultiplicity q ψ' a' →
          IsClassMultiplicity (range ∘ Q.curve 0) (range ∘ Q.curve 2) q φ (g q + a' - a) := by
  have ha := Q.isCurveFamily_curve 0
  have hb := Q.isCurveFamily_curve 1
  have hc := Q.isCurveFamily_curve 2
  have hab := HS.crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 1 by decide)
  have hbc := HS.crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 2 by decide)
  have hac := HS.crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 2 by decide)
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := HS.exists_isTriangleMultiplicities ψ'
  choose t hta htc using fun k => HS.exists_angle_notMem_two ha hb hc
    (HS.crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 0 by decide)) hbc k
  choose s hs using fun k => HS.exists_hasJump_second ha hb hc hf (hta k) (htc k)
  choose s' hs' using fun k => HS.exists_hasJump_second ha hb hc hf' (hta k) (htc k)
  obtain ⟨π₀, fπ, hfπ, hμπ, hwπ, hjπ⟩ := hθ.1 fun k => s k - s' k
  have hF : HS.IsTriangleMultiplicities (Q.curve 0) (Q.curve 1) (Q.curve 2)
      (spliceSecond π₀ ψ') (fπ + f') := fun q h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceSecond (a := range ∘ Q.curve 0) (b := range ∘ Q.curve 1)
      (c := range ∘ Q.curve 2) h₁ h₂ h₃
      ((hfπ q (HS.mem_offCurves_of_forall h₂ h₃) _).2 rfl) (hf' q h₁ h₂ h₃)
  obtain ⟨φ, hμφ, hφ⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac x.2.1 x.2.2
    θ.2.1 θ.2.2 v.2.1 v.2.2 v.2.1 v.2.2 hμ
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμπ hμ') hf hF fun k =>
      ⟨t k, s k, hta k, htc k, by
        have h := (hjπ k (t k) (htc k)).add (hs' k)
        rwa [sub_add_cancel] at h, hs k⟩
  refine ⟨π₀, fπ, φ, hfπ, hwπ, by simpa using hμφ, fun q hq a a' ha' ha'' => ?_⟩
  rw [(existsUnique_isTriangleMultiplicity (hq 0) (hq 1) (hq 2) _).unique ha'
      (hf q (hq 0) (hq 1) (hq 2)),
    (existsUnique_isTriangleMultiplicity (hq 0) (hq 1) (hq 2) _).unique ha''
      (hf' q (hq 0) (hq 1) (hq 2))]
  exact hφ q (hq 0) (hq 1) (hq 2)

/-- **The index is rigid at `θ`.**  With periodic classes of all jumps at `θ` and a relative
Maslov grading of the pair `(0, 2)` at `w`, two classes with the same corners have the same
`μ - 2 ∑ n_w`. -/
theorem triangle_maslov_rigid (hθ : HS.HasPrescribedJumps Q θ) (hrange : range w = range Q.w)
    {M : Q.Generator 0 2 → ℤ}
    (hM : ∀ (x y : Q.Generator 0 2)
      (φ : WhitneyClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 2)) x.1 y.1) (μ : ℤ)
      (nw : Fin k → ℤ), IsMaslovIndex (range ∘ Q.curve 0) (range ∘ Q.curve 2) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ Q.curve 0) (range ∘ Q.curve 2) (w i) φ (nw i)) →
      M x - M y = maslovDifference μ nw)
    {x : Q.Generator 0 1} {v : Q.Generator 0 2}
    {ψ ψ' : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) x.1 θ.1 v.1} {μ μ' : ℤ} {nw nw' : Fin k → ℤ}
    (hμ : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ' μ')
    (hn : ∀ i, IsTriangleMultiplicity (w i) ψ (nw i))
    (hn' : ∀ i, IsTriangleMultiplicity (w i) ψ' (nw' i)) :
    maslovDifference μ nw = maslovDifference μ' nw' := by
  obtain ⟨π, g, φ, -, hgw, hμφ, hφ⟩ := exists_loop_difference hθ hμ hμ'
  have hg : ∀ a, g (w a) = 0 ∧ ∀ i c, w a ∉ range (Q.curve i c) := fun a => by
    obtain ⟨m, hm⟩ : w a ∈ range Q.w := hrange ▸ mem_range_self a
    exact hm ▸ ⟨hgw m, HS.w_notMem_range m⟩
  have h := hM v v φ _ (fun a => g (w a) + nw' a - nw a) hμφ
    fun a => hφ _ (hg a).2 (hn a) (hn' a)
  simp only [maslovDifference, fun a => (hg a).1, zero_add, Finset.sum_sub_distrib, sub_self] at h ⊢
  linarith

/-- **Triangles through `θ` are rigid.**  With periodic classes at `θ` of all jumps, vanishing on
every component, and relative gradings of the pair `(0, 2)`, two classes with the same corners
have the same changes of the gradings. -/
theorem triangle_rigid (hz : ∀ a i c, z a ∉ range (Q.curve i c))
    (hθ : HS.HasPrescribedJumps Q θ)
    (hper : ∀ (π : WhitneyClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2)) θ.1 θ.1)
      (g : Q.Surface → ℤ), IsDomain (range ∘ Q.curve 1) (range ∘ Q.curve 2) π g →
      (∀ m, g (Q.w m) = 0) → ∀ j, ∑ i ∈ Finset.univ.filter (fun i => comp i = j), g (z i) = 0)
    {M : Q.Generator 0 2 → ℤ} {A : Q.Generator 0 2 → Fin r → ℚ}
    (hg : (ofPair Q w z hinj hrange 0 2 (by decide)).IsRelativeGrading comp M A)
    {x : Q.Generator 0 1} {v : Q.Generator 0 2}
    {ψ ψ' : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) x.1 θ.1 v.1} {μ μ' : ℤ} {nw nw' nz nz' : Fin k → ℤ}
    (hμ : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ' μ')
    (hn : ∀ i, IsTriangleMultiplicity (w i) ψ (nw i))
    (hn' : ∀ i, IsTriangleMultiplicity (w i) ψ' (nw' i))
    (hp : ∀ i, IsTriangleMultiplicity (z i) ψ (nz i))
    (hp' : ∀ i, IsTriangleMultiplicity (z i) ψ' (nz' i)) :
    maslovDifference μ nw = maslovDifference μ' nw' ∧
      ∀ j, alexanderDifference comp nw nz j = alexanderDifference comp nw' nz' j := by
  refine ⟨triangle_maslov_rigid hθ hrange hg.1 hμ hμ' hn hn', fun j => ?_⟩
  obtain ⟨π, g, φ, hgπ, hgw, -, hφ⟩ := exists_loop_difference hθ hμ hμ'
  have hw : ∀ a, g (w a) = 0 ∧ ∀ i c, w a ∉ range (Q.curve i c) := fun a => by
    obtain ⟨m, hm⟩ : w a ∈ range Q.w := hrange ▸ mem_range_self a
    exact hm ▸ ⟨hgw m, HS.w_notMem_range m⟩
  have h := hg.2 v v φ j (fun a => g (w a) + nw' a - nw a) (fun a => g (z a) + nz' a - nz a)
    (fun a _ => hφ _ (hw a).2 (hn a) (hn' a)) fun a _ => hφ _ (hz a) (hp a) (hp' a)
  have hπ : ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (g (z i) : ℚ) = 0 := by
    exact_mod_cast hper π g hgπ hgw j
  simp only [alexanderDifference, fun a => (hw a).1, zero_add, Int.cast_sub, Int.cast_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hπ, sub_self] at h ⊢
  linarith

/-- **The index is rigid at every corner.**  When some class leads from `θ` to every generator of
its pair, classes of triangles with any middle corner and the same corners have the same
`μ - 2 ∑ n_w`. -/
theorem triangle_maslov_rigid_of_joined (hθ : HS.HasPrescribedJumps Q θ)
    (hrange : range w = range Q.w) {M : Q.Generator 0 2 → ℤ}
    (hM : ∀ (x y : Q.Generator 0 2)
      (φ : WhitneyClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 2)) x.1 y.1) (μ : ℤ)
      (nw : Fin k → ℤ), IsMaslovIndex (range ∘ Q.curve 0) (range ∘ Q.curve 2) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ Q.curve 0) (range ∘ Q.curve 2) (w i) φ (nw i)) →
      M x - M y = maslovDifference μ nw)
    (hjoin : ∀ y : Q.Generator 1 2,
      Nonempty (WhitneyClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2)) θ.1 y.1))
    {x : Q.Generator 0 1} {y : Q.Generator 1 2} {v : Q.Generator 0 2}
    {ψ ψ' : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) x.1 y.1 v.1} {μ μ' : ℤ} {nw nw' : Fin k → ℤ}
    (hμ : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ' μ')
    (hn : ∀ i, IsTriangleMultiplicity (w i) ψ (nw i))
    (hn' : ∀ i, IsTriangleMultiplicity (w i) ψ' (nw' i)) :
    maslovDifference μ nw = maslovDifference μ' nw' := by
  have ha := Q.isCurveFamily_curve 0
  have hb := Q.isCurveFamily_curve 1
  have hc := Q.isCurveFamily_curve 2
  have hab := HS.crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 1 by decide)
  have hbc := HS.crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 2 by decide)
  have hac := HS.crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 2 by decide)
  have hwoff : ∀ a i c, w a ∉ range (Q.curve i c) := fun a => by
    obtain ⟨m, hm⟩ : w a ∈ range Q.w := hrange ▸ mem_range_self a
    exact hm ▸ HS.w_notMem_range m
  obtain ⟨π⟩ := hjoin y
  obtain ⟨μ₀, hμ₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc π
  choose n₀ hn₀ using fun a => CLS.exists_hasClassMultiplicity
    (a := range ∘ Q.curve 1) (b := range ∘ Q.curve 2) (hwoff a 1) (hwoff a 2) π
  have h := triangle_maslov_rigid hθ hrange hM (nw := fun a => n₀ a + nw a)
    (nw' := fun a => n₀ a + nw' a)
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμ₀ hμ)
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμ₀ hμ')
    (fun a => isTriangleMultiplicity_spliceSecond (hwoff a 0) (hwoff a 1) (hwoff a 2) (hn₀ a)
      (hn a))
    fun a => isTriangleMultiplicity_spliceSecond (hwoff a 0) (hwoff a 1) (hwoff a 2) (hn₀ a)
      (hn' a)
  simp only [maslovDifference, Finset.sum_add_distrib] at h ⊢
  linarith

/-- **Valid pairs of a quadruple.**  When the pairs `(0, 1)` and `(0, 2)` are valid and the
periodic classes of all jumps at `θ` vanish on every component, generators are joined and the
triangles are rigid, so the minus complexes are equivalent up to shifts. -/
theorem areRelativelyEquivalent_of_validQuadruple [DecidableEq Q.Surface]
    (h₁ : (ofPair Q w z hinj hrange 0 1 (by decide)).IsValid comp)
    (h₂ : (ofPair Q w z hinj hrange 0 2 (by decide)).IsValid comp)
    (hz : ∀ a i c, z a ∉ range (Q.curve i c)) (hjumps : HS.HasPrescribedJumps Q θ)
    (hper : ∀ (π : WhitneyClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2)) θ.1 θ.1)
      (g : Q.Surface → ℤ), IsDomain (range ∘ Q.curve 1) (range ∘ Q.curve 2) π g →
      (∀ m, g (Q.w m) = 0) → ∀ j, ∑ i ∈ Finset.univ.filter (fun i => comp i = j), g (z i) = 0)
    (hf : HS.QuadrupleFacts Q (Finset.univ.image z) J K θ)
    (hv : (Q.pair 0 1 (by decide)).VanishesOnPeriodic (Finset.univ.image z))
    (hrev : HS.RankLE (Q.pair 0 2 (by decide)) (J 0 2) (Finset.univ.image z)
      (Q.pair 0 1 (by decide)) (J 0 1) (Finset.univ.image z))
    (hends : MinusTriangle.Ends (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2)
      (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) (Fin.append w z))
    (hθ : minusDifferential (range ∘ Q.curve 1) (range ∘ Q.curve 2) w (J 1 2)
      (Finsupp.single θ 1) = 0)
    (hc : ∀ M A, (ofPair Q w z hinj hrange 0 1 (by decide)).IsRelativeGrading comp M A →
      Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
        (alexanderLevel comp A)
        ((ofPair Q w z hinj hrange 0 1 (by decide)).differential (J 0 1)))
    (hc' : ∀ M A, (ofPair Q w z hinj hrange 0 2 (by decide)).IsRelativeGrading comp M A →
      Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
        (alexanderLevel comp A)
        ((ofPair Q w z hinj hrange 0 2 (by decide)).differential (J 0 2))) :
    AreRelativelyEquivalent comp (ofPair Q w z hinj hrange 0 1 (by decide)) (J 0 1)
      (ofPair Q w z hinj hrange 0 2 (by decide)) (J 0 2) := by
  obtain ⟨M, A, hg⟩ := h₂.gradings
  exact areRelativelyEquivalent_of_quadruple hz hf hv hrev hends hθ hc hc' h₁.joined h₂.joined
    fun x v ψ ψ' μ μ' nw nw' nz nz' hμ hμ' hn hn' hp hp' =>
      triangle_rigid hz hjumps hper hg hμ hμ' hn hn' hp hp'

end LinkPointed

end FloerAnalysis.Link

end
