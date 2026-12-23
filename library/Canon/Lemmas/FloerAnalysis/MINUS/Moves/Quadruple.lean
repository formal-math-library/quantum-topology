/-
The minus complexes of two pairs of a quadruple are equivalent.
-/
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FloerAnalysis.Grid.OneBasepoint
import Canon.Lemmas.FloerAnalysis.HS.SlideReduction
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Equivalence

/-!
# The minus complexes of two pairs of a quadruple

Let a quadruple of families with one basepoint have the facts that give the equivalence of the
hat complexes of its pairs `(0, 1)` and `(0, 2)`, and let the triangles of the first three
families count into the minus complexes.  Then the triangle map with the cycle `θ` in its second
variable is, at `U = 0`, bijective on the homology of the associated graded complexes: the facts
give injectivity and the reverse comparison of ranks the rest.  So the minus complexes of the two
pairs are equivalent up to shifts of the gradings.

## Main definitions

* `FloerAnalysis.DoublyPointed.ofPair`: two families of a multi-diagram with two points.

## Main results

* `FloerAnalysis.DoublyPointed.areRelativelyEquivalent_of_quadruple`: the equivalence.
-/

open scoped Manifold ContDiff TensorProduct

open HeegaardFloer Set

noncomputable section

namespace FloerAnalysis

/-- Two families of a multi-diagram with one basepoint, and a further point. -/
abbrev DoublyPointed.ofPair {n : ℕ} (Q : MultiDiagram n) (m : Fin Q.k) (hk : Q.k = 1)
    (z : Q.Surface) (i j : Fin n) (h : i ≠ j) : DoublyPointed :=
  ⟨Q.pair i j h, m, hk, z⟩

section Hat

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} [Subsingleton (Fin k)]

/-- With one index the triangle map sees only the one basepoint. -/
theorem triangleMap_eq_one (a b c : Fin d → Set S) (w : Fin k → S) (i₀ : Fin k)
    (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    triangleMap a b c w K = triangleMap a b c (fun _ : Fin 1 => w i₀) K := by
  have h : rigidTriangles a b c w K = rigidTriangles a b c (fun _ : Fin 1 => w i₀) K := by
    refine funext₃ fun x y v => Set.ext fun u => exists_congr fun ψ => and_congr_left fun _ => ?_
    exact ⟨fun hψ _ => hψ i₀, fun hψ i => Subsingleton.elim i₀ i ▸ hψ 0⟩
  rw [triangleMap, triangleMap, h]

end Hat

section Graded

variable {G G' : Type*} [Finite G] [Finite G'] {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
  {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}

/-- Injective on homology that is no larger in the target, a map is bijective on it. -/
theorem bijective_homologyMap_of_finrank_le {h : f ∘ₗ d = d' ∘ₗ f}
    (hf : Function.Injective (homologyMap f h))
    (hle : Module.finrank (ZMod 2) (differentialHomology d') ≤
      Module.finrank (ZMod 2) (differentialHomology d)) :
    Function.Bijective (homologyMap f h) := by
  have := finite_differentialHomology d
  have := finite_differentialHomology d'
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hf) hle)).1 hf⟩

end Graded

variable {Q : MultiDiagram 4} {m : Fin Q.k} {hk : Q.k = 1} {z : Q.Surface}
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}

include hk in
/-- At `U = 0` the minus differential of a pair is its hat differential. -/
theorem DoublyPointed.constantPart_differential_ofPair {i j : Fin 4} (h : i ≠ j)
    {M : Q.Generator i j → ℤ} {A : Q.Generator i j → Fin 1 → ℚ}
    (hg : (DoublyPointed.ofPair Q m hk z i j h).IsRelativeGrading M A) :
    constantPart ((DoublyPointed.ofPair Q m hk z i j h).differential (J i j)) =
      (Q.pair i j h).hatDifferential (J i j) := by
  have : Subsingleton (Fin Q.k) := hk ▸ inferInstance
  have : Finite ↥(torus (range ∘ Q.curve i) ∩ torus (range ∘ Q.curve j)) :=
    (Q.pair i j h).finite_generator
  rw [DoublyPointed.differential, Grid.constantPart_minusDifferential_eq hg.1,
    Grid.hatDifferential_eq_one (D := Q.pair i j h) m]

/-- Along the entries of a hat differential a level of a system and an Alexander grading are
equal together. -/
theorem DoublyPointed.level_eq_iff_ofPair {i j : Fin 4} (h : i < j) (hk : Q.k = 1)
    {M : Q.Generator i j → ℤ} {A : Q.Generator i j → Fin 1 → ℚ}
    (hg : (DoublyPointed.ofPair Q m hk z i j h.ne).IsRelativeGrading M A)
    {L : ∀ i j, Q.Generator i j → ℚ} (hL : Q.IsLevelSystem {z} L)
    (hz : z ∈ offCurves (range ∘ Q.curve i) (range ∘ Q.curve j)) {x y : Q.Generator i j}
    (hy : (Q.pair i j h.ne).hatDifferential (J i j) (Finsupp.single x 1) y ≠ 0) :
    A y = A x ↔ L i j y = L i j x := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ Q.curve i) ∩
      torus.model SymmetricProductSpace.mk (range ∘ Q.curve j)) :=
    (Q.pair i j h.ne).finite_generator
  obtain ⟨φ, -, ⟨-, hw⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne hy)
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hn : IsClassMultiplicity (range ∘ Q.curve i) (range ∘ Q.curve j) z φ (f z) :=
    (hf z hz _).2 rfl
  have e := hg.2 x y φ 0 (fun _ => 0) (fun _ => f z) (fun _ _ => (hw m 0).2 rfl)
    fun _ _ => hn
  have e' := hL.1 i j h x y φ hw f fun p hp => by rwa [Finset.mem_singleton.1 hp]
  simp only [alexanderDifference, id_eq, Finset.sum_filter, Fin.sum_univ_one, if_true,
    Finset.sum_singleton, Int.cast_zero, sub_zero] at e e'
  rw [funext_iff, Fin.forall_fin_one]
  constructor <;> intro hxy <;> linarith

variable {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {θ : Q.Generator 1 2}

/-- **The minus complexes of the pairs `(0, 1)` and `(0, 2)` of a quadruple.**  They are equivalent
up to shifts of the gradings, if the quadruple has the facts of the hat complexes at the further
point and ranks do not grow from the first pair to the second, if the triangles count into the
minus complexes, `θ` is a cycle there, both complexes are filtered, generators are joined,
triangle classes through `θ` with the same corners agree on `μ - 2 n_w` and `n_z - n_w`, and
rigid triangles are non-negative at the further point. -/
theorem DoublyPointed.areRelativelyEquivalent_of_quadruple (hk : Q.k = 1)
    (hf : HS.QuadrupleFacts Q {z} J K θ)
    (hv : (Q.pair 0 1 (by decide)).VanishesOnPeriodic {z})
    (hrev : HS.RankLE (Q.pair 0 2 (by decide)) (J 0 2) {z} (Q.pair 0 1 (by decide)) (J 0 1) {z})
    (hends : MinusTriangle.Ends (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2)
      (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) (fun _ : Fin 1 => Q.w m))
    (hθ : minusDifferential (range ∘ Q.curve 1) (range ∘ Q.curve 2) (fun _ : Fin 1 => Q.w m)
      (J 1 2) (Finsupp.single θ 1) = 0)
    (hc : ∀ M A, (DoublyPointed.ofPair Q m hk z 0 1 (by decide)).IsRelativeGrading M A →
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
        (alexanderLevel id A)
        ((DoublyPointed.ofPair Q m hk z 0 1 (by decide)).differential (J 0 1)))
    (hc' : ∀ M A, (DoublyPointed.ofPair Q m hk z 0 2 (by decide)).IsRelativeGrading M A →
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
        (alexanderLevel id A)
        ((DoublyPointed.ofPair Q m hk z 0 2 (by decide)).differential (J 0 2)))
    (hjoin : ∀ x y : Q.Generator 0 1,
      Nonempty (WhitneyClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1)) x.1 y.1))
    (hjoin' : ∀ x y : Q.Generator 0 2,
      Nonempty (WhitneyClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 2)) x.1 y.1))
    (hrigid : ∀ (x : Q.Generator 0 1) (v : Q.Generator 0 2)
      (ψ ψ' : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 2)) x.1 θ.1 v.1) (μ μ' n n' p p' : ℤ),
      IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ μ →
      IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ' μ' →
      IsTriangleMultiplicity (Q.w m) ψ n → IsTriangleMultiplicity (Q.w m) ψ' n' →
      IsTriangleMultiplicity z ψ p → IsTriangleMultiplicity z ψ' p' →
        μ - 2 * n = μ' - 2 * n' ∧ p - n = p' - n')
    (hpos : ∀ (x : Q.Generator 0 1) (v : Q.Generator 0 2)
      (ψ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 2)) x.1 θ.1 v.1),
      IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) (K 0 1 2) ψ).Nonempty →
      ∀ n, IsTriangleMultiplicity z ψ n → 0 ≤ n) :
    (DoublyPointed.ofPair Q m hk z 0 1 (by decide)).AreRelativelyEquivalent (J 0 1)
      (DoublyPointed.ofPair Q m hk z 0 2 (by decide)) (J 0 2) := by
  intro M A hg M' A' hg'
  have : Subsingleton (Fin Q.k) := hk ▸ inferInstance
  have : Finite (Q.Generator 0 1) := (Q.pair 0 1 (by decide)).finite_generator
  have : Finite (Q.Generator 0 2) := (Q.pair 0 2 (by decide)).finite_generator
  have hv' := hrev.2.1.2 hv
  have hz₁ : z ∈ offCurves (range ∘ Q.curve 0) (range ∘ Q.curve 1) :=
    hv.mem_offCurves (Finset.mem_singleton_self z)
  have hz₂ : z ∈ offCurves (range ∘ Q.curve 0) (range ∘ Q.curve 2) :=
    hv'.mem_offCurves (Finset.mem_singleton_self z)
  have hzc : ∀ k, z ∉ range (Q.curve 0 k) ∧ z ∉ range (Q.curve 1 k) ∧ z ∉ range (Q.curve 2 k) :=
    fun k => ⟨fun h => hz₁ (Or.inl (mem_iUnion.2 ⟨k, h⟩)),
      fun h => hz₁ (Or.inr (mem_iUnion.2 ⟨k, h⟩)), fun h => hz₂ (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩
  refine MinusTriangle.exists_filteredHomotopyEquivalent_shift (α := Q.curve 0) (β := Q.curve 1)
    (γ := Q.curve 2) (w := Q.w m) (z := z)
    (Q.pair 0 1 (by decide)).isCurveFamily_lower (Q.pair 1 2 (by decide)).isCurveFamily_lower
    (Q.pair 0 2 (by decide)).isCurveFamily_upper (Q.pair 0 1 (by decide)).crosses
    (Q.pair 1 2 (by decide)).crosses (Q.pair 0 2 (by decide)).crosses
    (fun k => ⟨fun h => Q.w_notMem m 0 (mem_iUnion.2 ⟨k, h⟩),
      fun h => Q.w_notMem m 1 (mem_iUnion.2 ⟨k, h⟩),
      fun h => Q.w_notMem m 2 (mem_iUnion.2 ⟨k, h⟩)⟩)
    hzc hends θ hθ hg.1 hg.2 hg'.1 hg'.2 (hc M A hg) (hc' M' A' hg') hjoin hjoin' hrigid hpos
    fun t ht hcomm => ?_
  obtain ⟨L, hL, hq, -, -⟩ := hf.filtered hv
  have hS : HS.slot (triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2)
      (fun _ : Fin 1 => Q.w m) (K 0 1 2)) θ = HS.slot (HS.tri Q K 0 1 2) θ := by
    rw [HS.tri, triangleMap_eq_one _ _ _ Q.w m]
  have h₁ : HS.sameLevel A A (constantPart
        ((DoublyPointed.ofPair Q m hk z 0 1 (by decide)).differential (J 0 1))) =
      HS.sameLevel (L 0 1) (L 0 1) ((Q.pair 0 1 (by decide)).hatDifferential (J 0 1)) := by
    rw [DoublyPointed.constantPart_differential_ofPair _ hg]
    exact HS.projEntries_congr fun x y =>
      DoublyPointed.level_eq_iff_ofPair (i := 0) (j := 1) (by decide) hk hg hL hz₁
  have h₂ : HS.sameLevel (fun v j => A' v j - t) (fun v j => A' v j - t) (constantPart
        ((DoublyPointed.ofPair Q m hk z 0 2 (by decide)).differential (J 0 2))) =
      HS.sameLevel (fun v => L 0 2 v - L 1 2 θ) (fun v => L 0 2 v - L 1 2 θ)
        ((Q.pair 0 2 (by decide)).hatDifferential (J 0 2)) := by
    rw [DoublyPointed.constantPart_differential_ofPair _ hg']
    refine HS.projEntries_congr fun x y hy => ?_
    rw [sub_left_inj,
      ← DoublyPointed.level_eq_iff_ofPair (i := 0) (j := 2) (by decide) hk hg' hL hz₂ hy]
    simp only [funext_iff, sub_left_inj]
  have h₃ : HS.sameLevel A (fun v j => A' v j - t) (HS.slot (HS.tri Q K 0 1 2) θ) =
      HS.sameLevel (L 0 1) (fun v => L 0 2 v - L 1 2 θ) (HS.slot (HS.tri Q K 0 1 2) θ) := by
    refine HS.projEntries_congr fun x v hxv => ?_
    rw [HS.slot_apply] at hxv
    obtain ⟨u, ψ, hψ, -, -⟩ := HS.topJoined_of_mem_support (Finsupp.mem_support_iff.2 hxv)
    obtain ⟨p, hp⟩ := exists_isTriangleMultiplicity (p := z) (fun k => (hzc k).1)
      (fun k => (hzc k).2.1) (fun k => (hzc k).2.2) ψ
    have e := ht x v ψ 0 p ((hψ m 0).2 rfl) hp
    have e' := hL.2 0 1 2 (by decide) (by decide) x θ v ψ hψ (fun _ => p)
      fun q hq => by rwa [Finset.mem_singleton.1 hq]
    simp only [Finset.sum_singleton, Int.cast_zero, sub_zero] at e e'
    rw [funext_iff, Fin.forall_fin_one]
    constructor <;> intro hxy <;> linarith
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

end FloerAnalysis
