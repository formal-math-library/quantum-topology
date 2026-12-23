/-
The diagrams of two pairs of a quadruple have equivalent hat complexes.
-/
import Canon.FloerAnalysis.TriangleLevels
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.HS.DiagramAssembly
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# Assembly for a quadruple

The theorem on triangles and associativity gives, at levels compatible with all discs and
triangles, the equations of `HS.QuadrupleMaps`.  With the three cycles, the small map and the
passage of classes of discs along the triangles with the top generator these give the equivalence
of the hat complexes of the pairs `(0, 1)` and `(0, 2)`.

## Main results

* `FloerAnalysis.HS.quadrupleMaps_of_triangles`: the equations.
* `FloerAnalysis.HS.areEquivalent_of_quadruple`: the equivalence.
-/

noncomputable section

open scoped Manifold TensorProduct

namespace FloerAnalysis.HS

open HeegaardFloer Set

/-- The classes of discs from `x` to `y` pass to classes from `x'` to `y'` with the same index
and multiplicities at the basepoints, their totals at the marked points less the differences of
levels being the same. -/
def PassesClasses (D D' : PointedDiagram) (hk : D'.k = D.k) (z : Finset D.Surface)
    (z' : Finset D'.Surface) (A : D.Generator → ℚ) (A' : D'.Generator → ℚ)
    (x y : D.Generator) (x' y' : D'.Generator) : Prop :=
  ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (μ : ℤ) (f : D.Surface → ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    ∃ (φ' : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper))
        (x' : SymmetricProductSpace D'.Surface D'.d) y') (f' : D'.Surface → ℤ),
      IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) φ' μ ∧
      IsDomain (range ∘ D'.lower) (range ∘ D'.upper) φ' f' ∧
      (∀ i, f' (D'.w i) = f (D.w (Fin.cast hk i))) ∧
      ((∑ p ∈ z', f' p : ℤ) : ℚ) - (A' x' - A' y') = ((∑ p ∈ z, f p : ℤ) : ℚ) - (A x - A y)

/-- The degree passes with the classes. -/
theorem PassesClasses.hasDegreeDifference {D D' : PointedDiagram} {hk : D'.k = D.k}
    {z : Finset D.Surface} {z' : Finset D'.Surface} {A : D.Generator → ℚ}
    {A' : D'.Generator → ℚ} {x y : D.Generator} {x' y' : D'.Generator}
    (h : PassesClasses D D' hk z z' A A' x y x' y') {m : ℤ}
    (hm : D.HasDegreeDifference x y m) : D'.HasDegreeDifference x' y' m := by
  obtain ⟨φ, μ, nw, hμ, hw, rfl⟩ := hm
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨φ', f', hμ', hf', hw', -⟩ := h φ μ f hμ hf
  refine ⟨φ', μ, nw ∘ Fin.cast hk, hμ', fun i => (hf' _ (D'.w_notMem i) _).2 ?_, ?_⟩
  · rw [hw' i, ← (hf _ (D.w_notMem _) _).1 (hw _), Function.comp_apply]
  · simp only [maslovDifference]
    congr 2
    exact (Fintype.sum_equiv (finCongr hk) _ _ fun i => rfl).symm

/-- Integer levels of the second diagram differ from the rational ones as those of the first. -/
theorem PassesClasses.transfer {D D' : PointedDiagram} {hk : D'.k = D.k}
    {z : Finset D.Surface} {z' : Finset D'.Surface} {A : D.Generator → ℚ}
    {A' : D'.Generator → ℚ} {x y : D.Generator} {x' y' : D'.Generator}
    (h : PassesClasses D D' hk z z' A A' x y x' y')
    (hoff : ∀ p ∈ z, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hoff' : ∀ p ∈ z', p ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper))
    (hcard : z'.card = z.card) {B : D.Generator → ℤ} {B' : D'.Generator → ℤ}
    (hB : D.IsLevel z B) (hB' : D'.IsLevel z' B') (hj : Joined D x y) :
    ((B x - B y : ℤ) : ℚ) - (A x - A y) = ((B' x' - B' y' : ℤ) : ℚ) - (A' x' - A' y') := by
  obtain ⟨φ, c, hc⟩ := hj
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  obtain ⟨φ', f', -, hf', hw', hsum⟩ := h φ μ f hμ hf
  have hc' : ∀ i, IsClassMultiplicity (range ∘ D'.lower) (range ∘ D'.upper) (D'.w i) φ' c :=
    fun i => (hf' _ (D'.w_notMem i) c).2
      (by rw [hw' i, ← (hf _ (D.w_notMem _) c).1 (hc _)])
  have e := hB x y φ c f hc fun p hp => (hf p (hoff p hp) _).2 rfl
  have e' := hB' x' y' φ' c f' hc' fun p hp => (hf' p (hoff' p hp) _).2 rfl
  simp only [Finset.sum_sub_distrib, Finset.sum_const, hcard] at e e'
  rw [e, e']
  push_cast at hsum ⊢
  linear_combination -hsum

variable {D : MultiDiagram 4} {z : Finset D.Surface}
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {A : ∀ i j, D.Generator i j → ℚ} {i j : Fin 4}

/-- Along an entry of the differential of a pair compatible levels differ as levels of the pair
do. -/
theorem cast_sub_eq_of_mem_support (h : i < j) (hA : D.IsLevelSystem z A)
    (hz : ∀ p ∈ z, p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j))
    {B : D.Generator i j → ℤ} (hB : (D.pair i j h.ne).IsLevel z B) {x y : D.Generator i j}
    (hy : y ∈ ((D.pair i j h.ne).hatDifferential (J i j) (Finsupp.single x 1)).support) :
    ((B x - B y : ℤ) : ℚ) = A i j x - A i j y := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.curve i) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.curve j)) :=
    (D.pair i j h.ne).finite_generator
  rw [Finsupp.mem_support_iff] at hy
  obtain ⟨φ, -, ⟨-, hw⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne hy)
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hn : ∀ p ∈ z, IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) p φ (f p) :=
    fun p hp => (hf p (hz p hp) _).2 rfl
  rw [hB x y φ 0 f (fun m => (hw m 0).2 rfl) hn, hA.1 i j h x y φ hw f hn]
  simp

/-- The differential of a pair does not raise compatible levels. -/
theorem level_le_of_levelSystem (Δ : MultiAnalyticData D) (h : i < j) (hA : D.IsLevelSystem z A)
    (hJ : (Δ.pairData i j h.ne).IsPath (J i j))
    (hv : (D.pair i j h.ne).VanishesOnPeriodic z) :
    ∀ x, ∀ y ∈ ((D.pair i j h.ne).hatDifferential (J i j) (Finsupp.single x 1)).support,
      A i j y ≤ A i j x := fun x y hy => by
  obtain ⟨B, hB⟩ := PointedDiagram.exists_isLevel hv (Γ := ℤ)
  have hle := PointedDiagram.level_le_of_mem_support (Δ.pairData i j h.ne).toNearlySymmetricData
    hJ hv hB hy
  rw [← sub_nonneg, ← cast_sub_eq_of_mem_support h hA (fun p hp => hv.mem_offCurves hp) hB hy,
    Int.cast_nonneg_iff, sub_nonneg]
  exact hle

variable {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {θ : D.Generator 1 2} {θ' : D.Generator 2 3} {θ'' : D.Generator 1 3}

/-- The triangle map of three families of the quadruple. -/
abbrev tri (D : MultiDiagram 4)
    (K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (i j l : Fin 4) :=
  triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w (K i j l)

/-- A map that does not raise the level of a basis of tensors, on the tensors of generators. -/
theorem level_le_tmul {ι κ G : Type*} {A₁ : ι → ℚ} {A₂ : κ → ℚ} {A₃ : G → ℚ}
    {f : (ι →₀ ZMod 2) ⊗[ZMod 2] (κ →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    (h : DoesNotRaiseLevel ((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct
      (Finsupp.basisSingleOne (R := ZMod 2))) (tensorLevel A₁ A₂) A₃ f) :
    ∀ x y, ∀ v ∈ (f (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1)).support,
      A₃ v ≤ A₁ x + A₂ y := fun x y v hv =>
  h (x, y) v (by simpa using hv)

/-- **The equations of a handleslide quadruple.** -/
theorem quadrupleMaps_of_triangles
    (hchain : ∀ i j l (hij : i < j) (hjl : j < l),
      IsFilteredChainMap ((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct
          (Finsupp.basisSingleOne (R := ZMod 2))) (tensorLevel (A i j) (A j l)) (A i l)
        (tensorDifferential ((D.pair i j hij.ne).hatDifferential (J i j))
          ((D.pair j l hjl.ne).hatDifferential (J j l)))
        ((D.pair i l (hij.trans hjl).ne).hatDifferential (J i l)) (tri D K i j l))
    (hassoc : AreFilteredHomotopic (((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct
        (Finsupp.basisSingleOne (R := ZMod 2))).tensorProduct
          (Finsupp.basisSingleOne (R := ZMod 2)))
      (tensorLevel (tensorLevel (A 0 1) (A 1 2)) (A 2 3)) (A 0 3)
      (tensorDifferential (tensorDifferential ((D.pair 0 1 (by decide)).hatDifferential (J 0 1))
          ((D.pair 1 2 (by decide)).hatDifferential (J 1 2)))
        ((D.pair 2 3 (by decide)).hatDifferential (J 2 3)))
      ((D.pair 0 3 (by decide)).hatDifferential (J 0 3))
      (tri D K 0 2 3 ∘ₗ (tri D K 0 1 2).rTensor _)
      ((tri D K 0 1 3 ∘ₗ (tri D K 1 2 3).lTensor _) ∘ₗ
        (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap))
    (hle : ∀ j (h : (0 : Fin 4) < j), ∀ x,
      ∀ y ∈ ((D.pair 0 j h.ne).hatDifferential (J 0 j) (Finsupp.single x 1)).support,
        A 0 j y ≤ A 0 j x)
    (hθ : (D.pair 1 2 (by decide)).hatDifferential (J 1 2) (Finsupp.single θ 1) = 0)
    (hθ' : (D.pair 2 3 (by decide)).hatDifferential (J 2 3) (Finsupp.single θ' 1) = 0)
    (hθ'' : (D.pair 1 3 (by decide)).hatDifferential (J 1 3) (Finsupp.single θ'' 1) = 0)
    (hprod : tri D K 1 2 3 (Finsupp.single θ 1 ⊗ₜ Finsupp.single θ' 1) = Finsupp.single θ'' 1)
    (hlevel : A 1 3 θ'' = A 1 2 θ + A 2 3 θ')
    (hsmall : Function.Bijective (sameLevel (A 0 1) (fun v => A 0 3 v - A 1 3 θ'')
      (slot (tri D K 0 1 3) θ''))) :
    QuadrupleMaps ((D.pair 0 1 (by decide)).hatDifferential (J 0 1))
      ((D.pair 0 2 (by decide)).hatDifferential (J 0 2))
      ((D.pair 0 3 (by decide)).hatDifferential (J 0 3)) (A 0 1) (A 0 2) (A 0 3) (A 1 2) (A 1 3)
      (A 2 3) (tri D K 0 1 2) θ := by
  have h₁ := hchain 0 1 2 (by decide) (by decide)
  have h₂ := hchain 0 2 3 (by decide) (by decide)
  have h₃ := hchain 0 1 3 (by decide) (by decide)
  obtain ⟨H, hH, hhom⟩ := hassoc
  exact
    { level_le₀₁ := hle 1 (by decide)
      level_le₀₂ := hle 2 (by decide)
      level_le₀₃ := hle 3 (by decide)
      comm₁ := slot_comm h₁.1 hθ
      map_level_le₁ := level_le_tmul h₁.2
      assoc := ⟨_, _, tri D K 0 2 3, tri D K 0 1 3, tri D K 1 2 3, H, θ', θ'', h₂.1,
        level_le_tmul h₂.2, hhom,
        fun x y t v hv => hH ((x, y), t) v (by simpa using hv),
        hθ, hθ', hprod, hlevel, slot_comm h₃.1 hθ'',
        slot_level_le (level_le_tmul h₃.2) θ'', hsmall⟩ }

/-- The pairs joined by a rigid triangle with `θ`. -/
def TopJoined (D : MultiDiagram 4)
    (K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (θ : D.Generator 1 2) (x : D.Generator 0 1) (x' : D.Generator 0 2) : Prop :=
  (rigidTriangles (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) D.w (K 0 1 2)
    x.1 θ.1 x'.1).Nonempty

/-- An entry of the triangle map comes from a rigid triangle. -/
theorem topJoined_of_mem_support {x : D.Generator 0 1} {x' : D.Generator 0 2}
    (h : x' ∈ (tri D K 0 1 2 (Finsupp.single x 1 ⊗ₜ Finsupp.single θ 1)).support) :
    TopJoined D K θ x x' := by
  classical
  have : Finite (D.Generator 0 2) := (D.pair 0 2 (by decide)).finite_generator
  have := Fintype.ofFinite (D.Generator 0 2)
  by_contra hne
  rw [Finsupp.mem_support_iff] at h
  apply h
  rw [tri, triangleMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_single_tmul_single, mul_one, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Finsupp.single_apply]
  split_ifs with e
  · subst e
    rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.ncard_empty, Nat.cast_zero]
  · rfl

/-- **Equivalence for a handleslide quadruple.**  If the equations hold for no levels and, when
`z` filters, for compatible levels, if classes pass in both directions along the triangles with
`θ` and the opposite inequalities of dimensions hold, then the hat complexes of the pairs
`(0, 1)` and `(0, 2)` are equivalent. -/
theorem areEquivalent_of_quadruple
    (hsq : (D.pair 0 1 (by decide)).hatDifferential (J 0 1) ∘ₗ
      (D.pair 0 1 (by decide)).hatDifferential (J 0 1) = 0)
    (hsq' : (D.pair 0 2 (by decide)).hatDifferential (J 0 2) ∘ₗ
      (D.pair 0 2 (by decide)).hatDifferential (J 0 2) = 0)
    (hplain : QuadrupleMaps ((D.pair 0 1 (by decide)).hatDifferential (J 0 1))
      ((D.pair 0 2 (by decide)).hatDifferential (J 0 2))
      ((D.pair 0 3 (by decide)).hatDifferential (J 0 3)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ : D.Generator 1 2 => 0) (fun _ : D.Generator 1 3 => 0)
      (fun _ : D.Generator 2 3 => 0) (tri D K 0 1 2) θ)
    (hpass : ∀ x x' y y', TopJoined D K θ x x' → TopJoined D K θ y y' →
      PassesClasses (D.pair 0 1 (by decide)) (D.pair 0 2 (by decide)) rfl ∅ ∅ (fun _ => 0)
          (fun _ => 0) x y x' y' ∧
        PassesClasses (D.pair 0 2 (by decide)) (D.pair 0 1 (by decide)) rfl ∅ ∅ (fun _ => 0)
          (fun _ => 0) x' y' x y)
    (hrank : Module.finrank (ZMod 2) (differentialHomology (sameLevel (fun _ => (0 : ℤ))
        (fun _ => 0) ((D.pair 0 2 (by decide)).hatDifferential (J 0 2)))) ≤
      Module.finrank (ZMod 2) (differentialHomology (sameLevel (fun _ => (0 : ℤ))
        (fun _ => 0) ((D.pair 0 1 (by decide)).hatDifferential (J 0 1)))))
    (hvan : (D.pair 0 1 (by decide)).VanishesOnPeriodic z ↔
      (D.pair 0 2 (by decide)).VanishesOnPeriodic z)
    (hfilt : (D.pair 0 1 (by decide)).VanishesOnPeriodic z → ∃ A : ∀ i j, D.Generator i j → ℚ,
      D.IsLevelSystem z A ∧
      QuadrupleMaps ((D.pair 0 1 (by decide)).hatDifferential (J 0 1))
        ((D.pair 0 2 (by decide)).hatDifferential (J 0 2))
        ((D.pair 0 3 (by decide)).hatDifferential (J 0 3)) (A 0 1) (A 0 2) (A 0 3) (A 1 2) (A 1 3)
        (A 2 3) (tri D K 0 1 2) θ ∧
      (∀ x x', TopJoined D K θ x x' → ∃ m : ℤ, (m : ℚ) = A 0 1 x + A 1 2 θ - A 0 2 x') ∧
      ∀ x x' y y', TopJoined D K θ x x' → TopJoined D K θ y y' →
        PassesClasses (D.pair 0 1 (by decide)) (D.pair 0 2 (by decide)) rfl z z (A 0 1) (A 0 2)
            x y x' y' ∧
          PassesClasses (D.pair 0 2 (by decide)) (D.pair 0 1 (by decide)) rfl z z (A 0 2) (A 0 1)
            x' y' x y)
    (hrankz : (D.pair 0 1 (by decide)).VanishesOnPeriodic z →
      ∀ (B : D.Generator 0 1 → ℤ) (B' : D.Generator 0 2 → ℤ),
        (D.pair 0 1 (by decide)).IsLevel z B → (D.pair 0 2 (by decide)).IsLevel z B' →
        Module.finrank (ZMod 2) (differentialHomology (sameLevel B' B'
            ((D.pair 0 2 (by decide)).hatDifferential (J 0 2)))) ≤
          Module.finrank (ZMod 2) (differentialHomology (sameLevel B B
            ((D.pair 0 1 (by decide)).hatDifferential (J 0 1))))) :
    AreHatEquivalent (D.pair 0 1 (by decide)) (J 0 1) z (D.pair 0 2 (by decide)) (J 0 2) z := by
  have := (D.pair 0 1 (by decide)).finite_generator
  have := (D.pair 0 2 (by decide)).finite_generator
  refine areEquivalent_of_quadrupleMaps (R := TopJoined D K θ)
    (PointedDiagram.isRelativelyGradedComplex_hat hsq fun _ _ _ => le_rfl)
    (PointedDiagram.isRelativelyGradedComplex_hat hsq' fun _ _ _ => le_rfl)
    (fun x => ⟨_, 0, PointedDiagram.isClassMultiplicity_refl x⟩) (fun x => ⟨_, 0, PointedDiagram.isClassMultiplicity_refl x⟩)
    (fun _ _ hx => topJoined_of_mem_support hx)
    (fun x x' y y' m hx hy => ⟨(hpass x x' y y' hx hy).1.hasDegreeDifference,
      (hpass x x' y y' hx hy).2.hasDegreeDifference⟩)
    hplain hrank hvan (fun h => PointedDiagram.exists_isLevel h)
    (fun h => PointedDiagram.exists_isLevel h) (fun hv => ?_) hrankz
  obtain ⟨A, hA, hq, hint, hp⟩ := hfilt hv
  have hv' := hvan.1 hv
  exact ⟨_, _, _, _, _, _, hq,
    { diff := fun B hB x y hy => cast_sub_eq_of_mem_support (i := 0) (j := 1) (by decide) hA
        (fun p hp => hv.mem_offCurves hp) hB hy
      diff' := fun B hB x y hy => cast_sub_eq_of_mem_support (i := 0) (j := 2) (by decide) hA
        (fun p hp => hv'.mem_offCurves hp) hB hy
      integral := hint
      transfer := fun B B' hB hB' x x' y y' hx hy hj => hj.elim
        (fun hj => (hp x x' y y' hx hy).1.transfer (fun p hp => hv.mem_offCurves hp)
          (fun p hp => hv'.mem_offCurves hp) rfl hB hB' hj)
        fun hj => ((hp x x' y y' hx hy).2.transfer (fun p hp => hv'.mem_offCurves hp)
          (fun p hp => hv.mem_offCurves hp) rfl hB' hB hj).symm }⟩

end FloerAnalysis.HS
