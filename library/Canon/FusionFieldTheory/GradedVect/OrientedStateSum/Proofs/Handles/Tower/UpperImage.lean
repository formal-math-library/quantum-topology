/-
The path from the graph of minus a function on space to the upper edge of a seam.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StandardImage

/-!
# The part below a level of a function on space as the upper edge of a seam

Let a closed oriented manifold be cut at a seam, and let its part above the seam lie in space,
preserving orientation, below a level zero of a function `T`, so that on the band round the seam
`T` is a negative multiple of the height. Then a path of bordisms avoiding the intervals of the
first two directions runs from the graph of minus `T` over one step, from the level zero to above
all points, to the upper edge of the seam. Its family of embeddings is a family for the lower edge
of the seam turned upside down, read with the last coordinate negated, and linear maps of the
tangent spaces to the fibres give its graph.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_upperSeamPath`: the path.
-/

open Bundle Module Set Function Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The coordinates of the ambient space with the last one negated. -/
def negHeight (R : ℕ) : (Fin R → ℝ) × (Fin 3 → ℝ) →L[ℝ] (Fin R → ℝ) × (Fin 3 → ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.pi fun i : Fin 3 =>
    if i = 2 then -ContinuousLinearMap.proj i else ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ _ _))

theorem negHeight_two {R : ℕ} (z : (Fin R → ℝ) × (Fin 3 → ℝ)) :
    (negHeight R z).2 2 = -z.2 2 := by
  simp [negHeight]

theorem negHeight_of_ne {R : ℕ} (z : (Fin R → ℝ) × (Fin 3 → ℝ)) {i : Fin 3} (hi : i ≠ 2) :
    (negHeight R z).2 i = z.2 i := by
  simp [negHeight, hi]

theorem negHeight_negHeight {R : ℕ} (z : (Fin R → ℝ) × (Fin 3 → ℝ)) :
    negHeight R (negHeight R z) = z := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i = 2
  · subst hi
    rw [negHeight_two, negHeight_two, neg_neg]
  · rw [negHeight_of_ne _ hi, negHeight_of_ne _ hi]

theorem negHeight_padProd {R R' : ℕ} (z : (Fin R → ℝ) × (Fin 3 → ℝ)) :
    negHeight R' (padProd R R' 3 z) = padProd R R' 3 (negHeight R z) :=
  rfl

theorem negHeight_levelCoords (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    negHeight 1 (levelCoords T x) = levelCoords (fun y => -T y) x := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [negHeight, levelCoords, heightPoint]

/-- The intervals from those of one step of the graph to those of the upper edge of a seam. -/
def upperSeamPathIntervals (s : ℝ) (hts : Monotone ![0, s]) {r : ℝ} (hr : 0 < r) (i : Fin 3) :
    IntSimplex (seamLevel ⦋1⦌ i).len 1 :=
  (chainIntervals ![0, s] hts hr i).segment
    ((seamIntervals i).reindex (loopedMap (SimplexCategory.δ (0 : Fin 3)) i).toOrderHom)

/-- The steps of the lower and of the upper edge are each other's negatives. -/
theorem monotone_neg_pair {s : ℝ} (hts : Monotone ![0, s]) : Monotone ![-s, 0] := by
  have h : (0 : ℝ) ≤ s := hts (show (0 : Fin 2) ≤ 1 by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The last intervals of the two paths are each other's negatives. -/
theorem upperSeamPathIntervals_two (s : ℝ) (hts : Monotone ![0, s]) {r : ℝ} (hr : 0 < r)
    (τ : Fin 1 → ℝ) (k : Fin 2) :
    (upperSeamPathIntervals s hts hr 2).a k (timePoint τ) =
        -(seamPathIntervals (-s) (monotone_neg_pair hts) hr 2).b k.rev (timePoint τ) ∧
      (upperSeamPathIntervals s hts hr 2).b k (timePoint τ) =
        -(seamPathIntervals (-s) (monotone_neg_pair hts) hr 2).a k.rev (timePoint τ) := by
  let μ : ℝ := Real.smoothTransition (τ 0)
  fin_cases k
  · change (1 - μ) * (0 - r) + μ * (-(1 / 2)) = -((1 - μ) * (0 + r) + μ * (1 / 2)) ∧
      (1 - μ) * (0 + r) + μ * (1 / 2) = -((1 - μ) * (0 - r) + μ * (-(1 / 2)))
    constructor <;> ring
  · change (1 - μ) * (s - r) + μ * 4 = -((1 - μ) * (-s + r) + μ * (-4)) ∧
      (1 - μ) * (s + r) + μ * (4 + 1) = -((1 - μ) * (-s - r) + μ * (-4 - 1))
    constructor <;> ring

/-- A point is in the boxes of the path to the upper edge exactly when the point with the last
coordinate negated is in those of the path to the lower one. -/
theorem mem_boxFamily_upperSeamPathIntervals {R : ℕ} (s : ℝ) (hts : Monotone ![0, s]) {r : ℝ}
    (hr : 0 < r) (z : (Fin R → ℝ) × (Fin 3 → ℝ)) (τ : Fin 1 → ℝ) :
    ((z.2, timePoint τ) : (Fin 3 → ℝ) × ExtSimplex 1) ∈
        boxFamily (upperSeamPathIntervals s hts hr) ↔
      (((negHeight R z).2, timePoint τ) : (Fin 3 → ℝ) × ExtSimplex 1) ∈
        boxFamily (seamPathIntervals (-s) (monotone_neg_pair hts) hr) := by
  obtain ⟨ha, -⟩ := upperSeamPathIntervals_two s hts hr τ 0
  obtain ⟨-, hb⟩ := upperSeamPathIntervals_two s hts hr τ 1
  refine forall_congr' fun i => ?_
  by_cases hi : i = 2
  · subst hi
    change ((upperSeamPathIntervals s hts hr 2).a (0 : Fin 2) (timePoint τ) < z.2 2 ∧
        z.2 2 < (upperSeamPathIntervals s hts hr 2).b (1 : Fin 2) (timePoint τ)) ↔
      ((seamPathIntervals (-s) (monotone_neg_pair hts) hr 2).a (0 : Fin 2) (timePoint τ) <
          (negHeight R z).2 2 ∧
        (negHeight R z).2 2 <
          (seamPathIntervals (-s) (monotone_neg_pair hts) hr 2).b (1 : Fin 2) (timePoint τ))
    rw [ha, hb, negHeight_two, show (0 : Fin 2).rev = 1 from rfl,
      show (1 : Fin 2).rev = 0 from rfl]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · change (_ < z.2 i ∧ z.2 i < _) ↔ (_ < (negHeight R z).2 i ∧ (negHeight R z).2 i < _)
    rw [negHeight_of_ne _ hi]
    fin_cases i <;> first
      | exact Iff.rfl
      | exact absurd rfl hi

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
  {T : EuclideanSpace ℝ (Fin 3) → ℝ} {Ψ : M → EuclideanSpace ℝ (Fin 3)}
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}

/-- **The path from the graph of minus a function to the upper edge of a seam.** -/
theorem exists_upperSeamPath
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡∂ 3) M) {R' : ℕ} {j : M → (Fin R' → ℝ) × (Fin 3 → ℝ)}
    (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) ∞ j) (hji : Function.Injective j)
    (hjd : ∀ m, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j m))
    (hjc : ∀ m, (j m).2 0 = 0 ∧ (j m).2 1 = 0 ∧ |(j m).2 2| < 4)
    (hjreg : ∀ m, |(j m).2 2| < 2 / 3 →
      ∃ v, (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j m v).2 2 ≠ 0)
    {σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R' 3 3 seamSteps 0}
    (hσM : σ.M = range (ambientPoint j))
    (hσp : ∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡∂ 3) m)) (p : Q), b.orientation = o.toFun m ∧
      ∀ i, (((ambientPoint j m).toInf, extendZeroProd R' 3
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j m (b i))),
          (⟨(φ p).proj, (φ p).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ.graphInf)
    {t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌}
    (htI : t.1.1 = seamIntervals) (htG : t.1.2 0 = σ.graphInf)
    (hT : ContDiff ℝ ∞ T) {a s r : ℝ} (ha : 0 < a) (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hra : r ≤ a / 4) (hs : r < s - r) (hbelow : ∀ x, T x ≤ a → r - s < T x)
    (hK : IsCompact {x | T x ≤ a}) (hside : ∀ x, T x ≤ a → |x 0| < 2 ∧ |x 1| < 2)
    (hΨ : ∀ m, -(3 / 4) < (j m).2 2 → ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ Ψ m ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Ψ m) ∧
      o.PreservesAt (Manifold.Orientation.euclidean 3) Ψ m)
    (hΨi : InjOn Ψ {m | -(3 / 4) < (j m).2 2})
    (hΨs : ∀ x, T x < a * (3 / 4) → ∃ m, -(3 / 4) < (j m).2 2 ∧ Ψ m = x)
    (hband : ∀ m, |(j m).2 2| < 3 / 4 → T (Ψ m) = -(a * (j m).2 2))
    (hhigh : ∀ m, 3 / 4 ≤ (j m).2 2 → T (Ψ m) ≤ -(a * (3 / 4)))
    (e : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    (he : ∀ x, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(e x).proj, (e x).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨y.proj, y.vec i⟩)
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (e₁ : C(Subtype P, OrthonormalFrameB 3 E))
    (hP : ∀ x, P x ↔ -r < -T x ∧ -T x < s + r) (he₁ : ∀ x h, e₁ ⟨x, h⟩ = e x)
    {hts : Monotone ![0, s]} {q : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))) _⦋0⦌}
    (hqI : q.1.1 = chainIntervals ![0, s] hts hr)
    (hqG : q.1.2 0 = heightGraph (fun x => -T x) e₁) :
    ∃ (R : ℕ) (J : (Fin 1 → ℝ) → M → (Fin R → ℝ) × (Fin 3 → ℝ)) (U : Set M)
      (γ : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))) _⦋1⦌),
      AvoidsIntervals (k := 2) (m := 1) (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) γ ∧
      (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))).δ 1 γ = q ∧
      (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))).δ 0 γ =
        seamFace (SimplexCategory.δ (0 : Fin 3)) t ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (γ.1.2 0) =
        (fun p => (familyPoint J p).toInf) '' {p | (familyPoint J p).2 ∈ boxFamily γ.1.1} ∧
      ({m | -(2 / 3) ≤ (j m).2 2} ⊆ U ∧ 1 ≤ R ∧ R' ≤ R) ∧
      (ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞
        (fun p : (Fin 1 → ℝ) × M => J p.1 p.2) ∧ ∀ τ, Function.Injective (J τ)) ∧
      (∀ τ m, (γ.1.1 2).a (0 : Fin 2) (timePoint τ) ≤ (J τ m).2 2 →
        (J τ m).2 2 ≤ (γ.1.1 2).b (0 : Fin 2) (timePoint τ) → |(j m).2 2| < 2 / 3) ∧
      (∀ m ∈ U, J (fun _ => 0) m = padProd 1 R 3 (levelCoords (fun x => -T x) (Ψ m))) ∧
      (J (fun _ => 1) = fun m => padProd R' R 3 (j m)) ∧
      (∀ τ m, |(j m).2 2| < 2 / 3 → (J τ m).2 2 =
        ((1 - Real.smoothTransition (τ 0)) * a + Real.smoothTransition (τ 0)) * (j m).2 2) ∧
      ((∀ τ m, Function.Injective
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J τ) m)) ∧
        Bornology.IsBounded (range fun p : (Fin 1 → ℝ) × M => (J p.1 p.2).1) ∧
        (∀ τ m, ∀ i : Fin 3, (i : ℕ) < 2 → (γ.1.1 i).b 0 (timePoint τ) < (J τ m).2 i ∧
          (J τ m).2 i < (γ.1.1 i).a (Fin.last _) (timePoint τ)) ∧
        γ.1.1 = upperSeamPathIntervals s hts hr ∧
        ∃ (g : (Fin 1 → ℝ) × M → X) (A : ∀ p, EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E (g p)),
          IsFamilyFrames φ o γ.1.1 (γ.1.2 0) J g A) := by
  classical
  let jn : M → (Fin R' → ℝ) × (Fin 3 → ℝ) := fun m => negHeight R' (j m)
  have hjn2 : ∀ m, (jn m).2 2 = -(j m).2 2 := fun m => negHeight_two _
  have hjnd : ∀ m v, mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) jn m v =
      negHeight R' (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j m v) := fun m v =>
    mfderiv_linear_comp (negHeight R') (hj.mdifferentiableAt (by simp)) v
  obtain ⟨R, Jn, U, h1R, hR'R, hJn, hJni, hJnd, hJnb, ⟨hU, hKU, hUV⟩, hJn0, hJn1, hJside, hJh,
      hJhigh, hJband⟩ := exists_levelFamily (j := jn) ((negHeight R').contMDiff.comp hj)
    ((LeftInverse.injective negHeight_negHeight).comp hji)
    (fun m v w h => hjd m ((LeftInverse.injective negHeight_negHeight)
      ((hjnd m v).symm.trans (h.trans (hjnd m w)))))
    (fun m => ⟨(negHeight_of_ne _ (by decide)).trans (hjc m).1,
      (negHeight_of_ne _ (by decide)).trans (hjc m).2.1⟩)
    (fun m hm => by
      rw [hjn2, abs_neg] at hm
      obtain ⟨v, hv⟩ := hjreg m hm
      exact ⟨v, ne_of_eq_of_ne ((congrArg (fun z => z.2 2) (hjnd m v)).trans (negHeight_two _))
        (neg_ne_zero.2 hv)⟩)
    hT ha hK hside
    (fun m hm => by
      rw [hjn2] at hm
      obtain ⟨h1, h2, -⟩ := hΨ m (by linarith)
      exact ⟨h1, h2.1⟩)
    (hΨi.mono fun m (hm : (jn m).2 2 < 3 / 4) => by
      rw [hjn2] at hm
      show -(3 / 4) < (j m).2 2
      linarith)
    (fun m hm => by
      rw [hjn2, abs_neg] at hm
      rw [hband m hm, hjn2, mul_neg])
    (fun m hm => by
      rw [hjn2] at hm
      exact hhigh m (by linarith))
  let J : (Fin 1 → ℝ) → M → (Fin R → ℝ) × (Fin 3 → ℝ) := fun τ m => negHeight R (Jn τ m)
  have hnJ : ∀ τ m, negHeight R (J τ m) = Jn τ m := fun τ m => negHeight_negHeight _
  have hJ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞
      (fun p : (Fin 1 → ℝ) × M => J p.1 p.2) := (negHeight R).contMDiff.comp hJn
  have hJi : ∀ τ, Function.Injective (J τ) := fun τ =>
    (LeftInverse.injective negHeight_negHeight).comp (hJni τ)
  have hJt : ∀ τ m v, mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J τ) m v =
      negHeight R (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (Jn τ) m v) := fun τ m v =>
    mfderiv_linear_comp (negHeight R) ((hJn.comp (contMDiff_const.prodMk contMDiff_id) :
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ (Jn τ)).mdifferentiableAt (by simp)) v
  have hJd : ∀ τ m, Function.Injective
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J τ) m) := fun τ m v w h =>
    hJnd τ m ((LeftInverse.injective negHeight_negHeight)
      ((hJt τ m v).symm.trans (h.trans (hJt τ m w))))
  let f : M → ℝ := fun m => (jn m).2 2
  have hfc : Continuous f := (continuous_apply 2).comp
    (continuous_snd.comp ((negHeight R').continuous.comp hj.continuous))
  have hmin : r < min a 1 * (2 / 3) := by
    rcases le_total a 1 with h | h <;> simp [h] <;> linarith
  have hTband : ∀ m, |f m| < 3 / 4 → T (Ψ m) = a * f m := fun m hm => by
    change |(jn m).2 2| < 3 / 4 at hm
    rw [hjn2, abs_neg] at hm
    rw [hband m hm, show f m = -(j m).2 2 from hjn2 m, mul_neg]
  have hTlow : ∀ m, f m ≤ -(3 / 4) → T (Ψ m) ≤ -(a * (3 / 4)) := fun m hm => by
    change (jn m).2 2 ≤ _ at hm
    rw [hjn2] at hm
    exact hhigh m (by linarith)
  have hTle : ∀ m, f m < 3 / 4 → T (Ψ m) ≤ a := fun m hm => by
    rcases le_or_gt (f m) (-(3 / 4)) with h | h
    · linarith [hTlow m h]
    · rw [hTband m (abs_lt.2 ⟨h, hm⟩)]
      exact mul_le_of_le_one_right ha.le (show f m ≤ 1 by linarith)
  let h₀ : M → ℝ := fun m => (Jn (fun _ => 0) m).2 2
  have hh₀ : ∀ m ∈ U, h₀ m = T (Ψ m) := fun m hm => by
    show (Jn (fun _ => 0) m).2 2 = _
    rw [hJn0 m hm]
    rfl
  have hpos₀ : ∀ m, 2 / 3 ≤ f m → r < h₀ m := fun m hm => by
    rcases hm.lt_or_eq with h | h
    · exact hmin.trans_le (hJhigh m h)
    · rw [hh₀ m (hKU h.symm.le), hTband m (abs_lt.2 ⟨by linarith, by linarith⟩), ← h]
      linarith
  have hlo₀ : ∀ m, -s + r < h₀ m := fun m => by
    rcases le_or_gt (f m) (2 / 3) with h | h
    · rw [hh₀ m (hKU h)]
      linarith [hbelow _ (hTle m (by linarith))]
    · linarith [hpos₀ m h.le]
  have hneg₀ : ∀ m, f m ≤ -(2 / 3) → h₀ m < -r := fun m hm => by
    rw [hh₀ m (hKU (show f m ≤ 2 / 3 by linarith))]
    rcases le_or_gt (f m) (-(3 / 4)) with h | h
    · linarith [hTlow m h]
    · rw [hTband m (abs_lt.2 ⟨h, by linarith⟩)]
      nlinarith
  obtain ⟨havoid, -, hbox, hmid, hcut⟩ := seamPath_conditions (monotone_neg_pair hts) hr hr4
    hJside hJh (fun m => ⟨hlo₀ m, show -4 < f m by
      show -4 < (jn m).2 2
      rw [hjn2]
      linarith [(abs_lt.1 (hjc m).2.2).2]⟩)
    hneg₀ hpos₀ fun τ m hm => (hJband τ m hm).2
  let I := upperSeamPathIntervals s hts hr
  have hboxI : ∀ τ m, (familyPoint J (τ, m)).2 ∈ boxFamily I ↔
      (familyPoint Jn (τ, m)).2 ∈ boxFamily (seamPathIntervals (-s) (monotone_neg_pair hts) hr) :=
    fun τ m => (mem_boxFamily_upperSeamPathIntervals s hts hr (J τ m) τ).trans
      (by rw [hnJ]; rfl)
  have hI0 : ∀ i, (I i).spatial (fun _ : Fin (0 + 1) => (0 : Fin 2)) = q.1.1 i := fun i => by
    rw [hqI]
    exact IntSimplex.segment_spatial_zero _ _
  have hI1 : ∀ i, (I i).spatial (fun _ : Fin (0 + 1) => (1 : Fin 2)) =
      (seamFace (SimplexCategory.δ (0 : Fin 3)) t).1.1 i := fun i =>
    (IntSimplex.segment_spatial_one _ _).trans (congrArg
      (fun K : ∀ i, IntSimplex (seamSteps i) 0 =>
        (K i).reindex (loopedMap (SimplexCategory.δ (0 : Fin 3)) i).toOrderHom) htI).symm
  have hrev : ∀ τ m (k : Fin 2), (I 2).a k (timePoint τ) ≤ (J τ m).2 2 →
      (J τ m).2 2 ≤ (I 2).b k (timePoint τ) →
      (seamPathIntervals (-s) (monotone_neg_pair hts) hr 2).a k.rev (timePoint τ) ≤
          (Jn τ m).2 2 ∧
        (Jn τ m).2 2 ≤
          (seamPathIntervals (-s) (monotone_neg_pair hts) hr 2).b k.rev (timePoint τ) :=
    fun τ m k h1 h2 => by
      obtain ⟨ea, eb⟩ := upperSeamPathIntervals_two s hts hr τ k
      rw [show (I 2).a k (timePoint τ) = _ from ea, negHeight_two] at h1
      rw [show (I 2).b k (timePoint τ) = _ from eb, negHeight_two] at h2
      constructor <;> linarith
  have hcutI : ∀ τ m, (familyPoint J (τ, m)).2 ∈ boxFamily I → ∀ i k,
      (I i).a k (timePoint τ) ≤ (J τ m).2 i → (J τ m).2 i ≤ (I i).b k (timePoint τ) →
      ∀ w : Fin 3 → ℝ, ∃ v : TangentSpace (𝓡∂ 3) m, ∀ i', i ≤ i' →
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J τ) m v).2 i' = w i' := by
    intro τ m hm i k h1 h2 w
    obtain ⟨v, hv⟩ : ∃ v : TangentSpace (𝓡∂ 3) m, ∀ i', i ≤ i' →
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (Jn τ) m v).2 i' =
          (negHeight 0 (0, w)).2 i' := by
      by_cases hi : i = 2
      · subst hi
        exact hcut τ m ((hboxI τ m).1 hm) 2 (Fin.rev (k : Fin 2)) (hrev τ m k h1 h2).1
          (hrev τ m k h1 h2).2 _
      · rw [show (J τ m).2 i = (Jn τ m).2 i from negHeight_of_ne _ hi] at h1 h2
        fin_cases i <;> first
          | exact absurd rfl hi
          | exact hcut τ m ((hboxI τ m).1 hm) _ k h1 h2 _
    refine ⟨v, fun i' hi' => ?_⟩
    refine (congrArg (fun z => z.2 i') (hJt τ m v)).trans ?_
    by_cases h : i' = 2
    · subst h
      exact (negHeight_two _).trans ((congrArg Neg.neg ((hv 2 hi').trans (negHeight_two _))).trans
        (neg_neg _))
    · exact (negHeight_of_ne _ h).trans ((hv i' hi').trans (negHeight_of_ne _ h))
  have e0 : (fun _ : Fin 1 => (((0 : Fin 2) : ℕ) : ℝ)) = fun _ => 0 := by simp
  have hbox₀ : ∀ m, ((J (fun _ => 0) m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily q.1.1 ↔
      m ∈ {m | f m ≤ 2 / 3} ∧ P (Ψ m) := fun m => by
    have h : ((J (fun _ => 0) m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily q.1.1 ↔
        (familyPoint J (fun _ => 0, m)).2 ∈ boxFamily I := by
      rw [← funext hI0]
      simp only [boxFamily, IntSimplex.spatial, mem_ofPred_eq, ExtSimplex.map_vertex, familyPoint]
      rw [← e0, timePoint_const_eq_vertex]
    rw [h, hboxI, hbox, hP]
    simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    change h₀ m < r ↔ _
    constructor
    · intro hm
      have hfm : f m ≤ 2 / 3 := le_of_not_gt fun h => not_lt.2 hm.le (hpos₀ m h.le)
      refine ⟨hfm, ?_, ?_⟩
      · rw [hh₀ m (hKU hfm)] at hm
        linarith
      · linarith [hbelow _ (hTle m (hUV (hKU hfm)))]
    · rintro ⟨hfm, hm, -⟩
      rw [hh₀ m (hKU hfm)]
      linarith
  have hcov : ∀ x, P x → ∃ m ∈ {m | f m ≤ 2 / 3}, Ψ m = x := fun x hx => by
    obtain ⟨m, hm, rfl⟩ := hΨs x (by linarith [((hP x).1 hx).1])
    refine ⟨m, show f m ≤ 2 / 3 from le_of_not_gt fun h => ?_, rfl⟩
    have hP' := ((hP _).1 hx).1
    have hfm : f m < 3 / 4 := by
      show (jn m).2 2 < _
      rw [hjn2]
      linarith
    rw [hTband m (abs_lt.2 ⟨by linarith, hfm⟩)] at hP'
    nlinarith
  obtain ⟨γ, hγI, hγM, hγ₀, hγ₁, hframes⟩ := exists_seamFramesPath hφ o hj hjd hjc hσM hσp htI
    htG 0
    hT.neg (V := {m | f m < 3 / 4}) (K := {m | f m ≤ 2 / 3})
    (isOpen_lt hfc continuous_const) (isClosed_le hfc continuous_const)
    (fun m (hm : (jn m).2 2 < 3 / 4) => hΨ m (by rw [hjn2] at hm; linarith))
    hU hKU hUV h1R hR'R hJ hJi
    hJd
    hJnb
    (fun m hm => by
      show negHeight R (Jn (fun _ => 0) m) = _
      rw [hJn0 m hm, negHeight_padProd, negHeight_levelCoords])
    (funext fun m => by
      show negHeight R (Jn (fun _ => 1) m) = _
      rw [congrFun hJn1 m, negHeight_padProd, negHeight_negHeight])
    e he e₁ he₁ hqG hbox₀ hcov I hI0 hI1 hcutI
  refine ⟨R, J, U, γ, ?_, hγ₀, hγ₁, by rw [hγI]; exact hγM,
    ⟨fun m (hm : -(2 / 3) ≤ (j m).2 2) => hKU (show (jn m).2 2 ≤ 2 / 3 by rw [hjn2]; linarith),
      h1R, hR'R⟩, ⟨hJ, hJi⟩, fun τ m h1 h2 => ?_, fun m hm => ?_, funext fun m => ?_,
    fun τ m hm => ?_,
    hJd, hJnb, fun τ m i hi => ?_, hγI, by rw [hγI]; exact hframes⟩
  · rintro y hy i hi k
    obtain ⟨⟨τ, m⟩, -, rfl⟩ := hγM.le hy
    rw [hγI]
    have hi' : i ≠ 2 := fun h => absurd hi (by simp [h])
    change (J τ m).2 i ≤ _ ∨ _ ≤ (J τ m).2 i
    rw [show (J τ m).2 i = (Jn τ m).2 i from negHeight_of_ne _ hi']
    fin_cases i <;> first
      | exact absurd rfl hi'
      | exact havoid τ m _ hi k
  · rw [hγI] at h1 h2
    have h := hmid τ m (hrev τ m 0 h1 h2).1 (hrev τ m 0 h1 h2).2
    change |(jn m).2 2| < 2 / 3 at h
    rwa [hjn2, abs_neg] at h
  · show negHeight R (Jn (fun _ => 0) m) = _
    rw [hJn0 m hm, negHeight_padProd, negHeight_levelCoords]
  · show negHeight R (Jn (fun _ => 1) m) = _
    rw [congrFun hJn1 m, negHeight_padProd, negHeight_negHeight]
  · show (negHeight R (Jn τ m)).2 2 = _
    rw [negHeight_two, (hJband τ m (by rwa [hjn2, abs_neg])).1, hjn2]
    ring
  · rw [hγI]
    have hi' : i ≠ 2 := fun h => absurd hi (by simp [h])
    rw [show (J τ m).2 i = (Jn τ m).2 i from negHeight_of_ne _ hi']
    have hx : |(Jn τ m).2 i| ≤ (1 - Real.smoothTransition (τ 0)) * 2 := by
      fin_cases i <;> [exact (hJside τ m).1; exact (hJside τ m).2; exact absurd rfl hi']
    obtain ⟨⟨-, h1⟩, h2, -⟩ := seamPathIntervals_side (monotone_neg_pair hts) hr hr4 τ hi' hx
    fin_cases i <;> first
      | exact absurd rfl hi'
      | exact ⟨h1, h2⟩

end FusionFieldTheory.Handles.Tower
