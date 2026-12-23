/-
The path from the graph of a function on space to the lower edge of a seam.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelFamily
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Steps
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.FrameMaps
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.GluedVertex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.GraphFrames
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamCells
import Canon.Lemmas.FusionFieldTheory.Closed.AvoidingCells
import Canon.Lemmas.Tangle.Higher.PointIntervals

/-!
# The part below a level of a function on space as the lower edge of a seam

Let a closed oriented manifold be cut at a seam, and let its part below the seam lie in space,
preserving orientation, so that a function `T` on space is a positive multiple of the height on the
band round the seam. Then a path of bordisms avoiding the intervals of the first two directions
runs from the graph of `T` over one step, below all points to the level zero, to the lower edge of
the seam; at every time its points lie strictly above the first interval of the last direction,
and linear maps of the tangent spaces to the fibres give its graph.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_seamFramesPath`: a family of embeddings with frames.
* `FusionFieldTheory.Handles.Tower.exists_seamPath`: the path.
-/

open Bundle Module Set Function Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {R : ℕ} {T : EuclideanSpace ℝ (Fin 3) → ℝ} {Ψ : M → EuclideanSpace ℝ (Fin 3)}

/-- A point of the graph and a tangent vector, in any number of coordinates. -/
theorem extendZeroProd_mfderiv_graph (hT : ContDiff ℝ ∞ T) {J : M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    {U : Set M} (hU : IsOpen U) (h1 : 1 ≤ R)
    (hJU : ∀ m ∈ U, J m = padProd 1 R 3 (levelCoords T (Ψ m))) {m : M} (hm : m ∈ U)
    (hΨ : MDifferentiableAt (𝓡∂ 3) (𝓡 3) Ψ m) (v : TangentSpace (𝓡∂ 3) m) :
    ((Total.toInf ((J m).1, (J m).2, ExtSimplex.vertex (0 : Fin 1)), extendZeroProd R 3
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) J m v)) :
        TotalInf 3 0 × ((ℕ → ℝ) × (Fin 3 → ℝ))) =
      (fun u : EuclideanSpace ℝ (Fin 3) =>
        (Total.toInf (heightPoint T (Ψ m)),
          (extendZero 1 (fun _ => u 2), heightTangent T (Ψ m) u)))
        (mfderiv (𝓡∂ 3) (𝓡 3) Ψ m v) := by
  refine Prod.ext ?_ ?_
  · rw [hJU m hm]
    exact Prod.ext (extendZero_padCLM h1 _) rfl
  have he : J =ᶠ[𝓝 m] (padProd 1 R 3) ∘ fun x => levelCoords T (Ψ x) :=
    Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU.mem_nhds hm, hJU⟩
  have hd := (hasFDerivAt_levelCoords hT (Ψ m)).hasMFDerivAt.comp m hΨ.hasMFDerivAt
  rw [he.mfderiv_eq]
  refine (congrArg (extendZeroProd R 3)
    (mfderiv_linear_comp (padProd 1 R 3) hd.mdifferentiableAt v)).trans
    ((extendZeroProd_padProd h1 3 _).trans ?_)
  exact congrArg (extendZeroProd 1 3) (DFunLike.congr_fun hd.mfderiv v)

/-- The intervals from those of one step of the graph to those of the lower edge of a seam. -/
def seamPathIntervals (s : ℝ) (hts : Monotone ![s, 0]) {r : ℝ} (hr : 0 < r) (i : Fin 3) :
    IntSimplex (seamLevel ⦋1⦌ i).len 1 :=
  (chainIntervals ![s, 0] hts hr i).segment
    ((seamIntervals i).reindex (loopedMap (SimplexCategory.δ (2 : Fin 3)) i).toOrderHom)

/-- Within `(1 - μ) * 2` of zero, `μ` the blend of time, a number lies strictly between the
intervals of the first two directions of the path. -/
theorem seamPathIntervals_side {s r : ℝ} (hts : Monotone ![s, 0]) (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (τ : Fin 1 → ℝ) {i : Fin 3} (hi : i ≠ 2) {x : ℝ}
    (hx : |x| ≤ (1 - Real.smoothTransition (τ 0)) * 2) :
    ((seamPathIntervals s hts hr i).a 0 (timePoint τ) < x ∧
        (seamPathIntervals s hts hr i).b 0 (timePoint τ) < x) ∧
      x < (seamPathIntervals s hts hr i).a (Fin.last _) (timePoint τ) ∧
        x < (seamPathIntervals s hts hr i).b (Fin.last _) (timePoint τ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have h0 := Real.smoothTransition.nonneg (τ 0)
  have h3 := Real.smoothTransition.le_one (τ 0)
  let μ := Real.smoothTransition (τ 0)
  fin_cases i
  · change (((1 - μ) * (-4 - r) + μ * (-2) < x) ∧ ((1 - μ) * (-4 + r) + μ * (-1) < x)) ∧
      (x < (1 - μ) * (4 - r) + μ * 1 ∧ x < (1 - μ) * (4 + r) + μ * 2)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · change (((1 - μ) * (-4 - r) + μ * (-2) < x) ∧ ((1 - μ) * (-4 + r) + μ * (-1) < x)) ∧
      (x < (1 - μ) * (4 - r) + μ * 1 ∧ x < (1 - μ) * (4 + r) + μ * 2)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · exact absurd rfl hi

/-- **The intervals of the path and a family.** Let the first two coordinates of a family be small,
its height be between two heights, and where the height meets the middle interval let its last
coordinate be regular. Then the family avoids the intervals of the first two directions, lies
above the first interval of the last one, is in the boxes below the last end, and is submersive at
the cuts. -/
theorem seamPath_conditions {J : (Fin 1 → ℝ) → M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    {s r : ℝ} (hts : Monotone ![s, 0]) (hr : 0 < r) (hr4 : r ≤ 1 / 4) {h₀ f : M → ℝ}
    (hJside : ∀ τ m, |(J τ m).2 0| ≤ (1 - Real.smoothTransition (τ 0)) * 2 ∧
      |(J τ m).2 1| ≤ (1 - Real.smoothTransition (τ 0)) * 2)
    (hJh : ∀ τ m, (J τ m).2 2 =
      (1 - Real.smoothTransition (τ 0)) * h₀ m + Real.smoothTransition (τ 0) * f m)
    (hlo : ∀ m, s + r < h₀ m ∧ -4 < f m) (hneg : ∀ m, f m ≤ -(2 / 3) → h₀ m < -r)
    (hpos : ∀ m, 2 / 3 ≤ f m → r < h₀ m)
    (hreg : ∀ τ m, |f m| < 2 / 3 →
      ∃ v, (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J τ) m v).2 2 ≠ 0) :
    (∀ τ m (i : Fin 3), (i : ℕ) < 2 → ∀ k,
      (J τ m).2 i ≤ (seamPathIntervals s hts hr i).a k (timePoint τ) ∨
        (seamPathIntervals s hts hr i).b k (timePoint τ) ≤ (J τ m).2 i) ∧
    (∀ τ m, (seamPathIntervals s hts hr 2).b (0 : Fin 2) (timePoint τ) < (J τ m).2 2) ∧
    (∀ τ m, (familyPoint J (τ, m)).2 ∈ boxFamily (seamPathIntervals s hts hr) ↔
      (J τ m).2 2 <
        (1 - Real.smoothTransition (τ 0)) * r + Real.smoothTransition (τ 0) * (1 / 2)) ∧
    (∀ τ m, (seamPathIntervals s hts hr 2).a (1 : Fin 2) (timePoint τ) ≤ (J τ m).2 2 →
      (J τ m).2 2 ≤ (seamPathIntervals s hts hr 2).b (1 : Fin 2) (timePoint τ) → |f m| < 2 / 3) ∧
    ∀ τ m, (familyPoint J (τ, m)).2 ∈ boxFamily (seamPathIntervals s hts hr) → ∀ i k,
      (seamPathIntervals s hts hr i).a k (timePoint τ) ≤ (J τ m).2 i →
      (J τ m).2 i ≤ (seamPathIntervals s hts hr i).b k (timePoint τ) →
      ∀ w : Fin 3 → ℝ, ∃ v : TangentSpace (𝓡∂ 3) m, ∀ i', i ≤ i' →
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J τ) m v).2 i' = w i' := by
  let μ : (Fin 1 → ℝ) → ℝ := fun τ => Real.smoothTransition (τ 0)
  let I := seamPathIntervals s hts hr
  have hμ : ∀ τ, 0 ≤ μ τ ∧ μ τ ≤ 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlerp : ∀ {τ x₀ x₁ y₀ y₁}, x₀ < y₀ → x₁ < y₁ →
      (1 - μ τ) * x₀ + μ τ * x₁ < (1 - μ τ) * y₀ + μ τ * y₁ := fun {τ _ _ _ _} hx hy =>
    lerp_lt_lerp (hμ τ).1 (hμ τ).2 hx hy
  have hsideI : ∀ (τ : Fin 1 → ℝ) (i : Fin 3), i ≠ 2 → ∀ x : ℝ, |x| ≤ (1 - μ τ) * 2 →
      ((I i).a 0 (timePoint τ) < x ∧ (I i).b 0 (timePoint τ) < x) ∧
        x < (I i).a (Fin.last _) (timePoint τ) ∧ x < (I i).b (Fin.last _) (timePoint τ) :=
    fun τ i hi x hx => seamPathIntervals_side hts hr hr4 τ hi hx
  have hb₀ : ∀ τ, (I 2).b (0 : Fin 2) (timePoint τ) = (1 - μ τ) * (s + r) + μ τ * (-4) :=
    fun τ => rfl
  have ha₁ : ∀ τ,
      (I 2).a (1 : Fin 2) (timePoint τ) = (1 - μ τ) * (0 - r) + μ τ * (-(1 / 2)) := fun τ => rfl
  have hb₁ : ∀ τ, (I 2).b (1 : Fin 2) (timePoint τ) = (1 - μ τ) * (0 + r) + μ τ * (1 / 2) :=
    fun τ => rfl
  have habove : ∀ τ m, (I 2).b (0 : Fin 2) (timePoint τ) < (J τ m).2 2 := fun τ m => by
    rw [hJh, hb₀]
    exact hlerp (hlo m).1 (hlo m).2
  have hx : ∀ τ m (i : Fin 3), i ≠ 2 → |(J τ m).2 i| ≤ (1 - μ τ) * 2 := fun τ m i hi => by
    fin_cases i <;> [exact (hJside τ m).1; exact (hJside τ m).2; exact absurd rfl hi]
  have hk : ∀ i (k : Fin ((seamLevel ⦋1⦌ i).len + 1)), i ≠ 2 → k = 0 ∨ k = Fin.last _ :=
    fun i k hi => by
      fin_cases i <;> [skip; skip; exact absurd rfl hi] <;>
        · have hk : (k : ℕ) < 2 := k.2
          exact (show (k : ℕ) = 0 ∨ (k : ℕ) = 1 by omega).imp Fin.ext Fin.ext
  have hmid : ∀ τ m, (I 2).a (1 : Fin 2) (timePoint τ) ≤ (J τ m).2 2 →
      (J τ m).2 2 ≤ (I 2).b (1 : Fin 2) (timePoint τ) → |f m| < 2 / 3 := fun τ m h1 h2 => by
    rw [ha₁, hJh] at h1
    rw [hb₁, hJh] at h2
    exact abs_lt.2 ⟨lt_of_not_ge fun h => not_lt.2 h1
        (hlerp (by linarith [hneg m h]) (by linarith)),
      lt_of_not_ge fun h => not_lt.2 h2 (hlerp (by linarith [hpos m h]) (by linarith))⟩
  refine ⟨fun τ m i hi k => ?_, habove, fun τ m => ?_, hmid, fun τ m _ i k h1 h2 w => ?_⟩
  · have hi' : i ≠ 2 := fun h => absurd hi (by simp [h])
    rcases hk i k hi' with rfl | rfl
    · exact Or.inr (hsideI τ i hi' _ (hx τ m i hi')).1.2.le
    · exact Or.inl (hsideI τ i hi' _ (hx τ m i hi')).2.1.le
  · rw [show (1 - Real.smoothTransition (τ 0)) * r + Real.smoothTransition (τ 0) * (1 / 2) =
      (I 2).b (1 : Fin 2) (timePoint τ) by rw [hb₁, zero_add]]
    refine ⟨fun h => (h 2).2, fun h i => ?_⟩
    by_cases hi : i = 2
    · subst hi
      exact ⟨((I 2).lt (0 : Fin 2) (timePoint τ)).trans (habove τ m), h⟩
    · exact ⟨(hsideI τ i hi _ (hx τ m i hi)).1.1, (hsideI τ i hi _ (hx τ m i hi)).2.2⟩
  · by_cases hi : i = 2
    · subst hi
      rcases (show k = (0 : Fin 2) ∨ k = (1 : Fin 2) by
        have hk : (k : ℕ) < 2 := k.2
        exact (show (k : ℕ) = 0 ∨ (k : ℕ) = 1 by omega).imp Fin.ext Fin.ext) with rfl | rfl
      · exact absurd h2 (not_le.2 (habove τ m))
      · have hfm := hmid τ m h1 h2
        obtain ⟨v, hv⟩ := hreg τ m hfm
        refine ⟨(w 2 / (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J τ) m v).2 2) • v,
          fun i' hi' => ?_⟩
        obtain rfl : i' = 2 := le_antisymm (Fin.le_last i') hi'
        rw [map_smul]
        exact div_mul_cancel₀ _ hv
    · rcases hk i k hi with rfl | rfl
      · exact absurd h2 (not_le.2 (hsideI τ i hi _ (hx τ m i hi)).1.2)
      · exact absurd h1 (not_le.2 (hsideI τ i hi _ (hx τ m i hi)).2.1)

variable [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}

omit [T2Space M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] in
/-- A manifold with a seam simplex is the image of the manifold, and so is each edge of it. -/
theorem isBordismImage_seam {o : Manifold.Orientation (𝓡∂ 3) M} {R' : ℕ}
    {j : M → (Fin R' → ℝ) × (Fin 3 → ℝ)}
    (hjc : ∀ m, (j m).2 0 = 0 ∧ (j m).2 1 = 0 ∧ |(j m).2 2| < 4)
    {σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R' 3 3 seamSteps 0}
    (hσM : σ.M = range (ambientPoint j))
    (hσp : ∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡∂ 3) m)) (p : Q), b.orientation = o.toFun m ∧
      ∀ i, (((ambientPoint j m).toInf, extendZeroProd R' 3
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j m (b i))),
          (⟨(φ p).proj, (φ p).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ.graphInf)
    {t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌}
    (htI : t.1.1 = seamIntervals) (htG : t.1.2 0 = σ.graphInf) :
    (∀ m, ((j m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily t.1.1) ∧
      IsBordismImage φ o t j ∧
      ∀ c : Fin 3, IsBordismImage φ o (seamFace (SimplexCategory.δ c) t) j := by
  have hfull : ∀ m, ((j m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily t.1.1 := fun m => by
    obtain ⟨h0, h1, h2⟩ := hjc m
    obtain ⟨hl, hu⟩ := abs_lt.1 h2
    rw [htI]
    intro i
    fin_cases i
    · show (-2 : ℝ) < (j m).2 0 ∧ (j m).2 0 < 2
      rw [h0]
      norm_num
    · show (-2 : ℝ) < (j m).2 1 ∧ (j m).2 1 < 2
      rw [h1]
      norm_num
    · show (-4 - 1 : ℝ) < (j m).2 2 ∧ (j m).2 2 < 4 + 1
      exact ⟨by linarith, by linarith⟩
  have hfr : ∀ m, ∃ (b : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) m)) (y : PositiveFrame φ),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m ∧
        ∀ i, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex (0 : Fin 1)),
            extendZeroProd R' 3
              (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j m (b i))),
          (⟨y.proj, y.vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ t.1.2 0 := fun m => by
    obtain ⟨b, p, hb, hp⟩ := hσp m
    refine ⟨b.reindex (finCongr finrank_euclideanSpace_fin), PositiveFrame.ofPoint p, ?_,
      fun i => ?_⟩
    · rw [← hb]
      congr 1
      ext i
      simp
    · rw [htG, Basis.reindex_apply]
      exact hp (Fin.cast finrank_euclideanSpace_fin.symm i)
  have hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (t.1.2 0) =
      range fun m => Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex (0 : Fin 1)) := by
    rw [htG]
    refine σ.image_graphInf.trans ?_
    rw [hσM, ← range_comp]
    rfl
  have hpt : IsBordismImage φ o t j :=
    ⟨hsupp.trans ((image_univ.symm).trans
      (congrArg _ (eq_univ_of_forall hfull).symm)), fun m _ => hfr m⟩
  refine ⟨hfull, hpt, fun c => ?_⟩
  let q' := seamFace (SimplexCategory.δ c) t
  have hq'G : q'.1.2 0 = t.1.2 0 ∩ {z | z.1.1.2 ∈ boxFamily q'.1.1} := rfl
  have hpq' : IsBordismImage φ o q' j := by
    refine ⟨?_, fun m hm => ?_⟩
    · rw [hq'G]
      ext y
      constructor
      · rintro ⟨z, ⟨hz, hzb⟩, rfl⟩
        obtain ⟨m, hm⟩ := hsupp.le ⟨z, hz, rfl⟩
        refine ⟨m, ?_, hm⟩
        have hw : ((j m).2, ExtSimplex.vertex (0 : Fin 1)) = z.1.1.2 :=
          congrArg (fun w : TotalInf 3 0 => w.2) hm
        show ((j m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily q'.1.1
        rw [hw]
        exact hzb
      · rintro ⟨m, hm, rfl⟩
        obtain ⟨z, hz, hzy⟩ := hsupp.ge ⟨m, rfl⟩
        refine ⟨z, ⟨hz, ?_⟩, hzy⟩
        show z.1.1.2 ∈ boxFamily q'.1.1
        exact (congrArg (fun w : TotalInf 3 0 => w.2) hzy :).symm ▸ hm
    · obtain ⟨b, y, hb, hy⟩ := hfr m
      exact ⟨b, y, hb, fun i => ⟨hy i, hm⟩⟩
  exact hpq'

omit [T2Space M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] in
/-- The graph of a function is the image of a manifold whose part in the boxes is that graph, with
the frames pulled back from space. -/
theorem isBordismImage_heightGraph (hT : ContDiff ℝ ∞ T) {o : Manifold.Orientation (𝓡∂ 3) M}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L : ∀ m : M, TangentSpace (𝓡∂ 3) m →ₗ[ℝ] W}
    (hsurj : Function.Surjective (EmbeddedFrames.proj (o := o) (L := L)))
    {e : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E)} {K : Set M}
    {F₀ : EmbeddedFrames o L → PositiveFrame φ}
    (hF₀v : ∀ z i (v : TangentSpace (𝓡∂ 3) (EmbeddedFrames.proj z)), EmbeddedFrames.proj z ∈ K →
      L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
      (⟨(e (Ψ (EmbeddedFrames.proj z))).proj,
        (e (Ψ (EmbeddedFrames.proj z))).basis.repr.symm
          (mfderiv (𝓡∂ 3) (𝓡 3) Ψ (EmbeddedFrames.proj z) v)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨(F₀ z).proj, (F₀ z).vec i⟩)
    {U : Set M} (hU : IsOpen U) (hKU : K ⊆ U) (h1R : 1 ≤ R)
    {J : M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    (hJU : ∀ m ∈ U, J m = padProd 1 R 3 (levelCoords T (Ψ m)))
    (hΨm : ∀ m ∈ U, MDifferentiableAt (𝓡∂ 3) (𝓡 3) Ψ m)
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (e₁ : C(Subtype P, OrthonormalFrameB 3 E))
    (he₁ : ∀ x h, e₁ ⟨x, h⟩ = e x) {K' : Fin 3 → ℕ}
    {q : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1 K' 0}
    (hqG : q.1.2 0 = heightGraph T e₁)
    (hbox : ∀ m, ((J m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily q.1.1 ↔
      m ∈ K ∧ P (Ψ m))
    (hcov : ∀ x, P x → ∃ m ∈ K, Ψ m = x) :
    IsBordismImage φ o q J ∧
    ∀ z i (v : TangentSpace (𝓡∂ 3) (EmbeddedFrames.proj z)),
      L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
      ((J (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily q.1.1 →
      ((Total.toInf ((J (EmbeddedFrames.proj z)).1,
          (J (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)),
        extendZeroProd R 3 (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ))
          J (EmbeddedFrames.proj z) v)),
        (⟨(F₀ z).proj, (F₀ z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ q.1.2 0 := by
  have hpoint : ∀ m ∈ U, Total.toInf ((J m).1, (J m).2, ExtSimplex.vertex (0 : Fin 1)) =
      Total.toInf (heightPoint T (Ψ m)) := fun m hm => by
    rw [hJU m hm]
    exact Prod.ext (extendZero_padCLM h1R _) rfl
  have hmem : ∀ z i (v : TangentSpace (𝓡∂ 3) (EmbeddedFrames.proj z)),
      L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
      ((J (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily q.1.1 →
      ((Total.toInf ((J (EmbeddedFrames.proj z)).1,
          (J (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)),
        extendZeroProd R 3 (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ))
          J (EmbeddedFrames.proj z) v)),
        (⟨(F₀ z).proj, (F₀ z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ q.1.2 0 := by
    intro z i v hv hz
    obtain ⟨hzK, hzP⟩ := (hbox _).1 hz
    rw [hqG]
    refine ⟨⟨Ψ (EmbeddedFrames.proj z), hzP⟩,
      mfderiv (𝓡∂ 3) (𝓡 3) Ψ (EmbeddedFrames.proj z) v, Prod.ext
        (extendZeroProd_mfderiv_graph hT hU h1R hJU (hKU hzK) (hΨm _ (hKU hzK)) v) ?_⟩
    rw [he₁]
    exact (hF₀v z i v hzK hv).symm
  refine ⟨⟨?_, fun m hm => ?_⟩, hmem⟩
  · rw [hqG]
    ext y
    constructor
    · rintro ⟨w, ⟨⟨x, hx⟩, u, rfl⟩, rfl⟩
      obtain ⟨m, hm, rfl⟩ := hcov x hx
      exact ⟨m, (hbox m).2 ⟨hm, hx⟩, hpoint m (hKU hm)⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨hmK, hmP⟩ := (hbox m).1 hm
      exact ⟨_, ⟨⟨Ψ m, hmP⟩, 0, rfl⟩, (hpoint m (hKU hmK)).symm⟩
  · obtain ⟨z, rfl⟩ := hsurj m
    choose b hbo hb using fun z : EmbeddedFrames o L => exists_basis_vec z rfl
    exact ⟨b z, F₀ z, hbo z, fun i => hmem z i _ (hb z i) hm⟩

/-- **A family of embeddings with frames as a path.** Let a family of embeddings in intervals run
from the graph of a function, over a closed part of the manifold which a map carries into space
preserving orientation, to a manifold with a seam simplex, read at an edge of the seam. If it is
submersive at the cuts then with some frames it is a path from the graph to that edge, and linear
maps of the tangent spaces give its graph. -/
theorem exists_seamFramesPath
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡∂ 3) M) {R' : ℕ} {j : M → (Fin R' → ℝ) × (Fin 3 → ℝ)}
    (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) ∞ j)
    (hjd : ∀ m, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j m))
    (hjc : ∀ m, (j m).2 0 = 0 ∧ (j m).2 1 = 0 ∧ |(j m).2 2| < 4)
    {σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R' 3 3 seamSteps 0}
    (hσM : σ.M = range (ambientPoint j))
    (hσp : ∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡∂ 3) m)) (p : Q), b.orientation = o.toFun m ∧
      ∀ i, (((ambientPoint j m).toInf, extendZeroProd R' 3
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j m (b i))),
          (⟨(φ p).proj, (φ p).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ.graphInf)
    {t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌}
    (htI : t.1.1 = seamIntervals) (htG : t.1.2 0 = σ.graphInf) (c₀ : Fin 3)
    (hT : ContDiff ℝ ∞ T) {V K U : Set M} (hV : IsOpen V) (hK : IsClosed K)
    (hΨ : ∀ m ∈ V, ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ Ψ m ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Ψ m) ∧
      o.PreservesAt (Manifold.Orientation.euclidean 3) Ψ m)
    (hU : IsOpen U) (hKU : K ⊆ U) (hUV : U ⊆ V) (h1R : 1 ≤ R) (hR'R : R' ≤ R)
    {J : (Fin 1 → ℝ) → M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    (hJ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞
      (fun p : (Fin 1 → ℝ) × M => J p.1 p.2))
    (hJi : ∀ τ, Function.Injective (J τ))
    (hJd : ∀ τ m, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J τ) m))
    (hJb : Bornology.IsBounded (range fun p : (Fin 1 → ℝ) × M => (J p.1 p.2).1))
    (hJ0 : ∀ m ∈ U, J (fun _ => 0) m = padProd 1 R 3 (levelCoords T (Ψ m)))
    (hJ1 : J (fun _ => 1) = fun m => padProd R' R 3 (j m))
    (e : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    (he : ∀ x, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(e x).proj, (e x).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨y.proj, y.vec i⟩)
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (e₁ : C(Subtype P, OrthonormalFrameB 3 E))
    (he₁ : ∀ x h, e₁ ⟨x, h⟩ = e x)
    {q : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))) _⦋0⦌}
    (hqG : q.1.2 0 = heightGraph T e₁)
    (hbox₀ : ∀ m, ((J (fun _ => 0) m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily q.1.1 ↔
      m ∈ K ∧ P (Ψ m))
    (hcov : ∀ x, P x → ∃ m ∈ K, Ψ m = x)
    (I : ∀ i : Fin 3, IntSimplex (seamLevel ⦋1⦌ i).len 1)
    (hI0 : ∀ i, (I i).spatial (fun _ : Fin (0 + 1) => (0 : Fin 2)) = q.1.1 i)
    (hI1 : ∀ i, (I i).spatial (fun _ : Fin (0 + 1) => (1 : Fin 2)) =
      (seamFace (SimplexCategory.δ c₀) t).1.1 i)
    (hcut : ∀ τ m, (familyPoint J (τ, m)).2 ∈ boxFamily I → ∀ i k,
      (I i).a k (timePoint τ) ≤ (J τ m).2 i → (J τ m).2 i ≤ (I i).b k (timePoint τ) →
      ∀ w : Fin 3 → ℝ, ∃ v : TangentSpace (𝓡∂ 3) m, ∀ i', i ≤ i' →
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J τ) m v).2 i' = w i') :
    ∃ γ : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))) _⦋1⦌, γ.1.1 = I ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (γ.1.2 0) =
        (fun p => (familyPoint J p).toInf) '' {p | (familyPoint J p).2 ∈ boxFamily I} ∧
      (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))).δ 1 γ = q ∧
      (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))).δ 0 γ =
        seamFace (SimplexCategory.δ c₀) t ∧
      ∃ (g : (Fin 1 → ℝ) × M → X) (A : ∀ p, EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E (g p)),
        IsFamilyFrames φ o I (γ.1.2 0) J g A := by
  classical
  let q' := seamFace (SimplexCategory.δ c₀) t
  -- the frames
  let L : ∀ m : M, TangentSpace (𝓡∂ 3) m →ₗ[ℝ] EuclideanSpace ℝ (Fin R' ⊕ Fin 3) := fun m =>
    (euclid R' 3).toLinearEquiv.toLinearMap.comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j m).toLinearMap
  have hL : ∀ m, Function.Injective (L m) := fun m => (euclid R' 3).injective.comp (hjd m)
  have hLc : Continuous fun ξ : TangentBundle (𝓡∂ 3) M => L ξ.1 ξ.2 :=
    (euclid R' 3).continuous.comp ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ))).continuous).comp (hj.continuous_tangentMap (by simp)))
  have hP' := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  let : SMul (Matrix.rotationGroup 3) (EmbeddedFrames o L) :=
    (inferInstance : MulAction (Matrix.rotationGroup 3) (EmbeddedFrames o L)).toSMul
  have : Nonempty (PositiveFrame φ) := hφ.2.1.1.map PositiveFrame.ofPoint
  obtain ⟨F₀, hF₀, hF₀v⟩ := exists_pullbackFrames hφ hL hLc e he hV hK.isCompact
    (hKU.trans hUV) (fun m hm => (hΨ m hm).1) fun m hm => (hΨ m hm).2.2
  have hΨm : ∀ m ∈ U, MDifferentiableAt (𝓡∂ 3) (𝓡 3) Ψ m := fun m hm =>
    (hΨ m (hUV hm)).1.mdifferentiableAt (by simp)
  have hbdry : ∀ p : (Fin 1 → ℝ) × M, (𝓡∂ 3).IsBoundaryPoint p.2 →
      (familyPoint J p).2 ∉ boxFamily I := fun p hp =>
    absurd (BoundarylessManifold.isInteriorPoint (x := p.2))
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _ |>.not.2 (not_not.2 hp))
  -- the seam
  obtain ⟨hfull, hpt, hpq'⟩ := isBordismImage_seam (φ := φ) (o := o) hjc hσM hσp htI htG
  obtain ⟨f₁, hf₁c, hf₁g, hf₁m⟩ := hpt.exists_frames hL hLc hj
  have hf₁c' : Continuous f₁ := continuousOn_univ.1
    (hf₁c.mono fun z _ => hfull (EmbeddedFrames.proj z))
  -- the graph
  choose b hbo hb using fun z : EmbeddedFrames o L => exists_basis_vec z rfl
  have e0 : (fun _ : Fin 1 => (((0 : Fin 2) : ℕ) : ℝ)) = fun _ => 0 := by simp
  obtain ⟨hp₀, hmem₀⟩ := isBordismImage_heightGraph hT hP'.surjective (K := K)
    hF₀v hU hKU h1R hJ0 hΨm e₁ he₁ hqG hbox₀ hcov
  have hp₁ : IsBordismImage φ o q' (J fun _ => 1) := by
    rw [hJ1]
    exact (hpq' c₀).pad hR'R fun m => hj.mdifferentiableAt (by simp)
  -- the homotopy
  have hchart : ∀ x : M, ∃ c : OpenPartialHomeomorph M (Fin 3 → ℝ), x ∈ c.source := by
    intro x
    obtain ⟨c, hxc, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (I := 𝓡∂ 3) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (BoundarylessManifold.isInteriorPoint (x := x)) Filter.univ_mem
    exact ⟨c.transHomeomorph (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph, hxc⟩
  obtain ⟨F, hF, hF0, hF1⟩ := exists_equivariant_homotopy hP' hchart
    (PositiveFrame.subsingleton_homotopyGroup hφ) F₀ ⟨f₁, hf₁c'⟩ hF₀
    (fun g z => hf₁g g z (hfull _))
  let F' : C(EmbeddedFrames o L × (Fin 1 → ℝ), PositiveFrame φ) :=
    ⟨fun w => F (w.1, projIcc (0 : ℝ) 1 zero_le_one (w.2 0)), F.continuous.comp
      (continuous_fst.prodMk
        (continuous_projIcc.comp ((continuous_apply (0 : Fin 1)).comp continuous_snd)))⟩
  obtain ⟨γ, hγI, hγM, hγv⟩ := exists_tuple_positiveFrames hL hLc I J hJ hJi hJd hJb hbdry hcut
    F' fun g z τ => hF g z _
  have hend : ∀ (c : Fin 2) (p : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1
        (fun i => (seamLevel ⦋1⦌ i).len) 0) (f' : EmbeddedFrames o L → PositiveFrame φ),
      (∀ i, (I i).spatial (fun _ : Fin (0 + 1) => c) = p.1.1 i) →
      IsBordismImage φ o p (J fun _ => ((c : ℕ) : ℝ)) →
      (∀ z, F' (z, fun _ => ((c : ℕ) : ℝ)) = f' z) →
      (∀ z i (v : TangentSpace (𝓡∂ 3) (EmbeddedFrames.proj z)),
        L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
        ((J (fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)) ∈
          boxFamily p.1.1 →
        ((Total.toInf ((J (fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z)).1,
          (J (fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd R 3 (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ))
            (J fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z) v)),
        (⟨(f' z).proj, (f' z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ p.1.2 0) →
      γ.spatial (fun _ : Fin (0 + 1) => c) = p := by
    intro c p f' hIc hp hFc hfm
    have hc := timePoint_const_eq_vertex c
    refine spatial_eq_of_isBordismImage γ p c hc (fun i => by rw [hγI]; exact hIc i)
      (by rw [hγI]; exact hγM) hp fun m hm => ?_
    obtain ⟨z, rfl⟩ := hP'.surjective m
    have hzb : (familyPoint J (fun _ => ((c : ℕ) : ℝ), EmbeddedFrames.proj z)).2 ∈
        boxFamily I := by
      intro i
      have h := hm i
      rw [← funext hIc] at h
      simp only [IntSimplex.spatial, ExtSimplex.map_vertex] at h
      simpa [familyPoint, hc] using h
    refine ⟨fun i => extendZeroProd R 3 (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ))
      (J fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z) (b z i)), ?_, fun i => ?_⟩
    · let G' : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (ℕ → ℝ) × (Fin 3 → ℝ) :=
        (extendZeroProd R 3).comp (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ))
          (J fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z)).toLinearMap
      exact (b z).linearIndependent.map' G' (LinearMap.ker_eq_bot.2 fun v v' h =>
        hJd _ _ (extendZeroProd_injective R 3 h))
    · exact ⟨_, hγv z _ i _ (hb z i) hzb, by rw [hFc z]; exact hfm z i _ (hb z i) hm⟩
  have e1 : (fun _ : Fin 1 => (((1 : Fin 2) : ℕ) : ℝ)) = fun _ => 1 := by simp
  have h₀' : γ.spatial (fun _ : Fin (0 + 1) => (0 : Fin 2)) = q :=
    hend 0 q F₀ hI0 (by rw [e0]; exact hp₀)
      (fun z => by
        change F (z, projIcc (0 : ℝ) 1 zero_le_one (((0 : Fin 2) : ℕ) : ℝ)) = F₀ z
        rw [show (((0 : Fin 2) : ℕ) : ℝ) = 0 by simp, projIcc_left]
        exact hF0 z)
      (by rw [e0]; exact hmem₀)
  have h₁' : γ.spatial (fun _ : Fin (0 + 1) => (1 : Fin 2)) = q' :=
    hend 1 q' f₁ hI1 (by rw [e1]; exact hp₁)
      (fun z => by
        change F (z, projIcc (0 : ℝ) 1 zero_le_one (((1 : Fin 2) : ℕ) : ℝ)) = f₁ z
        rw [show (((1 : Fin 2) : ℕ) : ℝ) = 1 by simp, projIcc_right]
        exact hF1 z)
      (by
        rw [e1, hJ1]
        intro z i v hv hz
        have hpoint : Total.toInf ((padProd R' R 3 (j (EmbeddedFrames.proj z))).1,
            (padProd R' R 3 (j (EmbeddedFrames.proj z))).2, ExtSimplex.vertex (0 : Fin 1)) =
            Total.toInf ((j (EmbeddedFrames.proj z)).1, (j (EmbeddedFrames.proj z)).2,
              ExtSimplex.vertex (0 : Fin 1)) :=
          Prod.ext (extendZero_padCLM hR'R _) rfl
        rw [hpoint, show extendZeroProd R 3 (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ))
            (fun m => padProd R' R 3 (j m)) (EmbeddedFrames.proj z) v) = extendZeroProd R' 3
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j (EmbeddedFrames.proj z) v) from
          (congrArg (extendZeroProd R 3)
            (mfderiv_padProd_comp _ (hj.mdifferentiableAt (by simp)) v)).trans
              (extendZeroProd_padProd hR'R 3 _)]
        exact ⟨hf₁m z i v hv (hfull _), hz⟩)
  exact ⟨γ, hγI, hγM,
    Eq.trans (congrArg (fun g => StableStrTuple.spatial g γ)
      (funext fun c => by fin_cases c; rfl)) h₀',
    Eq.trans (congrArg (fun g => StableStrTuple.spatial g γ)
      (funext fun c => by fin_cases c; rfl)) h₁',
    exists_isFamilyFrames hL hLc γ I J F' (fun g z τ => hF g z _) hγv⟩

/-- **The path from the graph of a function to the lower edge of a seam.** -/
theorem exists_seamPath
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
    (hra : r ≤ a / 4) (hs : s + r < -r) (hbelow : ∀ x, T x ≤ a → s + r < T x)
    (hK : IsCompact {x | T x ≤ a}) (hside : ∀ x, T x ≤ a → |x 0| < 2 ∧ |x 1| < 2)
    (hΨ : ∀ m, (j m).2 2 < 3 / 4 → ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ Ψ m ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Ψ m) ∧
      o.PreservesAt (Manifold.Orientation.euclidean 3) Ψ m)
    (hΨi : InjOn Ψ {m | (j m).2 2 < 3 / 4})
    (hΨs : ∀ x, T x < a * (3 / 4) → ∃ m, (j m).2 2 < 3 / 4 ∧ Ψ m = x)
    (hband : ∀ m, |(j m).2 2| < 3 / 4 → T (Ψ m) = a * (j m).2 2)
    (hlow : ∀ m, (j m).2 2 ≤ -(3 / 4) → T (Ψ m) ≤ -(a * (3 / 4)))
    (e : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    (he : ∀ x, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(e x).proj, (e x).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨y.proj, y.vec i⟩)
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (e₁ : C(Subtype P, OrthonormalFrameB 3 E))
    (hP : ∀ x, P x ↔ s - r < T x ∧ T x < r) (he₁ : ∀ x h, e₁ ⟨x, h⟩ = e x)
    {hts : Monotone ![s, 0]} {q : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))) _⦋0⦌}
    (hqI : q.1.1 = chainIntervals ![s, 0] hts hr) (hqG : q.1.2 0 = heightGraph T e₁) :
    ∃ (R : ℕ) (J : (Fin 1 → ℝ) → M → (Fin R → ℝ) × (Fin 3 → ℝ)) (U : Set M)
      (γ : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))) _⦋1⦌),
      AvoidsIntervals (k := 2) (m := 1) (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) γ ∧
      (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))).δ 1 γ = q ∧
      (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))).δ 0 γ =
        seamFace (SimplexCategory.δ (2 : Fin 3)) t ∧
      (∀ τ, (γ.1.1 2).b (0 : Fin 2) τ < (γ.1.1 2).a (1 : Fin 2) τ) ∧
      (∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (γ.1.2 0),
        (γ.1.1 2).b (0 : Fin 2) y.2.2 < y.2.1 2) ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (γ.1.2 0) =
        (fun p => (familyPoint J p).toInf) '' {p | (familyPoint J p).2 ∈ boxFamily γ.1.1} ∧
      (IsOpen U ∧ {m | (j m).2 2 ≤ 2 / 3} ⊆ U ∧ 1 ≤ R ∧ R' ≤ R) ∧
      (ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞
        (fun p : (Fin 1 → ℝ) × M => J p.1 p.2) ∧ ∀ τ, Function.Injective (J τ)) ∧
      (∀ τ m, (γ.1.1 2).a (1 : Fin 2) (timePoint τ) ≤ (J τ m).2 2 →
        (J τ m).2 2 ≤ (γ.1.1 2).b (1 : Fin 2) (timePoint τ) → |(j m).2 2| < 2 / 3) ∧
      (∀ m ∈ U, J (fun _ => 0) m = padProd 1 R 3 (levelCoords T (Ψ m))) ∧
      (J (fun _ => 1) = fun m => padProd R' R 3 (j m)) ∧
      (∀ τ m, |(j m).2 2| < 2 / 3 → (J τ m).2 2 =
        ((1 - Real.smoothTransition (τ 0)) * a + Real.smoothTransition (τ 0)) * (j m).2 2) ∧
      ((∀ τ m, Function.Injective
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J τ) m)) ∧
        Bornology.IsBounded (range fun p : (Fin 1 → ℝ) × M => (J p.1 p.2).1) ∧
        (∀ τ m, ∀ i : Fin 3, (i : ℕ) < 2 → (γ.1.1 i).b 0 (timePoint τ) < (J τ m).2 i ∧
          (J τ m).2 i < (γ.1.1 i).a (Fin.last _) (timePoint τ)) ∧
        γ.1.1 = seamPathIntervals s hts hr ∧
        ∃ (g : (Fin 1 → ℝ) × M → X) (A : ∀ p, EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E (g p)),
          IsFamilyFrames φ o γ.1.1 (γ.1.2 0) J g A) := by
  classical
  obtain ⟨R, J, U, h1R, hR'R, hJ, hJi, hJd, hJb, ⟨hU, hKU, hUV⟩, hJ0, hJ1, hJside, hJh, hJhigh,
      hJband⟩ := exists_levelFamily hj hji hjd (fun m => ⟨(hjc m).1, (hjc m).2.1⟩) hjreg hT ha hK
    hside (fun m hm => ⟨(hΨ m hm).1, (hΨ m hm).2.1.1⟩) hΨi hband hlow
  let f : M → ℝ := fun m => (j m).2 2
  have hmin : r < min a 1 * (2 / 3) := by
    rcases le_total a 1 with h | h <;> simp [h] <;> linarith
  have hTle : ∀ m, f m < 3 / 4 → T (Ψ m) ≤ a := fun m hm => by
    rcases le_or_gt (f m) (-(3 / 4)) with h | h
    · linarith [hlow m h]
    · rw [hband m (abs_lt.2 ⟨h, hm⟩)]
      exact mul_le_of_le_one_right ha.le (show f m ≤ 1 by linarith)
  -- the first height
  let h₀ : M → ℝ := fun m => (J (fun _ => 0) m).2 2
  have hh₀ : ∀ m ∈ U, h₀ m = T (Ψ m) := fun m hm => by
    show (J (fun _ => 0) m).2 2 = _
    rw [hJ0 m hm]
    rfl
  have hpos₀ : ∀ m, 2 / 3 ≤ f m → r < h₀ m := fun m hm => by
    rcases hm.lt_or_eq with h | h
    · exact hmin.trans_le (hJhigh m h)
    · rw [hh₀ m (hKU h.symm.le), hband m (abs_lt.2 ⟨by linarith, by linarith⟩),
        show (j m).2 2 = 2 / 3 from h.symm]
      linarith
  have hlo₀ : ∀ m, s + r < h₀ m := fun m => by
    rcases le_or_gt (f m) (2 / 3) with h | h
    · rw [hh₀ m (hKU h)]
      exact hbelow _ (hTle m (by linarith))
    · linarith [hpos₀ m h.le]
  have hneg₀ : ∀ m, f m ≤ -(2 / 3) → h₀ m < -r := fun m hm => by
    rw [hh₀ m (hKU (show f m ≤ 2 / 3 by linarith))]
    rcases le_or_gt (f m) (-(3 / 4)) with h | h
    · linarith [hlow m h]
    · rw [hband m (abs_lt.2 ⟨h, by linarith⟩)]
      nlinarith
  obtain ⟨havoid, habove, hbox, hmid, hcut⟩ := seamPath_conditions hts hr hr4 hJside hJh
    (fun m => ⟨hlo₀ m, (abs_lt.1 (hjc m).2.2).1⟩) hneg₀ hpos₀ fun τ m hm => (hJband τ m hm).2
  let q' := seamFace (SimplexCategory.δ (2 : Fin 3)) t
  let I := seamPathIntervals s hts hr
  have hI0 : ∀ i, (I i).spatial (fun _ : Fin (0 + 1) => (0 : Fin 2)) = q.1.1 i := fun i => by
    rw [hqI]
    exact IntSimplex.segment_spatial_zero _ _
  have hI1 : ∀ i, (I i).spatial (fun _ : Fin (0 + 1) => (1 : Fin 2)) = q'.1.1 i := fun i =>
    (IntSimplex.segment_spatial_one _ _).trans (congrArg
      (fun K : ∀ i, IntSimplex (seamSteps i) 0 =>
        (K i).reindex (loopedMap (SimplexCategory.δ (2 : Fin 3)) i).toOrderHom) htI).symm
  have hfc : Continuous f := (continuous_apply 2).comp (continuous_snd.comp hj.continuous)
  have e0 : (fun _ : Fin 1 => (((0 : Fin 2) : ℕ) : ℝ)) = fun _ => 0 := by simp
  have hbox₀ : ∀ m, ((J (fun _ => 0) m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily q.1.1 ↔
      f m ≤ 2 / 3 ∧ P (Ψ m) := fun m => by
    have h : ((J (fun _ => 0) m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily q.1.1 ↔
        (familyPoint J (fun _ => 0, m)).2 ∈ boxFamily I := by
      rw [← funext hI0]
      simp only [boxFamily, IntSimplex.spatial, mem_ofPred_eq, ExtSimplex.map_vertex, familyPoint]
      rw [← e0, timePoint_const_eq_vertex]
    rw [h, hbox, hP]
    simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    change h₀ m < r ↔ _
    constructor
    · intro hm
      have hfm : f m ≤ 2 / 3 := le_of_not_gt fun h => not_lt.2 hm.le (hpos₀ m h.le)
      exact ⟨hfm, by linarith [hbelow _ (hTle m (hUV (hKU hfm)))], hh₀ m (hKU hfm) ▸ hm⟩
    · rintro ⟨hfm, -, hm⟩
      rwa [hh₀ m (hKU hfm)]
  have hcov : ∀ x, P x → ∃ m ∈ {m | f m ≤ 2 / 3}, Ψ m = x := fun x hx => by
    obtain ⟨m, hm, rfl⟩ := hΨs x (((hP x).1 hx).2.trans_le (by linarith))
    refine ⟨m, show f m ≤ 2 / 3 from le_of_not_gt fun h => ?_, rfl⟩
    have := ((hP _).1 hx).2
    rw [hband m (abs_lt.2 ⟨by linarith, hm⟩)] at this
    linarith [mul_le_mul_of_nonneg_left (le_of_lt h : 2 / 3 ≤ (j m).2 2) ha.le]
  obtain ⟨γ, hγI, hγM, hγ₀, hγ₁, hframes⟩ := exists_seamFramesPath hφ o hj hjd hjc hσM hσp htI
    htG 2 hT
    (isOpen_lt hfc continuous_const : IsOpen {m | f m < 3 / 4})
    (isClosed_le hfc continuous_const : IsClosed {m | f m ≤ 2 / 3}) hΨ hU hKU hUV h1R hR'R hJ hJi
    hJd hJb hJ0 hJ1 e he e₁ he₁ hqG hbox₀ hcov I hI0 hI1 hcut
  refine ⟨R, J, U, γ, ?_, hγ₀, hγ₁, fun τ => ?_, ?_, by rw [hγI]; exact hγM, ⟨hU, hKU, h1R, hR'R⟩,
    ⟨hJ, hJi⟩, by rw [hγI]; exact hmid, hJ0, hJ1, fun τ m hm => (hJband τ m hm).1, hJd, hJb,
    ?_, hγI, by rw [hγI]; exact hframes⟩
  · rintro y hy i hi k
    obtain ⟨⟨τ, m⟩, -, rfl⟩ := hγM.le hy
    rw [hγI]
    exact havoid τ m i hi k
  · rw [hγI, ← timePoint_tail τ]
    exact lerp_lt_lerp (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      (show s + r < 0 - r by linarith) (show (-4 : ℝ) < -(1 / 2) by norm_num)
  · intro y hy
    obtain ⟨⟨τ, m⟩, -, rfl⟩ := hγM.le hy
    rw [hγI]
    exact habove τ m
  · intro τ m i hi
    rw [hγI]
    have hi' : i ≠ 2 := fun h => absurd hi (by simp [h])
    have hx : |(J τ m).2 i| ≤ (1 - Real.smoothTransition (τ 0)) * 2 := by
      fin_cases i <;> [exact (hJside τ m).1; exact (hJside τ m).2; exact absurd rfl hi']
    exact ⟨(seamPathIntervals_side hts hr hr4 τ hi' hx).1.2,
      (seamPathIntervals_side hts hr hr4 τ hi' hx).2.1⟩

end FusionFieldTheory.Handles.Tower
