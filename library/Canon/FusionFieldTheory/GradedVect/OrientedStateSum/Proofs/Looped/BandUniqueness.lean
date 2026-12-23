/-
Paths of bands are determined by their ends.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandFill
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandFlatten

/-!
# Paths of bands

Four bands of one surface over an interval whose paths of closed cells meet at the corners of a
square, and whose points over the open unit interval of the line agree there, give commuting
morphisms: their middle halves at flattened time bound a band over the square, and the paths that
shrink the bands at the corners conjugate them to these.

## Main results

* `FusionFieldTheory.pathHom_comp_pathHom_band`: **the square of four bands commutes.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- Four paths conjugate, by paths at the corners of a square, to four paths that give a
commuting square give a commuting square. -/
theorem pathHom_comp_pathHom_of_conjugate {X : NUpleSimplicialSpace.{0} 1}
    {γl γt γq γr μl μt μq μr κa κc κb κd : Δ[1] ⟶ X.obj (op (zeroIndex 1))} {a b c d : X.Obj}
    (hl₀ : intervalVertex 0 ≫ γl = SSet.const a) (hl₁ : intervalVertex 1 ≫ γl = SSet.const c)
    (ht₀ : intervalVertex 0 ≫ γt = SSet.const c) (ht₁ : intervalVertex 1 ≫ γt = SSet.const d)
    (hq₀ : intervalVertex 0 ≫ γq = SSet.const a) (hq₁ : intervalVertex 1 ≫ γq = SSet.const b)
    (hr₀ : intervalVertex 0 ≫ γr = SSet.const b) (hr₁ : intervalVertex 1 ≫ γr = SSet.const d)
    (el : ∃ (a' c' : X.Obj) (k₀ : intervalVertex 0 ≫ κa = SSet.const a)
      (k₁ : intervalVertex 1 ≫ κa = SSet.const a') (l₀ : intervalVertex 0 ≫ κc = SSet.const c)
      (l₁ : intervalVertex 1 ≫ κc = SSet.const c') (m₀ : intervalVertex 0 ≫ μl = SSet.const a')
      (m₁ : intervalVertex 1 ≫ μl = SSet.const c'),
      pathHom κa k₀ k₁ ≫ pathHom μl m₀ m₁ = pathHom γl hl₀ hl₁ ≫ pathHom κc l₀ l₁)
    (et : ∃ (c' d' : X.Obj) (k₀ : intervalVertex 0 ≫ κc = SSet.const c)
      (k₁ : intervalVertex 1 ≫ κc = SSet.const c') (l₀ : intervalVertex 0 ≫ κd = SSet.const d)
      (l₁ : intervalVertex 1 ≫ κd = SSet.const d') (m₀ : intervalVertex 0 ≫ μt = SSet.const c')
      (m₁ : intervalVertex 1 ≫ μt = SSet.const d'),
      pathHom κc k₀ k₁ ≫ pathHom μt m₀ m₁ = pathHom γt ht₀ ht₁ ≫ pathHom κd l₀ l₁)
    (eq : ∃ (a' b' : X.Obj) (k₀ : intervalVertex 0 ≫ κa = SSet.const a)
      (k₁ : intervalVertex 1 ≫ κa = SSet.const a') (l₀ : intervalVertex 0 ≫ κb = SSet.const b)
      (l₁ : intervalVertex 1 ≫ κb = SSet.const b') (m₀ : intervalVertex 0 ≫ μq = SSet.const a')
      (m₁ : intervalVertex 1 ≫ μq = SSet.const b'),
      pathHom κa k₀ k₁ ≫ pathHom μq m₀ m₁ = pathHom γq hq₀ hq₁ ≫ pathHom κb l₀ l₁)
    (er : ∃ (b' d' : X.Obj) (k₀ : intervalVertex 0 ≫ κb = SSet.const b)
      (k₁ : intervalVertex 1 ≫ κb = SSet.const b') (l₀ : intervalVertex 0 ≫ κd = SSet.const d)
      (l₁ : intervalVertex 1 ≫ κd = SSet.const d') (m₀ : intervalVertex 0 ≫ μr = SSet.const b')
      (m₁ : intervalVertex 1 ≫ μr = SSet.const d'),
      pathHom κb k₀ k₁ ≫ pathHom μr m₀ m₁ = pathHom γr hr₀ hr₁ ≫ pathHom κd l₀ l₁)
    (ef : ∀ (a' b' c' d' : X.Obj) (l₀ : intervalVertex 0 ≫ μl = SSet.const a')
      (l₁ : intervalVertex 1 ≫ μl = SSet.const c') (t₀ : intervalVertex 0 ≫ μt = SSet.const c')
      (t₁ : intervalVertex 1 ≫ μt = SSet.const d') (q₀ : intervalVertex 0 ≫ μq = SSet.const a')
      (q₁ : intervalVertex 1 ≫ μq = SSet.const b') (r₀ : intervalVertex 0 ≫ μr = SSet.const b')
      (r₁ : intervalVertex 1 ≫ μr = SSet.const d'),
      pathHom μq q₀ q₁ ≫ pathHom μr r₀ r₁ = pathHom μl l₀ l₁ ≫ pathHom μt t₀ t₁) :
    pathHom γq hq₀ hq₁ ≫ pathHom γr hr₀ hr₁ = pathHom γl hl₀ hl₁ ≫ pathHom γt ht₀ ht₁ := by
  obtain ⟨a', c', la₀, la₁, lc₀, lc₁, ml₀, ml₁, el⟩ := el
  obtain ⟨c'', d', tc₀, tc₁, td₀, td₁, mt₀, mt₁, et⟩ := et
  obtain ⟨a'', b', qa₀, qa₁, qb₀, qb₁, mq₀, mq₁, eq⟩ := eq
  obtain ⟨b'', d'', rb₀, rb₁, rd₀, rd₁, mr₀, mr₁, er⟩ := er
  obtain rfl := eq_of_const_eq (la₁.symm.trans qa₁)
  obtain rfl := eq_of_const_eq (lc₁.symm.trans tc₁)
  obtain rfl := eq_of_const_eq (qb₁.symm.trans rb₁)
  obtain rfl := eq_of_const_eq (td₁.symm.trans rd₁)
  have := isIso_pathHom κd rd₀ rd₁
  rw [← cancel_mono (pathHom κd rd₀ rd₁), Category.assoc, ← er, ← Category.assoc, ← eq,
    Category.assoc, ef _ _ _ _ ml₀ ml₁ mt₀ mt₁, ← Category.assoc, el, Category.assoc, et,
    Category.assoc]

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E} {o : Manifold.Orientation (𝓡 2) S}

omit [TopologicalSpace Q] in
/-- A restriction of a band lies between the intervals. -/
theorem IsBand.isBetween_of_isBandRestriction {r l m : ℕ}
    {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l}
    {J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {g : (Fin l → ℝ) × (S × ℝ) → X}
    {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)} (h : IsBand φ o I J g A)
    {c : (Fin m → ℝ) → Fin l → ℝ}
    {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋m⦌}
    (hσ : IsBandRestriction I J g A c σ) : IsBetween σ := by
  obtain ⟨τ, hI, hG, hb⟩ := (h.comap hσ.choose).exists_simplex
  rwa [hσ.unique ⟨hσ.choose, hI, hG⟩ rfl]

/-- The middle half of the line under the affine map lies in the open unit interval. -/
theorem quarter_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    (1 - u) * (1 / 4) + u * (3 / 4) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := hu
  constructor <;> linarith

omit [TopologicalSpace Q] in
/-- **Ends of bands.** Bands whose paths share a vertex, with equal points over the open unit
interval there, have equal intervals and agree there. -/
theorem IsBand.agreeAt_of_vertex_eq {r r' : ℕ}
    {I I' : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {J : (Fin 1 → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)}
    {J' : (Fin 1 → ℝ) → S × ℝ → (Fin r' → ℝ) × (Fin 3 → ℝ)}
    {g g' : (Fin 1 → ℝ) × (S × ℝ) → X}
    {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)}
    {A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q)}
    (h : IsBand φ o I J g A) (h' : IsBand φ o I' J' g' A')
    {σ σ' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (hσ : IsBandRestriction I J g A id σ) (hσ' : IsBandRestriction I' J' g' A' id σ')
    {γ γ' : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))}
    (hγ : ∀ hu, γ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σ) hu)
    (hγ' : ∀ hu, γ' = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σ') hu)
    {a : (closedCells 2 (n := 1) (oriented E)).Obj} (i j : Fin 2)
    (hi : intervalVertex i ≫ γ = SSet.const a) (hj : intervalVertex j ≫ γ' = SSet.const a)
    {x y : ℝ} (hx : ((i : ℕ) : ℝ) = x) (hy : ((j : ℕ) : ℝ) = y)
    (hp : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd r 3 (J (fun _ => x) p) = extendZeroProd r' 3 (J' (fun _ => y) p)) :
    comapIntervals I (fun _ : Fin 0 → ℝ => fun _ => x) contDiff_const =
        comapIntervals I' (fun _ : Fin 0 → ℝ => fun _ => y) contDiff_const ∧
      BandsAgreeAt J g A J' g' A' (fun _ => x) (fun _ => y) (Ioo 0 1) := by
  subst hx hy
  have hu := hasUnitFaceFamily_of_between (h.isBetween_of_isBandRestriction hσ)
  have hu' := hasUnitFaceFamily_of_between (h'.isBetween_of_isBandRestriction hσ')
  have key : intervalVertex i ≫ SSet.yonedaEquiv.symm σ =
      intervalVertex j ≫ SSet.yonedaEquiv.symm σ' := by
    rw [← familyLift_comp_toCell 2 (n := 1) (oriented E) (zeroIndex 1) _ hu,
      ← familyLift_comp_toCell 2 (n := 1) (oriented E) (zeroIndex 1) _ hu', ← hγ hu, ← hγ' hu',
      ← Category.assoc, ← Category.assoc, hi, hj]
  have hm : ∀ k : Fin 2, (intervalVertex k : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) := fun k => by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
    rfl
  rw [hm, hm, SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_naturality_left,
    SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero] at key
  have hs : StableStrTuple.spatial (fun _ : Fin 1 => i) σ =
      StableStrTuple.spatial (fun _ : Fin 1 => j) σ' := eq_of_const_eq key
  obtain ⟨_, hI, hG⟩ := hσ.spatial (fun _ : Fin 1 => i)
  obtain ⟨_, hI', hG'⟩ := hσ'.spatial (fun _ : Fin 1 => j)
  have hi' : id ∘ vertexMap (fun _ : Fin 1 => i) = fun _ : Fin 0 → ℝ => fun _ => ((i : ℕ) : ℝ) :=
    funext fun t => vertexMap_const i t
  have hj' : id ∘ vertexMap (fun _ : Fin 1 => j) = fun _ : Fin 0 → ℝ => fun _ => ((j : ℕ) : ℝ) :=
    funext fun t => vertexMap_const j t
  rw [comapIntervals_congr I hi' _ contDiff_const] at hI
  rw [comapIntervals_congr I' hj' _ contDiff_const] at hI'
  refine ⟨hI.symm.trans ((congrArg (fun p => p.1.1) hs).trans hI'), fun p hu => ?_⟩
  have hag := bandsAgreeAt_of_bandGraph_eq (fun t => h.contMDiff_at _) (fun t => h'.contMDiff_at _)
    (fun t => h'.injective _) (fun t => h'.mfderiv_injective _)
    (hG.symm.trans ((congrArg (fun p => p.1.2 0) hs).trans hG')) (t := fun k => Fin.elim0 k)
    (fun p hu => by
      simpa only [show (id ∘ vertexMap fun _ : Fin 1 => i) _ = _ from congrFun hi' _,
        show (id ∘ vertexMap fun _ : Fin 1 => j) _ = _ from congrFun hj' _] using hp p hu) p hu
  refine ⟨hp p hu, fun w => ?_⟩
  exact ((bandValue_congr A (congrArg (·, p) (congrFun hi' _).symm) rfl).trans (hag.2 w)).trans
    (bandValue_congr A' (congrArg (·, p) (congrFun hj' _)) rfl)

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] [CompactSpace S] in
/-- The simplices of the shrinking of a band end are those of an agreeing one. -/
theorem IsBand.restriction_shrink {r r' : ℕ} {I I' : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {J : (Fin 1 → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)}
    {J' : (Fin 1 → ℝ) → S × ℝ → (Fin r' → ℝ) × (Fin 3 → ℝ)}
    {g g' : (Fin 1 → ℝ) × (S × ℝ) → X}
    {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)}
    {A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q)}
    (h : IsBand φ o I J g A) (h' : IsBand φ o I' J' g' A') {x y : ℝ}
    (hag : comapIntervals I (fun _ : Fin 0 → ℝ => fun _ => x) contDiff_const =
        comapIntervals I' (fun _ : Fin 0 → ℝ => fun _ => y) contDiff_const ∧
      BandsAgreeAt J g A J' g' A' (fun _ => x) (fun _ => y) (Ioo 0 1))
    {δ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (hδ : IsBandRestriction
      (narrowIntervals (comapIntervals I (fun _ : Fin 1 → ℝ => fun _ => x) contDiff_const)
        (fun v => shrinkStart (v 0)) (fun v => shrinkEnd (v 0)) contDiff_shrinkStart
        contDiff_shrinkEnd fun _ => shrinkStart_lt_shrinkEnd _)
      (fun t z => J (fun _ => x) (z.1, (1 - z.2) * shrinkStart (t 0) + z.2 * shrinkEnd (t 0)))
      (fun z => g (fun _ => x,
        (z.2.1, (1 - z.2.2) * shrinkStart (z.1 0) + z.2.2 * shrinkEnd (z.1 0))))
      (fun z => (A (fun _ => x,
        (z.2.1, (1 - z.2.2) * shrinkStart (z.1 0) + z.2.2 * shrinkEnd (z.1 0)))).comp
          (scaleLine (shrinkEnd (z.1 0) - shrinkStart (z.1 0)))) id δ) :
    IsBandRestriction
      (narrowIntervals (comapIntervals I' (fun _ : Fin 1 → ℝ => fun _ => y) contDiff_const)
        (fun v => shrinkStart (v 0)) (fun v => shrinkEnd (v 0)) contDiff_shrinkStart
        contDiff_shrinkEnd fun _ => shrinkStart_lt_shrinkEnd _)
      (fun t z => J' (fun _ => y) (z.1, (1 - z.2) * shrinkStart (t 0) + z.2 * shrinkEnd (t 0)))
      (fun z => g' (fun _ => y,
        (z.2.1, (1 - z.2.2) * shrinkStart (z.1 0) + z.2.2 * shrinkEnd (z.1 0))))
      (fun z => (A' (fun _ => y,
        (z.2.1, (1 - z.2.2) * shrinkStart (z.1 0) + z.2.2 * shrinkEnd (z.1 0)))).comp
          (scaleLine (shrinkEnd (z.1 0) - shrinkStart (z.1 0)))) id δ := by
  have e : comapIntervals I (fun _ : Fin 1 → ℝ => fun _ => x) contDiff_const =
      comapIntervals I' (fun _ : Fin 1 → ℝ => fun _ => y) contDiff_const := by
    have := congrArg (fun K => comapIntervals K
      (fun _ : Fin 1 → ℝ => fun k : Fin 0 => (k.elim0 : ℝ)) contDiff_const) hag.1
    simp only [comapIntervals_comapIntervals] at this
    exact this
  refine hδ.congr contDiff_id contDiff_id (by rw [e])
    (fun t => ((h.comap contDiff_const).narrow contDiff_shrinkStart contDiff_shrinkEnd
      fun _ => shrinkStart_lt_shrinkEnd _).contMDiff_at t)
    (fun t => ((h'.comap contDiff_const).narrow contDiff_shrinkStart contDiff_shrinkEnd
      fun _ => shrinkStart_lt_shrinkEnd _).contMDiff_at t) fun v => ?_
  have hag' : BandsAgreeAt (fun _ : Fin 1 → ℝ => J fun _ => x) (fun z => g (fun _ => x, z.2))
      (fun z => A (fun _ => x, z.2)) (fun _ : Fin 1 → ℝ => J' fun _ => y)
      (fun z => g' (fun _ => y, z.2)) (fun z => A' (fun _ => y, z.2)) v v (Ioo 0 1) :=
    fun p hp => hag.2 p hp
  exact hag'.narrow (p := fun t => shrinkStart (t 0)) (q := fun t => shrinkEnd (t 0))
    (p' := fun t => shrinkStart (t 0)) (q' := fun t => shrinkEnd (t 0)) rfl rfl
    fun u hu => shrink_mem_Ioo _ hu

omit [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] [CompactSpace S] in
/-- Agreement at a corner of the middle halves, with their intervals. -/
theorem IsBand.agreeAt_quarter {r r' : ℕ} {I I' : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {J : (Fin 1 → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)}
    {J' : (Fin 1 → ℝ) → S × ℝ → (Fin r' → ℝ) × (Fin 3 → ℝ)}
    {g g' : (Fin 1 → ℝ) × (S × ℝ) → X}
    {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)}
    {A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q)}
    (_h : IsBand φ o I J g A) {x y : ℝ}
    (hag : comapIntervals I (fun _ : Fin 0 → ℝ => fun _ => x) contDiff_const =
        comapIntervals I' (fun _ : Fin 0 → ℝ => fun _ => y) contDiff_const ∧
      BandsAgreeAt J g A J' g' A' (fun _ => x) (fun _ => y) (Ioo 0 1)) :
    comapIntervals (narrowIntervals I (fun _ => 1 / 4) (fun _ => 3 / 4) contDiff_const
        contDiff_const fun _ => by norm_num) (fun _ : Fin 0 → ℝ => fun _ => x) contDiff_const =
      comapIntervals (narrowIntervals I' (fun _ => 1 / 4) (fun _ => 3 / 4) contDiff_const
        contDiff_const fun _ => by norm_num) (fun _ : Fin 0 → ℝ => fun _ => y) contDiff_const ∧
    BandsAgreeAt (fun t z => J t (z.1, (1 - z.2) * (1 / 4) + z.2 * (3 / 4)))
      (fun z => g (z.1, (z.2.1, (1 - z.2.2) * (1 / 4) + z.2.2 * (3 / 4))))
      (fun z => (A (z.1, (z.2.1, (1 - z.2.2) * (1 / 4) + z.2.2 * (3 / 4)))).comp
        (scaleLine (3 / 4 - 1 / 4)))
      (fun t z => J' t (z.1, (1 - z.2) * (1 / 4) + z.2 * (3 / 4)))
      (fun z => g' (z.1, (z.2.1, (1 - z.2.2) * (1 / 4) + z.2.2 * (3 / 4))))
      (fun z => (A' (z.1, (z.2.1, (1 - z.2.2) * (1 / 4) + z.2.2 * (3 / 4)))).comp
        (scaleLine (3 / 4 - 1 / 4))) (fun _ => x) (fun _ => y) (Ioo (-1 / 2) (3 / 2)) := by
  refine ⟨?_, hag.2.narrow (p := fun _ => 1 / 4) (q := fun _ => 3 / 4) (p' := fun _ => 1 / 4)
    (q' := fun _ => 3 / 4) rfl rfl fun u hu => quarter_mem_Ioo hu⟩
  rw [comapIntervals_narrowIntervals I _ _ _ contDiff_const (p' := fun _ => 1 / 4)
      (q' := fun _ => 3 / 4) contDiff_const contDiff_const (fun _ => by norm_num) (fun _ => rfl)
      (fun _ => rfl),
    comapIntervals_narrowIntervals I' _ _ _ contDiff_const (p' := fun _ => 1 / 4)
      (q' := fun _ => 3 / 4) contDiff_const contDiff_const (fun _ => by norm_num) (fun _ => rfl)
      (fun _ => rfl), hag.1]

omit [TopologicalSpace Q] in
/-- The middle half of a band at flattened time is a simplex. -/
theorem IsBand.exists_middle {r : ℕ} {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {J : (Fin 1 → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {g : (Fin 1 → ℝ) × (S × ℝ) → X}
    {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)} (h : IsBand φ o I J g A) :
    ∃ σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌, IsBetween σ ∧
      IsBandRestriction
        (narrowIntervals I (fun _ => 1 / 4) (fun _ => 3 / 4) contDiff_const contDiff_const
          fun _ => by norm_num)
        (fun t z => J t (z.1, (1 - z.2) * (1 / 4) + z.2 * (3 / 4)))
        (fun z => g (z.1, (z.2.1, (1 - z.2.2) * (1 / 4) + z.2.2 * (3 / 4))))
        (fun z => (A (z.1, (z.2.1, (1 - z.2.2) * (1 / 4) + z.2.2 * (3 / 4)))).comp
          (scaleLine (3 / 4 - 1 / 4))) flatTime σ := by
  obtain ⟨σ, hI, hG, hb⟩ := ((h.narrow contDiff_const contDiff_const
    (p := fun _ => 1 / 4) (q := fun _ => 3 / 4) fun _ => by norm_num).comap
      contDiff_flatTime).exists_simplex
  exact ⟨σ, hb, contDiff_flatTime, hI, hG⟩

omit [TopologicalSpace Q] in
/-- The shrinking of a band at a time is a simplex. -/
theorem IsBand.exists_shrink {r : ℕ} {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {J : (Fin 1 → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {g : (Fin 1 → ℝ) × (S × ℝ) → X}
    {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)} (h : IsBand φ o I J g A) (x : ℝ) :
    ∃ δ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌, IsBetween δ ∧
      IsBandRestriction
        (narrowIntervals (comapIntervals I (fun _ : Fin 1 → ℝ => fun _ => x) contDiff_const)
          (fun v => shrinkStart (v 0)) (fun v => shrinkEnd (v 0)) contDiff_shrinkStart
          contDiff_shrinkEnd fun _ => shrinkStart_lt_shrinkEnd _)
        (fun t z => J (fun _ => x) (z.1, (1 - z.2) * shrinkStart (t 0) + z.2 * shrinkEnd (t 0)))
        (fun z => g (fun _ => x,
          (z.2.1, (1 - z.2.2) * shrinkStart (z.1 0) + z.2.2 * shrinkEnd (z.1 0))))
        (fun z => (A (fun _ => x,
          (z.2.1, (1 - z.2.2) * shrinkStart (z.1 0) + z.2.2 * shrinkEnd (z.1 0)))).comp
            (scaleLine (shrinkEnd (z.1 0) - shrinkStart (z.1 0)))) id δ := by
  obtain ⟨δ, hI, hG, hb⟩ := ((h.comap (c := fun _ : Fin 1 → ℝ => fun _ => x)
    contDiff_const).narrow contDiff_shrinkStart contDiff_shrinkEnd
      fun _ => shrinkStart_lt_shrinkEnd _).exists_simplex
  exact ⟨δ, hb, isBandRestriction_id hI hG⟩

variable [T2Space S]

/-- The middle halves of bands at flattened time give commuting morphisms: they bound a band
over the square. -/
theorem pathHom_comp_pathHom_flatBands
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {rl rt rq rr : ℕ} {Il It Iq Ir : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {Jl : (Fin 1 → ℝ) → S × ℝ → (Fin rl → ℝ) × (Fin 3 → ℝ)}
    {Jt : (Fin 1 → ℝ) → S × ℝ → (Fin rt → ℝ) × (Fin 3 → ℝ)}
    {Jq : (Fin 1 → ℝ) → S × ℝ → (Fin rq → ℝ) × (Fin 3 → ℝ)}
    {Jr : (Fin 1 → ℝ) → S × ℝ → (Fin rr → ℝ) × (Fin 3 → ℝ)}
    {gl gt gq gr : (Fin 1 → ℝ) × (S × ℝ) → X}
    {Al : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gl q)}
    {At : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gt q)}
    {Aq : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gq q)}
    {Ar : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gr q)}
    (hl : IsBand φ o Il Jl gl Al) (ht : IsBand φ o It Jt gt At)
    (hq : IsBand φ o Iq Jq gq Aq) (hr : IsBand φ o Ir Jr gr Ar)
    (ka : comapIntervals Il (fun _ : Fin 0 → ℝ => fun _ => 0) contDiff_const =
        comapIntervals Iq (fun _ : Fin 0 → ℝ => fun _ => 0) contDiff_const ∧
      BandsAgreeAt Jl gl Al Jq gq Aq (fun _ => 0) (fun _ => 0) (Ioo (-1 / 2) (3 / 2)))
    (kc : comapIntervals Il (fun _ : Fin 0 → ℝ => fun _ => 1) contDiff_const =
        comapIntervals It (fun _ : Fin 0 → ℝ => fun _ => 0) contDiff_const ∧
      BandsAgreeAt Jl gl Al Jt gt At (fun _ => 1) (fun _ => 0) (Ioo (-1 / 2) (3 / 2)))
    (kb : comapIntervals Iq (fun _ : Fin 0 → ℝ => fun _ => 1) contDiff_const =
        comapIntervals Ir (fun _ : Fin 0 → ℝ => fun _ => 0) contDiff_const ∧
      BandsAgreeAt Jq gq Aq Jr gr Ar (fun _ => 1) (fun _ => 0) (Ioo (-1 / 2) (3 / 2)))
    (kd : comapIntervals Ir (fun _ : Fin 0 → ℝ => fun _ => 1) contDiff_const =
        comapIntervals It (fun _ : Fin 0 → ℝ => fun _ => 1) contDiff_const ∧
      BandsAgreeAt Jr gr Ar Jt gt At (fun _ => 1) (fun _ => 1) (Ioo (-1 / 2) (3 / 2)))
    {σl σt σq σr : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (sl : IsBandRestriction Il Jl gl Al flatTime σl)
    (st : IsBandRestriction It Jt gt At flatTime σt)
    (sq : IsBandRestriction Iq Jq gq Aq flatTime σq)
    (sr : IsBandRestriction Ir Jr gr Ar flatTime σr)
    {γl γt γq γr : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))}
    (hγl : ∀ hu, γl = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σl) hu)
    (hγt : ∀ hu, γt = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σt) hu)
    (hγq : ∀ hu, γq = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σq) hu)
    (hγr : ∀ hu, γr = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σr) hu)
    {a b c d : (closedCells 2 (n := 1) (oriented E)).Obj}
    (hl₀ : intervalVertex 0 ≫ γl = SSet.const a) (hl₁ : intervalVertex 1 ≫ γl = SSet.const c)
    (ht₀ : intervalVertex 0 ≫ γt = SSet.const c) (ht₁ : intervalVertex 1 ≫ γt = SSet.const d)
    (hq₀ : intervalVertex 0 ≫ γq = SSet.const a) (hq₁ : intervalVertex 1 ≫ γq = SSet.const b)
    (hr₀ : intervalVertex 0 ≫ γr = SSet.const b) (hr₁ : intervalVertex 1 ≫ γr = SSet.const d) :
    pathHom γq hq₀ hq₁ ≫ pathHom γr hr₀ hr₁ = pathHom γl hl₀ hl₁ ≫ pathHom γt ht₀ ht₁ := by
  obtain ⟨R, I, J, g, A, hB, hside⟩ :=
    exists_bandFill hφ hl ht hq hr ka.2 kc.2 kb.2 kd.2 ka.1 kc.1 kb.1 kd.1
  have he : ∀ (i : Fin 2) (e : ℝ) (w : (Fin 1 → ℝ) → Fin 2 → ℝ),
      (∀ v, squareSide i e v 0 = w v 0 ∧ squareSide i e v 1 = w v 1) → squareSide i e = w :=
    fun i e w h => funext fun v => funext (Fin.forall_fin_two.2 (h v))
  obtain ⟨il, al⟩ := (hside (squareSide 0 0) (contDiff_squareSide 0 0)).1
    (he _ _ _ fun v => by simp [squareSide])
  obtain ⟨it, at'⟩ := (hside (squareSide 1 1) (contDiff_squareSide 1 1)).2.1
    (he _ _ _ fun v => by simp [squareSide])
  obtain ⟨iq, aq⟩ := (hside (squareSide 1 0) (contDiff_squareSide 1 0)).2.2.1
    (he _ _ _ fun v => by simp [squareSide])
  obtain ⟨ir, ar⟩ := (hside (squareSide 0 1) (contDiff_squareSide 0 1)).2.2.2
    (he _ _ _ fun v => by simp [squareSide])
  exact pathHom_comp_pathHom_bandSquare hB
    (sl.congr contDiff_flatTime (contDiff_squareSide 0 0) il.symm hl.contMDiff_at hB.contMDiff_at
      fun v => (al v).symm)
    (st.congr contDiff_flatTime (contDiff_squareSide 1 1) it.symm ht.contMDiff_at hB.contMDiff_at
      fun v => (at' v).symm)
    (sq.congr contDiff_flatTime (contDiff_squareSide 1 0) iq.symm hq.contMDiff_at hB.contMDiff_at
      fun v => (aq v).symm)
    (sr.congr contDiff_flatTime (contDiff_squareSide 0 1) ir.symm hr.contMDiff_at hB.contMDiff_at
      fun v => (ar v).symm) hγl hγt hγq hγr hl₀ hl₁ ht₀ ht₁ hq₀ hq₁ hr₀ hr₁

/-- **The square of four bands commutes.** See the module's doc. -/
theorem pathHom_comp_pathHom_band
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {rl rt rq rr : ℕ} {Il It Iq Ir : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {Jl : (Fin 1 → ℝ) → S × ℝ → (Fin rl → ℝ) × (Fin 3 → ℝ)}
    {Jt : (Fin 1 → ℝ) → S × ℝ → (Fin rt → ℝ) × (Fin 3 → ℝ)}
    {Jq : (Fin 1 → ℝ) → S × ℝ → (Fin rq → ℝ) × (Fin 3 → ℝ)}
    {Jr : (Fin 1 → ℝ) → S × ℝ → (Fin rr → ℝ) × (Fin 3 → ℝ)}
    {gl gt gq gr : (Fin 1 → ℝ) × (S × ℝ) → X}
    {Al : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gl q)}
    {At : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gt q)}
    {Aq : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gq q)}
    {Ar : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gr q)}
    (hl : IsBand φ o Il Jl gl Al) (ht : IsBand φ o It Jt gt At)
    (hq : IsBand φ o Iq Jq gq Aq) (hr : IsBand φ o Ir Jr gr Ar)
    {σl σt σq σr : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (hσl : IsBandRestriction Il Jl gl Al id σl) (hσt : IsBandRestriction It Jt gt At id σt)
    (hσq : IsBandRestriction Iq Jq gq Aq id σq) (hσr : IsBandRestriction Ir Jr gr Ar id σr)
    {γl γt γq γr : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))}
    (hγl : ∀ hu, γl = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σl) hu)
    (hγt : ∀ hu, γt = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σt) hu)
    (hγq : ∀ hu, γq = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σq) hu)
    (hγr : ∀ hu, γr = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σr) hu)
    {a b c d : (closedCells 2 (n := 1) (oriented E)).Obj}
    (hl₀ : intervalVertex 0 ≫ γl = SSet.const a) (hl₁ : intervalVertex 1 ≫ γl = SSet.const c)
    (ht₀ : intervalVertex 0 ≫ γt = SSet.const c) (ht₁ : intervalVertex 1 ≫ γt = SSet.const d)
    (hq₀ : intervalVertex 0 ≫ γq = SSet.const a) (hq₁ : intervalVertex 1 ≫ γq = SSet.const b)
    (hr₀ : intervalVertex 0 ≫ γr = SSet.const b) (hr₁ : intervalVertex 1 ≫ γr = SSet.const d)
    (hpa : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd rl 3 (Jl (fun _ => 0) p) = extendZeroProd rq 3 (Jq (fun _ => 0) p))
    (hpc : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd rl 3 (Jl (fun _ => 1) p) = extendZeroProd rt 3 (Jt (fun _ => 0) p))
    (hpb : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd rq 3 (Jq (fun _ => 1) p) = extendZeroProd rr 3 (Jr (fun _ => 0) p))
    (hpd : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd rr 3 (Jr (fun _ => 1) p) = extendZeroProd rt 3 (Jt (fun _ => 1) p)) :
    pathHom γq hq₀ hq₁ ≫ pathHom γr hr₀ hr₁ = pathHom γl hl₀ hl₁ ≫ pathHom γt ht₀ ht₁ := by
  have ka := hl.agreeAt_of_vertex_eq hq hσl hσq hγl hγq 0 0 hl₀ hq₀ (by norm_num) (by norm_num) hpa
  have kc := hl.agreeAt_of_vertex_eq ht hσl hσt hγl hγt 1 0 hl₁ ht₀ (by norm_num) (by norm_num) hpc
  have kb := hq.agreeAt_of_vertex_eq hr hσq hσr hγq hγr 1 0 hq₁ hr₀ (by norm_num) (by norm_num) hpb
  have kd := hr.agreeAt_of_vertex_eq ht hσr hσt hγr hγt 1 1 hr₁ ht₁ (by norm_num) (by norm_num) hpd
  have hbl := hl.isBetween_of_isBandRestriction hσl
  have hbt := ht.isBetween_of_isBandRestriction hσt
  have hbq := hq.isBetween_of_isBandRestriction hσq
  have hbr := hr.isBetween_of_isBandRestriction hσr
  obtain rfl := hγl (hasUnitFaceFamily_of_between hbl)
  obtain rfl := hγt (hasUnitFaceFamily_of_between hbt)
  obtain rfl := hγq (hasUnitFaceFamily_of_between hbq)
  obtain rfl := hγr (hasUnitFaceFamily_of_between hbr)
  -- the middle halves bound a band over the square
  have sl := hl.exists_middle.choose_spec
  have st := ht.exists_middle.choose_spec
  have sq := hq.exists_middle.choose_spec
  have sr := hr.exists_middle.choose_spec
  -- the shrinking of the corners
  have la := (hl.exists_shrink 0).choose_spec
  have lc := (hl.exists_shrink 1).choose_spec
  have rb := (hr.exists_shrink 0).choose_spec
  have rd := (hr.exists_shrink 1).choose_spec
  have h0 : (((0 : Fin 2) : ℕ) : ℝ) = 0 := Nat.cast_zero
  have h1 : (((1 : Fin 2) : ℕ) : ℝ) = 1 := Nat.cast_one
  refine pathHom_comp_pathHom_of_conjugate hl₀ hl₁ ht₀ ht₁ hq₀ hq₁ hr₀ hr₁
    (hl.exists_flattened hσl sl.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) hbl sl.1 la.1 lc.1 hl₀ hl₁)
    (ht.exists_flattened hσt st.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) hbt st.1 lc.1 rd.1 ht₀ ht₁)
    (hq.exists_flattened hσq sq.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) hbq sq.1 la.1 rb.1 hq₀ hq₁)
    (hr.exists_flattened hσr sr.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) hbr sr.1 rb.1 rd.1 hr₀ hr₁)
    fun a' b' c' d' l₀ l₁ t₀ t₁ q₀ q₁ r₀ r₁ => pathHom_comp_pathHom_flatBands hφ
      (hl.narrow contDiff_const contDiff_const fun _ => by norm_num)
      (ht.narrow contDiff_const contDiff_const fun _ => by norm_num)
      (hq.narrow contDiff_const contDiff_const fun _ => by norm_num)
      (hr.narrow contDiff_const contDiff_const fun _ => by norm_num)
      (hl.agreeAt_quarter ka) (hl.agreeAt_quarter kc) (hq.agreeAt_quarter kb)
      (hr.agreeAt_quarter kd) sl.2 st.2 sq.2 sr.2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) l₀ l₁ t₀ t₁ q₀ q₁ r₀ r₁
  · rw [h0]
    exact la.2
  · rw [h1]
    exact lc.2
  · rw [h0]
    exact hl.restriction_shrink ht kc lc.2
  · rw [h1]
    exact hr.restriction_shrink ht kd rd.2
  · rw [h0]
    exact hl.restriction_shrink hq ka la.2
  · rw [h1]
    exact hr.restriction_shrink hq ⟨kb.1.symm, kb.2.symm⟩ rb.2
  · rw [h0]
    exact rb.2
  · rw [h1]
    exact rd.2

end FusionFieldTheory
