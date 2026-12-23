/-
Two bands that follow one another as one band.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Vectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandUniqueness

/-!
# Composites of bands

Two bands that agree, over an open set containing the unit interval, where they meet give one band:
the diagonal of a square with both of them on its sides.  So the morphism of a band is the
composite of those of four bands as soon as its ends are theirs.

## Main results

* `FusionFieldTheory.exists_band_comp`: **the composite band.**
* `FusionFieldTheory.pathHom_comp_band_eq`: two bands in a row and a band with their ends.
* `FusionFieldTheory.pathHom_comp_four_band`: **four bands in a row.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- Five paths conjugate, by paths at their ends, to paths in a row that compose to the last one
compose to the last one. -/
theorem pathHom_comp_four_of_conjugate {X : NUpleSimplicialSpace.{0} 1}
    {γ₁ γ₂ γ₃ γ₄ γl μ₁ μ₂ μ₃ μ₄ μl κa κb κc κd κf : Δ[1] ⟶ X.obj (op (zeroIndex 1))}
    {a b c d f : X.Obj}
    (k₁ : intervalVertex 0 ≫ γ₁ = SSet.const a)
    (k₁' : intervalVertex 1 ≫ γ₁ = SSet.const b)
    (k₂ : intervalVertex 0 ≫ γ₂ = SSet.const b)
    (k₂' : intervalVertex 1 ≫ γ₂ = SSet.const c)
    (k₃ : intervalVertex 0 ≫ γ₃ = SSet.const c)
    (k₃' : intervalVertex 1 ≫ γ₃ = SSet.const d)
    (k₄ : intervalVertex 0 ≫ γ₄ = SSet.const d)
    (k₄' : intervalVertex 1 ≫ γ₄ = SSet.const f)
    (kl : intervalVertex 0 ≫ γl = SSet.const a)
    (kl' : intervalVertex 1 ≫ γl = SSet.const f)
    (e₁ : ∃ (x y : X.Obj) (u₀ : intervalVertex 0 ≫ κa = SSet.const a)
      (u₁ : intervalVertex 1 ≫ κa = SSet.const x) (v₀ : intervalVertex 0 ≫ κb = SSet.const b)
      (v₁ : intervalVertex 1 ≫ κb = SSet.const y) (m₀ : intervalVertex 0 ≫ μ₁ = SSet.const x)
      (m₁ : intervalVertex 1 ≫ μ₁ = SSet.const y),
      pathHom κa u₀ u₁ ≫ pathHom μ₁ m₀ m₁ = pathHom γ₁ k₁ k₁' ≫ pathHom κb v₀ v₁)
    (e₂ : ∃ (x y : X.Obj) (u₀ : intervalVertex 0 ≫ κb = SSet.const b)
      (u₁ : intervalVertex 1 ≫ κb = SSet.const x) (v₀ : intervalVertex 0 ≫ κc = SSet.const c)
      (v₁ : intervalVertex 1 ≫ κc = SSet.const y) (m₀ : intervalVertex 0 ≫ μ₂ = SSet.const x)
      (m₁ : intervalVertex 1 ≫ μ₂ = SSet.const y),
      pathHom κb u₀ u₁ ≫ pathHom μ₂ m₀ m₁ = pathHom γ₂ k₂ k₂' ≫ pathHom κc v₀ v₁)
    (e₃ : ∃ (x y : X.Obj) (u₀ : intervalVertex 0 ≫ κc = SSet.const c)
      (u₁ : intervalVertex 1 ≫ κc = SSet.const x) (v₀ : intervalVertex 0 ≫ κd = SSet.const d)
      (v₁ : intervalVertex 1 ≫ κd = SSet.const y) (m₀ : intervalVertex 0 ≫ μ₃ = SSet.const x)
      (m₁ : intervalVertex 1 ≫ μ₃ = SSet.const y),
      pathHom κc u₀ u₁ ≫ pathHom μ₃ m₀ m₁ = pathHom γ₃ k₃ k₃' ≫ pathHom κd v₀ v₁)
    (e₄ : ∃ (x y : X.Obj) (u₀ : intervalVertex 0 ≫ κd = SSet.const d)
      (u₁ : intervalVertex 1 ≫ κd = SSet.const x) (v₀ : intervalVertex 0 ≫ κf = SSet.const f)
      (v₁ : intervalVertex 1 ≫ κf = SSet.const y) (m₀ : intervalVertex 0 ≫ μ₄ = SSet.const x)
      (m₁ : intervalVertex 1 ≫ μ₄ = SSet.const y),
      pathHom κd u₀ u₁ ≫ pathHom μ₄ m₀ m₁ = pathHom γ₄ k₄ k₄' ≫ pathHom κf v₀ v₁)
    (el : ∃ (x y : X.Obj) (u₀ : intervalVertex 0 ≫ κa = SSet.const a)
      (u₁ : intervalVertex 1 ≫ κa = SSet.const x) (v₀ : intervalVertex 0 ≫ κf = SSet.const f)
      (v₁ : intervalVertex 1 ≫ κf = SSet.const y) (m₀ : intervalVertex 0 ≫ μl = SSet.const x)
      (m₁ : intervalVertex 1 ≫ μl = SSet.const y),
      pathHom κa u₀ u₁ ≫ pathHom μl m₀ m₁ = pathHom γl kl kl' ≫ pathHom κf v₀ v₁)
    (ef : ∀ (a' b' c' d' f' : X.Obj) (l₀ : intervalVertex 0 ≫ μ₁ = SSet.const a')
      (l₁ : intervalVertex 1 ≫ μ₁ = SSet.const b') (m₀ : intervalVertex 0 ≫ μ₂ = SSet.const b')
      (m₁ : intervalVertex 1 ≫ μ₂ = SSet.const c') (n₀ : intervalVertex 0 ≫ μ₃ = SSet.const c')
      (n₁ : intervalVertex 1 ≫ μ₃ = SSet.const d') (o₀ : intervalVertex 0 ≫ μ₄ = SSet.const d')
      (o₁ : intervalVertex 1 ≫ μ₄ = SSet.const f') (p₀ : intervalVertex 0 ≫ μl = SSet.const a')
      (p₁ : intervalVertex 1 ≫ μl = SSet.const f'),
      pathHom μ₁ l₀ l₁ ≫ pathHom μ₂ m₀ m₁ ≫ pathHom μ₃ n₀ n₁ ≫ pathHom μ₄ o₀ o₁ =
        pathHom μl p₀ p₁) :
    pathHom γ₁ k₁ k₁' ≫ pathHom γ₂ k₂ k₂' ≫ pathHom γ₃ k₃ k₃' ≫ pathHom γ₄ k₄ k₄' =
      pathHom γl kl kl' := by
  obtain ⟨a', b', a₀, a₁, b₀, b₁, l₀, l₁, e₁⟩ := e₁
  obtain ⟨b'', c', r₁, q₁, c₀, c₁, m₀, m₁, e₂⟩ := e₂
  obtain rfl := eq_of_const_eq (b₁.symm.trans q₁)
  obtain ⟨c'', d', r₂, q₂, d₀, d₁, n₀, n₁, e₃⟩ := e₃
  obtain rfl := eq_of_const_eq (c₁.symm.trans q₂)
  obtain ⟨d'', f', r₃, q₃, f₀, f₁, o₀, o₁, e₄⟩ := e₄
  obtain rfl := eq_of_const_eq (d₁.symm.trans q₃)
  obtain ⟨a'', f'', r₄, q₄, r₅, q₅, p₀, p₁, el⟩ := el
  obtain rfl := eq_of_const_eq (a₁.symm.trans q₄)
  obtain rfl := eq_of_const_eq (f₁.symm.trans q₅)
  have := isIso_pathHom κf f₀ f₁
  rw [← cancel_mono (pathHom κf f₀ f₁)]
  simp only [Category.assoc]
  rw [← e₄, ← reassoc_of% e₃, ← reassoc_of% e₂, ← reassoc_of% e₁,
    ef _ _ _ _ _ l₀ l₁ m₀ m₁ n₀ n₁ o₀ o₁ p₀ p₁, el]

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E} {o : Manifold.Orientation (𝓡 2) S}

omit [TopologicalSpace Q] [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  [CompactSpace S] [IsManifold (𝓡 2) ∞ S] in
/-- The path of a band at a constant time gives the identity. -/
theorem IsBandRestriction.pathHom_eq_id {r l : ℕ} {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l}
    {J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {g : (Fin l → ℝ) × (S × ℝ) → X}
    {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)} {x : Fin l → ℝ}
    {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (hσ : IsBandRestriction I J g A (fun _ => x) σ) (hb : IsBetween σ)
    {a : (closedCells 2 (n := 1) (oriented E)).Obj}
    (h₀ : intervalVertex 0 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between hb) = SSet.const a)
    (h₁ : intervalVertex 1 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between hb) = SSet.const a) :
    pathHom _ h₀ h₁ = 𝟙 (hoCat.mk a) := by
  let p := StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) σ
  have e : σ = StableStrTuple.spatial (fun _ : Fin 2 => (0 : Fin 1)) p :=
    hσ.unique ((hσ.spatial _).spatial _) rfl
  have hp : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) p := by
    refine (hasUnitFaceFamily_const_iff 2 (oriented E) (zeroIndex 1) _).1 ?_
    have := (hasUnitFaceFamily_of_between hb).comp
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    rwa [SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_zero] at this
  have ec : SSet.yonedaEquiv.symm σ = SSet.const p := by
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (e.trans ?_))
    rfl
  have hl : familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _ (hasUnitFaceFamily_of_between hb) =
      SSet.const (closedCells.ofCell 2 (oriented E) (zeroIndex 1) p hp) :=
    (eq_familyLift_of_eq ec (fun _ => rfl) (ec ▸ hasUnitFaceFamily_of_between hb)).trans
      (familyLift_const 2 (oriented E) (zeroIndex 1) p hp _)
  have ha : closedCells.ofCell 2 (oriented E) (zeroIndex 1) p hp = a := by
    refine eq_of_const_eq (Eq.trans ?_ h₀)
    rw [hl, SSet.comp_const]
  subst ha
  have key : ∀ γ (_ : γ = SSet.const (closedCells.ofCell 2 (oriented E) (zeroIndex 1) p hp))
      (k₀ : intervalVertex 0 ≫ γ = SSet.const _) (k₁ : intervalVertex 1 ≫ γ = SSet.const _),
      pathHom γ k₀ k₁ = 𝟙 (hoCat.mk (closedCells.ofCell 2 (oriented E) (zeroIndex 1) p hp)) := by
    rintro _ rfl k₀ k₁
    exact pathHom_const k₀ k₁
  exact key _ hl h₀ h₁

/-- The diagonal triangle in the square. -/
def diagonalTime (t : Fin 2 → ℝ) : Fin 2 → ℝ := ![t 0 + t 1 * (1 - t 0), t 1]

/-- It is smooth. -/
theorem contDiff_diagonalTime : ContDiff ℝ ∞ diagonalTime := by
  refine contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, contDiff_apply ℝ ℝ 1⟩)
  exact (contDiff_apply ℝ ℝ 0).add
    ((contDiff_apply ℝ ℝ 1).mul (contDiff_const.sub (contDiff_apply ℝ ℝ 0)))

variable [T2Space S]

/-- **The composite band.** See the module's doc. -/
theorem exists_band_comp
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {rq rr : ℕ} {Iq Ir : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {Jq : (Fin 1 → ℝ) → S × ℝ → (Fin rq → ℝ) × (Fin 3 → ℝ)}
    {Jr : (Fin 1 → ℝ) → S × ℝ → (Fin rr → ℝ) × (Fin 3 → ℝ)}
    {gq gr : (Fin 1 → ℝ) × (S × ℝ) → X}
    {Aq : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gq q)}
    {Ar : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gr q)}
    (hq : IsBand φ o Iq Jq gq Aq) (hr : IsBand φ o Ir Jr gr Ar)
    (hI : comapIntervals Iq (fun _ : Fin 0 → ℝ => fun _ => 1) contDiff_const =
      comapIntervals Ir (fun _ : Fin 0 → ℝ => fun _ => 0) contDiff_const)
    (hag : BandsAgreeAt Jq gq Aq Jr gr Ar (fun _ => 1) (fun _ => 0) (Ioo (-1 / 2) (3 / 2)))
    {σq σr : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (sq : IsBandRestriction Iq Jq gq Aq flatTime σq)
    (sr : IsBandRestriction Ir Jr gr Ar flatTime σr)
    {γq γr : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))}
    (hγq : ∀ hu, γq = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σq) hu)
    (hγr : ∀ hu, γr = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σr) hu)
    {a b c : (closedCells 2 (n := 1) (oriented E)).Obj}
    (hq₀ : intervalVertex 0 ≫ γq = SSet.const a) (hq₁ : intervalVertex 1 ≫ γq = SSet.const b)
    (hr₀ : intervalVertex 0 ≫ γr = SSet.const b) (hr₁ : intervalVertex 1 ≫ γr = SSet.const c) :
    ∃ (R : ℕ) (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1)
      (J : (Fin 1 → ℝ) → S × ℝ → (Fin R → ℝ) × (Fin 3 → ℝ)) (g : (Fin 1 → ℝ) × (S × ℝ) → X)
      (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q))
      (σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌)
      (γ : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1)))
      (h₀ : intervalVertex 0 ≫ γ = SSet.const a) (h₁ : intervalVertex 1 ≫ γ = SSet.const c),
      IsBand φ o I J g A ∧ IsBandRestriction I J g A id σ ∧
      (∀ hu, γ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
        (SSet.yonedaEquiv.symm σ) hu) ∧
      (∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
        extendZeroProd R 3 (J (fun _ => 0) p) = extendZeroProd rq 3 (Jq (fun _ => 0) p)) ∧
      (∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
        extendZeroProd R 3 (J (fun _ => 1) p) = extendZeroProd rr 3 (Jr (fun _ => 1) p)) ∧
      pathHom γq hq₀ hq₁ ≫ pathHom γr hr₀ hr₁ = pathHom γ h₀ h₁ := by
  obtain ⟨R, I, J, g, A, hB, hside⟩ := exists_bandFill hφ hq hr hq hr
    (fun _ _ => ⟨rfl, fun _ => rfl⟩) hag hag (fun _ _ => ⟨rfl, fun _ => rfl⟩) rfl hI hI rfl
  have he : ∀ (i : Fin 2) (e : ℝ) (w : (Fin 1 → ℝ) → Fin 2 → ℝ),
      (∀ v, squareSide i e v 0 = w v 0 ∧ squareSide i e v 1 = w v 1) → squareSide i e = w :=
    fun i e w h => funext fun v => funext (Fin.forall_fin_two.2 (h v))
  obtain ⟨iq, aq⟩ := (hside (squareSide 1 0) (contDiff_squareSide 1 0)).2.2.1
    (he _ _ _ fun v => by simp [squareSide])
  obtain ⟨ir, ar⟩ := (hside (squareSide 0 1) (contDiff_squareSide 0 1)).2.2.2
    (he _ _ _ fun v => by simp [squareSide])
  have bq := sq.congr contDiff_flatTime (contDiff_squareSide 1 0) iq.symm hq.contMDiff_at
    hB.contMDiff_at fun v => (aq v).symm
  have br := sr.congr contDiff_flatTime (contDiff_squareSide 0 1) ir.symm hr.contMDiff_at
    hB.contMDiff_at fun v => (ar v).symm
  let diag : (Fin 1 → ℝ) → Fin 2 → ℝ := fun v _ => v 0
  have hd : ContDiff ℝ ∞ diag := contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ 0
  obtain ⟨σ, hσI, hσG, hσb⟩ := (hB.comap hd).exists_simplex
  have hc : ContDiff ℝ ∞ fun _ : Fin 1 → ℝ => fun _ : Fin 2 => (1 : ℝ) := contDiff_const
  obtain ⟨τ, hτI, hτG, hτb⟩ := (hB.comap hc).exists_simplex
  have bl : IsBandRestriction I J g A diag σ := ⟨hd, hσI, hσG⟩
  have bt : IsBandRestriction I J g A _ τ := ⟨hc, hτI, hτG⟩
  have move : ∀ {i : Fin 2} {e : ℝ} {u : (Fin 1 → ℝ) → Fin 2 → ℝ}
      {ρ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌},
      IsBandRestriction I J g A u ρ → diagonalTime ∘ squareSide i e = u →
      IsBandRestriction (comapIntervals I diagonalTime contDiff_diagonalTime)
        (fun t => J (diagonalTime t)) (fun q => g (diagonalTime q.1, q.2))
        (fun q => A (diagonalTime q.1, q.2)) (squareSide i e) ρ := by
    intro i e u ρ h hu
    subst hu
    exact ⟨contDiff_squareSide i e, h.choose_spec.1.trans (comapIntervals_comapIntervals ..).symm,
      h.choose_spec.2⟩
  have hdiag : ∀ (i : Fin 2) (e : ℝ) (w : (Fin 1 → ℝ) → Fin 2 → ℝ),
      (∀ v, diagonalTime (squareSide i e v) 0 = w v 0 ∧
        diagonalTime (squareSide i e v) 1 = w v 1) → diagonalTime ∘ squareSide i e = w :=
    fun i e w h => funext fun v => funext (Fin.forall_fin_two.2 (h v))
  have hbq := hq.isBetween_of_isBandRestriction sq
  have hbr := hr.isBetween_of_isBandRestriction sr
  obtain rfl := hγq (hasUnitFaceFamily_of_between hbq)
  obtain rfl := hγr (hasUnitFaceFamily_of_between hbr)
  have l₀ := (bl.intervalVertex_eq bq hσb hbq 0 0
    (funext (Fin.forall_fin_two.2 ⟨by simp [diag, squareSide], by simp [diag, squareSide]⟩))).trans
      hq₀
  have l₁ := (bl.intervalVertex_eq br hσb hbr 1 1
    (funext (Fin.forall_fin_two.2 ⟨by simp [diag, squareSide], by simp [diag, squareSide]⟩))).trans
      hr₁
  have t₀ := (bt.intervalVertex_eq br hτb hbr 0 1
    (funext (Fin.forall_fin_two.2 ⟨by simp [squareSide], by simp [squareSide]⟩))).trans hr₁
  have t₁ := (bt.intervalVertex_eq br hτb hbr 1 1
    (funext (Fin.forall_fin_two.2 ⟨by simp [squareSide], by simp [squareSide]⟩))).trans hr₁
  refine ⟨R, _, _, _, _, σ, _, l₀, l₁, hB.comap hd, isBandRestriction_id hσI hσG, fun _ => rfl,
    fun p hp => ?_, fun p hp => ?_, ?_⟩
  · have := (aq (fun _ => 0) p hp).1
    rwa [show squareSide 1 0 (fun _ => (0 : ℝ)) = diag fun _ => 0 from
        funext (Fin.forall_fin_two.2 ⟨by simp [diag, squareSide], by simp [diag, squareSide]⟩),
      show flatTime (fun _ => (0 : ℝ)) = fun _ => 0 from funext fun _ => by
        simp [flatTime, Real.smoothTransition.zero_of_nonpos]] at this
  · have := (ar (fun _ => 1) p hp).1
    rwa [show squareSide 0 1 (fun _ => (1 : ℝ)) = diag fun _ => 1 from
        funext (Fin.forall_fin_two.2 ⟨by simp [diag, squareSide], by simp [diag, squareSide]⟩),
      show flatTime (fun _ => (1 : ℝ)) = fun _ => 1 from funext fun _ => by
        simp [flatTime, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)]]
      at this
  · have k := pathHom_comp_pathHom_bandSquare (hB.comap contDiff_diagonalTime)
      (move bl (hdiag 0 0 _ fun v => by simp [diagonalTime, diag, squareSide]))
      (move bt (hdiag 1 1 _ fun v => by simp [diagonalTime, squareSide]))
      (move bq (hdiag 1 0 _ fun v => by simp [diagonalTime, squareSide]))
      (move br (hdiag 0 1 _ fun v => by simp [diagonalTime, squareSide]))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) l₀ l₁ t₀ t₁ hq₀ hq₁ hr₀ hr₁
    rw [k, bt.pathHom_eq_id hτb t₀ t₁, Category.comp_id]

omit [T2Space S] in
/-- The conjugation of the path of a band to its flattened middle half, for any name of the path. -/
theorem IsBand.exists_conjugate {r : ℕ} {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {J : (Fin 1 → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {g : (Fin 1 → ℝ) × (S × ℝ) → X}
    {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)} (h : IsBand φ o I J g A)
    {σ σ' δ δ' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (hσ : IsBandRestriction I J g A id σ)
    (hσ' : IsBetween σ' ∧ IsBandRestriction
      (narrowIntervals I (fun _ => 1 / 4) (fun _ => 3 / 4) contDiff_const contDiff_const
        fun _ => by norm_num)
      (fun t z => J t (z.1, (1 - z.2) * (1 / 4) + z.2 * (3 / 4)))
      (fun z => g (z.1, (z.2.1, (1 - z.2.2) * (1 / 4) + z.2.2 * (3 / 4))))
      (fun z => (A (z.1, (z.2.1, (1 - z.2.2) * (1 / 4) + z.2.2 * (3 / 4)))).comp
        (scaleLine (3 / 4 - 1 / 4))) flatTime σ')
    (hb : IsBetween δ) (hb' : IsBetween δ')
    (hδ : IsBandRestriction
      (narrowIntervals (comapIntervals I (fun _ : Fin 1 → ℝ => fun _ => 0) contDiff_const)
        (fun v => shrinkStart (v 0)) (fun v => shrinkEnd (v 0)) contDiff_shrinkStart
        contDiff_shrinkEnd fun _ => shrinkStart_lt_shrinkEnd _)
      (fun t z => J (fun _ => 0) (z.1, (1 - z.2) * shrinkStart (t 0) + z.2 * shrinkEnd (t 0)))
      (fun z => g (fun _ => 0,
        (z.2.1, (1 - z.2.2) * shrinkStart (z.1 0) + z.2.2 * shrinkEnd (z.1 0))))
      (fun z => (A (fun _ => 0,
        (z.2.1, (1 - z.2.2) * shrinkStart (z.1 0) + z.2.2 * shrinkEnd (z.1 0)))).comp
          (scaleLine (shrinkEnd (z.1 0) - shrinkStart (z.1 0)))) id δ)
    (hδ' : IsBandRestriction
      (narrowIntervals (comapIntervals I (fun _ : Fin 1 → ℝ => fun _ => 1) contDiff_const)
        (fun v => shrinkStart (v 0)) (fun v => shrinkEnd (v 0)) contDiff_shrinkStart
        contDiff_shrinkEnd fun _ => shrinkStart_lt_shrinkEnd _)
      (fun t z => J (fun _ => 1) (z.1, (1 - z.2) * shrinkStart (t 0) + z.2 * shrinkEnd (t 0)))
      (fun z => g (fun _ => 1,
        (z.2.1, (1 - z.2.2) * shrinkStart (z.1 0) + z.2.2 * shrinkEnd (z.1 0))))
      (fun z => (A (fun _ => 1,
        (z.2.1, (1 - z.2.2) * shrinkStart (z.1 0) + z.2.2 * shrinkEnd (z.1 0)))).comp
          (scaleLine (shrinkEnd (z.1 0) - shrinkStart (z.1 0)))) id δ')
    {γ : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))}
    (hγ : ∀ hu, γ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σ) hu)
    {a b : (closedCells 2 (n := 1) (oriented E)).Obj}
    (k : intervalVertex 0 ≫ γ = SSet.const a) (k' : intervalVertex 1 ≫ γ = SSet.const b) :
    ∃ (x y : (closedCells 2 (n := 1) (oriented E)).Obj)
      (u₀ : intervalVertex 0 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb) = SSet.const a)
      (u₁ : intervalVertex 1 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb) = SSet.const x)
      (v₀ : intervalVertex 0 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb') = SSet.const b)
      (v₁ : intervalVertex 1 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb') = SSet.const y)
      (m₀ : intervalVertex 0 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hσ'.1) = SSet.const x)
      (m₁ : intervalVertex 1 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hσ'.1) = SSet.const y),
      pathHom _ u₀ u₁ ≫ pathHom _ m₀ m₁ = pathHom γ k k' ≫ pathHom _ v₀ v₁ := by
  obtain rfl := hγ (hasUnitFaceFamily_of_between (h.isBetween_of_isBandRestriction hσ))
  refine h.exists_flattened hσ hσ'.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (h.isBetween_of_isBandRestriction hσ) hσ'.1 hb hb' k k'
  · rw [show (((0 : Fin 2) : ℕ) : ℝ) = 0 from Nat.cast_zero]
    exact hδ
  · rw [show (((1 : Fin 2) : ℕ) : ℝ) = 1 from Nat.cast_one]
    exact hδ'

/-- Two bands in a row give the morphism of a band with their ends. -/
theorem pathHom_comp_band_eq
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {rq rr rl : ℕ} {Iq Ir Il : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {Jq : (Fin 1 → ℝ) → S × ℝ → (Fin rq → ℝ) × (Fin 3 → ℝ)}
    {Jr : (Fin 1 → ℝ) → S × ℝ → (Fin rr → ℝ) × (Fin 3 → ℝ)}
    {Jl : (Fin 1 → ℝ) → S × ℝ → (Fin rl → ℝ) × (Fin 3 → ℝ)}
    {gq gr gl : (Fin 1 → ℝ) × (S × ℝ) → X}
    {Aq : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gq q)}
    {Ar : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gr q)}
    {Al : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gl q)}
    (hq : IsBand φ o Iq Jq gq Aq) (hr : IsBand φ o Ir Jr gr Ar) (hl : IsBand φ o Il Jl gl Al)
    {σq σr σl : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (sq : IsBandRestriction Iq Jq gq Aq id σq) (sr : IsBandRestriction Ir Jr gr Ar id σr)
    (sl : IsBandRestriction Il Jl gl Al id σl)
    {γq γr γl : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))}
    (hγq : ∀ hu, γq = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σq) hu)
    (hγr : ∀ hu, γr = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σr) hu)
    (hγl : ∀ hu, γl = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σl) hu)
    {a b c : (closedCells 2 (n := 1) (oriented E)).Obj}
    (kq : intervalVertex 0 ≫ γq = SSet.const a) (kq' : intervalVertex 1 ≫ γq = SSet.const b)
    (kr : intervalVertex 0 ≫ γr = SSet.const b) (kr' : intervalVertex 1 ≫ γr = SSet.const c)
    (kl : intervalVertex 0 ≫ γl = SSet.const a) (kl' : intervalVertex 1 ≫ γl = SSet.const c)
    (p₀ : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd rl 3 (Jl (fun _ => 0) p) = extendZeroProd rq 3 (Jq (fun _ => 0) p))
    (p₁ : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd rq 3 (Jq (fun _ => 1) p) = extendZeroProd rr 3 (Jr (fun _ => 0) p))
    (p₂ : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd rr 3 (Jr (fun _ => 1) p) = extendZeroProd rl 3 (Jl (fun _ => 1) p)) :
    pathHom γq kq kq' ≫ pathHom γr kr kr' = pathHom γl kl kl' := by
  have hc : ContDiff ℝ ∞ fun _ : Fin 1 → ℝ => fun _ : Fin 1 => (1 : ℝ) := contDiff_const
  obtain ⟨τ, hτI, hτG, hτb⟩ := (hl.comap hc).exists_simplex
  have st : IsBandRestriction Il Jl gl Al _ τ := ⟨hc, hτI, hτG⟩
  have hbl := hl.isBetween_of_isBandRestriction sl
  have t₀ := (st.intervalVertex_eq sl hτb hbl 0 1 (funext fun _ => by simp)).trans
    ((congrArg (intervalVertex 1 ≫ ·) (hγl _).symm).trans kl')
  have t₁ := (st.intervalVertex_eq sl hτb hbl 1 1 (funext fun _ => by simp)).trans
    ((congrArg (intervalVertex 1 ≫ ·) (hγl _).symm).trans kl')
  exact (pathHom_comp_pathHom_band hφ hl (hl.comap hc) hq hr sl (isBandRestriction_id hτI hτG)
    sq sr hγl (fun _ => rfl) hγq hγr kl kl' t₀ t₁ kq kq' kr kr' p₀ (fun _ _ => rfl) p₁ p₂).trans
      ((congrArg (pathHom γl kl kl' ≫ ·) (st.pathHom_eq_id hτb t₀ t₁)).trans (Category.comp_id _))

/-- Four flattened bands in a row that agree where they meet give the morphism of a band with
their ends. -/
theorem pathHom_comp_four_flatBands
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {r₁ r₂ r₃ r₄ rl : ℕ} {I₁ I₂ I₃ I₄ Il : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {J₁ : (Fin 1 → ℝ) → S × ℝ → (Fin r₁ → ℝ) × (Fin 3 → ℝ)}
    {J₂ : (Fin 1 → ℝ) → S × ℝ → (Fin r₂ → ℝ) × (Fin 3 → ℝ)}
    {J₃ : (Fin 1 → ℝ) → S × ℝ → (Fin r₃ → ℝ) × (Fin 3 → ℝ)}
    {J₄ : (Fin 1 → ℝ) → S × ℝ → (Fin r₄ → ℝ) × (Fin 3 → ℝ)}
    {Jl : (Fin 1 → ℝ) → S × ℝ → (Fin rl → ℝ) × (Fin 3 → ℝ)}
    {g₁ g₂ g₃ g₄ gl : (Fin 1 → ℝ) × (S × ℝ) → X}
    {A₁ : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g₁ q)}
    {A₂ : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g₂ q)}
    {A₃ : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g₃ q)}
    {A₄ : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g₄ q)}
    {Al : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gl q)}
    (h₁ : IsBand φ o I₁ J₁ g₁ A₁) (h₂ : IsBand φ o I₂ J₂ g₂ A₂) (h₃ : IsBand φ o I₃ J₃ g₃ A₃)
    (h₄ : IsBand φ o I₄ J₄ g₄ A₄) (hl : IsBand φ o Il Jl gl Al)
    (hI₁₂ : comapIntervals I₁ (fun _ : Fin 0 → ℝ => fun _ => 1) contDiff_const =
      comapIntervals I₂ (fun _ : Fin 0 → ℝ => fun _ => 0) contDiff_const)
    (ha₁₂ : BandsAgreeAt J₁ g₁ A₁ J₂ g₂ A₂ (fun _ => 1) (fun _ => 0)
      (Ioo (-1 / 2) (3 / 2)))
    (ha₂₃ : BandsAgreeAt J₂ g₂ A₂ J₃ g₃ A₃ (fun _ => 1) (fun _ => 0)
      (Ioo (-1 / 2) (3 / 2)))
    (hI₃₄ : comapIntervals I₃ (fun _ : Fin 0 → ℝ => fun _ => 1) contDiff_const =
      comapIntervals I₄ (fun _ : Fin 0 → ℝ => fun _ => 0) contDiff_const)
    (ha₃₄ : BandsAgreeAt J₃ g₃ A₃ J₄ g₄ A₄ (fun _ => 1) (fun _ => 0)
      (Ioo (-1 / 2) (3 / 2)))
    {σ₁ σ₂ σ₃ σ₄ σl : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (s₁ : IsBandRestriction I₁ J₁ g₁ A₁ flatTime σ₁)
    (s₂ : IsBandRestriction I₂ J₂ g₂ A₂ flatTime σ₂)
    (s₃ : IsBandRestriction I₃ J₃ g₃ A₃ flatTime σ₃)
    (s₄ : IsBandRestriction I₄ J₄ g₄ A₄ flatTime σ₄)
    (sl : IsBandRestriction Il Jl gl Al flatTime σl)
    {γ₁ γ₂ γ₃ γ₄ γl : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))}
    (hγ₁ : ∀ hu, γ₁ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σ₁) hu)
    (hγ₂ : ∀ hu, γ₂ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σ₂) hu)
    (hγ₃ : ∀ hu, γ₃ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σ₃) hu)
    (hγ₄ : ∀ hu, γ₄ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σ₄) hu)
    (hγl : ∀ hu, γl = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σl) hu)
    {a b c d f : (closedCells 2 (n := 1) (oriented E)).Obj}
    (k₁ : intervalVertex 0 ≫ γ₁ = SSet.const a)
    (k₁' : intervalVertex 1 ≫ γ₁ = SSet.const b)
    (k₂ : intervalVertex 0 ≫ γ₂ = SSet.const b)
    (k₂' : intervalVertex 1 ≫ γ₂ = SSet.const c)
    (k₃ : intervalVertex 0 ≫ γ₃ = SSet.const c)
    (k₃' : intervalVertex 1 ≫ γ₃ = SSet.const d)
    (k₄ : intervalVertex 0 ≫ γ₄ = SSet.const d)
    (k₄' : intervalVertex 1 ≫ γ₄ = SSet.const f)
    (kl : intervalVertex 0 ≫ γl = SSet.const a)
    (kl' : intervalVertex 1 ≫ γl = SSet.const f)
    (p₀ : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd r₁ 3 (J₁ (fun _ => 0) p) = extendZeroProd rl 3 (Jl (fun _ => 0) p))
    (p₄ : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd r₄ 3 (J₄ (fun _ => 1) p) = extendZeroProd rl 3 (Jl (fun _ => 1) p)) :
    pathHom γ₁ k₁ k₁' ≫ pathHom γ₂ k₂ k₂' ≫ pathHom γ₃ k₃ k₃' ≫ pathHom γ₄ k₄ k₄' =
      pathHom γl kl kl' := by
  obtain ⟨Ra, Ia, Ja, ga, Aa, σa, γa, ka, ka', hba, sa, hγa, pa, pa', ea⟩ :=
    exists_band_comp hφ h₁ h₂ hI₁₂ ha₁₂ s₁ s₂ hγ₁ hγ₂ k₁ k₁' k₂ k₂'
  obtain ⟨Rb, Ib, Jb, gb, Ab, σb, γb, kb, kb', hbb, sb, hγb, pb, pb', eb⟩ :=
    exists_band_comp hφ h₃ h₄ hI₃₄ ha₃₄ s₃ s₄ hγ₃ hγ₄ k₃ k₃' k₄ k₄'
  have f₀ : flatTime (fun _ => (0 : ℝ)) = fun _ => 0 := funext fun _ => by
    simp [flatTime, Real.smoothTransition.zero_of_nonpos]
  have f₁ : flatTime (fun _ => (1 : ℝ)) = fun _ => 1 := funext fun _ => by
    simp [flatTime, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)]
  refine (Category.assoc _ _ _).symm.trans ((congrArg₂ CategoryStruct.comp ea eb).trans ?_)
  exact pathHom_comp_band_eq hφ hba hbb (hl.comap contDiff_flatTime) sa sb
    (isBandRestriction_id sl.choose_spec.1 sl.choose_spec.2) hγa hγb hγl ka ka' kb kb' kl kl'
    (fun p hp => by rw [f₀]; exact ((pa p hp).trans (p₀ p hp)).symm)
    (fun p hp => (pa' p hp).trans ((ha₂₃ p ⟨by linarith [hp.1], by linarith [hp.2]⟩).1.trans
      (pb p hp).symm))
    fun p hp => by rw [f₁]; exact (pb' p hp).trans (p₄ p hp)

/-- **Four bands in a row.** Bands that meet, with equal points over the open unit interval, compose
to the morphism of every band with their ends. -/
theorem pathHom_comp_four_band
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {r₁ r₂ r₃ r₄ rl : ℕ} {I₁ I₂ I₃ I₄ Il : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {J₁ : (Fin 1 → ℝ) → S × ℝ → (Fin r₁ → ℝ) × (Fin 3 → ℝ)}
    {J₂ : (Fin 1 → ℝ) → S × ℝ → (Fin r₂ → ℝ) × (Fin 3 → ℝ)}
    {J₃ : (Fin 1 → ℝ) → S × ℝ → (Fin r₃ → ℝ) × (Fin 3 → ℝ)}
    {J₄ : (Fin 1 → ℝ) → S × ℝ → (Fin r₄ → ℝ) × (Fin 3 → ℝ)}
    {Jl : (Fin 1 → ℝ) → S × ℝ → (Fin rl → ℝ) × (Fin 3 → ℝ)}
    {g₁ g₂ g₃ g₄ gl : (Fin 1 → ℝ) × (S × ℝ) → X}
    {A₁ : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g₁ q)}
    {A₂ : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g₂ q)}
    {A₃ : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g₃ q)}
    {A₄ : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g₄ q)}
    {Al : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gl q)}
    (h₁ : IsBand φ o I₁ J₁ g₁ A₁) (h₂ : IsBand φ o I₂ J₂ g₂ A₂) (h₃ : IsBand φ o I₃ J₃ g₃ A₃)
    (h₄ : IsBand φ o I₄ J₄ g₄ A₄) (hl : IsBand φ o Il Jl gl Al)
    {σ₁ σ₂ σ₃ σ₄ σl : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (s₁ : IsBandRestriction I₁ J₁ g₁ A₁ id σ₁)
    (s₂ : IsBandRestriction I₂ J₂ g₂ A₂ id σ₂)
    (s₃ : IsBandRestriction I₃ J₃ g₃ A₃ id σ₃)
    (s₄ : IsBandRestriction I₄ J₄ g₄ A₄ id σ₄)
    (sl : IsBandRestriction Il Jl gl Al id σl)
    {γ₁ γ₂ γ₃ γ₄ γl : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))}
    (hγ₁ : ∀ hu, γ₁ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σ₁) hu)
    (hγ₂ : ∀ hu, γ₂ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σ₂) hu)
    (hγ₃ : ∀ hu, γ₃ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σ₃) hu)
    (hγ₄ : ∀ hu, γ₄ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σ₄) hu)
    (hγl : ∀ hu, γl = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σl) hu)
    {a b c d f : (closedCells 2 (n := 1) (oriented E)).Obj}
    (k₁ : intervalVertex 0 ≫ γ₁ = SSet.const a)
    (k₁' : intervalVertex 1 ≫ γ₁ = SSet.const b)
    (k₂ : intervalVertex 0 ≫ γ₂ = SSet.const b)
    (k₂' : intervalVertex 1 ≫ γ₂ = SSet.const c)
    (k₃ : intervalVertex 0 ≫ γ₃ = SSet.const c)
    (k₃' : intervalVertex 1 ≫ γ₃ = SSet.const d)
    (k₄ : intervalVertex 0 ≫ γ₄ = SSet.const d)
    (k₄' : intervalVertex 1 ≫ γ₄ = SSet.const f)
    (kl : intervalVertex 0 ≫ γl = SSet.const a)
    (kl' : intervalVertex 1 ≫ γl = SSet.const f)
    (p₀ : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd r₁ 3 (J₁ (fun _ => 0) p) = extendZeroProd rl 3 (Jl (fun _ => 0) p))
    (p₁ : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd r₁ 3 (J₁ (fun _ => 1) p) = extendZeroProd r₂ 3 (J₂ (fun _ => 0) p))
    (p₂ : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd r₂ 3 (J₂ (fun _ => 1) p) = extendZeroProd r₃ 3 (J₃ (fun _ => 0) p))
    (p₃ : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd r₃ 3 (J₃ (fun _ => 1) p) = extendZeroProd r₄ 3 (J₄ (fun _ => 0) p))
    (p₄ : ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd r₄ 3 (J₄ (fun _ => 1) p) = extendZeroProd rl 3 (Jl (fun _ => 1) p)) :
    pathHom γ₁ k₁ k₁' ≫ pathHom γ₂ k₂ k₂' ≫ pathHom γ₃ k₃ k₃' ≫ pathHom γ₄ k₄ k₄' =
      pathHom γl kl kl' := by
  have ka := h₁.agreeAt_of_vertex_eq hl s₁ sl hγ₁ hγl 0 0 k₁ kl (by norm_num) (by norm_num) p₀
  have kb := h₁.agreeAt_of_vertex_eq h₂ s₁ s₂ hγ₁ hγ₂ 1 0 k₁' k₂ (by norm_num) (by norm_num) p₁
  have kc := h₂.agreeAt_of_vertex_eq h₃ s₂ s₃ hγ₂ hγ₃ 1 0 k₂' k₃ (by norm_num) (by norm_num) p₂
  have kd := h₃.agreeAt_of_vertex_eq h₄ s₃ s₄ hγ₃ hγ₄ 1 0 k₃' k₄ (by norm_num) (by norm_num) p₃
  have kf := h₄.agreeAt_of_vertex_eq hl s₄ sl hγ₄ hγl 1 1 k₄' kl' (by norm_num) (by norm_num) p₄
  have m₁ := h₁.exists_middle.choose_spec
  have m₂ := h₂.exists_middle.choose_spec
  have m₃ := h₃.exists_middle.choose_spec
  have m₄ := h₄.exists_middle.choose_spec
  have ml := hl.exists_middle.choose_spec
  have da := (h₁.exists_shrink 0).choose_spec
  have db := (h₁.exists_shrink 1).choose_spec
  have dc := (h₂.exists_shrink 1).choose_spec
  have dd := (h₃.exists_shrink 1).choose_spec
  have df := (h₄.exists_shrink 1).choose_spec
  refine pathHom_comp_four_of_conjugate k₁ k₁' k₂ k₂' k₃ k₃' k₄ k₄' kl kl'
    (h₁.exists_conjugate s₁ m₁ da.1 db.1 da.2 db.2 hγ₁ k₁ k₁')
    (h₂.exists_conjugate s₂ m₂ db.1 dc.1 (h₁.restriction_shrink h₂ kb db.2) dc.2 hγ₂ k₂ k₂')
    (h₃.exists_conjugate s₃ m₃ dc.1 dd.1 (h₂.restriction_shrink h₃ kc dc.2) dd.2 hγ₃ k₃ k₃')
    (h₄.exists_conjugate s₄ m₄ dd.1 df.1 (h₃.restriction_shrink h₄ kd dd.2) df.2 hγ₄ k₄ k₄')
    (hl.exists_conjugate sl ml da.1 df.1 (h₁.restriction_shrink hl ka da.2)
      (h₄.restriction_shrink hl kf df.2) hγl kl kl')
    fun a' b' c' d' f' l₀ l₁ n₀ n₁ o₀ o₁ q₀ q₁ u₀ u₁ => pathHom_comp_four_flatBands hφ
      (h₁.narrow contDiff_const contDiff_const fun _ => by norm_num)
      (h₂.narrow contDiff_const contDiff_const fun _ => by norm_num)
      (h₃.narrow contDiff_const contDiff_const fun _ => by norm_num)
      (h₄.narrow contDiff_const contDiff_const fun _ => by norm_num)
      (hl.narrow contDiff_const contDiff_const fun _ => by norm_num)
      (h₁.agreeAt_quarter kb).1 (h₁.agreeAt_quarter kb).2
      (h₂.agreeAt_quarter kc).2 (h₃.agreeAt_quarter kd).1 (h₃.agreeAt_quarter kd).2
      m₁.2 m₂.2 m₃.2 m₄.2 ml.2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) l₀ l₁ n₀ n₁ o₀ o₁ q₀ q₁ u₀ u₁
      (fun p hp => ((h₁.agreeAt_quarter ka).2 p ⟨by linarith [hp.1], by linarith [hp.2]⟩).1)
      fun p hp => ((h₄.agreeAt_quarter kf).2 p ⟨by linarith [hp.1], by linarith [hp.2]⟩).1

end FusionFieldTheory
