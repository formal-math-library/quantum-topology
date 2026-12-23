/-
The theorems on Υ from its agreement with the levels of classes of grid diagrams.
-/
import Canon.Analysis.PiecewiseLinearInterval
import Canon.KnotFloer.Upsilon.Proofs.LevelClass
import Canon.Lemmas.GridConcordance.Slice.ConcordanceSum
import Canon.Lemmas.Knot.ConcordanceGroup.Basic

/-!
# The theorems on Υ, from the agreement with grid diagrams

The agreement says of a predicate `P` on functions of knots, such as `KnotFloer.IsUpsilon`, that
every knot has such a function `Υ`, piecewise linear and zero at zero, and that for `0 < t` the
number `-Υ(t) / 2` is the least weight at which a grid diagram of the knot has the class of the
generator.  It gives uniqueness, concordance invariance and the bound by the
four-ball genus from the theorems on these weights.  The homomorphism needs besides that the
weights of a connected sum are at most the sums, and those of the reversed mirror at most the
negatives.

## Main results

* `KnotFloer.existsUnique_isUpsilon_of_agreement`, `KnotFloer.isUpsilon_eq_of_concordant`,
  `KnotFloer.abs_isUpsilon_le_of_agreement`: from the agreement.
* `KnotFloer.isUpsilon_connectedSum_of_agreement`, `KnotFloer.isUpsilon_sphereMirror_reverse`,
  `KnotFloer.isUpsilon_homomorphism_of_agreement`: with the two inequalities.
-/

open scoped Manifold
open Metric

namespace KnotFloer

variable {P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 →
    (Set.Icc (0 : ℝ) 2 → ℝ) → Prop}
  (h : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {n : ℕ}
  (G : Grid.Diagram n) (μ : Fin n), G.Presents K →
    (∃ f, P K f) ∧ ∀ f, P K f →
      f ∈ piecewiseLinearFunctions 0 2 ∧ f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0 ∧
        ∀ t : Set.Icc (0 : ℝ) 2, 0 < (t : ℝ) →
          IsLeast {s | G.HasLevelClass μ t s} (-(f t) / 2))
  {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Every knot has a grid diagram with a column to mark. -/
private theorem exists_presents_column
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (n : ℕ) (G : Grid.Diagram n) (_ : Fin n), G.Presents K := by
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  exact ⟨_, G, 0, hG⟩

include h

/-- Every knot has exactly one `Υ`. -/
theorem existsUnique_isUpsilon_of_agreement : ∃! f, P K f := by
  obtain ⟨n, G, μ, hG⟩ := exists_presents_column K
  obtain ⟨f, hf⟩ := (h K G μ hG).1
  refine ⟨f, hf, fun g hg => funext fun t => ?_⟩
  obtain ⟨-, hf0, hfl⟩ := (h K G μ hG).2 f hf
  obtain ⟨-, hg0, hgl⟩ := (h K G μ hG).2 g hg
  rcases t.2.1.eq_or_lt with ht | ht
  · rw [show t = ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ from Subtype.ext ht.symm, hf0, hg0]
  · linarith [(hgl t ht).unique (hfl t ht)]

/-- Its properties: piecewise linearity and the value at zero. -/
theorem isUpsilon_mem_piecewiseLinearFunctions_of_agreement {f : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : P K f) :
    f ∈ piecewiseLinearFunctions 0 2 ∧ f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0 := by
  obtain ⟨n, G, μ, hG⟩ := exists_presents_column K
  exact ⟨((h K G μ hG).2 f hf).1, ((h K G μ hG).2 f hf).2.1⟩

/-- Concordant knots have the same `Υ`. -/
theorem isUpsilon_eq_of_concordant (hc : Knot.Concordant K K') {f f' : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : P K f) (hf' : P K' f') : f = f' := by
  obtain ⟨n, G, μ, hG⟩ := exists_presents_column K
  obtain ⟨n', G', μ', hG'⟩ := exists_presents_column K'
  obtain ⟨-, hf0, hfl⟩ := (h K G μ hG).2 f hf
  obtain ⟨-, hf0', hfl'⟩ := (h K' G' μ' hG').2 f' hf'
  funext t
  rcases t.2.1.eq_or_lt with ht | ht
  · rw [show t = ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ from Subtype.ext ht.symm, hf0, hf0']
  · have hset : {s | G.HasLevelClass μ t s} = {s | G'.HasLevelClass μ' t s} :=
      Set.ext fun s => Grid.hasLevelClass_iff_of_concordant ht t.2.2 hc hG hG' μ μ' s
    linarith [(hset ▸ hfl t ht).unique (hfl' t ht)]

/-- `|Υ(t)| ≤ t g₄`. -/
theorem abs_isUpsilon_le_of_agreement {f : Set.Icc (0 : ℝ) 2 → ℝ} (hf : P K f)
    (t : Set.Icc (0 : ℝ) 2) : |f t| ≤ (t : ℝ) * (Knot.fourBallGenus K : ℝ) := by
  obtain ⟨n, G, μ, hG⟩ := exists_presents_column K
  obtain ⟨-, hf0, hfl⟩ := (h K G μ hG).2 f hf
  rcases t.2.1.eq_or_lt with ht | ht
  · rw [show t = ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ from Subtype.ext ht.symm, hf0]
    simp
  · have h1 := (hfl t ht).2 (Grid.hasLevelClass_fourBallGenus ht t.2.2 hG μ)
    have h2 := Grid.neg_fourBallGenus_le_of_hasLevelClass ht t.2.2 hG (hfl t ht).1
    rw [abs_le]
    constructor <;> linarith

variable
  (hsum : ∀ {K₁ K₂ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
    Knot.IsSphereConnectedSum K₁ K₂ L → ∀ {n₁ n₂ n : ℕ} {G₁ : Grid.Diagram n₁}
    {G₂ : Grid.Diagram n₂} {G : Grid.Diagram n}, G₁.Presents K₁ → G₂.Presents K₂ → G.Presents L →
    ∀ (μ₁ : Fin n₁) (μ₂ : Fin n₂) (μ : Fin n) {t s₁ s₂ : ℝ}, 0 < t → t ≤ 2 →
    G₁.HasLevelClass μ₁ t s₁ → G₂.HasLevelClass μ₂ t s₂ → G.HasLevelClass μ t (s₁ + s₂))
  (hmirror : ∀ {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n n' : ℕ}
    {G : Grid.Diagram n} {G' : Grid.Diagram n'}, G.Presents K →
    G'.Presents K.sphereMirror.reverse → ∀ (μ : Fin n) (μ' : Fin n') {t s : ℝ}, 0 < t → t ≤ 2 →
    IsLeast {s | G.HasLevelClass μ t s} s → G'.HasLevelClass μ' t (-s))

include hsum hmirror

/-- `Υ` of a connected sum is the sum. -/
theorem isUpsilon_connectedSum_of_agreement
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : Knot.IsSphereConnectedSum K K' L) {f f' g : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : P K f) (hf' : P K' f') (hg : P L g) : g = f + f' := by
  obtain ⟨C, _, c, hc⟩ := Knot.exists_isConcordanceGroup
  -- `K` is concordant to a connected sum of `L` and the reversed mirror of `K'`
  obtain ⟨J, hJ, hcJ⟩ := hc.exists_map_eq_add L K'.sphereMirror.reverse
  have hKJ : Knot.Concordant K J := (hc.eq_iff_concordant _ _).1 (by
    rw [hcJ, GridConcordance.map_sphereMirror_reverse hc, hc.map_connectedSum _ _ _ hL]
    abel)
  obtain ⟨n, G, μ, hG⟩ := exists_presents_column K
  obtain ⟨n', G', μ', hG'⟩ := exists_presents_column K'
  obtain ⟨m, H, ν, hH⟩ := exists_presents_column L
  obtain ⟨m', H', ν', hH'⟩ := exists_presents_column K'.sphereMirror.reverse
  obtain ⟨k, I, κ, hI⟩ := exists_presents_column J
  obtain ⟨-, hf0, hfl⟩ := (h K G μ hG).2 f hf
  obtain ⟨-, hf0', hfl'⟩ := (h K' G' μ' hG').2 f' hf'
  obtain ⟨-, hg0, hgl⟩ := (h L H ν hH).2 g hg
  funext t
  rw [Pi.add_apply]
  rcases t.2.1.eq_or_lt with ht | ht
  · rw [show t = ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ from Subtype.ext ht.symm, hf0, hf0', hg0,
      add_zero]
  · have h1 := (hgl t ht).2 (hsum hL hG hG' hH μ μ' ν ht t.2.2 (hfl t ht).1 (hfl' t ht).1)
    have h2 := hmirror hG' hH' μ' ν' ht t.2.2 (hfl' t ht)
    have h3 := (hfl t ht).2 ((Grid.hasLevelClass_iff_of_concordant ht t.2.2 hKJ hG hI μ κ _).2
      (hsum hJ hH hH' hI ν ν' κ ht t.2.2 (hgl t ht).1 h2))
    linarith

/-- `Υ` of the reversed mirror is the negative. -/
theorem isUpsilon_sphereMirror_reverse {f g : Set.Icc (0 : ℝ) 2 → ℝ} (hf : P K f)
    (hg : P K.sphereMirror.reverse g) : g = -f := by
  obtain ⟨C, _, c, hc⟩ := Knot.exists_isConcordanceGroup
  obtain ⟨J, hJ, hcJ⟩ := hc.exists_map_eq_add K K.sphereMirror.reverse
  obtain ⟨U, hU, hcU⟩ := hc.exists_map_eq_add J J
  rw [GridConcordance.map_sphereMirror_reverse hc, add_neg_cancel] at hcJ
  rw [hcJ, add_zero, ← hcJ] at hcU
  obtain ⟨e, he, -⟩ := existsUnique_isUpsilon_of_agreement h (K := J)
  obtain ⟨e', he', -⟩ := existsUnique_isUpsilon_of_agreement h (K := U)
  have h1 := isUpsilon_connectedSum_of_agreement h hsum hmirror hJ hf hg he
  have h2 := isUpsilon_connectedSum_of_agreement h hsum hmirror hU he he he'
  rw [isUpsilon_eq_of_concordant h ((hc.eq_iff_concordant _ _).1 hcU) he' he, left_eq_add] at h2
  rw [h2] at h1
  exact eq_neg_of_add_eq_zero_right h1.symm

/-- **`Υ` is a concordance homomorphism**, given the agreement and the two inequalities. -/
theorem isUpsilon_homomorphism_of_agreement :
    (∀ K, ∃! f, P K f) ∧
      (∀ K f, P K f →
        f ∈ piecewiseLinearFunctions 0 2 ∧ f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0) ∧
      (∀ K K' f f', Knot.Concordant K K' → P K f → P K' f' → f = f') ∧
      (∀ K K' L f f' g, Knot.IsSphereConnectedSum K K' L →
        P K f → P K' f' → P L g → g = f + f') ∧
      (∀ K f g, P K f → P K.sphereMirror.reverse g → g = -f) ∧
      (∃ (G : Type) (_ : AddCommGroup G)
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c) ∧
      ∀ (G : Type) [AddCommGroup G]
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c →
        ∃ Φ : G →+ piecewiseLinearFunctions 0 2,
          ∀ K, P K (Φ (c K) : Set.Icc (0 : ℝ) 2 → ℝ) := by
  refine ⟨fun K => existsUnique_isUpsilon_of_agreement h,
    fun K f hf => isUpsilon_mem_piecewiseLinearFunctions_of_agreement h hf,
    fun K K' f f' hK hf hf' => isUpsilon_eq_of_concordant h hK hf hf',
    fun K K' L f f' g hL hf hf' hg =>
      isUpsilon_connectedSum_of_agreement h hsum hmirror hL hf hf' hg,
    fun K f g hf hg => isUpsilon_sphereMirror_reverse h hsum hmirror hf hg,
    Knot.exists_isConcordanceGroup, fun G _ c hc => ?_⟩
  have hex := fun K => (existsUnique_isUpsilon_of_agreement h (K := K)).exists
  choose Y hY using hex
  obtain ⟨Φ, hΦ, -⟩ := hc.existsUnique_addMonoidHom
    (fun K => (⟨Y K, (isUpsilon_mem_piecewiseLinearFunctions_of_agreement h (hY K)).1⟩ :
      piecewiseLinearFunctions 0 2))
    (fun K K' hK => Subtype.ext (isUpsilon_eq_of_concordant h hK (hY K) (hY K')))
    fun K₁ K₂ L hL => Subtype.ext
      (isUpsilon_connectedSum_of_agreement h hsum hmirror hL (hY K₁) (hY K₂) (hY L))
  exact ⟨Φ, fun K => by rw [hΦ K]; exact hY K⟩

end KnotFloer
