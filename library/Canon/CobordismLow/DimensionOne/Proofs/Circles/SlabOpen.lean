import Canon.CobordismLow.DimensionOne.Proofs.Circles.InsertBordism
import Canon.CobordismLow.DimensionOne.Proofs.Circles.Regular

/-!
# Insertion of cuts separates the compact pieces

With the cuts of a valid cut set made intervals, no compact piece lies in a single slab: such a
piece would take times on both sides of one of these intervals.

## Main definitions

* `CobordismLow.DimensionOne.IsSlabOpen`: families without compact pieces in single slabs.
-/


open CategoryTheory Set Canon Canon.Bordism

namespace CobordismLow.DimensionOne

/-- The inserted intervals separate the compact pieces: the restriction of a family with a valid
cut set inserted to one slab, or to one interval, has no compact piece. -/
theorem hasNoCompactPiece_insertBordism_reindex {m m' : ℕ} {k k' : Fin 1 → ℕ}
    {a b : SimplexCategory} {S : CutSet} (σ : BordismFamily 1 m k b.len) (h : IsValid S σ)
    (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (insertCount (σ.intervals 0) S.cuts + 1))
    (hg : (g 0 (Fin.last (k' 0)) : ℕ) ≤ g 0 0 + 1) (f : a ⟶ b) :
    HasNoCompactPiece ((insertBordism σ h).reindex φ g f) := by
  intro s U hU hc
  by_contra hne
  obtain ⟨V, hV, hVU⟩ := exists_isOpen_inter_memberAt_reindex (insertBordism σ h) φ g f s hU
  set t := TopologicalSimplex.map f s
  set M := V ∩ memberAt σ t
  have hM : M = U ∩ memberAt ((insertBordism σ h).reindex φ g f) s := hVU
  have hMne : M.Nonempty := by rw [hM]; exact nonempty_iff_ne_empty.2 hne
  have hMc : IsCompact M := by rw [hM]; exact hc
  have hbox : ∀ e ∈ M, (insertedFamily h.isApart).lo (g 0 0) t < e.2 0 ∧
      e.2 0 < (insertedFamily h.isApart).hi (g 0 (Fin.last (k' 0))) t := fun e he ↦ by
    rw [hM] at he
    obtain ⟨β, hbox, -⟩ := mem_iUnion.1 he.2
    exact hbox 0
  obtain ⟨J, hJ, e, he, het⟩ := h.meets t V hV hMc hMne
  obtain ⟨e₁, he₁, hmax⟩ := hMc.exists_isMaxOn hMne continuous_time.continuousOn
  obtain ⟨e₂, he₂, hmin⟩ := hMc.exists_isMinOn hMne continuous_time.continuousOn
  have hup : J.2 < e₁.2 0 := lt_of_not_ge fun hle ↦ by
    exact (mem_criticalPoints_of_isMinMax σ hV he₁ (Or.inl fun x hx ↦ hmax hx)).2
      (h.regular J hJ t _ ⟨het.1.trans (hmax he), hle⟩ e₁ he₁.2 rfl)
  have hdown : e₂.2 0 < J.1 := lt_of_not_ge fun hle ↦ by
    exact (mem_criticalPoints_of_isMinMax σ hV he₂ (Or.inr fun x hx ↦ hmin hx)).2
      (h.regular J hJ t _ ⟨hle, (hmin he).trans het.2⟩ e₂ he₂.2 rfl)
  have hI : IsInside (σ.intervals 0) J := by
    refine h.isApart.isInside_of hJ (s₀ := t) ?_ ?_
    · exact (congrFun (insertedFamily_lo_zero h.isApart) t).symm.trans_le
        (((insertedFamily h.isApart).monotone_lo t (Fin.zero_le _)).trans
          ((hbox e₂ he₂).1.trans hdown).le)
    · exact (hup.trans (hbox e₁ he₁).2).le.trans
        (((insertedFamily h.isApart).monotone_hi t (Fin.le_last _)).trans_eq
          (congrFun (insertedFamily_hi_last h.isApart) t))
  obtain ⟨q, hq⟩ := exists_insertedFamily_eq h.isApart hJ hI
  have h₁ : g 0 0 < q := lt_of_not_ge fun hle ↦ not_lt.2
    (((hq t).1.symm.trans_le ((insertedFamily h.isApart).monotone_lo t hle)))
    ((hbox e₂ he₂).1.trans hdown)
  have h₂ : q < g 0 (Fin.last (k' 0)) := lt_of_not_ge fun hle ↦ not_lt.2
    (((insertedFamily h.isApart).monotone_hi t hle).trans_eq (hq t).2)
    (hup.trans (hbox e₁ he₁).2)
  rw [Fin.lt_def] at h₁ h₂
  omega

/-- A family is slab open when its restrictions to single slabs and intervals have no compact
piece. -/
def IsSlabOpen {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} (σ : BordismFamily 1 m k a.len) :
    Prop :=
  ∀ g : ∀ i, Fin (1 + 1) →o Fin (k i + 1), (g 0 1 : ℕ) ≤ g 0 0 + 1 →
    HasNoCompactPiece (σ.reindex some g (𝟙 a))

/-- Restricting the parameter keeps a family slab open. -/
theorem IsSlabOpen.reindex_param {m : ℕ} {k : Fin 1 → ℕ} {a b : SimplexCategory}
    {σ : BordismFamily 1 m k b.len} (h : IsSlabOpen σ) (f : a ⟶ b) :
    IsSlabOpen (σ.reindex some (fun _ ↦ OrderHom.id) f) := fun g hg ↦ by
  have := (h g hg).reindex some (fun _ ↦ OrderHom.id) f
  rw [BordismFamily.reindex_reindex] at this ⊢
  simpa using this

/-- A family without compact pieces is slab open. -/
theorem IsSlabOpen.of_hasNoCompactPiece {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
    {σ : BordismFamily 1 m k a.len} (h : HasNoCompactPiece σ) : IsSlabOpen σ :=
  fun g _ ↦ h.reindex _ g _

/-- A family with a valid cut set inserted is slab open. -/
theorem isSlabOpen_insertBordism {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {S : CutSet}
    (σ : BordismFamily 1 m k a.len) (h : IsValid S σ) : IsSlabOpen (insertBordism σ h) :=
  fun g hg ↦ hasNoCompactPiece_insertBordism_reindex σ h some g hg (𝟙 a)

end CobordismLow.DimensionOne
