/-
Operadic colimits in infinity-categories with tensor products.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ConeFactorisation

/-!
# Weak operadic colimits and sums in infinity-categories with tensor products

Let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be an infinity-category with `n` compatible tensor products.  If the
underlying infinity-category has colimits, then every diagram of active morphisms extends to a weak
operadic colimit.  For `n = 1` two diagrams in the underlying infinity-category have a sum, which is
pushed forward to their tensor product.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_isWeakDeltaOperadicColimit`
* `ComparisonTheorems.CompositeAlgebra.exists_isSum_of_isBinaryTensor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

/-! ### Weak operadic colimits -/

section Weak

variable {n : ℕ} {C K : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- A diagram in the fibre over the corolla is a pushforward of itself. -/
theorem isUnderlyingPushforward_refl (hp : InnerFibration p)
    (F : K ⟶ (deltaUnderlying n p : SSet.{u})) :
    IsUnderlyingPushforward p (F ≫ (deltaUnderlying n p).ι) F := by
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  refine ⟨fst _ _ ≫ F ≫ (deltaUnderlying n p).ι, fun l => ?_, ι₀_fst_assoc _ _, ι₁_fst_assoc _ _⟩
  have key : SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ fst _ _ ≫ F ≫ (deltaUnderlying n p).ι) =
      C.σ 0 ((F ≫ (deltaUnderlying n p).ι).app _ l) := component_fst_comp _ l
  rw [key]
  exact ⟨isCoCartesianEdge_σ hp _, by rw [σ_naturality_apply]; exact isActiveEdge_σ _⟩

/-- If the underlying infinity-category has colimits of the shape `K`, then every diagram of active
morphisms of this shape extends to a weak operadic colimit with cone point over the corolla. -/
theorem exists_isWeakDeltaOperadicColimit (hp : IsCoCartesianFibration p)
    (hK : HasColimitsOfShape K (deltaUnderlying n p : SSet.{u}))
    (F : K ⟶ (activePart p : SSet.{u})) :
    ∃ F' : cone K ⟶ (activePart p : SSet.{u}), coneBase K ≫ F' = F ∧
      p.app _ (F'.app _ (coneVertex K)).1 = NDelta.corolla n ∧
        IsWeakDeltaOperadicColimit p F' := by
  have := hp.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  have := (quasicategory_iff_of_isTerminal (p := stdSimplex.isTerminalObj₀.from C)
    stdSimplex.isTerminalObj₀).1 inferInstance
  obtain ⟨E, G, hG, h₀, h₁⟩ := exists_isUnderlyingPushforward hp (F := F ≫ (activePart p).ι)
    (isActiveEdge_app F)
  obtain ⟨h, x, hE, hcol⟩ := hK E
  obtain ⟨σ, hσ₂, hσ₀, -⟩ := exists_prism_over (q := stdSimplex.isTerminalObj₀.from C) G
    (h ≫ (deltaUnderlying n p).ι) (by rw [h₁, ← hE, Category.assoc])
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have g₀ : ι₀ ≫ K ◁ stdSimplex.δ 1 ≫ σ = F ≫ (activePart p).ι := by
    rw [← h₀, ← hσ₂, ← Category.assoc, ← Category.assoc, ι₀_whiskerLeft_δ_two]
  have g₁ : ι₁ ≫ K ◁ stdSimplex.δ 1 ≫ σ = const x.1 := by
    rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, hσ₀, ← Category.assoc, hcol.1,
      const_comp]
    rfl
  have hr : Subcomplex.range (K ◁ stdSimplex.δ 1 ≫ σ) ≤ activePart p := by
    refine range_le_edgeSubcomplex _ _ fun w => app_mem_of_homotopy _ g₀ g₁
      (δ_one_mem_activeEdges p) w (isActiveEdge_app F _) (isActiveEdge_const p x.1 _) ?_
    let k := K.δ 0 w.1
    have face : ∀ i : Fin 3, C.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) := fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
    have := δ_one_mem_activeEdges p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ))
      (by rw [face, hσ₂]; exact (hG k).2)
      (by
        rw [face, hσ₀, ← Category.assoc, SSet.yonedaEquiv_comp]
        exact isActiveEdge_app (Subcomplex.homOfLE (deltaUnderlying_le_activePart p)) _)
    rwa [face] at this
  obtain ⟨y, hy⟩ : ∃ y : (activePart p : SSet.{u}) _⦋0⦌, y.1 = x.1 :=
    ⟨⟨x.1, deltaUnderlying_le_activePart p _ x.2⟩, rfl⟩
  have hy' : ι₁ ≫ Subcomplex.lift _ hr = const y := by
    rw [← cancel_mono (activePart p).ι, Category.assoc, Subcomplex.lift_ι, g₁, const_comp, ← hy]
    rfl
  refine ⟨coneDesc (Subcomplex.lift _ hr) y hy', ?_, ?_,
    (FactorsThrough.isWeakDeltaOperadicColimit_iff (h := h) (x := x) ⟨σ, ?_, ?_, hσ₀⟩ hcol.1 ?_).2
      hcol⟩
  · rw [← cancel_mono (activePart p).ι, coneBase, Category.assoc, Category.assoc,
      inl_coneDesc_assoc, Subcomplex.lift_ι, g₀]
  · rw [coneDesc_coneVertex, hy]
    exact (vertex_mem_fibre_iff p _ _).1 x.2
  · rw [inl_coneDesc_assoc, Subcomplex.lift_ι]
  · rwa [hσ₂]
  · rw [coneDesc_coneVertex, hy]

end Weak

/-! ### Sums from tensor products -/

section Sums

variable {D L : SSet.{u}} {r : D ⟶ NDelta.{u} 1}

/-- The edges of the two cells of `[2]` are a cut. -/
theorem isCut_cellEdge_two : IsCut (NDelta.cellEdge.{u} DeltaN.two fun _ => 0).edge
    (NDelta.cellEdge.{u} DeltaN.two fun _ => 1).edge :=
  ⟨rfl, fun x => by fin_cases x <;> rfl, fun x => by fin_cases x <;> rfl, rfl, rfl, rfl⟩

/-- A functor associated to an edge `e` that is naturally equivalent to `E` on a diagram `Z` gives a
transformation from `Z` to `E` with coCartesian components over `e`. -/
theorem exists_transformation_of_isAssociatedFunctor (hr : InnerFibration r)
    {s : (NDelta.{u} 1) _⦋0⦌} {e : Edge s (NDelta.corolla 1)}
    {P : (fibre r s : SSet.{u}) ⟶ deltaUnderlying 1 r} (hP : IsAssociatedFunctor r e P)
    {Z : L ⟶ (fibre r s : SSet.{u})} {E : L ⟶ (deltaUnderlying 1 r : SSet.{u})}
    (h : AreNaturallyEquivalent (Z ≫ P) E) :
    ∃ a : L ⊗ Δ[1] ⟶ D, ι₀ ≫ a = Z ≫ (fibre r s).ι ∧ ι₁ ≫ a = E ≫ (deltaUnderlying 1 r).ι ∧
      ∀ l, IsCoCartesianEdge r (component a l) ∧ r.app _ (component a l) = e.edge := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory D := quasicategory_of_innerFibration r
  obtain ⟨τ, ⟨hτr, hτ⟩, τ₀, τ₁⟩ := hP
  obtain ⟨W, hW₀, rfl, hW⟩ := h
  have hWr : (W ≫ (deltaUnderlying 1 r).ι) ≫ r = const (NDelta.corolla 1) := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  have hWc : ∀ l, IsCoCartesianEdge r
      (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ W ≫ (deltaUnderlying 1 r).ι)) := fun l => by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    obtain ⟨g, l', ⟨s⟩, ⟨t⟩⟩ := (hW l).map (deltaUnderlying 1 r).ι
    exact isCoCartesianEdge_of_isInvertibleEdge hr (Edge.map _ _)
      (SSet.isInvertibleEdge_of_left_right _ s t)
  obtain ⟨c, hc, hc₀, hc₁, hcc⟩ := exists_composite_over hr (Z ▷ Δ[1] ≫ τ)
    (W ≫ (deltaUnderlying 1 r).ι) (by rw [ι₁_comp_assoc, τ₁, reassoc_of% hW₀])
    (L ◁ stdSimplex.σ (1 : Fin 2) ≫ snd _ _ ≫ yonedaEquiv.symm e.edge)
    (by rw [reassoc_of% whiskerLeft_δ_two_σ_one, Category.assoc, hτr, whiskerRight_snd_assoc])
    (by rw [reassoc_of% whiskerLeft_δ_zero_σ_one, hWr, ι₁_snd_yonedaEquiv_symm, comp_const,
      e.tgt_eq])
    (fun l => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hτ _) hWc
  refine ⟨c, by rw [hc₀, ι₀_comp_assoc, τ₀], hc₁, fun l => ⟨hcc l, ?_⟩⟩
  rw [component, ← SSet.yonedaEquiv_comp, Category.assoc, hc, reassoc_of% whiskerLeft_δ_one_σ_one,
    lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- A diagram in a fibre consists of active morphisms. -/
theorem exists_toActivePart {s : (NDelta.{u} 1) _⦋0⦌} (Z : L ⟶ (fibre r s : SSet.{u})) :
    ∃ H : L ⟶ (activePart r : SSet.{u}), H ≫ (activePart r).ι = Z ≫ (fibre r s).ι := by
  refine ⟨Subcomplex.lift (Z ≫ (fibre r s).ι) (range_le_edgeSubcomplex _ _ fun e => ?_),
    Subcomplex.lift_ι _ _⟩
  have h : (Z ≫ (fibre r s).ι) ≫ r = const s ≫ 𝟙 _ := by
    rw [Category.assoc, fibre_ι_comp, comp_const, Category.comp_id]
  exact (congrArg (fun φ : L ⟶ NDelta.{u} 1 => NDelta.IsActiveEdge (φ.app _ e)) h).mpr
    (isActiveEdge_const (𝟙 _) s e)

/-- If `T` is a tensor product of `A` and `B`, then the diagrams `E ≫ A` and `E ≫ B` have a sum that
is pushed forward to `E ≫ T`. -/
theorem exists_isSum_of_isBinaryTensor (hr : InnerFibration r)
    {A B T : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r} (hT : IsBinaryTensor r A B T)
    (E : L ⟶ (deltaUnderlying 1 r : SSet.{u})) :
    ∃ H : L ⟶ (activePart r : SSet.{u}),
      IsSum r ((E ≫ A) ≫ (deltaUnderlying 1 r).ι) ((E ≫ B) ≫ (deltaUnderlying 1 r).ι)
        (H ≫ (activePart r).ι) ∧ IsUnderlyingPushforward r (H ≫ (activePart r).ι) (E ≫ T) := by
  obtain ⟨P, S, N, hP, hS, rfl, hA, hB⟩ := hT
  obtain ⟨H, hH⟩ := exists_toActivePart (r := r) (E ≫ N)
  have assoc : ∀ P : (fibre r (NDelta.pt DeltaN.two) : SSet.{u}) ⟶ deltaUnderlying 1 r,
      E ≫ N ≫ P = (E ≫ N) ≫ P := fun P => (Category.assoc _ _ _).symm
  obtain ⟨a, a₀, a₁, ha⟩ := exists_transformation_of_isAssociatedFunctor hr (hP 0)
    (assoc _ ▸ hA.comp_left E)
  obtain ⟨b, b₀, b₁, hb⟩ := exists_transformation_of_isAssociatedFunctor hr (hP 1)
    (assoc _ ▸ hB.comp_left E)
  obtain ⟨c, c₀, c₁, hc⟩ := exists_transformation_of_isAssociatedFunctor hr hS
    (assoc S ▸ areNaturallyEquivalent_refl (E ≫ N ≫ S))
  refine ⟨H, ⟨a, b, a₀.trans hH.symm, a₁, b₀.trans hH.symm, b₁, fun l => ⟨(ha l).1, (hb l).1, ?_⟩⟩,
    c, fun l => ⟨(hc l).1, ?_⟩, c₀.trans hH.symm, c₁⟩
  · rw [(ha l).2, (hb l).2]
    exact isCut_cellEdge_two
  · exact (congrArg NDelta.IsActiveEdge (hc l).2).mpr fun _ => ⟨rfl, rfl⟩

end Sums

end ComparisonTheorems.CompositeAlgebra
