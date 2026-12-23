/-
Tangle maps in a second disc are passed by the tangle maps of the first.
-/
import Canon.FoamCategories.Ball.Proofs.ApartPassing
import Canon.FoamCategories.Ball.Proofs.RenumberEquivs
import Canon.Lemmas.FloerLinks.Interchange.ApartInsertion
import Canon.Lemmas.FloerLinks.TraceMatching.Followers

/-!
# Interchange for passing columns apart

In front, the pieces of the second disc make one map between the third diagram and its insertion,
both numbered for that disc.  The tangle maps of the first disc take it to the maps behind, as
pieces in disjoint discs pass each other.

## Main definitions

* `FloerLinks.LocalMaps.HasApartExchange`: pieces in disjoint discs between four diagrams pass
  each other.

## Main results

* `FloerLinks.LocalMaps.homMk_eq_of_isTracingMap`: an isotopy has one map for a renumbering.
* `FloerLinks.LocalMaps.hasApartInterchange`: **interchange over a disc apart.**
* `FloerLinks.LocalMaps.hasInterchange`: **interchange of tangle maps in disjoint discs.**
-/

noncomputable section

open CategoryTheory FoamCat GlFoam Set

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {N : ℕ}

/-- Traces of one isotopy have the same ends. -/
theorem sameEnds_self {Γ Γ' : PlaneWeb} {ψ : PlaneIsotopy} {W : FoamBetween Γ Γ'}
    (hW : IsTraceFoam ψ W) : TraceMatching.SameEnds N Γ Γ' ψ ψ := by
  classical
  refine ⟨fun _ _ => rfl, fun γ _ e' => ?_⟩
  have hfin : {p | Γ.IsVertex p}.Finite := by
    refine Γ.points.finite_toSet.subset fun p hp => ?_
    obtain ⟨e, he⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_eq (Nat.succ_pos 2) (hp : _ = 3).symm)
    simp only [PlaneWeb.points, Finset.coe_union, Finset.coe_image, Finset.coe_univ, image_univ]
    exact (Finset.mem_filter.1 he).2.imp (fun h => ⟨e, h⟩) fun h => ⟨e, h⟩
  obtain ⟨q, hq, hqn⟩ : ∃ q ∈ segment ℝ (Γ'.tail e') (Γ'.head e'),
      q ∉ ψ.toFun 1 '' {p | Γ.IsVertex p} := by
    refine Set.Infinite.exists_notMem_finite ?_ (hfin.image _)
    rw [segment_eq_image_lineMap]
    exact (Icc_infinite (zero_lt_one (α := ℝ))).image
      (AffineMap.lineMap_injective ℝ (Γ'.tail_ne_head e')).injOn
  obtain ⟨p, hp, rfl⟩ :=
    (TraceMatching.image_webSupport hW).symm.subset (mem_iUnion.2 ⟨e', hq⟩)
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  exact ⟨p, p, e, e, fun h => hqn ⟨p, h, rfl⟩, fun h => hqn ⟨p, h, rfl⟩, he, he, hq, hq, rfl⟩

/-- **An isotopy has one map for a renumbering.** -/
theorem homMk_eq_of_isTracingMap {D E : DrawnDiagram} {ψ : PlaneIsotopy}
    {σ : Fin D.numCrossings ≃ Fin E.numCrossings} {F G : GradedChainMap N D E 0}
    (hF : IsTracingMap ψ σ F) (hG : IsTracingMap ψ σ G) :
    FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨E⟩) F = FoamKom.homMk G := by
  refine FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq rfl fun i =>
    Sweep.component_ext (fun r r' => ?_) i)
  by_cases hr : ∀ c, (r c : ℕ) = r' (σ c)
  · obtain ⟨W, hW, eF⟩ := (hF.2.2.2 r r').2 hr
    obtain ⟨W', hW', eG⟩ := (hG.2.2.2 r r').2 hr
    rw [eF, eG, TraceMatching.foamMap_eq hW hW' (sameEnds_self hW)]
  · push Not at hr
    rw [(hF.2.2.2 r r').1 hr, (hG.2.2.2 r r').1 hr]

/-- The map of a renumbering has an inverse class. -/
theorem exists_inverse_renumber {D : DrawnDiagram} {σ : Equiv.Perm (Fin D.numCrossings)}
    {u : GradedChainMap N D (renumber D σ) 0}
    (hu : IsTracingMap (D := D) (D' := renumber D σ) PlaneIsotopy.refl σ u) :
    ∃ v : GradedChainMap N (renumber D σ) D 0,
      FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨renumber D σ⟩) u ≫ FoamKom.homMk v = 𝟙 _ ∧
        FoamKom.homMk (X := (⟨renumber D σ⟩ : FoamKom N)) (Y := ⟨D⟩) v ≫ FoamKom.homMk u = 𝟙 _ := by
  obtain ⟨u₀, v, q, hu₀, huv, -⟩ := hasRenumberEquivs N D hu.1 σ
  refine ⟨v, ?_⟩
  rw [homMk_eq_of_isTracingMap hu hu₀]
  exact FoamKom.homMk_comp_of_isHomotopyInverse (X := ⟨D⟩) (Y := ⟨renumber D σ⟩) huv

/-- Pieces in disjoint discs pass each other: of four diagrams, two pairs that agree outside one
disc, and two, renumbered, outside the other, the pieces being the same in both pairs. -/
def HasApartExchange (N : ℕ) : Prop :=
  ∀ {E A E₂ B : DrawnDiagram} {U W : Set (ℝ × ℝ)} {m₁ m₂ k n : ℕ} {d d' : ℤ}
    (σE : Equiv.Perm (Fin E.numCrossings)) (τE : Equiv.Perm (Fin E₂.numCrossings))
    (σ : Equiv.Perm (Fin A.numCrossings)) (τ : Equiv.Perm (Fin B.numCrossings)),
    Disjoint U W → AgreeOutside E A U m₁ → AgreeOutside E₂ B U m₂ →
    SameInside E E₂ U m₁ m₂ → SameInside A B U m₁ m₂ →
    AgreeOutside (renumber E σE) (renumber E₂ τE) W k →
    AgreeOutside (renumber A σ) (renumber B τ) W n →
    SameInside (renumber A σ) (renumber E σE) W n k →
    SameInside (renumber B τ) (renumber E₂ τE) W n k →
    ∀ {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N E A d'}
      {f₂ : GradedChainMap N E₂ B d'} {gE : GradedChainMap N (renumber E σE) (renumber E₂ τE) d}
      {g : GradedChainMap N (renumber A σ) (renumber B τ) d},
      IsLocalMapWith U m₁ tf f → IsLocalMapWith U m₂ tf f₂ → IsLocalMapWith W k tg gE →
      IsLocalMapWith W n tg g →
      ∀ {uE : GradedChainMap N E (renumber E σE) 0} {vE : GradedChainMap N (renumber E₂ τE) E₂ 0}
        {wE : GradedChainMap N E₂ (renumber E₂ τE) 0} {u : GradedChainMap N A (renumber A σ) 0}
        {w : GradedChainMap N B (renumber B τ) 0},
        IsTracingMap (D := E) (D' := renumber E σE) PlaneIsotopy.refl σE uE →
        IsTracingMap (D := E₂) (D' := renumber E₂ τE) PlaneIsotopy.refl τE wE →
        IsTracingMap (D := A) (D' := renumber A σ) PlaneIsotopy.refl σ u →
        IsTracingMap (D := B) (D' := renumber B τ) PlaneIsotopy.refl τ w →
        wE.IsHomotopyInverse vE →
        FoamKom.homMk (X := (⟨E⟩ : FoamKom N)) (Y := ⟨A⟩) f ≫
            FoamKom.homMk (X := (⟨A⟩ : FoamKom N)) (Y := ⟨renumber A σ⟩) u ≫
            FoamKom.homMk (X := (⟨renumber A σ⟩ : FoamKom N)) (Y := ⟨renumber B τ⟩) g =
          (FoamKom.homMk (X := (⟨E⟩ : FoamKom N)) (Y := ⟨renumber E σE⟩) uE ≫
            FoamKom.homMk (X := (⟨renumber E σE⟩ : FoamKom N)) (Y := ⟨renumber E₂ τE⟩) gE ≫
            FoamKom.homMk (X := (⟨renumber E₂ τE⟩ : FoamKom N)) (Y := ⟨E₂⟩) vE) ≫
            FoamKom.homMk (X := (⟨E₂⟩ : FoamKom N)) (Y := ⟨B⟩) f₂ ≫
              FoamKom.homMk (X := (⟨B⟩ : FoamKom N)) (Y := ⟨renumber B τ⟩) w

/-- **Interchange over a disc apart.** -/
theorem hasApartInterchange (hX : HasApartExchange N) : HasApartInterchange N := by
  intro A A' B B' E o o' ρ ρ' m₁ m₂ n n' d σ σ' τ τ' hUW hEA hAA' hBB' hAB hAB' hrimE _ _ hrimB _
    hW hW' hPP' hQQ' _ _ _ _ tg g g' hgt hg hg' u u' w w' hu hu' hw hw' χ χ' hχ hχ'
  obtain ⟨E₂, σE, τE, k, hEE₂, hE₂B, hrimE₂, hWE, hPE, hQE⟩ :=
    Interchange.exists_apartInsertion σ τ hUW hEA hrimE hrimB hBB'.2.2.2.1 hBB'.2.2.2.2.2.1 hAB hW
  obtain ⟨gE, hgE⟩ := hgt _ _ k hWE hPE hQE
  obtain ⟨uE, -, -, huE, -, -⟩ := hasRenumberEquivs N E hEA.2.2.2.1 σE
  obtain ⟨wE, vE, -, hwE, hwvE, -⟩ := hasRenumberEquivs N E₂ hE₂B.2.2.2.1 τE
  -- one pair of diagrams
  have key : ∀ {A B : DrawnDiagram} {n : ℕ} {σ : Equiv.Perm (Fin A.numCrossings)}
      {τ : Equiv.Perm (Fin B.numCrossings)}, AgreeOutside E A (Canon.roundDisc o ρ) m₁ →
      AgreeOutside E₂ B (Canon.roundDisc o ρ) m₂ →
      SameInside A B (Canon.roundDisc o ρ) m₁ m₂ →
      AgreeOutside (renumber A σ) (renumber B τ) (Canon.roundDisc o' ρ') n →
      SameInside (renumber A σ) (renumber E σE) (Canon.roundDisc o' ρ') n k →
      SameInside (renumber B τ) (renumber E₂ τE) (Canon.roundDisc o' ρ') n k →
      ∀ {g : GradedChainMap N (renumber A σ) (renumber B τ) d}
        {u : GradedChainMap N A (renumber A σ) 0} {w : GradedChainMap N B (renumber B τ) 0},
        IsLocalMapWith (Canon.roundDisc o' ρ') n tg g →
        IsTracingMap (D := A) (D' := renumber A σ) PlaneIsotopy.refl σ u →
        IsTracingMap (D := B) (D' := renumber B τ) PlaneIsotopy.refl τ w →
        ∀ {χ : (⟨A⟩ : FoamKom N) ⟶ ⟨B⟩},
          χ ≫ FoamKom.homMk w = FoamKom.homMk u ≫ FoamKom.homMk g →
          PassesDisc N (Canon.roundDisc o ρ) m₁ m₂ (A := A) (B := B)
            (FoamKom.homMk (X := (⟨E⟩ : FoamKom N)) (Y := ⟨renumber E σE⟩) uE ≫
              FoamKom.homMk (X := (⟨renumber E σE⟩ : FoamKom N)) (Y := ⟨renumber E₂ τE⟩) gE ≫
              FoamKom.homMk (X := (⟨renumber E₂ τE⟩ : FoamKom N)) (Y := ⟨E₂⟩) vE) χ := by
    intro A B n σ τ hEA hE₂B hAB hW hPE hQE g u w hg hu hw χ hχ d' f tf hf ht
    obtain ⟨f₂, hf₂⟩ := ht E₂ B m₂ hE₂B hEE₂ hAB
    obtain ⟨wi, hwi, -⟩ := exists_inverse_renumber hw
    refine ⟨f₂, hf₂, ?_⟩
    rw [← Category.comp_id χ, ← hwi, ← Category.assoc χ, hχ, ← Category.assoc,
      hX σE τE σ τ hUW hEA hE₂B hEE₂ hAB hWE hW hPE hQE hf hf₂ hgE hg huE hwE hu hw hwvE]
    simp only [Category.assoc, hwi, Category.comp_id]
  exact ⟨E₂, _, hEE₂, hE₂B, hrimE₂, key hEA hE₂B hAB hW hPE hQE hg hu hw hχ,
    key (hEA.trans hAA') (hE₂B.trans hBB') hAB' hW'
      (TangleMaps.sameInside_trans (sameInside_symm hPP') hPE)
      (TangleMaps.sameInside_trans (sameInside_symm hQQ') hQE) hg' hu' hw' hχ'⟩

/-- **Interchange of tangle maps in disjoint discs**, the first disc being that of the map across
and the second that of the map from a diagram to itself. -/
theorem hasInterchange (hX : HasApartExchange N) : TangleMaps.HasInterchange N := by
  intro E E' U W m m' n σ σ' hUW hA hA' hs u v u' hu hu' huv g hg d f' hf'
  obtain ⟨hEE', tg, hgl, -⟩ := hg
  obtain ⟨-, tf, hf'l, hft⟩ := hf'
  obtain ⟨f, hfl⟩ := hft _ _ m hA (sameInside_symm hs) (sameInside_symm hs)
  refine ⟨f, TangleMaps.IsTangleMap.of_sameInside hA (sameInside_symm hs) (sameInside_symm hs) hft
    hfl, ?_⟩
  have key := hX σ σ σ' σ' hUW.symm hEE' hEE' (TangleMaps.sameInside_refl E W n)
    (TangleMaps.sameInside_refl E' W n) hA hA'
    (sameInside_symm hs) (sameInside_symm hs) hgl hgl hfl hf'l hu hu hu' hu' huv
  obtain ⟨-, hvu⟩ := FoamKom.homMk_comp_of_isHomotopyInverse (X := (⟨E⟩ : FoamKom N))
    (Y := ⟨renumber E σ⟩) huv
  rw [← FoamKom.homMk_eq_iff (X := (⟨renumber E σ⟩ : FoamKom N)) (Y := ⟨renumber E' σ'⟩)]
  simp only [FoamKom.homMk_compose (X := (⟨renumber E σ⟩ : FoamKom N)) (Y := ⟨renumber E σ⟩)
      (Z := ⟨renumber E' σ'⟩),
    FoamKom.homMk_compose (X := (⟨renumber E σ⟩ : FoamKom N)) (Y := ⟨renumber E' σ'⟩)
      (Z := ⟨renumber E' σ'⟩),
    FoamKom.homMk_compose (X := (⟨renumber E σ⟩ : FoamKom N)) (Y := ⟨E'⟩)
      (Z := ⟨renumber E' σ'⟩),
    FoamKom.homMk_compose (X := (⟨renumber E σ⟩ : FoamKom N)) (Y := ⟨E⟩) (Z := ⟨E'⟩),
    Category.assoc]
  rw [key]
  simp only [Category.assoc, reassoc_of% hvu]

end FloerLinks.LocalMaps

end
