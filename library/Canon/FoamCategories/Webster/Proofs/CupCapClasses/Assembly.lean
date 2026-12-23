import Canon.FoamCategories.Webster.Proofs.CrossingClasses.Conjunct
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.Weights
import Canon.Lemmas.FloerLinks.Webster.CupCapCorner
import Canon.Lemmas.FloerLinks.Webster.CupCapSlide
import Canon.Lemmas.FoamCategories.Webster.TrivialCap

/-!
# Cups and caps map classes, given their values on projectives

The cup and the cap share their values, by the reflection, and the map of the cap keeps weights, so
the pairings with the triples turn these values into the classes that the maps give. With
resolutions, cups and caps in the first place then map classes, and by the slides all slices do.

## Main results

* `FloerLinks.Webster.mapsClasses_cup_of_isCupValue`
* `FloerLinks.Webster.mapsClasses_cap_of_isCapValue`
* `FloerLinks.Webster.hasSliceClasses_of_values`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

/-- **The functor of a cup maps classes** by the map of the cup, given its values. -/
theorem mapsClasses_cup_of_isCupValue (hD : (D : ℤ) = C.index)
    (hres : ∀ {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (hval : ∀ ν, ∀ [Module.Finite k (RestrictScalars k
        (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
        (capBimodule C Q D w (labels C w r) j ν).carrier)]
      (t : StendhalTriple (labels C w (r ∘ gapSkip j)) ν), IsCupValue Q D col r j h ν t)
    (Φ : Cat C Q D (labels C w (r ∘ gapSkip j)) ⥤ Cat C Q D (labels C w r))
    (hΦ : IsCup C D Q w (labels C w r) j Φ) :
    MapsClasses Q D col (.cup r j h (.nil _)) Φ := by
  refine mapsClasses_cup_of_values hD r j h (hres _) (fun _ => hasProjectiveSpan)
    (vectorsSeparated Q col hD _) (gramCompatible Q col hD r)
    (fun ν _ => commutesWithShifts_tensorWith _) (fun ν _ t => ?_) Φ hΦ
  have := finite_capBimodule C D Q w (labels C w r) j ν
  obtain ⟨b, hb, hf⟩ := hval ν t
  refine ⟨b, fun s => ?_, hf⟩
  refine (pieceSeries_cupBimodule_projObj (lamPlus := labels C w r) t s).trans
    ((hb s).trans (Finset.sum_congr rfl fun u _ => ?_))
  rw [gram_comm]

/-- **The functor of a cap maps classes** by the map of the cap, given its values. -/
theorem mapsClasses_cap_of_isCapValue (hD : (D : ℤ) = C.index)
    (hres : ∀ {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (hval : ∀ ν, ∀ [Module.Finite k (RestrictScalars k
        (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
        (capBimodule C Q D w (labels C w r) j ν).carrier)]
      (t : StendhalTriple (labels C w (r ∘ gapSkip j)) ν), IsCapValue Q D col r j h ν t)
    (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ gapSkip j)))
    (hΦ : IsCap C D Q w (labels C w r) j Φ) :
    MapsClasses Q D col (.cap r j h (.nil _)) Φ := by
  classical
  obtain ⟨ε, hε, -⟩ := exists_isTopFunctional col fun _ _ => 0
  obtain ⟨Λ, hinj, hsame, hother⟩ := exists_gramPairing Q col hD (r ∘ gapSkip j)
  have hpair : ∀ ν (s : StendhalTriple (labels C w (r ∘ gapSkip j)) ν),
      IsGramFunctional Q D col (r ∘ gapSkip j) s
        ((LinearMap.proj (R := QSeries) (φ := fun _ => QSeries) ⟨ν, s⟩) ∘ₗ Λ) := fun ν s =>
    ⟨fun t => hsame ν s t, fun μ hμ t => hother ν μ s t hμ.symm⟩
  -- the image of the vector of a triple keeps its weight
  have hmem : ∀ μ (t : StendhalTriple (labels C w r) μ),
      rtHom col (.cap r j h (.nil _)) (projectiveVector col r t) ∈
        (RibbonDiagramB.obj (rowObj col.obj (r ∘ gapSkip j))).obj.weight (tripleWeight C w r μ) :=
    fun μ t => rtHom_mem_weight _ (projectiveVector_mem_weight hε.mem r t)
  refine mapsClasses_cap_of_values hD r j h (fun ν => hres _ _) (fun _ => hasProjectiveSpan)
    (vectorsSeparated Q col hD r) (gramCompatible Q col hD _)
    (fun ν _ => commutesWithShifts_tensorWith _) (fun μ hμ t => hinj ?_) (fun ν _ t => ?_) Φ hΦ
  · refine (funext fun p => ?_).trans (map_zero Λ).symm
    refine (hpair p.1 p.2).apply_eq_zero_of_mem_weight hε.mem (fun e => hμ ?_) (hmem μ t)
    rw [eq_of_tripleWeight_eq (hC := hC) r
      (e.trans (tripleWeight_add_capContent r j S.longest h p.1).symm)]
    exact Multiset.le_add_left _ _
  · obtain ⟨b, hb⟩ := exists_sum_projectiveVector_of_mem hε.mem (r ∘ gapSkip j)
      (span_projectiveVector_eq_top col _)
      (tripleWeight_add_capContent r j S.longest h ν ▸ hmem _ t)
    refine ⟨b, fun s => ?_, hb⟩
    refine (hval ν s _ (hpair ν s) t).trans ((congrFun (congrArg Λ hb) ⟨ν, s⟩).trans
      ((apply_sum_tmul_projectiveVector col Λ b _).trans ?_))
    exact Finset.sum_congr rfl fun u _ => congrArg (b u * ·) (hsame ν s u)

variable (k Q D col) in
/-- **All slices map classes** given diagram functors, their moves, resolutions, and the values of
cups and caps in the first place. -/
theorem hasSliceClasses_of_values (hD : (D : ℤ) = C.index)
    (hfun : HasDiagramFunctors C k Q w D) (hmoves : HasDiagramMoves C Q w D)
    (hres : ∀ {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (hcup : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1)), (j : ℕ) = 0 →
      ∀ (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) (ν : Multiset I)
      [Module.Finite k (RestrictScalars k
        (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
        (capBimodule C Q D w (labels C w r) j ν).carrier)]
      (t : StendhalTriple (labels C w (r ∘ gapSkip j)) ν), IsCupValue Q D col r j h ν t)
    (hcap : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1)), (j : ℕ) = 0 →
      ∀ (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) (ν : Multiset I)
      [Module.Finite k (RestrictScalars k
        (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
        (capBimodule C Q D w (labels C w r) j ν).carrier)]
      (t : StendhalTriple (labels C w (r ∘ gapSkip j)) ν), IsCapValue Q D col r j h ν t) :
    HasSliceClasses k Q D col :=
  hasSliceClasses_of_first k Q D col hfun hmoves (mapsClasses_positive_of_resolutions hD hres)
    (fun r j hj h => mapsClasses_cup_of_isCupValue hD hres r j h (hcup r j hj h))
    fun r j hj h => mapsClasses_cap_of_isCapValue hD hres r j h (hcap r j hj h)

end FloerLinks.Webster

end
