/-
Final pointed actions on the slices from the fine parts and single cubes.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.InertSingleCubes
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.SingleDetection
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.InertComparison

/-!
# Final pointed actions on the slices

Suppose pointed actions on the slices are final exactly when they are on the fine arrows, those on
the fine arrows when they are on the fine arrows that use one member, and those on the slices
under one cube have final members.  The slice under an inert edge is the part of the slice under
its start on the members it keeps, so every slice has final pointed actions and their pullbacks
along inert edges are final (compare Lurie, *Higher algebra*, Lemma 3.1.3.4).

## Main results

* `FieldTheoryResults.DefectTriple.SliceActions.exists_finalSlices`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple.SliceActions

open Squares (classSections cells cellsMap vertexMap)
open InertSlices (baseChain keptMembers)

variable {d : ℕ} {V : SSet.{1}} (q : V ⟶ NFin.{1})
  (B : (cubeFamilies.{1} d : SSet.{1}) ⟶ V)

/-- The targets: families of single cubes. -/
abbrev Targets (d : ℕ) : SSet.{1} := (FactorizationHomology.singleCubes.{1} d : SSet.{1})

/-- The pointed actions on `B` along a map to families of single cubes. -/
abbrev actionsOn {L : SSet.{1}} (f : L ⟶ Targets d) :
    ((ihom (nerve SmallFamily.{1} ⊗ L)).obj V).Subcomplex :=
  classSections (nerve SmallFamily.{1} ◁ (FactorizationHomology.singleCubes.{1} d).ι ≫
      smashProj smallEnvelope (cubeFamilies.proj.{1} d)) q
    (nerveEquiv.symm smallModule.{1}) ((FactorizationHomology.singleCubes.{1} d).ι ≫ B) f
    (IsPointedAction q (inertOver (cubeFamilies.proj.{1} d)
      (f ≫ (FactorizationHomology.singleCubes.{1} d).ι)) Set.univ)

/-- The fine arrows out of `σ` that use only `S`, over the targets. -/
abbrev fineMap (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) (S : Set ℕ) :
    (ArrowLabels.fineUsing (singleCubesProj d) σ S : SSet.{1}) ⟶ Targets d :=
  (ArrowLabels.fineUsing (singleCubesProj d) σ S).ι ≫ altSlice.forget (σ ≫ 𝟙 _)

variable {q B}

/-- Pointed actions restricted along a map over the targets. -/
abbrev pull {L L' : SSet.{1}} {f : L ⟶ Targets d} {f' : L' ⟶ Targets d} (e : L' ⟶ L)
    (he : e ≫ f = f') :
    (actionsOn q B f : SSet.{1}) ⟶ (actionsOn q B f' : SSet.{1}) :=
  classRestrict e he fun g _ hg => InertSlices.isPointedAction_pullback e he g hg

/-- The values of restricted pointed actions. -/
theorem lift_pull {L L' : SSet.{1}} {f : L ⟶ Targets d} {f' : L' ⟶ Targets d} (e : L' ⟶ L)
    (he : e ≫ f = f') (z : (actionsOn q B f : SSet.{1}) _⦋0⦌) :
    lift (𝟙 _) (SSet.const ((pull e he).app _ z)) ≫ uncurry (actionsOn q B f').ι =
      nerve SmallFamily.{1} ◁ e ≫ lift (𝟙 _) (SSet.const z) ≫ uncurry (actionsOn q B f).ι :=
  lift_classRestrict e he (fun g _ hg => InertSlices.isPointedAction_pullback e he g hg) z

/-- Restricting twice is restricting along the composite. -/
theorem pull_pull {L L' L'' : SSet.{1}} {f : L ⟶ Targets d} {f' : L' ⟶ Targets d}
    {f'' : L'' ⟶ Targets d} (e : L' ⟶ L) (he : e ≫ f = f') (e' : L'' ⟶ L')
    (he' : e' ≫ f' = f'') (z : (actionsOn q B f : SSet.{1}) _⦋0⦌) :
    (pull e' he').app _ ((pull e he).app _ z) =
      (pull (e' ≫ e) (by rw [Category.assoc, he, he'])).app _ z := by
  refine relativeSections_ext ?_
  rw [lift_pull, lift_pull, lift_pull, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Restriction to fewer members is over the targets. -/
theorem homOfLE_fineMap (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) {S S' : Set ℕ} (h : S ⊆ S') :
    Subcomplex.homOfLE (show ArrowLabels.fineUsing (singleCubesProj d) σ S ≤
        ArrowLabels.fineUsing (singleCubesProj d) σ S' from fun _ _ hx i =>
          ⟨(hx i).1, (hx i).2.mono h⟩) ≫ fineMap σ S' = fineMap σ S :=
  rfl

/-- Pointed actions restricted to fewer members. -/
abbrev toFewer (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) {S S' : Set ℕ} (h : S ⊆ S') :
    (actionsOn q B (fineMap σ S') : SSet.{1}) ⟶ (actionsOn q B (fineMap σ S) : SSet.{1}) :=
  pull _ (homOfLE_fineMap σ h)

/-- An arrow out of an object has index out of its index. -/
theorem chain_obj_zero (σ : (Δ[0] : SSet.{1}) ⟶ Targets d)
    (c : (cells (𝟙 (Targets d)) σ) _⦋0⦌) :
    (ArrowLabels.chain (singleCubesProj d) c).obj 0 =
      nerveEquiv ((singleCubesProj d).app _ (σ.app _ (stdSimplex.obj₀Equiv.symm 0))) := by
  let k : (Δ[0] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have h₁ : (Targets d).δ 1 (altSlice.legEdge c k) = σ.app _ k := by
    refine (δ_naturality_apply c.1.1 1 _).symm.trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app c.2.1 (op ⦋0⦌))
      ((k, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1}))) : ((Δ[0] : SSet.{1}) ⊗ Δ[0]) _⦋0⦌) :)
    refine congrArg (c.1.1.app _) (Eq.trans ?_ (InfinityCat.ι₀_app_zero _).symm)
    refine Prod.ext ?_ ?_
    · exact δ_comp_σ_succ_apply (S := ((Δ[0] : SSet.{1}) ⊗ Δ[0] : SSet.{1})) (i := (0 : Fin 1)) _
    · exact stdSimplex.obj₀Equiv.injective rfl
  rw [← h₁, δ_naturality_apply]
  rfl

variable (hq : InfinityCat.IsSymmetricMonoidal q)
  (hB : IsSymMonFunctor (cubeFamilies.proj.{1} d) q B)

include hq hB

/-- **Final pointed actions go up an inert edge**, from the fine arrows out of its end to those
out of its start on the members it keeps. -/
theorem exists_isStronglyFinal_kept (τ : (Δ[1] : SSet.{1}) ⟶ Targets d)
    (hτ : IsCoCartesianEdge (cubeFamilies.proj.{1} d)
      (SSet.yonedaEquiv (τ ≫ (FactorizationHomology.singleCubes.{1} d).ι)))
    (r : cells (𝟙 (Targets d)) (vertexMap 1 ≫ τ) ⟶ cells (𝟙 (Targets d)) τ)
    (hr : r ≫ cellsMap (𝟙 _) (vertexMap 1) rfl = 𝟙 _) :
    ∃ (e : (ArrowLabels.fineUsing (singleCubesProj d) (vertexMap 1 ≫ τ) Set.univ : SSet.{1}) ⟶
        (ArrowLabels.fineUsing (singleCubesProj d) (vertexMap 0 ≫ τ)
          (keptMembers (singleCubesProj d) τ) : SSet.{1}))
      (_ : e ≫ Subcomplex.ι _ =
        Subcomplex.ι _ ≫ r ≫ cellsMap (𝟙 _) (vertexMap 0) rfl)
      (he : e ≫ fineMap (vertexMap 0 ≫ τ) (keptMembers (singleCubesProj d) τ) =
        fineMap (vertexMap 1 ≫ τ) Set.univ),
      (∀ z, IsStronglyFinal ((pull e he : (actionsOn q B _ : SSet.{1}) ⟶ _).app _ z) ↔
        IsStronglyFinal z) ∧
      ((∃ w : (actionsOn q B (fineMap (vertexMap 1 ≫ τ) Set.univ) : SSet.{1}) _⦋0⦌,
          IsStronglyFinal w) →
        ∃ z : (actionsOn q B (fineMap (vertexMap 0 ≫ τ) (keptMembers (singleCubesProj d) τ)) :
          SSet.{1}) _⦋0⦌, IsStronglyFinal z) := by
  have := quasicategory_cubeFamilies.{1} d
  have : Quasicategory (Targets d) := quasicategory_fullSubcomplex _
  have := hq.isCoCartesianFibration.1
  have hτ' := isCoCartesianEdge_singleCubes τ hτ
  have hφ := isInert_baseChain_singleCubes τ hτ
  have := InertSlices.epi_of_isInert hφ
  obtain ⟨e, he⟩ := InertSlices.exists_fine_comparison hφ hr
  refine ⟨e, he, InertSlices.comparison_forget hr he, fun z =>
    InertSlices.isStronglyFinal_iff_fine hB.1 hτ' hφ hr he z _ (lift_pull _ _ z), fun ⟨w, hw⟩ => ?_⟩
  obtain ⟨h, h', g, hg, hg'⟩ := InertSlices.isEquivalence_classRestrict_of_comparison
    (q := q) (t₀ := (FactorizationHomology.singleCubes.{1} d).ι) hB.1 hτ'
    (fun c hc => InertSlices.factors_of_usesOnly hφ c (by simpa using (hc (0 : Fin 1)).2))
    (InertSlices.preimage_fineUsing hφ) hr he
  exact ⟨g.app _ w, (isStronglyFinal_iff_isStronglyInitial_op _).2
    ((show IsEquivalence g from ⟨h', h, _, hg'.symm, hg.symm⟩).op.isStronglyInitial_app
      ((isStronglyFinal_iff_isStronglyInitial_op _).1 hw))⟩

variable
  -- final actions on the slices are those final on the fine arrows
  (hαiff : ∀ (σ : (Δ[0] : SSet.{1}) ⟶ Targets d)
    (z : (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌),
    IsStronglyFinal z ↔ IsStronglyFinal
      ((pull (ArrowLabels.fineUsing (singleCubesProj d) σ Set.univ).ι rfl :
        (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) ⟶
          (actionsOn q B (fineMap σ Set.univ) : SSet.{1})).app _ z))
  (hαex : ∀ σ : (Δ[0] : SSet.{1}) ⟶ Targets d,
    (∃ y : (actionsOn q B (fineMap σ Set.univ) : SSet.{1}) _⦋0⦌, IsStronglyFinal y) →
      ∃ z : (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌, IsStronglyFinal z)
  -- final actions on fine arrows are those final at each used member, if each has final ones
  (hβiff : ∀ (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) (S : Set ℕ),
    (∀ i ∈ S, ∃ w : (actionsOn q B (fineMap σ {i}) : SSet.{1}) _⦋0⦌, IsStronglyFinal w) →
    ∀ w : (actionsOn q B (fineMap σ S) : SSet.{1}) _⦋0⦌,
    IsStronglyFinal w ↔ ∀ (i : ℕ) (hi : i ∈ S),
      IsStronglyFinal ((toFewer σ (Set.singleton_subset_iff.2 hi)).app _ w))
  (hβex : ∀ (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) (S : Set ℕ),
    (∀ i ∈ S, ∃ w : (actionsOn q B (fineMap σ {i}) : SSet.{1}) _⦋0⦌, IsStronglyFinal w) →
      ∃ w : (actionsOn q B (fineMap σ S) : SSet.{1}) _⦋0⦌, IsStronglyFinal w)
  -- one cube
  (hI : ∀ σ : (Δ[0] : SSet.{1}) ⟶ Targets d,
    (singleCubesProj d).app _ (σ.app _ (stdSimplex.obj₀Equiv.symm 0)) = NFin.pt 1 →
      ∃ z : (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌, IsStronglyFinal z)

include hαiff hβex hI in
/-- The fine arrows out of any object that use one member have final pointed actions. -/
theorem exists_isStronglyFinal_single (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) (i : ℕ) :
    ∃ w : (actionsOn q B (fineMap σ {i}) : SSet.{1}) _⦋0⦌, IsStronglyFinal w := by
  have := quasicategory_cubeFamilies.{1} d
  have : Quasicategory (Targets d) := quasicategory_fullSubcomplex _
  let o := σ.app _ (stdSimplex.obj₀Equiv.symm 0)
  let m := (nerveEquiv ((cubeFamilies.proj.{1} d).app _ o.1)).card
  have ho : (cubeFamilies.proj.{1} d).app _ o.1 = NFin.pt m :=
    ((nerveEquiv (C := FinPtd.{1})).symm_apply_apply _).symm.trans rfl
  by_cases hi : i < m
  · obtain ⟨e, he₁, he, hρ⟩ := exists_singleCubes_rho o ho ⟨i, hi⟩
    let τ : (Δ[1] : SSet.{1}) ⟶ Targets d := SSet.yonedaEquiv.symm e
    have hv : ∀ (k : Fin 2) (k' : Fin 2), SimplexCategory.δ k' = SimplexCategory.const ⦋0⦌ ⦋1⦌ k →
        vertexMap k ≫ τ = SSet.yonedaEquiv.symm ((Targets d).δ k' e) := fun k k' h => by
      refine (congrArg (fun f => SSet.stdSimplex.map f ≫ τ) h.symm).trans ?_
      exact SSet.yonedaEquiv_symm_naturality_left _ _
    have h₀ : vertexMap 0 ≫ τ = σ := by
      rw [hv 0 1 (by ext j; fin_cases j; rfl), he₁]
      refine (Equiv.symm_apply_eq _).2 (congrArg (σ.app _) ?_)
      exact stdSimplex.obj₀Equiv.injective rfl
    have hτe : SSet.yonedaEquiv (τ ≫ (FactorizationHomology.singleCubes.{1} d).ι) = e.1 :=
      (SSet.yonedaEquiv_comp _ _).trans (congrArg Subtype.val (Equiv.apply_symm_apply _ e))
    have hK : keptMembers (singleCubesProj d) τ = {i} := by
      have hb : baseChain (singleCubesProj d) τ = (NFin.rho m ⟨i, hi⟩).edge :=
        ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg ((singleCubesProj d).app _) (Equiv.apply_symm_apply _ e))).trans hρ
      have key : ∀ T : ComposableArrows FinPtd.{1} 1, T = (NFin.rho m ⟨i, hi⟩).edge →
          Set.ofPred (fun k : ℕ => ∃ j : Fin (T.obj 0).card, (j : ℕ) = k ∧ T.hom j ≠ none) =
            {i} := by
        rintro _ rfl
        ext k
        refine ⟨fun ⟨j, hjk, hj⟩ => ?_, fun hk => ⟨⟨i, hi⟩, hk.symm, ?_⟩⟩
        · by_contra hne
          exact hj (if_neg fun h => hne (hjk.symm.trans (congrArg Fin.val h)))
        · exact fun h => Option.some_ne_none _ ((if_pos rfl).symm.trans h)
      exact key _ hb
    have h₁ : (singleCubesProj d).app _
        ((vertexMap 1 ≫ τ).app _ (stdSimplex.obj₀Equiv.symm 0)) = NFin.pt 1 := by
      have : (vertexMap 1 ≫ τ).app _ (stdSimplex.obj₀Equiv.symm 0) = (Targets d).δ 0 e := by
        rw [hv 1 0 (by ext j; fin_cases j; rfl)]
        exact (congrArg ((SSet.yonedaEquiv.symm ((Targets d).δ 0 e)).app _)
          (stdSimplex.obj₀Equiv.injective rfl :
            (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{1}) _⦋0⦌) =
              SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1})))).trans (yonedaEquiv_symm_app_id _)
      rw [this, δ_naturality_apply]
      exact (congrArg (NFin.δ 0) hρ).trans (NFin.rho m ⟨i, hi⟩).tgt_eq
    obtain ⟨r, hr⟩ := exists_section_of_trivialFibrations
      (Squares.trivialFibrations_cellsMap_last (F := 𝟙 (Targets d)) τ)
    obtain ⟨-, -, -, -, h⟩ := exists_isStronglyFinal_kept hq hB τ (hτe ▸ he) r hr
    obtain ⟨z, hz⟩ := hI _ h₁
    obtain ⟨w, hw⟩ := h ⟨_, (hαiff _ z).1 hz⟩
    have : ∀ σ', σ' = σ → ∀ K, K = ({i} : Set ℕ) →
        (∃ w : (actionsOn q B (fineMap σ' K) : SSet.{1}) _⦋0⦌, IsStronglyFinal w) →
          ∃ w : (actionsOn q B (fineMap σ {i}) : SSet.{1}) _⦋0⦌, IsStronglyFinal w := by
      rintro _ rfl _ rfl h
      exact h
    exact this _ h₀ _ hK ⟨w, hw⟩
  · have hS : ArrowLabels.fineUsing (singleCubesProj d) σ {i} =
        ArrowLabels.fineUsing (singleCubesProj d) σ ∅ := by
      refine congrArg (SSet.fullSubcomplex_o _) (funext fun c => propext (and_congr_right fun _ =>
        ⟨fun h j _ => h j fun hji => hi ?_, fun h => h.mono (Set.empty_subset _)⟩))
      have := j.isLt.trans_eq (congrArg FinPtd.card (chain_obj_zero σ c))
      exact Set.mem_singleton_iff.1 hji ▸ this
    have key : ∀ L, L = ArrowLabels.fineUsing (singleCubesProj d) σ ∅ →
        ∃ w : (actionsOn q B (L.ι ≫ altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌,
          IsStronglyFinal w := by
      rintro _ rfl
      exact hβex σ ∅ fun _ h => absurd h (Set.notMem_empty _)
    exact key _ hS

include hαiff hαex hβex hI in
/-- Every slice has final pointed actions. -/
theorem exists_isStronglyFinal_slice (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) :
    ∃ z : (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌, IsStronglyFinal z :=
  hαex σ (hβex σ Set.univ fun i _ => exists_isStronglyFinal_single hq hB hαiff hβex hI σ i)

include hαiff hαex hβiff hβex hI in
/-- **Final pointed actions on the slices, pulling back to final ones along inert edges.** -/
theorem exists_finalSlices :
    ∃ z : ∀ σ : (Δ[0] : SSet.{1}) ⟶ Targets d,
      (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌,
    (∀ σ, IsStronglyFinal (z σ)) ∧
    ∀ τ : (Δ[1] : SSet.{1}) ⟶ Targets d,
      IsCoCartesianEdge (cubeFamilies.proj.{1} d)
        (SSet.yonedaEquiv (τ ≫ (FactorizationHomology.singleCubes.{1} d).ι)) →
      ∀ r : cells (𝟙 _) (vertexMap 1 ≫ τ) ⟶ cells (𝟙 _) τ,
      r ≫ cellsMap (𝟙 _) (vertexMap 1) rfl = 𝟙 _ →
      ∀ w : (actionsOn q B (altSlice.forget ((vertexMap 1 ≫ τ) ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌,
        lift (𝟙 _) (SSet.const w) ≫ uncurry (Subcomplex.ι _) =
          nerve SmallFamily.{1} ◁ (r ≫ cellsMap (𝟙 _) (vertexMap 0) rfl) ≫
            lift (𝟙 _) (SSet.const (z (vertexMap 0 ≫ τ))) ≫ uncurry (Subcomplex.ι _) →
        IsStronglyFinal w := by
  choose z hz using exists_isStronglyFinal_slice hq hB hαiff hαex hβex hI
  refine ⟨z, hz, fun τ hτ r hr w hw => ?_⟩
  obtain ⟨e, hei, he, hiff, -⟩ := exists_isStronglyFinal_kept hq hB τ hτ r hr
  let σ₀ := vertexMap (0 : Fin 2) ≫ τ
  let K := keptMembers (singleCubesProj d) τ
  have hu : IsStronglyFinal
      ((pull (ArrowLabels.fineUsing (singleCubesProj d) σ₀ Set.univ).ι rfl :
        (actionsOn q B (altSlice.forget (σ₀ ≫ 𝟙 _)) : SSet.{1}) ⟶
          (actionsOn q B (fineMap σ₀ Set.univ) : SSet.{1})).app _ (z σ₀)) :=
    (hαiff σ₀ _).1 (hz σ₀)
  have h₁ : ∀ i, ∃ w : (actionsOn q B (fineMap σ₀ {i}) : SSet.{1}) _⦋0⦌, IsStronglyFinal w :=
    exists_isStronglyFinal_single hq hB hαiff hβex hI σ₀
  have hzK : IsStronglyFinal
      ((pull (ArrowLabels.fineUsing (singleCubesProj d) σ₀ K).ι rfl :
        (actionsOn q B (altSlice.forget (σ₀ ≫ 𝟙 _)) : SSet.{1}) ⟶
          (actionsOn q B (fineMap σ₀ K) : SSet.{1})).app _ (z σ₀)) := by
    refine (hβiff σ₀ K (fun i _ => h₁ i) _).2 fun i hi => ?_
    refine (congrArg IsStronglyFinal ?_).mp
      ((hβiff σ₀ Set.univ (fun i _ => h₁ i) _).1 hu i (Set.mem_univ _))
    simp only [toFewer, pull_pull, Subcomplex.homOfLE_ι]
  refine (hαiff _ w).2 ((congrArg IsStronglyFinal ?_).mp ((hiff _).2 hzK))
  refine relativeSections_ext ?_
  rw [pull_pull, lift_pull, lift_pull, hw, ← MonoidalCategory.whiskerLeft_comp_assoc]
  exact congrArg (fun a => nerve SmallFamily.{1} ◁ a ≫ lift (𝟙 _) (SSet.const (z σ₀)) ≫
    uncurry (Subcomplex.ι _)) hei

end FieldTheoryResults.DefectTriple.SliceActions

end
