/-
∞-categories on which a part of them acts are coCartesian fibrations over the operad `LM`.
-/
import Canon.Lemmas.ChainFactorization.Centralizers
import Canon.Lemmas.ChainFactorization.CentralizersCurrying

/-!
# The setting of the centralizer of a map

The centralizer of a map is defined in a coCartesian fibration over the ∞-operad `LM` (Lurie,
*Higher algebra*, Definition 5.3.1.2).  A symmetric monoidal ∞-category on which a part of it acts
is such a fibration if this part is closed under tensor products: over a point of the algebra colour
lie only points of the algebra colour.  The functors on the arrows out of an object, with the action
of those that are carried along by all arrows, are an example.

## Main results

* `ChainFactorization.isCoCartesianFibration_tensoredOver`
* `ChainFactorization.isCoCartesianFibration_arrowModules`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite InfinityCat FieldTheoryResults.DefectTriple

noncomputable section

namespace ChainFactorization

variable {W : SSet.{u}} {q : W ⟶ NFin.{u}} {A : Set (W _⦋0⦌)}

/-- A coCartesian edge over a composite goes on from a coCartesian edge over the first map by a
coCartesian edge over the second. -/
theorem exists_isCoCartesianEdge_second (hq : IsCoCartesianFibration q) {a b c : FinPtd.{u}}
    {α : a ⟶ b} {β : b ⟶ c} {e k : W _⦋1⦌} (he : IsCoCartesianEdge q e)
    (hk : IsCoCartesianEdge q k) (h : W.δ 1 k = W.δ 1 e)
    (hqe : q.app _ e = ComposableArrows.mk₁ α) (hqk : q.app _ k = ComposableArrows.mk₁ (α ≫ β)) :
    ∃ f : W _⦋1⦌, W.δ 1 f = W.δ 0 e ∧ W.δ 0 f = W.δ 0 k ∧ q.app _ f = ComposableArrows.mk₁ β ∧
      IsCoCartesianEdge q f := by
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let s : NFin.{u} _⦋2⦌ := ComposableArrows.mk₂ α β
  have h₂ : NFin.{u}.δ 2 s = ComposableArrows.mk₁ α := ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₁ : NFin.{u}.δ 1 s = ComposableArrows.mk₁ (α ≫ β) := ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₀ : NFin.{u}.δ 0 s = ComposableArrows.mk₁ β := ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨σ, e₂, e₁, hσ⟩ := he.exists_two_simplex k h s (h₂.trans hqe.symm) (h₁.trans hqk.symm)
  refine ⟨W.δ 0 σ, ?_, ?_, ?_, IsCoCartesianEdge.second_of_triangle hq.1 σ (e₂.symm ▸ he)
    (e₁.symm ▸ hk)⟩
  · rw [← e₂]
    exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm
  · rw [← e₁]
    exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm
  · rw [δ_naturality_apply, hσ, h₀]

/-- Pushforward keeps the objects of a part at the algebra colours. -/
theorem forall_mem_of_isCoCartesianEdge (hq : IsCoCartesianFibration q)
    (hA : IsPushforwardClosed q A)
    (hm : ∀ n x, q.app _ x = NFin.pt n → (∀ i, ∃ e : W _⦋1⦌, W.δ 1 e = x ∧
      q.app _ e = (NFin.rho n i).edge ∧ IsCoCartesianEdge q e ∧ W.δ 0 e ∈ A) → x ∈ A)
    {Y Y' : ModuleFamily.{u}} (φ : Y ⟶ Y') (hY : Function.Surjective Y.index)
    (hY' : Function.Injective Y'.index) {e : W _⦋1⦌} (he : IsCoCartesianEdge q e)
    (hqe : q.app _ e = ComposableArrows.mk₁ (ModuleFamily.indexFunctor.map φ))
    (h : ∀ i ∉ Y.points.2, ∀ f : W _⦋1⦌, W.δ 1 f = W.δ 1 e →
      q.app _ f = (NFin.rho Y.card (Y.index i)).edge → IsCoCartesianEdge q f → W.δ 0 f ∈ A) :
    ∀ i ∉ Y'.points.2, ∀ f : W _⦋1⦌, W.δ 1 f = W.δ 0 e →
      q.app _ f = (NFin.rho Y'.card (Y'.index i)).edge → IsCoCartesianEdge q f → W.δ 0 f ∈ A := by
  intro i hi f hs hqf hf
  classical
  let α : FinPtd.of.{u} Y.card ⟶ FinPtd.of Y'.card := ModuleFamily.indexFunctor.map φ
  let j := Y'.index i
  let S := {a : Fin Y.card // α a = some j}
  let ε : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let r : FinPtd.of.{u} Y.card ⟶ FinPtd.of (Fintype.card S) := fun a =>
    if h : α a = some j then some (ε.symm ⟨a, h⟩) else none
  have hw : q.app _ (W.δ 1 e) = NFin.pt Y.card := by
    rw [δ_naturality_apply, hqe]
    exact ComposableArrows.ext₀ rfl
  have hlift : ∀ {b : FinPtd.{u}} (β : FinPtd.of Y.card ⟶ b), ∃ c : W _⦋1⦌, W.δ 1 c = W.δ 1 e ∧
      q.app _ c = ComposableArrows.mk₁ β ∧ IsCoCartesianEdge q c := fun β =>
    hq.2 (W.δ 1 e) (ComposableArrows.mk₁ β) (hw ▸ ComposableArrows.ext₀ rfl)
  have hr : r ≫ FinPtd.fold (Fintype.card S) = α ≫ FinPtd.rho Y'.card j := by
    funext a
    change (r a).bind _ = (α a).bind _
    by_cases h : α a = some j
    · rw [h]
      simp only [r, dif_pos h]
      exact (if_pos rfl).symm
    · simp only [r, dif_neg h]
      cases h' : α a with
      | none => rfl
      | some b => exact (if_neg fun hb => h (h'.trans (congrArg some hb))).symm
  have hr' : ∀ k, r ≫ FinPtd.rho (Fintype.card S) k = FinPtd.rho Y.card (ε k).1 := fun k => by
    funext a
    change (r a).bind _ = if a = (ε k).1 then _ else _
    by_cases h : α a = some j
    · simp only [r, dif_pos h]
      refine if_congr ?_ rfl rfl
      exact (Equiv.symm_apply_eq ε).trans Subtype.ext_iff
    · simp only [r, dif_neg h]
      exact (if_neg fun ha : a = (ε k).1 => h ((congrArg α ha).trans (ε k).2)).symm
  obtain ⟨c, hc₁, hqc, hc⟩ := hlift r
  -- the part over `i` lies in `A`
  have hv : W.δ 0 c ∈ A := by
    refine hm (Fintype.card S) _ ?_ fun k => ?_
    · rw [δ_naturality_apply, hqc]
      exact ComposableArrows.ext₀ rfl
    · obtain ⟨g, hg₁, hqg, hg⟩ := hlift (FinPtd.rho Y.card (ε k).1)
      obtain ⟨l, hl₁, hl₀, hql, hl⟩ := exists_isCoCartesianEdge_second hq hc hg
        (hg₁.trans hc₁.symm) hqc (hqg.trans (congrArg _ (hr' k).symm))
      refine ⟨l, hl₁, hql, hl, hl₀ ▸ ?_⟩
      obtain ⟨i₀, hi₀⟩ := hY (ε k).1
      refine h i₀ (fun hi₀' => hi ?_) g hg₁ (hi₀ ▸ hqg) hg
      have hφ := φ.2 i₀
      rw [hi₀] at hφ
      obtain ⟨i₁, h₁, h₂⟩ := Option.map_eq_some_iff.1 (hφ.symm.trans (ε k).2)
      exact hY' h₂ ▸ φ.1.1.mem_of_map_eq hi₀' h₁
  obtain ⟨k, hk₁, hqk, hk⟩ := hlift (α ≫ FinPtd.rho Y'.card j)
  obtain ⟨l, hl₁, hl₀, -, hl⟩ := exists_isCoCartesianEdge_second hq hc hk (hk₁.trans hc₁.symm) hqc
    (hqk.trans (congrArg _ hr.symm))
  obtain ⟨m, hm₁, hm₀, hqm, hm⟩ := exists_isCoCartesianEdge_second hq he hk hk₁ hqe hqk
  obtain ⟨n, hn₁, hn₀, -, hn⟩ := exists_isCoCartesianEdge_second hq hm hf (hs.trans hm₁.symm)
    (β := 𝟙 _) hqm
    (hqf.trans (congrArg ComposableArrows.mk₁ (Category.comp_id _).symm))
  rw [← hn₀]
  refine hA n hn ?_
  rw [hn₁, hm₀, ← hl₀]
  exact hA l hl (hl₁ ▸ hv)

/-- **A symmetric monoidal ∞-category on which a part of it acts is a coCartesian fibration over
`LM`**, if the part is closed under tensor products. -/
theorem isCoCartesianFibration_tensoredOver (hq : IsCoCartesianFibration q)
    (hA : IsPushforwardClosed q A)
    (hm : ∀ n x, q.app _ x = NFin.pt n → (∀ i, ∃ e : W _⦋1⦌, W.δ 1 e = x ∧
      q.app _ e = (NFin.rho n i).edge ∧ IsCoCartesianEdge q e ∧ W.δ 0 e ∈ A) → x ∈ A) :
    IsCoCartesianFibration (tensoredOver.proj q A) := by
  have sq := IsPullback.of_hasPullback q moduleOperad.proj.{u}
  have : Quasicategory (moduleOperad.{u} : SSet.{u}) :=
    have : Quasicategory (nerve ModuleFamily.{u}) := inferInstance
    quasicategory_fullSubcomplex _
  refine isCoCartesianFibration_fullSubfamily (hq.of_isPullback sq) fun e he hx => ?_
  let P (w : W _⦋0⦌) (Y : ModuleFamily.{u}) : Prop := ∀ i ∉ Y.points.2, ∀ f : W _⦋1⦌,
    W.δ 1 f = w → q.app _ f = (NFin.rho Y.card (Y.index i)).edge → IsCoCartesianEdge q f →
      W.δ 0 f ∈ A
  let g : ComposableArrows ModuleFamily.{u} 1 := ((pullback.snd q moduleOperad.proj).app _ e).1
  have hP (k : Fin 2) : P ((pullback.fst q moduleOperad.proj).app _
      ((pullback q moduleOperad.proj).δ k e)) (nerveEquiv ((pullback.snd q moduleOperad.proj).app _
        ((pullback q moduleOperad.proj).δ k e)).1) = P (W.δ k ((pullback.fst q
          moduleOperad.proj).app _ e)) (nerveEquiv ((nerve ModuleFamily.{u}).δ k g)) := by
    rw [δ_naturality_apply, δ_naturality_apply]
    rfl
  refine (hP 0).mpr (forall_mem_of_isCoCartesianEdge hq hA hm (g.map' 0 1) ?_ ?_
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq e).2 he) ?_ ((hP 1).mp hx))
  · exact (((pullback.snd q moduleOperad.proj).app _ e).2 (SimplexCategory.const ⦋0⦌ _ 0)).2
  · exact (((pullback.snd q moduleOperad.proj).app _ e).2 (SimplexCategory.const ⦋0⦌ _ 1)).1
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) e).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {O V : SSet.{u}} {p : O ⟶ NFin.{u}} {q : V ⟶ NFin.{u}} {X : O _⦋0⦌}

/-- **The functors on the arrows out of `X` are a coCartesian fibration over `LM`.** -/
theorem isCoCartesianFibration_arrowModules [Quasicategory O] (hq : IsSymmetricMonoidal q) :
    IsCoCartesianFibration (tensoredOver.proj (arrowFunctors.proj p q X)
      (arrowFunctors.carried p q X)) := by
  have hc := hq.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hβ := isPartitionFamily_braiding_smashProj
    (altSlice.forget (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ≫ p)
  have hQ : IsSymmetricMonoidal (arrowFunctors.proj p q X) := isSymmetricMonoidal_markedPowers hq hβ
  have hpow : ∀ {e : (arrowFunctors p q X : SSet.{u}) _⦋1⦌},
      IsCoCartesianEdge (arrowFunctors.proj p q X) e → IsCoCartesianEdge (powers.proj q _) e.1 :=
    fun he => isCoCartesianEdge_of_fullSubfamily (isCoCartesianFibration_powers hc)
      (isPushforwardClosed_markedVertices hc) he
  refine isCoCartesianFibration_tensoredOver hQ.isCoCartesianFibration
    (fun e he hx => isPushforwardClosed_markedVertices (M := Set.univ) hc e.1 (hpow he) hx)
    fun n x hx h => ?_
  refine mem_markedVertices_of_members hq hβ x.1 hx fun i => ?_
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := h i
  exact ⟨e.1, congrArg Subtype.val h₁, h₂, hpow h₃, h₄⟩

end ChainFactorization
