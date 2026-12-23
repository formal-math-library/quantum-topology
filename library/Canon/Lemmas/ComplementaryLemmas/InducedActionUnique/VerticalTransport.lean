/-
Transport over `N(Δᵒᵖ)` that leaves a second structure as it is.
-/
import Canon.Lemmas.InfinityCat.Monadicity.EvaluationTensored
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.ElementsSymmetry
import Canon.Lemmas.InfinityCat.FamilyTransport
import Canon.Lemmas.InfinityCat.Monadicity.Deformation
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.NerveSquares

/-!
# Transport that leaves a second structure as it is

Let `X` have a coCartesian fibration to `N(Δᵒᵖ)` and an isofibration `ρ` to `A` that sends
coCartesian edges to invertible edges.  Then transport in `X` can be chosen to keep the image in
`A`.

## Main results

* `ComplementaryLemmas.InducedActionUnique.exists_isCoCartesianEdge_over_id`: an edge of `N(Δᵒᵖ)` has a
  coCartesian lift with a degenerate image in `A`.
* `ComplementaryLemmas.InducedActionUnique.exists_isCoCartesianTransformation_over_id`: transport between
  fibres can be chosen to be a map over `A`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace ComplementaryLemmas.InducedActionUnique

variable {X A : SSet.{u}} {π : X ⟶ NDelta.{u} 1} {ρ : X ⟶ A}

/-- An edge of `N(Δᵒᵖ)` has a coCartesian lift with a degenerate image in `A`. -/
theorem exists_isCoCartesianEdge_over_id (hπ : IsCoCartesianFibration π)
    (hρ : InfinityCat.IsIsofibration ρ)
    (h : ∀ e : X _⦋1⦌, IsCoCartesianEdge π e → IsInvertibleEdge (Edge.mk' (ρ.app _ e)))
    (x : X _⦋0⦌) (f : (NDelta.{u} 1) _⦋1⦌) (hf : (NDelta.{u} 1).δ 1 f = π.app _ x) :
    ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧
      ρ.app _ e = A.σ 0 (ρ.app _ x) := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have := hρ.1
  have := hρ.2.1
  obtain ⟨e, rfl, rfl, hc⟩ := hπ.2 x f hf
  obtain ⟨I⟩ := (h e hc).nonempty_invStruct
  obtain ⟨x', g, ⟨J⟩, hg⟩ := hρ.2.2.2 (X.δ 0 e) (A.δ 1 (ρ.app _ e))
    (Edge.mk I.inv.edge (I.inv.src_eq.trans (δ_naturality_apply ρ 0 e).symm) I.inv.tgt_eq)
    ⟨(Edge.InvStruct.invStructInv I).ofEq rfl⟩
  obtain ⟨σ, h₂, h₀, hσ⟩ := exists_two_simplex_of_innerFibration hρ.2.2.1 e g.edge g.src_eq.symm
    I.homInvId.simplex I.homInvId.d₂ (I.homInvId.d₀.trans hg.symm)
  refine ⟨X.δ 1 σ, ?_, ?_, ?_, ?_⟩
  · rw [← h₂]
    exact δ_comp_δ_self_apply (i := (1 : Fin 2)) σ
  · have hd : (NDelta.{u} 1).δ 0 (π.app _ σ) = (NDelta.{u} 1).σ 0 (π.app _ (X.δ 0 e)) := by
      rw [← δ_naturality_apply, h₀]
      exact Monadicity.eq_σ_of_invStruct ⟨J.map π⟩
    have hs : π.app _ σ = (NDelta.{u} 1).σ 1 (π.app _ e) := LanglandsTheory.Hecke.nerve_triangle_ext
      ((δ_naturality_apply π 2 σ).symm.trans
        ((congrArg (π.app _) h₂).trans (δ_comp_σ_succ_apply 1 _).symm))
      (hd.trans ((congrArg _ (δ_naturality_apply π 0 e)).trans
        (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).symm))
    rw [δ_naturality_apply, hs]
    exact δ_comp_σ_self_apply 1 _
  · exact IsCoCartesianEdge.long_of_triangle hπ.1 σ (h₂.symm ▸ hc)
      (h₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hπ.1 g ⟨J.ofEq rfl⟩)
  · rw [δ_naturality_apply, hσ, I.homInvId.d₁, δ_naturality_apply]
    rfl

/-- The pair of an inner fibration and a map to `N(Δᵒᵖ)` is an inner fibration. -/
theorem innerFibration_lift (π : X ⟶ NDelta.{u} 1) (hρ : InnerFibration ρ) :
    InnerFibration (lift π ρ) := by
  rw [innerFibration_iff]
  intro K L ι hι
  obtain @⟨n, i, h0, hn⟩ := id hι
  constructor
  intro σ τ sq
  have sq' : CommSq σ Λ[n + 2, i].ι ρ (τ ≫ snd _ _) := ⟨by rw [← sq.w_assoc, lift_snd]⟩
  have := ((innerFibration_iff _).1 hρ _ hι).sq_hasLift sq'
  refine ⟨⟨⟨sq'.lift, sq'.fac_left, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩⟩⟩
  · refine hom_ext_of_subcomplex (Y := nerve (DeltaN.{u} 1)ᵒᵖ) _ (horn.spineId i h0 hn) rfl ?_
    exact (sq'.fac_left_assoc π).trans
      ((congrArg (σ ≫ ·) (lift_fst π ρ)).symm.trans (sq.w_assoc (fst _ _)))
  · rw [Category.assoc, lift_snd, sq'.fac_right]

/-- **Transport over `N(Δᵒᵖ)` can be chosen to be a map over `A`.** -/
theorem exists_isCoCartesianTransformation_over_id (hπ : IsCoCartesianFibration π)
    (hρ : InfinityCat.IsIsofibration ρ)
    (h : ∀ e : X _⦋1⦌, IsCoCartesianEdge π e → IsInvertibleEdge (Edge.mk' (ρ.app _ e)))
    {s t : (NDelta.{u} 1) _⦋0⦌} (f : Edge s t) :
    ∃ (H : (fibre π s : SSet.{u}) ⊗ Δ[1] ⟶ X) (F : (fibre π s : SSet.{u}) ⟶ fibre π t),
      IsCoCartesianTransformation π f.edge H ∧ H ≫ ρ = fst _ _ ≫ (fibre π s).ι ≫ ρ ∧
        ι₀ ≫ H = (fibre π s).ι ∧ ι₁ ≫ H = F ≫ (fibre π t).ι := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have := hρ.2.1
  have := innerFibration_fst (NDelta.{u} 1) A
  have : Quasicategory (NDelta.{u} 1 ⊗ A) := quasicategory_of_innerFibration (fst (NDelta.{u} 1) A)
  have := innerFibration_lift π hρ.2.2.1
  have hex := fun x : (fibre π s : SSet.{u}) _⦋0⦌ =>
    exists_isCoCartesianEdge_over_id hπ hρ h x.1 f.edge (f.src_eq.trans
      ((congrArg (fun φ : (fibre π s : SSet.{u}) ⟶ NDelta.{u} 1 => φ.app _ x)
        (fibre_ι_comp π s)).trans (const_app_zero s x)).symm)
  choose e he₁ he₂ hc he₃ using hex
  have hk : ∀ k, (lift π ρ).app _ (e k) = yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫
      lift (fst _ _ ≫ yonedaEquiv.symm f.edge) (snd _ _ ≫ (fibre π s).ι ≫ ρ)) := fun k => by
    rw [comp_lift, lift_fst_assoc, lift_snd_assoc, Category.id_comp, const_comp]
    exact Prod.ext ((he₂ k).trans (yonedaEquiv.apply_symm_apply _).symm)
      ((he₃ k).trans (yonedaEquiv_const_one _).symm)
  obtain ⟨l, hl, hl₀, hle⟩ := Monadicity.exists_lift_homotopy_of_components (p := lift π ρ)
    (fibre π s).ι (lift (fst _ _ ≫ yonedaEquiv.symm f.edge) (snd _ _ ≫ (fibre π s).ι ≫ ρ))
    (by
      rw [comp_lift, comp_lift, lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp,
        fibre_ι_comp]
      exact congrArg (fun y => lift (SSet.const y) _)
        (yonedaEquiv_symm_app_zero f.edge ▸ f.src_eq).symm)
    e he₁ hk fun k =>
      IsCoCartesianEdge.of_comp ‹_› (q := fst _ _) ((lift_fst π ρ).symm ▸ hc k)
        (isCoCartesianEdge_fst_of_invertible
          ((congrArg A.IsInvertibleEdge (he₃ k)).mpr ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩))
  let H : (fibre π s : SSet.{u}) ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ l
  have hlπ : l ≫ π = fst _ _ ≫ yonedaEquiv.symm f.edge := by
    simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hl
  have hlρ : l ≫ ρ = snd _ _ ≫ (fibre π s).ι ≫ ρ := by
    simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hl
  have hπ' : H ≫ π = snd _ _ ≫ yonedaEquiv.symm f.edge := by
    rw [Category.assoc, hlπ, lift_fst_assoc]
  refine ⟨H, Subcomplex.lift (ι₁ ≫ H) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hπ', ι₁_snd_yonedaEquiv_symm, f.tgt_eq])), ⟨hπ', fun k => ?_⟩, ?_, ?_,
    (Subcomplex.lift_ι _ _).symm⟩
  · rw [comp_lift_assoc, lift_snd, lift_fst, hle]
    exact hc k
  · rw [Category.assoc, hlρ, lift_snd_assoc]
  · rw [comp_lift_assoc, ι₀_snd, ι₀_fst]
    exact hl₀

end ComplementaryLemmas.InducedActionUnique
