/-
Faithful representations moved between fusions.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionResolution

/-!
# Faithful representations moved between fusions

Resolutions in both directions carry an injective normal representation given on generators to
an injective one. So a faithful action on a Connes fusion whose generators act on one factor or
on the other moves to the fusion with one factor replaced.

## Main results

* `FieldTheoryResults.ConformalNets.IsResolution.exists_rep_injective`: the injective representation.
* `FieldTheoryResults.ConformalNets.exists_rep_moveFirst`, `exists_rep_moveSecond`: on fusions.
-/

universe u

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {κ κ' E E₀ : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
  {Hq : Type u} [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq] [CompleteSpace Hq]
  {Q : VonNeumannAlgebra Hq} {G : Set (Hq →L[ℂ] Hq)}

/-- The identity of a space is a resolution. -/
theorem isResolution_one : IsResolution fun _ : PUnit.{u + 1} => (1 : E →L[ℂ] E) := by
  have h : ∀ v : E, Filter.Tendsto
      (fun s : Finset PUnit.{u + 1} =>
        (∑ i ∈ s, (1 : E →L[ℂ] E).adjoint ∘L (1 : E →L[ℂ] E)) v)
      Filter.atTop (nhds v) := fun v => by
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨Finset.univ, fun s hs => ?_⟩)
    rw [show s = Finset.univ from Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i)]
    simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  refine ⟨fun s => ?_, h⟩
  rcases Finset.eq_empty_or_nonempty s with rfl | hs
  · simp
  · rw [show s = Finset.univ from Finset.eq_univ_of_forall fun i => by
      obtain ⟨j, hj⟩ := hs
      exact Subsingleton.elim i j ▸ hj]
    simpa [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using
      ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E)

/-- **An injective representation moves along resolutions in both directions.** -/
theorem IsResolution.exists_rep_injective {T : κ → (E →L[ℂ] E₀)} {T' : κ' → (E₀ →L[ℂ] E)}
    (hT : IsResolution T) (hT' : IsResolution T') (hG : Q ≤ generated G)
    (π : Q.toStarSubalgebra →⋆ₐ[ℂ] (E₀ →L[ℂ] E₀)) (hπ : IsNormalMap fun x => π x)
    (hπi : Function.Injective π)
    (h : ∀ s ∈ G, ∃ x : Q.toStarSubalgebra, (x : Hq →L[ℂ] Hq) = s ∧ ∃ a b : E →L[ℂ] E,
      (∀ i, T i ∘L a = π x ∘L T i) ∧ (∀ i, T i ∘L b = π (star x) ∘L T i) ∧
        (∀ j, T' j ∘L π x = a ∘L T' j) ∧ ∀ j, T' j ∘L π (star x) = b ∘L T' j) :
    ∃ Φ : Q.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E), IsNormalMap (fun x => Φ x) ∧
      Function.Injective Φ ∧ ∀ x (a : E →L[ℂ] E), (∀ i, T i ∘L a = π x ∘L T i) → Φ x = a := by
  obtain ⟨Φ, hΦ, hΦu⟩ := hT.exists_rep hG π hπ fun s hs => by
    obtain ⟨x, hx, a, b, ha, hb, -, -⟩ := h s hs
    exact ⟨x, hx, a, b, ha, hb⟩
  refine ⟨Φ, hΦ, (injective_iff_map_eq_zero _).2 fun z hz => ?_, hΦu⟩
  have key : ∀ j, T' j ∘L π z = Φ z ∘L T' j := fun j =>
    IsNormalMap.comp_eq_comp_of_generators hG π Φ hπ hΦ (T' j) (fun s hs => by
      obtain ⟨x, hx, a, b, ha, hb, ha', hb'⟩ := h s hs
      exact ⟨x, hx, by rw [hΦu x a ha]; exact ha' j, by rw [hΦu _ b hb]; exact hb' j⟩) z
  refine hπi (Eq.trans (ContinuousLinearMap.ext fun v => hT'.ext fun j => ?_) (map_zero π).symm)
  refine (DFunLike.congr_fun (key j) v).trans ?_
  rw [hz]
  simp

section Fusion

variable {H H' K L L' H₁ H₂ : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {M₁ : VonNeumannAlgebra H} {M₂ : VonNeumannAlgebra H'} {N : VonNeumannAlgebra K}
  {P : VonNeumannAlgebra L} {P' : VonNeumannAlgebra L'} {St : StandardForm N}
  {X : Bimodule M₁ N} {X₀ : Bimodule M₂ N} {Y : Bimodule N P} {Y₀ : Bimodule N P'}
  {Q₁ : VonNeumannAlgebra H₁} {Q₂ : VonNeumannAlgebra H₂}
  (l : NormalStarAlgHom Q₁ Q) (r : NormalStarAlgHom Q₂ Q)

/-- **A faithful action on a fusion moves to another first factor.** -/
theorem exists_rep_moveFirst
    (hgen : Q ≤ generated (Set.range (fun x => (l x).1) ∪ Set.range fun y => (r y).1))
    (F : RelativeTensorProduct St X Y) (F₀ : RelativeTensorProduct St X₀ Y)
    (ρ : Q₁.toStarSubalgebra →⋆ₐ[ℂ] (X.space →L[ℂ] X.space))
    (hρ : ∀ a y, ρ a ∘L (X.right y).unop = (X.right y).unop ∘L ρ a)
    (ρ₀ : Q₁.toStarSubalgebra →⋆ₐ[ℂ] (X₀.space →L[ℂ] X₀.space))
    (hρ₀ : ∀ a y, ρ₀ a ∘L (X₀.right y).unop = (X₀.right y).unop ∘L ρ₀ a)
    (σ : Q₂.toStarSubalgebra →⋆ₐ[ℂ] (Y.space →L[ℂ] Y.space))
    (hσ : ∀ b n, σ b ∘L Y.left n = Y.left n ∘L σ b)
    {T : κ → (X.space →L[ℂ] X₀.space)} {T' : κ' → (X₀.space →L[ℂ] X.space)}
    (hT : IsResolution T) (hT' : IsResolution T')
    (hr : ∀ i y, T i ∘L (X.right y).unop = (X₀.right y).unop ∘L T i)
    (hr' : ∀ j y, T' j ∘L (X₀.right y).unop = (X.right y).unop ∘L T' j)
    (hTρ : ∀ i a, T i ∘L ρ a = ρ₀ a ∘L T i) (hTρ' : ∀ j a, T' j ∘L ρ₀ a = ρ a ∘L T' j)
    (π : Q.toStarSubalgebra →⋆ₐ[ℂ] (F₀.toBimodule.space →L[ℂ] F₀.toBimodule.space))
    (hπ : IsNormalMap fun x => π x) (hπi : Function.Injective π)
    (hπl : ∀ a, π (l a) = F₀.mapFirst F₀ (ρ₀ a) (hρ₀ a))
    (hπr : ∀ b, π (r b) = F₀.mapSecond F₀ (σ b) (hσ b)) :
    ∃ Φ : Q.toStarSubalgebra →⋆ₐ[ℂ] (F.toBimodule.space →L[ℂ] F.toBimodule.space),
      IsNormalMap (fun x => Φ x) ∧ Function.Injective Φ ∧
        (∀ a, Φ (l a) = F.mapFirst F (ρ a) (hρ a)) ∧
          ∀ b, Φ (r b) = F.mapSecond F (σ b) (hσ b) := by
  have ha : ∀ a i, F.mapFirst F₀ (T i) (hr i) ∘L F.mapFirst F (ρ a) (hρ a) =
      π (l a) ∘L F.mapFirst F₀ (T i) (hr i) := fun a i => by
    rw [hπl]
    exact mapFirst_comp_congr (hTρ i a)
  have ha' : ∀ a j, F₀.mapFirst F (T' j) (hr' j) ∘L π (l a) =
      F.mapFirst F (ρ a) (hρ a) ∘L F₀.mapFirst F (T' j) (hr' j) := fun a j => by
    rw [hπl]
    exact mapFirst_comp_congr (hTρ' j a)
  have hb : ∀ b i, F.mapFirst F₀ (T i) (hr i) ∘L F.mapSecond F (σ b) (hσ b) =
      π (r b) ∘L F.mapFirst F₀ (T i) (hr i) := fun b i => by
    rw [hπr]
    exact mapFirst_comp_mapSecond
  have hb' : ∀ b j, F₀.mapFirst F (T' j) (hr' j) ∘L π (r b) =
      F.mapSecond F (σ b) (hσ b) ∘L F₀.mapFirst F (T' j) (hr' j) := fun b j => by
    rw [hπr]
    exact mapFirst_comp_mapSecond
  obtain ⟨Φ, hΦ, hi, hu⟩ :=
    (hT.mapFirst hr F F₀).exists_rep_injective (hT'.mapFirst hr' F₀ F) hgen π hπ hπi <| by
      rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · refine ⟨l a, rfl, _, F.mapFirst F (ρ (star a)) (hρ _), ha a, fun i => ?_, ha' a,
          fun j => ?_⟩
        · rw [← map_star l.toStarAlgHom]; exact ha (star a) i
        · rw [← map_star l.toStarAlgHom]; exact ha' (star a) j
      · refine ⟨r b, rfl, _, F.mapSecond F (σ (star b)) (hσ _), hb b, fun i => ?_, hb' b,
          fun j => ?_⟩
        · rw [← map_star r.toStarAlgHom]; exact hb (star b) i
        · rw [← map_star r.toStarAlgHom]; exact hb' (star b) j
  exact ⟨Φ, hΦ, hi, fun a => hu _ _ (ha a), fun b => hu _ _ (hb b)⟩

/-- **A faithful action on a fusion moves to another second factor.** -/
theorem exists_rep_moveSecond
    (hgen : Q ≤ generated (Set.range (fun x => (l x).1) ∪ Set.range fun y => (r y).1))
    (F : RelativeTensorProduct St X Y) (F₀ : RelativeTensorProduct St X Y₀)
    (ρ : Q₁.toStarSubalgebra →⋆ₐ[ℂ] (X.space →L[ℂ] X.space))
    (hρ : ∀ a y, ρ a ∘L (X.right y).unop = (X.right y).unop ∘L ρ a)
    (σ : Q₂.toStarSubalgebra →⋆ₐ[ℂ] (Y.space →L[ℂ] Y.space))
    (hσ : ∀ b n, σ b ∘L Y.left n = Y.left n ∘L σ b)
    (σ₀ : Q₂.toStarSubalgebra →⋆ₐ[ℂ] (Y₀.space →L[ℂ] Y₀.space))
    (hσ₀ : ∀ b n, σ₀ b ∘L Y₀.left n = Y₀.left n ∘L σ₀ b)
    {T : κ → (Y.space →L[ℂ] Y₀.space)} {T' : κ' → (Y₀.space →L[ℂ] Y.space)}
    (hT : IsResolution T) (hT' : IsResolution T')
    (hl : ∀ i n, T i ∘L Y.left n = Y₀.left n ∘L T i)
    (hl' : ∀ j n, T' j ∘L Y₀.left n = Y.left n ∘L T' j)
    (hTσ : ∀ i b, T i ∘L σ b = σ₀ b ∘L T i) (hTσ' : ∀ j b, T' j ∘L σ₀ b = σ b ∘L T' j)
    (π : Q.toStarSubalgebra →⋆ₐ[ℂ] (F₀.toBimodule.space →L[ℂ] F₀.toBimodule.space))
    (hπ : IsNormalMap fun x => π x) (hπi : Function.Injective π)
    (hπl : ∀ a, π (l a) = F₀.mapFirst F₀ (ρ a) (hρ a))
    (hπr : ∀ b, π (r b) = F₀.mapSecond F₀ (σ₀ b) (hσ₀ b)) :
    ∃ Φ : Q.toStarSubalgebra →⋆ₐ[ℂ] (F.toBimodule.space →L[ℂ] F.toBimodule.space),
      IsNormalMap (fun x => Φ x) ∧ Function.Injective Φ ∧
        (∀ a, Φ (l a) = F.mapFirst F (ρ a) (hρ a)) ∧
          ∀ b, Φ (r b) = F.mapSecond F (σ b) (hσ b) := by
  have ha : ∀ a i, F.mapSecond F₀ (T i) (hl i) ∘L F.mapFirst F (ρ a) (hρ a) =
      π (l a) ∘L F.mapSecond F₀ (T i) (hl i) := fun a i => by
    rw [hπl]
    exact mapFirst_comp_mapSecond.symm
  have ha' : ∀ a j, F₀.mapSecond F (T' j) (hl' j) ∘L π (l a) =
      F.mapFirst F (ρ a) (hρ a) ∘L F₀.mapSecond F (T' j) (hl' j) := fun a j => by
    rw [hπl]
    exact mapFirst_comp_mapSecond.symm
  have hb : ∀ b i, F.mapSecond F₀ (T i) (hl i) ∘L F.mapSecond F (σ b) (hσ b) =
      π (r b) ∘L F.mapSecond F₀ (T i) (hl i) := fun b i => by
    rw [hπr]
    exact mapSecond_comp_congr (hTσ i b)
  have hb' : ∀ b j, F₀.mapSecond F (T' j) (hl' j) ∘L π (r b) =
      F.mapSecond F (σ b) (hσ b) ∘L F₀.mapSecond F (T' j) (hl' j) := fun b j => by
    rw [hπr]
    exact mapSecond_comp_congr (hTσ' j b)
  obtain ⟨Φ, hΦ, hi, hu⟩ :=
    (hT.mapSecond hl F F₀).exists_rep_injective (hT'.mapSecond hl' F₀ F) hgen π hπ hπi <| by
      rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · refine ⟨l a, rfl, _, F.mapFirst F (ρ (star a)) (hρ _), ha a, fun i => ?_, ha' a,
          fun j => ?_⟩
        · rw [← map_star l.toStarAlgHom]; exact ha (star a) i
        · rw [← map_star l.toStarAlgHom]; exact ha' (star a) j
      · refine ⟨r b, rfl, _, F.mapSecond F (σ (star b)) (hσ _), hb b, fun i => ?_, hb' b,
          fun j => ?_⟩
        · rw [← map_star r.toStarAlgHom]; exact hb (star b) i
        · rw [← map_star r.toStarAlgHom]; exact hb' (star b) j
  exact ⟨Φ, hΦ, hi, fun a => hu _ _ (ha a), fun b => hu _ _ (hb b)⟩

end Fusion

end FieldTheoryResults.ConformalNets
