import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.FamilyMap
import Canon.Lemmas.InfinityCat.KanExtension.InitialSectionOver
import Canon.Lemmas.InfinityCat.KanExtension.LeftUnique

/-!
# Restriction of families to a smaller shape

Families on a simplicial set over the interval restrict along maps over the interval.  A family on
the nerve of a category that is a left Kan extension from a class of objects, which contains the
ends, is initial over its restriction to this class.

## Main results

* `Checks.MoritaMapping.exists_restrictFamilies`
* `Checks.MoritaMapping.isInitialOver_restrictFamilies`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C S S' : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}
  {π : S ⟶ interval.{u}} {π' : S' ⟶ interval.{u}} {M : Set (S _⦋1⦌)} {M' : Set (S' _⦋1⦌)}

/-- A map over the interval respects the ends. -/
theorem exists_endPart_lift {q : S' ⟶ S} (hq : q ≫ π = π') (v : Fin 2) :
    ∃ k : (endPart π' v : SSet.{u}) ⟶ endPart π v, k ≫ (endPart π v).ι = (endPart π' v).ι ≫ q ∧
      k ≫ endPart.base π v = endPart.base π' v := by
  have hr : Subcomplex.range ((endPart π' v).ι ≫ q) ≤ endPart π v := by
    rintro d _ ⟨⟨x, y, hy⟩, rfl⟩
    exact ⟨y, hy.trans (congrArg (fun φ => φ.app d x) hq).symm⟩
  refine ⟨Subcomplex.lift _ hr, Subcomplex.lift_ι _ _, ?_⟩
  rw [endPart.base, ← Category.assoc, Subcomplex.lift_ι, Category.assoc, ← Category.assoc q, hq]
  rfl

/-- **Restriction of families** along a map over the interval. -/
theorem exists_restrictFamilies {q : S' ⟶ S} (hq : q ≫ π = π') (hM : ∀ e ∈ M', q.app _ e ∈ M) :
    ∃ r : (shapeFamilies p A B π M : SSet.{u}) ⟶ shapeFamilies p A B π' M',
      r ≫ shapeFamilies.proj p A B π' M' = shapeFamilies.proj p A B π M ∧
      ∀ {T : SSet.{u}} (g : T ⟶ (shapeFamilies p A B π M : SSet.{u})),
        shapeMap (g ≫ r) = q ▷ T ≫ shapeMap g := by
  let E : SSet.{u} := shapeFamilies p A B π M
  obtain ⟨r, hr, hrp⟩ := exists_shapeMap (A := A) (B := B) (M := M') (q ▷ E ≫ shapeMap (𝟙 E))
    (shapeFamilies.proj p A B π M)
    (by
      rw [Category.assoc, shapeMap_comp, Category.id_comp, tensorHom_def_assoc,
        ← comp_whiskerRight_assoc, hq, tensorHom_def_assoc])
    (fun v => by
      obtain ⟨k, hk, hkb⟩ := exists_endPart_lift hq v
      rw [← comp_whiskerRight_assoc, ← hk, comp_whiskerRight_assoc, endPart_shapeMap,
        Category.id_comp, tensorHom_def_assoc, ← comp_whiskerRight_assoc, hkb,
        tensorHom_def_assoc])
    fun e he t => isCoCartesianEdge_shapeMap (𝟙 E) (hM e he) t
  refine ⟨r, hrp, fun {T} g => ?_⟩
  rw [shapeMap_precomp, hr, whisker_exchange_assoc, ← shapeMap_precomp, Category.comp_id]

theorem familyMap_restrict {q : S' ⟶ S}
    {r : (shapeFamilies p A B π M : SSet.{u}) ⟶ shapeFamilies p A B π' M'}
    (hr : ∀ {T : SSet.{u}} (g : T ⟶ (shapeFamilies p A B π M : SSet.{u})),
      shapeMap (g ≫ r) = q ▷ T ≫ shapeMap g)
    (l : (shapeFamilies p A B π M : SSet.{u}) _⦋0⦌) :
    familyMap (r.app _ l) = q ≫ familyMap l := by
  have h := hr (𝟙 _)
  rw [Category.id_comp] at h
  rw [familyMap_app, h]
  rfl

/-- A map whose restriction is a family has the given algebras at the ends. -/
theorem endPart_comp_of_restrict {q : S' ⟶ S} (hq : q ≫ π = π')
    (hY : ∀ v n, ∀ x ∈ (endPart π v).obj n, ∃ y, q.app n y = x) {F : S ⟶ C}
    {d : (shapeFamilies p A B π' M' : SSet.{u}) _⦋0⦌} (hF : q ≫ F = familyMap d) (v : Fin 2) :
    (endPart π v).ι ≫ F =
      lift (endPart.base π v) (SSet.const ((shapeFamilies.proj p A B π' M').app _ d)) ≫
        inv (NDelta.split.{u} m) ≫ ![A, B] v := by
  ext n ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := hY v n x hx
  have hy : π'.app n y = π.app n (q.app n y) := congrArg (fun φ => φ.app n y) hq.symm
  have hy' : y ∈ (endPart π' v).obj n := by
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, hz.trans hy.symm⟩
  refine (congrArg (fun φ => φ.app n y) hF).trans
    ((congrArg (fun φ => φ.app n ⟨y, hy'⟩) (endPart_familyMap d v)).trans ?_)
  exact congrArg (fun z => (inv (NDelta.split.{u} m) ≫ ![A, B] v).app n
    ((NDelta.overProj.{u} _).app n z, (SSet.const (X := S')
      ((shapeFamilies.proj p A B π' M').app _ d)).app n y)) hy

/-- **A left Kan extension is initial over its restriction**, as a family. -/
theorem isInitialOver_restrictFamilies [InnerFibration p] {Q : Type u} [Category.{0} Q]
    {Y : Q → Prop} {π : nerve Q ⟶ interval.{u}} {M : Set ((nerve Q) _⦋1⦌)}
    (hY : ∀ v, endPart π v ≤ KanExtension.chainsIn fun b : Qᵒᵖ ↦ Y b.unop)
    (e : S' ≅ (KanExtension.chainsIn fun b : Qᵒᵖ ↦ Y b.unop : SSet.{u})) {q : S' ⟶ nerve Q}
    (he : e.hom ≫ (KanExtension.chainsIn _).ι = q) (hq : q ≫ π = π')
    {r : (shapeFamilies p A B π M : SSet.{u}) ⟶ shapeFamilies p A B π' M'}
    (hrp : r ≫ shapeFamilies.proj p A B π' M' = shapeFamilies.proj p A B π M)
    (hr : ∀ {T : SSet.{u}} (g : T ⟶ (shapeFamilies p A B π M : SSet.{u})),
      shapeMap (g ≫ r) = q ▷ T ≫ shapeMap g)
    {l : (shapeFamilies p A B π M : SSet.{u}) _⦋0⦌}
    (hl : ∀ b, ¬ Y b → NerveCone.IsColimitOver p
      (nerveMap (KanExtension.cone Y (ComposableArrows.mk₀ b)) ≫ familyMap l)) :
    IsInitialOver r l := by
  intro n σ τ hστ hσ
  have hh : e.inv ≫ q = (KanExtension.chainsIn _).ι := by rw [← he, e.inv_hom_id_assoc]
  have hhπ : e.inv ≫ π' = (KanExtension.chainsIn _).ι ≫ π := by rw [← hq, ← Category.assoc, hh]
  let τ' := τ ≫ shapeFamilies.proj p A B π' M'
  have hσp : σ ≫ shapeFamilies.proj p A B π M = ∂Δ[n + 1].ι ≫ τ' := by
    rw [← hrp, ← Category.assoc, hστ, Category.assoc]
  obtain ⟨G, hG, hGB, hGp⟩ := KanExtension.exists_extension_over_of_isColimitOver (q := p) Y
    ((π ⊗ₘ τ') ≫ intervalBase.{u} m) (shapeMap σ) (e.inv ▷ _ ≫ shapeMap τ)
    (by rw [shapeMap_comp, hσp, tensorHom_def', tensorHom_def', whiskerLeft_comp_assoc,
      Category.assoc])
    (by rw [Category.assoc, shapeMap_comp, tensorHom_def_assoc, ← comp_whiskerRight_assoc, hhπ,
      comp_whiskerRight_assoc, tensorHom_def_assoc])
    (by
      rw [whisker_exchange_assoc, ← shapeMap_precomp, ← hστ, hr, ← comp_whiskerRight_assoc, hh])
    (fun b hb => by
      rw [← familyMap_app, hσ]
      exact hl b hb)
  have hc : ∀ i ∈ M, ∀ t, IsCoCartesianEdge p (G.app _ (i, (Δ[n + 1] : SSet.{u}).σ 0 t)) :=
      fun i hi t => by
    obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    refine (congrArg (fun φ => IsCoCartesianEdge p (φ.app _ (i, (∂Δ[n + 1] : SSet.{u}).σ 0
      (boundaryVertex n a)))) hG).mpr (isCoCartesianEdge_shapeMap σ hi _)
  obtain ⟨f, hf, hfp⟩ := exists_shapeMap (A := A) (B := B) (M := M) G τ' hGp (fun v => by
    ext d ⟨x, t⟩
    let y : S'.obj d := e.inv.app d ⟨x.1, hY v d x.2⟩
    have hy : π'.app d y = π.app d x.1 :=
      congrArg (fun φ => φ.app d ⟨x.1, hY v d x.2⟩) hhπ
    have hy' : y ∈ (endPart π' v).obj d := by
      obtain ⟨z, hz⟩ := x.2
      exact ⟨z, hz.trans hy.symm⟩
    refine (congrArg (fun φ => φ.app d (⟨x.1, hY v d x.2⟩, t)) hGB).trans
      ((congrArg (fun φ => φ.app d (⟨y, hy'⟩, t)) (endPart_shapeMap τ v)).trans ?_)
    refine congrArg (fun z => (inv (NDelta.split.{u} m) ≫ ![A, B] v).app d
      ((NDelta.overProj.{u} _).app d z, τ'.app d t)) hy) hc
  refine ⟨f, hom_shapeFamilies_ext ?_ ?_, hom_shapeFamilies_ext ?_ ?_⟩
  · rw [shapeMap_precomp, hf, hG]
  · rw [Category.assoc, hfp, hσp]
  · rw [hr, hf, ← he, comp_whiskerRight_assoc, hGB, ← comp_whiskerRight_assoc, e.hom_inv_id,
      id_whiskerRight, Category.id_comp]
  · rw [Category.assoc, hrp, hfp]

end Checks.MoritaMapping

end
