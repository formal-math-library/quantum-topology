/-
Replacing a copy of a ball in a system with one colour of faces.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ValueCongr
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedReplace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.System

/-!
# Replacements and renumberings in systems with one colour

A ball whose two systems have one colour of faces changes a system with that colour that contains
a copy of the first into one with the same free faces and with maps in the ratio of the two
drawings.  Systems counted in two orders have smooth ends and maps together.

## Main results

* `FieldTheoryResults.Orbifold.exists_replace_const`: the new system, its coupons and its maps.
* `FieldTheoryResults.Orbifold.hasSmoothEnds_iff_of_reindex`,
  `FieldTheoryResults.Orbifold.isGraphMap_iff_of_reindex`: systems counted in two orders.
-/

open Set Function
open CategoryTheory MonoidalCategory DefectTQFT TensorCat DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface} {X : C}

/-- **A replacement in a system with one colour.** -/
theorem exists_replace_const (Z : RTTheory k θ r) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) {l m : ℕ} (M : ModelBall C Bool l)
    [ContractibleSpace M.space] (g : ∀ i, Fin (M.system i).card → (X ⊗ X ⟶ X ⊗ X))
    (hdata : ∀ i, M.data i = constData X (g i)) {r₀ r₁ : k}
    (hrel : r₁ • (M.drawing true).presentedVal hθ.1.2 M.isCentred_bottom M.isCentred_top =
      r₀ • (M.drawing false).presentedVal hθ.1.2 M.isCentred_bottom M.isCentred_top)
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (hT : T.IsOriented V.orientation) (f : Fin T.card → (X ⊗ X ⟶ X ⊗ X))
    (embed : C(M.space, V.carrier)) (inner₀ : Fin (M.system false).card ↪ Fin T.card)
    (outside₀ : Fin m ↪ Fin T.card) (range_outside : range outside₀ = (range inner₀)ᶜ)
    (cell_inner : ∀ t y, T.cell (inner₀ t) y = embed ((M.system false).cell t y))
    (positive_inner : ∀ t, T.positive (inner₀ t) = (M.system false).positive t)
    (hint : ∀ x y : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space → embed x = embed y → x = y)
    (hoff : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space →
      ∀ o y, T.cell (outside₀ o) y ≠ embed x)
    (hB : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space →
      embed x ∉ (𝓡∂ (2 + 1)).boundary V.carrier)
    (hf : ∀ t, f (inner₀ t) = g false t) :
    ∃ (T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier))
      (f' : Fin T'.card → (X ⊗ X ⟶ X ⊗ X))
      (inner : Fin (M.system true).card ↪ Fin T'.card) (outside : Fin m ↪ Fin T'.card),
      range outside = (range inner)ᶜ ∧
      (∀ t y, T'.cell (inner t) y = embed ((M.system true).cell t y)) ∧
      (∀ t, T'.positive (inner t) = (M.system true).positive t) ∧
      (∀ o, T'.cell (outside o) = T.cell (outside₀ o)) ∧
      (∀ o, T'.positive (outside o) = T.positive (outside₀ o)) ∧
      (∀ t, f' (inner t) = g true t) ∧ (∀ o, f' (outside o) = f (outside₀ o)) ∧
      T'.IsOriented V.orientation ∧
      (HasSmoothEnds (constData (T := T') X f') ↔ HasSmoothEnds (constData (T := T) X f)) ∧
      (HasSmoothEnds (constData (T := T) X f) → ∀ n, ∃ a a',
        (constData (T := T) X f).IsGraphMap Z.map n a ∧
          (constData (T := T') X f').IsGraphMap Z.map n a' ∧ r₁ • a' = r₀ • a) := by
  classical
  obtain ⟨T', inner, outside, hrange, hci, hpi, hco, hpo, hor, hmaps⟩ :=
    exists_replace_constData Z hθ hr M hdata hrel hT embed inner₀ outside₀ range_outside
      cell_inner positive_inner hint hoff hB
  let f' : Fin T'.card → (X ⊗ X ⟶ X ⊗ X) := fun t =>
    if h : t ∈ range inner then g true h.choose else f (outside₀ (hrange.symm.subset h).choose)
  have hfi : ∀ t, f' (inner t) = g true t := fun t => by
    simp only [f', dif_pos (mem_range_self t)]
    rw [inner.injective (mem_range_self (f := inner) t).choose_spec]
  have hfo : ∀ o, f' (outside o) = f (outside₀ o) := fun o => by
    have h : outside o ∉ range inner := hrange.subset ⟨o, rfl⟩
    simp only [f', dif_neg h]
    rw [outside.injective (hrange.symm.subset h).choose_spec]
  exact ⟨T', f', inner, outside, hrange, hci, hpi, hco, hpo, hfi, hfo, hor,
    hmaps f f' hf hfi hfo⟩

section Reindex

variable {T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {σ : Fin T.card ≃ Fin T'.card} (hre : TetraSystem.IsReindex T T' σ)
  {f : Fin T.card → (X ⊗ X ⟶ X ⊗ X)} {f' : Fin T'.card → (X ⊗ X ⟶ X ⊗ X)}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C] in
include hre in
/-- Systems counted in two orders have smooth ends together. -/
theorem hasSmoothEnds_iff_of_reindex :
    HasSmoothEnds (constData (T := T') X f') ↔ HasSmoothEnds (constData (T := T) X f) := by
  have key : ∀ {T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
      {σ : Fin T.card ≃ Fin T'.card} {f : Fin T.card → (X ⊗ X ⟶ X ⊗ X)}
      {f' : Fin T'.card → (X ⊗ X ⟶ X ⊗ X)}, TetraSystem.IsReindex T T' σ →
      HasSmoothEnds (constData (T := T) X f) → HasSmoothEnds (constData (T := T') X f') := by
    intro T T' σ f f' hre hd
    refine ⟨fun a ha => ?_, hre.marksMatch (fun _ => rfl) hd.marksMatch⟩
    obtain ⟨a, rfl⟩ := TetraSystem.IsReindex.exists_face (σ := σ) a
    simp only [hre.chart]
    exact hd.free_smooth a ((hre.mate_eq_none a).1 ha)
  exact ⟨key hre.symm, key hre⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
include hre in
/-- Systems counted in two orders have the same maps. -/
theorem isGraphMap_iff_of_reindex (hf : ∀ t, f' (σ t) = f t) (Z : RTTheory k θ r) {n : ℤ}
    (a : Z.obj S ⟶ Z.obj S') :
    (constData (T := T') X f').IsGraphMap Z.map n a ↔
      (constData (T := T) X f).IsGraphMap Z.map n a :=
  ⟨fun h => hre.symm.isGraphMap (d := constData X f') (d' := constData X f) (fun _ => rfl)
      (fun t => congrArg Arrow.mk ((hf _).symm.trans (congrArg f' (σ.apply_symm_apply t)))) h,
    fun h => hre.isGraphMap (d := constData X f) (d' := constData X f') (fun _ => rfl)
      (fun t => congrArg Arrow.mk (hf t)) h⟩

end Reindex

end FieldTheoryResults.Orbifold

end
