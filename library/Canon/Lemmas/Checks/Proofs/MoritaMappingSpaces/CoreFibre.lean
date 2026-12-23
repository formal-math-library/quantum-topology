import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.CoreFibration
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# Chains in a strict fibre over two infinity-categories

Let two maps out of an infinity-category be jointly an inner fibration along which equivalences
lift.  Then the spaces of chains of the infinity-category are a Kan fibration over the products of
those of the two targets, and the strict fibre over two constant chains is the space of chains of
the strict fibre.

## Main results

* `Checks.MoritaMapping.fibration_lift_coreMap_ihom_map`
* `Checks.MoritaMapping.isPullback_coreMap_ihom_map`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits HomotopicalAlgebra
  SSet.modelCategoryQuillen InfinityCat
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace Checks.MoritaMapping

/-- Equivalences lift along a map with given starts. -/
def LiftsEquivalences {S B : SSet.{u}} (F : S ⟶ B) : Prop :=
  ∀ (x : S _⦋0⦌) (e : B _⦋1⦌), B.δ 1 e = F.app _ x → IsEquivalenceEdge_o (Edge.mk' e) →
    ∃ s : S _⦋1⦌, S.δ 1 s = x ∧ F.app _ s = e ∧ IsEquivalenceEdge_o (Edge.mk' s)

variable {S B₀ B₁ W : SSet.{u}} [Quasicategory S] [Quasicategory B₀] [Quasicategory B₁]
  {r₀ : S ⟶ B₀} {r₁ : S ⟶ B₁} [InnerFibration (lift r₀ r₁)]

/-- Families of invertible maps to a product are pairs of such families. -/
theorem isIso_lift_coreMap_ihom_map (D X Y : SSet.{u}) [Quasicategory X] [Quasicategory Y] :
    IsIso (lift (coreMap ((ihom D).map (fst X Y))) (coreMap ((ihom D).map (snd X Y)))) := by
  have := kanComplex_core_of_innerHorns ((ihom D).obj X)
  have := kanComplex_core_of_innerHorns ((ihom D).obj Y)
  have := HigherCat.kanComplex_tensor (core ((ihom D).obj X) : SSet.{u}) (core ((ihom D).obj Y))
  let u : (core ((ihom D).obj X) : SSet.{u}) ⊗ (core ((ihom D).obj Y) : SSet.{u}) ⟶
      (ihom D).obj (X ⊗ Y) :=
    MonoidalClosed.curry (lift (MonoidalClosed.uncurry (fst _ _ ≫ (core _).ι))
      (MonoidalClosed.uncurry (snd _ _ ≫ (core _).ι)))
  have h₁ : u ≫ (ihom D).map (fst X Y) = fst _ _ ≫ (core _).ι := by
    rw [← MonoidalClosed.curry_natural_right, lift_fst, MonoidalClosed.curry_uncurry]
  have h₂ : u ≫ (ihom D).map (snd X Y) = snd _ _ ≫ (core _).ι := by
    rw [← MonoidalClosed.curry_natural_right, lift_snd, MonoidalClosed.curry_uncurry]
  have hι : ∀ {T : SSet.{u}} {v w : T ⟶ (ihom D).obj (X ⊗ Y)},
      v ≫ (ihom D).map (fst X Y) = w ≫ (ihom D).map (fst X Y) →
      v ≫ (ihom D).map (snd X Y) = w ≫ (ihom D).map (snd X Y) → v = w := fun h h' =>
    MonoidalClosed.uncurry_injective (CartesianMonoidalCategory.hom_ext _ _
      (by rw [← MonoidalClosed.uncurry_natural_right, h, MonoidalClosed.uncurry_natural_right])
      (by rw [← MonoidalClosed.uncurry_natural_right, h', MonoidalClosed.uncurry_natural_right]))
  refine ⟨Subcomplex.lift u (range_le_core_of_kanComplex u), (cancel_mono (core _).ι).1 (hι ?_ ?_),
    CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono (core _).ι).1 ?_)
      ((cancel_mono (core _).ι).1 ?_)⟩
  · simp [h₁]
  · simp [h₂]
  · simp [h₁]
  · simp [h₂]

/-- Chains of equivalences lift: the spaces of chains are a Kan fibration. -/
theorem fibration_lift_coreMap_ihom_map (hr : LiftsEquivalences (lift r₀ r₁)) (D : SSet.{u}) :
    Fibration (lift (coreMap ((ihom D).map r₀)) (coreMap ((ihom D).map r₁))) := by
  have := quasicategory_tensorObj B₀ B₁
  have := fibration_coreMap_ihom_map (lift r₀ r₁) hr D
  have := isIso_lift_coreMap_ihom_map D B₀ B₁
  have e : lift (coreMap ((ihom D).map r₀)) (coreMap ((ihom D).map r₁)) =
      coreMap ((ihom D).map (lift r₀ r₁)) ≫
        lift (coreMap ((ihom D).map (fst B₀ B₁))) (coreMap ((ihom D).map (snd B₀ B₁))) := by
    rw [CartesianMonoidalCategory.comp_lift, ← coreMap_comp, ← coreMap_comp, ← Functor.map_comp,
      ← Functor.map_comp, lift_fst, lift_snd]
  rw [e]
  infer_instance

omit [Quasicategory S] [Quasicategory B₀] in
/-- A family of chains maps to a constant chain exactly when all its terms lie over the vertex. -/
theorem comp_coreMap_ihom_map_eq_iff {D T : SSet.{u}}
    (u : T ⟶ (core ((ihom D).obj S) : SSet.{u})) {b : Δ[0] ⟶ B₀}
    {c : Δ[0] ⟶ (core ((ihom D).obj B₀) : SSet.{u})}
    (h : MonoidalClosed.uncurry (c ≫ (core _).ι) = snd _ _ ≫ b) (t : T ⟶ Δ[0])
    (t' : D ⊗ T ⟶ Δ[0]) :
    u ≫ coreMap ((ihom D).map r₀) = t ≫ c ↔
      MonoidalClosed.uncurry (u ≫ (core _).ι) ≫ r₀ = t' ≫ b := by
  have e₁ : MonoidalClosed.uncurry ((u ≫ coreMap ((ihom D).map r₀)) ≫ (core _).ι) =
      MonoidalClosed.uncurry (u ≫ (core _).ι) ≫ r₀ := by
    rw [Category.assoc, coreMap_ι, ← Category.assoc, MonoidalClosed.uncurry_natural_right]
  have e₂ : MonoidalClosed.uncurry ((t ≫ c) ≫ (core _).ι) = t' ≫ b := by
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, h, ← Category.assoc]
    exact congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [← e₁, ← e₂]
  exact ⟨fun h => by rw [h], fun h =>
    (cancel_mono (core _).ι).1 (MonoidalClosed.uncurry_injective h)⟩

/-- The space of chains of a strict fibre is the strict fibre of the spaces of chains over the two
constant chains. -/
theorem isPullback_coreMap_ihom_map (hr : LiftsEquivalences (lift r₀ r₁)) {w : W ⟶ S}
    {b₀ : Δ[0] ⟶ B₀} {b₁ : Δ[0] ⟶ B₁}
    (hw : IsPullback w (stdSimplex.isTerminalObj₀.from W) (lift r₀ r₁) (lift b₀ b₁)) (D : SSet.{u})
    {c₀ : Δ[0] ⟶ (core ((ihom D).obj B₀) : SSet.{u})}
    {c₁ : Δ[0] ⟶ (core ((ihom D).obj B₁) : SSet.{u})}
    (h₀ : MonoidalClosed.uncurry (c₀ ≫ (core _).ι) = snd _ _ ≫ b₀)
    (h₁ : MonoidalClosed.uncurry (c₁ ≫ (core _).ι) = snd _ _ ≫ b₁)
    (t : (core ((ihom D).obj W) : SSet.{u}) ⟶ Δ[0]) :
    IsPullback (coreMap ((ihom D).map w)) t
      (lift (coreMap ((ihom D).map r₀)) (coreMap ((ihom D).map r₁))) (lift c₀ c₁) := by
  have := quasicategory_tensorObj B₀ B₁
  have := fibration_coreMap_ihom_map_o (lift r₀ r₁) hr D
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  have := kanComplex_core_of_quasicategory ((ihom D).obj (Δ[0] : SSet.{u}))
  have : InnerFibration (stdSimplex.isTerminalObj₀.from W) :=
    ⟨MorphismProperty.of_isPullback hw InnerFibration.mem⟩
  have : Quasicategory W := quasicategory_of_innerFibration (stdSimplex.isTerminalObj₀.from W)
  have key := core_eq_preimage_inf (hw.flip.map (ihom D))
  have hm : Mono w := ⟨fun u v h => hw.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have : Mono (coreMap ((ihom D).map w)) :=
    ⟨fun u v h => (cancel_mono ((core _).ι ≫ (ihom D).map w)).1 (by
      rw [← coreMap_ι, ← Category.assoc, h, Category.assoc])⟩
  have hw₀ : w ≫ r₀ = stdSimplex.isTerminalObj₀.from W ≫ b₀ := by
    have := hw.w =≫ fst _ _
    rwa [Category.assoc, Category.assoc, lift_fst, lift_fst] at this
  have hw₁ : w ≫ r₁ = stdSimplex.isTerminalObj₀.from W ≫ b₁ := by
    have := hw.w =≫ snd _ _
    rwa [Category.assoc, Category.assoc, lift_snd, lift_snd] at this
  refine IsPullback.mk' ?_ (fun T u v h _ => (cancel_mono (coreMap ((ihom D).map w))).1 h)
    fun T u v h => ?_
  · rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift]
    congr 1
    · refine (comp_coreMap_ihom_map_eq_iff _ h₀ _ (stdSimplex.isTerminalObj₀.from _)).2 ?_
      rw [coreMap_ι, MonoidalClosed.uncurry_natural_right, Category.assoc, hw₀, ← Category.assoc]
      exact congrArg (· ≫ b₀) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · refine (comp_coreMap_ihom_map_eq_iff _ h₁ _ (stdSimplex.isTerminalObj₀.from _)).2 ?_
      rw [coreMap_ι, MonoidalClosed.uncurry_natural_right, Category.assoc, hw₁, ← Category.assoc]
      exact congrArg (· ≫ b₁) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · have hG : MonoidalClosed.uncurry (u ≫ (core _).ι) ≫ lift r₀ r₁ =
        stdSimplex.isTerminalObj₀.from _ ≫ lift b₀ b₁ := by
      rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift] at h ⊢
      congr 1
      · refine (comp_coreMap_ihom_map_eq_iff u h₀ v _).1 ?_
        simpa using h =≫ fst _ _
      · refine (comp_coreMap_ihom_map_eq_iff u h₁ v _).1 ?_
        simpa using h =≫ snd _ _
    let l : T ⟶ (ihom D).obj W := MonoidalClosed.curry (hw.lift _ _ hG)
    have hl : l ≫ (ihom D).map w = u ≫ (core _).ι := by
      rw [← MonoidalClosed.curry_natural_right, hw.lift_fst, MonoidalClosed.curry_uncurry]
    have hlc : Subcomplex.range l ≤ core ((ihom D).obj W) := by
      rw [core_eq_core, key]
      rintro m _ ⟨x, rfl⟩
      have hx : ((ihom D).map w).app m (l.app m x) ∈ (SSet.core ((ihom D).obj S)).obj m := by
        rw [← core_eq_core]
        exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app hl m) x)
          (u.app m x).2
      refine ⟨?_, hx⟩
      have ht : (ihom D).map (stdSimplex.isTerminalObj₀.from W) =
          (ihom D).map w ≫ (ihom D).map (stdSimplex.isTerminalObj₀.from S) := by
        rw [← Functor.map_comp]
        exact congrArg _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      show ((ihom D).map (stdSimplex.isTerminalObj₀.from W)).app m (l.app m x) ∈
        (SSet.core ((ihom D).obj (Δ[0] : SSet.{u}))).obj m
      exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app ht m) _)
        (core_le_preimage ((ihom D).map (stdSimplex.isTerminalObj₀.from S)) m hx)
    exact ⟨Subcomplex.lift l hlc, (cancel_mono (core _).ι).1 hl,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩

end Checks.MoritaMapping

end
