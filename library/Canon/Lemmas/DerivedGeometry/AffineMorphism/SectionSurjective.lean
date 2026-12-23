import Canon.Lemmas.DerivedGeometry.AffineMorphism.DiagonalSurjective
import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.SSet.ArrowVertex

/-!
# Sections of affine maps are closed immersions

An affine map of prestacks is a closed immersion if its base changes are onto on `π₀` of animated
algebras. An affine section of an affine map has this property.

## Main results

* `DerivedGeometry.IsAffineMorphismWith.of_isEquivalence_comp`: change of the source.
* `DerivedGeometry.isAffineMorphismWith_of_section`: sections are closed immersions.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
open Limits (pullback pullback.fst pullback.snd pullback.lift pullback.lift_fst pullback.lift_snd
  pullback.condition pullback.map)
open InfinityCat.NerveEdge DerivedGeometry.animatedAlgebras

noncomputable section

namespace DerivedGeometry

/-- A map is affine with base changes in `S` when its composite with an equivalence to its source
is. -/
theorem IsAffineMorphismWith.of_isEquivalence_comp {B X X' Y : SSet.{u}} {S : Set (B _⦋1⦌)}
    [Quasicategory B] {q : Y ⟶ B}
    (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)
    (hq : leftFibrations q) {i : X ⟶ X'} {f : X' ⟶ Y} (hf : leftFibrations (f ≫ q))
    (h : IsAffineMorphismWith q S (i ≫ f)) (hi : IsEquivalence i) :
    IsAffineMorphismWith q S f := by
  have := hi.1
  have := hi.2.1
  have := quasicategory_of_leftFibrations hq
  refine isAffineMorphismWith_of_forall hcomp hinv hq hf fun y => ?_
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hs := HomInitial.isStronglyInitial_identity y
  obtain ⟨v, e, hv, he⟩ := h.exists_edge_pullback hcomp hinv hq hτ hs
  let j := pullback.map τ (i ≫ f) τ f (𝟙 _) i (𝟙 Y) (by simp) (by simp)
  have hj : (pullback.fst τ f).app _ (j.app _ v) = (pullback.fst τ (i ≫ f)).app _ v := by
    rw [show (pullback.fst τ f).app _ (j.app _ v) = (j ≫ pullback.fst τ f).app _ v from rfl,
      Limits.pullback.lift_fst, Category.comp_id]
  exact ⟨_, τ, _, _, e.ofEq rfl hj.symm, hτ, hs, SSet.yonedaEquiv_const y,
    (isEquivalence_pullback_map_snd hτ rfl hi).isStronglyInitial_app hv, he⟩

variable {k : Type u} [CommRing k]

/-- Surjectivity on `π₀` of an edge of animated algebras. -/
theorem surjective_hom_piZero_iff {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    Function.Surjective (hom (e.map (piZero k))).hom ↔ Function.Surjective (piZeroMap e.edge) :=
  homEquiv_map_piZero_iff (P := fun f => Function.Surjective f)
    ⟨fun _ i h => i.surjective.comp h, fun _ i h => h.comp i.surjective⟩ e

/-- Composites of surjective edges are surjective. -/
theorem surjective_piZeroMap_δ_one (t : (animatedAlgebras k) _⦋2⦌)
    (h₂ : Function.Surjective (piZeroMap ((animatedAlgebras k).δ 2 t)))
    (h₀ : Function.Surjective (piZeroMap ((animatedAlgebras k).δ 0 t))) :
    Function.Surjective (piZeroMap ((animatedAlgebras k).δ 1 t)) := by
  obtain ⟨_, _, _, _, _, _, s, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
  rw [s.d₂, ← surjective_hom_piZero_iff] at h₂
  rw [s.d₀, ← surjective_hom_piZero_iff] at h₀
  rw [s.d₁, ← surjective_hom_piZero_iff, ← hom_comp (s.map (piZero k))]
  exact h₀.comp h₂

/-- Invertible edges are surjective. -/
theorem surjective_piZeroMap_of_isInvertibleEdge {A B : (animatedAlgebras k) _⦋0⦌}
    (e : SSet.Edge A B) (he : IsInvertibleEdge e) : Function.Surjective (piZeroMap e.edge) := by
  have : IsIso (hom (e.map (piZero k))) := isIso_homEquiv_of_isInvertibleEdge (he.map _)
  exact (surjective_hom_piZero_iff e).1 (ConcreteCategory.bijective_of_isIso _).2

variable {E Z : SSet.{u + 1}} {p : E ⟶ animatedAlgebras k} {q : Z ⟶ animatedAlgebras k}

/-- **A section of an affine map is a closed immersion.** -/
theorem isAffineMorphismWith_of_section (hp : leftFibrations p) (hq : leftFibrations q)
    {f : E ⟶ Z} {z : Z ⟶ E} (hfz : z ≫ f = 𝟙 Z) (hfq : f ≫ q = p) (hf : IsAffineMorphism f)
    (hz : IsAffineMorphism z) :
    IsAffineMorphismWith p {e | Function.Surjective (piZeroMap e)} z := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations hq
  have hzp : z ≫ p = q := by rw [← hfq, ← Category.assoc, hfz, Category.id_comp]
  refine isAffineMorphismWith_of_forall surjective_piZeroMap_δ_one
    surjective_piZeroMap_of_isInvertibleEdge hp (by rwa [hzp]) fun v => ?_
  let τ := altSlice.forget (SSet.const (f.app _ v) : Δ[0] ⟶ Z)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hi := HomInitial.isStronglyInitial_identity (f.app _ v)
  obtain ⟨c, hc⟩ := hf.exists_isStronglyInitial_pullback hτ hi
  let σ : altSlice (SSet.const (f.app _ v) : Δ[0] ⟶ Z) ⟶ pullback τ f :=
    pullback.lift (𝟙 _) (τ ≫ z) (by rw [Category.assoc, hfz, Category.id_comp, Category.comp_id])
  have hσ₁ : σ ≫ pullback.fst τ f = 𝟙 _ := pullback.lift_fst _ _ _
  have hσ₂ : σ ≫ pullback.snd τ f = τ ≫ z := pullback.lift_snd _ _ _
  have hσ : IsPullback τ σ z (pullback.snd τ f) := by
    refine (IsPullback.of_right ?_ hσ₂ (IsPullback.of_hasPullback τ f)).flip
    rw [hσ₁, hfz]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have hsnd : leftFibrations (pullback.snd τ f) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) τ f hτ
  have := hsnd.innerFibration
  have : Quasicategory (pullback τ f) := quasicategory_of_innerFibration (pullback.snd τ f)
  let w : (pullback τ f) _⦋0⦌ := SSet.ArrowVertex.pullbackMk (sliceIdentity _) v
    (SSet.yonedaEquiv_const (f.app _ v))
  let θ := altSlice.forget (SSet.const w : Δ[0] ⟶ pullback τ f)
  have hθ : leftFibrations θ := altSlice.leftFibrations_forget _
  have hs := HomInitial.isStronglyInitial_identity w
  have hF : leftFibrations (pullback.snd τ f ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hsnd hp
  let π := θ ≫ pullback.snd τ f
  have hπ : leftFibrations π :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hθ hsnd
  obtain ⟨d, hd⟩ := hz.exists_isStronglyInitial_pullback hπ hs
  obtain ⟨e⟩ := hs.nonempty_edge ((pullback.fst π z).app _ d)
  refine ⟨_, π, _, d, e, hπ, hs, ?_, hd, ?_⟩
  · exact (congrArg ((pullback.snd τ f).app _) (SSet.yonedaEquiv_const w)).trans
      (SSet.ArrowVertex.snd_pullbackMk _ _ _)
  let l := hσ.lift (pullback.snd π z) (pullback.fst π z ≫ θ)
    (by rw [Category.assoc]; exact pullback.condition.symm)
  have hl : l ≫ τ = pullback.snd π z := hσ.lift_fst _ _ _
  have sq : IsPullback (pullback.fst π z) l θ σ := by
    refine (IsPullback.of_right ?_ (hσ.lift_snd _ _ _) hσ).flip
    rw [hl]
    exact (IsPullback.of_hasPullback π z).flip
  obtain ⟨l₁⟩ := hc.nonempty_edge (θ.app _ (sliceIdentity w))
  obtain ⟨l₂⟩ := hc.nonempty_edge (σ.app _ (sliceIdentity (f.app _ v)))
  obtain ⟨m₂⟩ := hi.nonempty_edge (l.app _ d)
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  have hfst : pullback.snd τ f ≫ p = pullback.fst τ f ≫ τ ≫ q := by
    rw [← hfq, ← Category.assoc, ← Category.assoc, pullback.condition]
  have hpush := adj.isPushout_of_isPullback sq (pullback.snd τ f ≫ p) hθ hF ?_ ?_ hd hs hi hc l₁ l₂
    e m₂
  · have h₂ : Function.Surjective (hom ((l₂.map (pullback.snd τ f ≫ p)).map (piZero k))).hom := by
      have := surjective_hom_map (r := pullback.fst τ f) (p := τ ≫ q) (F := piZero k) hi
        (congrArg (fun m => m.app (op ⦋0⦌) (sliceIdentity (f.app _ v))) hσ₁) l₂
      rwa [← hfst] at this
    exact (surjective_hom_piZero_iff (e.map (θ ≫ pullback.snd τ f ≫ p))).1
      (surjective_inl_of_isPushout hpush h₂)
  · rw [← Category.assoc, hσ₂, Category.assoc, hzp]
    exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hτ hq
  · have h : pullback.fst π z ≫ θ ≫ pullback.snd τ f ≫ p = pullback.snd π z ≫ q := by
      rw [← hzp, ← Category.assoc (pullback.snd π z), ← pullback.condition]
      rfl
    rw [h]
    exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) π z hπ) hq

end DerivedGeometry
