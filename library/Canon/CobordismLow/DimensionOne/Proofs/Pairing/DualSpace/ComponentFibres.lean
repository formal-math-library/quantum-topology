import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Contractible
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Collapse
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Fibrewise
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes

/-!
# Components whose fibres contract

A fibration is a weak equivalence from a set of components onto its image as soon as, over every
point, families of vertices in these components are homotopic to each of their constant families.

## Main results

* `CobordismLow.DimensionOne.isWeakEquivalence_componentsLift_of_isHomotopic`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen
open Canon (componentsSubcomplex componentsLift)

namespace CobordismLow.DimensionOne

/-- A space contracted onto one of its points maps by a weak equivalence to any space into which
maps are unique. -/
theorem isWeakEquivalence_of_subsingletonTarget {L T : SSet.{0}} (q : L ⟶ T)
    (hT : ∀ {W : SSet.{0}} (a b : W ⟶ T), a = b) (l₀ : L _⦋0⦌)
    (h : Canon.IsHomotopic (SSet.const l₀ : L ⟶ L) (𝟙 L)) : Canon.IsWeakEquivalence q :=
  Canon.IsWeakEquivalence.of_isHomotopic (g := SSet.const l₀) (by rwa [SSet.comp_const])
    (.of_eq (hT _ _))

/-- A fibration is a weak equivalence from a set of components onto its image when families in
these components over one point are homotopic to each of their constant families. -/
theorem isWeakEquivalence_componentsLift_of_isHomotopic {E B : SSet.{0}} [SSet.KanComplex B]
    (P : E ⟶ B) [Fibration P] (S : Set (SSet.π₀ E))
    (h : ∀ (o : B _⦋0⦌) {K : SSet.{0}} (f : K ⟶ pullback P (SSet.const (X := Δ[0]) o))
      (u₀ : (pullback P (SSet.const (X := Δ[0]) o) : SSet.{0}) _⦋0⦌),
      SSet.π₀.mk ((pullback.fst P _).app (op ⦋0⦌) u₀) ∈ S →
      (∀ k, SSet.π₀.mk ((pullback.fst P _).app (op ⦋0⦌) (f.app (op ⦋0⦌) k)) ∈ S) →
      Canon.IsHomotopic f (SSet.const u₀)) :
    Canon.IsWeakEquivalence (componentsLift (SSet.mapπ₀ P '' S)
      ((componentsSubcomplex _ S).ι ≫ P)
      fun z ↦ ⟨_, Canon.π₀_mk_mem_of_componentsSubcomplex _ z, SSet.mapπ₀_mk _ _⟩) := by
  let T := SSet.mapπ₀ P '' S
  let ιX := (componentsSubcomplex E S).ι
  let ιB := (componentsSubcomplex B T).ι
  let ψ := componentsLift T (ιX ≫ P) fun z ↦
    ⟨_, Canon.π₀_mk_mem_of_componentsSubcomplex _ z, SSet.mapπ₀_mk _ _⟩
  have : SSet.KanComplex E := isFibrant_of_fibration P
  have : Fibration ιX := Canon.fibration_componentsSubcomplex_ι _ S
  have hψ : ψ ≫ ιB = ιX ≫ P := Canon.componentsLift_ι _ _ _
  have : Fibration (ψ ≫ ιB) := by rw [hψ]; infer_instance
  have : Fibration ψ := Canon.fibration_of_comp_mono (i := ιB) ‹_›
  have : Fibration ιB := Canon.fibration_componentsSubcomplex_ι _ T
  have : SSet.KanComplex (componentsSubcomplex _ T : SSet.{0}) := isFibrant_of_fibration ιB
  refine Canon.IsWeakEquivalence.of_fibres (p := ψ) (Category.comp_id ψ) fun z ↦ ?_
  let g : Δ[0] ⟶ (componentsSubcomplex _ T : SSet.{0}) := SSet.const z
  let o := ιB.app (op ⦋0⦌) z
  have hgo : g ≫ ιB = SSet.const o := SSet.const_comp _ _
  let i : pullback ψ g ⟶ pullback P (SSet.const (X := Δ[0]) o) :=
    pullback.lift (pullback.fst ψ g ≫ ιX) (pullback.snd ψ g) (by
      rw [Category.assoc, ← hψ, pullback.condition_assoc, hgo])
  have hi : i ≫ pullback.fst P _ = pullback.fst ψ g ≫ ιX := pullback.lift_fst _ _ _
  -- a point of the fibre
  obtain ⟨c, hcS, hco⟩ := (Canon.π₀_mk_mem_of_componentsSubcomplex T z : SSet.π₀.mk o ∈ T)
  obtain ⟨y₁, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hco
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq hco
  obtain ⟨s, hs, hs'⟩ := Canon.exists_lift_edge P y₁ 1 γ.edge γ.src_eq
  let q := E.δ 0 s
  have hqS : SSet.π₀.mk q ∈ S :=
    (SSet.π₀.sound (SSet.Edge.mk s hs rfl : SSet.Edge y₁ q)) ▸ hcS
  have hqo : P.app (op ⦋0⦌) q = o :=
    (SSet.δ_naturality_apply P 0 s).trans ((congrArg _ hs').trans γ.tgt_eq)
  let y : Δ[0] ⟶ (componentsSubcomplex _ S : SSet.{0}) :=
    componentsLift S (SSet.const q) fun k ↦ (HigherCat.const_app_vertex q k).symm ▸ hqS
  have hy : y ≫ ψ = 𝟙 _ ≫ g := (cancel_mono ιB).1 (by
    rw [Category.assoc, hψ, ← Category.assoc, show y ≫ ιX = SSet.const q from rfl,
      SSet.const_comp, Category.id_comp, hgo]
    exact congrArg SSet.const hqo)
  let l₀ := SSet.yonedaEquiv (pullback.lift y (𝟙 _) hy)
  -- the contraction, which stays in the components
  have hmem : ∀ k, SSet.π₀.mk ((pullback.fst P _).app (op ⦋0⦌) (i.app (op ⦋0⦌) k)) ∈ S :=
    fun k ↦ by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hi]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex S ((pullback.fst ψ g).app _ k)
  have := Canon.fibration_pullback_snd P (SSet.const (X := Δ[0]) o)
  have := Canon.kanComplex_point.{0}
  have : SSet.KanComplex (pullback P (SSet.const (X := Δ[0]) o)) :=
    isFibrant_of_fibration (pullback.snd P (SSet.const (X := Δ[0]) o))
  obtain ⟨H, hH₀, hH₁⟩ :=
    (h o i (i.app _ l₀) (hmem l₀) hmem).symm.exists_homotopy
  let H₁ : pullback ψ g ⊗ Δ[1] ⟶ (componentsSubcomplex _ S : SSet.{0}) :=
    componentsLift S (H ≫ pullback.fst P _) fun v ↦ by
      rw [Canon.π₀_mk_homotopy, ← Category.assoc, hH₀, SSet.const_comp,
        HigherCat.const_app_vertex]
      exact hmem l₀
  have hH : H₁ ≫ ψ = (H ≫ pullback.snd P _) ≫ g := (cancel_mono ιB).1 (by
    rw [Category.assoc, hψ, ← Category.assoc, show H₁ ≫ ιX = H ≫ pullback.fst P _ from rfl,
      Category.assoc, Category.assoc, Category.assoc, hgo, pullback.condition])
  let H' := pullback.lift H₁ (H ≫ pullback.snd P _) hH
  have ext : ∀ {W : SSet.{0}} (u v : W ⟶ pullback ψ g), u ≫ i = v ≫ i → u = v := fun u v e ↦ by
    refine pullback.hom_ext ((cancel_mono ιX).1 ?_) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc, ← hi, reassoc_of% e]
  have hH' : H' ≫ i = H := pullback.hom_ext
    (by rw [Category.assoc, hi, pullback.lift_fst_assoc]; rfl)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine isWeakEquivalence_of_subsingletonTarget _ (fun u v ↦ pullback.hom_ext ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) l₀ (.of_homotopy H' ?_ ?_)
  · rw [← Category.comp_id (pullback.fst (𝟙 _) g), pullback.condition, ← Category.assoc,
      ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
        (u ≫ pullback.snd _ _) (v ≫ pullback.snd _ _)]
  · exact ext _ _ (by rw [Category.assoc, hH', hH₀, SSet.const_comp])
  · exact ext _ _ (by rw [Category.assoc, hH', hH₁, Category.id_comp])

end CobordismLow.DimensionOne
