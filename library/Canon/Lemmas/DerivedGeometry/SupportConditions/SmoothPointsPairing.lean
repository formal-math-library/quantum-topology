import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothCoproductMaps
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointCoproduct
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsQuasicategory
import Canon.Lemmas.InfinityCat.CoproductTransformations
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy

/-!
# The pairing of the affines smooth over a prestack

When semifree algebras model animated algebras and the diagonal of `Y` is affine, any two dg
points of `Y` have a coproduct, the affine of their fibre product over `Y`.  The coproduct of two
smooth points is smooth, with smooth legs, and that of two smooth maps is smooth, so the
coproducts and their two transformations restrict to the affines smooth over `Y`.

## Main results

* `DerivedGeometry.Prestack.exists_pairing_smoothPoints`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet (edgeClass)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- An edge of dg points is smooth on points exactly when it is so on algebras. -/
theorem isSmooth_point_proj_iff {Y : Prestack k} (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) :
    animatedAlgebras.IsSmooth ((dgPoints.point Y ≫ Y.proj).app _ e) ↔
      animatedAlgebras.IsSmooth ((toAnimated k).app _ ((dgPoints.algebra Y).app _ e)) :=
  iff_of_eq (congrArg animatedAlgebras.IsSmooth
    (ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_dgPoints Y).w _) e))

variable (hT : InfinityCat.IsEquivalence (toAnimated k)) {Y : Prestack k}
  (hdiag : HasAffineDiagonal Y.proj)
include hT hdiag

/-- **The pairing of smooth points.** The affines smooth over a prestack with affine diagonal
have a pairing with transformations from the two projections, whose components are coproducts
among all dg points. -/
theorem exists_pairing_smoothPoints :
    let L : SSet.{u + 1} := (smoothPoints Y : SSet.{u + 1})
    ∃ (μ : L ⊗ L ⟶ L) (α β : (L ⊗ L) ⊗ Δ[1] ⟶ L) (α₀ : ι₀ ≫ α = fst L L) (α₁ : ι₁ ≫ α = μ)
      (β₀ : ι₀ ≫ β = snd L L) (β₁ : ι₁ ≫ β = μ),
      ∀ (x y : L _⦋0⦌) (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
        (p₁ : hoObj ((smoothPoints Y).ι.app _ x) ⟶ hoObj z)
        (p₂ : hoObj ((smoothPoints Y).ι.app _ y) ⟶ hoObj z),
        ∃! t : hoObj ((smoothPoints Y).ι.app _ (μ.app _ (x, y))) ⟶ hoObj z,
          edgeClass ((MapEdge.component α α₀ α₁ (x, y)).map (smoothPoints Y).ι) ≫ t = p₁ ∧
            edgeClass ((MapEdge.component β β₀ β₁ (x, y)).map (smoothPoints Y).ι) ≫ t = p₂ := by
  intro L
  let P : SSet.{u + 1} := (dgPoints Y : SSet.{u + 1})
  have : Quasicategory P := quasicategory_dgPoints Y
  obtain ⟨μ, α, β, α₀, α₁, β₀, β₁, hμ⟩ := exists_coproductTransformations (P := P) fun x y =>
    (exists_isStronglyInitial_pointFibreProduct_iff _ x).1
      (isAffineMorphism_forget_dgPoints hT hdiag y x)
  let i : L ⟶ P := (smoothPoints Y).ι
  have hclosed : ∀ t : P _⦋2⦌, P.δ 2 t ∈ smoothEdges Y → P.δ 0 t ∈ smoothEdges Y →
      P.δ 1 t ∈ smoothEdges Y := δ_one_mem_smoothEdges
  have hd : ∀ x y : P _⦋0⦌, IsSmoothPoint Y ((dgPoints.point Y).app _ x) →
      IsSmoothPoint Y ((dgPoints.point Y).app _ y) →
      IsSmoothPoint Y ((dgPoints.point Y).app _ (μ.app _ (x, y))) := fun x y hx hy =>
    (isSmoothPoint_coproduct hT hx hy (MapEdge.component α α₀ α₁ (x, y))
      (MapEdge.component β β₀ β₁ (x, y)) (hμ x y)).1
  have hswap : ∀ (x y z : P _⦋0⦌) (p₂ : hoObj y ⟶ hoObj z) (p₁ : hoObj x ⟶ hoObj z),
      ∃! t : hoObj (μ.app _ (x, y)) ⟶ hoObj z,
        edgeClass (MapEdge.component β β₀ β₁ (x, y)) ≫ t = p₂ ∧
          edgeClass (MapEdge.component α α₀ α₁ (x, y)) ≫ t = p₁ := fun x y z p₂ p₁ =>
    (existsUnique_congr fun _ => and_comm).1 (hμ x y z p₁ p₂)
  have hleg : ∀ x y : P _⦋0⦌, IsSmoothPoint Y ((dgPoints.point Y).app _ x) →
      IsSmoothPoint Y ((dgPoints.point Y).app _ y) →
      (MapEdge.component α α₀ α₁ (x, y)).edge ∈ smoothEdges Y ∧
        (MapEdge.component β β₀ β₁ (x, y)).edge ∈ smoothEdges Y := fun x y hx hy => by
    obtain ⟨hd', ha⟩ := isSmoothPoint_coproduct hT hy hx (MapEdge.component β β₀ β₁ (x, y))
      (MapEdge.component α α₀ α₁ (x, y)) (hswap x y)
    obtain ⟨-, hb⟩ := isSmoothPoint_coproduct hT hx hy (MapEdge.component α α₀ α₁ (x, y))
      (MapEdge.component β β₀ β₁ (x, y)) (hμ x y)
    refine ⟨⟨?_, ?_, ha⟩, ⟨?_, ?_, hb⟩⟩
    · rw [(MapEdge.component α α₀ α₁ (x, y)).src_eq]
      exact hx
    · rw [(MapEdge.component α α₀ α₁ (x, y)).tgt_eq]
      exact hd'
    · rw [(MapEdge.component β β₀ β₁ (x, y)).src_eq]
      exact hy
    · rw [(MapEdge.component β β₀ β₁ (x, y)).tgt_eq]
      exact hd'
  have hmul : ∀ s t : P _⦋1⦌, s ∈ smoothEdges Y → t ∈ smoothEdges Y →
      μ.app _ ((s, t) : (P ⊗ P : SSet.{u + 1}) _⦋1⦌) ∈ smoothEdges Y := fun s t hs ht => by
    let f : Edge (P.δ 1 s) (P.δ 0 s) := Edge.mk s rfl rfl
    let g : Edge (P.δ 1 t) (P.δ 0 t) := Edge.mk t rfl rfl
    let h := (LocalizationExistence.pairEdge f g).map μ
    refine ⟨?_, ?_, (isSmooth_point_proj_iff _).2 (isSmooth_coproductMap
      (leftFibrations_dgPointsAlgebra Y) f g ((isSmooth_point_proj_iff _).1 hs.2.2)
      ((isSmooth_point_proj_iff _).1 ht.2.2) (hμ _ _) (hμ (P.δ 0 s) (P.δ 1 t)) (hμ _ _) h
      (MapEdge.edgeClass_component_natural α α₀ α₁ (LocalizationExistence.pairEdge f g)).symm
      (MapEdge.edgeClass_component_natural β β₀ β₁ (LocalizationExistence.pairEdge f g)).symm)⟩
    · exact (congrArg (fun v => IsSmoothPoint Y ((dgPoints.point Y).app _ v)) h.src_eq).mpr
        (hd _ _ hs.1 ht.1)
    · exact (congrArg (fun v => IsSmoothPoint Y ((dgPoints.point Y).app _ v)) h.tgt_eq).mpr
        (hd _ _ hs.2.1 ht.2.1)
  have hedge : ∀ w : L _⦋1⦌, w.1 ∈ smoothEdges Y := fun w => edge_mem_of_mem_edgeSubcomplex w.2
  have hrμ : Subcomplex.range ((i ⊗ₘ i) ≫ μ) ≤ smoothPoints Y :=
    range_le_edgeSubcomplex _ _ fun w => hmul _ _ (hedge w.1) (hedge w.2)
  have hrα : Subcomplex.range ((i ⊗ₘ i) ▷ Δ[1] ≫ α) ≤ smoothPoints Y :=
    range_le_edgeSubcomplex _ _ fun w => app_mem_of_homotopy α α₀ α₁ hclosed
      ((i.app _ w.1.1, i.app _ w.1.2), w.2) (hedge w.1.1) (hmul _ _ (hedge w.1.1) (hedge w.1.2))
      (hleg _ _ (hedge w.1.1).2.1 (hedge w.1.2).2.1).1
  have hrβ : Subcomplex.range ((i ⊗ₘ i) ▷ Δ[1] ≫ β) ≤ smoothPoints Y :=
    range_le_edgeSubcomplex _ _ fun w => app_mem_of_homotopy β β₀ β₁ hclosed
      ((i.app _ w.1.1, i.app _ w.1.2), w.2) (hedge w.1.2) (hmul _ _ (hedge w.1.1) (hedge w.1.2))
      (hleg _ _ (hedge w.1.1).2.1 (hedge w.1.2).2.1).2
  refine ⟨Subcomplex.lift _ hrμ, Subcomplex.lift _ hrα, Subcomplex.lift _ hrβ,
    (cancel_mono i).1 ?_, (cancel_mono i).1 ?_, (cancel_mono i).1 ?_, (cancel_mono i).1 ?_,
    fun x y z p₁ p₂ => hμ x.1 y.1 z p₁ p₂⟩
  · rw [Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, α₀, tensorHom_fst]
  · rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι, ι₁_comp_assoc, α₁]
  · rw [Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, β₀, tensorHom_snd]
  · rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι, ι₁_comp_assoc, β₁]

end DerivedGeometry.Prestack

end
