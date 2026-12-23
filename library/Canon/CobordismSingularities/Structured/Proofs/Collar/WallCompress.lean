import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct
import Canon.CobordismSingularities.Collar.Proofs.StratumDatum
import Canon.CobordismSingularities.Proofs.Excision.Compression
import Canon.CobordismSingularities.Structured.Proofs.Collar.WallCollapse

/-!
# Doubling the coordinates of walls

At the end of the compression of the top stratum a top coordinate carries what the one of half
its index carried: on sequences of the top stratum this is the move of a product with a link.  It
is a map of diagrams of configurations, homotopic to the identity at every index, so it is a weak
equivalence of the configurations with empty links that have only a top stratum.

## Main definitions

* `CobordismSingularities.Collar.compressTop X`: the end of the compression, as a map of diagrams.
* `CobordismSingularities.Collar.wallCompress X`: it on walls.

## Main results

* `CobordismSingularities.Collar.doubleTop_one_eq_collarMove`: it is the move of products.
* `CobordismSingularities.Collar.isWeakEquivalence_wallCompress`: the weak equivalence.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat MonoidalCategory
open CobordismLow.Opens (fieldBord value fieldBord_map_apply)
open CobordismSingularities.Excision
open scoped unitInterval

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ}

/-- On sequences of the top stratum the end of the compression is the move of products. -/
theorem doubleTop_one_eq_collarMove {v : ℕ → ℝ}
    (hv : ∀ p ∉ stratumCoords (k + 1) (k + 1), v p = 0) : doubleTop k 1 v = collarMove k v := by
  funext p
  by_cases hr : p ∈ range (wallCoord k)
  swap
  · refine Eq.trans ?_ (push_apply_of_notMem hr _).symm
    have hp : p ∉ stratumCoords (k + 1) (k + 1) := fun hp ↦ by
      rw [← range_wallCoord_succ] at hp
      obtain ⟨q, rfl⟩ := hp
      exact hr ⟨q + 1, rfl⟩
    rw [doubleTop_of_notMem _ _ hp, hv p hp]
  obtain ⟨q, rfl⟩ := hr
  refine Eq.trans ?_ (push_apply (wallCoord_injective k) (v ∘ bulkCoord k) q).symm
  rcases q with - | q
  · exact doubleTop_of_notMem _ _ fun h ↦ Nat.not_succ_le_zero k (le_of_mem_top h)
  have hpos : 0 < 2 ^ k * (q + 1) := by positivity
  have hp : wallCoord k (q + 1) ∈ stratumCoords (k + 1) (k + 1) :=
    wallCoord_succ_mem_stratumCoords le_rfl q
  have he : wallCoord k (q + 1) - (k + 1) + 1 = 2 ^ (k + 1) * (q + 1) := by
    rw [show wallCoord k (q + 1) = bodyCoord k q + 1 from rfl, Nat.add_sub_add_right,
      bodyCoord_sub_add_one]
  have hodd : 2 ^ (k + 2) ∣ wallCoord k (q + 1) - (k + 1) + 1 ↔ (q + 1) % 2 = 0 := by
    rw [he, pow_succ 2 (k + 1), Nat.mul_dvd_mul_iff_left (by positivity), Nat.dvd_iff_mod_eq_zero]
  by_cases hq : (q + 1) % 2 = 0
  · rw [doubleTop_even 1 v hp fun h ↦ h.2 (hodd.2 hq), sub_self, zero_mul, zero_add, one_mul]
    refine congrArg v ?_
    rw [halfTop, he, pow_succ 2 k, mul_right_comm, Nat.mul_div_cancel _ two_pos,
      bulkCoord_succ, bulkBody]
    omega
  · rw [doubleTop_odd 1 v ⟨hp, fun h ↦ hq (hodd.1 h)⟩, sub_self, zero_mul]
    exact (hv _ fun h ↦ hq ((bulkCoord_mem_stratumCoords_iff k _).1 h).2).symm

variable (X : SingularityShape n (k + 1))

/-- The end of the compression, as a map of diagrams. -/
def compressTop : fieldBord (configType X) ⟶ fieldBord (configType X) where
  app d :=
    { app := fun L ↦ ↾fun τ ↦ compressFamily (ContinuousMap.const _ 1)
        (τ : StructuredFamily (fieldStructure (configType X)) _ _ _)
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun τ ↦
        compressFamily_reindex (ContinuousMap.const _ 1) f.unop
          (τ : StructuredFamily (fieldStructure (configType X)) _ _ _) some fun _ ↦ OrderHom.id }
  naturality d d' f := by
    refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun τ ↦ ?_)
    refine Eq.trans ?_ (fieldBord_map_apply f (L := L)
      (compressFamily (ContinuousMap.const _ 1)
        (τ : StructuredFamily (fieldStructure (configType X)) _ _ _))).symm
    show compressFamily (ContinuousMap.const _ 1) (((fieldBord (configType X)).map f).app L τ :
      StructuredFamily (fieldStructure (configType X)) _ _ _) = _
    rw [fieldBord_map_apply]
    exact compressFamily_reindex (ContinuousMap.const _ 1) (𝟙 _) _ _ _

variable {X}

/-- Compression keeps the configurations with only a top stratum. -/
theorem mem_configWallSub_compress {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (τ : ((fieldBord (configType (unlinkedShape X))).obj d).obj L)
    (v : C(TopologicalSimplex L.unop.len, I)) (h : (configWallSub X).Mem τ) :
    (configWallSub X).Mem (d := d) (l := L)
      (compressFamily v
        (τ : StructuredFamily (fieldStructure (configType (unlinkedShape X))) _ _ _)) :=
  ⟨fun β ↦ isConfigPart_compressFamily (h.1 β), fun p ↦ by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
    obtain ⟨q, -, -, hv⟩ := exists_oldPoint hγ
    exact lt_of_lt_of_eq (h.2 q) ((congrArg codim hv).trans (codim_compressValue v _)).symm⟩

variable (X)

/-- The end of the compression on the configurations with only a top stratum. -/
def wallCompress : (configWallSub X).toDiagram ⟶ (configWallSub X).toDiagram :=
  Local.Sub.lift ((configWallSub X).ι ≫ compressTop (unlinkedShape X)) (configWallSub X)
    fun z ↦ mem_configWallSub_compress z.1 _ z.2

/-- **It is a weak equivalence** at every index. -/
theorem isWeakEquivalence_wallCompress (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((wallCompress X).app d) := by
  let B := (configWallSub X).set d
  let r : (B : SSet.{0}) ⟶ (B : SSet.{0}) := (wallCompress X).app d
  let G : (B : SSet.{0}) ⊗ Δ[1] ⟶ (B : SSet.{0}) :=
    Subfunctor.lift (B.ι ▷ _ ≫ compressMap (unlinkedShape X) d) (by
      rintro L - ⟨z, rfl⟩
      exact mem_configWallSub_compress _ _ z.1.2)
  have hG : G ≫ B.ι = B.ι ▷ _ ≫ compressMap (unlinkedShape X) d := Subfunctor.lift_ι _ _
  have h0 : SSet.ι₀ ≫ compressMap (unlinkedShape X) d = 𝟙 _ :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      compressFamily_zero fun s ↦ Subtype.ext (edgeParam_ι₀ z s)
  have h1 : SSet.ι₁ ≫ compressMap (unlinkedShape X) d = (compressTop (unlinkedShape X)).app d :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      congrArg (fun v ↦ compressFamily v
          (z : StructuredFamily (fieldStructure (configType (unlinkedShape X))) _ _ _))
        (ContinuousMap.ext fun s ↦ Subtype.ext (edgeParam_ι₁ z s))
  have e : HomotopyClass.mk r = HomotopyClass.mk (𝟙 (B : SSet.{0})) :=
    (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := r)
      { h := G
        h₀ := by
          rw [← cancel_mono B.ι, Category.assoc, hG, SSet.ι₀_comp_assoc, h0]
          simp
        h₁ := by
          rw [← cancel_mono B.ι, Category.assoc, hG, SSet.ι₁_comp_assoc, h1]
          rfl
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }).symm
  exact isWeakEquivalence_of_homotopyInverse r (𝟙 _) (by rw [Category.comp_id]; exact e)
    (by rw [Category.id_comp]; exact e)

end CobordismSingularities.Collar
