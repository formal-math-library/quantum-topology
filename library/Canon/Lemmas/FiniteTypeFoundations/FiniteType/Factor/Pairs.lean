/-
Surgeries along Y-graphs factor through a pair, one graph after the other.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCube
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketSurgery
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.ClassAlgebra
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorUnit
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphClassSurgery

/-!
# Factoring a family of surgeries one graph at a time

If the last graph of every cube of Y-surgeries on a Lagrangian cobordism can be split off as
`id ⊗ E` or `id ⊗ Y` at the bottom, then surgeries along Y-graphs factor through the pair
`(E, Y)`.

## Main results

* `FiniteTypeFoundations.idTensorPair_succ_eq_cast_comp`: juxtaposed pairs as a composite.
* `FiniteTypeFoundations.surgeriesFactor_of_step`.
-/

open Set Topology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g h f : ℕ}

/-- The class of the product over no handle is that of the cube. -/
theorem idClass_zero : idClass 0 = cubeClass :=
  Subtype.ext (Quot.sound identity_zero_equivalent_cube)

/-- Juxtaposition commutes with renaming the genera. -/
theorem LagrangianClass.cast_tensor {g' f' h' k' : ℕ} (eg : g = g') (ef : f = f')
    (a : LagrangianClass g f) (b : LagrangianClass h' k') :
    (cast (congrArg₂ LagrangianClass eg ef) a).tensor b =
      cast (congrArg₂ LagrangianClass (congrArg (· + h') eg) (congrArg (· + k') ef))
        (a.tensor b) := by
  subst eg ef
  rfl

variable (E Y : LagrangianClass 3 0)

/-- **The juxtaposed pairs are those of all factors but the first, above the first.** -/
theorem idTensorPair_succ_eq_cast_comp (f : ℕ) : ∀ (k : ℕ) (p : Finset (Fin (k + 1))),
    idTensorPair E Y f (k + 1) p =
      cast (congrArg₂ LagrangianClass (by ring : f + 3 + 3 * k = f + 3 * (k + 1)) rfl)
        (LagrangianClass.comp
          (idTensorPair E Y (f + 3) k (Finset.univ.filter fun i => i.succ ∈ p))
          ((idClass f).tensor (if 0 ∈ p then Y else E)))
  | 0, p => by
    rw [show idTensorPair E Y (f + 3) 0 _ = idClass (f + 3) from rfl,
      show LagrangianClass.comp (idClass (f + 3)) ((idClass f).tensor _) = _ from
        Subtype.ext (CobordismClass.identity_comp _)]
    rfl
  | k + 1, p => by
    rw [idTensorPair, idTensorPair_succ_eq_cast_comp f k]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_zero]
    refine (LagrangianClass.cast_tensor (by ring) rfl _ _).trans (congrArg (cast _) ?_)
    simp only [idTensorPair, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_last,
      Fin.succ_castSucc]
    set A := idTensorPair E Y (f + 3) k _
    set T := (idClass f).tensor (if (0 : Fin (k + 1 + 1)) ∈ p then Y else E)
    set Z := if Fin.last (k + 1) ∈ p then Y else E
    calc (LagrangianClass.comp A T).tensor Z
        = (LagrangianClass.comp A T).tensor (LagrangianClass.comp Z (idClass 0)) :=
          congrArg _ (Subtype.ext (CobordismClass.comp_identity Z.1)).symm
      _ = LagrangianClass.comp (A.tensor Z) (T.tensor (idClass 0)) :=
          (LagrangianClass.comp_tensor A Z T (idClass 0)).symm
      _ = _ := by rw [idClass_zero, LagrangianClass.tensor_cube]

/-- The results of a cube of surgeries on a Lagrangian cobordism are Lagrangian. -/
theorem IsYGraphCube.exists_isLagrangian {k : ℕ} {C : Finset (Fin k) → CobordismClass g f}
    (h : IsYGraphCube C) (hL : ∃ A : Cobordism g f, Quot.mk _ A = C ∅ ∧ A.IsLagrangian)
    (p : Finset (Fin k)) : ∃ B : Cobordism g f, Quot.mk _ B = C p ∧ B.IsLagrangian := by
  obtain ⟨M, P, U, κ, hM, hY, hd, hR⟩ := h
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨R, hRp, hRs⟩ := hR p
  let e := p.equivFin.symm
  choose G σ hG hκ using fun i => hY (e i).1
  have hsurg : M.IsSurgeryAlong P
      (fun x : (Σ i, Fin (G i).numEdges × Bool) => κ ((e x.1).1, σ x.1 x.2)) R :=
    IsSurgeryRelBoundary.reindex (((Equiv.sigmaCongrRight σ).trans
      (Equiv.sigmaEquivProd _ (Bool × Fin 3))).trans (e.prodCongr (Equiv.refl _))) hRs
  obtain ⟨A, hA, hAL⟩ := hL
  refine exists_isLagrangian_of_reflTransGen (a := C ∅) ?_ ⟨A, hA, hAL⟩
  rw [← hM, ← hRp]
  exact hsurg.reflTransGen (U := fun i => U (e i).1) (fun i => ⟨hG i, hκ i⟩)
    fun i j hij => hd fun he => hij (e.injective (Subtype.ext he))

/-- A cube with its graphs renumbered. -/
theorem IsYGraphCube.reindex {k : ℕ} {C : Finset (Fin k) → CobordismClass g f}
    (h : IsYGraphCube C) (ρ : Fin k ≃ Fin k) :
    IsYGraphCube fun p => C (p.map ρ.toEmbedding) := by
  obtain ⟨M, P, U, κ, hM, hY, hd, hR⟩ := h
  refine ⟨M, P, U ∘ ρ, fun x => κ (ρ x.1, x.2), ?_, fun i => hY (ρ i),
    fun i j hij => hd fun he => hij (ρ.injective he), fun p => ?_⟩
  · simpa using hM
  · obtain ⟨R, hR', hRs⟩ := hR (p.map ρ.toEmbedding)
    refine ⟨R, hR', IsSurgeryRelBoundary.reindex
      ((ρ.subtypeEquiv fun i => (Finset.mem_map' ρ.toEmbedding).symm).prodCongr
        (Equiv.refl (Bool × Fin 3))) hRs⟩

/-- A Y-graph has three edges. -/
theorem numEdges_of_isYGraph {W : Type} [TopologicalSpace W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) 1 W] {o : Manifold.Orientation (𝓡 3) W} {G : GraphClasper o (∅ : Set W)}
    (hG : G.IsYGraph) : G.numEdges = 3 := by
  obtain ⟨ends, -⟩ := G.exists_atlas'
  have h := Fintype.card_congr ends
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hG.1,
    hG.2.1, hG.2.2.1] at h
  omega

variable {E Y}

/-- **Surgeries along Y-graphs factor through a pair as soon as one graph can be split off.** -/
theorem surgeriesFactor_of_step
    (hstep : ∀ {g f k : ℕ} (C : Finset (Fin (k + 1)) → LagrangianClass g f),
      IsYGraphCube (fun p => (C p).1) →
      ∃ C' : Finset (Fin k) → CobordismClass g (f + 3), IsYGraphCube C' ∧
        (∃ A : Cobordism g (f + 3), Quot.mk _ A = C' ∅ ∧ A.IsLagrangian) ∧
        ∀ p, (C p).1 = CobordismClass.comp (C' (Finset.univ.filter fun i => i.castSucc ∈ p))
          ((idClass f).tensor (if Fin.last k ∈ p then Y else E)).1) :
    SurgeriesFactor E Y := by
  have main : ∀ (k : ℕ) {g f : ℕ} (C : Finset (Fin k) → LagrangianClass g f),
      IsYGraphCube (fun p => (C p).1) →
      ∃ R : LagrangianClass g (f + 3 * k), ∀ p,
        C p = LagrangianClass.comp R (idTensorPair E Y f k p) := by
    intro k
    induction k with
    | zero =>
      intro g f C _
      refine ⟨C ∅, fun p => ?_⟩
      rw [show p = ∅ from Subsingleton.elim _ _]
      exact (Subtype.ext (CobordismClass.comp_identity (C ∅).1)).symm
    | succ k ih =>
      intro g f C hC
      let ρ : Fin (k + 1) ≃ Fin (k + 1) := finRotate (k + 1)
      obtain ⟨C', hC', hL, hCC⟩ := hstep (fun p => C (p.map ρ.toEmbedding)) (hC.reindex ρ)
      choose B hB hBL using hC'.exists_isLagrangian hL
      obtain ⟨R, hR⟩ := ih (fun q => ⟨C' q, B q, hB q, hBL q⟩) hC'
      refine ⟨cast (congrArg₂ LagrangianClass rfl
        (by ring : f + 3 + 3 * k = f + 3 * (k + 1))) R, fun p => ?_⟩
      obtain ⟨p, rfl⟩ : ∃ q : Finset (Fin (k + 1)), q.map ρ.toEmbedding = p :=
        ⟨p.map ρ.symm.toEmbedding, by simp [Finset.map_map]⟩
      have hfil : (Finset.univ.filter fun i : Fin k => i.succ ∈ p.map ρ.toEmbedding) =
          Finset.univ.filter fun i : Fin k => i.castSucc ∈ p := by
        refine Finset.filter_congr fun i _ => ?_
        rw [show i.succ = ρ.toEmbedding i.castSucc by simp [ρ, Fin.coeSucc_eq_succ],
          Finset.mem_map']
      have hlast : (0 : Fin (k + 1)) ∈ p.map ρ.toEmbedding ↔ Fin.last k ∈ p := by
        rw [show (0 : Fin (k + 1)) = ρ.toEmbedding (Fin.last k) by simp [ρ],
          Finset.mem_map']
      rw [idTensorPair_succ_eq_cast_comp, hfil]
      refine Eq.trans ?_ (LagrangianClass.comp_cast rfl
        (by ring : f + 3 + 3 * k = f + 3 * (k + 1)) rfl _ _).symm
      refine Subtype.ext ?_
      show (C (p.map ρ.toEmbedding)).1 = CobordismClass.comp R.1 (CobordismClass.comp _ _)
      rw [← CobordismClass.comp_assoc, hCC p]
      simp only [hlast]
      exact congrArg (CobordismClass.comp · _) (congrArg Subtype.val (hR _))
  intro g f M₀ k x hx
  obtain ⟨c, M, hM, P, G, U, κ, R, W, hG, hd, hR, rfl⟩ := hx
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  let σ : ∀ i, Fin (G i).numEdges × Bool ≃ Bool × Fin 3 := fun i =>
    (Equiv.prodComm _ _).trans ((Equiv.refl Bool).prodCongr
      (finCongr (numEdges_of_isYGraph (hG i).1)))
  have h0 : (W ∅).1.1 = Quot.mk _ M := by
    rw [← (hR ∅).1]
    exact Quot.sound ((hR ∅).2.equivalent_of_isFramedTubes
      (isFramedTubes_sigma (fun i : (∅ : Finset (Fin k)) => (hG i).2)
        fun i _ _ => absurd i.2 (Finset.notMem_empty _))
      (isSurgeryRelBoundary_self_of_isEmpty _ _))
  have hcube : IsYGraphCube fun p => (W p).1.1 := by
    refine ⟨M, P, U, fun y => κ y.1 ((σ y.1).symm y.2), h0.symm,
      fun i => ⟨G i, σ i, (hG i).1, ?_⟩, hd, fun p => ⟨R p, (hR p).1, ?_⟩⟩
    · simpa using (hG i).2
    · exact IsSurgeryRelBoundary.reindex ((Equiv.sigmaEquivProd p (Bool × Fin 3)).symm.trans
        (Equiv.sigmaCongrRight fun i : p => (σ i).symm)) (hR p).2
  obtain ⟨R', hR'⟩ := main k (fun p => (W p).1) hcube
  exact ⟨R', W, hR', rfl⟩

end FiniteTypeFoundations

end
