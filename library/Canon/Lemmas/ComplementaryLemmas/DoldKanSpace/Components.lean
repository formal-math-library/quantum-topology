import Canon.Lemmas.Algebra.Homology.HomologyMultiples
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.AlgebraicTopology.DoldKan.GammaCompN
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# The components of the space of a complex of modules

By the correspondence of Dold and Kan the part of a cochain complex in degrees at most zero gives
a simplicial module, whose simplicial set is the space of the complex.  Its vertices are the cycles
of degree zero, and two of them are joined by an edge exactly when they differ by a boundary.  So
the components of the space are the homology of the complex in degree zero.

## Main definitions and results

* `ComplementaryLemmas.doldKanSpace`: the space of a complex of modules.
* `ComplementaryLemmas.componentsEquivHomology`: its components, with the values on the vertices of cycles
  (`componentsEquivHomology_mk`) and the naturality (`componentsEquivHomology_map`).
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology HomologicalComplex
open SimplicialObject.Splitting (IndexSet)

noncomputable section

namespace ComplementaryLemmas

section Split

variable {R : Type u} [Ring R] {X : SimplicialObject (ModuleCat.{u} R)} (s : X.Splitting)

/-- The vertices of a split simplicial module are the elements of its part of degree zero. -/
theorem splitting_ι_zero_πSummand (c : s.N 0) :
    s.πSummand (IndexSet.id (op ⦋0⦌)) (s.ι 0 c) = c := by
  have h : s.ι 0 ≫ s.πSummand (IndexSet.id (op ⦋0⦌)) = 𝟙 _ := by
    rw [← s.cofan_inj_id]
    exact s.cofan_inj_πSummand_eq_id _
  exact ConcreteCategory.congr_hom h c

/-- Every vertex of a split simplicial module is one of its part of degree zero. -/
theorem splitting_πSummand_ι_zero (x : X _⦋0⦌) :
    s.ι 0 (s.πSummand (IndexSet.id (op ⦋0⦌)) x) = x := by
  have h : s.πSummand (IndexSet.id (op ⦋0⦌)) ≫ (s.cofan _).inj (IndexSet.id (op ⦋0⦌)) = 𝟙 _ := by
    refine s.hom_ext' _ _ fun A => ?_
    obtain rfl : A = IndexSet.id _ := A.eqId_iff_len_le.2 (Nat.zero_le _)
    exact (s.cofan_inj_πSummand_eq_id_assoc _ _).trans (Category.comp_id _).symm
  rw [s.cofan_inj_id] at h
  exact ConcreteCategory.congr_hom h x

/-- In the part of a split simplicial module that is not degenerate, the faces of an edge differ by
its boundary. -/
theorem splitting_πSummand_δ (e : X _⦋1⦌) :
    s.πSummand (IndexSet.id (op ⦋0⦌)) (X.δ 0 e) - s.πSummand (IndexSet.id (op ⦋0⦌)) (X.δ 1 e) =
      s.d 1 0 (s.πSummand (IndexSet.id (op ⦋1⦌)) e) := by
  have h := s.toKaroubiNondegComplexIsoN₁.inv.f.comm 1 0
  have h' := ConcreteCategory.congr_hom h e
  have hd : AlternatingFaceMapComplex.objD X 0 = X.δ 0 - X.δ 1 := by
    rw [AlternatingFaceMapComplex.objD, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  refine Eq.trans ?_ h'.symm
  change _ = s.πSummand (IndexSet.id (op ⦋0⦌)) ((AlternatingFaceMapComplex.obj X).d 1 0 e)
  rw [AlternatingFaceMapComplex.obj_d_eq, ← map_sub]
  exact congrArg _ (ConcreteCategory.congr_hom hd e).symm

/-- Two vertices of a split simplicial module are joined by an edge exactly when they differ by a
boundary. -/
theorem nonempty_edge_iff_splitting (x₀ x₁ : X _⦋0⦌) :
    Nonempty (SSet.Edge (X := X ⋙ forget (ModuleCat.{u} R)) x₀ x₁) ↔
      ∃ b, s.d 1 0 b = s.πSummand (IndexSet.id (op ⦋0⦌)) x₁ -
        s.πSummand (IndexSet.id (op ⦋0⦌)) x₀ := by
  refine ⟨fun ⟨e⟩ => ⟨s.πSummand (IndexSet.id (op ⦋1⦌)) (show X _⦋1⦌ from e.edge), ?_⟩,
    fun ⟨b, hb⟩ => ?_⟩
  · rw [← splitting_πSummand_δ]
    exact congrArg₂ (fun x y => s.πSummand (IndexSet.id (op ⦋0⦌)) x -
        s.πSummand (IndexSet.id (op ⦋0⦌)) y) e.tgt_eq e.src_eq
  · let y : X _⦋1⦌ := s.ι 1 b
    have hy : s.πSummand (IndexSet.id (op ⦋1⦌)) y = b := by
      have h : s.ι 1 ≫ s.πSummand (IndexSet.id (op ⦋1⦌)) = 𝟙 _ := by
        rw [← s.cofan_inj_id]
        exact s.cofan_inj_πSummand_eq_id _
      exact ConcreteCategory.congr_hom h b
    have hd : X.δ 0 y - X.δ 1 y = x₁ - x₀ := by
      have h := splitting_πSummand_δ s y
      rw [hy, hb, ← map_sub, ← map_sub] at h
      rw [← splitting_πSummand_ι_zero s (X.δ 0 y - X.δ 1 y), h, splitting_πSummand_ι_zero]
    have h₀ (x : X _⦋0⦌) : X.δ 0 (X.σ 0 x) = x :=
      ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := (0 : Fin 1))) x
    have h₁ (x : X _⦋0⦌) : X.δ 1 (X.σ 0 x) = x :=
      ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := (0 : Fin 1))) x
    refine ⟨SSet.Edge.mk (X := X ⋙ forget (ModuleCat.{u} R))
      (y + X.σ 0 (x₀ - X.δ 1 y) : X _⦋1⦌) ?_ ?_⟩
    · change X.δ 1 (y + X.σ 0 (x₀ - X.δ 1 y)) = x₀
      rw [map_add, h₁, add_sub_cancel]
    · change X.δ 0 (y + X.σ 0 (x₀ - X.δ 1 y)) = x₁
      rw [map_add, h₀, add_sub_left_comm, hd, add_sub_cancel]

end Split

section Components

variable {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{u} R) ℤ)

/-- The truncation at degree zero ends in degree zero. -/
theorem boundaryLE_embeddingDownNat_zero : ComplexShape.embeddingDownNat.BoundaryLE 0 := by
  refine ⟨by simp [ComplexShape.embeddingDownNat], fun k hk => ?_⟩
  change -((0 : ℕ) : ℤ) + 1 = -(k : ℤ) at hk
  omega

/-- The part of a complex in degrees at most zero. -/
abbrev truncatedComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  K.truncLE' ComplexShape.embeddingDownNat

/-- The part of degree zero of the truncation consists of the cycles. -/
def truncatedZeroIso : (truncatedComplex K).X 0 ≅ K.cycles 0 :=
  K.truncLE'XIsoCycles ComplexShape.embeddingDownNat rfl boundaryLE_embeddingDownNat_zero

/-- An element of degree zero of the truncation is a boundary exactly when its class vanishes. -/
theorem exists_truncated_d_iff (c : (truncatedComplex K).X 0) :
    (∃ b, (DoldKan.Γ₀.splitting (truncatedComplex K)).d 1 0 b = c) ↔
      K.homologyπ 0 ((truncatedZeroIso K).hom c) = 0 := by
  have hd (b : (truncatedComplex K).X 1) :
      (DoldKan.Γ₀.splitting (truncatedComplex K)).d 1 0 b = (truncatedComplex K).d 1 0 b :=
    (ConcreteCategory.congr_hom
      ((DoldKan.Γ₀NondegComplexIso (truncatedComplex K)).hom.comm 1 0) b).symm
  have hK := K.truncLE'_d_eq_toCycles ComplexShape.embeddingDownNat (i := 1) (j := 0) rfl
    (i' := -1) (j' := 0) rfl rfl boundaryLE_embeddingDownNat_zero
  let a : (truncatedComplex K).X 1 ≅ K.X (-1) :=
    K.truncLE'XIso ComplexShape.embeddingDownNat rfl
      (ComplexShape.embeddingDownNat.not_boundaryLE_prev (i := 1) (j := 0) rfl)
  have hθ (b : (truncatedComplex K).X 1) :
      (truncatedZeroIso K).hom ((truncatedComplex K).d 1 0 b) = K.toCycles (-1) 0 (a.hom b) := by
    rw [hK]
    exact (ConcreteCategory.congr_hom (truncatedZeroIso K).inv_hom_id _)
  refine ⟨fun ⟨b, hb⟩ => ?_, fun h => ?_⟩
  · rw [← hb]
    refine (congrArg (K.homologyπ 0) ((congrArg _ (hd b)).trans (hθ b))).trans ?_
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (-1) 0) _
  · rw [homologyπ_apply_eq_zero_iff, CochainComplex.prev] at h
    obtain ⟨w, hw⟩ := h
    refine ⟨a.inv w, (hd _).trans ?_⟩
    have hinj : Function.Injective (truncatedZeroIso K).hom :=
      ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1
    refine hinj ((hθ _).trans (iCycles_injective 0 (Eq.trans ?_ hw)))
    refine (ConcreteCategory.congr_hom (K.toCycles_i (-1) 0) _).trans (congrArg (K.d (-1) 0) ?_)
    exact ConcreteCategory.congr_hom a.inv_hom_id w

/-- The space of a complex of modules. -/
abbrev doldKanSpace : CochainComplex (ModuleCat.{u} R) ℤ ⥤ SSet.{u} :=
  ComplexShape.embeddingDownNat.truncLE'Functor (ModuleCat.{u} R) ⋙ DoldKan.Γ₀ ⋙
    (SimplicialObject.whiskering _ _).obj (forget (ModuleCat.{u} R))

/-- The vertex of a cycle of degree zero. -/
def vertexOfCycle (z : K.cycles 0) : (doldKanSpace.obj K : SSet.{u}) _⦋0⦌ :=
  (DoldKan.Γ₀.splitting (truncatedComplex K)).ι 0 ((truncatedZeroIso K).inv z)

/-- The cycle of a vertex. -/
def cycleOfVertex (x : (doldKanSpace.obj K : SSet.{u}) _⦋0⦌) : K.cycles 0 :=
  (truncatedZeroIso K).hom
    ((DoldKan.Γ₀.splitting (truncatedComplex K)).πSummand (IndexSet.id (op ⦋0⦌)) x)

/-- The cycle of the vertex of a cycle is that cycle. -/
theorem cycleOfVertex_vertexOfCycle (z : K.cycles 0) :
    cycleOfVertex K (vertexOfCycle K z) = z :=
  (congrArg (truncatedZeroIso K).hom (splitting_ι_zero_πSummand _ _)).trans
    (ConcreteCategory.congr_hom (truncatedZeroIso K).inv_hom_id z)

/-- Every vertex is that of its cycle. -/
theorem vertexOfCycle_cycleOfVertex (x : (doldKanSpace.obj K : SSet.{u}) _⦋0⦌) :
    vertexOfCycle K (cycleOfVertex K x) = x :=
  (congrArg ((DoldKan.Γ₀.splitting (truncatedComplex K)).ι 0)
    (ConcreteCategory.congr_hom (truncatedZeroIso K).hom_inv_id _)).trans
      (splitting_πSummand_ι_zero _ _)

/-- Two vertices are joined by an edge exactly when their cycles have the same class. -/
theorem nonempty_edge_iff_homologyπ (x₀ x₁ : (doldKanSpace.obj K : SSet.{u}) _⦋0⦌) :
    Nonempty (SSet.Edge x₀ x₁) ↔
      K.homologyπ 0 (cycleOfVertex K x₀) = K.homologyπ 0 (cycleOfVertex K x₁) := by
  refine (nonempty_edge_iff_splitting (DoldKan.Γ₀.splitting (truncatedComplex K)) x₀ x₁).trans ?_
  refine (exists_truncated_d_iff K _).trans ?_
  refine Iff.trans (Eq.congr_left ?_) (sub_eq_zero.trans eq_comm)
  exact (congrArg (K.homologyπ 0) (map_sub (truncatedZeroIso K).hom.hom _ _)).trans
    (map_sub (K.homologyπ 0).hom _ _)

/-- **The components of the space of a complex are its homology in degree zero.** -/
def componentsEquivHomology : SSet.π₀ (doldKanSpace.obj K) ≃ K.homology 0 :=
  Equiv.ofBijective
    (SSet.π₀.lift (fun x => K.homologyπ 0 (cycleOfVertex K x)) fun x₀ x₁ e =>
      (nonempty_edge_iff_homologyπ K x₀ x₁).1 ⟨e⟩) <| by
    refine ⟨fun a b h => ?_, fun c => ?_⟩
    · induction a with | mk x₀ =>
      induction b with | mk x₁ =>
      obtain ⟨e⟩ := (nonempty_edge_iff_homologyπ K x₀ x₁).2 h
      exact SSet.π₀.sound e
    · obtain ⟨z, rfl⟩ := exists_homologyπ_apply 0 c
      exact ⟨SSet.π₀.mk (vertexOfCycle K z),
        congrArg (K.homologyπ 0) (cycleOfVertex_vertexOfCycle K z)⟩

/-- The component of the vertex of a cycle corresponds to the class of the cycle. -/
theorem componentsEquivHomology_mk (z : K.cycles 0) :
    componentsEquivHomology K (SSet.π₀.mk (vertexOfCycle K z)) = K.homologyπ 0 z :=
  congrArg (K.homologyπ 0) (cycleOfVertex_vertexOfCycle K z)

variable {K} {L : CochainComplex (ModuleCat.{u} R) ℤ}

/-- A map of complexes acts on the vertices of cycles as on the cycles. -/
theorem doldKanSpace_map_vertexOfCycle (f : K ⟶ L) (z : K.cycles 0) :
    (doldKanSpace.map f).app (op ⦋0⦌) (vertexOfCycle K z) = vertexOfCycle L (cyclesMap f 0 z) := by
  have h := (DoldKan.Γ₀'.map (truncLE'Map f ComplexShape.embeddingDownNat)).comm 0
  have h' := truncLE'Map_f_eq_cyclesMap f ComplexShape.embeddingDownNat
    boundaryLE_embeddingDownNat_zero (i' := 0) rfl
  refine (ConcreteCategory.congr_hom h ((truncatedZeroIso K).inv z)).trans ?_
  refine congrArg ((DoldKan.Γ₀.splitting (truncatedComplex L)).ι 0) ?_
  refine (ConcreteCategory.congr_hom h' ((truncatedZeroIso K).inv z)).trans ?_
  refine congrArg (fun z => (truncatedZeroIso L).inv (cyclesMap f 0 z)) ?_
  exact ConcreteCategory.congr_hom (truncatedZeroIso K).inv_hom_id z

/-- The correspondence of components and homology is natural. -/
theorem componentsEquivHomology_map (f : K ⟶ L) (a : SSet.π₀ (doldKanSpace.obj K)) :
    componentsEquivHomology L (SSet.mapπ₀ (doldKanSpace.map f) a) =
      homologyMap f 0 (componentsEquivHomology K a) := by
  induction a with | mk x =>
  obtain ⟨z, rfl⟩ : ∃ z, vertexOfCycle K z = x := ⟨_, vertexOfCycle_cycleOfVertex K x⟩
  rw [SSet.mapπ₀_mk, doldKanSpace_map_vertexOfCycle, componentsEquivHomology_mk,
    componentsEquivHomology_mk, homologyMap_π_apply]

end Components

end ComplementaryLemmas

end
