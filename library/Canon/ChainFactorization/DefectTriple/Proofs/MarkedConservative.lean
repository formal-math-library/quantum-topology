/-
Algebras on disks with a marked subspace are detected on plain and marked pieces.
-/
import Canon.ChainFactorization.CollarAlgebra
import Canon.ChainFactorization.DefectTriple.Proofs.FunTensorDetection
import Canon.ChainFactorization.MarkedCubes
import Canon.InfinityCat.Conservative
import Canon.Lemmas.ChainFactorization.CubeMonoidalMaps
import Canon.Lemmas.ChainFactorization.MarkedCubesMonoidal
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows

/-!
# Restriction to plain cubes and marked slices is conservative

Every family of unions of pieces projects by coCartesian edges to its members, and each member
receives one from the family of its pieces, which are single plain or marked cubes.  So a
morphism of algebras on disks with a marked subspace is invertible as soon as its restrictions
to plain cubes and to marked slices are.

## Main results

* `FieldTheoryResults.DefectTriple.forall_markedDiskOp`, `FieldTheoryResults.DefectTriple.isInvertibleEdge_markedDiskOp`
* `FieldTheoryResults.DefectTriple.isConservative_restrictionPair`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat FactorizationHomology ChainFactorization
  MonoidalCategory CartesianMonoidalCategory InfinityCat.LocalizationExistence

noncomputable section

namespace FieldTheoryResults.DefectTriple

section Values

variable {C D V : SSet.{1}} {p : C ⟶ NFin.{1}} {p' : D ⟶ NFin.{1}} {q : V ⟶ NFin.{1}}
  {f : C ⟶ D} {R : (FunTensor p' q : SSet.{1}) ⟶ (FunTensor p q : SSet.{1})}

/-- The evaluation of a restricted functor is an evaluation of the functor. -/
theorem whiskerLeft_restriction_evalFun (hR : IsRestrictionAlong p p' q f R) :
    (C ◁ R) ≫ evalFun p q = (f ▷ _) ≫ evalFun p' q := by
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry, hR,
    ← MonoidalClosed.curry_uncurry ((FunTensor p' q).ι ≫ _), MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]

/-- The values of a restricted morphism are values of the morphism. -/
theorem valueEdge_restriction (hR : IsRestrictionAlong p p' q f R)
    {x y : (FunTensor p' q : SSet.{1}) _⦋0⦌} (ε : Edge x y) (c : C _⦋0⦌) :
    (valueEdge (ε.map R) c).edge = (valueEdge ε (f.app _ c)).edge := by
  refine (congrArg (fun φ : C ⊗ (FunTensor p' q : SSet.{1}) ⟶ V =>
    φ.app _ ((C.σ 0 c, ε.edge) : (C ⊗ _ : SSet.{1}) _⦋1⦌))
      (whiskerLeft_restriction_evalFun hR)).trans ?_
  exact congrArg (fun z => (evalFun p' q).app _ ((z, ε.edge) : (D ⊗ _ : SSet.{1}) _⦋1⦌))
    (σ_naturality_apply f 0 c)

/-- An invertible morphism has invertible values. -/
theorem isInvertibleEdge_valueEdge [Quasicategory V] [InnerFibration q]
    {x y : (FunTensor p q : SSet.{1}) _⦋0⦌} {ε : Edge x y} (hε : IsInvertibleEdge ε) (c : C _⦋0⦌) :
    V.IsInvertibleEdge (valueEdge ε c).edge := by
  refine cast (congrArg V.IsInvertibleEdge ?_) (isInvertibleEdge_app
    (lift (SSet.const c) (𝟙 _) ≫ evalFun p q) ((isInvertibleEdge_iff_edge _).1 hε))
  exact congrArg (fun z => (evalFun p q).app _ ((z, ε.edge) : (C ⊗ _ : SSet.{1}) _⦋1⦌))
    (const_app_one c ε.edge)

end Values

variable {d n : ℕ}

/-- The families of unions of pieces. -/
abbrev MarkedFam (d n : ℕ) : Type 1 :=
  OperadicNerve.Fam (MarkedCubes.points d n) MarkedCubes.continuous_comp

/-- The vertex of a family of unions of pieces. -/
abbrev markedFamVertex (X : MarkedFam d n) : (markedDiskOp d n) _⦋0⦌ :=
  OperadicNerve.vertex X

/-- Pieces numbered along a map of indices, with their marks, give a coCartesian edge. -/
theorem exists_isCoCartesianEdge_of_equiv (X : MarkedFam d n) {l : ℕ}
    (α : Fin X.1 → Option (Fin l)) (Y : Fin l → MarkedCubes d n)
    (e : ∀ j, (Σ i : {i : Fin X.1 // α i = some j}, Fin (X.2 i).card) ≃ Fin (Y j).card)
    (hS : ∀ j i c, (Y j).marked (e j ⟨i, c⟩) = (X.2 i.1).marked c) :
    ∃ φ : Edge (markedFamVertex X) (markedFamVertex ⟨l, Y⟩),
      IsCoCartesianEdge (markedDiskOp.proj d n) φ.edge ∧
        (markedDiskOp.proj d n).app _ φ.edge =
          ComposableArrows.mk₁ (X₀ := FinPtd.of X.1) (X₁ := FinPtd.of l) α := by
  have hY := fun j => MarkedCubes.isDisjointUnion_inclOf
    (M := fun i : {i : Fin X.1 // α i = some j} => X.2 i) (e j) (hS j)
  refine ⟨Edge.mk (OperadicNerve.edge (OperadicNerve.Fam.pushHom X α Y _ hY))
    (OperadicNerve.δ_one_edge _) (OperadicNerve.δ_zero_edge _),
    OperadicNerve.isCoCartesianEdge_edge_pushHom _ α Y _ hY, ?_⟩
  exact (OperadicNerve.proj_app_edge _).trans
    (congrArg (fun β : FinPtd.of.{1} X.1 ⟶ FinPtd.of l => ComposableArrows.mk₁ β)
      (OperadicNerve.Fam.index_pushHom X α Y _ hY))

/-- One piece, marked or not. -/
abbrev oneMarkedPiece (b : Bool) : MarkedCubes d n :=
  ⟨1, fun _ => b⟩

/-- A single plain cube. -/
theorem exists_plainCubes_app_eq :
    ∃ w, (plainCubes d n).app _ w = markedFamVertex ⟨1, fun _ => oneMarkedPiece false⟩ := by
  refine ⟨(cubesAsNerve n).inv.app _
    (OperadicNerve.vertex ⟨1, fun _ => (⟨1⟩ : CubeObj n)⟩), ?_⟩
  change (operadicNerveMap _ _).app _
    ((cubesAsNerve n).hom.app _ ((cubesAsNerve n).inv.app _ _)) = _
  rw [Iso.inv_hom_id_app_apply]
  exact CoherentNerve.vertex_ext rfl

/-- A single marked cube. -/
theorem exists_markedSlices_app_eq (h : d ≤ n) :
    ∃ w, (markedSlices h).app _ w = markedFamVertex ⟨1, fun _ => oneMarkedPiece true⟩ := by
  refine ⟨(cubesAsNerve d).inv.app _
    (OperadicNerve.vertex ⟨1, fun _ => (⟨1⟩ : CubeObj d)⟩), ?_⟩
  change (operadicNerveMap _ _).app _
    ((cubesAsNerve d).hom.app _ ((cubesAsNerve d).inv.app _ _)) = _
  rw [Iso.inv_hom_id_app_apply]
  exact CoherentNerve.vertex_ext rfl

/-- The members of a family are the targets of coCartesian edges over the `ρ^i`. -/
theorem exists_memberEdges {m : ℕ} (X : Fin m → MarkedCubes d n) :
    ∃ φ : ∀ i, Edge (markedFamVertex ⟨m, X⟩) (markedFamVertex ⟨1, fun _ => X i⟩),
      ∀ i, IsCoCartesianEdge (markedDiskOp.proj d n) (φ i).edge ∧
        (markedDiskOp.proj d n).app _ (φ i).edge = (NFin.rho m i).edge := by
  let α : Fin m → Fin m → Option (Fin 1) := fun i c => if c = i then some 0 else none
  have hα : ∀ i c, α i c = some (0 : Fin 1) → c = i := fun i c h => by
    by_contra hc
    simp [α, hc] at h
  choose φ hφ hρ using fun i => exists_isCoCartesianEdge_of_equiv (⟨m, X⟩ : MarkedFam d n) (α i)
    (fun _ => X i)
    (fun j =>
      { toFun := fun z =>
          Fin.cast (congrArg (fun c => (X c).card)
            (hα i _ (z.1.2.trans (congrArg some (Subsingleton.elim j 0))))) z.2
        invFun := fun c => ⟨⟨i, by simp [α, Subsingleton.elim j 0]⟩, c⟩
        left_inv := fun z => by
          obtain ⟨⟨a, ha⟩, c⟩ := z
          obtain rfl := hα i a (ha.trans (congrArg some (Subsingleton.elim j 0)))
          rfl
        right_inv := fun _ => rfl })
    (fun j z c => by
      obtain ⟨a, ha⟩ := z
      obtain rfl := hα i a (ha.trans (congrArg some (Subsingleton.elim j 0)))
      rfl)
  exact ⟨φ, fun i => ⟨hφ i, hρ i⟩⟩

/-- A union of pieces is the target of a coCartesian edge from the family of its pieces. -/
theorem exists_piecesEdge (S : MarkedCubes d n) :
    ∃ φ : Edge (markedFamVertex ⟨S.card, fun c => oneMarkedPiece (S.marked c)⟩)
        (markedFamVertex ⟨1, fun _ => S⟩),
      IsCoCartesianEdge (markedDiskOp.proj d n) φ.edge := by
  obtain ⟨φ, hφ, -⟩ := exists_isCoCartesianEdge_of_equiv
    (⟨S.card, fun c => oneMarkedPiece (S.marked c)⟩ : MarkedFam d n) (fun _ => some (0 : Fin 1))
    (fun _ => S)
    (fun j =>
      { toFun := fun z => z.1.1
        invFun := fun c => ⟨⟨c, congrArg some (Subsingleton.elim _ _)⟩, (0 : Fin 1)⟩
        left_inv := fun z => Sigma.ext (Subtype.ext rfl)
          (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))
        right_inv := fun _ => rfl })
    (fun _ _ _ => rfl)
  exact ⟨φ, hφ⟩

/-- **A property of families of unions of pieces that passes along coCartesian edges and from
the members to the family holds everywhere once it holds at a plain and at a marked cube.** -/
theorem forall_markedDiskOp {P : (markedDiskOp d n) _⦋0⦌ → Prop}
    (hb : ∀ b, P (markedFamVertex ⟨1, fun _ => oneMarkedPiece b⟩))
    (htarget : ∀ {c c'} (φ : Edge c c'),
      IsCoCartesianEdge (markedDiskOp.proj d n) φ.edge → P c → P c')
    (hsegal : ∀ {m : ℕ} {c} (_ : (markedDiskOp.proj d n).app _ c = NFin.pt m)
      {a : Fin m → (markedDiskOp d n) _⦋0⦌} (φ : ∀ i, Edge c (a i)),
      (∀ i, IsCoCartesianEdge (markedDiskOp.proj d n) (φ i).edge) →
      (∀ i, (markedDiskOp.proj d n).app _ (φ i).edge = (NFin.rho m i).edge) →
      (∀ i, P (a i)) → P c)
    (v : (markedDiskOp d n) _⦋0⦌) : P v := by
  have hfam : ∀ {m : ℕ} (X : Fin m → MarkedCubes d n),
      (∀ i, P (markedFamVertex ⟨1, fun _ => X i⟩)) →
      P (markedFamVertex ⟨m, X⟩) := fun {m} X hX => by
    obtain ⟨φ, hφ⟩ := exists_memberEdges X
    exact hsegal (OperadicNerve.proj_app_vertex _) φ (fun i => (hφ i).1) (fun i => (hφ i).2) hX
  obtain ⟨⟨m, X⟩, rfl⟩ : ∃ X, markedFamVertex X = v := ⟨_, OperadicNerve.vertex_family v⟩
  refine hfam X fun i => ?_
  obtain ⟨φ, hφ⟩ := exists_piecesEdge (X i)
  exact htarget φ hφ (hfam _ fun _ => hb _)

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]

/-- **A morphism of algebras on disks with a marked subspace that is invertible at a plain and
at a marked cube is invertible.** -/
theorem isInvertibleEdge_markedDiskOp
    {x y : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) _⦋0⦌} (ε : Edge x y)
    (hb : ∀ b, V.IsInvertibleEdge (valueEdge ε (markedFamVertex ⟨1, fun _ => oneMarkedPiece b⟩)).edge) :
    IsInvertibleEdge ε := by
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  exact isInvertibleEdge_funTensor_of_forall ε <|
    forall_markedDiskOp (P := fun c => V.IsInvertibleEdge (valueEdge ε c).edge) hb
      (fun φ hφ h => isInvertibleEdge_value_target ε φ hφ h)
      fun hc _ φ hφ hρ h => isInvertibleEdge_value_of_segal ε hc φ hφ hρ h

/-- **Restriction to plain cubes and marked slices is conservative.** -/
theorem isConservative_restrictionPair (h : d ≤ n)
    {rn : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1})}
    {rd : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1})}
    (hn : IsRestrictionAlong (cubeFamilies.proj n) (markedDiskOp.proj d n) q (plainCubes d n) rn)
    (hd : IsRestrictionAlong (cubeFamilies.proj d) (markedDiskOp.proj d n) q (markedSlices h) rd) :
    InfinityCat.IsConservative (lift rn rd) := by
  intro x y ε hε
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine isInvertibleEdge_markedDiskOp ε fun b => ?_
  cases b
  · obtain ⟨w, hw⟩ := exists_plainCubes_app_eq (d := d) (n := n)
    rw [← hw, ← valueEdge_restriction hn ε w]
    have h₁ : IsInvertibleEdge (ε.map rn) :=
      isInvertibleEdge_of_edge_eq rfl (hε.map (fst _ _))
    exact isInvertibleEdge_valueEdge h₁ w
  · obtain ⟨w, hw⟩ := exists_markedSlices_app_eq h
    rw [← hw, ← valueEdge_restriction hd ε w]
    have h₁ : IsInvertibleEdge (ε.map rd) :=
      isInvertibleEdge_of_edge_eq rfl (hε.map (snd _ _))
    exact isInvertibleEdge_valueEdge h₁ w

end FieldTheoryResults.DefectTriple
