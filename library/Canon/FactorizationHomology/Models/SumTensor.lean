import Canon.FactorizationHomology.MfldOperad.Sanity
import Canon.FactorizationHomology.Models.Member
import Canon.FactorizationHomology.Models.MemberSimplexSum
import Canon.Lemmas.InfinityCat.CoherentIso

/-!
# Disjoint union is the tensor product of manifolds

For two manifolds `M` and `N`, the family `(M, N)` is the source of three coCartesian edges of
`MfldOp n`: to `M` and to `N` over the maps `ρ¹` and `ρ²`, and to the sum `M ⊔ N` over the map
`⟨2⟩ → ⟨1⟩` that sends both points to the point.  The last one is the morphism to the family
of the disjoint unions along that map, followed by an isomorphism.

* `FactorizationHomology.Mfld.sigmaPairHomeomorph`: the disjoint union of the members of a
  family of two manifolds is homeomorphic to their sum.
* `FactorizationHomology.MfldOp.exists_isCoCartesianEdge_pair`: the three coCartesian edges.
* `FactorizationHomology.MfldOp.exists_isCoCartesianEdge_pt_sum`: the sum is a tensor product.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat SSet

namespace FactorizationHomology

variable {n : ℕ}

/-- The map from the members of a family of two spaces to their sum. -/
def Mfld.pairToSum (M N : Mfld.{u} n) : (i : Fin 2) → ((![M, N] : Fin 2 → Mfld.{u} n) i : Type u) →
    (M : Type u) ⊕ (N : Type u) :=
  Fin.cases (fun m => Sum.inl m) (fun j => Fin.cases (fun m => Sum.inr m) (fun k => k.elim0) j)

/-- The disjoint union of the two members of a family of two manifolds, indexed by the elements
of `Fin 2` that satisfy a condition that holds for both, is homeomorphic to their sum. -/
def Mfld.sigmaPairHomeomorph (M N : Mfld.{u} n) (c : Fin 2 → Prop) (hc : ∀ i, c i) :
    (Σ i : {i : Fin 2 // c i}, ((![M, N] : Fin 2 → Mfld.{u} n) i.1 : Type u)) ≃ₜ
      (M : Type u) ⊕ (N : Type u) where
  toFun x := Mfld.pairToSum M N x.1.1 x.2
  invFun := Sum.elim (fun m => ⟨⟨0, hc 0⟩, m⟩) (fun m => ⟨⟨1, hc 1⟩, m⟩)
  left_inv := by
    rintro ⟨⟨i, hi⟩, m⟩
    fin_cases i <;> rfl
  right_inv := by
    rintro (m | m) <;> rfl
  continuous_toFun := by
    refine continuous_sigma fun i => ?_
    obtain ⟨i, hi⟩ := i
    fin_cases i
    · exact continuous_inl
    · exact continuous_inr
  continuous_invFun := Continuous.sumElim
    (continuous_sigmaMk (σ := fun i : {i : Fin 2 // c i} =>
      ((![M, N] : Fin 2 → Mfld.{u} n) i.1 : Type u)) (i := ⟨0, hc 0⟩))
    (continuous_sigmaMk (σ := fun i : {i : Fin 2 // c i} =>
      ((![M, N] : Fin 2 → Mfld.{u} n) i.1 : Type u)) (i := ⟨1, hc 1⟩))

namespace MfldOp

/-- Disjoint union is the tensor product of `MfldOp n`: for two manifolds `M` and `N`, the
family `(M, N)` is the source of three coCartesian edges for the structure map: one to the
sum `M ⊔ N` over the map `⟨2⟩ → ⟨1⟩` that sends both points to the point, and one to each of
`M` and `N` over the maps `ρ¹` and `ρ²`. -/
theorem exists_isCoCartesianEdge_pair (M N : Mfld.{u} n) :
    ∃ e e₁ e₂ : (MfldOp.{u} n) _⦋1⦌,
      family ((MfldOp.{u} n).δ 1 e) = ⟨2, ![M, N]⟩ ∧
      IsCoCartesianEdge (proj.{u} n) e ∧ IsCoCartesianEdge (proj.{u} n) e₁ ∧
      IsCoCartesianEdge (proj.{u} n) e₂ ∧
      (MfldOp.{u} n).δ 1 e₁ = (MfldOp.{u} n).δ 1 e ∧
      (MfldOp.{u} n).δ 1 e₂ = (MfldOp.{u} n).δ 1 e ∧
      (proj n).app _ e = (NFin.fold 2).edge ∧ (proj n).app _ e₁ = (NFin.rho 2 0).edge ∧
      (proj n).app _ e₂ = (NFin.rho 2 1).edge ∧
      (MfldOp.{u} n).δ 0 e = pt ⟨TopCat.of (M ⊕ N), M.2.sum N.2⟩ ∧
      (MfldOp.{u} n).δ 0 e₁ = pt M ∧ (MfldOp.{u} n).δ 0 e₂ = pt N := by
  let X : MfldOp.Fam.{u} n := ⟨2, ![M, N]⟩
  let α : Fin X.1 → Option (Fin 1) := FinPtd.fold.{u + 1} 2
  let P : Mfld.{u} n := (Fam.push X α).2 (0 : Fin 1)
  let S : Mfld.{u} n := ⟨TopCat.of (M ⊕ N), M.2.sum N.2⟩
  have hpush : Fam.push X α = Fam.singleObj P :=
    congrArg (Sigma.mk 1) (funext fun j =>
      congrArg (Fam.push X α).2 (Subsingleton.elim j (0 : Fin 1)))
  obtain ⟨φ⟩ : Nonempty (P ≅ S) := (Mfld.nonempty_iso_iff P S).2
    ⟨Mfld.sigmaPairHomeomorph M N (fun i => α i = some 0) fun _ => rfl⟩
  let g : Fam.push X α ≅ Fam.singleObj S := eqToIso hpush ≪≫ (Fam.single n).mapIso φ
  have hg : ∀ j : Fin (Fam.push X α).1, Fam.Hom.index g.hom j = some (0 : Fin 1) := by
    intro j
    have h1 : Fam.Hom.index g.hom j = (Fam.Hom.index (eqToHom hpush) j).bind
        (Fam.Hom.index ((Fam.single n).map φ.hom)) := rfl
    rw [h1, Fam.index_eqToHom_apply]
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  have hindex : Fam.Hom.index (Fam.pushHom X α ≫ g.hom) = FinPtd.fold.{u + 1} 2 := by
    funext i
    have h2 : Fam.Hom.index (Fam.pushHom X α ≫ g.hom) i =
        (Fam.Hom.index (Fam.pushHom X α) i).bind (Fam.Hom.index g.hom) := rfl
    rw [h2, Fam.index_pushHom]
    exact hg (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  have hco : ∀ {Y : MfldOp.Fam.{u} n} (f : X ⟶ Y),
      CoherentNerve.IsStrictlyCoCartesian (MfldOp.Fam.indexFunctor n) f →
      IsCoCartesianEdge (proj.{u} n) ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)) := fun f hf =>
    CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (MfldOp.Fam.indexFunctor n)
      (MfldOp.Fam.isConstantOnEdges_indexFunctor n) (proj n) (fun _ _ => rfl) _ hf
  refine ⟨_, _, _, ?_, hco _ ((MfldOp.Fam.isStrictlyCoCartesian_pushHom X α).comp_iso g),
    hco _ (Fam.isStrictlyCoCartesian_memberHom X 0),
    hco _ (Fam.isStrictlyCoCartesian_memberHom X 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [δ_one_ofNerve_app_mk₁]
    exact family_vertex X
  · rw [δ_one_ofNerve_app_mk₁, δ_one_ofNerve_app_mk₁]
  · rw [δ_one_ofNerve_app_mk₁, δ_one_ofNerve_app_mk₁]
  · exact (proj_app_edge _).trans (congrArg (fun a : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 =>
      ComposableArrows.mk₁ a) hindex)
  · exact (proj_app_edge _).trans (congrArg (fun a : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 =>
      ComposableArrows.mk₁ a) (funext (Fam.index_memberHom X 0)))
  · exact (proj_app_edge _).trans (congrArg (fun a : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 =>
      ComposableArrows.mk₁ a) (funext (Fam.index_memberHom X 1)))
  · exact (δ_zero_ofNerve_app_mk₁ _).trans (ofNerve_app_family (pt S))
  · exact (δ_zero_ofNerve_app_mk₁ _).trans (ofNerve_app_family (pt M))
  · exact (δ_zero_ofNerve_app_mk₁ _).trans (ofNerve_app_family (pt N))

/-- The objects `M` and `N` of `MfldOp n` have the sum `M ⊔ N` as a tensor product: one object is
the source of coCartesian edges to `M`, to `N` and to `M ⊔ N` over the maps `ρ¹`, `ρ²` and
`⟨2⟩ → ⟨1⟩`. -/
theorem exists_isCoCartesianEdge_pt_sum (M N : Mfld.{u} n) :
    ∃ e e₁ e₂ : (MfldOp.{u} n) _⦋1⦌,
      IsCoCartesianEdge (proj.{u} n) e ∧ IsCoCartesianEdge (proj.{u} n) e₁ ∧
      IsCoCartesianEdge (proj.{u} n) e₂ ∧
      (MfldOp.{u} n).δ 1 e₁ = (MfldOp.{u} n).δ 1 e ∧
      (MfldOp.{u} n).δ 1 e₂ = (MfldOp.{u} n).δ 1 e ∧
      (proj n).app _ e = (NFin.fold 2).edge ∧ (proj n).app _ e₁ = (NFin.rho 2 0).edge ∧
      (proj n).app _ e₂ = (NFin.rho 2 1).edge ∧
      (MfldOp.{u} n).δ 0 e = pt ⟨TopCat.of (M ⊕ N), M.2.sum N.2⟩ ∧
      (MfldOp.{u} n).δ 0 e₁ = pt M ∧ (MfldOp.{u} n).δ 0 e₂ = pt N := by
  obtain ⟨e, e₁, e₂, -, h⟩ := exists_isCoCartesianEdge_pair M N
  exact ⟨e, e₁, e₂, h⟩

end MfldOp

end FactorizationHomology
