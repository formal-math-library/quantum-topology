/-
The discs of an open theory.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabelling
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabellingRight
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Functor

/-!
# The action of discs

A disc beside intervals is the tensor product of the identity with the disc, between
concatenations; so its action on the values of a module commutes with permutations and comparison
maps, and two discs commute by the Koszul rule.

* `discCell`, `discMap`: a disc alone, and its action beside intervals.
* `act_mem`, `act_perm`, `act_comparison`: the first laws of the extended category.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct
open CellList (glueChain)

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- A disc as a morphism. -/
def discCell (g : Disc L) : (openObject g.source : Open K d L) ⟶ openObject g.target :=
  ObjectProperty.homMk (chainClass K d g.cell)

/-- The degree of a disc. -/
theorem discCell_mem (g : Disc L) :
    (discCell g : (openObject g.source : Open K d L) ⟶ _) ∈
      homDeg (openObject g.source) (openObject g.target) (g.deg d) := by
  have h := chainClass_mem (K := K) (d := d) g.cell
  rwa [g.degree_cell] at h

/-- A disc beside intervals is a tensor product between concatenations. -/
theorem appendHom_discHom (g : Disc L) (α : List (L × L)) :
    appendHom α g.source ≫ discHom g α =
      tensorHom (𝟙 (openObject α : Open K d L)) (discCell g) ≫ appendHom α g.target := by
  refine InducedCategory.hom_ext ?_
  show glueChain K d _ _ _ (surfaceRelabel K d (appendIso α g.source))
      (chainClass K d (g.cellBeside α)) =
    glueChain K d _ _ _ (CellList.unionChains K d _ _ _ _
      (surfaceId K d (openBoundary α)) (chainClass K d g.cell))
      (surfaceRelabel K d (appendIso α g.target))
  have hu : ((CellList.relabelling (openBoundary α) (openBoundary α) (Equiv.refl _)
      (Equiv.refl _)).disjointUnion g.cell).IsNodal :=
    (CellList.isNodal_relabelling _ _ _ _ (fun _ => rfl) fun _ => rfl).disjointUnion
      g.isNodal_cell
  rw [surfaceId, CellList.unionChains_chainClass, surfaceRelabel, surfaceRelabel,
    glueChain_chainClass (isNodal_relabelling_iso _) (g.isNodal_cellBeside α),
    CellList.glueSum_relabelling_iso_left _ (g.isNodal_cellBeside α),
    glueChain_chainClass hu (isNodal_relabelling_iso _),
    CellList.glueSum_relabelling_iso_right _ hu, Disc.cellBeside, CellList.reindex_reindex,
    BoundaryIso.self_trans_symm, BoundaryIso.trans_refl]

/-- A morphism out of a concatenation is determined after concatenating. -/
theorem eq_of_appendHom {α β : List (L × L)} {Y : Open K d L}
    {φ ψ : openObject (α ++ β) ⟶ Y} (h : appendHom α β ≫ φ = appendHom α β ≫ ψ) : φ = ψ := by
  have e : relabelHom (X := openObject (α ++ β)) (Y := tensorObj (openObject α) (openObject β))
      (appendIso α β).symm ≫ appendHom α β = 𝟙 (openObject (α ++ β) : Open K d L) :=
    (relabelHom_comp (X := openObject (α ++ β)) (Y := tensorObj (openObject α) (openObject β))
      (Z := openObject (α ++ β)) _ _).trans
        ((congrArg _ (BoundaryIso.symm_trans_self _)).trans (relabelHom_refl _))
  rw [← Category.id_comp φ, ← Category.id_comp ψ, ← e, Category.assoc, Category.assoc, h]

variable {α β γ : List (L × L)}

/-- Discs commute with permutations of the intervals beside them. -/
theorem permHom_discHom (g : Disc L) (σ : IntervalPerm α β) :
    discHom g α ≫ permHom (σ.append (IntervalPerm.refl g.target)) =
      permHom (σ.append (IntervalPerm.refl g.source)) ≫
        (discHom g β : (openObject (β ++ g.source) : Open K d L) ⟶ _) := by
  refine eq_of_appendHom ?_
  rw [← Category.assoc, appendHom_discHom, Category.assoc, ← tensorHom_permHom_appendHom]
  conv_rhs => rw [← Category.assoc, ← tensorHom_permHom_appendHom, Category.assoc,
    appendHom_discHom]
  rw [← Category.assoc, ← Category.assoc,
    tensorHom_comp _ _ (id_mem (openObject α)) (closedDegZero_permHom _).1,
    tensorHom_comp _ _ (closedDegZero_permHom σ).1 (discCell_mem g), permHom_refl, permHom_refl,
    Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id, zero_mul, zero_mul]

/-- A disc beside further intervals in front. -/
theorem tensorHom_discHom (g : Disc L) (γ α : List (L × L)) :
    tensorHom (𝟙 (openObject γ : Open K d L)) (discHom g α) ≫ appendHom γ (α ++ g.target) =
      (appendHom γ (α ++ g.source) ≫
        permHom (IntervalPerm.ofEq (List.append_assoc γ α g.source).symm)) ≫
        discHom g (γ ++ α) ≫ permHom (IntervalPerm.ofEq (List.append_assoc γ α g.target)) := by
  have hs : tensorHom (𝟙 (openObject γ : Open K d L)) (appendHom α g.source) ≫
      (appendHom γ (α ++ g.source) ≫
        permHom (IntervalPerm.ofEq (List.append_assoc γ α g.source).symm)) =
      (associator (openObject γ) (openObject α) (openObject g.source)).inv ≫
        tensorHom (appendHom γ α) (𝟙 (openObject g.source)) ≫ appendHom (γ ++ α) g.source := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Category.assoc _ (tensorHom _ _),
      ← appendHom_assoc, Category.assoc, Category.assoc, permHom_comp,
      show (IntervalPerm.ofEq (List.append_assoc γ α g.source)).trans
        (IntervalPerm.ofEq (List.append_assoc γ α g.source).symm) = IntervalPerm.refl _ from
          IntervalPerm.ext_pos fun _ => rfl, permHom_refl, Category.comp_id]
  have hcancel : ∀ {φ ψ : tensorObj (openObject γ : Open K d L) (openObject (α ++ g.source)) ⟶
      openObject (γ ++ (α ++ g.target))},
      tensorHom (𝟙 (openObject γ)) (appendHom α g.source) ≫ φ =
        tensorHom (𝟙 (openObject γ)) (appendHom α g.source) ≫ ψ → φ = ψ := by
    intro φ ψ h
    let e := relabelHom (X := openObject (α ++ g.source))
      (Y := tensorObj (openObject α) (openObject g.source))
      ((appendIso α g.source).symm) (K := K) (d := d)
    have he : tensorHom (𝟙 (openObject γ : Open K d L)) e ≫
        tensorHom (𝟙 (openObject γ)) (appendHom α g.source) = 𝟙 _ := by
      rw [tensorHom_comp _ _ (id_mem _) (closedDegZero_appendHom _ _).1,
        show e ≫ appendHom α g.source = 𝟙 (openObject (α ++ g.source)) from
          (relabelHom_comp (X := openObject (α ++ g.source))
            (Y := tensorObj (openObject α) (openObject g.source))
            (Z := openObject (α ++ g.source)) _ _).trans
              ((congrArg _ (BoundaryIso.symm_trans_self _)).trans (relabelHom_refl _)),
        Category.id_comp, tensorHom_id, zero_mul, Int.negOnePow_zero, one_smul]
    rw [← Category.id_comp φ, ← Category.id_comp ψ, ← he, Category.assoc, Category.assoc, h]
  refine hcancel ?_
  rw [← Category.assoc, tensorHom_comp _ _ (id_mem _) (discHom_mem g α), appendHom_discHom,
    zero_mul, Int.negOnePow_zero, one_smul, Category.id_comp, ← Category.assoc, hs]
  simp only [Category.assoc]
  rw [← Category.assoc (appendHom (γ ++ α) g.source), appendHom_discHom, Category.assoc,
    ← Category.assoc (tensorHom (appendHom γ α) (𝟙 _)),
    tensorHom_comp _ _ (closedDegZero_appendHom γ α).1 (discCell_mem g), Category.comp_id,
    Category.id_comp, zero_mul, Int.negOnePow_zero, one_smul]
  rw [Iso.eq_inv_comp, ← Category.assoc,
    show tensorHom (𝟙 (openObject γ : Open K d L))
        (tensorHom (𝟙 (openObject α)) (discCell g) ≫ appendHom α g.target) =
      tensorHom (𝟙 (openObject γ)) (tensorHom (𝟙 (openObject α)) (discCell g)) ≫
        tensorHom (𝟙 (openObject γ)) (appendHom α g.target) by
      rw [tensorHom_comp _ _ (id_mem _) (closedDegZero_appendHom _ _).1, Category.comp_id,
        zero_mul, Int.negOnePow_zero, one_smul],
    Category.assoc, Category.assoc,
    ← Category.assoc (associator (openObject γ) (openObject α) (openObject g.source)).hom,
    ← associator_naturality, tensorHom_id, Category.assoc, ← appendHom_assoc,
    ← Category.assoc (tensorHom (𝟙 _) _),
    tensorHom_comp _ _ (id_mem _) (id_mem _), Category.comp_id, Category.id_comp, mul_zero,
    Int.negOnePow_zero, one_smul]

section Module

variable (M : LeftModule.{u, u, u, u} K (Open K d L))

/-- The action of a disc beside intervals. -/
def discMap (g : Disc L) (α : List (L × L)) :
    M.obj (openObject (α ++ g.source)) →ₗ[K] M.obj (openObject (α ++ g.target)) :=
  (g.weight : K) • M.act (discHom g α)

/-- The action of a disc is that of its morphism, with its sign. -/
theorem discMap_apply (g : Disc L) (α : List (L × L)) (x : M.obj (openObject (α ++ g.source))) :
    discMap M g α x = (g.weight : K) • M.act (discHom g α) x :=
  rfl

/-- The action of a disc shifts degrees by the degree of the disc. -/
theorem act_mem (g : Disc L) (α : List (L × L)) {p : ℤ} {x : M.obj (openObject (α ++ g.source))}
    (hx : x ∈ M.deg _ p) : discMap M g α x ∈ M.deg _ (p + g.deg d) :=
  Submodule.smul_mem _ _ (M.act_mem (discHom_mem g α) hx)

/-- The action of a disc commutes with permutations of the intervals beside it. -/
theorem act_perm (g : Disc L) {α β : List (L × L)} (σ : IntervalPerm α β)
    (x : M.obj (openObject (α ++ g.source))) :
    permMap M (σ.append (IntervalPerm.refl g.target)) (discMap M g α x) =
      discMap M g β (permMap M (σ.append (IntervalPerm.refl g.source)) x) := by
  rw [discMap_apply, discMap_apply, map_smul, ← M.act_comp, ← M.act_comp, permHom_discHom]

/-- The action of a disc commutes with the comparison maps. -/
theorem act_comparison (g : Disc L) (γ α : List (L × L)) {p : ℤ} {x : M.obj (openObject γ)}
    (y : M.obj (openObject (α ++ g.source))) (hx : x ∈ M.deg _ p) :
    compareMap M γ (α ++ g.target) (x ⊗ₜ discMap M g α y) =
      (p * g.deg d).negOnePow • permMap M (IntervalPerm.ofEq (List.append_assoc γ α g.target))
        (discMap M g (γ ++ α) (permMap M (IntervalPerm.ofEq (List.append_assoc γ α g.source).symm)
          (compareMap M γ (α ++ g.source) (x ⊗ₜ y)))) := by
  have h := M.μ_act (𝟙 (openObject γ)) y hx (discHom_mem g α)
  rw [M.act_id] at h
  simp only [discMap_apply, LinearMap.comp_apply, TensorProduct.tmul_smul, map_smul, h,
    LinearMap.map_smul_of_tower, ← M.act_comp, tensorHom_discHom, Category.assoc]
  exact smul_comm _ _ _

end Module

end ChainFactorization.TheoryCalabiYau
