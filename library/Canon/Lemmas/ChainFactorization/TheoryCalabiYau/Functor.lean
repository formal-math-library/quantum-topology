/-
The values of a module over the category of open surfaces at sequences of intervals.
-/
import Canon.ChainFactorization.CalabiYau.AssociatedCategory
import Canon.ChainFactorization.FieldTheory
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Basic

/-!
# The functor on sequences of intervals of an open theory

The values of a module over `O^d_Λ` at sequences of intervals, with permutations acting through
their strips and the comparison maps of the module followed by concatenation, form an h-split
symmetric monoidal functor on sequences of intervals when the module is h-split.

* `valueFamily`, `permMap`, `compareMap`, `intervalFunctor`.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct
open CellList (glueChain)

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}
  (M : LeftModule.{u, u, u, u} K (Open K d L)) {α α' β β' γ : List (L × L)}

/-- Strips of an identification followed by those of a permutation. -/
theorem relabelHom_permHom {X : Open K d L} (e : BoundaryIso X.obj.boundary (openBoundary α))
    (σ : IntervalPerm α β) :
    relabelHom (Y := openObject α) e ≫ permHom σ =
      relabelHom (Y := openObject β) (e.trans σ.boundaryIso) :=
  relabelHom_comp (Y := openObject α) (Z := openObject β) e σ.boundaryIso

/-- The identity permutation gives the identity. -/
theorem permHom_refl (α : List (L × L)) :
    permHom (IntervalPerm.refl α) = 𝟙 (openObject α : Open K d L) := by
  rw [permHom, show (IntervalPerm.refl α).boundaryIso = BoundaryIso.refl _ from
    boundaryIso_ext rfl fun _ => rfl]
  exact relabelHom_refl (openObject α)

/-- Composing permutations composes their strips. -/
theorem permHom_comp (σ : IntervalPerm α β) (τ : IntervalPerm β γ) :
    (permHom σ : (openObject α : Open K d L) ⟶ _) ≫ permHom τ = permHom (σ.trans τ) :=
  (relabelHom_permHom (X := openObject α) σ.boundaryIso τ).trans
    (congrArg _ (boundaryIso_ext rfl fun _ => rfl))

/-- `permHom_comp`, with a morphism after it. -/
theorem permHom_comp_assoc (σ : IntervalPerm α β) (τ : IntervalPerm β γ) {Z : Open K d L}
    (f : openObject γ ⟶ Z) : permHom σ ≫ permHom τ ≫ f = permHom (σ.trans τ) ≫ f := by
  rw [← Category.assoc, permHom_comp]

/-- The identification of a concatenation with the union. -/
def appendInv (α β : List (L × L)) :
    openObject (α ++ β) ⟶ tensorObj (openObject α : Open K d L) (openObject β) :=
  relabelHom (Y := tensorObj (openObject α) (openObject β)) (appendIso α β).symm

/-- Splitting a concatenation and concatenating again is the identity. -/
theorem appendInv_appendHom (α β : List (L × L)) :
    appendInv α β ≫ appendHom α β = 𝟙 (openObject (α ++ β) : Open K d L) :=
  (relabelHom_comp (X := openObject (α ++ β)) (Y := tensorObj (openObject α) (openObject β))
    (Z := openObject (α ++ β)) _ _).trans
      ((congrArg _ (BoundaryIso.symm_trans_self _)).trans (relabelHom_refl _))

/-- A permutation is closed of degree zero. -/
theorem closedDegZero_permHom (σ : IntervalPerm α β) :
    closedDegZero (Open K d L) (permHom σ) :=
  closedDegZero_relabelHom _

/-- Concatenation is closed of degree zero. -/
theorem closedDegZero_appendHom (α β : List (L × L)) :
    closedDegZero (Open K d L) (appendHom α β) :=
  closedDegZero_relabelHom _

/-- Concatenation commutes with permutations of the two sequences. -/
theorem tensorHom_permHom_appendHom (σ : IntervalPerm α α') (τ : IntervalPerm β β') :
    tensorHom (permHom σ : (openObject α : Open K d L) ⟶ _) (permHom τ) ≫ appendHom α' β' =
      appendHom α β ≫ permHom (σ.append τ) := by
  refine InducedCategory.hom_ext ?_
  show glueChain K d _ _ _ (CellList.unionChains K d _ _ _ _ (surfaceRelabel K d σ.boundaryIso)
      (surfaceRelabel K d τ.boundaryIso)) (surfaceRelabel K d (appendIso α' β')) =
    glueChain K d _ _ _ (surfaceRelabel K d (appendIso α β))
      (surfaceRelabel K d (σ.append τ).boundaryIso)
  rw [unionChains_surfaceRelabel, glueChain_surfaceRelabel, glueChain_surfaceRelabel]
  refine congrArg _ ?_
  refine boundaryIso_ext rfl fun o => ?_
  refine Eq.trans ?_ (IntervalPerm.pos_append σ τ _).symm
  exact BoundaryIso.union_intervals_val σ.boundaryIso τ.boundaryIso o

/-- Concatenation is associative. -/
theorem appendHom_assoc (α β γ : List (L × L)) :
    tensorHom (appendHom α β) (𝟙 (openObject γ : Open K d L)) ≫ appendHom (α ++ β) γ ≫
        permHom (IntervalPerm.ofEq (List.append_assoc α β γ)) =
      (associator (openObject α) (openObject β) (openObject γ)).hom ≫
        tensorHom (𝟙 (openObject α : Open K d L)) (appendHom β γ) ≫ appendHom α (β ++ γ) := by
  refine InducedCategory.hom_ext ?_
  show glueChain K d _ _ _ (CellList.unionChains K d _ _ _ _ (surfaceRelabel K d (appendIso α β))
      (surfaceRelabel K d (BoundaryIso.refl (openBoundary γ))))
      (glueChain K d _ _ _ (surfaceRelabel K d (appendIso (α ++ β) γ))
        (surfaceRelabel K d (IntervalPerm.ofEq (List.append_assoc α β γ)).boundaryIso)) =
    glueChain K d _ _ _ (surfaceRelabel K d
        (BoundaryIso.assoc (openBoundary α) (openBoundary β) (openBoundary γ)))
      (glueChain K d _ _ _ (CellList.unionChains K d _ _ _ _
          (surfaceRelabel K d (BoundaryIso.refl (openBoundary α)))
          (surfaceRelabel K d (appendIso β γ))) (surfaceRelabel K d (appendIso α (β ++ γ))))
  rw [unionChains_surfaceRelabel, unionChains_surfaceRelabel, glueChain_surfaceRelabel,
    glueChain_surfaceRelabel, glueChain_surfaceRelabel, glueChain_surfaceRelabel]
  refine congrArg _ (boundaryIso_ext rfl fun o => ?_)
  refine (BoundaryIso.union_intervals_val (appendIso α β) (BoundaryIso.refl _) o).trans
    (Eq.trans ?_ (BoundaryIso.union_intervals_val (BoundaryIso.refl (openBoundary α))
      (appendIso β γ)
      ((BoundaryIso.assoc (openBoundary α) (openBoundary β) (openBoundary γ)).intervals o)).symm)
  have h : (openBoundary (α ++ β)).numOpen = (openBoundary α).numOpen + (openBoundary β).numOpen :=
    List.length_append
  have ho : o.val < ((openBoundary α).numOpen + (openBoundary β).numOpen) +
    (openBoundary γ).numOpen := o.isLt
  show (if o.val < (openBoundary α).numOpen + (openBoundary β).numOpen then o.val
      else (openBoundary (α ++ β)).numOpen +
        (o.val - ((openBoundary α).numOpen + (openBoundary β).numOpen))) =
    if o.val < (openBoundary α).numOpen then o.val
      else (openBoundary α).numOpen + (o.val - (openBoundary α).numOpen)
  split_ifs <;> omega

/-- Exchanging two sequences after concatenation is concatenation after exchanging. -/
theorem appendHom_swap (α β : List (L × L)) :
    (appendHom α β : tensorObj (openObject α : Open K d L) (openObject β) ⟶ _) ≫
        permHom (IntervalPerm.swap α β) =
      (braiding (openObject α) (openObject β)).hom ≫ appendHom β α := by
  refine InducedCategory.hom_ext ?_
  show glueChain K d _ _ _ (surfaceRelabel K d (appendIso α β))
      (surfaceRelabel K d (IntervalPerm.swap α β).boundaryIso) =
    glueChain K d _ _ _ (surfaceRelabel K d (BoundaryIso.swap (openBoundary α) (openBoundary β)))
      (surfaceRelabel K d (appendIso β α))
  rw [glueChain_surfaceRelabel, glueChain_surfaceRelabel]
  refine congrArg _ (boundaryIso_ext rfl fun o => ?_)
  refine (IntervalPerm.pos_swap α β _).trans ?_
  exact (BoundaryIso.swap_intervals_val (α := openBoundary α) (β := openBoundary β) o).symm

/-- The comparison map of a module is natural in morphisms the second of which has degree zero. -/
theorem μ_act_zero {a b a' b' : Open K d L} (φ : a ⟶ b) {ψ : a' ⟶ b'} (hψ : ψ ∈ homDeg a' b' 0)
    (x : M.obj a) (y : M.obj a') :
    M.μ b b' (M.act φ x ⊗ₜ M.act ψ y) = M.act (tensorHom φ ψ) (M.μ a a' (x ⊗ₜ y)) := by
  let := M.decomposition a
  refine DirectSum.Decomposition.inductionOn (M.deg a) ?_ (@fun p m => ?_) (fun u v hu hv => ?_) x
  · simp
  · rw [M.μ_act φ y m.2 hψ, mul_zero, Int.negOnePow_zero, one_smul]
  · simp only [map_add, TensorProduct.add_tmul, hu, hv]

/-- A closed morphism of degree zero acts by a chain map. -/
theorem d_act_closed {a b : Open K d L} {φ : a ⟶ b} (hφ : closedDegZero (Open K d L) φ)
    (x : M.obj a) : M.d b (M.act φ x) = M.act φ (M.d a x) := by
  rw [M.d_act x hφ.1, hφ.2, map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero, one_smul]

/-- A morphism of degree zero preserves degrees. -/
theorem act_mem_closed {a b : Open K d L} {φ : a ⟶ b} (hφ : closedDegZero (Open K d L) φ) {p : ℤ}
    {x : M.obj a} (hx : x ∈ M.deg a p) : M.act φ x ∈ M.deg b p := by
  simpa using M.act_mem hφ.1 hx

/-- An identification acts bijectively. -/
theorem bijective_act_relabelHom {X Y : Open K d L}
    (e : BoundaryIso X.obj.boundary Y.obj.boundary) :
    Function.Bijective (M.act (relabelHom e)) :=
  Function.bijective_iff_has_inverse.2
    ⟨M.act (relabelHom e.symm), fun x => by
      rw [← M.act_comp, relabelHom_comp, BoundaryIso.self_trans_symm, relabelHom_refl, M.act_id],
    fun x => by
      rw [← M.act_comp, relabelHom_comp, BoundaryIso.symm_trans_self, relabelHom_refl, M.act_id]⟩

/-- The complexes at sequences of intervals. -/
@[reducible]
def valueFamily : ComplexFamily.{u, u} K (List (L × L)) where
  obj α := M.obj (openObject α)
  deg α := M.deg (openObject α)
  decomposition α := M.decomposition (openObject α)
  d α := M.d (openObject α)
  d_mem h := M.d_mem h
  d_d := M.d_d

/-- The action of a permutation of intervals. -/
abbrev permMap (σ : IntervalPerm α β) : M.obj (openObject α) →ₗ[K] M.obj (openObject β) :=
  M.act (permHom σ)

variable (α β) in
/-- The comparison map followed by concatenation. -/
abbrev compareMap : M.obj (openObject α) ⊗[K] M.obj (openObject β) →ₗ[K]
    M.obj (openObject (α ++ β)) :=
  M.act (appendHom α β) ∘ₗ M.μ (openObject α) (openObject β)

/-- The comparison maps of an h-split module are isomorphisms on homology. -/
theorem isHomologyIso_compareMap (hM : IsHSplit M) :
    IsHomologyIso (tensorD (valueFamily M) (valueFamily M) α β) ((valueFamily M).d (α ++ β))
      (compareMap M α β) := by
  exact (hM (openObject α) (openObject β)).comp (IsHomologyIso.of_bijective
    (LinearMap.ext fun x => (d_act_closed M (closedDegZero_appendHom α β) x).symm)
    (bijective_act_relabelHom M _))

/-- **The functor on sequences of intervals of an h-split module.** -/
@[reducible]
def intervalFunctor (hM : IsHSplit M) : IntervalFunctor.{u, u, u} K L where
  toComplexFamily := valueFamily M
  perm σ := permMap M σ
  comparison α β := compareMap M α β
  perm_mem σ _ _ hx := act_mem_closed M (closedDegZero_permHom σ) hx
  d_perm σ x := d_act_closed M (closedDegZero_permHom σ) x
  perm_refl α x := by
    show M.act (permHom (IntervalPerm.refl α)) x = x
    rw [permHom_refl]
    exact M.act_id x
  perm_trans σ τ x := by
    show M.act (permHom (σ.trans τ)) x = _
    rw [← permHom_comp, M.act_comp]
  comparison_mem hx hy := act_mem_closed M (closedDegZero_appendHom _ _) (M.μ_mem hx hy)
  d_comparison {α β p x} y hx := by
    show M.d _ (M.act (appendHom α β) (M.μ _ _ (x ⊗ₜ y))) = _
    rw [d_act_closed M (closedDegZero_appendHom α β), M.d_μ y hx, map_add,
      LinearMap.map_smul_of_tower]
    rfl
  comparison_perm {α α' β β'} σ τ x y := by
    show M.act (appendHom α' β') (M.μ _ _ (M.act (permHom σ) x ⊗ₜ M.act (permHom τ) y)) =
      M.act (permHom (σ.append τ)) (M.act (appendHom α β) (M.μ _ _ (x ⊗ₜ y)))
    rw [μ_act_zero M _ (closedDegZero_permHom τ).1, ← M.act_comp, ← M.act_comp,
      tensorHom_permHom_appendHom]
  comparison_assoc α β γ x y z := by
    show M.act (permHom (IntervalPerm.ofEq (List.append_assoc α β γ))) (M.act (appendHom (α ++ β) γ)
        (M.μ _ _ (M.act (appendHom α β) (M.μ _ _ (x ⊗ₜ y)) ⊗ₜ z))) =
      M.act (appendHom α (β ++ γ)) (M.μ _ _ (x ⊗ₜ M.act (appendHom β γ) (M.μ _ _ (y ⊗ₜ z))))
    conv_lhs => arg 2; arg 2; arg 2; arg 3; rw [← M.act_id z]
    conv_rhs => arg 2; arg 2; arg 2; rw [← M.act_id x]
    rw [μ_act_zero M _ (id_mem (openObject γ)), μ_act_zero M _ (closedDegZero_appendHom β γ).1,
      ← M.μ_assoc x y z]
    simp only [← M.act_comp, Category.assoc]
    rw [appendHom_assoc]
  comparison_symm {α β p q x y} hx hy := by
    show M.act (permHom (IntervalPerm.swap α β)) (M.act (appendHom α β) (M.μ _ _ (x ⊗ₜ y))) =
      (p * q).negOnePow • M.act (appendHom β α) (M.μ _ _ (y ⊗ₜ x))
    rw [← M.act_comp, appendHom_swap, M.act_comp, M.μ_braiding hx hy, LinearMap.map_smul_of_tower]
  isHomologyIso_comparison α β := isHomologyIso_compareMap M hM

end ChainFactorization.TheoryCalabiYau
