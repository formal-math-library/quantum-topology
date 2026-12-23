import Canon.HigherCat.Duals
import Canon.HigherCat.InvertibleObj
import Canon.HigherCat.Adjoints.Sanity
import Canon.HigherCat.SegalSpace.Sanity

/-!
# Adjoints whose units are paths are inverses

In a 2-category all of whose 2-morphisms are invertible, a 1-morphism with an adjoint is
invertible: the unit and the counit identify the two composites with identities. Here this is
read in a bisimplicial space that is constant in its second direction, where the 2-morphisms
are the paths of the spaces of 1-morphisms: the 4-simplex of an adjoint pair has its edges from
`0` to `2` and from `1` to `3` in the path components of identity 1-morphisms.

For a functor `A` from Segal's category to spaces the bar construction has this form, so that
an object with a dual is invertible, with the dual as an inverse: a symmetric monoidal
`∞`-groupoid with duals has only invertible objects.

## Main statements

* `HigherCat.HasConstantRows`: the second direction of a bisimplicial space acts by
  isomorphisms.
* `HigherCat.AdmitsAdjoints.IsAdjointPair.exists_simplex`,
  `HigherCat.AdmitsAdjoints.IsAdjointPair.exists_triangles`: the path components of the edges
  of the 4-simplex of an adjoint pair, with constant rows.
* `HigherCat.AdmitsAdjoints.IsAdjointPair.isInvertible_left`,
  `HigherCat.AdmitsAdjoints.IsAdjointPair.isInvertible_right`: with constant rows and a Segal
  space of 1-morphisms, both members of an adjoint pair are invertible.
* `HigherCat.hasConstantRows_cells`: the bisimplicial space of the morphisms of the highest
  dimension has constant rows.
* `HigherCat.isInvertibleObj_of_hasDuals`: every object of a functor from Segal's category to
  spaces that has duals is invertible.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

section Rows

variable {X : SimplicialObject SSet.{u}}

/-- In a simplicial space whose degeneracy from level `0` to level `1` reaches every point of
level `1`, the source and the target of an arrow of the homotopy category lie in the same path
component of level `0`: the arrow is the class of a path. -/
theorem HoArrow.π₀_mk_src_eq_π₀_mk_tgt
    (hσ : ∀ a : (X _⦋1⦌) _⦋0⦌, ∃ z, (X.σ 0).app (op ⦋0⦌) z = a) (u : HoArrow X) :
    SSet.π₀.mk u.src = SSet.π₀.mk u.tgt := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨a, ⟨e₁⟩, ⟨e₂⟩⟩ := mapSpace.exists_edges _ f
  obtain ⟨z, rfl⟩ := hσ a
  rw [mapSpace.edgeSource_σ] at e₁
  rw [mapSpace.edgeTarget_σ] at e₂
  exact (SSet.π₀.sound e₁).symm.trans (SSet.π₀.sound e₂)

end Rows

section Simplex

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The face `d₁` of the triangle on the vertices `a ≤ b ≤ c` of a simplex is its edge from `a`
to `c`. -/
theorem δ_one_triangleOf {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf Y ω a b c) = edgeOf Y ω a c := by
  have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c)
      le_sup_left le_sup_left = SimplexCategory.mkOfLe a (a ⊔ c) le_sup_left := by
    ext i
    fin_cases i <;> simp [SimplexCategory.δ, SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe,
      sup_of_le_right hab, sup_of_le_right hbc, sup_of_le_right (hab.trans hbc)]
  unfold triangleOf edgeOf
  rw [← h]
  exact map_op_map_op _ _ ω

/-- The edge of a simplex from a vertex to itself is the degenerate edge on that vertex. -/
theorem edgeOf_self {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a : Fin (n + 1)) :
    edgeOf Y ω a a = ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op).app (op ⦋0⦌)).app (op ⦋0⦌) ω) := by
  have h : SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ a =
      SimplexCategory.mkOfLe a (a ⊔ a) le_sup_left := by
    ext i
    fin_cases i <;> simp [SimplexCategory.mkOfLe]
  unfold edgeOf
  rw [← h]
  exact (map_op_map_op _ _ ω).symm

end Simplex

section ConstantRows

variable (Y : SimplicialObject (SimplicialObject SSet.{u}))

/-- A bisimplicial space has constant rows when every operator of its second direction acts by
an isomorphism: the space `Y_{a,b}` does not depend on `b`, so that the 2-morphisms between two
1-morphisms are the paths between them in the space `Y_{1,0}`. -/
def HasConstantRows : Prop :=
  ∀ (a : SimplexCategoryᵒᵖ) ⦃b b' : SimplexCategoryᵒᵖ⦄ (g : b ⟶ b'), IsIso ((Y.obj a).map g)

variable {Y}

/-- In a bisimplicial space with constant rows, the source and the target of an arrow of the
homotopy category of a row lie in the same path component. -/
theorem HasConstantRows.π₀_mk_src_eq_π₀_mk_tgt (hc : HasConstantRows Y) (a : SimplexCategoryᵒᵖ)
    (u : HoArrow (Y.obj a)) : SSet.π₀.mk u.src = SSet.π₀.mk u.tgt := by
  refine HoArrow.π₀_mk_src_eq_π₀_mk_tgt (fun x => ?_) u
  have := hc a (SimplexCategory.σ (0 : Fin 1)).op
  exact ⟨(inv ((Y.obj a).map (SimplexCategory.σ (0 : Fin 1)).op)).app (op ⦋0⦌) x,
    congrArg (fun t => t.app (op ⦋0⦌) x)
      (IsIso.inv_hom_id ((Y.obj a).map (SimplexCategory.σ (0 : Fin 1)).op))⟩

/-- In a bisimplicial space with constant rows, the 4-simplex `ω` of an adjoint pair `l`, `r`
has, up to paths in the space of 1-morphisms, only the edges `l` and `r` and identities: its
edges from `1` to `2` and from `3` to `4` lie in the path component of `l`, its edges from `0`
to `1` and from `2` to `3` in that of `r`, and its edges from `1` to `3`, from `0` to `2` and
from `2` to `4`, the target of the unit and the sources of the counit and of its copy, lie in
path components of identity 1-morphisms. -/
theorem AdmitsAdjoints.IsAdjointPair.exists_simplex (hc : HasConstantRows Y)
    {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : AdmitsAdjoints.IsAdjointPair Y l r) :
    ∃ ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk l ∧
      SSet.π₀.mk (edgeOf Y ω 3 4) = SSet.π₀.mk l ∧
      SSet.π₀.mk (edgeOf Y ω 0 1) = SSet.π₀.mk r ∧
      SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk r ∧
      SSet.π₀.mk (edgeOf Y ω 1 3) = SSet.π₀.mk (edgeOf Y ω 1 1) ∧
      SSet.π₀.mk (edgeOf Y ω 0 2) = SSet.π₀.mk (edgeOf Y ω 2 2) ∧
      SSet.π₀.mk (edgeOf Y ω 2 4) = SSet.π₀.mk (edgeOf Y ω 2 2) := by
  obtain ⟨ω, hω, ⟨e, -, hes, het⟩, ⟨e', -, hes', het'⟩⟩ := h
  obtain ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, hTs, hTt, -, -, hηs, hηt, hεs, hεt, -⟩ := hω
  have hl : SSet.π₀.mk l = SSet.π₀.mk (edgeOf Y ω 1 2) := by
    rw [← hes, ← het]
    exact hc.π₀_mk_src_eq_π₀_mk_tgt _ e
  have hr : SSet.π₀.mk r = SSet.π₀.mk (edgeOf Y ω 2 3) := by
    rw [← hes', ← het']
    exact hc.π₀_mk_src_eq_π₀_mk_tgt _ e'
  have hη : SSet.π₀.mk (edgeOf Y ω 1 1) = SSet.π₀.mk (edgeOf Y ω 1 3) := by
    rw [← hηs, ← hηt]
    exact hc.π₀_mk_src_eq_π₀_mk_tgt _ η
  have hε : SSet.π₀.mk (edgeOf Y ω 0 2) = SSet.π₀.mk (edgeOf Y ω 2 2) := by
    rw [← hεs, ← hεt]
    exact hc.π₀_mk_src_eq_π₀_mk_tgt _ ε
  have hT₂ : SSet.π₀.mk (edgeOf Y ω 0 1) = SSet.π₀.mk (edgeOf Y ω 2 3) := by
    have h1 := hc.π₀_mk_src_eq_π₀_mk_tgt _ (T.map (Y.δ 2))
    rw [HoArrow.src_map, HoArrow.tgt_map, hTs, hTt, δ_two_triangleOf, δ_two_triangleOf] at h1
    exact h1
  have hT₀ : SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk (edgeOf Y ω 3 4) := by
    have h1 := hc.π₀_mk_src_eq_π₀_mk_tgt _ (T.map (Y.δ 0))
    rw [HoArrow.src_map, HoArrow.tgt_map, hTs, hTt, δ_zero_triangleOf ω (by decide) (by decide),
      δ_zero_triangleOf ω (by decide) (by decide)] at h1
    exact h1
  have hT₁ : SSet.π₀.mk (edgeOf Y ω 0 2) = SSet.π₀.mk (edgeOf Y ω 2 4) := by
    have h1 := hc.π₀_mk_src_eq_π₀_mk_tgt _ (T.map (Y.δ 1))
    rw [HoArrow.src_map, HoArrow.tgt_map, hTs, hTt, δ_one_triangleOf ω (by decide) (by decide),
      δ_one_triangleOf ω (by decide) (by decide)] at h1
    exact h1
  exact ⟨ω, hl.symm, hT₀.symm.trans hl.symm, hT₂.trans hr.symm, hr.symm, hη.symm, hε,
    hT₁.symm.trans hε⟩

/-- In a bisimplicial space with constant rows, an adjoint pair `l`, `r` consists of 1-morphisms
inverse to each other up to paths: there are a triangle `s` whose short edges lie in the path
components of `l` and of `r` and whose long edge lies in the path component of an identity
1-morphism, and a triangle `t` with the same property for `r` and `l`. The long edges are the
target of the unit and the source of the counit. -/
theorem AdmitsAdjoints.IsAdjointPair.exists_triangles (hc : HasConstantRows Y)
    {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : AdmitsAdjoints.IsAdjointPair Y l r) :
    ∃ (s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌) (v w : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌),
      SSet.π₀.mk (((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) s) = SSet.π₀.mk l ∧
      SSet.π₀.mk (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) s) = SSet.π₀.mk r ∧
      SSet.π₀.mk (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) s) =
        SSet.π₀.mk (((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) v) ∧
      SSet.π₀.mk (((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t) = SSet.π₀.mk r ∧
      SSet.π₀.mk (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) t) = SSet.π₀.mk l ∧
      SSet.π₀.mk (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t) =
        SSet.π₀.mk (((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) w) := by
  obtain ⟨ω, h₁₂, -, h₀₁, h₂₃, h₁₃, h₀₂, -⟩ := h.exists_simplex hc
  refine ⟨triangleOf Y ω 1 2 3, triangleOf Y ω 0 1 2,
    ((Y.map (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1).op).app (op ⦋0⦌)).app (op ⦋0⦌) ω,
    ((Y.map (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2).op).app (op ⦋0⦌)).app (op ⦋0⦌) ω,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [δ_two_triangleOf]
    exact h₁₂
  · rw [δ_zero_triangleOf ω (by decide) (by decide)]
    exact h₂₃
  · rw [δ_one_triangleOf ω (by decide) (by decide), ← edgeOf_self ω 1]
    exact h₁₃
  · rw [δ_two_triangleOf]
    exact h₀₁
  · rw [δ_zero_triangleOf ω (by decide) (by decide)]
    exact h₁₂
  · rw [δ_one_triangleOf ω (by decide) (by decide), ← edgeOf_self ω 2]
    exact h₀₂

/-- The edge between two vertices of a face of a simplex is the edge of the simplex between the
images of the two vertices. -/
theorem map_mkOfLe_map_op {n k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌)
    {a b : Fin (k + 1)} (hab : a ≤ b) :
    ((Y.map (SimplexCategory.mkOfLe a b hab).op).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω) =
      edgeOf Y ω (θ.toOrderHom a) (θ.toOrderHom b) := by
  have h : SimplexCategory.mkOfLe a b hab ≫ θ = SimplexCategory.mkOfLe (θ.toOrderHom a)
      (θ.toOrderHom a ⊔ θ.toOrderHom b) le_sup_left := by
    ext i
    fin_cases i
    · rfl
    · exact congrArg Fin.val (sup_of_le_right (θ.toOrderHom.monotone hab)).symm
  unfold edgeOf
  rw [← h]
  exact map_op_map_op _ _ ω

/-- In a bisimplicial space whose 1-morphisms form a simplicial space with Kan levels, an edge
of a simplex in the path component of its edge from a vertex to itself is invertible. -/
theorem isInvertible_of_π₀_mk_eq_edgeOf_self
    (hK : ∀ m : ℕ, SSet.KanComplex
      ((Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) _⦋m⦌))
    {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a : Fin (n + 1)) {e : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (he : SSet.π₀.mk e = SSet.π₀.mk (edgeOf Y ω a a)) :
    IsInvertible (Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) e := by
  refine (isInvertible_iff_of_π₀_mk_eq _ hK he).2 ?_
  rw [edgeOf_self ω a]
  exact isInvertible_σ_zero (Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) _

/-- In a bisimplicial space with constant rows whose 1-morphisms form a Segal space, a
1-morphism with a right adjoint is invertible: in the 4-simplex of the adjunction the edges
from `1` to `3` and from `2` to `4` are identities up to paths, and the edge from `1` to `2`
is then invertible, by two-out-of-six. -/
theorem AdmitsAdjoints.IsAdjointPair.isInvertible_left (hc : HasConstantRows Y)
    (hS : IsSegalSpace (Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)))
    {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : AdmitsAdjoints.IsAdjointPair Y l r) :
    IsInvertible (Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) l := by
  obtain ⟨ω, h₁₂, -, -, -, h₁₃, -, h₂₄⟩ := h.exists_simplex hc
  have e₀₂ := map_mkOfLe_map_op (SimplexCategory.δ (0 : Fin 5)) ω
    (show (0 : Fin 4) ≤ 2 by decide)
  have e₁₃ := map_mkOfLe_map_op (SimplexCategory.δ (0 : Fin 5)) ω
    (show (1 : Fin 4) ≤ 3 by decide)
  have e₀₁ := map_mkOfLe_map_op (SimplexCategory.δ (0 : Fin 5)) ω
    (show (0 : Fin 4) ≤ 1 by decide)
  have key := isInvertible_edge_zero_one _ hS
    (((Y.map (SimplexCategory.δ (0 : Fin 5)).op).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
    (isInvertible_of_π₀_mk_eq_edgeOf_self hS.1 ω 1 ((congrArg SSet.π₀.mk e₀₂).trans h₁₃))
    (isInvertible_of_π₀_mk_eq_edgeOf_self hS.1 ω 2 ((congrArg SSet.π₀.mk e₁₃).trans h₂₄))
  exact (isInvertible_iff_of_π₀_mk_eq _ hS.1 ((congrArg SSet.π₀.mk e₀₁).trans h₁₂)).1 key

/-- In a bisimplicial space with constant rows whose 1-morphisms form a Segal space, a
1-morphism with a left adjoint is invertible: in the 4-simplex of the adjunction the edges
from `0` to `2` and from `1` to `3` are identities up to paths, and the edge from `0` to `1`
is then invertible, by two-out-of-six. -/
theorem AdmitsAdjoints.IsAdjointPair.isInvertible_right (hc : HasConstantRows Y)
    (hS : IsSegalSpace (Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)))
    {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : AdmitsAdjoints.IsAdjointPair Y l r) :
    IsInvertible (Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) r := by
  obtain ⟨ω, -, -, h₀₁, -, h₁₃, h₀₂, -⟩ := h.exists_simplex hc
  have e₀₂ := map_mkOfLe_map_op (SimplexCategory.δ (4 : Fin 5)) ω
    (show (0 : Fin 4) ≤ 2 by decide)
  have e₁₃ := map_mkOfLe_map_op (SimplexCategory.δ (4 : Fin 5)) ω
    (show (1 : Fin 4) ≤ 3 by decide)
  have e₀₁ := map_mkOfLe_map_op (SimplexCategory.δ (4 : Fin 5)) ω
    (show (0 : Fin 4) ≤ 1 by decide)
  have key := isInvertible_edge_zero_one _ hS
    (((Y.map (SimplexCategory.δ (4 : Fin 5)).op).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
    (isInvertible_of_π₀_mk_eq_edgeOf_self hS.1 ω 2 ((congrArg SSet.π₀.mk e₀₂).trans h₀₂))
    (isInvertible_of_π₀_mk_eq_edgeOf_self hS.1 ω 1 ((congrArg SSet.π₀.mk e₁₃).trans h₁₃))
  exact (isInvertible_iff_of_π₀_mk_eq _ hS.1 ((congrArg SSet.π₀.mk e₀₁).trans h₀₁)).1 key

end ConstantRows

section Cells

variable {N : ℕ}

/-- For `j ≥ N` no entry of the multi-index `(1, …, 1, a, b, 0, …, 0)` is the second simplex
`b`: the index functor sends every map of the second direction to an isomorphism. -/
theorem isIso_cellIndexFunctor_map_snd {j : ℕ} (hj : N ≤ j) (a : SimplexCategory)
    {b b' : SimplexCategory} (g : b ⟶ b') :
    IsIso ((cellIndexFunctor j N).map ((𝟙 a, g) : (a, b) ⟶ (a, b'))) := by
  have key : ∀ F : SimplexCategory × SimplexCategory ⥤ SimplexCategory,
      ((∃ c, F = (Functor.const _).obj c) ∨ F = CategoryTheory.Prod.fst _ _) →
        IsIso (F.map ((𝟙 a, g) : (a, b) ⟶ (a, b'))) := by
    rintro F (⟨c, rfl⟩ | rfl)
    · exact inferInstanceAs (IsIso (𝟙 c))
    · exact inferInstanceAs (IsIso (𝟙 a))
  rw [isIso_pi_iff]
  intro i
  have hi : ¬ ((i : ℕ) = j) := by
    have := i.isLt
    omega
  refine key _ ?_
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨_, rfl⟩

/-- For `j ≥ N` the bisimplicial space of `j`-morphisms and `(j + 1)`-morphisms of an n-uple
simplicial space with `N` indices has constant rows: there is no index left for the
`(j + 1)`-morphisms, which are then the paths of the spaces of `j`-morphisms. -/
theorem hasConstantRows_cells {j : ℕ} (X : NUpleSimplicialSpace.{u} N) (hj : N ≤ j) :
    HasConstantRows (X.cells j) := by
  intro a b b' g
  have := isIso_cellIndexFunctor_map_snd hj a.unop g.unop
  exact inferInstanceAs (IsIso (X.map ((cellIndexFunctor j N).map
    ((𝟙 a.unop, g.unop) : (a.unop, b'.unop) ⟶ (a.unop, b.unop))).op))

end Cells

section Segal

open TensorCat

/-- Segal's functor sends the inner face of the 2-simplex to the morphism of `Γ` that a functor
out of `Γ` sends to the monoidal product. -/
theorem ofSimplex_map_δ_one_eq_foldMorphism :
    SegalGamma.ofSimplex.map (SimplexCategory.δ (1 : Fin 3)).op = foldMorphism := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> decide

/-- Segal's functor sends the face of the 2-simplex opposite to the vertex `2` to the Segal
morphism keeping the first element. -/
theorem ofSimplex_map_δ_two_eq_segalMorphism :
    SegalGamma.ofSimplex.map (SimplexCategory.δ (2 : Fin 3)).op = SegalGamma.segalMorphism 2 0 := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> decide

/-- Segal's functor sends the face of the 2-simplex opposite to the vertex `0` to the Segal
morphism keeping the second element. -/
theorem ofSimplex_map_δ_zero_eq_segalMorphism :
    SegalGamma.ofSimplex.map (SimplexCategory.δ (0 : Fin 3)).op = SegalGamma.segalMorphism 2 1 := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> decide

/-- Segal's functor sends the degeneracy of the 1-simplex to the morphism of `Γ` that a functor
out of `Γ` sends to the inclusion of the unit object. -/
theorem ofSimplex_map_σ_zero_eq_unitMorphism :
    SegalGamma.ofSimplex.map (SimplexCategory.σ (0 : Fin 1)).op = unitMorphism := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j
  decide

end Segal

section Spaces

open NUpleSimplicialSpace

/-- The comparison map between two levels of a functor from multi-indices of length `0`: all
these multi-indices are equal, and the map is induced by the only morphism between them. -/
def NUpleSimplicialSpace.levelMap (X : NUpleSimplicialSpace.{u} 0)
    (k k' : Fin 0 → SimplexCategory) : X.obj (op k) ⟶ X.obj (op k') :=
  X.map (Quiver.Hom.op fun j => j.elim0)

/-- A functor from multi-indices of length `0` sends every morphism to the comparison map. -/
theorem NUpleSimplicialSpace.map_eq_levelMap (X : NUpleSimplicialSpace.{u} 0)
    {k k' : (Fin 0 → SimplexCategory)ᵒᵖ} (ψ : k ⟶ k') :
    X.map ψ = X.levelMap k.unop k'.unop :=
  congrArg X.map (Quiver.Hom.unop_inj (funext fun j => j.elim0))

/-- The comparison map from a level to itself is the identity. -/
theorem NUpleSimplicialSpace.levelMap_self (X : NUpleSimplicialSpace.{u} 0)
    (k : Fin 0 → SimplexCategory) : X.levelMap k k = 𝟙 _ :=
  (X.map_eq_levelMap (𝟙 (op k))).symm.trans (X.map_id _)

/-- The comparison maps compose. -/
theorem NUpleSimplicialSpace.levelMap_comp (X : NUpleSimplicialSpace.{u} 0)
    (k k' k'' : Fin 0 → SimplexCategory) :
    X.levelMap k k' ≫ X.levelMap k' k'' = X.levelMap k k'' :=
  (X.map_comp _ _).symm.trans (X.map_eq_levelMap _)

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0)

/-- The multi-index, of length `0`, of the level `(m, 0)` of 1-morphisms and paths of the bar
construction of a functor from Segal's category to spaces. -/
abbrev barIndex (m : ℕ) : Fin 0 → SimplexCategory :=
  fun j => (cellIndexFunctor 1 1).obj (⦋m⦌, ⦋0⦌) j.succ

/-- The bar construction of a functor `A` from Segal's category to spaces is, in its level
`(m, 0)` of 1-morphisms and paths, the space `A⟨m⟩`, and an operator `θ` of its first direction
acts as the morphism of `Γ` that Segal's functor assigns to `θ`. -/
theorem cells_deloopingSpace_map_comp_levelMap {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)) (hf : SegalGamma.ofSimplex.map θ.op = f) :
    (((deloopingSpace A).cells 1).map θ.op).app (op ⦋0⦌) ≫
        (A.obj (m' : ℕ)).levelMap (barIndex m') (zeroIndex 0) =
      (A.obj (m : ℕ)).levelMap (barIndex m) (zeroIndex 0) ≫
        (A.map f).app (op (zeroIndex 0)) := by
  subst hf
  have h1 := (A.map (SegalGamma.ofSimplex.map θ.op)).naturality
    (Quiver.Hom.op (fun j => j.elim0) : op (barIndex m) ⟶ op (zeroIndex 0))
  exact (Category.assoc _ _ _).trans ((congrArg
    (fun t => (A.map (SegalGamma.ofSimplex.map θ.op)).app (op (barIndex m)) ≫ t)
    (((A.obj (m' : ℕ)).map_comp _ _).symm.trans (congrArg (A.obj (m' : ℕ)).map
      (Quiver.Hom.unop_inj (funext fun j => j.elim0))))).trans h1.symm)

/-- A point `s` of the level `(m, 0)` of the bar construction, read in `A⟨m⟩` and sent along
the morphism of `Γ` that Segal's functor assigns to an operator `θ`, is `θ` applied to `s`,
read in `A⟨m'⟩`. -/
theorem objMap_levelMap_cells_deloopingSpace {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)) (hf : SegalGamma.ofSimplex.map θ.op = f)
    (s : ((((deloopingSpace A).cells 1) _⦋m⦌) _⦋0⦌) _⦋0⦌) :
    objMap (A.map f) (((A.obj (m : ℕ)).levelMap (barIndex m) (zeroIndex 0)).app (op ⦋0⦌) s) =
      ((A.obj (m' : ℕ)).levelMap (barIndex m') (zeroIndex 0)).app (op ⦋0⦌)
        (((((deloopingSpace A).cells 1).map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) s) :=
  (congrArg (fun t => t.app (op ⦋0⦌) s) (cells_deloopingSpace_map_comp_levelMap A θ f hf)).symm

/-- An object of a functor `A` from Segal's category to spaces that has a right dual is
invertible, with the dual as an inverse: in the bar construction the unit of the adjunction is
a path from an identity 1-morphism to the composite of the object and its dual. No condition
on `A` is needed. -/
theorem isInvertibleObj_of_isAdjointPair
    {l r : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 1) l r) :
    IsInvertibleObj A (((A.obj (1 : ℕ)).levelMap (barIndex 1) (zeroIndex 0)).app (op ⦋0⦌) l) := by
  obtain ⟨s, -, v, -, h1, h2, h3, -⟩ :=
    h.exists_triangles (hasConstantRows_cells (deloopingSpace A) le_rfl)
  refine ⟨((A.obj (1 : ℕ)).levelMap (barIndex 1) (zeroIndex 0)).app (op ⦋0⦌) r,
    ((A.obj (2 : ℕ)).levelMap (barIndex 2) (zeroIndex 0)).app (op ⦋0⦌) s,
    ((A.obj (0 : ℕ)).levelMap (barIndex 0) (zeroIndex 0)).app (op ⦋0⦌) v, ?_, ?_, ?_⟩
  · rw [objMap_levelMap_cells_deloopingSpace A (SimplexCategory.δ (2 : Fin 3)) _
      ofSimplex_map_δ_two_eq_segalMorphism]
    exact congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).levelMap (barIndex 1) (zeroIndex 0))) h1
  · rw [objMap_levelMap_cells_deloopingSpace A (SimplexCategory.δ (0 : Fin 3)) _
      ofSimplex_map_δ_zero_eq_segalMorphism]
    exact congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).levelMap (barIndex 1) (zeroIndex 0))) h2
  · rw [objMap_levelMap_cells_deloopingSpace A (SimplexCategory.δ (1 : Fin 3)) _
      ofSimplex_map_δ_one_eq_foldMorphism,
      objMap_levelMap_cells_deloopingSpace A (SimplexCategory.σ (0 : Fin 1)) _
      ofSimplex_map_σ_zero_eq_unitMorphism]
    exact congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).levelMap (barIndex 1) (zeroIndex 0))) h3

/-- Every object of a functor from Segal's category to spaces that has duals is invertible: a
symmetric monoidal `∞`-groupoid with duals is a Picard `∞`-groupoid. -/
theorem isInvertibleObj_of_hasDuals (h : HasDuals A) (x : (A.obj (1 : ℕ)).Obj) :
    IsInvertibleObj A x := by
  obtain ⟨r, hr⟩ := (h.1 (((A.obj (1 : ℕ)).levelMap (zeroIndex 0) (barIndex 1)).app (op ⦋0⦌) x)).2
  have key := isInvertibleObj_of_isAdjointPair A hr
  have hx : ((A.obj (1 : ℕ)).levelMap (barIndex 1) (zeroIndex 0)).app (op ⦋0⦌)
      (((A.obj (1 : ℕ)).levelMap (zeroIndex 0) (barIndex 1)).app (op ⦋0⦌) x) = x :=
    congrArg (fun t => t.app (op ⦋0⦌) x) (((A.obj (1 : ℕ)).levelMap_comp _ _ _).trans
      ((A.obj (1 : ℕ)).levelMap_self _))
  rwa [hx] at key

end Spaces

end HigherCat
