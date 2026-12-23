/-
The category of defect surfaces with Lagrangian subspaces and weighted defect bordisms.
-/
import Canon.Lemmas.Bordism.ExtendedGluingAssociative
import Canon.Lemmas.DefectTQFT.RTDefect.Weighted.Lagrangian
import Canon.Lemmas.FurtherTheory.RTDefect.Category.Composites
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.SplitWeight

/-!
# The extended category of defect bordisms

An object is a pair `(Σ, λ)` of a defect surface and a Lagrangian subspace, a morphism a pair
`(M, n)` of a class of defect bordisms and a weight, here counted modulo a number, and composition
corrects the sum of the weights by a Maslov index.

## Main definitions

* `DefectTQFT.RTDefect.WeightedBordism S T N`: the pairs `(M, n)`.
* `DefectTQFT.RTDefect.DefectCobordism.toWeighted M N`: the pair of a defect cobordism.
* `DefectTQFT.RTDefect.ExtendedBord D N`: the category.
-/

open CategoryTheory LinearMap.BilinForm FieldTheoryResults.RTDefect

noncomputable section

universe u

namespace DefectTQFT.RTDefect

variable {D : DefectData.{u} 3} {S T U V : DefectSurface D} {N : ℕ}

/-- A weighted defect bordism `(M, n)`: a class of decorated bordisms between two defect surfaces
and a weight modulo `N`.

See more: cmrss-reshetikhin-turaev-tqfts p.12
See more: cmrss-reshetikhin-turaev-tqfts p.16
Convention: the class is that of a triangulated smooth bordism; weights are integers for `N = 0`. -/
@[ext]
structure WeightedBordism (S T : DefectSurface D) (N : ℕ) where
  /-- The class `M` of decorated bordisms. -/
  bordism : S.shape ⟶ T.shape
  /-- The weight `n`. -/
  weight : ZMod N
  /-- Some manifold realises the class. -/
  exists_toHom_eq : ∃ M : DefectCobordism S T, M.shape.toHom = bordism

/-- The weighted defect bordism of a defect cobordism. -/
def DefectCobordism.toWeighted (M : DefectCobordism S T) (N : ℕ) : WeightedBordism S T N :=
  ⟨M.shape.toHom, M.weight, M, rfl⟩

/-- The pairs of two defect cobordisms agree exactly when these are equivalent. -/
theorem DefectCobordism.toWeighted_eq_iff {M M' : DefectCobordism S T} :
    M.toWeighted N = M'.toWeighted N ↔ M.IsEquivalent M' N := by
  rw [WeightedBordism.ext_iff]
  exact and_congr FurtherTheory.represents_iff.symm Iff.rfl

namespace WeightedBordism

/-- Every pair is that of a defect cobordism. -/
theorem exists_toWeighted_eq (f : WeightedBordism S T N) :
    ∃ M : DefectCobordism S T, M.toWeighted N = f := by
  obtain ⟨φ, n, M, rfl⟩ := f
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective n
  exact ⟨FurtherTheory.withEnds M S.lagrangian S.isLagrangian T.lagrangian T.isLagrangian n, rfl⟩

/-- The Lagrangian subspace `M_*(λ)`, carried through the bordism to its outgoing end. -/
def push (f : WeightedBordism S T N) :
    Submodule ℝ (AlgebraicTopology.singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
  f.exists_toHom_eq.choose.toBordismB.pushLagrangian S.lagrangian

/-- The Lagrangian subspace `M^*(λ')`, carried back through the bordism to its incoming end. -/
def pull (f : WeightedBordism S T N) :
    Submodule ℝ (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
  f.exists_toHom_eq.choose.toBordismB.pullLagrangian T.lagrangian

theorem push_toWeighted (M : DefectCobordism S T) :
    (M.toWeighted N).push = M.toBordismB.pushLagrangian S.lagrangian :=
  pushLagrangian_eq_of_toHom_eq (M.toWeighted N).exists_toHom_eq.choose_spec _

theorem pull_toWeighted (M : DefectCobordism S T) :
    (M.toWeighted N).pull = M.toBordismB.pullLagrangian T.lagrangian :=
  pullLagrangian_eq_of_toHom_eq (M.toWeighted N).exists_toHom_eq.choose_spec _

/-- The composite of `(M, n)` and `(M', n')`: the pair of `M' ∘ M` and the weight
`n + n' - μ(M_*(λ), λ', M'^*(λ''))`. -/
def comp (f : WeightedBordism S T N) (g : WeightedBordism T U N) : WeightedBordism S U N where
  bordism := f.bordism ≫ g.bordism
  weight := f.weight + g.weight -
    ((surfaceIntersectionForm T.surface).maslovIndexB f.push T.lagrangian g.pull : ℤ)
  exists_toHom_eq := by
    obtain ⟨M, rfl⟩ := f.exists_toWeighted_eq
    obtain ⟨M', rfl⟩ := g.exists_toWeighted_eq
    obtain ⟨X, hX⟩ := FurtherTheory.RTDefect.exists_isGluing M M'
    exact ⟨X, FurtherTheory.represents_iff.1 hX.2⟩

/-- The pair of a composite is the composite of the pairs. -/
theorem comp_toWeighted {M : DefectCobordism S T} {M' : DefectCobordism T U}
    {X : DefectCobordism S U} (h : DefectCobordism.IsGluing M M' X) :
    (M.toWeighted N).comp (M'.toWeighted N) = X.toWeighted N := by
  obtain ⟨⟨j₁, j₂, -, β, hβ, hw⟩, hs⟩ := h
  refine WeightedBordism.ext (FurtherTheory.represents_iff.1 hs).symm ?_
  show (M.weight : ZMod N) + M'.weight - _ = X.weight
  rw [hw, push_toWeighted, pull_toWeighted,
    hβ.eq (k := 1) (isCupPairing_surfaceIntersectionForm T.surface)]
  push_cast
  rfl

/-- The identity `(Σ × [0, 1], 0)`. -/
def id (S : DefectSurface D) (N : ℕ) : WeightedBordism S S N where
  bordism := 𝟙 S.shape
  weight := 0
  exists_toHom_eq := by
    obtain ⟨I, -, hI⟩ := FurtherTheory.exists_cylinder S 0
    exact ⟨I, (congrArg DefectBordism.toHom hI).trans (DefectBordism.toHom_cylinder _)⟩

/-- The identity is the pair of a cylinder. -/
theorem exists_toWeighted_eq_id (S : DefectSurface D) (N : ℕ) :
    ∃ I : DefectCobordism S S, I.toBordismB = BordismB.cylinder S.surface ∧
      I.toWeighted N = id S N := by
  obtain ⟨I, hIe, hI⟩ := FurtherTheory.exists_cylinder S 0
  refine ⟨I, congrArg BordismB.ExtendedBordismB.toBordismB hIe, WeightedBordism.ext
    ((congrArg DefectBordism.toHom hI).trans (DefectBordism.toHom_cylinder _)) ?_⟩
  show (I.weight : ZMod N) = 0
  rw [show I.weight = 0 from congrArg BordismB.ExtendedBordismB.weight hIe, Int.cast_zero]

theorem push_id (S : DefectSurface D) : (id S N).push = S.lagrangian := by
  obtain ⟨I, hIe, hI⟩ := exists_toWeighted_eq_id S N
  rw [← hI, push_toWeighted, hIe]
  exact BordismB.map_comap_map_inEnd_cylinder _ _

theorem pull_id (S : DefectSurface D) : (id S N).pull = S.lagrangian := by
  obtain ⟨I, hIe, hI⟩ := exists_toWeighted_eq_id S N
  rw [← hI, pull_toWeighted, hIe]
  exact BordismB.map_comap_map_outEnd_cylinder _ _

/-- Weights add when the first bordism carries one Lagrangian subspace onto the other. -/
theorem comp_weight_of_push {f : WeightedBordism S T N} (g : WeightedBordism T U N)
    (h : f.push = T.lagrangian) : (f.comp g).weight = f.weight + g.weight := by
  have hT := isLagrangianB_surfaceIntersectionForm T.isLagrangian
  rw [comp, h, maslovIndexB_eq_zero_of_forall_mem _ hT.1 fun x hx _ _ _ => hx, Int.cast_zero,
    sub_zero]

/-- Weights add when the second bordism carries one Lagrangian subspace back onto the other. -/
theorem comp_weight_of_pull (f : WeightedBordism S T N) {g : WeightedBordism T U N}
    (h : g.pull = T.lagrangian) : (f.comp g).weight = f.weight + g.weight := by
  have hT := isLagrangianB_surfaceIntersectionForm T.isLagrangian
  rw [comp, h, maslovIndexB_eq_zero_of_forall_mem _ hT.1 fun x _ y hy hxy => by
    simpa using T.lagrangian.sub_mem hxy hy, Int.cast_zero, sub_zero]

theorem id_comp (f : WeightedBordism S T N) : (id S N).comp f = f :=
  WeightedBordism.ext (Category.id_comp _)
    ((comp_weight_of_push f (push_id S)).trans (zero_add _))

theorem comp_id (f : WeightedBordism S T N) : f.comp (id T N) = f :=
  WeightedBordism.ext (Category.comp_id _)
    ((comp_weight_of_pull f (pull_id T)).trans (add_zero _))

theorem assoc (f : WeightedBordism S T N) (g : WeightedBordism T U N)
    (h : WeightedBordism U V N) : (f.comp g).comp h = f.comp (g.comp h) := by
  obtain ⟨M₁, rfl⟩ := f.exists_toWeighted_eq
  obtain ⟨M₂, rfl⟩ := g.exists_toWeighted_eq
  obtain ⟨M₃, rfl⟩ := h.exists_toWeighted_eq
  obtain ⟨X, hX⟩ := FurtherTheory.RTDefect.exists_isGluing M₁ M₂
  obtain ⟨Y, hY⟩ := FurtherTheory.RTDefect.exists_isGluing M₂ M₃
  obtain ⟨Z, hZ⟩ := FurtherTheory.RTDefect.exists_isGluing X M₃
  rw [comp_toWeighted hX, comp_toWeighted hY, comp_toWeighted hZ]
  obtain ⟨⟨i₁, i₂, hi⟩, hs⟩ := hX
  obtain ⟨⟨l₂, l₃, hl⟩, ht⟩ := hY
  obtain ⟨⟨k₁, k₃, hk⟩, hu⟩ := hZ
  have hs : X.shape.toHom = M₁.shape.toHom ≫ M₂.shape.toHom := FurtherTheory.represents_iff.1 hs
  have ht : Y.shape.toHom = M₂.shape.toHom ≫ M₃.shape.toHom := FurtherTheory.represents_iff.1 ht
  have hu : Z.shape.toHom = X.shape.toHom ≫ M₃.shape.toHom := FurtherTheory.represents_iff.1 hu
  refine (comp_toWeighted ⟨⟨_, _, hi.assoc hl hk⟩, FurtherTheory.represents_iff.2 ?_⟩).symm
  show Z.shape.toHom = M₁.shape.toHom ≫ Y.shape.toHom
  rw [hu, hs, ht, Category.assoc]

end WeightedBordism

/-- An object `(Σ, λ)` of the extended category of defect bordisms, whose weights count modulo `N`:
a defect surface with its Lagrangian subspace. -/
structure ExtendedBord (D : DefectData.{u} 3) (N : ℕ) where
  /-- The defect surface with its Lagrangian subspace. -/
  surface : DefectSurface D

/-- The extended category of defect bordisms: objects are the pairs `(Σ, λ)` of a defect surface and
a Lagrangian subspace, morphisms the pairs `(M, n)` of a class of defect bordisms and a weight
modulo `N`, the composite of `(M, n)` and `(M', n')` is
`(M' ∘ M, n + n' - μ(M_*(λ), λ', M'^*(λ'')))` and the identity `(Σ × [0, 1], 0)`.

See more: cmrss-reshetikhin-turaev-tqfts p.12
See more: cmrss-reshetikhin-turaev-tqfts p.16
Convention: weights are integers for `N = 0`. -/
instance ExtendedBord.category : Category (ExtendedBord D N) where
  Hom S T := WeightedBordism S.surface T.surface N
  id S := WeightedBordism.id S.surface N
  comp := WeightedBordism.comp
  id_comp := WeightedBordism.id_comp
  comp_id := WeightedBordism.comp_id
  assoc := WeightedBordism.assoc

end DefectTQFT.RTDefect

end
