/-
Bordisms of closed manifolds as bordisms with corners between bordisms of empty manifolds.
-/
import Canon.Bordism.Category
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Lemmas.Manifold.HalfSpaceStructure
import Canon.Lemmas.Manifold.ProdHalfSpace

/-!
# The endomorphisms of the empty manifold

A bordism of empty manifolds is a closed manifold.  A bordism with corners between two of these has
no sides and no corners, and so it is a bordism of closed manifolds, with the same collars and the
same orientation; equivalence and vertical gluing are equivalence and gluing.  So the endomorphisms
of the empty object of the oriented bordism bicategory and the 2-morphisms between them are the
bordism category one dimension up.

## Main definitions

* `Oriented.EndEmpty.IsCopy W V e e'`: the bordism with corners `V` is the bordism `W`.
* `Oriented.EndEmpty.closedEnd A M`: the closed manifold `M` as a bordism from the empty manifold
  `A` to itself.
* `Oriented.EndEmpty.closedBordism A W`: the bordism `W` of closed manifolds as a bordism with
  corners.

## Main results

* `Oriented.EndEmpty.exists_twoBordism`, `Oriented.EndEmpty.exists_bordism`: every bordism of closed
  manifolds has such a copy, and every bordism with corners between them is one.
* `Oriented.EndEmpty.IsCopy.equiv_iff`, `Oriented.EndEmpty.IsCopy.exists_isVerticalGluing`: copies
  are equivalent, and are glued, as the bordisms are.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Oriented.EndEmpty

open BordismB Manifold

/-! ### The half-space in the model with corners -/

/-- The half-space of dimension `m + 2` as an open part of the model `[0, ∞) × ([0, ∞) × ℝ^m)` of
the manifolds with corners: the exponential of the second coordinate avoids the second wall. -/
def cornerFree (m : ℕ) : OpenPartialHomeomorph (EuclideanHalfSpace (m + 1 + 1))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) :=
  (halfSpaceProdHomeomorph (m + 1)).symm.toOpenPartialHomeomorph ≫ₕ
    (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod (EuclideanHalfSpace.expChart (m + 1))

/-- The chart of the corner model is defined on the whole half-space. -/
theorem mem_source_cornerFree (m : ℕ) (x : EuclideanHalfSpace (m + 1 + 1)) :
    x ∈ (cornerFree m).source :=
  ⟨mem_univ _, mem_univ _, mem_univ _⟩

/-- The half-space lies smoothly in the model with corners. -/
theorem contMDiffOn_cornerFree (m : ℕ) (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ (m + 1 + 1)) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) k (cornerFree m)
      (cornerFree m).source := by
  let u : EuclideanHalfSpace (m + 1 + 1) → EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin (m + 1)) :=
    (halfSpaceProdHomeomorph (m + 1)).symm
  have h : ContMDiffOn (𝓡∂ (m + 1 + 1)) ((𝓡∂ 1).prod (𝓡 (m + 1))) k u (cornerFree m).source := by
    rw [chartedSpaceSelf_prod]
    exact contMDiffOn_halfSpaceProdHomeomorph_symm (m + 1) k _
  have h' := (contMDiff_fst.comp_contMDiffOn h).prodMk
    ((contMDiffOn_expChart (m + 1) k).comp (contMDiff_snd.comp_contMDiffOn h) fun _ _ => mem_univ _)
  rw [chartedSpaceSelf_prod] at h'
  exact h'

/-- So does the part of the model with corners in the half-space. -/
theorem contMDiffOn_cornerFree_symm (m : ℕ) (k : WithTop ℕ∞) :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1 + 1)) k (cornerFree m).symm
      (cornerFree m).target := by
  let s : Set (EuclideanHalfSpace 1 × EuclideanHalfSpace (m + 1)) := (cornerFree m).target
  have h := (contMDiffOn_fst (I := 𝓡∂ 1) (J := 𝓡∂ (m + 1)) (s := s)).prodMk
    ((contMDiffOn_expChart_symm (m + 1) k).comp contMDiffOn_snd fun p hp => hp.1.2)
  rw [chartedSpaceSelf_prod, chartedSpaceSelf_prod] at h
  exact (contMDiffOn_halfSpaceProdHomeomorph (m + 1) k univ).comp h fun _ _ => mem_univ _

/-! ### Orientation-preserving local diffeomorphisms -/

section Comp

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {X₁ : Type*} [TopologicalSpace X₁] [ChartedSpace H₁ X₁]
  [IsManifold I₁ 1 X₁] {o₁ : Manifold.Orientation I₁ X₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {X₂ : Type*} [TopologicalSpace X₂] [ChartedSpace H₂ X₂]
  [IsManifold I₂ 1 X₂] {o₂ : Manifold.Orientation I₂ X₂}
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {H₃ : Type*} [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} {X₃ : Type*} [TopologicalSpace X₃] [ChartedSpace H₃ X₃]
  [IsManifold I₃ 1 X₃] {o₃ : Manifold.Orientation I₃ X₃}
  {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] {H₄ : Type*} [TopologicalSpace H₄]
  {I₄ : ModelWithCorners ℝ E₄ H₄} {X₄ : Type*} [TopologicalSpace X₄] [ChartedSpace H₄ X₄]
  [IsManifold I₄ 1 X₄] {o₄ : Manifold.Orientation I₄ X₄}

/-- An orientation-preserving local diffeomorphism stays one between orientation-preserving
diffeomorphisms of its source and of its target. -/
theorem preservesAt_comp {a : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂} {c : X₂ → X₃} {ψ : X₃ ≃ₘ^∞⟮I₃, I₄⟯ X₄}
    (ha : o₁.Preserves o₂ a) (hψ : o₃.Preserves o₄ ψ) {x : X₁}
    (hc : IsLocalDiffeomorphAt I₂ I₃ ∞ c (a x) ∧ o₂.PreservesAt o₃ c (a x)) :
    IsLocalDiffeomorphAt I₁ I₄ ∞ (ψ ∘ c ∘ a) x ∧ o₁.PreservesAt o₄ (ψ ∘ c ∘ a) x := by
  have hd := hc.1.mdifferentiableAt (by simp)
  exact ⟨((a.isLocalDiffeomorph x).comp _ _ hc.1).comp _ _ (ψ.isLocalDiffeomorph _),
    (hψ _).comp (hc.2.comp (ha x) hd (a.mdifferentiable (by simp) x))
      (ψ.mdifferentiable (by simp) _) (hd.comp x (a.mdifferentiable (by simp) x))⟩

end Comp

/-! ### Bordisms of closed manifolds as bordisms with corners -/

variable {m : ℕ} {M N P : ClosedOrientedManifold (m + 1)} {A B : ClosedOrientedManifold m}
  {f g h : BordismB A B}

/-- The diffeomorphism of half-cylinders over a diffeomorphism of closed manifolds. -/
def halfCylinder (e : M.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ f.carrier) :
    (EuclideanHalfSpace 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯
      (EuclideanHalfSpace 1 × f.carrier) :=
  prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) _ ∞) e

/-- The diffeomorphism of half-cylinders preserves the orientation when the diffeomorphism under it
does. -/
theorem preserves_halfCylinder {e : M.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ f.carrier}
    (he : M.orientation.Preserves f.orientation e) :
    (BordismB.halfLine.prod M.orientation).Preserves (BordismB.halfLine.prod f.orientation)
      (halfCylinder e) :=
  Manifold.Orientation.Preserves.prodMap (fun t => BordismB.halfLine.preservesAt_id t) he
    mdifferentiable_id (e.mdifferentiable (by simp))

/-- It carries the face at the time `0` onto the face at the time `0`. -/
theorem image_halfCylinder (e : M.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ f.carrier) :
    halfCylinder e '' {p | p.1.1 0 = 0} = {p | p.1.1 0 = 0} := by
  ext p
  exact ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun hp => ⟨(halfCylinder e).symm p, hp,
    (halfCylinder e).apply_symm_apply p⟩⟩

/-- So does its inverse. -/
theorem image_halfCylinder_symm (e : M.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ f.carrier) :
    (halfCylinder e).symm '' {p | p.1.1 0 = 0} = {p | p.1.1 0 = 0} := by
  rw [← image_halfCylinder e, ← image_comp]
  simp

/-- The bordism with corners `V` between the closed manifolds `f` and `g`, which are bordisms of
empty manifolds, is the bordism `W` of the closed manifolds `M` and `N`. -/
def IsCopy (W : BordismB M N) (V : TwoBordism f g)
    (e : M.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ f.carrier)
    (e' : N.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ g.carrier) : Prop :=
  ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ V.carrier,
    W.orientation.Preserves V.orientation ψ ∧
      (∀ p, ψ (W.inCollar p) = V.sourceCollar (halfCylinder e p)) ∧
      ∀ p, ψ (W.outCollar p) = V.targetCollar (halfCylinder e' p)

variable {e : M.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ f.carrier}
  {e' : N.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ g.carrier}

/-- The cylinder over a closed manifold is the cylinder over it as a bordism with corners. -/
theorem isCopy_cylinder (he : M.orientation.Preserves f.orientation e) :
    IsCopy (BordismB.cylinder M) (TwoBordism.cylinder f) e e :=
  ⟨(cylinderDiffeomorph M).trans (prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) _ ∞) e),
    (preserves_cylinderDiffeomorph M).diffeomorph_trans
      (Manifold.Orientation.Preserves.prodMap
        (fun t => (Manifold.Orientation.icc 0 1).preservesAt_id t) he mdifferentiable_id
        (e.mdifferentiable (by simp))), fun _ => rfl, fun _ => rfl⟩

/-- A local diffeomorphism of a half-cylinder has injective differentials along its face. -/
theorem injective_mfderiv_face {V : TwoBordism f g}
    {c : EuclideanHalfSpace 1 × M.carrier → V.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ c)
    (x : M.carrier) :
    Injective
      (mfderiv (𝓡 (m + 1)) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (fun y => c (halfLineMk 0, y)) x) := by
  have hι : MDifferentiableAt (𝓡 (m + 1)) ((𝓡∂ 1).prod (𝓡 (m + 1)))
      (fun y : M.carrier => (halfLineMk 0, y)) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h : mfderiv (𝓡 (m + 1)) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (fun y => c (halfLineMk 0, y)) x =
      (mfderiv ((𝓡∂ 1).prod (𝓡 (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) c (halfLineMk 0, x)).comp
        (mfderiv (𝓡 (m + 1)) ((𝓡∂ 1).prod (𝓡 (m + 1))) (fun y => (halfLineMk 0, y)) x) :=
    mfderiv_comp x ((hc _).mdifferentiableAt (by simp)) hι
  rw [h]
  refine ((hc _).bijective_mfderiv (by simp)).1.comp fun v w hvw => ?_
  rw [mfderiv_prod_right] at hvw
  exact (Prod.mk.inj hvw).2

/-- The face at the time `0` of a half-cylinder. -/
theorem range_face {X : Type*} (c : EuclideanHalfSpace 1 × M.carrier → X) :
    range (fun x => c (halfLineMk 0, x)) = c '' {p | p.1.1 0 = 0} := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(halfLineMk 0, x), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    obtain rfl : t = halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
    exact ⟨x, rfl⟩

variable [IsEmpty A.carrier] [IsEmpty B.carrier]

/-- Every bordism of closed manifolds is a bordism with corners between them, without sides. -/
theorem exists_twoBordism (W : BordismB M N) (he : M.orientation.Preserves f.orientation e)
    (he' : N.orientation.Preserves g.orientation e') : ∃ V : TwoBordism f g, IsCopy W V e e' := by
  have := isEmpty_cylinder_carrier A
  have := isEmpty_cylinder_carrier B
  let Y := ModelChange (cornerFree m) W.carrier fun _ => mem_source_cornerFree m _
  have : IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ Y :=
    ModelChange.isManifold _ _ (contMDiffOn_cornerFree m ∞) (contMDiffOn_cornerFree_symm m ∞) _ _
  let ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Y :=
    ModelChange.diffeomorph _ _ (contMDiffOn_cornerFree m ∞) (contMDiffOn_cornerFree_symm m ∞) _ _
  let o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) Y :=
    ModelChange.orientation (contMDiffOn_cornerFree m 1) (contMDiffOn_cornerFree_symm m 1)
      W.orientation
  have hψ : W.orientation.Preserves o ψ := ModelChange.preserves_equiv _ _ _
  have hs := fun p => preservesAt_comp (preserves_halfCylinder he).diffeomorph_symm hψ (x := p)
    ⟨W.isLocalDiffeomorph_inCollar _, W.preserves_inCollar _⟩
  have ht := fun p => preservesAt_comp (preserves_halfCylinder he').diffeomorph_symm
    (Manifold.Orientation.preserves_neg_neg_iff.2 hψ) (x := p)
    ⟨W.isLocalDiffeomorph_outCollar _, W.reverses_outCollar _⟩
  refine ⟨
    { carrier := Y
      orientation := o
      sourceCollar := ψ ∘ W.inCollar ∘ (halfCylinder e).symm
      targetCollar := ψ ∘ W.outCollar ∘ (halfCylinder e').symm
      inCollar := fun p => isEmptyElim p.2
      outCollar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_sourceCollar := fun p => (hs p).1
      injective_sourceCollar :=
        ψ.injective.comp (W.injective_inCollar.comp (halfCylinder e).symm.injective)
      preserves_sourceCollar := fun p => (hs p).2
      isLocalDiffeomorph_targetCollar := fun p => (ht p).1
      injective_targetCollar :=
        ψ.injective.comp (W.injective_outCollar.comp (halfCylinder e').symm.injective)
      reverses_targetCollar := fun p => (ht p).2
      isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
      injective_inCollar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
      injective_outCollar := fun p => isEmptyElim p.2
      disjoint_range_sourceCollar_targetCollar := ?_
      disjoint_range_inCollar_outCollar := ?_
      exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
      exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
      exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
      exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
      boundary_eq := ?_ }, ψ, hψ,
    fun p => congrArg (ψ ∘ W.inCollar) ((halfCylinder e).symm_apply_apply p).symm,
    fun p => congrArg (ψ ∘ W.outCollar) ((halfCylinder e').symm_apply_apply p).symm⟩
  · rw [range_comp, range_comp ψ]
    exact disjoint_image_of_injective ψ.injective
      (W.disjoint_range.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))
  · rw [Set.disjoint_left]
    rintro _ ⟨p, -⟩
    exact isEmptyElim p.2
  · rw [← ψ.image_boundary (by simp), W.boundary_eq, image_union, image_comp, image_comp,
      image_comp, image_comp, image_halfCylinder_symm, image_halfCylinder_symm]
    refine (union_eq_left.2 ?_).symm
    rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

/-- A bordism with corners between closed manifolds has no corners: charted over the half-space it
is a manifold with boundary. -/
theorem exists_halfSpace (V : TwoBordism f g)
    (e : M.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ f.carrier)
    (e' : N.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ g.carrier) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace (m + 1 + 1)) X)
      (_ : IsManifold (𝓡∂ (m + 1 + 1)) ∞ X),
      Nonempty (X ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ V.carrier) := by
  have := isEmpty_cylinder_carrier A
  have := isEmpty_cylinder_carrier B
  have hs : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (V.sourceCollar ∘ halfCylinder e) := fun p =>
    ((halfCylinder e).isLocalDiffeomorph p).comp _ _ (V.isLocalDiffeomorph_sourceCollar _)
  have ht : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (V.targetCollar ∘ halfCylinder e') := fun p =>
    ((halfCylinder e').isLocalDiffeomorph p).comp _ _ (V.isLocalDiffeomorph_targetCollar _)
  let i : M.carrier → V.carrier := fun x => V.sourceCollar (halfCylinder e (halfLineMk 0, x))
  let i' : N.carrier → V.carrier := fun x => V.targetCollar (halfCylinder e' (halfLineMk 0, x))
  have hi : ContMDiff (𝓡 (m + 1)) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ i :=
    hs.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hi' : ContMDiff (𝓡 (m + 1)) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ i' :=
    ht.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hinj : Injective (Sum.elim i i') := by
    refine Injective.sumElim (fun x y h => ?_) (fun x y h => ?_) fun x y h => ?_
    · exact congrArg Prod.snd ((halfCylinder e).injective (V.injective_sourceCollar h))
    · exact congrArg Prod.snd ((halfCylinder e').injective (V.injective_targetCollar h))
    · exact Set.disjoint_left.1 V.disjoint_range_sourceCollar_targetCollar ⟨_, rfl⟩ ⟨_, h.symm⟩
  have hr : range (Sum.elim i i') = ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary V.carrier := by
    have h₁ : range i = V.sourceCollar '' {p | p.1.1 0 = 0} := by
      rw [← image_halfCylinder e, ← image_comp]
      exact range_face (V.sourceCollar ∘ halfCylinder e)
    have h₂ : range i' = V.targetCollar '' {p | p.1.1 0 = 0} := by
      rw [← image_halfCylinder e', ← image_comp]
      exact range_face (V.targetCollar ∘ halfCylinder e')
    rw [Set.Sum.elim_range, h₁, h₂, V.boundary_eq]
    refine (union_eq_left.2 ?_).symm
    rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2
  obtain ⟨cs, hX, h₁, h₂⟩ := exists_halfSpaceStructure (m := m + 1) (j := Sum.elim i i')
    (I := (𝓡∂ 1).prod (𝓡∂ (m + 1))) (by simp; omega) (hi.sumElim hi')
    ((hi.continuous.sumElim hi'.continuous).isClosedEmbedding hinj).isEmbedding hr (by
      rintro (x | y)
      · rw [← mfderiv_comp_inl]
        exact injective_mfderiv_face hs x
      · rw [← mfderiv_comp_inr]
        exact injective_mfderiv_face ht y)
  exact ⟨V.carrier, inferInstance, cs, hX, ⟨⟨Equiv.refl _, h₁, h₂⟩⟩⟩

/-- Every bordism with corners between closed manifolds is a bordism of closed manifolds. -/
theorem exists_bordism (V : TwoBordism f g) (he : M.orientation.Preserves f.orientation e)
    (he' : N.orientation.Preserves g.orientation e') : ∃ W : BordismB M N, IsCopy W V e e' := by
  have := isEmpty_cylinder_carrier A
  have := isEmpty_cylinder_carrier B
  obtain ⟨X, _, _, _, ⟨ψ⟩⟩ := exists_halfSpace V e e'
  have : T2Space X := ψ.toHomeomorph.symm.t2Space
  have : CompactSpace X := ψ.toHomeomorph.symm.compactSpace
  let o : Manifold.Orientation (𝓡∂ (m + 1 + 1)) X :=
    V.orientation.comap ψ (ψ.contMDiff.of_le (by simp))
      fun x => (ψ.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have hψ : o.Preserves V.orientation ψ := Manifold.Orientation.preserves_comap _ _ _ _
  have hs := fun p => preservesAt_comp (preserves_halfCylinder he) hψ.diffeomorph_symm (x := p)
    ⟨V.isLocalDiffeomorph_sourceCollar _, V.preserves_sourceCollar _⟩
  have ht := fun p => preservesAt_comp (preserves_halfCylinder he')
    (Manifold.Orientation.preserves_neg_neg_iff.2 hψ.diffeomorph_symm) (x := p)
    ⟨V.isLocalDiffeomorph_targetCollar _, V.reverses_targetCollar _⟩
  refine ⟨
    { carrier := X
      orientation := o
      inCollar := ψ.symm ∘ V.sourceCollar ∘ halfCylinder e
      outCollar := ψ.symm ∘ V.targetCollar ∘ halfCylinder e'
      isLocalDiffeomorph_inCollar := fun p => (hs p).1
      injective_inCollar :=
        ψ.symm.injective.comp (V.injective_sourceCollar.comp (halfCylinder e).injective)
      preserves_inCollar := fun p => (hs p).2
      isLocalDiffeomorph_outCollar := fun p => (ht p).1
      injective_outCollar :=
        ψ.symm.injective.comp (V.injective_targetCollar.comp (halfCylinder e').injective)
      reverses_outCollar := fun p => (ht p).2
      disjoint_range := ?_
      boundary_eq := ?_ }, ψ, hψ,
    fun p => ψ.apply_symm_apply _, fun p => ψ.apply_symm_apply _⟩
  · rw [range_comp, range_comp ψ.symm]
    exact disjoint_image_of_injective ψ.symm.injective
      (V.disjoint_range_sourceCollar_targetCollar.mono (range_comp_subset_range _ _)
        (range_comp_subset_range _ _))
  · rw [← ψ.symm.image_boundary (by simp), V.boundary_eq, image_comp, image_comp, image_comp,
      image_comp, image_halfCylinder, image_halfCylinder, ← image_union]
    refine congrArg _ (union_eq_left.2 ?_)
    rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

/-- Two bordisms of closed manifolds are equivalent exactly when they are so as bordisms with
corners. -/
theorem IsCopy.equiv_iff {W W' : BordismB M N} {V V' : TwoBordism f g} (h : IsCopy W V e e')
    (h' : IsCopy W' V' e e') : W.Equiv W' ↔ V.Equiv V' := by
  have := isEmpty_cylinder_carrier A
  have := isEmpty_cylinder_carrier B
  obtain ⟨ψ, hψ, hi, ho⟩ := h
  obtain ⟨ψ', hψ', hi', ho'⟩ := h'
  constructor
  · rintro ⟨χ, hχ, ⟨ε, hε, hin⟩, δ, hδ, hout⟩
    refine ⟨(ψ.symm.trans χ).trans ψ', (hψ.diffeomorph_symm.diffeomorph_trans hχ).diffeomorph_trans
      hψ', min ε δ, lt_min hε hδ, fun p hp => ?_, fun p hp => ?_, fun p => isEmptyElim p.2,
      fun p => isEmptyElim p.2⟩
    · obtain ⟨q, rfl⟩ : ∃ q, halfCylinder e q = p := (halfCylinder e).surjective p
      rw [← hi, ← hi', ← hin q (lt_of_lt_of_le hp (min_le_left _ _))]
      exact congrArg (ψ' ∘ χ) (ψ.symm_apply_apply _)
    · obtain ⟨q, rfl⟩ : ∃ q, halfCylinder e' q = p := (halfCylinder e').surjective p
      rw [← ho, ← ho', ← hout q (lt_of_lt_of_le hp (min_le_right _ _))]
      exact congrArg (ψ' ∘ χ) (ψ.symm_apply_apply _)
  · rintro ⟨χ, hχ, ε, hε, hin, hout, -, -⟩
    refine ⟨(ψ.trans χ).trans ψ'.symm, (hψ.diffeomorph_trans hχ).diffeomorph_trans
      hψ'.diffeomorph_symm, ⟨ε, hε, fun p hp => ?_⟩, ε, hε, fun p hp => ?_⟩
    · exact (congrArg (ψ'.symm ∘ χ) (hi p)).trans ((congrArg ψ'.symm ((hin _ hp).trans
        (hi' p).symm)).trans (ψ'.symm_apply_apply _))
    · exact (congrArg (ψ'.symm ∘ χ) (ho p)).trans ((congrArg ψ'.symm ((hout _ hp).trans
        (ho' p).symm)).trans (ψ'.symm_apply_apply _))

/-- Bordisms of closed manifolds glued along a closed manifold are, as bordisms with corners, glued
vertically. -/
theorem IsCopy.exists_isVerticalGluing {e'' : P.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ h.carrier}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {V₁ : TwoBordism f g}
    {V₂ : TwoBordism g h} {Z : TwoBordism f h} (h₁ : IsCopy W₁ V₁ e e')
    (h₂ : IsCopy W₂ V₂ e' e'') (hX : IsCopy X Z e e'') {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (H : IsGluing W₁ W₂ X j₁ j₂) :
    ∃ (k₁ : V₁.carrier → Z.carrier) (k₂ : V₂.carrier → Z.carrier),
      TwoBordism.IsVerticalGluing V₁ V₂ Z k₁ k₂ := by
  obtain ⟨ψ₁, hψ₁, hi₁, ho₁⟩ := h₁
  obtain ⟨ψ₂, hψ₂, hi₂, ho₂⟩ := h₂
  obtain ⟨χ, hχ, hi, ho⟩ := hX
  have ht : ∀ p, ψ₁.symm (V₁.targetCollar (halfCylinder e' p)) = W₁.outCollar p := fun p => by
    rw [← ho₁, ψ₁.symm_apply_apply]
  have hs : ∀ p, ψ₂.symm (V₂.sourceCollar (halfCylinder e' p)) = W₂.inCollar p := fun p => by
    rw [← hi₂, ψ₂.symm_apply_apply]
  refine ⟨χ ∘ j₁ ∘ ψ₁.symm, χ ∘ j₂ ∘ ψ₂.symm,
    ⟨⟨χ.continuous.comp (H.continuous_left.comp ψ₁.symm.continuous),
      χ.continuous.comp (H.continuous_right.comp ψ₂.symm.continuous)⟩,
      ⟨χ.injective.comp (H.injective_left.comp ψ₁.symm.injective),
      χ.injective.comp (H.injective_right.comp ψ₂.symm.injective)⟩, ⟨?_, fun a b => ?_⟩,
      fun a ha => ?_, fun b hb => ?_, fun y => ?_, V₁.isFaceCollar_targetCollar,
      V₂.isFaceCollar_sourceCollar⟩, ?_, ?_, id, id, 1, one_pos,
      fun _ _ x => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases H.range_union.ge (mem_univ (χ.symm z)) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl ⟨ψ₁ w, by simp [hw]⟩
    · exact Or.inr ⟨ψ₂ w, by simp [hw]⟩
  · refine χ.injective.eq_iff.trans ((H.eq_iff _ _).trans ⟨?_, ?_⟩)
    · rintro ⟨y, h₁, h₂⟩
      refine ⟨e' y, ?_, ?_⟩
      · exact ((ψ₁.apply_symm_apply a).symm.trans (congrArg ψ₁ h₁)).trans (ho₁ _)
      · exact ((ψ₂.apply_symm_apply b).symm.trans (congrArg ψ₂ h₂)).trans (hi₂ _)
    · rintro ⟨y, rfl, rfl⟩
      obtain ⟨y, rfl⟩ : ∃ x, e' x = y := e'.surjective y
      exact ⟨y, ht (halfLineMk 0, y), hs (halfLineMk 0, y)⟩
  · have h' : ψ₁.symm a ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun ⟨p, hp, h'⟩ =>
      ha ⟨halfCylinder e' p, hp, by rw [← ho₁, h', ψ₁.apply_symm_apply]⟩
    exact preservesAt_comp hψ₁.diffeomorph_symm hχ
      ⟨H.isLocalDiffeomorphAt_left _ h', H.preservesAt_left _ h'⟩
  · have h' : ψ₂.symm b ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun ⟨p, hp, h'⟩ =>
      hb ⟨halfCylinder e' p, hp, by rw [← hi₂, h', ψ₂.apply_symm_apply]⟩
    exact preservesAt_comp hψ₂.diffeomorph_symm hχ
      ⟨H.isLocalDiffeomorphAt_right _ h', H.preservesAt_right _ h'⟩
  · have h' : seamBicollar V₁.targetCollar V₂.sourceCollar (χ ∘ j₁ ∘ ψ₁.symm) (χ ∘ j₂ ∘ ψ₂.symm) =
        χ ∘ bicollar W₁ W₂ j₁ j₂ ∘
          prodCongrDiffeomorph (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) e'.symm := by
      funext ⟨s, y⟩
      obtain ⟨y, rfl⟩ : ∃ x, e' x = y := e'.surjective y
      have h₁ : ψ₁.symm (V₁.targetCollar (halfLineMk (-s), e' y)) = _ := ht (halfLineMk (-s), y)
      have h₂ : ψ₂.symm (V₂.sourceCollar (halfLineMk s, e' y)) = _ := hs (halfLineMk s, y)
      by_cases hs' : s ≤ 0 <;> simp [seamBicollar, bicollar, hs', h₁, h₂]
    rw [h']
    exact ((Diffeomorph.isLocalDiffeomorph _ _).comp _ _
      (H.isLocalDiffeomorphAt_bicollar _)).comp _ _ (χ.isLocalDiffeomorph _)
  · obtain ⟨ε, hε, h'⟩ := H.exists_inCollar
    refine ⟨ε, hε, fun p hp => ?_⟩
    obtain ⟨q, rfl⟩ : ∃ q, halfCylinder e q = p := (halfCylinder e).surjective p
    rw [← hi₁, ← hi, ← h' q hp]
    exact congrArg (χ ∘ j₁) (ψ₁.symm_apply_apply _)
  · obtain ⟨ε, hε, h'⟩ := H.exists_outCollar
    refine ⟨ε, hε, fun p hp => ?_⟩
    obtain ⟨q, rfl⟩ : ∃ q, halfCylinder e'' q = p := (halfCylinder e'').surjective p
    rw [← ho₂, ← ho, ← h' q hp]
    exact congrArg (χ ∘ j₂) (ψ₂.symm_apply_apply _)

/-! ### Closed manifolds as endomorphisms -/

/-- A closed manifold as a bordism of empty manifolds, on the same points. -/
def closedEnd (A : ClosedOrientedManifold m) [IsEmpty A.carrier]
    (M : ClosedOrientedManifold (m + 1)) : BordismB A A :=
  ofClosed (OverHalfSpace (m + 1) M.carrier) (OverHalfSpace.orientation (m + 1) M.orientation)

/-- The identity of the points of a closed manifold. -/
def closedEndDiffeomorph (A : ClosedOrientedManifold m) [IsEmpty A.carrier]
    (M : ClosedOrientedManifold (m + 1)) :
    M.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ (closedEnd A M).carrier :=
  OverHalfSpace.diffeomorph (m + 1) M.carrier ∞

theorem preserves_closedEndDiffeomorph (M : ClosedOrientedManifold (m + 1)) :
    M.orientation.Preserves (closedEnd A M).orientation (closedEndDiffeomorph A M) :=
  ModelChange.preserves_equiv _ _ _

variable (A) in
/-- A bordism of closed manifolds as a bordism with corners between them. -/
def closedBordism (W : BordismB M N) : TwoBordism (closedEnd A M) (closedEnd A N) :=
  (exists_twoBordism W (preserves_closedEndDiffeomorph M) (preserves_closedEndDiffeomorph N)).choose

theorem isCopy_closedBordism (W : BordismB M N) :
    IsCopy W (closedBordism A W) (closedEndDiffeomorph A M) (closedEndDiffeomorph A N) :=
  (exists_twoBordism W (preserves_closedEndDiffeomorph M)
    (preserves_closedEndDiffeomorph N)).choose_spec

/-- Every bordism of empty manifolds is a closed manifold. -/
theorem exists_collarDiffeo_closedEnd (S : BordismB A A) :
    ∃ M : ClosedOrientedManifold (m + 1), Nonempty (CollarDiffeo (closedEnd A M) S) := by
  have : BoundarylessManifold (𝓡∂ (m + 1)) S.carrier := by
    refine ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 (S.boundary_eq.trans ?_)
    refine eq_empty_of_forall_notMem ?_
    rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2
  let M : ClosedOrientedManifold (m + 1) :=
    { carrier := OverEuclidean (m + 1) S.carrier
      orientation := OverEuclidean.orientation (m + 1) S.orientation }
  let D : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡 (m + 1)⟯ M.carrier := OverEuclidean.diffeomorph (m + 1) _ ∞
  have hD : S.orientation.Preserves M.orientation D := ModelChange.preserves_equiv _ _ _
  exact ⟨M, ⟨_, (preserves_closedEndDiffeomorph M).diffeomorph_symm.diffeomorph_trans
    hD.diffeomorph_symm, ⟨1, one_pos, fun p => isEmptyElim p.2⟩,
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩⟩

end Oriented.EndEmpty
