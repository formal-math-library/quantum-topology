/-
The spine bases of a surface from those of its components.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Transport
import Canon.Homfly.GraphBasis.Proofs.Spine.Retarget
import Canon.Homfly.GraphBasis.Proofs.Spine.Split
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Logic.Equiv.Prod
import Mathlib.RingTheory.Henselian

/-!
# Spine bases of disjoint unions

A spine handlebody of a disjoint union is one of spine handlebodies of the two parts, the vector
of a colouring is then the product of those of the two restrictions, and the colourings with
basis vectors at the vertices are the pairs of those of the parts.

## Main results

* `SkeinStructure.GraphBasis.fillingVector_sum`.
* `SkeinStructure.GraphBasis.hasSpineBases_sum`, `hasSpineBases_of_isEmpty`.
* `SkeinStructure.GraphBasis.hasSpineBases_of_connected`: connected surfaces are enough.
-/

open Set Function CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB
open scoped TensorProduct

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- **The vector of a disjoint union of fillings is the product of their vectors.** -/
theorem fillingVector_sum (hfun : IsGraphFunctor obj map μ u) {S T : DecoratedSurface C}
    {M : DecoratedCobordism DecoratedSurface.empty S}
    {N : DecoratedCobordism DecoratedSurface.empty T}
    {X : DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty) (S.sum T)}
    (h : M.IsDisjointUnion N X) :
    fillingVector map u (X.relabelIn (SurfaceIso.sumEmpty (DecoratedSurface.empty (C := C))).symm) =
      (μ S T).hom.hom (fillingVector map u M ⊗ₜ[k] fillingVector map u N) := by
  let e : DecoratedSurface C := DecoratedSurface.empty
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumEmpty e).symm
  obtain ⟨L, -, hL⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.emptySum e)
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing A X
  obtain ⟨Z, hZ⟩ := DecoratedCobordism.exists_isGluing L A
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (e.sum e)
  have hLA : map L ≫ map A = 𝟙 _ := by
    rw [← hfun.map_comp L A Z hZ]
    refine (hfun.map_congr Z I ?_).trans (hfun.map_id _ I hI)
    refine DecoratedCobordism.IsMappingCylinder.isDiffeomorphic_gluing hL hA hZ ?_
    have : ((SurfaceIso.emptySum e).trans (SurfaceIso.sumEmpty e).symm).toDiffeomorph =
        Diffeomorph.refl _ _ _ := Diffeomorph.ext fun x => isEmptyElim x
    rwa [this]
  set o : k := 1
  have h1 : (map A).hom (u.hom.hom o) =
      (μ e e).hom.hom (u.hom.hom o ⊗ₜ[k] u.hom.hom o) := by
    have h2 := congrArg (fun F => F.hom (o ⊗ₜ[k] u.hom.hom o)) (hfun.left_unitality e L hL)
    have h3 : u.hom.hom o = (map L).hom ((μ e e).hom.hom (u.hom.hom o ⊗ₜ[k] u.hom.hom o)) := by
      simpa [ModuleCat.MonoidalCategory.leftUnitor_hom_apply, o] using h2
    conv_lhs => rw [h3]
    exact congrArg (fun F : obj (e.sum e) ⟶ obj (e.sum e) =>
      F.hom ((μ e e).hom.hom (u.hom.hom o ⊗ₜ[k] u.hom.hom o))) hLA
  have h4 : map (X.relabelIn (SurfaceIso.sumEmpty e).symm) = map A ≫ map X := by
    rw [← hfun.map_comp A X Y hY]
    exact (hfun.map_congr _ _ (hA.gluing_left (g := (SurfaceIso.sumEmpty e).symm) hY)).symm
  have h5 := congrArg (fun F => F.hom (u.hom.hom o ⊗ₜ[k] u.hom.hom o)) (hfun.μ_natural M N X h)
  show (map (X.relabelIn (SurfaceIso.sumEmpty e).symm)).hom (u.hom.hom o) = _
  rw [h4, ModuleCat.comp_apply, h1]
  exact h5.symm

variable [Preadditive C] [Linear k C] {ι : Type*} {V : ι → C}

/-- **Spine bases of a disjoint union.** -/
theorem hasSpineBases_sum (hfun : IsGraphFunctor obj map μ u) {S T : DecoratedSurface C}
    (hS : HasSpineBases map u V S) (hT : HasSpineBases map u V T) :
    HasSpineBases map u V (S.sum T) := by
  intro M hM
  obtain ⟨M₁, M₂, r, c, hb₁, hb₂, hM₁, hM₂, hf₁, hf₂, hc₁, hc₂, hX⟩ := exists_split M hM
  obtain ⟨hspan₁, hcard₁⟩ := hS M₁ hM₁
  obtain ⟨hspan₂, hcard₂⟩ := hT M₂ hM₂
  -- the colourings
  let res₁ : M.edgeColourings V → M₁.edgeColourings V := fun x => ⟨fun i => x.1 (r (.inl i)),
    mem_edgeColourings fun b hb =>
      (eq_of_mem_edgeColourings x.2 _ ((hf₁ b).1 hb)).trans (hc₁ b.1).symm⟩
  let res₂ : M.edgeColourings V → M₂.edgeColourings V := fun x => ⟨fun i => x.1 (r (.inr i)),
    mem_edgeColourings fun b hb =>
      (eq_of_mem_edgeColourings x.2 _ ((hf₂ b).1 hb)).trans (hc₂ b.1).symm⟩
  let join : M₁.edgeColourings V × M₂.edgeColourings V → M.edgeColourings V := fun x =>
    ⟨fun i => Sum.elim x.1.1 x.2.1 (r.symm i), mem_edgeColourings fun b hb => by
      obtain ⟨i, e⟩ := b
      obtain ⟨i | i, rfl⟩ := r.surjective i
      · simpa using (eq_of_mem_edgeColourings x.1.2 (i, e) ((hf₁ (i, e)).2 hb)).trans (hc₁ i)
      · simpa using (eq_of_mem_edgeColourings x.2.2 (i, e) ((hf₂ (i, e)).2 hb)).trans (hc₂ i)⟩
  have hj₁ : ∀ x, res₁ (join x) = x.1 := fun x => Subtype.ext (funext fun i => by simp [res₁, join])
  have hj₂ : ∀ x, res₂ (join x) = x.2 := fun x => Subtype.ext (funext fun i => by simp [res₂, join])
  let eCol : M.edgeColourings V ≃ M₁.edgeColourings V × M₂.edgeColourings V :=
    { toFun := fun x => (res₁ x, res₂ x)
      invFun := join
      left_inv := fun x => Subtype.ext (funext fun i => by
        obtain ⟨i | i, rfl⟩ := r.surjective i <;> simp [res₁, res₂, join])
      right_inv := fun x => Prod.ext (hj₁ x) (hj₂ x) }
  -- the morphisms at the vertices
  have hn₁ : ∀ x i, Module.finrank k (vertexSpace V M x (c (.inl i))) =
      Module.finrank k (vertexSpace V M₁ (res₁ x) i) := fun x i =>
    (Linear.homCongr k (eqToIso (hb₁ (fun j => V (x.1 j)) i false).symm)
      (eqToIso (hb₁ (fun j => V (x.1 j)) i true).symm)).finrank_eq
  have hn₂ : ∀ x i, Module.finrank k (vertexSpace V M x (c (.inr i))) =
      Module.finrank k (vertexSpace V M₂ (res₂ x) i) := fun x i =>
    (Linear.homCongr k (eqToIso (hb₂ (fun j => V (x.1 j)) i false).symm)
      (eqToIso (hb₂ (fun j => V (x.1 j)) i true).symm)).finrank_eq
  refine ⟨?_, ?_⟩
  · -- spanning
    set b := TensorProduct.mk k (obj S) (obj T)
    have hsub : ∀ x ∈ spineVectors map u V M₁, ∀ y ∈ spineVectors map u V M₂,
        (μ S T).hom.hom (b x y) ∈ spineVectors map u V M := by
      intro x hx y hy
      obtain ⟨c₁, f₁, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨c₂, f₂, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨x, rfl, rfl⟩ : ∃ x, res₁ x = c₁ ∧ res₂ x = c₂ := ⟨join (c₁, c₂), hj₁ _, hj₂ _⟩
      let g : ∀ s, vertexSpace V M x (c s) := fun s => match s with
        | .inl i => eqToHom (hb₁ (fun j => V (x.1 j)) i false).symm ≫ f₁ i ≫
            eqToHom (hb₁ (fun j => V (x.1 j)) i true)
        | .inr i => eqToHom (hb₂ (fun j => V (x.1 j)) i false).symm ≫ f₂ i ≫
            eqToHom (hb₂ (fun j => V (x.1 j)) i true)
      set f : ∀ w, vertexSpace V M x w := Equiv.piCongrLeft (vertexSpace V M x) c g
      have hf : ∀ s, f (c s) = g s := Equiv.piCongrLeft_apply_apply (vertexSpace V M x) c g
      refine mem_iUnion.2 ⟨x, f, ?_⟩
      obtain ⟨X, hXu, hXd⟩ := hX ⟨fun j => V (x.1 j), f⟩ (eq_of_mem_edgeColourings x.2)
        (eq_of_mem_edgeColourings (res₁ x).2) (eq_of_mem_edgeColourings (res₂ x).2)
      have e₁ : (fun v => eqToHom (hb₁ (fun j => V (x.1 j)) v false) ≫ f (c (.inl v)) ≫
          eqToHom (hb₁ (fun j => V (x.1 j)) v true).symm) = f₁ := funext fun v => by
        rw [hf]
        simp [g]
      have e₂ : (fun v => eqToHom (hb₂ (fun j => V (x.1 j)) v false) ≫ f (c (.inr v)) ≫
          eqToHom (hb₂ (fun j => V (x.1 j)) v true).symm) = f₂ := funext fun v => by
        rw [hf]
        simp [g]
      simp only [e₁, e₂] at hXu
      show fillingVector map u (M.recolour ⟨fun j => V (x.1 j), f⟩
          (eq_of_mem_edgeColourings x.2)) = _
      rw [show fillingVector map u (M.recolour ⟨fun j => V (x.1 j), f⟩
          (eq_of_mem_edgeColourings x.2)) = _ from
        congrArg (fun F => (u.hom ≫ F).hom (1 : k)) (hfun.map_congr _ _ hXd)]
      exact fillingVector_sum hfun hXu
    have hrange : ∀ x y, b x y ∈ (Submodule.span k (spineVectors map u V M)).comap
        (μ S T).hom.hom := by
      intro x y
      have hy : y ∈ Submodule.span k (spineVectors map u V M₂) := hspan₂ ▸ Submodule.mem_top
      have hx : x ∈ Submodule.span k (spineVectors map u V M₁) := hspan₁ ▸ Submodule.mem_top
      induction hx, hy using Submodule.span_induction₂ with
      | mem_mem x y hx hy => exact Submodule.subset_span (hsub x hx y hy)
      | zero_left y => simp
      | zero_right x => simp
      | add_left x x' y _ _ _ h h' => simpa using Submodule.add_mem _ h h'
      | add_right x y y' _ _ _ h h' => simpa using Submodule.add_mem _ h h'
      | smul_left a x y _ _ h => simpa using Submodule.smul_mem _ a h
      | smul_right a x y _ _ h => simpa using Submodule.smul_mem _ a h
    rw [eq_top_iff]
    intro z _
    obtain ⟨t, rfl⟩ : ∃ t, (μ S T).hom.hom t = z := ⟨(μ S T).inv.hom z, by simp⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact hrange x y
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ (ha trivial) (hb trivial)
  · -- the count
    rw [← (μ S T).toLinearEquiv.finrank_eq]
    refine le_of_eq_of_le ?_
      ((Nat.mul_le_mul hcard₁ hcard₂).trans_eq Module.finrank_tensorProduct.symm)
    rw [← Nat.card_prod]
    refine Nat.card_congr ?_
    exact (Equiv.sigmaCongrRight fun x =>
      ((Equiv.piCongrLeft _ c).symm.trans (Equiv.sumPiEquivProdPi _)).trans
        ((Equiv.piCongrRight fun i => finCongr (hn₁ x i)).prodCongr
          (Equiv.piCongrRight fun i => finCongr (hn₂ x i)))).trans
      ((Equiv.sigmaCongrLeft (β := fun y : M₁.edgeColourings V × M₂.edgeColourings V =>
          (∀ i, Fin (Module.finrank k (vertexSpace V M₁ y.1 i))) ×
            ∀ i, Fin (Module.finrank k (vertexSpace V M₂ y.2 i))) eCol).trans
        { toFun := fun y => (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩)
          invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })

open scoped Manifold ContDiff

/-- **Spine bases of the empty surface.** -/
theorem hasSpineBases_empty (hfun : IsGraphFunctor obj map μ u) :
    HasSpineBases map u V (DecoratedSurface.empty (C := C)) := by
  intro M hM
  obtain ⟨e, -⟩ := IsSpine.exists_homeomorph hM
  have hG : ∀ x, x ∈ M.graph.support := fun x => by
    by_contra hx
    exact isEmptyElim (e ⟨x, hx⟩).1.1
  have hemp : IsEmpty M.toBordismB.carrier := ⟨fun x => by
    have : Nonempty M.toBordismB.carrier := ⟨x⟩
    obtain ⟨y, hy⟩ := (dense_compl_graph_support M).nonempty
    exact hy (hG y)⟩
  have hrib : IsEmpty (Fin M.graph.diagram.graph.ribbons) := ⟨fun ρ => by
    have hcube : M.graph.diagram.strand ρ (1 / 2) ∈ openCube :=
      M.graph.diagram.strand_mem_openCube ρ _ ⟨by norm_num, by norm_num⟩ fun e _ => by
        cases e <;> norm_num [level]
    exact isEmptyElim (M.graph.chart ⟨_, M.graph.support_subset_nhd
      ⟨M.graph.diagram.strand_mem_support ρ ⟨by norm_num, by norm_num⟩, hcube⟩⟩ 0)⟩
  have hcou : IsEmpty (Fin M.graph.diagram.graph.coupons) := ⟨fun c => by
    have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    exact isEmptyElim (M.graph.chart ⟨_, M.graph.support_subset_nhd
      ⟨Or.inr (mem_iUnion.2 ⟨c, _, hq, rfl⟩), M.graph.diagram.plaque_mem_openCube c _ hq⟩⟩ 0)⟩
  let c₀ : M.edgeColourings V := ⟨isEmptyElim, mem_edgeColourings fun b => isEmptyElim b.1⟩
  let f₀ : ∀ v, vertexSpace V M c₀ v := isEmptyElim
  have : IsEmpty (M.recolour ⟨fun r => V (c₀.1 r), f₀⟩
      (eq_of_mem_edgeColourings c₀.2)).toBordismB.carrier := hemp
  let X := M.recolour ⟨fun r => V (c₀.1 r), f₀⟩ (eq_of_mem_edgeColourings c₀.2)
  have hcyl : ({ X with weight := 0 } : DecoratedCobordism DecoratedSurface.empty
      DecoratedSurface.empty).IsMappingCylinder (Diffeomorph.refl _ _ _) := by
    refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
              contMDiff_toFun := fun x => isEmptyElim (α := M.toBordismB.carrier) x
              contMDiff_invFun := fun x => isEmptyElim x }, ?_, ?_, rfl⟩
    · exact ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _, 1, one_pos,
        fun p => isEmptyElim p.2, fun p => isEmptyElim p.2⟩
    · refine Prod.ext ?_ ?_
      · ext z
        exact isEmptyElim (α := M.toBordismB.carrier) z.1
      · ext w
        exact isEmptyElim (α := M.toBordismB.carrier) (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
  obtain ⟨a, -, ha⟩ := exists_map_eq_smul hfun X { X with weight := 0 }
    (DecoratedCobordism.isDiffeomorphic_refl _)
  have hvec : u.hom.hom (1 : k) ∈ Submodule.span k (spineVectors map u V M) := by
    have e : u.hom.hom (1 : k) = a • fillingVector map u X := by
      have e := congrArg (fun F => F.hom (u.hom.hom (1 : k))) ha
      rw [hfun.map_id _ _ hcyl] at e
      simpa [fillingVector] using e
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_iUnion.2 ⟨c₀, f₀, rfl⟩))
  refine ⟨?_, ?_⟩
  · rw [eq_top_iff]
    intro z _
    have hz : z = u.inv.hom z • u.hom.hom (1 : k) := by
      rw [← map_smul, smul_eq_mul, mul_one]
      simp
    rw [hz]
    exact Submodule.smul_mem _ _ hvec
  · refine le_trans ?_ ((Module.finrank_self k).symm.trans u.toLinearEquiv.finrank_eq).le
    have : Subsingleton (Σ c : M.edgeColourings V,
        ∀ v, Fin (Module.finrank k (vertexSpace V M c v))) := ⟨fun a b => by
      obtain ⟨a, fa⟩ := a
      obtain ⟨b, fb⟩ := b
      obtain rfl : a = b := Subsingleton.elim _ _
      exact congrArg (Sigma.mk a) (funext fun v => isEmptyElim v)⟩
    exact Finite.card_le_one_iff_subsingleton.2 this

/-- **Spine bases of a surface without points.** -/
theorem hasSpineBases_of_isEmpty (hfun : IsGraphFunctor obj map μ u) (S : DecoratedSurface C)
    [IsEmpty S.surface.carrier] : HasSpineBases map u V S :=
  hasSpineBases_of_diffeomorph hfun (T := DecoratedSurface.empty)
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun x => isEmptyElim x
      contMDiff_invFun := fun x => isEmptyElim x }
    (Manifold.Orientation.preserves_of_isEmpty _ _ _)
    (by rw [S.marks_eq_empty_of_isEmpty]; exact image_empty _) (hasSpineBases_empty hfun)

/-- **Connected surfaces are enough.**  If every connected surface with marks coloured from `V`
has spine bases, then every surface with such marks has. -/
theorem hasSpineBases_of_connected (hfun : IsGraphFunctor obj map μ u)
    (hconn : ∀ S : DecoratedSurface C, ConnectedSpace S.surface.carrier →
      (∀ p ∈ S.marks, ∃ i, p.colour = V i) → HasSpineBases map u V S)
    (S : DecoratedSurface C) (hV : ∀ p ∈ S.marks, ∃ i, p.colour = V i) :
    HasSpineBases map u V S := by
  suffices h : ∀ (F : ClosedOrientedManifold 2) (S : DecoratedSurface C)
      (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F.carrier),
      S.surface.orientation.Preserves F.orientation f →
        (∀ p ∈ S.marks, ∃ i, p.colour = V i) → HasSpineBases map u V S from
    h S.surface S (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) hV
  intro F
  induction F using ClosedOrientedManifold.induction_on_components with
  | hdiff F F' φ hφ ih =>
    intro S f hf
    exact ih S (f.trans φ.symm) (Manifold.Orientation.Preserves.diffeomorph_trans hf
      (Manifold.Orientation.Preserves.diffeomorph_symm hφ))
  | hempty =>
    intro S f _ _
    have : IsEmpty S.surface.carrier := f.toEquiv.isEmpty
    exact hasSpineBases_of_isEmpty hfun S
  | hsum F N hF ih =>
    intro S f hf hV
    obtain ⟨L, hL⟩ := exists_isLagrangianB F
    obtain ⟨L', hL'⟩ := exists_isLagrangianB N
    let P : Set (MarkedPoint C (F.sum N)) := MarkedPoint.map f '' S.marks
    have hPfin : P.Finite := S.finite_marks.image _
    have hPinj : InjOn MarkedPoint.pt P := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
      exact congrArg _ (S.injOn_pt hp hq (f.injective e))
    let S₁ : DecoratedSurface C :=
      { surface := F, lagrangian := L, isLagrangian := hL
        marks := MarkedPoint.inl ⁻¹' P
        finite_marks := hPfin.preimage injective_inl.injOn
        injOn_pt := fun p hp q hq e => injective_inl (hPinj hp hq (congrArg Sum.inl e)) }
    let S₂ : DecoratedSurface C :=
      { surface := N, lagrangian := L', isLagrangian := hL'
        marks := MarkedPoint.inr ⁻¹' P
        finite_marks := hPfin.preimage injective_inr.injOn
        injOn_pt := fun p hp q hq e => injective_inr (hPinj hp hq (congrArg Sum.inr e)) }
    have hP : ∀ p ∈ P, ∃ i, p.colour = V i := by
      rintro _ ⟨p, hp, rfl⟩
      exact hV p hp
    refine hasSpineBases_of_diffeomorph hfun (T := S₁.sum S₂) f hf ?_
      (hasSpineBases_sum hfun (hconn S₁ hF fun p hp => hP _ hp)
        (ih S₂ (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) fun p hp => hP _ hp))
    show P = _
    refine Subset.antisymm (fun p hp => ?_)
      (union_subset (image_preimage_subset _ _) (image_preimage_subset _ _))
    obtain ⟨x | x, pos, v, hv, col⟩ := p
    · exact Or.inl ⟨⟨x, pos, v, hv, col⟩, hp, rfl⟩
    · exact Or.inr ⟨⟨x, pos, v, hv, col⟩, hp, rfl⟩

end SkeinStructure.GraphBasis

end
