import Canon.AlgebraicTopology.TQFT.TCFT.OpenCellular
import Canon.Lemmas.ComplementaryLemmas.OpenCellular.Sewing
import Mathlib.Algebra.Field.ULift

open Set CategoryTheory Limits Opposite

universe u v

noncomputable section

namespace BorderedNodalSurface

variable {Λ : Type u} (𝒩 : OpenCategoryData Λ)

/-- Identity surfaces are cellular: every component of a node-free union of discs is a disc. -/
theorem isCellular_of_isIdentity {β : OpenClosedBoundary Λ} {T : BorderedNodalSurface β β}
    (hT : T.IsIdentity) : T.IsCellular := by
  obtain ⟨⟨-, hD⟩, -⟩ := hT
  intro i
  refine ⟨(hD i).1, Or.inl (Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext ?_⟩,
    ⟨⟨i, mem_connectedComponent⟩⟩⟩)⟩
  exact ((hD i).2 _ a.2).trans ((hD i).2 _ b.2).symm

/-- The identity of `α` in `N^open` is the class of any identity surface on `α`. -/
theorem OpenCategory.id_eq_mk (X : OpenCategory 𝒩) (T : BorderedNodalSurface X.boundary X.boundary)
    (hT : T.IsIdentity) : 𝟙 X = (Moduli.mk T : X ⟶ X) := by
  have h1 : 𝒩.glue (Moduli.mk T) (𝟙 X : Moduli X.boundary X.boundary) = 𝟙 X :=
    𝒩.glue_identity_left T _ hT
  have h2 : 𝒩.glue (Moduli.mk T) (𝟙 X : Moduli X.boundary X.boundary) = Moduli.mk T :=
    𝒩.glue_identity_right _ _ (𝒩.exists_identity _ X.mem_openObjects).choose_spec
  exact h1.symm.trans h2

/-- The empty boundary (no closed, no open boundary) is an object of `N^open`. -/
theorem OpenCategory.exists_boundary_empty : ∃ X : OpenCategory 𝒩, X.boundary.numOpen = 0 :=
  ⟨⟨⟨0, 0, Fin.elim0, Fin.elim0⟩, rfl⟩, rfl⟩

/-- Composition in `N^open` is gluing: `[S] ≫ [T] = [U]` for any gluing `U` of `S` and `T`. -/
theorem OpenCategory.mk_comp_mk {X Y Z : OpenCategory 𝒩}
    (S : BorderedNodalSurface X.boundary Y.boundary)
    (T : BorderedNodalSurface Y.boundary Z.boundary)
    (U : BorderedNodalSurface X.boundary Z.boundary) (h : S.IsGluing T U) :
    (show X ⟶ Y from Moduli.mk S) ≫ (show Y ⟶ Z from Moduli.mk T) =
      (show X ⟶ Z from Moduli.mk U) :=
  𝒩.glue_mk S T U h

/-- A morphism of `N^open` lies in `G^open` exactly when its class is in `G(α, β)`. -/
theorem cellularMorphisms_iff {X Y : OpenCategory 𝒩} (x : X ⟶ Y) :
    cellularMorphisms 𝒩 x ↔ x ∈ cellularModel X.boundary Y.boundary :=
  Iff.rfl

/-- `G^open` contains the identities of `N^open`: half of its multiplicativity is automatic. -/
theorem containsIdentities_cellularMorphisms : (cellularMorphisms 𝒩).ContainsIdentities :=
  ⟨fun X => ⟨_, rfl, isCellular_of_isIdentity (𝒩.exists_identity _ X.mem_openObjects).choose_spec⟩⟩

/-- `N` sends a disc with one outgoing point `o` (beside identity strands) to forgetting the
incoming point `o`. -/
theorem moduliFunctor_map_forgetting {X Y : OpenCategory 𝒩} {γ : OpenClosedBoundary Λ}
    (D : BorderedNodalSurface X.boundary Y.boundary) (T : BorderedNodalSurface Y.boundary γ)
    (U : BorderedNodalSurface X.boundary γ) (o : Fin Y.boundary.numOpen)
    (ι : Fin X.boundary.numOpen → Fin Y.boundary.numOpen) (hD : D.IsExceptionalOut {o} ι)
    (hU : T.IsForgetting (.inl o) U) :
    (moduliFunctor 𝒩 γ).map (show X ⟶ Y from Moduli.mk D).op (Moduli.mk T) = Moduli.mk U :=
  𝒩.glue_forgetting_left D T U o ι hD hU

/-- `N` sends the class of an identity surface to the identity of `N(α, γ)`. -/
theorem moduliFunctor_map_identity {X : OpenCategory 𝒩} {γ : OpenClosedBoundary Λ}
    (T : BorderedNodalSurface X.boundary X.boundary) (hT : T.IsIdentity)
    (y : Moduli X.boundary γ) : (moduliFunctor 𝒩 γ).map (show X ⟶ X from Moduli.mk T).op y = y :=
  𝒩.glue_identity_left T y hT

section Cellular

variable [(cellularMorphisms 𝒩).IsMultiplicative] [𝒩.PreservesCellular]

/-- `G(α, β)` consists of classes of cellular surfaces. -/
theorem cellularModuliFunctor_obj_mem (β : OpenClosedBoundary Λ) (X : (CellularOpenCategory 𝒩)ᵒᵖ)
    (y : (cellularModuliFunctor 𝒩 β).obj X) :
    y.1 ∈ cellularModel X.unop.obj.boundary β :=
  y.2

/-- `G` is a subfunctor of `N`: its action is that of `N` on the underlying classes. -/
theorem cellularModuliFunctor_map_val (β : OpenClosedBoundary Λ)
    {X Y : (CellularOpenCategory 𝒩)ᵒᵖ} (x : X ⟶ Y) (y : (cellularModuliFunctor 𝒩 β).obj X) :
    ((cellularModuliFunctor 𝒩 β).map x y).1 =
      (moduliFunctor 𝒩 β).map x.unop.hom.op y.1 :=
  rfl

/-- `G` sends the class of an identity surface, a morphism of `G^open`, to the identity of
`G(α, γ)`. -/
theorem cellularModuliFunctor_map_identity {X : CellularOpenCategory 𝒩}
    {γ : OpenClosedBoundary Λ} (T : BorderedNodalSurface X.obj.boundary X.obj.boundary)
    (hT : T.IsIdentity) (y : (cellularModuliFunctor 𝒩 γ).obj (op X)) :
    (cellularModuliFunctor 𝒩 γ).map
      (show X ⟶ X from ⟨Moduli.mk T, T, rfl, isCellular_of_isIdentity hT⟩).op y = y :=
  Subtype.ext (𝒩.glue_identity_left T y.1 hT)

/-- `G` sends a cellular disc with one outgoing point `o` (beside identity strands) to forgetting
the incoming point `o`, as `N` does. -/
theorem cellularModuliFunctor_map_forgetting {X Y : CellularOpenCategory 𝒩}
    {γ : OpenClosedBoundary Λ} (D : BorderedNodalSurface X.obj.boundary Y.obj.boundary)
    (hDc : Moduli.mk D ∈ cellularModel X.obj.boundary Y.obj.boundary)
    (T : BorderedNodalSurface Y.obj.boundary γ) (hTc : Moduli.mk T ∈ cellularModel Y.obj.boundary γ)
    (U : BorderedNodalSurface X.obj.boundary γ) (o : Fin Y.obj.boundary.numOpen)
    (ι : Fin X.obj.boundary.numOpen → Fin Y.obj.boundary.numOpen) (hD : D.IsExceptionalOut {o} ι)
    (hU : T.IsForgetting (.inl o) U) :
    ((cellularModuliFunctor 𝒩 γ).map (show X ⟶ Y from ⟨Moduli.mk D, hDc⟩).op
      ⟨Moduli.mk T, hTc⟩).1 =
      Moduli.mk U :=
  𝒩.glue_forgetting_left D T U o ι hD hU

end Cellular

end BorderedNodalSurface

namespace IntervalNodalSurface.OpenGluing

variable {Λ : Type u} (𝒢 : OpenGluing Λ) {α β γ δ : OpenClosedBoundary Λ}

/-- Away from the `N^open` end: if the outgoing numbers of `x` and `y` are all `< 1/2`, the triple
composite has at most the nodes of its factors (`glue x y` carries the numbers of `y`). -/
theorem nodes_glue_glue_of_weight_lt_half (x : Moduli α β) (y : Moduli β γ) (z : Moduli γ δ)
    (hx : ∀ o, (x.weight o : ℝ) < 1 / 2) (hy : ∀ o, (y.weight o : ℝ) < 1 / 2) :
    (𝒢.glue (𝒢.glue x y) z).nodes ≤ x.nodes + y.nodes + z.nodes :=
  (𝒢.nodes_glue _ _ (by rw [𝒢.weight_glue]; exact hy)).trans
    (Nat.add_le_add_right (𝒢.nodes_glue x y hx) _)

/-- The `M^open` end: if every outgoing number of `x` is `0`, gluing adds no node. -/
theorem nodes_glue_of_weight_zero (x : Moduli α β) (y : Moduli β γ)
    (h : ∀ o, (x.weight o : ℝ) = 0) : (𝒢.glue x y).nodes ≤ x.nodes + y.nodes :=
  𝒢.nodes_glue x y fun o => by rw [h o]; norm_num

/-- Gluing is sewing (`glue_mk`): the composite of the classes of `S` and `T` has the nodes of `S`
and `T` and one new node for each `o` with `t = 1/2` (the midpoints joined); at the `N^open` end,
every `t = 1/2`, that is one new node per open boundary of `β`. -/
theorem nodes_glue_mk (S : IntervalNodalSurface α β) (T : IntervalNodalSurface β γ)
    (U : IntervalNodalSurface α γ) (h : S.IsSewing T U) :
    (𝒢.glue (Moduli.mk S) (Moduli.mk T)).nodes =
      S.nodes + T.nodes + Nat.card {o // (S.weight o : ℝ) = 1 / 2} := by
  rw [𝒢.glue_mk S T U h]
  obtain ⟨-, -, τ, -⟩ := h
  have hτ := Nat.card_congr τ
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.card_fin] at hτ
  change U.nodes = _
  omega

end IntervalNodalSurface.OpenGluing

namespace BorderedNodalSurface

/-- Each incoming interval starts at its open marked point. -/
theorem intervalPoint_inl_zero {h a b : ℕ} (pIn : Fin a → Fin h × Circle)
    (pOut : Fin b → Fin h × Circle) (ℓ : Fin a ⊕ Fin b → ℝ) (i : Fin a) :
    intervalPoint pIn pOut ℓ (Sum.inl i, 0) = pIn i := by
  simp [intervalPoint, circleArc]

/-- Each outgoing interval starts at its open marked point. -/
theorem intervalPoint_inr_zero {h a b : ℕ} (pIn : Fin a → Fin h × Circle)
    (pOut : Fin b → Fin h × Circle) (ℓ : Fin a ⊕ Fin b → ℝ) (o : Fin b) :
    intervalPoint pIn pOut ℓ (Sum.inr o, 0) = pOut o := by
  simp [intervalPoint, circleArc]

end BorderedNodalSurface

namespace IntervalNodalSurface

variable {Λ : Type u} {α β : OpenClosedBoundary Λ}

/-- Isomorphism of interval surfaces is reflexive (the identity map, with the same numbers `t`). -/
theorem iso_refl (S : IntervalNodalSurface α β) : S.Iso S :=
  ⟨rfl, id, id, Equiv.refl _, fun _ => Homeomorph.refl _, Equiv.refl _, bijOn_id _,
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩, continuousOn_id, continuousOn_id, mdifferentiableOn_id,
    fun _ _ => rfl, fun _ => Or.inl rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩

end IntervalNodalSurface

namespace OpenCellularSanity

/-- A complex whose terms are all zero is zero. -/
theorem isZero_of_isZero_X {ι V : Type*} [Category V] [HasZeroMorphisms V] {c : ComplexShape ι}
    (C : HomologicalComplex V c) (h : ∀ i, IsZero (C.X i)) : IsZero C := by
  rw [IsZero.iff_id_eq_zero]
  ext i
  exact (h i).eq_of_src _ _

/-- A coproduct of zero objects is zero. -/
theorem isZero_sigma {ι V : Type*} [Category V] [HasZeroMorphisms V] (f : ι → V)
    [HasCoproduct f] (h : ∀ i, IsZero (f i)) : IsZero (∐ f) := by
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun i => (h i).eq_of_src _ _

variable {K : Type v} [Field K] {Y Z : TopCat.{v}} (E : Y.Sheaf (ModuleCat.{v} K)) (φ : Z ⟶ Y)

/-- Singular chains of an empty space vanish: there is no singular simplex. -/
theorem isZero_singularChainComplex (hZ : IsEmpty Z) : IsZero (E.singularChainComplex φ) := by
  refine isZero_of_isZero_X _ fun n => ?_
  have : IsEmpty (TopCat.Sheaf.SingularSimplex φ (SimplexCategory.mk n)) :=
    ⟨fun p => hZ.false (p.1.1 (Classical.arbitrary _))⟩
  have : Subsingleton (E.singularChains φ (SimplexCategory.mk n)) :=
    ⟨fun a b => DFinsupp.ext fun p => isEmptyElim p⟩
  exact ModuleCat.isZero_of_subsingleton
    (ModuleCat.of K (E.singularChains φ (SimplexCategory.mk n)))

/-- Relative homology of subsets of an empty space vanishes. -/
theorem isZero_relHomology (hZ : IsEmpty Z) {A B : Set Z} (h : A ⊆ B) (n : ℕ) :
    IsZero (E.relHomology φ B A h n) := by
  have hB : IsZero (E.subsetChainComplex φ B) :=
    isZero_singularChainComplex E _ ⟨fun b => hZ.false b.1⟩
  have hC : IsZero (E.relChainComplex φ h) := by
    rw [IsZero.iff_id_eq_zero]
    exact coequalizer.hom_ext (hB.eq_of_src _ _)
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isZero hC

/-- `Hₙ(B, A; E) = 0` when `A = B`. -/
theorem isZero_relHomology_of_eq {A B : Set Z} (h : A ⊆ B) (hAB : B = A) (n : ℕ) :
    IsZero (E.relHomology φ B A h n) := by
  subst hAB
  have e : E.subsetChainMap φ h = 𝟙 _ := E.mapChainMap_id (TopCat.Sheaf.subsetInclusion B ≫ φ) _
  have : Epi (E.subsetChainMap φ h) := by rw [e]; infer_instance
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    (isZero_cokernel_of_epi (E.subsetChainMap φ h))

end OpenCellularSanity

namespace BorderedNodalSurface.ChainInput

variable {Λ : Type u} {K : Type (max 1 u)} [Field K] (𝒞 : ChainInput K Λ)
  (α β : OpenClosedBoundary Λ)

/-- `C_*(N(α, β), det^d)` is the sum over all degrees `k` of `C_*(N(α, β); det^d_k)[k]`. -/
theorem nodalChains_eq : 𝒞.nodalChains α β =
    ∐ fun k => (GradedSpaceWithLocalSystem.shiftedChainFunctor k).obj ⟨𝒞.space α β, 𝒞.det α β, 𝒞.det_isConstant α β⟩ :=
  rfl

/-- `N(α, β)` is empty unless `C(α) = 0`: the bimodule `C_*(N, det^d)` lives over `N^open`. -/
theorem isEmpty_space (h : α.numClosed ≠ 0) : IsEmpty (𝒞.space α β) :=
  ⟨fun x => Quot.ind (β := fun _ => False) (fun S => h S.numClosed_in_eq_zero) x⟩

/-- `C_*(N(α, β), det^d) = 0` unless `C(α) = 0`: there is no singular simplex in `N(α, β) = ∅`. -/
theorem isZero_nodalChains (h : α.numClosed ≠ 0) : IsZero (𝒞.nodalChains α β) := by
  exact OpenCellularSanity.isZero_sigma _ fun k =>
    (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{max 1 u} K) ⋙
      shiftFunctor (CochainComplex (ModuleCat.{max 1 u} K) ℤ) k).map_isZero
      (OpenCellularSanity.isZero_singularChainComplex _ _ (𝒞.isEmpty_space α β h))

/-- `D(α, β) = 0` unless `C(α) = 0`. -/
theorem isZero_cellularChains (h : α.numClosed ≠ 0) : IsZero (𝒞.cellularChains α β) := by
  exact OpenCellularSanity.isZero_of_isZero_X _ fun n =>
    OpenCellularSanity.isZero_relHomology _ _ (𝒞.isEmpty_space α β h) _ n

/-- `Dₙ(α, β) = 0` when there is no cell of dimension `n` (`G_{<n+1} = G_{<n}`). -/
theorem isZero_cellularChains_X_of_skeleton_eq (n : ℕ)
    (h : 𝒞.skeleton α β (n + 1) = 𝒞.skeleton α β n) : IsZero ((𝒞.cellularChains α β).X n) :=
  OpenCellularSanity.isZero_relHomology_of_eq _ _ _ h n

/-- `D^d(α, β) = 0` unless `C(α) = 0`. -/
theorem isZero_twistedCellularChains (h : α.numClosed ≠ 0) :
    IsZero (𝒞.twistedCellularChains α β) := by
  exact OpenCellularSanity.isZero_sigma _ fun k =>
    (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{max 1 u} K) ⋙
      shiftFunctor (CochainComplex (ModuleCat.{max 1 u} K) ℤ) k).map_isZero
      (OpenCellularSanity.isZero_of_isZero_X _ fun n =>
        OpenCellularSanity.isZero_relHomology _ _ (𝒞.isEmpty_space α β h) _ n)

/-- `D^d(α, β)` in cochain degree `i` is the sum over `k` of the degree-`(i + k)` terms of the
cellular complexes with coefficients `det^d_k`, extended to `ℤ` along `n ↦ -n`: the cellular
`n`-chains with coefficients in `det^d_k` sit in cochain degree `-(n + k)`. -/
theorem twistedCellularChains_X (i : ℤ) : Nonempty ((𝒞.twistedCellularChains α β).X i ≅
    ∐ fun k : ℤ => (((𝒞.det α β k).sheaf.skeletalChainComplex (𝒞.skeleton α β)
      (𝒞.skeleton_mono α β)).extend ComplexShape.embeddingDownNat).X (i + k)) :=
  ⟨PreservesCoproduct.iso (HomologicalComplex.eval _ _ i) _⟩

/-- `Dₙ(α, β) = Hₙ(G_{<n+1}, G_{<n}; K)`, constant coefficients. -/
theorem cellularChains_X (n : ℕ) : (𝒞.cellularChains α β).X n =
    TopCat.Sheaf.relHomology ((constantSheaf (Opens.grothendieckTopology (𝒞.space α β))
      (ModuleCat.{max 1 u} K)).obj (ModuleCat.of K K)) (𝟙 _) (𝒞.skeleton α β (n + 1))
      (𝒞.skeleton α β n)
      (𝒞.skeleton_mono α β n.le_succ) n :=
  rfl

/-- The differential of `D(α, β)` is the connecting map of the triple
`(G_{<n+2}, G_{<n+1}, G_{<n})`. -/
theorem cellularChains_d (n : ℕ) : (𝒞.cellularChains α β).d (n + 1) n =
    TopCat.Sheaf.relHomologyδ ((constantSheaf (Opens.grothendieckTopology (𝒞.space α β))
      (ModuleCat.{max 1 u} K)).obj (ModuleCat.of K K)) (𝟙 _)
      (𝒞.skeleton_mono α β (n + 1).le_succ) n ≫
    TopCat.Sheaf.relHomologyπ ((constantSheaf (Opens.grothendieckTopology (𝒞.space α β))
      (ModuleCat.{max 1 u} K)).obj (ModuleCat.of K K)) (𝟙 _) (𝒞.skeleton_mono α β n.le_succ) n :=
  by simp only [ChainInput.cellularChains, TopCat.Sheaf.skeletalChainComplex, ChainComplex.of_d]

/-- `D^d(α, β)` is the sum over `k` of the cellular chains with coefficients `det^d_k`, shifted
by `k`, as `C_*(N(α, β), det^d)`. -/
theorem twistedCellularChains_eq : 𝒞.twistedCellularChains α β =
    ∐ fun k : ℤ => (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{max 1 u} K) ⋙
      shiftFunctor (CochainComplex (ModuleCat.{max 1 u} K) ℤ) k).obj
        ((𝒞.det α β k).sheaf.skeletalChainComplex (𝒞.skeleton α β) (𝒞.skeleton_mono α β)) :=
  rfl

/-- The degree-`k` summand of `D^d(α, β)` in cellular degree `n` is
`Hₙ(G_{<n+1}, G_{<n}; det^d_k)`. -/
theorem skeletalChainComplex_det_X (k : ℤ) (n : ℕ) :
    ((𝒞.det α β k).sheaf.skeletalChainComplex (𝒞.skeleton α β) (𝒞.skeleton_mono α β)).X n =
      (𝒞.det α β k).sheaf.relHomology (𝟙 _) (𝒞.skeleton α β (n + 1)) (𝒞.skeleton α β n)
        (𝒞.skeleton_mono α β n.le_succ) n :=
  rfl

end BorderedNodalSurface.ChainInput

namespace OpenCellularSanity

open BorderedNodalSurface TopCat TopologicalSpace

/-- The empty type as a charted space over `ℂ`. -/
local instance chartedSpaceEmpty : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty

/-- The empty type is a Riemann surface. -/
instance riemannSurfaceEmpty : RiemannSurface Empty where

/-- No hole coordinates on the empty surface. -/
def emptyCoords : BoundaryCoordinates Empty 0 where
  point := Fin.elim0
  coord := Fin.elim0
  coord_mem i := i.elim0
  point_mem i := i.elim0
  coord_point i := i.elim0
  closedBall_subset i := i.elim0
  pairwise_disjoint i := i.elim0

/-- A boundary with labels in `Empty` has no open boundary. -/
instance isEmpty_fin_numOpen (α : OpenClosedBoundary Empty) : IsEmpty (Fin α.numOpen) :=
  ⟨fun o => (α.src o).elim⟩

/-- The empty bordered nodal surface in `N(α, β)`, `C(α) = C(β) = 0`. -/
def emptySurface (α β : OpenClosedBoundary Empty) (hα : α.numClosed = 0)
    (hβ : β.numClosed = 0) : BorderedNodalSurface α β where
  numClosed_in_eq_zero := hα
  carrier := Empty
  holes := 0
  coords := emptyCoords
  nodes := 0
  node := Fin.elim0
  closedOut := (finCongr hβ).toEmbedding
  closedMark _ := 1
  openIn o := isEmptyElim o
  openOut o := isEmptyElim o
  label p := p.1.elim0
  injective_special a := isEmptyElim a
  special_not_closed s := isEmptyElim s
  label_locallyConstant i := i.elim0
  label_openIn o := isEmptyElim o
  label_openOut o := isEmptyElim o
  label_node k := k.elim0
  free_boundary x := x.elim
  stable i := i.elim0

section Facts

variable {α β : OpenClosedBoundary Empty} (S : BorderedNodalSurface α β)

/-- A surface with labels in `Empty` has no hole. -/
theorem isEmpty_holes : IsEmpty (Fin S.holes) := ⟨fun i => (S.label (i, 1)).elim⟩

/-- A surface with labels in `Empty` has no point. -/
theorem isEmpty_carrier : IsEmpty S.carrier :=
  ⟨fun x => by obtain ⟨i, -⟩ := S.free_boundary x; exact (isEmpty_holes S).false i⟩

/-- A surface with labels in `Empty` has no node. -/
theorem isEmpty_nodes : IsEmpty (Fin S.nodes) := ⟨fun k => (isEmpty_holes S).false (S.node k).1.1⟩

/-- A surface with labels in `Empty` has no closed outgoing boundary. -/
theorem numClosed_out_eq_zero (S : BorderedNodalSurface α β) : β.numClosed = 0 :=
  Nat.eq_zero_of_not_pos fun h => (isEmpty_holes S).false (S.closedOut ⟨0, h⟩)

/-- Any two surfaces with labels in `Empty` are isomorphic. -/
theorem iso_of_empty (T : BorderedNodalSurface α β) : S.Iso T := by
  have := isEmpty_holes S; have := isEmpty_carrier S; have := isEmpty_nodes S
  have := isEmpty_holes T; have := isEmpty_carrier T; have := isEmpty_nodes T
  exact ⟨isEmptyElim, isEmptyElim, Equiv.equivOfIsEmpty _ _, isEmptyElim,
    Equiv.equivOfIsEmpty _ _, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun y => isEmptyElim y⟩, ⟨fun y => isEmptyElim y, fun x => isEmptyElim x⟩,
    fun x => isEmptyElim x, fun y => isEmptyElim y, fun x => isEmptyElim x,
    fun i => isEmptyElim i, fun k => isEmptyElim k, fun c => isEmptyElim (S.closedOut c),
    fun o => isEmptyElim o, fun o => isEmptyElim o, fun p => isEmptyElim p.1⟩

end Facts

/-- With labels in `Empty`, `N(α, β)` has at most one point. -/
instance subsingleton_moduli (α β : OpenClosedBoundary Empty) : Subsingleton (Moduli α β) :=
  ⟨fun x y => by
    induction x using Quot.ind; induction y using Quot.ind; exact Quot.sound (iso_of_empty _ _)⟩

/-- A point of `N(α, β)` forces `C(α) = C(β) = 0`. -/
theorem numClosed_of_moduli {α β : OpenClosedBoundary Empty} (x : Moduli α β) :
    α.numClosed = 0 ∧ β.numClosed = 0 :=
  Quot.ind (β := fun _ => α.numClosed = 0 ∧ β.numClosed = 0)
    (fun S => ⟨S.numClosed_in_eq_zero, numClosed_out_eq_zero S⟩) x

/-- The empty surface is the identity surface. -/
theorem isIdentity_emptySurface (β : OpenClosedBoundary Empty) (h : β.numClosed = 0) :
    (emptySurface β β h h).IsIdentity :=
  ⟨⟨rfl, fun i => i.elim0⟩, strictMono_id, by simp, fun i => i.elim0, fun b => isEmptyElim b,
    fun c => isEmptyElim c⟩

/-- Costello's open gluing on `N` with labels in `Empty`: the empty surface glued to itself. -/
def emptyGluing : BorderedNodalSurface.OpenGluing Empty where
  glue x y := Moduli.mk (emptySurface _ _ (numClosed_of_moduli x).1 (numClosed_of_moduli y).2)
  glue_stable _ _ _ _ := Subsingleton.elim _ _
  glue_mk _ _ _ _ := Subsingleton.elim _ _
  glue_identity_right _ _ _ := Subsingleton.elim _ _
  glue_identity_left _ _ _ := Subsingleton.elim _ _
  glue_selfGluing_right _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  glue_selfGluing_left _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  glue_forgetting_right _ _ _ _ _ _ _ := Subsingleton.elim _ _
  glue_forgetting_left _ _ _ _ _ _ _ := Subsingleton.elim _ _

/-- Degenerate gluing data for `N^open`: no D-brane labels, the only surface the empty one.
Degenerate (`Λ = Empty`); it shows the fields are jointly satisfiable. -/
def emptyOpenCategoryData : OpenCategoryData Empty where
  toOpenGluing := emptyGluing
  glue_assoc _ _ _ := Subsingleton.elim _ _
  exists_identity β h := ⟨emptySurface β β h h, isIdentity_emptySurface β h⟩

/-- The boundary with no closed and no open part. -/
def emptyBoundary : OpenClosedBoundary Empty := ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- Degenerate object of `N^open`: the empty boundary over `emptyOpenCategoryData`. -/
def emptyOpenObject : OpenCategory emptyOpenCategoryData := ⟨emptyBoundary, rfl⟩

/-- With labels in `Empty` every point of `N(α, β)` is cellular. -/
theorem mem_cellularModel {α β : OpenClosedBoundary Empty} (x : Moduli α β) :
    x ∈ cellularModel α β :=
  ⟨emptySurface α β (numClosed_of_moduli x).1 (numClosed_of_moduli x).2,
    Subsingleton.elim (α := Moduli α β) _ _,
    fun i => i.elim0⟩

/-- Degenerate: gluing preserves `G` over `emptyOpenCategoryData` (`G = N`, one point each). -/
instance emptyGlueCellular : emptyOpenCategoryData.PreservesCellular :=
  ⟨fun _ _ => mem_cellularModel _⟩

/-- The empty interval surface in `M̃^open(α, β)`, `C(α) = C(β) = 0`. -/
def emptyIntervalSurface (α β : OpenClosedBoundary Empty) (hα : α.numClosed = 0)
    (hβ : β.numClosed = 0) : IntervalNodalSurface α β where
  toBorderedNodalSurface := emptySurface α β hα hβ
  length o := isEmptyElim o
  length_pos o := isEmptyElim o
  injective_interval p := isEmptyElim p.1
  interval_not_node p := isEmptyElim p.1
  weight o := isEmptyElim o

/-- Degenerate point of `M̃^open(∅, ∅)`: the empty surface with no intervals. -/
def emptyIntervalNodalSurface : IntervalNodalSurface emptyBoundary emptyBoundary :=
  emptyIntervalSurface emptyBoundary emptyBoundary rfl rfl

/-- Any two interval surfaces with labels in `Empty` are isomorphic. -/
theorem intervalIso_of_empty {α β : OpenClosedBoundary Empty} (S T : IntervalNodalSurface α β) :
    S.Iso T := by
  obtain ⟨Φ, Ψ, σ, ψ, τ, h1, h2, h3, h4, h5, h6, h7, h8, -, -, h9⟩ :=
    iso_of_empty S.toBorderedNodalSurface T.toBorderedNodalSurface
  exact ⟨funext fun o => isEmptyElim o, Φ, Ψ, σ, ψ, τ, h1, h2, h3, h4, h5, h6, h7, h8,
    fun o => isEmptyElim o, h9⟩

/-- With labels in `Empty`, `M̃^open(α, β)` has at most one point. -/
instance subsingleton_intervalModuli (α β : OpenClosedBoundary Empty) :
    Subsingleton (IntervalNodalSurface.Moduli α β) :=
  ⟨fun x y => by
    induction x using Quot.ind; induction y using Quot.ind
    exact Quot.sound (intervalIso_of_empty _ _)⟩

/-- A point of `M̃^open(α, β)` forces `C(α) = C(β) = 0`. -/
theorem numClosed_of_intervalModuli {α β : OpenClosedBoundary Empty}
    (x : IntervalNodalSurface.Moduli α β) : α.numClosed = 0 ∧ β.numClosed = 0 :=
  Quot.ind (β := fun _ => α.numClosed = 0 ∧ β.numClosed = 0)
    (fun S => ⟨S.numClosed_in_eq_zero, numClosed_out_eq_zero S.toBorderedNodalSurface⟩) x

/-- A point of `M̃^open(α, β)` with labels in `Empty` has no node. -/
theorem nodes_intervalModuli {α β : OpenClosedBoundary Empty}
    (x : IntervalNodalSurface.Moduli α β) : x.nodes = 0 :=
  Quot.ind (β := fun x => IntervalNodalSurface.Moduli.nodes x = 0)
    (fun S => Nat.eq_zero_of_not_pos fun h =>
      (isEmpty_nodes S.toBorderedNodalSurface).false ⟨0, h⟩) x

/-- Degenerate gluing on `M̃^open`: no D-brane labels, the empty interval surface glued to itself.
Degenerate (`Λ = Empty`); it shows the fields are jointly satisfiable. -/
def emptyIntervalGluing : IntervalNodalSurface.OpenGluing Empty where
  glue x y := Quot.mk _ (emptyIntervalSurface _ _ (numClosed_of_intervalModuli x).1
    (numClosed_of_intervalModuli y).2)
  glue_mk _ _ _ _ := Subsingleton.elim _ _
  glue_assoc _ _ _ := Subsingleton.elim _ _
  weight_glue _ _ := funext fun o => isEmptyElim o
  nodes_glue _ _ _ := (nodes_intervalModuli _).trans_le (Nat.zero_le _)

section ConstSheaf

open CategoryTheory Opposite

/-- The restriction of a constant sheaf to an open `U` is constant (the argument of
`constLocallyConstantSheaf` in the sanity module of `RiemannSurface.OpenClosed`, in any universe).
-/
theorem isConstant_sheafRestrict_constantSheaf {K : Type u} [Field K] (Y : TopCat.{u})
    (V : ModuleCat.{u} K) (U : Opens Y) :
    (U.sheafRestrict.obj ((constantSheaf (Opens.grothendieckTopology Y)
      (ModuleCat.{u} K)).obj V)).IsConstant (Opens.grothendieckTopology U) := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := H.functor_isContinuous
  have : H.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology Y) := by
    rw [H.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := Y)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((H.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} K)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology Y)).app
        ((Functor.const _).obj V)).symm

/-- The constant sheaf with value `V` as a locally constant sheaf (constant on `⊤`; helper). -/
def constantLocallyConstantSheaf {K : Type u} [Field K] (Y : TopCat.{u}) (V : ModuleCat.{u} K) :
    LocallyConstantSheaf K Y :=
  ⟨(constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} K)).obj V,
    fun _ => ⟨⊤, trivial, isConstant_sheafRestrict_constantSheaf Y V ⊤⟩⟩

end ConstSheaf

/-- Degenerate chain input: no D-brane labels (each `N(α, β)` at most a point, which is cellular),
discrete topology, `det^d` the constant sheaf `ℚ` in every degree, skeleta `∅ ⊆ G ⊆ G ⊆ ⋯`.
Degenerate (`Λ = Empty`); it shows the fields are jointly satisfiable. -/
def emptyChainInput : ChainInput (ULift.{1} ℚ) Empty where
  topology _ _ := ⊥
  det α β _ := constantLocallyConstantSheaf _ (ModuleCat.of (ULift.{1} ℚ) (ULift.{1} ℚ))
  det_isConstant α β _ := ⟨⊤, trivial, fun _ =>
    (isConstant_sheafRestrict_constantSheaf (K := ULift.{1} ℚ) (@TopCat.of (Moduli α β) ⊥)
      (ModuleCat.of (ULift.{1} ℚ) (ULift.{1} ℚ)) (@Top.top (@Opens (Moduli α β) ⊥) _) :)⟩
  skeleton α β n := {x | 0 < n ∧ x ∈ cellularModel α β}
  skeleton_zero _ _ := by ext; simp
  skeleton_mono _ _ _ _ h _ hx := ⟨lt_of_lt_of_le hx.1 h, hx.2⟩
  iUnion_skeleton _ _ := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨1, one_pos, hx⟩⟩

end OpenCellularSanity

namespace ComplementaryLemmas.OpenCellular

open IntervalNodalSurface DiscSurface
open scoped Manifold ContDiff

variable {Λ : Type u} {α β : OpenClosedBoundary Λ}

/-- The intervals may be parametrised in any smooth way with positive speed: if `g o` runs from `0`
to the angle of the interval `o`, there is a surface, otherwise the same, whose interval `o` has run
through the angle `g o r` at time `r`. -/
theorem exists_length_mul_time_eq (S : IntervalNodalSurface α β)
    (g : Fin α.numOpen ⊕ Fin β.numOpen → ℝ → ℝ) (hg : ∀ o, ContDiffOn ℝ ∞ (g o) (Icc 0 1))
    (hd : ∀ o, ∀ r ∈ Icc (0 : ℝ) 1, 0 < derivWithin (g o) (Icc 0 1) r) (h0 : ∀ o, g o 0 = 0)
    (h1 : ∀ o, g o 1 = S.length o) :
    ∃ T : IntervalNodalSurface α β, T.toBorderedNodalSurface = S.toBorderedNodalSurface ∧
      T.weight = S.weight ∧ T.length = S.length ∧
        ∀ o (r : unitInterval), T.length o * T.time o r = g o r := by
  choose φ hφ0 hφ using fun o => exists_diffeomorph_mul_eq (hg o) (hd o) (h0 o)
  exact ⟨{ S with time := φ, time_zero := hφ0 }, rfl, rfl, rfl, fun o r => h1 o ▸ hφ o r⟩

/-- Sewing does not keep constant speed: two discs whose intervals all have constant speed may be
sewn to a disc with an interval that has not. -/
theorem exists_isSewing_time_ne_refl (a b c : Λ) :
    ∃ (S U : IntervalNodalSurface (pair a b c) (single a c))
      (T : IntervalNodalSurface (single a c) (single a c)),
      (∀ o, S.time o = Diffeomorph.refl (𝓡∂ 1) unitInterval ∞) ∧
      (∀ o, T.time o = Diffeomorph.refl (𝓡∂ 1) unitInterval ∞) ∧ S.IsSewing T U ∧
      ∃ o, U.time o ≠ Diffeomorph.refl (𝓡∂ 1) unitInterval ∞ :=
  DiscSurface.exists_isSewing_time_ne_refl a b c

/-- A composite in `M̃^open`: the disc with two incoming intervals and an outgoing one, followed by
the disc with one incoming interval and an outgoing one, is again a disc with two incoming intervals
and an outgoing one. The angles are moved by the conformal map of a disc onto a half disc. -/
theorem glue_twoInputDisc_oneInputDisc (𝒢 : OpenGluing Λ) (a b c : Λ) {p₁ p₂ p₃ q : ℝ → ℝ}
    (hq : IsPath q (Icc 0 Real.pi)) (hq₀ : q 0 = 0) (hq₁ : q 1 = Real.pi)
    (h₁ : IsPath p₁ (Ioo 0 Real.pi)) (h₂ : IsPath p₂ (Ioo 0 Real.pi))
    (h₃ : IsPath p₃ (Ioo 0 Real.pi)) (h₂₃ : p₂ 1 < p₃ 0) :
    𝒢.glue (Moduli.mk (twoInputDisc a b c hq h₂ h₃ h₂₃)) (Moduli.mk (oneInputDisc a c h₁ hq)) =
      Moduli.mk (twoInputDisc a b c (h₁.image.mono Ioo_subset_Icc_self) h₂.image h₃.image
        (strictMonoOn_angle h₂.mem_one h₃.mem_zero h₂₃)) :=
  𝒢.glue_mk _ _ _ (isSewing a b c hq hq₀ hq₁ h₁ h₂ h₃ h₂₃)

end ComplementaryLemmas.OpenCellular
