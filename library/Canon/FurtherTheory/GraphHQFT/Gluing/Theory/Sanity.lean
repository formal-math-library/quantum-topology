/-
Tests for graph HQFTs.
-/
import Canon.AlgebraicTopology.HQFT.Basic.Sanity
import Canon.FurtherTheory.GraphHQFT.Gluing.Theory
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FurtherTheory.GraphHQFT.Elbows
import Canon.Lemmas.FurtherTheory.GraphHQFT.PaintedTheory.Nondegenerate
import Canon.Lemmas.FurtherTheory.GraphHQFT.PointTarget
import Canon.Lemmas.FurtherTheory.GraphHQFT.ScalarCoupon
import Canon.Lemmas.FurtherTheory.GraphHQFT.UnionWithEmpty
import Canon.Lemmas.FurtherTheory.GraphHQFT.Weight.Isos
import Canon.Lemmas.FurtherTheory.GraphHQFT.WeightedMap
import Canon.Lemmas.FurtherTheory.GraphHQFT.WithoutGraph
import Canon.Lemmas.HQFT.Cover.Deck
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.HQFT.VacuumHQFT
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Gluing

/-!
# Tests for graph HQFTs

* The number of a coloured graph in a closed manifold is an invariant of isomorphisms,
  stabilisations, conjugations and of the graph HQFT up to isomorphism.  It is multiplicative and
  does not depend on the empty surface.
* The spaces of surfaces without marked points have finite dimension.
* `ofTQFT`: examples.  Their numbers see the colours, and their identifications of disjoint unions
  with tensor products depend on the inclusions.
* Isomorphism is an equivalence relation.  A non-degenerate graph HQFT has no other automorphism
  than the identity, a degenerate one may have some.
* An HQFT is determined by a graph extension, up to isomorphism if this is given so.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open FieldTheoryResults.HQFTUnique (act_eq_refl cap cup capUnion cupUnion sumCobordismUnion transportUnion
  zigzag zigzag₀ zigzag₁ zigzagBot zigzagMiddle zigzagTop)
open scoped TensorProduct Manifold ContDiff

universe w w' v' v u

namespace FurtherTheory.GraphHQFT.TheorySanity

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {T : PointedEilenbergMacLaneOne G X x}

/-! ### Numbers of coloured graphs in closed manifolds -/

section Value

variable {Z Z' : FurtherTheory.GraphHQFT S T} {P Q : ColouredXGraph S T.fundamentalGroupEquiv}
  (hP : (𝓡∂ (2 + 1)).boundary P.space.W = ∅) (hQ : (𝓡∂ (2 + 1)).boundary Q.space.W = ∅)

/-- The map of a coloured graph in a closed manifold is the multiplication by its number. -/
theorem map_toCobordism (y : Z.space (.empty S _)) :
    Z.map (P.toCobordism hP) y = Z.value P hP • y := by
  let u := Z.unitIso (.empty S _) inferInstance
  apply u.injective
  have hy : y = u y • u.symm 1 := u.injective (by simp)
  conv_lhs => rw [hy, map_smul, map_smul, smul_eq_mul]
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Graphs in closed manifolds that represent the same morphism have the same number. -/
theorem value_eq_of_sameMorphism (h : (P.toCobordism hP).SameMorphism (Q.toCobordism hQ)) :
    Z.value P hP = Z.value Q hQ := by
  rw [value, value, Z.map_same h]

/-- On an empty boundary there is nothing to keep. -/
theorem carriesEnds_of_isEmpty {M N : ColouredSurface S T.fundamentalGroupEquiv} [IsEmpty M.M]
    [IsEmpty N.M] (P Q : ColouredCobordism M N) (j w) : P.CarriesEnds Q j w :=
  ⟨⟨isEmptyElim, fun {m} => isEmptyElim m.1.1⟩, isEmptyElim, fun {m} => isEmptyElim m.1.1⟩

/-- Isomorphic coloured graphs in closed manifolds have the same number. -/
theorem value_eq_of_iso (f : P.Iso Q) : Z.value P hP = Z.value Q hQ :=
  value_eq_of_sameMorphism hP hQ (.isomorphism f (carriesEnds_of_isEmpty _ _ _ _))

/-- An inserted coupon does not change the number. -/
theorem value_stabilise {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ)
    (h : Disjoint P.points Γ.support) : Z.value (P.stabilise J h) hP = Z.value P hP :=
  let Q := (P.stabilise J h).toCobordism hP
  (value_eq_of_sameMorphism (P := P) (Q := P.stabilise J h) hP hP (.stabilisation
    (P := P.toCobordism hP) J h Q.source Q.target (carriesEnds_of_isEmpty _ _ _ _))).symm

/-- The conjugation of a component does not change the number. -/
theorem value_conjugateOn (κ : G) (D : TopologicalSpace.Clopens P.space.W)
    (hD : ∃ w ∈ P.graph.support, D = connectedComponent w) :
    Z.value (P.conjugateOn κ D) hP = Z.value P hP :=
  let Q := (P.conjugateOn κ D).toCobordism hP
  (value_eq_of_sameMorphism (P := P) (Q := P.conjugateOn κ D) hP hP (.conjugation
    (P := P.toCobordism hP) κ D Q.source Q.target hD (disjoint_of_subset_right hP.subset
      (disjoint_empty _)) (carriesEnds_of_isEmpty _ _ _ _))).symm

omit [RightRigidCategory C] in
/-- There is at most one isomorphism of an empty surface. -/
theorem subsingleton_isoOnto {M N : ColouredSurface S T.fundamentalGroupEquiv} {U : Set N.M}
    [IsEmpty M.M] : Subsingleton (M.IsoOnto N U) := by
  refine ⟨fun f g => ?_⟩
  obtain ⟨⟨f, _, _, _, _, _, _, _, _, _⟩, c, _⟩ := f
  obtain ⟨⟨g, _, _, _, _, _, _, _, _, _⟩, d, _⟩ := g
  obtain rfl : f = g := Subsingleton.elim _ _
  congr
  funext p
  exact isEmptyElim p.1.1

/-- The number of a disjoint union is the product of the numbers. -/
theorem value_union {Q' : ColouredXGraph S T.fundamentalGroupEquiv}
    (hQ' : (𝓡∂ (2 + 1)).boundary Q'.space.W = ∅)
    {D D' : (ColouredSurface.empty S T.fundamentalGroupEquiv).DisjointUnion (.empty S _)
      (.empty S _)}
    (h : ColouredCobordism.DisjointUnion D D' (P.toCobordism hP) (Q.toCobordism hQ)
      (Q'.toCobordism hQ')) : Z.value Q' hQ' = Z.value P hP * Z.value Q hQ := by
  obtain rfl : D = D' := by
    obtain @⟨U, V, _, i, j⟩ := D
    obtain @⟨U', V', _, i', j'⟩ := D'
    obtain rfl : U = U' := Subsingleton.elim _ _
    obtain rfl : V = V' := Subsingleton.elim _ _
    congr
    exacts [subsingleton_isoOnto.elim i i', subsingleton_isoOnto.elim j j']
  let u := Z.unitIso (.empty S _) inferInstance
  have h := LinearMap.congr_fun (Z.map_union h) (u.symm 1)
  have hm : ∀ t, TensorProduct.map (Z.map (P.toCobordism hP)) (Z.map (Q.toCobordism hQ)) t =
      (Z.value P hP * Z.value Q hQ) • t := fun t => by
    induction t with
    | zero => simp
    | tmul y z => rw [TensorProduct.map_tmul, map_toCobordism, map_toCobordism,
        TensorProduct.smul_tmul_smul]
    | add y z hy hz => rw [map_add, hy, hz, smul_add]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hm, map_toCobordism] at h
  simpa using congrArg u ((Z.unionIso D).injective (h.trans (map_smul (Z.unionIso D) _ _).symm))

/-- A graph in a closed manifold next to a cobordism multiplies its map by the number of the
graph. -/
theorem map_union_closed {M N : ColouredSurface S T.fundamentalGroupEquiv}
    {W W' : ColouredCobordism M N} {D₀ : M.DisjointUnion (.empty S _) M}
    {D₁ : N.DisjointUnion (.empty S _) N} {hM hN} (h₀ : D₀.i = .refl M hM) (h₁ : D₁.i = .refl N hN)
    (h : ColouredCobordism.DisjointUnion D₀ D₁ W (P.toCobordism hP) W') :
    Z.map W' = Z.value P hP • Z.map W := by
  let u := Z.unitIso (.empty S _) inferInstance
  have hD : ∀ {M : ColouredSurface S T.fundamentalGroupEquiv} {D : M.DisjointUnion (.empty S _) M}
      {hM} (_ : D.i = .refl M hM) y, Z.unionIso D y = y ⊗ₜ u.symm 1 := fun {M D _} hD y => by
    apply (TensorProduct.congr (.refl k (Z.space M)) u).injective
    apply (TensorProduct.rid k (Z.space M)).injective
    refine (LinearEquiv.congr_fun (Z.unionIso_unit D inferInstance _ hD) y).trans ?_
    simp
  ext y
  apply (Z.unionIso D₁).injective
  refine (LinearMap.congr_fun (Z.map_union h) y).trans ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hD h₀, TensorProduct.map_tmul, map_toCobordism,
    hD h₁]
  simp [TensorProduct.smul_tmul']

/-- The number of the empty manifold is `1`. -/
theorem value_of_isEmpty [IsEmpty P.space.W] : Z.value P hP = 1 := by
  let M := ColouredSurface.empty S T.fundamentalGroupEquiv
  have hs : ∀ e : P.graph.Stratum, False := fun e => isEmptyElim (P.graph.copy e).1
  obtain ⟨g, hg⟩ := Quotient.exists_rep M.mapClass
  obtain ⟨h, hh⟩ := Quotient.exists_rep P.mapClass
  let F : (P.toCobordism hP).Cylinder :=
    { toDiffeomorph := ⟨.equivOfIsEmpty (M.M × _) P.space.W, fun p => isEmptyElim p.1,
        isEmptyElim (α := P.space.W)⟩
      source_eq := isEmptyElim
      target_eq := isEmptyElim
      coupons_eq := Nat.eq_zero_of_not_pos fun h => hs (.inr ⟨0, h⟩)
      arc := ⟨fun a => isEmptyElim a.1, fun r => (hs (.inl r)).elim, fun a => isEmptyElim a.1,
        fun r => (hs (.inl r)).elim⟩
      arc_eq := fun a => isEmptyElim a.1
      framing_eq := fun a => isEmptyElim a.1
      mapClass_eq := ⟨⟨g, hg⟩, ⟨h, hh⟩, fun m => isEmptyElim m.1⟩
      colour_eq := fun {p} => isEmptyElim p.1.1
      iso_eq := fun {p} => isEmptyElim p.1.1
      source_colourIso := fun {p} => isEmptyElim p.1.1
      target_colourIso := fun {p} => isEmptyElim p.1.1 }
  rw [value, Z.map_cylinder F]
  exact LinearEquiv.apply_symm_apply _ _

/-- The number of a coloured graph in a closed manifold does not depend on the empty surfaces
between which it is a cobordism. -/
theorem unitIso_map {M N : ColouredSurface S T.fundamentalGroupEquiv} [hM : IsEmpty M.M]
    [hN : IsEmpty N.M] (a : M.EndIso P false) (b : N.EndIso P true) (y : Z.space M) :
    Z.unitIso N hN (Z.map ⟨P, a, b⟩ y) = Z.value P hP * Z.unitIso M hM y := by
  let O := ColouredSurface.empty S T.fundamentalGroupEquiv
  let E : ColouredXGraph S T.fundamentalGroupEquiv :=
    .ofXCobordism S _ (HQFT.Model.emptyX X x 2).cylinderCobordism
  have hE : IsEmpty E.space.W := inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × PEmpty))
  have hE' : (𝓡∂ (2 + 1)).boundary E.space.W = ∅ := eq_empty_of_isEmpty _
  let u := Z.unitIso O inferInstance
  have h := LinearMap.congr_fun (Z.map_union (ColouredCobordism.unionOfIsEmpty (hE := hE)
    (.ofIsEmpty O M) (.ofIsEmpty O N) (E.toCobordism hE') P a b (P.toCobordism hP).source
      (P.toCobordism hP).target)) (u.symm 1)
  have hD : ∀ (M : ColouredSurface S T.fundamentalGroupEquiv) [hM : IsEmpty M.M] y,
      Z.unionIso (.ofIsEmpty O M) y = y ⊗ₜ (Z.unitIso M hM).symm 1 := fun M hM y => by
    apply (TensorProduct.congr (.refl k (Z.space O)) (Z.unitIso M hM)).injective
    apply (TensorProduct.rid k (Z.space O)).injective
    refine (LinearEquiv.congr_fun (Z.unionIso_unit (.ofIsEmpty O M) hM _ rfl) y).trans ?_
    simp
  have h' : Z.value P hP • (u.symm 1 ⊗ₜ[k] (Z.unitIso N hN).symm 1) =
      u.symm 1 ⊗ₜ Z.map ⟨P, a, b⟩ ((Z.unitIso M hM).symm 1) := by
    rw [TensorProduct.smul_tmul', ← map_toCobordism, ← hD]
    refine h.trans ((congrArg (TensorProduct.map _ _) (hD M _)).trans ?_)
    rw [TensorProduct.map_tmul, map_toCobordism, value_of_isEmpty, one_smul]
  have h' : Z.value P hP = Z.unitIso N hN (Z.map ⟨P, a, b⟩ ((Z.unitIso M hM).symm 1)) := by
    simpa using congrArg (TensorProduct.lid k k ∘ TensorProduct.congr u (Z.unitIso N hN)) h'
  have hy : y = Z.unitIso M hM y • (Z.unitIso M hM).symm 1 := (Z.unitIso M hM).injective (by simp)
  conv_lhs => rw [hy, map_smul, map_smul, ← h', smul_eq_mul, mul_comm]

/-- Isomorphic graph HQFTs give the same numbers. -/
theorem value_eq_of_isoTheory (ρ : Z.Iso Z') : Z.value P hP = Z'.value P hP := by
  have h : (Z'.unitIso (.empty S _) inferInstance).symm 1 =
      ρ.app _ ((Z.unitIso (.empty S _) inferInstance).symm 1) := by
    rw [LinearEquiv.symm_apply_eq]
    exact ((LinearEquiv.congr_fun (ρ.app_unit _ _) _).trans (LinearEquiv.apply_symm_apply _ _)).symm
  rw [value, value, h]
  refine (LinearEquiv.congr_fun (ρ.app_unit _ _) _).symm.trans (congrArg (Z'.unitIso _ _) ?_)
  exact LinearMap.congr_fun (ρ.app_map _) _

end Value

/-! ### Spaces -/

omit [RightRigidCategory C] in
/-- An isomorphism of a surface without marked points is determined by its map. -/
theorem isoOnto_ext {φ : FundamentalGroup.Concat X x ≃* G} {M N : ColouredSurface S φ} {U : Set N.M}
    [IsEmpty M.marks] {f g : M.IsoOnto N U} (h : f.toFun = g.toFun) : f = g := by
  obtain ⟨⟨f, _, _, _, _, _, _, _, _, _⟩, c, _⟩ := f
  obtain ⟨⟨g, _, _, _, _, _, _, _, _, _⟩, d, _⟩ := g
  obtain rfl : f = g := h
  congr
  funext p a
  exact isEmptyElim a

/-- As for every TQFT, the spaces have finite dimension: here those of the surfaces without marked
points. -/
theorem finite_space (Z : FurtherTheory.GraphHQFT S T) (M : XManifold.{0} X x 2) :
    Module.Finite k (Z.space (.ofXManifold S _ M)) := by
  let W := M.cylinderCobordism
  let F := M.cylinderData
  let E := sumCobordismUnion W (cup W)
  let E' := sumCobordismUnion (cap W) W
  let a : M.XHomeomorph (zigzag₀ M).xBase₀ := F.base₀.trans (zigzagBot M).symm
  let b : M.XHomeomorph (zigzag₁ M).xBase₁ := F.base₁.trans (zigzagTop M).symm
  let c := ColouredCobordism.compositeOfXCobordism S T.fundamentalGroupEquiv (zigzag M) a (.refl _)
    (zigzagMiddle M) b (fun _ => rfl) F.base₀ F.base₁
    (fun m => ((zigzagBot M).toDiffeomorph.apply_symm_apply _).symm)
    fun m => ((zigzagTop M).toDiffeomorph.apply_symm_apply _).symm
  let e₀ := ColouredCobordism.disjointUnionOfXCobordism S T.fundamentalGroupEquiv E
    (transportUnion E.base₀ a.symm) E.base₁ (.refl _) (.refl _) (.refl _) (.refl _) a (.refl _)
    (fun m => a.toDiffeomorph.apply_symm_apply _) (fun m => a.toDiffeomorph.apply_symm_apply _)
    (fun m => rfl) fun m => rfl
  let e₁ := ColouredCobordism.disjointUnionOfXCobordism S T.fundamentalGroupEquiv E'
    (transportUnion E'.base₀ (zigzagMiddle M).symm) (transportUnion E'.base₁ b.symm) (.refl _)
    (.refl _) (.refl _) (.refl _) (zigzagMiddle M) b
    (fun m => (zigzagMiddle M).toDiffeomorph.apply_symm_apply _)
    (fun m => (zigzagMiddle M).toDiffeomorph.apply_symm_apply _)
    (fun m => b.toDiffeomorph.apply_symm_apply _) fun m => b.toDiffeomorph.apply_symm_apply _
  let D₀ := transportUnion E.base₀ a.symm
  let u := Z.unitIso (.ofXManifold S _ (cup W).xBase₀) (inferInstanceAs (IsEmpty PEmpty))
  let r := TensorProduct.congr (.refl k _) u ≪≫ₗ
    TensorProduct.rid k (Z.space (.ofXManifold S T.fundamentalGroupEquiv W.xBase₀))
  have hr : ∀ t, t = r t ⊗ₜ u.symm 1 := fun t => r.injective (by simp [r])
  have : ∀ N : XManifold.{0} X x 2,
      IsEmpty (ColouredSurface.ofXManifold S T.fundamentalGroupEquiv N).marks := fun N =>
    ⟨fun a => a.2⟩
  refine finite_of_elbows _ _ _ _ (Z.unionIso_assoc (.ofXManifold (capUnion M))
    (.ofXManifold (transportUnion E'.base₀ (zigzagMiddle M).symm)) (.ofXManifold (cupUnion M))
    (.ofXManifold E.base₁) (range_comp _ _).symm
    ((range_comp _ _).symm.trans (range_comp E.base₁.j (cupUnion M).i)) (range_comp _ _).symm
    (isoOnto_ext rfl) (isoOnto_ext rfl) (isoOnto_ext rfl))
    (Z.map (.ofXCobordism S _ (zigzag₀ M) a (.refl _)))
    (fun y => Z.map (.ofXCobordism S _ W (.refl _) (.refl _)) (r (Z.unionIso (.ofXManifold D₀) y)))
    (Z.map (.ofXCobordism S _ (cup W) (.refl _) (.refl _)) (u.symm 1)) (fun y => ?_)
    (Z.map (.ofXCobordism S _ (zigzag₁ M) (zigzagMiddle M) b)) _ _ _
    (fun w => LinearMap.congr_fun (Z.map_union e₁) w)
    (Z.unitIso _ (inferInstanceAs (IsEmpty PEmpty))) fun y => ?_
  · refine (LinearMap.congr_fun (Z.map_union e₀) y).trans ?_
    exact (congrArg (TensorProduct.map _ _) (hr _)).trans (TensorProduct.map_tmul _ _ _ _)
  · refine (LinearMap.congr_fun (Z.map_composite c) y).symm.trans ?_
    exact LinearMap.congr_fun (Z.map_cylinder (ColouredCobordism.cylinderOfXCobordism S _ F _ _
      (fun _ => rfl) fun _ => rfl)) y

/-! ### Isomorphisms -/

/-- Isomorphism is an equivalence relation of graph HQFTs. -/
theorem equivalence_iso :
    Equivalence fun Z Z' : FurtherTheory.GraphHQFT S T => Nonempty (Z.Iso Z') where
  refl Z := ⟨{
    app := fun M => .refl k (Z.space M)
    app_map := fun W => rfl
    app_tensor := fun D => by simp
    app_unit := fun M h => rfl }⟩
  symm := fun {Z Z'} ⟨ρ⟩ => ⟨{
    app := fun M => (ρ.app M).symm
    app_map := fun {M N} W => LinearMap.ext fun y => by
      obtain ⟨y, rfl⟩ := (ρ.app M).surjective y
      have := LinearMap.congr_fun (ρ.app_map W) y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this ⊢
      rw [← this, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    app_tensor := fun {M N L} D => by
      have := ρ.app_tensor D
      ext y
      obtain ⟨y, rfl⟩ := (ρ.app L).surjective y
      have := LinearEquiv.congr_fun (ρ.app_tensor D) y
      simp only [LinearEquiv.trans_apply] at this ⊢
      rw [this, LinearEquiv.symm_apply_apply, ← TensorProduct.congr_symm,
        LinearEquiv.symm_apply_apply]
    app_unit := fun M h => by
      ext y
      obtain ⟨y, rfl⟩ := (ρ.app M).surjective y
      have := LinearEquiv.congr_fun (ρ.app_unit M h) y
      simp only [LinearEquiv.trans_apply] at this ⊢
      rw [this, LinearEquiv.symm_apply_apply] }⟩
  trans := fun {Z Z' Z''} ⟨ρ⟩ ⟨σ⟩ => ⟨{
    app := fun M => ρ.app M ≪≫ₗ σ.app M
    app_map := fun {M N} W => LinearMap.ext fun y => by
      have h := LinearMap.congr_fun (ρ.app_map W) y
      have h' := LinearMap.congr_fun (σ.app_map W) (ρ.app M y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply] at h h' ⊢
      rw [h, h']
    app_tensor := fun {M N L} D => by
      rw [LinearEquiv.trans_assoc, σ.app_tensor, ← LinearEquiv.trans_assoc, ρ.app_tensor,
        LinearEquiv.trans_assoc, TensorProduct.congr_trans]
    app_unit := fun M h => by rw [LinearEquiv.trans_assoc, σ.app_unit, ρ.app_unit] }⟩

/-- A non-degenerate graph HQFT has at most one isomorphism to another one. -/
theorem subsingleton_iso {Z Z' : FurtherTheory.GraphHQFT S T} (h : Z.IsNondegenerate) :
    Subsingleton (Z.Iso Z') := by
  refine ⟨fun ρ σ => ?_⟩
  have key : ∀ M, ρ.app M = σ.app M := fun M => by
    have h₀ : ρ.app (.empty S _) = σ.app (.empty S _) := LinearEquiv.ext fun y =>
      (Z'.unitIso _ inferInstance).injective ((LinearEquiv.congr_fun (ρ.app_unit _ _) y).trans
        (LinearEquiv.congr_fun (σ.app_unit _ _) y).symm)
    have hM : ⊤ ≤ LinearMap.eqLocus (ρ.app M).toLinearMap (σ.app M).toLinearMap := by
      rw [← h M]
      refine iSup_le fun W => ?_
      rintro _ ⟨y, rfl⟩
      have hρ := LinearMap.congr_fun (ρ.app_map W) y
      rw [h₀] at hρ
      exact hρ.trans (LinearMap.congr_fun (σ.app_map W) y).symm
    exact LinearEquiv.ext fun y => hM trivial
  obtain ⟨a, _, _, _⟩ := ρ
  obtain ⟨b, _, _, _⟩ := σ
  obtain rfl : a = b := funext key
  rfl

/-! ### Examples -/

/-- A TQFT and a weight give a graph HQFT. -/
def ofTQFT (H : TQFT.{0} 2 k) (w : Weight S T.fundamentalGroupEquiv) :
    FurtherTheory.GraphHQFT S T where
  space M := H.space M.bare
  map W := w.total W.toColouredXGraph • W.tqftMap H
  map_same h := by
    rw [w.total_eq_of_sameMorphism h, ColouredCobordism.tqftMap_eq_of_sameMorphism H h]
  map_cylinder h := by rw [w.total_cylinder h, ColouredCobordism.tqftMap_cylinder H h, one_smul]
  map_composite h := by
    rw [w.total_composite h, ColouredCobordism.tqftMap_composite H h, LinearMap.smul_comp,
      LinearMap.comp_smul, smul_smul, mul_comm]
  unionIso D := H.tensorIso D.bare
  map_union h := by
    rw [w.total_union h, LinearMap.comp_smul, ColouredCobordism.tqftMap_union H h,
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul, LinearMap.smul_comp]
  unionIso_symm D := LinearEquiv.toLinearMap_injective
    (H.tensorIso_swap D.bare D.symm.bare (fun _ => rfl) fun _ => rfl)
  unionIso_assoc D₁ D₂ E₁ E₂ _ _ _ h₁ h₂ h₃ := LinearEquiv.toLinearMap_injective
    (H.tensorIso_assoc D₁.bare D₂.bare E₁.bare E₂.bare (fun m => congrArg (·.toFun m) h₁)
      (fun m => congrArg (·.toFun m) h₂) fun m => congrArg (·.toFun m) h₃)
  unitIso M hM := H.unitIso M.bare hM
  unionIso_unit {M _} D hN _ h := LinearEquiv.toLinearMap_injective
    ((H.tensorIso_unit_right D.bare hN (.refl M.bare) fun m => (congrArg (·.toFun m) h).symm).trans
      (LinearMap.ext fun y =>
        (LinearEquiv.symm_apply_eq _).2 (act_eq_refl H _ (fun _ => rfl) y).symm))

/-- Isomorphic TQFTs give isomorphic graph HQFTs. -/
def isoOfHom {H H' : TQFT.{0} 2 k} (f : HQFT.Hom H H') (hf : ∀ M, Function.Bijective (f.app M))
    (w : Weight S T.fundamentalGroupEquiv) : (ofTQFT H w).Iso (ofTQFT H' w) where
  app M := .ofBijective (f.app M.bare) (hf M.bare)
  app_map {M N} W := by
    refine LinearMap.ext fun y => ?_
    have h₀ := LinearMap.congr_fun (f.app_act W.source.toBase₀) y
    have h := LinearMap.congr_fun (f.app_τ W.bare) (H.act W.source.toBase₀ y)
    have h₁ := LinearMap.congr_fun (f.app_act W.target.toBase₁) (W.tqftMap H y)
    refine (map_smul (f.app N.bare) _ _).trans (congrArg (w.total W.toColouredXGraph • ·) ?_)
    apply (H'.act W.target.toBase₁).injective
    refine h₁.symm.trans ((congrArg (f.app _) (LinearEquiv.apply_symm_apply _ _)).trans ?_)
    exact h.trans ((congrArg (H'.τ W.bare) h₀).trans (LinearEquiv.apply_symm_apply _ _).symm)
  app_tensor D := LinearEquiv.toLinearMap_injective (f.app_tensor D.bare)
  app_unit M h := LinearEquiv.toLinearMap_injective (f.app_unit M.bare h)

/-- On cobordisms without graph it is the TQFT, as an HQFT over `X`. -/
theorem act_map_ofXCobordism (H : TQFT.{0} 2 k) (w : Weight S T.fundamentalGroupEquiv)
    (W : XCobordism.{0} X x 2) {M N : XManifold.{0} X x 2} (f : M.XHomeomorph W.xBase₀)
    (g : N.XHomeomorph W.xBase₁) (y : (ofTQFT H w).space (.ofXManifold S _ M)) :
    let H' := HQFT.pullback (ContinuousMap.const X PUnit.unit) rfl H
    H'.act g ((ofTQFT H w).map (.ofXCobordism S _ W f g) y) = H'.τ W (H'.act f y) := by
  have h : w.total (.ofXCobordism S _ W) = 1 := Finset.prod_of_isEmpty (ι := Fin 0) _
  refine (congrArg (fun c : k => H.act (ColouredCobordism.ofXCobordism S _ W f g).target.toBase₁
    (c • (ColouredCobordism.ofXCobordism S _ W f g).tqftMap H y)) h).trans ?_
  rw [one_smul]
  exact LinearEquiv.apply_symm_apply _ _

/-- It extends the TQFT, as an HQFT over `X`. -/
theorem extends_ofTQFT (H : TQFT.{0} 2 k) (w : Weight S T.fundamentalGroupEquiv) :
    (ofTQFT H w).Extends (HQFT.pullback (ContinuousMap.const X PUnit.unit) rfl H) := by
  refine ⟨fun _ => rfl, act_map_ofXCobordism H w, fun {M N L} D => ?_, fun M hM => ?_⟩
  · exact congrArg (H.tensorIso (ColouredSurface.DisjointUnion.ofXManifold (S := S)
      (φ := T.fundamentalGroupEquiv) D).bare ≪≫ₗ ·) TensorProduct.congr_refl_refl
  · exact rfl

/-- With the constant TQFT, a coloured graph in a closed manifold has the product of the weights of
its coupons as its number. -/
theorem value_ofTQFT (w : Weight S T.fundamentalGroupEquiv)
    (P : ColouredXGraph S T.fundamentalGroupEquiv) (hP) :
    (ofTQFT (HQFT.BasicSanity.scalarHQFT _ _ 2 k 1) w).value P hP = w.total P := by
  have h : ∀ a : k, (1 : kˣ) • (w.total P • ((1 : kˣ)⁻¹ • a)) = w.total P * a := fun a => by simp
  exact (h 1).trans (mul_one _)

/-- **The numbers depend on the colours**: there are a graph HQFT that extends an HQFT, and two
colourings of one `G`-graph with different numbers. -/
theorem exists_value_ne (h : 𝟙 (𝟙_ C) ≠ 0) : ∃ (Z : FurtherTheory.GraphHQFT S T)
    (H : HQFT.{0} X x 2 k) (P Q : ColouredXGraph S T.fundamentalGroupEquiv),
      Z.Extends H ∧ P.toXGraph = Q.toXGraph ∧ ∃ hP hQ, Z.value P hP ≠ Z.value Q hQ := by
  refine ⟨ofTQFT (HQFT.BasicSanity.scalarHQFT _ _ 2 k 1) (.isos S _), _, scalarCoupon S _ 1,
    scalarCoupon S _ 0, extends_ofTQFT _ _, rfl, boundary_scalarCoupon _ _ _,
    boundary_scalarCoupon _ _ _, ?_⟩
  have h₁ : (Weight.isos S T.fundamentalGroupEquiv).total (scalarCoupon S _ 1) = 1 := by
    refine (Fintype.prod_unique (ι := Fin 1) _).trans (if_pos fun _ p γ => ?_)
    change IsIso ((1 : k) • 𝟙 (𝟙_ C))
    rw [one_smul]
    infer_instance
  have h₀ : (Weight.isos S T.fundamentalGroupEquiv).total (scalarCoupon S _ 0) = 0 := by
    refine (Fintype.prod_unique (ι := Fin 1) _).trans (if_neg fun H => h ?_)
    obtain ⟨p, ⟨γ⟩⟩ := (scalarCoupon S T.fundamentalGroupEquiv 0).exists_track (.inr (0 : Fin 1))
    have := H (fun _ => rfl) p γ
    change IsIso ((0 : k) • 𝟙 (𝟙_ C)) at this
    exact (IsIso.hom_inv_id ((0 : k) • 𝟙 (𝟙_ C))).symm.trans
      ((congrArg (fun f : 𝟙_ C ⟶ 𝟙_ C => f ≫ inv ((0 : k) • 𝟙 (𝟙_ C))) (zero_smul k _)).trans
        Limits.zero_comp)
  rw [value_ofTQFT, value_ofTQFT, h₁, h₀]
  exact one_ne_zero

variable (k) in
/-- The TQFT that counts the ways to colour the components of a manifold by two colours. -/
def twoColours : TQFT.{0} 2 k :=
  HQFT.Model.coverHQFT (E := Bool) (.const _ PUnit.unit) (.of_discreteTopology _)
    (fun _ => inferInstance) k

variable (x) in
/-- Two tori with the constant map. -/
def twoTori : XManifold.{0} X x 2 :=
  { FieldTheoryResults.HQFTUnique.sumPointed DefectTQFT.SurfaceModel.torus DefectTQFT.SurfaceModel.torus with
    charMap := .const _ x
    charMap_basepoint := fun _ _ => rfl }

/-- The exchange of the two tori. -/
def exchange : (twoTori x).XHomeomorph (twoTori x) :=
  let F := DefectTQFT.SurfaceModel.torus
  { toDiffeomorph := Diffeomorph.sumComm (𝓡 2) F.M ∞ F.M
    isPreserving := FieldTheoryResults.HQFTUnique.isPreserving_sumElim
      (fun _ => (Diffeomorph.sumComm (𝓡 2) F.M ∞ F.M).mdifferentiable (by simp) _)
      (ManifoldOrientation.isPreserving_inr _ _) (ManifoldOrientation.isPreserving_inl _ _)
    image_basepoints := by
      have h : ∀ B : Set F.M, Sum.swap '' (Sum.inl '' B ∪ Sum.inr '' B) =
          (Sum.inl '' B ∪ Sum.inr '' B : Set (F.M ⊕ F.M)) := fun B => by
        rw [image_union, image_image, image_image]
        exact union_comm _ _
      exact h _
    charMap_comp := fun _ => rfl }

/-- The colouring of two tori by two colours. -/
def twoToriColouring : HQFT.Model.Lifts (E := Bool) (.const _ PUnit.unit)
    (.const (twoTori x).M PUnit.unit) :=
  ⟨⟨Sum.elim (fun _ => true) fun _ => false, by fun_prop⟩, fun _ => rfl⟩

/-- The identification of the space of a disjoint union with the tensor product depends on the
inclusions: it changes when two tori are exchanged. -/
theorem exists_unionIso_ne : ∃ (Z : FurtherTheory.GraphHQFT S T)
    (M N : ColouredSurface S T.fundamentalGroupEquiv) (D D' : M.DisjointUnion N M),
      IsEmpty N.M ∧ (∃ hM, D.i = .refl M hM) ∧ ∃ y, Z.unionIso D y ≠ Z.unionIso D' y := by
  let D := HQFT.BasicSanity.disjointUnionEmpty (twoTori x)
  let D' := transportUnion D exchange
  have : IsEmpty (ColouredSurface.ofXManifold S T.fundamentalGroupEquiv (twoTori x)).marks :=
    ⟨fun a => a.2⟩
  refine ⟨ofTQFT (twoColours k) (.legs S _ (fun _ _ => 1) rfl), .ofXManifold S _ (twoTori x),
    .ofXManifold S _ _, .ofXManifold D, .ofXManifold D', inferInstanceAs (IsEmpty PEmpty),
    ⟨eq_univ_of_forall fun m => ⟨m, rfl⟩, isoOnto_ext rfl⟩, Finsupp.single twoToriColouring 1,
    fun h => ?_⟩
  have h := (finsuppTensorFinsupp' k _ _).symm.injective h
  have h := Finsupp.single_left_injective one_ne_zero
    ((Finsupp.domLCongr_single _ _ _).symm.trans (h.trans (Finsupp.domLCongr_single _ _ _)))
  exact Bool.noConfusion (congrArg (fun b => b.1.1 (.inl (0 : Manifold.FlatTorus 2))) h)

/-- The map of a cobordism depends on the identification of its boundary: it changes when two tori
are exchanged. -/
theorem exists_map_ne : ∃ (Z : FurtherTheory.GraphHQFT S T) (M N : XManifold.{0} X x 2)
    (W : XCobordism.{0} X x 2) (f f' : M.XHomeomorph W.xBase₀) (g : N.XHomeomorph W.xBase₁),
      Z.map (.ofXCobordism S _ W f g) ≠ Z.map (.ofXCobordism S _ W f' g) := by
  let M := twoTori x
  let F := M.cylinderData
  let w : Weight S T.fundamentalGroupEquiv := .legs S _ (fun _ _ => 1) rfl
  let H : HQFT.{0} X x 2 k := HQFT.pullback (.const X PUnit.unit) rfl (twoColours k)
  refine ⟨ofTQFT (twoColours k) w, M, M, M.cylinderCobordism, F.base₀, exchange.trans F.base₀,
    F.base₁, fun h => ?_⟩
  let y : H.space M := Finsupp.single twoToriColouring 1
  have hF : ∀ z, H.τ M.cylinderCobordism (H.act F.base₀ z) = H.act F.base₁ z :=
    LinearMap.congr_fun (H.τ_cylinder F)
  have e : H.act F.base₁ y = H.act F.base₁ (H.act exchange y) := by
    have h₀ := act_map_ofXCobordism (twoColours k) w M.cylinderCobordism F.base₀ F.base₁
    have h₁ := act_map_ofXCobordism (twoColours k) w M.cylinderCobordism
      (exchange.trans F.base₀) F.base₁
    rw [h] at h₀
    rw [← hF, ← hF, act_act H exchange F.base₀ (exchange.trans F.base₀) fun _ => rfl]
    exact (h₀ y).symm.trans (h₁ y)
  have e := Finsupp.single_left_injective (one_ne_zero (α := k))
    (((H.act F.base₁).injective e).trans (HQFT.Model.coverAct_single _ _ _))
  exact Bool.noConfusion (congrArg (fun b => b.1.1 (.inl (0 : Manifold.FlatTorus 2))) e)

/-- **Non-example.**  There is a degenerate graph HQFT: exchanging the two colours is an
automorphism of it. -/
theorem exists_not_isNondegenerate : ∃ Z : FurtherTheory.GraphHQFT S T, ¬ Z.IsNondegenerate := by
  let w : Weight S T.fundamentalGroupEquiv := .legs S _ (fun _ _ => 1) rfl
  refine ⟨ofTQFT (twoColours k) w, fun h => ?_⟩
  let σ : Bool ≃ₜ Bool :=
    ⟨Equiv.boolNot, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  let f : HQFT.Hom (twoColours k) (twoColours k) :=
    HQFT.Model.deckHom (.const _ PUnit.unit) _ _ k σ fun _ => rfl
  have hσ : ∀ (M : XManifold.{0} PUnit.{1} PUnit.unit 2) a r, f.app M (Finsupp.single a r) =
      Finsupp.single (a.deck σ fun _ => rfl) r := HQFT.Model.coverDeck_single σ _
  have hf : ∀ M, Function.Involutive (f.app M) := fun M y => by
    refine LinearMap.congr_fun (f := f.app M ∘ₗ f.app M) (g := .id)
      (Finsupp.lhom_ext fun a r => ?_) y
    refine (congrArg (f.app M) (hσ M a r)).trans
      ((hσ M _ r).trans (congrArg (Finsupp.single · r) ?_))
    exact Subtype.ext (ContinuousMap.ext fun z => Bool.not_not (a.1 z))
  let M : ColouredSurface S T.fundamentalGroupEquiv :=
    .ofXManifold S _ (DefectTQFT.SurfaceModel.torusX x)
  let a : HQFT.Model.Lifts (E := Bool) (.const _ PUnit.unit) M.bare.charMap :=
    ⟨.const _ true, fun _ => rfl⟩
  have e := (subsingleton_iso h).elim (isoOfHom f (fun M => (hf M).bijective) w)
    (isoOfHom (𝟙 (twoColours k)) (fun _ => Function.bijective_id) w)
  have e := (hσ M.bare a 1).symm.trans (LinearEquiv.congr_fun (congrFun (congrArg Iso.app e) M)
    (Finsupp.single a 1))
  have e := Finsupp.single_left_injective (one_ne_zero (α := k)) e
  exact Bool.noConfusion (congrArg (fun a => a.1 (0 : Manifold.FlatTorus 2)) e)

/-- **Example.**  There is a non-degenerate graph HQFT, which gives the number `0` for a graph. -/
theorem exists_isNondegenerate : ∃ Z : FurtherTheory.GraphHQFT S T, Z.IsNondegenerate ∧
    ∃ (P : ColouredXGraph S T.fundamentalGroupEquiv) (h : _), Z.value P h = 0 := by
  let H : TQFT.{0} 2 k := HQFT.Model.vacuumHQFT _ _ 2 k
  let w : Weight S T.fundamentalGroupEquiv := .legs S _ (fun _ _ => 1) rfl
  refine ⟨ofTQFT H w, fun M => eq_top_iff.2 ?_, scalarCoupon S _ 1, boundary_scalarCoupon _ _ _, ?_⟩
  · rcases isEmpty_or_nonempty M.M with hM | hM
    · let V : XCobordism.{0} X x 2 := (HQFT.Model.emptyX X x 2).cylinderCobordism
      have hV : IsEmpty V.W := inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × PEmpty))
      have h₀ : IsEmpty V.base₀.M := inferInstanceAs (IsEmpty PEmpty)
      have h₁ : IsEmpty V.base₁.M := inferInstanceAs (IsEmpty PEmpty)
      have he : ∀ o, IsEmpty (endSurface (ColouredXGraph.ofXCobordism S T.fundamentalGroupEquiv
        V).space o).M := Bool.rec h₀ h₁
      let W : ColouredCobordism (.empty S T.fundamentalGroupEquiv) M :=
        ⟨_, .ofIsEmpty _ (.ofXCobordism S _ V) false, .ofIsEmpty _ _ true⟩
      refine le_trans ?_ (le_iSup (fun W => LinearMap.range ((ofTQFT H w).map W)) W)
      intro (y : HQFT.Model.VacuumSpace k M.M) _
      have hw : w.total W.toColouredXGraph = 1 := Finset.prod_of_isEmpty (ι := Fin 0) _
      refine ⟨Finsupp.single ⟨inferInstanceAs (IsEmpty PEmpty)⟩ (y ⟨hM⟩), ?_⟩
      have hy : y = Finsupp.single (⟨hM⟩ : PLift (IsEmpty M.M)) (y ⟨hM⟩) := Finsupp.ext fun i => by
        rw [Subsingleton.elim i ⟨hM⟩, Finsupp.single_eq_same]
      refine (congrArg (fun c : k => c • W.tqftMap H _) hw).trans ((one_smul k _).trans ?_)
      refine (LinearEquiv.symm_apply_eq _).2 ?_
      refine (congrArg (HQFT.Model.vacuumTau _ _ 2 k W.bare)
        (HQFT.Model.vacuumMap_single (K := k) _ _ ⟨h₀⟩ _)).trans ?_
      refine (HQFT.Model.vacuumTau_single k W.bare hV _ ⟨h₁⟩ _).trans ?_
      exact (HQFT.Model.vacuumMap_single (K := k) _ ⟨hM⟩ _ _).symm.trans
        (congrArg (H.act W.target.toBase₁) hy.symm)
    · have : Subsingleton ((ofTQFT H w).space M) := HQFT.Model.subsingleton_vacuumSpace k M.M
      exact fun y _ => Subsingleton.elim 0 y ▸ zero_mem _
  · let P : ColouredXGraph S T.fundamentalGroupEquiv := scalarCoupon S _ 1
    have : Nonempty P.bare.W := ⟨(P.graph.copy (.inr (0 : Fin 1))).1⟩
    have hτ : H.τ P.bare = 0 := HQFT.Model.vacuumHQFT_τ_of_nonempty PUnit.{1} PUnit.unit 2 k P.bare
    let W := P.toCobordism (boundary_scalarCoupon S T.fundamentalGroupEquiv 1)
    have hP : ∀ y, W.tqftMap H y = 0 := fun y =>
      (congrArg (H.act W.target.toBase₁).symm (LinearMap.congr_fun hτ _)).trans (map_zero _)
    let u := (ofTQFT H w).unitIso (.empty S _) inferInstance
    exact (congrArg (fun z => u (w.total P • z)) (hP _)).trans
      ((congrArg u (smul_zero (w.total P))).trans (map_zero u))

/-- **Example.**  There is a non-degenerate graph HQFT over a point for which the space of the torus
has dimension two.  So the images of several cobordisms span it, but that of no single one. -/
theorem exists_isNondegenerate_torus :
    ∃ Z : FurtherTheory.GraphHQFT pointLines pointTarget, Z.IsNondegenerate ∧
      Module.finrank ℚ (Z.space (.ofXManifold _ _ (DefectTQFT.SurfaceModel.torusX _))) = 2 ∧
        ∀ W : ColouredCobordism (.empty _ _) (.ofXManifold _ _ (DefectTQFT.SurfaceModel.torusX _)),
          LinearMap.range (Z.map W) ≠ ⊤ :=
  let ⟨Z, hZ, h⟩ := exists_isNondegenerate_finrank_eq_two id_pointLines_ne_zero
  ⟨Z, hZ, h _ (inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))) rfl⟩

/-! ### Graph extensions -/

/-- HQFTs are equal if they have equal spaces and agree in all else. -/
theorem hqft_ext {H H' : HQFT.{0} X x 2 k} (h : ∀ M, H.space M = H'.space M)
    (ha : ∀ {M N} (f : M.XHomeomorph N) y,
      (eqToIso (h N)).toLinearEquiv (H.act f y) = H'.act f ((eqToIso (h M)).toLinearEquiv y))
    (hτ : ∀ W y, (eqToIso (h _)).toLinearEquiv (H.τ W y) = H'.τ W ((eqToIso (h _)).toLinearEquiv y))
    (ht : ∀ {M N L} (D : M.DisjointUnion N L),
      H.tensorIso D ≪≫ₗ TensorProduct.congr (eqToIso (h M)).toLinearEquiv
        (eqToIso (h N)).toLinearEquiv = (eqToIso (h L)).toLinearEquiv ≪≫ₗ H'.tensorIso D)
    (hu : ∀ M hM, H.unitIso M hM = (eqToIso (h M)).toLinearEquiv ≪≫ₗ H'.unitIso M hM) : H = H' := by
  obtain ⟨s, a, τ, _, _, _, _, t, _, _, _, u, _, _, _, _, _, _, _⟩ := H
  obtain ⟨s', a', τ', _, _, _, _, t', _, _, _, u', _, _, _, _, _, _, _⟩ := H'
  obtain rfl : s = s' := funext h
  obtain rfl : @a = @a' := by
    funext M N f
    exact LinearEquiv.ext (ha f)
  obtain rfl : τ = τ' := funext fun W => LinearMap.ext (hτ W)
  obtain rfl : @t = @t' := by
    funext M N L D
    exact (congrArg (t D ≪≫ₗ ·) TensorProduct.congr_refl_refl.symm).trans (ht D)
  obtain rfl : u = u' := funext fun M => funext (hu M)
  rfl

/-- An X-homeomorphism acts as the cylinder with this identification of its incoming end. -/
theorem exists_act_eq {M N : XManifold.{0} X x 2} (g : M.XHomeomorph N) :
    ∃ (W : XCobordism.{0} X x 2) (e₀ : M.XHomeomorph W.xBase₀) (e₁ : N.XHomeomorph W.xBase₁),
      ∀ (H : HQFT.{0} X x 2 k) y, (H.act e₁).symm (H.τ W (H.act e₀ y)) = H.act g y := by
  refine ⟨N.cylinderCobordism, g, N.cylinderData.base₁, fun H y => ?_⟩
  have h := LinearMap.congr_fun (H.τ_cylinder N.cylinderData) (H.act g y)
  rw [LinearEquiv.symm_apply_eq]
  refine Eq.trans (congrArg _ ?_) h
  exact (act_eq_refl H N.cylinderData.base₀ (fun _ => rfl) _).symm

/-- **An HQFT is determined by a graph extension.** -/
theorem eq_of_extends {Z : FurtherTheory.GraphHQFT S T} {H H' : HQFT.{0} X x 2 k} (h : Z.Extends H)
    (h' : Z.Extends H') : H = H' := by
  obtain ⟨h, hm, ht, hu⟩ := h
  obtain ⟨h', hm', ht', hu'⟩ := h'
  have he : ∀ M y, (eqToIso (h' M)).toLinearEquiv y =
      (eqToIso ((h M).symm.trans (h' M))).toLinearEquiv ((eqToIso (h M)).toLinearEquiv y) := by
    have : ∀ {A B C : ModuleCat.{w} k} (p : A = B) (q : A = C) y, (eqToIso q).toLinearEquiv y =
        (eqToIso (p.symm.trans q)).toLinearEquiv ((eqToIso p).toLinearEquiv y) := by
      rintro _ _ _ rfl rfl y
      rfl
    exact fun M => this (h M) (h' M)
  let e (M) := (eqToIso ((h M).symm.trans (h' M))).toLinearEquiv
  have key : ∀ (W : XCobordism.{0} X x 2) {M N : XManifold.{0} X x 2} (f : M.XHomeomorph W.xBase₀)
      (g : N.XHomeomorph W.xBase₁) y, e N ((H.act g).symm (H.τ W (H.act f y))) =
        (H'.act g).symm (H'.τ W (H'.act f (e M y))) := by
    intro W M N f g y
    obtain ⟨y, rfl⟩ := (eqToIso (h M)).toLinearEquiv.surjective y
    rw [← hm, LinearEquiv.symm_apply_apply, ← he, ← he, ← hm', LinearEquiv.symm_apply_apply]
  refine hqft_ext (fun M => (h M).symm.trans (h' M)) (fun {M N} f y => ?_) (fun W y => ?_)
    (fun {M N L} D => ?_) fun M hM => ?_
  · obtain ⟨W, e₀, e₁, e⟩ := exists_act_eq (k := k) f
    rw [← e, ← e]
    exact key W e₀ e₁ y
  · have hs : ∀ (H : HQFT.{0} X x 2 k) y, (H.act (.refl W.xBase₁)).symm
        (H.τ W (H.act (.refl W.xBase₀) y)) = H.τ W y := fun H y => by
      rw [LinearEquiv.symm_apply_eq, act_eq_refl H _ fun _ => rfl, act_eq_refl H _ fun _ => rfl]
    rw [← hs H, ← hs H']
    exact key W (.refl _) (.refl _) y
  · ext y
    obtain ⟨y, rfl⟩ := (eqToIso (h L)).toLinearEquiv.surjective y
    have e := LinearEquiv.congr_fun (ht D) y
    have e' := LinearEquiv.congr_fun (ht' D) y
    simp only [LinearEquiv.trans_apply] at e e' ⊢
    rw [← he, ← e, ← e']
    generalize Z.unionIso (.ofXManifold D) y = z
    induction z with
    | zero => simp only [map_zero]
    | tmul y z => simp only [TensorProduct.congr_tmul, he]
    | add y z hy hz => simp only [map_add, hy, hz]
  · ext y
    obtain ⟨y, rfl⟩ := (eqToIso (h M)).toLinearEquiv.surjective y
    have e := LinearEquiv.congr_fun (hu M hM) y
    have e' := LinearEquiv.congr_fun (hu' M hM) y
    simp only [LinearEquiv.trans_apply] at e e' ⊢
    rw [← he, ← e, ← e']

/-- HQFTs with isomorphic graph extensions are isomorphic. -/
theorem exists_hom_of_extends {Z Z' : FurtherTheory.GraphHQFT S T} {H H' : HQFT.{0} X x 2 k}
    (h : Z.Extends H) (h' : Z'.Extends H') (ρ : Z.Iso Z') :
    ∃ f : HQFT.Hom H H', ∀ M, Function.Bijective (f.app M) := by
  obtain ⟨h, hm, ht, hu⟩ := h
  obtain ⟨h', hm', ht', hu'⟩ := h'
  let e (M) := (eqToIso (h M)).toLinearEquiv
  let e' (M) := (eqToIso (h' M)).toLinearEquiv
  let a (M) : H.space M ≃ₗ[k] H'.space M := (e M).symm ≪≫ₗ ρ.app _ ≪≫ₗ e' M
  have ha : ∀ M y, a M (e M y) = e' M (ρ.app _ y) := fun M y =>
    congrArg (fun y => e' M (ρ.app _ y)) ((e M).symm_apply_apply y)
  have key : ∀ (W : XCobordism.{0} X x 2) {M N : XManifold.{0} X x 2} (f : M.XHomeomorph W.xBase₀)
      (g : N.XHomeomorph W.xBase₁) y, a N ((H.act g).symm (H.τ W (H.act f y))) =
        (H'.act g).symm (H'.τ W (H'.act f (a M y))) := fun W M N f g y => by
    obtain ⟨y, rfl⟩ := (e M).surjective y
    rw [ha, ← hm', LinearEquiv.symm_apply_apply, ← hm, LinearEquiv.symm_apply_apply, ha]
    exact congrArg (e' N) (LinearMap.congr_fun (ρ.app_map _) y)
  refine ⟨⟨fun M => (a M).toLinearMap, fun {M N} g => ?_, fun {M N L} D => ?_, fun M hM => ?_,
    fun W => ?_⟩, fun M => (a M).bijective⟩
  · obtain ⟨W, e₀, e₁, h⟩ := exists_act_eq (k := k) g
    ext y
    have := key W e₀ e₁ y
    rw [h, h] at this
    exact this
  · ext y
    obtain ⟨y, rfl⟩ := (e L).surjective y
    have h₁ := LinearEquiv.congr_fun (ht D) y
    have h₂ := LinearEquiv.congr_fun (ht' D) (ρ.app _ y)
    have h₃ := LinearEquiv.congr_fun (ρ.app_tensor (.ofXManifold D)) y
    have h₄ : ∀ z, TensorProduct.congr (e' M) (e' N) (TensorProduct.congr (ρ.app _) (ρ.app _) z) =
        TensorProduct.map (a M).toLinearMap (a N).toLinearMap (TensorProduct.congr (e M) (e N) z) :=
      fun z => by
        induction z with
        | zero => simp only [map_zero]
        | tmul y z =>
          simp only [TensorProduct.congr_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, ha]
        | add y z hy hz => simp only [map_add, hy, hz]
    exact (congrArg (H'.tensorIso D) (ha L y)).trans (h₂.symm.trans
      ((congrArg (TensorProduct.congr (e' M) (e' N)) h₃).trans ((h₄ _).trans (congrArg _ h₁))))
  · ext y
    obtain ⟨y, rfl⟩ := (e M).surjective y
    have h₁ := LinearEquiv.congr_fun (hu M hM) y
    have h₂ := LinearEquiv.congr_fun (hu' M hM) (ρ.app _ y)
    have h₃ := LinearEquiv.congr_fun (ρ.app_unit _ hM) y
    exact (congrArg (H'.unitIso M hM) (ha M y)).trans (h₂.symm.trans (h₃.trans h₁))
  · ext y
    have hs : ∀ (H : HQFT.{0} X x 2 k) y, (H.act (.refl W.xBase₁)).symm
        (H.τ W (H.act (.refl W.xBase₀) y)) = H.τ W y := fun H y => by
      rw [LinearEquiv.symm_apply_eq, act_eq_refl H _ fun _ => rfl, act_eq_refl H _ fun _ => rfl]
    exact (congrArg _ (hs H y)).symm.trans ((key W (.refl _) (.refl _) y).trans (hs H' _))

end FurtherTheory.GraphHQFT.TheorySanity

end
