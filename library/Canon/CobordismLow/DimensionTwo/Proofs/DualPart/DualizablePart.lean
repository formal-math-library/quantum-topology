import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.AdjointablePart
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ObjectPart
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Truncation

/-!
# The largest part with duals of a symmetric monoidal complete 2-fold Segal space

The points of the part on adjointable morphisms whose vertices have dualizable images in its
truncation form a symmetric monoidal complete 2-fold Segal space with duals. Its objects are the
fully dualizable ones, and every natural map from an object with duals lands in it.

## Main results

* `CobordismLow.DimensionTwo.DualPart.isSymmetricMonoidal_truncation`
* `CobordismLow.DimensionTwo.DualPart.hasAdjointableEdges_map`
* `CobordismLow.DimensionTwo.DualPart.exists_dualPart`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow.DualLink
open HigherCat.NUpleSimplicialSpace (truncation objMap)

namespace CobordismLow.DimensionTwo.DualPart

variable {B C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The truncation of a symmetric monoidal 2-fold Segal space is symmetric monoidal. -/
theorem isSymmetricMonoidal_truncation (hB : IsSymmetricMonoidal B) :
    IsSymmetricMonoidal (B ⋙ truncation 1 1) := by
  refine ⟨fun m => ⟨fun i k => ?_, fun i k l => ?_⟩, fun m K => hB.2 m _⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have h : IsSegalSpace ((sliceFunctor (0 : Fin 2) (zeroIndex 2)).op ⋙ B.obj m) :=
      (hB.1 m).1 0 _
    rw [show sliceFunctor (0 : Fin 2) (zeroIndex 2) =
        sliceFunctor (0 : Fin 1) k ⋙ appendZeroFunctor 1 1 from
      Functor.pi_ext _ _ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at h
    exact h
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have h0 : ∀ (l : Fin 1 → SimplexCategory) (j : Fin 1),
        (freezeFunctor 0 k).obj l j = ⦋0⦌ :=
      fun _ j => by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl
    have : IsIso ((freezeFunctor (0 : Fin 1) k).map (toZero l)) := by
      have hs : ∀ j, Subsingleton ((freezeFunctor (0 : Fin 1) k).obj l j ⟶
          (freezeFunctor (0 : Fin 1) k).obj (zeroIndex 1) j) := fun j => by
        rw [h0, h0]; infer_instance
      rw [show (freezeFunctor (0 : Fin 1) k).map (toZero l) =
        (Pi.isoMk fun j => eqToIso ((h0 l j).trans (h0 _ j).symm)).hom from
        funext fun j => (hs j).elim _ _]
      infer_instance
    have : IsIso ((((freezeFunctor (0 : Fin 1) k).op ⋙ (B ⋙ truncation 1 1).obj m)).map
        (toZero l).op) :=
      inferInstanceAs (IsIso (((B ⋙ truncation 1 1).obj m).map
        ((freezeFunctor (0 : Fin 1) k).map (toZero l)).op))
    exact isWeakEquivalence_of_isIso
      ((((freezeFunctor (0 : Fin 1) k).op ⋙ (B ⋙ truncation 1 1).obj m)).map (toZero l).op)

/-- The index of the objects of the truncation. -/
abbrev truncIndex : Fin 2 → SimplexCategory :=
  (appendZeroFunctor 1 1).obj (zeroIndex 1)

/-- An object as an object of the truncation. -/
def truncObj {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {m : SegalGamma} (t : (T.obj m).Obj) :
    ((T ⋙ truncation 1 1).obj m).Obj :=
  ((T.obj m).map (toZero truncIndex).op).app (op ⦋0⦌) t

/-- The vertex of the index of the objects of the truncation. -/
def truncVertex : zeroIndex 2 ⟶ truncIndex :=
  fun j => SimplexCategory.const ⦋0⦌ (truncIndex j) 0

/-- Passing to the truncation is natural. -/
theorem truncObj_natural {S T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {m m' : SegalGamma}
    (φ : S.obj m ⟶ T.obj m') (t : (S.obj m).Obj) :
    (φ.app (op truncIndex)).app (op ⦋0⦌) (truncObj t) =
      truncObj ((φ.app (op (zeroIndex 2))).app (op ⦋0⦌) t) :=
  congrArg (fun k => k.app (op ⦋0⦌) t) (φ.naturality (toZero truncIndex).op)

/-- Every object of the truncation comes from an object. -/
theorem truncObj_map_truncVertex {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {m : SegalGamma}
    (x : ((T ⋙ truncation 1 1).obj m).Obj) :
    truncObj (((T.obj m).map truncVertex.op).app (op ⦋0⦌) x) = x := by
  have h : toZero truncIndex ≫ truncVertex = 𝟙 _ :=
    funext (Fin.forall_fin_two.2
      ⟨Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _⟩)
  refine (congrArg (fun k => k.app (op ⦋0⦌) x)
    (((T.obj m).map_comp truncVertex.op (toZero truncIndex).op).symm.trans
      (congrArg (T.obj m).map (congrArg Quiver.Hom.op h)))).trans ?_
  exact congrArg (fun k => k.app (op ⦋0⦌) x) ((T.obj m).map_id _)

/-- In the truncation of an object with duals every object is dualizable. -/
theorem isDualizable_of_hasDuals (hB : IsSymmetricMonoidal B) (hd : HasDuals B)
    (x : ((B ⋙ truncation 1 1).obj (1 : ℕ)).Obj) :
    IsDualizable (isSymmetricMonoidal_truncation hB) x := by
  refine (hasDuals_iff_forall_isDualizable _).1 ⟨?_, fun j hj hj' => absurd hj' (by omega)⟩ x
  have h := hd.1
  unfold AdmitsAdjoints at h ⊢
  rw [Slices.cells_one_truncation]
  exact h

/-- The images of an object with adjoints have adjointable edges. -/
theorem hasAdjointableEdges_map (hC : IsSymmetricMonoidalComplete C)
    (hB : HasAdjoints (B.obj (1 : ℕ))) (F : B ⟶ C) (m : SegalGamma)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) (b : ((B.obj m).obj K) _⦋0⦌) :
    HasAdjointableEdges C m K (((F.app m).app K).app (op ⦋0⦌) b) := by
  intro g v
  have e : edgeImage g v (((F.app m).app K).app (op ⦋0⦌) b) =
      mapPoint (cellsMap 1 (F.app (1 : ℕ))) (edgeImage g v b) := by
    unfold edgeImage
    refine (congrArg (((C.map g).app (op (cellIndex 1 0))).app (op ⦋0⦌))
      (congrArg (fun t => t.app (op ⦋0⦌) b) ((F.app m).naturality v.op)).symm).trans ?_
    exact (congrArg (fun t => (t.app (op (cellIndex 1 0))).app (op ⦋0⦌)
      (((B.obj m).map v.op).app (op ⦋0⦌) b)) (F.naturality g)).symm
  rw [e]
  refine ⟨Set.range (mapPoint (cellsMap 1 (F.app (1 : ℕ)))), ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨f, rfl⟩
  have path : ∀ (x : HoArrow (((B.obj (1 : ℕ)).cells 1) _⦋1⦌)), x.IsIso →
      SSet.π₀.mk (mapPoint (cellsMap 1 (F.app (1 : ℕ))) x.src) =
        SSet.π₀.mk (mapPoint (cellsMap 1 (F.app (1 : ℕ))) x.tgt) := fun x hx => by
    have h := π₀_eq_of_isIso_arrow (isCompleteSegalSpace_cells_row hC (1 : ℕ) (op ⦋1⦌)) _
      (hx.map ((cellsMap 1 (F.app (1 : ℕ))).app (op ⦋1⦌)))
    rw [HoArrow.src_map, HoArrow.tgt_map] at h
    exact h
  obtain ⟨⟨l, ω, hω, ⟨el, -, hls, hlt⟩, ⟨ef, hef, hfs, hft⟩⟩,
    ⟨r, ω', hω', ⟨ef', hef', hfs', hft'⟩, -⟩⟩ := hB 1 Nat.one_pos Nat.one_lt_two f
  refine ⟨⟨_, UnitCounitCell.map _ hω', ?_, _, (edgeOf_map _ ω' 2 3).symm⟩,
    ⟨_, UnitCounitCell.map _ hω, ?_, _, (edgeOf_map _ ω 1 2).symm⟩⟩
  · have h := path ef' hef'
    rw [hfs', hft'] at h
    exact (congrArg SSet.π₀.mk (edgeOf_map _ ω' 1 2)).trans h.symm
  · have h := path ef hef
    rw [hfs, hft] at h
    exact (congrArg SSet.π₀.mk (edgeOf_map _ ω 2 3)).trans h.symm

variable {D₁ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hD₁ : IsSymmetricMonoidalComplete D₁)

/-- The objects over `⟨m⟩` with dualizable images in the truncation. -/
def dualizableObjects (m : SegalGamma) : Set (D₁.obj m).Obj :=
  {t | ∀ g : @Quiver.Hom SegalGamma _ m (1 : ℕ),
    IsDualizable (Slices.isSymmetricMonoidalComplete_truncation hD₁).1
      (objMap ((D₁ ⋙ truncation 1 1).map g) (truncObj t))}

include hD₁ in
/-- The images of an object with duals have dualizable vertices. -/
theorem mem_dualizableObjects_map (hB : IsSymmetricMonoidal B) (hd : HasDuals B) (G : B ⟶ D₁)
    {m : SegalGamma} {K : (Fin 2 → SimplexCategory)ᵒᵖ} (b : ((B.obj m).obj K) _⦋0⦌)
    (v : zeroIndex 2 ⟶ K.unop) :
    ((D₁.obj m).map v.op).app (op ⦋0⦌) (((G.app m).app K).app (op ⦋0⦌) b) ∈
      dualizableObjects hD₁ m := by
  intro g
  have e := congrArg (fun t => t.app (op ⦋0⦌) b) ((G.app m).naturality v.op)
  refine Eq.mp (congrArg (IsDualizable _) ?_) (isDualizable_objMap
    (isSymmetricMonoidal_truncation hB) (Slices.isSymmetricMonoidalComplete_truncation hD₁).1
    (Functor.whiskerRight G (truncation 1 1))
    (isDualizable_of_hasDuals hB hd
      (objMap ((B ⋙ truncation 1 1).map g)
        (truncObj (((B.obj m).map v.op).app (op ⦋0⦌) b)))))
  refine (congrArg (fun t => (t.app (op truncIndex)).app (op ⦋0⦌)
    (truncObj (((B.obj m).map v.op).app (op ⦋0⦌) b))) (G.naturality g)).trans ?_
  exact congrArg (((D₁.map g).app (op truncIndex)).app (op ⦋0⦌))
    ((truncObj_natural (G.app m) _).trans (congrArg truncObj e))

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hD : IsSymmetricMonoidalComplete D)
  (ι : D ⟶ D₁) (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      ∀ v : zeroIndex 2 ⟶ K.unop,
        ((D₁.obj m).map v.op).app (op ⦋0⦌) z ∈ dualizableObjects hD₁ m)

include hD hι in
/-- The objects of the part on dualizable objects are dualizable in it. -/
theorem admitsAdjoints_delooping : AdmitsAdjoints 1 (deloopingSpace D) := by
  have hE := Slices.isSymmetricMonoidalComplete_truncation hD₁
  have hT := Slices.isSymmetricMonoidalComplete_truncation hD
  obtain ⟨D', ι', hD', hfull, hfaith, hmem, himage⟩ := exists_dualizableSub hE.1
  let κ : D ⋙ truncation 1 1 ⟶ D₁ ⋙ truncation 1 1 := Functor.whiskerRight ι (truncation 1 1)
  obtain ⟨G, hG⟩ := exists_hom_lift (ι := κ) (fun m K => (hι m _).1) ι' (fun m K b => by
    refine ((hι m _).2 _).2 fun v g => ?_
    let w : truncIndex ⟶ (appendZeroFunctor 1 1).obj K.unop := toZero truncIndex ≫ v
    let v₁ : zeroIndex 1 ⟶ K.unop := fun j => match j with | ⟨0, _⟩ => w 0
    have hw : w = (appendZeroFunctor 1 1).map v₁ :=
      funext (Fin.forall_fin_two.2
        ⟨rfl, SimplexCategory.isTerminalZero.hom_ext _ _⟩)
    refine Eq.mp (congrArg (IsDualizable hE.1) ?_)
      (hmem (((D'.map g).app (op (zeroIndex 1))).app (op ⦋0⦌)
        (((D'.obj m).map v₁.op).app (op ⦋0⦌) b)))
    refine (congrArg (fun t => (t.app (op (zeroIndex 1))).app (op ⦋0⦌)
      (((D'.obj m).map v₁.op).app (op ⦋0⦌) b)) (ι'.naturality g)).trans ?_
    refine congrArg ((((D₁ ⋙ truncation 1 1).map g).app (op (zeroIndex 1))).app (op ⦋0⦌)) ?_
    refine (congrArg (fun t => t.app (op ⦋0⦌) b) ((ι'.app m).naturality v₁.op)).trans ?_
    refine (congrArg (fun u => ((D₁.obj m).map u).app (op ⦋0⦌)
      (((ι'.app m).app K).app (op ⦋0⦌) b)) (congrArg Quiver.Hom.op hw.symm :
        ((appendZeroFunctor 1 1).map v₁).op = v.op ≫ (toZero truncIndex).op)).trans ?_
    exact congrArg (fun k => k.app (op ⦋0⦌) (((ι'.app m).app K).app (op ⦋0⦌) b))
      ((D₁.obj m).map_comp v.op (toZero truncIndex).op))
  have hall : ∀ x, IsDualizable hT.1 x := fun x => by
    have hx : IsDualizable hE.1 (objMap (κ.app (1 : ℕ)) x) := by
      have h := ((hι (1 : ℕ) (op truncIndex)).2 _).1 ⟨x, rfl⟩ truncVertex (𝟙 _)
      rw [(D₁ ⋙ truncation 1 1).map_id] at h
      exact Eq.mp (congrArg (IsDualizable hE.1)
        (truncObj_map_truncVertex (T := D₁) (objMap (κ.app (1 : ℕ)) x))) h
    obtain ⟨d, hd⟩ := himage _ hx
    refine Eq.mp (congrArg (IsDualizable hT.1) ?_) (isDualizable_objMap hD' hT.1 G
      (isDualizable_of_objMap hD' hE.1 ι' hfull hfaith himage (hmem d)))
    refine (hι (1 : ℕ) _).1.injective _ ?_
    exact (congrArg (fun t : D' ⟶ D₁ ⋙ truncation 1 1 => objMap (t.app (1 : ℕ)) d) hG).trans hd
  have h := ((hasDuals_iff_forall_isDualizable hT.1).2 hall).1
  unfold AdmitsAdjoints at h ⊢
  rwa [Slices.cells_one_truncation] at h

/-- A vertex of the index of a level of the cells. -/
abbrev levelVertex {k : ℕ} (i : Fin (k + 1)) : zeroIndex 2 ⟶ cellIndex k 0 := fun j => match j with
  | ⟨0, _⟩ => SimplexCategory.const ⦋0⦌ _ i
  | ⟨1, _⟩ => 𝟙 _

/-- A vertex of a point of a level of the cells. -/
abbrev cellVertex {k : ℕ} (z : levelPoint ((D₁.obj (1 : ℕ)).cells 1) k) (i : Fin (k + 1)) :
    (D₁.obj (1 : ℕ)).Obj :=
  ((D₁.obj (1 : ℕ)).map (levelVertex i).op).app (op ⦋0⦌) z

/-- The vertices of the image of a point under an operator are vertices of the point. -/
theorem cellVertex_levelMap {k l : ℕ} (θ : ⦋k⦌ ⟶ ⦋l⦌)
    (z : levelPoint ((D₁.obj (1 : ℕ)).cells 1) l) (i : Fin (k + 1)) :
    cellVertex (levelMap θ z) i = cellVertex z (θ.toOrderHom i) := by
  have h : levelVertex i ≫ (cellIndexFunctor 1 2).map
      ((θ, 𝟙 ⦋0⦌) : ((⦋k⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋l⦌, ⦋0⦌)) =
      levelVertex (θ.toOrderHom i) :=
    hom_two_ext (SimplexCategory.const_comp _ _ _) (Category.id_comp (𝟙 ⦋0⦌))
  refine Eq.trans ?_ (congrArg (fun u => ((D₁.obj (1 : ℕ)).map u).app (op ⦋0⦌) z)
    (congrArg Quiver.Hom.op h))
  exact (congrArg (fun t => t.app (op ⦋0⦌) z) ((D₁.obj (1 : ℕ)).map_comp
    ((cellIndexFunctor 1 2).map
      ((θ, 𝟙 ⦋0⦌) : ((⦋k⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋l⦌, ⦋0⦌))).op
    (levelVertex i).op)).symm

include hD₁ hι in
/-- An adjunction cell on an edge of the part lies in the part: its vertices are those of the
edge up to components. -/
theorem mem_range_of_isAdjunctionCell (f : levelPoint ((D.obj (1 : ℕ)).cells 1) 1)
    {z : levelPoint ((D₁.obj (1 : ℕ)).cells 1) 4}
    (hz : AdmitsAdjoints.IsAdjunctionCell ((D₁.obj (1 : ℕ)).cells 1) z) {p q : Fin 5}
    (e : SSet.π₀.mk (edgeOf ((D₁.obj (1 : ℕ)).cells 1) z p q) =
      SSet.π₀.mk (mapPoint (cellsMap 1 (ι.app (1 : ℕ))) f))
    (hcase : p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 3) :
    z ∈ Set.range (mapPoint (cellsMap 1 (ι.app (1 : ℕ)))) := by
  have congr' : ∀ {x y : (D₁.obj (1 : ℕ)).Obj}, SSet.π₀.mk x = SSet.π₀.mk y →
      x ∈ dualizableObjects hD₁ (1 : ℕ) → y ∈ dualizableObjects hD₁ (1 : ℕ) := fun h hx g =>
    (nonempty_hasRightDual_hoSymmMonoidal_iff _
      (π₀_mk_app_eq ((D₁.map g).app (op truncIndex))
        (π₀_mk_app_eq ((D₁.obj (1 : ℕ)).map (toZero truncIndex).op) h))).1 (hx g)
  have ends : ∀ i : Fin 2,
      cellVertex z ((SimplexCategory.mkOfLe p (p ⊔ q) le_sup_left).toOrderHom i) ∈
        dualizableObjects hD₁ (1 : ℕ) := fun i => by
    refine congr' ?_ (((hι _ _).2 _).1 ⟨f, rfl⟩ (levelVertex i))
    rw [← cellVertex_levelMap]
    exact (π₀_mk_app_eq ((D₁.obj (1 : ℕ)).map (levelVertex i).op) e).symm
  have hT := π₀_triangleOf_eq (isSegalSpace_cells_row hD₁ _)
    (isCompleteSegalSpace_cells_row hD₁ _ _) hz
  have tri : ∀ i : Fin 3, SSet.π₀.mk (cellVertex z (![0, 1, 2] i)) =
      SSet.π₀.mk (cellVertex z (![2, 3, 4] i)) := fun i => by
    have h := π₀_mk_app_eq ((D₁.obj (1 : ℕ)).map (levelVertex i).op) hT
    have e₁ := cellVertex_levelMap
      (SimplexCategory.mkOfLeComp (0 : Fin 5) 1 2 (by decide) (by decide)) z i
    have e₂ := cellVertex_levelMap
      (SimplexCategory.mkOfLeComp (2 : Fin 5) 3 4 (by decide) (by decide)) z i
    refine (congrArg SSet.π₀.mk (e₁.trans ?_)).symm.trans
      (h.trans (congrArg SSet.π₀.mk (e₂.trans ?_))) <;> fin_cases i <;> rfl
  have h12 : cellVertex z 1 ∈ dualizableObjects hD₁ (1 : ℕ) ∧
      cellVertex z 2 ∈ dualizableObjects hD₁ (1 : ℕ) := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ends 0, ends 1⟩
    · exact ⟨congr' (tri 1).symm (ends 1), ends 0⟩
  refine ((hι _ _).2 z).2 fun v => ?_
  let r : Fin 5 := (show ⦋0⦌ ⟶ ⦋4⦌ from v 0).toOrderHom 0
  rw [show v = levelVertex r from hom_two_ext (SimplexCategory.eq_const_of_zero (v 0))
    (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)]
  show cellVertex z r ∈ _
  exact (show ∀ i : Fin 5, cellVertex z i ∈ dualizableObjects hD₁ (1 : ℕ) from fun i =>
    match i with
    | ⟨0, _⟩ => congr' (tri 0).symm h12.2
    | ⟨1, _⟩ => h12.1
    | ⟨2, _⟩ => h12.2
    | ⟨3, _⟩ => congr' (tri 1) h12.1
    | ⟨4, _⟩ => congr' (tri 2) h12.2) r

include hD₁ hι in
/-- The part on dualizable objects has adjoints when the whole space has. -/
theorem admitsAdjointCells_part (hadj : AdmitsAdjointCells ((D₁.obj (1 : ℕ)).cells 1)) :
    AdmitsAdjointCells ((D.obj (1 : ℕ)).cells 1) := by
  let Y := (D₁.obj (1 : ℕ)).cells 1
  let ψ : (D.obj (1 : ℕ)).cells 1 ⟶ Y := cellsMap 1 (ι.app (1 : ℕ))
  refine admitsAdjointCells_of_componentInclusion (ψ := ψ) (fun _ _ => (hι _ _).1)
    (fun _ _ => (hD₁.2 (1 : ℕ)).2.1 _) (fun a l z hz => ?_) fun f => ?_
  · refine ((hι _ _).2 z).2 fun v => ?_
    let w : ⦋0⦌ ⟶ ⦋l⦌ := v 1
    let u : zeroIndex 2 ⟶ (cellIndexFunctor 1 2).obj (a.unop, ⦋0⦌) := fun j => match j with
      | ⟨0, _⟩ => v 0
      | ⟨1, _⟩ => 𝟙 _
    have hv : v = u ≫ (cellIndexFunctor 1 2).map
        ((𝟙 a.unop, SimplexCategory.const ⦋0⦌ ⦋l⦌ (w.toOrderHom 0)) :
          ((a.unop, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (a.unop, ⦋l⦌)) :=
      hom_two_ext (Category.comp_id (v 0)).symm
        (SimplexCategory.eq_const_of_zero w)
    have h := ((hι _ _).2 _).1 (hz (w.toOrderHom 0)) u
    rw [hv, op_comp, Functor.map_comp]
    exact h
  · obtain ⟨⟨ω, hω, hf⟩, ⟨ω', hω', hf'⟩⟩ := hadj (mapPoint ψ f)
    exact ⟨⟨ω, hω, hf, mem_range_of_isAdjunctionCell hD₁ ι hι f hω hf (.inl ⟨rfl, rfl⟩)⟩,
      ⟨ω', hω', hf', mem_range_of_isAdjunctionCell hD₁ ι hι f hω' hf' (.inr ⟨rfl, rfl⟩)⟩⟩

omit hD hι in
/-- **The largest part with duals.** It is symmetric monoidal and complete, has duals, its objects
are the fully dualizable ones, and every natural map from a symmetric monoidal object with duals
lands in it. -/
theorem exists_dualPart (hC : IsSymmetricMonoidalComplete C) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (ι : D ⟶ C),
      (∀ m K, IsComponentInclusion ((ι.app m).app K)) ∧
      IsSymmetricMonoidalComplete D ∧ HasDuals D ∧
      (∀ x : (C.obj (1 : ℕ)).Obj,
        x ∈ Set.range (((ι.app (1 : ℕ)).app (op (zeroIndex 2))).app (op ⦋0⦌)) ↔
          IsFullyDualizable C x) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (F : B ⟶ C), IsSymmetricMonoidal B →
        HasDuals B → ∀ m K b, ((F.app m).app K).app (op ⦋0⦌) b ∈
          Set.range (((ι.app m).app K).app (op ⦋0⦌)) := by
  obtain ⟨D₁, ι₁, hι₁, hD₁, hadj⟩ := exists_adjointablePart hC
  have hE := Slices.isSymmetricMonoidalComplete_truncation hD₁
  obtain ⟨D, ι₂, hι₂, hD⟩ := exists_objectPart hD₁ (dualizableObjects hD₁)
    (fun m x y h hx g => (nonempty_hasRightDual_hoSymmMonoidal_iff hE.1
      (π₀_mk_app_eq ((D₁.map g).app (op truncIndex))
        (π₀_mk_app_eq ((D₁.obj m).map (toZero truncIndex).op) h))).1 (hx g))
    (fun {m m'} g t ht g' => by
      have h := ht (g ≫ g')
      rw [(D₁ ⋙ truncation 1 1).map_comp] at h
      exact Eq.mp (congrArg (fun x => IsDualizable hE.1
        (objMap ((D₁ ⋙ truncation 1 1).map g') x)) (truncObj_natural (D₁.map g) t)) h)
    (fun m t ht g => isDualizable_objMap_of_segalMorphism hE.1 (fun β => by
      have h := ht β (𝟙 _)
      rw [(D₁ ⋙ truncation 1 1).map_id] at h
      exact Eq.mpr (congrArg (IsDualizable hE.1)
        (truncObj_natural (D₁.map (SegalGamma.segalMorphism m β)) t)) h) g)
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m K => (hD.2 m).2.1 K.unop
  have hι : ∀ m K, IsComponentInclusion (((ι₂ ≫ ι₁).app m).app K) := fun m K =>
    (hι₂ m K).1.comp (hι₁ m K).1
  have all : ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (F : B ⟶ C),
      IsSymmetricMonoidal B → HasDuals B → ∀ m K b, ((F.app m).app K).app (op ⦋0⦌) b ∈
        Set.range ((((ι₂ ≫ ι₁).app m).app K).app (op ⦋0⦌)) := by
    intro B F hB hd m K b
    obtain ⟨G, rfl⟩ := exists_hom_lift (fun m K => (hι₁ m K).1) F
      fun m K b => ((hι₁ m K).2 _).2 (hasAdjointableEdges_map hC hd.2 F m K b)
    obtain ⟨d, hd⟩ := ((hι₂ m K).2 _).2 fun v => mem_dualizableObjects_map hD₁ hB hd G b v
    exact ⟨d, congrArg (((ι₁.app m).app K).app (op ⦋0⦌)) hd⟩
  have hduals : HasDuals D := ⟨admitsAdjoints_delooping hD₁ hD ι₂ hι₂, fun j hj hj' => by
    obtain rfl : j = 1 := by omega
    exact AdmitsAdjointCells.admitsAdjoints (kD _)
      (admitsAdjointCells_part hD₁ ι₂ hι₂ hadj)⟩
  refine ⟨D, ι₂ ≫ ι₁, hι, hD, hduals, fun x => ⟨?_, ?_⟩, all⟩
  · rintro ⟨d, rfl⟩
    exact ⟨D, ι₂ ≫ ι₁, d, hD.1, hduals, isEquivalentObj_of_nonempty_edge _ ⟨SSet.Edge.id _⟩⟩
  · rintro ⟨B, F, b, hB, hd, he⟩
    exact ((hι _ _).mem_range_of_π₀_eq
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).1 he)).1
        (all B F hB hd _ _ b)

end CobordismLow.DimensionTwo.DualPart
