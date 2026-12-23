import Canon.CobordismSingularities.Structured.Suspension
import Canon.Lemmas.HigherCat.CoherentPairing
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.GammaSmashLeftUnit

/-!
# The adjunct of a strict map out of a product with the cube

A strict map out of the product of a diagram `A` with the cube, the boundary at the unit, gives a
natural map of `A` to the looping at the unit of the target: a simplex goes to the restriction of
the map to the looped cell over it.

## Main definitions

* `CobordismSingularities.CubeAdjunct.loopingDiagram e C`: the looping, its directions renumbered.
* `CobordismSingularities.CubeAdjunct.adjunct e C α`: the natural map into it.

## Main results

* `CobordismSingularities.CubeAdjunct.adjunct_app_cell`: a cell in multi-index `(0, …, 0)` goes to
  the restriction of the map along the closed cell that it gives.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace CobordismSingularities.CubeAdjunct

/-- A restriction of a strict map along pairings is natural. -/
theorem restrict_ofNatTrans_natural {D : Type} [SmallCategory D] {F F' H H' G G' : D ⥤ SSet.{u}}
    {S S' : SSet.{u}} (ι : ∀ d, F.obj d ⊗ S ⟶ H.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ H.map f)
    (ι' : ∀ d, F'.obj d ⊗ S' ⟶ H'.obj d)
    (hι' : ∀ (d d' : D) (f : d ⟶ d'), F'.map f ▷ S' ≫ ι' d' = ι' d ≫ H'.map f)
    (v : F' ⟶ F) (a : S ⟶ S') (w : H ⟶ H') (β : G ⟶ G') (α : H ⟶ G) (α' : H' ⟶ G')
    (hw : ∀ d, F'.obj d ◁ a ≫ ι' d = v.app d ▷ S ≫ ι d ≫ w.app d) (hα : w ≫ α' = α ≫ β) :
    a ≫ coherentNat.restrict ι' hι' (coherentNat.ofNatTrans α') =
      coherentNat.restrict ι hι (coherentNat.ofNatTrans α) ≫
        coherentNat.precomp v G ≫ coherentNat.postcomp F' β := by
  ext Δ s
  refine Subtype.ext (funext fun r => funext fun σ => ?_)
  ext L ⟨z, t, p⟩
  have h1 : (SSet.yonedaEquiv.symm (a.app Δ s) : _ ⟶ S') = SSet.yonedaEquiv.symm s ≫ a :=
    SSet.yonedaEquiv_symm_comp s a |>.symm
  show (α'.app σ.right).app L ((H'.map σ.hom).app L ((ι' σ.left).app L
      (z, (SSet.yonedaEquiv.symm (a.app Δ s)).app L p))) =
    (β.app σ.right).app L ((α.app σ.right).app L ((H.map σ.hom).app L ((ι σ.left).app L
      ((v.app σ.left).app L z, (SSet.yonedaEquiv.symm s).app L p))))
  rw [h1]
  let y := (ι σ.left).app L ((v.app σ.left).app L z, (SSet.yonedaEquiv.symm s).app L p)
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (hw σ.left) L)
    ((z, (SSet.yonedaEquiv.symm s).app L p) : _ × _)
  refine (congrArg (fun x => (α'.app σ.right).app L ((H'.map σ.hom).app L x)) h2).trans ?_
  refine (congrArg ((α'.app σ.right).app L)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (w.naturality σ.hom) L) y).symm).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hα σ.right) L)
    ((H.map σ.hom).app L y)

/-- At a vertex at which a pairing is a map `w` of diagrams a restriction is precomposition
with `w`. -/
theorem restrict_app_eq_precomp {D : Type} [SmallCategory D] {F H G : D ⥤ SSet.{u}}
    {S : SSet.{u}} (ι : ∀ d, F.obj d ⊗ S ⟶ H.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ H.map f) (w : F ⟶ H)
    (Z : coherentNat H G _⦋0⦌) (s : S _⦋0⦌)
    (hs : ∀ (d : D) (L : SimplexCategoryᵒᵖ) (x : (F.obj d).obj L),
      (ι d).app L (x, S.map (L.unop.const ⦋0⦌ 0).op s) = (w.app d).app L x) :
    (coherentNat.restrict ι hι Z).app (op ⦋0⦌) s = (coherentNat.precomp w G).app _ Z := by
  refine Subtype.ext ((coherentNat.restrict_app_vertex ι hι Z s).trans ?_)
  funext r σ
  refine congrArg (· ≫ Z.1 r σ) (NatTrans.ext (funext fun L => ?_))
  ext x
  exact Prod.ext (hs σ.left L x.1) rfl

variable {n k m : ℕ} (e : k + m = n)

/-- The renumbering of the directions that are not looped. -/
abbrev renumber : (Fin m → SimplexCategory) ⥤ (Fin (n - k) → SimplexCategory) :=
  Functor.pi' fun j => Pi.eval (fun _ => SimplexCategory) (j.cast (by omega))

/-- The looped cell over a multi-index of the last directions. -/
abbrev cellOf (K : Fin m → SimplexCategory) : Fin n → SimplexCategory :=
  loopCell k ((renumber e).obj K)

/-- The last entries of the looped cell over `K` are those of `K`. -/
theorem lastDirections_cellOf (K : Fin m → SimplexCategory) :
    (lastDirections e).obj (cellOf e K) = K := by
  funext j
  show cellOf e K (lastDirection e j) = K j
  refine (dif_neg (by simp [lastDirection])).trans (congrArg K (Fin.ext ?_))
  simp [lastDirection]

/-- The last components of a map into the looped cell. -/
def lastMap {K : Fin m → SimplexCategory} {l : Fin n → SimplexCategory} (φ : l ⟶ cellOf e K) :
    (lastDirections e).obj l ⟶ K :=
  (lastDirections e).map φ ≫ eqToHom (lastDirections_cellOf e K)

/-- Changes of name keep the vertices. -/
theorem eqToHom_val {a b : SimplexCategory} (q : a = b) (x : Fin (a.len + 1)) :
    ((eqToHom q).toOrderHom x).val = x.val := by
  subst q
  rfl

/-- The last components keep the vertices. -/
theorem lastMap_val {K : Fin m → SimplexCategory} {l : Fin n → SimplexCategory}
    (φ : l ⟶ cellOf e K) (j : Fin m) (x) :
    ((lastMap e φ j).toOrderHom x).val = ((φ (lastDirection e j)).toOrderHom x).val := by
  show (((eqToHom (lastDirections_cellOf e K) : _ ⟶ K) j).toOrderHom _).val = _
  rw [Functor.eqToHom_proj]
  exact eqToHom_val _ _

/-- The last components are natural. -/
theorem lastMap_comp {K : Fin m → SimplexCategory} {l l' : Fin n → SimplexCategory}
    (w : l' ⟶ l) (φ : l ⟶ cellOf e K) :
    lastMap e (w ≫ φ) = (lastDirections e).map w ≫ lastMap e φ := by
  simp [lastMap]

/-- The last components of a map followed by a map of the last entries. -/
theorem lastMap_loopCellHom {K K' : Fin m → SimplexCategory} (v : K ⟶ K')
    {l : Fin n → SimplexCategory} (φ : l ⟶ cellOf e K) :
    lastMap e (φ ≫ loopCellHom k ((renumber e).map v)) = lastMap e φ ≫ v := by
  funext j
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
  refine (lastMap_val e _ j x).trans ?_
  show ((loopCellHom k ((renumber e).map v) (lastDirection e j)).toOrderHom
      ((φ (lastDirection e j)).toOrderHom x)).val =
    ((v j).toOrderHom ((lastMap e φ j).toOrderHom x)).val
  rw [loopCellHom, dif_neg (by simp [lastDirection])]
  refine (eqToHom_val _ _).trans ?_
  have key : ∀ (j' : Fin m), j' = j → ∀ (y : Fin ((K j').len + 1)) (z : Fin ((K j).len + 1)),
      y.val = z.val → ((v j').toOrderHom y).val = ((v j).toOrderHom z).val := by
    rintro _ rfl y z h
    rw [Fin.ext h]
  exact key _ (Fin.ext (by simp [lastDirection])) _ _
    ((eqToHom_val _ _).trans (lastMap_val e φ j x).symm)

/-- The map of the looped cell over `K` to the cube. -/
def toCube (K : Fin m → SimplexCategory) : cellOf e K ⟶ morphismIndex n k :=
  fun d => if h : d.val < k then eqToHom ((dif_pos h).trans (morphismIndex_of_lt h).symm)
    else SimplexCategory.const _ _ 0

/-- On the looped boundary exactly when it is after mapping to the cube. -/
theorem looped_comp_toCube {K : Fin m → SimplexCategory} ⦃l : Fin n → SimplexCategory⦄
    (φ : l ⟶ cellOf e K) : (UnitPart.looped k (morphismIndex n k)).Mem (φ ≫ toCube e K) ↔
      (UnitPart.looped k (cellOf e K)).Mem φ := by
  refine exists_congr fun d => and_congr_right fun hd => ?_
  have hv : ∀ x, ((toCube e K d).toOrderHom x).val = x.val := fun x => by
    rw [toCube, dif_pos hd]
    exact eqToHom_val _ x
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(φ d).toOrderHom 0, fun x => Fin.ext ((hv _).symm.trans
      ((congrArg Fin.val ((ha x).trans (ha 0).symm)).trans (hv _)))⟩
  · rintro ⟨a, ha⟩
    exact ⟨(toCube e K d).toOrderHom a, fun x => congrArg (toCube e K d).toOrderHom (ha x)⟩

/-- The map to the cube is natural. -/
theorem loopCellHom_toCube {K K' : Fin m → SimplexCategory} (v : K ⟶ K') :
    loopCellHom k ((renumber e).map v) ≫ toCube e K' = toCube e K := by
  funext d
  show loopCellHom k _ d ≫ toCube e K' d = toCube e K d
  by_cases h : d.val < k
  · simp only [loopCellHom, toCube, dif_pos h]
    exact eqToHom_trans _ _
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    have h0 : ∀ y : Fin ((morphismIndex n k d).len + 1), y.val = 0 := fun y => Nat.lt_one_iff.1
      (lt_of_lt_of_eq y.isLt (congrArg (fun t : SimplexCategory => t.len + 1)
        (morphismIndex_of_le (Nat.le_of_not_lt h))))
    exact (h0 _).trans (h0 _).symm

/-- Smashing as an isomorphic functor. -/
abbrev smashIso : SegalGamma.smashRight ≅ smashUnital :=
  SegalGamma.smashRight.isoCopyObj _ fun j => eqToIso (smashUnital_obj_eq j)

/-- The morphism `⟨q⟩ ⟶ ⟨p⟩ ∧ ⟨q⟩` at the element `j` of `⟨p⟩`. -/
def spot (q p : SegalGamma) (j : Fin (Nat.succ p)) : q ⟶ (smashUnital.obj q).obj p :=
  SegalGamma.oneSmashRightIso.inv.app q ≫
    (SegalGamma.smashRight.obj q).map (SegalGamma.ofFun (m := 1) fun _ => j) ≫
      (smashIso.hom.app q).app p

/-- The spots move with the maps of the first factor. -/
theorem spot_map {q p p' : SegalGamma} (g : p ⟶ p') (j : Fin (Nat.succ p)) :
    spot q p j ≫ (smashUnital.obj q).map g = spot q p' (g.hom.toFun j) := by
  have h : SegalGamma.ofFun (m := 1) (fun _ => g.hom.toFun j) =
      SegalGamma.ofFun (m := 1) (fun _ => j) ≫ g := SegalGamma.hom_ext fun t => by
    induction t using Fin.cases with
    | zero => exact g.hom.map_point.symm
    | succ t => rfl
  rw [spot, spot, h, Functor.map_comp]
  simp only [Category.assoc, (smashIso.hom.app q).naturality g]

/-- The spots are natural in the second factor. -/
theorem spot_natural {q q' : SegalGamma} (g : q ⟶ q') (p : SegalGamma) (j : Fin (Nat.succ p)) :
    g ≫ spot q' p j = spot q p j ≫ (smashUnital.map g).app p := by
  let u := SegalGamma.ofFun (m := 1) fun _ => j
  have h₁ : g ≫ SegalGamma.oneSmashRightIso.inv.app q' =
      SegalGamma.oneSmashRightIso.inv.app q ≫ (SegalGamma.smashRight.map g).app (1 : ℕ) :=
    SegalGamma.oneSmashRightIso.inv.naturality g
  have h₂ : (SegalGamma.smashRight.map g).app (1 : ℕ) ≫ (SegalGamma.smashRight.obj q').map u =
      (SegalGamma.smashRight.obj q).map u ≫ (SegalGamma.smashRight.map g).app p :=
    ((SegalGamma.smashRight.map g).naturality u).symm
  have h₃ : (SegalGamma.smashRight.map g).app p ≫ (smashIso.hom.app q').app p =
      (smashIso.hom.app q).app p ≫ (smashUnital.map g).app p :=
    NatTrans.congr_app (smashIso.hom.naturality g) p
  simp only [spot, Category.assoc]
  rw [reassoc_of% h₁]
  erw [reassoc_of% h₂]
  rw [h₃]

/-- The spot at the base point is the zero morphism. -/
theorem spot_zero (q p : SegalGamma) :
    spot q p 0 = SegalGamma.ofFun (m := q) fun _ => 0 := by
  let a : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun fun _ => 0
  let b : @Quiver.Hom SegalGamma _ (0 : ℕ) p := SegalGamma.ofFun fun i => i.elim0
  have h : SegalGamma.ofFun (m := 1) (m' := p) (fun _ => 0) = a ≫ b :=
    SegalGamma.hom_ext fun t => by induction t using Fin.cases <;> rfl
  have hz : (SegalGamma.smashRight.obj q).obj (0 : ℕ) = (0 : ℕ) := Nat.zero_mul q
  rw [spot, h, Functor.map_comp]
  simp only [Category.assoc]
  have key : ∀ {x z y : SegalGamma} (_ : z = (0 : ℕ)) (a : x ⟶ z) (b : z ⟶ y),
      a ≫ b = SegalGamma.ofFun (m := x) (m' := y) fun _ => 0 := by
    rintro x _ y rfl a b
    refine SegalGamma.hom_ext fun t => ?_
    show b.hom.toFun (a.hom.toFun t) = _
    rw [Subsingleton.elim (α := Fin 1) (a.hom.toFun t) 0, b.hom.map_point]
    induction t using Fin.cases <;> rfl
  rw [← Category.assoc]
  exact key hz _ _

/-- Followed by the map to the base point every spot is the one at the base point. -/
theorem spot_toBasePoint (q p : SegalGamma) (j : Fin (Nat.succ p)) :
    spot q p j ≫ toBasePoint _ = spot q p 0 := by
  rw [spot_zero]
  refine SegalGamma.hom_ext fun t => ?_
  show (toBasePoint _).hom.toFun _ = _
  rw [toBasePoint_toFun]
  induction t using Fin.cases <;> rfl

/-- At the smashing with `⟨1⟩` a spot is the morphism out of `⟨1⟩` at its element. -/
theorem spot_one (p : SegalGamma) (j : Fin (Nat.succ p)) :
    spot (1 : ℕ) p j = SegalGamma.ofFun (m := 1) fun _ => j := by
  have h1 : @Eq SegalGamma (1 : ℕ) ((SegalGamma.smashRight.flip.obj (1 : ℕ)).obj (1 : ℕ)) :=
    (Nat.one_mul 1).symm
  have hinv : SegalGamma.oneSmashRightIso.inv.app (1 : ℕ) = eqToHom h1 := by
    rw [← cancel_epi (SegalGamma.oneSmashRightIso.hom.app (1 : ℕ)), Iso.hom_inv_id_app]
    refine SegalGamma.hom_ext fun x => Fin.ext ?_
    show x.val = ((eqToHom h1).hom.toFun
      ((SegalGamma.oneSmashRightIso.hom.app (1 : ℕ)).hom.toFun x)).val
    exact ((SegalGamma.eqToHom_hom_toFun_val h1 _).trans
      (SegalGamma.oneSmashRightIso_hom_app_hom_toFun_val 1 x)).symm
  have hmap : (SegalGamma.smashRight.obj (1 : ℕ)).map
        (SegalGamma.ofFun (m := 1) (m' := p) fun _ => j) =
      eqToHom (Functor.congr_obj SegalGamma.smashRight_obj_one _) ≫
        SegalGamma.ofFun (m := 1) (m' := p) (fun _ => j) ≫
          eqToHom (Functor.congr_obj SegalGamma.smashRight_obj_one _).symm :=
    Functor.congr_hom SegalGamma.smashRight_obj_one _
  show _ ≫ _ ≫ (eqToIso (smashUnital_obj_eq 1)).hom.app p = _
  rw [hinv, hmap, eqToIso.hom, eqToHom_app]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

variable (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

/-- The looped cell over an index. -/
abbrev cellsAt (Y : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  pointedCellDiagram.{u} (UnitPart.looped k (cellOf e Y.2.unop))

/-- Smashing the labels with those of an index. -/
abbrev smashLabels (q : SegalGamma) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SegalGamma × (Fin n → SimplexCategory)ᵒᵖ :=
  (smashUnital.obj q).prod (𝟭 _)

/-- A cell of the looped cell over `Y` and a simplex of `A` at `Y` give one of the product with
the cube at the smashed label. -/
def pairing (Y : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ)
    (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    (cellsAt e Y).obj X ⊗ A.obj Y ⟶
      (smashLabels Y.1 ⋙ cubeProductUnitOnBoundary e A).obj X where
  app L := ↾fun s : ((cellsAt e Y).obj X).obj L × (A.obj Y).obj L =>
    (⟨(s.1.down.1.1 ≫ toCube e Y.2.unop,
      (A.map (Prod.mkHom (spot Y.1 X.1 s.1.down.1.2) (lastMap e s.1.down.1.1).op :
        Y ⟶ ((smashUnital.obj Y.1).obj X.1, op ((lastDirections e).obj X.2.unop)))).app L s.2),
      fun h => by
        have hj := s.1.down.2 ((looped_comp_toCube e _).1 h)
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp _ _).symm L) s.2).trans
          (congrArg (fun t => (A.map t).app L s.2) (Prod.ext ?_ (Category.comp_id _)))
        exact (spot_toBasePoint _ _ _).trans (congrArg (spot _ _) hj.symm)⟩ :
      (pointedProductObj (UnitPart.looped k (morphismIndex n k)) (inLastDirections e A)
        ((smashLabels Y.1).obj X)).obj L)
  naturality L L' θ := ConcreteCategory.hom_ext _ _ fun s => by
    exact Subtype.ext (Prod.ext rfl (NatTrans.naturality_apply
      (A.map (Prod.mkHom (spot Y.1 X.1 s.1.down.1.2) (lastMap e s.1.down.1.1).op :
        Y ⟶ ((smashUnital.obj Y.1).obj X.1, op ((lastDirections e).obj X.2.unop)))) θ s.2 :))

/-- The pairing is natural. -/
theorem pairing_natural (Y : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ)
    (X X' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : X ⟶ X') :
    (cellsAt e Y).map f ▷ A.obj Y ≫ pairing e A Y X' =
      pairing e A Y X ≫ (smashLabels Y.1 ⋙ cubeProductUnitOnBoundary e A).map f := by
  refine NatTrans.ext (funext fun L => ?_)
  ext ⟨⟨⟨⟨φ, j⟩, hj⟩⟩, a⟩
  classical
  refine Subtype.ext (Prod.ext (Category.assoc _ _ _) ?_)
  let F := inLastDirections e A
  let g := (smashLabels Y.1).map f
  let h : Y ⟶ ((smashUnital.obj Y.1).obj X.1, op ((lastDirections e).obj X.2.unop)) :=
    Prod.mkHom (spot Y.1 X.1 j) (lastMap e φ).op
  have hh : h ≫ (Functor.prod (𝟭 SegalGamma) (lastDirections e).op).map g =
      Prod.mkHom (spot Y.1 X'.1 (f.1.hom.toFun j)) (lastMap e (f.2.unop ≫ φ)).op :=
    Prod.ext (spot_map f.1 j) (congrArg Quiver.Hom.op (lastMap_comp e f.2.unop φ).symm)
  have e1 : (F.map g).app L ((A.map h).app L a) =
      (A.map (Prod.mkHom (spot Y.1 X'.1 (f.1.hom.toFun j)) (lastMap e (f.2.unop ≫ φ)).op :
        Y ⟶ ((smashUnital.obj Y.1).obj X'.1, op ((lastDirections e).obj X'.2.unop)))).app L a :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp _ _).symm L) a).trans
      (congrArg (fun t => (A.map t).app L a) hh)
  show (A.map (Prod.mkHom (spot Y.1 X'.1 (if (UnitPart.looped k (cellOf e Y.2.unop)).Mem
      (f.2.unop ≫ φ) then 0 else f.1.hom.toFun j)) (lastMap e (f.2.unop ≫ φ)).op :
        Y ⟶ ((smashUnital.obj Y.1).obj X'.1, op ((lastDirections e).obj X'.2.unop)))).app L a =
    pointedProductStep (UnitPart.looped k (morphismIndex n k)) F g (φ ≫ toCube e Y.2.unop) L
      ((A.map h).app L a)
  have hiff : (UnitPart.looped k (morphismIndex n k)).Mem
      (g.2.unop ≫ φ ≫ toCube e Y.2.unop) ↔
      (UnitPart.looped k (cellOf e Y.2.unop)).Mem (f.2.unop ≫ φ) := by
    rw [← looped_comp_toCube e (f.2.unop ≫ φ), Category.assoc]
    rfl
  by_cases hm : (UnitPart.looped k (cellOf e Y.2.unop)).Mem (f.2.unop ≫ φ)
  · rw [if_pos hm]
    refine Eq.trans ?_ (if_pos (hiff.2 hm)).symm
    refine Eq.trans ?_ (congrArg _ e1.symm)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp _ _) L) a)
    exact congrArg (fun t => (A.map t).app L a)
      (Prod.ext (spot_toBasePoint _ _ _).symm (Category.comp_id _).symm)
  · rw [if_neg hm]
    exact e1.symm.trans (if_neg fun t => hm (hiff.1 t)).symm

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The looping at the unit as a diagram in the last directions. -/
abbrev loopingDiagram : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  Functor.uncurry.obj
    (loopingAtUnit ⟨k, by omega⟩ C ⋙ (Functor.whiskeringLeft _ _ _).obj (renumber e).op)

variable {A}

/-- **The adjunct of a strict map out of the product with the cube.** -/
def adjunct (α : cubeProductUnitOnBoundary e A ⟶ Functor.uncurry.obj C) :
    A ⟶ loopingDiagram e C where
  app Y := coherentNat.restrict (fun X => pairing e A Y X) (pairing_natural e A Y)
    (coherentNat.ofNatTrans (Functor.whiskerLeft (smashLabels Y.1) α :
      _ ⟶ Functor.uncurry.obj (smashUnital.obj Y.1 ⋙ C)))
  naturality Y Y' f := by
    refine (restrict_ofNatTrans_natural _ (pairing_natural e A Y) _ (pairing_natural e A Y')
      ((loopedCells.{u} k).map ((renumber e).map f.2.unop)) (A.map f)
      (Functor.whiskerRight (NatTrans.prod (smashUnital.map f.1) (𝟙 (𝟭 _)))
        (cubeProductUnitOnBoundary e A))
      (Functor.uncurry.map (Functor.whiskerRight (smashUnital.map f.1) C))
      (Functor.whiskerLeft (smashLabels Y.1) α) (Functor.whiskerLeft (smashLabels Y'.1) α)
      ?_ ?_).trans ?_
    · intro X
      refine NatTrans.ext (funext fun L => ?_)
      ext ⟨⟨⟨⟨φ, j⟩, hj⟩⟩, a⟩
      classical
      let η : (smashLabels Y.1).obj X ⟶ (smashLabels Y'.1).obj X :=
        Prod.mkHom ((smashUnital.map f.1).app X.1) (𝟙 X.2)
      let ψ := φ ≫ loopCellHom k ((renumber e).map f.2.unop)
      refine Subtype.ext (Prod.ext ?_ ?_)
      · refine Eq.trans ?_ (Category.id_comp _).symm
        show φ ≫ toCube e Y'.2.unop = ψ ≫ toCube e Y.2.unop
        exact ((Category.assoc _ _ _).trans
          (congrArg (φ ≫ ·) (loopCellHom_toCube e f.2.unop))).symm
      have hx : (((inLastDirections e A).map η).app L)
          ((A.map (Prod.mkHom (spot Y.1 X.1 j) (lastMap e ψ).op :
            Y ⟶ ((smashUnital.obj Y.1).obj X.1, op ((lastDirections e).obj X.2.unop)))).app L a) =
          (A.map (Prod.mkHom (spot Y'.1 X.1 j) (lastMap e φ).op :
            Y' ⟶ ((smashUnital.obj Y'.1).obj X.1, op ((lastDirections e).obj X.2.unop)))).app L
              ((A.map f).app L a) := by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp _ _).symm L) a).trans
          (Eq.trans (congrArg (fun t => (A.map t).app L a) (Prod.ext ?_ ?_))
            (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp _ _) L) a))
        · exact (spot_natural f.1 X.1 j).symm
        · refine Quiver.Hom.unop_inj ?_
          show (lastDirections e).map (𝟙 X.2.unop) ≫ lastMap e ψ = lastMap e φ ≫ f.2.unop
          rw [CategoryTheory.Functor.map_id, Category.id_comp, lastMap_loopCellHom]
      show (A.map (Prod.mkHom (spot Y'.1 X.1 j) (lastMap e φ).op :
          Y' ⟶ ((smashUnital.obj Y'.1).obj X.1, op ((lastDirections e).obj X.2.unop)))).app L
            ((A.map f).app L a) =
        pointedProductStep (UnitPart.looped k (morphismIndex n k)) (inLastDirections e A) η
          (ψ ≫ toCube e Y.2.unop) L
            ((A.map (Prod.mkHom (spot Y.1 X.1 j) (lastMap e ψ).op :
              Y ⟶ ((smashUnital.obj Y.1).obj X.1, op ((lastDirections e).obj X.2.unop)))).app L a)
      by_cases h : (UnitPart.looped k (morphismIndex n k)).Mem
          (η.2.unop ≫ ψ ≫ toCube e Y.2.unop)
      · refine Eq.trans ?_ (if_pos h).symm
        refine Eq.trans ?_ (congrArg _ hx.symm)
        have h' : (UnitPart.looped k (cellOf e Y'.2.unop)).Mem φ := by
          have : η.2.unop ≫ ψ ≫ toCube e Y.2.unop = φ ≫ toCube e Y'.2.unop :=
            (Category.id_comp _).trans ((Category.assoc _ _ _).trans
              (congrArg (φ ≫ ·) (loopCellHom_toCube e f.2.unop)))
          exact (looped_comp_toCube e φ).1 (this ▸ h)
        obtain rfl : j = 0 := hj h'
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp _ _) L)
          ((A.map f).app L a))
        exact congrArg (fun t => (A.map t).app L ((A.map f).app L a))
          (Prod.ext (spot_toBasePoint _ _ _).symm (Category.comp_id _).symm)
      · exact hx.symm.trans (if_neg h).symm
    · refine NatTrans.ext (funext fun X => ?_)
      refine (α.naturality _).trans (congrArg (α.app _ ≫ ·) ?_)
      show (C.map _).app X.2 ≫ (C.obj _).map (𝟙 X.2) = (C.map _).app X.2
      rw [CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    · refine congrArg (_ ≫ ·) ?_
      show _ = coherentNat.postcomp _ _ ≫ coherentNat.precomp _ _
      exact (coherentNat.precomp_postcomp _ _).symm

/-- Over the zero multi-index the map to the cube is the identity. -/
theorem toCube_zeroIndex : toCube e (zeroIndex m) = 𝟙 (morphismIndex n k) := by
  funext d
  show _ = 𝟙 (morphismIndex n k d)
  rw [toCube]
  by_cases h : d.val < k
  · rw [dif_pos h]
    exact eqToHom_refl _ _
  · rw [dif_neg h]
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    have hy : ∀ y : Fin ((morphismIndex n k d).len + 1), y.val = 0 := fun y => Nat.lt_one_iff.1
      (lt_of_lt_of_eq y.isLt (congrArg (fun t : SimplexCategory => t.len + 1)
        (morphismIndex_of_le (Nat.le_of_not_lt h))))
    exact (hy _).trans (hy _).symm

/-- **The points of the looping.**  For an equivariant diagram the adjunct takes a cell in
multi-index `(0, …, 0)` to the restriction of the map to the closed cell that it gives. -/
theorem adjunct_app_cell (G : SSet.{u}) [GrpObj G]
    (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G) (hk : k < n)
    (α : cubeProductUnitOnBoundary e (A ⋙ Mod.forget _) ⟶ Functor.uncurry.obj C)
    (p : (A.obj (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).X _⦋0⦌) :
    ((adjunct e C α).app (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).app (op ⦋0⦌) p =
      ((coherentNat.precomp (cubeProductCell G k e A p) _).app _ (coherentNat.ofNatTrans α) :
        (loopObjects ⟨k, hk⟩ C) _⦋0⦌) := by
  refine restrict_app_eq_precomp _ _ (cubeProductCell G k e A p) _ p fun X L s => ?_
  let h : (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _) ⟶
      ((smashUnital.obj (1 : ℕ)).obj X.1, op ((lastDirections e).obj X.2.unop)) :=
    Prod.mkHom (spot (1 : ℕ) X.1 s.down.1.2) (lastMap e s.down.1.1).op
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact congrArg (s.down.1.1 ≫ ·) (toCube_zeroIndex e)
  · refine (ConcreteCategory.congr_hom (((A ⋙ Mod.forget _).map h).naturality
      (L.unop.const ⦋0⦌ 0).op) p).trans ?_
    refine congrArg ((A.obj _).X.map (L.unop.const ⦋0⦌ 0).op) ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((A ⋙ Mod.forget _).map_comp _ _) _) p)
    refine congrArg (fun t => ((A ⋙ Mod.forget _).map t).app (op ⦋0⦌) p) (Prod.ext ?_ ?_)
    · exact (spot_one _ _).trans (Category.id_comp _).symm
    · exact Quiver.Hom.unop_inj (funext fun i => SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun x => Subsingleton.elim (α := Fin 1) _ _)))

end CobordismSingularities.CubeAdjunct
