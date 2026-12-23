/-
The disk algebra of the standard map.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.StandardLoop

/-!
# Planes in the standard gauge

* `planesHalfTurnPath`, `planesFullTurnPath`: the isotopies of the braiding and of the twist, as
  paths of morphisms of families.
* `PlaneMul.IsBalanced`: the two turns give the braiding and the twist.
* `isBalancedBraidedImage_standardMap`: on the disks the standard map is the balanced braided
  monoidal category.
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam Disk2Op

theorem braidIsotopy_zero_eq : braidIsotopy 0 = mulMap :=
  PlanesEmbedding.ext' rfl (funext fun i => funext fun p => by
    change PlaneMap.rot (Real.pi * (0 : ℝ)) (mulMap.map i (PlaneMap.rot (-(Real.pi * (0 : ℝ))) p)) =
      mulMap.map i p
    simp [PlaneMap.rot_zero])

theorem braidIsotopy_one_eq : braidIsotopy 1 = swapMap.comp mulMap :=
  PlanesEmbedding.ext' (funext fun i => Subsingleton.elim _ _)
    (funext fun i => funext fun p => by
      change PlaneMap.rot (Real.pi * (1 : ℝ))
          (mulMap.map i (PlaneMap.rot (-(Real.pi * (1 : ℝ))) p)) =
        mulMap.map (swapMap.index i) (swapMap.map i p)
      refine PiLp.ext fun j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [PlaneMap.rot, mulMap, swapMap, strips, PlaneMap.prod])

theorem rotationIsotopy_zero_eq : rotationIsotopy 0 = PlanesEmbedding.refl 1 :=
  PlanesEmbedding.ext' rfl (funext fun _ => by
    change PlaneMap.rot (2 * Real.pi * (0 : ℝ)) = id
    rw [mul_zero, PlaneMap.rot_zero])

theorem rotationIsotopy_one_eq : rotationIsotopy 1 = PlanesEmbedding.refl 1 :=
  PlanesEmbedding.ext' rfl (funext fun _ => by
    change PlaneMap.rot (2 * Real.pi * (1 : ℝ)) = id
    rw [mul_one, PlaneMap.rot_two_pi])

/-- The half turn from the multiplication to its composite with the exchange. -/
def planesHalfTurnPath : Path mulMap.toHom.{u} (swapMap.toHom.{u} ≫ mulMap.toHom) where
  toFun t := (braidIsotopy t).toHom
  continuous_toFun :=
    PlanesEmbedding.continuous_toHom braidIsotopy (braidIsotopy 1).index (fun _ => rfl)
      continuous_braidIsotopy
  source' := congrArg PlanesEmbedding.toHom braidIsotopy_zero_eq
  target' := (congrArg PlanesEmbedding.toHom braidIsotopy_one_eq).trans
    (swapMap.toHom_comp mulMap)

/-- The full turn of a plane. -/
def planesFullTurnPath :
    Path (𝟙 (Fam.copies (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) 1
      (Surface.plane.{u} false))) (𝟙 _) where
  toFun t := (rotationIsotopy t).toHom
  continuous_toFun :=
    PlanesEmbedding.continuous_toHom rotationIsotopy (rotationIsotopy 1).index (fun _ => rfl)
      continuous_rotationIsotopy
  source' := (congrArg PlanesEmbedding.toHom rotationIsotopy_zero_eq).trans
    (PlanesEmbedding.toHom_refl 1)
  target' := (congrArg PlanesEmbedding.toHom rotationIsotopy_one_eq).trans
    (PlanesEmbedding.toHom_refl 1)

/-- A class with cast ends after a constant class. -/
theorem cast_refl_trans_cast {X Y : SurfFam.{w}} {a a' b b' : X ⟶ Y}
    (p : Path.Homotopic.Quotient a b) (e : a' = a) (e' : b' = b) (e'' : b = b') :
    ((p.cast e e').cast rfl e'') = ((Path.Homotopic.Quotient.refl a).cast e rfl).trans p := by
  subst e e'
  simp

/-- A triangle with second morphism an identity is the simplex of a path. -/
theorem triangle_eq_homotopy {X Y : SurfFam.{w}} {g : Y ⟶ Y} (hg : g = 𝟙 Y) {e h e' h' : X ⟶ Y}
    (γ : Path e (h ≫ g)) (γ' : Path e' h') (he : e' = e) (hh : h' = h) (hγ : ∀ t, γ t = γ' t) :
    OperadicNerve.triangle h g γ = OperadicNerve.homotopy γ' := by
  subst hg he hh
  exact congrArg (OperadicNerve.triangle h' (𝟙 Y)) (Path.ext (funext hγ))

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}

namespace Reading

/-- A cell followed by the cell of a constant class with a cast. -/
theorem cell_cast_comp {F G : V.Frame} (u t v : F ⟶ G)
    (p : Path.Homotopic.Quotient u.hom v.hom) (e : t.hom = v.hom) :
    cell u t (p.cast rfl e) ≫ cell t v ((Path.Homotopic.Quotient.refl v.hom).cast e rfl) =
      cell u v p :=
  (cell_trans u t v _ _).symm.trans
    (congrArg (cell u v)
      ((cast_trans_refl_cast p rfl e).trans (Path.Homotopic.Quotient.refl_trans _)))

end Reading

variable {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] (Γ : V.PlaneMul A) (ι : V.InertIso)
  {S : Surface.{w + 1} false} (hM : V.HasValue S M) {c : Surface.plane.{w + 1} false ⟶ S}
  (hc : Surface.IsProperAtEnd c) (hP : ∀ T, P T)

/-- The two turns give the braiding and the twist. -/
structure PlaneMul.IsBalanced [BraidedCategory A.carrier] (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) :
    Prop where
  braid : Reading.cell Γ.mul (PlaneMul.swap ι Γ ≫ Γ.mul)
    (Path.Homotopic.Quotient.mk planesHalfTurnPath) = braidingCell A Γ.cocont
  twist : Reading.cell (𝟙 (Frame.one Γ.hasValue)) (𝟙 (Frame.one Γ.hasValue))
    (Path.Homotopic.Quotient.mk planesFullTurnPath) = twistCell A θ

omit [MonoidalCategory A.carrier] in
theorem item_eqToHom_comp {F F' G : V.Frame} (h : F = F') (r : F' ⟶ G) :
    Reading.item (eqToHom h ≫ r) = Reading.item r := by
  subst h
  simp

/-- The unit of planes as an item of the empty family. -/
theorem item_planePoint :
    pointItem Γ ⟨Surface.plane.{w + 1} false, Γ.hasValue.mem⟩ = Reading.item Γ.unit := by
  have key : ∀ {N : Pr.{w, w, w+1} k} (h : V.HasValue (Surface.plane.{w + 1} false) N),
      Reading.item (point Γ h) = Reading.item Γ.unit := fun {N} h => by
    obtain rfl : A = N := Γ.hasValue.value_eq.symm.trans h.value_eq
    rw [show point Γ h = planePoint Γ from point_plane Γ, planePoint]
    exact item_eqToHom_comp _ _
  exact key ⟨Γ.hasValue.mem, rfl⟩

theorem standardMap_composite {F G H : V.Frame} {r : F ⟶ G} {s : G ⟶ H}
    (hr : (standardGauge Γ ι hM hc).readingAt F G r.hom = r)
    (hs : (standardGauge Γ ι hM hc).readingAt G H s.hom = s) {e : F.fam.1 ⟶ H.fam.1}
    (he : e = r.hom ≫ s.hom) (γ : Path e (r.hom ≫ s.hom)) (hγ : ∀ t, γ t = r.hom ≫ s.hom) :
    (standardMap Γ ι hM hc hP).app (op ⦋2⦌) (OperadicNerve.triangle r.hom s.hom γ) =
      PrOp.triangle r.read s.read (h := ((standardGauge Γ ι hM hc).readingAt F H e).read)
        (Reading.cell ((standardGauge Γ ι hM hc).readingAt F H e) (r ≫ s)
          ((Path.Homotopic.Quotient.refl _).cast
            (((standardGauge Γ ι hM hc).hom_readingAt F H e).trans he) rfl)) := by
  subst he
  refine ((standardGauge Γ ι hM hc).toMap_triangle_at (𝟙 _) (fun _ _ => hP _) _ hr hs γ
    rfl).trans ?_
  exact congrArg (fun q : Path.Homotopic.Quotient (r.hom ≫ s.hom) (r.hom ≫ s.hom) =>
    PrOp.triangle r.read s.read
      (Reading.cell ((standardGauge Γ ι hM hc).readingAt F H (r.hom ≫ s.hom)) (r ≫ s)
        (q.cast ((standardGauge Γ ι hM hc).hom_readingAt F H _) rfl)))
    (Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq (q := Path.refl (r.hom ≫ s.hom)) hγ))

/-- A composite and the simplex of a path to it, in the standard map, present one cell. -/
theorem isCompositeCell_standardMap {F G H : V.Frame} {r : F ⟶ G} {s : G ⟶ H} {u : F ⟶ H}
    (hr : (standardGauge Γ ι hM hc).readingAt F G r.hom = r)
    (hs : (standardGauge Γ ι hM hc).readingAt G H s.hom = s)
    (hu : (standardGauge Γ ι hM hc).readingAt F H u.hom = u)
    {σ τ : (Mfld2Op.{w + 1} false).1 _⦋2⦌}
    {e : F.fam.1 ⟶ H.fam.1} (he : e = r.hom ≫ s.hom) (γ : Path e (r.hom ≫ s.hom))
    (hγ : ∀ t, γ t = r.hom ≫ s.hom) (hσ : σ = OperadicNerve.triangle r.hom s.hom γ)
    (δ : Path u.hom e) (hτ : τ = OperadicNerve.homotopy δ) {q : u.read ⟶ r.read ≫ s.read}
    (hq : Reading.cell u (r ≫ s) ((Path.Homotopic.Quotient.mk δ).cast rfl he.symm) = q) :
    PrOp.IsCompositeCell ((standardMap Γ ι hM hc hP).app (op ⦋2⦌) σ)
      ((standardMap Γ ι hM hc hP).app (op ⦋2⦌) τ) r.read s.read q := by
  subst hσ hτ
  obtain ⟨t, ht⟩ : ∃ t, t = (standardGauge Γ ι hM hc).readingAt F H e := ⟨_, rfl⟩
  have et : t.hom = e := ht ▸ (standardGauge Γ ι hM hc).hom_readingAt F H e
  refine ⟨t.read,
    Reading.cell t (r ≫ s) ((Path.Homotopic.Quotient.refl _).cast (et.trans he) rfl),
    Reading.cell u t (Path.Homotopic.Quotient.mk (δ.cast rfl et)), ?_, ?_, ?_⟩
  · subst ht
    exact standardMap_composite Γ ι hM hc hP hr hs he γ hγ
  · refine (standardGauge Γ ι hM hc).toMap_homotopy (𝟙 _) (fun _ _ => hP _) _ u t hu
      ((congrArg ((standardGauge Γ ι hM hc).readingAt F H) et).trans ht.symm) (δ.cast rfl et)
      (homotopy_cast δ rfl et)
  · subst he
    exact (Reading.cell_cast_comp u t (r ≫ s) (Path.Homotopic.Quotient.mk δ) et).trans hq

theorem standardMap_fullTurnCell [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (hb : Γ.IsBalanced ι θ) :
    (standardMap Γ ι hM hc hP).app (op ⦋2⦌) fullTurnCell.1 =
      PrOp.homotopy (twistCell A θ) := by
  have hid : (standardGauge Γ ι hM hc).readingAt _ _ (𝟙 (Frame.one Γ.hasValue).fam.1) =
      𝟙 (Frame.one Γ.hasValue) :=
    (standardGauge Γ ι hM hc).readingAt_id _
  refine ((standardGauge Γ ι hM hc).toMap_homotopy (𝟙 _) (fun _ _ => hP _) fullTurnCell.1
    (𝟙 (Frame.one Γ.hasValue)) (𝟙 (Frame.one Γ.hasValue)) hid hid planesFullTurnPath ?_).trans
      (congrArg PrOp.homotopy hb.twist)
  exact triangle_eq_homotopy (PlanesEmbedding.toHom_refl 1) _ _
    planesFullTurnPath.source.symm planesFullTurnPath.target.symm fun _ => rfl

theorem standardMap_unitMap :
    (standardMap Γ ι hM hc hP).app (op ⦋1⦌) (embeddingEdge unitMap).1 =
      PrOp.edge Γ.unit.read := by
  refine (standardGauge Γ ι hM hc).toMap_edge (𝟙 _) (fun _ _ => hP _) _ Γ.unit ?_ rfl
  exact Gauge.readingAt_ofReadings _ _
    (Or.inr ⟨⟨_, Γ.hasValue.mem⟩, item_planePoint Γ⟩)

theorem isCompositeCell_braid [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (hb : Γ.IsBalanced ι θ) :
    PrOp.IsCompositeCell ((standardMap Γ ι hM hc hP).app (op ⦋2⦌) swapMulCell.1)
      ((standardMap Γ ι hM hc hP).app (op ⦋2⦌) halfTurnCell.1) (PlaneMul.swap ι Γ).read Γ.mul.read
      (braidingCell A Γ.cocont) :=
  isCompositeCell_standardMap Γ ι hM hc hP
    (standardGauge_reads Γ ι hM hc .swap (PlaneMul.swap ι Γ) rfl)
    (standardGauge_reads Γ ι hM hc .mul Γ.mul rfl)
    (standardGauge_reads Γ ι hM hc .mul Γ.mul rfl)
    (swapMap.toHom_comp mulMap) _ (fun _ => swapMap.toHom_comp mulMap) rfl
    (planesHalfTurnPath.cast rfl (swapMap.toHom_comp mulMap))
    (triangle_eq_homotopy (PlanesEmbedding.toHom_refl 1) _ _ planesHalfTurnPath.source.symm
      (congrArg PlanesEmbedding.toHom braidIsotopy_one_eq).symm fun _ => rfl)
    hb.braid

theorem isCompositeCell_leftUnit (hΓ : Γ.IsAlgebra ι) :
    PrOp.IsCompositeCell ((standardMap Γ ι hM hc hP).app (op ⦋2⦌) unitLeftCell.1)
      ((standardMap Γ ι hM hc hP).app (op ⦋2⦌) leftUnitCell.1) (Γ.unitLeft ι).read Γ.mul.read
      (Groupoid.inv (leftUnitorCell A Γ.cocont)) :=
  isCompositeCell_standardMap Γ ι hM hc hP
    (standardGauge_reads Γ ι hM hc .unitLeft (Γ.unitLeft ι) rfl)
    (standardGauge_reads Γ ι hM hc .mul Γ.mul rfl)
    ((standardGauge Γ ι hM hc).readingAt_id (Frame.one Γ.hasValue))
    (unitLeftMap.toHom_comp mulMap) _ (fun _ => unitLeftMap.toHom_comp mulMap) rfl
    (planesLeftUnitPath.cast rfl (unitLeftMap.toHom_comp mulMap))
    (triangle_eq_homotopy (PlanesEmbedding.toHom_refl 1) _ _ planesLeftUnitPath.source.symm
      ((planesLeftUnitPath.target.trans (unitLeftMap.toHom_comp mulMap).symm).symm) fun _ => rfl)
    hΓ.leftUnit

theorem isCompositeCell_rightUnit (hΓ : Γ.IsAlgebra ι) :
    PrOp.IsCompositeCell ((standardMap Γ ι hM hc hP).app (op ⦋2⦌) unitRightCell.1)
      ((standardMap Γ ι hM hc hP).app (op ⦋2⦌) rightUnitCell.1) (Γ.unitRight ι).read Γ.mul.read
      (Groupoid.inv (rightUnitorCell A Γ.cocont)) :=
  isCompositeCell_standardMap Γ ι hM hc hP
    (standardGauge_reads Γ ι hM hc .unitRight (Γ.unitRight ι) rfl)
    (standardGauge_reads Γ ι hM hc .mul Γ.mul rfl)
    ((standardGauge Γ ι hM hc).readingAt_id (Frame.one Γ.hasValue))
    (unitRightMap.toHom_comp mulMap) _ (fun _ => unitRightMap.toHom_comp mulMap) rfl
    (planesRightUnitPath.cast rfl (unitRightMap.toHom_comp mulMap))
    (triangle_eq_homotopy (PlanesEmbedding.toHom_refl 1) _ _ planesRightUnitPath.source.symm
      ((planesRightUnitPath.target.trans (unitRightMap.toHom_comp mulMap).symm).symm) fun _ => rfl)
    hΓ.rightUnit

theorem standardMap_assoc (hΓ : Γ.IsAlgebra ι) :
    ∃ (h : PrOp.Fam.triple A A A ⟶ PrOp.Fam.single A)
      (a : h ⟶ (Γ.mulLeft ι).read ≫ Γ.mul.read),
      (standardMap Γ ι hM hc hP).app (op ⦋2⦌) mulLeftCell.1 =
          PrOp.triangle (Γ.mulLeft ι).read Γ.mul.read a ∧
        PrOp.IsCompositeCell ((standardMap Γ ι hM hc hP).app (op ⦋2⦌) mulRightCell.1)
          ((standardMap Γ ι hM hc hP).app (op ⦋2⦌) Disk2Op.assocCell.1) (Γ.mulRight ι).read
          Γ.mul.read (a ≫ associatorCell A Γ.cocont) := by
  have hmul := standardGauge_reads Γ ι hM hc .mul Γ.mul rfl
  obtain ⟨tL, htL⟩ : ∃ t, t = (standardGauge Γ ι hM hc).readingAt (Frame.planesThree Γ.hasValue)
      (Frame.one Γ.hasValue) (mulLeftMap.comp mulMap).toHom := ⟨_, rfl⟩
  have eL : tL.hom = mulLeftMap.toHom ≫ mulMap.toHom :=
    (htL ▸ (standardGauge Γ ι hM hc).hom_readingAt _ _ _ :
      tL.hom = (mulLeftMap.comp mulMap).toHom).trans (mulLeftMap.toHom_comp mulMap)
  refine ⟨tL.read, Reading.cell tL (Γ.mulLeft ι ≫ Γ.mul)
    ((Path.Homotopic.Quotient.refl _).cast eL rfl), ?_, ?_⟩
  · subst htL
    exact standardMap_composite Γ ι hM hc hP
      (standardGauge_reads Γ ι hM hc .mulLeft (Γ.mulLeft ι) rfl) hmul
      (mulLeftMap.toHom_comp mulMap) _ (fun _ => mulLeftMap.toHom_comp mulMap)
  · refine isCompositeCell_standardMap Γ ι hM hc hP
      (standardGauge_reads Γ ι hM hc .mulRight (Γ.mulRight ι) rfl) hmul
      (htL ▸ (standardGauge Γ ι hM hc).readingAt_hom_eq _ _ _)
      (mulRightMap.toHom_comp mulMap) _ (fun _ => mulRightMap.toHom_comp mulMap) rfl
      (planesAssocPath.cast eL (mulRightMap.toHom_comp mulMap))
      (triangle_eq_homotopy (PlanesEmbedding.toHom_refl 1) _ _
        (eL.trans planesAssocPath.source.symm)
        ((planesAssocPath.target.trans (mulRightMap.toHom_comp mulMap).symm).symm) fun _ => rfl)
      ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hΓ.assoc)
    refine Eq.trans ?_ (Reading.cell_trans tL (Γ.mulLeft ι ≫ Γ.mul) (Γ.mulRight ι ≫ Γ.mul) _ _)
    exact congrArg (Reading.cell _ _)
      (cast_refl_trans_cast (Path.Homotopic.Quotient.mk planesAssocPath) eL _ _)

/-- On the disks the standard map is the balanced braided monoidal category. -/
theorem isBalancedBraidedImage_standardMap [BraidedCategory A.carrier]
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ) (hΓ : Γ.IsAlgebra ι)
    (hb : Γ.IsBalanced ι θ) :
    IsBalancedBraidedImage ((Disk2Op.{w + 1} false false).ι ≫ standardMap Γ ι hM hc hP) A θ
      (embeddingEdge unitMap) relationCells :=
  ⟨hθ, standardMap_fullTurnCell Γ ι hM hc hP hb, Γ.cocont, standardMap_unitMap Γ ι hM hc hP,
    standardMap_assoc Γ ι hM hc hP hΓ, isCompositeCell_leftUnit Γ ι hM hc hP hΓ,
    isCompositeCell_rightUnit Γ ι hM hc hP hΓ, isCompositeCell_braid Γ ι hM hc hP hb⟩

end FamPseudo

end FactorizationHomology.Bridge

end
