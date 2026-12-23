/-
The loop round the mark and the clockwise turn of the marked plane, as cells of the action.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.RetractCoordinate
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedHomotopyReadings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedReadings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedStandard
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PolarSectors
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.TensorSides

/-!
# The loop and the turn as cells

Through the identifications of the data on marked planes with the action, a loop of the attachment
over the clockwise loop round the centre is the monodromy, and a loop of the marked plane over the
clockwise turn is the balancing.

* `centreLoop_heq_planes`, `centreTurn_heq_planes`: the loop and the turn as morphisms of planes.
* `centreLoop_read_cast`: the loop read at a morphism that equals the attachment.
* `loopCell_eq_monodromy`, `turnCell_eq_balancing`: the two homotopies.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction InfinityCat
  InfinityCat.OperadicNerve Canon
open scoped Real

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface Mkd2Op PrTensor PrTensor.PrOp.Fam Disk2Op CentreSpin IncreasingMap Mfld2Op

universe w

/-- The loop round the centre is the loop of planes. -/
theorem centreLoop_heq_planes (t : unitInterval) :
    Mfld2Op.centreLoop.{w + 1} t ≍ centreLoopPlanes.{w + 1} t := by
  have key : ∀ (P : Fin 2 → Surface.{w + 1} false) (_ : ∀ i, P i = Surface.plane false)
      (F : @Quiver.Hom SurfaceFamilies.{w + 1} _ ⟨2, P⟩ (planes.{w + 1} 1))
      (e : ∀ i, P i ⟶ Surface.plane false), (∀ i, F.1 i = Sum.inr ⟨0, e i⟩) →
      e 0 ≍ Surface.planeProd.{w + 1}
        (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.squeeze bounded)
        (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded) →
      e 1 ≍ Surface.planeProd.{w + 1}
        ((IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.beyond
          (boxAround 4)).comp
            (IncreasingMap.translate (4 * Real.cos (LoopTime.angle t) - 4)))
        ((IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded).comp
          (IncreasingMap.translate (-(4 * Real.sin (LoopTime.angle t))))) →
      F ≍ centreLoopPlanes.{w + 1} t := by
    intro P hP F e hF h₀ h₁
    obtain rfl : P = fun _ => Surface.plane false := funext hP
    exact heq_of_eq (planes_eq_centreLoopPlanes F
      ((hF 0).trans (by rw [eq_of_heq h₀]))
      ((hF 1).trans (by rw [eq_of_heq h₁])))
  exact key _ (fun i => by fin_cases i <;> rfl) _ _ (fun _ => rfl) HEq.rfl HEq.rfl

/-- The clockwise turn of the centre is the turn of a plane. -/
theorem centreTurn_heq_planes (t : ℝ) :
    Mfld2Op.centreTurn.{w + 1} (1 - t) ≍ (turn 1 (-(2 * π * t))).toHom.{w + 1} := by
  have h : Mfld2Op.centreTurn.{w + 1} (1 - t) =
      Mfld2Op.singleHom (Surface.planeRot (-(2 * π * t))) := by
    refine congrArg Mfld2Op.singleHom (Surface.planeHom_congr (funext fun p => ?_) _ _ _ _ _ _)
    rw [show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [PlaneMap.rot, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  refine (heq_of_eq h).trans ?_
  exact heq_toHom (φ := turn 1 (-(2 * π * t))) (fun _ => rfl) (fun _ => rfl)
    (funext fun _ => Subsingleton.elim (α := Fin 1) _ _) _ (fun _ => HEq.rfl) _ (fun _ => rfl)

namespace Parts

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {κ : Type}
  {B : Pr.{w, w, w+1} k} {A : κ → Pr.{w, w, w+1} k} {S : Parts B A} {Q : FamClass U hC}
  {piece : κ → C} {F : PlanesForget Q piece} {V : PlanesPseudo B} (hV : S.IsStable F V)
  {m n : ℕ} {c : Fin m → κ} {d : Fin n → κ}

/-- A loop through an identification from a reading, read at the planes. -/
theorem cellApp_loop_readingCell {f : Q.pieces piece c ⟶ Q.pieces piece d}
    {R : piecesValue A c ⟶ piecesValue A d} (hi : Hom.index R = OperadicNerve.Fam.Hom.index f.1)
    {L : (planesPower B m).total ⥤ (planesPower B n).total}
    (r : Hom.functor ((V.val m n).obj ⟨F.map c d f⟩) ≅ L)
    (e : Hom.functor (S.inclHom c) ⋙ L ⋙ Hom.functor (S.projHom d) ≅ Hom.functor R)
    (γ : Path f f) (x : (piecesValue A c).total) (j : Fin n)
    (z : L.obj ((Hom.functor (S.inclHom c)).obj x) j ⟶ L.obj ((Hom.functor (S.inclHom c)).obj x) j)
    (h : cellApp ((V.val m n).map (X := ⟨F.map c d f⟩) (Y := ⟨F.map c d f⟩)
        (Path.Homotopic.Quotient.mk (γ.map (F.map c d).continuous)))
        ((Hom.functor (S.inclHom c)).obj x) j ≫
          r.hom.app ((Hom.functor (S.inclHom c)).obj x) j =
      r.hom.app ((Hom.functor (S.inclHom c)).obj x) j ≫ z)
    (ω : R ⟶ R)
    (hω : (S.proj (d j)).map z ≫ e.hom.app x j = e.hom.app x j ≫ cellApp ω x j) :
    cellApp (((toPieces hV).val c d).map (X := ⟨f⟩) (Y := ⟨f⟩)
        (Path.Homotopic.Quotient.mk γ) ≫ readingCell hV f hi r e) x j =
      cellApp (readingCell hV f hi r e ≫ ω) x j := by
  refine (congrArg₂ (· ≫ ·) (congrFun (cellApp_map_read (Path.Homotopic.Quotient.mk γ) x) j)
    (congrFun (cellApp_readingCell hV f hi r e x) j)).trans ?_
  refine Eq.trans ?_
    (congrArg (· ≫ cellApp ω x j) (congrFun (cellApp_readingCell hV f hi r e x) j)).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom.app x j)
    (((S.proj (d j)).map_comp _ _).symm.trans
      ((congrArg (S.proj (d j)).map h).trans ((S.proj (d j)).map_comp _ _)))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hω).trans (Category.assoc _ _ _).symm)

end Parts

section Generic

variable {k : Type w} [CommRing k] {B : Pr.{w, w, w+1} k} [MonoidalCategory B.carrier]
  [BraidedCategory B.carrier] [BalancedBraided B.carrier]
  {σ : DiscCocone k B.carrier B.carrier HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 B.carrier}

/-- The loop round the centre, read at a morphism that equals the attachment of planes. -/
theorem centreLoop_read_cast (V : HalfPlane.ValComparison σ ψ)
    {φ : planes.{w + 1} 2 ⟶ planes.{w + 1} 1} (e : φ = attachPlanes.toHom) (P : Path φ φ)
    (hP : ∀ t, P t = centreLoopPlanes.{w + 1} t) (x : Fin 2 → B.carrier) :
    cellApp ((V.planesPseudo.val 2 1).map (X := ⟨φ⟩) (Y := ⟨φ⟩)
        (Path.Homotopic.Quotient.mk P)) x 0 ≫
          (HalfPlane.castRead (congrArg HalfPlane.planesMor e)
            (HalfPlane.attachRead σ ψ)).hom.app x 0 =
      (HalfPlane.castRead (congrArg HalfPlane.planesMor e)
          (HalfPlane.attachRead σ ψ)).hom.app x 0 ≫
        (β_ (x 1) (x 0)).inv ≫ (β_ (x 0) (x 1)).inv :=
  loop_read_cast V e P _ hP _ x 0 _ (V.centreLoop_read x)

end Generic

variable {k : Type w} [Field k] {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier]
  (hM : IsCocontinuousMultilinear k
    (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
  [BraidedCategory A.carrier] [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M]

omit [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  [BraidedCategory A.carrier] in
/-- The components of an isomorphism read between equal families. -/
theorem heq_cellApp_readFamHom {m n : ℕ} {c c' : Fin m → Pr.{w, w, w+1} k}
    {d d' : Fin n → Pr.{w, w, w+1} k} (hc : c = c') (hd : d = d')
    {R R' : PrOp.Fam.of c ⟶ PrOp.Fam.of d} (a : R ⟶ R') (x : (PrOp.Fam.of c').total) (j : Fin n) :
    cellApp ((CellMap.readHom (congrArg PrOp.Fam.of hc) (congrArg PrOp.Fam.of hd)).map a) x j ≍
      cellApp a ((castTuple hc.symm).obj x) j := by
  subst hc hd
  rfl

omit [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  [BraidedCategory A.carrier] in
/-- The components of an equality of functors of tuples are identities. -/
theorem heq_eqToIso_app {C : Type*} [Category C] {n : ℕ} {D : Fin n → Type*}
    [∀ i, Category (D i)] {F G : C ⥤ ∀ i, D i} (h : F = G) (x : C) (j : Fin n) :
    (eqToIso h).hom.app x j ≍ 𝟙 (F.obj x j) := by
  subst h
  rfl

/-- A loop read through a comparison and a cast. -/
theorem comp_heq_id_comm {C : Type*} [Category C] {p q q' : C} {z : p ⟶ p} {s : p ⟶ q}
    {e : q ⟶ q} {t : q ⟶ q'} {e' : q' ⟶ q'} (hq : q = q') (hs : z ≫ s = s ≫ e) (ht : t ≍ 𝟙 q)
    (he : e' ≍ e) : z ≫ s ≫ t = (s ≫ t) ≫ e' := by
  subst hq
  rw [eq_of_heq he, eq_of_heq ht, Category.comp_id, hs]

variable [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)]
  {σ : DiscCocone k (SquareZero A M) (SquareZero A M) HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 (SquareZero A M)}
  (V : HalfPlane.ValComparison σ ψ)

/-- A loop of the attachment over the clockwise loop round the centre is the monodromy. -/
theorem loopCell_eq_monodromy (E : TensorCat.BraidedModuleCategory A.carrier M.carrier)
    (hβ : ∀ X Y : SquareZero A M,
      (β_ X Y).inv.snd = (SquareZero.braidingSnd E X.snd Y.snd X.fst Y.fst).inv)
    (γ : Path (markedHom.{w + 1} keepsMarks_attach) (markedHom keepsMarks_attach))
    (hγ : ∀ t : unitInterval, forgetFam.map (γ t).1 ≍ Mfld2Op.centreLoop.{w + 1} t) :
    PrOp.homotopy (Groupoid.inv (attachCell hM V) ≫
        ((markedPlanes (isStable_planesPseudo V)).val pairColour oneColour).map
          (X := ⟨markedHom keepsMarks_attach⟩) (Y := ⟨markedHom keepsMarks_attach⟩)
          (Path.Homotopic.Quotient.mk γ) ≫
        attachCell hM V) =
      PrOp.homotopy (monodromyCell A M hM E) := by
  refine Eq.trans ?_ (homotopy_readHom (piecesValue_pairColour A M).symm
    (piecesValue_oneColour A M).symm (monodromyCell A M hM E))
  refine congrArg PrOp.homotopy ?_
  rw [Groupoid.inv_eq_inv, IsIso.inv_comp_eq]
  refine cell_ext fun x => funext fun j => ?_
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  have hg : ∀ t, markedForget.map pairColour oneColour (γ t) = centreLoopPlanes.{w + 1} t :=
    fun t => eq_of_heq ((hγ t).trans (centreLoop_heq_planes t))
  have hf := markedForget_map_markedHom.{w} keepsMarks_attach
  have h := centreLoop_read_cast (B := SquareZero.pr A M) V hf
    (γ.map (markedForget.map pairColour oneColour).continuous) hg
    ((PrOp.Fam.Hom.functor ((SquareZero.sides A M).inclHom pairColour)).obj x)
  have hd := SquareZero.doubleBraiding_side E hβ (x (0 : Fin 2) : M.carrier)
    (x (1 : Fin 2) : A.carrier)
  have hC : cellApp ((CellMap.readHom (piecesValue_pairColour A M).symm
      (piecesValue_oneColour A M).symm).map (monodromyCell A M hM E)) x 0 ≍
      (E.aut (x (0 : Fin 2) : M.carrier) (x (1 : Fin 2) : A.carrier)).hom :=
    heq_cellApp_readFamHom (pairCats A M).symm (oneCats A M).symm (monodromyCell A M hM E) x 0
  refine Parts.cellApp_loop_readingCell (isStable_planesPseudo (A := A) (M := M) V) _ _ _ γ x 0 _
    h _ ?_
  have hF := (functor_readFamHom (pairCats A M).symm (oneCats A M).symm
    (actionHom A M hM)).symm
  exact comp_heq_id_comm (t := (eqToIso hF).hom.app x 0) (congrArg (fun F => F.obj x 0) hF) hd
    (heq_eqToIso_app hF x 0) hC

/-- A loop of the marked plane over the clockwise turn is the balancing. -/
theorem turnCell_eq_balancing (φ : 𝟭 M.carrier ≅ 𝟭 M.carrier)
    (hθ : ∀ m : M.carrier,
      (BalancedBraided.twist ((SquareZero.inrFunctor A M).obj m)).inv.snd = φ.hom.app m)
    (γ : Path (𝟙 (coveringClass.{w + 1}.pieces markedPiece.{w + 1} oneColour)) (𝟙 _))
    (hγ : ∀ t : unitInterval, forgetFam.map (γ t).1 ≍ Mfld2Op.centreTurn.{w + 1} (1 - t)) :
    PrOp.homotopy (Groupoid.inv ((markedPlanes (isStable_planesPseudo V)).unit oneColour) ≫
        ((markedPlanes (isStable_planesPseudo V)).val oneColour oneColour).map
          (X := ⟨𝟙 _⟩) (Y := ⟨𝟙 _⟩) (Path.Homotopic.Quotient.mk γ) ≫
        (markedPlanes (isStable_planesPseudo V)).unit oneColour) =
      PrOp.homotopy (PrOp.Fam.twistCell M φ) := by
  refine congrArg PrOp.homotopy ?_
  rw [Groupoid.inv_eq_inv, IsIso.inv_comp_eq]
  refine cell_ext fun x => funext fun j => ?_
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  have hid : markedForget.map oneColour oneColour (𝟙 _) = 𝟙 (planes.{w + 1} 1) :=
    markedForget.map_id _
  let δ : Path (𝟙 (planes.{w + 1} 1)) (𝟙 _) :=
    (γ.map (markedForget.map oneColour oneColour).continuous).cast hid.symm hid.symm
  have hδ : ∀ t, δ t = (turn 1 (-(2 * π * (t : ℝ)))).toHom.{w + 1} :=
    fun t => eq_of_heq ((hγ t).trans (centreTurn_heq_planes t))
  have h := congrFun (acts_cast (U := V.planesPseudo) hid
    (γ.map (markedForget.map oneColour oneColour).continuous) δ (fun _ => rfl)
    (HalfPlane.ValComparison.acts_clockwise (A := SquareZero.pr A M) V δ hδ)
    ((PrOp.Fam.Hom.functor ((SquareZero.sides A M).inclHom oneColour)).obj x)) 0
  exact Parts.coordRead_unitCell (isStable_planesPseudo (A := A) (M := M) V) γ x 0 _
    (φ.hom.app (x (0 : Fin 1))) h
    ((congrArg (· ≫ 𝟙 (x (0 : Fin 1) : M.carrier)) (hθ (x (0 : Fin 1)))).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))

end FactorizationHomology.Bridge

end
