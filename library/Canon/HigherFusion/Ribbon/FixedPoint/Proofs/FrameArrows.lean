import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.CoherentMaps
import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.HornExtension
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Unique
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration

/-!
# The functors between two constant homotopy fixed points

Two diagrams on all pictures whose constant families are families of graphical calculi give two
homotopy fixed points of the rotations.  The functors between these two are the families of maps
between the two diagrams over the simplices with frames, and so the coherent transformations.

## Main definition

* `Supplements.fixedPointSpace.ofHom`: the functor that a map between two such diagrams is.

## Main results

* `Supplements.isPullback_frameMaps`: the families of maps are the fibre of source and target.
* `Supplements.exists_isWeakEquivalence_coherentNat_mapSpace`: the coherent transformations are
  the functors between the two homotopy fixed points.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
  HigherCat HigherFusion HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace Supplements

variable {A N : PictureCellᵒᵖ ⥤ SSet.{0}} {p q r : SimplexCategory}

/-- A map between constant families, over other elements. -/
def pullMap {P Q : PictureCellᵒᵖ ⥤ Type} (α : P ⟶ Q)
    (φ : CategoryOfElements.π Q ⋙ A ⟶ CategoryOfElements.π Q ⋙ N) :
    CategoryOfElements.π P ⋙ A ⟶ CategoryOfElements.π P ⋙ N :=
  Functor.whiskerLeft (CategoryOfElements.map α) φ

/-- Maps over a simplex with frames are equal when they are on all families. -/
theorem ext_pullMap {φ ψ : CategoryOfElements.π (framesOver r) ⋙ A ⟶
    CategoryOfElements.π (framesOver r) ⋙ N} (h : ∀ p g b,
      pullMap (framesOver.frames (p := p) g b) φ = pullMap (framesOver.frames g b) ψ) : φ = ψ := by
  refine NatTrans.ext (funext fun ⟨J, x⟩ => ?_)
  have e := congrArg (fun t => t.app
    ((solidFramings ⦋J.unop.cell.dim⦌).elementsMk J (1, OrderHom.id)))
      (h ⦋J.unop.cell.dim⦌ x.1 (SimplexCategory.Hom.mk x.2))
  have key (t : CategoryOfElements.π _ ⋙ A ⟶ CategoryOfElements.π (framesOver r) ⋙ N) :=
    congrArg (β := A.obj J ⟶ N.obj J) (fun y => t.app ((framesOver r).elementsMk J y))
      (framesOver.frames_one J x)
  exact (key φ).symm.trans (e.trans (key ψ))

/-- Compatible maps between constant families glue to a map over a simplex with frames. -/
theorem exists_glued_map
    (φ : ∀ (p : SimplexCategory) (_ : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3))
      (_ : p ⟶ r), CategoryOfElements.π (solidFramings p) ⋙ A ⟶
        CategoryOfElements.π (solidFramings p) ⋙ N)
    (hmap : ∀ (p q : SimplexCategory) (θ : p ⟶ q) (g b),
      φ p (fun i => (g (θ.toOrderHom i)).comp (extSimplexMap θ)) (θ ≫ b) =
        pullMap (solidFramings.map θ) (φ q g b))
    (hturn : ∀ (p : SimplexCategory) (h g b),
      φ p (fun i => h * g i) b = pullMap (solidFramings.turn h) (φ p g b)) :
    ∃ ψ : CategoryOfElements.π (framesOver r) ⋙ A ⟶ CategoryOfElements.π (framesOver r) ⋙ N,
      ∀ p g b, pullMap (framesOver.frames (p := p) g b) ψ = φ p g b := by
  obtain ⟨val, hval⟩ : ∃ val : ∀ J, (framesOver r).obj J → (A.obj J ⟶ N.obj J), ∀ J x, val J x =
      (φ ⦋J.unop.cell.dim⦌ x.1 (SimplexCategory.Hom.mk x.2)).app
        ((solidFramings ⦋J.unop.cell.dim⦌).elementsMk J (1, OrderHom.id)) :=
    ⟨_, fun _ _ => rfl⟩
  have key (p g b J) (s : (solidFramings p).obj J) : (φ p g b).app
      ((solidFramings p).elementsMk J s) = val J ((framesOver.frames g b).app J s) := by
    obtain ⟨h, σ⟩ := s
    let θ : ⦋J.unop.cell.dim⦌ ⟶ p := SimplexCategory.Hom.mk σ
    have e := congrArg (fun t => t.app
      ((solidFramings ⦋J.unop.cell.dim⦌).elementsMk J (1, OrderHom.id)))
      ((hturn _ h (fun i => (g (θ.toOrderHom i)).comp (extSimplexMap θ)) (θ ≫ b)).trans
        (congrArg _ (hmap _ _ θ g b)))
    refine Eq.trans ?_ (e.symm.trans (hval J ((framesOver.frames g b).app J (h, σ))).symm)
    refine congrArg (β := A.obj J ⟶ N.obj J)
      (fun t => (φ p g b).app ((solidFramings p).elementsMk J t))
      (Prod.ext (ContinuousMap.ext fun s => ?_) rfl)
    change h s = 1 * h (ExtSimplex.map id s)
    rw [ExtSimplex.map_id, one_mul]
  have nat {J K : PictureCellᵒᵖ} (f : J ⟶ K) (x : (framesOver r).obj J) :
      A.map f ≫ val K ((framesOver r).map f x) = val J x ≫ N.map f := by
    have e := (key ⦋J.unop.cell.dim⦌ x.1 (SimplexCategory.Hom.mk x.2) K _).trans (congrArg (val K)
      ((NatTrans.naturality_apply _ _ _).trans
        (congrArg ((framesOver r).map f) (framesOver.frames_one J x))))
    refine (congrArg (A.map f ≫ ·) e.symm).trans (Eq.trans ?_
      (congrArg (· ≫ N.map f) (hval J x).symm))
    exact (φ ⦋J.unop.cell.dim⦌ x.1 (SimplexCategory.Hom.mk x.2)).naturality
      (elementsPush (solidFramings ⦋J.unop.cell.dim⦌) f (1, OrderHom.id))
  exact ⟨{ app x := val x.1 x.2, naturality _ y f := (congrArg (fun t => A.map f.1 ≫ val y.1 t)
    f.2.symm).trans (nat f.1 _) }, fun p g b => NatTrans.ext (funext fun x =>
      (key p g b x.1 x.2).symm)⟩

/-- The constant family of graphical calculi over a simplex. -/
def CalculusFunctors.const
    (hA : IsCalculusFamily (CategoryOfElements.π (solidFramings ⦋0⦌) ⋙ A)) (p : SimplexCategory) :
    CalculusFunctors p :=
  ⟨CategoryOfElements.π (solidFramings p) ⋙ A,
    (Brd.map (SimplexCategory.isTerminalZero.from p).op ⟨_, hA⟩).2⟩

variable (hA : IsCalculusFamily (CategoryOfElements.π (solidFramings ⦋0⦌) ⋙ A))
  (hN : IsCalculusFamily (CategoryOfElements.π (solidFramings ⦋0⦌) ⋙ N))

/-- A map between constant families, as a string of one functor. -/
def constArrow (φ : CategoryOfElements.π (solidFramings p) ⋙ A ⟶
    CategoryOfElements.π (solidFramings p) ⋙ N) : (braidedSpace _⦋1⦌).obj (op p) :=
  ComposableArrows.mk₁ (C := CalculusFunctors p)
    (ObjectProperty.homMk φ : CalculusFunctors.const hA p ⟶ CalculusFunctors.const hN p)

/-- Such strings restrict to such strings. -/
theorem constArrow_restrict {P : PictureCellᵒᵖ ⥤ Type} {α : solidFramings p ⟶ solidFramings q}
    (hα : KeepsVertices α) {β : solidFramings q ⟶ P} {γ : solidFramings p ⟶ P} (h : α ≫ β = γ)
    (φ : CategoryOfElements.π P ⋙ A ⟶ CategoryOfElements.π P ⋙ N) :
    (nerveMap (CalculusFunctors.restrict α hα)).app (op ⦋1⦌) (constArrow hA hN (pullMap β φ)) =
      constArrow hA hN (pullMap γ φ) := by
  subst h
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  rfl

/-- A map between constant families is determined by its string. -/
theorem constArrow_injective {φ ψ : CategoryOfElements.π (solidFramings p) ⋙ A ⟶
    CategoryOfElements.π (solidFramings p) ⋙ N} (h : constArrow hA hN φ = constArrow hA hN ψ) :
    φ = ψ := by
  have h' : (ObjectProperty.homMk φ : CalculusFunctors.const hA p ⟶ CalculusFunctors.const hN p) =
      𝟙 _ ≫ ObjectProperty.homMk ψ ≫ 𝟙 _ :=
    Functor.congr_hom h (homOfLE (zero_le_one (α := Fin 2)))
  rw [Category.id_comp, Category.comp_id] at h'
  exact congrArg (fun t => t.hom) h'

/-- Every string of one functor between constant families is given by such a map. -/
theorem exists_constArrow (s : (braidedSpace _⦋1⦌).obj (op p))
    (h₀ : (braidedSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op p) s =
      ComposableArrows.mk₀ (C := CalculusFunctors p) (CalculusFunctors.const hA p))
    (h₁ : (braidedSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op p) s =
      ComposableArrows.mk₀ (C := CalculusFunctors p) (CalculusFunctors.const hN p)) :
    ∃ φ, constArrow hA hN φ = s := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective (C := CalculusFunctors p) s
  obtain rfl : X = CalculusFunctors.const hA p := Functor.congr_obj h₀ 0
  obtain rfl : Y = CalculusFunctors.const hN p := Functor.congr_obj h₁ 0
  exact ⟨f.hom, rfl⟩

/-- The maps over the simplices with frames, as functors between the two constant fixed points. -/
def frameMaps.arrows : CobordismLurie.liftSSet (frameMaps A N) ⟶ fixedPointSpace _⦋1⦌ where
  app n := ↾fun φ =>
    ⟨{ app c b := ↾fun g => constArrow hA hN
        (pullMap (framesOver.frames (fun i => rotations.eval (g i)) b.unop) φ.down)
       naturality {c d} θ b := by
        apply ConcreteCategory.hom_ext
        intro g
        exact (constArrow_restrict hA hN (keepsVertices_map θ.unop)
          (framesOver.map_frames θ.unop (fun i => rotations.eval (g i)) b.unop) φ.down).symm },
      fun c b h g => (constArrow_restrict hA hN (keepsVertices_turn (rotations.eval h))
        (framesOver.turn_frames (rotations.eval h) (fun i => rotations.eval (g i)) b.unop)
          φ.down).symm⟩
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro φ
    refine Subtype.ext (Functor.functorHom_ext fun c b => ?_)
    apply ConcreteCategory.hom_ext
    intro g
    rfl

/-- A functor of homotopy fixed points with a constant fixed point at one end has the constant
family at this end over all frames. -/
theorem map_app_eq_of_point {n : SimplexCategoryᵒᵖ} {y : (fixedPointSpace _⦋1⦌).obj n}
    {z : (Δ[0] : SSet.{1}).obj n} {i : Fin 2}
    (h : (fixedPointSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app n y =
      (SSet.const (fixedPointSpace.point (Brd.fixedPoint A hA)) : Δ[0] ⟶ _).app n z)
    {c : SimplexCategoryᵒᵖ} (b : n ⟶ c) (g : (homotopyFixedPoints.universalSpace rotations).obj c) :
    (braidedSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app c (y.1.app c b g) =
      ComposableArrows.mk₀ (C := CalculusFunctors c.unop) (CalculusFunctors.const hA c.unop) :=
  (ConcreteCategory.congr_hom (congrArg
    (fun t : (fixedPointSpace _⦋0⦌).obj n => t.1.app c b) h) g).trans
      (ComposableArrows.ext₀ (C := CalculusFunctors c.unop) rfl)

/-- **The functors between two constant homotopy fixed points are the families of maps between their
diagrams over the simplices with frames**: these families are the fibre of source and target. -/
theorem isPullback_frameMaps : IsPullback (frameMaps.arrows hA hN)
    (SSet.stdSimplex.isTerminalObj₀.from _)
    (lift (fixedPointSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (fixedPointSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (lift (SSet.const (fixedPointSpace.point (Brd.fixedPoint A hA)))
      (SSet.const (fixedPointSpace.point (Brd.fixedPoint N hN)))) := by
  refine isPullback_of_forall_app (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    (fun n φ ψ h _ => ?_) fun n y z h => ?_
  · rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_)
    refine Functor.functorHom_ext fun c b => ConcreteCategory.hom_ext _ _ fun g => ?_
    exact ComposableArrows.ext₀ (C := CalculusFunctors c.unop) rfl
  · rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_)
    refine Functor.functorHom_ext fun c b => ConcreteCategory.hom_ext _ _ fun g => ?_
    exact ComposableArrows.ext₀ (C := CalculusFunctors c.unop) rfl
  · refine ULift.down_injective (ext_pullMap fun p g b => constArrow_injective hA hN ?_)
    exact ConcreteCategory.congr_hom (congrArg (fun t => t.1.app (op p) b.op) h)
      fun i => ULift.up (g i)
  · choose φ hφ using fun (p : SimplexCategory)
        (g : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3)) (b : p ⟶ n.unop) =>
      exists_constArrow hA hN (y.1.app (op p) b.op fun i => ULift.up (g i))
        (map_app_eq_of_point hA (congrArg Prod.fst h) _ _)
        (map_app_eq_of_point hN (congrArg Prod.snd h) _ _)
    obtain ⟨ψ, hψ⟩ := exists_glued_map φ (fun p q θ g b => constArrow_injective hA hN (by
        refine (hφ _ _ _).trans ((ConcreteCategory.congr_hom (y.1.naturality θ.op b.op)
          fun i => ULift.up (g i)).trans ?_)
        refine (congrArg ((braidedSpace _⦋1⦌).map θ.op) (hφ q g b).symm).trans ?_
        exact constArrow_restrict hA hN (keepsVertices_map θ) (β := 𝟙 _) (Category.comp_id _) _))
      fun p h g b => constArrow_injective hA hN (by
        refine (hφ _ _ _).trans ((y.2 (op p) b.op (ULift.up h) fun i => ULift.up (g i)).trans ?_)
        refine (congrArg (smulApp rotations (braidedSpace _⦋1⦌) _) (hφ p g b).symm).trans ?_
        exact constArrow_restrict hA hN (keepsVertices_turn h) (β := 𝟙 _) (Category.comp_id _) _)
    refine ⟨ULift.up ψ, Subtype.ext (Functor.functorHom_ext fun c b =>
      ConcreteCategory.hom_ext _ _ fun g => ?_), point_obj_ext _ _⟩
    exact (congrArg (constArrow hA hN) (hψ c.unop (fun i => rotations.eval (g i)) b.unop)).trans
      (hφ _ _ _)

/-- A map of diagrams on all pictures, as a functor between the constant families over a simplex. -/
def constArrow.ofHom (u : A ⟶ N) (p : SimplexCategory) : (braidedSpace _⦋1⦌).obj (op p) :=
  constArrow hA hN (Functor.whiskerLeft (CategoryOfElements.π (solidFramings p)) u)

/-- Such functors restrict to such functors. -/
theorem constArrow.restrict_ofHom {α : solidFramings p ⟶ solidFramings q} (hα : KeepsVertices α)
    (u : A ⟶ N) : (nerveMap (CalculusFunctors.restrict α hα)).app (op ⦋1⦌) (ofHom hA hN u q) =
      ofHom hA hN u p :=
  constArrow_restrict hA hN hα (β := 𝟙 _) (Category.comp_id _)
    (Functor.whiskerLeft (CategoryOfElements.π (solidFramings q)) u)

/-- A map of diagrams on all pictures, as a functor between their constant homotopy fixed points:
the constant family of this map. -/
def fixedPointSpace.arrow (u : A ⟶ N) : (fixedPointSpace _⦋1⦌) _⦋0⦌ :=
  ⟨Functor.HomObj.ofNatTrans (SSet.const (constArrow.ofHom hA hN u ⦋0⦌)), fun c _ g _ => by
    have h := constArrow.restrict_ofHom hA hN (keepsVertices_map (c.unop.const ⦋0⦌ 0)) u
    have h' := constArrow.restrict_ofHom hA hN (keepsVertices_turn (rotations.eval g)) u
    exact h.trans (h'.symm.trans (congrArg (smulApp rotations (braidedSpace _⦋1⦌) g) h.symm))⟩

/-- It is the functor that the constant family of this map over all frames gives. -/
theorem frameMaps.const_arrows (u : A ⟶ N) :
    (SSet.const (ULift.up (ofHom u)) : Δ[0] ⟶ _) ≫ arrows hA hN =
      SSet.const (fixedPointSpace.arrow hA hN u) := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const (Subtype.ext
    (Functor.functorHom_ext fun c b => ConcreteCategory.hom_ext _ _ fun g => ?_)))
  exact (constArrow.restrict_ofHom hA hN (keepsVertices_map (c.unop.const ⦋0⦌ 0)) u).symm

/-- Its source and target are the two constant homotopy fixed points. -/
theorem fixedPointSpace.arrow_comm (u : A ⟶ N) :
    (SSet.const (arrow hA hN u) : Δ[0] ⟶ fixedPointSpace _⦋1⦌) ≫ ends fixedPointSpace =
      𝟙 _ ≫ lift (SSet.const (point (Brd.fixedPoint A hA)))
        (SSet.const (point (Brd.fixedPoint N hN))) := by
  rw [← frameMaps.const_arrows, Category.assoc, (isPullback_frameMaps hA hN).w, ← Category.assoc]
  exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A map of diagrams on all pictures, as a point of the mapping space between their constant
homotopy fixed points: the constant family of this map, with constant paths. -/
def fixedPointSpace.ofHom (u : A ⟶ N) :
    (mapSpace fixedPointSpace (point (Brd.fixedPoint A hA)) (point (Brd.fixedPoint N hN))) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (arrow_comm hA hN u))

/-- **The coherent transformations between two diagrams on all pictures are the functors between
their constant homotopy fixed points**, and a strict map goes to its constant family. -/
theorem exists_isWeakEquivalence_coherentNat_mapSpace (hN' : Published3.IsInjectivelyFibrant N) :
    ∃ f : CobordismLurie.liftSSet (coherentNat A N) ⟶
      mapSpace fixedPointSpace (fixedPointSpace.point (Brd.fixedPoint A hA))
        (fixedPointSpace.point (Brd.fixedPoint N hN)), IsWeakEquivalence f ∧ ∀ u : A ⟶ N,
          SSet.mapπ₀ f (SSet.π₀.mk (ULift.up (coherentNat.ofNatTrans u))) =
            SSet.π₀.mk (fixedPointSpace.ofHom hA hN u) := by
  have := fibration_ends_fixedPointSpace
  obtain ⟨f, hf, h⟩ := exists_isWeakEquivalence_frameMaps (A := A) hN'
    (isFrameFamily_constant hN).isLocallyConstant
  let g := hoPullback.lift (isPullback_frameMaps hA hN).w
  refine ⟨CobordismLurie.liftSSet.map f ≫ g, ?_, fun u => ?_⟩
  · exact (SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map hf).comp
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_frameMaps hA hN))
  · have e := congrArg (SSet.π₀.lift (fun x => SSet.π₀.mk (g.app (op ⦋0⦌) (ULift.up x)))
      fun x y e => SSet.π₀.sound ((SSet.Edge.mk (X := CobordismLurie.liftSSet (frameMaps A N))
        (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)).map g)) (h u)
    let v : Δ[0] ⟶ CobordismLurie.liftSSet (frameMaps A N) :=
      SSet.const (ULift.up (frameMaps.ofHom u))
    have key : v ≫ g = hoPullback.lift (fixedPointSpace.arrow_comm hA hN u) :=
      (hoPullback.comp_lift (isPullback_frameMaps hA hN).w v).trans (hoPullback.lift_congr _
        (frameMaps.const_arrows hA hN u) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    have h₁ : g.app (op ⦋0⦌) (ULift.up (frameMaps.ofHom u)) = SSet.yonedaEquiv (v ≫ g) :=
      congrArg (g.app (op ⦋0⦌)) (SSet.yonedaEquiv_const
        (X := CobordismLurie.liftSSet (frameMaps A N)) (ULift.up (frameMaps.ofHom u))).symm
    exact e.trans (congrArg SSet.π₀.mk (h₁.trans (congrArg SSet.yonedaEquiv key)))

end Supplements

end
