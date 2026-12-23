import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ArrowsFibration

/-!
# Arrows between diagrams as cylinders

The walking cell of index `(1, k)` is the cylinder on the simplices of the later index `k` with
both ends collapsed to points. So maps out of its product with a diagram are the maps out of the
cylinder whose ends do not depend on the later index, and the arrows from a map `e` to a constant
map are the maps over `e` into the arrows into the constant.

## Main definitions

* `HigherFusion.SplitColimits.arrowCellMap`: arrows from maps over a base.

## Main results

* `HigherFusion.SplitColimits.isPullback_arrowCellMap`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CartesianMonoidalCategory (fst snd lift)

namespace HigherFusion.SplitColimits

open Canon Canon.MultiSimplicialSpace Condensation

/-- A map of diagrams of simplicial sets descends along a levelwise surjection as soon as it
identifies what the surjection identifies. -/
theorem exists_desc_of_surjective {J : Type} [SmallCategory J] {X Y Z : J ⥤ SSet.{0}} (π : X ⟶ Y)
    (hπ : ∀ b m, Function.Surjective ((π.app b).app m)) (φ : X ⟶ Z)
    (h : ∀ b m z z', (π.app b).app m z = (π.app b).app m z' →
      (φ.app b).app m z = (φ.app b).app m z') :
    ∃ ψ : Y ⟶ Z, π ≫ ψ = φ := by
  let ψ : ∀ b m, (Y.obj b).obj m → (Z.obj b).obj m := fun b m y =>
    (φ.app b).app m (hπ b m y).choose
  have hψ : ∀ b m z, ψ b m ((π.app b).app m z) = (φ.app b).app m z := fun b m z =>
    h b m _ _ (hπ b m _).choose_spec
  refine ⟨{ app := fun b => { app := fun m => ↾ψ b m, naturality := fun m m' f => ?_ }
            naturality := fun b b' f => ?_ }, ?_⟩
  · ext y
    obtain ⟨z, rfl⟩ := hπ b m y
    exact (congrArg (ψ b m') (NatTrans.naturality_apply (π.app b) f z).symm).trans
      ((hψ b m' _).trans ((NatTrans.naturality_apply (φ.app b) f z).trans
        (congrArg (fun t => (Z.obj b).map f t) (hψ b m z).symm)))
  · refine SSet.hom_ext fun m => ?_
    ext y
    obtain ⟨z, rfl⟩ := hπ b m y
    exact (congrArg (ψ b' m)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (π.naturality f) m) z).symm).trans
      ((hψ b' m _).trans ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (φ.naturality f) m) z).trans
          (congrArg (fun t => (Z.map f).app m t) (hψ b m z).symm)))
  · refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
    ext z
    exact hψ b m z

section Cell

variable (k : Fin 1 → SimplexCategory)

/-- The walking cell at the simplex `a` of the first index and `k` of the second. -/
abbrev cellAt (a : ℕ) : MultiSimplicialSpace.{0} 2 :=
  (NUpleSimplicialSpace.cell.{0} 2).obj ((consFunctor 1).obj (⦋a⦌, k))

/-- The ends of the walking cell at an edge of the first index. -/
abbrev endCell (v : Fin 2) : cellAt k 0 ⟶ cellAt k 1 :=
  (NUpleSimplicialSpace.cell.{0} 2).map
    ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 k) : (⦋0⦌, k) ⟶ (⦋1⦌, k)))

/-- The simplices of the second index. -/
abbrev slab : MultiSimplicialSpace.{0} 2 :=
  (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ yoneda.obj (k 0) ⋙ HigherCat.discrete

/-- The pair of an edge of the first index and a simplex of the second, as a map of indices. -/
def pairHom {a : ℕ} {b : Fin 2 → SimplexCategory} (s : b 0 ⟶ ⦋a⦌) (w : b 1 ⟶ k 0) :
    b ⟶ (consFunctor 1).obj (⦋a⦌, k) := fun i =>
  match i with
  | 0 => s
  | 1 => w

/-- The cylinder of simplices of the second index maps to the walking cell. -/
def toArrowCell : cylinder (slab k) ⟶ cellAt k 1 where
  app b :=
    { app := fun m => ↾fun z => ⟨Quot.mk _ (pairHom k (SSet.stdSimplex.objEquiv z.1.2) z.2)⟩
      naturality := fun _ _ _ => rfl }
  naturality b b' f := by
    refine SSet.hom_ext fun m => ?_
    ext z
    refine ULift.ext _ _ (congrArg (Quot.mk _) (funext fun i => ?_))
    fin_cases i <;> rfl

/-- The simplices of the second index map to the collapsed end. -/
def toObjectCell : slab k ⟶ cellAt k 0 where
  app b :=
    { app := fun m => ↾fun w => ⟨Quot.mk _ (pairHom k (SimplexCategory.const _ _ 0) w)⟩
      naturality := fun _ _ _ => rfl }
  naturality b b' f := by
    refine SSet.hom_ext fun m => ?_
    ext w
    refine ULift.ext _ _ (congrArg (Quot.mk _) (funext fun i => ?_))
    fin_cases i <;> rfl

/-- Two morphisms to an index are identified in the walking cell only if they are equal or
constant and equal in the first index. -/
theorem eq_or_const_of_quot {b K : Fin 2 → SimplexCategory} {f g : b ⟶ K}
    (h : Quot.mk NUpleSimplicialSpace.CellRel f = Quot.mk NUpleSimplicialSpace.CellRel g) :
    f = g ∨ f 0 = g 0 ∧ ∃ c, f 0 = (b 0).const (K 0) c := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel f g h =>
    obtain ⟨i, hi, c, hc⟩ := h
    fin_cases i
    · exact .inr ⟨hi 0 le_rfl, c, hc⟩
    · exact .inl (funext fun j => hi j (Fin.le_last j))
  | refl f => exact .inl rfl
  | symm f g _ ih =>
    obtain rfl | ⟨e, c, hc⟩ := ih
    · exact .inl rfl
    · exact .inr ⟨e.symm, c, e.symm.trans hc⟩
  | trans f g g' _ _ ih ih' =>
    obtain rfl | ⟨e, c, hc⟩ := ih
    · exact ih'
    obtain rfl | ⟨e', -⟩ := ih'
    · exact .inr ⟨e, c, hc⟩
    · exact .inr ⟨e.trans e', c, hc⟩

/-- Morphisms constant and equal in the first index are identified in the walking cell. -/
theorem quot_eq_of_const {b K : Fin 2 → SimplexCategory} {f g : b ⟶ K} (h : f 0 = g 0)
    {c : Fin ((K 0).len + 1)} (hc : f 0 = (b 0).const (K 0) c) :
    Quot.mk NUpleSimplicialSpace.CellRel f = Quot.mk NUpleSimplicialSpace.CellRel g :=
  Quot.sound ⟨0, fun j hj => by obtain rfl : j = 0 := Fin.le_zero_iff.1 hj; exact h, c, hc⟩

/-- The collapsed ends of the walking cell are points. -/
theorem cellAt_zero_subsingleton {b : (Fin 2 → SimplexCategory)ᵒᵖ} {m : SimplexCategoryᵒᵖ}
    (z z' : ((cellAt k 0).obj b).obj m) : z = z' := by
  obtain ⟨⟨f⟩⟩ := z
  obtain ⟨⟨g⟩⟩ := z'
  refine congrArg ULift.up (quot_eq_of_const (c := 0) ?_ ?_)
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))

variable (S : MultiSimplicialSpace.{0} 2)

/-- The cylinder of a product with simplices of the second index maps to the product with the
walking cell. -/
def toArrowShape : cylinder (S ⊗ slab k) ⟶ S ⊗ cellAt k 1 :=
  lift (cylinderProj _ ≫ fst _ _) (_ ◁ snd S (slab k) ≫ toArrowCell k)

/-- The ends of the cylinder go to the collapsed ends. -/
theorem cylinderEnd_toArrowShape (v : Fin 2) :
    cylinderEnd (S ⊗ slab k) v ≫ toArrowShape k S =
      S ◁ toObjectCell k ≫ S ◁ endCell k v := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext z
  refine Prod.ext rfl (ULift.ext _ _ ?_)
  refine quot_eq_of_const (K := (consFunctor 1).obj (⦋1⦌, k)) (c := v) ?_ ?_ <;>
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- The map to the product with the walking cell is surjective. -/
theorem surjective_toArrowShape (b : (Fin 2 → SimplexCategory)ᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    Function.Surjective (((toArrowShape k S).app b).app m) := by
  rintro ⟨s, ⟨⟨f⟩⟩⟩
  refine ⟨((⟨fun _ => SimplexCategory.const _ _ 0⟩, SSet.stdSimplex.objEquiv.symm (f 0)),
    (s, f 1)), Prod.ext rfl (congrArg ULift.up (congrArg (Quot.mk _) (funext fun i => ?_)))⟩
  fin_cases i
  · exact Equiv.apply_symm_apply _ _
  · rfl

/-- What the map to the product with the walking cell identifies lies at one end. -/
theorem toArrowShape_eq {b : (Fin 2 → SimplexCategory)ᵒᵖ} {m : SimplexCategoryᵒᵖ}
    (z z' : ((cylinder (S ⊗ slab k)).obj b).obj m)
    (h : ((toArrowShape k S).app b).app m z = ((toArrowShape k S).app b).app m z') :
    z = z' ∨ z.2.1 = z'.2.1 ∧ ∃ v, ((cylinderEnd (S ⊗ slab k) v).app b).app m z.2 = z ∧
      ((cylinderEnd (S ⊗ slab k) v).app b).app m z'.2 = z' := by
  obtain ⟨⟨u, σ⟩, s, w⟩ := z
  obtain ⟨⟨u', σ'⟩, s', w'⟩ := z'
  obtain rfl : s = s' := congrArg Prod.fst h
  obtain rfl : u = u' := ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _)
  rcases eq_or_const_of_quot (congrArg (fun t => t.2.down) h) with e | ⟨e, c, hc⟩
  · obtain rfl : σ = σ' := SSet.stdSimplex.objEquiv.injective (congrFun e 0)
    obtain rfl : w = w' := congrFun e 1
    exact .inl rfl
  · refine .inr ⟨rfl, c, ?_, ?_⟩ <;>
      refine Prod.ext (Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _))
        (SSet.stdSimplex.objEquiv.injective ?_)) rfl
    · exact hc.symm
    · exact hc.symm.trans e

end Cell

section Mapping

variable (k : Fin 1 → SimplexCategory) (S : MultiSimplicialSpace.{0} 2)
  (G : MultiSimplicialSpace.{0} 2)

/-- Restriction to the two ends of the product with the walking cell. -/
abbrev cellEnds : mapSpace (S ⊗ cellAt k 1) G ⟶
    mapSpace (S ⊗ cellAt k 0) G ⊗ mapSpace (S ⊗ cellAt k 0) G :=
  lift (mapSpace.precomp (S ◁ endCell k 0) G) (mapSpace.precomp (S ◁ endCell k 1) G)

/-- **Maps out of the product with the walking cell are the maps out of the cylinder with ends
independent of the second index.** -/
theorem isPullback_toArrowShape :
    IsPullback (mapSpace.precomp (toArrowShape k S) G) (cellEnds k S G)
      (lift (mapSpace.precomp (cylinderEnd (S ⊗ slab k) 0) G)
        (mapSpace.precomp (cylinderEnd (S ⊗ slab k) 1) G))
      (mapSpace.precomp (S ◁ toObjectCell k) G ⊗ₘ mapSpace.precomp (S ◁ toObjectCell k) G) := by
  have w : ∀ v, mapSpace.precomp (toArrowShape k S) G ≫
      mapSpace.precomp (cylinderEnd (S ⊗ slab k) v) G =
        mapSpace.precomp (S ◁ endCell k v) G ≫ mapSpace.precomp (S ◁ toObjectCell k) G :=
    fun v => by
      rw [← mapSpace.precomp_comp, cylinderEnd_toArrowShape, mapSpace.precomp_comp]
  refine IsPullback.of_forall_isPullback_app fun l => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · refine congrArg (fun t => NatTrans.app t l) (CartesianMonoidalCategory.hom_ext
      (mapSpace.precomp (toArrowShape k S) G ≫ _) (cellEnds k S G ≫ _) ?_ ?_) <;> simp [w]
  · rintro φ φ' ⟨h, -⟩
    refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
    ext ⟨y, t⟩
    obtain ⟨z, rfl⟩ := surjective_toArrowShape k S b m y
    exact congrArg (fun ψ => (ψ.app b).app m (z, t)) h
  · intro φ xs h
    let Φ : cylinder (S ⊗ slab k) ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ G := φ
    let x : Fin 2 → ((S ⊗ cellAt k 0) ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ G) :=
      ![xs.1, xs.2]
    have hx : ∀ v, Functor.whiskerRight (cylinderEnd (S ⊗ slab k) v) _ ≫ Φ =
        Functor.whiskerRight (S ◁ toObjectCell k) _ ≫ x v :=
      Fin.forall_fin_two.2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    obtain ⟨ψ, hψ⟩ := exists_desc_of_surjective
      (Functor.whiskerRight (toArrowShape k S) (tensorRight (SSet.stdSimplex.obj l.unop)))
      (fun b m ⟨y, t⟩ => (surjective_toArrowShape k S b m y).elim fun z hz =>
        ⟨(z, t), Prod.ext hz rfl⟩) Φ (fun b m ⟨z, t⟩ ⟨z', t'⟩ e => by
        obtain rfl : t = t' := congrArg Prod.snd e
        rcases toArrowShape_eq k S z z' (congrArg Prod.fst e) with rfl | ⟨hs, v, hz, hz'⟩
        · rfl
        · rw [← hz, ← hz']
          refine (congrArg (fun θ => (θ.app b).app m (z.2, t)) (hx v)).trans
            (Eq.trans ?_ (congrArg (fun θ => (θ.app b).app m (z'.2, t)) (hx v)).symm)
          exact congrArg (fun y => ((x v).app b).app m (y, t))
            (Prod.ext hs (cellAt_zero_subsingleton k _ _)))
    refine ⟨ψ, hψ, ?_⟩
    have hend : ∀ v, Functor.whiskerRight (S ◁ endCell k v) _ ≫ ψ = x v := by
      intro v
      refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
      ext ⟨⟨s, c⟩, t⟩
      obtain ⟨⟨f⟩⟩ := c
      let z : ((S ⊗ slab k).obj b).obj m := (s, f 1)
      have hc : ((S ◁ toObjectCell k).app b).app m z = (s, ⟨Quot.mk _ f⟩) :=
        Prod.ext rfl (cellAt_zero_subsingleton k _ _)
      rw [← hc]
      refine Eq.trans ?_ (congrArg (fun θ => (θ.app b).app m (z, t)) (hx v))
      refine Eq.trans ?_ (congrArg (fun θ => (θ.app b).app m
        (((cylinderEnd (S ⊗ slab k) v).app b).app m z, t)) hψ)
      exact congrArg (fun y => (ψ.app b).app m (y, t)) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (cylinderEnd_toArrowShape k S v) b) m) z).symm
    exact Prod.ext (hend 0) (hend 1)

variable (q : (G.obj (op fun _ => ⦋0⦌)) _⦋0⦌) (e : S ⟶ G)

/-- The ends of the arrows from a map to a constant map. -/
abbrev endsPoint : (Δ[0] : SSet.{0}) ⟶ mapSpace (S ⊗ cellAt k 0) G ⊗ mapSpace (S ⊗ cellAt k 0) G :=
  lift (mapPoint (fst S (cellAt k 0) ≫ e)) (mapPoint (constMap G q _))

/-- The ends of the cylinder of maps over a base. -/
theorem track_ends :
    (mapsOver.forget (arrowSource G q) (fst S (slab k) ≫ e) ≫ track G q (S ⊗ slab k)) ≫
        lift (mapSpace.precomp (cylinderEnd (S ⊗ slab k) 0) G)
          (mapSpace.precomp (cylinderEnd (S ⊗ slab k) 1) G) =
      (mapsOver.toPoint (arrowSource G q) (fst S (slab k) ≫ e) ≫ endsPoint k S G q e) ≫
        (mapSpace.precomp (S ◁ toObjectCell k) G ⊗ₘ mapSpace.precomp (S ◁ toObjectCell k) G) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, MonoidalCategory.tensorHom_def,
      CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.lift_fst_assoc, mapPoint_precomp, track_cylinderEnd_zero,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    rw [(mapsOver.isPullback _ _).w]
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, MonoidalCategory.tensorHom_def,
      CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.whiskerRight_snd_assoc,
      CartesianMonoidalCategory.lift_snd_assoc, mapPoint_precomp, track_cylinderEnd_one,
      comp_constMap]
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The arrows given by maps over a base into the arrows into an object. -/
def arrowCellMap : mapsOver (arrowSource G q) (fst S (slab k) ≫ e) ⟶
    mapSpace (S ⊗ cellAt k 1) G :=
  (isPullback_toArrowShape k S G).lift _ _ (track_ends k S G q e)

/-- **Arrows from a map to a constant map are maps over the base into the arrows.** -/
theorem isPullback_arrowCellMap :
    IsPullback (arrowCellMap k S G q e) (mapsOver.toPoint _ _) (cellEnds k S G)
      (endsPoint k S G q e) := by
  refine IsPullback.of_right ?_ (IsPullback.lift_snd _ _ _ _) (isPullback_toArrowShape k S G)
  rw [arrowCellMap, IsPullback.lift_fst]
  have hT := isPullback_track G q (S ⊗ slab k)
  have hM := mapsOver.isPullback (arrowSource G q) (fst S (slab k) ≫ e)
  refine ⟨⟨(track_ends k S G q e).trans (Category.assoc _ _ _)⟩,
    ⟨PullbackCone.isLimitAux' _ fun s => ?_⟩⟩
  have hs := s.condition
  have h₀ : s.fst ≫ mapSpace.precomp (cylinderEnd (S ⊗ slab k) 0) G =
      s.snd ≫ mapPoint (fst S (slab k) ≫ e) := by
    have := congrArg (· ≫ fst _ _) hs
    simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst_assoc,
      mapPoint_precomp, CartesianMonoidalCategory.whiskerLeft_fst_assoc] using this
  have h₁ : s.fst ≫ mapSpace.precomp (cylinderEnd (S ⊗ slab k) 1) G =
      s.snd ≫ mapPoint (constMap G q _) := by
    have := congrArg (· ≫ snd _ _) hs
    simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd_assoc,
      mapPoint_precomp, comp_constMap] using this
  let y := hT.lift s.fst s.snd h₁
  have hy : y ≫ mapSpace.postcomp (S ⊗ slab k) (arrowSource G q) =
      s.snd ≫ mapPoint (fst S (slab k) ≫ e) := by
    rw [← track_cylinderEnd_zero, IsPullback.lift_fst_assoc]
    exact h₀
  refine ⟨hM.lift y s.snd hy, ?_, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, fun {m} e₁ _ => ?_⟩
  · change hM.lift y s.snd hy ≫ _ ≫ _ = _
    rw [IsPullback.lift_fst_assoc, IsPullback.lift_fst]
  · refine hM.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [IsPullback.lift_fst]
    refine hT.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [IsPullback.lift_fst]
    exact (Category.assoc _ _ _).trans e₁

variable {k} {S} {G} {S' : MultiSimplicialSpace.{0} 2}

/-- Arrows from maps over a base are natural in the shape. -/
theorem restrictOver_arrowCellMap (f : S' ⟶ S) :
    restrictOver (arrowSource G q) (f ▷ slab k)
        (show f ▷ slab k ≫ fst S (slab k) ≫ e = fst S' (slab k) ≫ f ≫ e by
          rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]) ≫
      arrowCellMap k S' G q (f ≫ e) =
    arrowCellMap k S G q e ≫ mapSpace.precomp (f ▷ cellAt k 1) G := by
  have hw : ∀ {P P' : MultiSimplicialSpace.{0} 2} (g : P ⟶ P'),
      f ▷ P ≫ S ◁ g = S' ◁ g ≫ f ▷ P' := fun g => (whisker_exchange f g).symm
  have hshape : toArrowShape k S' ≫ f ▷ cellAt k 1 =
      cylinderMap (f ▷ slab k) ≫ toArrowShape k S := by
    simp only [toArrowShape]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [cylinderMap, ← MonoidalCategory.whiskerLeft_comp_assoc]
  refine (isPullback_toArrowShape k S' G).hom_ext ?_ ?_
  · simp only [arrowCellMap, Category.assoc, IsPullback.lift_fst, restrictOver_forget_assoc,
      precomp_track]
    rw [← mapSpace.precomp_comp, hshape, mapSpace.precomp_comp, IsPullback.lift_fst_assoc]
    simp only [Category.assoc]
  · have hc : mapSpace.precomp (f ▷ cellAt k 1) G ≫ cellEnds k S' G =
        cellEnds k S G ≫ (mapSpace.precomp (f ▷ cellAt k 0) G ⊗ₘ
          mapSpace.precomp (f ▷ cellAt k 0) G) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [MonoidalCategory.tensorHom_def, ← mapSpace.precomp_comp, hw]
    have he : endsPoint k S G q e ≫ (mapSpace.precomp (f ▷ cellAt k 0) G ⊗ₘ
        mapSpace.precomp (f ▷ cellAt k 0) G) = endsPoint k S' G q (f ≫ e) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
          CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst_assoc,
          CartesianMonoidalCategory.lift_snd_assoc, mapPoint_precomp, comp_constMap,
          CartesianMonoidalCategory.whiskerRight_fst_assoc]
    simp only [arrowCellMap, Category.assoc, IsPullback.lift_snd, hc, IsPullback.lift_snd_assoc,
      he]
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

end Mapping

end HigherFusion.SplitColimits
