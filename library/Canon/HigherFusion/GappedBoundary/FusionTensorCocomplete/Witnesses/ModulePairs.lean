import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.CoherentEnds
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.SegalPairs
import Canon.HigherFusion.GappedBoundary.Scalars
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Left and right modules over one algebra

For a left module in the arrows from `x` to `y` and a right module at the unit over one algebra,
the left module and the tensor product of the right one with the identity of `y` lie over one
monad. If they are the two sides of a map out of the walking monad with two modules, the part of
that map between its outer objects is the bar resolution.

## Main results

* `HigherFusion.ModulePairs.π₀_monad_eq_of_isModulePair`: the two monads agree.
* `HigherFusion.ModulePairs.exists_isBarDiagram_of_extension`: the bar resolution.
* `HigherFusion.ModulePairs.exists_isModulePair_of_isBarDiagram`: the modules of a bar resolution.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

open FurtherTheory.GappedBoundary (π₀_eq_of_segalPair exists_barPart_lift evalAt_constDiagram
  pointCells)

noncomputable section

namespace HigherFusion.ModulePairs

section Const

variable {n : ℕ} {S S' X Y : NUpleSimplicialSpace.{0} n}

/-- Restrictions of constant diagrams are constant. -/
theorem precomp_constDiagram (i : S' ⟶ S) (x : X.Obj) :
    (coherentNat.precomp i X).app (op ⦋0⦌) (constDiagram S X x) = constDiagram S' X x := by
  refine (coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
  ext K : 2
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (pointMap X x).app K) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- Images of constant diagrams are constant. -/
theorem postcomp_constDiagram (f : X ⟶ Y) (x : X.Obj) :
    (coherentNat.postcomp S f).app (op ⦋0⦌) (constDiagram S X x) =
      constDiagram S Y (objMap f x) := by
  refine (coherentNat.postcomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
  ext K : 2
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact (congrArg (fun t => t.app (op ⦋0⦌) x) (f.naturality (toZero K.unop).op))

/-- The values of the constant diagram at `x` are the degenerate images of `x`. -/
theorem cellMap_constDiagram (x : X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) (w : (S.obj K) _⦋0⦌) :
    (coherentNat.evalAt K w).app (op ⦋0⦌) (constDiagram S X x) =
      (X.map (toZero K.unop).op).app (op ⦋0⦌) x := by
  refine (coherentNat.evalAt_ofNatTrans _ K w).trans ?_
  change (SSet.stdSimplex.isTerminalObj₀.from (S.obj K) ≫
    SSet.const ((X.map (toZero K.unop).op).app (op ⦋0⦌) x)).app (op ⦋0⦌) w = _
  rw [SSet.comp_const]
  exact (SSet.yonedaEquiv_const _ :)

/-- Objects in one path component have homotopic constant diagrams. -/
theorem π₀_constDiagram_eq {x x' : X.Obj} (h : SSet.π₀.mk x = SSet.π₀.mk x') :
    SSet.π₀.mk (constDiagram S X x) = SSet.π₀.mk (constDiagram S X x') := by
  let c : (Functor.const _).obj (X.obj (op (zeroIndex n))) ⟶ X :=
    { app := fun K => X.map (toZero K.unop).op
      naturality := fun K K' φ => by
        refine (Category.id_comp _).trans ?_
        rw [← X.map_comp]
        exact congrArg X.map (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)) }
  have e : ∀ v : X.Obj, (coherentNat.constMap S c).app (op ⦋0⦌) v = constDiagram S X v :=
    fun v => by
    refine (coherentNat.constMap_app_zero _ _ v).trans (congrArg coherentNat.ofNatTrans ?_)
    ext K : 2
    exact (SSet.const_comp _ _).trans (SSet.comp_const _ _).symm
  rw [← e, ← e]
  exact congrArg (SSet.mapπ₀ (coherentNat.constMap S c)) h

end Const

/-- The value of a constant diagram at a cell is degenerate. -/
theorem cellValue_constDiagram {C : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type}
    {X : NUpleSimplicialSpace.{0} 3}
    (x : X.Obj) (K : (Fin 3 → SimplexCategory)ᵒᵖ) (w : C.obj K) :
    cellValue (constDiagram (C ⋙ discrete) X x) K w =
      (X.map (toZero K.unop).op).app (op ⦋0⦌) x := by
  unfold cellValue
  erw [cellMap_constDiagram]

/-- The value of a constant diagram at an object is that object. -/
theorem cellValue_constDiagram_zero {C : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type}
    {X : NUpleSimplicialSpace.{0} 3}
    (x : X.Obj) (w : C.obj (op (zeroIndex 3))) :
    cellValue (constDiagram (C ⋙ discrete) X x) (op (zeroIndex 3)) w = x := by
  refine (cellValue_constDiagram x _ w).trans ?_
  have h : (toZero (zeroIndex 3)).op = 𝟙 (op (zeroIndex 3)) :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  exact (congrArg (fun t => (X.map t).app (op ⦋0⦌) x) h).trans
    (congrArg (fun t => t.app (op ⦋0⦌) x) (X.map_id _))

/-- Values of a diagram homotopic to a restriction of the image of another. -/
theorem π₀_evalAt_of_eq {n : ℕ} {S S' X Y : NUpleSimplicialSpace.{0} n} {φ : CoherentMap S' Y}
    {i : S' ⟶ S} {f : X ⟶ Y} {a : CoherentMap S X}
    (h : SSet.π₀.mk φ = SSet.π₀.mk ((coherentNat.postcomp S' f).app (op ⦋0⦌)
      ((coherentNat.precomp i X).app (op ⦋0⦌) a)))
    (K : (Fin n → SimplexCategory)ᵒᵖ) (w : (S'.obj K) _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.evalAt K w).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((f.app K).app (op ⦋0⦌)
        ((coherentNat.evalAt K ((i.app K).app (op ⦋0⦌) w)).app (op ⦋0⦌) a)) :=
  (congrArg (SSet.mapπ₀ (coherentNat.evalAt K w)) h).trans (congrArg SSet.π₀.mk (by
    rw [← coherentNat.precomp_evalAt i K w]
    exact congrArg (fun t => t.app (op ⦋0⦌) ((coherentNat.precomp i X).app (op ⦋0⦌) a))
      (coherentNat.postcomp_evalAt f K w)))

section Functoriality

variable {n : ℕ} {S S' S'' X Y Z : NUpleSimplicialSpace.{0} n}

/-- Restricting twice is restricting along the composite. -/
theorem precomp_precomp (i : S'' ⟶ S') (j : S' ⟶ S) (φ : CoherentMap S X) :
    (coherentNat.precomp i X).app (op ⦋0⦌) ((coherentNat.precomp j X).app (op ⦋0⦌) φ) =
      (coherentNat.precomp (i ≫ j) X).app (op ⦋0⦌) φ :=
  (congrArg (fun t => t.app (op ⦋0⦌) φ) (coherentNat.precomp_comp i j X)).symm

/-- Composing twice is composing with the composite. -/
theorem postcomp_postcomp (f : X ⟶ Y) (g : Y ⟶ Z) (φ : CoherentMap S X) :
    (coherentNat.postcomp S g).app (op ⦋0⦌) ((coherentNat.postcomp S f).app (op ⦋0⦌) φ) =
      (coherentNat.postcomp S (f ≫ g)).app (op ⦋0⦌) φ :=
  (congrArg (fun t => t.app (op ⦋0⦌) φ) (coherentNat.postcomp_comp S f g)).symm

/-- Restriction and composition commute. -/
theorem precomp_postcomp_app (i : S' ⟶ S) (f : X ⟶ Y) (φ : CoherentMap S X) :
    (coherentNat.precomp i Y).app (op ⦋0⦌) ((coherentNat.postcomp S f).app (op ⦋0⦌) φ) =
      (coherentNat.postcomp S' f).app (op ⦋0⦌) ((coherentNat.precomp i X).app (op ⦋0⦌) φ) :=
  congrArg (fun t => t.app (op ⦋0⦌) φ) (coherentNat.precomp_postcomp i f)

/-- Restriction respects homotopy. -/
theorem π₀_precomp_congr (i : S' ⟶ S) {φ ψ : CoherentMap S X}
    (h : SSet.π₀.mk φ = SSet.π₀.mk ψ) :
    SSet.π₀.mk ((coherentNat.precomp i X).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((coherentNat.precomp i X).app (op ⦋0⦌) ψ) :=
  congrArg (SSet.mapπ₀ (coherentNat.precomp i X)) h

/-- Composition respects homotopy. -/
theorem π₀_postcomp_congr (f : X ⟶ Y) {φ ψ : CoherentMap S X}
    (h : SSet.π₀.mk φ = SSet.π₀.mk ψ) :
    SSet.π₀.mk ((coherentNat.postcomp S f).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((coherentNat.postcomp S f).app (op ⦋0⦌) ψ) :=
  congrArg (SSet.mapπ₀ (coherentNat.postcomp S f)) h

end Functoriality

section Values

variable {C D : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type} {X Y : NUpleSimplicialSpace.{0} 3}

/-- The values of a restricted map are the values at the images of the cells. -/
theorem cellValue_precomp (i : D ⋙ discrete ⟶ C ⋙ discrete) (φ : CoherentMap (C ⋙ discrete) X)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) (w : D.obj K) :
    cellValue ((coherentNat.precomp i X).app (op ⦋0⦌) φ) K w =
      cellValue φ K ((i.app K).app (op ⦋0⦌) w) :=
  congrArg (fun t => t.app (op ⦋0⦌) φ) (coherentNat.precomp_evalAt i K w)

/-- The values of a composed map are the images of the values. -/
theorem cellValue_postcomp (f : X ⟶ Y) (φ : CoherentMap (C ⋙ discrete) X)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) (w : C.obj K) :
    cellValue ((coherentNat.postcomp _ f).app (op ⦋0⦌) φ) K w =
      (f.app K).app (op ⦋0⦌) (cellValue φ K w) :=
  congrArg (fun t => t.app (op ⦋0⦌) φ) (coherentNat.postcomp_evalAt f K w)

/-- Homotopic maps have values in one component. -/
theorem π₀_cellValue_congr {φ ψ : CoherentMap (C ⋙ discrete) X}
    (h : SSet.π₀.mk φ = SSet.π₀.mk ψ) (K : (Fin 3 → SimplexCategory)ᵒᵖ) (w : C.obj K) :
    SSet.π₀.mk (cellValue φ K w) = SSet.π₀.mk (cellValue ψ K w) := by
  have e := congrArg (SSet.mapπ₀ (coherentNat.evalAt (F := C ⋙ discrete) (G := X) K w)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e

end Values

/-- The modules of a bar diagram form a pair over its algebra, where homotopic objects can be put
for one another. -/
theorem exists_isModulePair_of_isBarDiagram {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : ∀ {a b z : (C.obj (1 : ℕ)).Obj}, SSet.π₀.mk a = SSet.π₀.mk b →
      IsEquivalentObj (C.obj (1 : ℕ)) b z → IsEquivalentObj (C.obj (1 : ℕ)) a z)
    {Alg : CoherentMap monadShape (C.obj (1 : ℕ)) → Prop} {x y : (C.obj (1 : ℕ)).Obj}
    {M : CoherentMap leftModuleShape (C.obj (1 : ℕ))}
    {N : CoherentMap rightModuleShape (C.obj (1 : ℕ))}
    {D : CoherentMap (chainShape BarIndex) ((C.obj (1 : ℕ)).homSpace x y)}
    (h : IsBarDiagram C Alg x y M N D) : ∃ α, Alg α ∧ IsModulePair C α x y M N := by
  obtain ⟨α, R, G, hα, ⟨h₁, hu, h₂, h₃, h₄⟩, hM, hx, -⟩ := h
  refine ⟨α, hα, h₁, hu,
    ⟨(coherentNat.precomp monadToRightModule _).app (op ⦋0⦌) R, ?_, ?_, ?_⟩, fun w hw => ?_⟩
  · rw [← precomp_postcomp_app]
    exact (π₀_precomp_congr _ h₂).trans h₁
  · rw [← precomp_postcomp_app]
    exact (π₀_precomp_congr _ h₃).trans (congrArg SSet.π₀.mk (precomp_constDiagram _ _))
  · rw [← precomp_postcomp_app]
    refine (π₀_precomp_congr _ h₄).trans (Eq.trans ?_ (π₀_precomp_congr monadToLeftModule hM))
    rw [precomp_precomp, precomp_precomp]
    rfl
  · have e := π₀_cellValue_congr hM (op (zeroIndex 3)) w
    rw [cellValue_precomp] at e
    exact hC e.symm (hx ⟨w.1, fun _ => trivial⟩ hw)

section Pairs

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The levels of a complete symmetric monoidal 3-category are Kan complexes. -/
theorem kanComplex_obj (hC : IsSymmetricMonoidalComplete C) (m : SegalGamma)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((C.obj m).obj K) :=
  (hC.2 m).1.1.kanComplex_obj 0 K.unop

/-- Unit objects lie in one path component. -/
theorem π₀_eq_of_isUnitObj (hC : IsSymmetricMonoidalComplete C) {u v : (C.obj (1 : ℕ)).Obj}
    (hu : IsUnitObj C u) (hv : IsUnitObj C v) : SSet.π₀.mk u = SSet.π₀.mk v := by
  obtain ⟨-, e, he⟩ := hu
  obtain ⟨-, e', he'⟩ := hv
  have h := fun x y => (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) x y).1
  exact (h _ _ he).symm.trans ((congrArg (SSet.mapπ₀ ((C.map (SegalGamma.unitHom (1 : ℕ))).app _))
    (hC.1.π₀_mk_obj_zero_eq e e')).trans (h _ _ he'))

/-- A tensor product with a unit as first factor is, up to a path, the second factor. -/
theorem π₀_fold_eq_of_isUnitObj (hC : IsSymmetricMonoidalComplete C) (p : (C.obj (2 : ℕ)).Obj)
    (hu : IsUnitObj C (objMap (C.map (SegalGamma.segalMorphism 2 0)) p)) :
    SSet.π₀.mk (objMap (C.map foldMorphism) p) =
      SSet.π₀.mk (objMap (C.map (SegalGamma.segalMorphism 2 1)) p) := by
  let y := objMap (C.map (SegalGamma.segalMorphism 2 1)) p
  let q := objMap (C.map inclSecond) y
  have hq : ∀ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ), inclSecond ≫ g = 𝟙 _ →
      objMap (C.map g) q = y := fun g h => congrArg (fun t => objMap t y) (map_inclSecond_comp C h)
  have h := π₀_eq_of_segalPair (S := pointCells 3 ⋙ discrete) hC.1 (kanComplex_obj hC)
    (l := constDiagram _ _ p) (l' := constDiagram _ _ q) (by
      rw [postcomp_constDiagram, postcomp_constDiagram]
      refine π₀_constDiagram_eq (π₀_eq_of_isUnitObj hC hu ⟨hC.1, objMap (C.map toZeroHom) y, ?_⟩)
      have e := congrArg (fun t => objMap t y) (map_inclSecond_comp_segalMorphism_zero C)
      exact (show objMap (C.map (SegalGamma.segalMorphism 2 0)) q = _ from e) ▸
        IsEquivalentObj.refl _ _) (by
      rw [postcomp_constDiagram, postcomp_constDiagram, hq _ inclSecond_comp_segalMorphism_one])
  have e := congrArg (SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex 3)) PUnit.unit)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, evalAt_constDiagram, evalAt_constDiagram] at e
  exact (congrArg (SSet.mapπ₀ ((C.map foldMorphism).app _)) e).trans
    (congrArg SSet.π₀.mk (hq _ inclSecond_comp_foldMorphism))

variable {α : CoherentMap monadShape (C.obj (1 : ℕ))} {x y : (C.obj (1 : ℕ)).Obj}
  {M : CoherentMap leftModuleShape (C.obj (1 : ℕ))}
  {N : CoherentMap rightModuleShape (C.obj (1 : ℕ))}

/-- The tensor product of the right module of a pair with the identity of `y` and the left module
restrict to one monad, whatever presents the tensor products. -/
theorem π₀_monad_eq_of_isModulePair (hC : IsSymmetricMonoidalComplete C)
    (hp : IsModulePair C α x y M N) {R : CoherentMap rightModuleShape (C.obj (2 : ℕ))}
    (h₀ : SSet.π₀.mk ((coherentNat.postcomp rightModuleShape
      (C.map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) R) = SSet.π₀.mk N)
    (h₁ : SSet.π₀.mk ((coherentNat.postcomp rightModuleShape
      (C.map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌) R) =
        SSet.π₀.mk (constDiagram rightModuleShape (C.obj (1 : ℕ)) y)) :
    SSet.π₀.mk ((coherentNat.precomp monadToRightModule _).app (op ⦋0⦌)
        ((coherentNat.postcomp rightModuleShape (C.map foldMorphism)).app (op ⦋0⦌) R)) =
      SSet.π₀.mk ((coherentNat.precomp monadToLeftModule _).app (op ⦋0⦌) M) := by
  obtain ⟨hN, -, ⟨P, p₀, p₁, p₂⟩, -⟩ := hp
  rw [precomp_postcomp_app]
  refine (π₀_postcomp_congr _ (π₀_eq_of_segalPair hC.1 (kanComplex_obj hC) ?_ ?_)).trans p₂
  · rw [← precomp_postcomp_app, p₀]
    exact (π₀_precomp_congr _ h₀).trans hN
  · rw [← precomp_postcomp_app, p₁]
    exact (π₀_precomp_congr _ h₁).trans (congrArg SSet.π₀.mk (precomp_constDiagram _ _))

/-- The value at an object of a tensor product of a module at the unit with the identity of `y`
is `y`. -/
theorem π₀_cellValue_fold (hC : IsSymmetricMonoidalComplete C) {S : Set (Fin 3)}
    {ν : CoherentMap (moduleSubShape S) (C.obj (1 : ℕ))}
    {R : CoherentMap (moduleSubShape S) (C.obj (2 : ℕ))}
    (h₀ : SSet.π₀.mk ((coherentNat.postcomp _
      (C.map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) R) = SSet.π₀.mk ν)
    (h₁ : SSet.π₀.mk ((coherentNat.postcomp _
      (C.map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌) R) =
        SSet.π₀.mk (constDiagram (moduleSubShape S) (C.obj (1 : ℕ)) y))
    (w : (moduleCells S).obj (op (zeroIndex 3)))
    (hu : IsUnitObj C (cellValue ν (op (zeroIndex 3)) w)) :
    SSet.π₀.mk (cellValue ((coherentNat.postcomp _ (C.map foldMorphism)).app (op ⦋0⦌) R)
      (op (zeroIndex 3)) w) = SSet.π₀.mk y := by
  rw [cellValue_postcomp]
  have e₀ := π₀_cellValue_congr h₀ (op (zeroIndex 3)) w
  have e₁ := π₀_cellValue_congr h₁ (op (zeroIndex 3)) w
  rw [cellValue_postcomp] at e₀ e₁
  rw [cellValue_constDiagram_zero] at e₁
  obtain ⟨-, e, he⟩ := hu
  have h := fun a b => isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) a b
  exact (π₀_fold_eq_of_isUnitObj hC _
    ⟨hC.1, e, (h _ _).2 (((h _ _).1 he).trans e₀.symm)⟩).trans e₁

/-- A module pair has a bar resolution as soon as the left module and the tensor product of the
right one with the identity of `y` are the two sides of a map out of the walking monad with two
modules. -/
theorem exists_isBarDiagram_of_extension (hC : IsSymmetricMonoidalComplete C)
    {Alg : CoherentMap monadShape (C.obj (1 : ℕ)) → Prop} (hα : Alg α)
    (hp : IsModulePair C α x y M N) {R : CoherentMap rightModuleShape (C.obj (2 : ℕ))}
    (h₀ : SSet.π₀.mk ((coherentNat.postcomp rightModuleShape
      (C.map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) R) = SSet.π₀.mk N)
    (h₁ : SSet.π₀.mk ((coherentNat.postcomp rightModuleShape
      (C.map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌) R) =
        SSet.π₀.mk (constDiagram rightModuleShape (C.obj (1 : ℕ)) y))
    {G : CoherentMap moduleShape (C.obj (1 : ℕ))}
    (hM : SSet.π₀.mk ((coherentNat.precomp leftModuleIncl _).app (op ⦋0⦌) G) = SSet.π₀.mk M)
    (hR : SSet.π₀.mk ((coherentNat.postcomp rightModuleShape (C.map foldMorphism)).app (op ⦋0⦌) R) =
      SSet.π₀.mk ((coherentNat.precomp rightModuleIncl _).app (op ⦋0⦌) G)) :
    ∃ D, IsBarDiagram C Alg x y M N D := by
  obtain ⟨hN, hu, -, hx⟩ := hp
  have eq := fun a b => isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) a b
  have hx' : ∀ w : (moduleCells Set.univ).obj (op (zeroIndex 3)), w.1.obj 0 = 0 →
      SSet.π₀.mk (cellValue G (op (zeroIndex 3)) w) = SSet.π₀.mk x := fun w hw => by
    let v : (moduleCells ({2}ᶜ : Set (Fin 3))).obj (op (zeroIndex 3)) := ⟨w.1, fun i => by
      rw [Subsingleton.elim (α := Fin 1) i 0, hw]; decide⟩
    have e := π₀_cellValue_congr hM (op (zeroIndex 3)) v
    rw [cellValue_precomp] at e
    exact e.trans ((eq _ _).1 (hx v hw))
  have hy' : ∀ w : (moduleCells Set.univ).obj (op (zeroIndex 3)), w.1.obj 0 = 2 →
      SSet.π₀.mk (cellValue G (op (zeroIndex 3)) w) = SSet.π₀.mk y := fun w hw => by
    let v : (moduleCells ({0}ᶜ : Set (Fin 3))).obj (op (zeroIndex 3)) := ⟨w.1, fun i => by
      rw [Subsingleton.elim (α := Fin 1) i 0, hw]; decide⟩
    have e := π₀_cellValue_congr hR.symm (op (zeroIndex 3)) v
    rw [cellValue_precomp] at e
    exact e.trans (π₀_cellValue_fold hC h₀ h₁ v (hu v))
  obtain ⟨D, hD⟩ := exists_barPart_lift (kanComplex_obj hC _) G hx' hy'
  exact ⟨D, α, R, G, hα, ⟨hN, hu, h₀, h₁, hR⟩, hM, fun w hw => (eq _ _).2 (hx' w hw), hD⟩

end Pairs

end HigherFusion.ModulePairs
