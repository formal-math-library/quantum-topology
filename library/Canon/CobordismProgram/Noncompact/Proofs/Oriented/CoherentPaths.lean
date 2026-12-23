import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.CobordismProgram.CalabiYau

/-!
# Paths of coherent transformations in the cobar construction

A coherent transformation is a map into the cobar construction.  Its value there at a point is
joined by the contraction to the constant family on the value of the transformation, and along an
arrow of indices these paths differ by the path that the transformation gives on the arrow.

## Main results

* `CobordismProgram.Oriented.counit_modelValue`: the value at the index.
* `CobordismProgram.Oriented.contractPath_map_counit`: the paths on arrows.
* `CobordismProgram.Oriented.isComposite_contractPath`: the square of these paths.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (fst snd lift)
open Canon (mapSpace)
open Canon.InjectiveReplacement (counit unit contraction)

noncomputable section

namespace CobordismProgram.Oriented

variable {J : Type} [SmallCategory J] {Y : J ⥤ SSet.{0}} {F : J ⥤ SSet.{0}}

/-- The values of a point of a mapping space are natural. -/
theorem map_app_idSimplex {W : J ⥤ SSet.{0}} (m : (mapSpace F W) _⦋0⦌) {j j' : J} (b : j ⟶ j')
    (x : F.obj j _⦋0⦌) :
    (W.map b).app (op ⦋0⦌) ((m.app j).app (op ⦋0⦌) (x, mapSpace.idSimplex (op ⦋0⦌))) =
      (m.app j').app (op ⦋0⦌) ((F.map b).app (op ⦋0⦌) x, mapSpace.idSimplex (op ⦋0⦌)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (m.naturality b) (op ⦋0⦌))
    ((x, mapSpace.idSimplex (op ⦋0⦌)) :
      (F.obj j ⊗ (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0})).obj (op ⦋0⦌))).symm

/-- The path from the constant family on the value of a family at the index to the family. -/
def contractPath (j : J) (z : ((Canon.InjectiveReplacement.obj Y).obj j) _⦋0⦌) :
    Δ[1] ⟶ (Canon.InjectiveReplacement.obj Y).obj j :=
  lift (SSet.const z) (𝟙 _) ≫ contraction Y j

/-- The simplices of the path are those of the contraction. -/
theorem contractPath_app (j : J) (z : ((Canon.InjectiveReplacement.obj Y).obj j) _⦋0⦌)
    {l : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj l) :
    (contractPath j z).app l t = (contraction Y j).app l
      (((Canon.InjectiveReplacement.obj Y).obj j).map
        (SimplexCategory.const l.unop ⦋0⦌ 0).op z, t) := rfl

/-- The ends of the path. -/
theorem vertex_contractPath (j : J) (z) :
    intervalVertex 0 ≫ contractPath (Y := Y) j z =
      SSet.const (((unit Y).app j).app (op ⦋0⦌) ((counit Y j).app (op ⦋0⦌) z)) ∧
    intervalVertex 1 ≫ contractPath (Y := Y) j z = SSet.const z := by
  have h : ∀ i : Fin 2, intervalVertex i ≫ contractPath (Y := Y) j z =
      SSet.const ((contraction Y j).app (op ⦋0⦌) (z, SSet.stdSimplex.obj₀Equiv.symm i)) :=
    fun i => by
    rw [intervalVertex, SSet.const_comp, contractPath_app]
    refine congrArg (fun s => SSet.const ((contraction Y j).app (op ⦋0⦌)
      (s, SSet.stdSimplex.obj₀Equiv.symm i))) ?_
    rw [show (SimplexCategory.const (op ⦋0⦌).unop ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
      congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]
  refine ⟨(h 0).trans (congrArg SSet.const ?_), (h 1).trans (congrArg SSet.const ?_)⟩
  · exact congrArg (fun f => f.app (op ⦋0⦌) z) (Canon.InjectiveReplacement.ι₀_contraction Y j)
  · exact congrArg (fun f => f.app (op ⦋0⦌) z) (Canon.InjectiveReplacement.ι₁_contraction Y j)

/-- Read at another index and evaluated there, the contraction is the prism of the arrow. -/
theorem contraction_counit (j : J) {b' : J} (b : j ⟶ b') {l : SimplexCategoryᵒᵖ}
    (z : ((Canon.InjectiveReplacement.obj Y).obj j).obj l) (t : (Δ[1] : SSet.{0}).obj l) :
    (counit Y b').app l (((Canon.InjectiveReplacement.obj Y).map b).app l
      ((contraction Y j).app l (z, t))) =
    (Canon.InjectiveReplacement.Family.app z
      ((ComposableArrows.mk₀ b').precomp (X := j) b) (𝟙 j)).app l
        (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), t) := by
  have ht : (Canon.InjectiveReplacement.coneMap t 0).app l
      (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop),
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋0⦌ 0)) = t := by
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext i
    change ((if SSet.stdSimplex.asOrderHom t i = 0 then 0
      else Fin.succ (0 : Fin 1) : Fin 2) : ℕ) = (SSet.stdSimplex.asOrderHom t i : ℕ)
    generalize SSet.stdSimplex.asOrderHom t i = q
    fin_cases q <;> rfl
  refine Eq.trans (congrArg (fun s => (Canon.InjectiveReplacement.Family.app z
      ((ComposableArrows.mk₀ b').precomp (X := j) (b ≫ 𝟙 b')) (𝟙 j)).app l
        (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), s)) ht) ?_
  have key : ∀ c c' : j ⟶ b', c = c' →
      HEq ((Canon.InjectiveReplacement.Family.app z
        ((ComposableArrows.mk₀ b').precomp (X := j) c) (𝟙 j)).app l
          (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), t))
        ((Canon.InjectiveReplacement.Family.app z
        ((ComposableArrows.mk₀ b').precomp (X := j) c') (𝟙 j)).app l
          (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), t)) := by
    rintro c _ rfl
    rfl
  exact eq_of_heq (key _ _ (Category.comp_id b))

/-- Evaluated at its index the path is constant. -/
theorem contractPath_counit (j : J) (z) :
    contractPath (Y := Y) j z ≫ counit Y j = SSet.const ((counit Y j).app (op ⦋0⦌) z) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun t => ?_
  have h := contraction_counit (Y := Y) j (𝟙 j)
    (((Canon.InjectiveReplacement.obj Y).obj j).map
      (SimplexCategory.const l.unop ⦋0⦌ 0).op z) t
  rw [CategoryTheory.Functor.map_id] at h
  refine Eq.trans h ?_
  let e : Canon.InjectiveReplacement.restrict (ComposableArrows.mk₀ j)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = (ComposableArrows.mk₀ j).precomp (X := j) (𝟙 j) :=
    ComposableArrows.ext₁ rfl rfl (((ComposableArrows.mk₀ j).map_id (0 : Fin 1)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  let z' := ((Canon.InjectiveReplacement.obj Y).obj j).map
    (SimplexCategory.const l.unop ⦋0⦌ 0).op z
  have key := Canon.InjectiveReplacement.Family.app_restrict z' (ComposableArrows.mk₀ j) (𝟙 j)
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
  rw [Canon.InjectiveReplacement.Family.app_congr z' e] at key
  have hL : ∀ {f : j ⟶ j}, f = 𝟙 j → Y.map f = 𝟙 (Y.obj j) := fun {f} hf => hf ▸ Y.map_id j
  have ha : ∀ {p : j ⟶ j}, p = 𝟙 j →
      Canon.InjectiveReplacement.Family.app z' ((ComposableArrows.mk₀ j).precomp (X := j) (𝟙 j)) p =
        Canon.InjectiveReplacement.Family.app z'
          ((ComposableArrows.mk₀ j).precomp (X := j) (𝟙 j)) (𝟙 j) := fun hp => hp ▸ rfl
  have key' : SSet.stdSimplex.obj l.unop ◁
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
        Canon.InjectiveReplacement.Family.app z' (ComposableArrows.mk₀ j) (𝟙 j) =
      Canon.InjectiveReplacement.Family.app z'
        ((ComposableArrows.mk₀ j).precomp (X := j) (𝟙 j)) (𝟙 j) := by
    refine key.trans ((Category.assoc _ _ _).trans ((congrArg₂ (· ≫ ·) (ha ?_) ?_).trans
      (Category.comp_id _)))
    · exact ((Category.comp_id _).trans (Category.id_comp _)).trans
        ((ComposableArrows.mk₀ j).map_id 0)
    · exact (Y.map_comp _ _).symm.trans (hL ((Category.id_comp _).trans
        ((ComposableArrows.mk₀ j).map_id 0)))
  refine Eq.trans (congrArg (fun f => f.app l
    (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), t)) key').symm ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply (counit Y j)
    (SimplexCategory.const l.unop ⦋0⦌ 0).op z)
  refine congrArg (fun v => (Canon.InjectiveReplacement.Family.app z'
    (ComposableArrows.mk₀ j) (𝟙 j)).app l (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), v)) ?_
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The prisms of a value of the maps into the cobar construction of coherent transformations
are those of the transformation. -/
theorem modelValue_app (j : J) (φ : (coherentNat F Y) _⦋0⦌) (x : F.obj j _⦋0⦌) {m : ℕ}
    (σ : ComposableArrows J m) (a : j ⟶ σ.left) {k : SimplexCategoryᵒᵖ}
    (s : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}).obj k) (v : (Δ[m] : SSet.{0}).obj k) :
    (Canon.InjectiveReplacement.Family.app
      ((((Bridge.coherentNatIso F Y).hom.app (op ⦋0⦌) φ).app j).app (op ⦋0⦌)
        (x, mapSpace.idSimplex (op ⦋0⦌))) σ a).app k (s, v) =
      (φ.1 m σ).app k ((F.map a).app k ((F.obj j).map (SimplexCategory.const k.unop ⦋0⦌ 0).op x),
        v, s) := by
  change (φ.1 m σ).app k ((F.map a).app k ((F.obj j).map (SSet.stdSimplex.objEquiv s).op x), v,
    (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}).map (SSet.stdSimplex.objEquiv s).op
      (mapSpace.idSimplex (op ⦋0⦌))) = _
  rw [show SSet.stdSimplex.objEquiv s = SimplexCategory.const k.unop ⦋0⦌ 0 from
    SimplexCategory.isTerminalZero.hom_ext _ _]
  have : Subsingleton ((SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}).obj k) :=
    ⟨fun s s' => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  exact congrArg (fun w => (φ.1 m σ).app k (_, v, w)) (Subsingleton.elim _ _)

/-- The value of the maps into the cobar construction, evaluated at the index, is the value of
the coherent transformation. -/
theorem counit_modelValue (j : J) (φ : (coherentNat F Y) _⦋0⦌)
    (x : F.obj j _⦋0⦌) :
    (counit Y j).app (op ⦋0⦌)
      ((((Bridge.coherentNatIso F Y).hom.app (op ⦋0⦌) φ).app j).app (op ⦋0⦌)
        (x, mapSpace.idSimplex (op ⦋0⦌))) = (coherentNat.evalAt j x).app (op ⦋0⦌) φ := by
  refine (modelValue_app j φ x _ _ _ _).trans ?_
  rw [show (SimplexCategory.const (op ⦋0⦌).unop ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
      congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]
  erw [F.map_id]
  rw [← coherentNat.universal_evalAt]
  refine congrArg ((φ.1 0 (ComposableArrows.mk₀ j)).app (op ⦋0⦌))
    (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact ((congrArg (fun c => (F.obj j).map c x)
      (show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ from
        congrArg Quiver.Hom.op (Subsingleton.elim _ _))).trans ((F.obj j).map_id_apply _ x)).symm
  · exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- Read along an arrow and evaluated there, the path is the path of the coherent
transformation on the arrow. -/
theorem contractPath_map_counit {j j' : J} (b : j ⟶ j') (φ : (coherentNat F Y) _⦋0⦌)
    (x : F.obj j _⦋0⦌) :
    contractPath j ((((Bridge.coherentNatIso F Y).hom.app (op ⦋0⦌) φ).app j).app (op ⦋0⦌)
        (x, mapSpace.idSimplex (op ⦋0⦌))) ≫ (Canon.InjectiveReplacement.obj Y).map b ≫
          counit Y j' =
      pathMap ((evalEdge b x).app (op ⦋0⦌) φ) := by
  have hP : pathMap ((evalEdge b x).app (op ⦋0⦌) φ) =
      lift (SSet.const x) (lift (𝟙 Δ[1]) (SSet.const φ)) ≫
        coherentNat.universal F Y 1 (ComposableArrows.mk₁ b) := by
    have e : SSet.yonedaEquiv.symm ((evalEdge b x).app (op ⦋0⦌) φ) =
        SSet.yonedaEquiv.symm φ ≫ evalEdge b x := (SSet.yonedaEquiv_symm_comp φ _).symm
    rw [pathMap, e, MonoidalClosed.uncurry_natural_left, evalEdge,
      MonoidalClosed.uncurry_curry]
    rw [SSet.yonedaEquiv_symm_zero]
    exact SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun t => rfl
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun t => ?_
  refine Eq.trans (contraction_counit (Y := Y) j b
    (((Canon.InjectiveReplacement.obj Y).obj j).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
      ((((Bridge.coherentNatIso F Y).hom.app (op ⦋0⦌) φ).app j).app (op ⦋0⦌)
        (x, mapSpace.idSimplex (op ⦋0⦌)))) t) ?_
  have hc : ∀ (y : ((Canon.InjectiveReplacement.obj Y).obj j) _⦋0⦌)
      (s : (SSet.stdSimplex.obj l.unop : SSet.{0}).obj l),
      (Canon.InjectiveReplacement.Family.app (((Canon.InjectiveReplacement.obj Y).obj j).map
        (SimplexCategory.const l.unop ⦋0⦌ 0).op y) ((ComposableArrows.mk₀ j').precomp (X := j) b)
          (𝟙 j)).app l (s, t) =
      (Canon.InjectiveReplacement.Family.app y ((ComposableArrows.mk₀ j').precomp (X := j) b)
          (𝟙 j)).app l
        ((SSet.stdSimplex.map (SimplexCategory.const l.unop ⦋0⦌ 0)).app l s, t) := fun _ _ => rfl
  refine (hc _ _).trans ?_
  refine (modelValue_app j φ x (m := 1) ((ComposableArrows.mk₀ j').precomp (X := j) b) (𝟙 j)
    ((SSet.stdSimplex.map (SimplexCategory.const l.unop ⦋0⦌ 0)).app l
      (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))) t).trans ?_
  erw [F.map_id]
  rw [hP]
  show _ = (((coherentNat F Y).map (SimplexCategory.const l.unop ⦋0⦌ 0).op φ).1 1
    (ComposableArrows.mk₁ b)).app l ((F.obj j).map (SimplexCategory.const l.unop ⦋0⦌ 0).op x, t,
      SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))
  have e : (ComposableArrows.mk₀ j').precomp (X := j) b = ComposableArrows.mk₁ b :=
    ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  have key : ∀ (σ σ' : ComposableArrows J 1), σ = σ' → ∀ (a : (F.obj σ.left).obj l)
      (a' : (F.obj σ'.left).obj l), HEq a a' → ∀ (s : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}).obj l),
      HEq ((φ.1 1 σ).app l (a, t, s)) ((φ.1 1 σ').app l (a', t, s)) := by
    rintro σ _ rfl a a' h s
    obtain rfl := eq_of_heq h
    rfl
  exact eq_of_heq (key _ _ e _ _ HEq.rfl _)

section Kan

variable (hY : ∀ j, SSet.KanComplex (Y.obj j))

include hY in
/-- **The paths to the families and the paths on the arrows.**  Read along an arrow, the path to
a value of the maps into the cobar construction is, up to homotopy, the path of the coherent
transformation on the arrow followed by the path to the value at the target. -/
theorem isComposite_contractPath {j j' : J} (b : j ⟶ j') (φ : (coherentNat F Y) _⦋0⦌)
    (x : F.obj j _⦋0⦌) (z : ((Canon.InjectiveReplacement.obj Y).obj j) _⦋0⦌)
    (hz : z = (((Bridge.coherentNatIso F Y).hom.app (op ⦋0⦌) φ).app j).app (op ⦋0⦌)
      (x, mapSpace.idSimplex (op ⦋0⦌))) :
    HoArrow.IsComposite
      (pathArrow (pathMap ((evalEdge b x).app (op ⦋0⦌) φ) ≫ (unit Y).app j'))
      (pathArrow (contractPath j'
        (((Canon.InjectiveReplacement.obj Y).map b).app (op ⦋0⦌) z)))
      (pathArrow (contractPath j z ≫ (Canon.InjectiveReplacement.obj Y).map b)) := by
  let Y' := Canon.InjectiveReplacement.obj Y
  have := hY j'
  have : SSet.KanComplex (Y'.obj j') :=
    (Canon.InjectiveReplacement.isInjectivelyFibrant hY).kanComplex_obj j'
  let γ := pathMap ((evalEdge b x).app (op ⦋0⦌) φ)
  let P := contractPath j z ≫ Y'.map b
  let z' := (Y'.map b).app (op ⦋0⦌) z
  let ε := counit Y j'
  let η := (unit Y).app j'
  have hγ : P ≫ ε = γ := by
    subst hz
    exact (Category.assoc _ _ _).trans (contractPath_map_counit b φ x)
  have hend : ∀ {A B : SSet.{0}} (R : Δ[1] ⟶ A) (f : A ⟶ B) (i : Fin 2),
      pathEnd (R ≫ f) i = f.app (op ⦋0⦌) (pathEnd R i) := fun R f i ↦
    (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _)
  have hεη : ∀ w : (Y.obj j') _⦋0⦌, ε.app (op ⦋0⦌) (η.app (op ⦋0⦌) w) = w := fun w ↦
    congrArg (fun f ↦ f.app (op ⦋0⦌) w) (Canon.InjectiveReplacement.unit_counit Y j')
  have hP₀ : ∃ w, pathEnd P 0 = η.app (op ⦋0⦌) w := by
    refine ⟨(Y.map b).app (op ⦋0⦌) ((counit Y j).app (op ⦋0⦌) z), ?_⟩
    refine (hend _ _ 0).trans ?_
    rw [pathEnd, (vertex_contractPath j z).1, SSet.yonedaEquiv_const]
    exact (congrArg (fun f ↦ f.app (op ⦋0⦌) ((counit Y j).app (op ⦋0⦌) z))
      ((unit Y).naturality b)).symm
  have hP₁ : pathEnd P 1 = z' := by
    refine (hend _ _ 1).trans ?_
    rw [pathEnd, (vertex_contractPath j z).2, SSet.yonedaEquiv_const]
  have hΛ : ∀ i, pathEnd (contractPath j' z') i = ![η.app (op ⦋0⦌) (ε.app (op ⦋0⦌) z'), z'] i := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [pathEnd, (vertex_contractPath j' z').1, SSet.yonedaEquiv_const]
      rfl
    · rw [pathEnd, (vertex_contractPath j' z').2, SSet.yonedaEquiv_const]
      rfl
  have hu : ∀ i, pathEnd (γ ≫ η) i = η.app (op ⦋0⦌) (ε.app (op ⦋0⦌) (pathEnd P i)) := fun i ↦ by
    rw [hend, ← hγ, hend]
  refine HoArrow.IsComposite.of_map (constSpaceMap ε) (fun _ ↦ ‹SSet.KanComplex (Y'.obj j')›)
    (fun _ ↦ ‹SSet.KanComplex (Y.obj j')›) (fun _ ↦ (Bridge.isWeakEquivalence_iff _).1 ?_)
    (((hu 1).trans (by rw [hP₁]; rfl)).trans (hΛ 0).symm) ?_ (hP₁.trans (hΛ 1).symm) ?_
  · show Canon.IsWeakEquivalence ε
    refine (Canon.IsWeakEquivalence.comp_iff_right
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y j')).1 ?_
    rw [Canon.InjectiveReplacement.unit_counit]
    exact Canon.IsWeakEquivalence.of_isIso _
  · obtain ⟨w, hw⟩ := hP₀
    refine hw.trans ((hu 0).trans ?_).symm
    rw [hw, hεη]
  · rw [pathArrow_map, pathArrow_map, pathArrow_map, contractPath_counit, pathArrow_const,
      Category.assoc, Canon.InjectiveReplacement.unit_counit, Category.comp_id]
    rw [show (contractPath j z ≫ Y'.map b) ≫ ε = γ from hγ]
    obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := isSegalSpace_const (Y.obj j')) (pathArrow γ)
      (p := ⟨pathEnd γ 0⟩) (q := ⟨pathEnd γ 1⟩) rfl rfl
    have h := HoPoint.isComposite_arrow f (𝟙 _)
    rw [Category.comp_id, HoPoint.arrow_id, hf] at h
    convert h using 2
    refine ((hεη (ε.app (op ⦋0⦌) z')).symm.trans ?_).trans ((hend P ε 1).symm.trans ?_)
    · rw [hεη, hP₁]
    · rw [hγ]

end Kan

end CobordismProgram.Oriented
