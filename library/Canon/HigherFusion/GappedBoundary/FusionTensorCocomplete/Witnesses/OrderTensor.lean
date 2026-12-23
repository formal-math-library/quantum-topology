import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.RegularModules
import Canon.Lemmas.HigherFusion.GappedBoundary.CoherentDiscreteValues
import Canon.Lemmas.HigherFusion.GappedBoundary.OrderModuleModel

/-!
# Modules in the ordered monoid of natural numbers

The ordered monoid of natural numbers is a symmetric monoidal category whose homotopy coherent maps
are determined by the numbers of their objects. Every left and right module over a monad of its unit
have a bar resolution there.

## Main results

* `HigherFusion.OrderTensor.eq_of_number_eq`: coherent maps are determined by their objects.
* `HigherFusion.OrderTensor.exists_isBarDiagram_order`: the bar resolutions.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

open CategoryTheory.Limits (IsTerminal)

open FurtherTheory.GappedBoundary (relabel cell_ext_zero exists_barPart_lift)

noncomputable section

namespace HigherFusion.OrderTensor

open CellStrings ModulePairs RegularModules

open OrderModules (number number_point ext_number pair isUnitObj_point_one
  objMap_segalMorphism_zero_pair objMap_segalMorphism_one_pair objMap_fold_pair number_le_of_hom
  number_eq_of_isEquivalentObj)

variable {C Q : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type}

/-- Coherent maps into a space with discrete levels are determined by their values. -/
theorem eq_of_cellValue_eq {φ ψ : CoherentMap (C ⋙ discrete) (Q ⋙ discrete)}
    (h : ∀ K w, cellValue φ K w = cellValue ψ K w) : φ = ψ := by
  refine Subtype.ext (funext fun n => funext fun σ => discrete_hom_ext ?_)
  rintro ⟨x, t, κ⟩
  rw [discrete_app φ.2 σ _ t κ, discrete_app ψ.2 σ _ t κ]
  refine congrArg (Q.map σ.hom) ?_
  have k := congrArg (fun θ => θ.app (op ⦋0⦌) κ) (SSet.yonedaEquiv.injective (h σ.left x))
  have hl : ∀ ω : CoherentFamily (C ⋙ discrete) (Q ⋙ discrete) (SSet.stdSimplex.obj ⦋0⦌),
      (ω.evalAt σ.left x).app (op ⦋0⦌) κ = (ω 0 (ComposableArrows.mk₀ σ.left)).app (op ⦋0⦌)
        (x, SSet.stdSimplex.obj₀Equiv.symm 0, κ) := fun ω =>
    congrArg ((ω 0 (ComposableArrows.mk₀ σ.left)).app (op ⦋0⦌))
      (Prod.ext (const_app_zero_eq (X := SSet.stdSimplex.obj ⦋0⦌) x κ) (Prod.ext
        (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)) rfl))
  exact (hl φ.1).symm.trans (k.trans (hl ψ.1))

/-- The levels of the ordered monoid `ℕ`: chains in it. -/
abbrev orderLevels : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type :=
  (initFunctor 2).op ⋙ (initFunctor 1).op ⋙ (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
    orderNerve (MonoidChain OrderModules.N 1)

/-- Coherent maps into the ordered monoid `ℕ` are determined by the numbers of their objects. -/
theorem eq_of_number_eq {φ ψ : CoherentMap (C ⋙ discrete) OrderModules.space}
    (h : ∀ v : C.obj (op (zeroIndex 3)), number (cellValue φ _ v) = number (cellValue ψ _ v)) :
    φ = ψ := by
  refine eq_of_cellValue_eq (C := C) (Q := orderLevels) fun K w => ?_
  refine OrderHom.ext _ _ (funext fun i => MonoidChain.ext_one ?_)
  let g : K ⟶ op (zeroIndex 3) := Quiver.Hom.op
    (fun r => SimplexCategory.const ⦋0⦌ (K.unop r) (if hr : r = 0 then hr ▸ i else 0))
  have e : ∀ χ : CoherentMap (C ⋙ discrete) OrderModules.space,
      number (cellValue χ _ (C.map g w)) =
        ((show Fin _ →o MonoidChain OrderModules.N 1 from cellValue χ K w) i).1 0 1 := fun χ => by
    exact congrArg (fun c => number (π₀DiscreteEquiv (Fin 1 →o MonoidChain OrderModules.N 1) c))
      (π₀_cellValue_map χ g w)
  exact (e φ).symm.trans ((h _).trans (e ψ))

/-- In the ordered monoid `ℕ` the arrows from a number to one that is not smaller form a point. -/
theorem nonempty_isTerminal_order {x y : OrderModules.space.Obj} (hxy : number x ≤ number y)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    Nonempty (IsTerminal ((OrderModules.space.homSpace x y).obj K)) := by
  let f := (lift (OrderModules.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (OrderModules.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K
  let g := (lift (OrderModules.space.objPoint x) (OrderModules.space.objPoint y)).app K
  have hZ : HasConstantPaths
      ((OrderModules.space.curry _⦋0⦌ ⊗ OrderModules.space.curry _⦋0⦌).obj K) :=
    (hasConstantPaths_discrete _).tensor (hasConstantPaths_discrete _)
  have hmem : ∀ s : Fin 2 →o MonoidChain OrderModules.N 1,
      f.app (op ⦋0⦌) s = g.app (op ⦋0⦌) pointVertex ↔
        (s 0).1 0 1 = number x ∧ (s 1).1 0 1 = number y := fun s => by
    constructor
    · intro h
      exact ⟨congrArg (fun t : _ × _ => number (show OrderModules.space.Obj from t.1)) h,
        congrArg (fun t : _ × _ => number (show OrderModules.space.Obj from t.2)) h⟩
    · rintro ⟨h₀, h₁⟩
      exact Prod.ext (ext_number h₀) (ext_number h₁)
  have hunique : ∀ s t : discreteFibre f g, s = t := fun s t => by
    obtain ⟨s₀, s₁⟩ := (hmem s.1).1 s.2
    obtain ⟨t₀, t₁⟩ := (hmem t.1).1 t.2
    refine Subtype.ext (OrderHom.ext _ _ (funext fun i => MonoidChain.ext_one ?_))
    match i with
    | 0 => exact s₀.trans t₀.symm
    | 1 => exact s₁.trans t₁.symm
  let e : Fin 2 →o MonoidChain OrderModules.N 1 :=
    ⟨fun i => if i = 0 then MonoidChain.ofList [number x] 1 else MonoidChain.ofList [number y] 1,
      fun i j h => by
        fin_cases i <;> fin_cases j <;>
          simp_all [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry]⟩
  let s₀ : discreteFibre f g :=
    ⟨e, (hmem e).2 ⟨MonoidChain.ofList_one_entry _, MonoidChain.ofList_one_entry _⟩⟩
  exact ⟨IsTerminal.ofIso (IsTerminal.ofUniqueHom
    (fun _ => SSet.const (Y := discrete.obj (discreteFibre f g)) s₀) fun _ m =>
      discrete_hom_ext fun _ => hunique _ _) (discreteFibreIso hZ f g).symm⟩

/-- The tensor product of two objects of the ordered monoid is their product. -/
theorem number_fold (p : (OrderModules.gamma.obj (2 : ℕ)).Obj) :
    number (objMap (OrderModules.gamma.map foldMorphism) p) =
      number (objMap (OrderModules.gamma.map (SegalGamma.segalMorphism 2 0)) p) *
        number (objMap (OrderModules.gamma.map (SegalGamma.segalMorphism 2 1)) p) := by
  let c : MonoidChain OrderModules.N 2 := (show Fin 1 →o MonoidChain OrderModules.N 2 from p) 0
  have h₀ : number (objMap (OrderModules.gamma.map (SegalGamma.segalMorphism 2 0)) p) = c.1 0 1 :=
    MonoidChain.push_segalMorphism (0 : Fin 2) c
  have h₁ : number (objMap (OrderModules.gamma.map (SegalGamma.segalMorphism 2 1)) p) = c.1 1 2 :=
    MonoidChain.push_segalMorphism (1 : Fin 2) c
  rw [h₀, h₁]
  exact (MonoidChain.push_step _ c (0 : Fin 1)).trans (by
    simp [Fin.prod_univ_two, TensorCat.foldMorphism])

/-- The unit objects of the ordered monoid are the object `1`. -/
theorem number_eq_one_of_isUnitObj {z : OrderModules.space.Obj}
    (h : IsUnitObj OrderModules.gamma z) : number z = 1 := by
  obtain ⟨-, e, he⟩ := h
  refine (number_eq_of_isEquivalentObj he).symm.trans ?_
  exact (MonoidChain.push_step _ _ (0 : Fin 1)).trans (by simp)

/-- In the ordered monoid `ℕ`, a symmetric monoidal category, every left and right module over a
monad of the unit have a bar diagram. -/
theorem exists_isBarDiagram_order {α : CoherentMap monadShape OrderModules.space}
    {x y : OrderModules.space.Obj} {M : CoherentMap leftModuleShape OrderModules.space}
    {N : CoherentMap rightModuleShape OrderModules.space}
    (h : IsModulePair OrderModules.gamma α x y M N) :
    ∃ D, IsBarDiagram OrderModules.gamma (fun _ => True) x y M N D := by
  obtain ⟨hN, hu, ⟨P, p₀, p₁, p₂⟩, hx⟩ := h
  have key : ∀ {S : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type} {φ ψ : CoherentMap (S ⋙ discrete)
      OrderModules.space}, SSet.π₀.mk φ = SSet.π₀.mk ψ → ∀ w,
      number (cellValue φ (op (zeroIndex 3)) w) = number (cellValue ψ (op (zeroIndex 3)) w) :=
    fun h w => congrArg (fun c => number ((π₀DiscreteEquiv
      (Fin 1 →o MonoidChain OrderModules.N 1)) c)) (π₀_cellValue_congr h (op (zeroIndex 3)) w)
  have hα : number (cellValue α (op (zeroIndex 3)) monadPoint) = 1 := by
    refine (key hN monadPoint).symm.trans ?_
    rw [cellValue_precomp]
    exact number_eq_one_of_isUnitObj (hu _)
  have hy : ∀ w : (moduleCells {2}ᶜ).obj (op (zeroIndex 3)), w.1.obj 0 = 1 →
      number (cellValue M (op (zeroIndex 3)) w) = number y := fun w hw => by
    have e := key p₂ monadPoint
    rw [cellValue_postcomp, cellValue_precomp] at e
    have e₀ := key p₀ monadPoint
    have e₁ := key p₁ monadPoint
    rw [cellValue_postcomp] at e₀ e₁
    rw [cellValue_constDiagram_zero] at e₁
    have hw' : w = ((monadToLeftModule.app (op (zeroIndex 3))).app (op ⦋0⦌) monadPoint) :=
      Subtype.ext (cell_ext_zero (funext fun i => by
        rw [Subsingleton.elim (α := Fin 1) i 0, hw]
        exact (monadPoint.2 0).symm))
    rw [hw']
    refine e.symm.trans ((number_fold _).trans ?_)
    refine (congrArg₂ (· * ·) (e₀.trans hα) e₁).trans (one_mul _)
  let t : moduleShape ⟶ leftModuleShape :=
    relabel lastToMiddle monotone_lastToMiddle lastToMiddle_spec
      (fun o _ => by fin_cases o <;> simp [lastToMiddle])
  let G : CoherentMap moduleShape OrderModules.space := (coherentNat.precomp t _).app (op ⦋0⦌) M
  have hG₀ : ∀ w : (moduleCells Set.univ).obj (op (zeroIndex 3)), w.1.obj 0 = 0 →
      cellValue G (op (zeroIndex 3)) w = x := fun w hw => by
    refine ext_number ?_
    rw [cellValue_precomp]
    exact number_eq_of_isEquivalentObj (hx _ (congrArg lastToMiddle hw))
  have hG : ∀ w : (moduleCells Set.univ).obj (op (zeroIndex 3)), w.1.obj 0 ≠ 0 →
      cellValue G (op (zeroIndex 3)) w = y := fun w hw => by
    refine ext_number ?_
    rw [cellValue_precomp]
    refine hy _ ?_
    change lastToMiddle (w.1.obj 0) = 1
    revert hw
    generalize w.1.obj 0 = o
    fin_cases o <;> simp [lastToMiddle]
  have kX : ∀ K, SSet.KanComplex (OrderModules.space.obj K) := fun K => discrete_kanComplex _
  obtain ⟨D, hD⟩ := exists_barPart_lift kX G (fun w hw => congrArg SSet.π₀.mk (hG₀ w hw))
    fun w hw => congrArg SSet.π₀.mk (hG w (by rw [hw]; decide))
  have seg : ∀ k : Fin 2, (coherentNat.postcomp rightModuleShape
      (OrderModules.gamma.map (SegalGamma.segalMorphism 2 k))).app (op ⦋0⦌)
        (constDiagram rightModuleShape _ (pair 1 (number y))) =
      constDiagram rightModuleShape _ (OrderModules.point (if k = 0 then 1 else number y)) :=
      fun k => by
    refine (postcomp_constDiagram _ _).trans (congrArg (constDiagram _ _) ?_)
    fin_cases k
    · exact objMap_segalMorphism_zero_pair _ _
    · exact objMap_segalMorphism_one_pair _ _
  refine ⟨D, α, constDiagram rightModuleShape _ (pair 1 (number y)), G, trivial,
    ⟨hN, hu, congrArg SSet.π₀.mk ((seg 0).trans (eq_of_number_eq fun w => ?_)),
      congrArg SSet.π₀.mk ((seg 1).trans (congrArg (constDiagram _ _)
        (ext_number (number_point _)))),
      congrArg SSet.π₀.mk (eq_of_number_eq fun w => ?_)⟩,
    congrArg SSet.π₀.mk (eq_of_number_eq fun w => ?_), fun w hw => ?_, hD⟩
  · rw [cellValue_constDiagram_zero]
    exact (number_point _).trans (number_eq_one_of_isUnitObj (hu w)).symm
  · rw [postcomp_constDiagram, cellValue_constDiagram_zero, cellValue_precomp]
    refine Eq.trans ?_ (congrArg number
      (hG ((rightModuleIncl.app (op (zeroIndex 3))).app (op ⦋0⦌) w) (w.2 0))).symm
    rw [objMap_fold_pair, number_point, one_mul]
  · rw [cellValue_precomp, cellValue_precomp]
    refine congrArg (fun v => number (cellValue M _ v))
      (Subtype.ext (cell_ext_zero (funext fun i => ?_)))
    exact if_neg (w.2 i)
  · rw [hG₀ w hw]
    exact isEquivalentObj_self _ _

end HigherFusion.OrderTensor
