import Canon.Lemmas.DerivedGeometry.RanContractible.CellDiagrams
import Canon.Lemmas.InfinityCat.NerveBarClasses

/-!
# The spaces of maps from a cell are acyclic and constant on the points

Let the derived limits of `A ⊗ W` over the points of `G` vanish in positive degrees and let the
natural families be constant.  Then the diagram of maps from one cell into a complex with
coefficients in the resolutions is acyclic at any nontrivial point, and constant there along the
scalars.

## Main results

* `DerivedGeometry.RanContractible.isAcyclicAt_cellDiagram`
* `DerivedGeometry.RanContractible.isConstantAt_cellConstants`
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology CategoryTheory.SimplicialObject
  TensorProduct InfinityCat.RelativeNerve

noncomputable section

namespace DerivedGeometry.RanContractible

attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

variable {k : Type u} [Field k]

attribute [local instance 2000] CommRing.toRing Functor.hasLimits_moduleCat_succ

section UnitClass

variable {J : Type (u + 1)} [Category.{u} J] (P : J ⥤ Algebras k)
  (W : SemifreeModule (groundAlgebra k).obj) (m : ℤ)

/-- The complex of scalars, at which the classes are taken. -/
abbrev groundCycles : ShortComplex (J ⥤ ModuleCat.{u} k) :=
  (cycleComplex W m).map
    ((Functor.whiskeringLeft J _ (ModuleCat.{u} k)).obj (groundFamily (k := k) (J := J)))

/-- The class of a cycle with scalar coefficients is `1 ⊗` its class. -/
theorem homologyπ_unitClass :
    (groundCycles W m).homologyπ ≫ unitClass P W m =
      (groundCycles W m).iCycles ≫
        unitTensor (P ⋙ ObjectProperty.ι _) (cycleFunctor W m) ≫
          tensorFamilyMap (P ⋙ ObjectProperty.ι _) (groundClass W m) := by
  let f := unitComplex W m (P ⋙ ObjectProperty.ι _) ≫
    toTensorHomology W m (P ⋙ ObjectProperty.ι _)
  let X := tensorFamily (P ⋙ ObjectProperty.ι _) (groundHomology W m)
  have hπ : (trivialComplex X).homologyπ ≫ (trivialComplexHomologyIso X).hom =
      (trivialComplex X).iCycles :=
    (ShortComplex.HomologyData.ofZeros (trivialComplex X) rfl
      rfl).left.homologyπ_comp_homologyIso_hom.trans
      ((ShortComplex.HomologyData.ofZeros (trivialComplex X) rfl rfl).left.cyclesIso_hom_comp_i ▸
        (Category.comp_id _).symm)
  show (groundCycles W m).homologyπ ≫ ShortComplex.homologyMap f ≫
    (trivialComplexHomologyIso X).hom = _
  rw [ShortComplex.homologyπ_naturality_assoc]
  exact (congrArg (ShortComplex.cyclesMap f ≫ ·) hπ).trans (ShortComplex.cyclesMap_i f)

/-- The values of a class with scalar coefficients. -/
theorem exists_unitClass_eq (j : J) (s : (groundCycles W m).homology.obj j) :
    ∃ h : groundHomology W m,
      (unitClass P W m).app j s = (1 : (P.obj j).1) ⊗ₜ[k] h ∧ (h = 0 → s = 0) := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective ((groundCycles W m).homologyπ.app j)).1
    inferInstance s
  let z : (cycleFunctor W m).obj (groundAlgebra k) := (groundCycles W m).iCycles.app j x
  refine ⟨groundClass W m z, congr(($(homologyπ_unitClass P W m)).app j x), fun hz => ?_⟩
  obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz
  have hx : (groundCycles W m).toCycles.app j b = x :=
    (ModuleCat.mono_iff_injective ((groundCycles W m).iCycles.app j)).1 inferInstance
      ((congr(($((groundCycles W m).toCycles_i)).app j b)).trans hb)
  rw [← hx]
  exact congr(($((groundCycles W m).toCycles_comp_homologyπ)).app j b)

/-- Every class is a value of a class with scalar coefficients. -/
theorem exists_unitClass (j : J) (h : groundHomology W m) :
    ∃ s : (groundCycles W m).homology.obj j,
      (unitClass P W m).app j s = (1 : (P.obj j).1) ⊗ₜ[k] h := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  let S := groundCycles W m (J := J)
  let l : S.X₂ ⟶ S.cycles := S.liftCycles (𝟙 _) ((Category.id_comp _).trans rfl)
  refine ⟨S.homologyπ.app j (l.app j z), ?_⟩
  refine (congr(($(homologyπ_unitClass P W m)).app j (l.app j z))).trans ?_
  exact congrArg (fun w => (1 : (P.obj j).1) ⊗ₜ[k] groundClass W m w)
    (congr(($(S.liftCycles_i (𝟙 _) ((Category.id_comp _).trans rfl))).app j z))

end UnitClass

variable (G : Algebras k ⥤ Type u) [Algebra ℚ k] (W : SemifreeModule (groundAlgebra k).obj) (p : ℤ)

omit [Algebra ℚ k] in
/-- A commutative square of module-valued functors, on elements. -/
theorem app_apply_of_comp_eq {I : Type*} [Category* I] {X Y Z U V : I ⥤ ModuleCat.{u + 1} k}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ U} {d : U ⟶ V} {e : V ⟶ Z} (h : a ≫ b = c ≫ d ≫ e) (i : I)
    (x : X.obj i) : b.app i (a.app i x) = e.app i (d.app i (c.app i x)) :=
  congr(($h).app i x)

/-- The classes of a constant: `1 ⊗ h`, with the constant bounding when `h = 0`. -/
theorem exists_constant_class (i : SmallPoints G) {m : ℕ}
    (b : (groupOf.{u, u + 1} (cellGround W p)) _⦋m⦌)
    (hb : HasNoFaces (A := groupOf.{u, u + 1} (cellGround W p)) b) :
    ∃ c : ((mooreChains (cellDiagram G W p)).homology m).obj i,
      IsClassOf (cellDiagram G W p) ((constantValue (cellConstants G W p) i).app (op ⦋m⦌) b) c ∧
      ∃ h : groundHomology W (m + p),
        (cellHomologyIso G W p m).hom.app i c =
            (1 : i.objDown.1.1) ⊗ₜ[k] (ULift.up h : liftModule (groundHomology W (m + p))) ∧
          (h = 0 → Bounds (A := groupOf.{u, u + 1} (cellGround W p)) b) := by
  obtain ⟨c₀, hc₀⟩ := exists_class_of_hasNoFaces
    (G := cellGround W p ⋙ Functor.const (SmallPoints G)) (i := i) hb
  refine ⟨(HomologicalComplex.homologyMap (mooreMap (cellConstants G W p)) m).app i c₀,
    hc₀.map (cellConstants G W p) rfl, ?_⟩
  let s := (cellGroundHomologyIso G W p m).hom.app i c₀
  obtain ⟨h, hh, hs⟩ :=
    exists_unitClass_eq (pointAlgebra G) W (m + p) i.objDown s.down
  refine ⟨h, ?_, fun h0 => (hc₀.bounds_iff).2 ?_⟩
  · refine (app_apply_of_comp_eq (cellConstants_homology G W p m) i c₀).trans ?_
    exact (congrArg (fun t => (liftTensorIso G (groundHomology W (m + p))).hom.app i (ULift.up t))
      hh).trans (liftTensorIso_tmul G _ i _ h)
  · refine (ModuleCat.mono_iff_injective ((cellGroundHomologyIso G W p m).hom.app i)).1
      inferInstance (Eq.trans ?_ (map_zero ((cellGroundHomologyIso G W p m).hom.app i).hom).symm)
    exact ULift.ext _ _ (hs h0)

/-- Every class `1 ⊗ h` is the class of a constant. -/
theorem exists_constant_of_class (i : SmallPoints G) (m : ℕ) (h : groundHomology W (m + p)) :
    ∃ b : (groupOf.{u, u + 1} (cellGround W p)) _⦋m⦌,
      HasNoFaces (A := groupOf.{u, u + 1} (cellGround W p)) b ∧
      ∃ c : ((mooreChains (cellDiagram G W p)).homology m).obj i,
        IsClassOf (cellDiagram G W p) ((constantValue (cellConstants G W p) i).app (op ⦋m⦌) b) c ∧
          (cellHomologyIso G W p m).hom.app i c =
            (1 : i.objDown.1.1) ⊗ₜ[k] (ULift.up h : liftModule (groundHomology W (m + p))) := by
  obtain ⟨s, hs⟩ := exists_unitClass (pointAlgebra G) W (m + p) i.objDown h
  let c₀ := (cellGroundHomologyIso G W p m).inv.app i (ULift.up s)
  obtain ⟨b, hb, hbc⟩ := exists_representative c₀
  refine ⟨b, hb, (HomologicalComplex.homologyMap (mooreMap (cellConstants G W p)) m).app i c₀,
    hbc.map (cellConstants G W p) rfl, ?_⟩
  refine (app_apply_of_comp_eq (cellConstants_homology G W p m) i c₀).trans ?_
  have hc : (cellGroundHomologyIso G W p m).hom.app i c₀ = ULift.up s :=
    congr(($((cellGroundHomologyIso G W p m).inv_hom_id)).app i (ULift.up s))
  refine (congrArg (fun t => (liftTensorIso G (groundHomology W (m + p))).hom.app i
    (((smallDiagram G).map (unitClass (pointAlgebra G) W (m + p))).app i t)) hc).trans ?_
  exact (congrArg (fun t => (liftTensorIso G (groundHomology W (m + p))).hom.app i (ULift.up t))
    hs).trans (liftTensorIso_tmul G _ i _ h)

variable {G}

/-- **The maps from a cell are acyclic at a nontrivial point.** -/
theorem isAcyclicAt_cellDiagram (hG : HasConstantFamilies G) (a₀ : Points G) [Nontrivial a₀.1.1]
    (hvanish : ∀ (M : ModuleCat.{u + 1} k) (q : ℕ), Subsingleton (Cohomology G M (q + 1))) :
    IsAcyclicAt.{u + 1} (cellDiagram G W p) (ULiftHom.objUp a₀) :=
  isAcyclicAt_of_homology hG a₀ hvanish (cellDiagram G W p)
    (fun n => liftModule (groundHomology W (n + p))) (cellHomologyIso G W p)

omit [Algebra ℚ k] in
/-- The classes of one value are equal. -/
theorem eq_of_isClassOf {F : SimplicialObject (SmallPoints G ⥤ ModuleCat.{u + 1} k)}
    {i : SmallPoints G} {m : ℕ} {y : (valuesAt F i) _⦋m⦌}
    {c c' : ((mooreChains F).homology m).obj i} (h : IsClassOf F y c)
    (h' : IsClassOf F y c') :
    c = c' := by
  refine sub_eq_zero.1 ((h.sub h').bounds_iff.1 ⟨0, ?_, fun l => map_zero _⟩)
  rw [sub_self]
  exact map_zero _

/-- **The scalars detect bounds and exhaust the natural families of classes.** -/
theorem isConstantAt_cellConstants (hG : HasConstantFamilies G) (a₀ : Points G)
    [Nontrivial a₀.1.1] : IsConstantAt (cellConstants G W p) (ULiftHom.objUp a₀) where
  bounds m b hb hbd := by
    obtain ⟨c, hc, h, he, h0⟩ := exists_constant_class G W p (ULiftHom.objUp a₀) b hb
    refine h0 ?_
    have hc0 : c = 0 := hc.bounds_iff.1 hbd
    rw [hc0, map_zero] at he
    have := isSplitMono_unit a₀.1 (liftModule (groundHomology W (m + p)))
    exact congrArg ULift.down
      ((ModuleCat.mono_iff_injective (unit a₀.1 (liftModule (groundHomology W (m + p))))).1
        inferInstance (he.symm.trans (map_zero (unit a₀.1 _).hom).symm))
  constant m x hx hnat := by
    choose c hc using fun i => exists_class_of_hasNoFaces (hx i)
    let M := liftModule (groundHomology W (m + p))
    let q : ∀ a : Points G, (coeff.obj M).obj a.1 := fun a =>
      (cellHomologyIso G W p m).hom.app (ULiftHom.objUp a) (c (ULiftHom.objUp a))
    have hq : ∀ {a a' : Points G} (f : a ⟶ a'), (coeff.obj M).map f.1 (q a) = q a' := by
      intro a a' f
      let g := (ULiftHom.up).map f
      have e : ((mooreChains (cellDiagram G W p)).homology m).map g (c _) = c _ :=
        sub_eq_zero.1 ((((hc _).restrict g).sub (hc _)).bounds_iff.1 (hnat g))
      refine Eq.trans ?_ (congrArg ((cellHomologyIso G W p m).hom.app _) e)
      exact (congr($((cellHomologyIso G W p m).hom.naturality g) (c _))).symm
    obtain ⟨w, hw⟩ := hG (forget₂ _ AddCommGrpCat) inferInstance M q hq
    obtain ⟨b, hb, cb, hcb, heb⟩ :=
      exists_constant_of_class G W p (ULiftHom.objUp a₀) m w.down
    refine ⟨b, hb, ((hc _).sub hcb).bounds_iff.2 (sub_eq_zero.2 ?_)⟩
    exact (ModuleCat.mono_iff_injective ((cellHomologyIso G W p m).hom.app _)).1 inferInstance
      ((hw a₀).trans heb.symm)

end DerivedGeometry.RanContractible

end
