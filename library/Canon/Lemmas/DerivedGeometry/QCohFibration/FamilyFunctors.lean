import Canon.Lemmas.DerivedGeometry.QCohFibration

/-!
# Families of functors to quasi-coherent sheaves as functors of coCartesian fibrations

Let `T` be a category over `Cᵒᵖ × Fin_*` and `G` a functor from `C` to prestacks.  A functor from
`T` to the family of the categories `QCoh (G c)`, over `Cᵒᵖ × Fin_*`, that sends coCartesian maps
to coCartesian edges is the same as a family of modules over the pairs of a chain in `T` and dg
points that restricts to functors on the fibres.

## Main results

* `DerivedGeometry.QCohFibration.exists_functor`: the functor of a family.
* `DerivedGeometry.QCohFibration.familyOf`: the family of modules of a functor.
* `DerivedGeometry.QCohFibration.exists_equiv_functors`: families are functors.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.Monadicity InfinityCat.RelativeNerve FurtherNotions
open Export (relativeNerve RelativeNerveSimplex)

noncomputable section

namespace DerivedGeometry

open Prestack QCohFibration

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
  {T : Type (u + 1)} [Category.{u} T] {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {G : C ⥤ Prestack k}
  {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
  {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}

/-! ### The functors on the chains under an object -/

/-- A family sends the pairs of an object and an edge of dg points to coCartesian edges. -/
theorem IsFamilyOver.isCoCartesianEdge_of_σ (h : IsFamilyOver pr G Φ Λ)
    (e : (familyPairs pr G : SSet.{u + 1}) _⦋1⦌) (A : T)
    (he : e.1.1 = (nerve T).σ 0 (nerveEquiv.symm A)) :
    IsCoCartesianEdge (moduleFamilyProj k) (Φ.app _ e) := by
  obtain ⟨⟨t, b, z⟩, hb⟩ := e
  change t = _ at he
  subst he
  let c : C := (pr.obj A).1.unop
  have hA : (operatorToBase pr).app (op ⦋0⦌) (nerveEquiv.symm A) = nerveEquiv.symm (op c) :=
    ComposableArrows.ext₀ rfl
  obtain rfl : b = (CategoryTheory.Functor.const _).obj (op c) :=
    (show (operatorToBase pr).app _ _ = b from hb).symm.trans
      ((σ_naturality_apply (operatorToBase pr) 0 _).trans (congrArg ((nerve Cᵒᵖ).σ 0) hA))
  let x : (operatorFibre pr c : SSet.{u + 1}) _⦋0⦌ :=
    ⟨nerveEquiv.symm A, (vertex_mem_fibre_iff _ _ _).2 hA⟩
  have hx := isCoCartesianEdge_uncurry_coCartesianSections (Λ c) z x
  exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (congrArg
    (fun f : (dgPoints (G.obj c) : SSet.{u + 1}) ⊗ (operatorFibre pr c : SSet.{u + 1}) ⟶
      moduleFamily k => f.app _ (z, (operatorFibre pr c : SSet.{u + 1}).σ 0 x))
    (h.restrict c))).mp hx

/-- The functor of a family on the chains under `c`, whose values at dg points are those of the
family. -/
theorem IsFamilyOver.exists_sheaves (h : IsFamilyOver pr G Φ Λ) (c : C) :
    ∃ N : nerve (ObjectsUnder pr c) ⟶ QCohTensor (G.obj c),
      (dgPoints (G.obj c) : SSet.{u + 1}) ◁ N ≫ values (G.obj c) = pairsUnder pr G c ≫ Φ ∧
      N ≫ qcohProj (G.obj c) = underMap (pr := pr) c ≫ operatorToNFin pr := by
  have hl : (pairsUnder pr G c ≫ Φ) ≫ moduleFamilyProj k = (dgPoints (G.obj c) : SSet.{u + 1}) ◁
      (underMap c ≫ operatorToNFin pr) ≫ dgPoints.algebra (G.obj c) ▷ NFin.{u + 1} := by
    rw [Category.assoc, h.comp_proj]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, σ⟩ => ?_)
    refine Prod.ext ?_ rfl
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (dgPointsMap_algebra (G.map
        ((σ : ComposableArrows (ObjectsUnder pr c) _).obj (Fin.last _)).hom.unop)) d) z :)
  obtain ⟨N, hN₁, hN₂⟩ := exists_hom_coCartesianSections (pairsUnder pr G c ≫ Φ)
    (underMap c ≫ operatorToNFin pr) hl fun e y =>
      h.isCoCartesianEdge_of_σ _ ((y : ComposableArrows (ObjectsUnder pr c) 0).obj 0).left
        ((σ_naturality_apply (underMap c) 0 y).trans
          (congrArg ((nerve T).σ 0) (ComposableArrows.ext₀ rfl)))
  exact ⟨N, (uncurry_eq_familiesMap N).symm.trans hN₁, hN₂⟩

/-- On a chain over `c` the functor on the chains under `c` is that of the family. -/
theorem IsFamilyOver.sheaves_eq (h : IsFamilyOver pr G Φ Λ) {c : C}
    {N : nerve (ObjectsUnder pr c) ⟶ QCohTensor (G.obj c)}
    (hN : (dgPoints (G.obj c) : SSet.{u + 1}) ◁ N ≫ values (G.obj c) = pairsUnder pr G c ≫ Φ)
    (hN₀ : N ≫ qcohProj (G.obj c) = underMap (pr := pr) c ≫ operatorToNFin pr) {n : ℕ}
    (σ : (nerve (ObjectsUnder pr c)) _⦋n⦌) (x : (operatorFibre pr c : SSet.{u + 1}) _⦋n⦌)
    (hσ : underChain σ = x.1) (hc : ∀ j, (σ.obj j).hom ≍ 𝟙 (op c)) :
    N.app _ σ = (Λ c).app _ x := by
  have hr : (dgPoints (G.obj c) : SSet.{u + 1}) ◁ Λ c ≫ values (G.obj c) =
      pairsOver pr G c ≫ Φ :=
    (uncurry_eq_familiesMap (q := moduleFamilyProj k)
      (g := dgPoints.algebra (G.obj c) ▷ NFin.{u + 1}) (Λ c)).symm.trans (h.restrict c)
  refine sheaf_ext (fun m θ z => ?_) ?_
  · have h₁ := congrArg (fun φ : (dgPoints (G.obj c) : SSet.{u + 1}) ⊗ nerve (ObjectsUnder pr c) ⟶
      moduleFamily k => φ.app (op m) (z, (nerve (ObjectsUnder pr c)).map θ.op σ)) hN
    have h₂ := congrArg (fun φ : (dgPoints (G.obj c) : SSet.{u + 1}) ⊗
      (operatorFibre pr c : SSet.{u + 1}) ⟶ moduleFamily k =>
        φ.app (op m) (z, (operatorFibre pr c : SSet.{u + 1}).map θ.op x)) hr
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    refine h₁.trans (Eq.trans (congrArg (Φ.app (op m)) ?_) h₂.symm)
    refine (pairsUnder_eq (𝟙 c) z _ ((operatorFibre pr c : SSet.{u + 1}).map θ.op x) ?_
      (hc _)).trans ?_
    · exact congrArg ((nerve T).map θ.op) hσ
    · rw [G.map_id]
      rfl
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hN₀ _) σ).trans
      ((congrArg ((operatorToNFin pr).app _) hσ).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (h.proj c) _) x).symm)

namespace QCohFibration

omit [Algebra ℚ k] in
/-- The pairs of the chains under two objects agree along the map of dg points. -/
theorem dgPointsMap_pairsUnder {c c' : C} (f : c' ⟶ c) :
    dgPointsMap (G.map f) ▷ nerve (ObjectsUnder pr c) ≫ pairsUnder pr G c =
      (dgPoints (G.obj c') : SSet.{u + 1}) ◁ nerveMap (CostructuredArrow.map f.op) ≫
        pairsUnder pr G c' := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, σ⟩ => ?_)
  refine Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_)))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((G ⋙ dgPointsFunctor k).map_comp f
    ((σ : ComposableArrows (ObjectsUnder pr c) _).obj (Fin.last _)).hom.unop) d) z).symm

/-- The functors on the chains under two objects agree along the pullback. -/
theorem sheaves_pullback {c c' : C} (f : c' ⟶ c)
    {N : nerve (ObjectsUnder pr c) ⟶ QCohTensor (G.obj c)}
    {N' : nerve (ObjectsUnder pr c') ⟶ QCohTensor (G.obj c')}
    (hN : (dgPoints (G.obj c) : SSet.{u + 1}) ◁ N ≫ values (G.obj c) = pairsUnder pr G c ≫ Φ)
    (hN₀ : N ≫ qcohProj (G.obj c) = underMap (pr := pr) c ≫ operatorToNFin pr)
    (hN' : (dgPoints (G.obj c') : SSet.{u + 1}) ◁ N' ≫ values (G.obj c') =
      pairsUnder pr G c' ≫ Φ)
    (hN₀' : N' ≫ qcohProj (G.obj c') = underMap (pr := pr) c' ≫ operatorToNFin pr) :
    N ≫ pullback (G.map f) = nerveMap (CostructuredArrow.map f.op) ≫ N' := by
  refine coCartesianSections_hom_ext ?_ ?_
  · refine (uncurry_eq_familiesMap (N ≫ pullback (G.map f))).trans (Eq.trans ?_
      (uncurry_eq_familiesMap (nerveMap (CostructuredArrow.map f.op) ≫ N')).symm)
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, σ⟩ => ?_)
    have h₁ := congrArg (fun φ : (dgPoints (G.obj c) : SSet.{u + 1}) ⊗ nerve (ObjectsUnder pr c) ⟶
      moduleFamily k => φ.app d ((dgPointsMap (G.map f)).app d z, σ)) hN
    have h₂ := congrArg (fun φ : (dgPoints (G.obj c') : SSet.{u + 1}) ⊗ nerve (ObjectsUnder pr c') ⟶
      moduleFamily k => φ.app d (z, (nerveMap (CostructuredArrow.map f.op)).app d σ)) hN'
    have h₃ := congrArg (fun φ : (dgPoints (G.obj c') : SSet.{u + 1}) ⊗ nerve (ObjectsUnder pr c) ⟶
      (familyPairs pr G : SSet.{u + 1}) => Φ.app d (φ.app d (z, σ))) (dgPointsMap_pairsUnder f)
    exact h₁.trans (h₃.trans h₂.symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (N ≫ ·) (pullback_proj (G.map f))).trans ?_)
    exact hN₀.trans ((congrArg (nerveMap (CostructuredArrow.map f.op) ≫ ·) hN₀').symm.trans
      (Category.assoc _ _ _).symm)

/-! ### Chains under their last objects -/

variable (pr) in
/-- A chain, as a chain of objects under its last object. -/
def underLast {n : ℕ} (t : ComposableArrows T n) :
    ComposableArrows (ObjectsUnder pr (pr.obj (t.obj (Fin.last n))).1.unop) n where
  obj i := CostructuredArrow.mk (Y := t.obj i) (pr.map (t.map (homOfLE (Fin.le_last i)))).1
  map f := CostructuredArrow.homMk (t.map f)
    ((congrArg Prod.fst (pr.map_comp _ _)).symm.trans
      (congrArg (fun g => (pr.map g).1) ((t.map_comp _ _).symm.trans
        (congrArg t.map (Subsingleton.elim _ _)))))

/-- A face of a chain under its last object. -/
theorem map_underLast {n m : SimplexCategory} (ψ : m ⟶ n) (t : ComposableArrows T n.len) :
    (nerveMap (CostructuredArrow.map (pr.map (t.map (homOfLE (Fin.le_last
      (ψ.toOrderHom (Fin.last m.len)))))).1)).app (op m)
        (underLast pr (show ComposableArrows T m.len from (nerve T).map ψ.op t)) =
      (nerve (ObjectsUnder pr _)).map ψ.op (underLast pr t) := by
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i j f => ?_
  · refine congrArg (CostructuredArrow.mk (S := pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1})
      (Y := t.obj (ψ.toOrderHom i))) ?_
    exact (congrArg Prod.fst (pr.map_comp _ _)).symm.trans
      (congrArg (fun g => (pr.map g).1) ((t.map_comp _ _).symm.trans
        (congrArg t.map (Subsingleton.elim _ _))))
  · have key : ∀ {c : C} {X Y X' Y' : ObjectsUnder pr c} (hX : X = X') (hY : Y' = Y) (g : X' ⟶ Y')
        (a : X ⟶ Y), a.left ≍ g.left → a = eqToHom hX ≫ g ≫ eqToHom hY := by
      rintro c X Y _ Y' rfl rfl g a h
      refine CostructuredArrow.hom_ext _ _ ((eq_of_heq h).trans ?_)
      simp
    exact key _ _ _ _ HEq.rfl

variable (C) in
/-- The chains of `Cᵒᵖ`, in the universe of the simplicial sets. -/
def toAsSmall : (nerve Cᵒᵖ : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} Cᵒᵖ) where
  app _ := ↾fun t => (t ⋙ AsSmall.up : ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) _)
  naturality _ _ _ := rfl

variable (pr) in
/-- The map from the nerve of a category over `Cᵒᵖ × Fin_*` to the base of the family of sheaves. -/
abbrev smallBase : nerve T ⟶ nerve (AsSmall.{u + 1} Cᵒᵖ) :=
  operatorToBase pr ≫ toAsSmall C

/-- The values of compatible functors on the chains under the objects, as a family of sheaves. -/
def sheavesFamily (N : ∀ c, nerve (ObjectsUnder pr c) ⟶ QCohTensor (G.obj c))
    (hN : ∀ {c c' : C} (f : c' ⟶ c),
      N c ≫ pullback (G.map f) = nerveMap (CostructuredArrow.map f.op) ≫ N c') :
    Family (smallBase pr) (diagram G) where
  val n t := (N _).app (op n) (underLast pr t)
  compat {n m} ψ t := by
    refine Eq.trans ?_ ((congrArg ((N _).app (op m)) (map_underLast ψ t)).trans
      (NatTrans.naturality_apply (N _) ψ.op (underLast pr t)))
    refine (diagram_map_app G _ (Category.id_comp _) _).trans ?_
    have h := NatTrans.congr_app (hN (pr.map (t.map (homOfLE (Fin.le_last
      (ψ.toOrderHom (Fin.last m.len)))))).1.unop) (op m)
    have h' := ConcreteCategory.congr_hom h
      (underLast pr (show ComposableArrows T m.len from (nerve T).map ψ.op t))
    exact h'

/-- The last value of a simplex that a family gives. -/
theorem lastValue_toHom {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {K : SSet.{u}}
    {b : K ⟶ nerve I} (φ : Family b F) {n : SimplexCategory} (a : K.obj (op n)) :
    Published3.relativeNerve.lastValue (simplexAt φ.toHom a) = φ.val n a := by
  refine (φ.component_eq a (𝟙 n) (a' := a) (K.map_id_apply _ a).symm rfl).symm.trans ?_
  exact eq_of_heq (map_eqToHom_heq F rfl _)

/-! ### From functors to families -/

section FamilyOf

variable (φ : Family (smallBase pr) (diagram G))

/-- The value of a family of sheaves at a chain of `T` and a simplex of dg points over the same
chain. -/
def valueAt {d : SimplexCategoryᵒᵖ} (t : (nerve T).obj d) (b : ComposableArrows Cᵒᵖ d.unop.len)
    (h : (operatorToBase pr).app d t = b)
    (z : (dgPoints (G.obj (b.obj (Fin.last _)).unop) : SSet.{u + 1}).obj d) :
    (moduleFamily k).obj d :=
  match b, h, z with
  | _, rfl, z => (values _).app d (z, φ.val d.unop t)

/-- The value at a simplex of sheaves that is that of the family. -/
theorem valueAt_eq {d : SimplexCategoryᵒᵖ} (t : (nerve T).obj d)
    (b : ComposableArrows Cᵒᵖ d.unop.len) (h : (operatorToBase pr).app d t = b)
    (z : (dgPoints (G.obj (b.obj (Fin.last _)).unop) : SSet.{u + 1}).obj d)
    (s : (QCohTensor (G.obj (b.obj (Fin.last _)).unop) : SSet.{u + 1}).obj d)
    (hs : φ.val d.unop t ≍ s) :
    valueAt φ t b h z = (values (G.obj (b.obj (Fin.last _)).unop)).app d (z, s) := by
  subst h
  obtain rfl := eq_of_heq hs
  rfl

/-- The family of modules of a family of sheaves. -/
def familyOf : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k where
  app d := ↾fun w => valueAt φ w.1.1 w.1.2.1 w.2 w.1.2.2
  naturality {d d'} θ := ConcreteCategory.hom_ext _ _ fun w => by
    obtain ⟨⟨t, b, z⟩, h⟩ := w
    obtain rfl : (operatorToBase pr).app d t = b := h
    let c : C := (pr.obj ((show ComposableArrows T _ from t).obj (Fin.last _))).1.unop
    let f := pr.map ((show ComposableArrows T _ from t).map
      (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last d'.unop.len)))))
    let s : (QCohTensor (G.obj c) : SSet.{u + 1}).obj d := φ.val d.unop t
    refine Eq.trans ?_ (NatTrans.naturality_apply (values (G.obj c)) θ
      ((z, s) :
        ((dgPoints (G.obj c) : SSet.{u + 1}) ⊗ (QCohTensor (G.obj c) : SSet.{u + 1})).obj d))
    have h := (diagram_map_app G f.1 (Category.id_comp _) _).symm.trans (φ.compat θ.unop t)
    refine Eq.trans ?_ (congrArg (fun s : (QCohTensor (G.obj c) : SSet.{u + 1}).obj d' =>
      (values (G.obj c)).app d' ((dgPoints (G.obj c) : SSet.{u + 1}).map θ z, s)) h)
    rfl

/-- The value of the family of modules at the points carried along a map of a chain. -/
theorem familyOf_map {n m : SimplexCategory} (θ : m ⟶ n) (t : (nerve T).obj (op n))
    (z : (dgPoints (G.obj (pr.obj ((show ComposableArrows T n.len from t).obj
      (Fin.last _))).1.unop) : SSet.{u + 1}).obj (op m)) :
    (values (G.obj (pr.obj ((show ComposableArrows T n.len from t).obj
        (Fin.last _))).1.unop)).app (op m) (z, (QCohTensor (G.obj (pr.obj
          ((show ComposableArrows T n.len from t).obj (Fin.last _))).1.unop) :
            SSet.{u + 1}).map θ.op (φ.val n t)) =
      (familyOf φ).app (op m) ⟨((nerve T).map θ.op t,
        ⟨(operatorToBase pr).app (op m) ((nerve T).map θ.op t),
          (dgPointsMap (G.map (pr.map ((show ComposableArrows T n.len from t).map (homOfLE
            (Fin.le_last (θ.toOrderHom (Fin.last m.len)))))).1.unop)).app (op m) z⟩), rfl⟩ := by
  let c : C := (pr.obj ((show ComposableArrows T n.len from t).obj (Fin.last _))).1.unop
  have h := (diagram_map_app G (pr.map ((show ComposableArrows T n.len from t).map (homOfLE
    (Fin.le_last (θ.toOrderHom (Fin.last m.len)))))).1 (Category.id_comp _) _).symm.trans
      (φ.compat θ t)
  exact (congrArg (fun s : (QCohTensor (G.obj c) : SSet.{u + 1}).obj (op m) =>
    (values (G.obj c)).app (op m) (z, s)) h).symm

end FamilyOf

/-- Families of sheaves over `Fin_*` with the same family of modules are equal. -/
theorem familyOf_injective {φ φ' : Family (smallBase pr) (diagram G)}
    (h₀ : ∀ (n : SimplexCategory) (t : (nerve T).obj (op n)),
      ((diagramProj G).app _).app (op n) (φ.val n t) = (operatorToNFin pr).app (op n) t)
    (h₀' : ∀ (n : SimplexCategory) (t : (nerve T).obj (op n)),
      ((diagramProj G).app _).app (op n) (φ'.val n t) = (operatorToNFin pr).app (op n) t)
    (h : familyOf φ = familyOf φ') : φ = φ' := by
  refine Family.ext (funext fun n => funext fun t => ?_)
  refine sheaf_ext (fun m θ z => ?_) ((h₀ n t).trans (h₀' n t).symm)
  refine (familyOf_map φ θ t z).trans (Eq.trans ?_ (familyOf_map φ' θ t z).symm)
  rw [h]

/-- The family of modules of a functor, at the chains under their last objects. -/
theorem familyOf_sheavesFamily (N : ∀ c, nerve (ObjectsUnder pr c) ⟶ QCohTensor (G.obj c))
    (hN : ∀ {c c' : C} (f : c' ⟶ c),
      N c ≫ pullback (G.map f) = nerveMap (CostructuredArrow.map f.op) ≫ N c')
    (hN' : ∀ c, (dgPoints (G.obj c) : SSet.{u + 1}) ◁ N c ≫ values (G.obj c) =
      pairsUnder pr G c ≫ Φ) :
    familyOf (sheavesFamily N hN) = Φ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_)
  obtain ⟨⟨t, b, z⟩, h⟩ := w
  obtain rfl : (operatorToBase pr).app d t = b := h
  let c : C := (pr.obj ((show ComposableArrows T _ from t).obj (Fin.last _))).1.unop
  refine (congrArg (fun ψ : (dgPoints (G.obj c) : SSet.{u + 1}) ⊗ nerve (ObjectsUnder pr c) ⟶
    moduleFamily k => ψ.app d (z, underLast pr t)) (hN' c)).trans ?_
  refine congrArg (Φ.app d) (Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_))))
  have key : ∀ (f : op c ⟶ op c), f = 𝟙 _ → ((G ⋙ dgPointsFunctor k).map f.unop).app d z = z := by
    rintro _ rfl
    rw [unop_id, CategoryTheory.Functor.map_id]
    rfl
  refine key _ ?_
  exact (congrArg (fun g => (pr.map g).1) ((show ComposableArrows T _ from t).map_id _)).trans
    (congrArg Prod.fst (pr.map_id _))

variable {L : nerve T ⟶ total G}
  (hL : L ≫ proj G = lift (smallBase pr) (operatorToNFin pr))

include hL in
/-- A functor over `Cᵒᵖ × Fin_*` lies over `Cᵒᵖ`. -/
theorem comp_relativeNerve_proj : L ≫ Export.relativeNerve.proj _ = smallBase pr := by
  rw [← lift_fst (Export.relativeNerve.proj (diagram G)) (relativeNerveDesc (diagramProj G)),
    ← Category.assoc, hL, lift_fst]

/-- The values of a functor over `Cᵒᵖ × Fin_*` have its pointed finite sets. -/
theorem proj_ofHom (n : SimplexCategory) (t : (nerve T).obj (op n)) :
    ((diagramProj G).app _).app (op n)
        ((Family.ofHom L (comp_relativeNerve_proj hL)).val n t) =
      (operatorToNFin pr).app (op n) t := by
  have h : L ≫ relativeNerveDesc (diagramProj G) = operatorToNFin pr := by
    rw [← lift_snd (Export.relativeNerve.proj (diagram G)) (relativeNerveDesc (diagramProj G)),
      ← Category.assoc, hL, lift_snd]
  refine (relativeNerveDesc_app (diagramProj G) L (comp_relativeNerve_proj hL) n t).symm.trans ?_
  rw [h]

/-- The value of a functor at a map is coCartesian if the image of the map is so. -/
theorem isCoCartesianEdge_ofHom {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {S K : SSet.{u}}
    (ε : F ⟶ (Functor.const I).obj S)
    (hF : ∀ {i j : I} (f : i ⟶ j) (e : (F.obj i) _⦋1⦌), IsCoCartesianEdge (ε.app i) e →
      IsCoCartesianEdge (ε.app j) ((F.map f).app _ e)) {b : K ⟶ nerve I} (σ : K ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = b) (t : K _⦋1⦌)
    (ht : IsCoCartesianEdge (overProj ε) (σ.app _ t)) :
    IsCoCartesianEdge (ε.app _) ((Family.ofHom σ h).val ⦋1⦌ t) := by
  subst h
  refine (congrArg (IsCoCartesianEdge (ε.app _)) ?_).mpr
    ((isCoCartesianEdge_overProj_iff ε hF _).1 ht)
  exact eq_of_heq (map_eqToHom_heq F rfl _)

include hL in
/-- **The family of modules of a functor over `Cᵒᵖ × Fin_*`** that sends coCartesian maps to
coCartesian edges. -/
theorem isFamilyOver_familyOf
    (hΛ : ∀ c, (operatorFibre pr c).ι ≫ L = Λ c ≫ inclusion G c)
    (hc : ∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
      IsCoCartesianEdge (proj G) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    IsFamilyOver pr G (familyOf (Family.ofHom L (comp_relativeNerve_proj hL))) Λ := by
  have hΛ' (c : C) (n : SimplexCategory) (x : (operatorFibre pr c : SSet.{u + 1}).obj (op n)) :
      (Family.ofHom L (comp_relativeNerve_proj hL)).val n x.1 ≍ (Λ c).app (op n) x := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (hΛ c) (op n)) x
    have h₂ := congr_arg_heq (fun s : RelativeNerveSimplex (diagram G) n => s.family n (𝟙 n)) h₁
    refine (map_eqToHom_heq (diagram G) _ _).trans (h₂.trans ?_)
    exact (map_eqToHom_heq (diagram G) rfl _).trans
      (heq_of_eq (((QCohTensor (G.obj c) : SSet.{u + 1}).map_id_apply (op n) _)))
  refine { comp_proj := ?_, restrict := fun c => ?_, proj := fun c => ?_, isCoCartesianEdge := ?_ }
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_)
    obtain ⟨⟨t, b, z⟩, h⟩ := w
    obtain rfl : (operatorToBase pr).app d t = b := h
    let c : C := (pr.obj ((show ComposableArrows T _ from t).obj (Fin.last _))).1.unop
    let s : (QCohTensor (G.obj c) : SSet.{u + 1}).obj d :=
      (Family.ofHom L (comp_relativeNerve_proj hL)).val d.unop t
    have h₁ := congrArg (fun f : (dgPoints (G.obj c) : SSet.{u + 1}) ⊗
      (QCohTensor (G.obj c) : SSet.{u + 1}) ⟶ DGAlgebra k ⊗ NFin.{u + 1} => f.app d (z, s))
        (familiesMap_comp (q := moduleFamilyProj k)
          (g := dgPoints.algebra (G.obj c) ▷ NFin.{u + 1}))
    exact Eq.trans (congrArg ((moduleFamilyProj k).app d) (valueAt_eq _ t _ rfl z s HEq.rfl))
      (h₁.trans (Prod.ext rfl (proj_ofHom hL d.unop t)))
  · refine (uncurry_eq_familiesMap (Λ c)).trans ?_
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, x⟩ => ?_)
    exact (valueAt_eq _ x.1 ((CategoryTheory.Functor.const _).obj (op c)) _ z ((Λ c).app d x)
      (hΛ' c d.unop x)).symm
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have hx : (operatorToBase pr).app d x.1 = (CategoryTheory.Functor.const _).obj (op c) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (InfinityCat.fibre_ι_comp (operatorToBase pr) (nerveEquiv.symm (op c))) d) x).trans rfl
    have key : ∀ (b : ComposableArrows Cᵒᵖ d.unop.len) (_ : (operatorToBase pr).app d x.1 = b)
        (s : (QCohTensor (G.obj (b.obj (Fin.last _)).unop) : SSet.{u + 1}).obj d),
        (Family.ofHom L (comp_relativeNerve_proj hL)).val d.unop x.1 ≍ s →
          (qcohProj _).app d s = (operatorToNFin pr).app d x.1 := by
      rintro _ rfl s hs
      obtain rfl := eq_of_heq hs
      exact proj_ofHom hL d.unop x.1
    exact key _ hx ((Λ c).app d x) (hΛ' c d.unop x)
  · rintro ⟨⟨t, b, z⟩, h⟩ he -
    obtain rfl : (operatorToBase pr).app _ t = b := h
    refine isCoCartesianEdge_values z _ (isCoCartesianEdge_ofHom (diagramProj G)
      (isCoCartesianEdge_diagram_map G) L (comp_relativeNerve_proj hL) t ?_)
    obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective (show ComposableArrows T 1 from t)
    exact hc f he

/-- **The functor over `Cᵒᵖ × Fin_*` of a family**, from `T` to the family of the categories
`QCoh (G c)`. -/
theorem exists_functor (h : IsFamilyOver pr G Φ Λ) :
    ∃ φ : Family (smallBase pr) (diagram G), familyOf φ = Φ ∧
      φ.toHom ≫ proj G = lift (smallBase pr) (operatorToNFin pr) ∧
      (∀ c, (operatorFibre pr c).ι ≫ φ.toHom = Λ c ≫ inclusion G c) ∧
      ∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
        IsCoCartesianEdge (proj G) (φ.toHom.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  choose N hN hN₀ using h.exists_sheaves
  let φ := sheavesFamily N fun f => sheaves_pullback f (hN _) (hN₀ _) (hN _) (hN₀ _)
  refine ⟨φ, familyOf_sheavesFamily N _ hN, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_,
    fun c => ?_, fun {A B} f hf => ?_⟩
  · rw [Category.assoc, lift_fst, lift_fst]
    exact φ.toHom_proj
  · rw [Category.assoc, lift_snd, lift_snd]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
    refine (congrArg (((diagramProj G).app _).app d) (lastValue_toHom φ t)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hN₀ _) d) (underLast pr t)
  · let c' := AsSmall.up.{u, u + 1, u + 1}.obj (op c)
    have hb : (operatorFibre pr c).ι ≫ smallBase pr = SSet.const (objVertex c') :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toAsSmall C)
        (InfinityCat.fibre_ι_comp _ _)).trans
          ((const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))))
    refine Monadicity.hom_ext (b := SSet.const (objVertex c')) ?_ ((Category.assoc _ _ _).trans
      ((congrArg (Λ c ≫ ·) (valueIncl_proj c')).trans (comp_const _ _))) fun n x => ?_
    · exact (Category.assoc _ _ _).trans
        ((congrArg ((operatorFibre pr c).ι ≫ ·) φ.toHom_proj).trans hb)
    · have hx : (operatorToBase pr).app (op n) x.1 = (CategoryTheory.Functor.const _).obj (op c) :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (InfinityCat.fibre_ι_comp (operatorToBase pr) (nerveEquiv.symm (op c))) (op n)) x).trans
            rfl
      have he : (pr.obj (x.1.obj (Fin.last n.len))).1 = op c :=
        CategoryTheory.Functor.congr_obj hx (Fin.last n.len)
      refine (Family.ofHom_congr ((operatorFibre pr c).ι ≫ φ.toHom) ((Category.assoc _ _ _).trans
        (congrArg ((operatorFibre pr c).ι ≫ ·) φ.toHom_proj)) _ n x).trans ?_
      refine (congrArg (((diagram G).map _).app (op n))
        (congrArg (fun ψ : Family _ _ => ψ.val n x.1) φ.ofHom_toHom)).trans ?_
      refine Eq.trans ?_ (congrArg (fun ψ : Family _ _ => ψ.val n ((Λ c).app (op n) x))
        (constFamily (diagram G) c').ofHom_toHom).symm
      refine (diagram_map_app G (eqToHom he) (eqToHom_map _ _).symm _).trans ?_
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (sheaves_pullback (eqToHom he).unop (hN _) (hN₀ _) (hN c) (hN₀ c)) (op n))
          (underLast pr x.1)
      refine h₁.trans (h.sheaves_eq (hN c) (hN₀ c) _ x rfl fun j => ?_)
      have key : ∀ {b : ComposableArrows Cᵒᵖ n.len}
          (_ : b = (CategoryTheory.Functor.const _).obj (op c)) {i j : Fin (n.len + 1)} (f : i ⟶ j)
          (hj : b.obj j = op c), b.map f ≫ eqToHom hj ≍ 𝟙 (op c) := by
        rintro _ rfl i j f hj
        exact heq_of_eq (Category.id_comp _)
      exact key hx _ he
  · have := quasicategory_dgAlgebra k
    have := quasicategory_tensor_NFin (DGAlgebra k)
    have hm := isCoCartesianFamily_moduleFamilyProj k
    refine (isCoCartesianEdge_overProj_iff _ (isCoCartesianEdge_diagram_map G) _).2 ?_
    refine (congrArg (IsCoCartesianEdge ((diagramProj G).app _))
      (lastValue_toHom φ (ComposableArrows.mk₁ f))).mpr ?_
    let c := (pr.obj B).1.unop
    refine (hm.1.isCoCartesianEdge_familiesProj_iff
      (g := dgPoints.algebra (G.obj c) ▷ NFin.{u + 1}) _).2 fun z => ?_
    let σ : (nerve (ObjectsUnder pr c)) _⦋1⦌ := underLast pr (ComposableArrows.mk₁ f)
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (congrArg
      (fun φ : (dgPoints (G.obj c) : SSet.{u + 1}) ⊗ nerve (ObjectsUnder pr c) ⟶
        moduleFamily k => φ.app _ ((dgPoints (G.obj c) : SSet.{u + 1}).σ 0 z, σ)) (hN c))).mpr ?_
    refine h.isCoCartesianEdge _ hf ⟨(dgPoints.algebra (G.obj c)).app _ z, ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra _) _) _).trans
        (σ_naturality_apply (dgPoints.algebra (G.obj c)) 0 z)

/-- The inclusion of `QCoh (G c)` is a monomorphism. -/
theorem mono_inclusion (c : C) : Mono (inclusion G c) :=
  mono_comp (fibreValueIso (diagram G) (𝟙 _) (AsSmall.up.{u, u + 1, u + 1}.obj (op c))).hom
    (fibre _ _).ι

/-- A functor over `Cᵒᵖ × Fin_*` restricts to functors to the categories `QCoh (G c)`. -/
theorem exists_restriction {L : nerve T ⟶ total G}
    (hL : L ≫ proj G = lift (smallBase pr) (operatorToNFin pr)) (c : C) :
    ∃ l : (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c),
      l ≫ inclusion G c = (operatorFibre pr c).ι ≫ L := by
  refine exists_eq_comp_valueIncl (F := diagram G) (X := AsSmall.up.{u, u + 1, u + 1}.obj (op c))
    ((operatorFibre pr c).ι ≫ L) ?_
  refine (Category.assoc _ _ _).trans ((congrArg ((operatorFibre pr c).ι ≫ ·)
    (comp_relativeNerve_proj hL)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toAsSmall C)
    (InfinityCat.fibre_ι_comp _ _)).trans
      ((const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))))

variable (pr G) in
/-- The functors over `Cᵒᵖ × Fin_*` from `T` to the family of the categories `QCoh (G c)` that send
coCartesian maps to coCartesian edges. -/
abbrev CoCartesianFunctors : Type (u + 1) :=
  {L : nerve T ⟶ total G // L ≫ proj G = lift (smallBase pr) (operatorToNFin pr) ∧
    ∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
      IsCoCartesianEdge (proj G) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f))}

variable (pr G) in
/-- The families of modules that restrict to functors on the fibres. -/
abbrev Families : Type (u + 1) :=
  {p : ((familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k) ×
      (∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)) //
    IsFamilyOver pr G p.1 p.2}

/-- The family of a functor. -/
def toFamilies (L : CoCartesianFunctors pr G) : Families pr G :=
  ⟨(familyOf (Family.ofHom L.1 (comp_relativeNerve_proj L.2.1)),
    fun c => (exists_restriction L.2.1 c).choose), isFamilyOver_familyOf L.2.1
      (fun c => (exists_restriction L.2.1 c).choose_spec.symm) L.2.2⟩

/-- A functor is determined by its family. -/
theorem toFamilies_injective : Function.Injective (toFamilies (pr := pr) (G := G)) := by
  intro L L' h
  have h₁ := familyOf_injective (proj_ofHom L.2.1) (proj_ofHom L'.2.1)
    (congrArg (fun p : Families pr G => p.1.1) h)
  refine Subtype.ext ?_
  rw [← Family.toHom_ofHom L.1 (comp_relativeNerve_proj L.2.1), h₁, Family.toHom_ofHom]

/-- Every family is that of a functor. -/
theorem toFamilies_surjective : Function.Surjective (toFamilies (pr := pr) (G := G)) := by
  rintro ⟨⟨Φ, Λ⟩, h⟩
  obtain ⟨φ, rfl, hL, hΛ, hc⟩ := exists_functor h
  refine ⟨⟨φ.toHom, hL, hc⟩, Subtype.ext (Prod.ext ?_ (funext fun c => ?_))⟩
  · exact congrArg familyOf φ.ofHom_toHom
  · have := mono_inclusion (G := G) c
    exact (cancel_mono (inclusion G c)).1 ((exists_restriction hL c).choose_spec.trans (hΛ c))

variable (pr G) in
/-- **Families are functors of coCartesian fibrations.**  A family of modules that restricts to
functors on the fibres is the same as a functor over `Cᵒᵖ × Fin_*` from `T` to the family of the
categories `QCoh (G c)` that sends coCartesian maps to coCartesian edges. -/
theorem exists_equiv_functors :
    ∃ e : Families pr G ≃ CoCartesianFunctors pr G, ∀ p,
      (∀ c, (operatorFibre pr c).ι ≫ (e p).1 = p.1.2 c ≫ inclusion G c) ∧
      ∀ {n : ℕ} (w : (familyPairs pr G : SSet.{u + 1}) _⦋n⦌), ∃ s,
        Published3.relativeNerve.lastValue (simplexAt (e p).1 w.1.1) ≍ s ∧
          p.1.1.app _ w = (values (G.obj (w.1.2.1.obj (Fin.last n)).unop)).app _ (w.1.2.2, s) := by
  let e := Equiv.ofBijective _ ⟨toFamilies_injective (pr := pr) (G := G), toFamilies_surjective⟩
  refine ⟨e.symm, fun p => ?_⟩
  obtain ⟨L, rfl⟩ := e.surjective p
  rw [e.symm_apply_apply]
  refine ⟨fun c => (exists_restriction L.2.1 c).choose_spec.symm, fun {n} w => ?_⟩
  obtain ⟨⟨t, b, z⟩, h⟩ := w
  obtain rfl : (operatorToBase pr).app _ t = b := h
  let φ := Family.ofHom L.1 (comp_relativeNerve_proj L.2.1)
  exact ⟨φ.val ⦋n⦌ t, (map_eqToHom_heq (diagram G) _ _).symm, valueAt_eq φ t _ rfl z _ HEq.rfl⟩

end QCohFibration

end DerivedGeometry

end
