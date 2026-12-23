import Canon.CobordismProgram.UnitSourceArrows
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.GammaComplete
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Tests for the 1-morphisms that start at the unit

* For a symmetric monoidal complete target the space is weakly equivalent, by the comparison map,
  to the homotopy fibre of the source over any unit object, and the comparison keeps the
  1-morphism; such a target has a unit object, so there is a fibre to compare with.
* With a target whose objects have only constant paths a 1-morphism lies in the space exactly
  when its source is a unit object.
* Example and non-example: in the natural numbers with addition and order the arrows of the
  fibre and of the space are `0 ≤ b`; an arrow out of another number is in neither.
* In any target, also one with paths that are not constant, a path from the source of a
  1-morphism to a unit object puts it in the fibre and in the space.
* The 1-morphisms are those of the first direction, and the source is the vertex `0`.
* For functors given by natural transformations the evaluation takes the value at the
  1-morphism, and its unit component is the value at the object of the value at `⟨0⟩`.
-/

namespace CobordismProgram.UnitSourceArrowsSanity

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

universe u

variable {n : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))

/-- Over every unit object the space is the homotopy fibre of the source: for a symmetric monoidal
complete target the comparison is a weak homotopy equivalence. -/
theorem isWeakEquivalence_ofFiber (hC : IsSymmetricMonoidalComplete C)
    (e : (C.obj (0 : ℕ)).Obj) : IsWeakEquivalence (unitSourceArrows.ofFiber C e) := by
  have hK : ∀ (m : SegalGamma) K, SSet.KanComplex ((C.obj m).obj K) :=
    fun m K => (hC.2 m).1.kanComplex_level K
  have : SSet.KanComplex (C.obj (0 : ℕ)).core := hK _ _
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := hK _ _
  have : SSet.KanComplex ((C.obj (1 : ℕ)).obj (op (arrowIndex n))) := hK _ _
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoPullback (unitMap C) (𝟙 (C.obj (1 : ℕ)).core)) :=
    kanComplex_hoPullback _ _
  have he : IsWeakEquivalence (SSet.const e : Δ[0] ⟶ (C.obj (0 : ℕ)).core) := by
    refine IsWeakEquivalence.of_comp_right (hC.1.isWeakEquivalence_toUnit_obj_zero _) ?_
    exact (congrArg IsWeakEquivalence (toUnit_unique _ (toUnit _))).mpr
      isWeakEquivalence_toUnit_stdSimplex_zero
  refine isWeakEquivalence_hoPullback_map (isWeakEquivalence_id _) ?_ _ _
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (unitMap C) (isWeakEquivalence_id _)) ?_
  exact (congrArg IsWeakEquivalence (hoPullback.lift_fst _)).mpr he

/-- A symmetric monoidal complete target has an object over `⟨0⟩`, so a unit object and a fibre
over it: what is said of every unit object is said of at least one. -/
theorem nonempty_obj_zero (hC : IsSymmetricMonoidalComplete C) :
    Nonempty (C.obj (0 : ℕ)).Obj := by
  obtain ⟨c, -⟩ := (hC.1.isWeakEquivalence_toUnit_obj_zero _).bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv (toUnit Δ[0])))
  obtain ⟨x, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨x⟩

/-- The comparison keeps the 1-morphism. -/
theorem ofFiber_fst (e : (C.obj (0 : ℕ)).Obj) :
    unitSourceArrows.ofFiber C e ≫ hoPullback.fst _ _ =
      hoFiber.ι (sourceMap (C.obj (1 : ℕ))) (gammaBase C e (1 : ℕ)) :=
  (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)

/-- With a target whose objects have only constant paths, a 1-morphism is in the space exactly
when its source is the image of an object of the value at `⟨0⟩`. -/
theorem exists_over_iff (hZ : HasConstantPaths (C.obj (1 : ℕ)).core)
    (f : ((C.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) :
    (∃ v, (hoPullback.fst _ _ : unitSourceArrows C ⟶ _).app (op ⦋0⦌) v = f) ↔
      ∃ e : (C.obj (0 : ℕ)).Obj,
        gammaBase C e (1 : ℕ) = (sourceMap (C.obj (1 : ℕ))).app _ f := by
  constructor
  · rintro ⟨v, rfl⟩
    let Z := (C.obj (1 : ℕ)).core
    let g := hoPullback.snd (unitMap C) (𝟙 Z)
    have h0 := congrArg (fun t => t.app (op ⦋0⦌) v)
      (hoPullback.condition₀ (sourceMap (C.obj (1 : ℕ))) g)
    have h1 := congrArg (fun t => t.app (op ⦋0⦌) v)
      (hoPullback.condition₁ (sourceMap (C.obj (1 : ℕ))) g)
    have hev := hZ.ev_eq 0 1
    let w := (hoPullback.snd (sourceMap (C.obj (1 : ℕ))) g).app (op ⦋0⦌) v
    have k0 := congrArg (fun t => t.app (op ⦋0⦌) w) (hoPullback.condition₀ (unitMap C) (𝟙 Z))
    have k1 := congrArg (fun t => t.app (op ⦋0⦌) w) (hoPullback.condition₁ (unitMap C) (𝟙 Z))
    refine ⟨(hoPullback.fst (unitMap C) (𝟙 Z)).app (op ⦋0⦌) w, k0.trans ?_⟩
    refine Eq.trans (congrArg (fun t => t.app (op ⦋0⦌)
      ((hoPullback.path (unitMap C) (𝟙 Z)).app (op ⦋0⦌) w)) hev) ?_
    refine k1.symm.trans (h1.trans ?_)
    exact (congrArg (fun t => t.app (op ⦋0⦌)
      ((hoPullback.path (sourceMap (C.obj (1 : ℕ))) g).app (op ⦋0⦌) v)) hev).symm.trans h0.symm
  · rintro ⟨e, he⟩
    have w : SSet.const e ≫ unitMap C =
        (SSet.const (gammaBase C e (1 : ℕ)) : Δ[0] ⟶ _) ≫ 𝟙 (C.obj (1 : ℕ)).core :=
      (SSet.const_comp _ _).trans (Category.comp_id _).symm
    have w' : (SSet.const f : Δ[0] ⟶ _) ≫ sourceMap (C.obj (1 : ℕ)) =
        hoPullback.lift w ≫ hoPullback.snd _ _ :=
      (SSet.const_comp _ _).trans ((congrArg SSet.const he.symm).trans
        (hoPullback.lift_snd w).symm)
    refine ⟨SSet.yonedaEquiv (hoPullback.lift w'), ?_⟩
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    exact (congrArg SSet.yonedaEquiv (hoPullback.lift_fst w')).trans (SSet.yonedaEquiv_const f)

/-- With a target whose objects have only constant paths, a 1-morphism is in the fibre over the
unit object of `e` exactly when that object is its source. -/
theorem exists_over_fiber_iff (hZ : HasConstantPaths (C.obj (1 : ℕ)).core)
    (e : (C.obj (0 : ℕ)).Obj) (f : ((C.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) :
    (∃ v, (hoPullback.fst _ _ : unitFiberArrows C e ⟶ _).app (op ⦋0⦌) v = f) ↔
      (sourceMap (C.obj (1 : ℕ))).app _ f = gammaBase C e (1 : ℕ) := by
  let c : Δ[0] ⟶ (C.obj (1 : ℕ)).core := SSet.const (gammaBase C e (1 : ℕ))
  constructor
  · rintro ⟨v, rfl⟩
    have h0 := congrArg (fun t => t.app (op ⦋0⦌) v)
      (hoPullback.condition₀ (sourceMap (C.obj (1 : ℕ))) c)
    have h1 := congrArg (fun t => t.app (op ⦋0⦌) v)
      (hoPullback.condition₁ (sourceMap (C.obj (1 : ℕ))) c)
    refine h0.trans ((congrArg (fun t => t.app (op ⦋0⦌)
      ((hoPullback.path (sourceMap (C.obj (1 : ℕ))) c).app (op ⦋0⦌) v)) (hZ.ev_eq 0 1)).trans
        (h1.symm.trans ?_))
    exact (SSet.yonedaEquiv_const (X := (C.obj (1 : ℕ)).core) (gammaBase C e (1 : ℕ)))
  · intro he
    have w : (SSet.const f : Δ[0] ⟶ _) ≫ sourceMap (C.obj (1 : ℕ)) = 𝟙 Δ[0] ≫ c :=
      (SSet.const_comp _ _).trans ((congrArg SSet.const he).trans (Category.id_comp c).symm)
    refine ⟨SSet.yonedaEquiv (hoPullback.lift w), ?_⟩
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    exact (congrArg SSet.yonedaEquiv (hoPullback.lift_fst w)).trans (SSet.yonedaEquiv_const f)

/-- The natural numbers with addition, as a symmetric monoidal category with an arrow from `a`
to `b` when `a ≤ b`. -/
abbrev natArrows : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 := orderedGamma (Multiplicative ℕ)

/-- The arrow `a ≤ b` of that category. -/
def natArrow (a b : ℕ) (h : a ≤ b) :
    ((natArrows.obj (1 : ℕ)).obj (op (arrowIndex 0))) _⦋0⦌ :=
  orderNerve.edge (MonoidChain.ofList [Multiplicative.ofAdd a] 1)
    (MonoidChain.ofList [Multiplicative.ofAdd b] 1) (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [MonoidChain.ofList_apply, h])

/-- **Example and non-example.**  In the ordered natural numbers the arrows that start at the
unit are the inequalities `0 ≤ b`: the arrow `a ≤ b` is in the space exactly when `a = 0`. -/
theorem exists_over_natArrow_iff (a b : ℕ) (h : a ≤ b) :
    (∃ v, (unitSourceArrows.arrow natArrows).app (op ⦋0⦌) v = natArrow a b h) ↔ a = 0 := by
  refine (exists_over_iff natArrows (hasConstantPaths_discrete _) (natArrow a b h)).trans ?_
  have hs : orderNerve.pt ((sourceMap _).app (op ⦋0⦌) (natArrow a b h)) =
      MonoidChain.ofList [Multiplicative.ofAdd a] 1 := rfl
  have hu : ∀ (e : (natArrows.obj (0 : ℕ)).Obj) (i j : Fin 2),
      (orderNerve.pt (gammaBase natArrows e (1 : ℕ))).1 i j = 1 := fun _ _ _ => rfl
  constructor
  · rintro ⟨e, he⟩
    have h1 := (congrArg (fun c => (orderNerve.pt c).1 0 1) he).symm
    change (orderNerve.pt ((sourceMap _).app (op ⦋0⦌) (natArrow a b h))).1 0 1 =
      (orderNerve.pt (gammaBase natArrows e (1 : ℕ))).1 0 1 at h1
    rw [hs, hu, MonoidChain.ofList_one_entry] at h1
    exact congrArg Multiplicative.toAdd h1
  · rintro rfl
    refine ⟨orderNerve.vertex (MonoidChain.ofList [] 0), orderNerve.pt_injective ?_⟩
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    refine (hu _ i j).trans (Eq.trans ?_ (congrArg (fun c => c.1 i j) hs).symm)
    fin_cases i <;> fin_cases j <;> rfl

/-- The same for the fibre over a unit object: it holds exactly the arrows `0 ≤ b`. -/
theorem exists_fiber_over_natArrow_iff (e : (natArrows.obj (0 : ℕ)).Obj) (a b : ℕ) (h : a ≤ b) :
    (∃ v, (unitFiberArrows.arrow natArrows e).app (op ⦋0⦌) v = natArrow a b h) ↔ a = 0 := by
  refine
    (exists_over_fiber_iff natArrows (hasConstantPaths_discrete _) e (natArrow a b h)).trans ?_
  constructor
  · intro he
    have h1 := congrArg (fun c => (orderNerve.pt c).1 0 1) he
    change (MonoidChain.ofList [Multiplicative.ofAdd a] 1).1 0 1 = (1 : Multiplicative ℕ) at h1
    rw [MonoidChain.ofList_one_entry] at h1
    exact congrArg Multiplicative.toAdd h1
  · rintro rfl
    refine orderNerve.pt_injective (Subtype.ext (funext fun i => funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> rfl

/-- The evaluation of a functor given by a natural transformation `F` lies over the image of
`f` under `F`. -/
theorem unitSourceEval_ofNatTrans {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (F : A ⟶ C)
    (f : ((A.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) (p : (A.obj (0 : ℕ)).Obj)
    (h : (sourceMap (A.obj (1 : ℕ))).app _ f = (unitMap A).app _ p) :
    (hoPullback.fst _ _).app (op ⦋0⦌) ((unitSourceEval C f p h).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans F)) =
      ((F.app (1 : ℕ)).app (op (arrowIndex n))).app (op ⦋0⦌) f :=
  (congrArg (fun t => t.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F))
    (unitSourceEval_fst C f p h)).trans (symmMonoidalFun.evalAt_ofNatTrans F _ f)

/-- The unit component of the evaluation of a natural transformation `F` is the image of `p`
under `F`. -/
theorem unitSourceEval_unit_ofNatTrans {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (F : A ⟶ C) (f : ((A.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) (p : (A.obj (0 : ℕ)).Obj)
    (h : (sourceMap (A.obj (1 : ℕ))).app _ f = (unitMap A).app _ p) :
    (hoPullback.fst (unitMap C) (𝟙 _)).app (op ⦋0⦌) ((hoPullback.snd _ _).app (op ⦋0⦌)
        ((unitSourceEval C f p h).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F))) =
      NUpleSimplicialSpace.objMap (F.app (0 : ℕ)) p := by
  have e : (unitSourceEval C f p h ≫ hoPullback.snd _ _) ≫ hoPullback.fst (unitMap C) (𝟙 _) =
      coherentNat.evalAt (F := objectsDiagram A) (G := Functor.uncurry.obj C)
        (((0 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _) (withCell p) :=
    (congrArg (· ≫ hoPullback.fst (unitMap C) (𝟙 _)) (hoPullback.mk_snd _ _ _ _ _)).trans
      (hoPullback.mk_fst _ _ _ _ _)
  exact (congrArg (fun t => t.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F)) e).trans
    (coherentNat.evalAt_ofNatTrans _ _ _)

/-- In any target a path from the source of `f` to the unit object of `e` gives a point over `f` of
the fibre, and so of the space. -/
theorem exists_over_of_path (e : (C.obj (0 : ℕ)).Obj)
    (f : ((C.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌)
    (γ : Δ[0] ⟶ pathSpace (C.obj (1 : ℕ)).core)
    (h0 : γ ≫ pathSpace.ev _ 0 = SSet.const ((sourceMap (C.obj (1 : ℕ))).app _ f))
    (h1 : γ ≫ pathSpace.ev _ 1 = SSet.const (gammaBase C e (1 : ℕ))) :
    (∃ v, (hoPullback.fst _ _ : unitFiberArrows C e ⟶ _).app (op ⦋0⦌) v = f) ∧
      ∃ v, (hoPullback.fst _ _ : unitSourceArrows C ⟶ _).app (op ⦋0⦌) v = f := by
  let s₀ := sourceMap (C.obj (1 : ℕ))
  let c : Δ[0] ⟶ (C.obj (1 : ℕ)).core := SSet.const (gammaBase C e (1 : ℕ))
  let φ : Δ[0] ⟶ unitFiberArrows C e := hoPullback.mk (f := s₀) (g := c)
    (SSet.const f) (𝟙 Δ[0]) γ ((SSet.const_comp _ _).trans h0.symm)
    ((Category.id_comp c).trans h1.symm)
  have hφ : φ ≫ hoPullback.fst s₀ c = SSet.const f := hoPullback.mk_fst _ _ _ _ _
  have hv : (hoPullback.fst s₀ c).app (op ⦋0⦌) (SSet.yonedaEquiv φ) = f :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hφ).trans (SSet.yonedaEquiv_const f))
  refine ⟨⟨SSet.yonedaEquiv φ, hv⟩,
    ⟨(unitSourceArrows.ofFiber C e).app (op ⦋0⦌) (SSet.yonedaEquiv φ), ?_⟩⟩
  exact (congrArg (fun t => t.app (op ⦋0⦌) (SSet.yonedaEquiv φ)) (ofFiber_fst C e)).trans hv

/-- The 1-morphisms have length one in the direction `0` and zero in the others, and their source
is the vertex `0`. -/
theorem arrowIndex_entries :
    arrowIndex n 0 = ⦋1⦌ ∧ (∀ i : Fin n, arrowIndex n i.succ = ⦋0⦌) ∧
      ∀ i j, (sourceHom n i).toOrderHom j = 0 :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

end CobordismProgram.UnitSourceArrowsSanity
