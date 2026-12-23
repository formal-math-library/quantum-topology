import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.DiscreteTheory
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Empty
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Units
import Canon.HigherCat.Duals.Witnesses.PicardSpace
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.TensorCat.TC.Presentation

/-!
# The components of the classifying space of framed bordisms

Theories with values in commutative monoids show that the components of the classifying diagonal
of framed bordisms are the free abelian group on the standard point.

## Main results

* `CobordismGeneral.exists_componentSet_addEquiv_int`: the monoid of components is the integers.
* `CobordismGeneral.exists_components_equiv_int_of_componentSet`: the first half of the statement,
  from the two facts about the classifying diagonals of the tuples.
-/

open CategoryTheory Simplicial Opposite

namespace CobordismGeneral

open HigherCat HigherBord NUpleSimplicialSpace

variable {n : ℕ}

/-- A fully dualizable object of a commutative monoid is invertible. -/
theorem isAddUnit_of_isFullyDualizable {M : Type} [AddCommMonoid M] (a : M)
    (ha : IsFullyDualizable ((gammaConst n).obj (AddCommMonCat.of M))
      (gammaConst.ofElement n (op (zeroIndex n)) a)) : IsAddUnit a := by
  obtain ⟨w, e, h₁, h₂⟩ := exists_fold_eq_fromZero_of_isFullyDualizable
    (gammaSet.obj (AddCommMonCat.of M) ⋙ discrete) (fun _ => a) ha
  have h₁' : (_ : Fin 1 → M) = _ := congrArg (π₀DiscreteEquiv (Fin 1 → M)) h₁
  have h₂' : (_ : Fin 1 → M) = _ := congrArg (π₀DiscreteEquiv (Fin 1 → M)) h₂
  have e₁ := congrFun ((gammaConst_map_segalMorphism (n := n) 2 0 w (op (zeroIndex n))
    (op ⦋0⦌)).symm.trans h₁') 0
  have e₂ := congrFun ((gammaConst_map_fold (n := n) w (op (zeroIndex n)) (op ⦋0⦌)).symm.trans
    (h₂'.trans (gammaConst_map_fromZero (n := n) e (op (zeroIndex n)) (op ⦋0⦌)))) 0
  have e₁' : w 0 = a := e₁
  exact IsAddUnit.of_add_eq_zero (w 1) ((congrArg (· + w 1) e₁').symm.trans e₂)

variable (h : ∀ m, Function.Bijective
  (GammaSetMonoid.components (componentSet (PBordFrGamma n n)) m))

/-- The Segal morphism of one factor is the identity. -/
theorem segalMorphism_one : SegalGamma.segalMorphism 1 0 = 𝟙 (show SegalGamma from (1 : ℕ)) :=
  GammaHom.ext_succ fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

/-- The empty manifold is the zero of the monoid of components. -/
theorem objectClass_emptyFramedObject :
    letI := GammaSetMonoid.addCommMonoid h
    objectClass ((PBordFrGamma n n).obj (1 : ℕ)) (emptyFramedObject n) =
      (0 : (componentSet (PBordFrGamma n n)).obj (1 : ℕ)) := by
  let _ := GammaSetMonoid.addCommMonoid h
  let c : (componentSet (PBordFrGamma n n)).obj (1 : ℕ) :=
    objectClass ((PBordFrGamma n n).obj (1 : ℕ)) (emptyFramedObject n)
  refine Eq.trans ?_ (GammaSetMonoid.map_ofPart_empty h c)
  exact (congrArg (objectClass _) (map_emptyFramedObject n
    (GammaHom.ofPart (∅ : Finset (Fin 1))))).symm

/-- The tautological theory sends an object to its component. -/
theorem objectValue_componentTheory
    (x : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ))) :
    letI := GammaSetMonoid.addCommMonoid h
    objectValue (symmMonoidalFun.ofNatTrans (componentTheory (PBordFrGamma n n) h)) x =
      objectClass _ x := by
  let _ := GammaSetMonoid.addCommMonoid h
  rw [objectValue_ofNatTrans]
  show GammaSetMonoid.components (componentSet (PBordFrGamma n n)) 1
    (((toComponents _).app (op (zeroIndex n))).app (op ⦋0⦌) x) 0 = _
  rw [toComponents_obj]
  show (componentSet (PBordFrGamma n n)).map (SegalGamma.segalMorphism 1 0) _ = _
  rw [segalMorphism_one, CategoryTheory.Functor.map_id]
  rfl

/-- The value of a theory at the point, as read in the dualizable objects. -/
theorem app_eq_objectValue {M : Type} [AddCommMonoid M]
    {hC : IsSymmetricMonoidalComplete ((gammaConst n).obj (AddCommMonCat.of M))}
    {φ : (symmMonoidalFun (PBordFrGamma n n) ((gammaConst n).obj (AddCommMonCat.of M))).core ⟶
      (fullyDualizableCore _ hC : SSet.{0})}
    (hφ : φ ≫ (fullyDualizableCore _ hC).ι = PBordFrGamma.evalPoint n _)
    (Z : (symmMonoidalFun (PBordFrGamma n n) ((gammaConst n).obj (AddCommMonCat.of M))).Obj) :
    ((φ.app (op ⦋0⦌) Z).1 : Fin 1 → M) = fun _ => objectValue Z (PBordFrGamma.point n) :=
  funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact congrFun (congrArg (fun t => t.app (op ⦋0⦌) Z) hφ) 0

/-- A theory into a commutative monoid sends the point to a unit. -/
theorem isAddUnit_objectValue_point (hn : 1 ≤ n) {M : Type} [AddCommMonoid M]
    (Z : (symmMonoidalFun (PBordFrGamma n n) ((gammaConst n).obj (AddCommMonCat.of M))).Obj) :
    IsAddUnit (objectValue Z (PBordFrGamma.point n)) := by
  obtain ⟨φ, hφι, -⟩ := ((cobordism_hypothesis_framed_proved n _
    (isSymmetricMonoidalComplete_gammaConst n M)).1 hn).2
  refine isAddUnit_of_isFullyDualizable (n := n) _ ?_
  have hm := (φ.app (op ⦋0⦌) Z).2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id] at hm
  exact Eq.mp (congrArg (IsFullyDualizable ((gammaConst n).obj (AddCommMonCat.of M)))
    (app_eq_objectValue hφι Z)) hm

/-- Theories into a commutative monoid are determined on objects by their value at the point. -/
theorem objectValue_eq_of_point_eq (hn : 1 ≤ n) {M : Type} [AddCommMonoid M]
    {Z Z' : (symmMonoidalFun (PBordFrGamma n n) ((gammaConst n).obj (AddCommMonCat.of M))).Obj}
    (e : objectValue Z (PBordFrGamma.point n) = objectValue Z' (PBordFrGamma.point n))
    (x : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ))) :
    objectValue Z x = objectValue Z' x := by
  obtain ⟨φ, hφι, hφ⟩ := ((cobordism_hypothesis_framed_proved n _
    (isSymmetricMonoidalComplete_gammaConst n M)).1 hn).2
  refine objectValue_eq_of_π₀_mk_eq (hφ.bijective_mapπ₀.1 ?_) x
  exact congrArg SSet.π₀.mk (Subtype.ext (((app_eq_objectValue hφι Z).trans
    (funext fun _ => e)).trans (app_eq_objectValue hφι Z').symm))

/-- Some theory into the integers sends the point to one. -/
theorem exists_objectValue_point_eq_one (n : ℕ) :
    ∃ Z : (symmMonoidalFun (PBordFrGamma n n) ((gammaConst n).obj (AddCommMonCat.of ℤ))).Obj,
      objectValue Z (PBordFrGamma.point n) = 1 := by
  let D := (gammaConst n).obj (AddCommMonCat.of ℤ)
  obtain ⟨c, hc⟩ := ((cobordism_hypothesis_framed_proved n D
    (isSymmetricMonoidalComplete_gammaConst n ℤ)).2 (hasDuals_monoidGamma_int n)).2
      |>.bijective_mapπ₀.2 (SSet.π₀.mk (X := (D.obj (1 : ℕ)).core)
        (gammaConst.ofElement n (op (zeroIndex n)) (1 : ℤ)))
  obtain ⟨Z, rfl⟩ := c.mk_surjective
  have e : (_ : Fin 1 → ℤ) = _ := congrArg (π₀DiscreteEquiv (Fin 1 → ℤ)) hc
  exact ⟨Z, congrFun e 0⟩

/-- A theory into an abelian group gives a homomorphism out of the monoid of components. -/
theorem exists_addMonoidHom_objectClass {M : Type} [AddCommGroup M]
    (Z : (symmMonoidalFun (PBordFrGamma n n) ((gammaConst n).obj (AddCommMonCat.of M))).Obj) :
    letI := GammaSetMonoid.addCommMonoid h
    ∃ f : (componentSet (PBordFrGamma n n)).obj (1 : ℕ) →+ M,
      ∀ x, f (objectClass _ x) = objectValue Z x := by
  let _ := GammaSetMonoid.addCommMonoid h
  let f : (componentSet (PBordFrGamma n n)).obj (1 : ℕ) → M :=
    SSet.π₀.lift (X := classifyingDiagonal ((PBordFrGamma n n).obj (1 : ℕ))) (objectValue Z)
      fun x y e => objectValue_eq_of_objectClass_eq Z (SSet.π₀.sound e)
  refine ⟨AddMonoidHom.mk' f fun c d => ?_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ := (h 2).2 ![c, d]
  obtain ⟨p, rfl⟩ := q.mk_surjective
  have h0 := congrFun hq 0
  have h1 := congrFun hq 1
  refine (congrArg f ((congrArg₂ (GammaSetMonoid.add h) h0 h1).symm.trans
    (GammaSetMonoid.map_fold h (SSet.π₀.mk (X := classifyingDiagonal _) p)).symm)).trans ?_
  exact (objectValue_fold Z p).trans (congrArg₂ (· + ·) (congrArg f h0) (congrArg f h1))

/-- The monoid of components of the framed bordisms, for a special `Γ`-set of components, is the
group of integers, generated by the standard point. -/
theorem exists_componentSet_addEquiv_int (hn : 1 ≤ n) :
    letI := GammaSetMonoid.addCommMonoid h
    ∃ e : (componentSet (PBordFrGamma n n)).obj (1 : ℕ) ≃+ ℤ,
      e (objectClass ((PBordFrGamma n n).obj (1 : ℕ)) (PBordFrGamma.point n)) = 1 := by
  let _ := GammaSetMonoid.addCommMonoid h
  let A := (componentSet (PBordFrGamma n n)).obj (1 : ℕ)
  let T := componentTheory (PBordFrGamma n n) h
  let a : A := objectClass ((PBordFrGamma n n).obj (1 : ℕ)) (PBordFrGamma.point n)
  have ha : IsAddUnit a :=
    Eq.mp (congrArg IsAddUnit (objectValue_componentTheory h (PBordFrGamma.point n)))
      (isAddUnit_objectValue_point hn (symmMonoidalFun.ofNatTrans T))
  obtain ⟨Z, hZ⟩ := exists_objectValue_point_eq_one n
  obtain ⟨f, hf⟩ := exists_addMonoidHom_objectClass h Z
  let g : ℤ →+ A := (AddUnits.coeHom A).comp (zmultiplesHom (AddUnits A) ha.addUnit)
  have hfa : f a = 1 := (hf _).trans hZ
  have hga : g 1 = a := by simp [g]
  have hfg : f.comp g = AddMonoidHom.id ℤ := AddMonoidHom.ext_int (by simp [hga, hfa])
  -- the composite agrees with the tautological theory
  let P := T ≫ (gammaConst n).map (AddCommMonCat.ofHom (g.comp f))
  have hP : ∀ x, objectValue (symmMonoidalFun.ofNatTrans P) x = g (f (objectClass _ x)) := by
    intro x
    rw [objectValue_ofNatTrans]
    exact congrArg (fun y => g (f y))
      ((objectValue_ofNatTrans T x).symm.trans (objectValue_componentTheory h x))
  have hpt : objectValue (symmMonoidalFun.ofNatTrans P) (PBordFrGamma.point n) =
      objectValue (symmMonoidalFun.ofNatTrans T) (PBordFrGamma.point n) := by
    refine (hP _).trans (Eq.trans ?_ (objectValue_componentTheory h _).symm)
    show g (f a) = a
    rw [hfa, hga]
  have hgf : ∀ c : A, g (f c) = c := by
    intro c
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective
      (X := classifyingDiagonal ((PBordFrGamma n n).obj (1 : ℕ))) c
    exact ((hP x).symm.trans (objectValue_eq_of_point_eq hn hpt x)).trans
      (objectValue_componentTheory h x)
  exact ⟨AddEquiv.mk' ⟨f, g, hgf, fun k => DFunLike.congr_fun hfg k⟩ f.map_add, hfa⟩

/-- The components of the classifying space of framed bordisms are the integers, once the
components of the diagonals form a special `Γ`-set and equivalent objects have one component. -/
theorem exists_components_equiv_int_of_componentSet (hn : 1 ≤ n)
    (h : ∀ m, Function.Bijective
      (GammaSetMonoid.components (componentSet (PBordFrGamma n n)) m))
    (hE : ∀ x y : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ)),
      IsEquivalentObj _ x y → objectClass _ x = objectClass _ y) :
    ∃ e : SSet.π₀ (classifyingDiagonal ((PBordFrGamma n n).obj (1 : ℕ))) ≃ ℤ,
      e (SSet.π₀.mk (emptyFramedObject n)) = 0 ∧
        e (SSet.π₀.mk (PBordFrGamma.point n)) = 1 ∧
          ∀ x y z : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ)),
            TensorCat.IsTensorObj (PBordFrGamma n n) x y z →
              e (SSet.π₀.mk z) = e (SSet.π₀.mk x) + e (SSet.π₀.mk y) := by
  let _ := GammaSetMonoid.addCommMonoid h
  obtain ⟨e, he⟩ := exists_componentSet_addEquiv_int h hn
  let X : NUpleSimplicialSpace n := (PBordFrGamma n n).obj (1 : ℕ)
  have hzero : objectClass X (emptyFramedObject n) =
      (0 : (componentSet (PBordFrGamma n n)).obj (1 : ℕ)) := objectClass_emptyFramedObject h
  refine ⟨e.toEquiv, ?_, he, ?_⟩
  · exact (congrArg e hzero).trans (map_zero e)
  · rintro x y z ⟨p, hx, hy, hz⟩
    refine (congrArg e ((hE _ _ hz).symm.trans
      (GammaSetMonoid.map_fold h (SSet.π₀.mk (X := classifyingDiagonal _) p)))).trans ?_
    refine (map_add e _ _).trans ?_
    exact congrArg₂ (· + ·) (congrArg e (hE _ _ hx)) (congrArg e (hE _ _ hy))

end CobordismGeneral
