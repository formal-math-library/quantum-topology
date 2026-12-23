import Canon.AlgebraicGeometry.Stack.Galois
import Canon.Lemmas.ComplementaryLemmas.Galois.Difference
import Canon.Lemmas.ComplementaryLemmas.Galois.StackOfPoints
import Mathlib.Topology.AlexandrovDiscrete

/-!
# Galois coverings and their stacks of points

Let `p : A ⟶ B` be a faithfully flat map of schemes over `S` such that the automorphisms of `A` over
`B` identify a disjoint union of copies of `A` with `A ×_B A`. Then the map of the stacks of points
is Galois.

## Main results

* `ComplementaryLemmas.Galois.ofAut_bijective`: the group of the map of stacks is that of the automorphisms
  of `A` over `B`.
* `ComplementaryLemmas.Galois.translationFunction`: two points of `A` over one point of `B` differ by a
  locally constant function with values in the automorphisms.
* `ComplementaryLemmas.Galois.isGalois_pointsMap`
-/

universe u

noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.Galois

/-- A function on the objects of a category that is constant along morphisms, as a functor to a
discrete category. -/
def toDiscrete {C α : Type*} [Category* C] (f : C → α) (h : ∀ {X Y : C}, (X ⟶ Y) → f X = f Y) :
    C ⥤ Discrete α where
  obj X := ⟨f X⟩
  map m := Discrete.eqToHom (h m)

variable {S : Scheme.{u}} {A B : Over S} (p : A ⟶ B)

/-- The endomorphism of `A` that belongs to a class of pairs over the stack of points of `B`. -/
def endOf (c : EndOverClass (pointsMap p)) : A ⟶ A :=
  _root_.Quotient.lift (s := EndOver.setoid _) (fun e : EndOver (pointsMap p) => homOf e.hom)
    (fun _ _ ⟨φ, _⟩ => homOf_eq φ.hom) c

/-- It is an endomorphism over `B`. -/
theorem endOf_comp (c : EndOverClass (pointsMap p)) : endOf p c ≫ p = p := by
  obtain ⟨e⟩ := c
  have := homOf_eq e.iso.inv
  rwa [homOf_comp, homOf_pointsMap] at this

/-- The unit is the identity. -/
theorem endOf_one : endOf p 1 = 𝟙 A :=
  rfl

/-- The product `c * d` is `c` after `d`. -/
theorem endOf_mul (c d : EndOverClass (pointsMap p)) :
    endOf p (c * d) = endOf p d ≫ endOf p c := by
  obtain ⟨c⟩ := c
  obtain ⟨d⟩ := d
  exact homOf_comp d.hom c.hom

/-- A class of pairs is determined by its endomorphism. -/
theorem endOf_injective : Function.Injective (endOf p) := by
  rintro ⟨c⟩ ⟨d⟩ h
  exact _root_.Quotient.sound ⟨transIso h, trans_hom_eq _ _⟩

/-- The class of pairs that belongs to an endomorphism of `A` over `B`. -/
def ofEnd (f : A ⟶ A) (h : f ≫ p = p) : EndOverClass (pointsMap p) :=
  ⟦⟨pointsMap f, transIso (by simp [h])⟩⟧

/-- The endomorphism that belongs to this class. -/
@[simp]
theorem endOf_ofEnd (f : A ⟶ A) (h : f ≫ p = p) : endOf p (ofEnd p f h) = f :=
  homOf_pointsMap f

/-- An endomorphism of `A` over `B`, as an endomorphism over `S`. -/
def overHom (φ : Over.mk p.left ⟶ Over.mk p.left) : A ⟶ A :=
  Over.homMk φ.left (by
    have h : φ.left ≫ p.left = p.left := Over.w φ
    rw [← Over.w p, ← Category.assoc, h])

/-- It is an endomorphism over `B`. -/
theorem overHom_comp (φ : Over.mk p.left ⟶ Over.mk p.left) : overHom p φ ≫ p = p :=
  Over.OverMorphism.ext (Over.w φ)

/-- The element of the group `Aut_B(A)` of the stacks of points that belongs to an automorphism of
`A` over `B`. -/
def ofAut (φ : Aut (Over.mk p.left)) : AutOver (pointsMap p) where
  val := ofEnd p (overHom p φ.hom) (overHom_comp p _)
  inv := ofEnd p (overHom p φ.inv) (overHom_comp p _)
  val_inv := endOf_injective p (by
    have h : φ.inv.left ≫ φ.hom.left = 𝟙 _ := congrArg CommaMorphism.left φ.inv_hom_id
    rw [endOf_mul, endOf_ofEnd, endOf_ofEnd, endOf_one]
    exact Over.OverMorphism.ext h)
  inv_val := endOf_injective p (by
    have h : φ.hom.left ≫ φ.inv.left = 𝟙 _ := congrArg CommaMorphism.left φ.hom_inv_id
    rw [endOf_mul, endOf_ofEnd, endOf_ofEnd, endOf_one]
    exact Over.OverMorphism.ext h)

/-- The automorphism of an element of the group. -/
theorem endOf_ofAut (φ : Aut (Over.mk p.left)) :
    endOf p (ofAut p φ : EndOverClass (pointsMap p)) = overHom p φ.hom :=
  endOf_ofEnd p _ (overHom_comp p _)

/-- The group `Aut_B(A)` of the stacks of points is that of the automorphisms of `A` over `B`. -/
theorem ofAut_bijective : Function.Bijective (ofAut p) := by
  constructor
  · intro φ ψ h
    have h := congrArg (fun g : AutOver (pointsMap p) => endOf p (g : EndOverClass (pointsMap p))) h
    simp only [endOf_ofAut] at h
    have h : φ.hom.left = ψ.hom.left := congrArg (fun f : A ⟶ A => f.left) h
    exact Iso.ext (Over.OverMorphism.ext h)
  · intro g
    have h1 := congrArg (endOf p) g.val_inv
    have h2 := congrArg (endOf p) g.inv_val
    rw [endOf_mul, endOf_one] at h1 h2
    have h1 : (endOf p g.inv).left ≫ (endOf p g.val).left = 𝟙 _ := congrArg CommaMorphism.left h1
    have h2 : (endOf p g.val).left ≫ (endOf p g.inv).left = 𝟙 _ := congrArg CommaMorphism.left h2
    let φ : Aut (Over.mk p.left) :=
      { hom := Over.homMk (endOf p g.val).left (congrArg CommaMorphism.left (endOf_comp p g.val))
        inv := Over.homMk (endOf p g.inv).left (congrArg CommaMorphism.left (endOf_comp p g.inv))
        hom_inv_id := Over.OverMorphism.ext h2
        inv_hom_id := Over.OverMorphism.ext h1 }
    exact ⟨φ, Units.ext (endOf_injective p (endOf_ofAut p φ))⟩

/-- The two groups of automorphisms. -/
def autOverEquiv : Aut (Over.mk p.left) ≃ AutOver (pointsMap p) :=
  Equiv.ofBijective (ofAut p) (ofAut_bijective p)

/-- The image of a point under an element of the group. -/
theorem pointHom_shear (φ : Aut (Over.mk p.left)) {T : LocallyDiscrete (Over S)ᵒᵖ}
    (x : (pointsStack A).obj T) :
    pointHom ((Pseudofunctor.StrongTrans.shearComponent (pointsMap p)
      (ofAut p φ : EndOverClass (pointsMap p)).out T).obj x).right =
        pointHom x ≫ overHom p φ.hom := by
  have h : homOf (ofAut p φ : EndOverClass (pointsMap p)).out.hom = overHom p φ.hom := by
    rw [← endOf_ofAut]
    exact congrArg (endOf p) (_root_.Quotient.out_eq (s := EndOver.setoid _) _)
  rw [← h]
  exact pointHom_app _ x

section Difference

/-- The two maps of a point of the fibre product of the stacks have one composite with `p`. -/
theorem comma_comp_eq {T : LocallyDiscrete (Over S)ᵒᵖ}
    (P : Comma ((pointsMap p).app T).toFunctor ((pointsMap p).app T).toFunctor) :
    (pointHom P.left).left ≫ p.left = (pointHom P.right).left ≫ p.left :=
  congrArg (fun f : T.as.unop ⟶ B => f.left) (pointHom_eq P.hom)

variable [IsIso (Sigma.desc (graphMap p.left))]

/-- The difference of the two maps of a point of the fibre product of the stacks. -/
def commaDifference {T : LocallyDiscrete (Over S)ᵒᵖ}
    (P : Comma ((pointsMap p).app T).toFunctor ((pointsMap p).app T).toFunctor) :
    T.as.unop.left → Aut (Over.mk p.left) :=
  difference p.left (pointHom P.left).left (pointHom P.right).left (comma_comp_eq p P)

/-- Equal maps have equal differences. -/
theorem commaDifference_congr {T : LocallyDiscrete (Over S)ᵒᵖ}
    {P Q : Comma ((pointsMap p).app T).toFunctor ((pointsMap p).app T).toFunctor}
    (hl : pointHom P.left = pointHom Q.left) (hr : pointHom P.right = pointHom Q.right) :
    commaDifference p P = commaDifference p Q := by
  unfold commaDifference
  congr 1
  · rw [hl]
  · rw [hr]

/-- The difference does not change along a morphism. -/
theorem commaDifference_eq {T : LocallyDiscrete (Over S)ᵒᵖ}
    {P Q : Comma ((pointsMap p).app T).toFunctor ((pointsMap p).app T).toFunctor} (m : P ⟶ Q) :
    commaDifference p P = commaDifference p Q :=
  commaDifference_congr p (pointHom_eq m.left) (pointHom_eq m.right)

/-- The difference commutes with restriction. -/
theorem commaDifference_restrict {T T' : LocallyDiscrete (Over S)ᵒᵖ} (h : T ⟶ T')
    (P : Comma ((pointsMap p).app T).toFunctor ((pointsMap p).app T).toFunctor) :
    commaDifference p (restrictSelfFibre (pointsMap p) h P) =
      commaDifference p P ∘ h.as.unop.left :=
  difference_comp p.left h.as.unop.left _ _ (comma_comp_eq p P)

/-- Two points of the fibre product with the same first map and the same difference have the same
second map. -/
theorem pointHom_right_eq {T : LocallyDiscrete (Over S)ᵒᵖ}
    {P Q : Comma ((pointsMap p).app T).toFunctor ((pointsMap p).app T).toFunctor}
    (hl : pointHom P.left = pointHom Q.left) (h : commaDifference p P = commaDifference p Q) :
    pointHom P.right = pointHom Q.right := by
  have hP := comma_comp_eq p P
  have hQ := comma_comp_eq p Q
  have key : ∀ x : T.as.unop ⟶ A, pointHom Q.left = x → ∀ (h1 : x.left ≫ p.left =
      (pointHom P.right).left ≫ p.left) (h2 : x.left ≫ p.left = (pointHom Q.right).left ≫ p.left),
      difference p.left x.left (pointHom P.right).left h1 =
        difference p.left x.left (pointHom Q.right).left h2 := by
    rintro x rfl h1 h2
    refine Eq.trans ?_ h
    unfold commaDifference
    congr 1
    rw [hl]
  exact Over.OverMorphism.ext (eq_of_difference_eq p.left (key _ rfl (hl ▸ hP) hQ))

/-- Every point and every locally constant function belong to a point of the fibre product. -/
theorem exists_commaDifference {T : LocallyDiscrete (Over S)ᵒᵖ} (x : (pointsStack A).obj T)
    {c : T.as.unop.left → Aut (Over.mk p.left)} (hc : IsLocallyConstant c) :
    ∃ P : Comma ((pointsMap p).app T).toFunctor ((pointsMap p).app T).toFunctor,
      P.left = x ∧ commaDifference p P = c := by
  obtain ⟨y, h, rfl⟩ := exists_difference p.left (pointHom x).left hc
  let y' : T.as.unop ⟶ A := Over.homMk y (by
    rw [← Over.w p, ← Category.assoc, ← h, Category.assoc, Over.w p, Over.w (pointHom x)])
  exact ⟨⟨x, point y', (pointIso (Over.OverMorphism.ext h)).hom⟩, rfl, rfl⟩

variable [TopologicalSpace (AutOver (pointsMap p))]

/-- The difference with values in the group of the stacks. -/
def translationMap {T : LocallyDiscrete (Over S)ᵒᵖ}
    (P : Comma ((pointsMap p).app T).toFunctor ((pointsMap p).app T).toFunctor) :
    C(T.as.unop.left, AutOver (pointsMap p)) :=
  ⟨ofAut p ∘ commaDifference p P,
    IsLocallyConstant.continuous (IsLocallyConstant.comp (isLocallyConstant_difference _ _ _ _) _)⟩

/-- It is determined by the difference. -/
theorem translationMap_eq_iff {T : LocallyDiscrete (Over S)ᵒᵖ}
    {P Q : Comma ((pointsMap p).app T).toFunctor ((pointsMap p).app T).toFunctor} :
    translationMap p P = translationMap p Q ↔ commaDifference p P = commaDifference p Q := by
  rw [← DFunLike.coe_injective.eq_iff]
  exact (ofAut_bijective p).1.comp_left.eq_iff

/-- The translation function of the stacks of points, on a fibre. -/
def translation (T : LocallyDiscrete (Over S)ᵒᵖ) :
    Comma ((pointsMap p).app T).toFunctor ((pointsMap p).app T).toFunctor ⥤
      Discrete C(T.as.unop.left, AutOver (pointsMap p)) :=
  toDiscrete (translationMap p) fun m => (translationMap_eq_iff p).2 (commaDifference_eq p m)

/-- A point of the fibre product is its first map and its difference. -/
theorem isEquivalence_translation [DiscreteTopology (AutOver (pointsMap p))]
    (T : LocallyDiscrete (Over S)ᵒᵖ) :
    ((Comma.fst ((pointsMap p).app T).toFunctor ((pointsMap p).app T).toFunctor).prod'
      (translation p T)).IsEquivalence where
  faithful := ⟨fun _ => Comma.hom_ext _ _ (point_hom_eq _ _) (point_hom_eq _ _)⟩
  full := ⟨fun {P Q} m => by
    have h := (translationMap_eq_iff p).1 (Discrete.eq_of_hom m.2)
    exact ⟨⟨m.1, (pointIso (pointHom_right_eq p (pointHom_eq m.1) h)).hom, point_hom_eq _ _⟩,
      Prod.ext (point_hom_eq _ _) (Subsingleton.elim _ _)⟩⟩
  essSurj := ⟨fun ⟨x, γ⟩ => by
    have hγ : IsLocallyConstant γ.as := (IsLocallyConstant.iff_continuous _).2 γ.as.continuous
    obtain ⟨P, hP, hc⟩ := exists_commaDifference p x (hγ.comp (autOverEquiv p).symm)
    refine ⟨P, ⟨Iso.prod (eqToIso hP) (eqToIso (Discrete.ext (ContinuousMap.ext fun t => ?_)))⟩⟩
    exact (congrArg (ofAut p) (congrFun hc t)).trans ((autOverEquiv p).apply_symm_apply _)⟩

omit [TopologicalSpace (AutOver (pointsMap p))] in
/-- The difference of a point and its image under an element of the group. -/
theorem commaDifference_shear (φ : Aut (Over.mk p.left)) (T : LocallyDiscrete (Over S)ᵒᵖ)
    (x : (pointsStack A).obj T) : commaDifference p
      ((Pseudofunctor.StrongTrans.shearComponent (pointsMap p)
        (ofAut p φ : EndOverClass (pointsMap p)).out T).obj x) = fun _ => φ := by
  have hr := congrArg (fun f : T.as.unop ⟶ A => f.left) (pointHom_shear p φ x)
  have key : ∀ (y : T.as.unop.left ⟶ A.left) (_ : y = (pointHom x).left ≫ φ.hom.left)
      (h : (pointHom x).left ≫ p.left = y ≫ p.left),
      difference p.left (pointHom x).left y h = fun _ => φ := by
    rintro _ rfl h
    exact difference_aut p.left _ φ h
  exact key _ hr _

/-- The translation function of the stacks of points. -/
def translationFunction : TranslationFunction (pointsMap p) where
  translation := translation p
  translation_restrict h P := DFunLike.coe_injective
    (congrArg (ofAut p ∘ ·) (commaDifference_restrict p h P))
  translation_shear g T x := by
    obtain ⟨φ, rfl⟩ := (ofAut_bijective p).2 g
    exact DFunLike.coe_injective (congrArg (ofAut p ∘ ·) (commaDifference_shear p φ T x))

end Difference

/-- **A map with an invertible shear is Galois on the stacks of points**: if `p` is faithfully flat
and the automorphisms of `A` over `B` identify the disjoint union of copies of `A` with the fibre
product of `A` with itself, then the map of the stacks of points is Galois. -/
theorem isGalois_pointsMap [FaithfullyFlat p.left] [IsIso (autShear p.left)] :
    Pseudofunctor.StrongTrans.IsGalois (pointsMap p) where
  faithfullyFlat :=
    have := isStableUnderBaseChange_faithfullyFlat.{u}
    isRepresentableWith_pointsMap p ‹FaithfullyFlat p.left›
  isEquivalence_shear := by
    let _ : TopologicalSpace (AutOver (pointsMap p)) := ⊥
    have : DiscreteTopology (AutOver (pointsMap p)) := ⟨rfl⟩
    have : IsIso (Sigma.desc (graphMap p.left)) := ‹IsIso (autShear p.left)›
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      translationFunction p, isEquivalence_translation p⟩

end ComplementaryLemmas.Galois
