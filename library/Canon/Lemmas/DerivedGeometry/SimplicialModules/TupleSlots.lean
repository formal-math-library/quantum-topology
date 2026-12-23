import Canon.Lemmas.DerivedGeometry.SimplicialModules.PushAdjunction
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Segal
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tuples with all positions but one fixed

A natural family of maps into tuples is the same as natural families of maps into their members,
and it is strongly coCartesian when these are.  So the product of a variable tuple with one
position and finitely many fixed ones is the product of the variable with a fixed one: there is a
natural strongly coCartesian map over the fold map from the tuples with the fixed members to the
transports of the pairs.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.exists_natTrans_of_members`.
* `DerivedGeometry.SimplicialModuleTuple.exists_slot_fold`.
-/

universe u v w

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] (A : SimplicialObject (CommAlgCat.{u} k))

/-- The base map of the tuples over `A` along a map of positions. -/
abbrev positionBase {n m : ℕ} (f : FinPtd.of.{u + 1} n ⟶ FinPtd.of m) :
    ((A, FinPtd.of n) : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) ⟶
      (A, FinPtd.of m) :=
  Prod.mkHom (𝟙 A) f

theorem positionBase_comp {n m l : ℕ} (f : FinPtd.of.{u + 1} n ⟶ FinPtd.of m)
    (g : FinPtd.of.{u + 1} m ⟶ FinPtd.of l) :
    positionBase A f ≫ positionBase A g = positionBase A (f ≫ g) :=
  Prod.ext (Category.id_comp _) rfl

/-- Two conjugates by equalities compose to one. -/
theorem conj_comp_conj {T : Type*} [Category T] {a b c a' b' c' : T} (p : a' = a) (q : b = b')
    (q' : b' = b) (r : c = c') (f : a ⟶ b) (g : b ⟶ c) :
    (eqToHom p ≫ f ≫ eqToHom q) ≫ eqToHom q' ≫ g ≫ eqToHom r =
      eqToHom p ≫ (f ≫ g) ≫ eqToHom r := by
  subst p q r
  simp

/-- A map of a fibre is invertible when it is as a map of tuples. -/
theorem isIso_fibre {j : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}}
    {X Y : (base k).Fiber j} (g : X ⟶ Y) [IsIso g.1] : IsIso g :=
  have := g.2
  ⟨⟨inv g.1, IsHomLift.lift_id_inv_isIso (base k) j g.1⟩, Subtype.ext (IsIso.hom_inv_id g.1),
    Subtype.ext (IsIso.inv_hom_id g.1)⟩

variable {A} {n m : ℕ} (f : FinPtd.of.{u + 1} n ⟶ FinPtd.of m)

/-- A map into a tuple is strongly coCartesian when its composites with the projections to the
members are. -/
theorem isStronglyCocartesian_of_members {X : (base k).Fiber (A, FinPtd.of.{u + 1} n)}
    {Y : (base k).Fiber (A, FinPtd.of.{u + 1} m)} (θ : X.1 ⟶ Y.1)
    [(base k).IsHomLift (positionBase A f) θ]
    (h : ∀ j, (base k).IsStronglyCocartesian (positionBase A (f ≫ FinPtd.rho m j))
      (θ ≫ Y.1.projMember (fibrePos Y j))) :
    (base k).IsStronglyCocartesian (positionBase A f) θ := by
  obtain ⟨Y', η, hη⟩ := exists_fibre_lift X (positionBase A f)
  let v : Y' ⟶ Y := ⟨Functor.IsCocartesian.map (base k) (positionBase A f) η θ,
    Functor.IsCocartesian.map_isHomLift (base k) (positionBase A f) η θ⟩
  have hv : η ≫ v.1 = θ := Functor.IsCocartesian.fac (base k) (positionBase A f) η θ
  have hmem : ∀ j, IsIso ((membersFunctor A m j).map v) := fun j => by
    have := isStronglyCocartesian_fibreMember Y' j
    have hc : (base k).IsStronglyCocartesian (positionBase A (f ≫ FinPtd.rho m j))
        (η ≫ Y'.1.projMember (fibrePos Y' j)) := by
      rw [← positionBase_comp]
      infer_instance
    have := h j
    let e := Functor.IsCocartesian.codomainUniqueUpToIso (base k)
      (positionBase A (f ≫ FinPtd.rho m j)) (η ≫ Y'.1.projMember (fibrePos Y' j))
      (θ ≫ Y.1.projMember (fibrePos Y j))
    have he : (fibreMemberHom v j).1 = e.hom :=
      @Functor.IsCocartesian.map_uniq _ _ _ _ (base k) _ _ _ _
        (positionBase A (f ≫ FinPtd.rho m j)) (η ≫ Y'.1.projMember (fibrePos Y' j)) _ _
        (θ ≫ Y.1.projMember (fibrePos Y j)) _ (fibreMemberHom v j).1 (fibreMemberHom v j).2
        ((Category.assoc _ _ _).trans ((congrArg (η ≫ ·) (projMember_fibreMemberHom v j)).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun t => t ≫ Y.1.projMember (fibrePos Y j)) hv))))
    have : IsIso (fibreMemberHom v j).1 := he ▸ e.isIso_hom
    exact isIso_fibre (fibreMemberHom v j)
  have := isEquivalence_membersFunctor (k := k) A m
  have : IsIso ((Functor.pi' (membersFunctor A m)).map v) :=
    (CategoryTheory.isIso_pi_iff _).2 hmem
  have : IsIso v := isIso_of_reflects_iso v (Functor.pi' (membersFunctor A m))
  have : IsIso v.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map v))
  have := v.2
  rw [← hv, ← Category.comp_id (positionBase A f)]
  infer_instance

/-- Natural maps into the members give a natural map into the tuples, strongly coCartesian when
they are. -/
theorem exists_natTrans_of_members {C : Type w} [Category.{v} C]
    (a : C ⥤ (base k).Fiber (A, FinPtd.of.{u + 1} n))
    (b : C ⥤ (base k).Fiber (A, FinPtd.of.{u + 1} m))
    (η : ∀ j, a ⋙ Functor.Fiber.fiberInclusion ⟶
      (b ⋙ membersFunctor A m j) ⋙ Functor.Fiber.fiberInclusion)
    (hη : ∀ j c, (base k).IsStronglyCocartesian (positionBase A (f ≫ FinPtd.rho m j))
      ((η j).app c)) :
    ∃ θ : a ⋙ Functor.Fiber.fiberInclusion ⟶ b ⋙ Functor.Fiber.fiberInclusion,
      ∀ c, (base k).IsStronglyCocartesian (positionBase A f) (θ.app c) := by
  have key : ∀ c, ∃ θ : (a.obj c).1 ⟶ (b.obj c).1,
      (base k).IsHomLift (positionBase A f) θ ∧
        ∀ j, θ ≫ (b.obj c).1.projMember (fibrePos (b.obj c) j) = (η j).app c := fun c => by
    let Z := b.obj c
    let pos (x : Fin (Z.1.obj.obj (op ⦋0⦌)).index.card) : Fin m :=
      Fin.cast (congrArg (fun z : _ × FinPtd.{u + 1} => z.2.card) Z.2 :) x
    obtain ⟨θ, hθ, hθ'⟩ := exists_comp_projMember (X := Z.1) (Z := (a.obj c).1)
      (eqToHom (a.obj c).2 ≫ positionBase A f ≫ eqToHom Z.2.symm)
      (fun x => (η (pos x)).app c) (fun x => by
        have := isStronglyCocartesian_fibreMember Z (pos x)
        have := hη (pos x) c
        have h₁ := IsHomLift.fac' (base k) (positionBase A (f ≫ FinPtd.rho m (pos x)))
          ((η (pos x)).app c)
        have h₂ : (base k).map (Z.1.projMember x) = eqToHom Z.2 ≫
            positionBase A (FinPtd.rho m (pos x)) ≫ eqToHom (fibreMember Z (pos x)).2.symm :=
          IsHomLift.fac' (base k) (positionBase A (FinPtd.rho m (pos x)))
            (Z.1.projMember (fibrePos Z (pos x)))
        refine h₁.trans (Eq.trans ?_ (congrArg (_ ≫ ·) h₂).symm)
        exact ((conj_comp_conj _ _ _ _ _ _).trans (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _)
          (positionBase_comp A f (FinPtd.rho m (pos x))))).symm)
    exact ⟨θ, IsHomLift.of_fac' (base k) _ θ (a.obj c).2 Z.2 hθ,
      fun j => hθ' (fibrePos Z j)⟩
  choose θ hlift hθ using key
  refine ⟨{ app := θ, naturality := fun c c' g => ?_ }, fun c => ?_⟩
  · have := hlift c
    have := hlift c'
    have := (a.map g).2
    have := (b.map g).2
    have e₁ : (base k).IsHomLift (positionBase A f) ((a.map g).1 ≫ θ c') :=
      IsHomLift.comp_lift_id_left (base k) (positionBase A f) (θ c') (a.map g).1
    have e₂ : (base k).IsHomLift (positionBase A f) (θ c ≫ (b.map g).1) :=
      IsHomLift.comp_lift_id_right (base k) (positionBase A f) (θ c) (b.map g).1
    refine hom_ext_members (((@IsHomLift.fac' _ _ _ _ (base k) _ _ _ _ (positionBase A f) _ e₁)).trans
      (@IsHomLift.fac' _ _ _ _ (base k) _ _ _ _ (positionBase A f) _ e₂).symm) fun x => ?_
    let pos : Fin m :=
      Fin.cast (congrArg (fun z : _ × FinPtd.{u + 1} => z.2.card) (b.obj c').2 :) x
    change ((a.map g).1 ≫ θ c') ≫ (b.obj c').1.projMember (fibrePos (b.obj c') pos) =
      (θ c ≫ (b.map g).1) ≫ (b.obj c').1.projMember (fibrePos (b.obj c') pos)
    rw [Category.assoc, hθ, Category.assoc, ← projMember_fibreMemberHom, ← Category.assoc, hθ]
    exact (η pos).naturality g
  · have := hlift c
    exact isStronglyCocartesian_of_members f (θ c) fun j => by
      rw [hθ]
      exact hη j c

variable (A) in
/-- Transport of tuples along a map of positions, as a functor with natural lifts. -/
theorem exists_transportFunctor :
    ∃ (F : (base k).Fiber (A, FinPtd.of.{u + 1} n) ⥤ (base k).Fiber (A, FinPtd.of.{u + 1} m))
      (η : 𝟭 _ ⋙ Functor.Fiber.fiberInclusion ⟶ F ⋙ Functor.Fiber.fiberInclusion),
      ∀ X, (base k).IsStronglyCocartesian (positionBase A f) (η.app X) := by
  choose o l hl using fun X : (base k).Fiber (A, FinPtd.of.{u + 1} n) =>
    exists_fibre_lift X (positionBase A f)
  have hc : ∀ {X Y : (base k).Fiber (A, FinPtd.of.{u + 1} n)} (g : X ⟶ Y), (base k).IsHomLift (positionBase A f) (g.1 ≫ l Y) :=
    fun {X Y} g => by
      have := g.2
      have := hl Y
      exact IsHomLift.comp_lift_id_left (base k) (positionBase A f) (l Y) g.1
  have hm : ∀ {X Y : (base k).Fiber (A, FinPtd.of.{u + 1} n)} (g : X ⟶ Y), ∃ g' : o X ⟶ o Y, l X ≫ g'.1 = g.1 ≫ l Y := fun {X Y} g => by
    have := hl X
    have := hc g
    exact ⟨⟨Functor.IsCocartesian.map (base k) (positionBase A f) (l X) (g.1 ≫ l Y),
      Functor.IsCocartesian.map_isHomLift (base k) (positionBase A f) (l X) (g.1 ≫ l Y)⟩,
      Functor.IsCocartesian.fac (base k) (positionBase A f) (l X) (g.1 ≫ l Y)⟩
  choose M hM using @hm
  have hext : ∀ {X : (base k).Fiber (A, FinPtd.of.{u + 1} n)}
      {Z : (base k).Fiber (A, FinPtd.of.{u + 1} m)} {g g' : o X ⟶ Z}, l X ≫ g.1 = l X ≫ g'.1 → g = g' :=
    fun {X Z g g'} e => by
      have := hl X
      have := g.2
      have := g'.2
      exact Subtype.ext (Functor.IsCocartesian.ext (base k) (positionBase A f) (l X) g.1 g'.1 e)
  refine ⟨{ obj := o
            map := fun g => M g
            map_id := fun X => hext ?_
            map_comp := fun {X Y Z} g g' => hext ?_ },
    { app := l, naturality := fun _ _ g => (hM g).symm }, hl⟩
  · exact (hM _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  · refine (hM (g ≫ g')).trans ?_
    change (g.1 ≫ g'.1) ≫ l Z = l X ≫ (M g).1 ≫ (M g').1
    rw [← Category.assoc (l X), hM, Category.assoc, Category.assoc, hM]

variable (A)

/-- The tuples with given members. -/
noncomputable def tupleOf (n : ℕ) :
    (Fin n → (base k).Fiber (A, FinPtd.of.{u + 1} 1)) ⥤
      (base k).Fiber (A, FinPtd.of.{u + 1} n) :=
  have := isEquivalence_membersFunctor (k := k) A n
  (Functor.pi' (membersFunctor A n)).inv

/-- The members of the tuples with given members. -/
noncomputable def tupleOfMemberIso (j : Fin n) :
    tupleOf (k := k) A n ⋙ membersFunctor A n j ≅ Pi.eval _ j :=
  have := isEquivalence_membersFunctor (k := k) A n
  Functor.isoWhiskerRight (Functor.pi' (membersFunctor A n)).asEquivalence.counitIso (Pi.eval _ j)

variable (i : Fin n) (V : Fin n → (base k).Fiber (A, FinPtd.of.{u + 1} 1))

/-- The tuples with a variable member at `i` and fixed ones elsewhere. -/
noncomputable def slotFunctor :
    (base k).Fiber (A, FinPtd.of.{u + 1} 1) ⥤ (base k).Fiber (A, FinPtd.of.{u + 1} n) :=
  Functor.pi' (fun j => if j = i then 𝟭 _ else (Functor.const _).obj (V j)) ⋙ tupleOf A n

/-- The members of the slots. -/
noncomputable def slotMemberIso (j : Fin n) :
    slotFunctor A i V ⋙ membersFunctor A n j ≅
      if j = i then 𝟭 _ else (Functor.const _).obj (V j) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (tupleOfMemberIso A j)

/-- The variable member of a slot. -/
noncomputable def slotSelfIso :
    slotFunctor A i V ⋙ membersFunctor A n i ≅ 𝟭 _ :=
  slotMemberIso A i V i ≪≫ eqToIso (if_pos rfl)

/-- A fixed member of a slot. -/
noncomputable def slotOtherIso {j : Fin n} (hj : j ≠ i) :
    slotFunctor A i V ⋙ membersFunctor A n j ≅ (Functor.const _).obj (V j) :=
  slotMemberIso A i V j ≪≫ eqToIso (if_neg hj)

/-- The map from slots to a member, up to an isomorphism, is strongly coCartesian. -/
theorem isStronglyCocartesian_projMember_comp (j : Fin n)
    {G : (base k).Fiber (A, FinPtd.of.{u + 1} 1) ⥤ (base k).Fiber (A, FinPtd.of.{u + 1} 1)}
    (e : slotFunctor A i V ⋙ membersFunctor A n j ≅ G)
    (X : (base k).Fiber (A, FinPtd.of.{u + 1} 1)) :
    (base k).IsStronglyCocartesian (positionBase A (FinPtd.rho n j))
      ((Functor.whiskerLeft (slotFunctor A i V) (membersTrans A n j) ≫
        Functor.whiskerRight e.hom Functor.Fiber.fiberInclusion).app X) := by
  have hp := isStronglyCocartesian_fibreMember ((slotFunctor A i V).obj X) j
  have : IsIso (e.hom.app X).1 :=
    inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map (e.hom.app X)))
  rw [← Category.comp_id (positionBase A (FinPtd.rho n j))]
  exact @Functor.IsStronglyCocartesian.comp _ _ _ _ (base k) _ _ _ _ _ _ _ _
    (((slotFunctor A i V).obj X).1.projMember (fibrePos ((slotFunctor A i V).obj X) j))
    (e.hom.app X).1 hp (@Functor.IsStronglyCocartesian.of_isIso _ _ _ _ (base k) _ _ _ _ _
      (e.hom.app X).1 (e.hom.app X).2 ‹IsIso (e.hom.app X).1›)

/-- **Fixed members combine into one.**  Over the fold map the tuples with a variable member and
fixed ones map strongly coCartesianly to the transport of its pairs with a fixed one. -/
theorem exists_slot_fold {m : ℕ} (i : Fin (m + 1))
    (V : Fin (m + 1) → (base k).Fiber (A, FinPtd.of.{u + 1} 1))
    {F : (base k).Fiber (A, FinPtd.of.{u + 1} 2) ⥤ (base k).Fiber (A, FinPtd.of.{u + 1} 1)}
    (ι : 𝟭 _ ⋙ Functor.Fiber.fiberInclusion ⟶ F ⋙ Functor.Fiber.fiberInclusion)
    (hι : ∀ X, (base k).IsStronglyCocartesian (positionBase A (FinPtd.fold 2)) (ι.app X)) :
    ∃ (N : (base k).Fiber (A, FinPtd.of.{u + 1} 1))
      (θ : slotFunctor A i V ⋙ Functor.Fiber.fiberInclusion ⟶
        (slotFunctor A (0 : Fin 2) (fun _ => N) ⋙ F) ⋙ Functor.Fiber.fiberInclusion),
      ∀ X, (base k).IsStronglyCocartesian (positionBase A (FinPtd.fold (m + 1))) (θ.app X) := by
  let W := (tupleOf A m).obj fun j => V (i.succAbove j)
  let u' : FinPtd.of.{u + 1} (m + 1) ⟶ FinPtd.of m := fun c => finSuccEquiv' i c
  let g : FinPtd.of.{u + 1} (m + 1) ⟶ FinPtd.of 2 :=
    fun c => if c = i then some (0 : Fin 2) else some (1 : Fin 2)
  have hu : ∀ j, u' ≫ FinPtd.rho.{u + 1} m j = FinPtd.rho (m + 1) (i.succAbove j) := fun j => by
    funext c
    change (finSuccEquiv' i c).bind _ = _
    rcases Fin.eq_self_or_eq_succAbove i c with rfl | ⟨c', rfl⟩
    · simp [FinPtd.rho, (Fin.succAbove_ne c j).symm]
    · simp [FinPtd.rho]
  have hg₀ : g ≫ FinPtd.rho.{u + 1} 2 0 = FinPtd.rho (m + 1) i := by
    funext c
    change (if c = i then some (0 : Fin 2) else some (1 : Fin 2)).bind _ = _
    by_cases hc : c = i <;> simp [FinPtd.rho, hc]
  have hg₁ : g ≫ FinPtd.rho.{u + 1} 2 1 = u' ≫ FinPtd.fold m := by
    funext c
    change (if c = i then some (0 : Fin 2) else some (1 : Fin 2)).bind _ =
      (finSuccEquiv' i c).bind _
    rcases Fin.eq_self_or_eq_succAbove i c with rfl | ⟨c', rfl⟩
    · simp [FinPtd.rho]
    · simp [FinPtd.rho, FinPtd.fold, Fin.succAbove_ne i c']
  have hg : g ≫ FinPtd.fold.{u + 1} 2 = FinPtd.fold (m + 1) := by
    funext c
    change (if c = i then some (0 : Fin 2) else some (1 : Fin 2)).bind _ = _
    by_cases hc : c = i <;> simp [FinPtd.fold, hc]
  obtain ⟨N, ηN, hηN⟩ := exists_fibre_lift W (positionBase A (FinPtd.fold m))
  let eW := fun j => (slotOtherIso A i V (Fin.succAbove_ne i j)) ≪≫
    (Functor.const _).mapIso (((tupleOfMemberIso A j).app fun j => V (i.succAbove j)).symm)
  obtain ⟨θu, hθu⟩ := exists_natTrans_of_members u' (slotFunctor A i V) ((Functor.const _).obj W)
    (fun j => Functor.whiskerLeft (slotFunctor A i V) (membersTrans A (m + 1) (i.succAbove j)) ≫
      Functor.whiskerRight (eW j ≪≫ (Functor.constComp _ W (membersFunctor A m j)).symm).hom
        Functor.Fiber.fiberInclusion)
    (fun j X => by
      rw [hu]
      exact isStronglyCocartesian_projMember_comp A i V _ _ X)
  let S₂ := slotFunctor A (0 : Fin 2) (fun _ => N)
  let e₁ := slotOtherIso A (0 : Fin 2) (fun _ => N) (show (1 : Fin 2) ≠ 0 by decide)
  let η₀ := Functor.whiskerLeft (slotFunctor A i V) (membersTrans A (m + 1) i) ≫
    Functor.whiskerRight (slotSelfIso A i V ≪≫ (slotSelfIso A (0 : Fin 2) fun _ => N).symm).hom
      Functor.Fiber.fiberInclusion
  let η₁ : slotFunctor A i V ⋙ Functor.Fiber.fiberInclusion ⟶
      (S₂ ⋙ membersFunctor A 2 1) ⋙ Functor.Fiber.fiberInclusion :=
    { app := fun X => θu.app X ≫ ηN ≫ (e₁.inv.app X).1
      naturality := fun X Y φ => by
        have h₁ : (((slotFunctor A i V).map φ).1 ≫ θu.app Y) = θu.app X :=
          (θu.naturality φ).trans (Category.comp_id _)
        have h₂ : (e₁.inv.app X).1 ≫ ((S₂ ⋙ membersFunctor A 2 1).map φ).1 = (e₁.inv.app Y).1 :=
          ((congrArg Subtype.val (e₁.inv.naturality φ)).symm).trans (Category.id_comp _)
        change ((slotFunctor A i V).map φ).1 ≫ θu.app Y ≫ ηN ≫ (e₁.inv.app Y).1 =
          (θu.app X ≫ ηN ≫ (e₁.inv.app X).1) ≫ ((S₂ ⋙ membersFunctor A 2 1).map φ).1
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ηN ≫ (e₁.inv.app Y).1) h₁).trans ?_)
        exact ((congrArg (fun t => θu.app X ≫ ηN ≫ t) h₂).symm.trans
          ((congrArg (θu.app X ≫ ·) (Category.assoc _ _ _)).symm.trans
            (Category.assoc _ _ _).symm)) }
  obtain ⟨θg, hθg⟩ := exists_natTrans_of_members g (slotFunctor A i V) S₂
    (fun j => if hj : j = 0 then η₀ ≫ eqToHom (by rw [hj])
      else η₁ ≫ eqToHom (by rw [show j = 1 by omega]))
    (fun j X => by
      by_cases hj : j = 0
      · subst hj
        rw [dif_pos rfl, eqToHom_refl, Category.comp_id, hg₀]
        exact isStronglyCocartesian_projMember_comp A i V _ _ X
      · obtain rfl : j = 1 := by omega
        rw [dif_neg hj, eqToHom_refl, Category.comp_id, hg₁]
        have : IsIso (e₁.inv.app X).1 :=
          inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map (e₁.inv.app X)))
        rw [← positionBase_comp, ← Category.comp_id (positionBase A (FinPtd.fold m))]
        exact @Functor.IsStronglyCocartesian.comp _ _ _ _ (base k) _ _ _ _ _ _ _ _ (θu.app X)
          (ηN ≫ (e₁.inv.app X).1) (hθu X) (@Functor.IsStronglyCocartesian.comp _ _ _ _ (base k)
            _ _ _ _ _ _ _ _ ηN (e₁.inv.app X).1 hηN (@Functor.IsStronglyCocartesian.of_isIso
              _ _ _ _ (base k) _ _ _ _ _ (e₁.inv.app X).1 (e₁.inv.app X).2
              ‹IsIso (e₁.inv.app X).1›)))
  refine ⟨N, θg ≫ Functor.whiskerLeft S₂ ι, fun X => ?_⟩
  have := hθg X
  have := hι (S₂.obj X)
  rw [← hg, ← positionBase_comp]
  exact inferInstanceAs ((base k).IsStronglyCocartesian
    (positionBase A g ≫ positionBase A (FinPtd.fold 2)) (θg.app X ≫ ι.app (S₂.obj X)))

end DerivedGeometry.SimplicialModuleTuple
