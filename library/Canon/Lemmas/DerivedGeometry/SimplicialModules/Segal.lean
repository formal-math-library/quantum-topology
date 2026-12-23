import Canon.Lemmas.DerivedGeometry.SimplicialModules.Fibration
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Glue
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MemberQuasiIso
import Canon.Lemmas.InfinityCat.RelativeLocalization.FamilySegal

/-!
# The family of modules over simplicial algebras satisfies the Segal condition

Over a simplicial algebra a tuple with `n` positions is the family of its members, and total
quasi-isomorphisms are detected on members.  So when transport keeps the vertical total
quasi-isomorphisms the modules over simplicial algebras form a coCartesian family of symmetric
monoidal infinity-categories.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isEquivalence_membersFunctor`
* `DerivedGeometry.SimplicialModuleTuple.isCoCartesianFamily_of_isStableVertical`
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat InfinityCat.RelativeLocalization

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- The base of a member is the algebra of the tuple with one position. -/
theorem base_obj_member (X : SimplicialModuleTuple k)
    (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) :
    (base k).obj (X.member a) = (((base k).obj X).1, FinPtd.of 1) :=
  Prod.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (CommAlgCat.hom_ext (congrArg (fun ψ => ψ.hom.toAlgHom) (X.memberMap_spec a f).1)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm) rfl

/-- The projection to a member lies over `ρ^a`. -/
theorem isHomLift_projMember (X : SimplicialModuleTuple k)
    (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) :
    (base k).IsHomLift (show (base k).obj X ⟶ (((base k).obj X).1, FinPtd.of 1) from
      Prod.mkHom (𝟙 _) (FinPtd.rho.{u + 1} _ a)) (X.projMember a) := by
  refine IsHomLift.of_fac' (base k) _ _ rfl (X.base_obj_member a) ?_
  refine Prod.ext (NatTrans.ext (funext fun m => ?_)) ?_
  · change _ = ((eqToHom rfl : (base k).obj X ⟶ _).1 ≫ 𝟙 _ ≫
      (eqToHom (X.base_obj_member a).symm).1).app m
    rw [(prod_eqToHom (X.base_obj_member a).symm).1, Category.id_comp, eqToHom_refl,
      prod_id, Category.id_comp, eqToHom_app]
    rfl
  · change _ = (eqToHom rfl : (base k).obj X ⟶ _).2 ≫ FinPtd.rho.{u + 1} _ a ≫
      (eqToHom (X.base_obj_member a).symm).2
    rw [(prod_eqToHom (X.base_obj_member a).symm).2]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {A : SimplicialObject (CommAlgCat.{u} k)} {n : ℕ}

/-- The position in an object of a fibre given by a number. -/
abbrev fibrePos (X : (base k).Fiber (A, FinPtd.of.{u + 1} n)) (i : Fin n) :
    Fin (X.1.obj.obj (op ⦋0⦌)).index.card :=
  Fin.cast (congrArg (fun z : _ × FinPtd.{u + 1} => z.2.card) X.2.symm :) i

/-- The member at a position of an object of a fibre. -/
noncomputable abbrev fibreMember (X : (base k).Fiber (A, FinPtd.of.{u + 1} n)) (i : Fin n) :
    (base k).Fiber (A, FinPtd.of.{u + 1} 1) :=
  ⟨X.1.member (fibrePos X i), (X.1.base_obj_member _).trans (Prod.ext
    (congrArg Prod.fst X.2 :) rfl)⟩

/-- The projection from an object of a fibre to a member is strongly coCartesian over `ρ^i`. -/
theorem isStronglyCocartesian_fibreMember (X : (base k).Fiber (A, FinPtd.of.{u + 1} n))
    (i : Fin n) :
    (base k).IsStronglyCocartesian (Prod.mkHom (𝟙 A) (FinPtd.rho.{u + 1} n i))
      (X.1.projMember (fibrePos X i)) := by
  obtain ⟨X, hX⟩ := X
  obtain rfl : ((base k).obj X).1 = A := congrArg Prod.fst hX
  obtain rfl : ((base k).obj X).2.card = n :=
    congrArg (fun z : _ × FinPtd.{u + 1} => z.2.card) hX
  exact isStronglyCocartesian_of_isHomLift (base k) _ _ (X.isHomLift_projMember i)
    (X.isStronglyCocartesian_projMember i)

/-- The morphism of members induced by a morphism of a fibre. -/
noncomputable def fibreMemberHom {X Y : (base k).Fiber (A, FinPtd.of.{u + 1} n)} (f : X ⟶ Y)
    (i : Fin n) : fibreMember X i ⟶ fibreMember Y i :=
  have := isStronglyCocartesian_fibreMember X i
  have := isStronglyCocartesian_fibreMember Y i
  have := f.2
  ⟨Functor.IsStronglyCocartesian.map (base k) (Prod.mkHom (𝟙 A) (FinPtd.rho.{u + 1} n i))
      (X.1.projMember (fibrePos X i)) (g := 𝟙 _) (Category.comp_id _).symm
      (f.1 ≫ Y.1.projMember (fibrePos Y i)),
    Functor.IsStronglyCocartesian.map_isHomLift (base k)
      (Prod.mkHom (𝟙 A) (FinPtd.rho.{u + 1} n i)) (X.1.projMember (fibrePos X i)) (g := 𝟙 _)
      (Category.comp_id _).symm (f.1 ≫ Y.1.projMember (fibrePos Y i))⟩

/-- The induced morphism commutes with the projections. -/
theorem projMember_fibreMemberHom {X Y : (base k).Fiber (A, FinPtd.of.{u + 1} n)} (f : X ⟶ Y)
    (i : Fin n) : X.1.projMember (fibrePos X i) ≫ (fibreMemberHom f i).1 =
      f.1 ≫ Y.1.projMember (fibrePos Y i) :=
  have := isStronglyCocartesian_fibreMember X i
  have := isStronglyCocartesian_fibreMember Y i
  have := f.2
  Functor.IsStronglyCocartesian.fac (base k) (Prod.mkHom (𝟙 A) (FinPtd.rho.{u + 1} n i))
    (X.1.projMember (fibrePos X i)) (g := 𝟙 _) (Category.comp_id _).symm
    (f.1 ≫ Y.1.projMember (fibrePos Y i))

/-- Morphisms of a fibre out of a member are determined after the projection. -/
theorem fibreMember_hom_ext {X : (base k).Fiber (A, FinPtd.of.{u + 1} n)} {i : Fin n}
    {Y : (base k).Fiber (A, FinPtd.of.{u + 1} 1)} {g g' : fibreMember X i ⟶ Y}
    (h : X.1.projMember (fibrePos X i) ≫ g.1 = X.1.projMember (fibrePos X i) ≫ g'.1) : g = g' :=
  have := isStronglyCocartesian_fibreMember X i
  have := g.2
  have := g'.2
  Subtype.ext (Functor.IsStronglyCocartesian.ext (base k)
    (Prod.mkHom (𝟙 A) (FinPtd.rho.{u + 1} n i)) (X.1.projMember (fibrePos X i)) (𝟙 _) h)

variable (A n)

/-- The member at a position, as a functor between fibres. -/
noncomputable def membersFunctor (i : Fin n) :
    (base k).Fiber (A, FinPtd.of.{u + 1} n) ⥤ (base k).Fiber (A, FinPtd.of.{u + 1} 1) where
  obj X := fibreMember X i
  map f := fibreMemberHom f i
  map_id X := fibreMember_hom_ext <| by
    rw [projMember_fibreMemberHom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  map_comp f g := fibreMember_hom_ext <| by
    rw [projMember_fibreMemberHom]
    change (f.1 ≫ g.1) ≫ _ = _ ≫ (fibreMemberHom f i).1 ≫ (fibreMemberHom g i).1
    rw [← Category.assoc (X := _) (W := _) (f := projMember _ _), projMember_fibreMemberHom,
      Category.assoc, Category.assoc, projMember_fibreMemberHom]

/-- The projections to the members at a position, as a transformation. -/
noncomputable def membersTrans (i : Fin n) :
    (Functor.Fiber.fiberInclusion :
      (base k).Fiber (A, FinPtd.of.{u + 1} n) ⥤ SimplicialModuleTuple k) ⟶
      membersFunctor A n i ⋙ Functor.Fiber.fiberInclusion where
  app X := X.1.projMember (fibrePos X i)
  naturality _ _ f := (projMember_fibreMemberHom f i).symm

/-- **A tuple over an algebra is the family of its members.** -/
theorem isEquivalence_membersFunctor :
    (Functor.pi' (membersFunctor (k := k) A n)).IsEquivalence where
  faithful := ⟨fun {X Y f f'} h => Subtype.ext (hom_ext_members
    (by
      have := f.2
      have := f'.2
      rw [IsHomLift.fac' (base k) (𝟙 (A, FinPtd.of.{u + 1} n)) f.1,
        IsHomLift.fac' (base k) (𝟙 (A, FinPtd.of.{u + 1} n)) f'.1])
    fun a => by
      have hi := congrFun h (Fin.cast (congrArg (fun z : _ × FinPtd.{u + 1} => z.2.card) Y.2 :) a)
      exact (projMember_fibreMemberHom f _).symm.trans
        ((congrArg (fun t => X.1.projMember _ ≫ Subtype.val t) hi).trans
          (projMember_fibreMemberHom f' _)))⟩
  full := ⟨fun {X Y} g => by
    let j (a : Fin (Y.1.obj.obj (op ⦋0⦌)).index.card) : Fin n :=
      Fin.cast (congrArg (fun z : _ × FinPtd.{u + 1} => z.2.card) Y.2 :) a
    obtain ⟨f, hf, hfg⟩ := exists_comp_projMember (X := Y.1) (Z := X.1)
      (eqToHom (X.2.trans Y.2.symm))
      (fun a => X.1.projMember (fibrePos X (j a)) ≫ (g (j a)).1) (fun a => by
        have := isStronglyCocartesian_fibreMember X (j a)
        have := isStronglyCocartesian_fibreMember Y (j a)
        have hg : (base k).IsHomLift (Prod.mkHom (𝟙 A) (FinPtd.rho.{u + 1} n (j a)))
            (X.1.projMember (fibrePos X (j a)) ≫ (g (j a)).1) :=
          @IsHomLift.comp_lift_id_right' _ _ _ _ (base k) _ _ _ _ _ _ _ inferInstance _ _
            (g (j a)).2
        have h₁ := @IsHomLift.fac' _ _ _ _ (base k) _ _ _ _
          (Prod.mkHom (𝟙 A) (FinPtd.rho.{u + 1} n (j a)))
          (X.1.projMember (fibrePos X (j a)) ≫ (g (j a)).1) hg
        have h₂ : (base k).map (Y.1.projMember a) = eqToHom Y.2 ≫
            Prod.mkHom (𝟙 A) (FinPtd.rho.{u + 1} n (j a)) ≫
              eqToHom (fibreMember Y (j a)).2.symm :=
          IsHomLift.fac' (base k) (Prod.mkHom (𝟙 A) (FinPtd.rho.{u + 1} n (j a)))
            (Y.1.projMember (fibrePos Y (j a)))
        exact h₁.trans ((eqToHom_trans_assoc _ _ _).symm.trans
          (congrArg (eqToHom _ ≫ ·) h₂.symm)))
    have hlift : (base k).IsHomLift (𝟙 (A, FinPtd.of.{u + 1} n)) f :=
      IsHomLift.of_fac' (base k) _ f X.2 Y.2 (by
        rw [hf, Category.id_comp, eqToHom_trans])
    refine ⟨⟨f, hlift⟩, funext fun i => fibreMember_hom_ext ?_⟩
    exact (projMember_fibreMemberHom _ i).trans (hfg (fibrePos Y i))⟩
  essSurj := ⟨fun Y => by
    obtain ⟨X, h, hX, he⟩ :=
      exists_tuple_of_members A n (fun i => (Y i).1) fun i => (Y i).2
    choose e he using he
    refine ⟨⟨X, hX⟩, ⟨(Pi.isoMk fun i => ?_)⟩⟩
    have key : ∀ {c}, (base k).obj (Y i).1 = c → (base k).IsHomLift (𝟙 c) (e i).hom :=
      fun {c} hc => by
        subst hc
        exact he i
    have h' := key (Y i).2
    exact { hom := ⟨(e i).inv,
      @IsHomLift.inv_lift_inv _ _ _ _ (base k) _ _ _ _ (Iso.refl _) (e i) h'⟩
            inv := ⟨(e i).hom, h'⟩
            hom_inv_id := Subtype.ext (e i).inv_hom_id
            inv_hom_id := Subtype.ext (e i).hom_inv_id }⟩

variable {A n}

/-- An equality of positions, in the universe above. -/
theorem eqToHom_finPtd {m m' : FinPtd.{u}} (h : m = m')
    (h' : FinPtd.of.{u + 1} m.card = FinPtd.of m'.card) :
    (eqToHom h : m ⟶ m') = (eqToHom h' : FinPtd.of.{u + 1} m.card ⟶ FinPtd.of m'.card) := by
  subst h
  rfl

/-- A morphism of a fibre fixes the positions. -/
theorem indexHom_fibre_hom {X Y : (base k).Fiber (A, FinPtd.of.{u + 1} n)} (f : X ⟶ Y)
    (h : (X.1.obj.obj (op ⦋0⦌)).index = (Y.1.obj.obj (op ⦋0⦌)).index) :
    (f.1.hom.app (op ⦋0⦌)).indexHom = eqToHom h := by
  have := f.2
  have e := IsHomLift.fac' (base k) (𝟙 (A, FinPtd.of.{u + 1} n)) f.1
  rw [Category.id_comp, eqToHom_trans] at e
  refine Eq.trans ?_ (eqToHom_finPtd h (congrArg Prod.snd (X.2.trans Y.2.symm))).symm
  exact (congrArg (fun b => Prod.snd b) e).trans (prod_eqToHom _).2

/-- A morphism of a fibre is a vertical total quasi-isomorphism if its members are. -/
theorem verticalQuasiIso_of_members {X Y : (base k).Fiber (A, FinPtd.of.{u + 1} n)} (f : X ⟶ Y)
    (hf : ∀ i, verticalQuasiIso k ((membersFunctor A n i).map f).1) :
    verticalQuasiIso k f.1 := by
  refine ⟨isHomLift_id_fibre f, ?_⟩
  have h : (X.1.obj.obj (op ⦋0⦌)).index = (Y.1.obj.obj (op ⦋0⦌)).index :=
    ULift.ext _ _ (congrArg (fun z : _ × FinPtd.{u + 1} => z.2.card) (X.2.trans Y.2.symm) :)
  let j (a : Fin (X.1.obj.obj (op ⦋0⦌)).index.card) : Fin n :=
    Fin.cast (congrArg (fun z : _ × FinPtd.{u + 1} => z.2.card) X.2 :) a
  exact (isTotalQuasiIso_iff_members f.1 h (indexHom_fibre_hom f h)
    (fun a => (fibreMemberHom f (j a)).1) (fun a => projMember_fibreMemberHom f (j a))
    fun a => (indexHom_fibre_hom (fibreMemberHom f (j a)) rfl).trans (eqToHom_refl _ _)).2
      fun a => (hf (j a)).2

/-- **The modules over simplicial algebras are a coCartesian family of symmetric monoidal
infinity-categories** when transport keeps the vertical total quasi-isomorphisms. -/
theorem isCoCartesianFamily_of_isStableVertical (k : Type u) [CommRing k]
    (hW : IsStableVertical (base k) (verticalQuasiIso k)) :
    IsCoCartesianFamily (simplicialModuleFamilyProj k) := by
  have : IsIso (pairNerve (SimplicialObject (CommAlgCat.{u} k))) :=
    isIso_lift_nerveMap_fst_nerveSnd
  refine isCoCartesianFamily_relativeLocalization_toBase (p := base k)
    (fun A n => membersFunctor A n) (fun A n => membersTrans A n)
    (fun A n i X => isStronglyCocartesian_fibreMember X i) isEquivalence_membersFunctor
    (fun A n X Y f hf => verticalQuasiIso_of_members f hf)
    (fun X {i} f => X.exists_isStronglyCocartesian f) hW (proj k) (nerveMap_base_comp k)
    (quasiIsoEdges k) fun x => ?_
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  rw [← nerveMap_base_comp]
  exact and_comm.trans (and_congr Iff.rfl (app_mk₁_eq_σ_iff (nerveBase k) f).symm)

end DerivedGeometry.SimplicialModuleTuple
