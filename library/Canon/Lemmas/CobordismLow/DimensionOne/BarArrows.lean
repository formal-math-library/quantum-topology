import Canon.HigherCat.DualizableObject
import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.CobordismLow.DimensionOne.BarCell
import Canon.Lemmas.HigherCat.AdjunctionUnit

/-!
# Adjoint pairs of a bar construction in homotopy categories

For a symmetric monoidal Segal space `C` the levels of the bisimplicial space of 1-morphisms and
2-morphisms of its bar construction are the simplicial spaces of `C⟨a⟩`, whose arrows up to
homotopy are the morphisms of the homotopy categories. So an adjoint pair there is an adjunction
cell in the diagram of these categories.

## Main definitions

* `CobordismLow.DualLink.hoArrow`: the arrow of a morphism of the homotopy category.
* `CobordismLow.DualLink.barSpaceIso`: the levels of the bar construction.

## Main results

* `CobordismLow.DualLink.isAdjointPair_deloopingSpace_iff`
* `CobordismLow.DualLink.deloopingArrow_surjective`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLow.DualLink

/-! ### The simplicial space of a 1-uple simplicial space -/

/-- The simplicial space of the levels of a 1-uple simplicial space, as a functor. -/
abbrev zeroSliceFunctor : NUpleSimplicialSpace.{u} 1 ⥤ SimplicialObject SSet.{u} where
  obj X := X.zeroSlice
  map f := Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex 0)))
  map_id X := by
    ext : 2
    rfl
  map_comp f g := by
    ext : 2
    rfl

variable {X Y : NUpleSimplicialSpace.{u} 1}

/-- The point of an image is the image of the point. -/
theorem zeroSliceFunctor_map_objZero (φ : X ⟶ Y) (x : X.Obj) :
    ((zeroSliceFunctor.map φ).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) =
      Y.objZero (objMap φ x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x)
    (φ.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)

/-- The objects are the points of level `0`. -/
theorem bijective_objZero (X : NUpleSimplicialSpace.{u} 1) : Function.Bijective X.objZero := by
  let g : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  let t := toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))
  have h₁ : X.map g.op ≫ X.map t.op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, show t ≫ g = 𝟙 _ from funext (Fin.cases
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) fun i => i.elim0), op_id, X.map_id]
  have h₂ : X.map t.op ≫ X.map g.op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, hom_zeroIndex_ext (g ≫ t) (𝟙 _), op_id, X.map_id]
  exact Function.bijective_iff_has_inverse.2 ⟨(X.map g.op).app (op ⦋0⦌),
    fun x => congrArg (fun φ => φ.app (op ⦋0⦌) x) h₂,
    fun z => congrArg (fun φ => φ.app (op ⦋0⦌) z) h₁⟩

/-! ### Arrows of morphisms -/

section Arrow

variable (h : IsSegalSpace X.zeroSlice) {p q r : hoCat X}

/-- The arrow up to homotopy of a morphism of the homotopy category of a Segal space. -/
noncomputable def hoArrow (f : p ⟶ q) : HoArrow X.zeroSlice :=
  ⟨X.objZero p.as, X.objZero q.as,
    SSet.π₀.mk (hoCat.exists_homMk_eq h (x := p.as) (y := q.as) f).choose⟩

/-- The arrow of the class of an arrow. -/
theorem hoArrow_homMk {x y : X.Obj} (a : (X.homSpace x y).Obj) :
    hoArrow h (hoCat.homMk a) = ⟨X.objZero x, X.objZero y, SSet.π₀.mk a⟩ :=
  congrArg (fun c => (⟨X.objZero x, X.objZero y, c⟩ : HoArrow X.zeroSlice))
    (hoCat.π₀_mk_eq_of_homMk_eq h
      (hoCat.exists_homMk_eq h (hoCat.homMk a)).choose_spec)

/-- Parallel morphisms with one arrow are equal. -/
theorem hoArrow_injective : Function.Injective (hoArrow h : (p ⟶ q) → HoArrow X.zeroSlice) :=
  fun f g e => by
    rw [← (hoCat.exists_homMk_eq h (x := p.as) (y := q.as) f).choose_spec,
      ← (hoCat.exists_homMk_eq h (x := p.as) (y := q.as) g).choose_spec]
    exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq
      (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2))

/-- Every arrow between two objects is the arrow of a morphism. -/
theorem exists_hoArrow_eq (u : HoArrow X.zeroSlice) (hs : u.src = X.objZero p.as)
    (ht : u.tgt = X.objZero q.as) : ∃ f : p ⟶ q, hoArrow h f = u := by
  obtain ⟨a, b, c⟩ := u
  obtain rfl : a = X.objZero p.as := hs
  obtain rfl : b = X.objZero q.as := ht
  obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨hoCat.homMk (x := p.as) (y := q.as) e, hoArrow_homMk h e⟩

/-- The arrow of an identity. -/
theorem hoArrow_id (p : hoCat X) : hoArrow h (𝟙 p) = HoArrow.id (X.objZero p.as) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  rw [← hoCat.homMk_idHom x, hoArrow_homMk, X.idHom_eq_idPoint]
  rfl

/-- The arrow of a composite is a composite of the arrows. -/
theorem isComposite_hoArrow (f : p ⟶ q) (g : q ⟶ r) :
    HoArrow.IsComposite (hoArrow h f) (hoArrow h g) (hoArrow h (f ≫ g)) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  obtain ⟨z, rfl⟩ := hoCat.mk_bijective.2 r
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq h f
  obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq h g
  obtain ⟨c, hc, -⟩ := SegalComposition.existsUnique h
    (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
    (SSet.π₀.mk a) (SSet.π₀.mk b)
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨t, h₁, h₂, h₃⟩ := hc
  have e : hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk w := by
    have k := hoCat.homMk_comp (X := X) (x := x) (y := y) (z := z) t
    have e₁ := hoCat.class_eq_of_π₀_mk_eq (a := objMap (X.compFirst x y z) t) (b := a) h₁
    have e₂ := hoCat.class_eq_of_π₀_mk_eq (a := objMap (X.compSecond x y z) t) (b := b) h₂
    have e₃ := hoCat.class_eq_of_π₀_mk_eq (a := objMap (X.compComposite x y z) t) (b := w) h₃
    rwa [hoCat.homMk_congr e₁, hoCat.homMk_congr e₂, hoCat.homMk_congr e₃] at k
  rw [e, hoArrow_homMk, hoArrow_homMk, hoArrow_homMk h (x := x) (y := z) w]
  exact ⟨_, _, _, _, _, _, ⟨t, h₁, h₂, h₃⟩, rfl, rfl, rfl⟩

/-- The composite of two arrows of morphisms is unique. -/
theorem eq_hoArrow_comp {f : p ⟶ q} {g : q ⟶ r} {u : HoArrow X.zeroSlice}
    (hu : HoArrow.IsComposite (hoArrow h f) (hoArrow h g) u) : u = hoArrow h (f ≫ g) := by
  obtain ⟨x, y, z, a, b, c, hc, ea, eb, rfl⟩ := hu
  obtain ⟨x', y', z', a', b', c', hc', ea', eb', ec'⟩ := isComposite_hoArrow h f g
  rw [ec']
  rw [ea] at ea'
  rw [eb] at eb'
  obtain ⟨rfl, ea'⟩ := Sigma.mk.inj ea'
  obtain ⟨rfl, ea'⟩ := Sigma.mk.inj (eq_of_heq ea')
  obtain ⟨-, eb'⟩ := Sigma.mk.inj eb'
  obtain ⟨rfl, eb'⟩ := Sigma.mk.inj (eq_of_heq eb')
  obtain rfl := eq_of_heq ea'
  obtain rfl := eq_of_heq eb'
  rw [(SegalComposition.existsUnique h a b).unique hc hc']

/-- Three arrows of morphisms are in the composition relation exactly when the morphisms
compose. -/
theorem isComposite_hoArrow_iff (f : p ⟶ q) (g : q ⟶ r) (k : p ⟶ r) :
    HoArrow.IsComposite (hoArrow h f) (hoArrow h g) (hoArrow h k) ↔ f ≫ g = k :=
  ⟨fun hu => (hoArrow_injective h (eq_hoArrow_comp h hu)).symm,
    fun e => e ▸ isComposite_hoArrow h f g⟩

/-- Invertible arrows are the arrows of isomorphisms. -/
theorem isIso_hoArrow_iff (f : p ⟶ q) : (hoArrow h f).IsIso ↔ IsIso f := by
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩
    obtain ⟨g, rfl⟩ := exists_hoArrow_eq h (p := q) (q := p) v hv.endpoints.1.symm
      hv.endpoints.2.2.symm
    obtain ⟨g', rfl⟩ := exists_hoArrow_eq h (p := q) (q := p) v' hv'.endpoints.2.1.symm
      hv'.endpoints.1
    have h₁ : f ≫ g = 𝟙 p :=
      (isComposite_hoArrow_iff h f g _).1 ((hoArrow_id h p).symm ▸ hv)
    have h₂ : g' ≫ f = 𝟙 q :=
      (isComposite_hoArrow_iff h g' f _).1 ((hoArrow_id h q).symm ▸ hv')
    have e : g' = g := by rw [← Category.comp_id g', ← h₁, reassoc_of% h₂]
    exact ⟨g, h₁, e ▸ h₂⟩
  · intro hf
    refine ⟨⟨hoArrow h (inv f), ?_⟩, ⟨hoArrow h (inv f), ?_⟩⟩
    · exact hoArrow_id h p ▸ (isComposite_hoArrow_iff h f (inv f) _).2 (IsIso.hom_inv_id f)
    · exact hoArrow_id h q ▸ (isComposite_hoArrow_iff h (inv f) f _).2 (IsIso.inv_hom_id f)

/-- Identifications of objects do not change the arrow. -/
theorem hoArrow_eqToHom_comp {p' q' : hoCat X} (e : p' = p) (e' : q = q') (f : p ⟶ q) :
    hoArrow h (eqToHom e ≫ f ≫ eqToHom e') = hoArrow h f := by
  subst e e'
  simp

/-- The arrow of an image is the image of the arrow. -/
theorem hoArrow_map (h' : IsSegalSpace Y.zeroSlice) (φ : X ⟶ Y) (f : p ⟶ q) :
    hoArrow h' ((hoCat.map φ).map f) = (hoArrow h f).map (zeroSliceFunctor.map φ) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq h f
  rw [hoArrow_homMk, hoCat.map_map_homMk]
  refine (hoArrow_homMk h' _).trans (Eq.trans ?_ (congrArg
    (fun c => (⟨_, _, c⟩ : HoArrow Y.zeroSlice)) (SSet.mapπ₀_mk _ _).symm))
  have key : ∀ (x' y' : (Y.zeroSlice _⦋0⦌) _⦋0⦌) (hg :
      CartesianMonoidalCategory.lift (SSet.const (X.objZero x)) (SSet.const (X.objZero y)) ≫
          MonoidalCategoryStruct.tensorHom ((zeroSliceFunctor.map φ).app (op ⦋0⦌))
            ((zeroSliceFunctor.map φ).app (op ⦋0⦌)) =
        𝟙 (Δ[0] : SSet.{u}) ≫
          CartesianMonoidalCategory.lift (SSet.const x') (SSet.const y')),
      x' = Y.objZero (objMap φ x) → y' = Y.objZero (objMap φ y) →
      (⟨x', y', SSet.π₀.mk ((hoPullback.map
        (f := CartesianMonoidalCategory.lift
          (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        (f' := CartesianMonoidalCategory.lift
          (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        ((zeroSliceFunctor.map φ).app (op ⦋1⦌)) (𝟙 _) _
        (by rw [CartesianMonoidalCategory.lift_map, CartesianMonoidalCategory.comp_lift]
            exact congrArg₂ CartesianMonoidalCategory.lift ((zeroSliceFunctor.map φ).naturality _)
              ((zeroSliceFunctor.map φ).naturality _)) hg).app (op ⦋0⦌) a)⟩ :
          HoArrow Y.zeroSlice) =
        ⟨_, _, SSet.π₀.mk (objMap (homSpaceMap φ x y) a)⟩ := by
    rintro _ _ hg rfl rfl
    rfl
  exact (key _ _ _ (zeroSliceFunctor_map_objZero φ x) (zeroSliceFunctor_map_objZero φ y)).symm

end Arrow

/-! ### The levels of the bar construction -/

/-- The multi-index of a level of the bar construction, without its first entry, as the index of
the simplicial space of a value of `C`. -/
def barIndexIso :
    cellIndexFunctor 1 2 ⋙
        Functor.pi' (fun j : Fin 1 => Pi.eval (fun _ : Fin 2 => SimplexCategory) j.succ) ≅
      CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.sectL SimplexCategory (zeroIndex 0) ⋙
        consFunctor 0 :=
  NatIso.ofComponents (fun p => CategoryTheory.Pi.isoMk fun j => eqToIso (by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl))
    fun f => by
      funext j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact (Category.comp_id (obj := SimplexCategory) _).trans
        (Category.id_comp (obj := SimplexCategory) _).symm

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)

/-- The simplicial spaces of the values of `C` over the simplex category. -/
abbrev barSpace : SimplicialObject (SimplicialObject SSet.{u}) :=
  SegalGamma.ofSimplex ⋙ C ⋙ zeroSliceFunctor

/-- The bisimplicial space of 1-morphisms and 2-morphisms of the bar construction consists of the
simplicial spaces of the values of `C`. -/
def barSpaceIso : (deloopingSpace C).cells 1 ≅ barSpace C :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents
      (fun b => ((C.obj (SegalGamma.ofSimplex.obj a)).mapIso
        ((barIndexIso.app (a.unop, b.unop)).op)).symm)
      (by
        intro b b' g
        change (((C.map (SegalGamma.ofSimplex.map (𝟙 a))).app _) ≫
            (C.obj (SegalGamma.ofSimplex.obj a)).map ((cellIndexFunctor 1 2 ⋙
              Functor.pi' fun j : Fin 1 => Pi.eval (fun _ : Fin 2 => SimplexCategory) j.succ).map
                (Prod.mkHom (𝟙 a.unop) g.unop)).op) ≫
            (C.obj (SegalGamma.ofSimplex.obj a)).map ((barIndexIso.app (a.unop, b'.unop)).inv).op =
          (C.obj (SegalGamma.ofSimplex.obj a)).map ((barIndexIso.app (a.unop, b.unop)).inv).op ≫
            (C.obj (SegalGamma.ofSimplex.obj a)).map ((Prod.sectL SimplexCategory (zeroIndex 0) ⋙
              consFunctor 0).map g.unop).op
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
          Category.id_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
        exact congrArg (fun t => (C.obj (SegalGamma.ofSimplex.obj a)).map t.op)
          (barIndexIso.inv.naturality (Prod.mkHom (𝟙 a.unop) g.unop)).symm))
    (by
      intro a a' f
      refine NatTrans.ext (funext fun b => ?_)
      change (((C.map (SegalGamma.ofSimplex.map f)).app _) ≫
          (C.obj (SegalGamma.ofSimplex.obj a')).map ((cellIndexFunctor 1 2 ⋙
            Functor.pi' fun j : Fin 1 => Pi.eval (fun _ : Fin 2 => SimplexCategory) j.succ).map
              (Prod.mkHom f.unop (𝟙 b.unop))).op) ≫
          (C.obj (SegalGamma.ofSimplex.obj a')).map ((barIndexIso.app (a'.unop, b.unop)).inv).op =
        (C.obj (SegalGamma.ofSimplex.obj a)).map ((barIndexIso.app (a.unop, b.unop)).inv).op ≫
          (C.map (SegalGamma.ofSimplex.map f)).app _
      rw [Category.assoc, ← Functor.map_comp, ← op_comp, ← NatTrans.naturality]
      refine congrArg (fun t => (C.obj (SegalGamma.ofSimplex.obj a)).map (Quiver.Hom.op t) ≫
        (C.map (SegalGamma.ofSimplex.map f)).app _) ?_
      refine (barIndexIso.inv.naturality (Prod.mkHom f.unop (𝟙 b.unop))).symm.trans ?_
      exact (congrArg (· ≫ _) ((Prod.sectL SimplexCategory (zeroIndex 0) ⋙
        consFunctor 0).map_id _)).trans (Category.id_comp _))

/-- The arrow of an object goes to its point. -/
theorem barSpaceIso_deloopingArrow (x : (C.obj (1 : ℕ)).Obj) :
    (((barSpaceIso C).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (deloopingArrow C x) =
      (C.obj (1 : ℕ)).objZero x := by
  have h : (C.obj (1 : ℕ)).map
        (toZero fun j : Fin 1 => (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) j.succ).op ≫
      (C.obj (1 : ℕ)).map (barIndexIso.app (⦋1⦌, ⦋0⦌)).inv.op =
      (C.obj (1 : ℕ)).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op :=
    ((C.obj (1 : ℕ)).map_comp _ _).symm.trans
      (congrArg (fun t => (C.obj (1 : ℕ)).map t) (congrArg Quiver.Hom.op (hom_zeroIndex_ext _ _)))
  exact congrArg (fun t => t.app (op ⦋0⦌) x) h

/-- The identification of the levels is injective on points. -/
theorem barSpaceIso_inv_hom (z : ((((deloopingSpace C).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    (((barSpaceIso C).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((((barSpaceIso C).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z) = z :=
  congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z) (barSpaceIso C).hom_inv_id

/-- Every point of the level `(1, 0)` of the bar construction is the arrow of an object. -/
theorem deloopingArrow_surjective : Function.Surjective (deloopingArrow C) := fun f => by
  obtain ⟨x, hx⟩ := (bijective_objZero (C.obj (1 : ℕ))).2
    ((((barSpaceIso C).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
  exact ⟨x, by rw [← barSpaceIso_inv_hom C (deloopingArrow C x), barSpaceIso_deloopingArrow, hx,
    barSpaceIso_inv_hom]⟩

/-- A map of bisimplicial spaces carries adjoint pairs to adjoint pairs. -/
theorem isAdjointPair_map {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y')
    {f g : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : AdmitsAdjoints.IsAdjointPair Y f g) :
    AdmitsAdjoints.IsAdjointPair Y' (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g) := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, ⟨e', he', hes', het'⟩⟩ := h
  refine ⟨((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω, UnitCounitCell.map φ hω,
    ⟨e.map (φ.app (op ⦋1⦌)), he.map _, ?_, ?_⟩, ⟨e'.map (φ.app (op ⦋1⦌)), he'.map _, ?_, ?_⟩⟩
  · rw [HoArrow.src_map, hes]
  · rw [HoArrow.tgt_map, het, edgeOf_map]
  · rw [HoArrow.src_map, hes']
  · rw [HoArrow.tgt_map, het', edgeOf_map]

/-- An image of a point of the bar construction is the point of the image. -/
theorem barSpace_map_objZero {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) (W : gammaLevel (hoDiagram C) a) :
    (((barSpace C).map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ((C.obj a).objZero W.as) =
      (C.obj b).objZero ((gammaPr (hoDiagram C) (simplexMap θ)).obj W).as :=
  zeroSliceFunctor_map_objZero (C.map (simplexMap θ)) W.as

/-- An edge of a point of the bar construction is the point of the image on the edge. -/
theorem edgeOf_objZero (W : gammaLevel (hoDiagram C) 4) (a b : Fin 5) (h : a ≤ b := by decide) :
    edgeOf (barSpace C) ((C.obj (4 : ℕ)).objZero W.as) a b =
      (C.obj (1 : ℕ)).objZero ((gammaPr (hoDiagram C) (edge a b h)).obj W).as := by
  have e : SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left = SimplexCategory.mkOfLe a b h := by
    ext q
    fin_cases q <;> simp [SimplexCategory.mkOfLe, sup_of_le_right h] <;> rfl
  unfold edgeOf
  rw [e]
  exact barSpace_map_objZero C _ W

/-- A triangle of a point of the bar construction is the point of the image on the triangle. -/
theorem triangleOf_objZero (W : gammaLevel (hoDiagram C) 4) (a b c : Fin 5)
    (h : a ≤ b := by decide) (h' : b ≤ c := by decide) :
    triangleOf (barSpace C) ((C.obj (4 : ℕ)).objZero W.as) a b c =
      (C.obj (2 : ℕ)).objZero ((gammaPr (hoDiagram C) (triangle a b c h h')).obj W).as := by
  have e : SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left =
      SimplexCategory.mkOfLeComp a b c h h' := by
    ext q
    fin_cases q <;>
      simp [SimplexCategory.mkOfLeComp, sup_of_le_right h, sup_of_le_right h'] <;> rfl
  unfold triangleOf
  rw [e]
  exact barSpace_map_objZero C _ W

variable {C} (hC : IsSymmetricMonoidal C)
include hC

/-- The simplicial spaces of the values are Segal spaces. -/
theorem isSegalSpace_zeroSlice (m : SegalGamma) : IsSegalSpace (C.obj m).zeroSlice := by
  rw [← slice_first_eq_zeroSlice]
  exact (hC.1 m).1 0 _

/-- The arrow of a morphism in the value at `⟨m⟩`. -/
noncomputable abbrev levelArrow {m : ℕ} {p q : gammaLevel (hoDiagram C) m} (f : p ⟶ q) :
    HoArrow (C.obj m).zeroSlice :=
  hoArrow (isSegalSpace_zeroSlice hC m) f

/-- The arrow of an image of a morphism is the image of its arrow. -/
theorem levelArrow_image {m k l : ℕ} {g g' : @Quiver.Hom SegalGamma _ m k}
    (d : @Quiver.Hom SegalGamma _ k l) {c c' : @Quiver.Hom SegalGamma _ m l} (hc : g ≫ d = c)
    (hc' : g' ≫ d = c') {W : gammaLevel (hoDiagram C) m}
    (f : (gammaPr (hoDiagram C) g).obj W ⟶ (gammaPr (hoDiagram C) g').obj W) :
    (levelArrow hC f).map (zeroSliceFunctor.map (C.map d)) =
      levelArrow hC (image (hoDiagram C) d hc hc' f) := by
  refine (hoArrow_map _ (isSegalSpace_zeroSlice hC l) (C.map d) f).symm.trans ?_
  rw [image, SegalDiagram.cmp, SegalDiagram.cmp, Iso.app_hom, Iso.app_inv, eqToIso.hom,
    eqToIso.inv, eqToHom_app, eqToHom_app]
  exact (hoArrow_eqToHom_comp _ _ _ _).symm

omit hC in
/-- Equal arrows are in the composition relation together. -/
theorem isComposite_congr {Z : SimplicialObject SSet.{u}} {a b c a' b' c' : HoArrow Z}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    HoArrow.IsComposite a b c ↔ HoArrow.IsComposite a' b' c' := by
  rw [ha, hb, hc]

/-- An adjunction cell of the bar construction is the same as an adjunction cell in the diagram of
homotopy categories. -/
theorem isAdjunctionCell_objZero_iff (W : gammaLevel (hoDiagram C) 4) :
    AdmitsAdjoints.IsAdjunctionCell (barSpace C) ((C.obj (4 : ℕ)).objZero W.as) ↔
      Nonempty (AdjunctionData (hoDiagram C) W) := by
  have idEdge : ∀ (a b : Fin 5) (h : a ≤ b),
      HoArrow.id (edgeOf (barSpace C) ((C.obj (4 : ℕ)).objZero W.as) a b) =
        levelArrow hC (𝟙 ((gammaPr (hoDiagram C) (edge a b h)).obj W)) := fun a b h =>
    (congrArg HoArrow.id (edgeOf_objZero C W a b h)).trans (hoArrow_id _ _).symm
  refine (unitCounitCell_iff_adjunctionArrows (Y := barSpace C)
    ((C.obj (4 : ℕ)).objZero W.as)).trans ⟨?_, ?_⟩
  · rintro ⟨A, B, D, E, T, T', hAs, hAt, hBs, hBt, hDs, hDt, hEs, hEt, hTs, hTt, hT, hT', hA, hB,
      hD, hE, hu, hc, ⟨z, hz, hl⟩, ⟨z', hz', hr⟩⟩
    obtain ⟨a, rfl⟩ := exists_hoArrow_eq (isSegalSpace_zeroSlice hC (2 : ℕ)) A
      (hAs.trans (triangleOf_objZero C W 3 3 4)) (hAt.trans (triangleOf_objZero C W 1 3 4))
    obtain ⟨b, rfl⟩ := exists_hoArrow_eq (isSegalSpace_zeroSlice hC (2 : ℕ)) B
      (hBs.trans (triangleOf_objZero C W 1 2 4)) (hBt.trans (triangleOf_objZero C W 1 2 2))
    obtain ⟨d, rfl⟩ := exists_hoArrow_eq (isSegalSpace_zeroSlice hC (2 : ℕ)) D
      (hDs.trans (triangleOf_objZero C W 0 1 1)) (hDt.trans (triangleOf_objZero C W 0 1 3))
    obtain ⟨e, rfl⟩ := exists_hoArrow_eq (isSegalSpace_zeroSlice hC (2 : ℕ)) E
      (hEs.trans (triangleOf_objZero C W 0 2 3)) (hEt.trans (triangleOf_objZero C W 2 2 3))
    obtain ⟨t, rfl⟩ := exists_hoArrow_eq (isSegalSpace_zeroSlice hC (2 : ℕ)) T
      (hTs.trans (triangleOf_objZero C W 0 1 2)) (hTt.trans (triangleOf_objZero C W 2 3 4))
    obtain ⟨t', rfl⟩ := exists_hoArrow_eq (isSegalSpace_zeroSlice hC (2 : ℕ)) T'
      (p := (gammaPr (hoDiagram C) (triangle 2 3 4)).obj W)
      (q := (gammaPr (hoDiagram C) (triangle 0 1 2)).obj W) hT'.endpoints.2.1.symm
      (hT.endpoints.2.2.symm)
    refine ⟨
      { T := ⟨t, t', (isComposite_hoArrow_iff (isSegalSpace_zeroSlice hC (2 : ℕ)) t t' (𝟙 _)).1 ?_,
          (isComposite_hoArrow_iff (isSegalSpace_zeroSlice hC (2 : ℕ)) t' t (𝟙 _)).1 ?_⟩
        A := a
        B := b
        C := d
        D := e
        face_A := hoArrow_injective (isSegalSpace_zeroSlice hC (1 : ℕ)) ?_
        face_B := hoArrow_injective (isSegalSpace_zeroSlice hC (1 : ℕ)) ?_
        face_C := hoArrow_injective (isSegalSpace_zeroSlice hC (1 : ℕ)) ?_
        face_D := hoArrow_injective (isSegalSpace_zeroSlice hC (1 : ℕ)) ?_
        unit_eq := ((isComposite_hoArrow_iff (isSegalSpace_zeroSlice hC (1 : ℕ)) _ _ _).1 ?_).symm
        counit_eq :=
          ((isComposite_hoArrow_iff (isSegalSpace_zeroSlice hC (1 : ℕ)) _ _ _).1 ?_).symm
        left_triangle := (isComposite_hoArrow_iff (isSegalSpace_zeroSlice hC (1 : ℕ)) _ _ _).1 ?_
        right_triangle := ?_ }⟩
    · exact (hoArrow_id _ _).symm ▸ hT
    · exact (hoArrow_id _ _).symm ▸ hT'
    · exact (levelArrow_image hC _ _ _ a).symm.trans (hA.trans (idEdge 3 4 (by decide)))
    · exact (levelArrow_image hC _ _ _ b).symm.trans (hB.trans (idEdge 1 2 (by decide)))
    · exact (levelArrow_image hC _ _ _ d).symm.trans (hD.trans (idEdge 0 1 (by decide)))
    · exact (levelArrow_image hC _ _ _ e).symm.trans (hE.trans (idEdge 2 3 (by decide)))
    · exact (isComposite_congr ((congrArg (HoArrow.map ((barSpace C).σ 0))
        ((congrArg (HoArrow.map ((barSpace C).δ 1)) (levelArrow_image hC _ _ _ t')).trans
          (levelArrow_image hC _ _ _ _))).trans (levelArrow_image hC _ _ _ _))
        (levelArrow_image hC _ _ _ d) (levelArrow_image hC _ _ _ a)).1 hu
    · exact (isComposite_congr (levelArrow_image hC _ _ _ t') (levelArrow_image hC _ _ _ e)
        (levelArrow_image hC _ _ _ b)).1 hc
    · exact (isComposite_congr (levelArrow_image hC _ _ _ t)
        (eq_hoArrow_comp _ ((isComposite_congr (levelArrow_image hC _ _ _ a)
          (levelArrow_image hC _ _ _ b) rfl).1 hz)) (idEdge 1 2 (by decide))).1 hl
    · refine (Category.assoc _ _ _).symm.trans
        ((isComposite_hoArrow_iff (isSegalSpace_zeroSlice hC (1 : ℕ)) _ _ _).1 ?_)
      exact (isComposite_congr
        (eq_hoArrow_comp _ ((isComposite_congr (levelArrow_image hC _ _ _ d)
          (levelArrow_image hC _ _ _ e) rfl).1 hz'))
        (levelArrow_image hC _ _ _ t') (idEdge 0 1 (by decide))).1 hr
  · rintro ⟨c⟩
    refine ⟨levelArrow hC c.A, levelArrow hC c.B, levelArrow hC c.C, levelArrow hC c.D,
      levelArrow hC c.T.hom, levelArrow hC c.T.inv,
      (triangleOf_objZero C W 3 3 4).symm, (triangleOf_objZero C W 1 3 4).symm,
      (triangleOf_objZero C W 1 2 4).symm, (triangleOf_objZero C W 1 2 2).symm,
      (triangleOf_objZero C W 0 1 1).symm, (triangleOf_objZero C W 0 1 3).symm,
      (triangleOf_objZero C W 0 2 3).symm, (triangleOf_objZero C W 2 2 3).symm,
      (triangleOf_objZero C W 0 1 2).symm, (triangleOf_objZero C W 2 3 4).symm,
      hoArrow_id _ _ ▸ (isComposite_hoArrow_iff _ _ _ _).2 c.T.hom_inv_id,
      hoArrow_id _ _ ▸ (isComposite_hoArrow_iff _ _ _ _).2 c.T.inv_hom_id,
      (levelArrow_image hC _ _ _ c.A).trans
        ((congrArg (levelArrow hC) c.face_A).trans (idEdge 3 4 (by decide)).symm),
      (levelArrow_image hC _ _ _ c.B).trans
        ((congrArg (levelArrow hC) c.face_B).trans (idEdge 1 2 (by decide)).symm),
      (levelArrow_image hC _ _ _ c.C).trans
        ((congrArg (levelArrow hC) c.face_C).trans (idEdge 0 1 (by decide)).symm),
      (levelArrow_image hC _ _ _ c.D).trans
        ((congrArg (levelArrow hC) c.face_D).trans (idEdge 2 3 (by decide)).symm), ?_, ?_, ?_, ?_⟩
    · exact (isComposite_congr ((congrArg (HoArrow.map ((barSpace C).σ 0))
        ((congrArg (HoArrow.map ((barSpace C).δ 1)) (levelArrow_image hC _ _ _ c.T.inv)).trans
          (levelArrow_image hC _ _ _ _))).trans (levelArrow_image hC _ _ _ _))
        (levelArrow_image hC _ _ _ c.C) (levelArrow_image hC _ _ _ c.A)).2
          ((isComposite_hoArrow_iff _ _ _ _).2 c.unit_eq.symm)
    · exact (isComposite_congr (levelArrow_image hC _ _ _ c.T.inv) (levelArrow_image hC _ _ _ c.D)
        (levelArrow_image hC _ _ _ c.B)).2 ((isComposite_hoArrow_iff _ _ _ _).2 c.counit_eq.symm)
    · exact ⟨_, (isComposite_congr (levelArrow_image hC _ _ _ c.A)
        (levelArrow_image hC _ _ _ c.B) rfl).2 (isComposite_hoArrow _ _ _),
        (isComposite_congr (levelArrow_image hC _ _ _ c.T.hom) rfl (idEdge 1 2 (by decide))).2
          ((isComposite_hoArrow_iff _ _ _ _).2 c.left_triangle)⟩
    · exact ⟨_, (isComposite_congr (levelArrow_image hC _ _ _ c.C)
        (levelArrow_image hC _ _ _ c.D) rfl).2 (isComposite_hoArrow _ _ _),
        (isComposite_congr rfl (levelArrow_image hC _ _ _ c.T.inv) (idEdge 0 1 (by decide))).2
          ((isComposite_hoArrow_iff _ _ _ _).2 ((Category.assoc _ _ _).trans c.right_triangle))⟩

/-- Two objects form an adjoint pair of the bar construction exactly when both are sides of an
adjunction cell in the homotopy categories. -/
theorem isAdjointPair_deloopingSpace_iff (x y : (C.obj (1 : ℕ)).Obj) :
    AdmitsAdjoints.IsAdjointPair ((deloopingSpace C).cells 1)
        (deloopingArrow C x) (deloopingArrow C y) ↔
      ∃ W : gammaLevel (hoDiagram C) 4, Nonempty (AdjunctionData (hoDiagram C) W) ∧
        Nonempty ((gammaPr (hoDiagram C) (edge 1 2)).obj W ≅ hoCat.mk x) ∧
        Nonempty ((gammaPr (hoDiagram C) (edge 2 3)).obj W ≅ hoCat.mk y) := by
  have transfer : AdmitsAdjoints.IsAdjointPair ((deloopingSpace C).cells 1)
        (deloopingArrow C x) (deloopingArrow C y) ↔
      AdmitsAdjoints.IsAdjointPair (barSpace C) ((C.obj (1 : ℕ)).objZero x)
        ((C.obj (1 : ℕ)).objZero y) := by
    rw [← barSpaceIso_deloopingArrow, ← barSpaceIso_deloopingArrow]
    refine ⟨isAdjointPair_map _, fun h => ?_⟩
    have h' := isAdjointPair_map (barSpaceIso C).inv h
    rwa [barSpaceIso_inv_hom, barSpaceIso_inv_hom] at h'
  rw [transfer]
  have side : ∀ (z : (C.obj (1 : ℕ)).Obj) (p : gammaLevel (hoDiagram C) 1),
      (∃ e : HoArrow (C.obj (1 : ℕ)).zeroSlice, e.IsIso ∧ e.src = (C.obj (1 : ℕ)).objZero z ∧
        e.tgt = (C.obj (1 : ℕ)).objZero p.as) ↔ Nonempty (p ≅ hoCat.mk z) := by
    intro z p
    constructor
    · rintro ⟨e, he, hs, ht⟩
      obtain ⟨f, rfl⟩ := exists_hoArrow_eq (isSegalSpace_zeroSlice hC (1 : ℕ))
        (p := hoCat.mk z) (q := p) e hs ht
      have := (isIso_hoArrow_iff _ f).1 he
      exact ⟨(asIso f).symm⟩
    · rintro ⟨i⟩
      exact ⟨levelArrow hC i.inv, (isIso_hoArrow_iff _ _).2 i.isIso_inv, rfl, rfl⟩
  constructor
  · rintro ⟨ω, hω, h₁, h₂⟩
    obtain ⟨w, rfl⟩ := (bijective_objZero (C.obj (4 : ℕ))).2 ω
    let W : gammaLevel (hoDiagram C) 4 := hoCat.mk w
    refine ⟨W, (isAdjunctionCell_objZero_iff hC W).1 hω, (side x _).1 ?_, (side y _).1 ?_⟩
    · obtain ⟨e, he, hs, ht⟩ := h₁
      exact ⟨e, he, hs, ht.trans (barSpace_map_objZero C _ W)⟩
    · obtain ⟨e, he, hs, ht⟩ := h₂
      exact ⟨e, he, hs, ht.trans (barSpace_map_objZero C _ W)⟩
  · rintro ⟨W, ⟨c⟩, h₁, h₂⟩
    refine ⟨(C.obj (4 : ℕ)).objZero W.as, (isAdjunctionCell_objZero_iff hC W).2 ⟨c⟩, ?_, ?_⟩
    · obtain ⟨e, he, hs, ht⟩ := (side x _).2 h₁
      exact ⟨e, he, hs, ht.trans (barSpace_map_objZero C _ W).symm⟩
    · obtain ⟨e, he, hs, ht⟩ := (side y _).2 h₂
      exact ⟨e, he, hs, ht.trans (barSpace_map_objZero C _ W).symm⟩

end CobordismLow.DualLink
