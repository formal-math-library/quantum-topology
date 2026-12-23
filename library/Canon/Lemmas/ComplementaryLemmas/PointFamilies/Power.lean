import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Powers of infinity-categories

The families of objects of an infinity-category that are indexed by a set form an infinity-category.
Its homotopy category consists of the families of objects of the homotopy category.

## Main definitions and results

* `ComplementaryLemmas.PointFamilies.power D X`: the families of objects of `D` indexed by `X`.
* `ComplementaryLemmas.PointFamilies.power.isLimitFan`: it is a product of copies of `D`.
* `ComplementaryLemmas.PointFamilies.power.components`: the homotopy category.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.PointFamilies

/-- The power of a simplicial set: the families of simplices indexed by a set. -/
def power (D : SSet.{u + 1}) (X : Type u) : SSet.{u + 1} where
  obj n := X → D.obj n
  map f := ↾fun a x => D.map f (a x)
  map_id n := by ext a x; exact D.map_id_apply n (a x)
  map_comp f g := by ext a x; exact D.map_comp_apply f g (a x)

namespace power

variable {D : SSet.{u + 1}} {X Y : Type u}

/-- The member of a family at an index. -/
def π (x : X) : power D X ⟶ D where
  app _ := ↾fun a => a x

variable (D X) in
/-- The power is a product. -/
def isLimitFan : IsLimit (Fan.mk (power D X) π) :=
  Fan.IsLimit.mk _
    (fun s => { app := fun n => ↾fun a x => (s.proj x).app n a
                naturality := fun n m f => by
                  ext a
                  exact funext fun x => NatTrans.naturality_apply (s.proj x) f a })
    (fun _ _ => rfl) fun s m hm => by
      ext n a
      exact funext fun x => ConcreteCategory.congr_hom (NatTrans.congr_app (hm x) n) a

/-- A family of maps to `D` as a map to the power. -/
def lift {K : SSet.{u + 1}} (f : X → (K ⟶ D)) : K ⟶ power D X :=
  Fan.IsLimit.lift (isLimitFan D X) f

/-- The members of the family of maps given by a map to the power. -/
theorem lift_π {K : SSet.{u + 1}} (f : X → (K ⟶ D)) (x : X) : lift f ≫ π x = f x :=
  rfl

/-- Maps to the power with the same members are equal. -/
theorem hom_ext {K : SSet.{u + 1}} {f g : K ⟶ power D X} (h : ∀ x, f ≫ π x = g ≫ π x) : f = g :=
  Fan.IsLimit.hom_ext (isLimitFan D X) f g h

/-- Restriction of families along a map of index sets. -/
def restrict (g : X → Y) : power D Y ⟶ power D X where
  app _ := ↾fun a x => a (g x)

/-- The families of objects of an infinity-category form an infinity-category. -/
instance [Quasicategory D] : Quasicategory (power D X) where
  hornFilling' n i σ₀ h₀ hn := by
    choose σ hσ using fun x => Quasicategory.hornFilling h₀ hn (σ₀ ≫ π x)
    refine ⟨lift σ, ?_⟩
    ext m a
    exact funext fun x => ConcreteCategory.congr_hom (NatTrans.congr_app (hσ x) m) a

/-- An edge between families is invertible exactly if its members are. -/
theorem isInvertibleEdge_iff {e : (power D X) _⦋1⦌} :
    (power D X).IsInvertibleEdge e ↔ ∀ x, D.IsInvertibleEdge ((π x).app _ e) := by
  refine ⟨fun ⟨I⟩ x => ⟨(I.map (π x)).ofEq rfl⟩, fun h => ?_⟩
  have I x := (h x).some
  let i : Edge (X := power D X) _ _ := Edge.mk (fun x => (I x).inv.edge)
    (funext fun x => (I x).inv.src_eq) (funext fun x => (I x).inv.tgt_eq)
  exact ⟨i, Edge.CompStruct.mk (fun x => (I x).homInvId.simplex)
    (funext fun x => (I x).homInvId.d₂) (funext fun x => (I x).homInvId.d₀)
    (funext fun x => (I x).homInvId.d₁), Edge.CompStruct.mk (fun x => (I x).invHomId.simplex)
    (funext fun x => (I x).invHomId.d₂) (funext fun x => (I x).invHomId.d₀)
    (funext fun x => (I x).invHomId.d₁)⟩

/-- The members of a family of objects of the homotopy category. -/
def components (D : SSet.{u + 1}) (X : Type u) :
    SSet.hoFunctor.obj (power D X) ⥤ (X → SSet.hoFunctor.obj D) :=
  Functor.pi' fun x => (SSet.hoFunctor.map (π x)).toFunctor

/-- **The homotopy category of a power** consists of the families of objects of the homotopy
category. -/
theorem isEquivalence_components [Quasicategory D] : (components D X).IsEquivalence where
  essSurj := ⟨fun Y => by
    choose y hy using fun x => HomotopyCategory.mk_surjective (Y x)
    obtain rfl : (fun x => HomotopyCategory.mk (y x)) = Y := funext hy
    exact ⟨HomotopyCategory.mk (V := (truncation 2).obj (power D X)) y, ⟨Iso.refl _⟩⟩⟩
  full := ⟨fun {a b} f => by
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    choose e he using fun x => TwoCells.exists_homMk_eq (f x)
    let e' : Edge (X := power D X) a b := Edge.mk (fun x => (e x).edge)
      (funext fun x => (e x).src_eq) (funext fun x => (e x).tgt_eq)
    exact ⟨HomotopyCategory.homMk e'.toTruncated, funext he⟩⟩
  faithful := ⟨fun {a b} f g h => by
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
    have hid {E : SSet.{u + 1}} (v : E _⦋0⦌) :
        HomotopyCategory.homMk (Edge.id v).toTruncated = 𝟙 _ := HomotopyCategory.homMk_id _
    have s x := (TwoCells.nonempty_compStruct_iff (e.map (π x)) (Edge.id _)
      (e'.map (π x))).2 ((congrArg (_ ≫ ·) (hid _)).trans
        ((Category.comp_id _).trans (congrFun h x)))
    have t : Edge.CompStruct e (Edge.id (X := power D X) b) e' := Edge.CompStruct.mk
      (fun x => (s x).some.simplex)
      (funext fun x => (s x).some.d₂) (funext fun x => (s x).some.d₀)
      (funext fun x => (s x).some.d₁)
    exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (hid _).symm)).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩)⟩

end power

end ComplementaryLemmas.PointFamilies
