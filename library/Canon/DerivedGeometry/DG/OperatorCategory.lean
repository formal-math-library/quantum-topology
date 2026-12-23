import Canon.DerivedGeometry.DG.MultilinearMap

/-!
# The operator category of dg modules over commutative dg algebras

An object is a commutative dg algebra with a finite tuple of dg modules over it.  A map consists
of a map of algebras, a pointed map `α` of finite sets and, for every position `j` of the target,
a semilinear multilinear map out of the modules at the positions over `j`.

## Main definitions

* `DerivedGeometry.ModuleTuple k`: the category;
* `DerivedGeometry.ModuleTuple.toAlgebra`, `DerivedGeometry.ModuleTuple.toFinPtd`: its functors to
  commutative dg algebras and to pointed finite sets.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable (k : Type v) [CommRing k]

/-- An object of the operator category of dg modules: a commutative dg algebra `alg` and modules
`obj a` over it at the positions `a` of the pointed finite set `index`. -/
structure ModuleTuple where
  /-- The algebra. -/
  alg : CommDGAlgCat.{u} k
  /-- The pointed finite set of positions. -/
  index : FinPtd.{u}
  /-- The modules. -/
  obj : Fin index.card → DGModule alg.obj

variable {k}

namespace ModuleTuple

/-- A map of the operator category. -/
structure Hom (X Y : ModuleTuple.{u} k) where
  /-- The map of algebras. -/
  algHom : X.alg ⟶ Y.alg
  /-- The map of positions. -/
  indexHom : X.index ⟶ Y.index
  /-- The multilinear maps. -/
  maps : ∀ j, MultilinearMap algHom.hom X.obj (fibre indexHom j) (Y.obj j)

@[ext (iff := false)] lemma Hom.ext {X Y : ModuleTuple.{u} k} {f g : Hom X Y}
    (h₁ : f.algHom = g.algHom) (h₂ : f.indexHom = g.indexHom)
    (h : ∀ j x, (f.maps j).toFun x = (g.maps j).toFun x) : f = g := by
  obtain ⟨φ, α, f⟩ := f
  obtain ⟨ψ, β, g⟩ := g
  subst h₁ h₂
  congr
  funext j
  exact MultilinearMap.ext (h j)

lemma fibre_id {n : FinPtd.{u}} (j : Fin n.card) : fibre (𝟙 n : n ⟶ n) j = {j} := by
  ext a
  rw [mem_fibre, Finset.mem_singleton]
  exact Option.some_inj

/-- The identity. -/
def Hom.id (X : ModuleTuple.{u} k) : Hom X X where
  algHom := 𝟙 X.alg
  indexHom := 𝟙 X.index
  maps j := MultilinearMap.proj X.obj j _ (fibre_id j)

/-- The composite. -/
def Hom.comp {X Y Z : ModuleTuple.{u} k} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  algHom := f.algHom ≫ g.algHom
  indexHom := f.indexHom ≫ g.indexHom
  maps l := MultilinearMap.comp f.maps (g.maps l) (isPreimage_fibre f.indexHom g.indexHom l)

lemma Hom.id_comp {X Y : ModuleTuple.{u} k} (f : Hom X Y) : (Hom.id X).comp f = f := by
  refine Hom.ext (Category.id_comp _) (Category.id_comp _) fun j x => ?_
  change (Int.negOnePow (crossing _ _ _) : ℤ) • (f.maps j).toFun _ = _
  rw [crossing_eq_zero]
  · simp only [Int.negOnePow_zero, Units.val_one, one_smul]
    refine congrArg (f.maps j).toFun (funext fun a => DGModule.Homog.ext ?_ rfl)
    change ∑ b ∈ fibre (𝟙 X.index : X.index ⟶ X.index) a, (x b).degree = _
    rw [fibre_id, Finset.sum_singleton]
  · rintro a - b - ⟨hab, i, i', hi, hi', h⟩
    obtain rfl : a = i := Option.some_injective _ hi
    obtain rfl : b = i' := Option.some_injective _ hi'
    exact lt_asymm hab h

lemma Hom.comp_id {X Y : ModuleTuple.{u} k} (f : Hom X Y) : f.comp (Hom.id Y) = f := by
  refine Hom.ext (Category.comp_id _) (Category.comp_id _) fun j x => ?_
  change (Int.negOnePow (crossing _ _ _) : ℤ) • (f.maps j).toFun x = _
  rw [crossing_eq_zero]
  · simp
  · rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
    have key : ∀ c, c ∈ fibre (f.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j →
        f.indexHom c = some j := fun c hc => by
      rw [Category.comp_id] at hc
      exact mem_fibre.1 hc
    obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
    obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
    exact lt_irrefl _ h

lemma Hom.assoc {W X Y Z : ModuleTuple.{u} k} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) fun l x => ?_
  let S : Finset (Fin W.index.card) :=
    fibre (f.indexHom ≫ g.indexHom ≫ h.indexHom : W.index ⟶ Z.index) l
  let d : Fin W.index.card → ℤ := fun a => (x a).degree
  let z : ∀ i, (Y.obj i).Homog := fun i =>
    ⟨∑ a ∈ fibre (f.indexHom ≫ g.indexHom : W.index ⟶ Y.index) i, d a,
      (g.maps i).toFun (MultilinearMap.values f.maps x),
      by
        have h := (g.maps i).mem' (MultilinearMap.values f.maps x)
        have e : ∑ j ∈ fibre g.indexHom i, (MultilinearMap.values f.maps x j).degree =
            ∑ a ∈ fibre (f.indexHom ≫ g.indexHom : W.index ⟶ Y.index) i, d a :=
          (isPreimage_fibre f.indexHom g.indexHom i).sum d
        rwa [e] at h⟩
  have e1 : (((f.comp g).comp h).maps l).toFun x =
      ((crossing (f.indexHom ≫ g.indexHom : W.index ⟶ Y.index) S d +
        ∑ i ∈ fibre h.indexHom l, crossing f.indexHom
          (fibre (f.indexHom ≫ g.indexHom : W.index ⟶ Y.index) i) d).negOnePow : ℤ) •
        (h.maps l).toFun z := by
    change ((crossing _ (fibre ((f.indexHom ≫ g.indexHom) ≫ h.indexHom) l) d).negOnePow : ℤ) •
      (h.maps l).toFun _ = _
    rw [Category.assoc, ← sign_smul_smul]
    exact congrArg _ ((h.maps l).map_signs _ z _ fun i _ => ⟨rfl, rfl⟩)
  have e2 : ((f.comp (g.comp h)).maps l).toFun x =
      ((crossing f.indexHom S d + crossing g.indexHom
        (fibre (g.indexHom ≫ h.indexHom : X.index ⟶ Z.index) l)
        fun j => ∑ a ∈ fibre f.indexHom j, d a).negOnePow : ℤ) • (h.maps l).toFun z := by
    rw [← sign_smul_smul]
    change ((crossing _ S d).negOnePow : ℤ) •
      (((crossing g.indexHom _ _).negOnePow : ℤ) • (h.maps l).toFun _) = _
    refine congrArg _ (congrArg _ ((h.maps l).congr' fun i _ => ?_))
    ext
    · exact (isPreimage_fibre f.indexHom g.indexHom i).sum d
    · rfl
  rw [e1, e2, sign_congr (crossing_comp f.indexHom g.indexHom
    (isPreimage_fibre g.indexHom h.indexHom l)
    (isPreimage_fibre f.indexHom (g.indexHom ≫ h.indexHom) l) d)]

instance : Category.{u} (ModuleTuple.{u} k) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- The functor to commutative dg algebras. -/
@[simps] def toAlgebra : ModuleTuple.{u} k ⥤ CommDGAlgCat.{u} k where
  obj X := X.alg
  map f := f.algHom

/-- The functor to pointed finite sets. -/
@[simps] def toFinPtd : ModuleTuple.{u} k ⥤ FinPtd.{u} where
  obj X := X.index
  map f := f.indexHom

end ModuleTuple

end DerivedGeometry
