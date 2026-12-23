/-
Tests for the category `Kob(k)`.
-/
import Canon.BarNatan.Kob
import Canon.BarNatan.KobH.Sanity
import Canon.BarNatan.Cob3.Sanity

/-!
# Tests for the category `Kob(k)`

`Kob k` is `Kom(Mat(Cob³/l(B_k)))`: its objects are the complexes of finite length of formal
sums of smoothings and its morphisms are the chain maps, which are determined by their entries
and are composed degree by degree. The category `Kob/h(k)` has the same objects and the chain
maps up to homotopy as morphisms. The local relations hold in `Kob(k)`: cobordisms with a closed
sphere give the same morphism, a closed torus is worth a factor of two, and the four-tube
relation holds; two chain maps of formal complexes of cobordisms give the same morphism exactly
when their entries agree modulo the local relations. In `Kob(∅)` a circle placed in one degree
is not isomorphic to the zero complex, and homotopic chain maps are not identified: the cone of
the identity of a smoothing is not isomorphic to the zero complex, although it is in `Kob/h(∅)`.
-/

namespace BarNatan

namespace KobSanity

open CategoryTheory Limits ZeroObject KobHSanity

variable {k : ℕ}

/-! ### The link with `Kom`, `Mat`, `Cob³/l` and `Kob/h(k)` -/

/-- `Kob(k)` is the category `Kom(Mat(Cob³/l(B_k)))`. -/
theorem kob_eq : Kob k = Cat.of (Kom (Mat_ (Cob3l k))) :=
  rfl

/-- A formal complex of cobordisms is regarded within `Kob(k)` by taking its entries modulo the
local relations. -/
theorem ofComplex_eq : Kob.ofComplex k = toKob k :=
  rfl

/-- The functor from `Kob(k)` to `Kob/h(k)`: the identity on objects, sending a chain map to its
class up to homotopy. -/
noncomputable def toKobH (k : ℕ) : Kob k ⥤ KobH k :=
  KomH.quotient (Mat_ (Cob3l k))

/-- `Kob/h(k)` has the same objects as `Kob(k)`. -/
theorem toKobH_obj_bijective : Function.Bijective (toKobH k).obj :=
  of_bijective

/-- Every morphism of `Kob/h(k)` is the class of a morphism of `Kob(k)`. -/
theorem toKobH_map_surjective (K L : Kob k) :
    Function.Surjective ((toKobH k).map : (K ⟶ L) → ((toKobH k).obj K ⟶ (toKobH k).obj L)) :=
  homMk_surjective K L

/-- Two morphisms of `Kob(k)` give the same morphism of `Kob/h(k)` exactly when they are
homotopic. -/
theorem toKobH_map_eq_iff {K L : Kob k} (f g : K ⟶ L) :
    (toKobH k).map f = (toKobH k).map g ↔ Nonempty (Homotopy f.hom g.hom) :=
  homMk_eq_iff f g

/-- Regarding a formal complex of cobordisms within `Kob/h(k)` is regarding it within `Kob(k)`
and passing to homotopy classes. -/
theorem ofComplex_comp_toKobH : Kob.ofComplex k ⋙ toKobH k = KobH.ofComplex k :=
  rfl

/-! ### Objects and morphisms -/

/-- An object of `Kob(k)` is a complex of finite length: its terms vanish outside a bounded
range of degrees. -/
theorem exists_isZero_X (K : Kob k) :
    ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → IsZero (K.obj.X i) :=
  K.property

/-- Two consecutive differentials of an object of `Kob(k)` compose to zero. -/
theorem d_comp_d (K : Kob k) (i j l : ℤ) : K.obj.d i j ≫ K.obj.d j l = 0 :=
  K.obj.d_comp_d i j l

/-- A morphism of `Kob(k)` commutes with the differentials. -/
theorem comm {K L : Kob k} (f : K ⟶ L) (i j : ℤ) :
    f.hom.f i ≫ L.obj.d i j = K.obj.d i j ≫ f.hom.f j :=
  f.hom.comm i j

/-- Every family of matrices that commutes with the differentials is a morphism of `Kob(k)`. -/
theorem exists_hom_f_eq {K L : Kob k} (φ : ∀ i : ℤ, K.obj.X i ⟶ L.obj.X i)
    (h : ∀ i j : ℤ, φ i ≫ L.obj.d i j = K.obj.d i j ≫ φ j) :
    ∃ f : K ⟶ L, ∀ i, f.hom.f i = φ i :=
  ⟨ObjectProperty.homMk ⟨φ, fun i j _ => h i j⟩, fun _ => rfl⟩

/-- A morphism of `Kob(k)` is determined by its matrices in the single degrees. -/
theorem hom_ext_iff {K L : Kob k} (f g : K ⟶ L) : f = g ↔ ∀ i : ℤ, f.hom.f i = g.hom.f i :=
  ⟨fun h i => by rw [h], fun h => ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ h)⟩

/-- The identity of an object of `Kob(k)` is the identity in every degree. -/
theorem id_f (K : Kob k) (i : ℤ) : (𝟙 K : K ⟶ K).hom.f i = 𝟙 (K.obj.X i) :=
  rfl

/-- Morphisms of `Kob(k)` are composed degree by degree. -/
theorem comp_f {K L M : Kob k} (f : K ⟶ L) (g : L ⟶ M) (i : ℤ) :
    (f ≫ g).hom.f i = f.hom.f i ≫ g.hom.f i :=
  rfl

/-- Every entry of a differential of an object of `Kob(k)` is an integral combination of
cobordisms between the two smoothings, taken modulo the local relations. -/
theorem exists_d_eq_sum_homMk (K : Kob k) (i j : ℤ) (p : (K.obj.X i).ι) (q : (K.obj.X j).ι) :
    ∃ c : Cobordism ((K.obj.X i).X p).smoothing ((K.obj.X j).X q).smoothing →₀ ℤ,
      K.obj.d i j p q = c.sum fun C n => n • Cob3l.homMk C :=
  Cob3l.exists_eq_sum_homMk (K.obj.d i j p q)

/-! ### Formal complexes of cobordisms regarded within `Kob(k)` -/

/-- The terms of a formal complex of cobordisms regarded within `Kob(k)` are its terms: the
same formal sums of smoothings. -/
theorem ofComplex_obj_X (K : Kom (Mat_ (Free ℤ (Cob3 k)))) (i : ℤ) :
    ((Kob.ofComplex k).obj K).obj.X i = (Cob3l.quotient k).mapMat_.obj (K.obj.X i) :=
  rfl

/-- The differentials of a formal complex of cobordisms regarded within `Kob(k)` are its
differentials with every entry taken modulo the local relations. -/
theorem ofComplex_obj_d (K : Kom (Mat_ (Free ℤ (Cob3 k)))) (i j : ℤ) :
    ((Kob.ofComplex k).obj K).obj.d i j = (Cob3l.quotient k).mapMat_.map (K.obj.d i j) :=
  rfl

/-- Two chain maps of formal complexes of cobordisms give the same morphism of `Kob(k)` exactly
when in every degree their entries agree modulo the local relations: nothing else is
identified. -/
theorem ofComplex_map_eq_iff {K L : Kom (Mat_ (Free ℤ (Cob3 k)))} (f g : K ⟶ L) :
    (Kob.ofComplex k).map f = (Kob.ofComplex k).map g ↔
      ∀ i : ℤ, (Cob3l.quotient k).mapMat_.map (f.hom.f i) =
        (Cob3l.quotient k).mapMat_.map (g.hom.f i) :=
  hom_ext_iff ((Kob.ofComplex k).map f) ((Kob.ofComplex k).map g)

/-- Between smoothings placed in one degree two formal combinations of cobordisms give the same
morphism of `Kob(k)` exactly when they agree modulo the local relations. -/
theorem ofComplex_map_singleMap_eq_iff {O O' : Smoothing k}
    (c c' : Cob3.freeOf O ⟶ Cob3.freeOf O') (n : ℤ) :
    (Kob.ofComplex k).map (singleMap c n) = (Kob.ofComplex k).map (singleMap c' n) ↔
      (Cob3l.quotient k).map c = (Cob3l.quotient k).map c' := by
  constructor
  · intro h
    have h₁ := congrArg (toKobH k).map h
    exact (KobHSanity.ofComplex_map_singleMap_eq_iff c c' n).1 h₁
  · intro h
    rw [ofComplex_map_eq_iff]
    intro i
    by_cases hi : i = n
    · subst hi
      have h₁ := toKob_singleMap_f c i
      have h₂ := toKob_singleMap_f c' i
      rw [h] at h₁
      exact h₁.trans h₂.symm
    · exact congrArg (Cob3l.quotient k).mapMat_.map
        ((HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n _ i hi).eq_of_tgt _ _)

/-! ### The local relations -/

/-- The relation `S`: two cobordisms that both have a closed sphere among their components give
the same morphism of `Kob(k)`. -/
theorem ofComplex_map_eq_of_sphere {O O' : Smoothing k} (C C' : Cobordism O O')
    (h : 0 ∈ C.closed) (h' : 0 ∈ C'.closed) (n : ℤ) :
    (Kob.ofComplex k).map (singleMap (Cob3.freeMk C) n) =
      (Kob.ofComplex k).map (singleMap (Cob3.freeMk C') n) :=
  (ofComplex_map_singleMap_eq_iff _ _ n).2
    ((Cob3l.homMk_eq_zero_of_sphere C h).trans (Cob3l.homMk_eq_zero_of_sphere C' h').symm)

/-- The relation `T`: a cobordism with one more closed torus gives the same morphism of
`Kob(k)` as twice the cobordism. -/
theorem ofComplex_map_addClosed_one {O O' : Smoothing k} (C : Cobordism O O') (n : ℤ) :
    (Kob.ofComplex k).map (singleMap (Cob3.freeMk (C.addClosed 1)) n) =
      (Kob.ofComplex k).map (singleMap (Cob3.freeMk C + Cob3.freeMk C) n) :=
  (ofComplex_map_singleMap_eq_iff _ _ n).2
    ((Cob3l.homMk_addClosed_one C).trans ((Cob3l.quotient k).map_add).symm)

/-- The relation `4Tu`: for a cobordism `D` with four further loops in its bottom boundary,
joining the loops `0`, `1` or the loops `2`, `3` by a tube gives, in total, the same morphism of
`Kob(k)` as joining the loops `0`, `2` or the loops `1`, `3`. -/
theorem ofComplex_map_fourTu {O O' : Smoothing k} (D : Cobordism (O.addLoops 4) O') (n : ℤ) :
    (Kob.ofComplex k).map (singleMap (Cob3.freeMk ((Cobordism.tube O 0 1).comp D) +
        Cob3.freeMk ((Cobordism.tube O 2 3).comp D)) n) =
      (Kob.ofComplex k).map (singleMap (Cob3.freeMk ((Cobordism.tube O 0 2).comp D) +
        Cob3.freeMk ((Cobordism.tube O 1 3).comp D)) n) :=
  (ofComplex_map_singleMap_eq_iff _ _ n).2
    (((Cob3l.quotient k).map_add).trans
      ((Cob3l.homMk_fourTu D).trans ((Cob3l.quotient k).map_add).symm))

/-! ### Examples in `Kob(∅)` -/

/-- The product cobordism of a smoothing without boundary points and the product cobordism with
a sphere beside it give different morphisms of `Kob(∅)`: the identity is not zero. -/
theorem ofComplex_map_id_ne_sphere (O : Smoothing 0) (n : ℤ) :
    (Kob.ofComplex 0).map (singleMap (Cob3.freeMk (Cobordism.id O)) n) ≠
      (Kob.ofComplex 0).map (singleMap (Cob3.freeMk ((Cobordism.id O).addClosed 0)) n) :=
  fun h => KobHSanity.ofComplex_map_id_ne_sphere O n (congrArg (toKobH 0).map h)

/-- A torus beside the product cobordism of a smoothing without boundary points is not the
identity in `Kob(∅)`: it is twice the identity. -/
theorem ofComplex_map_torus_ne_id (O : Smoothing 0) (n : ℤ) :
    (Kob.ofComplex 0).map (singleMap (Cob3.freeMk ((Cobordism.id O).addClosed 1)) n) ≠
      (Kob.ofComplex 0).map (singleMap (Cob3.freeMk (Cobordism.id O)) n) :=
  fun h => KobHSanity.ofComplex_map_torus_ne_id O n (congrArg (toKobH 0).map h)

/-- The complex with a single circle in degree `0` is an object of `Kob(∅)` that is not
isomorphic to the zero complex. -/
theorem isEmpty_circle_iso_zero :
    IsEmpty ((Kob.ofComplex 0).obj (single (Cob3Sanity.loops 1) 0) ≅ zeroComplex) :=
  ⟨fun e => (isEmpty_single_iso_zero (Cob3Sanity.loops 1) 0).false ((toKobH 0).mapIso e)⟩

/-- The complex with a single circle in degree `0` has the circle as its only term. -/
theorem circle_X_zero :
    Nonempty ((((Kob.ofComplex 0).obj (single (Cob3Sanity.loops 1) 0)).obj.X 0) ≅
      (Mat_.embedding (Cob3l 0)).obj (Cob3l.of (Cob3Sanity.loops 1))) :=
  ⟨(Cob3l.quotient 0).mapMat_.mapIso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      ((Mat_.embedding (Free ℤ (Cob3 0))).obj (Cob3.freeOf (Cob3Sanity.loops 1))))⟩

/-- The additive closure of the category of formal combinations of cobordisms has binary
biproducts, as it has all finite ones. -/
local instance hasBinaryBiproducts : HasBinaryBiproducts (Mat_ (Free ℤ (Cob3 0))) :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- Homotopic chain maps are not identified in `Kob(∅)`: the identity of the cone of the
identity of a smoothing is homotopic to zero, but it is not the zero morphism of `Kob(∅)`. -/
theorem ofComplex_map_id_cone_ne_zero (O : Smoothing 0) (n : ℤ) :
    Nonempty (Homotopy (𝟙 (cone O n) : cone O n ⟶ cone O n).hom
        (0 : cone O n ⟶ cone O n).hom) ∧
      (Kob.ofComplex 0).map (𝟙 (cone O n)) ≠ (Kob.ofComplex 0).map (0 : cone O n ⟶ cone O n) := by
  refine ⟨⟨CochainComplex.mappingCone.homotopyToZeroOfId (single O n).obj⟩, fun h => ?_⟩
  have h₁ := (ofComplex_map_eq_iff _ _).1 h
  have hz : IsZero (zeroComplex (k := 0)).obj := isZero_zero _
  refine (cone_iso_zero O n).2.false ⟨0, 0, ?_, ObjectProperty.hom_ext _ (hz.eq_of_src _ _)⟩
  rw [comp_zero]
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i => ?_)
  have h₂ : (Cob3l.quotient 0).mapMat_.map (𝟙 ((cone O n).obj.X i)) =
      (Cob3l.quotient 0).mapMat_.map (0 : (cone O n).obj.X i ⟶ (cone O n).obj.X i) := h₁ i
  rw [CategoryTheory.Functor.map_id, Functor.map_zero] at h₂
  exact h₂.symm

/-- The cone of the identity of a smoothing without boundary points is not isomorphic to the
zero complex in `Kob(∅)`, although it becomes so in `Kob/h(∅)`. -/
theorem cone_iso_zero_iff (O : Smoothing 0) (n : ℤ) :
    IsEmpty ((Kob.ofComplex 0).obj (cone O n) ≅ zeroComplex) ∧
      Nonempty ((toKobH 0).obj ((Kob.ofComplex 0).obj (cone O n)) ≅
        (toKobH 0).obj zeroComplex) :=
  ⟨(cone_iso_zero O n).2, (cone_iso_zero O n).1⟩

end KobSanity

end BarNatan
