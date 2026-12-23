/-
Tests for the category `Kob/h(B)`.
-/
import Canon.BarNatan.KobH
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Tests for the category `Kob/h(B)`

`KobH k` is `Kom/h(Mat(Cob³/l(B)))`: its objects are the complexes of finite length of formal
sums of smoothings, its morphisms are the chain maps up to homotopy, and two objects are
isomorphic exactly when the complexes are homotopy equivalent. The local relations hold in it:
cobordisms with a closed sphere give the same morphism, a closed torus is worth a factor of two,
and the four-tube relation holds; between smoothings placed in one degree nothing else is
identified. In `Kob/h(∅)` a smoothing placed in one degree is not isomorphic to the zero complex,
the cone of its identity is, although that cone is not zero as a complex, and the identity, the
sphere and the torus are three different endomorphisms of a smoothing.
-/

namespace BarNatan

namespace KobHSanity

open CategoryTheory Limits ZeroObject

variable {k : ℕ}

/-! ### The link with `Kom/h`, `Mat` and `Cob³/l` -/

/-- `Kob/h(B)` is the category `Kom/h(Mat(Cob³/l(B)))`. -/
theorem kobH_eq : KobH k = Cat.of (KomH (Mat_ (Cob3l k))) :=
  rfl

/-- A formal complex of cobordisms is regarded within `Kob/h(B)` by regarding it within `Kob(B)`
and passing to homotopy classes of chain maps. -/
theorem ofComplex_eq : KobH.ofComplex k = toKob k ⋙ KomH.quotient (Mat_ (Cob3l k)) :=
  rfl

/-- A complex of finite length of formal sums of smoothings as an object of `KobH k`. -/
noncomputable def of (K : Kom (Mat_ (Cob3l k))) : KobH k :=
  (KomH.quotient (Mat_ (Cob3l k))).obj K

/-- The class of a chain map up to homotopy, a morphism of `KobH k`. -/
noncomputable def homMk {K L : Kom (Mat_ (Cob3l k))} (f : K ⟶ L) : of K ⟶ of L :=
  (KomH.quotient (Mat_ (Cob3l k))).map f

/-- Homotopy is an equivalence relation on chain maps that is compatible with composition. -/
theorem congruence_homotopic : Congruence (Kom.homotopic (Mat_ (Cob3l k))) where
  equivalence :=
    ⟨fun f => ⟨Homotopy.refl f.hom⟩, fun ⟨h⟩ => ⟨h.symm⟩, fun ⟨h⟩ ⟨h'⟩ => ⟨h.trans h'⟩⟩
  comp_left := fun f _ _ ⟨h⟩ => ⟨h.compLeft f.hom⟩
  comp_right := fun g ⟨h⟩ => ⟨h.compRight g.hom⟩

/-! ### Objects and morphisms -/

/-- The objects of `Kob/h(B)` are exactly the complexes of finite length of formal sums of
smoothings. -/
theorem of_bijective : Function.Bijective (of : Kom (Mat_ (Cob3l k)) → KobH k) :=
  ⟨fun _ _ h => congrArg CategoryTheory.Quotient.as h, fun X => ⟨X.as, rfl⟩⟩

/-- Every morphism of `Kob/h(B)` is the class of a chain map. -/
theorem homMk_surjective (K L : Kom (Mat_ (Cob3l k))) :
    Function.Surjective (homMk : (K ⟶ L) → (of K ⟶ of L)) :=
  fun f => (CategoryTheory.Quotient.full_functor (Kom.homotopic (Mat_ (Cob3l k)))).map_surjective f

/-- Two chain maps give the same morphism of `Kob/h(B)` exactly when they are homotopic. -/
theorem homMk_eq_iff {K L : Kom (Mat_ (Cob3l k))} (f g : K ⟶ L) :
    homMk f = homMk g ↔ Nonempty (Homotopy f.hom g.hom) :=
  @CategoryTheory.Quotient.functor_map_eq_iff _ _ (Kom.homotopic (Mat_ (Cob3l k)))
    congruence_homotopic _ _ f g

/-- The class of the identity chain map is the identity. -/
theorem homMk_id (K : Kom (Mat_ (Cob3l k))) : homMk (𝟙 K) = 𝟙 (of K) :=
  rfl

/-- Classes of chain maps are composed through representatives. -/
theorem homMk_comp {K L M : Kom (Mat_ (Cob3l k))} (f : K ⟶ L) (g : L ⟶ M) :
    homMk (f ≫ g) = homMk f ≫ homMk g :=
  rfl

/-- Two complexes are isomorphic in `Kob/h(B)` exactly when they are homotopy equivalent. -/
theorem nonempty_iso_iff (K L : Kom (Mat_ (Cob3l k))) :
    Nonempty (of K ≅ of L) ↔ Nonempty (HomotopyEquiv K.obj L.obj) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := homMk_surjective K L e.hom
    obtain ⟨g, hg⟩ := homMk_surjective L K e.inv
    have h₁ : homMk (f ≫ g) = homMk (𝟙 K) := by
      rw [homMk_comp, homMk_id, hf, hg]
      exact e.hom_inv_id
    have h₂ : homMk (g ≫ f) = homMk (𝟙 L) := by
      rw [homMk_comp, homMk_id, hf, hg]
      exact e.inv_hom_id
    obtain ⟨H₁⟩ := (homMk_eq_iff _ _).1 h₁
    obtain ⟨H₂⟩ := (homMk_eq_iff _ _).1 h₂
    exact ⟨⟨f.hom, g.hom, H₁, H₂⟩⟩
  · rintro ⟨e⟩
    refine ⟨⟨homMk (ObjectProperty.homMk e.hom), homMk (ObjectProperty.homMk e.inv), ?_, ?_⟩⟩
    · rw [← homMk_comp, ← homMk_id, homMk_eq_iff]
      exact ⟨e.homotopyHomInvId⟩
    · rw [← homMk_comp, ← homMk_id, homMk_eq_iff]
      exact ⟨e.homotopyInvHomId⟩

/-! ### Formal complexes of cobordisms regarded within `Kob/h(B)` -/

/-- The object of a formal complex of cobordisms: the complex with the entries of its
differentials taken modulo the local relations. -/
theorem ofComplex_obj (K : Kom (Mat_ (Free ℤ (Cob3 k)))) :
    (KobH.ofComplex k).obj K = of ((toKob k).obj K) :=
  rfl

/-- The morphism of a chain map of formal complexes of cobordisms: the class of the chain map
with its entries taken modulo the local relations. -/
theorem ofComplex_map {K L : Kom (Mat_ (Free ℤ (Cob3 k)))} (f : K ⟶ L) :
    (KobH.ofComplex k).map f = homMk ((toKob k).map f) :=
  rfl

/-- Homotopic chain maps of formal complexes of cobordisms give the same morphism of
`Kob/h(B)`. -/
theorem ofComplex_map_eq_of_homotopy {K L : Kom (Mat_ (Free ℤ (Cob3 k)))} (f g : K ⟶ L)
    (h : Homotopy f.hom g.hom) : (KobH.ofComplex k).map f = (KobH.ofComplex k).map g :=
  (homMk_eq_iff _ _).2 ⟨(Cob3l.quotient k).mapMat_.mapHomotopy h⟩

/-! ### Smoothings placed in one degree -/

/-- The formal complex with the smoothing `O` in degree `n` and zero elsewhere. -/
noncomputable def single (O : Smoothing k) (n : ℤ) : Kom (Mat_ (Free ℤ (Cob3 k))) :=
  ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj
      ((Mat_.embedding (Free ℤ (Cob3 k))).obj (Cob3.freeOf O)),
    n, n, fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n _ i
      (by rcases hi with hi | hi <;> omega)⟩

/-- The chain map between smoothings placed in degree `n` given by a formal combination of
cobordisms. -/
noncomputable def singleMap {O O' : Smoothing k} (c : Cob3.freeOf O ⟶ Cob3.freeOf O') (n : ℤ) :
    single O n ⟶ single O' n :=
  ObjectProperty.homMk ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).map
    ((Mat_.embedding (Free ℤ (Cob3 k))).map c))

/-- Homotopic chain maps agree in a degree where the differential that leaves the source and
the differential that enters the target vanish: there a homotopy contributes nothing. -/
theorem f_eq_of_homotopy {K L : CochainComplex (Mat_ (Cob3l k)) ℤ} (n : ℤ)
    (hK : K.d n (n + 1) = 0) (hL : L.d (n - 1) n = 0) {f g : K ⟶ L} (h : Homotopy f g) :
    f.f n = g.f n := by
  have hc := h.comm n
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (n - 1) n by simp), hK, hL, zero_comp,
    comp_zero, zero_add, zero_add] at hc
  exact hc

/-- The differentials of a smoothing placed in one degree, regarded within `Kob(B)`, vanish. -/
theorem toKob_single_d (O : Smoothing k) (n i j : ℤ) :
    ((toKob k).obj (single O n)).obj.d i j = 0 := by
  change (Cob3l.quotient k).mapMat_.map ((single O n).obj.d i j) = 0
  rw [show (single O n).obj.d i j = 0 from HomologicalComplex.single_obj_d _ _ _ _ _,
    Functor.map_zero]

/-- The entry in degree `n` of the chain map given by a formal combination of cobordisms,
regarded within `Kob(B)`. -/
theorem toKob_singleMap_f {O O' : Smoothing k} (c : Cob3.freeOf O ⟶ Cob3.freeOf O') (n : ℤ) :
    ((toKob k).map (singleMap c n)).hom.f n =
      (Cob3l.quotient k).mapMat_.map
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n _).hom) ≫
      (Mat_.embedding (Cob3l k)).map ((Cob3l.quotient k).map c) ≫
      (Cob3l.quotient k).mapMat_.map
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n _).inv) := by
  change (Cob3l.quotient k).mapMat_.map (((HomologicalComplex.single _ (ComplexShape.up ℤ) n).map
    ((Mat_.embedding (Free ℤ (Cob3 k))).map c)).f n) = _
  rw [HomologicalComplex.single_map_f_self, Functor.map_comp, Functor.map_comp]
  rfl

/-- Between smoothings placed in one degree two formal combinations of cobordisms give the same
morphism of `Kob/h(B)` exactly when they agree modulo the local relations: the homotopies
identify nothing further. -/
theorem ofComplex_map_singleMap_eq_iff {O O' : Smoothing k}
    (c c' : Cob3.freeOf O ⟶ Cob3.freeOf O') (n : ℤ) :
    (KobH.ofComplex k).map (singleMap c n) = (KobH.ofComplex k).map (singleMap c' n) ↔
      (Cob3l.quotient k).map c = (Cob3l.quotient k).map c' := by
  constructor
  · intro h
    obtain ⟨H⟩ := (homMk_eq_iff _ _).1 h
    have h₁ := f_eq_of_homotopy n (toKob_single_d O n _ _) (toKob_single_d O' n _ _) H
    rw [toKob_singleMap_f, toKob_singleMap_f] at h₁
    have key : ∀ {X A Y B : Mat_ (Cob3l k)} (e : X ≅ A) (e' : Y ≅ B) (ψ ψ' : A ⟶ B),
        e.hom ≫ ψ ≫ e'.inv = e.hom ≫ ψ' ≫ e'.inv → ψ = ψ' := fun e e' ψ ψ' h =>
      (Iso.cancel_iso_inv_right _ _ e').1 ((Iso.cancel_iso_hom_left e _ _).1 h)
    exact (Mat_.embedding (Cob3l k)).map_injective
      (key ((Cob3l.quotient k).mapMat_.mapIso
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n
            ((Mat_.embedding (Free ℤ (Cob3 k))).obj (Cob3.freeOf O))))
        ((Cob3l.quotient k).mapMat_.mapIso
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n
            ((Mat_.embedding (Free ℤ (Cob3 k))).obj (Cob3.freeOf O')))) _ _ h₁)
  · intro h
    refine congrArg homMk (ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i => ?_))
    by_cases hi : i = n
    · subst hi
      rw [toKob_singleMap_f, toKob_singleMap_f, h]
    · change (Cob3l.quotient k).mapMat_.map
          (((HomologicalComplex.single _ (ComplexShape.up ℤ) n).map
            ((Mat_.embedding (Free ℤ (Cob3 k))).map c)).f i) =
        (Cob3l.quotient k).mapMat_.map
          (((HomologicalComplex.single _ (ComplexShape.up ℤ) n).map
            ((Mat_.embedding (Free ℤ (Cob3 k))).map c')).f i)
      exact congrArg (Cob3l.quotient k).mapMat_.map
        ((HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n _ i hi).eq_of_tgt _ _)

/-! ### The local relations -/

/-- The relation `S`: two cobordisms that both have a closed sphere among their components give
the same morphism of `Kob/h(B)`. -/
theorem ofComplex_map_eq_of_sphere {O O' : Smoothing k} (C C' : Cobordism O O')
    (h : 0 ∈ C.closed) (h' : 0 ∈ C'.closed) (n : ℤ) :
    (KobH.ofComplex k).map (singleMap (Cob3.freeMk C) n) =
      (KobH.ofComplex k).map (singleMap (Cob3.freeMk C') n) :=
  (ofComplex_map_singleMap_eq_iff _ _ n).2
    ((Cob3l.homMk_eq_zero_of_sphere C h).trans (Cob3l.homMk_eq_zero_of_sphere C' h').symm)

/-- The relation `T`: a cobordism with one more closed torus gives the same morphism of
`Kob/h(B)` as twice the cobordism. -/
theorem ofComplex_map_addClosed_one {O O' : Smoothing k} (C : Cobordism O O') (n : ℤ) :
    (KobH.ofComplex k).map (singleMap (Cob3.freeMk (C.addClosed 1)) n) =
      (KobH.ofComplex k).map (singleMap (Cob3.freeMk C + Cob3.freeMk C) n) :=
  (ofComplex_map_singleMap_eq_iff _ _ n).2
    ((Cob3l.homMk_addClosed_one C).trans ((Cob3l.quotient k).map_add).symm)

/-- The relation `4Tu`: for a cobordism `D` with four further loops in its bottom boundary,
joining the loops `0`, `1` or the loops `2`, `3` by a tube gives, in total, the same morphism of
`Kob/h(B)` as joining the loops `0`, `2` or the loops `1`, `3`. -/
theorem ofComplex_map_fourTu {O O' : Smoothing k} (D : Cobordism (O.addLoops 4) O') (n : ℤ) :
    (KobH.ofComplex k).map (singleMap (Cob3.freeMk ((Cobordism.tube O 0 1).comp D) +
        Cob3.freeMk ((Cobordism.tube O 2 3).comp D)) n) =
      (KobH.ofComplex k).map (singleMap (Cob3.freeMk ((Cobordism.tube O 0 2).comp D) +
        Cob3.freeMk ((Cobordism.tube O 1 3).comp D)) n) :=
  (ofComplex_map_singleMap_eq_iff _ _ n).2
    (((Cob3l.quotient k).map_add).trans
      ((Cob3l.homMk_fourTu D).trans ((Cob3l.quotient k).map_add).symm))

/-! ### Examples in `Kob/h(∅)` -/

/-- The identity of a smoothing without boundary points is not zero in `Kob/h(∅)`: the product
cobordism and the product cobordism with a sphere beside it give different morphisms. -/
theorem ofComplex_map_id_ne_sphere (O : Smoothing 0) (n : ℤ) :
    (KobH.ofComplex 0).map (singleMap (Cob3.freeMk (Cobordism.id O)) n) ≠
      (KobH.ofComplex 0).map (singleMap (Cob3.freeMk ((Cobordism.id O).addClosed 0)) n) := by
  intro h
  have h₁ : Cob3l.homMk (Cobordism.id O) = Cob3l.homMk ((Cobordism.id O).addClosed 0) :=
    (ofComplex_map_singleMap_eq_iff _ _ n).1 h
  rw [Cob3l.homMk_addClosed_zero, Cob3l.homMk_id] at h₁
  exact one_ne_zero ((Cob3l.zsmul_id_eq_zero_iff O 1).1 ((one_smul ℤ _).trans h₁))

/-- A torus beside the product cobordism of a smoothing without boundary points is twice the
identity in `Kob/h(∅)`, and so is not the identity. -/
theorem ofComplex_map_torus_ne_id (O : Smoothing 0) (n : ℤ) :
    (KobH.ofComplex 0).map (singleMap (Cob3.freeMk ((Cobordism.id O).addClosed 1)) n) ≠
      (KobH.ofComplex 0).map (singleMap (Cob3.freeMk (Cobordism.id O)) n) := by
  intro h
  have h₁ : Cob3l.homMk ((Cobordism.id O).addClosed 1) = Cob3l.homMk (Cobordism.id O) :=
    (ofComplex_map_singleMap_eq_iff _ _ n).1 h
  rw [Cob3l.homMk_addClosed_one, Cob3l.homMk_id] at h₁
  have h₂ : (1 : ℤ) • 𝟙 (Cob3l.of O) = 0 := by
    rw [one_smul]
    exact add_eq_left.1 h₁
  exact one_ne_zero ((Cob3l.zsmul_id_eq_zero_iff O 1).1 h₂)

/-- The zero complex. -/
noncomputable def zeroComplex : Kom (Mat_ (Cob3l k)) :=
  ⟨0, 0, 0, fun i _ =>
    (HomologicalComplex.eval _ (ComplexShape.up ℤ) i).map_isZero (isZero_zero _)⟩

/-- A smoothing without boundary points is not a zero object of `Mat(Cob³/l(∅))`. -/
theorem not_isZero_embedding (O : Smoothing 0) :
    ¬ IsZero ((Mat_.embedding (Cob3l 0)).obj (Cob3l.of O)) := by
  intro h
  have h₁ : (Mat_.embedding (Cob3l 0)).map (𝟙 (Cob3l.of O)) =
      (Mat_.embedding (Cob3l 0)).map 0 := by
    rw [CategoryTheory.Functor.map_id, Functor.map_zero]
    exact (IsZero.iff_id_eq_zero _).1 h
  have h₂ : 𝟙 (Cob3l.of O) = 0 := (Mat_.embedding (Cob3l 0)).map_injective h₁
  exact one_ne_zero ((Cob3l.zsmul_id_eq_zero_iff O 1).1 ((one_smul ℤ _).trans h₂))

/-- The term in degree `n` of a smoothing placed in degree `n`, regarded within `Kob(∅)`, is
not a zero object. -/
theorem not_isZero_toKob_single_X (O : Smoothing 0) (n : ℤ) :
    ¬ IsZero ((Cob3l.quotient 0).mapMat_.obj ((single O n).obj.X n)) := fun h =>
  not_isZero_embedding O (h.of_iso ((Cob3l.quotient 0).mapMat_.mapIso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n
      ((Mat_.embedding (Free ℤ (Cob3 0))).obj (Cob3.freeOf O))).symm))

/-- A smoothing without boundary points placed in one degree is not isomorphic to the zero
complex in `Kob/h(∅)`: passing to homotopy classes does not collapse the category. -/
theorem isEmpty_single_iso_zero (O : Smoothing 0) (n : ℤ) :
    IsEmpty ((KobH.ofComplex 0).obj (single O n) ≅ of zeroComplex) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e'⟩ := (nonempty_iso_iff _ _).1 ⟨e⟩
  have hz : IsZero (zeroComplex (k := 0)).obj := isZero_zero _
  have h₀ : e'.hom ≫ e'.inv = 0 := by
    rw [hz.eq_of_tgt e'.hom 0, zero_comp]
  have h₃ := f_eq_of_homotopy n (toKob_single_d O n _ _) (toKob_single_d O n _ _)
    e'.homotopyHomInvId
  rw [h₀] at h₃
  exact not_isZero_toKob_single_X O n ((IsZero.iff_id_eq_zero _).2 h₃.symm)

/-- The additive closure of the category of formal combinations of cobordisms has binary
biproducts, as it has all finite ones. -/
local instance hasBinaryBiproducts : HasBinaryBiproducts (Mat_ (Free ℤ (Cob3 0))) :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- The cone of the identity of a smoothing without boundary points placed in degree `n`: the
formal complex with that smoothing in two consecutive degrees and the identity as
differential. -/
noncomputable def cone (O : Smoothing 0) (n : ℤ) : Kom (Mat_ (Free ℤ (Cob3 0))) :=
  ⟨CochainComplex.mappingCone (𝟙 (single O n).obj), by
    obtain ⟨a, b, h⟩ := (single O n).property
    refine ⟨a - 1, b, fun i hi => ?_⟩
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨h _ (by omega), h _ (by omega)⟩⟩

/-- The cone of the identity of a smoothing without boundary points is isomorphic to the zero
complex in `Kob/h(∅)`, but not in `Kob(∅)`: it has a term that is not zero. -/
theorem cone_iso_zero (O : Smoothing 0) (n : ℤ) :
    Nonempty ((KobH.ofComplex 0).obj (cone O n) ≅ of zeroComplex) ∧
      IsEmpty ((toKob 0).obj (cone O n) ≅ zeroComplex) := by
  constructor
  · rw [ofComplex_obj, nonempty_iso_iff]
    have hz : IsZero (zeroComplex (k := 0)).obj := isZero_zero _
    have H := (Cob3l.quotient 0).mapMat_.mapHomotopy (c := ComplexShape.up ℤ)
      (CochainComplex.mappingCone.homotopyToZeroOfId (single O n).obj)
    rw [CategoryTheory.Functor.map_id, Functor.map_zero] at H
    exact ⟨⟨0, 0, by
      rw [comp_zero]
      exact H.symm, Homotopy.ofEq (hz.eq_of_src _ _)⟩⟩
  · refine ⟨fun e => ?_⟩
    have e' : ((toKob 0).obj (cone O n)).obj ≅ (0 : CochainComplex (Mat_ (Cob3l 0)) ℤ) :=
      (ObjectProperty.ι _).mapIso e
    have hz : IsZero (((toKob 0).obj (cone O n)).obj.X n) :=
      ((HomologicalComplex.eval _ (ComplexShape.up ℤ) n).map_isZero (isZero_zero _)).of_iso
        ((HomologicalComplex.eval _ (ComplexShape.up ℤ) n).mapIso e')
    have hz' : IsZero ((Cob3l.quotient 0).mapMat_.obj ((cone O n).obj.X n)) := hz
    have hab : (Cob3l.quotient 0).mapMat_.map
          ((CochainComplex.mappingCone.inr (𝟙 (single O n).obj)).f n) ≫
        (Cob3l.quotient 0).mapMat_.map
          ((CochainComplex.mappingCone.snd (𝟙 (single O n).obj)).v n n (add_zero n)) =
        𝟙 ((Cob3l.quotient 0).mapMat_.obj ((single O n).obj.X n)) := by
      rw [← Functor.map_comp, CochainComplex.mappingCone.inr_f_snd_v,
        CategoryTheory.Functor.map_id]
    refine not_isZero_toKob_single_X O n ((IsZero.iff_id_eq_zero _).2 (hab.symm.trans ?_))
    exact (congrArg (· ≫ (Cob3l.quotient 0).mapMat_.map
      ((CochainComplex.mappingCone.snd (𝟙 (single O n).obj)).v n n (add_zero n)))
      (hz'.eq_of_tgt ((Cob3l.quotient 0).mapMat_.map
        ((CochainComplex.mappingCone.inr (𝟙 (single O n).obj)).f n)) 0)).trans zero_comp

end KobHSanity

end BarNatan
