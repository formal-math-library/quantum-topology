/-
Tests for the categories `Kob/±h(k)` and the degrees of their homogeneous morphisms.
-/
import Canon.BarNatan.KobProjective
import Canon.BarNatan.Cob3.Sanity
import Canon.BarNatan.FormalComplex.Sanity
import Canon.BarNatan.Projectivization.Sanity
import Canon.Lemmas.BarNatan.Cob3DegreePart
import Canon.Lemmas.BarNatan.DegreeEuler
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Canon.Lemmas.BarNatan.ShiftedCircle
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Tests for `Kob/±h(k)`

The shifts do not change the morphisms of the shifted smoothings, which are composed as in
`Cob³/l` and satisfy its relations, but they change the degrees: a cobordism `C` is of degree
`deg C + m' - m` from `O{m}` to `O'{m'}`, identities are of degree `0`, the degrees add up under
composition, and the identity of the empty smoothing, from `∅{m}` to `∅{m'}`, is of degree
`m' - m` and of no other degree.  The morphisms of degree `0` are those of the category
`BarNatan.ShiftedSmoothing k`, over which the Khovanov complex is built.

In `Kob/±h(k)` two chain maps have the same class exactly when they are homotopic up to sign.
For the complexes with one shifted smoothing in degree `0` this says that two morphisms give the
same can exactly when they are equal up to sign, so that the integer multiples `n` and `n'` of
the identity of `∅{m}` give the same can exactly when `n = ± n'`.  The identity of the cone of
an identity, which is not zero as a chain map, is the zero can.

Degrees are given between complexes with differentials of degree `0`: there the identity cans
are homogeneous of degree `0`, the degrees of homogeneous cans add up under composition, the zero
can is homogeneous of every degree and every other can of at most one, while over the two-term
complex `∅{0} → ∅{1}` of the identity, whose differential has degree `1`, no can has a degree.
The can of a cobordism `C` from `O{m}`
to `O'{m'}` is homogeneous of degree `deg C + m' - m`, and the can of the identity of the empty
smoothing from `∅{m}` to `∅{m'}` is homogeneous of degree `m' - m` only.
-/

namespace BarNatan

namespace KobProjectiveSanity

open CategoryTheory Limits Cob3Sanity

variable {k : ℕ} {O O' O'' : Smoothing k}

/-! ### Smoothings with a degree shift -/

/-- The shifts do not change the morphisms: the morphisms from `X` to `Y` correspond to the
morphisms of `Cob³/l` between the smoothings of `X` and `Y`. -/
theorem hom_bijective (X Y : GradedSmoothing k) :
    Function.Bijective
      fun f : X ⟶ Y => (f.hom : Cob3l.of X.smoothing ⟶ Cob3l.of Y.smoothing) :=
  ⟨fun _ _ h => InducedCategory.hom_ext h, fun f => ⟨InducedCategory.homMk f, rfl⟩⟩

/-- The morphism of a cobordism is its class modulo the local relations. -/
theorem homMk_hom (C : Cobordism O O') (m m' : ℤ) :
    (GradedSmoothing.homMk C m m').hom = Cob3l.homMk C :=
  rfl

/-- Morphisms are composed as in `Cob³/l`. -/
theorem comp_hom {X Y Z : GradedSmoothing k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- Morphisms are added as in `Cob³/l`. -/
theorem add_hom {X Y : GradedSmoothing k} (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom :=
  rfl

/-- The product cobordism gives the identity of `O{m}`. -/
theorem homMk_id (O : Smoothing k) (m : ℤ) :
    GradedSmoothing.homMk (Cobordism.id O) m m = 𝟙 (GradedSmoothing.mk O m) :=
  InducedCategory.hom_ext (Cob3l.homMk_id O)

/-- Cobordisms placed atop each other give the composite. -/
theorem homMk_comp (C : Cobordism O O') (C' : Cobordism O' O'') (m m' m'' : ℤ) :
    GradedSmoothing.homMk C m m' ≫ GradedSmoothing.homMk C' m' m'' =
      GradedSmoothing.homMk (C.comp C') m m'' :=
  InducedCategory.hom_ext (Cob3l.homMk_comp C C')

/-- The relation `S`: a cobordism with a closed sphere is zero between the shifted smoothings. -/
theorem homMk_eq_zero_of_sphere' (C : Cobordism O O') (h : 0 ∈ C.closed) (m m' : ℤ) :
    GradedSmoothing.homMk C m m' = 0 :=
  InducedCategory.hom_ext (homMk_eq_zero_of_sphere C h)

/-- The relation `T`: a closed torus may be traded for a factor of two. -/
theorem homMk_addClosed_one' (C : Cobordism O O') (m m' : ℤ) :
    GradedSmoothing.homMk (C.addClosed 1) m m' =
      GradedSmoothing.homMk C m m' + GradedSmoothing.homMk C m m' :=
  InducedCategory.hom_ext ((homMk_addClosed_one C).trans (two_nsmul _))

/-! ### The degrees of the morphisms between shifted smoothings -/

/-- A morphism from `O₁{m₁}` to `O₂{m₂}` is homogeneous of degree `d` exactly when, as a
morphism of `Cob³/l`, it is homogeneous of degree `d + m₁ - m₂`. -/
theorem mem_homogeneous_iff {X Y : GradedSmoothing k} (f : X ⟶ Y) (d : ℤ) :
    f ∈ GradedSmoothing.homogeneous X Y d ↔
      f.hom ∈ Cob3l.homogeneous X.smoothing Y.smoothing (d + X.shift - Y.shift) := by
  constructor
  · intro hf
    refine AddSubgroup.closure_induction (p := fun f _ => f.hom ∈
      Cob3l.homogeneous X.smoothing Y.smoothing (d + X.shift - Y.shift)) ?_ ?_ ?_ ?_ hf
    · rintro f ⟨C, hC, rfl⟩
      have h1 : C.deg = C.degree := (Cobordism.degree_eq_sub _).symm
      have h2 : C.degree = d + X.shift - Y.shift := by omega
      exact h2 ▸ Cob3l.homMk_mem_homogeneous C
    · exact zero_mem _
    · intro x y _ _ hx hy
      exact add_mem hx hy
    · intro x _ hx
      exact neg_mem hx
  · intro hf
    have key : ∀ g : Cob3l.of X.smoothing ⟶ Cob3l.of Y.smoothing,
        g ∈ Cob3l.homogeneous X.smoothing Y.smoothing (d + X.shift - Y.shift) →
        (InducedCategory.homMk g : X ⟶ Y) ∈ GradedSmoothing.homogeneous X Y d := by
      intro g hg
      refine AddSubgroup.closure_induction (p := fun g _ =>
        (InducedCategory.homMk g : X ⟶ Y) ∈ GradedSmoothing.homogeneous X Y d) ?_ ?_ ?_ ?_ hg
      · rintro g ⟨C, hC, rfl⟩
        have h1 : C.deg = C.degree := (Cobordism.degree_eq_sub _).symm
        exact AddSubgroup.subset_closure ⟨C, by omega, rfl⟩
      · exact zero_mem _
      · intro x y _ _ hx hy
        exact add_mem hx hy
      · intro x _ hx
        exact neg_mem hx
    exact key f.hom hf

/-- A cobordism `C`, as a morphism from `O{m}` to `O'{m'}`, is homogeneous of degree
`deg C + m' - m`. -/
theorem homMk_mem_homogeneous (C : Cobordism O O') (m m' : ℤ) :
    GradedSmoothing.homMk C m m' ∈ GradedSmoothing.homogeneous (GradedSmoothing.mk O m)
      (GradedSmoothing.mk O' m') (C.deg + m' - m) :=
  AddSubgroup.subset_closure ⟨C, rfl, rfl⟩

/-- Identities are homogeneous of degree `0`. -/
theorem id_mem_homogeneous (X : GradedSmoothing k) : 𝟙 X ∈ GradedSmoothing.homogeneous X X 0 := by
  rw [mem_homogeneous_iff]
  have h := Cob3l.id_mem_homogeneous X.smoothing
  have h0 : (0 : ℤ) + X.shift - X.shift = 0 := by omega
  rw [h0]
  exact h

/-- The degrees add up under composition. -/
theorem comp_mem_homogeneous {X Y Z : GradedSmoothing k} {d d' : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ∈ GradedSmoothing.homogeneous X Y d) (hg : g ∈ GradedSmoothing.homogeneous Y Z d') :
    f ≫ g ∈ GradedSmoothing.homogeneous X Z (d + d') := by
  rw [mem_homogeneous_iff] at hf hg ⊢
  have h := Cob3l.comp_mem_homogeneous hf hg
  have h0 : d + X.shift - Y.shift + (d' + Y.shift - Z.shift) = d + d' + X.shift - Z.shift := by
    omega
  rw [h0] at h
  exact h

/-- The identity of the empty smoothing, as a morphism from `∅{m}` to `∅{m'}`, is homogeneous of
degree `m' - m` and of no other degree. -/
theorem homMk_id_mem_homogeneous_iff (m m' d : ℤ) :
    GradedSmoothing.homMk (Cobordism.id (loops 0)) m m' ∈ GradedSmoothing.homogeneous
      (GradedSmoothing.mk (loops 0) m) (GradedSmoothing.mk (loops 0) m') d ↔ d = m' - m := by
  constructor
  · intro h
    rw [mem_homogeneous_iff] at h
    have h1 : 𝟙 (Cob3l.of (loops 0)) ∈ Cob3l.homogeneous (loops 0) (loops 0) (d + m - m') := by
      rw [← Cob3l.homMk_id]
      exact h
    have h2 := Cob3l.eq_zero_of_mem_homogeneous_of_comp_eq_id _ _ h1 (Category.id_comp _)
    omega
  · rintro rfl
    have h := homMk_mem_homogeneous (Cobordism.id (loops 0)) m m'
    have h0 : (Cobordism.id (loops 0)).deg = 0 :=
      (Cobordism.degree_eq_sub _).symm.trans (Cobordism.degree_id _)
    rw [h0, zero_add] at h
    exact h

/-- The disk bounded by a loop, of degree `1`, is homogeneous of degree `1` from `∅{0}` to
`○{0}` and of degree `0` from `∅{1}` to `○{0}`. -/
theorem homMk_cup_mem_homogeneous :
    GradedSmoothing.homMk cup 0 0 ∈ GradedSmoothing.homogeneous
        (GradedSmoothing.mk (loops 0) 0) (GradedSmoothing.mk (loops 1) 0) 1 ∧
      GradedSmoothing.homMk cup 1 0 ∈ GradedSmoothing.homogeneous
        (GradedSmoothing.mk (loops 0) 1) (GradedSmoothing.mk (loops 1) 0) 0 :=
  ⟨homMk_mem_homogeneous cup 0 0, homMk_mem_homogeneous cup 1 0⟩

/-! ### The shifted smoothings with the morphisms of degree `0` -/

/-- The inclusion of the category of the shifted smoothings and their morphisms of degree `0`,
over which the Khovanov complex is built, into the category with all the morphisms. -/
noncomputable def ofShifted (k : ℕ) : ShiftedSmoothing k ⥤ GradedSmoothing k where
  obj X := GradedSmoothing.mk X.smoothing X.shift
  map f := InducedCategory.homMk f.1

/-- The inclusion is the identity on the smoothings and on the shifts. -/
theorem ofShifted_obj (O : Smoothing k) (m : ℤ) :
    (ofShifted k).obj (ShiftedSmoothing.mk O m) = GradedSmoothing.mk O m :=
  rfl

/-- The inclusion is injective on morphisms. -/
theorem ofShifted_map_injective (X Y : ShiftedSmoothing k) :
    Function.Injective fun f : X ⟶ Y => (ofShifted k).map f := fun _ _ h =>
  Subtype.ext (congrArg InducedCategory.Hom.hom h)

/-- The morphisms of degree `0` between two shifted smoothings are exactly those of the category
`ShiftedSmoothing k`. -/
theorem mem_homogeneous_zero_iff {X Y : ShiftedSmoothing k}
    (f : (ofShifted k).obj X ⟶ (ofShifted k).obj Y) :
    f ∈ GradedSmoothing.homogeneous ((ofShifted k).obj X) ((ofShifted k).obj Y) 0 ↔
      ∃ g : X ⟶ Y, (ofShifted k).map g = f := by
  rw [mem_homogeneous_iff]
  have h0 : (0 : ℤ) + X.shift - Y.shift = X.shift - Y.shift := by omega
  constructor
  · intro h
    exact ⟨⟨f.hom, h0 ▸ h⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact h0 ▸ g.2

/-! ### The cans: chain maps up to homotopy and up to sign -/

/-- The objects of `Kob/±h(k)` are the formal complexes. -/
theorem ofKom_obj_bijective (k : ℕ) : Function.Bijective (KobPH.ofKom k).obj :=
  (Projectivization.functor_obj_bijective (C := KomH (Mat_ (GradedSmoothing k)))).comp
    (FormalComplexSanity.quotient_obj_bijective (C := Mat_ (GradedSmoothing k)))

/-- Every can is the class of a chain map. -/
theorem ofKom_map_surjective (K L : Kom (Mat_ (GradedSmoothing k))) :
    Function.Surjective fun f : K ⟶ L => (KobPH.ofKom k).map f := fun φ => by
  obtain ⟨ψ, hψ⟩ := Projectivization.functor_map_surjective (C := KomH (Mat_ (GradedSmoothing k)))
    _ _ φ
  obtain ⟨f, hf⟩ := FormalComplexSanity.quotient_map_surjective K L ψ
  exact ⟨f, (congrArg (Projectivization.functor _).map hf).trans hψ⟩

/-- Two chain maps give the same can exactly when they are homotopic up to sign: one of them is
homotopic to the other or to its negative. -/
theorem ofKom_map_eq_iff {K L : Kom (Mat_ (GradedSmoothing k))} (f g : K ⟶ L) :
    (KobPH.ofKom k).map f = (KobPH.ofKom k).map g ↔
      Nonempty (Homotopy f.hom g.hom) ∨ Nonempty (Homotopy f.hom (-g.hom)) := by
  let _ := Kom.congruence_homotopic (C := Mat_ (GradedSmoothing k))
  have : (KomH.quotient (Mat_ (GradedSmoothing k))).Additive :=
    Quotient.functor_additive (Kom.homotopic (Mat_ (GradedSmoothing k))) _
  have h1 : (KobPH.ofKom k).map f = (KobPH.ofKom k).map g ↔
      (KomH.quotient _).map f = (KomH.quotient _).map g ∨
        (KomH.quotient _).map f = -(KomH.quotient _).map g :=
    Projectivization.functor_map_eq_iff _ _
  rw [h1, ← Functor.map_neg, FormalComplexSanity.quotient_map_eq_iff,
    FormalComplexSanity.quotient_map_eq_iff]
  rfl

/-- A chain map and its negative give the same can. -/
theorem ofKom_map_neg {K L : Kom (Mat_ (GradedSmoothing k))} (f : K ⟶ L) :
    (KobPH.ofKom k).map (-f) = (KobPH.ofKom k).map f :=
  (ofKom_map_eq_iff _ _).2 (Or.inr ⟨Homotopy.refl _⟩)

/-- Homotopic chain maps give the same can. -/
theorem ofKom_map_eq_of_homotopy {K L : Kom (Mat_ (GradedSmoothing k))} (f g : K ⟶ L)
    (h : Homotopy f.hom g.hom) : (KobPH.ofKom k).map f = (KobPH.ofKom k).map g :=
  (ofKom_map_eq_iff _ _).2 (Or.inl ⟨h⟩)

/-! ### Complexes with one shifted smoothing -/

/-- The formal direct sum with the shifted smoothing `X` as its only summand in degree `0`, and
without summands in the other degrees. -/
noncomputable def oneTermX (X : GradedSmoothing k) (r : ℤ) : Mat_ (GradedSmoothing k) :=
  ⟨Fin (if r = 0 then 1 else 0), fun _ => X⟩

/-- The formal complex with the shifted smoothing `X` in degree `0` and nothing elsewhere. -/
noncomputable def oneTerm (X : GradedSmoothing k) : Kom (Mat_ (GradedSmoothing k)) :=
  ⟨{ X := oneTermX X
     d := fun _ _ => 0
     shape := fun _ _ _ => rfl
     d_comp_d' := fun _ _ _ _ _ => zero_comp },
    0, 0, fun i hi => by
      have : IsEmpty (oneTermX X i).ι := by
        change IsEmpty (Fin (if i = 0 then 1 else 0))
        rw [if_neg (by omega)]
        infer_instance
      exact ⟨fun _ => ⟨⟨⟨fun a => isEmptyElim a⟩, fun _ => by ext a; exact isEmptyElim a⟩⟩,
        fun _ => ⟨⟨⟨fun _ b => isEmptyElim b⟩, fun _ => by ext _ b; exact isEmptyElim b⟩⟩⟩⟩

/-- The chain map between two such complexes given by a morphism of shifted smoothings. -/
noncomputable def oneTermMap {X Y : GradedSmoothing k} (f : X ⟶ Y) : oneTerm X ⟶ oneTerm Y :=
  ObjectProperty.homMk
    { f := fun r => (fun _ _ => f : oneTermX X r ⟶ oneTermX Y r)
      comm' := fun _ _ _ => (comp_zero).trans (zero_comp).symm }

/-- The entries of the chain map of a morphism are that morphism. -/
theorem oneTermMap_hom_f {X Y : GradedSmoothing k} (f : X ⟶ Y) (r : ℤ)
    (a : ((oneTerm X).obj.X r).ι) (b : ((oneTerm Y).obj.X r).ι) :
    (oneTermMap f).hom.f r a b = f :=
  rfl

/-- A chain map between two complexes with one shifted smoothing has, in degree `0`, the one
entry of every chain map homotopic to it: the differentials are zero. -/
theorem hom_f_eq_of_homotopy {X Y : GradedSmoothing k} {f g : oneTerm X ⟶ oneTerm Y}
    (h : Homotopy f.hom g.hom) : f.hom.f 0 = g.hom.f 0 := by
  have hc := h.comm 0
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel 0 (0 + 1) from rfl),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (0 - 1) 0 by simp)] at hc
  rw [show (oneTerm X).obj.d 0 (0 + 1) = 0 from rfl,
    show (oneTerm Y).obj.d (0 - 1) 0 = 0 from rfl, zero_comp, comp_zero, zero_add,
    zero_add] at hc
  exact hc

/-- Two morphisms of shifted smoothings give the same can between the complexes with one
shifted smoothing exactly when they are equal up to sign: the homotopies identify nothing
there. -/
theorem ofKom_map_oneTermMap_eq_iff {X Y : GradedSmoothing k} (f g : X ⟶ Y) :
    (KobPH.ofKom k).map (oneTermMap f) = (KobPH.ofKom k).map (oneTermMap g) ↔
      f = g ∨ f = -g := by
  rw [ofKom_map_eq_iff]
  constructor
  · rintro (h | h)
    · obtain ⟨h⟩ := h
      exact Or.inl (congrFun (congrFun (hom_f_eq_of_homotopy h) ⟨0, Nat.one_pos⟩)
        ⟨0, Nat.one_pos⟩)
    · obtain ⟨h⟩ := h
      have h' : Homotopy (oneTermMap f).hom (oneTermMap (-g)).hom :=
        h.trans (Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun _ => rfl))
      exact Or.inr (congrFun (congrFun (hom_f_eq_of_homotopy h') ⟨0, Nat.one_pos⟩)
        ⟨0, Nat.one_pos⟩)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨Homotopy.refl _⟩
    · exact Or.inr ⟨Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun _ => rfl)⟩

/-- The integer multiples `n` and `n'` of the identity of the empty smoothing give the same can
of `∅{m}` exactly when `n = ± n'`: the cans are not all equal, and a can is a chain map up to
sign and nothing more. -/
theorem ofKom_map_oneTermMap_zsmul_id_eq_iff (m n n' : ℤ) :
    (KobPH.ofKom 0).map (oneTermMap (n • 𝟙 (GradedSmoothing.mk (loops 0) m))) =
        (KobPH.ofKom 0).map (oneTermMap (n' • 𝟙 (GradedSmoothing.mk (loops 0) m))) ↔
      n = n' ∨ n = -n' := by
  rw [ofKom_map_oneTermMap_eq_iff]
  have key : ∀ a : ℤ, a • 𝟙 (GradedSmoothing.mk (loops 0) m) = 0 ↔ a = 0 := fun a =>
    ⟨fun h => (Cob3l.zsmul_id_eq_zero_iff (loops 0) a).1
      (show (a • 𝟙 (GradedSmoothing.mk (loops 0) m)).hom = 0 by rw [h]; rfl),
      fun h => by rw [h, zero_smul]⟩
  constructor
  · rintro (h | h)
    · exact Or.inl (sub_eq_zero.1 ((key _).1 (by rw [sub_smul, h, sub_self])))
    · exact Or.inr (sub_eq_zero.1 ((key (n - -n')).1 (by
        rw [sub_smul, neg_smul, h, sub_self])))
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (neg_smul _ _)

/-- A cobordism with a closed sphere gives the can of the zero chain map. -/
theorem ofKom_map_oneTermMap_sphere (C : Cobordism O O') (h : 0 ∈ C.closed) (m m' : ℤ) :
    (KobPH.ofKom k).map (oneTermMap (GradedSmoothing.homMk C m m')) =
      (KobPH.ofKom k).map (oneTermMap 0) :=
  congrArg (fun f => (KobPH.ofKom k).map (oneTermMap f)) (homMk_eq_zero_of_sphere' C h m m')

/-! ### The cone of an identity -/

/-- The additive closure of the shifted smoothings has binary biproducts, as it has all finite
ones. -/
local instance hasBinaryBiproducts : HasBinaryBiproducts (Mat_ (GradedSmoothing k)) :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- The cone of the identity of the complex with the one shifted smoothing `X`: the formal
complex with `X` in two consecutive degrees and the identity as its differential. -/
noncomputable def cone (X : GradedSmoothing k) : Kom (Mat_ (GradedSmoothing k)) :=
  ⟨CochainComplex.mappingCone (𝟙 (oneTerm X).obj),
    FormalComplexSanity.finiteLength_mappingCone _ (oneTerm X).property (oneTerm X).property⟩

/-- The identity of the cone of an identity is the zero can, being homotopic to zero. -/
theorem ofKom_map_id_cone (X : GradedSmoothing k) :
    (KobPH.ofKom k).map (𝟙 (cone X)) = (KobPH.ofKom k).map 0 :=
  ofKom_map_eq_of_homotopy _ _ (CochainComplex.mappingCone.homotopyToZeroOfId (oneTerm X).obj)

/-- The identity of the cone of the identity of `∅{m}` is not the zero chain map, although it is
the zero can: the homotopies do identify chain maps. -/
theorem id_cone_ne_zero (m : ℤ) :
    (𝟙 (cone (GradedSmoothing.mk (loops 0) m)) : cone (GradedSmoothing.mk (loops 0) m) ⟶ _) ≠
      0 := by
  intro h
  let K := (oneTerm (GradedSmoothing.mk (loops 0) m)).obj
  have h1 : 𝟙 ((CochainComplex.mappingCone (𝟙 K)).X 0) = 0 :=
    congrArg (fun f : cone (GradedSmoothing.mk (loops 0) m) ⟶ _ => f.hom.f 0) h
  have h2 : (CochainComplex.mappingCone.inr (𝟙 K)).f 0 ≫
      (CochainComplex.mappingCone.snd (𝟙 K)).v 0 0 (add_zero 0) = 𝟙 (K.X 0) :=
    CochainComplex.mappingCone.inr_f_snd_v _ _
  have h3 : 𝟙 (K.X 0) = 0 := by
    rw [← h2, ← Category.id_comp ((CochainComplex.mappingCone.snd (𝟙 K)).v 0 0 (add_zero 0)), h1,
      zero_comp, comp_zero]
  have h4 : (𝟙 (K.X 0) : K.X 0 ⟶ K.X 0) ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ =
      𝟙 (GradedSmoothing.mk (loops 0) m) :=
    Mat_.id_apply_self _ _
  rw [h3] at h4
  exact one_ne_zero ((Cob3l.zsmul_id_eq_zero_iff (loops 0) 1).1
    ((one_smul ℤ _).trans (congrArg InducedCategory.Hom.hom h4).symm))

/-! ### The degrees of the homogeneous cans -/

/-- The can of a chain map all of whose entries are homogeneous of degree `d` is homogeneous of
degree `d`. -/
theorem isHomogeneous_ofKom_map {K L : Kom (Mat_ (GradedSmoothing k))}
    (hK : KobPH.HasDegreeZeroDifferential K) (hL : KobPH.HasDegreeZeroDifferential L)
    (f : K ⟶ L) (d : ℤ)
    (hf : ∀ (r : ℤ) (a : (K.obj.X r).ι) (b : (L.obj.X r).ι),
      f.hom.f r a b ∈ GradedSmoothing.homogeneous ((K.obj.X r).X a) ((L.obj.X r).X b) d) :
    KobPH.IsHomogeneous ((KobPH.ofKom k).map f) d :=
  ⟨⟨hK, hL⟩, f, hf, rfl⟩

/-- The zero can between complexes with differentials of degree `0` is homogeneous of every
degree. -/
theorem isHomogeneous_ofKom_map_zero {K L : Kom (Mat_ (GradedSmoothing k))}
    (hK : KobPH.HasDegreeZeroDifferential K) (hL : KobPH.HasDegreeZeroDifferential L) (d : ℤ) :
    KobPH.IsHomogeneous ((KobPH.ofKom k).map (0 : K ⟶ L)) d :=
  isHomogeneous_ofKom_map hK hL 0 d fun _ _ _ => zero_mem _

/-- The identity cans of the complexes with differentials of degree `0` are homogeneous of
degree `0`. -/
theorem isHomogeneous_id (K : Kom (Mat_ (GradedSmoothing k)))
    (hK : KobPH.HasDegreeZeroDifferential K) :
    KobPH.IsHomogeneous (𝟙 ((KobPH.ofKom k).obj K)) 0 := by
  refine ⟨⟨hK, hK⟩, 𝟙 K, fun r a b => ?_, (KobPH.ofKom k).map_id K⟩
  by_cases hab : a = b
  · subst hab
    have h : (𝟙 K : K ⟶ K).hom.f r a a = 𝟙 _ := Mat_.id_apply_self _ a
    rw [h]
    exact id_mem_homogeneous _
  · have h : (𝟙 K : K ⟶ K).hom.f r a b = 0 := Mat_.id_apply_of_ne _ a b hab
    rw [h]
    exact zero_mem _

/-- The degrees add up under the composition of cans: the composite of a can homogeneous of
degree `d` and a can homogeneous of degree `d'` is homogeneous of degree `d + d'`. -/
theorem isHomogeneous_comp {K L M : Kom (Mat_ (GradedSmoothing k))} {d d' : ℤ}
    {φ : (KobPH.ofKom k).obj K ⟶ (KobPH.ofKom k).obj L}
    {ψ : (KobPH.ofKom k).obj L ⟶ (KobPH.ofKom k).obj M} (hφ : KobPH.IsHomogeneous φ d)
    (hψ : KobPH.IsHomogeneous ψ d') : KobPH.IsHomogeneous (φ ≫ ψ) (d + d') := by
  obtain ⟨⟨hK, -⟩, f, hf, rfl⟩ := hφ
  obtain ⟨⟨-, hM⟩, g, hg, rfl⟩ := hψ
  refine ⟨⟨hK, hM⟩, f ≫ g, fun r a c => ?_, (KobPH.ofKom k).map_comp f g⟩
  have h : (f ≫ g).hom.f r a c = ∑ b, f.hom.f r a b ≫ g.hom.f r b c := rfl
  rw [h]
  exact sum_mem fun b _ => comp_mem_homogeneous (hf r a b) (hg r b c)

/-- A complex with one shifted smoothing has differentials of degree `0`: they are zero. -/
theorem hasDegreeZeroDifferential_oneTerm (X : GradedSmoothing k) :
    KobPH.HasDegreeZeroDifferential (oneTerm X) := fun _ _ _ => zero_mem _

/-- The can of a morphism of shifted smoothings, between the complexes with one shifted
smoothing, is homogeneous of degree `d` exactly when the morphism is. -/
theorem isHomogeneous_oneTermMap_iff {X Y : GradedSmoothing k} (g : X ⟶ Y) (d : ℤ) :
    KobPH.IsHomogeneous ((KobPH.ofKom k).map (oneTermMap g)) d ↔
      g ∈ GradedSmoothing.homogeneous X Y d := by
  constructor
  · rintro ⟨-, f, hf, h⟩
    have h0 := hf 0 ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩
    rcases (ofKom_map_eq_iff _ _).1 h with H | H
    · obtain ⟨H⟩ := H
      have e : f.hom.f 0 ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ = g :=
        congrFun (congrFun (hom_f_eq_of_homotopy H) ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩
      exact e ▸ h0
    · obtain ⟨H⟩ := H
      have H' : Homotopy f.hom (oneTermMap (-g)).hom :=
        H.trans (Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun _ => rfl))
      have e : f.hom.f 0 ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ = -g :=
        congrFun (congrFun (hom_f_eq_of_homotopy H') ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩
      exact neg_neg g ▸ neg_mem (e ▸ h0)
  · intro hg
    exact isHomogeneous_ofKom_map (hasDegreeZeroDifferential_oneTerm X)
      (hasDegreeZeroDifferential_oneTerm Y) _ d fun _ _ _ => hg

/-- The can of a cobordism `C` from `O{m}` to `O'{m'}` is homogeneous of degree
`deg C + m' - m`. -/
theorem isHomogeneous_oneTermMap_homMk (C : Cobordism O O') (m m' : ℤ) :
    KobPH.IsHomogeneous ((KobPH.ofKom k).map (oneTermMap (GradedSmoothing.homMk C m m')))
      (C.deg + m' - m) :=
  (isHomogeneous_oneTermMap_iff _ _).2 (homMk_mem_homogeneous C m m')

/-- The can of the identity of the empty smoothing from `∅{m}` to `∅{m'}` is homogeneous of
degree `m' - m` and of no other degree: the shifts change the degrees, and a can that is not
zero has at most one degree here. -/
theorem isHomogeneous_oneTermMap_id_iff (m m' d : ℤ) :
    KobPH.IsHomogeneous
        ((KobPH.ofKom 0).map (oneTermMap (GradedSmoothing.homMk (Cobordism.id (loops 0)) m m')))
        d ↔ d = m' - m :=
  (isHomogeneous_oneTermMap_iff _ _).trans (homMk_id_mem_homogeneous_iff m m' d)

/-- The can of the disk bounded by a loop is homogeneous of degree `1` from `∅{0}` to `○{0}` and
of degree `0` from `∅{1}` to `○{0}`. -/
theorem isHomogeneous_oneTermMap_cup :
    KobPH.IsHomogeneous ((KobPH.ofKom 0).map (oneTermMap (GradedSmoothing.homMk cup 0 0))) 1 ∧
      KobPH.IsHomogeneous ((KobPH.ofKom 0).map (oneTermMap (GradedSmoothing.homMk cup 1 0))) 0 :=
  ⟨isHomogeneous_oneTermMap_homMk cup 0 0, isHomogeneous_oneTermMap_homMk cup 1 0⟩

/-! ### At most one degree -/

/-- The part of degree `d` of a morphism of shifted smoothings. -/
noncomputable def gPart (X Y : GradedSmoothing k) (d : ℤ) : (X ⟶ Y) →+ (X ⟶ Y) where
  toFun f := InducedCategory.homMk (Cob3l.degPart (d + X.shift - Y.shift) f.hom)
  map_zero' := InducedCategory.hom_ext (map_zero (Cob3l.degPart (O := X.smoothing)
    (O' := Y.smoothing) _))
  map_add' f g := InducedCategory.hom_ext
    (map_add (Cob3l.degPart (O := X.smoothing) (O' := Y.smoothing) (d + X.shift - Y.shift))
      f.hom g.hom)

/-- A morphism homogeneous of degree `e` is its part of degree `e` and has no other part. -/
theorem gPart_of_mem {X Y : GradedSmoothing k} (d e : ℤ) {f : X ⟶ Y}
    (hf : f ∈ GradedSmoothing.homogeneous X Y e) : gPart X Y d f = if e = d then f else 0 := by
  apply InducedCategory.hom_ext
  have hm := (mem_homogeneous_iff f e).1 hf
  by_cases h : e = d
  · rw [if_pos h]
    subst h
    exact Cob3l.degPart_of_mem hm
  · rw [if_neg h]
    exact Cob3l.degPart_of_mem_of_ne hm (by omega)

/-- The part of degree `d` of a matrix of morphisms of shifted smoothings. -/
noncomputable def mPart (M N : Mat_ (GradedSmoothing k)) (d : ℤ) : (M ⟶ N) →+ (M ⟶ N) where
  toFun F a b := gPart (M.X a) (N.X b) d (F a b)
  map_zero' := by
    ext a b
    exact map_zero (gPart (M.X a) (N.X b) d)
  map_add' F G := by
    ext a b
    exact map_add (gPart (M.X a) (N.X b) d) (F a b) (G a b)

/-- The parts commute with a matrix of degree `0` on the left. -/
theorem mPart_comp_left {M N P : Mat_ (GradedSmoothing k)} (d : ℤ) (A : M ⟶ N) (G : N ⟶ P)
    (hA : ∀ a b, A a b ∈ GradedSmoothing.homogeneous (M.X a) (N.X b) 0) :
    mPart M P d (A ≫ G) = A ≫ mPart N P d G := by
  ext a c
  have h1 : (A ≫ G) a c = ∑ b, A a b ≫ G b c := rfl
  have h2 : (A ≫ mPart N P d G) a c = ∑ b, A a b ≫ gPart (N.X b) (P.X c) d (G b c) := rfl
  change gPart (M.X a) (P.X c) d ((A ≫ G) a c) = _
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun b _ => InducedCategory.hom_ext ?_
  refine Eq.trans ?_ (Cob3l.comp_degPart ((mem_homogeneous_iff _ _).1 (hA a b)) (G b c).hom
    (d + (N.X b).shift - (P.X c).shift))
  exact congrArg (fun n => Cob3l.degPart n ((A a b).hom ≫ (G b c).hom)) (by omega)

/-- The parts commute with a matrix of degree `0` on the right. -/
theorem mPart_comp_right {M N P : Mat_ (GradedSmoothing k)} (d : ℤ) (F : M ⟶ N) (B : N ⟶ P)
    (hB : ∀ b c, B b c ∈ GradedSmoothing.homogeneous (N.X b) (P.X c) 0) :
    mPart M P d (F ≫ B) = mPart M N d F ≫ B := by
  ext a c
  have h1 : (F ≫ B) a c = ∑ b, F a b ≫ B b c := rfl
  have h2 : (mPart M N d F ≫ B) a c = ∑ b, gPart (M.X a) (N.X b) d (F a b) ≫ B b c := rfl
  change gPart (M.X a) (P.X c) d ((F ≫ B) a c) = _
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun b _ => InducedCategory.hom_ext ?_
  refine Eq.trans ?_ (Cob3l.degPart_comp (F a b).hom ((mem_homogeneous_iff _ _).1 (hB b c))
    (d + (M.X a).shift - (N.X b).shift))
  exact congrArg (fun n => Cob3l.degPart n ((F a b).hom ≫ (B b c).hom)) (by omega)

/-- Between complexes with differentials of degree `0`, a chain map homogeneous of degree `d`
that is homotopic to one homogeneous of another degree is homotopic to zero: the part of degree
`d` of the homotopy is the homotopy. -/
theorem homotopic_zero_of_homogeneous {K L : Kom (Mat_ (GradedSmoothing k))}
    (hK : KobPH.HasDegreeZeroDifferential K) (hL : KobPH.HasDegreeZeroDifferential L)
    {d e : ℤ} (hde : e ≠ d) {f g : K.obj ⟶ L.obj}
    (hf : ∀ (r : ℤ) (a : (K.obj.X r).ι) (b : (L.obj.X r).ι),
      f.f r a b ∈ GradedSmoothing.homogeneous ((K.obj.X r).X a) ((L.obj.X r).X b) d)
    (hg : ∀ (r : ℤ) (a : (K.obj.X r).ι) (b : (L.obj.X r).ι),
      g.f r a b ∈ GradedSmoothing.homogeneous ((K.obj.X r).X a) ((L.obj.X r).X b) e)
    (h : Homotopy f g) : Nonempty (Homotopy f 0) := by
  refine ⟨{ hom := fun i j => mPart _ _ d (h.hom i j)
            zero := fun i j hij => by rw [h.zero i j hij, map_zero]
            comm := fun r => ?_ }⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hn : (ComplexShape.up ℤ).Rel (s + 1) (s + 1 + 1) := rfl
  have hp : (ComplexShape.up ℤ).Rel s (s + 1) := rfl
  have hc := h.comm (s + 1)
  rw [dNext_eq h.hom hn, prevD_eq h.hom hp] at hc
  rw [dNext_eq _ hn, prevD_eq _ hp, HomologicalComplex.zero_f, add_zero,
    ← mPart_comp_left d _ _ (hK (s + 1)), ← mPart_comp_right d _ _ (hL s)]
  have h1 : mPart _ _ d (f.f (s + 1)) = f.f (s + 1) := by
    ext a b
    exact (gPart_of_mem d d (hf (s + 1) a b)).trans (if_pos rfl)
  have h2 : mPart _ _ d (g.f (s + 1)) = 0 := by
    ext a b
    exact (gPart_of_mem d e (hg (s + 1) a b)).trans (if_neg hde)
  conv_lhs => rw [← h1, hc]
  rw [map_add, map_add, h2, add_zero]

/-- **A can that is not zero has at most one degree.**  A can homogeneous of two different
degrees is the zero can. -/
theorem eq_zero_of_isHomogeneous_of_ne {K L : Kom (Mat_ (GradedSmoothing k))} {d e : ℤ}
    {φ : (KobPH.ofKom k).obj K ⟶ (KobPH.ofKom k).obj L} (hd : KobPH.IsHomogeneous φ d)
    (he : KobPH.IsHomogeneous φ e) (hde : e ≠ d) : φ = (KobPH.ofKom k).map (0 : K ⟶ L) := by
  obtain ⟨⟨hK, hL⟩, f, hf, rfl⟩ := hd
  obtain ⟨-, g, hg, hfg⟩ := he
  rcases (ofKom_map_eq_iff f g).1 hfg.symm with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
  · obtain ⟨h0⟩ := homotopic_zero_of_homogeneous hK hL hde hf hg h
    exact ofKom_map_eq_of_homotopy f 0 h0
  · obtain ⟨h0⟩ := homotopic_zero_of_homogeneous hK hL hde hf
      (fun r a b => neg_mem (hg r a b)) h
    exact ofKom_map_eq_of_homotopy f 0 h0

/-! ### A differential of degree `1` -/

/-- The terms of the two-term complex `X → Y`: `X` in degree `0`, `Y` in degree `1`. -/
noncomputable def twoTermX (X Y : GradedSmoothing k) (r : ℤ) : Mat_ (GradedSmoothing k) :=
  ⟨Fin (if r = 0 ∨ r = 1 then 1 else 0), fun _ => if r = 0 then X else Y⟩

/-- The differentials of the two-term complex of a morphism `g`: `g` from degree `0`, and `0`. -/
noncomputable def twoTermD {X Y : GradedSmoothing k} (g : X ⟶ Y) (r : ℤ) :
    twoTermX X Y r ⟶ twoTermX X Y (r + 1) := fun _ _ =>
  if h : r = 0 then eqToHom (if_pos h) ≫ g ≫ eqToHom (if_neg (by omega)).symm else 0

/-- The two-term complex `X → Y` of a morphism `g`, with `X` in degree `0`. -/
noncomputable def twoTerm {X Y : GradedSmoothing k} (g : X ⟶ Y) :
    Kom (Mat_ (GradedSmoothing k)) :=
  ⟨CochainComplex.of (twoTermX X Y) (twoTermD g) (fun r => by
      have hz : ∀ s : ℤ, s ≠ 0 → twoTermD g s = 0 := fun s hs => by
        funext a b
        exact dif_neg hs
      by_cases h : r = 0
      · rw [hz (r + 1) (by omega), comp_zero]
      · rw [hz r h, zero_comp]),
    0, 1, fun i hi => by
      have : IsEmpty (Fin (if i = 0 ∨ i = 1 then 1 else 0)) := by
        rw [if_neg (by omega)]
        infer_instance
      exact ⟨fun _ => ⟨⟨⟨fun a => isEmptyElim (α := Fin (if i = 0 ∨ i = 1 then 1 else 0)) a⟩,
          fun _ => by ext a; exact isEmptyElim (α := Fin (if i = 0 ∨ i = 1 then 1 else 0)) a⟩⟩,
        fun _ => ⟨⟨⟨fun _ b => isEmptyElim (α := Fin (if i = 0 ∨ i = 1 then 1 else 0)) b⟩,
          fun _ => by ext _ b; exact isEmptyElim (α := Fin (if i = 0 ∨ i = 1 then 1 else 0)) b⟩⟩⟩⟩

/-- The identity of `∅`, from `∅{0}` to `∅{1}`, is a differential of degree `1`, so the identity
can of the complex it makes has no degree at all. -/
theorem not_isHomogeneous_id_twoTerm (d : ℤ) :
    ¬ KobPH.IsHomogeneous (𝟙 ((KobPH.ofKom 0).obj
      (twoTerm (GradedSmoothing.homMk (Cobordism.id (loops 0)) 0 1)))) d := by
  rintro ⟨⟨hK, -⟩, -⟩
  have h := hK 0 ⟨0, by simp⟩ ⟨0, by simp⟩
  have hd : (twoTerm (GradedSmoothing.homMk (Cobordism.id (loops 0)) 0 1)).obj.d 0 (0 + 1) =
      twoTermD (GradedSmoothing.homMk (Cobordism.id (loops 0)) 0 1) 0 :=
    CochainComplex.of_d (twoTermX (GradedSmoothing.mk (loops 0) 0) (GradedSmoothing.mk (loops 0) 1))
      (twoTermD (GradedSmoothing.homMk (Cobordism.id (loops 0)) 0 1)) 0
  have e : (twoTerm (GradedSmoothing.homMk (Cobordism.id (loops 0)) 0 1)).obj.d 0 (0 + 1)
      ⟨0, by simp⟩ ⟨0, by simp⟩ = GradedSmoothing.homMk (Cobordism.id (loops 0)) 0 1 := by
    rw [hd]
    exact (dif_pos rfl).trans ((Category.id_comp _).trans (Category.comp_id _))
  rw [e] at h
  have := (homMk_id_mem_homogeneous_iff 0 1 0).1 h
  omega

end KobProjectiveSanity

end BarNatan
