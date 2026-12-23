import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassicalFibration
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.SingleObj
import Mathlib.RingTheory.IsTensorProduct

/-!
# Tests of prestacks in groupoids on algebras

The conditions of a category cofibred in groupoids, also as a left fibration of nerves; the functor
of points of an affine scheme, the groupoid fibres, the prestack of modules with base change, a
category over algebras that is no prestack in groupoids, the points of a fibre product of sets and
of a product, and the fibre product of a prestack with itself over itself.
-/

namespace DerivedGeometry.ClassicalStackSanity

universe u

open CategoryTheory Opposite TensorProduct

variable {k : Type u} [CommRing k]

/-- The prestacks in groupoids are the categories over algebras with two properties: a map out of
the algebra of a point lifts to a morphism out of the point, and composition with `φ : a ⟶ b`
identifies the morphisms `b ⟶ c` with the morphisms `a ⟶ c` together with a factorisation of their
map of algebras through that of `φ`. -/
theorem exists_toBasedCategory_iff (B : BasedCategory.{u, u + 1} (CommAlgCat.{u} k)) :
    (∃ X : ClassicalPrestack k, X.toBasedCategory = B) ↔
      (∀ (a : B.obj) (S : CommAlgCat.{u} k) (f : B.p.obj a ⟶ S),
        ∃ (b : B.obj) (φ : a ⟶ b), B.p.IsHomLift f φ) ∧
      ∀ {a b : B.obj} (φ : a ⟶ b) (c : B.obj), Function.Bijective fun χ : b ⟶ c =>
        (⟨(φ ≫ χ, B.p.map χ), B.p.map_comp φ χ⟩ :
          {m : (a ⟶ c) × (B.p.obj b ⟶ B.p.obj c) // B.p.map m.1 = B.p.map φ ≫ m.2}) := by
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨fun a S f => X.exists_lift a f, fun {a b} φ c => ⟨fun χ χ' h => ?_, fun m => ?_⟩⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
      exact (X.existsUnique_factor φ (φ ≫ χ) (X.p.map χ) (X.p.map_comp φ χ).symm).unique
        ⟨rfl, rfl⟩ ⟨h₂.symm, h₁.symm⟩
    · obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := X.existsUnique_factor φ m.1.1 m.1.2 m.2.symm
      exact ⟨χ, Subtype.ext (Prod.ext h₂ h₁)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨B, fun a _ f => h₁ a _ f, fun {a b} φ =>
      ClassicalPrestack.isStronglyCocartesian_of_unique B.p φ fun {c} g φ' h => ?_⟩, rfl⟩
    obtain ⟨χ, hχ⟩ := (h₂ φ c).2 ⟨(φ', g), h⟩
    obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 (congrArg Subtype.val hχ)
    exact ⟨χ, ⟨h₄, h₃⟩, fun χ' h' => (h₂ φ c).1
      (Subtype.ext (Prod.ext (h'.2.trans h₃.symm) (h'.1.trans h₄.symm)))⟩

/-- A category over algebras is a prestack in groupoids exactly when the map of nerves is a left
fibration. -/
theorem exists_toBasedCategory_iff_leftFibrations {C : Type (u + 1)} [Category.{u} C]
    (p : C ⥤ CommAlgCat.{u} k) :
    (∃ X : ClassicalPrestack k, X.toBasedCategory = BasedCategory.ofFunctor p) ↔
      SSet.leftFibrations (nerveMap p) :=
  SatakeTheory.DerivedFoundations.exists_classicalPrestack_iff_leftFibrations p

/-- A morphism of points over an identity map is an isomorphism: the fibres are groupoids. -/
theorem isIso_of_isHomLift_id (X : ClassicalPrestack k) {R : CommAlgCat.{u} k} {a b : X.obj}
    (φ : a ⟶ b) [X.p.IsHomLift (𝟙 R) φ] : IsIso φ := by
  have := X.isStronglyCocartesian_of_isHomLift (𝟙 R) φ
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (𝟙 R) φ

/-- Points push forward in only one way, up to a unique isomorphism over the identity. -/
theorem pushforward_unique (X : ClassicalPrestack k) {a b b' : X.obj} {R S : CommAlgCat.{u} k}
    (f : R ⟶ S) (φ : a ⟶ b) (φ' : a ⟶ b') [X.p.IsHomLift f φ] [X.p.IsHomLift f φ'] :
    ∃! χ : b ⟶ b', X.p.IsHomLift (𝟙 S) χ ∧ φ ≫ χ = φ' := by
  have := X.isStronglyCocartesian_of_isHomLift f φ
  exact Functor.IsCocartesian.universal_property (p := X.p) (f := f) (φ := φ) φ'

/-- The functor of points of `Spec B` as a prestack in groupoids. -/
abbrev spec (B : CommAlgCat.{u} k) : ClassicalPrestack k :=
  ClassicalPrestack.ofFunctor (coyoneda.obj (op B))

/-- An `R`-point of `Spec B` is an algebra map `B ⟶ R`. -/
def specPointsEquiv (B R : CommAlgCat.{u} k) :
    {a : (spec B).obj // (spec B).p.obj a = R} ≃ (B ⟶ R) where
  toFun a := a.1.2 ≫ eqToHom a.2
  invFun f := ⟨⟨R, f⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨S, f⟩, h⟩
    obtain rfl : S = R := h
    exact Subtype.ext (congrArg (Sigma.mk S) (Category.comp_id f))
  right_inv f := Category.comp_id f

/-- Two morphisms of points of `Spec B` over the same map of algebras agree: the fibres are
sets. -/
theorem spec_hom_ext (B : CommAlgCat.{u} k) {a b : (spec B).obj} (φ ψ : a ⟶ b)
    (h : (spec B).p.map φ = (spec B).p.map ψ) : φ = ψ :=
  CategoryOfElements.ext _ _ _ h

/-- The prestack of points of the one-point functor has exactly one point over each algebra. -/
theorem const_point_unique (a b : (ClassicalPrestack.ofFunctor
    ((Functor.const (CommAlgCat.{u} k)).obj PUnit.{u + 1})).obj)
    (h : (ClassicalPrestack.ofFunctor ((Functor.const (CommAlgCat.{u} k)).obj PUnit)).p.obj a =
      (ClassicalPrestack.ofFunctor ((Functor.const (CommAlgCat.{u} k)).obj PUnit)).p.obj b) :
    a = b := by
  obtain ⟨R, x⟩ := a
  obtain ⟨S, y⟩ := b
  obtain rfl : R = S := h
  rfl

/-- A single algebra with its endomorphisms, without the pullbacks to other algebras, is not a
prestack in groupoids: its point does not push forward along a map to another algebra. -/
theorem not_single_point (R S : CommAlgCat.{u} k) (f : R ⟶ S) (h : R ≠ S) :
    ¬ ∃ X : ClassicalPrestack k, X.toBasedCategory =
      BasedCategory.ofFunctor (ObjectProperty.ι fun A : CommAlgCat.{u} k => A = R) := by
  rintro ⟨⟨B, hlift, hcocart⟩, rfl : B = _⟩
  obtain ⟨b, φ, hφ⟩ := hlift ⟨R, rfl⟩ f
  exact h (b.property.symm.trans (@IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ f φ hφ))

/-- In the functor of points of an affine scheme a morphism over an identity joins equal
points. -/
theorem spec_eq_of_hom {C R : CommAlgCat.{u} k} {x y : (spec C).obj} (e : x ⟶ y)
    [(spec C).p.IsHomLift (𝟙 R) e] : x = y := by
  obtain ⟨R', f⟩ := x
  obtain ⟨S', g⟩ := y
  obtain rfl : R' = R := IsHomLift.domain_eq (spec C).p (𝟙 R) e
  obtain rfl : S' = R' := IsHomLift.codomain_eq (spec C).p (𝟙 R') e
  have h : e.val = 𝟙 S' := (IsHomLift.fac' (spec C).p (𝟙 S') e).trans (by simp; rfl)
  have he := e.2
  rw [h] at he
  exact congrArg (Sigma.mk S') ((Category.comp_id f).symm.trans he)

/-- The points over `R` of the fibre product `Spec A ×_{Spec C} Spec B` are the pairs of points
over `R` with the same image in `Spec C`. -/
theorem fiberProduct_point_iff {A B C : CommAlgCat.{u} k}
    (F : (spec A).toBasedCategory ⥤ᵇ (spec C).toBasedCategory)
    (G : (spec B).toBasedCategory ⥤ᵇ (spec C).toBasedCategory) (a : (spec A).obj)
    (b : (spec B).obj) :
    (∃ P : ClassicalPrestack.FiberProductPoint F G, P.fst = a ∧ P.snd = b) ↔
      F.obj a = G.obj b := by
  constructor
  · rintro ⟨P, rfl, rfl⟩
    have := P.isHomLift
    exact spec_eq_of_hom (R := (spec A).p.obj P.fst) P.iso.hom
  · intro h
    refine ⟨⟨a, b, eqToIso h, ?_⟩, rfl, rfl⟩
    exact IsHomLift.eqToHom_domain_lift_id h (F.w_obj a)

/-- The algebra of a vertex of the simplicial set of points is the algebra of the point. -/
theorem pointsProjection_vertex (X : ClassicalPrestack k) (a : X.obj) :
    X.pointsProjection.app (op (SimplexCategory.mk 0)) (ComposableArrows.mk₀ a) =
      ComposableArrows.mk₀ (X.p.obj a) :=
  ComposableArrows.ext₀ rfl

/-- The one-point prestack: one point over each algebra. -/
def point (k : Type u) [CommRing k] : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (𝟭 (CommAlgCat.{u} k))
  exists_lift a S f := ⟨S, f, IsHomLift.map (𝟭 (CommAlgCat.{u} k)) f⟩
  isStronglyCocartesian {a b} φ :=
    ClassicalPrestack.isStronglyCocartesian_of_unique _ φ fun {c} g φ' h =>
      ⟨g, ⟨rfl, h.symm⟩, fun χ hχ => hχ.1⟩

/-- The points of a product over an algebra are the pairs of points over it. -/
theorem bijective_prod_points (X Y : ClassicalPrestack k) (R : CommAlgCat.{u} k) :
    Function.Bijective fun P : {P : (X.prod Y).obj // (X.prod Y).p.obj P = R} =>
      ((⟨P.1.fst, P.2⟩, ⟨P.1.snd, P.1.base_eq.trans P.2⟩) :
        {a : X.obj // X.p.obj a = R} × {b : Y.obj // Y.p.obj b = R}) := by
  refine ⟨fun P Q h => Subtype.ext (SatakeTheory.DerivedFoundations.prod_point_ext
    (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h)), ?_⟩
  rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
  exact ⟨⟨⟨a, b, eqToIso hb.symm, IsHomLift.eqToHom_domain_lift_id
    (p := (ClassicalPrestack.base k).p) hb.symm rfl⟩, rfl⟩, rfl⟩

/-- The product of two functors of sets has `F(R) × F'(R)` as its set of points over `R`. -/
theorem nonempty_prod_ofFunctor_equiv (F F' : CommAlgCat.{u} k ⥤ Type u) (R : CommAlgCat.{u} k) :
    Nonempty ({P : ((ClassicalPrestack.ofFunctor F).prod (ClassicalPrestack.ofFunctor F')).obj //
      ((ClassicalPrestack.ofFunctor F).prod (ClassicalPrestack.ofFunctor F')).p.obj P = R} ≃
        F.obj R × F'.obj R) := by
  have e (F : CommAlgCat.{u} k ⥤ Type u) : {a : (ClassicalPrestack.ofFunctor F).obj //
      (ClassicalPrestack.ofFunctor F).p.obj a = R} ≃ F.obj R :=
    { toFun := fun a => F.map (eqToHom a.2) a.1.2
      invFun := fun x => ⟨⟨R, x⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨S, x⟩, h⟩
        obtain rfl : S = R := h
        exact Subtype.ext (congrArg (Sigma.mk S) (F.map_id_apply S x))
      right_inv := F.map_id_apply R }
  exact ⟨(Equiv.ofBijective _ (bijective_prod_points _ _ R)).trans ((e F).prodCongr (e F'))⟩

/-- A morphism to a product is the same as its two components. -/
theorem existsUnique_toProd {W X Y : ClassicalPrestack k}
    (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory) (G : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    ∃! H : W.toBasedCategory ⥤ᵇ (X.prod Y).toBasedCategory,
      H.comp (ClassicalPrestack.fiberProductFst X.toFinal Y.toFinal) = F ∧
        H.comp (ClassicalPrestack.fiberProductSnd X.toFinal Y.toFinal) = G :=
  SatakeTheory.DerivedFoundations.existsUnique_prodLift F G

section Modules

/-- An additive map over a map of algebras `f : R ⟶ S` is the universal one from an `R`-module to
an `S`-module. -/
def IsUniversalOver {R S : CommAlgCat.{u} k} (f : R ⟶ S) {M N : Type u} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module S N] (m : M →+ N) : Prop :=
  ∀ (P : Type u) [AddCommGroup P] [Module S P] (h : M →+ P),
    (∀ (r : R) x, h (r • x) = f.hom r • h x) → ∃! h' : N →ₗ[S] P, ∀ x, h' (m x) = h x

section

variable {R S T : CommAlgCat.{u} k} {f : R ⟶ S} {g : S ⟶ T} {M N K : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup K] [Module T K] {m : M →+ N} {n : N →+ K}

theorem IsUniversalOver.comp_iff (hm : ∀ (r : R) x, m (r • x) = f.hom r • m x)
    (hn : ∀ (s : S) y, n (s • y) = g.hom s • n y) (H : IsUniversalOver f m) :
    IsUniversalOver (f ≫ g) (n.comp m) ↔ IsUniversalOver g n := by
  have key (P : Type u) [AddCommGroup P] [Module T P] (h : N →+ P)
      (hh : ∀ (s : S) y, h (s • y) = g.hom s • h y) (l : K →ₗ[T] P) :
      (∀ x, l (n (m x)) = h (m x)) ↔ ∀ y, l (n y) = h y := by
    refine ⟨fun hl y => ?_, fun hl x => hl _⟩
    let _ : Module S P := Module.compHom P g.hom.toRingHom
    exact DFunLike.congr_fun ((H P (h.comp m) fun r x => by
        change h (m (r • x)) = g.hom (f.hom r) • h (m x)
        rw [hm, hh]).unique (y₁ := { l.toAddMonoidHom.comp n with
          map_smul' := fun s y => by
            change l (n (s • y)) = g.hom s • l (n y)
            rw [hn, l.map_smul] }) (y₂ := { h with map_smul' := hh }) hl fun _ => rfl) y
  refine ⟨fun H' P _ _ h hh => ?_, fun H' P _ _ h hh => ?_⟩
  · refine (existsUnique_congr fun l => (key P h hh l).symm).2 (H' P (h.comp m) fun r x => ?_)
    change h (m (r • x)) = g.hom (f.hom r) • h (m x)
    rw [hm, hh]
  · let _ : Module S P := Module.compHom P g.hom.toRingHom
    obtain ⟨l, hl, -⟩ := H P h hh
    refine (existsUnique_congr fun l' => ?_).2 (H' P l.toAddMonoidHom l.map_smul)
    rw [← key P l.toAddMonoidHom l.map_smul l']
    exact forall_congr' fun x => by rw [← hl x]; rfl

end

variable (k) in
/-- A module over some algebra. -/
structure ModulePoint : Type (u + 1) where
  /-- The algebra. -/
  base : CommAlgCat.{u} k
  /-- The module. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module base carrier]

namespace ModulePoint

attribute [local instance] ModulePoint.addCommGroup ModulePoint.module

/-- A morphism of modules over a map of algebras `R ⟶ S`: the universal semilinear map from an
`R`-module to an `S`-module. -/
@[ext]
structure Hom (M N : ModulePoint k) where
  /-- The map of algebras. -/
  base : M.base ⟶ N.base
  /-- The map of modules. -/
  map : M.carrier →+ N.carrier
  /-- It is semilinear. -/
  map_smul (r : M.base) (x : M.carrier) : map (r • x) = base.hom r • map x
  /-- It is universal. -/
  universal : IsUniversalOver base map

instance : Category.{u} (ModulePoint k) where
  Hom := Hom
  id M := ⟨𝟙 M.base, .id _, fun _ _ => rfl, fun _ _ _ h hh =>
    ⟨{ h with map_smul' := hh }, fun _ => rfl, fun _ h' => LinearMap.ext h'⟩⟩
  comp f g := ⟨f.base ≫ g.base, g.map.comp f.map, fun r x =>
    (congrArg g.map (f.map_smul r x)).trans (g.map_smul _ _),
    (f.universal.comp_iff f.map_smul g.map_smul).2 g.universal⟩

/-- Maps out of the source of a universal map factor through it. -/
theorem existsUnique_factor {a b c : ModulePoint k} (f : a ⟶ b) (g : b.base ⟶ c.base)
    (p : a ⟶ c) (h : p.base = f.base ≫ g) : ∃! χ : b ⟶ c, χ.base = g ∧ f ≫ χ = p := by
  obtain ⟨q, n, hn, H⟩ := p
  obtain rfl : q = f.base ≫ g := h
  let _ : Module b.base c.carrier := Module.compHom c.carrier g.hom.toRingHom
  obtain ⟨l, hl, hu⟩ := f.universal c.carrier n hn
  obtain rfl : l.toAddMonoidHom.comp f.map = n := AddMonoidHom.ext hl
  refine ⟨⟨g, l.toAddMonoidHom, l.map_smul, (f.universal.comp_iff f.map_smul l.map_smul).1 H⟩,
    ⟨rfl, rfl⟩, ?_⟩
  rintro χ ⟨rfl, hχ⟩
  exact Hom.ext rfl (AddMonoidHom.ext fun y => DFunLike.congr_fun
    (hu { χ.map with map_smul' := χ.map_smul } fun x =>
      DFunLike.congr_fun (congrArg Hom.map hχ) x) y)

variable {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S] (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- The map to the tensor product is universal. -/
theorem isUniversalOver_mk : IsUniversalOver (R := .of k R) (S := .of k S)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S))
    (TensorProduct.mk R S M 1).toAddMonoidHom := fun P _ _ h hh => by
  let _ : Module S P := ‹Module (CommAlgCat.of k S) P›
  let _ : Module R P := Module.compHom P (algebraMap R S)
  have : IsScalarTower R S P := ⟨fun r s p => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let b : IsBaseChange S (TensorProduct.mk R S M 1) := TensorProduct.isBaseChange R M S
  let h' : M →ₗ[R] P := { h with map_smul' := hh }
  exact ⟨b.lift h', b.lift_eq h', fun l hl => b.algHom_ext _ _ fun x =>
    (hl x).trans (b.lift_eq h' x).symm⟩

variable (k) in
/-- The algebra under a module. -/
def forget : ModulePoint k ⥤ CommAlgCat.{u} k where
  obj := base
  map := Hom.base

/-- Modules push forward by base change. -/
theorem exists_lift (M : ModulePoint k) {S : CommAlgCat.{u} k} (f : M.base ⟶ S) :
    ∃ (N : ModulePoint k) (φ : M ⟶ N), (forget k).IsHomLift f φ := by
  let _ : Algebra M.base S := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k M.base S := .of_algebraMap_eq fun r => (f.hom.commutes r).symm
  let φ : M ⟶ (⟨S, S ⊗[M.base] M.carrier⟩ : ModulePoint k) :=
    ⟨f, (TensorProduct.mk M.base S M.carrier 1).toAddMonoidHom, fun r x =>
      ((TensorProduct.mk M.base S M.carrier 1).map_smul r x).trans (algebraMap_smul S r _).symm,
      isUniversalOver_mk M.carrier⟩
  exact ⟨_, φ, IsHomLift.map (forget k) φ⟩

end ModulePoint

variable (k) in
/-- The modules over all algebras form a prestack in groupoids: its points over `R` are the
`R`-modules, and they push forward by base change. -/
def modules : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (ModulePoint.forget k)
  exists_lift M _ f := M.exists_lift f
  isStronglyCocartesian φ := ClassicalPrestack.isStronglyCocartesian_of_unique _ φ fun g p h =>
    ModulePoint.existsUnique_factor φ g p h

/-- For an `R`-algebra `S`, an `S`-module is a push-forward of an `R`-module `M` exactly when it is
isomorphic to `S ⊗ M`; so two modules over `R` are isomorphic points exactly when they are
isomorphic. -/
theorem exists_modules_hom_iff {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S] (M N : Type u) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] :
    (∃ φ : (⟨.of k R, M⟩ : ModulePoint k) ⟶ ⟨.of k S, N⟩,
        (modules k).p.map φ = CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S)) ↔
      Nonempty (S ⊗[R] M ≃ₗ[S] N) := by
  have hm := ModulePoint.isUniversalOver_mk (k := k) (R := R) (S := S) M
  let m : M →+ S ⊗[R] M := (TensorProduct.mk R S M 1).toAddMonoidHom
  have hs (r : R) (x : M) : m (r • x) = algebraMap R S r • m x :=
    ((TensorProduct.mk R S M 1).map_smul r x).trans (algebraMap_smul S r _).symm
  constructor
  · rintro ⟨⟨f, n, hn, H⟩, rfl : f = _⟩
    obtain ⟨l, hl, -⟩ := hm N n hn
    obtain ⟨l', hl', -⟩ := H (S ⊗[R] M) m hs
    exact ⟨.ofLinearMap l l'
      ((H N n hn).unique (fun x => (congrArg l (hl' x)).trans (hl x)) fun _ => rfl)
      ((hm _ m hs).unique (fun x => (congrArg l' (hl x)).trans (hl' x)) fun _ => rfl)⟩
  · rintro ⟨e⟩
    refine ⟨⟨_, e.toLinearMap.toAddMonoidHom.comp m, fun r x =>
      (congrArg e (hs r x)).trans (e.map_smul _ _), fun P _ _ h hh => ?_⟩, rfl⟩
    obtain ⟨l, hl, hu⟩ := hm P h hh
    refine ⟨l.comp e.symm.toLinearMap, fun x => (congrArg l (e.symm_apply_apply _)).trans (hl x),
      fun l' hl' => LinearMap.ext fun y => ?_⟩
    exact (congrArg l' (e.apply_symm_apply y)).symm.trans
      (DFunLike.congr_fun (hu (l'.comp e.toLinearMap) hl') _)

end Modules

variable (k) (Γ : Type u) [Group Γ]

/-- The classifying prestack of a constant group: one point over each algebra, with that group of
automorphisms. -/
def classifying : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor
    (CategoryTheory.Prod.fst (CommAlgCat.{u} k) (SingleObj Γ))
  exists_lift a S f :=
    ⟨(S, a.2), (f, 𝟙 a.2), IsHomLift.map (CategoryTheory.Prod.fst (CommAlgCat.{u} k) (SingleObj Γ))
      ((f, 𝟙 a.2) : a ⟶ (S, a.2))⟩
  isStronglyCocartesian {a b} φ :=
    ClassicalPrestack.isStronglyCocartesian_of_unique _ φ fun {c} g φ' h =>
      ⟨(g, inv φ.2 ≫ φ'.2), ⟨rfl, Prod.ext h.symm (IsIso.hom_inv_id_assoc φ.2 φ'.2)⟩,
        fun χ hχ => Prod.ext hχ.1 ((IsIso.eq_inv_comp φ.2).2 (congrArg Prod.snd hχ.2))⟩

/-- The map from the point to the classifying prestack. -/
def basePoint : (point k).toBasedCategory ⥤ᵇ (classifying k Γ).toBasedCategory where
  toFunctor := Functor.prod' (𝟭 _) ((Functor.const _).obj (SingleObj.star Γ))
  w := rfl

/-- The loop prestack `pt ×_{BΓ} pt` has a point over each algebra for each group element. -/
theorem loop_point_exists (R : CommAlgCat.{u} k) (g : Γ) :
    ∃ P : (ClassicalPrestack.fiberProduct (basePoint k Γ) (basePoint k Γ)).obj,
      (ClassicalPrestack.fiberProduct (basePoint k Γ) (basePoint k Γ)).p.obj P = R ∧
        P.iso.hom.2 = g := by
  refine ⟨⟨R, R, ⟨(𝟙 R, g), (𝟙 R, (g⁻¹ : Γ)), Prod.ext (Category.id_comp _) (inv_mul_cancel g),
    Prod.ext (Category.id_comp _) (mul_inv_cancel g)⟩, ?_⟩, rfl, rfl⟩
  exact IsHomLift.map (CategoryTheory.Prod.fst (CommAlgCat.{u} k) (SingleObj Γ))
    ((𝟙 R, g) : (R, SingleObj.star Γ) ⟶ (R, SingleObj.star Γ))

/-- Morphisms in the loop prestack keep the group element, so it is discrete with fibre `Γ`. -/
theorem loop_hom_keeps_element
    {P Q : ClassicalPrestack.FiberProductPoint (basePoint k Γ) (basePoint k Γ)}
    (m : ClassicalPrestack.FiberProductPoint.Hom P Q) : P.iso.hom.2 = Q.iso.hom.2 := by
  have h := congrArg Prod.snd m.w
  exact (one_mul (M := Γ) _).symm.trans (h.symm.trans (mul_one (M := Γ) _))

/-- A morphism of the loop prestack lies over the same map of algebras through both
components. -/
theorem loop_hom_base
    {P Q : ClassicalPrestack.FiberProductPoint (basePoint k Γ) (basePoint k Γ)}
    (m : ClassicalPrestack.FiberProductPoint.Hom P Q) :
    P.iso.hom.1 ≫ m.snd = m.fst ≫ Q.iso.hom.1 :=
  (congrArg Prod.fst m.w).symm

/-- The two components of a point of a product lie over one algebra. -/
theorem prod_base_eq {X Y : ClassicalPrestack k} (P : (X.prod Y).obj) :
    Y.p.obj P.snd = X.p.obj P.fst :=
  P.base_eq

/-- The product of two discrete prestacks has a point for each pair of points over one algebra. -/
theorem prod_ofFunctor_point (F F' : CommAlgCat.{u} k ⥤ Type u) (R : CommAlgCat.{u} k)
    (x : F.obj R) (y : F'.obj R) :
    ∃ P : ((ClassicalPrestack.ofFunctor F).prod (ClassicalPrestack.ofFunctor F')).obj,
      P.fst = ⟨R, x⟩ ∧ P.snd = ⟨R, y⟩ :=
  ⟨⟨⟨R, x⟩, ⟨R, y⟩, Iso.refl _, IsHomLift.map (𝟭 (CommAlgCat.{u} k)) (𝟙 R)⟩, rfl, rfl⟩

/-- The map to a product has the given components. -/
theorem prodLift_fst {W X Y : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    (ClassicalPrestack.prodLift F G).toFunctor ⋙
        (ClassicalPrestack.fiberProductFst X.toFinal Y.toFinal).toFunctor = F.toFunctor ∧
      (ClassicalPrestack.prodLift F G).toFunctor ⋙
        (ClassicalPrestack.fiberProductSnd X.toFinal Y.toFinal).toFunctor = G.toFunctor :=
  ⟨rfl, rfl⟩

/-- A map of discrete prestacks applies the transformation to each point. -/
theorem ofFunctorMap_obj {F F' : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ F') (R : CommAlgCat.{u} k)
    (x : F.obj R) : (ClassicalPrestack.ofFunctorMap α).obj ⟨R, x⟩ = ⟨R, α.app R x⟩ :=
  rfl

/-- A prestack in groupoids may have stabilisers: a group with a non-trivial element gives a
point with an automorphism other than the identity over the identity of its algebra. -/
theorem exists_stabiliser (k : Type u) [CommRing k] (Γ : Type u) [Group Γ] (g : Γ) (hg : g ≠ 1)
    (R : CommAlgCat.{u} k) :
    ∃ (X : ClassicalPrestack k) (a : X.obj) (φ : a ⟶ a),
      X.p.obj a = R ∧ X.p.map φ = 𝟙 (X.p.obj a) ∧ φ ≠ 𝟙 a := by
  refine ⟨classifying k Γ, (R, SingleObj.star Γ), (𝟙 R, g), rfl, rfl, fun h => hg ?_⟩
  exact congrArg Prod.snd h

/-- All algebras with their isomorphisms alone do not form a prestack in groupoids: there is no
push-forward along a map that is not invertible. -/
theorem not_isomorphisms_only (k : Type u) [CommRing k] (R S : CommAlgCat.{u} k) (f : R ⟶ S)
    (hf : ¬ IsIso f) :
    ¬ ∃ X : ClassicalPrestack k,
      X.toBasedCategory = BasedCategory.ofFunctor (Core.inclusion (CommAlgCat.{u} k)) := by
  rintro ⟨⟨B, hlift, hcocart⟩, rfl : B = _⟩
  obtain ⟨b, φ, hφ⟩ := hlift ⟨R⟩ f
  refine hf ?_
  have hi : IsIso ((BasedCategory.ofFunctor (Core.inclusion (CommAlgCat.{u} k))).p.map φ) :=
    φ.iso.isIso_hom
  rw [@IsHomLift.fac _ _ _ _ _ _ _ _ _ f φ hφ]
  infer_instance

/-- Every point of a prestack gives a point of its fibre product with itself over itself. -/
theorem diagonal_point_exists (k : Type u) [CommRing k] (X : ClassicalPrestack k) (a : X.obj) :
    ∃ P : ClassicalPrestack.FiberProductPoint (BasedFunctor.id X.toBasedCategory)
      (BasedFunctor.id X.toBasedCategory), P.fst = a :=
  ⟨⟨a, a, Iso.refl _, IsHomLift.id rfl⟩, rfl⟩

/-- The first projection of the fibre product of a prestack with itself over itself is faithful,
since the isomorphisms determine the second component of a morphism from the first. -/
theorem diagonal_hom_snd_unique (k : Type u) [CommRing k] (X : ClassicalPrestack k)
    {P Q : ClassicalPrestack.FiberProductPoint (BasedFunctor.id X.toBasedCategory)
      (BasedFunctor.id X.toBasedCategory)}
    (m n : ClassicalPrestack.FiberProductPoint.Hom P Q) (h : m.fst = n.fst) : m.snd = n.snd :=
  (cancel_epi P.iso.hom).1 <|
    m.w.symm.trans ((congrArg (fun φ => φ ≫ Q.iso.hom) h).trans n.w)

end DerivedGeometry.ClassicalStackSanity
