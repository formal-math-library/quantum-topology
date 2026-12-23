import Canon.AlgebraicTopology.Chromatic.Landweber
import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack
import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum.Boundary
import Canon.FurtherTheory.StolzTeichner.UnderlyingSpectrum
import Canon.Topology.CWComplex.HomotopyType
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Topology.Homotopy.Basic

noncomputable section

universe u

open CategoryTheory Opposite TopPair TensorProduct AlgebraicGeometry AlgebraicGeometry.EllipticCurve

set_option quotPrecheck false in
/-- The map `X → ∗`. -/
local notation "c[" X "]" => TopCat.ofHom (ContinuousMap.const X (PUnit.unit : PUnit.{_ + 1}))

namespace CohomologyTheory

/-- A map of cohomology theories: natural maps `τⁿ : Eⁿ → Fⁿ` commuting with `δ`. It is an
additive stable operation of degree `0` (`StableOperation E F 0`,
ht-def-stable-cohomology-operation-2); see `CohomologyTheory.Hom.exists_stableOperation`.
See more: Lurie, A survey of elliptic cohomology, §1.3, unnumbered.
Catalogue: ht-con-the-presheaf-o-of-elliptic-cohomology-theories-on-m-1-1. -/
@[ext]
structure Hom (E F : CohomologyTheory.{u}) where
  τ (n : ℤ) : E.A n ⟶ F.A n
  comm_δ (n : ℤ) :
    E.δ n ≫ τ (n + 1) = Functor.whiskerLeft (proj₂.op ⋙ incl.op) (τ n) ≫ F.δ n

attribute [reassoc] Hom.comm_δ

/-- The category of cohomology theories.
See more: Lurie, A survey of elliptic cohomology, §1.3, unnumbered.
Catalogue: ht-con-the-presheaf-o-of-elliptic-cohomology-theories-on-m-1-1. -/
instance : Category CohomologyTheory.{u} where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, fun _ => by
    simp only [Category.comp_id, Functor.whiskerLeft_id', Category.id_comp]⟩
  comp f g := ⟨fun n => f.τ n ≫ g.τ n, fun n => by
    rw [f.comm_δ_assoc, Functor.whiskerLeft_comp, Category.assoc, g.comm_δ]⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- `τⁿ : Eⁿ(X) → Fⁿ(X)` on a space `X`.
See more: Lurie, A survey of elliptic cohomology, §1.3, unnumbered.
Catalogue: ht-con-the-presheaf-o-of-elliptic-cohomology-theories-on-m-1-1. -/
def Hom.app {E F : CohomologyTheory.{u}} (f : E ⟶ F) (n : ℤ) (X : TopCat.{u}) :
    (incl.op ⋙ E.A n).obj (op X) →+ (incl.op ⋙ F.A n).obj (op X) :=
  ((Hom.τ f n).app (op (incl.obj X))).hom

end CohomologyTheory

namespace MultiplicativeCohomologyTheory

/-- A map of multiplicative theories: a map of theories preserving `1` and products.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose.
Catalogue: ht-con-presheaf-of-homotopy-commutative-ring-spectra-on-the-tale-si. -/
@[ext]
structure Hom (A B : MultiplicativeCohomologyTheory.{u}) where
  toHom : A.toCohomologyTheory ⟶ B.toCohomologyTheory
  map_one (X : TopCat.{u}) : toHom.app 0 X (A.one X) = B.one X
  map_mul (X : TopCat.{u}) {n m k : ℤ} (h : n + m = k) (x y) :
    toHom.app k X (A.mul X h x y) = B.mul X h (toHom.app n X x) (toHom.app m X y)

/-- The category `CAlg(hSp)`, through multiplicative theories.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose.
Catalogue: ht-con-presheaf-of-homotopy-commutative-ring-spectra-on-the-tale-si. -/
instance : Category MultiplicativeCohomologyTheory.{u} where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  comp f g := ⟨f.toHom ≫ g.toHom, fun X => (congrArg (g.toHom.app 0 X) (f.map_one X)).trans
    (g.map_one X), fun X _ _ _ h x y =>
      (congrArg (g.toHom.app _ X) (f.map_mul X h x y)).trans (g.map_mul X h _ _)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The ring map `A⁰(∗) → B⁰(∗)` of a map of multiplicative theories.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose.
Catalogue: ht-con-presheaf-of-homotopy-commutative-ring-spectra-on-the-tale-si. -/
def Hom.coeff {A B : MultiplicativeCohomologyTheory.{u}} (f : A ⟶ B) :
    A.H 0 (TopCat.of PUnit) →+* B.H 0 (TopCat.of PUnit) where
  toFun := (Hom.toHom f).app 0 _
  map_one' := Hom.map_one f _
  map_mul' := Hom.map_mul f _ (add_zero 0)
  map_zero' := map_zero _
  map_add' := map_add _

end MultiplicativeCohomologyTheory

namespace AlgebraicGeometry.EllipticCurve

variable (P : TopCat.{u}) (μ : TopCat.of (P × P) ⟶ P)

set_option quotPrecheck false in
/-- `ι_K : K → Y` for a subset `K` of a space `Y`. -/
local notation "ι[" K "]" => TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(K, _))

attribute [local instance] MultiplicativeCohomologyTheory.coeffModule in
/-- `A_E`, `(R, E) ∈ U`: an even weakly periodic theory `A`, `R ≅ A⁰(∗)`,
`Ê ≅ Spf A⁰(ℂP^∞)`.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276).
See more: Lurie, A survey of elliptic cohomology, §1.3, unnumbered.
Catalogue: ht-con-landweber-exact-functor-theorem-topological-elliptic-case. -/
structure EllipticSpectrum (X : EtaleSite.{u}) where
  A : MultiplicativeCohomologyTheory.{u}
  isEven : A.IsEven
  weaklyPeriodic (n : ℤ) : ∃ e : A.H 2 (TopCat.of PUnit) ⊗[A.H 0 (TopCat.of PUnit)]
      A.H n (TopCat.of PUnit) ≃ₗ[A.H 0 (TopCat.of PUnit)] A.H (2 + n) (TopCat.of PUnit),
    ∀ x y, e (x ⊗ₜ y) = A.mul _ rfl x y
  coeffIso : A.H 0 (TopCat.of PUnit) ≃+* X.obj.R
  /-- `Ê(S) ≅ Spf A⁰(P)(S)`: continuous `R`-algebra maps `A⁰(P) → S`. -/
  formalIso (S : CommRingCat.{u}) (g : X.obj.R ⟶ S) :
    X.obj.E.formalGroup.obj (op (Over.mk (Spec.map g))) ≃
      {φ : A.H 0 P →+* S // φ.comp (A.pullback c[P]) = g.hom.comp coeffIso.toRingHom ∧
        ∃ K : Set P, IsCompact K ∧ ∀ a, A.pullback ι[K] a = 0 → φ a = 0}
  formalIso_natural (S S' : CommRingCat.{u}) (g : X.obj.R ⟶ S) (h : S ⟶ S') (x) :
    (formalIso S' (g ≫ h) ((X.obj.E.formalGroup.map
      (Over.homMk (Spec.map h) (Spec.map_comp g h).symm).op).hom x)).1 =
      h.hom.comp (formalIso S g x).1
  /-- The iso is multiplicative: `x y ↦ ψ ∘ μ^*`, `ψ` continuous with `ψ ∘ prᵢ^*`
  given. -/
  formalIso_mul (S : CommRingCat.{u}) (g : X.obj.R ⟶ S) (x y)
    (ψ : A.H 0 (TopCat.of (P × P)) →+* S) :
    ψ.comp (A.pullback (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)) = (formalIso S g x).1 →
    ψ.comp (A.pullback (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩)) = (formalIso S g y).1 →
    (∃ K : Set (P × P), IsCompact K ∧ ∀ a, A.pullback ι[K] a = 0 → ψ a = 0) →
    (formalIso S g (x * y)).1 = ψ.comp (A.pullback μ)

/-- `O^h_{M_Ell} : U^op → CAlg(hSp)`, `(R, E) ↦ A_E`, refining `O_{M_Ell} = π₀ O^h`.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276).
Catalogue: ht-con-presheaf-of-homotopy-commutative-ring-spectra-on-the-tale-si. -/
structure HomotopyPresheaf where
  obj : EtaleSite.{u}ᵒᵖ ⥤ MultiplicativeCohomologyTheory.{u}
  spectrum (X : EtaleSite.{u}) : EllipticSpectrum P μ X
  iso (X : EtaleSite.{u}) : obj.obj (op X) ≅ (spectrum X).A
  /-- On `π₀`, `O^h(f)` is the ring map of `f`. -/
  coeff_map {X Y : EtaleSite.{u}} (f : X ⟶ Y) (a) :
    (spectrum X).coeffIso (((iso Y).inv ≫ obj.map f.op ≫ (iso X).hom).coeff a) =
      f.hom.ring.hom ((spectrum Y).coeffIso a)
  /-- `O^h(f)` matches the formal groups along `σ = f.hom.map : E_X → E_Y`: for `x ∈ Ê_X(S)`
  over `g` and its image `y = σ ∘ x ∈ Ê_Y(S)` over `f.hom.ring ≫ g`, the point of
  `Spf A_Y⁰(P)` attached to `y` is that attached to `x` composed with
  `O^h(f) : A_Y⁰(P) → A_X⁰(P)`. -/
  formalIso_map {X Y : EtaleSite.{u}} (f : X ⟶ Y) (S : CommRingCat.{u}) (g : X.obj.R ⟶ S)
    (x : X.obj.E.formalGroup.obj (op (Over.mk (Spec.map g))))
    (y : Y.obj.E.formalGroup.obj (op (Over.mk (Spec.map (f.hom.ring ≫ g)))))
    (hy : y.1.left = x.1.left ≫ f.hom.map) (a : (spectrum Y).A.H 0 P) :
    ((spectrum Y).formalIso S (f.hom.ring ≫ g) y).1 a = ((spectrum X).formalIso S g x).1
      (((iso Y).inv ≫ obj.map f.op ≫ (iso X).hom).toHom.app 0 P a)

/-- The presheaf `O : φ ↦ A_φ` of elliptic cohomology theories on étale `Spec R → M_{1,1}`.
See more: Lurie, A survey of elliptic cohomology, §1.3, unnumbered.
Catalogue: ht-con-the-presheaf-o-of-elliptic-cohomology-theories-on-m-1-1. -/
structure EllipticCohomologyPresheaf where
  obj : EtaleSite.{u}ᵒᵖ ⥤ CohomologyTheory.{u}
  spectrum (X : EtaleSite.{u}) : EllipticSpectrum P μ X
  iso (X : EtaleSite.{u}) : obj.obj (op X) ≅ (spectrum X).A.toCohomologyTheory
  coeff_map {X Y : EtaleSite.{u}} (f : X ⟶ Y) (a) :
    (spectrum X).coeffIso
        (((iso Y).inv ≫ obj.map f.op ≫ (iso X).hom).app 0 (TopCat.of PUnit) a) =
      f.hom.ring.hom ((spectrum Y).coeffIso a)
  /-- `O(f)` matches the formal groups along `σ = f.hom.map : E_X → E_Y`: for `x ∈ Ê_X(S)`
  over `g` and its image `y = σ ∘ x ∈ Ê_Y(S)` over `f.hom.ring ≫ g`, the point of
  `Spf A_Y⁰(P)` attached to `y` is that attached to `x` composed with
  `O(f) : A_Y⁰(P) → A_X⁰(P)`. -/
  formalIso_map {X Y : EtaleSite.{u}} (f : X ⟶ Y) (S : CommRingCat.{u}) (g : X.obj.R ⟶ S)
    (x : X.obj.E.formalGroup.obj (op (Over.mk (Spec.map g))))
    (y : Y.obj.E.formalGroup.obj (op (Over.mk (Spec.map (f.hom.ring ≫ g)))))
    (hy : y.1.left = x.1.left ≫ f.hom.map) (a : (spectrum Y).A.H 0 P) :
    ((spectrum Y).formalIso S (f.hom.ring ≫ g) y).1 a = ((spectrum X).formalIso S g x).1
      (((iso Y).inv ≫ obj.map f.op ≫ (iso X).hom).app 0 P a)

/-- `f : F → G` of presheaves of spaces on `U` is locally bijective on `π₀` and on all `πₙ`.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 277).
Catalogue: ht-con-topos-of-s-valued-sheaves-on-the-tale-site-of-m-ell. -/
def IsLocalWeakEquivalence {F G : EtaleSite.{u}ᵒᵖ ⥤ TopCat.{u}} (f : F ⟶ G) : Prop :=
  (∀ X (b : G.obj (op X)), ∃ S ∈ etaleTopology X, ∀ ⦃Y⦄ (g : Y ⟶ X), S g →
    ∃ a : F.obj (op Y), Joined ((f.app _).hom a) ((G.map g.op).hom b)) ∧
  (∀ X (a a' : F.obj (op X)), Joined ((f.app _).hom a) ((f.app _).hom a') →
    ∃ S ∈ etaleTopology X, ∀ ⦃Y⦄ (g : Y ⟶ X), S g →
      Joined ((F.map g.op).hom a) ((F.map g.op).hom a')) ∧
  ∀ (n : ℕ) X (a : F.obj (op X)),
    (∀ c : GenLoop (Fin n) (G.obj (op X)) ((f.app _).hom a), ∃ S ∈ etaleTopology X,
      ∀ ⦃Y⦄ (g : Y ⟶ X), S g →
        ∃ d : GenLoop (Fin n) (F.obj (op Y)) ((F.map g.op).hom a),
          ((f.app _).hom.comp d.1).HomotopicRel ((G.map g.op).hom.comp c.1)
            (Cube.boundary _)) ∧
    ∀ d d' : GenLoop (Fin n) (F.obj (op X)) a,
      ((f.app _).hom.comp d.1).HomotopicRel ((f.app _).hom.comp d'.1) (Cube.boundary _) →
      ∃ S ∈ etaleTopology X, ∀ ⦃Y⦄ (g : Y ⟶ X), S g →
        ((F.map g.op).hom.comp d.1).HomotopicRel ((F.map g.op).hom.comp d'.1) (Cube.boundary _)

/-- `X = Shv_S(U)`: simplicial presheaves on `U` with the local weak equivalences.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 277).
Catalogue: ht-con-topos-of-s-valued-sheaves-on-the-tale-site-of-m-ell. -/
def localWeakEquivalence : MorphismProperty (EtaleSite.{u}ᵒᵖ ⥤ SSet.{u}) :=
  fun _ _ f => IsLocalWeakEquivalence (Functor.whiskerRight f SSet.toTop)

end AlgebraicGeometry.EllipticCurve

namespace ComplementaryLemmas

/-- The maps from a pair `(X, Y)` of spaces to the space `Aₙ` of a commutative ring spectrum `A`
that send `Y` to the base point. -/
abbrev PairMap (A : FurtherNotions.CommutativeRingSpectrum) (n : ℕ) (P : TopPair.{u}) : Type u :=
  {f : C(P.fst, A.obj.X n) // ∀ y, f (P.map y) = A.obj.base n}

/-- An `E_∞`-ring `A`, in the form of a commutative orthogonal ring spectrum, together with the
multiplicative cohomology theory `A*` that it represents. A map from a space `X` to `Aₙ` has a class
in `Aⁿ(X)`; for `n ≥ 1` and a CW complex `X`, the classes identify `Aⁿ(X)` with the homotopy classes
of maps `X → Aₙ`. The products of `A*` come from those of `A`, and its connecting maps from the
structure maps of the spectrum `A`.

So `Aₙ` is the loop space of `Aₙ₊₁` for `n ≥ 1`, while nothing of the kind is asked of `A₀`. Up to
equivalence every `E_∞`-ring has this form, as the fibrant objects of the positive model structure
on commutative ring spectra do.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 7.0.2.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Theorem 15.1. -/
structure RepresentedTheory where
  /-- The commutative ring spectrum `A`. -/
  spectrum : FurtherNotions.CommutativeRingSpectrum
  /-- The multiplicative theory `A*`. -/
  theory : MultiplicativeCohomologyTheory.{u}
  /-- The class in `Aⁿ(X, Y)` of a map from `(X, Y)` to `Aₙ`; the degree is passed as a proof. -/
  cls {n : ℕ} {k : ℤ} (h : (n : ℤ) = k) {P : TopPair.{u}} :
    PairMap spectrum n P → (theory.A k).obj (op P)
  /-- The class of a composite `f ∘ g` is the pullback along `g` of the class of `f`. -/
  map_cls {n : ℕ} {k : ℤ} (h : (n : ℤ) = k) {P Q : TopPair.{u}} (g : P ⟶ Q)
    (f : PairMap spectrum n Q) (f' : PairMap spectrum n P) :
    (∀ x, f'.1 x = f.1 (Hom.fst g x)) → ((theory.A k).map g.op).hom (cls h f) = cls h f'
  /-- On a CW complex every class of positive degree is the class of a map. -/
  exists_cls {n : ℕ} {k : ℤ} (h : (n : ℤ) = k) (hn : 1 ≤ n) (X : TopCat.{u})
    (hX : Topology.HasCWHomotopyType X) (x : (theory.A k).obj (op (incl.obj X))) :
    ∃ f : PairMap spectrum n (incl.obj X), cls h f = x
  /-- On a CW complex maps of positive degree with the same class are homotopic. -/
  homotopic {n : ℕ} {k : ℤ} (h : (n : ℤ) = k) (hn : 1 ≤ n) (X : TopCat.{u})
    (hX : Topology.HasCWHomotopyType X) (f g : PairMap spectrum n (incl.obj X)) :
    cls h f = cls h g → f.1.Homotopic g.1
  /-- The class of the constant map at the unit of `A` is `1`. -/
  cls_one (X : TopCat.{u}) (f : PairMap spectrum 0 (incl.obj X)) :
    (∀ x, f.1 x = spectrum.obj.ι) → cls Nat.cast_zero f = theory.one X
  /-- The class of a product of maps is the product of their classes. -/
  cls_mul {n m l : ℕ} (h : n + m = l) {i j k : ℤ} (hi : (n : ℤ) = i) (hj : (m : ℤ) = j)
    (hk : (l : ℤ) = k) (hij : i + j = k) (X : TopCat.{u}) (f : PairMap spectrum n (incl.obj X))
    (g : PairMap spectrum m (incl.obj X)) (p : PairMap spectrum l (incl.obj X)) :
    (∀ x, p.1 x = spectrum.obj.μ n m l h (f.1 x) (g.1 x)) →
      theory.mul X hij (cls hi f) (cls hj g) = cls hk p
  /-- The boundary maps of Mayer and Vietoris are linear over the classes of the space. They pass to
  the next higher degree, so the products of classes of all degrees come from those of maps. -/
  isBoundaryLinear : IsBoundaryLinear theory
  /-- Let `t : X → [0, 1]` be `0` or `1` on `Y`, and let `f : X → Aₙ`. The connecting map
  `Aⁿ(Y) → Aⁿ⁺¹(X, Y)` sends the class of the map that is `f` where `t = 1` and the base point where
  `t = 0` to the class of `x ↦ s(t(x), f(x))`, with the structure map `s : S¹ ∧ Aₙ → Aₙ₊₁`. -/
  δ_cls {n : ℕ} {k : ℤ} (h : (n : ℤ) = k) (h' : ((n + 1 : ℕ) : ℤ) = k + 1) (P : TopPair.{u})
    (t : C(P.fst, unitInterval)) (f : C(P.fst, spectrum.obj.X n))
    (b : PairMap spectrum n (incl.obj P.snd)) (p : PairMap spectrum (n + 1) P) :
    (∀ y, t (P.map y) = 0 ∧ b.1 y = spectrum.obj.base n ∨
      t (P.map y) = 1 ∧ b.1 y = f (P.map y)) →
    (∀ x, p.1 x = (FurtherTheory.underlyingSpectrum.obj spectrum).structMap n (t x, f x)) →
      ((theory.δ k).app (op P)).hom (cls h b) = cls h' p

namespace RepresentedTheory

/-- A map `A → B` of `E_∞`-rings with their theories: a map of ring spectra together with the map
`A* → B*` that it induces, which sends the class of `f : X → Aₙ` to the class of the composite
`X → Aₙ → Bₙ`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 7.0.2. -/
@[ext]
structure Hom (A B : RepresentedTheory.{u}) where
  /-- The map of commutative ring spectra. -/
  spectrum : A.spectrum ⟶ B.spectrum
  /-- The map of multiplicative theories. -/
  theory : A.theory ⟶ B.theory
  /-- The classes of maps go to the classes of their composites. -/
  map_cls {n : ℕ} {k : ℤ} (h : (n : ℤ) = k) {P : TopPair.{u}} (f : PairMap A.spectrum n P)
    (g : PairMap B.spectrum n P) : (∀ x, g.1 x = spectrum.hom.f n (f.1 x)) →
      ((theory.toHom.τ k).app (op P)).hom (A.cls h f) = B.cls h g

/-- The category of `E_∞`-rings with their theories. -/
instance : Category RepresentedTheory.{u} where
  Hom := Hom
  id A := ⟨𝟙 _, 𝟙 _, fun {_ _} h {_} _ _ e =>
    congrArg (A.cls h) (Subtype.ext (ContinuousMap.ext e)).symm⟩
  comp {A B C} φ ψ := ⟨φ.spectrum ≫ ψ.spectrum, φ.theory ≫ ψ.theory, fun {n k} h {P} f g e => by
    let f' : PairMap B.spectrum n P :=
      ⟨(⟨φ.spectrum.hom.f n, φ.spectrum.hom.continuous_f n⟩ : C(_, _)).comp f.1,
        fun y => (congrArg (φ.spectrum.hom.f n) (f.2 y)).trans (φ.spectrum.hom.f_base n)⟩
    exact (congrArg ((ψ.theory.toHom.τ k).app (op P)).hom (φ.map_cls h f f' fun _ => rfl)).trans
      (ψ.map_cls h f' g e)⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The functor that sends an `E_∞`-ring `A` to the multiplicative theory `A*`. -/
def toTheory : RepresentedTheory.{u} ⥤ MultiplicativeCohomologyTheory.{u} where
  obj A := A.theory
  map φ := Hom.theory φ

end RepresentedTheory

end ComplementaryLemmas

/-- A model of `E_∞`-rings: a category with an equivalence `ring` to the category of commutative
ring spectra with the multiplicative theories that they represent
(`ComplementaryLemmas.RepresentedTheory`).
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 7.0.2.
Catalogue: ht-con-classifying-space-of-lifts-of-o-h-m-ell-to-a-sheaf-of-e-ring. -/
structure EInfinityModel where
  /-- The `E_∞`-rings. -/
  Obj : Type (u + 1)
  /-- Their maps. -/
  [category : Category.{u + 1} Obj]
  /-- The commutative ring spectrum of an `E_∞`-ring, with its theory. -/
  ring : Obj ⥤ ComplementaryLemmas.RepresentedTheory.{u}
  /-- All commutative ring spectra that represent a theory, and all their maps, are there. -/
  [isEquivalence : ring.IsEquivalence]

attribute [instance] EInfinityModel.category

instance (M : EInfinityModel.{u}) : M.ring.IsEquivalence := M.isEquivalence

/-- The underlying homotopy commutative ring spectrum of an `E_∞`-ring, through its multiplicative
theory: the functor `CAlg(Sp) → CAlg(hSp)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 7.0.2.
Catalogue: ht-con-classifying-space-of-lifts-of-o-h-m-ell-to-a-sheaf-of-e-ring. -/
def EInfinityModel.forget (M : EInfinityModel.{u}) : M.Obj ⥤ MultiplicativeCohomologyTheory.{u} :=
  M.ring ⋙ ComplementaryLemmas.RepresentedTheory.toTheory

/-- The equivalences of E∞-rings: the maps that are isomorphisms in `hSp`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 7.0.2.
Catalogue: ht-con-classifying-space-of-lifts-of-o-h-m-ell-to-a-sheaf-of-e-ring. -/
def EInfinityModel.W (M : EInfinityModel.{u}) : MorphismProperty M.Obj :=
  (MorphismProperty.isomorphisms _).inverseImage M.forget

/-- The constant diagram `Ho(C) → Ho(Fun(U^op, C))`, objectwise equivalences inverted.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 7.0.3.
Catalogue: ht-def-periodic-topological-modular-forms-tmf. -/
def EInfinityModel.constLocalized (M : EInfinityModel.{u}) :
    M.W.Localization ⥤ (M.W.functorCategory EtaleSite.{u}ᵒᵖ).Localization :=
  Localization.lift (Functor.const _ ⋙ (M.W.functorCategory _).Q)
    (fun _ _ f hf => Localization.inverts (M.W.functorCategory _).Q (M.W.functorCategory _)
      ((Functor.const _).map f) fun _ => hf) M.W.Q

namespace AlgebraicGeometry.EllipticCurve.HomotopyPresheaf

variable {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P} (O : HomotopyPresheaf P μ)
  (M : EInfinityModel.{u})

/-- A lift of `O^h` to E∞-rings: `O : U^op → C` with `hO ≅ O^h`; a point of `Z`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 7.0.2.
Catalogue: ht-con-classifying-space-of-lifts-of-o-h-m-ell-to-a-sheaf-of-e-ring. -/
structure Lift where
  obj : EtaleSite.{u}ᵒᵖ ⥤ M.Obj
  iso : obj ⋙ M.forget ≅ O.obj

variable {O M} in
/-- A path in `Z`: `τ : O → O'` over the identity of `O^h`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 7.0.2.
Catalogue: ht-con-classifying-space-of-lifts-of-o-h-m-ell-to-a-sheaf-of-e-ring. -/
@[ext]
structure Lift.Hom (L L' : Lift O M) where
  τ : L.obj ⟶ L'.obj
  comm : Functor.whiskerRight τ M.forget ≫ L'.iso.hom = L.iso.hom

/-- The category of lifts. Its morphisms are objectwise equivalences of `E_∞`-rings
(`Lift.Hom.functorCategory_W`).
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 7.0.2.
Catalogue: ht-con-classifying-space-of-lifts-of-o-h-m-ell-to-a-sheaf-of-e-ring. -/
instance : Category (Lift O M) where
  Hom := Lift.Hom
  id _ := ⟨𝟙 _, by simp only [Functor.whiskerRight_id', Category.id_comp]⟩
  comp f g := ⟨f.τ ≫ g.τ, by rw [Functor.whiskerRight_comp, Category.assoc, g.comm, f.comm]⟩
  id_comp _ := Lift.Hom.ext (Category.id_comp _)
  comp_id _ := Lift.Hom.ext (Category.comp_id _)
  assoc _ _ _ := Lift.Hom.ext (Category.assoc _ _ _)

/-- `Z = Fun(U^op, CAlg) ×_{Fun(U^op, CAlg(hSp))} {O^h}`: the nerve of the category of lifts.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 7.0.2.
Catalogue: ht-con-classifying-space-of-lifts-of-o-h-m-ell-to-a-sheaf-of-e-ring. -/
abbrev classifyingSpaceOfLifts : SSet := nerve (Lift O M)

variable {O M} in
/-- `TMF = lim_{(R,E) ∈ U} O^top(R, E)`, the homotopy limit, for `O^top = L` (Theorem 7.0.1).
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 7.0.3.
See more: Lurie, Elliptic Cohomology I, Example 0.0.7, prose.
See more: Behrens, Topological automorphic forms, p. 13, prose.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.1, unnumbered.
See more: Lurie, A survey of elliptic cohomology, §1.3, unnumbered.
Catalogue: ht-def-periodic-topological-modular-forms-tmf. -/
def Lift.periodicTMF (L : Lift O M) [M.constLocalized.IsLeftAdjoint] : M.W.Localization :=
  M.constLocalized.rightAdjoint.obj ((M.W.functorCategory _).Q.obj L.obj)

end AlgebraicGeometry.EllipticCurve.HomotopyPresheaf
