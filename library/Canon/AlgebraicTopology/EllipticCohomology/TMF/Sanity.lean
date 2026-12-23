import Canon.AlgebraicTopology.EllipticCohomology.TMF
import Canon.AlgebraicTopology.GeneralizedCohomology.Basic.Sanity
import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.CellwiseProducts
import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.Faithful
import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.MapsOfProducts
import Canon.Lemmas.FurtherNotions.LevelZeroRing
import Canon.Models.ERingSpectrum.ZeroTheory

noncomputable section

universe u

open CategoryTheory Opposite TopPair TensorProduct Simplicial AlgebraicGeometry
  AlgebraicGeometry.EllipticCurve MultiplicativeCohomologyTheory

set_option quotPrecheck false in
/-- The map `X → ∗`. -/
local notation "c[" X "]" => TopCat.ofHom (ContinuousMap.const X (PUnit.unit : PUnit.{_ + 1}))

attribute [local instance] MultiplicativeCohomologyTheory.coeffModule

/-- Agreement with `StableOperation`: a map of cohomology theories is a stable operation of
degree `0` with the same components. -/
theorem CohomologyTheory.Hom.exists_stableOperation {E F : CohomologyTheory.{u}} (f : E ⟶ F) :
    ∃ Φ : StableOperation E F 0, ∀ (q : ℤ) (P : TopPair.{u}) (x),
      Φ.φ q q (add_zero q) P x = ((Hom.τ f q).app (op P)).hom x := by
  refine ⟨⟨fun q k h P x => ?_, ?_, ?_⟩, ?_⟩
  · obtain rfl : k = q := by omega
    exact ((Hom.τ f k).app (op P)).hom x
  · intro q k h P Q g x
    obtain rfl : k = q := by omega
    exact congrArg (fun φ => φ.hom x) ((Hom.τ f k).naturality g.op)
  · intro q k h h' P x
    obtain rfl : k = q := by omega
    exact congrArg (fun φ => φ.hom x) (NatTrans.congr_app (Hom.comm_δ f k) (op P))
  · intro q P x
    rfl

/-! ### `E_∞`-rings -/

namespace ComplementaryLemmas

open Topology

namespace RepresentedTheory

variable (A : RepresentedTheory.{u})

/-- Homotopic maps `X → Aₙ` have the same class in `Aⁿ(X)`. -/
theorem cls_eq_of_homotopic {n : ℕ} {k : ℤ} (h : (n : ℤ) = k) {X : TopCat.{u}}
    {f g : PairMap A.spectrum n (incl.obj X)} (H : f.1.Homotopic g.1) : A.cls h f = A.cls h g := by
  obtain ⟨H⟩ := H
  let Y : TopCat.{u} := TopCat.of (unitInterval × X)
  let F : PairMap A.spectrum n (incl.obj Y) := ⟨H.toContinuousMap, fun y => y.elim⟩
  let e (t : unitInterval) : X ⟶ Y := TopCat.ofHom ⟨fun x => (t, x), by fun_prop⟩
  have he : TopPair.Homotopic (incl.map (e 0)) (incl.map (e 1)) :=
    ⟨⟨⟨⟨id, continuous_id⟩, fun _ => rfl, fun _ => rfl⟩, .refl _, by ext ⟨x, _⟩; exact x.elim⟩⟩
  rw [← A.map_cls h (incl.map (e 0)) F f fun x => (H.apply_zero x).symm,
    ← A.map_cls h (incl.map (e 1)) F g fun x => (H.apply_one x).symm, A.theory.homotopy k he]

variable {A} {B : RepresentedTheory.{u}}

section Equivalences

variable (φ : A ⟶ B) [IsIso (toTheory.map φ)] {n : ℕ} (hn : 1 ≤ n) (X : TopCat.{u})
  (hX : HasCWHomotopyType X)

include hn hX

/-- Let a map of ring spectra `A → B` induce an isomorphism of theories, let `n ≥ 1`, and let `X` be
a CW complex. Then maps `X → Aₙ` are homotopic if their composites with `Aₙ → Bₙ` are. -/
theorem homotopic_of_isIso (f f' : PairMap A.spectrum n (incl.obj X))
    (g g' : PairMap B.spectrum n (incl.obj X)) (h : ∀ x, g.1 x = (Hom.spectrum φ).hom.f n (f.1 x))
    (h' : ∀ x, g'.1 x = (Hom.spectrum φ).hom.f n (f'.1 x)) (H : g.1.Homotopic g'.1) :
    f.1.Homotopic f'.1 := by
  let ev {C D : _root_.MultiplicativeCohomologyTheory.{u}} (q : C ⟶ D) :
      (C.A (n : ℤ)).obj (op (incl.obj X)) → (D.A (n : ℤ)).obj (op (incl.obj X)) :=
    (((MultiplicativeCohomologyTheory.Hom.toHom q).τ n).app (op (incl.obj X))).hom
  let t : A.theory ⟶ B.theory := Hom.theory φ
  have : IsIso t := ‹IsIso (toTheory.map φ)›
  have h₁ (x) : ev (inv t) (ev t x) = x := congrArg (fun q => ev q x) (IsIso.hom_inv_id t)
  refine A.homotopic rfl hn X hX _ _ ?_
  rw [← h₁ (A.cls rfl f), ← h₁ (A.cls rfl f')]
  exact congrArg (ev (inv t)) ((Hom.map_cls φ rfl f g h).trans
    ((B.cls_eq_of_homotopic rfl H).trans (Hom.map_cls φ rfl f' g' h').symm))

/-- Every map `X → Bₙ` is homotopic to such a composite. -/
theorem exists_homotopic_of_isIso (g : PairMap B.spectrum n (incl.obj X)) :
    ∃ (f : PairMap A.spectrum n (incl.obj X)) (g' : PairMap B.spectrum n (incl.obj X)),
      (∀ x, g'.1 x = (Hom.spectrum φ).hom.f n (f.1 x)) ∧ g'.1.Homotopic g.1 := by
  let ev {C D : _root_.MultiplicativeCohomologyTheory.{u}} (q : C ⟶ D) :
      (C.A (n : ℤ)).obj (op (incl.obj X)) → (D.A (n : ℤ)).obj (op (incl.obj X)) :=
    (((MultiplicativeCohomologyTheory.Hom.toHom q).τ n).app (op (incl.obj X))).hom
  let t : A.theory ⟶ B.theory := Hom.theory φ
  have : IsIso t := ‹IsIso (toTheory.map φ)›
  have h₂ (x) : ev t (ev (inv t) x) = x := congrArg (fun q => ev q x) (IsIso.inv_hom_id t)
  obtain ⟨f, hf⟩ := A.exists_cls rfl hn X hX (ev (inv t) (B.cls rfl g))
  let g' : PairMap B.spectrum n (incl.obj X) :=
    ⟨(⟨(Hom.spectrum φ).hom.f n, (Hom.spectrum φ).hom.continuous_f n⟩ : C(_, _)).comp f.1,
      fun y => y.elim⟩
  refine ⟨f, g', fun _ => rfl, B.homotopic rfl hn X hX _ _ ?_⟩
  exact (Hom.map_cls φ rfl f g' fun _ => rfl).symm.trans ((congrArg (ev t) hf).trans (h₂ _))

end Equivalences

/-- Let a map of ring spectra `A → B` induce a map `A* → B*` of cohomology theories. Then it is the
map of ring spectra of exactly one map of `E_∞`-rings with their theories: the map `A* → B*`
preserves all products, also those of classes of negative degree, which are not given by maps to the
spaces of `A`. -/
theorem existsUnique_hom_of_map_cls (φ : A.spectrum ⟶ B.spectrum)
    (t : A.theory.toCohomologyTheory ⟶ B.theory.toCohomologyTheory)
    (ht : ∀ {n : ℕ} {k : ℤ} (h : (n : ℤ) = k) {P : TopPair.{u}} (f : PairMap A.spectrum n P)
      (g : PairMap B.spectrum n P), (∀ x, g.1 x = φ.hom.f n (f.1 x)) →
        ((CohomologyTheory.Hom.τ t k).app (op P)).hom (A.cls h f) = B.cls h g) :
    ∃! ψ : A ⟶ B, Hom.spectrum ψ = φ := by
  have hcw (n m : ℤ) (hn : 1 ≤ n) (hm : 1 ≤ m) (X : TopCat.{u}) (hX : CWSpace X) :
      MapsOfTheories.PreservesMul (CohomologyTheory.Hom.τ t) n m X := by
    intro k h x y
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hn)
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hm)
    have hX' : HasCWHomotopyType X := ⟨X, inferInstance, hX, ⟨.refl _⟩⟩
    obtain ⟨f, rfl⟩ := A.exists_cls rfl (by exact_mod_cast hn) X hX' x
    obtain ⟨g, rfl⟩ := A.exists_cls rfl (by exact_mod_cast hm) X hX' y
    let c {d : ℕ} (q : PairMap A.spectrum d (incl.obj X)) : PairMap B.spectrum d (incl.obj X) :=
      ⟨(⟨φ.hom.f d, φ.hom.continuous_f d⟩ : C(_, _)).comp q.1, fun y => y.elim⟩
    let p : PairMap A.spectrum (n + m) (incl.obj X) :=
      ⟨⟨fun q => A.spectrum.obj.μ n m _ rfl (f.1 q) (g.1 q), continuous_mul_of_cw (X := X)
        A.spectrum.obj rfl f.1.continuous g.1.continuous⟩, fun y => y.elim⟩
    have hk : ((n + m : ℕ) : ℤ) = k := (Nat.cast_add n m).trans h
    refine (congrArg _ (A.cls_mul rfl rfl rfl hk h X f g p fun _ => rfl)).trans
      ((ht hk p (c p) fun _ => rfl).trans ((B.cls_mul rfl rfl rfl hk h X (c f) (c g) (c p)
        fun q => φ.hom.f_μ _ _ _ _ _ _).symm.trans ?_))
    exact congrArg₂ (fun a b => B.theory.mul X h a b) (ht rfl f (c f) fun _ => rfl).symm
      (ht rfl g (c g) fun _ => rfl).symm
  refine ⟨⟨φ, ⟨t, fun X => ?_, fun X n m k h x y => ?_⟩, ht⟩, rfl, fun _ h => eq_of_spectrum_eq h⟩
  · let e (C : RepresentedTheory.{u}) : PairMap C.spectrum 0 (incl.obj X) :=
      ⟨.const _ C.spectrum.obj.ι, fun y => y.elim⟩
    exact (congrArg _ (A.cls_one X (e A) fun _ => rfl).symm).trans
      ((ht _ (e A) (e B) fun _ => φ.hom.f_ι.symm).trans (B.cls_one X (e B) fun _ => rfl))
  · exact MapsOfTheories.map_mul_of_cw A.isBoundaryLinear B.isBoundaryLinear
      (CohomologyTheory.Hom.comm_δ t) 1 hcw n m X h x y

/-- A discrete commutative monoid `M` with zero is the space `A₀` of a commutative ring spectrum
whose other spaces are points. It represents the zero theory. -/
def levelZero (M : Type) [CommMonoidWithZero M] [TopologicalSpace M] [DiscreteTopology M] :
    RepresentedTheory.{u} where
  spectrum := ⟨FurtherNotions.levelZero M fun _ f => (continuous_of_discreteTopology (α := M × M)).comp
    f.continuous, fun n m k h h' x y => FurtherNotions.levelZero_comm _ n m k h h' x y⟩
  theory := ERingSpectrumZero.zeroTheory
  cls _ _ _ := PUnit.unit
  map_cls := by intros; rfl
  exists_cls _ _ _ _ _ := ⟨⟨.const _ ⟨0, fun _ => rfl⟩, fun _ => rfl⟩, rfl⟩
  homotopic _ hn _ _ f g _ := by
    have := FurtherNotions.subsingleton_levelZero M (fun _ f =>
      (continuous_of_discreteTopology (α := M × M)).comp f.continuous) hn
    rw [show f.1 = g.1 from ContinuousMap.ext fun x => this.elim _ _]
  cls_one _ _ _ := rfl
  cls_mul := by intros; rfl
  isBoundaryLinear _ _ _ _ _ _ _ _ _ _ _ := rfl
  δ_cls _ _ _ _ _ _ _ _ _ := rfl

end RepresentedTheory

/-- The commutative ring spectra with their theories are a model of `E_∞`-rings. -/
def standardModel : EInfinityModel.{u} where
  Obj := RepresentedTheory.{u}
  ring := 𝟭 _

variable (M : EInfinityModel.{u})

/-- Some equivalences of `E_∞`-rings are not isomorphisms: the ring spectra with the spaces `ℤ` and
`0` in level zero and points above it both represent the zero theory. -/
theorem exists_W_not_isIso : ∃ (A B : M.Obj) (f : A ⟶ B), M.W f ∧ ¬ IsIso f := by
  let φ : RepresentedTheory.levelZero.{u} ℤ ⟶ .levelZero PUnit :=
    { spectrum := ObjectProperty.homMk
        { f := fun _ _ => ⟨0, fun _ => rfl⟩
          continuous_f := fun _ => continuous_const
          f_base := fun _ => rfl
          f_act := fun _ _ _ => rfl
          f_σ := fun _ _ _ _ _ _ => rfl
          f_μ := fun _ _ _ _ _ _ => rfl
          f_ι := rfl }
      theory := 𝟙 _
      map_cls := by intros; rfl }
  let p (L : RepresentedTheory.{u}) : M.ring.obj (M.ring.objPreimage L) ≅ L :=
    M.ring.objObjPreimageIso L
  have e : M.ring.map (M.ring.preimage ((p _).hom ≫ φ ≫ (p _).inv)) = (p _).hom ≫ φ ≫ (p _).inv :=
    M.ring.map_preimage _
  refine ⟨_, _, M.ring.preimage ((p _).hom ≫ φ ≫ (p _).inv), ?_, fun _ => ?_⟩
  · change IsIso (RepresentedTheory.toTheory.map (M.ring.map _))
    have : IsIso (RepresentedTheory.toTheory.map φ) := inferInstanceAs (IsIso (𝟙 _))
    rw [e, Functor.map_comp, Functor.map_comp]
    infer_instance
  · have h : IsIso ((p _).hom ≫ φ ≫ (p _).inv) := e ▸ inferInstance
    have : IsIso φ := by simpa using h
    have h' (a : ℤ) : (RepresentedTheory.Hom.spectrum (inv φ)).hom.f 0 ⟨0, fun _ => rfl⟩ =
        ⟨a, nofun⟩ :=
      congrArg (fun ψ : RepresentedTheory.levelZero.{u} ℤ ⟶ .levelZero ℤ =>
        (RepresentedTheory.Hom.spectrum ψ).hom.f 0 ⟨a, nofun⟩) (IsIso.hom_inv_id φ)
    exact zero_ne_one (congrArg Subtype.val ((h' 0).symm.trans (h' 1)))

/-- So the multiplicative theories are not a model of `E_∞`-rings by the identity functor, for which
every presheaf of multiplicative theories would lift to `E_∞`-rings. -/
theorem not_isEquivalence_forget : ¬ M.forget.IsEquivalence := by
  intro h
  obtain ⟨A, B, f, hf, h'⟩ := exists_W_not_isIso M
  have : IsIso (M.forget.map f) := hf
  exact h' (isIso_of_reflects_iso f M.forget)

end ComplementaryLemmas

namespace AlgebraicGeometry.EllipticCurve

variable {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P} {X : EtaleSite.{u}}

namespace EllipticSpectrum

/-- Non-instance: the zero theory is not `A_E` over a nonzero ring; `π₀ A_E ≠ 0` if
`R ≠ 0`. -/
theorem nontrivial_coeff (E : EllipticSpectrum P μ X) [Nontrivial X.obj.R] :
    Nontrivial (E.A.H 0 (TopCat.of PUnit)) :=
  E.coeffIso.toEquiv.nontrivial

/-- `R ≅ π₀ A_E` is an identification of rings: units of `R` are units of `A⁰(∗)`. -/
theorem isUnit_coeffIso_symm (E : EllipticSpectrum P μ X) {r : X.obj.R} (hr : IsUnit r) :
    IsUnit (E.coeffIso.symm r) :=
  hr.map E.coeffIso.symm

/-- Periodicity: `A²(∗) = 0` forces `R = 0`, since
`A²(∗) ⊗ A⁻²(∗) ≅ A⁰(∗) ≅ R`. -/
theorem subsingleton_of_subsingleton_two (E : EllipticSpectrum P μ X)
    [Subsingleton (E.A.H 2 (TopCat.of PUnit))] : Subsingleton X.obj.R := by
  obtain ⟨e, -⟩ := E.weaklyPeriodic (-2)
  have h : ∀ z : E.A.H 2 (TopCat.of PUnit) ⊗[E.A.H 0 (TopCat.of PUnit)]
      E.A.H (-2) (TopCat.of PUnit), z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  have h2 : Subsingleton (E.A.H (2 + -2) (TopCat.of PUnit)) :=
    ⟨fun a b => by
      rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, h (e.symm a), h (e.symm b)]⟩
  have h0 : (2 : ℤ) + -2 = 0 := by norm_num
  rw [h0] at h2
  exact E.coeffIso.symm.toEquiv.subsingleton

/-- Points of `Spf A⁰(P)` are `R`-algebra maps: `ε(x)(c^*(r)) = g(r)` for `r ∈ R = π₀ A`. -/
theorem formalIso_apply_const (E : EllipticSpectrum P μ X) (S : CommRingCat.{u})
    (g : X.obj.R ⟶ S) (x) (r : X.obj.R) :
    (E.formalIso S g x).1 (E.A.pullback c[P] (E.coeffIso.symm r)) = g.hom r := by
  have := congrArg (fun φ : E.A.H 0 (TopCat.of PUnit) →+* S => φ (E.coeffIso.symm r))
    (E.formalIso S g x).2.1
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
    RingEquiv.apply_symm_apply] at this
  exact this

end EllipticSpectrum

/-- `O_{M_Ell} = π₀ O^h`: on `π₀`, `O^h(f)` is the ring map of `f`, through
`π₀ A_E ≅ R`. -/
theorem HomotopyPresheaf.coeff_naturality (O : HomotopyPresheaf P μ) {X Y : EtaleSite.{u}}
    (f : X ⟶ Y) (a : (O.obj.obj (op Y)).H 0 (TopCat.of PUnit)) :
    (O.spectrum X).coeffIso (Hom.coeff (O.iso X).hom (Hom.coeff (O.obj.map f.op) a)) =
      f.hom.ring.hom ((O.spectrum Y).coeffIso (Hom.coeff (O.iso Y).hom a)) := by
  have h1 : Hom.coeff (O.iso Y).inv (Hom.coeff (O.iso Y).hom a) = a := by
    change Hom.coeff ((O.iso Y).hom ≫ (O.iso Y).inv) a = a
    rw [Iso.hom_inv_id]
    rfl
  have := O.coeff_map f (Hom.coeff (O.iso Y).hom a)
  change (O.spectrum X).coeffIso (Hom.coeff (O.iso X).hom (Hom.coeff (O.obj.map f.op)
    (Hom.coeff (O.iso Y).inv (Hom.coeff (O.iso Y).hom a)))) = _ at this
  rwa [h1] at this

/-- Non-instance: `O^h(R, E)` is not the zero theory when `R ≠ 0`. -/
theorem HomotopyPresheaf.nontrivial_obj (O : HomotopyPresheaf P μ) (X : EtaleSite.{u})
    [Nontrivial X.obj.R] : Nontrivial ((O.obj.obj (op X)).H 0 (TopCat.of PUnit)) := by
  let e : (O.obj.obj (op X)).H 0 (TopCat.of PUnit) ≃ X.obj.R :=
    { toFun := fun a => (O.spectrum X).coeffIso (Hom.coeff (O.iso X).hom a)
      invFun := fun r => Hom.coeff (O.iso X).inv ((O.spectrum X).coeffIso.symm r)
      left_inv := fun a => by
        simp only [RingEquiv.symm_apply_apply]
        change Hom.coeff ((O.iso X).hom ≫ (O.iso X).inv) a = a
        rw [Iso.hom_inv_id]
        rfl
      right_inv := fun r => by
        change (O.spectrum X).coeffIso (Hom.coeff ((O.iso X).inv ≫ (O.iso X).hom) _) = r
        rw [Iso.inv_hom_id]
        exact RingEquiv.apply_symm_apply _ r }
  exact e.nontrivial

/-- `O^h` sees `σ`: an endomorphism `f` of `(R, E)` that is the identity on `R` fixes, through
`O^h(f)` on `A⁰(P)`, each continuous point whose formal point `σ = f.hom.map` fixes. -/
theorem HomotopyPresheaf.formalIso_map_of_fixed (O : HomotopyPresheaf P μ) {X : EtaleSite.{u}}
    (f : X ⟶ X) (hf : f.hom.ring = 𝟙 _) (S : CommRingCat.{u}) (g : X.obj.R ⟶ S)
    (x : X.obj.E.formalGroup.obj (op (Over.mk (Spec.map g))))
    (hx : x.1.left ≫ f.hom.map = x.1.left) (a : (O.spectrum X).A.H 0 P) :
    ((O.spectrum X).formalIso S g x).1
      (((O.iso X).inv ≫ O.obj.map f.op ≫ (O.iso X).hom).toHom.app 0 P a) =
      ((O.spectrum X).formalIso S g x).1 a := by
  have key : ∀ (g' : X.obj.R ⟶ S) (_ : g' = g)
      (y : X.obj.E.formalGroup.obj (op (Over.mk (Spec.map g')))), y.1.left = x.1.left →
      ((O.spectrum X).formalIso S g' y).1 = ((O.spectrum X).formalIso S g x).1 := by
    rintro _ rfl y hy
    rw [show y = x from Subtype.ext (Over.OverMorphism.ext hy)]
  have w : 𝟙 _ ≫ Spec.map g = Spec.map (f.hom.ring ≫ g) := by
    rw [hf, Category.id_comp, Category.id_comp]
  let y := (X.obj.E.formalGroup.map
    (Over.homMk (U := Over.mk (Spec.map (f.hom.ring ≫ g))) (V := Over.mk (Spec.map g))
      (𝟙 _) w).op).hom x
  have hy : y.1.left = x.1.left := Category.id_comp _
  rw [← O.formalIso_map f S g x y (hy.trans hx.symm) a,
    key _ (by rw [hf, Category.id_comp]) y hy]

/-- Agreement: `O^h` refines `O`; forgetting products gives a presheaf of elliptic cohomology
theories. -/
theorem nonempty_ellipticCohomologyPresheaf (O : HomotopyPresheaf P μ) :
    Nonempty (EllipticCohomologyPresheaf P μ) :=
  let F : _root_.MultiplicativeCohomologyTheory.{u} ⥤ CohomologyTheory.{u} :=
    { obj := fun A => A.toCohomologyTheory
      map := fun f => Hom.toHom f }
  ⟨{ obj := O.obj ⋙ F
     spectrum := O.spectrum
     iso := fun X => F.mapIso (O.iso X)
     coeff_map := fun f a => O.coeff_map f a
     formalIso_map := fun f S g x y hy a => O.formalIso_map f S g x y hy a }⟩

/-- `O(R, E)` is even: its odd coefficient groups vanish, as those of `A_E` do. -/
theorem EllipticCohomologyPresheaf.subsingleton_odd (O : EllipticCohomologyPresheaf P μ)
    (X : EtaleSite.{u}) {i : ℤ} (hi : Odd i) :
    Subsingleton ((incl.op ⋙ (O.obj.obj (op X)).A i).obj (op (TopCat.of PUnit))) := by
  have h : ∀ a, CohomologyTheory.Hom.app (O.iso X).inv i (TopCat.of PUnit)
      (CohomologyTheory.Hom.app (O.iso X).hom i (TopCat.of PUnit) a) = a := fun a => by
    change CohomologyTheory.Hom.app ((O.iso X).hom ≫ (O.iso X).inv) i (TopCat.of PUnit) a = a
    rw [Iso.hom_inv_id]
    rfl
  have := (O.spectrum X).isEven i hi
  exact ⟨fun a b => by
    rw [← h a, ← h b, Subsingleton.elim (CohomologyTheory.Hom.app (O.iso X).hom i _ a)
      (CohomologyTheory.Hom.app (O.iso X).hom i _ b)]⟩

/-- The identity of a presheaf of spaces is a local weak equivalence. -/
theorem isLocalWeakEquivalence_id (F : EtaleSite.{u}ᵒᵖ ⥤ TopCat.{u}) :
    IsLocalWeakEquivalence (𝟙 F) :=
  ⟨fun X b => ⟨⊤, etaleTopology.top_mem X, fun _ g _ =>
      ⟨(F.map g.op).hom b, Joined.refl _⟩⟩,
    fun X _ _ h => ⟨⊤, etaleTopology.top_mem X, fun _ g _ =>
      ⟨h.somePath.map (F.map g.op).hom.continuous⟩⟩,
    fun _ X _ => ⟨fun c => ⟨⊤, etaleTopology.top_mem X, fun _ g _ =>
      ⟨⟨(F.map g.op).hom.comp c.1, fun t ht => congrArg (F.map g.op).hom (c.2 t ht)⟩,
        ContinuousMap.HomotopicRel.refl _⟩⟩,
      fun _ _ h => ⟨⊤, etaleTopology.top_mem X, fun _ g _ =>
        ⟨h.some.compContinuousMap (F.map g.op).hom⟩⟩⟩⟩

/-- The identity of a simplicial presheaf on `U` is a local weak equivalence. -/
theorem localWeakEquivalence_id (F : EtaleSite.{u}ᵒᵖ ⥤ SSet.{u}) :
    localWeakEquivalence (𝟙 F) := by
  change IsLocalWeakEquivalence (Functor.whiskerRight (𝟙 F) SSet.toTop)
  rw [Functor.whiskerRight_id']
  exact isLocalWeakEquivalence_id _

/-- Descent in its easiest instance: a map of subterminal presheaves whose source is inhabited
locally (on a covering sieve of each object), not objectwise, is a local weak equivalence. -/
theorem isLocalWeakEquivalence_of_locallyInhabited {F G : EtaleSite.{u}ᵒᵖ ⥤ TopCat.{u}}
    [∀ X, Subsingleton (F.obj X)] [∀ X, Subsingleton (G.obj X)] (f : F ⟶ G)
    (h : ∀ X, ∃ S ∈ etaleTopology X, ∀ ⦃Y⦄ (g : Y ⟶ X), S g →
      Nonempty (F.obj (op Y))) :
    IsLocalWeakEquivalence f := by
  have joined : ∀ {Z : TopCat.{u}} [Subsingleton Z] (x y : Z), Joined x y :=
    fun x y => ⟨(Path.refl x).cast rfl (Subsingleton.elim y x)⟩
  have htpc : ∀ {Z : TopCat.{u}} [Subsingleton Z] {T : Type} [TopologicalSpace T]
      (p q : C(T, Z)) (S : Set T), p.HomotopicRel q S := fun p q S => by
    rw [(ContinuousMap.ext fun _ => Subsingleton.elim _ _ : p = q)]
    exact ContinuousMap.HomotopicRel.refl _
  refine ⟨fun X b => ?_,
    fun X a a' _ => ⟨⊤, etaleTopology.top_mem X, fun _ _ _ => joined _ _⟩,
    fun n X a => ⟨fun c => ⟨⊤, etaleTopology.top_mem X, fun _ _ _ =>
        ⟨GenLoop.const, htpc _ _ _⟩⟩,
      fun _ _ _ => ⟨⊤, etaleTopology.top_mem X, fun _ _ _ => htpc _ _ _⟩⟩⟩
  obtain ⟨S, hS, hF⟩ := h X
  exact ⟨S, hS, fun Y g hg => ⟨(hF g hg).some, joined _ _⟩⟩

/-- Non-instance: from the empty presheaf to a presheaf with a section over an object all of
whose covering sieves are nonempty, no map is a local weak equivalence. -/
theorem not_isLocalWeakEquivalence_of_isEmpty {F G : EtaleSite.{u}ᵒᵖ ⥤ TopCat.{u}}
    [∀ Y, IsEmpty (F.obj Y)] (f : F ⟶ G) (X : EtaleSite.{u})
    (hX : ∀ S ∈ etaleTopology X, ∃ (Y : EtaleSite.{u}) (g : Y ⟶ X), S g)
    (b : G.obj (op X)) :
    ¬ IsLocalWeakEquivalence f := fun h =>
  let ⟨S, hS, hF⟩ := h.1 X b
  let ⟨_, g, hg⟩ := hX S hS
  let ⟨a, _⟩ := hF g hg
  isEmptyElim a

namespace HomotopyPresheaf

variable {O : HomotopyPresheaf P μ} {M : EInfinityModel.{u}}

/-- `Z` is a space: every path of lifts is objectwise an equivalence of E∞-rings. -/
theorem Lift.Hom.functorCategory_W {L L' : O.Lift M} (f : L ⟶ L') :
    M.W.functorCategory EtaleSite.{u}ᵒᵖ (Lift.Hom.τ f) := fun X => by
  have h : M.forget.map ((Lift.Hom.τ f).app X) ≫ L'.iso.hom.app X = L.iso.hom.app X :=
    NatTrans.congr_app (Lift.Hom.comm f) X
  have e : M.forget.map ((Lift.Hom.τ f).app X) = L.iso.hom.app X ≫ inv (L'.iso.hom.app X) := by
    rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  change IsIso (M.forget.map ((Lift.Hom.τ f).app X))
  rw [e]
  infer_instance

/-- The points of `Z` are exactly the lifts of `O^h`. -/
theorem nonempty_classifyingSpaceOfLifts_zero_iff :
    Nonempty ((O.classifyingSpaceOfLifts M) _⦋0⦌) ↔ Nonempty (O.Lift M) :=
  ⟨fun ⟨x⟩ => ⟨nerveEquiv x⟩, fun ⟨L⟩ => ⟨nerveEquiv.symm L⟩⟩

/-- `TMF` is the homotopy limit: maps `T → TMF` in `Ho(C)` are maps from the constant
diagram. -/
theorem Lift.nonempty_periodicTMF_homEquiv (L : O.Lift M) [M.constLocalized.IsLeftAdjoint]
    (T : M.Obj) :
    Nonempty ((M.W.Q.obj T ⟶ L.periodicTMF) ≃ (M.constLocalized.obj (M.W.Q.obj T) ⟶
      (M.W.functorCategory EtaleSite.{u}ᵒᵖ).Q.obj L.obj)) :=
  ⟨((Adjunction.ofIsLeftAdjoint M.constLocalized).homEquiv _ _).symm⟩

/-- Homotopy invariance: `TMF` of a lift depends only on its point of `Z` (any path of lifts
induces an isomorphism). -/
theorem Lift.nonempty_periodicTMF_iso {L L' : O.Lift M} [M.constLocalized.IsLeftAdjoint]
    (f : L ⟶ L') : Nonempty (L.periodicTMF ≅ L'.periodicTMF) := by
  have : IsIso ((M.W.functorCategory EtaleSite.{u}ᵒᵖ).Q.map (Lift.Hom.τ f)) :=
    Localization.inverts _ (M.W.functorCategory _) _ (Lift.Hom.functorCategory_W f)
  exact ⟨M.constLocalized.rightAdjoint.mapIso
    (asIso ((M.W.functorCategory EtaleSite.{u}ᵒᵖ).Q.map (Lift.Hom.τ f)))⟩

/-- `TMF` is a limit over `U`: it has projections `TMF → O^top(R, E)` in `Ho(C)`, compatible
with the restriction maps of the lift (a cone over `L`, from the counit of the adjunction). -/
theorem Lift.exists_periodicTMF_proj (L : O.Lift M) [M.constLocalized.IsLeftAdjoint] :
    ∃ π : ∀ X : EtaleSite.{u}, L.periodicTMF ⟶ M.W.Q.obj (L.obj.obj (op X)),
      ∀ ⦃X Y : EtaleSite.{u}⦄ (g : X ⟶ Y), π Y ≫ M.W.Q.map (L.obj.map g.op) = π X := by
  let W := M.W.functorCategory EtaleSite.{u}ᵒᵖ
  have hW : W.IsInvertedBy ((Functor.whiskeringRight _ _ _).obj M.W.Q) := fun _ _ f hf => by
    have : ∀ X, IsIso ((Functor.whiskerRight f M.W.Q).app X) := fun X =>
      Localization.inverts M.W.Q M.W _ (hf X)
    exact NatIso.isIso_of_isIso_app (Functor.whiskerRight f M.W.Q)
  let ev := Localization.lift _ hW W.Q
  let e₀ : (Functor.const _ ⋙ W.Q) ⋙ ev ≅ M.W.Q ⋙ Functor.const EtaleSite.{u}ᵒᵖ :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Localization.fac _ hW W.Q) ≪≫
      NatIso.ofComponents (fun T => Functor.constComp _ T M.W.Q)
  have : Localization.Lifting M.W.Q M.W (Functor.const _ ⋙ W.Q) M.constLocalized := by
    unfold EInfinityModel.constLocalized
    exact Localization.liftingLift _ _ _
  let e := Localization.liftNatIso M.W.Q M.W _ _ (M.constLocalized ⋙ ev)
    (Functor.const EtaleSite.{u}ᵒᵖ) e₀
  let α : (Functor.const _).obj L.periodicTMF ⟶ L.obj ⋙ M.W.Q :=
    e.inv.app _ ≫ ev.map ((Adjunction.ofIsLeftAdjoint M.constLocalized).counit.app
      (W.Q.obj L.obj)) ≫ (Localization.fac _ hW W.Q).hom.app L.obj
  refine ⟨fun X => α.app (op X), fun X Y g => ?_⟩
  exact ((Category.id_comp _).symm.trans (α.naturality g.op)).symm

end HomotopyPresheaf

end AlgebraicGeometry.EllipticCurve
