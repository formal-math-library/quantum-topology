import Canon.AlgebraicTopology.ComplexOriented.Periodic
import Canon.AlgebraicGeometry.Spectral.FormalGroup
import Canon.RingTheory.FormalGroup.OneDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

universe u v

open CategoryTheory Opposite TopPair

namespace MultiplicativeCohomologyTheory

variable (T : MultiplicativeCohomologyTheory.{u})

/-- `A` is *even periodic*: `π_*A ≅ π₀A[u^{±1}]` for some `u ∈ π₂A`, i.e. `π_odd A = A^odd(∗) = 0`
and some `u ∈ π₂A = A⁻²(∗)` is a unit of `π_*A`. The zero spectrum is even periodic.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 3, prose.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.5, unnumbered, prose.
See more: Behrens, Topological modular and automorphic forms, Definition 1.2.6.
See more: Lurie, Elliptic Cohomology II: Orientations, Example 4.1.9.
Catalogue: ht-def-even-periodic-ring-spectrum. -/
def IsEvenPeriodic : Prop := T.IsEven ∧ T.IsPeriodic

/-- `A⁰(X)`, the degree-`0` cohomology of `X`, carrier of its commutative ring structure.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 4.1.14.
Catalogue: ht-def-classical-quillen-formal-group. -/
def DegreeZero (X : TopCat.{u}) : Type u := (incl.op ⋙ T.A 0).obj (op X)

/-- The abelian group `A⁰(X)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 4.1.14.
Catalogue: ht-def-classical-quillen-formal-group. -/
instance degreeZeroAddCommGroup (X : TopCat.{u}) : AddCommGroup (T.DegreeZero X) :=
  inferInstanceAs (AddCommGroup ((incl.op ⋙ T.A 0).obj (op X)))

/-- `A⁰(X)` is a commutative ring under the product of degree `0` (`(-1)^{0·0} = 1`).
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 4.1.14.
Catalogue: ht-def-classical-quillen-formal-group. -/
instance degreeZeroCommRing (X : TopCat.{u}) : CommRing (T.DegreeZero X) where
  __ := T.degreeZeroAddCommGroup X
  mul a b := T.mul X (add_zero 0) a b
  one := T.one X
  mul_assoc a b c := T.mul_assoc X (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0) a b c
  one_mul := T.one_mul X (add_zero 0)
  mul_one := T.mul_one X (add_zero 0)
  left_distrib a b c := map_add (T.mul X (add_zero 0) a) b c
  right_distrib a b c := congrArg (fun f => f c) (map_add (T.mul X (add_zero 0)) a b)
  zero_mul a := congrArg (fun f => f a) (map_zero (T.mul X (add_zero 0)))
  mul_zero a := map_zero (T.mul X (add_zero 0) a)
  mul_comm a b := (T.mul_comm X (add_zero 0) (add_zero 0) a b).trans
    (by rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]; rfl)

/-- The ring map `f^* : A⁰(Y) → A⁰(X)` of `f : X ⟶ Y`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 4.1.14.
Catalogue: ht-def-classical-quillen-formal-group. -/
def degreeZeroMap {X Y : TopCat.{u}} (f : X ⟶ Y) : T.DegreeZero Y →+* T.DegreeZero X where
  toFun := ((incl.op ⋙ T.A 0).map f.op).hom
  map_one' := T.map_one f
  map_mul' := T.map_mul f (add_zero 0)
  map_zero' := map_zero _
  map_add' := map_add _

/-- `A⁰(X)` as a `π₀A = A⁰(∗)`-algebra, through the pullback along `X → ∗`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 4.1.14.
Catalogue: ht-def-classical-quillen-formal-group. -/
instance degreeZeroAlgebra (X : TopCat.{u}) : Algebra (T.coeff 0) (T.DegreeZero X) :=
  (T.degreeZeroMap (TopCat.ofHom (ContinuousMap.const X PUnit.unit))).toAlgebra

/-- `Spf A⁰(X)` for a based space `(X, x₀)`, on discrete `π₀A`-algebras `B`: the `π₀A`-algebra maps
`A⁰(X) → B` continuous for the `I`-adic topology, `I = ker(x₀^* : A⁰(X) → A⁰(∗))`, i.e. killing `Iⁿ`
for some `n`. For `ℂP^∞` and `A` complex orientable, `I = (x)` and `Spf A⁰(ℂP^∞)(B) ≅ n(B)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 4.1.14.
Catalogue: ht-def-classical-quillen-formal-group. -/
def formalSpectrum (X : TopCat.{u}) (x₀ : TopCat.of PUnit.{u + 1} ⟶ X) :
    CommAlgCat.{u} (T.coeff 0) ⥤ Type u where
  obj B := {φ : T.DegreeZero X →ₐ[T.coeff 0] B //
    ∃ n : ℕ, RingHom.ker (T.degreeZeroMap x₀) ^ n ≤ RingHom.ker φ}
  map f := TypeCat.ofHom fun φ => ⟨f.hom.comp φ.1, φ.2.imp fun _ h a ha =>
    (RingHom.mem_ker).2 (by rw [AlgHom.comp_apply, (RingHom.mem_ker).1 (h ha), map_zero])⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

open TopCat in
/-- The *classical Quillen formal group* `Ĝ^Q_{A,0} = Spf A⁰(ℂP^∞)` over `π₀A`: a functor `G` to
abelian groups with `G ≅ Spf A⁰(ℂP^∞)` on underlying sets, whose sum is induced by `μ`: `g + h`
is `χ ∘ μ^*` for a point `χ` of `Spf A⁰(ℂP^∞ × ℂP^∞)` with `χ ∘ pr₁^* = g`, `χ ∘ pr₂^* = h`.
`μ` is unital up to homotopy, `μ(x₀, -) ≃ id ≃ μ(-, x₀)`; as `[ℂP^∞ × ℂP^∞, ℂP^∞] ≅ ℤ²`, this
makes `μ` homotopic to the tensor-product map, and `A⁰` is homotopy invariant.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 4.1.14.
Catalogue: ht-def-classical-quillen-formal-group. -/
structure ClassicalQuillenFormalGroup
    (μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
      infiniteComplexProjectiveSpace.{u}) where
  /-- The group-valued functor `B ↦ Ĝ^Q_{A,0}(B)`. -/
  toFunctor : CommAlgCat.{u} (T.coeff 0) ⥤ AddCommGrpCat.{u}
  /-- Its underlying set functor is `Spf A⁰(ℂP^∞)`. -/
  iso : toFunctor ⋙ forget AddCommGrpCat ≅
    T.formalSpectrum _ (complexProjectiveLineBase ≫ complexProjectiveLineIncl)
  add_eq (B : CommAlgCat.{u} (T.coeff 0)) (g h : toFunctor.obj B) :
    ∃ χ : (T.formalSpectrum (TopCat.of (infiniteComplexProjectiveSpace.{u} ×
        infiniteComplexProjectiveSpace.{u})) (TopCat.ofHom
          ((complexProjectiveLineBase ≫ complexProjectiveLineIncl).hom.prodMk
            (complexProjectiveLineBase ≫ complexProjectiveLineIncl).hom))).obj B,
      χ.1.toRingHom.comp (T.degreeZeroMap (TopCat.ofHom .fst)) = (iso.hom.app B g).1.toRingHom ∧
      χ.1.toRingHom.comp (T.degreeZeroMap (TopCat.ofHom .snd)) = (iso.hom.app B h).1.toRingHom ∧
      (iso.hom.app B (g + h)).1.toRingHom = χ.1.toRingHom.comp (T.degreeZeroMap μ)
  /-- `μ(x₀, -) ≃ id`: `μ` is unital on the left, up to homotopy. -/
  unit_left : (μ.hom.comp ((ContinuousMap.const _
      ((complexProjectiveLineBase ≫ complexProjectiveLineIncl) PUnit.unit)).prodMk
        (ContinuousMap.id _))).Homotopic (ContinuousMap.id _)
  /-- `μ(-, x₀) ≃ id`: `μ` is unital on the right, up to homotopy. -/
  unit_right : (μ.hom.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _
      ((complexProjectiveLineBase ≫ complexProjectiveLineIncl) PUnit.unit)))).Homotopic
        (ContinuousMap.id _)

end MultiplicativeCohomologyTheory

namespace EInfinityRingSpace

/-- The map `πₙf : πₙM → πₙN`, `[p] ↦ [fᵢ ∘ p]`, of a map `f : M → N` of `A`-modules.
See more: Lurie, Elliptic Cohomology II: Orientations, §4.1.3, prose.
Catalogue: ht-con-a-homology-coalgebra-functor-x-c-x-a. -/
def RingSpaceHomotopyModule.homotopyGroupMap {P : Operad.EInfinityPair.{u}}
    {A : EInfinityRingSpace P} {M N : A.RingSpaceHomotopyModule} (f : M ⟶ N) (n : ℤ) :
    M.homotopyGroup n → N.homotopyGroup n :=
  Quotient.map' (s₁ := GenLoop.Homotopic.setoid _ _) (s₂ := GenLoop.Homotopic.setoid _ _)
    (fun p => ⟨(f.app _).comp p.1, fun t ht => by
      rw [ContinuousMap.comp_apply, p.2 t ht, f.app_base]⟩)
    (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap _⟩)

/-- The *`A`-homology coalgebra functor* `X ↦ C_*(X; A)`: functorial, weakly homotopy invariant,
`C_*(∗; A) = A`, `C_*(∅; A) = 0`, additive on homotopy groups
(`πₙC_*(X; A) × πₙC_*(Y; A) ≅ πₙC_*(X ⊔ Y; A)`), with the sphere law (the kernel of
`πₖC_*(Sᵐ; A) → πₖC_*(∗; A)` along the collapse is `π_{k-m}A`; the base point splits the rest off),
Mayer–Vietoris exactness at `πₙC_*(U; A) × πₙC_*(V; A)` for open covers `X = U ∪ V`, and a
coalgebra on `C_*(X; A)` over a fixed model `R` of `π₀A`, defined exactly when `C_*(X; A)` is
flat, natural in `X` on `π₀` (`π₀C_*(f; A)` is a map of coalgebras over `R`), with counit at the
point `π₀C_*(∗; A) ≅ π₀A`, so that the counit of `C_*(X; A)` is `π₀` of the collapse `X → ∗`.
See more: Lurie, Elliptic Cohomology II: Orientations, §4.1.3, prose.
Catalogue: ht-con-a-homology-coalgebra-functor-x-c-x-a. -/
structure HomologyCoalgebraFunctor {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P) where
  /-- The functor `X ↦ C_*(X; A)`. -/
  chains : TopCat.{u} ⥤ A.RingSpaceHomotopyModule
  map_weakEquiv {X Y : TopCat.{u}} (f : X ⟶ Y) : TopCat.IsWeakHomotopyEquivalence f →
    RingSpaceHomotopyModule.levelwiseWeakEquivalences (chains.map f)
  unit : (chains.obj (TopCat.of PUnit)).IsSelf
  empty (n : ℤ) : Subsingleton ((chains.obj (TopCat.of PEmpty)).homotopyGroup n)
  /-- Additivity: `(a, b) ↦ ι₁a · ι₂b`, `πₙC_*(X; A) × πₙC_*(Y; A) → πₙC_*(X ⊔ Y; A)`, is bijective
  (`ι₁`, `ι₂` the coproduct inclusions). -/
  additive (X Y : TopCat.{u}) (n : ℤ) : Function.Bijective fun p :
      (chains.obj X).homotopyGroup n × (chains.obj Y).homotopyGroup n =>
    RingSpaceHomotopyModule.homotopyGroupMap
        (chains.map (TopCat.ofHom ⟨Sum.inl, continuous_inl⟩ : X ⟶ TopCat.of (X ⊕ Y))) n p.1 *
      RingSpaceHomotopyModule.homotopyGroupMap
        (chains.map (TopCat.ofHom ⟨Sum.inr, continuous_inr⟩ : Y ⟶ TopCat.of (X ⊕ Y))) n p.2
  /-- The sphere law: the kernel of `πₖ` of the collapse `C_*(Sᵐ; A) → C_*(∗; A)` is in bijection
  with `π_{k-m}C_*(∗; A) = π_{k-m}A` (`Sᵐ` the unit sphere of `ℝ^{m+1}`). -/
  sphere (m : ℕ) (k : ℤ) : Nonempty ({a : (chains.obj (TopCat.of (ULift.{u}
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))).homotopyGroup k //
    RingSpaceHomotopyModule.homotopyGroupMap
      (chains.map (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))) k a = 1} ≃
    (chains.obj (TopCat.of PUnit)).homotopyGroup (k - m))
  /-- Mayer–Vietoris exactness at `πₙC_*(U; A) × πₙC_*(V; A)`, `X = U ∪ V` an open cover (the
  `π_*` shadow of preservation of pushouts): if `jU a · jV b = 1` in `πₙC_*(X; A)`, then
  `a = iU c` and `b = (iV c)⁻¹` for some `c ∈ πₙC_*(U ∩ V; A)` (`i`, `j` the inclusions). -/
  mayerVietoris (X : TopCat.{u}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (n : ℤ) (a : (chains.obj (TopCat.of U)).homotopyGroup n)
    (b : (chains.obj (TopCat.of V)).homotopyGroup n) :
    RingSpaceHomotopyModule.homotopyGroupMap (chains.map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of U ⟶ X)) n a *
      RingSpaceHomotopyModule.homotopyGroupMap (chains.map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)) n b = 1 →
    ∃ c : (chains.obj (TopCat.of (U ∩ V : Set X))).homotopyGroup n,
      RingSpaceHomotopyModule.homotopyGroupMap (chains.map (TopCat.ofHom
        ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩)) n c =
          a ∧
      RingSpaceHomotopyModule.homotopyGroupMap (chains.map (TopCat.ofHom
        ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩)) n c =
          b⁻¹
  /-- The model `R` of the commutative ring `π₀A` over which the coalgebras are taken. -/
  pi0Ring : A.Pi0Ring
  /-- The coalgebra `C_*(X; A)`, where defined. -/
  coalg (X : TopCat.{u}) : Part A.FlatCoalgebra
  coalg_toModule (X : TopCat.{u}) (h : (coalg X).Dom) : ((coalg X).get h).toModule = chains.obj X
  /-- `coalg X` is a flat coalgebra over `R`. -/
  coalg_pi0Ring (X : TopCat.{u}) (h : (coalg X).Dom) : ((coalg X).get h).pi0Ring = pi0Ring
  coalg_flat (X : TopCat.{u}) (C : A.FlatCoalgebra) : C.toModule = chains.obj X → (coalg X).Dom
  /-- Naturality on `π₀`: read over `R` (`(R, K_X, e_X)` the ring, the coalgebra `π₀C_*(X; A)` of
  `coalg X` and its identification with `π₀` of `chains.obj X`), `π₀` of `chains.map f` is the
  underlying map of a morphism `K_X ⟶ K_Y` of flat cocommutative coalgebras over `R`. -/
  coalg_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (hX : (coalg X).Dom) (hY : (coalg Y).Dom)
    (KX KY : FlatCocommCoalgCat.{u, u} pi0Ring.ring)
    (eX : KX.obj → (chains.obj X).homotopyGroup 0)
    (eY : KY.obj → (chains.obj Y).homotopyGroup 0) :
    (⟨_, _, RingSpaceHomotopyModule.homotopyGroupMap (eqToHom (coalg_toModule X hX)) 0 ∘
        ((coalg X).get hX).pi0Equiv⟩ : Σ S : A.Pi0Ring, Σ K : FlatCocommCoalgCat.{u, u} S.ring,
          K.obj → (chains.obj X).homotopyGroup 0) = ⟨pi0Ring, KX, eX⟩ →
    (⟨_, _, RingSpaceHomotopyModule.homotopyGroupMap (eqToHom (coalg_toModule Y hY)) 0 ∘
        ((coalg Y).get hY).pi0Equiv⟩ : Σ S : A.Pi0Ring, Σ K : FlatCocommCoalgCat.{u, u} S.ring,
          K.obj → (chains.obj Y).homotopyGroup 0) = ⟨pi0Ring, KY, eY⟩ →
    ∃ g : KX ⟶ KY, ∀ x : KX.obj, eY (g.hom.toCoalgHom x) =
      RingSpaceHomotopyModule.homotopyGroupMap (chains.map f) 0 (eX x)
  /-- The counit at the point: `ε : π₀C_*(∗; A) → π₀A` is bijective (`C_*(∗; A) = A`, whose
  coalgebra is `π₀A` itself); with `coalg_natural` at the collapse `X → ∗`, the counit of
  `C_*(X; A)` is `π₀` of the collapse read through `ε`. -/
  counit_point (h : (coalg (TopCat.of PUnit)).Dom) :
    Function.Bijective (Coalgebra.counit (R := ((coalg (TopCat.of PUnit)).get h).pi0Ring.ring)
      (A := ((coalg (TopCat.of PUnit)).get h).coalg.obj))

end EInfinityRingSpace

namespace FormalGroup

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [Algebra A B]

/-- `x +_F y = F(x, y) = Σ_d a_d x^{d₀} y^{d₁}`, a finite sum for `x`, `y` nilpotent (else `0`).
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered.
Catalogue: ht-def-quillen-formal-group-spf-a-0-cp-of-an-even-periodic-ring-spe. -/
def evalNilpotent (F : FormalGroup A) (x y : B) : B :=
  ∑ᶠ d : Fin 2 →₀ ℕ, algebraMap A B (MvPowerSeries.coeff d F.toPowerSeries) * (x ^ d 0 * y ^ d 1)

set_option linter.unusedVariables false in
/-- The nilpotent elements `n(B)` of an `A`-algebra `B`, to carry the operation `+_F`.
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered.
Catalogue: ht-def-quillen-formal-group-spf-a-0-cp-of-an-even-periodic-ring-spe. -/
def NilpotentPoint (F : FormalGroup A) (B : Type v) [CommRing B] : Type v :=
  {x : B // IsNilpotent x}

/-- `x +_F y = F(x, y)` on `n(B)`; it is nilpotent since `F` has no constant term.
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered.
Catalogue: ht-def-quillen-formal-group-spf-a-0-cp-of-an-even-periodic-ring-spe. -/
instance (F : FormalGroup A) : Add (F.NilpotentPoint B) where
  add x y := ⟨F.evalNilpotent x.1 y.1, by
    rw [← mem_nilradical]
    refine finsum_induction (· ∈ nilradical B) (zero_mem _) (fun _ _ => add_mem) fun d => ?_
    by_cases h0 : d 0 = 0
    · by_cases h1 : d 1 = 0
      · have hd : d = 0 := by
          ext i
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, h0, Finsupp.coe_zero, Pi.zero_apply]
          · simp only [Fin.mk_one, Fin.isValue, h1, Finsupp.coe_zero, Pi.zero_apply]
        simp only [hd, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, F.zero_constantCoeff,
          map_zero, Fin.isValue, Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one, zero_mem]
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _
          (mem_nilradical.2 y.2) _ (Nat.pos_of_ne_zero h1)))
    · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _
        (mem_nilradical.2 x.2) _ (Nat.pos_of_ne_zero h0)))⟩

/-- `0 = ⟨0, _⟩` on `n(B)`, the unit of `+_F` (`F(x, 0) = x = F(0, x)`).
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered.
Catalogue: ht-def-quillen-formal-group-spf-a-0-cp-of-an-even-periodic-ring-spe. -/
instance instZeroNilpotentPoint (F : FormalGroup A) : Zero (F.NilpotentPoint B) :=
  ⟨⟨0, IsNilpotent.zero⟩⟩

/-- `(n(B), +_F, 0)` is a monoid: `F(0, x) = x = F(x, 0)` and `F(F(x, y), z) = F(x, F(y, z))`,
Mathlib's `FormalGroup.zero_add`, `add_zero` and `assoc` evaluated at nilpotents (through
`x +_F y = MvPowerSeries.eval₂ (algebraMap A B) ![x, y] F` for `B` discrete, proved in place).
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered.
Catalogue: ht-def-quillen-formal-group-spf-a-0-cp-of-an-even-periodic-ring-spe. -/
instance instAddMonoidNilpotentPoint (F : FormalGroup A) : AddMonoid (F.NilpotentPoint B) :=
  have key : ∀ [UniformSpace A] [DiscreteUniformity A] [UniformSpace B] [DiscreteUniformity B]
      {x y : B}, IsNilpotent x → IsNilpotent y →
        F.evalNilpotent x y = MvPowerSeries.eval₂ (algebraMap A B) ![x, y] F.toPowerSeries := by
    intro _ _ _ _ x y hx hy
    have ha : MvPowerSeries.HasEval ![x, y] := ⟨fun s => by
      fin_cases s
      exacts [hx.isTopologicallyNilpotent, hy.isTopologicallyNilpotent],
      by simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    have hfin : Function.support (fun d : Fin 2 →₀ ℕ => algebraMap A B
        (MvPowerSeries.coeff d F.toPowerSeries) * (x ^ d 0 * y ^ d 1)) ⊆
          ↑(Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n + m)) := by
      intro d hd
      rw [Finset.coe_Iic, Set.mem_Iic, Finsupp.le_iff]
      intro i _
      by_contra hi
      rw [not_le, Finsupp.coe_equivFunOnFinite_symm] at hi
      refine hd ?_
      dsimp only
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue] at hi
        rw [pow_eq_zero_of_le (by omega) hn, zero_mul, mul_zero]
      · simp only [Fin.mk_one, Fin.isValue] at hi
        rw [pow_eq_zero_of_le (by omega) hm, mul_zero, mul_zero]
    rw [evalNilpotent, finsum_eq_sum_of_support_subset _ hfin]
    refine HasSum.unique (hasSum_sum_of_ne_finset_zero fun d hd => ?_)
      ((MvPowerSeries.hasSum_eval₂ continuous_of_discreteTopology ha F.toPowerSeries).congr_fun
        fun d => ?_)
    · exact Function.notMem_support.1 fun h => hd (hfin h)
    · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      rfl
  { zero_add := fun x => by
      let _ : UniformSpace A := ⊥
      let _ : UniformSpace B := ⊥
      have hb : MvPowerSeries.HasEval ![x.1] :=
        ⟨fun s => by fin_cases s; exact x.2.isTopologicallyNilpotent,
          by simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
      have h := congrArg (MvPowerSeries.eval₂ (algebraMap A B) ![x.1])
        (F.zero_add (PowerSeries.HasSubst.X (0 : Fin 1)))
      rw [MvPowerSeries.eval₂_subst MvPowerSeries.HasSubst.zero_X hb, MvPowerSeries.eval₂_X] at h
      refine Subtype.ext ((key IsNilpotent.zero x.2).trans (Eq.trans ?_ h))
      congr 1
      funext s
      fin_cases s
      · exact (show MvPowerSeries.eval₂ (algebraMap A B) ![x.1] 0 = 0 by
          rw [← MvPolynomial.coe_zero, MvPowerSeries.eval₂_coe, MvPolynomial.eval₂_zero]).symm
      · exact (MvPowerSeries.eval₂_X (algebraMap A B) ![x.1] 0).symm
    add_zero := fun x => by
      let _ : UniformSpace A := ⊥
      let _ : UniformSpace B := ⊥
      have hb : MvPowerSeries.HasEval ![x.1] :=
        ⟨fun s => by fin_cases s; exact x.2.isTopologicallyNilpotent,
          by simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
      have h := congrArg (MvPowerSeries.eval₂ (algebraMap A B) ![x.1])
        (F.add_zero (PowerSeries.HasSubst.X (0 : Fin 1)))
      rw [MvPowerSeries.eval₂_subst MvPowerSeries.HasSubst.X_zero hb, MvPowerSeries.eval₂_X] at h
      refine Subtype.ext ((key x.2 IsNilpotent.zero).trans (Eq.trans ?_ h))
      congr 1
      funext s
      fin_cases s
      · exact (MvPowerSeries.eval₂_X (algebraMap A B) ![x.1] 0).symm
      · exact (show MvPowerSeries.eval₂ (algebraMap A B) ![x.1] 0 = 0 by
          rw [← MvPolynomial.coe_zero, MvPowerSeries.eval₂_coe, MvPolynomial.eval₂_zero]).symm
    add_assoc := fun x y z => by
      let _ : UniformSpace A := ⊥
      let _ : UniformSpace B := ⊥
      have hb : MvPowerSeries.HasEval ![x.1, y.1, z.1] := ⟨fun s => by
        fin_cases s
        exacts [x.2.isTopologicallyNilpotent, y.2.isTopologicallyNilpotent,
          z.2.isTopologicallyNilpotent], by simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
      have h := congrArg (MvPowerSeries.eval₂ (algebraMap A B) ![x.1, y.1, z.1]) F.assoc
      rw [MvPowerSeries.eval₂_subst (MvPowerSeries.HasSubst.cons_subst_zero_left 0 1 2
          F.zero_constantCoeff) hb,
        MvPowerSeries.eval₂_subst (MvPowerSeries.HasSubst.cons_subst_zero_right 0 1 2
          F.zero_constantCoeff) hb] at h
      have hxy : MvPowerSeries.eval₂ (algebraMap A B) ![x.1, y.1, z.1]
          (F.toPowerSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1]) = (x + y).1 := by
        rw [MvPowerSeries.eval₂_subst MvPowerSeries.HasSubst.X_X hb]
        refine Eq.trans ?_ (key x.2 y.2).symm
        congr 1
        funext s
        fin_cases s <;> exact MvPowerSeries.eval₂_X (algebraMap A B) _ _
      have hyz : MvPowerSeries.eval₂ (algebraMap A B) ![x.1, y.1, z.1]
          (F.toPowerSeries.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]) = (y + z).1 := by
        rw [MvPowerSeries.eval₂_subst MvPowerSeries.HasSubst.X_X hb]
        refine Eq.trans ?_ (key y.2 z.2).symm
        congr 1
        funext s
        fin_cases s <;> exact MvPowerSeries.eval₂_X (algebraMap A B) _ _
      refine Subtype.ext ((key (x + y).2 z.2).trans (Eq.trans ?_
        (h.trans (Eq.trans ?_ (key x.2 (y + z).2).symm))))
      · congr 1
        funext s
        fin_cases s
        · exact hxy.symm
        · exact (MvPowerSeries.eval₂_X (algebraMap A B) ![x.1, y.1, z.1] 2).symm
      · congr 1
        funext s
        fin_cases s
        · exact MvPowerSeries.eval₂_X (algebraMap A B) ![x.1, y.1, z.1] 0
        · exact hyz
    nsmul := nsmulRec }

/-- `(n(B), +_F, 0)` is a commutative monoid when `F` is commutative, `F(x, y) = F(y, x)`
(Mathlib's `FormalGroup.comm'` evaluated at nilpotents, through `MvPowerSeries.eval₂`).
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered.
Catalogue: ht-def-quillen-formal-group-spf-a-0-cp-of-an-even-periodic-ring-spe. -/
instance instAddCommMonoidNilpotentPoint (F : FormalGroup A) [F.IsComm] :
    AddCommMonoid (F.NilpotentPoint B) where
  add_comm x y := by
    let _ : UniformSpace A := ⊥
    let _ : UniformSpace B := ⊥
    have key : ∀ {x y : B}, IsNilpotent x → IsNilpotent y →
        F.evalNilpotent x y = MvPowerSeries.eval₂ (algebraMap A B) ![x, y] F.toPowerSeries := by
      intro x y hx hy
      have ha : MvPowerSeries.HasEval ![x, y] := ⟨fun s => by
        fin_cases s
        exacts [hx.isTopologicallyNilpotent, hy.isTopologicallyNilpotent],
        by simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      have hfin : Function.support (fun d : Fin 2 →₀ ℕ => algebraMap A B
          (MvPowerSeries.coeff d F.toPowerSeries) * (x ^ d 0 * y ^ d 1)) ⊆
            ↑(Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n + m)) := by
        intro d hd
        rw [Finset.coe_Iic, Set.mem_Iic, Finsupp.le_iff]
        intro i _
        by_contra hi
        rw [not_le, Finsupp.coe_equivFunOnFinite_symm] at hi
        refine hd ?_
        dsimp only
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue] at hi
          rw [pow_eq_zero_of_le (by omega) hn, zero_mul, mul_zero]
        · simp only [Fin.mk_one, Fin.isValue] at hi
          rw [pow_eq_zero_of_le (by omega) hm, mul_zero, mul_zero]
      rw [evalNilpotent, finsum_eq_sum_of_support_subset _ hfin]
      refine HasSum.unique (hasSum_sum_of_ne_finset_zero fun d hd => ?_)
        ((MvPowerSeries.hasSum_eval₂ continuous_of_discreteTopology ha F.toPowerSeries).congr_fun
          fun d => ?_)
      · exact Function.notMem_support.1 fun h => hd (hfin h)
      · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        rfl
    have hb : MvPowerSeries.HasEval ![x.1, y.1] := ⟨fun s => by
      fin_cases s
      exacts [x.2.isTopologicallyNilpotent, y.2.isTopologicallyNilpotent],
      by simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
    have h := congrArg (MvPowerSeries.eval₂ (algebraMap A B) ![x.1, y.1])
      (F.comm' (f := MvPowerSeries.X (0 : Fin 2)) (g := MvPowerSeries.X 1)
        (PowerSeries.HasSubst.X 0) (PowerSeries.HasSubst.X 1))
    rw [MvPowerSeries.eval₂_subst MvPowerSeries.HasSubst.X_X hb,
      MvPowerSeries.eval₂_subst MvPowerSeries.HasSubst.X_X hb] at h
    refine Subtype.ext ((key x.2 y.2).trans (Eq.trans ?_
      (h.trans (Eq.trans ?_ (key y.2 x.2).symm)))) <;>
    · congr 1
      funext s
      fin_cases s <;> first
        | exact (MvPowerSeries.eval₂_X (algebraMap A B) _ _).symm
        | exact MvPowerSeries.eval₂_X (algebraMap A B) _ _

/-- The *formal group (functor) of `F`*, `B ↦ (n(B), +_F)` on commutative `A`-algebras, with
values in monoids; an algebra map `f` acts on nilpotents and preserves `+_F`,
`f(x +_F y) = f(x) +_F f(y)` (both sides are `MvPowerSeries.eval₂` of `F`, `B` discrete).
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered.
Catalogue: ht-def-quillen-formal-group-spf-a-0-cp-of-an-even-periodic-ring-spe. -/
def nilpotentPointFunctor (F : FormalGroup A) : CommAlgCat.{v} A ⥤ AddMonCat.{v} where
  obj B := AddMonCat.of (F.NilpotentPoint B)
  map {B C} f := AddMonCat.ofHom
    { toFun := fun x => ⟨f.hom x.1, x.2.map f.hom⟩
      map_zero' := Subtype.ext (map_zero f.hom)
      map_add' := fun x y => Subtype.ext (by
        let _ : UniformSpace A := ⊥
        have key : ∀ (D : CommAlgCat.{v} A) [UniformSpace D] [DiscreteUniformity D] {x y : D},
            IsNilpotent x → IsNilpotent y → F.evalNilpotent x y =
              MvPowerSeries.eval₂ (algebraMap A D) ![x, y] F.toPowerSeries := by
          intro D _ _ x y hx hy
          have ha : MvPowerSeries.HasEval ![x, y] := ⟨fun s => by
            fin_cases s
            exacts [hx.isTopologicallyNilpotent, hy.isTopologicallyNilpotent],
            by simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
          obtain ⟨n, hn⟩ := hx
          obtain ⟨m, hm⟩ := hy
          have hfin : Function.support (fun d : Fin 2 →₀ ℕ => algebraMap A D
              (MvPowerSeries.coeff d F.toPowerSeries) * (x ^ d 0 * y ^ d 1)) ⊆
                ↑(Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n + m)) := by
            intro d hd
            rw [Finset.coe_Iic, Set.mem_Iic, Finsupp.le_iff]
            intro i _
            by_contra hi
            rw [not_le, Finsupp.coe_equivFunOnFinite_symm] at hi
            refine hd ?_
            dsimp only
            fin_cases i
            · simp only [Fin.zero_eta, Fin.isValue] at hi
              rw [pow_eq_zero_of_le (by omega) hn, zero_mul, mul_zero]
            · simp only [Fin.mk_one, Fin.isValue] at hi
              rw [pow_eq_zero_of_le (by omega) hm, mul_zero, mul_zero]
          rw [evalNilpotent, finsum_eq_sum_of_support_subset _ hfin]
          refine HasSum.unique (hasSum_sum_of_ne_finset_zero fun d hd => ?_)
            ((MvPowerSeries.hasSum_eval₂ continuous_of_discreteTopology ha
              F.toPowerSeries).congr_fun fun d => ?_)
          · exact Function.notMem_support.1 fun h => hd (hfin h)
          · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
            rfl
        let _ : UniformSpace B := ⊥
        let _ : UniformSpace C := ⊥
        have ha : MvPowerSeries.HasEval ![x.1, y.1] := ⟨fun s => by
          fin_cases s
          exacts [x.2.isTopologicallyNilpotent, y.2.isTopologicallyNilpotent],
          by simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
        change f.hom (F.evalNilpotent x.1 y.1) = F.evalNilpotent (f.hom x.1) (f.hom y.1)
        rw [key B x.2 y.2, key C (x.2.map f.hom) (y.2.map f.hom)]
        have h := congrFun (MvPowerSeries.comp_eval₂ (φ := algebraMap A B)
          continuous_of_discreteTopology ha
          (ε := (f.hom : B →+* C)) continuous_of_discreteTopology) F.toPowerSeries
        rw [Function.comp_apply, RingHom.coe_coe] at h
        rw [h, AlgHom.comp_algebraMap_of_tower]
        congr 1
        funext s
        fin_cases s <;> rfl) }
  map_id _ := rfl
  map_comp _ _ := rfl

end FormalGroup
