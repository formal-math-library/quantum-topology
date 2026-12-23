import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.Sanity
import Canon.AlgebraicTopology.Chromatic.Height.Sanity
import Canon.AlgebraicTopology.Chromatic.Landweber
import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup.Sanity
import Canon.Lemmas.ComplementaryLemmas.FormalHeight.CoordinateLaw
import Canon.Lemmas.ComplementaryLemmas.Landweber.NodalLine
import Canon.Models.FurtherNotions.PeriodicCohomology.Elliptic
import Canon.Models.FurtherNotions.PeriodicCohomology.NotElliptic

noncomputable section

universe u

open CategoryTheory Opposite TopPair TensorProduct

namespace MultiplicativeCohomologyTheory

variable (T : MultiplicativeCohomologyTheory.{u})

attribute [local instance] coeffModule

/-- Agreement: base change along the identity of `A⁰(∗)` gives back `Aⁿ(X)`,
`A⁰(∗) ⊗_{A⁰(∗)} Aⁿ(X) ≅ Aⁿ(X)`. -/
theorem nonempty_baseChange_id_equiv (n : ℤ) (X : TopCat.{u}) :
    Nonempty ((T.baseChange (RingHom.id (T.H 0 (TopCat.of PUnit))) n).obj (op X) ≃ₗ[T.H 0
      (TopCat.of PUnit)] T.H n X) :=
  ⟨TensorProduct.lid _ _⟩

end MultiplicativeCohomologyTheory

namespace LandweberSanity

open TopCat ComplementaryLemmas MultiplicativeCohomologyTheory

open FormalGroup (FGL)

variable {T : MultiplicativeCohomologyTheory.{u}}
  {μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
    infiniteComplexProjectiveSpace.{u}} {Q : T.ClassicalQuillenFormalGroup μ}
  {F F' : FGL (T.H 0 (TopCat.of PUnit))}

attribute [local instance] coeffModule

/-- The base change of a formal group law along the identity is the law itself. -/
theorem baseChange_id_obj {R : Type u} [CommRing R] (F : FGL R) :
    (FGL.baseChange (RingHom.id R)).obj F = F := by
  have ext : ∀ A B : FGL R, A.toFormalGroup = B.toFormalGroup → A = B := by
    rintro ⟨a, _⟩ ⟨b, _⟩ rfl
    rfl
  exact ext _ _ (FormalGroup.ext (by
    change (F.toFormalGroup.map (RingHom.id _)).toPowerSeries = F.toFormalGroup.toPowerSeries
    simp))

/-- The map that the law `F` of `MP` assigns to a base change of `F` along `φ` is `φ`. -/
theorem formalGroupTheory_baseChange (hF : IsBordismLaw Q F) {R : Type u} [CommRing R]
    (φ : T.H 0 (TopCat.of PUnit) →+* R) (n : ℤ) :
    formalGroupTheory hF ((FGL.baseChange φ).obj F) n = T.baseChange φ n :=
  congrArg (T.baseChange · n) ((hF.existsUnique R _).unique
    (hF.existsUnique R ((FGL.baseChange φ).obj F)).exists.choose_spec rfl)

/-- `MP` is the theory `A_F` of the universal law `F` over `MP(∗)`: `A_Fⁿ(X) ≅ Tⁿ(X)`. -/
theorem nonempty_formalGroupTheory_universal (hF : IsBordismLaw Q F) (n : ℤ) (X : TopCat.{u}) :
    Nonempty ((formalGroupTheory hF F n).obj (op X) ≃ₗ[T.H 0 (TopCat.of PUnit)] T.H n X) := by
  have h := formalGroupTheory_baseChange hF (RingHom.id _) n
  rw [baseChange_id_obj] at h
  rw [h]
  exact ⟨TensorProduct.lid _ _⟩

/-- The empty space: `A_Gⁿ(∅) = R ⊗_{T⁰(∗)} Tⁿ(∅) = 0`, because `Tⁿ(∅) = 0` by the additivity of
`T` over the empty family. -/
theorem subsingleton_formalGroupTheory_empty (hF : IsBordismLaw Q F)
    {R : Type u} [CommRing R] (G : FGL R) (n : ℤ) :
    Subsingleton ((formalGroupTheory hF G n).obj (op (TopCat.of PEmpty.{u + 1}))) := by
  let X : PEmpty.{u + 1} → TopCat.{u} := fun i => i.elim
  have : IsEmpty (TopCat.of (Σ i, X i)) := ⟨fun x => x.1.elim⟩
  have : IsEmpty (TopCat.of PEmpty.{u + 1}) := ⟨fun x => x.elim⟩
  have hs : Subsingleton ((incl.op ⋙ T.A n).obj (op (TopCat.of (Σ i, X i)))) :=
    ⟨fun a b => (T.additive n PEmpty X).1 (funext fun i => i.elim)⟩
  have e := ((incl.op ⋙ T.A n).mapIso (TopCat.isoOfHomeo Homeomorph.empty :
    TopCat.of PEmpty.{u + 1} ≅ TopCat.of (Σ i, X i)).op).addCommGroupIsoToAddEquiv
  have h₀ : Subsingleton (T.H n (TopCat.of PEmpty.{u + 1})) := e.toEquiv.symm.subsingleton
  let _ := (hF.existsUnique R G).exists.choose.toAlgebra
  suffices h : ∀ z : R ⊗[T.H 0 (TopCat.of PUnit)] T.H n (TopCat.of PEmpty.{u + 1}), z = 0 from
    ⟨fun a b => (h a).trans (h b).symm⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul r x => rw [Subsingleton.elim x 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- The laws of `MP` in two coordinates have isomorphic base changes along every ring map. -/
theorem nonempty_iso_baseChange (hF : IsBordismLaw Q F) (hF' : IsBordismLaw Q F')
    {R : Type u} [CommRing R] (φ : T.H 0 (TopCat.of PUnit) →+* R) :
    Nonempty (FormalGroup.Iso ((FGL.baseChange φ).obj F).toFormalGroup
      ((FGL.baseChange φ).obj F').toFormalGroup) :=
  (hF.hasCoordinateLaw.baseChange (CommRingCat.ofHom φ)).nonempty_iso
    (hF'.hasCoordinateLaw.baseChange (CommRingCat.ofHom φ))

/-- The choice of a coordinate of `MP` does no harm: in another coordinate the theory of `G` is the
theory of a law that is isomorphic to `G`. -/
theorem exists_formalGroupTheory_eq (hF : IsBordismLaw Q F) (hF' : IsBordismLaw Q F')
    {R : Type u} [CommRing R] (G : FGL R) : ∃ G' : FGL R,
      Nonempty (FormalGroup.Iso G'.toFormalGroup G.toFormalGroup) ∧
        ∀ n, formalGroupTheory hF' G n = formalGroupTheory hF G' n := by
  obtain ⟨φ, rfl, -⟩ := hF'.existsUnique R G
  exact ⟨(FGL.baseChange φ).obj F, nonempty_iso_baseChange hF hF' φ, fun n =>
    (formalGroupTheory_baseChange hF' φ n).trans (formalGroupTheory_baseChange hF φ n).symm⟩

/-- The automorphism `Xᵢ ↦ Xᵢ - cᵢ` of `ℤ[X₀, X₁, …]`. -/
def shiftEquiv (c : ℕ → ℤ) : MvPolynomial ℕ ℤ ≃+* MvPolynomial ℕ ℤ :=
  RingEquiv.ofRingHom
    (MvPolynomial.eval₂Hom MvPolynomial.C fun i => MvPolynomial.X i - MvPolynomial.C (c i))
    (MvPolynomial.eval₂Hom MvPolynomial.C fun i => MvPolynomial.X i + MvPolynomial.C (c i))
    (by apply MvPolynomial.ringHom_ext <;> intro i <;> simp)
    (by apply MvPolynomial.ringHom_ext <;> intro i <;> simp)

section Twist

variable {L : Type u} [CommRing L] {E : FGL L}

/-- An automorphism of its ring turns a universal law into a universal law. -/
theorem existsUnique_baseChange_twist
    (hE : ∀ (S : Type u) [CommRing S] (G : FGL S), ∃! φ, (FGL.baseChange φ).obj E = G)
    (α : L ≃+* L) (S : Type u) [CommRing S] (G : FGL S) :
    ∃! φ, (FGL.baseChange φ).obj ((FGL.baseChange α.toRingHom).obj E) = G := by
  obtain ⟨φ, h, hu⟩ := hE S G
  refine ⟨φ.comp α.symm.toRingHom, ?_, fun ψ hψ => ?_⟩
  · change (FGL.baseChange ((φ.comp α.symm.toRingHom).comp α.toRingHom)).obj E = G
    have h1 : (φ.comp α.symm.toRingHom).comp α.toRingHom = φ := by ext; simp
    rw [h1, h]
  · rw [← hu (ψ.comp α.toRingHom) hψ]
    ext
    simp

/-- Over `ℤ[t₁, t₂, …]` the twisted universal law may go to any law `G'` along the map that takes
the universal law to `G`. -/
theorem exists_twist (e : L ≃+* MvPolynomial ℕ ℤ)
    (hE : ∀ (S : Type u) [CommRing S] (G : FGL S), ∃! φ, (FGL.baseChange φ).obj E = G)
    {S : Type u} [CommRing S] (hS : Function.Surjective (Int.cast : ℤ → S)) (G G' : FGL S) :
    ∃ (α : L ≃+* L) (φ : L →+* S), (FGL.baseChange φ).obj E = G ∧
      (FGL.baseChange φ).obj ((FGL.baseChange α.toRingHom).obj E) = G' := by
  obtain ⟨φ, h, -⟩ := hE S G
  obtain ⟨φ', h', -⟩ := hE S G'
  choose c hc using fun i => hS (φ (e.symm (.X i)) - φ' (e.symm (.X i)))
  let α : L ≃+* L := (e.trans (shiftEquiv c)).trans e.symm
  refine ⟨α, φ, h, ?_⟩
  change (FGL.baseChange (φ.comp α.toRingHom)).obj E = G'
  have key : (φ.comp α.toRingHom).comp e.symm.toRingHom = φ'.comp e.symm.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      simp [α, shiftEquiv, hc]
  have key' : φ.comp α.toRingHom = φ' := by
    ext x
    simpa using DFunLike.congr_fun key (e x)
  rw [key', h']

end Twist

/-- The multiplicative and the additive law over `𝔽₂` have different heights. -/
theorem not_hasHeightAtLeast_iff :
    ¬ ((FGL.HeightSanity.gm (ULift.{u} (ZMod 2))).HasHeightAtLeast 2 2 ↔
      (FGL.HeightSanity.ga (ULift.{u} (ZMod 2))).HasHeightAtLeast 2 2) := by
  have h2 : ((2 : ℕ) : ULift.{u} (ZMod 2)) = 0 := ULift.down_injective (ZMod.natCast_self 2)
  exact fun h => FGL.HeightSanity.gm_not_hasHeightAtLeast_two 2 _ rfl h2
    (h.2 ((FGL.HeightSanity.ga_hasHeightAtLeast_iff 2 _ rfl two_ne_zero).2 h2))

/-- Not every universal law over the coefficients of `MP` is the law of `MP`: an automorphism of
`MP(∗) ≅ ℤ[t₁, t₂, …]` makes of it a universal law whose classifying map for the additive law over
`𝔽₂` is the one that the law of `MP` has for the multiplicative law. -/
theorem exists_universal_not_isBordismLaw (hF : IsBordismLaw Q F)
    (e : T.H 0 (TopCat.of PUnit) ≃+* MvPolynomial ℕ ℤ) :
    ∃ F' : FGL (T.H 0 (TopCat.of PUnit)),
      (∀ (S : Type u) [CommRing S] (G : FGL S), ∃! φ, (FGL.baseChange φ).obj F' = G) ∧
        ¬ IsBordismLaw Q F' := by
  obtain ⟨α, φ, h, h'⟩ := exists_twist e hF.existsUnique (S := ULift.{u} (ZMod 2))
    (fun x => (ZMod.intCast_surjective x.down).imp fun _ h => ULift.down_injective h)
    (FGL.HeightSanity.gm _) (FGL.HeightSanity.ga _)
  refine ⟨_, existsUnique_baseChange_twist hF.existsUnique α, fun hF' => ?_⟩
  have hiff := (hF.hasCoordinateLaw.baseChange (CommRingCat.ofHom φ)).hasHeightAtLeast_iff
    (hF'.hasCoordinateLaw.baseChange (CommRingCat.ofHom φ)) 2 2
  rw [CommRingCat.hom_ofHom, h, h'] at hiff
  exact not_hasHeightAtLeast_iff hiff

end LandweberSanity

namespace FormalGroup.FGL

/-- Degenerate case: every formal group law over the zero ring is Landweber-exact. -/
theorem isLandweberFlat_of_subsingleton {R : Type u} [CommRing R] [Subsingleton R] (G : FGL R) :
    G.IsLandweberFlat := by
  intro L _ F _ φ _
  have : Subsingleton (CoordinateChangeRing R) := subsingleton_of_zero_eq_one (by
    rw [← map_zero (algebraMap R (CoordinateChangeRing R)),
      ← map_one (algebraMap R (CoordinateChangeRing R)), Subsingleton.elim (0 : R) 1])
  let _i := φ.toAlgebra
  exact (inferInstance : Module.Flat L (CoordinateChangeRing R))

/-- `R[b₀^{±1}, b₁, …]` is nonzero when `R` is: evaluation at `b₀ = 1`, `bᵢ = 0` extends to it. -/
theorem nontrivial_coordinateChangeRing {R : Type u} [CommRing R] [Nontrivial R] :
    Nontrivial (CoordinateChangeRing R) := by
  let ev : MvPolynomial ℕ R →+* R := MvPolynomial.eval fun _ => 1
  have hu : IsUnit (ev (MvPolynomial.X 0)) := by simp [ev]
  exact (IsLocalization.Away.lift (S := CoordinateChangeRing R) (MvPolynomial.X 0) hu
    ).domain_nontrivial

end FormalGroup.FGL

namespace ComplementaryLemmas

/-- Degenerate case: over the zero ring every formal group is Landweber-exact, as the empty scheme
is flat over the moduli stack of formal groups. -/
theorem isLandweberExactGroup_of_subsingleton {R : CommRingCat.{u}} [Subsingleton R]
    (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) : IsLandweberExactGroup G :=
  ⟨∅, Subsingleton.elim _ _, fun _ h => h.elim⟩

/-- The additive formal group of a line bundle on a nodal cubic is Landweber-exact. -/
theorem isLandweberExactGroup_nodalSections : IsLandweberExactGroup
    (Landweber.nilpotentHomFunctor (.of Landweber.nodalFunctions) Landweber.nodalSections) :=
  Landweber.isLandweberExactGroup_nodal.1

/-- This formal group has no coordinate over the whole cubic. -/
theorem not_hasCoordinateLaw_nodalSections (F) : ¬ HasCoordinateLaw (𝟙 _)
    (Landweber.nilpotentHomFunctor (.of Landweber.nodalFunctions) Landweber.nodalSections) F :=
  Landweber.isLandweberExactGroup_nodal.2 F

end ComplementaryLemmas

section FiniteCW

/-- A finite discrete space is a finite CW complex (only `0`-cells). -/
theorem finiteCW_of_discrete (X : TopCat.{u}) [DiscreteTopology X] [Finite X] :
    ∃ _ : Topology.CWComplex (Set.univ : Set X), Topology.RelCWComplex.Finite (Set.univ : Set X) :=
  ⟨Topology.CWComplex.ofDiscreteTopology,
    { eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨1, fun n hn => by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact (inferInstance : IsEmpty PEmpty.{u + 1})⟩
      finite_cell := fun n => by
        cases n with
        | zero => exact (inferInstance : Finite (Set.univ : Set X))
        | succ m => exact (inferInstance : Finite PEmpty.{u + 1}) }⟩

end FiniteCW

namespace EllipticCohomologyTheory

open TopCat AlgebraicGeometry MonoidalCategory QuillenFormalGroupSanity

variable {μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
  infiniteComplexProjectiveSpace.{u}} (T : EllipticCohomologyTheory μ)

/-- Elliptic cohomology over a nonzero ring does not vanish in degree `-2`, so it is not an ordinary
cohomology theory. -/
theorem nontrivial_coeff_neg_two [Nontrivial T.R] : Nontrivial (T.A.self.coeff (-2)) := by
  have := T.weaklyPeriodic.1
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h₀ : Subsingleton (T.A.coeff 0) := (Module.Invertible.linearEquiv (T.A.coeff 0)
    (T.A.self.coeff (-2))).symm.toEquiv.subsingleton
  exact not_subsingleton T.R T.coeffIso.commRingCatIsoToRingEquiv.symm.toEquiv.subsingleton

/-- The formal group of an elliptic cohomology theory has only the unit over a field `K`, however
many points the curve has over `K`. -/
theorem subsingleton_formalGroup_of_field (K : Type u) [Field K] [Algebra (T.A.coeff 0) K] :
    Subsingleton (T.formalGroup.toFunctor.obj (.of (T.A.coeff 0) K)) := by
  let e := (T.formalIso.app (.of (T.A.coeff 0) K)).groupIsoToMulEquiv
  have : Subsingleton (T.E.formalPoints (Over.mk (Spec.map (T.coeffIso.inv ≫
      CommRingCat.ofHom (algebraMap (T.A.coeff 0) K))))) :=
    ⟨fun x y => Subtype.ext ((EllipticCurve.formalPoints_field_eq_one T.E K _ x).trans
      (EllipticCurve.formalPoints_field_eq_one T.E K _ y).symm)⟩
  exact @Equiv.subsingleton _ _ e.symm.toEquiv this

/-- Degenerate case: the zero theory is the elliptic cohomology theory of the empty curve over the
zero ring, for the Segre multiplication of `ℂP^∞`. -/
def zero : EllipticCohomologyTheory segreMap.{0} :=
  have h (n : ℤ) : Subsingleton (zeroTheory.{0}.coeff n) := inferInstanceAs (Subsingleton PUnit)
  have hM (M : Type) [AddCommGroup M] [Module (zeroTheory.{0}.coeff 0) M] : Subsingleton M :=
    Module.subsingleton (zeroTheory.{0}.coeff 0) M
  have hE (X) : Subsingleton
      (EllipticCurve.formalGroup ⟨_, EllipticCurve.isEllipticCurve_zeroRing.{0}⟩ |>.obj X) :=
    ⟨fun x y => Subtype.ext (SemiCartesianMonoidalCategory.toUnit_unique x.1 y.1)⟩
  { R := .of PUnit
    E := ⟨_, EllipticCurve.isEllipticCurve_zeroRing⟩
    A := zeroTheory
    isEven := zeroTheory_isEvenPeriodic.1
    weaklyPeriodic := ⟨⟨fun _ _ _ => (hM _).elim _ _, fun _ => ⟨0, (h 0).elim _ _⟩⟩,
      fun n => have := hM (zeroTheory.{0}.self.coeff (-2) ⊗[zeroTheory.{0}.coeff 0]
          zeroTheory.{0}.self.coeff n)
        have := hM (zeroTheory.{0}.self.coeff (-2 + n))
        ⟨LinearEquiv.ofSubsingleton _ _, fun _ _ => (h _).elim _ _⟩⟩
    coeffIso := ({ toFun := fun _ => PUnit.unit
                   invFun := fun _ => 0
                   left_inv := fun _ => (h 0).elim _ _
                   right_inv := fun _ => rfl
                   map_mul' := fun _ _ => rfl
                   map_add' := fun _ _ => rfl } :
      zeroTheory.{0}.coeff 0 ≃+* PUnit.{1}).toCommRingCatIso
    formalGroup := zeroQuillenSegre
    formalIso := NatIso.ofComponents (fun B => MulEquiv.toGrpIso
        { toFun := fun _ => 1
          invFun := fun _ => 1
          left_inv := fun _ => (hE _).elim _ _
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }) (fun _ => by ext; rfl) }

open ComplementaryLemmas in
/-- Every elliptic curve over `ℚ` with a Weierstrass equation has an elliptic cohomology theory,
namely periodic rational cohomology. -/
theorem exists_of_weierstrassCurve (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (T : EllipticCohomologyTheory segreMap.{0}) (h : T.R = .of ℚ),
      h ▸ T.E = WeierstrassPoints.ellipticCurve W :=
  ⟨PeriodicCohomology.ellipticTheory W, rfl, rfl⟩

open ComplementaryLemmas PeriodicCohomology in
/-- Even and weakly periodic theories are not elliptic for every curve over their coefficients: the
formal group of singular cohomology twisted by the Möbius bundle has no coordinate, that of a
Weierstrass curve has one. -/
theorem ne_ellipticCurve_of_eq_mobius (T : EllipticCohomologyTheory segreMap.{0})
    (hA : T.A = mobius.theory) (W : WeierstrassCurve T.R) [W.IsElliptic] :
    T.E ≠ WeierstrassPoints.ellipticCurve W :=
  ne_ellipticCurve_mobius T hA W

end EllipticCohomologyTheory

namespace LandweberExactTheory

open TopCat ComplementaryLemmas LandweberSanity

attribute [local instance] MultiplicativeCohomologyTheory.coeffModule

variable {T : MultiplicativeCohomologyTheory.{u}}
  {μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
    infiniteComplexProjectiveSpace.{u}} {Q : T.ClassicalQuillenFormalGroup μ}
  {F : FormalGroup.FGL (T.H 0 (TopCat.of PUnit))} (hF : IsBordismLaw Q F)

/-- Satisfiability: `MP` itself is a Landweber-exact theory of its universal law `F`, through the
natural isomorphism `Tⁿ(X) ≅ T⁰(∗) ⊗_{T⁰(∗)} Tⁿ(X) = A_Fⁿ(X)` (`TensorProduct.lid`). -/
theorem nonempty_self (hG : F.IsLandweberFlat) : Nonempty (LandweberExactTheory hF F hG) := by
  have e : ∀ n, incl.op ⋙ T.A n ≅
      MultiplicativeCohomologyTheory.formalGroupTheory hF F n ⋙
        forget₂ (ModuleCat _) AddCommGrpCat := by
    intro n
    have h := formalGroupTheory_baseChange hF (RingHom.id _) n
    rw [baseChange_id_obj] at h
    rw [h]
    exact NatIso.ofComponents (fun X => (TensorProduct.lid (T.H 0 (TopCat.of PUnit))
      (T.H n X.unop)).symm.toAddEquiv.toAddCommGrpIso) (fun f => by ext x; rfl)
  exact ⟨{ toCohomologyTheory := T.toCohomologyTheory
           iso := fun n => Functor.isoWhiskerLeft _ (e n) }⟩

/-- Degenerate case: over the zero ring the zero theory is a Landweber-exact theory of any `G`
(both `Aⁿ(X)` and `R ⊗_{T⁰(∗)} Tⁿ(X)` vanish). -/
theorem nonempty_of_subsingleton {R : Type u} [CommRing R] [Subsingleton R]
    (G : FormalGroup.FGL R) (hG : G.IsLandweberFlat) :
    Nonempty (LandweberExactTheory hF G hG) := by
  have e : ∀ n, incl.op ⋙ QuillenFormalGroupSanity.zeroTheory.A n ≅
      MultiplicativeCohomologyTheory.formalGroupTheory hF G n ⋙
        forget₂ (ModuleCat R) AddCommGrpCat := fun n =>
    NatIso.ofComponents
      (fun X =>
        have : Subsingleton ((MultiplicativeCohomologyTheory.formalGroupTheory hF G n).obj X) :=
          Module.subsingleton R _
        { hom := AddCommGrpCat.ofHom 0
          inv := AddCommGrpCat.ofHom 0
          hom_inv_id := by ext; exact Subsingleton.elim (α := PUnit) _ _
          inv_hom_id := by ext; exact @Subsingleton.elim _ this _ _ })
      (fun {_ Y} _ => by
        have : Subsingleton ((MultiplicativeCohomologyTheory.formalGroupTheory hF G n).obj Y) :=
          Module.subsingleton R _
        ext x
        exact @Subsingleton.elim _ this _ _)
  exact ⟨{ toCohomologyTheory := QuillenFormalGroupSanity.zeroTheory.toCohomologyTheory
           iso := fun n => Functor.isoWhiskerLeft _ (e n) }⟩

end LandweberExactTheory
