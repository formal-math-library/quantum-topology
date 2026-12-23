import Canon.AlgebraicGeometry.Spectral.Cospectrum
import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.Corepresented
import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.DiscreteMaps
import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.SourceEquivalence
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.FlatCoalgebra
import Canon.Lemmas.Topology.WeakHomotopyEquivContractible
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.Coalgebra.TensorProduct

universe u

open CategoryTheory TensorProduct Coalgebra

namespace EInfinityRingSpace

open ComplementaryLemmas.EInfinityRing

variable {P : Operad.EInfinityPair.{u}}

/-- `Spét(A)(B)` is a space, not a set: it carries the compact-open topology of the maps from the
cofibrant replacement of `A` to `B`. -/
theorem spet_obj_isInducing (A B : EInfinityRingSpace P) :
    Topology.IsInducing (fun f : (spet A).obj B =>
      Hom.toContinuousMap (f : Hom (cofibrantReplacement A).ring B)) := ⟨rfl⟩

/-- The cofibrant replacement `Q A → A` is an equivalence. -/
theorem isEquivalence_proj (A : EInfinityRingSpace P) :
    (cofibrantReplacement A).proj.IsEquivalence :=
  (cofibrantReplacement A).isPiBijective_proj

/-- `Spét A` carries equivalences of `E∞`-rings to weak homotopy equivalences. -/
theorem spet_map_isWeakHomotopyEquiv (A : EInfinityRingSpace P) {B C : EInfinityRingSpace P}
    (g : B ⟶ C) (hg : Hom.IsEquivalence g) : ((spet A).map g).hom.IsWeakHomotopyEquiv :=
  isPiBijective_postcomp hg

/-- An equivalence `A → A'` of `E∞`-rings gives weak homotopy equivalences
`Spét(A')(B) → Spét(A)(B)`, by composition. -/
theorem spet_precomp_isWeakHomotopyEquiv {A A' : EInfinityRingSpace P} {w : Hom A A'}
    (hw : w.IsEquivalence) (B : EInfinityRingSpace P) :
    ∃ e : C((spet A').obj B, (spet A).obj B), e.IsWeakHomotopyEquiv ∧
      ∀ f, e f = Hom.comp f (cofibrantReplacementMap w).hom :=
  ⟨precomp (cofibrantReplacementMap w).hom B, isPiBijective_precomp hw B, fun _ => rfl⟩

/-- `Spec A` carries equivalences of `E∞`-algebras over `R` to weak homotopy equivalences. -/
theorem spec_map_isWeakHomotopyEquiv {R : EInfinityRingSpace P} (A : Under R) {B C : Under R}
    (g : B ⟶ C) (hg : Hom.IsEquivalence g.right) : ((spec A).map g).hom.IsWeakHomotopyEquiv :=
  isPiBijective_spec_map hg

/-- An equivalence `A → A'` of `E∞`-algebras over `R` gives weak homotopy equivalences
`Spec(A')(B) → Spec(A)(B)`, by composition. -/
theorem spec_precomp_isWeakHomotopyEquiv {R : EInfinityRingSpace P} {A A' : Under R} {w : A ⟶ A'}
    (hw : Hom.IsEquivalence w.right) (B : Under R) :
    ∃ e : C((spec A').obj B, (spec A).obj B), e.IsWeakHomotopyEquiv ∧
      ∀ f, (e f).1 = (Hom.comp f.1.1 (cofibrantReplacementMap w.right).hom, f.1.2) :=
  ⟨specPrecomp w B, isPiBijective_specPrecomp hw B, fun _ => rfl⟩

/-- Degenerate case: `Spét(A)(0)` of the zero ring is a single point. -/
theorem spet_obj_zero (A : EInfinityRingSpace P) :
    Subsingleton ((spet A).obj (ofCommRing P PUnit)) ∧
      Nonempty ((spet A).obj (ofCommRing P PUnit)) :=
  ⟨⟨fun _ _ => hom_ext fun _ => rfl⟩,
    ⟨⟨ContinuousMap.const _ PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩⟩⟩

/-- The real numbers with their usual topology are equivalent to the zero ring, so every `E∞`-ring
has a map to them in the `∞`-category of `E∞`-rings; there is no strict map from the field with two
elements. -/
theorem spet_obj_real {P : Operad.EInfinityPair.{0}} :
    (∀ A : EInfinityRingSpace P, Nonempty ((spet A).obj (ofTopologicalRing P ℝ))) ∧
      IsEmpty (Hom (ofCommRing P (ZMod 2)) (ofTopologicalRing P ℝ)) := by
  have : ContractibleSpace (ofTopologicalRing P ℝ).carrier :=
    inferInstanceAs (ContractibleSpace ℝ)
  have : ContractibleSpace (ofCommRing P PUnit.{1}).carrier :=
    inferInstanceAs (ContractibleSpace PUnit.{1})
  refine ⟨fun A => ?_, isEmpty_hom_real P⟩
  let g : ofTopologicalRing P ℝ ⟶ ofCommRing P PUnit.{1} :=
    (⟨.const _ PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩ : Hom _ _)
  have hg := spet_map_isWeakHomotopyEquiv A g
    (ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace _)
  obtain ⟨x⟩ := (spet_obj_zero A).2
  obtain ⟨y, -⟩ := hg.1.2 (.mk x)
  induction y with | mk y => exact ⟨y⟩

/-- On ordinary commutative rings `Spét R` is the usual functor `S ↦ Hom(R, S)`. -/
theorem spet_obj_ofCommRing (R S : Type u) [CommRing R] [CommRing S] :
    ∃ e : (R →+* S) ≃ (spet (ofCommRing P R)).obj (ofCommRing P S), ∀ φ,
      e φ = Hom.comp (ofCommRingMap P φ) (cofibrantReplacement (ofCommRing P R)).proj :=
  ⟨.ofBijective _ (bijective_ofCommRingMap_comp_proj R S), fun _ => rfl⟩

/-- Test (discrete case): `Spét(ℤ)(S)`, the ring maps `ℤ → S`, is a single point. -/
theorem spet_int_obj (S : Type u) [CommRing S] :
    Subsingleton ((spet (ofCommRing P (ULift.{u} ℤ))).obj (ofCommRing P S)) ∧
      Nonempty ((spet (ofCommRing P (ULift.{u} ℤ))).obj (ofCommRing P S)) := by
  obtain ⟨e, -⟩ := spet_obj_ofCommRing (P := P) (ULift.{u} ℤ) S
  let f : (ULift.{u} ℤ →+* S) ≃ (ℤ →+* S) :=
    { toFun := fun φ => φ.comp ULift.ringEquiv.symm.toRingHom
      invFun := fun φ => φ.comp ULift.ringEquiv.toRingHom
      left_inv := fun φ => RingHom.ext fun _ => rfl
      right_inv := fun φ => RingHom.ext fun _ => rfl }
  exact ⟨(f.symm.trans e).symm.subsingleton, ⟨e (f.symm (Int.castRingHom S))⟩⟩

/-- On ordinary commutative algebras over `R`, `Spec A` is the usual functor `B ↦ Hom_R(A, B)`. -/
theorem spec_obj_ofCommRing (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] :
    ∃ e : (A →ₐ[R] B) ≃
      (spec (Under.mk (ofCommRingMap P (algebraMap R A) : ofCommRing P R ⟶ ofCommRing P A))).obj
        (Under.mk (ofCommRingMap P (algebraMap R B) : ofCommRing P R ⟶ ofCommRing P B)),
      ∀ φ, (e φ).1.1 =
        Hom.comp (ofCommRingMap P φ.toRingHom) (cofibrantReplacement (ofCommRing P A)).proj := by
  have : DiscreteTopology (ofCommRing P B).carrier := ⟨rfl⟩
  let ι : ofCommRing P R ⟶ ofCommRing P A := ofCommRingMap P (algebraMap R A)
  let j : ofCommRing P R ⟶ ofCommRing P B := ofCommRingMap P (algebraMap R B)
  let q := (cofibrantReplacement (ofCommRing P R)).proj
  have hp (p : C(unitInterval, Hom (cofibrantReplacement (ofCommRing P R)).ring (ofCommRing P B)))
      (s t : unitInterval) : p s = p t := hom_ext fun y => PreconnectedSpace.constant inferInstance
    ((continuous_eval_const y).comp (continuous_induced_dom.comp p.continuous))
  have hι (φ : A →+* B) : (Hom.comp (ofCommRingMap P φ)
      (cofibrantReplacement (ofCommRing P A)).proj).comp (cofibrantReplacementMap ι).hom =
        Hom.comp (ofCommRingMap P (φ.comp (algebraMap R A))) q :=
    hom_ext fun y => congrArg φ ((cofibrantReplacementMap ι).proj_hom y)
  let F (φ : A →ₐ[R] B) : (spec (Under.mk ι)).obj (Under.mk j) :=
    ⟨(Hom.comp (ofCommRingMap P φ.toRingHom) (cofibrantReplacement (ofCommRing P A)).proj,
      .const _ (Hom.comp j q)), ((hι φ.toRingHom).trans
        (congrArg (fun g => Hom.comp (ofCommRingMap P g) q) φ.comp_algebraMap)).symm, rfl⟩
  refine ⟨.ofBijective F ⟨fun φ ψ h => AlgHom.coe_ringHom_injective
    ((bijective_ofCommRingMap_comp_proj A B).1 (congrArg (fun f => f.1.1) h)), fun f => ?_⟩,
      fun φ => rfl⟩
  obtain ⟨φ, hφ⟩ := (bijective_ofCommRingMap_comp_proj A B).2 f.1.1
  have h : φ.comp (algebraMap R A) = algebraMap R B :=
    (bijective_ofCommRingMap_comp_proj (P := P) R B).1 <| (hι φ).symm.trans <|
      (congrArg (fun g => Hom.comp g (cofibrantReplacementMap ι).hom) hφ).trans <|
        f.2.1.symm.trans ((hp f.1.2 0 1).trans f.2.2)
  exact ⟨{ φ with commutes' := DFunLike.congr_fun h }, Subtype.ext (Prod.ext hφ
    (ContinuousMap.ext fun t => f.2.2.symm.trans (hp f.1.2 1 t)))⟩

/-- `Spec(R)` of the base, `R` as an algebra over itself, is contractible (`Map_{CAlg_R}(R, B)` is
the space of paths ending at `ι_B`): it is path-connected. -/
theorem spec_initial_pathConnected (R : EInfinityRingSpace P) (B : Under R) :
    PathConnectedSpace ((spec (Under.mk (𝟙 R))).obj B) := by
  let x₀ : Hom (cofibrantReplacement R).ring B.right := Hom.comp B.hom (cofibrantReplacement R).proj
  have hid (f : Hom (cofibrantReplacement R).ring B.right) :
      f.comp (cofibrantReplacementMap (𝟙 R : R ⟶ R)).hom = f :=
    congrArg f.comp (cofibrantReplacementMap_id R)
  let b : (spec (Under.mk (𝟙 R))).obj B := ⟨(x₀, ContinuousMap.const _ x₀), (hid x₀).symm, rfl⟩
  have : Nonempty ((spec (Under.mk (𝟙 R))).obj B) := ⟨b⟩
  refine PathConnectedSpace.mk ⟨b⟩ fun x y => ?_
  suffices h : ∀ x : (spec (Under.mk (𝟙 R))).obj B, Joined x b from (h x).trans (h y).symm
  intro x
  obtain ⟨⟨f, p⟩, h0, h1⟩ := x
  let σ : unitInterval → unitInterval → unitInterval := fun t s =>
    unitInterval.symm (unitInterval.symm t * unitInterval.symm s)
  have hm : Continuous fun q : unitInterval × unitInterval => q.1 * q.2 :=
    continuous_induced_rng.2 ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
  have hσ : Continuous fun q : unitInterval × unitInterval => σ q.1 q.2 :=
    unitInterval.continuous_symm.comp (hm.comp (Continuous.prodMk
      (unitInterval.continuous_symm.comp continuous_fst)
      (unitInterval.continuous_symm.comp continuous_snd)))
  let γ : C(unitInterval, C(unitInterval, Hom (cofibrantReplacement R).ring B.right)) :=
    ContinuousMap.curry ⟨fun q => p (σ q.1 q.2), p.continuous.comp hσ⟩
  refine ⟨⟨⟨fun t => ⟨(p t, γ t), ?_, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · exact (congrArg p (by simp [σ])).trans (hid (p t)).symm
  · change p (σ t 1) = x₀
    simpa [σ] using h1
  · exact Continuous.subtype_mk (p.continuous.prodMk γ.continuous) _
  · exact Subtype.ext (Prod.ext (h0.trans (hid f))
      (ContinuousMap.ext fun s => congrArg p (by simp [σ])))
  · exact Subtype.ext (Prod.ext h1
      (ContinuousMap.ext fun s => (congrArg p (by simp [σ])).trans h1))

/-- Yoneda: `Spec(A)(A)` contains the point `Q A → A` (with the constant path). -/
theorem spec_obj_self_nonempty {R : EInfinityRingSpace P} (A : Under R) :
    Nonempty ((spec A).obj A) :=
  ⟨⟨((cofibrantReplacement A.right).proj,
    ContinuousMap.const _ (Hom.comp A.hom (cofibrantReplacement R).proj)),
    hom_ext fun x => ((cofibrantReplacementMap A.hom).proj_hom x).symm, rfl⟩⟩

end EInfinityRingSpace

namespace AdicEInfinityAlgebra

open ComplementaryLemmas.EInfinityRing

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P}

/-- A point of `Spf(A)(B)` kills a power of every ideal of definition on `π₀`. -/
theorem formalSpectrum_exists_pow (A : AdicEInfinityAlgebra R) (B : Under R)
    (f : A.formalSpectrum.obj B) (I : Ideal A.pi0.ring) (hI : IsIdealOfDefinition I) :
    ∃ n : ℕ, ∀ x ∈ I ^ n, f.1.1.1.pi0Comp ((cofibrantReplacement A.ring).pi0Ring A.pi0) x =
      f.1.1.1.pi0Comp ((cofibrantReplacement A.ring).pi0Ring A.pi0) (0 : A.pi0.ring) := by
  let F : A.pi0.ring → ZerothHomotopy B.right.carrier :=
    f.1.1.1.pi0Comp ((cofibrantReplacement A.ring).pi0Ring A.pi0)
  have hF : IsLocallyConstant F := f.2
  have h := (hF.isOpen_fiber (F 0)).mem_nhds (show (0 : A.pi0.ring) ∈ {x | F x = F 0} from rfl)
  have key (s : Set A.pi0.ring) (hs : s ∈ nhds 0) : ∃ n : ℕ, ((I ^ n : Ideal _) : Set _) ⊆ s := by
    have e : _ = I.adicTopology := hI.2
    rw [e] at hs
    obtain ⟨n, -, hn⟩ := (Ideal.hasBasis_nhds_zero_adic I).mem_iff.mp hs
    exact ⟨n, hn⟩
  obtain ⟨n, hn⟩ := key _ h
  exact ⟨n, fun x hx => hn hx⟩

/-- If the topology on `π₀A` is discrete, `Spf(A) = Spec(A)`: every map lies in `Spf`. -/
theorem formalSpectrum_of_discrete (A : AdicEInfinityAlgebra R) [DiscreteTopology A.pi0.ring]
    (B : Under R) (f : (EInfinityRingSpace.spec (Under.mk A.unit)).obj B) :
    ∃ g : A.formalSpectrum.obj B, g.1 = f :=
  ⟨⟨f, IsLocallyConstant.of_discrete (X := A.pi0.ring) _⟩, rfl⟩

open EInfinityRingSpace in
/-- `Spf A` carries equivalences of `E∞`-algebras over `R` to weak homotopy equivalences. -/
theorem formalSpectrum_map_isWeakHomotopyEquiv (A : AdicEInfinityAlgebra R) {B C : Under R}
    (g : B ⟶ C) (hg : Hom.IsEquivalence g.right) :
    (A.formalSpectrum.map g).hom.IsWeakHomotopyEquiv := by
  let F := ((spec (Under.mk A.unit)).map g).hom
  let T (B : Under R) : Set ((spec (Under.mk A.unit)).obj B) := {f | IsLocallyConstant
    (X := A.pi0.ring) (f.1.1.pi0Comp ((cofibrantReplacement A.ring).pi0Ring A.pi0))}
  have hT : ∀ f ∈ T C, ∀ f', Joined f f' → f' ∈ T C := fun f hf f' ⟨γ⟩ => by
    refine (congrArg (IsLocallyConstant (X := A.pi0.ring)) (funext fun x => ?_)).mp hf
    simp only [EInfinityRingSpace.Hom.pi0Comp]
    generalize ((cofibrantReplacement A.ring).pi0Ring A.pi0).equiv x = q
    induction q with | mk q => ?_
    exact ZerothHomotopy.sound (γ.map (f := fun f => EInfinityRingSpace.Hom.toContinuousMap f.1.1 q)
      ((continuous_eval_const q).comp (continuous_induced_dom.comp continuous_spec_hom)))
  have hS : T B = F ⁻¹' T C := by
    ext f
    have h := EInfinityRingSpace.Hom.pi0Comp_comp g.right f.1.1
      ((cofibrantReplacement A.ring).pi0Ring A.pi0)
    exact ⟨fun hf => (congrArg (IsLocallyConstant (X := A.pi0.ring)) h).mpr (hf.comp _), fun hf =>
      IsLocallyConstant.desc (X := A.pi0.ring) _ _
        ((congrArg (IsLocallyConstant (X := A.pi0.ring)) h).mp hf) hg.1.1⟩
  have h : ∀ S, (hS : S = F ⁻¹' T C) → ContinuousMap.IsWeakHomotopyEquiv
      (⟨fun f => ⟨F f.1, hS.le f.2⟩, (F.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
        C(S, T C)) := by
    rintro _ rfl
    exact DeltaGeneratedQuillen.isPiBijective_restrictPreimage
      (isPiBijective_spec_map (A := Under.mk A.unit) hg) hT
  exact h _ hS

/-- A ring map that kills a power of the ideal `I` is locally constant for the `I`-adic
topology. -/
theorem isLocallyConstant_adic {S T : Type*} [CommRing S] [CommRing T] (I : Ideal S) (φ : S →+* T)
    {n : ℕ} (h : I ^ n ≤ RingHom.ker φ) : @IsLocallyConstant S T I.adicTopology φ := by
  let _ := I.adicTopology
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (I.hasBasis_nhds_adic x).eventually_iff.2 ⟨n, trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  change φ (x + y) = φ x
  rw [map_add, RingHom.mem_ker.1 (h hy), add_zero]

/-- The ideal `(2)` of the integers is finitely generated. -/
theorem fg_two : (Ideal.span {2} : Ideal ℤ).FG := Submodule.fg_span_singleton 2

/-- The integers with the 2-adic topology. -/
noncomputable def twoAdic (P : Operad.EInfinityPair.{0}) :
    AdicEInfinityAlgebra (EInfinityRingSpace.ofCommRing P ℤ) where
  ring := EInfinityRingSpace.ofCommRing P ℤ
  pi0 := ComplementaryLemmas.EilenbergMacLane.pi0Ring P ℤ
  top := (Ideal.span {2} : Ideal ℤ).adicTopology
  isAdicTopology := ⟨(Ideal.span {2} : Ideal ℤ), fg_two, rfl⟩
  unit := EInfinityRingSpace.Hom.id _

open EInfinityRingSpace in
/-- The formal spectrum of the integers with the 2-adic topology is smaller than their spectrum: it
has no point over `ℤ`. It has one over `ℤ/4`. -/
theorem formalSpectrum_twoAdic (P : Operad.EInfinityPair.{0}) :
    IsEmpty ((twoAdic P).formalSpectrum.obj (Under.mk (𝟙 (ofCommRing P ℤ)))) ∧
      Nonempty ((twoAdic P).formalSpectrum.obj (Under.mk (Y := ofCommRing P (ZMod 4))
        (ofCommRingMap P (Int.castRingHom (ZMod 4))))) := by
  let E := cofibrantReplacement (ofCommRing P ℤ)
  refine ⟨⟨fun f => ?_⟩, ⟨specBasePoint _, ?_⟩⟩
  · obtain ⟨n, hn⟩ := formalSpectrum_exists_pow _ _ f (Ideal.span {2} : Ideal ℤ) ⟨fg_two, rfl⟩
    obtain ⟨φ, hφ⟩ := (bijective_ofCommRingMap_comp_proj (P := P) ℤ ℤ).2 f.1.1.1
    have h := hn (2 ^ n : ℤ) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self 2) n)
    rw [← hφ] at h
    have e (x : ℤ) := congrFun (E.pi0Comp_comp_proj (ofCommRingMap P φ)
      (ComplementaryLemmas.EilenbergMacLane.pi0Ring P ℤ)) x
    have h' : φ (2 ^ n) = φ 0 := (ComplementaryLemmas.EilenbergMacLane.componentsEquiv P ℤ).injective
      ((e (2 ^ n)).symm.trans (h.trans (e 0)))
    rw [eq_intCast φ, eq_intCast φ] at h'
    simp at h'
  · have h : (Ideal.span {2} : Ideal ℤ) ^ 2 ≤ RingHom.ker (Int.castRingHom (ZMod 4)) := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      rfl
    exact (congrArg (IsLocallyConstant (X := (twoAdic P).pi0.ring)) (E.pi0Comp_comp_proj _ _)).mpr
      (@IsLocallyConstant.comp _ _ _ (Ideal.adicTopology _) _ (isLocallyConstant_adic _ _ h)
        (ComplementaryLemmas.EilenbergMacLane.componentsEquiv P (ZMod 4)))

open EInfinityRingSpace in
/-- Not every point of the spectrum of an adic algebra is one of its formal spectrum. -/
theorem exists_formalSpectrum_isEmpty (P : Operad.EInfinityPair.{0}) :
    ∃ (R : EInfinityRingSpace P) (A : AdicEInfinityAlgebra R) (B : Under R),
      Nonempty ((spec (Under.mk A.unit)).obj B) ∧ IsEmpty (A.formalSpectrum.obj B) :=
  ⟨_, twoAdic P, Under.mk (𝟙 _), ⟨specBasePoint _⟩, (formalSpectrum_twoAdic P).1⟩

end AdicEInfinityAlgebra

namespace Coalgebra

variable (k : Type u) [CommRing k]

/-- Agreement (characterisation 1): the points of `cSpec(C)(S)`, Mathlib's grouplikes of the
base-change `S`-coalgebra `S ⊗[k] C`, are the `g` with the `k`-linear equations
`(id ⊗ ε) g = 1` in `S ⊗ k = S` and `(id ⊗ Δ) g = g · g` in `S ⊗ (C ⊗ C)`. -/
theorem cospectrum_iff_lTensor (C : Type u) [AddCommGroup C] [Module k C] [Coalgebra k C]
    (S : CommAlgCat.{u} k) (g : S ⊗[k] C) :
    (∃ x : (cospectrum k C).obj S, x.1 = g) ↔
      _root_.TensorProduct.rid k S ((counit (R := k) (A := C)).lTensor S g) = 1 ∧
      (comul (R := k) (A := C)).lTensor S g =
        (LinearMap.mul' k S).rTensor (C ⊗[k] C) (tensorTensorTensorComm k S C S C (g ⊗ₜ g)) := by
  let D := TensorProduct.AlgebraTensorModule.distribBaseChange k S C C
  have hs (s : S) (c : C) : s ⊗ₜ[k] c = s • ((1 : S) ⊗ₜ[k] c) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  have hε (y : S ⊗[k] C) :
      counit (R := S) y =
        _root_.TensorProduct.rid k S ((counit (R := k) (A := C)).lTensor S y) := by
    induction y using _root_.TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s c => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  have hΔ (y : S ⊗[k] C) : comul (R := S) y = D ((comul (R := k) (A := C)).lTensor S y) := by
    induction y using _root_.TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul s c =>
      rw [TensorProduct.comul_def, LinearMap.comp_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.lTensor_tmul]
      generalize comul (R := k) c = w
      induction w using _root_.TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero]
      | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
      | tmul c₁ c₂ =>
        simp only [D, CommSemiring.comul_apply, LinearEquiv.coe_coe,
          TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
          TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
        rw [hs s c₂, tmul_smul, smul_tmul']
        congr 1
        rw [smul_tmul', smul_eq_mul, mul_one]
  have hm (y z : S ⊗[k] C) : y ⊗ₜ[S] z =
      D ((LinearMap.mul' k S).rTensor (C ⊗[k] C) (tensorTensorTensorComm k S C S C (y ⊗ₜ z))) := by
    induction y using _root_.TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add y y' hy hy' => simp only [add_tmul, map_add, hy, hy']
    | tmul s c =>
      induction z using _root_.TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero]
      | add z z' hz hz' => simp only [tmul_add, map_add, hz, hz']
      | tmul s' c' =>
        simp only [D, tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
          TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
        rw [hs s' c', tmul_smul, smul_tmul']
        congr 1
        rw [smul_tmul', smul_eq_mul, mul_comm]
  constructor
  · rintro ⟨⟨x, h⟩, rfl⟩
    exact ⟨(hε x).symm.trans h.counit_eq_one,
      D.injective ((hΔ x).symm.trans (h.comul_eq_tmul_self.trans (hm x x)))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨g, (hε g).trans h1, (hΔ g).trans ((congrArg D h2).trans (hm g g).symm)⟩, rfl⟩

/-- `cSpec(k)` of the trivial coalgebra has at most one point over every `S`. -/
theorem cospectrum_self_subsingleton (S : CommAlgCat.{u} k) :
    Subsingleton ((cospectrum k k).obj S) := ⟨fun g g' => by
  have h (x : (cospectrum k k).obj S) : _root_.TensorProduct.rid k S x.1 = 1 := by
    have := ((cospectrum_iff_lTensor k k S x.1).1 ⟨x, rfl⟩).1
    change _root_.TensorProduct.rid k S ((LinearMap.id : k →ₗ[k] k).lTensor S x.1) = 1 at this
    rwa [LinearMap.lTensor_id, LinearMap.id_apply] at this
  exact GroupLike.ext ((_root_.TensorProduct.rid k S).injective ((h g).trans (h g').symm))⟩

/-- `cSpec(k)(S)` contains `1 ⊗ 1` (with the previous item: `cSpec(k) = ∗`). -/
theorem cospectrum_self_nonempty (S : CommAlgCat.{u} k) : Nonempty ((cospectrum k k).obj S) :=
  ((cospectrum_iff_lTensor k k S ((1 : S) ⊗ₜ (1 : k))).2 ⟨by simp, by simp⟩).elim
    fun x _ => ⟨x⟩

/-- Non-instance: `0` is never grouplike over a nonzero `S` (the counit condition). -/
theorem cospectrum_ne_zero (C : Type u) [AddCommGroup C] [Module k C] [Coalgebra k C]
    (S : CommAlgCat.{u} k) [Nontrivial S] (g : (cospectrum k C).obj S) : g.1 ≠ 0 := by
  intro h
  have := ((cospectrum_iff_lTensor k C S g.1).1 ⟨g, rfl⟩).1
  rw [h, map_zero, map_zero] at this
  exact zero_ne_one this

/-- Non-instance: `1 ⊗ (2, -1) ∈ ℤ ⊗ (ℤ × ℤ)` has counit `1` but is not grouplike. -/
theorem cospectrum_prod_not_mem :
    ¬ ∃ g : (cospectrum ℤ (ℤ × ℤ)).obj (CommAlgCat.of ℤ ℤ),
      g.1 = (1 : ℤ) ⊗ₜ ((2, -1) : ℤ × ℤ) := by
  rintro ⟨g, hg⟩
  have h2 := ((cospectrum_iff_lTensor ℤ (ℤ × ℤ) _ g.1).1 ⟨g, rfl⟩).2
  rw [hg] at h2
  have := congrArg (fun x => _root_.TensorProduct.rid ℤ ℤ ((_root_.TensorProduct.lift
    ((LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ))).lTensor ℤ x)) h2
  simp [Prod.comul_apply] at this

/-- `ρ` is the evaluation pairing: for the grouplike `1 ⊗ (1, 0)` of `ℤ ⊗ (ℤ × ℤ)`,
`ρ(g)(pr₁) = 1` and `ρ(g)(pr₂) = 0`. -/
theorem cospectrumToSpecDual_prod :
    ∃ g : (cospectrum ℤ (ℤ × ℤ)).obj (CommAlgCat.of ℤ ℤ),
      ((cospectrumToSpecDual ℤ (ℤ × ℤ)).app _ g).hom (WithConv.toConv (LinearMap.fst ℤ ℤ ℤ)) = 1 ∧
      ((cospectrumToSpecDual ℤ (ℤ × ℤ)).app _ g).hom
        (WithConv.toConv (LinearMap.snd ℤ ℤ ℤ)) = 0 := by
  obtain ⟨g, hg⟩ := (cospectrum_iff_lTensor ℤ (ℤ × ℤ) (CommAlgCat.of ℤ ℤ)
    ((1 : ℤ) ⊗ₜ ((1, 0) : ℤ × ℤ))).2 ⟨by simp [Prod.counit_apply], by simp [Prod.comul_apply]⟩
  refine ⟨g, ?_, ?_⟩
  · change _root_.TensorProduct.rid ℤ ℤ ((LinearMap.fst ℤ ℤ ℤ).lTensor ℤ g.1) = 1
    rw [hg]
    simp
  · change _root_.TensorProduct.rid ℤ ℤ ((LinearMap.snd ℤ ℤ ℤ).lTensor ℤ g.1) = 0
    rw [hg]
    simp

/-- Test (characterisation 1, `C = k`): `ρ : cSpec(k) → Spec(Hom(k, k))` is an isomorphism,
both sides being a point. -/
theorem cospectrumToSpecDual_self_isIso : IsIso (cospectrumToSpecDual k k) := by
  have hs (S : CommAlgCat.{u} k) :
      Subsingleton (CommAlgCat.of k (WithConv (k →ₗ[k] k)) ⟶ S) := ⟨fun f f' => by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro φ
    have : φ = algebraMap k _ (φ.ofConv 1) := by
      rw [Algebra.algebraMap_eq_smul_one]
      apply WithConv.ext
      apply LinearMap.ext
      intro x
      change φ.ofConv x = φ.ofConv 1 • x
      have h := φ.ofConv.map_smul x 1
      simp only [smul_eq_mul, mul_one] at h
      rw [h, smul_eq_mul, mul_comm]
    rw [this, AlgHom.commutes, AlgHom.commutes]⟩
  have (S : CommAlgCat.{u} k) : IsIso ((cospectrumToSpecDual k k).app S) := by
    rw [isIso_iff_bijective]
    refine ⟨fun g g' _ => (cospectrum_self_subsingleton k S).elim g g', fun f => ?_⟩
    obtain ⟨g⟩ := cospectrum_self_nonempty k S
    exact ⟨g, (hs S).elim _ _⟩
  exact NatIso.isIso_of_isIso_app _

end Coalgebra

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}}

/-- Agreement: `cSpec(C)` of a flat coalgebra over `R` is the cospectrum of `π₀C` over `π₀R`. -/
theorem flatCoalgebra_cospectrum_eq {R : EInfinityRingSpace P} (C : R.FlatCoalgebra) :
    C.cospectrum = Coalgebra.cospectrum C.pi0Ring.ring C.coalg.obj := rfl

/-- Non-instance: `0` is not a point of `cSpec(C)(S)` for nonzero `S`. -/
theorem flatCoalgebra_cospectrum_ne_zero {R : EInfinityRingSpace P} (C : R.FlatCoalgebra)
    (S : CommAlgCat.{u} C.pi0Ring.ring) [Nontrivial S] (g : C.cospectrum.obj S) : g.1 ≠ 0 :=
  Coalgebra.cospectrum_ne_zero _ _ S g

end EInfinityRingSpace
