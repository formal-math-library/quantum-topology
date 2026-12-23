/-
Tests for the maps induced by the quantum Frobenius on character varieties.
-/
import Canon.ChainFactorization.CharacterVariety
import Canon.ChainFactorization.ClassicalCharacterVariety.Sanity
import Canon.ChainFactorization.ClassicalFunctions.Sanity
import Canon.ChainFactorization.HamiltonianReduction.Sanity
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.DiagonalPoint
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.MapExists
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants
import Canon.Lemmas.QuantumGroup.ClassicalRepExamples
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiRRankOne
import Canon.Lemmas.ShortProofs.CharacterVariety.Descent
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Injective
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.TraceSLTwo

/-!
# Tests for the quantum Frobenius on character varieties

* the map of the surface with boundary exists at every root of unity of the kind of the source,
  has central values, is injective and unique, and so the map of the closed surface that it induces
  is unique; at any other `q` there is none;
* it takes the product of the commutators of the points to the quantum moment map;
* for `GL₁` with trivial braiding and one handle it sends the characters at `x`, `y` to the
  `ℓ`-th powers of the values at `b` and at the inverse of `a`;
* for a torus the map of the closed surface exists in every genus, and for `GL₁` and one handle
  the evaluation at the trivial representation is not that map;
* for every group and genus, semisimple ones included, the map of the closed surface exists and
  has central values, and for `SL₂` it sends the trace of a loop to the class of the trace of the
  matrix of that loop on the pulled back defining representation, which in positive genus is no
  scalar;
* for the sphere both maps are the isomorphisms `ℂ → ℂ`;
* for every group and genus the trace functions of words in the loops are invariant, their values
  are invariant classes and the condition defining the map of the closed surface is met on the
  algebra they generate; for `SL₂` and a positive genus these functions are not all scalars.
-/

noncomputable section

open CategoryTheory TensorProduct QuantumGroup QuantumGroup.ReductiveDatum AffineGroup

namespace ChainFactorization.CharacterVarietyTests

open ClassicalCharacterVariety

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The map exists for `q` of odd order prime to the symmetrizers, and its values are central. -/
theorem exists_isFrobeniusMap (hq : G.IsFrobeniusOrder q)
    (hD : D.qRoot ^ orderOf q = 1) :
    ∃ Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g,
      IsFrobeniusMap D g Fr ∧ Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g) :=
  exists_isFrobeniusMap_range_le_center hq hD

/-- Algebra maps out of `O(G)` that agree on coefficients are equal. -/
theorem algHom_ext_coeff {B : Type*} [Ring B] [Algebra ℂ B] {a b : ClassicalFunctions G →ₐ[ℂ] B}
    (h : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
      a (ClassicalFunctions.coeff V v φ) = b (ClassicalFunctions.coeff V v φ)) : a = b := by
  suffices hs : ∀ (x) (hx : x ∈ Hopf.FDRep.coeffSubalgebra (isGroupRep G)),
      x ∈ Hopf.FDRep.coeffSpan (isGroupRep G) → a ⟨x, hx⟩ = b ⟨x, hx⟩ from
    AlgHom.ext fun f => hs _ f.2 f.2
  intro x hx hx'
  induction hx' using Submodule.span_induction with
  | mem x hx'' =>
    obtain ⟨M, hM, v, φ, rfl⟩ := hx''
    have : Module.Finite ℂ (toClassicalRep G M hM).V := inferInstanceAs (Module.Finite ℂ M.V)
    exact h (toClassicalRep G M hM) v φ
  | zero => exact (map_zero a).trans (map_zero b).symm
  | add x y hx1 hy1 h h' =>
    exact ((map_add a (⟨x, hx1⟩ : ClassicalFunctions G) ⟨y, hy1⟩).trans
      (congrArg₂ (· + ·) (h hx1) (h' hy1))).trans
        (map_add b (⟨x, hx1⟩ : ClassicalFunctions G) ⟨y, hy1⟩).symm
  | smul c x hx1 h =>
    exact ((map_smul a c (⟨x, hx1⟩ : ClassicalFunctions G)).trans (congrArg (c • ·) (h hx1))).trans
      (map_smul b c (⟨x, hx1⟩ : ClassicalFunctions G)).symm

/-- There is only one map of the surface with boundary. -/
theorem isFrobeniusMap_unique
    {Fr Fr' : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
    (h : IsFrobeniusMap D g Fr) (h' : IsFrobeniusMap D g Fr') : Fr = Fr' := by
  classical
  obtain ⟨hq, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  have hi : ∀ i, Fr.comp (universalPoint (ClassicalFunctions G) g i).hom =
      Fr'.comp (universalPoint (ClassicalFunctions G) g i).hom := fun i =>
    algHom_ext_coeff fun V hV v φ => by
      rcases i with n | n
      · exact (h V hV n v φ).1.trans (h' V hV n v φ).1.symm
      · exact (h V hV n v φ).2.trans (h' V hV n v φ).2.symm
  exact PiTensorProduct.algHom_ext fun i => hi i

/-- There is only one map of the closed surface. -/
theorem isReducedFrobeniusMap_unique
    {FrS FrS' : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g}
    (h : IsReducedFrobeniusMap D g FrS) (h' : IsReducedFrobeniusMap D g FrS') : FrS = FrS' := by
  obtain ⟨Fr, hFr, h⟩ := h
  obtain ⟨Fr', hFr', h'⟩ := h'
  obtain rfl := isFrobeniusMap_unique hFr hFr'
  refine AlgHom.ext fun z => ?_
  obtain ⟨z, hz⟩ := z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (relationIdeal (ClassicalFunctions G) g) z
  exact Subtype.ext ((h f hz).trans (h' f hz).symm)

/-- Where Lusztig's `Fr` does not exist, as at `q = 1`, no map of the closed surface is induced by
it. -/
theorem not_isReducedFrobeniusMap (hq : ¬ G.IsFrobeniusOrder q)
    (FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g) :
    ¬ IsReducedFrobeniusMap D g FrS := by
  rintro ⟨Fr, ⟨h, -⟩, -⟩
  exact hq h

end General

/-- The map of the surface with boundary is an embedding. -/
theorem isFrobeniusMap_injective {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
    {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
    (h : IsFrobeniusMap D g Fr) : Function.Injective Fr :=
  ShortProofs.CharacterVariety.Model.injective_of_isFrobeniusMap h

section Torus

/-- For `GL₁` with trivial braiding and one handle the map sends the character at `x`, `y` to
the `ℓ`-th power of the values at `b`, respectively at the inverse of `a`. -/
theorem exists_isFrobeniusMap_torus (q : ℂˣ) (h1 : 1 < orderOf q) (h2 : Odd (orderOf q)) :
    ∃ Fr : FramedRing (ClassicalFunctions (torus ℤ)) 1 →ₐ[ℂ] moduliAlgebra (flatDatum q) 1,
      IsFrobeniusMap (flatDatum q) 1 Fr ∧
        ∀ χ : moduliAlgebra (flatDatum q) 1 →ₐ[ℂ] ℂ,
          (∀ (l : SurfaceLoop 1) (V : FreeLusztigRep (torus ℤ) ℂ q)
            (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)), χ (entriesOf (loopMatrix (flatDatum q) 1 l V) ξ)
              = ξ (V.obj.degreeScale fun x => (loopValue l x : ℂ))) →
          ∀ [Module.Finite ℂ (ClassicalRep.torusChar ℂ (1 : ℤ)).V]
            (v : (ClassicalRep.torusChar ℂ (1 : ℤ)).V)
            (φ : Module.Dual ℂ (ClassicalRep.torusChar ℂ (1 : ℤ)).V),
            χ (Fr ((universalPoint (ClassicalFunctions (torus ℤ)) 1 (.inl 0)).hom
                (ClassicalFunctions.coeff (ClassicalRep.torusChar ℂ (1 : ℤ)) v φ))) =
              (3 : ℂ) ^ orderOf q * φ v ∧
            χ (Fr ((universalPoint (ClassicalFunctions (torus ℤ)) 1 (.inr 0)).hom
                (ClassicalFunctions.coeff (ClassicalRep.torusChar ℂ (1 : ℤ)) v φ))) =
              ((2 : ℂ) ^ orderOf q)⁻¹ * φ v := by
  obtain ⟨Fr, hFr, -⟩ := exists_isFrobeniusMap (D := flatDatum q) (g := 1)
    ⟨h1, h2, fun i => i.elim0⟩ (pow_orderOf_eq_one q)
  refine ⟨Fr, hFr, fun χ hχ => ?_⟩
  intro _ v φ
  obtain ⟨hq, h⟩ := hFr
  have hmem : v ∈ IsQuantumFrobenius.pullbackWeight q (ClassicalRep.torusChar ℂ (1 : ℤ)).ρ
      (orderOf q • (1 : ℤ)) :=
    IsQuantumFrobenius.weightSpace_le_pullbackWeight _ _
      (envelopingAlgebra.mem_weightSpace.2 fun μ => envelopingAlgebra.torusRep_h ℂ _ μ v)
  constructor
  · refine ((congrArg χ (h _ ‹_› 0 v φ).1).trans (hχ _ _ _)).trans ?_
    refine ((congrArg φ (LusztigRep.degreeScale_of_mem _ _ hmem)).trans (map_smul φ _ v)).trans ?_
    simp [loopValue]
  · refine ((congrArg χ (h _ ‹_› 0 v φ).2).trans (hχ _ _ _)).trans ?_
    refine ((congrArg φ (LusztigRep.degreeScale_of_mem _ _ hmem)).trans (map_smul φ _ v)).trans ?_
    simp [loopValue]

/-- The evaluation at the trivial representation, followed by the scalars, is not the map. -/
theorem not_isFrobeniusMap_trivial (q : ℂˣ) (h1 : 1 < orderOf q) (h2 : Odd (orderOf q)) :
    ¬ IsFrobeniusMap (flatDatum q) 1 ((Algebra.ofId ℂ (moduliAlgebra (flatDatum q) 1)).comp
      (framedLift fun _ => (1 : AffineGroup.Points ℂ (ClassicalFunctions (torus ℤ)) ℂ))) := by
  intro h₀
  obtain ⟨Fr, hFr, H⟩ := exists_isFrobeniusMap_torus q h1 h2
  obtain rfl := isFrobeniusMap_unique hFr h₀
  obtain ⟨χ, hχ⟩ := exists_diagonalPoint (D := flatDatum q) (bicharacter_flatDatum q)
    (loopValue (g := 1)) loopValue_add loopValue_inv
  have : Module.Finite ℂ (ClassicalRep.torusChar ℂ (1 : ℤ)).V :=
    inferInstanceAs (Module.Finite ℂ ℂ)
  let v : (ClassicalRep.torusChar ℂ (1 : ℤ)).V := (1 : ℂ)
  let φ : Module.Dual ℂ (ClassicalRep.torusChar ℂ (1 : ℤ)).V := (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  obtain ⟨hx, -⟩ := H χ hχ v φ
  rw [AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.commutes] at hx
  have h := DFunLike.congr_fun (congrArg AffineGroup.Points.hom
    (map_framedLift_universalPoint (g := 1) (fun _ =>
      (1 : AffineGroup.Points ℂ (ClassicalFunctions (torus ℤ)) ℂ)) (.inl 0)))
    (ClassicalFunctions.coeff (ClassicalRep.torusChar ℂ (1 : ℤ)) v φ)
  have h3 : (1 : ℂ) = (3 : ℂ) ^ orderOf q := by
    have h' : φ v = 1 := rfl
    rw [h', mul_one] at hx
    refine Eq.trans ?_ hx
    refine Eq.trans ?_ h.symm
    symm
    change φ ((ClassicalRep.torusChar ℂ (1 : ℤ)).ρ 1 v) = 1
    rw [map_one]
    rfl
  have h4 : ((1 : ℕ) : ℂ) = ((3 ^ orderOf q : ℕ) : ℂ) := by push_cast; exact h3
  exact absurd (Nat.cast_injective h4) (Nat.ne_of_lt (Nat.one_lt_pow (by omega) (by omega)))

end Torus

section TorusReduced

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The points of a torus commute. -/
theorem points_torus_mul_comm {A : Type*} [CommRing A] [Algebra ℂ A]
    (a b : Points ℂ (ClassicalFunctions (torus Λ)) A) : a * b = b * a := by
  suffices h : (a * b).hom.toLinearMap = (b * a).hom.toLinearMap from
    Points.ext fun x => LinearMap.congr_fun h x
  refine LinearMap.ext_on (ClassicalFunctions.span_char (Λ := Λ)) ?_
  rintro _ ⟨x, rfl⟩
  simp [Points.mul_hom, (ClassicalFunctions.char_mul_and_grouplike x x).2.2, mul_comm]

/-- For a torus every tuple satisfies the relation of the closed surface. -/
theorem relationIdeal_torus (g : ℕ) :
    relationIdeal (ClassicalFunctions (torus Λ)) g = ⊥ := by
  refine Ideal.span_eq_bot.2 ?_
  rintro _ ⟨f, rfl⟩
  have h : commutatorProduct (universalPoint (ClassicalFunctions (torus Λ)) g) = 1 := by
    refine List.prod_eq_one fun c hc => ?_
    obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hc
    exact commutatorElement_eq_one_iff_mul_comm.2 (points_torus_mul_comm _ _)
  rw [momentMap, h, sub_eq_zero]
  exact Points.one_hom_apply f

open Coalgebra in
/-- The endomorphisms of a line are invariant. -/
theorem coadjointAction_line {H : Type*} [Ring H] [HopfAlgebra ℂ H]
    (ρ : H →ₐ[ℂ] Module.End ℂ ℂ) (h : H) (ξ : Module.Dual ℂ (Module.End ℂ ℂ)) :
    coadjointAction ρ h ξ = Coalgebra.counit (R := ℂ) h • ξ := by
  refine LinearMap.ext fun M => ?_
  have hM : M = M 1 • (1 : Module.End ℂ ℂ) := LinearMap.ext_ring (by simp)
  rw [coadjointAction_apply, hM, map_smul]
  have h1 : conjMap ρ h 1 = Coalgebra.counit (R := ℂ) h • 1 := by
    rw [conjMap_apply ρ _ _ _ (ℛ ℂ h).eq]
    simp only [mul_one, ← map_mul, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit,
      Algebra.algebraMap_eq_smul_one]
    rw [map_smul, map_one]
  rw [h1]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]

variable {q : ℂˣ} {D : RibbonDatum (torus Λ) ℂ q} {g : ℕ}

/-- For a torus the values of the map represent invariant classes. -/
theorem mem_invariantsModulo_torus
    {Fr : FramedRing (ClassicalFunctions (torus Λ)) g →ₐ[ℂ] moduliAlgebra D g}
    (h : IsFrobeniusMap D g Fr) (f : FramedRing (ClassicalFunctions (torus Λ)) g) :
    Submodule.Quotient.mk (Fr f) ∈ invariantsModulo D g := by
  classical
  obtain ⟨hq, h⟩ := h
  let S := HamiltonianReductionTests.invariantPreimage D g Fr
  -- an entry of a loop on a line is invariant
  have hline : ∀ (l : SurfaceLoop g) (x : Λ)
      (hV : Module.Finite ℂ (ClassicalRep.torusChar ℂ x).V),
      haveI := hV
      let W : FreeLusztigRep (torus Λ) ℂ q :=
        ⟨((ReductiveDatum.frobeniusPullback hq).obj (ClassicalRep.torusChar ℂ x)).obj, hV,
          Module.Free.of_divisionRing ℂ _⟩
      ∀ ξ : Module.Dual ℂ (Module.End ℂ W.obj.V),
        Submodule.Quotient.mk (entriesOf (loopMatrix D g l W) ξ) ∈ invariantsModulo D g := by
    intro l x hV W ξ
    obtain ⟨z, hz0, hinv⟩ := HamiltonianReductionTests.exists_ι_eq_entry
      (fun j : SurfaceLoop g × FreeLusztigRep (torus Λ) ℂ q => j.2.obj.ρ)
      (l, W) ξ fun a => coadjointAction_line _ a ξ
    have hz : entriesOf (loopMatrix D g l W) ξ = moduliAlgebra.mk D g (TensorAlgebra.ι ℂ z) :=
      (entriesOf_map _ _ _).trans (congrArg _ hz0)
    refine mk_mem_invariantsModulo_iff.2 fun a => ?_
    have key := (congrArg ((moduliAlgebra.action D g).act a) hz).trans
      ((HamiltonianReductionTests.act_mk_ι_eq _ _ z a (hinv a)).trans (congrArg _ hz.symm))
    exact (sub_eq_zero.2 key).symm ▸ zero_mem _
  have hgen : ∀ (i : Fin g ⊕ Fin g) (u : ClassicalFunctions (torus Λ)),
      (universalPoint (ClassicalFunctions (torus Λ)) g i).hom u ∈ S := by
    intro i u
    have hu : u ∈ Submodule.span ℂ (Set.range (ClassicalFunctions.char (Λ := Λ))) :=
      ClassicalFunctions.span_char (Λ := Λ) ▸ Submodule.mem_top
    refine Submodule.span_le (p := (Subalgebra.toSubmodule S).comap
      (universalPoint (ClassicalFunctions (torus Λ)) g i).hom.toLinearMap).2 ?_ hu
    rintro _ ⟨x, rfl⟩
    change Submodule.Quotient.mk (Fr _) ∈ invariantsModulo _ _
    rcases i with n | n
    · exact (h _ _ n _ _).1.symm ▸ hline _ x inferInstance _
    · exact (h _ _ n _ _).2.symm ▸ hline _ x inferInstance _
  suffices hf : f ∈ S from hf
  induction f using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    refine S.smul_mem ?_ r
    have hu : PiTensorProduct.tprod ℂ u = ∏ i, (universalPoint (ClassicalFunctions (torus Λ)) g i).hom (u i) := by
      simp only [universalPoint, Points.hom_of, PiTensorProduct.singleAlgHom_apply]
      rw [← PiTensorProduct.tprod_prod]
      congr 1
      funext j
      simp
    rw [hu]
    exact prod_mem fun i _ => hgen i (u i)
  | add a b ha hb => exact add_mem ha hb

/-- For a torus the map of the closed surface exists in every genus. -/
theorem exists_isReducedFrobeniusMap_torus (hq : (torus Λ).IsFrobeniusOrder q)
    (hD : D.qRoot ^ orderOf q = 1) :
    ∃ (Fr : FramedRing (ClassicalFunctions (torus Λ)) g →ₐ[ℂ] moduliAlgebra D g)
      (FrS : CoordinateRing (ClassicalFunctions (torus Λ)) g →ₐ[ℂ] quantumCharacterVariety D g),
      IsFrobeniusMap D g Fr ∧ IsReducedFrobeniusMap D g FrS := by
  obtain ⟨Fr, hFr, -⟩ := exists_isFrobeniusMap (D := D) (g := g) hq hD
  let φ : FramedRing (ClassicalFunctions (torus Λ)) g →ₐ[ℂ] quantumCharacterVariety D g :=
    HamiltonianReductionTests.classHom D g Fr (mem_invariantsModulo_torus hFr)
  let ψ : RepRing (ClassicalFunctions (torus Λ)) g →ₐ[ℂ] quantumCharacterVariety D g :=
    Ideal.Quotient.liftₐ _ φ fun a ha => by
      rw [relationIdeal_torus, Submodule.mem_bot] at ha
      rw [ha, map_zero]
  exact ⟨Fr, ψ.comp (Subalgebra.val _), hFr,
    Fr, hFr, fun f hf => rfl⟩

/-- For `GL₁` and one handle the value at the trivial representation is not the map of the
closed surface: the character at `x` does not go to `1`. -/
theorem not_isReducedFrobeniusMap_trivial (q : ℂˣ) (h1 : 1 < orderOf q) (h2 : Odd (orderOf q)) :
    ¬ IsReducedFrobeniusMap (flatDatum q) 1 ((Algebra.ofId ℂ (quantumCharacterVariety (flatDatum q) 1)).comp
      ((Representation.eval ⟨fun _ => 1, by simp [commutatorProduct]⟩).comp (Subalgebra.val (CoordinateRing (ClassicalFunctions (torus ℤ)) 1)))) := by
  rintro ⟨Fr, hFr, h⟩
  let ρ : Representation (ClassicalFunctions (torus ℤ)) 1 :=
    ⟨fun _ => 1, by simp [commutatorProduct]⟩
  obtain ⟨Fr', hFr', H⟩ := exists_isFrobeniusMap_torus q h1 h2
  obtain rfl := isFrobeniusMap_unique hFr hFr'
  obtain ⟨χ, hχ⟩ := exists_diagonalPoint (D := flatDatum q) (bicharacter_flatDatum q)
    (loopValue (g := 1)) loopValue_add loopValue_inv
  have : Module.Finite ℂ (ClassicalRep.torusChar ℂ (1 : ℤ)).V :=
    inferInstanceAs (Module.Finite ℂ ℂ)
  obtain ⟨hx, -⟩ := H χ hχ (ClassicalFunctions.unitVec 1) (ClassicalFunctions.unitForm 1)
  let f := (universalPoint (ClassicalFunctions (torus ℤ)) 1 (.inl 0)).hom
    (ClassicalFunctions.char (1 : ℤ))
  have hf : RepRing.mk _ 1 f ∈ CoordinateRing (ClassicalFunctions (torus ℤ)) 1 := by
    rw [coordinateRing_eq_top points_torus_mul_comm]
    exact Algebra.mem_top
  have he := h f hf
  have hv : ρ.eval (RepRing.mk _ 1 f) = 1 := by
    refine (DFunLike.congr_fun (congrArg Points.hom (Representation.map_eval_repPoint ρ (.inl 0)))
      (ClassicalFunctions.char (1 : ℤ))).trans ?_
    rw [show ρ.1 (.inl 0) = 1 from rfl, Points.one_hom_apply]
    exact (ClassicalFunctions.counit_coeff (ClassicalRep.torusChar ℂ (1 : ℤ)) (ClassicalFunctions.unitVec 1) (ClassicalFunctions.unitForm 1)).trans rfl
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.coe_val,
    show Representation.eval _ (RepRing.mk _ 1 f) = 1 from hv, map_one] at he
  replace he : (1 : moduliAlgebra (flatDatum q) 1) = Fr f := sub_eq_zero.1
    ((Submodule.mem_bot (moduliAlgebra (flatDatum q) 1)).1
      ((SetLike.ext_iff.1 (HamiltonianReductionTests.momentIdeal_eq_bot_torus (flatDatum q)) _).1
        ((Submodule.Quotient.eq _).1 he)))
  have h3 : (1 : ℂ) = (3 : ℂ) ^ orderOf q := by
    refine (map_one χ).symm.trans ((congrArg χ he).trans (hx.trans ?_))
    exact mul_one _
  have h4 : ((1 : ℕ) : ℂ) = ((3 ^ orderOf q : ℕ) : ℂ) := by push_cast; exact h3
  exact absurd (Nat.cast_injective h4) (Nat.ne_of_lt (Nat.one_lt_pow (by omega) (by omega)))

end TorusReduced

section Traces

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

open IsFrobeniusMap

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- At a root of the source's kind the values of every map of the surface are central. -/
theorem range_le_center {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
    (hFr : IsFrobeniusMap D g Fr) (hD : D.qRoot ^ orderOf q = 1) :
    Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g) := by
  obtain ⟨Fr', hFr', hc⟩ := exists_isFrobeniusMap (g := g) (id hFr).1 hD
  exact isFrobeniusMap_unique hFr' hFr ▸ hc

/-- The algebra of functions on `G ^ (2 g)` generated by the traces of words in the loops. -/
abbrev traceAlgebra (G : ReductiveDatum I Λ) (g : ℕ) :
    Subalgebra ℂ (FramedRing (ClassicalFunctions G) g) :=
  Algebra.adjoin ℂ {f | ∃ (V : ClassicalRep G ℂ) (_ : Module.Finite ℂ V.V),
    ∃ P ∈ loopWords G g, f = P.hom (characterFunction V)}

/-- The trace functions restrict to functions on the character variety. -/
theorem mk_mem_coordinateRing_of_mem_traceAlgebra
    {f : FramedRing (ClassicalFunctions G) g} (hf : f ∈ traceAlgebra G g) :
    RepRing.mk (ClassicalFunctions G) g f ∈ CoordinateRing (ClassicalFunctions G) g := by
  refine Algebra.adjoin_le
    (S := (CoordinateRing (ClassicalFunctions G) g).comap (RepRing.mk _ g)) ?_ hf
  rintro _ ⟨V, hV, P, hP, rfl⟩
  exact trace_mem_coordinateRing V hP

/-- Their values represent invariant classes, in every genus. -/
theorem mem_invariantsModulo_of_mem_traceAlgebra
    {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
    (hFr : IsFrobeniusMap D g Fr)
    {f : FramedRing (ClassicalFunctions G) g} (hf : f ∈ traceAlgebra G g) :
    Submodule.Quotient.mk (Fr f) ∈ invariantsModulo D g := by
  refine Algebra.adjoin_le (S := HamiltonianReductionTests.invariantPreimage D g Fr) ?_ hf
  rintro _ ⟨V, hV, P, hP, rfl⟩
  exact trace_mem_invariantsModulo V hFr hP

/-- The condition on the map of the closed surface is met on the algebra of the traces: `Fr`
descends there to invariant classes, and every map of the closed surface is given so on it. -/
theorem exists_map_traceAlgebra (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1) :
    ∃ (Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g)
      (φ : (traceAlgebra G g).map (RepRing.mk (ClassicalFunctions G) g) →ₐ[ℂ]
        quantumCharacterVariety D g),
      IsFrobeniusMap D g Fr ∧
      (∀ f (hf : f ∈ traceAlgebra G g),
        (φ ⟨_, f, hf, rfl⟩).1 = Submodule.Quotient.mk (Fr f)) ∧
      ∀ FrS, IsReducedFrobeniusMap D g FrS → ∀ f (hf : f ∈ traceAlgebra G g),
        FrS ⟨_, mk_mem_coordinateRing_of_mem_traceAlgebra hf⟩ = φ ⟨_, f, hf, rfl⟩ := by
  classical
  obtain ⟨Fr, hFr, -⟩ := exists_isFrobeniusMap (D := D) (g := g) hq hD
  let T := traceAlgebra G g
  have hN : ∀ f : T, Submodule.Quotient.mk ((Fr.comp T.val) f) ∈ invariantsModulo D g :=
    fun f => mem_invariantsModulo_of_mem_traceAlgebra hFr f.2
  let π : T →ₐ[ℂ] T.map (RepRing.mk (ClassicalFunctions G) g) :=
    ((RepRing.mk (ClassicalFunctions G) g).comp T.val).codRestrict _ fun f => ⟨f, f.2, rfl⟩
  have hπ : Function.Surjective π := by
    rintro ⟨_, f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  let Φ : T →ₐ[ℂ] quantumCharacterVariety D g :=
    HamiltonianReductionTests.classHom D g (Fr.comp T.val) hN
  have hker : ∀ a b : T, π a = π b → Φ a = Φ b := by
    intro a b h
    refine Subtype.ext ((Submodule.Quotient.eq _).2 ?_)
    have h' : (a : FramedRing (ClassicalFunctions G) g) - b ∈
        relationIdeal (ClassicalFunctions G) g :=
      Ideal.Quotient.eq.1 (congrArg Subtype.val h)
    simpa using map_relationIdeal_le hFr hD h'
  choose σ hσ using hπ
  let φ : T.map (RepRing.mk (ClassicalFunctions G) g) →ₐ[ℂ] quantumCharacterVariety D g :=
    { toFun := fun z => Φ (σ z)
      map_one' := (hker _ 1 (by rw [hσ, map_one])).trans (map_one Φ)
      map_mul' := fun a b =>
        (hker _ (σ a * σ b) (by rw [hσ, map_mul, hσ, hσ])).trans (map_mul Φ _ _)
      map_zero' := (hker _ 0 (by rw [hσ, map_zero])).trans (map_zero Φ)
      map_add' := fun a b =>
        (hker _ (σ a + σ b) (by rw [hσ, map_add, hσ, hσ])).trans (map_add Φ _ _)
      commutes' := fun c => (hker _ (algebraMap ℂ T c) (by rw [hσ, AlgHom.commutes])).trans
        (AlgHom.commutes Φ c) }
  have hφ : ∀ f (hf : f ∈ traceAlgebra G g),
      (φ ⟨_, f, hf, rfl⟩).1 = Submodule.Quotient.mk (Fr f) :=
    fun f hf => congrArg Subtype.val (hker _ ⟨f, hf⟩ (hσ _))
  refine ⟨Fr, φ, hFr, hφ, fun FrS hS f hf => ?_⟩
  obtain ⟨Fr', hFr', h⟩ := hS
  obtain rfl := isFrobeniusMap_unique hFr' hFr
  exact Subtype.ext ((h f _).trans (hφ f hf).symm)

/-- The trace at a generator goes to the trace of the matrix of its loop on the pull-back. -/
theorem apply_trace_universalPoint
    {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
    (hq : G.IsFrobeniusOrder q) (hFr : IsFrobeniusMap D g Fr) (V : ClassicalRep G ℂ)
    [Module.Finite ℂ V.V] (i : Fin g ⊕ Fin g) :
    Fr ((universalPoint (ClassicalFunctions G) g i).hom (characterFunction V)) =
      entriesOf (loopMatrix D g (loopOf i) (pullFree hq V)) (LinearMap.trace ℂ V.V) := by
  refine Eq.trans ?_ (congrArg (fun X => entriesOf X (LinearMap.trace ℂ V.V))
    (map_pointMatrix_universalPoint hq V hFr i))
  rw [← entriesOf_pointMatrix_trace]
  exact (entriesOf_map _ _ _).symm

/-- The moment maps correspond: a coefficient of `V` at the product of the commutators `[x_n, y_n]`
goes to the entry of the quantum moment map on the pull-back of `V`. -/
theorem apply_momentMap {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
    (hq : G.IsFrobeniusOrder q) (hFr : IsFrobeniusMap D g Fr) (hD : D.qRoot ^ orderOf q = 1)
    (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V) :
    Fr (momentMap (ClassicalFunctions G) g (ClassicalFunctions.coeff V v φ)) =
      entriesOf (momentMatrix D g (pullFree hq V)) (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) := by
  let L : Module.Dual ℂ (Module.End ℂ V.V) := φ ∘ₗ LinearMap.applyₗ (R := ℂ) v
  refine Eq.trans ?_ (congrArg (fun X => entriesOf X L)
    (map_momentMap hq V hFr (RibbonDatum.bicharacter_nsmul_left hD)))
  rw [← entriesOf_coeffMatrix_applyₗ V v φ, entriesOf_map]
  exact congrArg Fr (entriesOf_map _ _ _).symm

/-- The character takes at an element of `U(𝔤)` the trace of its action. -/
theorem valueAt_characterFunction (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V]
    (a : G.envelopingAlgebra ℂ) :
    ClassicalFunctions.valueAt (characterFunction V) a = LinearMap.trace ℂ V.V (V.ρ a) := by
  classical
  let b := Module.finBasis ℂ V.V
  have ht : ∀ M : Module.End ℂ V.V, LinearMap.trace ℂ V.V M = ∑ i, b.coord i (M (b i)) :=
    fun M => by
      rw [LinearMap.trace_eq_matrix_trace ℂ b]
      simp [Matrix.trace, LinearMap.toMatrix_apply]
  have he : LinearMap.trace ℂ V.V =
      ∑ i, b.coord i ∘ₗ LinearMap.applyₗ (R := ℂ) (b i) :=
    LinearMap.ext fun M => by simpa using ht M
  rw [characterFunction, he, map_sum]
  refine (LinearMap.congr_fun (map_sum (Hopf.DualSubalgebra.val
    (Hopf.FDRep.coeffSubalgebra (isGroupRep G))) _ _) a).trans ?_
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entriesOf_coeffMatrix_applyₗ]
  rfl

/-- For `SL₂` the trace of a loop on the defining representation is an invariant function that
is not a scalar, and its value represents an invariant class, in every positive genus. -/
theorem trace_sl2Std (s : ℂˣ) (h1 : 1 < orderOf s) (h2 : Odd (orderOf s)) (i : Fin g ⊕ Fin g) :
    haveI : Module.Finite ℂ (ClassicalRep.sl2Std ℂ).V :=
      inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))
    ∃ Fr : FramedRing (ClassicalFunctions sl2) g →ₐ[ℂ]
        moduliAlgebra (LusztigRep.sl2RibbonDatum ℂ s) g,
      IsFrobeniusMap (LusztigRep.sl2RibbonDatum ℂ s) g Fr ∧
      let f := (universalPoint (ClassicalFunctions sl2) g i).hom
        (characterFunction (ClassicalRep.sl2Std ℂ))
      RepRing.mk (ClassicalFunctions sl2) g f ∈ CoordinateRing (ClassicalFunctions sl2) g ∧
      (∀ c : ℂ, RepRing.mk (ClassicalFunctions sl2) g f ≠ algebraMap ℂ _ c) ∧
      Submodule.Quotient.mk (Fr f) ∈ invariantsModulo (LusztigRep.sl2RibbonDatum ℂ s) g := by
  have : Module.Finite ℂ (ClassicalRep.sl2Std ℂ).V :=
    inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))
  have ho : orderOf (s ^ 2) = orderOf s := Nat.Coprime.orderOf_pow h2.coprime_two_right
  have hq : sl2.IsFrobeniusOrder (s ^ 2) :=
    ⟨ho.symm ▸ h1, ho.symm ▸ h2, fun _ => Nat.coprime_one_right _⟩
  have hD : (LusztigRep.sl2RibbonDatum ℂ s).qRoot ^ orderOf (s ^ 2) = 1 := by
    rw [ho]; exact pow_orderOf_eq_one s
  obtain ⟨Fr, hFr, hc⟩ := exists_isFrobeniusMap (g := g) hq hD
  have hP : universalPoint (ClassicalFunctions sl2) g i ∈ loopWords sl2 g :=
    Subgroup.subset_closure ⟨i, rfl⟩
  refine ⟨Fr, hFr, trace_mem_coordinateRing _ hP, fun c hcc => ?_,
    trace_mem_invariantsModulo _ hFr hP⟩
  -- specialise at the tuple with the generic point at `i` and the identity elsewhere
  let H := ClassicalFunctions sl2
  let ρ : Fin g ⊕ Fin g → Points ℂ H H := Pi.mulSingle i (Points.of (AlgHom.id ℂ H))
  have hρ : commutatorProduct ρ = 1 := by
    refine List.prod_eq_one fun z hz => ?_
    obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hz
    rcases i with m | m <;> simp [ρ, commutatorElement_def]
  have e : repLift ρ hρ (RepRing.mk H g ((universalPoint H g i).hom
      (characterFunction (ClassicalRep.sl2Std ℂ)))) =
        characterFunction (ClassicalRep.sl2Std ℂ) := by
    refine (DFunLike.congr_fun (congrArg Points.hom (map_framedLift_universalPoint ρ i))
      (characterFunction (ClassicalRep.sl2Std ℂ))).trans ?_
    simp only [ρ, Pi.mulSingle_eq_same]
    rfl
  rw [hcc, AlgHom.commutes] at e
  -- the character is `2` at `h²`, while a scalar is `0` there
  let h : sl2.envelopingAlgebra ℂ :=
    envelopingAlgebra.ι sl2 ℂ (lieAlgebra.h sl2 ℂ (AddMonoidHom.id ℤ))
  have h0 := congrArg (fun f => ClassicalFunctions.valueAt f (h * h)) e
  have hs : ClassicalFunctions.valueAt (algebraMap ℂ H c) (h * h) = 0 := by
    refine (Hopf.DualSubalgebra.val_algebraMap (O := Hopf.FDRep.coeffSubalgebra (isGroupRep sl2))
      c (h * h)).trans ?_
    simp [h, Bialgebra.counit_mul, envelopingAlgebra.counit_ι]
  have hh : (ClassicalRep.sl2Std ℂ).ρ (h * h) = 1 := by
    show (envelopingAlgebra.sl2StdRep ℂ (h * h) : Module.End ℂ (Fin 2 → ℂ)) = 1
    refine (Pi.basisFun ℂ (Fin 2)).ext fun j => ?_
    rw [Pi.basisFun_apply, map_mul, Module.End.mul_apply, Module.End.one_apply]
    fin_cases j
    · simp [h, envelopingAlgebra.sl2StdRep_h_single_zero, map_smul]
    · simp [h, envelopingAlgebra.sl2StdRep_h_single_one, map_smul, smul_smul]
  rw [hs, valueAt_characterFunction, hh, LinearMap.trace_one] at h0
  have h2 : Module.finrank ℂ (ClassicalRep.sl2Std ℂ).V = 2 := Module.finrank_fin_fun ℂ
  rw [h2] at h0
  norm_num at h0

end Traces

section ClosedSurface

open IsFrobeniusMap

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The map of the closed surface exists, with central values, for every group and every genus at
a root of unity of the source's kind. -/
theorem exists_isReducedFrobeniusMap (hq : G.IsFrobeniusOrder q)
    (hD : D.qRoot ^ orderOf q = 1) :
    ∃ FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g,
      IsReducedFrobeniusMap D g FrS ∧
        FrS.range ≤ Subalgebra.center ℂ (quantumCharacterVariety D g) := by
  obtain ⟨Fr, hFr, hc⟩ := exists_isFrobeniusMap (D := D) (g := g) hq hD
  exact ShortProofs.CharacterVariety.exists_isReducedFrobeniusMap hD hFr hc

/-- For `SL₂`, the semisimple case of the source, the map of the closed surface exists in every
genus and takes the trace of a loop on the defining representation to the class of the trace of
the matrix of that loop on its pull-back. -/
theorem exists_isReducedFrobeniusMap_sl2 (s : ℂˣ) (h1 : 1 < orderOf s) (h2 : Odd (orderOf s)) :
    haveI : Module.Finite ℂ (ClassicalRep.sl2Std ℂ).V :=
      inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))
    ∃ (hq : sl2.IsFrobeniusOrder (s ^ 2))
      (FrS : CoordinateRing (ClassicalFunctions sl2) g →ₐ[ℂ]
        quantumCharacterVariety (LusztigRep.sl2RibbonDatum ℂ s) g),
      IsReducedFrobeniusMap (LusztigRep.sl2RibbonDatum ℂ s) g FrS ∧
        FrS.range ≤ Subalgebra.center ℂ
          (quantumCharacterVariety (LusztigRep.sl2RibbonDatum ℂ s) g) ∧
        ∀ i : Fin g ⊕ Fin g,
          ∃ h : RepRing.mk (ClassicalFunctions sl2) g
              ((universalPoint (ClassicalFunctions sl2) g i).hom
                (characterFunction (ClassicalRep.sl2Std ℂ))) ∈
              CoordinateRing (ClassicalFunctions sl2) g,
            (FrS ⟨_, h⟩).1 = Submodule.Quotient.mk (entriesOf
              (loopMatrix (LusztigRep.sl2RibbonDatum ℂ s) g (loopOf i)
                (pullFree hq (ClassicalRep.sl2Std ℂ)))
              (LinearMap.trace ℂ (ClassicalRep.sl2Std ℂ).V)) := by
  have : Module.Finite ℂ (ClassicalRep.sl2Std ℂ).V :=
    inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))
  have ho : orderOf (s ^ 2) = orderOf s := Nat.Coprime.orderOf_pow h2.coprime_two_right
  have hq : sl2.IsFrobeniusOrder (s ^ 2) :=
    ⟨ho.symm ▸ h1, ho.symm ▸ h2, fun _ => Nat.coprime_one_right _⟩
  have hD : (LusztigRep.sl2RibbonDatum ℂ s).qRoot ^ orderOf (s ^ 2) = 1 := by
    rw [ho]; exact pow_orderOf_eq_one s
  obtain ⟨FrS, hS, hc⟩ := exists_isReducedFrobeniusMap (g := g) hq hD
  refine ⟨hq, FrS, hS, hc, fun i => ?_⟩
  have hP : universalPoint (ClassicalFunctions sl2) g i ∈ loopWords sl2 g :=
    Subgroup.subset_closure ⟨i, rfl⟩
  obtain ⟨Fr, hFr, h⟩ := hS
  exact ⟨trace_mem_coordinateRing _ hP, (h _ _).trans
    (congrArg Submodule.Quotient.mk (apply_trace_universalPoint hq hFr _ i))⟩

/-- For `SL₂` and a positive genus the map of the closed surface is not scalar: the trace of a loop
`b i` on the defining representation goes to a class that is no multiple of one, so in particular
the target is not zero. -/
theorem isReducedFrobeniusMap_sl2_not_scalar (s : ℂˣ) (h1 : 1 < orderOf s)
    (h2 : Odd (orderOf s)) (i : Fin g) :
    ∃ FrS : CoordinateRing (ClassicalFunctions sl2) g →ₐ[ℂ]
        quantumCharacterVariety (LusztigRep.sl2RibbonDatum ℂ s) g,
      IsReducedFrobeniusMap (LusztigRep.sl2RibbonDatum ℂ s) g FrS ∧
        ∃ x, ∀ c : ℂ, FrS x ≠ algebraMap ℂ _ c := by
  obtain ⟨hq, FrS, hS, -, hval⟩ := exists_isReducedFrobeniusMap_sl2 (g := g) s h1 h2
  obtain ⟨h, hx⟩ := hval (.inl i)
  refine ⟨FrS, hS, ⟨_, h⟩, fun c hc => ?_⟩
  have he := hx.symm.trans ((congrArg Subtype.val hc).trans
    (HamiltonianReductionTests.algebra_algebraMap _ g c))
  exact ShortProofs.CharacterVariety.Vacuum.trace_loop_sub_algebraMap_notMem hq i c
    ((Submodule.Quotient.eq _).1 he)

end ClosedSurface

section Sphere

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q)

/-- The functions on a point are the scalars. -/
theorem eq_algebraMap_isEmptyEquiv (f : FramedRing (ClassicalFunctions G) 0) :
    f = algebraMap ℂ _ ((PiTensorProduct.isEmptyEquiv (Fin 0 ⊕ Fin 0) :
        FramedRing (ClassicalFunctions G) 0 ≃ₗ[ℂ] ℂ) f) := by
  induction f using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one,
      Algebra.algebraMap_eq_smul_one]
    exact congrArg (r • ·) (congrArg (PiTensorProduct.tprod ℂ) (funext fun i => isEmptyElim i))
  | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]

/-- The moduli algebra of the disc is not zero. -/
theorem nontrivial_moduliAlgebra_zero : Nontrivial (moduliAlgebra D 0) := by
  refine RingHom.domain_nontrivial (RingQuot.liftAlgHom ℂ
    ⟨TensorAlgebra.lift ℂ (0 : ModuliGenerators.Space G q 0 →ₗ[ℂ] ℂ), ?_⟩ :
      moduliAlgebra D 0 →ₐ[ℂ] ℂ).toRingHom
  rintro _ _ ⟨rfl, r, hr, h, rfl⟩
  have hl : SurfaceLoop 0 → False := fun l => l.handle.elim0
  cases hr with
  | unit l => exact (hl l).elim
  | naturality l => exact (hl l).elim
  | fusion l => exact (hl l).elim
  | mulInv l => exact (hl l).elim
  | handle i => exact i.elim0
  | handles l => exact (hl l).elim

/-- For the sphere both maps exist, and that of the closed surface is injective. -/
theorem exists_isReducedFrobeniusMap_sphere (hq : G.IsFrobeniusOrder q)
    (hD : D.qRoot ^ orderOf q = 1) :
    ∃ (Fr : FramedRing (ClassicalFunctions G) 0 →ₐ[ℂ] moduliAlgebra D 0)
      (FrS : CoordinateRing (ClassicalFunctions G) 0 →ₐ[ℂ] quantumCharacterVariety D 0),
      IsFrobeniusMap D 0 Fr ∧ IsReducedFrobeniusMap D 0 FrS ∧ Function.Injective FrS := by
  obtain ⟨Fr, hFr, -⟩ := exists_isFrobeniusMap (D := D) (g := 0) hq hD
  let ρ : Representation (ClassicalFunctions G) 0 := ⟨fun _ => 1, by simp [commutatorProduct]⟩
  let e : CoordinateRing (ClassicalFunctions G) 0 →ₐ[ℂ] ℂ := ρ.eval.comp (Subalgebra.val _)
  refine ⟨Fr, (Algebra.ofId ℂ _).comp e, hFr, ⟨Fr, hFr, fun f hf => ?_⟩, ?_⟩
  · have hs := eq_algebraMap_isEmptyEquiv f
    generalize hc : (PiTensorProduct.isEmptyEquiv (Fin 0 ⊕ Fin 0) :
        FramedRing (ClassicalFunctions G) 0 ≃ₗ[ℂ] ℂ) f = c at hs
    subst hs
    have hz : (⟨RepRing.mk _ 0 (algebraMap ℂ _ c), hf⟩ :
        CoordinateRing (ClassicalFunctions G) 0) = algebraMap ℂ _ c :=
      Subtype.ext (AlgHom.commutes _ c)
    rw [hz, AlgHom.commutes, AlgHom.commutes]
    exact HamiltonianReductionTests.algebra_algebraMap D 0 c
  · have hI : momentIdeal D 0 = ⊥ := by
      refine Ideal.span_eq_bot.2 ?_
      rintro _ ⟨V, ξ, rfl⟩
      simp [momentMatrix]
    have : Nontrivial (moduliAlgebra D 0) := nontrivial_moduliAlgebra_zero D
    have : Nontrivial (quantumCharacterVariety D 0) := ⟨1, 0, fun h => by
      have h1 : (1 : moduliAlgebra D 0) ∈ momentIdeal D 0 :=
        (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h)
      rw [hI, Submodule.mem_bot] at h1
      exact one_ne_zero h1⟩
    refine (RingHom.injective (algebraMap ℂ (quantumCharacterVariety D 0))).comp fun z w hzw => ?_
    obtain ⟨z, hz⟩ := z
    obtain ⟨w, hw⟩ := w
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (relationIdeal (ClassicalFunctions G) 0) z
    obtain ⟨f', rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (relationIdeal (ClassicalFunctions G) 0) w
    refine Subtype.ext (congrArg (Ideal.Quotient.mkₐ ℂ _) ?_)
    have hsc := eq_algebraMap_isEmptyEquiv (G := G)
    have he : ∀ c, ρ.eval (RepRing.mk _ 0 (algebraMap ℂ _ c)) = c := fun c => by simp
    have hz' : ρ.eval (RepRing.mk _ 0 f) = ρ.eval (RepRing.mk _ 0 f') := hzw
    rw [hsc f, hsc f', he, he] at hz'
    rw [hsc f, hsc f', hz']

end Sphere

end ChainFactorization.CharacterVarietyTests

end
