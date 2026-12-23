import Canon.AlgebraicTopology.Cohomology.CentralExtension
import Canon.Lemmas.Analysis.InnerProductSpace.DiagonalPhase
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionLoop
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionSimple
import Canon.Lemmas.Manifold.Parallelizable
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Group
import Mathlib.Topology.ContinuousMap.Compact

universe u v

open CategoryTheory Simplicial
open scoped Manifold ContDiff

namespace SSet.BocksteinSanity

variable {X : SSet.{u}} {B : Type*} [AddCommGroup B] {E : Type*} [Group E] {G : Type*} [Group G]

/-- The simplicial identity `dᵢ d_{j+1} = d_j dᵢ` (`i ≤ j`) on a simplex. -/
theorem δ_δ_apply (X : SSet.{u}) {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) (x : X _⦋n + 2⦌) :
    X.δ i (X.δ j.succ x) = X.δ j (X.δ i.castSucc x) :=
  congrArg (fun φ : (X _⦋n + 2⦌ ⟶ X _⦋n⦌) => φ x) (X.δ_comp_δ H)

/-- `δ ∘ δ = 0` from `0`-cochains to `2`-cochains: the alternating signs are right.
Catalogue: ht-con-bockstein-homomorphism-2. -/
theorem cochainCoboundary_one_comp_zero (X : SSet.{u}) (B : Type*) [AddCommGroup B]
    (a : X _⦋0⦌ → B) : X.cochainCoboundary B 1 (X.cochainCoboundary B 0 a) = 0 := by
  funext x
  have h1 : X.δ (0 : Fin 2) (X.δ (1 : Fin 3) x) = X.δ 0 (X.δ (0 : Fin 3) x) :=
    δ_δ_apply X (i := 0) (j := 0) le_rfl x
  have h2 : X.δ (0 : Fin 2) (X.δ (2 : Fin 3) x) = X.δ 1 (X.δ (0 : Fin 3) x) :=
    δ_δ_apply X (i := 0) (j := 1) (by decide) x
  have h3 : X.δ (1 : Fin 2) (X.δ (2 : Fin 3) x) = X.δ 1 (X.δ (1 : Fin 3) x) :=
    δ_δ_apply X (i := 1) (j := 1) le_rfl x
  show ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) •
    ∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) • a (X.δ j (X.δ i x)) = 0
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  rw [h1, h2, h3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, one_smul,
    neg_smul, smul_add, smul_neg]
  abel

/-- Along a central extension, Schwede's element `f̄(d₀x) f̄(d₁x)⁻¹ f̄(d₂x)` equals
`f̄(d₂x) f̄(d₀x) f̄(d₁x)⁻¹` in `E`. -/
theorem inl_centralObstruction (S : GroupExtension (Multiplicative B) E G)
    (hS : S.inl.range ≤ Subgroup.center E) (F : X _⦋1⦌ → E)
    (hF : (fun e => S.rightHom (F e)) ∈ X.nonabelianOneCocycles G) (x : X _⦋2⦌) :
    S.inl (Multiplicative.ofAdd (centralObstruction S F x)) =
      F (X.δ 2 x) * F (X.δ 0 x) * (F (X.δ 1 x))⁻¹ := by
  have hFx : S.rightHom (F (X.δ 1 x)) = S.rightHom (F (X.δ 2 x)) * S.rightHom (F (X.δ 0 x)) :=
    hF x
  have hker : F (X.δ 0 x) * (F (X.δ 1 x))⁻¹ * F (X.δ 2 x) ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_mul, map_inv, hFx]
    group
  have hw := Function.invFun_eq (MonoidHom.mem_range.mp hker)
  have hc := Subgroup.mem_center_iff.mp (hS (MonoidHom.mem_range.mpr ⟨_, hw⟩)) (F (X.δ 2 x))
  show S.inl (Multiplicative.ofAdd (Multiplicative.toAdd (Function.invFun S.inl
    (F (X.δ 0 x) * (F (X.δ 1 x))⁻¹ * F (X.δ 2 x))))) = _
  rw [ofAdd_toAdd, hw]
  calc F (X.δ 0 x) * (F (X.δ 1 x))⁻¹ * F (X.δ 2 x)
      = F (X.δ 2 x) * (F (X.δ 0 x) * (F (X.δ 1 x))⁻¹ * F (X.δ 2 x)) * (F (X.δ 2 x))⁻¹ := by
        rw [hc]; group
    _ = _ := by group

/-- Schwede's cochain `δf̄` of any lift `f̄` of a `1`-cocycle along a central extension is a
`2`-cocycle, so `centralBockstein` never takes its `else` branch.
Catalogue: ht-con-bockstein-homomorphism-2. -/
theorem centralObstruction_mem_ker (S : GroupExtension (Multiplicative B) E G)
    (hS : S.inl.range ≤ Subgroup.center E) (F : X _⦋1⦌ → E)
    (hF : (fun e => S.rightHom (F e)) ∈ X.nonabelianOneCocycles G) :
    centralObstruction S F ∈ (X.cochainCoboundary B 2).ker := by
  rw [AddMonoidHom.mem_ker]
  funext y
  have e := inl_centralObstruction S hS F hF
  have ha : X.δ (0 : Fin 3) (X.δ (1 : Fin 4) y) = X.δ 0 (X.δ (0 : Fin 4) y) :=
    δ_δ_apply X (i := 0) (j := 0) le_rfl y
  have hb : X.δ (0 : Fin 3) (X.δ (2 : Fin 4) y) = X.δ 1 (X.δ (0 : Fin 4) y) :=
    δ_δ_apply X (i := 0) (j := 1) (by decide) y
  have hc : X.δ (0 : Fin 3) (X.δ (3 : Fin 4) y) = X.δ 2 (X.δ (0 : Fin 4) y) :=
    δ_δ_apply X (i := 0) (j := 2) (by decide) y
  have hd : X.δ (1 : Fin 3) (X.δ (2 : Fin 4) y) = X.δ 1 (X.δ (1 : Fin 4) y) :=
    δ_δ_apply X (i := 1) (j := 1) le_rfl y
  have he : X.δ (1 : Fin 3) (X.δ (3 : Fin 4) y) = X.δ 2 (X.δ (1 : Fin 4) y) :=
    δ_δ_apply X (i := 1) (j := 2) (by decide) y
  have hf : X.δ (2 : Fin 3) (X.δ (3 : Fin 4) y) = X.δ 2 (X.δ (2 : Fin 4) y) :=
    δ_δ_apply X (i := 2) (j := 2) le_rfl y
  have hz := Subgroup.mem_center_iff.mp (hS (MonoidHom.mem_range.mpr
    ⟨Multiplicative.ofAdd (centralObstruction S F (X.δ (0 : Fin 4) y)), rfl⟩))
    (F (X.δ 2 (X.δ (2 : Fin 4) y)))
  have key : centralObstruction S F (X.δ (3 : Fin 4) y) + centralObstruction S F (X.δ 1 y) =
      centralObstruction S F (X.δ (0 : Fin 4) y) + centralObstruction S F (X.δ 2 y) := by
    apply Multiplicative.ofAdd.injective
    apply S.inl_injective
    rw [ofAdd_add, ofAdd_add, map_mul, map_mul]
    rw [show S.inl (Multiplicative.ofAdd (centralObstruction S F (X.δ (0 : Fin 4) y))) =
        F (X.δ 2 (X.δ (2 : Fin 4) y)) *
          S.inl (Multiplicative.ofAdd (centralObstruction S F (X.δ (0 : Fin 4) y))) *
          (F (X.δ 2 (X.δ (2 : Fin 4) y)))⁻¹ by rw [hz]; group]
    rw [e, e, e, e, ha, hb, hc, hd, he, hf]
    group
  show ∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ)) • centralObstruction S F (X.δ i y) = 0
  rw [Fin.sum_univ_four]
  have s3 : ((-1 : ℤ) ^ ((3 : Fin 4) : ℕ)) = -1 := by decide
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, s3, pow_zero, pow_one, neg_one_sq, one_smul,
    neg_smul]
  generalize centralObstruction S F (X.δ (0 : Fin 4) y) = b0 at key ⊢
  generalize centralObstruction S F (X.δ (1 : Fin 4) y) = b1 at key ⊢
  generalize centralObstruction S F (X.δ (2 : Fin 4) y) = b2 at key ⊢
  generalize centralObstruction S F (X.δ (3 : Fin 4) y) = b3 at key ⊢
  calc _ = (b0 + b2) - (b3 + b1) := by abel
    _ = 0 := by rw [key, sub_self]

/-- The split extension `1 → B → B × G → G → 1`. -/
def prodExtension (B : Type*) [AddCommGroup B] (G : Type*) [Group G] :
    GroupExtension (Multiplicative B) (Multiplicative B × G) G where
  inl := MonoidHom.inl _ _
  rightHom := MonoidHom.snd _ _
  inl_injective := fun _ _ h => congrArg Prod.fst h
  range_inl_eq_ker_rightHom := by
    ext ⟨b, g⟩
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, MonoidHom.inl_apply, MonoidHom.coe_snd,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_, -, h⟩
      exact h.symm
    · intro h
      exact ⟨b, rfl, h.symm⟩
  rightHom_surjective := fun g => ⟨(1, g), rfl⟩

theorem prodExtension_central :
    (prodExtension B G).inl.range ≤ Subgroup.center (Multiplicative B × G) := by
  intro z hz
  obtain ⟨b, rfl⟩ := MonoidHom.mem_range.mp hz
  rw [Subgroup.mem_center_iff]
  intro g
  ext
  · show g.1 * b = b * g.1
    exact mul_comm _ _
  · show g.2 * 1 = 1 * g.2
    rw [mul_one, one_mul]

/-- The Bockstein of the split extension `B × G → G` vanishes on every class (degenerate case).
Catalogue: ht-con-bockstein-homomorphism-2. -/
theorem centralBockstein_prodExtension (c : X.NonabelianH1 G) :
    centralBockstein (prodExtension B G) prodExtension_central c = 0 := by
  unfold centralBockstein
  split_ifs with h
  · rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    let f := (Quot.out c).1
    have hf : ∀ x : X _⦋2⦌, f (X.δ 1 x) = f (X.δ 2 x) * f (X.δ 0 x) := (Quot.out c).2
    let σ := (prodExtension B G).surjInvRightHom
    have h0 : ∀ g, (σ g).2 = g := fun g => σ.rightHom_section g
    show _ ∈ (X.cochainCoboundary B 1).range
    rw [AddMonoidHom.mem_range]
    refine ⟨fun e => Multiplicative.toAdd (σ (f e)).1, ?_⟩
    funext x
    have hw2 : ((σ (f (X.δ (0 : Fin 3) x))) * (σ (f (X.δ (1 : Fin 3) x)))⁻¹ *
        σ (f (X.δ (2 : Fin 3) x))).2 = 1 := by
      simp only [Prod.snd_mul, Prod.snd_inv, h0]
      rw [hf x]
      group
    have hex : ∃ b, (prodExtension B G).inl b =
        (σ (f (X.δ (0 : Fin 3) x))) * (σ (f (X.δ (1 : Fin 3) x)))⁻¹ *
          σ (f (X.δ (2 : Fin 3) x)) := ⟨_, Prod.ext rfl hw2.symm⟩
    have hinv : Function.invFun (prodExtension B G).inl
        ((σ (f (X.δ (0 : Fin 3) x))) * (σ (f (X.δ (1 : Fin 3) x)))⁻¹ *
          σ (f (X.δ (2 : Fin 3) x))) =
        ((σ (f (X.δ (0 : Fin 3) x))) * (σ (f (X.δ (1 : Fin 3) x)))⁻¹ *
          σ (f (X.δ (2 : Fin 3) x))).1 :=
      congrArg Prod.fst (Function.invFun_eq hex)
    show ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) • Multiplicative.toAdd (σ (f (X.δ i x))).1 =
      Multiplicative.toAdd (Function.invFun (prodExtension B G).inl
        ((σ (f (X.δ (0 : Fin 3) x))) * (σ (f (X.δ (1 : Fin 3) x)))⁻¹ *
          σ (f (X.δ (2 : Fin 3) x))))
    rw [hinv, Fin.sum_univ_three]
    simp only [Prod.fst_mul, Prod.fst_inv, toAdd_mul, toAdd_inv, Fin.val_zero, Fin.val_one,
      Fin.val_two, pow_zero, pow_one, neg_one_sq, one_smul, neg_smul]
  · rfl

/-- On a simplicial set with one vertex and for abelian `G`, gauge equivalence is trivial, and the
Bockstein of a cocycle `f` is the class of Schwede's cochain of the lift `σ ∘ f`.
Catalogue: ht-con-bockstein-homomorphism-2. -/
theorem centralBockstein_mk_of_subsingleton [Subsingleton (X _⦋0⦌)] {A : Type*} [CommGroup A]
    (S : GroupExtension (Multiplicative B) E A) (hS : S.inl.range ≤ Subgroup.center E)
    (f : X.nonabelianOneCocycles A)
    (h : centralObstruction S (S.surjInvRightHom ∘ f.1) ∈ (X.cochainCoboundary B 2).ker) :
    centralBockstein S hS (Quot.mk _ f) = QuotientAddGroup.mk ⟨_, h⟩ := by
  have hr : ∀ a b : X.nonabelianOneCocycles A, X.OneCocycleGauge A a b → a = b := by
    rintro a b ⟨k, hk⟩
    apply Subtype.ext
    funext e
    rw [hk e, Subsingleton.elim (X.δ 1 e) (X.δ 0 e), mul_comm (k (X.δ 0 e))⁻¹ (a.1 e), mul_assoc,
      inv_mul_cancel, mul_one]
  have hout : Quot.out (Quot.mk (X.OneCocycleGauge A) f) = f := by
    have hg := Quot.eqvGen_exact (Quot.out_eq (Quot.mk (X.OneCocycleGauge A) f))
    clear h
    generalize Quot.out (Quot.mk (X.OneCocycleGauge A) f) = a at hg ⊢
    induction hg with
    | rel _ _ hab => exact hr _ _ hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  unfold centralBockstein
  rw [hout, dif_pos h]

/-- The cosimplicial abelian group of cochains `[n] ↦ (X _⦋n⦌ → B)`, cofaces by precomposition. -/
def cochainObject (X : SSet.{u}) (B : Type v) [AddCommGroup B] :
    CosimplicialObject AddCommGrpCat.{max u v} where
  obj n := AddCommGrpCat.of (X.obj (Opposite.op n) → B)
  map f := AddCommGrpCat.ofHom
    { toFun := fun c y => c (X.map f.op y), map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_id n := by
    ext c y
    simp
  map_comp f g := by
    ext c y
    simp

/-- The simplicial coboundary is Mathlib's alternating coface differential
`AlternatingCofaceMapComplex.objD` of the cosimplicial group of cochains.
Catalogue: ht-con-bockstein-homomorphism-2. -/
theorem cochainCoboundary_eq_objD (X : SSet.{u}) (B : Type v) [AddCommGroup B] (n : ℕ) :
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD (cochainObject X B) n).hom =
      X.cochainCoboundary B n := by
  have hs : ∀ {M N : AddCommGrpCat.{max u v}} (f : Fin (n + 2) → (M ⟶ N)),
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f i).hom =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (f i).hom := fun f => by
    have h := map_sum AddCommGrpCat.homAddEquiv
      (fun i : Fin (n + 2) => (-1 : ℤ) ^ (i : ℕ) • f i) Finset.univ
    simp only [map_zsmul] at h
    simpa only [AddCommGrpCat.homAddEquiv_apply] using h
  refine AddMonoidHom.ext fun c => funext fun y => ?_
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, hs]
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]
  change (∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ) • fun z => c (X.δ i z) : X _⦋n + 1⦌ → B)) y =
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • c (X.δ i y)
  rw [Finset.sum_apply]
  rfl

/-- Pullback of cohomology along the identity is the identity.
Catalogue: ht-con-non-abelian-bockstein-operation-from-a-central-extension. -/
theorem simplicialCohomology_map_id (X : SSet.{u}) (n : ℕ) (x : X.simplicialCohomology B n) :
    simplicialCohomology.map (𝟙 X) n x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H c => rfl

/-- Pullback of non-abelian `H¹` along the identity is the identity.
Catalogue: ht-con-non-abelian-bockstein-operation-from-a-central-extension. -/
theorem nonabelianH1_map_id (X : SSet.{u}) (c : X.NonabelianH1 G) :
    NonabelianH1.map (𝟙 X) c = c := by
  induction c using Quot.ind with
  | mk f => rfl

/-- Naturality of the Bockstein on simplicial sets with one vertex and abelian `G`: pulling back
along `φ : X ⟶ Y` and then applying the Bockstein equals applying it and then pulling back.
Catalogue: ht-con-non-abelian-bockstein-operation-from-a-central-extension. -/
theorem centralBockstein_map_of_subsingleton {Y : SSet.{u}} [Subsingleton (X _⦋0⦌)]
    [Subsingleton (Y _⦋0⦌)] {A : Type*} [CommGroup A] (S : GroupExtension (Multiplicative B) E A)
    (hS : S.inl.range ≤ Subgroup.center E) (φ : X ⟶ Y) (c : Y.NonabelianH1 A) :
    centralBockstein S hS (NonabelianH1.map φ c) =
      simplicialCohomology.map φ 2 (centralBockstein S hS c) := by
  induction c using Quot.ind with
  | mk f =>
    have hsec : ∀ a, S.rightHom (S.surjInvRightHom a) = a := S.surjInvRightHom.rightHom_section
    have hf : ∀ {Z : SSet.{u}} (g : Z.nonabelianOneCocycles A),
        centralObstruction S (S.surjInvRightHom ∘ g.1) ∈ (Z.cochainCoboundary B 2).ker :=
      fun g => centralObstruction_mem_ker S hS _ (by
        intro x
        simp only [Function.comp_apply, hsec]
        exact g.2 x)
    rw [centralBockstein_mk_of_subsingleton (X := Y) S hS f (hf f)]
    refine (centralBockstein_mk_of_subsingleton (X := X) S hS _ (hf _)).trans ?_
    rw [simplicialCohomology.map, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    funext x
    simp [centralObstruction, cochainPullback, δ_naturality_apply]

end SSet.BocksteinSanity

namespace LoopGroup.Sanity

open Metric
open scoped Quaternion

noncomputable section

attribute [local instance] Manifold.finrank_real_quaternion_fact
  Manifold.lieGroup_unitSphere_quaternion finrank_real_complex_fact'

/-! ### Plumbing: coordinates of quaternions, the complex circle among the unit quaternions, and
the continuous maps as the maps of class `C^0` -/

/-- A quaternion whose four coordinates have squares summing to `1` lies on the unit sphere. -/
theorem mem_unitSphere_of_sq_add (q : ℍ)
    (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) : q ∈ sphere (0 : ℍ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h1 : ‖q‖ * ‖q‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', h]
  nlinarith [norm_nonneg q]

/-- The quaternion `i`. -/
def quatI : ℍ := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def quatJ : ℍ := ⟨0, 0, 1, 0⟩

theorem quatI_re : quatI.re = 0 := rfl

theorem quatI_imI : quatI.imI = 1 := rfl

theorem quatI_imJ : quatI.imJ = 0 := rfl

theorem quatI_imK : quatI.imK = 0 := rfl

theorem quatJ_re : quatJ.re = 0 := rfl

theorem quatJ_imI : quatJ.imI = 0 := rfl

theorem quatJ_imJ : quatJ.imJ = 1 := rfl

theorem quatJ_imK : quatJ.imK = 0 := rfl

/-- The inclusion of the complex numbers in the quaternions is smooth. -/
theorem contDiff_coeComplex : ContDiff ℝ ω (Quaternion.coeComplex : ℂ → ℍ) :=
  Quaternion.ofComplex.toLinearMap.toContinuousLinearMap.contDiff

/-- A complex number of modulus `1` is a unit quaternion. -/
theorem coeComplex_mem_unitSphere (z : Circle) : ((z : ℂ) : ℍ) ∈ sphere (0 : ℍ) 1 :=
  mem_unitSphere_of_sq_add _ (by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    simp only [Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
      Quaternion.imK_coeComplex]
    nlinarith)

/-- Every continuous map from the circle to a manifold is the underlying map of a map of class
`C^0`: among the classes `C^n` of maps from the circle, the class `C^0` leaves no continuous
loop out, while the loop group does (`exists_continuous_loop_ne_coe`). -/
@[simp]
theorem exists_contMDiffMap_zero_coe_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (f : C(Circle, M)) :
    ∃ γ : C^0⟮𝓡 1, Circle; I, M⟯, (γ : Circle → M) = f :=
  ⟨⟨f, contMDiff_zero_iff.2 f.continuous⟩, rfl⟩

/-! ### The loop group of a Lie group: constant loops and the rotation of loops -/

section General

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*}
  [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]

/-- The constant loops: the group `G` inside its loop group. -/
def constLoop : G →* LoopGroup I G where
  toFun g := ⟨fun _ => g, contMDiff_const⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The rotation of loops by an element `w` of the circle, `γ ↦ γ (w⁻¹ ·)`: an automorphism of
the loop group, the product of loops being taken pointwise. -/
def rotate (w : Circle) : LoopGroup I G ≃* LoopGroup I G where
  toFun γ := ⟨fun z => γ (w⁻¹ * z), γ.contMDiff.comp (contMDiff_mul_left (a := w⁻¹))⟩
  invFun γ := ⟨fun z => γ (w * z), γ.contMDiff.comp (contMDiff_mul_left (a := w))⟩
  left_inv γ := by ext z; simp
  right_inv γ := by ext z; simp
  map_mul' _ _ := rfl

/-- Every element of `G` is the value at a given point of the circle of a loop of the loop
group. -/
theorem eval_surjective (z : Circle) : Function.Surjective fun γ : LoopGroup I G => γ z :=
  fun g => ⟨constLoop I G g, rfl⟩

/-- The rotations of loops form an action of the circle group on the loop group. -/
theorem rotate_mul (w w' : Circle) (γ : LoopGroup I G) :
    rotate I G (w * w') γ = rotate I G w (rotate I G w' γ) := by
  ext z
  show γ ((w * w')⁻¹ * z) = γ (w'⁻¹ * (w⁻¹ * z))
  rw [mul_inv_rev, mul_assoc]

/-- The loops fixed by every rotation are the constant loops. -/
theorem rotate_eq_self_iff (γ : LoopGroup I G) :
    (∀ w, rotate I G w γ = γ) ↔ ∃ g, γ = constLoop I G g := by
  constructor
  · intro h
    refine ⟨γ 1, ?_⟩
    ext z
    have h1 := DFunLike.congr_fun (h z⁻¹) 1
    have h2 : rotate I G z⁻¹ γ 1 = γ z := by
      show γ (z⁻¹⁻¹ * 1) = γ z
      rw [inv_inv, mul_one]
    rw [← h2, h1]
    rfl
  · rintro ⟨g, rfl⟩ w
    rfl

end General

/-! ### The source's case: the loop group of the unit quaternions `SU(2)`

The unit quaternions `sphere (0 : ℍ) 1`, with the Lie group structure of
`Manifold.lieGroup_unitSphere_quaternion`, are the group `SU(2)`: compact and connected (proved
below) and simple. -/

/-- The unit quaternion `i`. -/
def unitI : sphere (0 : ℍ) 1 :=
  ⟨quatI, mem_unitSphere_of_sq_add _ (by
    rw [quatI_re, quatI_imI, quatI_imJ, quatI_imK]; norm_num)⟩

/-- The unit quaternion `j`. -/
def unitJ : sphere (0 : ℍ) 1 :=
  ⟨quatJ, mem_unitSphere_of_sq_add _ (by
    rw [quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK]; norm_num)⟩

/-- The unit quaternions are compact, connected and not commutative (`i j = k`, `j i = -k`). -/
theorem unitQuaternion_compact_connected_not_comm :
    CompactSpace (sphere (0 : ℍ) 1) ∧ ConnectedSpace (sphere (0 : ℍ) 1) ∧
      ¬ ∀ x y : sphere (0 : ℍ) 1, x * y = y * x := by
  refine ⟨inferInstance, ?_, fun h => ?_⟩
  · refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
    rw [Quaternion.rank_eq_four]
    norm_num
  · have h1 : ((unitI * unitJ : sphere (0 : ℍ) 1) : ℍ).imK = 1 := by
      rw [Metric.unitSphere.coe_mul, Quaternion.imK_mul]
      change quatI.re * quatJ.imK + quatI.imI * quatJ.imJ - quatI.imJ * quatJ.imI +
        quatI.imK * quatJ.re = 1
      rw [quatI_re, quatI_imI, quatI_imJ, quatI_imK, quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK]
      norm_num
    have h2 : ((unitJ * unitI : sphere (0 : ℍ) 1) : ℍ).imK = -1 := by
      rw [Metric.unitSphere.coe_mul, Quaternion.imK_mul]
      change quatJ.re * quatI.imK + quatJ.imI * quatI.imJ - quatJ.imJ * quatI.imI +
        quatJ.imK * quatI.re = -1
      rw [quatI_re, quatI_imI, quatI_imJ, quatI_imK, quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK]
      norm_num
    rw [h unitI unitJ, h2] at h1
    norm_num at h1

/-- The source's loop group: for the unit quaternions, a map from the circle is (the underlying
map of) an element of the loop group exactly when it is smooth. -/
theorem exists_loop_coe_eq_iff (f : Circle → sphere (0 : ℍ) 1) :
    (∃ γ : LoopGroup (𝓡 3) (sphere (0 : ℍ) 1), ⇑γ = f) ↔ ContMDiff (𝓡 1) (𝓡 3) ∞ f :=
  ⟨fun ⟨γ, h⟩ => h ▸ γ.contMDiff, fun h => ⟨⟨f, h⟩, rfl⟩⟩

/-- The loop `z ↦ z` of the unit quaternions: the circle of unit complex numbers, a maximal
torus of `SU(2)`, run through once. -/
def torusLoop : LoopGroup (𝓡 3) (sphere (0 : ℍ) 1) :=
  ⟨Set.codRestrict (fun z : Circle => ((z : ℂ) : ℍ)) _ coeComplex_mem_unitSphere,
    ContMDiff.codRestrict_sphere ((contDiff_coeComplex.of_le le_top).contMDiff.comp
      (contMDiff_coe_sphere : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ))) _⟩

theorem coe_torusLoop (z : Circle) : ((torusLoop z : sphere (0 : ℍ) 1) : ℍ) = ((z : ℂ) : ℍ) :=
  rfl

/-- The product of loops is taken pointwise: the square of the loop `z ↦ z` is the loop
`z ↦ z²`. -/
theorem torusLoop_mul_torusLoop_apply (z : Circle) :
    (torusLoop * torusLoop) z = torusLoop (z * z) := by
  apply Subtype.ext
  rw [ContMDiffMap.coe_mul, Pi.mul_apply, Metric.unitSphere.coe_mul, coe_torusLoop,
    coe_torusLoop, Circle.coe_mul, Quaternion.coeComplex_mul]

/-- In the loop group of `SU(2)` the constant loop `j` conjugates the loop `z ↦ z` to its
inverse, the loop `z ↦ z⁻¹`. -/
theorem constLoop_unitJ_mul_torusLoop_mul_inv :
    constLoop (𝓡 3) (sphere (0 : ℍ) 1) unitJ * torusLoop *
      (constLoop (𝓡 3) (sphere (0 : ℍ) 1) unitJ)⁻¹ = torusLoop⁻¹ := by
  refine DFunLike.ext _ _ fun z => Subtype.ext ?_
  rw [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.coe_inv, Pi.inv_apply, ContMDiffMap.coe_inv, Pi.inv_apply,
    Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul,
    Manifold.coe_inv_unitSphere_quaternion, Manifold.coe_inv_unitSphere_quaternion,
    coe_torusLoop]
  change quatJ * ((z : ℂ) : ℍ) * star quatJ = star ((z : ℂ) : ℍ)
  ext <;> simp [quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- The loop group of `SU(2)` is not commutative. -/
theorem loopGroup_unitQuaternion_not_comm :
    ¬ ∀ γ δ : LoopGroup (𝓡 3) (sphere (0 : ℍ) 1), γ * δ = δ * γ := fun h => by
  have h1 := constLoop_unitJ_mul_torusLoop_mul_inv
  rw [h (constLoop (𝓡 3) (sphere (0 : ℍ) 1) unitJ) torusLoop, mul_inv_cancel_right] at h1
  have h2 := congrArg (fun q : sphere (0 : ℍ) 1 => (q : ℍ).imI)
    (DFunLike.congr_fun h1 (Circle.exp (Real.pi / 2)))
  simp only [ContMDiffMap.coe_inv, Pi.inv_apply, Manifold.coe_inv_unitSphere_quaternion,
    coe_torusLoop, Quaternion.imI_star, Quaternion.imI_coeComplex, Circle.coe_exp] at h2
  rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two] at h2
  norm_num at h2

/-- Rotating the loop `z ↦ z` by `w` multiplies it by the constant loop `w⁻¹`. -/
theorem rotate_torusLoop (w : Circle) :
    rotate (𝓡 3) (sphere (0 : ℍ) 1) w torusLoop =
      constLoop (𝓡 3) (sphere (0 : ℍ) 1) (torusLoop w)⁻¹ * torusLoop := by
  refine DFunLike.ext _ _ fun z => Subtype.ext ?_
  rw [ContMDiffMap.coe_mul, Pi.mul_apply, Metric.unitSphere.coe_mul]
  change ((((w⁻¹ * z : Circle) : ℂ)) : ℍ) =
    (((torusLoop w)⁻¹ : sphere (0 : ℍ) 1) : ℍ) * ((z : ℂ) : ℍ)
  rw [Manifold.coe_inv_unitSphere_quaternion, coe_torusLoop, Circle.coe_mul,
    Circle.coe_inv_eq_conj, Quaternion.coeComplex_mul]
  congr 1
  ext <;> simp

/-- The `i`-coordinate of a quaternion, a continuous linear form. -/
def imICLM : ℍ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q.imI
      map_add' := fun _ _ => rfl
      map_smul' := fun c q => by simp }

/-- The continuous loop `z ↦ exp (i |Im z|)` of the unit quaternions, with corners at
`z = ±1`. -/
def cornerLoop : C(Circle, sphere (0 : ℍ) 1) :=
  ⟨fun z => torusLoop (Circle.exp |(z : ℂ).im|),
    torusLoop.contMDiff.continuous.comp (Circle.exp.continuous.comp
      (continuous_abs.comp (Complex.continuous_im.comp continuous_subtype_val)))⟩

/-- The loop group is smaller than the group of continuous loops: a continuous loop of `SU(2)`
with a corner, `z ↦ exp (i |Im z|)`, is the underlying map of no element of the loop group. -/
theorem exists_continuous_loop_ne_coe :
    ∃ f : C(Circle, sphere (0 : ℍ) 1),
      ∀ γ : LoopGroup (𝓡 3) (sphere (0 : ℍ) 1), (γ : Circle → sphere (0 : ℍ) 1) ≠ f := by
  refine ⟨cornerLoop, fun γ h => ?_⟩
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ => imICLM ((γ (Circle.exp s) : sphere (0 : ℍ) 1) : ℍ)) :=
    imICLM.contDiff.contMDiff.comp
      (contMDiff_coe_sphere.comp (γ.contMDiff.comp contMDiff_circleExp))
  have hd : DifferentiableAt ℝ (fun s : ℝ => Real.sin |Real.sin s|) 0 := by
    have h0 := (contMDiff_iff_contDiff.1 hsm).differentiable (by simp) 0
    have he : (fun s : ℝ => imICLM ((γ (Circle.exp s) : sphere (0 : ℍ) 1) : ℍ)) =
        fun s : ℝ => Real.sin |Real.sin s| := by
      funext s
      rw [h]
      change (((Circle.exp |((Circle.exp s : Circle) : ℂ).im| : Circle) : ℂ) : ℍ).imI = _
      rw [Quaternion.imI_coeComplex, Circle.coe_exp, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
    rwa [he] at h0
  have h1 : DifferentiableAt ℝ (fun s : ℝ => |Real.sin s|) 0 := by
    have ha : DifferentiableAt ℝ Real.arcsin (Real.sin |Real.sin 0|) := by
      rw [Real.sin_zero, abs_zero, Real.sin_zero]
      exact Real.differentiableAt_arcsin.2 ⟨by norm_num, by norm_num⟩
    refine (ha.comp (0 : ℝ) hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    change |Real.sin s| = Real.arcsin (Real.sin |Real.sin s|)
    rw [Real.arcsin_sin]
    · linarith [abs_nonneg (Real.sin s), Real.pi_pos]
    · linarith [Real.abs_sin_le_one s, Real.one_le_pi_div_two]
  have h2 : DifferentiableAt ℝ (fun u : ℝ => |u|) 0 := by
    have ha : DifferentiableAt ℝ Real.arcsin 0 :=
      Real.differentiableAt_arcsin.2 ⟨by norm_num, by norm_num⟩
    have h1' : DifferentiableAt ℝ (fun s : ℝ => |Real.sin s|) (Real.arcsin 0) := by
      rwa [Real.arcsin_zero]
    refine (h1'.comp (0 : ℝ) ha).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with u hu
    change |u| = |Real.sin (Real.arcsin u)|
    rw [Real.sin_arcsin hu.1.le hu.2.le]
  exact not_differentiableAt_abs_zero h2

end

end LoopGroup.Sanity

namespace LoopGroup.CentralExtension.Sanity

variable {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type}
  [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG} {G : Type} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] {l : ℕ}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (L : LoopGroup.CentralExtension I G l E)

/-- The central circle is central in the energy-circle extension `L̃G⁺ = L̃G ⋊ S¹`. -/
theorem centralCircle_mul_comm (z : Circle) (g : L.EnergyExtension) :
    L.centralCircle z * g = g * L.centralCircle z := by
  have hc := Subgroup.mem_center_iff.mp
    (L.central.1 (MonoidHom.mem_range.mpr ⟨z, rfl⟩)) g.left
  ext
  · show L.toGroupExtension.inl z * L.rotation 1 g.left =
      g.left * L.rotation g.right (L.toGroupExtension.inl z)
    rw [map_one, MulAut.one_apply, L.rotation_inl, hc]
  · simp [LoopGroup.CentralExtension.centralCircle]

/-- The central circle embeds in `L̃G⁺`. -/
theorem centralCircle_injective : Function.Injective L.centralCircle :=
  SemidirectProduct.inl_injective.comp L.toGroupExtension.inl_injective

/-- The central circle meets the energy circle trivially in `L̃G⁺`. -/
theorem centralCircle_eq_energyCircle (z w : Circle) :
    L.centralCircle z = L.energyCircle w ↔ z = 1 ∧ w = 1 := by
  constructor
  · intro h
    have h1 := congrArg SemidirectProduct.left h
    have h2 := congrArg SemidirectProduct.right h
    simp [LoopGroup.CentralExtension.centralCircle,
      LoopGroup.CentralExtension.energyCircle] at h1 h2
    exact ⟨L.toGroupExtension.inl_injective (h1.trans (map_one _).symm), h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Conjugation by the energy circle acts on `L̃G ⊆ L̃G⁺` by the rotation `L.rotation`. -/
theorem energyCircle_conj (w : Circle) (e : E) :
    L.energyCircle w * (SemidirectProduct.inl e : L.EnergyExtension) * (L.energyCircle w)⁻¹ =
      SemidirectProduct.inl (L.rotation w e) := by
  simp only [LoopGroup.CentralExtension.energyCircle]
  rw [← map_inv, SemidirectProduct.inl_aut]

/-- A power `wⁿ` is `1` for every `w` of the circle only for `n = 0`. -/
theorem eq_zero_of_forall_zpow_eq_one {n : ℤ} (h : ∀ w : Circle, w ^ n = 1) : n = 0 := by
  by_contra hn
  apply Circle.exp_pi_ne_one
  have := h (Circle.exp (Real.pi / n))
  rwa [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)] at this

/-- Commuting one-parameter subgroups have only one commutator exponent. -/
theorem hasCommutatorExponent_unique {φ ψ : ContMDiffMonoidMorphism (𝓡 1) I ∞ Circle G} {n n' : ℤ}
    (h : HasCommutatorExponent L.toGroupExtension φ ψ n)
    (h' : HasCommutatorExponent L.toGroupExtension φ ψ n') : n = n' := by
  obtain ⟨e, he⟩ := L.toGroupExtension.rightHom_surjective ⟨φ.toFun, φ.contMDiff_toFun⟩
  refine sub_eq_zero.1 (eq_zero_of_forall_zpow_eq_one fun w => ?_)
  obtain ⟨c, hc⟩ := L.toGroupExtension.rightHom_surjective (ContMDiffMap.const (ψ.toFun w))
  rw [zpow_sub, L.toGroupExtension.inl_injective ((h w e c he hc).symm.trans (h' w e c he hc)),
    mul_inv_cancel]

/-- The exponents on one-parameter subgroups are multiples of twice the level. -/
theorem two_mul_level_dvd {φ : ContMDiffMonoidMorphism (𝓡 1) I ∞ Circle G} {n : ℤ}
    (h : HasCommutatorExponent L.toGroupExtension φ φ n) : (2 * l : ℤ) ∣ n := by
  refine Int.mem_zmultiples_iff.1 ?_
  rw [← L.closure_exponent]
  exact AddSubgroup.subset_closure ⟨φ, h⟩

/-- An extension has only one level. -/
theorem level_unique {l' : ℕ} (L' : LoopGroup.CentralExtension I G l' E)
    (h : L'.toGroupExtension = L.toGroupExtension) : l' = l := by
  have h1 := L'.closure_exponent
  rw [h, L.closure_exponent] at h1
  have a := Int.mem_zmultiples_iff.1 (h1 ▸ AddSubgroup.mem_zmultiples (2 * l : ℤ))
  have b := Int.mem_zmultiples_iff.1 (h1.symm ▸ AddSubgroup.mem_zmultiples (2 * l' : ℤ))
  have := Int.dvd_antisymm (by positivity) (by positivity) a b
  omega

/-- If lifts of loops with commuting values commute, as in a split extension, the level is `0`. -/
theorem level_eq_zero_of_commute (h : ∀ e c : E,
    (∀ z, Commute (L.toGroupExtension.rightHom e z) (L.toGroupExtension.rightHom c z)) →
      Commute e c) : l = 0 := by
  have hle : AddSubgroup.closure {n | ∃ φ, HasCommutatorExponent L.toGroupExtension φ φ n} ≤ ⊥ := by
    rw [AddSubgroup.closure_le]
    rintro n ⟨φ, hn⟩
    refine eq_zero_of_forall_zpow_eq_one fun w => L.toGroupExtension.inl_injective ?_
    obtain ⟨e, he⟩ := L.toGroupExtension.rightHom_surjective ⟨φ.toFun, φ.contMDiff_toFun⟩
    obtain ⟨c, hc⟩ := L.toGroupExtension.rightHom_surjective (ContMDiffMap.const (φ.toFun w))
    have hcomm : Commute e c := h e c fun z => by
      rw [he, hc]
      exact (Commute.all z w).map φ.toMonoidHom
    rw [← hn w e c he hc, map_one, hcomm.eq, mul_inv_cancel_right, mul_inv_cancel]
  rw [L.closure_exponent, le_bot_iff, AddSubgroup.zmultiples_eq_bot] at hle
  omega

/-- A commutative Lie group, for example a torus or the trivial group, has no level-`l` central
extension of its loop group: `G` is to be simple. -/
theorem false_of_comm (L : LoopGroup.CentralExtension I G l E) (h : ∀ x y : G, x * y = y * x) : False := by
  obtain ⟨x, y, hxy⟩ := L.isSimple.1
  exact hxy (h x y)

section Representation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The trivial representation of `L̃G⁺` on `ℂ` is not positive energy: the central circle must
act by its defining character. -/
theorem not_isPositiveEnergy_one :
    ¬ L.IsPositiveEnergy (1 : L.EnergyExtension →* (ℂ →L[ℂ] ℂ)) := by
  intro h
  have := h.representation.1 (Circle.exp Real.pi) 1
  norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at this

theorem mem_energyEigenspace_iff {ρ : L.EnergyExtension →* (V →L[ℂ] V)} {n : ℤ} {v : V} :
    v ∈ L.energyEigenspace ρ n ↔
      ∀ w : Circle, ρ (L.energyCircle w) v = ((w : ℂ) ^ n) • v := by
  simp [LoopGroup.CentralExtension.energyEigenspace, sub_eq_zero]

/-- In a positive energy representation there is `N` such that no nonzero vector is acted on by
the energy circle through `w ↦ wⁿ` with `n < N`: energy is bounded below, not above. -/
theorem eq_zero_of_eigen_of_isPositiveEnergy {ρ : L.EnergyExtension →* (V →L[ℂ] V)}
    (hρ : L.IsPositiveEnergy ρ) : ∃ N : ℤ, ∀ n < N, ∀ v : V,
      (∀ w : Circle, ρ (L.energyCircle w) v = ((w : ℂ) ^ n) • v) → v = 0 := by
  obtain ⟨N, hN⟩ := hρ.eventually_bot
  refine ⟨N, fun n hn v hv => ?_⟩
  have hmem := (mem_energyEigenspace_iff L).2 hv
  rw [hN n hn] at hmem
  exact (Submodule.mem_bot ℂ).mp hmem

/-- Every representation on the zero Hilbert space is positive energy. -/
theorem isPositiveEnergy_of_subsingleton [Subsingleton V]
    (ρ : L.EnergyExtension →* (V →L[ℂ] V)) : L.IsPositiveEnergy ρ where
  representation := ⟨fun _ _ => Subsingleton.elim _ _,
    continuous_of_const fun _ _ => Subsingleton.elim _ _⟩
  finiteDimensional n := by
    have : Subsingleton (L.energyEigenspace ρ n) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    infer_instance
  orthogonal := fun i j _ v w => by
    rw [Subsingleton.elim ((L.energyEigenspace ρ j).subtypeₗᵢ w) 0, inner_zero_right]
  dense := Submodule.eq_top_iff'.2 fun x => (Subsingleton.elim 0 x) ▸ Submodule.zero_mem _
  eventually_bot := ⟨0, fun _ _ => (Submodule.eq_bot_iff _).2 fun x _ => Subsingleton.elim x 0⟩

/-- For a unitary representation the energy eigenspaces are automatically orthogonal, so that the
Hilbert direct sum needs only the density of their sum. -/
theorem orthogonalFamily_of_inner_eq (ρ : L.EnergyExtension →* (V →L[ℂ] V))
    (h : ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w) :
    OrthogonalFamily ℂ (fun n => L.energyEigenspace ρ n)
      fun n => (L.energyEigenspace ρ n).subtypeₗᵢ := by
  intro i j hij v w
  set z := Circle.exp (Real.pi / (j - i : ℤ))
  have hz : z ^ (j - i) = Circle.exp Real.pi := by
    rw [← Circle.exp_intCast_mul,
      mul_div_cancel₀ _ (Int.cast_ne_zero.mpr (sub_ne_zero.2 hij.symm))]
  have hc : (starRingEnd ℂ) ((z : ℂ) ^ i) * (z : ℂ) ^ j = -1 := by
    rw [map_zpow₀, ← Circle.coe_inv_eq_conj, ← Circle.coe_zpow, ← Circle.coe_zpow,
      ← Circle.coe_mul, inv_zpow, mul_comm, ← zpow_sub, hz, Circle.coe_exp, Complex.exp_pi_mul_I]
  have hv := (mem_energyEigenspace_iff L).1 v.2 z
  have hw := (mem_energyEigenspace_iff L).1 w.2 z
  have := h (L.energyCircle z) v w
  rw [hv, hw, inner_smul_left, inner_smul_right, ← mul_assoc, hc, neg_one_mul] at this
  simpa using neg_eq_self.1 this

/-- The sign of the level: if the exponent `m` on a circle subgroup were negative, lifts of that
loop would push the energy of a joint eigenvector below every bound. Here `c w` lifts the constant
loop `φ w` and acts by the weight `λ` on `v`, and the rotated lift `e` of the loop is
`wᵡ (c w)⁻¹ e`, as the rotation of loops requires. -/
theorem exponent_nonneg_of_isPositiveEnergy {ρ : L.EnergyExtension →* (V →L[ℂ] V)}
    (hρ : L.IsPositiveEnergy ρ) {m χ weight n : ℤ} {e : E} {c : Circle →* E}
    (hec : ∀ w, e * c w * e⁻¹ * (c w)⁻¹ = L.toGroupExtension.inl (w ^ m))
    (hrot : ∀ w, L.rotation w e = L.toGroupExtension.inl (w ^ χ) * (c w)⁻¹ * e) {v : V}
    (hv : v ≠ 0) (hn : ∀ w : Circle, ρ (L.energyCircle w) v = ((w : ℂ) ^ n) • v)
    (hw : ∀ w : Circle, ρ (SemidirectProduct.inl (c w)) v = ((w : ℂ) ^ weight) • v) : 0 ≤ m := by
  by_contra hm
  push Not at hm
  set g : L.EnergyExtension := SemidirectProduct.inl e
  have step : ∀ (a b : ℤ) (u : V), u ≠ 0 →
      (∀ w : Circle, ρ (SemidirectProduct.inl (c w)) u = ((w : ℂ) ^ a) • u) →
      (∀ w : Circle, ρ (L.energyCircle w) u = ((w : ℂ) ^ b) • u) →
      ρ g u ≠ 0 ∧
        (∀ w : Circle, ρ (SemidirectProduct.inl (c w)) (ρ g u) = ((w : ℂ) ^ (a - m)) • ρ g u) ∧
        ∀ w : Circle, ρ (L.energyCircle w) (ρ g u) = ((w : ℂ) ^ (χ + m - a + b)) • ρ g u := by
    intro a b u hu ha hb
    refine ⟨fun h0 => hu ?_, ?_⟩
    · simpa [← mul_apply_eq_comp, ← map_mul] using congrArg (ρ g⁻¹) h0
    have hC : ∀ w : Circle,
        ρ (SemidirectProduct.inl (c w)) (ρ g u) = ((w : ℂ) ^ (a - m)) • ρ g u := by
      intro w
      have hrw : c w * e = L.toGroupExtension.inl (w ^ (-m)) * (e * c w) := by
        rw [zpow_neg, map_inv, ← hec w]
        group
      rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, hrw, map_mul, map_mul,
        mul_apply_eq_comp, map_mul, map_mul, mul_apply_eq_comp, ha,
        map_smul]
      erw [hρ.representation.1 (w ^ (-m))]
      rw [smul_smul, Circle.coe_zpow, ← zpow_add₀ (Circle.coe_ne_zero w), neg_add_eq_sub]
    refine ⟨hC, fun w => ?_⟩
    have hR : L.energyCircle w * g =
        L.centralCircle (w ^ χ) *
          (SemidirectProduct.inl (c w⁻¹) * (g * L.energyCircle w)) := by
      rw [mul_inv_eq_iff_eq_mul.1 (energyCircle_conj L w e), hrot, map_mul, map_mul,
        map_inv c]
      simp only [g, LoopGroup.CentralExtension.centralCircle, MonoidHom.comp_apply, mul_assoc]
    rw [← mul_apply_eq_comp, ← map_mul, hR, map_mul, mul_apply_eq_comp,
      hρ.representation.1, map_mul, mul_apply_eq_comp, map_mul,
      mul_apply_eq_comp, hb, map_smul, map_smul, hC, smul_smul, smul_smul,
      Circle.coe_zpow, Circle.coe_inv, inv_zpow', ← zpow_add₀ (Circle.coe_ne_zero w),
      ← zpow_add₀ (Circle.coe_ne_zero w)]
    ring_nf
  obtain ⟨N, hN⟩ := eq_zero_of_eigen_of_isPositiveEnergy L hρ
  have key : ∀ k : ℕ, ∃ (a b : ℤ) (u : V), u ≠ 0 ∧
      (∀ w : Circle, ρ (SemidirectProduct.inl (c w)) u = ((w : ℂ) ^ a) • u) ∧
      (∀ w : Circle, ρ (L.energyCircle w) u = ((w : ℂ) ^ b) • u) ∧
      weight + k ≤ a ∧ 2 * b ≤ 2 * n + 2 * k * (χ - weight + m) - k * (k - 1) := by
    intro k
    induction k with
    | zero => exact ⟨weight, n, v, hv, hw, hn, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨a, b, u, hu, ha, hb, hak, hbk⟩ := ih
      obtain ⟨h0, h1, h2⟩ := step a b u hu ha hb
      refine ⟨_, _, _, h0, h1, h2, by push_cast; omega, ?_⟩
      push_cast
      nlinarith
  set k := (2 * (|χ - weight + m| + |n| + |N|) + 3).toNat
  obtain ⟨a, b, u, hu, -, hb, -, hbk⟩ := key k
  refine hu (hN b ?_ u hb)
  have hk : (k : ℤ) = 2 * (|χ - weight + m| + |n| + |N|) + 3 := Int.toNat_of_nonneg (by positivity)
  nlinarith [le_abs_self (χ - weight + m), le_abs_self n, neg_abs_le N, abs_nonneg n,
    abs_nonneg N, abs_nonneg (χ - weight + m)]

end Representation

/-- The central circle carries its own topology: no neighbourhood system of `1` in `L̃G` swallows
a central element other than `1`. -/
theorem exists_isOpen_separating (L : LoopGroup.CentralExtension I G l E) (z : Circle) (hz : z ≠ 1) :
    ∃ U : Set E, IsOpen U ∧ 1 ∈ U ∧ L.toGroupExtension.inl z ∉ U := by
  obtain ⟨U, hU, hUz⟩ := L.central.2.toIsInducing.isOpen_iff.1
    (isOpen_compl_singleton (x := z))
  refine ⟨U, hU, ?_, fun h => ?_⟩
  · have : (1 : Circle) ∈ L.toGroupExtension.inl ⁻¹' U := hUz ▸ hz.symm
    simpa using this
  · have : z ∈ L.toGroupExtension.inl ⁻¹' U := h
    rw [hUz] at this
    exact this rfl

end LoopGroup.CentralExtension.Sanity

namespace LoopGroup.CentralExtension.Sanity

open Metric UnitQuaternionLoop DiagonalPhase
open scoped Quaternion

noncomputable section

attribute [local instance] Manifold.finrank_real_quaternion_fact
  Manifold.lieGroup_unitSphere_quaternion finrank_real_complex_fact'
  UnitQuaternionLoop.lieGroup_smooth UnitQuaternionLoop.isTopologicalGroup_unitQuat

/-! ### The level-`0` extension of the loop group of `SU(2)` -/

/-- The central extension of `L SU(2)` at level `0` is the split one, with the rotation of
loops. -/
def levelZero : LoopGroup.CentralExtension (𝓡 3) UnitQuat 0 SplitLoop where
  compactSpace := inferInstance
  connectedSpace := connectedSpace_unitQuat
  isSimple := ⟨exists_not_commute, fun N h1 h2 h3 => Quaternion.eq_bot_or_eq_top_of_normal N h1 h2 h3⟩
  toGroupExtension := splitExtension
  central := ⟨range_inl_le_center, isClosedEmbedding_inl⟩
  continuous_eval := UnitQuaternionLoop.continuous_eval
  exists_lift := UnitQuaternionLoop.exists_lift
  rotation := splitRotation
  continuous_rotation := UnitQuaternionLoop.continuous_rotation
  rightHom_rotation _ _ _ := rfl
  rotation_inl _ _ := SplitLoop.ext (ContMDiffMap.ext fun _ => rfl) rfl
  exists_exponent φ ψ hφψ := ⟨0, fun w _ _ he hc =>
    commutator_eq_inl_zero (fun z => hφψ z w) he hc w, fun _ _ he hf =>
    commutator_eq_inl_zero (fun z => hφψ z z) he hf _⟩
  exponent_nonneg φ n h :=
    (eq_zero_of_commutator (δ := fun w => ContMDiffMap.const (φ.toFun w))
      (fun w z => (Commute.all z w).map φ.toMonoidHom) h).ge
  closure_exponent := by
    rw [Nat.cast_zero, mul_zero, AddSubgroup.zmultiples_zero_eq_bot, eq_bot_iff,
      AddSubgroup.closure_le]
    rintro n ⟨φ, h⟩
    exact eq_zero_of_commutator (δ := fun w => ContMDiffMap.const (φ.toFun w))
      (fun w z => (Commute.all z w).map φ.toMonoidHom) h

/-- The split extension of `L SU(2)` is that of level `0` and of no other level. -/
theorem level_eq_zero_of_split {l : ℕ} (L : LoopGroup.CentralExtension (𝓡 3) UnitQuat l SplitLoop)
    (h : L.toGroupExtension = splitExtension) : l = 0 :=
  level_eq_zero_of_commute L fun e c hc => commute_splitLoop fun z => by
    simp only [h] at hc
    exact hc z

/-! ### A positive energy representation at level `0` -/

/-- The character `(γ, z, w) ↦ z wⁿ` of the level-`0` group `L̃G⁺`. -/
def levelChar (n : ℕ) : levelZero.EnergyExtension →* Circle :=
  SemidirectProduct.lift
    { toFun := SplitLoop.phase
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    (powMonoidHom n) fun w => MonoidHom.ext fun x => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        MonoidHom.coe_mk, OneHom.coe_mk, mul_inv_cancel_comm]
      rfl

/-- The representation on `ℓ²(ℕ)` in which `(γ, z, w)` multiplies `eₙ` by `z wⁿ`. -/
def hardyRep : levelZero.EnergyExtension →* (EllTwo →L[ℂ] EllTwo) :=
  (unitary (EllTwo →L[ℂ] EllTwo)).subtype.comp
    (Unitary.linearIsometryEquiv.symm.toMonoidHom.comp (diagHom.comp (MonoidHom.pi levelChar)))

theorem hardyRep_apply (g : levelZero.EnergyExtension) (f : EllTwo) (n : ℕ) :
    (hardyRep g f) n = levelChar n g * f n := rfl

theorem levelChar_inr (n : ℕ) (w : Circle) : levelChar n (levelZero.energyCircle w) = w ^ n := by
  simp [levelChar, LoopGroup.CentralExtension.energyCircle]

theorem levelChar_centralCircle (n : ℕ) (z : Circle) :
    levelChar n (levelZero.centralCircle z) = z := by
  simp [levelChar, LoopGroup.CentralExtension.centralCircle]
  rfl

theorem hardyRep_energy_apply (w : Circle) (f : EllTwo) (n : ℕ) :
    (hardyRep (levelZero.energyCircle w) f) n = (w : ℂ) ^ n * f n := by
  rw [hardyRep_apply, levelChar_inr, Circle.coe_pow]

theorem eq_zero_of_mem_energyEigenspace {k : ℤ} {f : EllTwo}
    (hf : f ∈ levelZero.energyEigenspace hardyRep k) {m : ℕ} (hm : (m : ℤ) ≠ k) :
    f m = 0 := by
  simp only [LoopGroup.CentralExtension.energyEigenspace, Submodule.mem_iInf,
    LinearMap.mem_ker] at hf
  have hmk : ((m : ℤ) - k : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hm
  set w := Circle.exp (Real.pi / ((m : ℤ) - k : ℝ))
  have h := congrArg (fun g : EllTwo => g m) (hf w)
  simp only [ContinuousLinearMap.coe_coe, _root_.sub_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub,
    lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, hardyRep_energy_apply, smul_eq_mul,
    lp.coeFn_zero, Pi.zero_apply, ← sub_mul] at h
  rcases mul_eq_zero.1 h with h | h
  · exfalso
    have hw : w ^ ((m : ℤ) - k) = Circle.exp Real.pi := by
      rw [← Circle.exp_intCast_mul]
      congr 1
      rw [Int.cast_sub, mul_div_cancel₀ _ hmk]
    have h1 : w ^ (m : ℤ) = w ^ k := by
      apply Circle.coe_injective
      rw [Circle.coe_zpow, Circle.coe_zpow, zpow_natCast]
      exact sub_eq_zero.1 h
    rw [zpow_sub, h1, mul_inv_cancel] at hw
    exact Circle.exp_pi_ne_one hw.symm
  · exact h

theorem single_mem_energyEigenspace (m : ℕ) (c : ℂ) :
    lp.single 2 m c ∈ levelZero.energyEigenspace hardyRep m := by
  simp only [LoopGroup.CentralExtension.energyEigenspace, Submodule.mem_iInf,
    LinearMap.mem_ker]
  intro w
  refine lp.ext (funext fun j => ?_)
  simp only [ContinuousLinearMap.coe_coe, _root_.sub_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub,
    lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, hardyRep_energy_apply, smul_eq_mul,
    lp.coeFn_zero, Pi.zero_apply, zpow_natCast]
  by_cases hj : j = m
  · subst hj; ring
  · simp [lp.single_apply, hj]

theorem energyEigenspace_le (k : ℤ) :
    levelZero.energyEigenspace hardyRep k ≤ ℂ ∙ lp.single 2 k.toNat (1 : ℂ) := by
  intro f hf
  refine Submodule.mem_span_singleton.2 ⟨f k.toNat, lp.ext (funext fun m => ?_)⟩
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hm : m = k.toNat
  · subst hm; simp [lp.single_apply]
  · simp only [lp.single_apply, Pi.single_apply, hm, if_false, mul_zero]
    exact (eq_zero_of_mem_energyEigenspace hf (m := m) fun h => hm (by omega)).symm

/-- A positive energy representation at level `0`: `eₙ` has energy `n` for `n ≥ 0`, there is no
negative energy, and the central circle acts by `z`. -/
theorem isPositiveEnergy_hardyRep : levelZero.IsPositiveEnergy hardyRep where
  representation := ⟨fun z v => lp.ext (funext fun n => by
      rw [hardyRep_apply, levelChar_centralCircle, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]),
    continuous_diagIso_prod (u := fun (x : SplitLoop × Circle) n => levelChar n ⟨x.1, x.2⟩)
      fun n => ((SplitLoop.continuous_phase.comp continuous_fst).mul
        (continuous_snd.pow n)).congr fun x => by simp [levelChar, SemidirectProduct.lift]⟩
  finiteDimensional k := Submodule.finiteDimensional_of_le (energyEigenspace_le k)
  orthogonal := orthogonalFamily_of_inner_eq levelZero hardyRep fun g v w =>
    (diagHom (fun n => levelChar n g)).inner_map_map v w
  dense := by
    refine Submodule.eq_top_iff'.2 fun f => ?_
    set S := ⨆ n : ℤ, levelZero.energyEigenspace hardyRep n
    have hs := lp.hasSum_single (p := 2) (by norm_num) f
    refine S.isClosed_topologicalClosure.mem_of_tendsto hs
      (Filter.Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ =>
        S.le_topologicalClosure ?_)
    exact Submodule.mem_iSup_of_mem (i : ℤ) (single_mem_energyEigenspace i (f i))
  eventually_bot := ⟨0, fun k hk => (Submodule.eq_bot_iff _).2 fun f hf =>
    lp.ext (funext fun m => eq_zero_of_mem_energyEigenspace hf (by omega))⟩

end

end LoopGroup.CentralExtension.Sanity
