/-
Torsors under smooth affine groups have models over algebras of finite type.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Chart
import Canon.Lemmas.RingTheory.FiniteTypeSource
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.TensorProduct.DirectLimitFG

/-!
# Models of affine torsors

Let `G = Spec H` be smooth over a field `k` and `Spec A` a torsor under it over `Spec B`.  Then
`A` is smooth over `B`, so it is the base change of a smooth algebra over a subalgebra of finite
type of `B`.  The model is flat, so it and its tensor products sit inside those of `A`; after
enlarging the subalgebra it is faithfully flat and stable under the coaction and contains the
coefficients of the inverse of the shear map, so it is a torsor.

See more: EGA IV, §8 and 11.2.6; Stacks Project, Tag 0CMZ.

## Main results

* `Algebra.exists_fg_faithfullyFlat`
* `RightComodule.IsAlgebraCoaction.exists_coaction_of_injective`
* `HopfAlgebra.AffineTorsor.exists_finiteType_model`
-/

noncomputable section

universe u

open TensorProduct

namespace Algebra

/-- A smooth algebra that becomes faithfully flat over `B` is faithfully flat over every large
enough subalgebra of `B`. -/
theorem exists_fg_faithfullyFlat {R B A : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A] [Module.FaithfullyFlat B (B ⊗[R] A)] :
    ∃ C : Subalgebra R B, C.FG ∧
      ∀ C' : Subalgebra R B, C ≤ C' → Module.FaithfullyFlat C' (C' ⊗[R] A) := by
  classical
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := R) (S := A)
      ).isOpen_range.isClosed_compl
  have hJB : J.map (algebraMap R B) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := B) (B := B ⊗[R] A)
      ⟨m, hm.isPrime⟩
    have hmem : PrimeSpectrum.comap (algebraMap R B) ⟨m, hm.isPrime⟩ ∈
        Set.range (PrimeSpectrum.comap (algebraMap R A)) := by
      refine ⟨PrimeSpectrum.comap (Algebra.TensorProduct.includeRight :
        A →ₐ[R] B ⊗[R] A).toRingHom Q, ?_⟩
      rw [← hQ, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
      exact congrArg (fun φ => PrimeSpectrum.comap φ Q) (RingHom.ext fun r =>
        ((Algebra.TensorProduct.includeRight : A →ₐ[R] B ⊗[R] A).commutes r).trans
          (IsScalarTower.algebraMap_apply R B (B ⊗[R] A) r))
    refine (hJ.ge ?_ : PrimeSpectrum.comap (algebraMap R B) ⟨m, hm.isPrime⟩ ∈ _) hmem
    exact fun g hg => hle (Ideal.mem_map_of_mem _ hg)
  obtain ⟨n, c, g, hcg⟩ := Submodule.mem_span_set'.1
    (hJB.ge Submodule.mem_top : (1 : B) ∈ J.map (algebraMap R B))
  refine ⟨adjoin R (Set.range c), Subalgebra.fg_def.2 ⟨_, Set.finite_range c, rfl⟩,
    fun C' hC' => Module.FaithfullyFlat.of_comap_surjective fun q => ?_⟩
  refine FiniteType.mem_range_comap_baseChange q (by_contra fun h => ?_)
  have hle : ∀ x ∈ J, algebraMap R C' x ∈ q.asIdeal := fun x hx => hJ.le h hx
  refine q.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  choose g' hg' hgg' using fun i => (g i).2
  have h1 : (1 : C') = ∑ i, (⟨c i, hC' (subset_adjoin ⟨i, rfl⟩)⟩ : C') * algebraMap R C' (g' i) :=
    Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hcg.symm.trans (Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (hgg' i).symm))
  rw [h1]
  exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (hle _ (hg' i))

end Algebra

namespace RightComodule.IsAlgebraCoaction

/-- A coaction restricts to an algebra that injects with a stable image. -/
theorem exists_coaction_of_injective {k H A A' : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] {P : RightComodule k H A}
    (hP : P.IsAlgebraCoaction) {j : A' →ₐ[k] A} (hj : Function.Injective j)
    (h : ∀ x, P.coact (j x) ∈ (Algebra.TensorProduct.map j (AlgHom.id k H)).range) :
    ∃ Q : RightComodule k H A', Q.IsAlgebraCoaction ∧ Q.IsEquivariant P j.toLinearMap := by
  let M := Algebra.TensorProduct.map j (AlgHom.id k H)
  have hM : Function.Injective M :=
    Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap hj
  let ρ : A' →ₐ[k] A' ⊗[k] H := (AlgEquiv.ofInjective M hM).symm.toAlgHom.comp
    ((hP.algHom.comp j).codRestrict M.range h)
  have key : ∀ x, j.toLinearMap.rTensor H (ρ x) = P.coact (j x) := fun x =>
    congrArg Subtype.val ((AlgEquiv.ofInjective M hM).apply_symm_apply
      ((hP.algHom.comp j).codRestrict M.range h x))
  refine ⟨RightComodule.ofAlgHom ρ (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => hj ?_),
    RightComodule.isAlgebraCoaction_ofAlgHom _ _, LinearMap.ext key⟩
  · refine Module.Flat.rTensor_preserves_injective_linearMap (M := H ⊗[k] H) j.toLinearMap hj ?_
    have hnat : ∀ z : A' ⊗[k] H, j.toLinearMap.rTensor (H ⊗[k] H)
        (TensorProduct.assoc k A' H H (ρ.toLinearMap.rTensor H z)) =
          TensorProduct.assoc k A H H (P.coact.rTensor H (j.toLinearMap.rTensor H z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a c =>
        simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, ← key a]
        induction ρ a using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
        | tmul b d => simp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hnat]
    rw [AlgHom.toLinearMap_apply, key, P.assoc_rTensor_coact, ← key]
    simp only [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
      AlgHom.toLinearMap_apply]
    exact (RightComodule.rid_lTensor_rTensor j.toLinearMap _ (ρ x)).symm.trans
      ((congrArg _ (congrArg _ (key x))).trans (P.rid_lTensor_counit_coact (j x)))

end RightComodule.IsAlgebraCoaction

namespace HopfAlgebra.AffineTorsor

open RightComodule

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]

section Model

variable {R A₀ : Type u} [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
  [CommRing A₀] [Algebra R A₀] {T : AffineTorsor k H B} [Algebra R T.A] [IsScalarTower R B T.A]
  (e : T.A ≃ₐ[B] B ⊗[R] A₀)

/-- The map to a torsor from a model over a subalgebra. -/
def modelMap (C : Subalgebra R B) : C ⊗[R] A₀ →ₐ[k] T.A :=
  (e.symm.toAlgHom.restrictScalars k).comp
    ((Algebra.TensorProduct.map C.val (AlgHom.id R A₀)).restrictScalars k)

omit [IsScalarTower R B T.A] [Algebra R T.A] in
/-- The value of the map on a pure tensor. -/
theorem modelMap_tmul (C : Subalgebra R B) (c : C) (a : A₀) :
    modelMap e C (c ⊗ₜ a) = e.symm ((c : B) ⊗ₜ a) :=
  rfl

omit [IsScalarTower R B T.A] [Algebra R T.A] in
/-- The map lies over the inclusion. -/
theorem modelMap_tmul_one (C : Subalgebra R B) (c : C) :
    modelMap e C (c ⊗ₜ 1) = algebraMap B T.A c :=
  e.symm.commutes (c : B)

omit [IsScalarTower R B T.A] [Algebra R T.A] in
/-- The map of a flat model is injective. -/
theorem injective_modelMap [Module.Flat R A₀] (C : Subalgebra R B) :
    Function.Injective (modelMap e C) :=
  e.symm.injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap C.val.toLinearMap Subtype.val_injective)

omit [IsScalarTower R B T.A] [Algebra R T.A] in
/-- The models grow with the subalgebra. -/
theorem range_modelMap_mono {C C' : Subalgebra R B} (h : C ≤ C') :
    (modelMap e C).range ≤ (modelMap e C').range := by
  rintro _ ⟨x, rfl⟩
  refine ⟨Algebra.TensorProduct.map (Subalgebra.inclusion h) (AlgHom.id R A₀) x, ?_⟩
  show modelMap e C' _ = modelMap e C x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c a => rfl

omit [IsScalarTower R B T.A] [Algebra R T.A] in
/-- Finitely many functions lie in one model. -/
theorem exists_fg_mem_range_modelMap (s : Finset T.A) :
    ∃ C : Subalgebra R B, C.FG ∧ ∀ a ∈ s, a ∈ (modelMap e C).range := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, Subalgebra.fg_bot, fun a ha => (Finset.notMem_empty a ha).elim⟩
  | insert a s _ ih =>
    obtain ⟨C, hC, hs⟩ := ih
    obtain ⟨C₁, hC₁, t, ht⟩ := TensorProduct.Algebra.exists_of_fg (e a)
    refine ⟨C ⊔ C₁, hC.sup hC₁, fun x hx => ?_⟩
    obtain rfl | hx := Finset.mem_insert.1 hx
    · exact range_modelMap_mono e le_sup_right
        ⟨t, (congrArg e.symm ht).trans (e.symm_apply_apply _)⟩
    · exact range_modelMap_mono e le_sup_left (hs x hx)

omit [IsScalarTower R B T.A] [Algebra R T.A] in
/-- A model is stable under the coaction once it is so on generators. -/
theorem coact_modelMap_mem_range {C : Subalgebra R B} {g : Set A₀} (hg : Algebra.adjoin R g = ⊤)
    (h : ∀ a ∈ g, T.coaction.coact (modelMap e C (1 ⊗ₜ a)) ∈
      (Algebra.TensorProduct.map (modelMap e C) (AlgHom.id k H)).range) (x : C ⊗[R] A₀) :
    T.coaction.coact (modelMap e C x) ∈
      (Algebra.TensorProduct.map (modelMap e C) (AlgHom.id k H)).range := by
  set M := Algebra.TensorProduct.map (modelMap e C) (AlgHom.id k H)
  have hc : ∀ c : C, T.coaction.coact (modelMap e C (c ⊗ₜ 1)) ∈ M.range := fun c => by
    refine ⟨(c ⊗ₜ 1) ⊗ₜ 1, ?_⟩
    refine Eq.trans ?_ ((congrArg T.coaction.coact (modelMap_tmul_one e C c)).trans
      (mem_invariants.mp (T.isTorsor.isInvariantOver (c : B)))).symm
    exact congrArg (· ⊗ₜ (1 : H)) (modelMap_tmul_one e C c)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul c a =>
    rw [show c ⊗ₜ[R] a = c ⊗ₜ 1 * 1 ⊗ₜ a by simp, map_mul, T.isAlgebraCoaction.coact_mul]
    refine mul_mem (hc c) ?_
    have ha : a ∈ Algebra.adjoin R g := hg ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact h a ha
    | algebraMap r =>
      rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul r]
      exact hc _
    | add a b _ _ ha hb => rw [tmul_add, map_add, map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [show (1 : C) ⊗ₜ[R] (a * b) = (1 : C) ⊗ₜ a * (1 : C) ⊗ₜ b by simp, map_mul,
        T.isAlgebraCoaction.coact_mul]
      exact mul_mem ha hb

/-- Two copies of the map to the torsor. -/
def modelPair (C : Subalgebra R B) :
    (C ⊗[R] A₀) ⊗[C] (C ⊗[R] A₀) →ₐ[k] T.A ⊗[B] T.A :=
  pairing (((Algebra.TensorProduct.includeLeft : T.A →ₐ[B] T.A ⊗[B] T.A).restrictScalars k).comp
    (modelMap e C))
    (((Algebra.TensorProduct.includeRight : T.A →ₐ[B] T.A ⊗[B] T.A).restrictScalars k).comp
    (modelMap e C))
    fun c => (congrArg (· ⊗ₜ[B] (1 : T.A)) (modelMap_tmul_one e C c)).trans
      ((Algebra.TensorProduct.tmul_one_eq_one_tmul (c : B)).trans
        (congrArg ((1 : T.A) ⊗ₜ[B] ·) (modelMap_tmul_one e C c)).symm)

omit [IsScalarTower R B T.A] [Algebra R T.A] in
/-- The value on a pure tensor. -/
theorem modelPair_tmul (C : Subalgebra R B) (a b : C ⊗[R] A₀) :
    modelPair e C (a ⊗ₜ b) = modelMap e C a ⊗ₜ modelMap e C b :=
  (pairing_tmul _ _ _ a b).trans (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _) |>.trans
    (by rw [one_mul, mul_one]; rfl)

/-- Two copies of a flat model are two copies inside the torsor. -/
theorem injective_modelPair [Module.Flat R A₀] (C : Subalgebra R B) :
    Function.Injective (modelPair e C) := by
  have : IsScalarTower k R T.A := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R B T.A, ← IsScalarTower.algebraMap_apply k R B,
      ← IsScalarTower.algebraMap_apply k B T.A]
  let jR : C ⊗[R] A₀ →ₐ[R] T.A :=
    { (modelMap e C).toRingHom with
      commutes' := fun r => (modelMap_tmul_one e C (algebraMap R C r)).trans
        (IsScalarTower.algebraMap_apply R B T.A r).symm }
  let W := Algebra.TensorProduct.map jR (AlgHom.id R A₀)
  let κ := Algebra.TensorProduct.cancelBaseChange R C (C ⊗[R] A₀) (C ⊗[R] A₀) A₀
  let ω : T.A →ₐ[k] T.A ⊗[R] A₀ :=
    ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom R B T.A)
        (AlgHom.id R A₀)).restrictScalars k).comp (e.toAlgHom.restrictScalars k)
  let N : T.A ⊗[B] T.A →ₐ[k] T.A ⊗[R] A₀ :=
    pairing ((Algebra.TensorProduct.includeLeft : T.A →ₐ[R] T.A ⊗[R] A₀).restrictScalars k) ω
      fun b => by simp [ω]
  have hN : ∀ z, N (modelPair e C z) = W (κ z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      induction b using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero]
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul c b =>
        have he : e (modelMap e C (c ⊗ₜ b)) = (c : B) ⊗ₜ b := e.apply_symm_apply _
        have hjR : jR (c • a) = algebraMap B T.A c * modelMap e C a :=
          (congrArg jR (Algebra.smul_def c a)).trans ((map_mul (modelMap e C) _ _).trans
            (congrArg (· * modelMap e C a) (modelMap_tmul_one e C c)))
        rw [modelPair_tmul, show κ (a ⊗ₜ (c ⊗ₜ b)) = (c • a) ⊗ₜ b from
          Algebra.TensorProduct.cancelBaseChange_tmul ..]
        show N (modelMap e C a ⊗ₜ modelMap e C (c ⊗ₜ b)) = jR (c • a) ⊗ₜ b
        rw [hjR]
        refine (pairing_tmul _ _ _ _ _).trans ?_
        show modelMap e C a ⊗ₜ[R] (1 : A₀) *
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom R B T.A) (AlgHom.id R A₀)
            (e (modelMap e C (c ⊗ₜ b))) = _
        rw [he, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_comm]
        rfl
  refine Function.Injective.of_comp (f := N) ?_
  rw [show (N ∘ modelPair e C) = W ∘ κ from funext hN]
  exact (Module.Flat.rTensor_preserves_injective_linearMap jR.toLinearMap
    (injective_modelMap e C)).comp κ.injective

omit [IsScalarTower R B T.A] [Algebra R T.A] in
/-- The coaction of a flat model fixes its base. -/
theorem isInvariantOver_model [Module.Flat R A₀] {C : Subalgebra R B}
    {Q : RightComodule k H (C ⊗[R] A₀)}
    (hQj : Q.IsEquivariant T.coaction (modelMap e C).toLinearMap) : Q.IsInvariantOver C :=
  fun c => mem_invariants.2 <| Module.Flat.rTensor_preserves_injective_linearMap (M := H)
    (modelMap e C).toLinearMap (injective_modelMap e C) <| by
    refine (hQj.apply (c ⊗ₜ 1)).trans ?_
    refine (congrArg _ (modelMap_tmul_one e C c)).trans ((mem_invariants.mp
      (T.isTorsor.isInvariantOver (c : B))).trans ?_)
    exact congrArg (· ⊗ₜ (1 : H)) (modelMap_tmul_one e C c).symm

/-- A flat stable model whose shear map reaches generators of the group is a torsor. -/
theorem bijective_relShear_model [Module.Flat R A₀] {C : Subalgebra R B}
    {Q : RightComodule k H (C ⊗[R] A₀)} (hQ : Q.IsAlgebraCoaction)
    (hQj : Q.IsEquivariant T.coaction (modelMap e C).toLinearMap)
    {h : Set H} (hh : Algebra.adjoin k h = ⊤)
    (hγ : ∀ x ∈ h, T.isTorsor.shearInv (1 ⊗ₜ x) ∈ Submodule.span k
      (Set.image2 (fun a b => a ⊗ₜ[B] b) ((modelMap e C).range : Set T.A)
        ((modelMap e C).range : Set T.A))) :
    Function.Bijective (hQ.relShear (isInvariantOver_model e hQj)) := by
  have hQR := isInvariantOver_model e hQj
  let M := Algebra.TensorProduct.map (modelMap e C) (AlgHom.id k H)
  have hM : Function.Injective M := Module.Flat.rTensor_preserves_injective_linearMap
    (modelMap e C).toLinearMap (injective_modelMap e C)
  have hshear : ∀ z, M (hQ.relShear hQR z) =
      T.isAlgebraCoaction.relShear T.isTorsor.isInvariantOver (modelPair e C z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      rw [IsAlgebraCoaction.relShear_tmul, modelPair_tmul, IsAlgebraCoaction.relShear_tmul,
        map_mul, show M (Q.coact b) = T.coaction.coact (modelMap e C b) from hQj.apply b,
        Algebra.TensorProduct.map_tmul, map_one]
  have hinj : Function.Injective (hQ.relShear hQR) := by
    refine Function.Injective.of_comp (f := M) ?_
    rw [show (M ∘ hQ.relShear hQR) = _ ∘ modelPair e C from funext hshear]
    exact T.isTorsor.bijective_relShear.1.comp (injective_modelPair e C)
  refine ⟨hinj, fun z => ?_⟩
  show z ∈ ((hQ.relShear hQR).restrictScalars k).range
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul a x =>
    rw [show a ⊗ₜ[k] x = a ⊗ₜ 1 * 1 ⊗ₜ x by simp]
    refine mul_mem ⟨a ⊗ₜ 1, by simp [hQ.coact_one]⟩ ?_
    have hx : x ∈ Algebra.adjoin k h := hh ▸ Algebra.mem_top
    refine (Algebra.adjoin_le (S := (((hQ.relShear hQR).restrictScalars k).range).comap
      Algebra.TensorProduct.includeRight) fun x hx => ?_) hx
    obtain ⟨y, hy⟩ : T.isTorsor.shearInv (1 ⊗ₜ x) ∈
        LinearMap.range (modelPair e C).toLinearMap := by
      refine Submodule.span_le.2 ?_ (hγ x hx)
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨a ⊗ₜ b, modelPair_tmul e C a b⟩
    refine ⟨y, hM ?_⟩
    refine (hshear y).trans ?_
    rw [show modelPair e C y = _ from hy, T.isTorsor.relShear_shearInv]
    show _ = M (1 ⊗ₜ x)
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl

omit [IsScalarTower R B T.A] [Algebra R T.A] in
/-- A finitely generated subalgebra carries the coefficients of the coaction on given functions
and of the inverse of the shear map on given elements of the group. -/
theorem exists_fg_coefficients (g : Finset A₀) (h : Finset H) :
    ∃ C₁ : Subalgebra R B, C₁.FG ∧ ∀ C : Subalgebra R B, C₁ ≤ C →
      (∀ a ∈ g, T.coaction.coact (modelMap e C (1 ⊗ₜ a)) ∈
        (Algebra.TensorProduct.map (modelMap e C) (AlgHom.id k H)).range) ∧
      ∀ x ∈ h, T.isTorsor.shearInv (1 ⊗ₜ x) ∈ Submodule.span k
        (Set.image2 (fun a b => a ⊗ₜ[B] b) ((modelMap e C).range : Set T.A)
          ((modelMap e C).range : Set T.A)) := by
  classical
  choose S hS using fun z : T.A ⊗[k] H => TensorProduct.exists_finset z
  choose S' hS' using fun z : T.A ⊗[B] T.A => TensorProduct.exists_finset z
  let ρ : A₀ → T.A ⊗[k] H := fun a => T.coaction.coact (e.symm (1 ⊗ₜ a))
  let γ : H → T.A ⊗[B] T.A := fun x => T.isTorsor.shearInv (1 ⊗ₜ x)
  let s : Finset T.A := (g.biUnion fun a => (S (ρ a)).image Prod.fst) ∪
    ((h.biUnion fun x => (S' (γ x)).image Prod.fst) ∪ h.biUnion fun x => (S' (γ x)).image Prod.snd)
  obtain ⟨C₁, hC₁, hs⟩ := exists_fg_mem_range_modelMap e s
  refine ⟨C₁, hC₁, fun C hC => ?_⟩
  have hsC : ∀ a ∈ s, a ∈ (modelMap e C).range := fun a ha =>
    range_modelMap_mono e hC (hs a ha)
  refine ⟨fun a ha => ?_, fun x hx => ?_⟩
  · rw [modelMap_tmul, OneMemClass.coe_one,
      show T.coaction.coact (e.symm (1 ⊗ₜ a)) = _ from hS (ρ a)]
    refine sum_mem fun p hp => ?_
    obtain ⟨y, hy⟩ := hsC p.1 (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image_of_mem _ hp⟩))
    exact ⟨y ⊗ₜ p.2, congrArg (· ⊗ₜ p.2) hy⟩
  · rw [show T.isTorsor.shearInv (1 ⊗ₜ x) = _ from hS' (γ x)]
    refine sum_mem fun p hp => Submodule.subset_span ⟨p.1, hsC _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ hp⟩))),
      p.2, hsC _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ hp⟩))), rfl⟩

omit [IsScalarTower R B T.A] [Algebra R T.A] in
/-- A flat model stable on generators is a comodule algebra. -/
theorem exists_model_coaction [Module.Flat R A₀] {C : Subalgebra R B} {g : Set A₀}
    (hg : Algebra.adjoin R g = ⊤)
    (h : ∀ a ∈ g, T.coaction.coact (modelMap e C (1 ⊗ₜ a)) ∈
      (Algebra.TensorProduct.map (modelMap e C) (AlgHom.id k H)).range) :
    ∃ Q : RightComodule k H (C ⊗[R] A₀), Q.IsAlgebraCoaction ∧
      Q.IsEquivariant T.coaction (modelMap e C).toLinearMap :=
  IsAlgebraCoaction.exists_coaction_of_injective (j := modelMap e C) T.isAlgebraCoaction
    (injective_modelMap e C) (coact_modelMap_mem_range e hg h)

omit [IsScalarTower R B T.A] [Algebra R T.A] in
/-- The map of a model lies over the inclusion. -/
theorem modelMap_algebraMap (C : Subalgebra R B) (c : C) :
    modelMap e C (algebraMap C (C ⊗[R] A₀) c) = algebraMap B T.A (C.val.restrictScalars k c) :=
  modelMap_tmul_one e C c

/-- A faithfully flat model with the coefficients of the torsor is a torsor over its base. -/
theorem exists_modelTorsor [Module.Flat R A₀] {C : Subalgebra R B}
    (hff : Module.FaithfullyFlat C (C ⊗[R] A₀)) {g : Set A₀} (hg : Algebra.adjoin R g = ⊤)
    (hst : ∀ a ∈ g, T.coaction.coact (modelMap e C (1 ⊗ₜ a)) ∈
      (Algebra.TensorProduct.map (modelMap e C) (AlgHom.id k H)).range)
    {h : Set H} (hh : Algebra.adjoin k h = ⊤)
    (hγ : ∀ x ∈ h, T.isTorsor.shearInv (1 ⊗ₜ x) ∈ Submodule.span k
      (Set.image2 (fun a b => a ⊗ₜ[B] b) ((modelMap e C).range : Set T.A)
        ((modelMap e C).range : Set T.A))) :
    ∃ T₁ : AffineTorsor k H C, Nonempty (Hom (C.val.restrictScalars k) T₁ T) := by
  obtain ⟨Q, hQ, hQj⟩ := exists_model_coaction e hg hst
  exact ⟨{ A := C ⊗[R] A₀
           coaction := Q
           isAlgebraCoaction := hQ
           isTorsor := ⟨isInvariantOver_model e hQj, hff, bijective_relShear_model e hQ hQj hh hγ⟩ },
    ⟨{ toAlgHom := modelMap e C
       isEquivariant := hQj
       map_algebraMap := modelMap_algebraMap e C }⟩⟩

end Model

/-- **A torsor under a smooth group comes from an algebra of finite type.** -/
theorem exists_finiteType_model [Algebra.Smooth k H] (T : AffineTorsor k H B) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R), Algebra.FiniteType k R ∧
      ∃ (ι : R →ₐ[k] B) (T₁ : AffineTorsor k H R), Nonempty (Hom ι T₁ T) := by
  classical
  have : Algebra.Smooth B T.A := T.isTorsor.smooth
  have := T.isTorsor.faithfullyFlat
  obtain ⟨R₀, A₀, _, _, hR₀, hA₀, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg k B T.A
  have : Module.FaithfullyFlat B (B ⊗[R₀] A₀) :=
    Module.FaithfullyFlat.of_linearEquiv B T.A e.symm.toLinearEquiv
  obtain ⟨C₀, hC₀, hff⟩ := Algebra.exists_fg_faithfullyFlat (R := R₀) (B := B) (A := A₀)
  obtain ⟨g, hg⟩ := Algebra.FiniteType.out (R := R₀) (A := A₀)
  obtain ⟨h, hh⟩ := Algebra.FiniteType.out (R := k) (A := H)
  obtain ⟨C₁, hC₁, hs⟩ := exists_fg_coefficients e g h
  let C : Subalgebra R₀ B := C₀ ⊔ C₁
  obtain ⟨hst, hγ⟩ := hs C le_sup_right
  obtain ⟨T₁, hT₁⟩ := exists_modelTorsor e (hff C le_sup_left) hg hst hh hγ
  have := (Subalgebra.fg_iff_finiteType R₀).1 hR₀
  have : Algebra.FiniteType R₀ C := (Subalgebra.fg_iff_finiteType C).1 (hC₀.sup hC₁)
  exact ⟨C, inferInstance, inferInstance,
    Algebra.FiniteType.trans (S := R₀) inferInstance inferInstance,
    C.val.restrictScalars k, T₁, hT₁⟩

end HopfAlgebra.AffineTorsor

end
