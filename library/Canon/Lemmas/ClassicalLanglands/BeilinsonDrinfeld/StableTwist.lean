import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Point
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.RingTheory.IsTensorProduct

/-!
# Submodules of twist coordinates

Let `S` be an `R`-algebra, `g : S`, and let `e : κ → S` span `S` modulo `g` over `R`.  An
`S`-submodule `L` of `Sⁿ` containing `g Sⁿ` is recorded by its inverse image in `R^(κ × n)` under
`v ↦ (∑ v (c, i) eᶜ)ᵢ`.  This correspondence is injective, keeps the quotient, has as image the
submodules containing the relations and stable under lifted multiplications, and commutes with
change of the base.

## Main definitions

* `BeilinsonDrinfeldGrassmannian.IsTwistSection`: a linear section of the spanning map modulo `g`.
* `BeilinsonDrinfeldGrassmannian.twistSubmodule`: the inverse image.

## Main results

* `BeilinsonDrinfeldGrassmannian.exists_isTwistSection`
* `BeilinsonDrinfeldGrassmannian.IsTwistSection.exists_eq_twistSubmodule_iff`
* `BeilinsonDrinfeldGrassmannian.IsTwistSection.extendSubmodule_twistSubmodule`
-/

noncomputable section

namespace BeilinsonDrinfeldGrassmannian

open Grassmannian (vectorMap extendSubmodule)

variable {R S κ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ] {n : ℕ}

variable (R n) in
/-- The map `v ↦ (∑ v (c, i) eᶜ)ᵢ` from twist coordinates to `Sⁿ`. -/
def twistMap (e : κ → S) : (κ × Fin n → R) →ₗ[R] Fin n → S :=
  LinearMap.pi fun i => (Fintype.linearCombination R e) ∘ₗ LinearMap.funLeft R R fun c => (c, i)

theorem twistMap_apply (e : κ → S) (v : κ × Fin n → R) (i : Fin n) :
    twistMap R n e v i = ∑ c, v (c, i) • e c := by
  simp [twistMap, Fintype.linearCombination_apply, LinearMap.funLeft]

variable (R) in
/-- The twist coordinates of a submodule of `Sⁿ`. -/
def twistSubmodule (e : κ → S) (L : Submodule S (Fin n → S)) : Submodule R (κ × Fin n → R) :=
  (L.restrictScalars R).comap (twistMap R n e)

theorem mem_twistSubmodule {e : κ → S} {L : Submodule S (Fin n → S)} {v : κ × Fin n → R} :
    v ∈ twistSubmodule R e L ↔ twistMap R n e v ∈ L :=
  Iff.rfl

/-- A linear map that kills the multiples of `g` and is a section of `a ↦ ∑ a c • e c` modulo
`g`. -/
structure IsTwistSection (e : κ → S) (g : S) (σ : S →ₗ[R] κ → R) : Prop where
  /-- It is a section modulo `g`. -/
  exists_eq : ∀ s, ∃ t, s = ∑ c, σ s c • e c + g * t
  /-- It kills the multiples of `g`. -/
  map_mul : ∀ t, σ (g * t) = 0

/-- **Spanning families have sections** when the quotient is projective over the base. -/
theorem exists_isTwistSection {e : κ → S} {g : S}
    [Module.Projective R (S ⧸ Ideal.span {g})]
    (he : ∀ s, ∃ (a : κ → R) (t : S), s = ∑ c, a c • e c + g * t) :
    ∃ σ, IsTwistSection (R := R) e g σ := by
  let π := (Submodule.mkQ (Ideal.span {g})).restrictScalars R
  have hsurj : Function.Surjective (π ∘ₗ Fintype.linearCombination R e) := fun x => by
    obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨a, t, hat⟩ := he s
    refine ⟨a, ((Submodule.Quotient.eq _).2 (Ideal.mem_span_singleton'.2 ⟨t, ?_⟩)).symm⟩
    rw [Fintype.linearCombination_apply, hat, add_sub_cancel_left, mul_comm]
  obtain ⟨u, hu⟩ := Module.projective_lifting_property _ LinearMap.id hsurj
  refine ⟨u ∘ₗ π, fun s => ?_, fun t => ?_⟩
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1
      ((Submodule.Quotient.eq _).1 (LinearMap.congr_fun hu (π s)).symm)
    refine ⟨t, ?_⟩
    rw [mul_comm, ht, Fintype.linearCombination_apply]
    exact (add_sub_cancel _ _).symm
  · have h : π (g * t) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    rw [LinearMap.comp_apply, h, map_zero]

variable (n) in
/-- A map `S → R^κ` applied in each coordinate of `Sⁿ`. -/
def sectionPi (σ : S →ₗ[R] κ → R) : (Fin n → S) →ₗ[R] κ × Fin n → R :=
  LinearMap.pi fun p => LinearMap.proj p.1 ∘ₗ σ ∘ₗ LinearMap.proj p.2

omit [Fintype κ] in
theorem sectionPi_apply (σ : S →ₗ[R] κ → R) (x : Fin n → S) (c : κ) (i : Fin n) :
    sectionPi n σ x (c, i) = σ (x i) c :=
  rfl

namespace IsTwistSection

variable {e : κ → S} {g : S} {σ : S →ₗ[R] κ → R} (hσ : IsTwistSection e g σ)
include hσ

theorem exists_eq_pi (x : Fin n → S) :
    ∃ y : Fin n → S, x = twistMap R n e (sectionPi n σ x) + g • y := by
  choose t ht using fun i => hσ.exists_eq (x i)
  exact ⟨t, funext fun i => by
    rw [Pi.add_apply, twistMap_apply, Pi.smul_apply, smul_eq_mul]
    exact ht i⟩

theorem sectionPi_smul (y : Fin n → S) : sectionPi n σ (g • y) = 0 :=
  funext fun p => congrFun (hσ.map_mul (y p.2)) p.1

theorem sectionPi_add (x y : Fin n → S) :
    sectionPi n σ (x + g • y) = sectionPi n σ x := by
  rw [map_add, hσ.sectionPi_smul, add_zero]

/-- The combination of the section of `twistMap v` differs from `twistMap v` by a multiple. -/
theorem exists_twistMap_sub (v : κ × Fin n → R) :
    ∃ y, twistMap R n e (v - sectionPi n σ (twistMap R n e v)) = g • y := by
  obtain ⟨y, hy⟩ := hσ.exists_eq_pi (twistMap R n e v)
  exact ⟨y, by rw [map_sub, sub_eq_iff_eq_add']; exact hy⟩

section Correspondence

variable {L : Submodule S (Fin n → S)} (hL : ∀ x : Fin n → S, g • x ∈ L)
include hL

theorem twistMap_sectionPi_mem_iff (x : Fin n → S) :
    twistMap R n e (sectionPi n σ x) ∈ L ↔ x ∈ L := by
  obtain ⟨y, hy⟩ := hσ.exists_eq_pi x
  conv_rhs => rw [hy]
  exact (L.add_mem_iff_left (hL y)).symm

/-- The twist coordinates recover the submodule. -/
theorem sectionPi_mem_twistSubmodule (x : Fin n → S) :
    sectionPi n σ x ∈ twistSubmodule R e L ↔ x ∈ L :=
  hσ.twistMap_sectionPi_mem_iff hL x

/-- The relations lie in the twist coordinates. -/
theorem sub_mem_twistSubmodule (v : κ × Fin n → R) :
    v - sectionPi n σ (twistMap R n e v) ∈ twistSubmodule R e L := by
  obtain ⟨y, hy⟩ := hσ.exists_twistMap_sub v
  rw [mem_twistSubmodule, hy]
  exact hL y

/-- Twist coordinates are stable under lifted multiplications. -/
theorem lift_mem_twistSubmodule (s : S) {v : κ × Fin n → R} (hv : v ∈ twistSubmodule R e L) :
    sectionPi n σ (s • twistMap R n e v) ∈ twistSubmodule R e L :=
  (hσ.twistMap_sectionPi_mem_iff hL _).2 (L.smul_mem s hv)

/-- **A submodule containing the multiples is determined by its twist coordinates.** -/
theorem twistSubmodule_le_iff {L' : Submodule S (Fin n → S)} (hL' : ∀ x : Fin n → S, g • x ∈ L') :
    twistSubmodule R e L ≤ twistSubmodule R e L' ↔ L ≤ L' :=
  ⟨fun h x hx => (hσ.twistMap_sectionPi_mem_iff hL' x).1
    (h ((hσ.twistMap_sectionPi_mem_iff hL x).2 hx)), fun h => fun _ hv => h hv⟩

/-- The twist coordinates are injective. -/
theorem twistSubmodule_inj {L' : Submodule S (Fin n → S)} (hL' : ∀ x : Fin n → S, g • x ∈ L') :
    twistSubmodule R e L = twistSubmodule R e L' ↔ L = L' := by
  simp only [le_antisymm_iff, hσ.twistSubmodule_le_iff hL hL', hσ.twistSubmodule_le_iff hL' hL]

/-- **Twist coordinates have the same quotient.** -/
theorem nonempty_quotient_equiv :
    Nonempty (((κ × Fin n → R) ⧸ twistSubmodule R e L) ≃ₗ[R] (Fin n → S) ⧸ L) := by
  let φ : (κ × Fin n → R) →ₗ[R] (Fin n → S) ⧸ L :=
    L.mkQ.restrictScalars R ∘ₗ twistMap R n e
  have hker : LinearMap.ker φ = twistSubmodule R e L := by
    ext v
    exact Submodule.Quotient.mk_eq_zero L
  have hsurj : Function.Surjective φ := fun q => by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective q
    obtain ⟨y, hy⟩ := hσ.exists_eq_pi x
    refine ⟨sectionPi n σ x, (Submodule.Quotient.eq L).2 ?_⟩
    rw [eq_sub_of_add_eq hy.symm, sub_sub_cancel_left]
    exact neg_mem (hL y)
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).symm ≪≫ₗ φ.quotKerEquivOfSurjective hsurj⟩

end Correspondence

/-- **The image of the twist coordinates**: submodules containing the relations and stable under
the lifted multiplications by the spanning family. -/
theorem exists_eq_twistSubmodule_iff {N : Submodule R (κ × Fin n → R)} :
    (∃ L : Submodule S (Fin n → S), (∀ x : Fin n → S, g • x ∈ L) ∧ twistSubmodule R e L = N) ↔
      (∀ v, v - sectionPi n σ (twistMap R n e v) ∈ N) ∧
        ∀ c, ∀ v ∈ N, sectionPi n σ (e c • twistMap R n e v) ∈ N := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    exact ⟨hσ.sub_mem_twistSubmodule hL, fun c _ hv => hσ.lift_mem_twistSubmodule hL (e c) hv⟩
  rintro ⟨hrel, hstab⟩
  let L₀ : Submodule R (Fin n → S) := N.comap (sectionPi n σ)
  have hsmul : ∀ (s : S), ∀ x ∈ L₀, s • x ∈ L₀ := fun s x hx => by
    obtain ⟨t, ht⟩ := hσ.exists_eq s
    obtain ⟨y, hy⟩ := hσ.exists_eq_pi x
    show sectionPi n σ (s • x) ∈ N
    conv in s • x => rw [hy, smul_add, smul_comm s g, ht, add_smul, mul_smul, Finset.sum_smul]
    rw [hσ.sectionPi_add, hσ.sectionPi_add, map_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [smul_assoc, map_smul]
    exact N.smul_mem _ (hstab c _ hx)
  let L : Submodule S (Fin n → S) :=
    { carrier := L₀
      add_mem' := fun ha hb => L₀.add_mem ha hb
      zero_mem' := L₀.zero_mem
      smul_mem' := hsmul }
  refine ⟨L, fun x => show sectionPi n σ (g • x) ∈ N by
    rw [hσ.sectionPi_smul]; exact N.zero_mem, Submodule.ext fun v => ?_⟩
  show sectionPi n σ (twistMap R n e v) ∈ N ↔ v ∈ N
  exact ⟨fun h => sub_add_cancel v _ ▸ N.add_mem (hrel v) h,
    fun h => sub_sub_cancel v (sectionPi n σ (twistMap R n e v)) ▸ N.sub_mem h (hrel v)⟩

end IsTwistSection

section BaseChange

variable {R' S' : Type*} [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra R' S'] [Algebra R S']
  [Algebra S S'] [IsScalarTower R R' S'] [IsScalarTower R S S'] [Algebra.IsPushout R R' S S']
  {e : κ → S} {g : S} {σ : S →ₗ[R] κ → R}

omit [Fintype κ] in
variable (R' S') in
/-- The section after a change of the base. -/
def baseChangeTwistSection (σ : S →ₗ[R] κ → R) : S' →ₗ[R'] κ → R' :=
  (Algebra.IsPushout.out (R := R) (S := R') (R' := S) (S' := S')).lift
    ((Algebra.linearMap R R').compLeft κ ∘ₗ σ)

omit [Fintype κ] in
theorem baseChangeTwistSection_algebraMap (σ : S →ₗ[R] κ → R) (s : S) :
    baseChangeTwistSection R' S' σ (algebraMap S S' s) = fun c => algebraMap R R' (σ s c) :=
  IsBaseChange.lift_eq _ _ s

/-- **Sections are stable under change of the base.** -/
theorem IsTwistSection.baseChange (hσ : IsTwistSection e g σ) :
    IsTwistSection (fun c => algebraMap S S' (e c)) (algebraMap S S' g)
      (baseChangeTwistSection R' S' σ) := by
  have hb : IsBaseChange R' (IsScalarTower.toAlgHom R S S').toLinearMap :=
    Algebra.IsPushout.out
  refine ⟨fun s => ?_, fun t => ?_⟩
  · induction s using hb.inductionOn with
    | zero => exact ⟨0, by simp⟩
    | tmul s =>
      obtain ⟨t, ht⟩ := hσ.exists_eq s
      refine ⟨algebraMap S S' t, ?_⟩
      show algebraMap S S' s = _
      rw [show (IsScalarTower.toAlgHom R S S').toLinearMap s = algebraMap S S' s from rfl,
        baseChangeTwistSection_algebraMap]
      conv_lhs => rw [ht]
      simp only [map_add, map_sum, Algebra.smul_def, _root_.map_mul,
        ← IsScalarTower.algebraMap_apply R S S', IsScalarTower.algebraMap_apply R R' S']
    | smul r s hs =>
      obtain ⟨t, ht⟩ := hs
      refine ⟨r • t, ?_⟩
      conv_lhs => rw [ht]
      rw [smul_add, Finset.smul_sum, mul_smul_comm]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
    | add a b ha hb =>
      obtain ⟨t, ht⟩ := ha
      obtain ⟨u, hu⟩ := hb
      refine ⟨t + u, ?_⟩
      conv_lhs => rw [ht, hu]
      simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, mul_add]
      abel
  · induction t using hb.inductionOn with
    | zero => simp
    | tmul t =>
      rw [show algebraMap S S' g * (IsScalarTower.toAlgHom R S S').toLinearMap t =
        algebraMap S S' (g * t) from (_root_.map_mul (algebraMap S S') g t).symm,
        baseChangeTwistSection_algebraMap,
        hσ.map_mul]
      exact funext fun c => map_zero _
    | smul r t ht => rw [mul_smul_comm, map_smul, ht, smul_zero]
    | add a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]

omit [Algebra.IsPushout R R' S S'] in
theorem twistMap_vectorMap (v : κ × Fin n → R) (i : Fin n) :
    twistMap R' n (fun c => algebraMap S S' (e c)) (vectorMap R' v) i =
      algebraMap S S' (twistMap R n e v i) := by
  simp only [twistMap_apply, map_sum, Grassmannian.vectorMap_apply, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply]

omit [Fintype κ] in
theorem sectionPi_baseChange (x : Fin n → S) :
    sectionPi n (baseChangeTwistSection R' S' σ) (fun i => algebraMap S S' (x i)) =
      vectorMap R' (sectionPi n σ x) :=
  funext fun p => congrFun (baseChangeTwistSection_algebraMap σ (x p.2)) p.1

omit [Fintype κ] in
/-- A generated submodule contains the multiples. -/
theorem smul_mem_extendSubmodule {L : Submodule S (Fin n → S)} (hL : ∀ x : Fin n → S, g • x ∈ L)
    (x : Fin n → S') : algebraMap S S' g • x ∈ extendSubmodule S' L := by
  rw [pi_eq_sum_univ' x, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_comm]
  refine Submodule.smul_mem _ _ ?_
  convert Grassmannian.vectorMap_mem_extendSubmodule (B := S') (hL (Pi.single i 1)) using 1
  funext j
  simp [Pi.single_apply, apply_ite (algebraMap S S')]

/-- **Twist coordinates commute with change of the base.** -/
theorem IsTwistSection.extendSubmodule_twistSubmodule (hσ : IsTwistSection e g σ)
    {L : Submodule S (Fin n → S)} (hL : ∀ x : Fin n → S, g • x ∈ L) :
    twistSubmodule R' (fun c => algebraMap S S' (e c)) (extendSubmodule S' L) =
      extendSubmodule R' (twistSubmodule R e L) := by
  classical
  have hσ' := hσ.baseChange (R' := R') (S' := S')
  apply le_antisymm
  · intro v hv
    have hrel : v - sectionPi n (baseChangeTwistSection R' S' σ)
        (twistMap R' n (fun c => algebraMap S S' (e c)) v) ∈
          extendSubmodule R' (twistSubmodule R e L) := by
      rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
      refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
      have hp : (Pi.single p 1 : κ × Fin n → R') = vectorMap R' (Pi.single p (1 : R)) :=
        funext fun q => by simp [Pi.single_apply, apply_ite (algebraMap R R')]
      rw [hp, funext (twistMap_vectorMap (S' := S') (e := e) (Pi.single p (1 : R))),
        sectionPi_baseChange, ← map_sub]
      exact Grassmannian.vectorMap_mem_extendSubmodule (hσ.sub_mem_twistSubmodule hL _)
    have himg : sectionPi n (baseChangeTwistSection R' S' σ)
        (twistMap R' n (fun c => algebraMap S S' (e c)) v) ∈
          extendSubmodule R' (twistSubmodule R e L) := by
      have key : ∀ x ∈ extendSubmodule S' L, ∀ s : S', sectionPi n (baseChangeTwistSection R' S' σ)
          (s • x) ∈ extendSubmodule R' (twistSubmodule R e L) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨l, hl, rfl⟩ := hx
          intro s
          induction s using (Algebra.IsPushout.out (R := R) (S := R') (R' := S) (S' := S')).inductionOn with
          | zero => simp
          | tmul s =>
            have h : (IsScalarTower.toAlgHom R S S').toLinearMap s • vectorMap S' l =
                fun i => algebraMap S S' ((s • l) i) := funext fun i => by simp
            rw [h, sectionPi_baseChange]
            exact Grassmannian.vectorMap_mem_extendSubmodule
              ((hσ.twistMap_sectionPi_mem_iff hL _).2 (L.smul_mem s hl))
          | smul r s hs => rw [smul_assoc, map_smul]; exact Submodule.smul_mem _ _ hs
          | add a b ha hb => rw [add_smul, map_add]; exact add_mem ha hb
        | zero => simp
        | add a b _ _ ha hb => intro s; rw [smul_add, map_add]; exact add_mem (ha s) (hb s)
        | smul t a _ ha => intro s; rw [smul_smul]; exact ha _
      simpa using key _ hv 1
    simpa using add_mem hrel himg
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_twistSubmodule, funext (twistMap_vectorMap (S' := S') (e := e) v)]
    exact Grassmannian.vectorMap_mem_extendSubmodule hv

end BaseChange

end BeilinsonDrinfeldGrassmannian
