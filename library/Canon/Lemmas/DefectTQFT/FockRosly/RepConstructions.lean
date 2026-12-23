/-
Subrepresentations, products and contragredients of h-adic weight representations.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.HighestUnique
import Canon.QuantumGroup.HadicWeightRepDual
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Constructions of weight representations

Operators on a module that are intertwined with those of weight representations by a jointly
injective family of maps form a weight representation. This gives subrepresentations, products
and finite powers. The contragredient acts on the dual module with the same weights.

## Main definitions

* `DefectTQFT.FockRosly.ofEmbedding`, `subRep`, `prodRep`, `piRep`, `contragredient`.
-/

open PowerSeries QuantumGroup QuantumGroup.HadicWeightRep

noncomputable section

namespace DefectTQFT.FockRosly

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- A linear map that intertwines two operators intertwines their powers. -/
theorem comp_pow_of_comp {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W]
    [Module ℂ⟦X⟧ W] {p : V →ₗ[ℂ⟦X⟧] W} {x : Module.End ℂ⟦X⟧ V} {x' : Module.End ℂ⟦X⟧ W}
    (hx : ∀ v, p (x v) = x' (p v)) (k : ℕ) (v : V) : p ((x ^ k) v) = (x' ^ k) (p v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hx]

/-- A linear map that intertwines two pairs of operators intertwines their quantum Serre
elements. -/
theorem qSerre_intertwine {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W]
    [Module ℂ⟦X⟧ W] (q : ℂ⟦X⟧ˣ) (n : ℕ) {p : V →ₗ[ℂ⟦X⟧] W} {x y : Module.End ℂ⟦X⟧ V}
    {x' y' : Module.End ℂ⟦X⟧ W} (hx : ∀ v, p (x v) = x' (p v)) (hy : ∀ v, p (y v) = y' (p v))
    (v : V) : p (qSerre ℂ⟦X⟧ q n x y v) = qSerre ℂ⟦X⟧ q n x' y' (p v) := by
  simp only [qSerre, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Module.End.mul_apply, comp_pow_of_comp hx, hy]

section Embedding

variable {J : Type*} {R : J → HadicWeightRep Λ B α}

/-- A map that intertwines the Cartan subalgebra keeps the weights. -/
theorem map_mem_weightSpace {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W]
    [Module ℂ⟦X⟧ W] {H : 𝔥 → Module.End ℂ⟦X⟧ V} {H' : 𝔥 → Module.End ℂ⟦X⟧ W}
    {p : V →ₗ[ℂ⟦X⟧] W} (h : ∀ x v, p (H x v) = H' x (p v)) {l : Module.Dual ℂ 𝔥} {v : V}
    (hv : v ∈ weightSpace H l) : p v ∈ weightSpace H' l :=
  mem_weightSpace.2 fun x => by rw [← h, mem_weightSpace.1 hv x, map_smul]

/-- Operators that a jointly injective family of maps intertwines with those of weight
representations form a weight representation. -/
def ofEmbedding (V : Type) [AddCommGroup V] [Module ℂ⟦X⟧ V] [Module.Free ℂ⟦X⟧ V]
    [Module.Finite ℂ⟦X⟧ V] (p : ∀ j, V →ₗ[ℂ⟦X⟧] (R j).M)
    (inj : ∀ v, (∀ j, p j v = 0) → v = 0)
    (H : 𝔥 →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ V) (E F : ι → Module.End ℂ⟦X⟧ V)
    (K : Module.Dual ℂ 𝔥 → Module.End ℂ⟦X⟧ V)
    (hH : ∀ j x v, p j (H x v) = (R j).H x (p j v)) (hE : ∀ j i v, p j (E i v) = (R j).E i (p j v))
    (hF : ∀ j i v, p j (F i v) = (R j).F i (p j v)) (hK : ∀ j μ v, p j (K μ v) = (R j).K μ (p j v))
    (htop : ⨆ l, weightSpace H l = ⊤) : HadicWeightRep Λ B α where
  M := V
  H := H
  E := E
  F := F
  K := K
  iSup_weightSpace := htop
  mem_of_weightSpace_ne_bot l hl := by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hl
    by_contra hl'
    refine hv0 (inj v fun j => ?_)
    by_contra hj
    exact hl' ((R j).mem_of_weightSpace_ne_bot l
      ((Submodule.ne_bot_iff _).2 ⟨_, map_mem_weightSpace (hH j) hv, hj⟩))
  K_apply μ l v hv := by
    refine sub_eq_zero.1 (inj _ fun j => ?_)
    rw [map_sub, map_smul, hK, (R j).K_apply μ l _ (map_mem_weightSpace (hH j) hv), sub_self]
  lie_H_E x i := LinearMap.ext fun v => sub_eq_zero.1 (inj _ fun j => by
    have h := LinearMap.congr_fun ((R j).lie_H_E x i) (p j v)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_sub, map_smul,
      hH, hE, h, sub_self])
  lie_H_F x i := LinearMap.ext fun v => sub_eq_zero.1 (inj _ fun j => by
    have h := LinearMap.congr_fun ((R j).lie_H_F x i) (p j v)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
      LinearMap.smul_apply] at h
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, map_sub, map_neg, map_smul, hH, hF, h, sub_self])
  lie_E_F i i' := LinearMap.ext fun v => sub_eq_zero.1 (inj _ fun j => by
    have h := LinearMap.congr_fun ((R j).lie_E_F i i') (p j v)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
    split_ifs at h ⊢ <;>
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply,
        LinearMap.smul_apply, map_sub, map_smul, map_zero, hE, hF, hK] at h ⊢ <;>
      rw [h] <;> simp)
  serre_E i i' hne n hn := LinearMap.ext fun v => inj _ fun j => by
    rw [qSerre_intertwine _ n (hE j i) (hE j i'), (R j).serre_E i i' hne n hn, LinearMap.zero_apply]
  serre_F i i' hne n hn := LinearMap.ext fun v => inj _ fun j => by
    rw [qSerre_intertwine _ n (hF j i) (hF j i'), (R j).serre_F i i' hne n hn, LinearMap.zero_apply]

end Embedding

variable (M N : HadicWeightRep Λ B α)

/-- A vector is the sum of its weight components. -/
theorem sum_weightProj (x : M.M) :
    ∑ l ∈ (finite_weights M).toFinset, weightProj M l x = x := by
  classical
  suffices h : ∑ l ∈ (finite_weights M).toFinset, weightProj M l = LinearMap.id by
    simpa using LinearMap.congr_fun h x
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun m v hv => ?_
  by_cases hm : weightSpace M.H m = ⊥
  · rw [hm, Submodule.mem_bot] at hv
    simp [hv]
  · rw [LinearMap.sum_apply, Finset.sum_eq_single m
      (fun l _ hl => weightProj_apply_of_ne M hv hl.symm)
      (fun h => absurd ((Set.Finite.mem_toFinset _).2 hm) h), weightProj_apply_same M hv]
    rfl

variable {M N}

/-- A morphism commutes with the weight components. -/
theorem hom_weightProj (f : Hom M N) (l : Module.Dual ℂ 𝔥) (x : M.M) :
    f.hom (weightProj M l x) = weightProj N l (f.hom x) := by
  refine LinearMap.congr_fun (f := f.hom ∘ₗ weightProj M l) (g := weightProj N l ∘ₗ f.hom)
    (ext_of_iSup_weightSpace M.iSup_weightSpace fun m v hv => ?_) x
  rcases eq_or_ne m l with rfl | h
  · simp [weightProj_apply_same M hv, weightProj_apply_same N (f.map_mem_weightSpace hv)]
  · simp [weightProj_apply_of_ne M hv h, weightProj_apply_of_ne N (f.map_mem_weightSpace hv) h]

variable (M N)

/-- A submodule is stable: under the `E i` and `F i` and the weight components. -/
structure IsStable (S : Submodule ℂ⟦X⟧ M.M) : Prop where
  /-- Stable under the `E i`. -/
  E_mem : ∀ i, ∀ v ∈ S, M.E i v ∈ S
  /-- Stable under the `F i`. -/
  F_mem : ∀ i, ∀ v ∈ S, M.F i v ∈ S
  /-- Stable under the weight components. -/
  proj_mem : ∀ l, ∀ v ∈ S, weightProj M l v ∈ S

variable {M}

/-- A stable submodule is stable under the operators that are scalars on each weight space. -/
theorem IsStable.scalar_mem {S : Submodule ℂ⟦X⟧ M.M} (h : IsStable M S) (A : Module.End ℂ⟦X⟧ M.M)
    (hA : ∀ l, ∃ a : ℂ⟦X⟧, ∀ v ∈ weightSpace M.H l, A v = a • v) {v : M.M} (hv : v ∈ S) :
    A v ∈ S := by
  rw [← sum_weightProj M v, map_sum]
  refine sum_mem fun l _ => ?_
  obtain ⟨a, ha⟩ := hA l
  rw [ha _ (weightProj_mem M l v)]
  exact S.smul_mem a (h.proj_mem l v hv)

/-- The subrepresentation on a stable submodule. -/
def subRep (S : Submodule ℂ⟦X⟧ M.M) (h : IsStable M S) : HadicWeightRep Λ B α :=
  haveI : Module.Finite ℂ⟦X⟧ S :=
    haveI := isNoetherian_of_isNoetherianRing_of_finite ℂ⟦X⟧ M.M
    Module.Finite.of_injective S.subtype S.injective_subtype
  haveI : Module.Free ℂ⟦X⟧ S :=
    haveI : Module.IsTorsionFree ℂ⟦X⟧ M.M := inferInstance
    Module.free_of_finite_type_torsion_free'
  ofEmbedding (R := fun _ : Unit => M) S (fun _ => S.subtype) (fun v hv => Subtype.ext (hv ()))
    { toFun := fun x => (M.H x).restrict fun v hv =>
        h.scalar_mem _ (fun l => ⟨C (l x), fun _ hu => mem_weightSpace.1 hu x⟩) hv
      map_add' := fun x y => LinearMap.ext fun v => Subtype.ext (by simp)
      map_smul' := fun c x => LinearMap.ext fun v => Subtype.ext (by simp) }
    (fun i => (M.E i).restrict fun v => h.E_mem i v)
    (fun i => (M.F i).restrict fun v => h.F_mem i v)
    (fun μ => (M.K μ).restrict fun v hv =>
      h.scalar_mem _ (fun l => ⟨hadicPow (pairing B l μ), M.K_apply μ l⟩) hv)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (eq_top_iff.2 fun v _ => by
      have e : v = ∑ l ∈ (finite_weights M).toFinset, ⟨weightProj M l v, h.proj_mem l v v.2⟩ :=
        Subtype.ext (by simp [sum_weightProj M (v : M.M)])
      rw [e]
      exact Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem l
        (mem_weightSpace.2 fun x => Subtype.ext (mem_weightSpace.1 (weightProj_mem M l v) x)))

/-- The inclusion of a subrepresentation. -/
def subRepHom (S : Submodule ℂ⟦X⟧ M.M) (h : IsStable M S) : Hom (subRep S h) M where
  hom := S.subtype
  comm_H _ := rfl
  comm_E _ := rfl
  comm_F _ := rfl

variable {N}

/-- The kernel of a morphism is stable. -/
theorem isStable_ker (f : Hom M N) : IsStable M (LinearMap.ker f.hom) where
  E_mem i v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    have e := LinearMap.congr_fun (f.comm_E i) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, map_zero] at e
    exact e
  F_mem i v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    have e := LinearMap.congr_fun (f.comm_F i) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, map_zero] at e
    exact e
  proj_mem l v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hom_weightProj, hv, map_zero]

/-- **A morphism is injective if no nonzero weight vector of its kernel is killed by all the
`E i`.** -/
theorem injective_of_singular (f : Hom M N)
    (h : ∀ l, ∀ v ∈ weightSpace M.H l, (∀ i, M.E i v = 0) → f.hom v = 0 → v = 0) :
    Function.Injective f.hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  let S := subRep (LinearMap.ker f.hom) (isStable_ker f)
  have hgen := span_singular_eq_top S Set.univ
  have h0 : ∀ u : S.M, u = 0 := fun u => by
    refine (Submodule.span_eq_bot (R := ℂ⟦X⟧)).2 ?_ |>.le (hgen.ge (Submodule.mem_top (x := u)))
    rintro _ ⟨l, w, js, hw, hE, -, rfl⟩
    have hw0 : w = 0 := Subtype.ext (h l w.1
      ((subRepHom _ (isStable_ker f)).map_mem_weightSpace hw)
      (fun i => congrArg Subtype.val (hE i trivial)) w.2)
    rw [hw0, map_zero]
  exact (Submodule.mem_bot (R := ℂ⟦X⟧)).2 (congrArg Subtype.val (h0 ⟨v, hv⟩))

variable (M N)

/-- The product of two weight representations. -/
def prodRep : HadicWeightRep Λ B α :=
  ofEmbedding (R := fun b : Bool => cond b M N) (M.M × N.M)
    (fun | true => LinearMap.fst ℂ⟦X⟧ M.M N.M | false => LinearMap.snd ℂ⟦X⟧ M.M N.M)
    (fun v hv => Prod.ext (hv true) (hv false))
    { toFun := fun x => (M.H x).prodMap (N.H x)
      map_add' := fun x y => LinearMap.ext fun v => by simp
      map_smul' := fun c x => LinearMap.ext fun v => by simp }
    (fun i => (M.E i).prodMap (N.E i)) (fun i => (M.F i).prodMap (N.F i))
    (fun μ => (M.K μ).prodMap (N.K μ))
    (by rintro (_ | _) <;> intros <;> rfl) (by rintro (_ | _) <;> intros <;> rfl)
    (by rintro (_ | _) <;> intros <;> rfl) (by rintro (_ | _) <;> intros <;> rfl)
    (by
      rw [eq_top_iff, ← LinearMap.sup_range_inl_inr, sup_le_iff, LinearMap.range_eq_map,
        LinearMap.range_eq_map, ← M.iSup_weightSpace, ← N.iSup_weightSpace, Submodule.map_iSup,
        Submodule.map_iSup]
      constructor <;> refine iSup_mono fun l => ?_ <;> rintro _ ⟨v, hv, rfl⟩ <;>
        exact mem_weightSpace.2 fun x => by simp [mem_weightSpace.1 hv x])

/-- The product of a finite family of weight representations. -/
def piRep {J : Type} [Finite J] (R : J → HadicWeightRep Λ B α) : HadicWeightRep Λ B α :=
  ofEmbedding (R := R) (∀ j, (R j).M) (fun j => LinearMap.proj j) (fun _ hv => funext hv)
    { toFun := fun x => LinearMap.pi fun j => (R j).H x ∘ₗ LinearMap.proj j
      map_add' := fun x y => LinearMap.ext fun v => funext fun j => by simp
      map_smul' := fun c x => LinearMap.ext fun v => funext fun j => by simp }
    (fun i => LinearMap.pi fun j => (R j).E i ∘ₗ LinearMap.proj j)
    (fun i => LinearMap.pi fun j => (R j).F i ∘ₗ LinearMap.proj j)
    (fun μ => LinearMap.pi fun j => (R j).K μ ∘ₗ LinearMap.proj j)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (by
      classical
      rw [eq_top_iff]
      intro v _
      cases nonempty_fintype J
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun j _ => ?_
      refine (show Submodule.map (LinearMap.single ℂ⟦X⟧ (fun j => (R j).M) j) ⊤ ≤ _ from ?_)
        ⟨v j, Submodule.mem_top, rfl⟩
      rw [← (R j).iSup_weightSpace, Submodule.map_iSup]
      refine iSup_mono fun l => ?_
      rintro _ ⟨u, hu, rfl⟩
      refine mem_weightSpace.2 fun x => funext fun k => ?_
      rcases eq_or_ne k j with rfl | hk
      · simp [mem_weightSpace.1 hu x]
      · simp [hk])

/-- The contragredient: the dual module with the same weights, the `E i` acting through the
`F i`. -/
def contragredient : HadicWeightRep Λ B α :=
  chevalleyFlip (dual M)

end DefectTQFT.FockRosly
