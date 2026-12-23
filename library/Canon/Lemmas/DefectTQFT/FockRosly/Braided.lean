/-
The braided category of h-adic weight representations from braidings of pairs.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.PartialBraiding
import Canon.Lemmas.QuantumGroup.HadicBraidingSeries
import Canon.QuantumGroup.HadicWeightRepBraiding
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The braided category of weight representations

A braiding of all simple roots between two weight representations is the flip modulo `ħ`, hence
bijective, and is the Cartan swap also on the tensors whose second factor is killed by all the
`F i`. As such maps are unique, braidings of all pairs are natural and satisfy both hexagons.

## Main results

* `DefectTQFT.FockRosly.IsPartialBraiding.sub_comm_mem`: a braiding is the flip modulo `ħ`.
* `DefectTQFT.FockRosly.isPartialBraiding_of_isRMatrixBraiding`
* `DefectTQFT.FockRosly.exists_braidedCategory`
-/

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep
  TensorProduct

noncomputable section

namespace DefectTQFT.FockRosly

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {M N P : HadicWeightRep Λ B α}

/-- The multiples of the variable in a module over `ℂ⟦X⟧`. -/
def varSubmodule (V : Type*) [AddCommGroup V] [Module ℂ⟦X⟧ V] : Submodule ℂ⟦X⟧ V :=
  LinearMap.range (LinearMap.lsmul ℂ⟦X⟧ V X)

/-- A multiple of the variable is a value of the multiplication by it. -/
theorem mem_varSubmodule {V : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] {x : V} :
    x ∈ varSubmodule V ↔ ∃ y, (X : ℂ⟦X⟧) • y = x :=
  Iff.rfl

/-- A series with constant term `1` acts as one modulo the variable. -/
theorem smul_sub_self_mem {V : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] {s : ℂ⟦X⟧}
    (hs : constantCoeff s = 1) (x : V) : s • x - x ∈ varSubmodule V := by
  obtain ⟨t, ht⟩ : (X : ℂ⟦X⟧) ∣ s - 1 :=
    X_dvd_iff.2 (by rw [map_sub, hs, map_one, sub_self])
  exact ⟨t • x, by rw [LinearMap.lsmul_apply, smul_smul, ← ht, sub_smul, one_smul]⟩

/-- An endomorphism of a finite module that is one modulo the variable is bijective. -/
theorem bijective_of_sub_self_mem {V : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V]
    [Module.Finite ℂ⟦X⟧ V] (e : Module.End ℂ⟦X⟧ V) (he : ∀ x, e x - x ∈ varSubmodule V) :
    Function.Bijective e := by
  have hsurj : Function.Surjective e := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {(X : ℂ⟦X⟧)})
      Module.Finite.fg_top ?_ fun x _ => ?_
    · rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, maximalIdeal_eq_span_X]
    · obtain ⟨y, hy⟩ := he x
      rw [Submodule.mem_sup]
      refine ⟨e x, ⟨x, rfl⟩, -((X : ℂ⟦X⟧) • y), neg_mem ?_, ?_⟩
      · exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
      · rw [LinearMap.lsmul_apply] at hy
        rw [hy]
        abel
  exact ⟨OrzechProperty.injective_of_surjective_endomorphism e hsurj, hsurj⟩

variable (M N) in
/-- The flip intertwines the coproducts of `F i` modulo the variable. -/
theorem comm_tensorF_sub_mem (i : ι) (z : M.M ⊗[ℂ⟦X⟧] N.M) :
    TensorProduct.comm ℂ⟦X⟧ M.M N.M (tensorF M N i z) -
      tensorF N M i (TensorProduct.comm ℂ⟦X⟧ M.M N.M z) ∈ varSubmodule _ := by
  suffices h : (varSubmodule (N.M ⊗[ℂ⟦X⟧] M.M)).mkQ ∘ₗ
      ((TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap ∘ₗ tensorF M N i) =
      (varSubmodule (N.M ⊗[ℂ⟦X⟧] M.M)).mkQ ∘ₗ
        (tensorF N M i ∘ₗ (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap) from
    (Submodule.Quotient.eq _).1 (LinearMap.congr_fun h z)
  refine ext_tmul_weight M N fun l m v w hv hw => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comm_tmul, tensorF_tmul i hv,
    tensorF_tmul i hw, map_add, map_smul, Submodule.mkQ_apply]
  have h1 : ∀ (c : ℂ) (u : N.M ⊗[ℂ⟦X⟧] M.M),
      (hadicPow c : ℂ⟦X⟧) • Submodule.Quotient.mk (p := varSubmodule (N.M ⊗[ℂ⟦X⟧] M.M)) u =
        Submodule.Quotient.mk u := fun c u =>
    (Submodule.Quotient.mk_smul (varSubmodule _) _ _).symm.trans
      ((Submodule.Quotient.eq _).2 (smul_sub_self_mem (constantCoeff_coe_hadicPow c) u))
  rw [h1, h1, add_comm]

/-- Morphisms out of a tensor product are determined by the tensors with a first factor killed by
all the `E i`. -/
theorem hom_ext_of_singular {a b : M ⊗ N ⟶ P}
    (h : ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
      (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m →
        a.hom (v ⊗ₜ[ℂ⟦X⟧] w) = b.hom (v ⊗ₜ[ℂ⟦X⟧] w)) : a = b :=
  Hom.ext (ext_of_singular Set.univ (fun j _ => a.comm_F j) (fun j _ => b.comm_F j)
    fun l m v w hv hs hw => h l m v w hv (fun i => hs i trivial) hw)

/-- Morphisms out of a tensor product are determined by the tensors of a vector killed by all the
`E i` and one killed by all the `F i`. -/
theorem hom_ext_of_singular_cosingular {a b : M ⊗ N ⟶ P}
    (h : ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
      (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m → (∀ i, N.F i w = 0) →
        a.hom (v ⊗ₜ[ℂ⟦X⟧] w) = b.hom (v ⊗ₜ[ℂ⟦X⟧] w)) : a = b :=
  Hom.ext (ext_of_singular_cosingular a.comm_F b.comm_F a.comm_E b.comm_E h)

namespace IsPartialBraiding

variable {f : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M}

/-- **A braiding is the flip modulo `ħ`.** -/
theorem sub_comm_mem (hf : IsPartialBraiding M N Set.univ f) (z : M.M ⊗[ℂ⟦X⟧] N.M) :
    f z - TensorProduct.comm ℂ⟦X⟧ M.M N.M z ∈ varSubmodule _ := by
  let Q := varSubmodule (N.M ⊗[ℂ⟦X⟧] M.M)
  have hQ : ∀ j, Q ≤ Q.comap (tensorF N M j) := fun j x ⟨y, hy⟩ =>
    ⟨tensorF N M j y, by
      rw [← hy, LinearMap.lsmul_apply, LinearMap.lsmul_apply, map_smul]⟩
  suffices h : Q.mkQ ∘ₗ f = Q.mkQ ∘ₗ (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap from
    (Submodule.Quotient.eq _).1 (LinearMap.congr_fun h z)
  refine ext_of_singular Set.univ (T := fun j => Q.mapQ Q (tensorF N M j) (hQ j))
    (fun j _ => LinearMap.ext fun x => ?_) (fun j _ => LinearMap.ext fun x => ?_)
    fun l m v w hv hs hw => ?_
  · exact congrArg Q.mkQ (LinearMap.congr_fun (hf.comm_F j trivial) x)
  · exact (Submodule.Quotient.eq _).2 (comm_tensorF_sub_mem M N j x)
  · refine (Submodule.Quotient.eq _).2 ?_
    rw [hf.apply_singular l m v w hv hs hw, cartanSwap_tmul hv hw, LinearEquiv.coe_coe, comm_tmul]
    exact smul_sub_self_mem (constantCoeff_coe_hadicPow _) _

/-- A braiding is the Cartan swap on the tensors whose second factor is killed by all the `F i`. -/
theorem apply_cosingular (hf : IsPartialBraiding M N Set.univ f) {m : Module.Dual ℂ 𝔥} {w : N.M}
    (hw : w ∈ weightSpace N.H m) (hF : ∀ i, N.F i w = 0) (u : M.M) :
    f (u ⊗ₜ[ℂ⟦X⟧] w) = cartanSwap M N (u ⊗ₜ[ℂ⟦X⟧] w) := by
  have hsp := induction_singular (M := M) Set.univ
    (p := fun _ u => f (u ⊗ₜ[ℂ⟦X⟧] w) = cartanSwap M N (u ⊗ₜ[ℂ⟦X⟧] w))
    (fun l v hv hs => hf.apply_singular l m v w hv hs hw)
    (fun j _ l v hv hp => by
      have h1 := LinearMap.congr_fun (hf.comm_F j trivial) (v ⊗ₜ[ℂ⟦X⟧] w)
      have h2 := LinearMap.congr_fun (cartanSwap_comp_tensorFInv M N j) (v ⊗ₜ[ℂ⟦X⟧] w)
      simp only [LinearMap.comp_apply, tensorF_tmul j hv, hF, TensorProduct.tmul_zero, smul_zero,
        add_zero, hp] at h1
      simp only [LinearMap.comp_apply, tensorFInv, LinearMap.add_apply, map_tmul,
        Module.End.one_apply, hF, TensorProduct.tmul_zero, add_zero] at h2
      rw [h1, h2])
  exact LinearMap.congr_fun (LinearMap.ext_on hsp (f := f ∘ₗ (TensorProduct.mk ℂ⟦X⟧ M.M N.M).flip w)
    (g := cartanSwap M N ∘ₗ (TensorProduct.mk ℂ⟦X⟧ M.M N.M).flip w) fun u hu => hu.choose_spec.2) u

/-- A braiding is bijective, given one in the other order. -/
theorem bijective (hf : IsPartialBraiding M N Set.univ f)
    {g : N.M ⊗[ℂ⟦X⟧] M.M →ₗ[ℂ⟦X⟧] M.M ⊗[ℂ⟦X⟧] N.M} (hg : IsPartialBraiding N M Set.univ g) :
    Function.Bijective f := by
  have key : ∀ {M N : HadicWeightRep Λ B α} {f : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M}
      {g : N.M ⊗[ℂ⟦X⟧] M.M →ₗ[ℂ⟦X⟧] M.M ⊗[ℂ⟦X⟧] N.M}, IsPartialBraiding M N Set.univ f →
        IsPartialBraiding N M Set.univ g → Function.Bijective (g ∘ₗ f) :=
    fun {M N f g} hf hg => bijective_of_sub_self_mem _ fun z => by
      obtain ⟨y, hy⟩ := mem_varSubmodule.1 (hf.sub_comm_mem z)
      have h := hg.sub_comm_mem (TensorProduct.comm ℂ⟦X⟧ M.M N.M z)
      have e : (TensorProduct.comm ℂ⟦X⟧ N.M M.M) (TensorProduct.comm ℂ⟦X⟧ M.M N.M z) = z :=
        (TensorProduct.comm ℂ⟦X⟧ M.M N.M).symm_apply_apply z
      rw [e] at h
      rw [LinearMap.comp_apply, eq_add_of_sub_eq hy.symm, map_add, map_smul, add_sub_assoc]
      exact add_mem ⟨g y, rfl⟩ h
  exact ⟨Function.Injective.of_comp (f := g) (key hf hg).1,
    Function.Surjective.of_comp (g := g) (key hg hf).2⟩

end IsPartialBraiding

/-- A braiding given by the universal R-matrix is a braiding of all the simple roots. -/
theorem isPartialBraiding_of_isRMatrixBraiding {c : M ⊗ N ⟶ N ⊗ M} (hc : IsRMatrixBraiding c) :
    IsPartialBraiding M N Set.univ c.hom where
  comm_H := c.comm_H
  comm_E j _ := c.comm_E j
  comm_F j _ := c.comm_F j
  apply_singular l m v w hv hs hw :=
    (hc.1 l m v w hv (fun i => hs i trivial) hw).trans (cartanSwap_tmul hv hw).symm

/-- A morphism that is the Cartan swap on singular tensors is given by the universal R-matrix. -/
theorem isRMatrixBraiding_of_apply_singular {c : M ⊗ N ⟶ N ⊗ M}
    (hc : IsPartialBraiding M N Set.univ c.hom) : IsRMatrixBraiding c := by
  have hval : ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
      (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m →
      c.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) :=
    fun l m v w hv hE hw =>
      (hc.apply_singular l m v w hv (fun i _ => hE i) hw).trans (cartanSwap_tmul hv hw)
  refine ⟨hval, fun i l m v w k hv hE hw => ?_⟩
  exact apply_pow_F_tmul_eq_comm_sum M N c.hom i (c.comm_F i) hv (hE i)
    (fun m' w' hw' => hval l m' v w' hv hE hw') k hw

/-- Both sides of the first hexagon multiply a tensor by the product of the scalars. -/
theorem hexagon_value_forward {U V W : Type*} [AddCommGroup U] [Module ℂ⟦X⟧ U] [AddCommGroup V]
    [Module ℂ⟦X⟧ V] [AddCommGroup W] [Module ℂ⟦X⟧ W]
    (c : U ⊗[ℂ⟦X⟧] (V ⊗[ℂ⟦X⟧] W) →ₗ[ℂ⟦X⟧] (V ⊗[ℂ⟦X⟧] W) ⊗[ℂ⟦X⟧] U)
    (c₁ : U ⊗[ℂ⟦X⟧] V →ₗ[ℂ⟦X⟧] V ⊗[ℂ⟦X⟧] U) (c₂ : U ⊗[ℂ⟦X⟧] W →ₗ[ℂ⟦X⟧] W ⊗[ℂ⟦X⟧] U)
    {v : U} {x : V} {y : W} {s₁ s₂ : ℂ⟦X⟧}
    (h : c (v ⊗ₜ[ℂ⟦X⟧] (x ⊗ₜ[ℂ⟦X⟧] y)) = (s₁ * s₂) • ((x ⊗ₜ[ℂ⟦X⟧] y) ⊗ₜ[ℂ⟦X⟧] v))
    (h₁ : c₁ (v ⊗ₜ[ℂ⟦X⟧] x) = s₁ • (x ⊗ₜ[ℂ⟦X⟧] v))
    (h₂ : c₂ (v ⊗ₜ[ℂ⟦X⟧] y) = s₂ • (y ⊗ₜ[ℂ⟦X⟧] v)) :
    TensorProduct.assoc ℂ⟦X⟧ V W U (c (v ⊗ₜ[ℂ⟦X⟧] (x ⊗ₜ[ℂ⟦X⟧] y))) =
      TensorProduct.map LinearMap.id c₂
        (TensorProduct.assoc ℂ⟦X⟧ V U W (c₁ (v ⊗ₜ[ℂ⟦X⟧] x) ⊗ₜ[ℂ⟦X⟧] y)) := by
  rw [h, h₁, ← smul_tmul', map_smul, map_smul, map_smul, assoc_tmul, assoc_tmul, map_tmul, h₂,
    LinearMap.id_apply, tmul_smul, smul_smul]

/-- Both sides of the second hexagon multiply a tensor by the product of the scalars. -/
theorem hexagon_value_reverse {U V W : Type*} [AddCommGroup U] [Module ℂ⟦X⟧ U] [AddCommGroup V]
    [Module ℂ⟦X⟧ V] [AddCommGroup W] [Module ℂ⟦X⟧ W]
    (c : (U ⊗[ℂ⟦X⟧] V) ⊗[ℂ⟦X⟧] W →ₗ[ℂ⟦X⟧] W ⊗[ℂ⟦X⟧] (U ⊗[ℂ⟦X⟧] V))
    (c₁ : U ⊗[ℂ⟦X⟧] W →ₗ[ℂ⟦X⟧] W ⊗[ℂ⟦X⟧] U) (c₂ : V ⊗[ℂ⟦X⟧] W →ₗ[ℂ⟦X⟧] W ⊗[ℂ⟦X⟧] V)
    {x : U} {y : V} {w : W} {s₁ s₂ : ℂ⟦X⟧}
    (h : c ((x ⊗ₜ[ℂ⟦X⟧] y) ⊗ₜ[ℂ⟦X⟧] w) = (s₂ * s₁) • (w ⊗ₜ[ℂ⟦X⟧] (x ⊗ₜ[ℂ⟦X⟧] y)))
    (h₁ : c₁ (x ⊗ₜ[ℂ⟦X⟧] w) = s₁ • (w ⊗ₜ[ℂ⟦X⟧] x))
    (h₂ : c₂ (y ⊗ₜ[ℂ⟦X⟧] w) = s₂ • (w ⊗ₜ[ℂ⟦X⟧] y)) :
    (TensorProduct.assoc ℂ⟦X⟧ W U V).symm (c ((x ⊗ₜ[ℂ⟦X⟧] y) ⊗ₜ[ℂ⟦X⟧] w)) =
      TensorProduct.map c₁ LinearMap.id
        ((TensorProduct.assoc ℂ⟦X⟧ U W V).symm (x ⊗ₜ[ℂ⟦X⟧] c₂ (y ⊗ₜ[ℂ⟦X⟧] w))) := by
  rw [h, h₂, tmul_smul, map_smul, map_smul, map_smul, assoc_symm_tmul, assoc_symm_tmul, map_tmul,
    h₁, LinearMap.id_apply, ← smul_tmul', smul_smul]

section Category

variable {b : ∀ M N : HadicWeightRep Λ B α, M ⊗ N ≅ N ⊗ M}
  (hb : ∀ M N, IsPartialBraiding M N Set.univ (b M N).hom.hom)
include hb

/-- The value of a braiding on a singular tensor. -/
theorem braiding_tmul {l m : Module.Dual ℂ 𝔥} {v : M.M} {w : N.M} (hv : v ∈ weightSpace M.H l)
    (hE : ∀ i, M.E i v = 0) (hw : w ∈ weightSpace N.H m) :
    (b M N).hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) :=
  ((hb M N).apply_singular l m v w hv (fun i _ => hE i) hw).trans (cartanSwap_tmul hv hw)

/-- The value of a braiding on a tensor with a cosingular second factor. -/
theorem braiding_tmul_cosingular {l m : Module.Dual ℂ 𝔥} {v : M.M} {w : N.M}
    (hv : v ∈ weightSpace M.H l) (hF : ∀ i, N.F i w = 0) (hw : w ∈ weightSpace N.H m) :
    (b M N).hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) :=
  ((hb M N).apply_cosingular hw hF v).trans (cartanSwap_tmul hv hw)

/-- Braidings are natural in the second variable. -/
theorem naturality_right (L : HadicWeightRep Λ B α) {M N : HadicWeightRep Λ B α} (f : M ⟶ N) :
    L ◁ f ≫ (b L N).hom = (b L M).hom ≫ f ▷ L :=
  hom_ext_of_singular fun l m v w hv hE hw => by
    change (b L N).hom.hom (v ⊗ₜ[ℂ⟦X⟧] f.hom w) =
      TensorProduct.map f.hom LinearMap.id ((b L M).hom.hom (v ⊗ₜ[ℂ⟦X⟧] w))
    rw [braiding_tmul hb hv hE (f.map_mem_weightSpace hw), braiding_tmul hb hv hE hw]
    exact (map_smul (TensorProduct.map f.hom (LinearMap.id (M := L.M))) _
      (w ⊗ₜ[ℂ⟦X⟧] v)).symm

/-- Braidings are natural in the first variable. -/
theorem naturality_left {M N : HadicWeightRep Λ B α} (f : M ⟶ N) (L : HadicWeightRep Λ B α) :
    f ▷ L ≫ (b N L).hom = (b M L).hom ≫ L ◁ f :=
  hom_ext_of_singular fun l m v w hv hE hw => by
    change (b N L).hom.hom (f.hom v ⊗ₜ[ℂ⟦X⟧] w) =
      TensorProduct.map LinearMap.id f.hom ((b M L).hom.hom (v ⊗ₜ[ℂ⟦X⟧] w))
    rw [braiding_tmul hb hv hE hw, braiding_tmul hb (f.map_mem_weightSpace hv)
      (fun i => by
        have h := LinearMap.congr_fun (f.comm_E i) v
        simp only [LinearMap.comp_apply, hE i, map_zero] at h
        exact h.symm) hw]
    exact (map_smul (TensorProduct.map (LinearMap.id (M := L.M)) f.hom) _
      (w ⊗ₜ[ℂ⟦X⟧] v)).symm

/-- The first hexagon. -/
theorem hexagon_forward (U V W : HadicWeightRep Λ B α) :
    (α_ U V W).hom ≫ (b U (V ⊗ W)).hom ≫ (α_ V W U).hom =
      ((b U V).hom ▷ W) ≫ (α_ V U W).hom ≫ (V ◁ (b U W).hom) := by
  rw [← cancel_epi (α_ U V W).inv, Iso.inv_hom_id_assoc]
  refine hom_ext_of_singular fun l m v u hv hE _ => ?_
  refine LinearMap.congr_fun (f := ((b U (V ⊗ W)).hom ≫ (α_ V W U).hom).hom ∘ₗ
      TensorProduct.mk ℂ⟦X⟧ U.M (V.M ⊗[ℂ⟦X⟧] W.M) v)
    (g := ((α_ U V W).inv ≫ ((b U V).hom ▷ W) ≫ (α_ V U W).hom ≫ (V ◁ (b U W).hom)).hom ∘ₗ
      TensorProduct.mk ℂ⟦X⟧ U.M (V.M ⊗[ℂ⟦X⟧] W.M) v) ?_ u
  refine ext_tmul_weight V W fun m₁ m₂ x y hx hy => ?_
  have e₁ := braiding_tmul hb (N := V ⊗ W) hv hE (tmul_mem_weightSpace V W hx hy)
  have e₂ := braiding_tmul hb hv hE hx
  have e₃ := braiding_tmul hb hv hE hy
  rw [pairing_add_right, hadicPow_add, Units.val_mul] at e₁
  exact hexagon_value_forward _ _ _ e₁ e₂ e₃

/-- The second hexagon. -/
theorem hexagon_reverse (U V W : HadicWeightRep Λ B α) :
    (α_ U V W).inv ≫ (b (U ⊗ V) W).hom ≫ (α_ W U V).inv =
      (U ◁ (b V W).hom) ≫ (α_ U W V).inv ≫ ((b U W).hom ▷ V) := by
  rw [← cancel_epi (α_ U V W).hom, Iso.hom_inv_id_assoc]
  refine hom_ext_of_singular_cosingular fun l m z w _ _ hw hF => ?_
  refine LinearMap.congr_fun (f := ((b (U ⊗ V) W).hom ≫ (α_ W U V).inv).hom ∘ₗ
      (TensorProduct.mk ℂ⟦X⟧ (U.M ⊗[ℂ⟦X⟧] V.M) W.M).flip w)
    (g := ((α_ U V W).hom ≫ (U ◁ (b V W).hom) ≫ (α_ U W V).inv ≫ ((b U W).hom ▷ V)).hom ∘ₗ
      (TensorProduct.mk ℂ⟦X⟧ (U.M ⊗[ℂ⟦X⟧] V.M) W.M).flip w) ?_ z
  refine ext_tmul_weight U V fun l₁ l₂ x y hx hy => ?_
  have e₁ := braiding_tmul_cosingular hb (M := U ⊗ V) (tmul_mem_weightSpace U V hx hy) hF hw
  have e₂ := braiding_tmul_cosingular hb hy hF hw
  have e₃ := braiding_tmul_cosingular hb hx hF hw
  rw [add_comm l₁, pairing_add_left, hadicPow_add, Units.val_mul] at e₁
  exact hexagon_value_reverse _ _ _ e₁ e₃ e₂

end Category

/-- **Braidings of all pairs make the weight representations a braided category, with the braiding
of the universal R-matrix.** -/
theorem exists_braidedCategory
    (h : ∀ M N : HadicWeightRep Λ B α, ∃ f, IsPartialBraiding M N Set.univ f) :
    ∃ _ : BraidedCategory (HadicWeightRep Λ B α),
      ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom := by
  choose f hf using h
  let b : ∀ M N : HadicWeightRep Λ B α, M ⊗ N ≅ N ⊗ M := fun M N =>
    isoOfLinearEquiv (LinearEquiv.ofBijective _ ((hf M N).bijective (hf N M))) (hf M N).comm_H
      (fun i => (hf M N).comm_E i trivial) fun i => (hf M N).comm_F i trivial
  have hb : ∀ M N, IsPartialBraiding M N Set.univ (b M N).hom.hom := hf
  exact ⟨{ braiding := b
           braiding_naturality_right := fun L _ _ g => naturality_right hb L g
           braiding_naturality_left := fun g L => naturality_left hb g L
           hexagon_forward := hexagon_forward hb
           hexagon_reverse := hexagon_reverse hb },
    fun M N => isRMatrixBraiding_of_apply_singular (hb M N)⟩

end DefectTQFT.FockRosly
