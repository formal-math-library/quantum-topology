import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit


noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace DisjointUnion

section Generic
variable {A : Type} [AddCommGroup A] {X X₁ X₂ : Type} [TopologicalSpace X] [TopologicalSpace X₁]
  [TopologicalSpace X₂]

def lam (e : X ≃ₜ X₁ ⊕ X₂) (ρ : Coc A X) : Coc A X₁ × Coc A X₂ :=
  (pull (inlC e) ρ, pull (inrC e) ρ)

lemma pull_homC_symm (e : X ≃ₜ X₁ ⊕ X₂) (ρ : Coc A X) :
    pull (homC e) (pull (homC e.symm) ρ) = ρ := by
  rw [← pull_comp]
  have : (homC e.symm).comp (homC e) = ContinuousMap.id X := by ext x; simp [homC]
  rw [this, pull_id]

lemma homC_symm_pull (e : X ≃ₜ X₁ ⊕ X₂) (ρ : Coc A (X₁ ⊕ X₂)) :
    pull (homC e.symm) (pull (homC e) ρ) = ρ := by
  rw [← pull_comp]
  have : (homC e).comp (homC e.symm) = ContinuousMap.id _ := by ext x; simp [homC]
  rw [this, pull_id]

lemma lam_bij (h2 : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) : Function.Bijective (lam (A := A) e) := by
  have hS := h2 X₁ X₂
  have hP : Function.Bijective (pull (A := A) (homC e.symm)) :=
    Function.bijective_iff_has_inverse.2 ⟨pull (homC e), pull_homC_symm e, homC_symm_pull e⟩
  exact hS.comp hP

lemma lam_cob (e : X ≃ₜ X₁ ⊕ X₂) (ρ : Coc A X) (G : X → A) :
    lam e (ρ + cob G) = lam e ρ + (cob (G ∘ inlC e), cob (G ∘ inrC e)) := rfl

omit [AddCommGroup A] in
lemma elim_inl (e : X ≃ₜ X₁ ⊕ X₂) (g₁ : X₁ → A) (g₂ : X₂ → A) :
    (Sum.elim g₁ g₂ ∘ e) ∘ inlC e = g₁ := by
  funext x; simp [inlC]

omit [AddCommGroup A] in
lemma elim_inr (e : X ≃ₜ X₁ ⊕ X₂) (g₁ : X₁ → A) (g₂ : X₂ → A) :
    (Sum.elim g₁ g₂ ∘ e) ∘ inrC e = g₂ := by
  funext x; simp [inrC]

def lamE (h2 : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) : Coc A X ≃ Coc A X₁ × Coc A X₂ :=
  Equiv.ofBijective _ (lam_bij h2 e)

lemma lamE_apply (h2 : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) (ρ : Coc A X) :
    lamE h2 e ρ = lam e ρ := rfl

lemma pull_inl_symm (h2 : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) (p : Coc A X₁ × Coc A X₂) :
    pull (inlC e) ((lamE h2 e).symm p) = p.1 :=
  congrArg Prod.fst ((lamE h2 e).apply_symm_apply p)

lemma pull_inr_symm (h2 : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) (p : Coc A X₁ × Coc A X₂) :
    pull (inrC e) ((lamE h2 e).symm p) = p.2 :=
  congrArg Prod.snd ((lamE h2 e).apply_symm_apply p)

lemma lamE_symm_cob (h2 : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) (ρ₁ : Coc A X₁) (ρ₂ : Coc A X₂)
    (g₁ : X₁ → A) (g₂ : X₂ → A) :
    (lamE h2 e).symm (ρ₁ + cob g₁, ρ₂ + cob g₂) =
      (lamE h2 e).symm (ρ₁, ρ₂) + cob (Sum.elim g₁ g₂ ∘ e) := by
  apply (lamE h2 e).injective
  rw [Equiv.apply_symm_apply, lamE_apply, lam_cob, elim_inl, elim_inr,
    show lam e ((lamE h2 e).symm (ρ₁, ρ₂)) = (ρ₁, ρ₂) from (lamE h2 e).apply_symm_apply _]
  rfl

end Generic

lemma tensor_eq_sum {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ M) (x : M ⊗[ℂ] N) :
    ∃ ψ : ι → N, x = ∑ i, B i ⊗ₜ ψ i := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a b =>
    refine ⟨fun i => B.repr a i • b, ?_⟩
    conv_lhs => rw [← B.sum_repr a]
    rw [TensorProduct.sum_tmul]
    simp [TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨ψ, rfl⟩ := hx
    obtain ⟨ψ', rfl⟩ := hy
    exact ⟨ψ + ψ', by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩

variable {n}

lemma param_eq {Y : ExtendedSurface} {i i' : Y.boundaryIndex}
    (h : Y.param i (vtx 0) = Y.param i' (vtx 0)) : i = i' := by
  by_contra hne
  exact Set.disjoint_left.1 (Y.param_disjoint hne) ⟨vtx 0, rfl⟩ ⟨vtx 0, h.symm⟩

variable {Y₁ Y₂ Z : LES n} {e : Z.toExtendedSurface.carrier ≃ₜ
    Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier}

omit [NeZero n] in
lemma exists_equiv (he : Y₁.IsDisjointUnionVia Y₂ Z e) :
    ∃ σ : Y₁.toExtendedSurface.boundaryIndex ⊕ Y₂.toExtendedSurface.boundaryIndex ≃
      Z.toExtendedSurface.boundaryIndex,
    (∀ i t, e (Z.toExtendedSurface.param (σ (.inl i)) t) =
      .inl (Y₁.toExtendedSurface.param i t)) ∧
    (∀ i t, e (Z.toExtendedSurface.param (σ (.inr i)) t) =
      .inr (Y₂.toExtendedSurface.param i t)) ∧
    (∀ i, Z.label (σ (.inl i)) = Y₁.label i) ∧ (∀ i, Z.label (σ (.inr i)) = Y₂.label i) := by
  obtain ⟨⟨-, -, -, -, -, -, h7, h8, h9⟩, hl1, hl2⟩ := he
  choose f₁ hf₁ using h8
  choose f₂ hf₂ using h9
  have hinj : Function.Injective (Sum.elim f₁ f₂) := by
    rintro (i | i) (i' | i') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · have := (hf₁ i (vtx 0)).symm.trans (h ▸ hf₁ i' (vtx 0))
      rw [param_eq (Sum.inl_injective this)]
    · have := (hf₁ i (vtx 0)).symm.trans (h ▸ hf₂ i' (vtx 0))
      exact absurd this (by simp)
    · have := (hf₂ i (vtx 0)).symm.trans (h ▸ hf₁ i' (vtx 0))
      exact absurd this (by simp)
    · have := (hf₂ i (vtx 0)).symm.trans (h ▸ hf₂ i' (vtx 0))
      rw [param_eq (Sum.inr_injective this)]
  have hsurj : Function.Surjective (Sum.elim f₁ f₂) := by
    intro j
    rcases h7 j with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨.inl i, param_eq (e.injective ?_)⟩
      simp only [Sum.elim_inl]
      rw [hf₁, hi]
    · refine ⟨.inr i, param_eq (e.injective ?_)⟩
      simp only [Sum.elim_inr]
      rw [hf₂, hi]
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, hf₁, hf₂, fun i => hl1 _ _ (hf₁ i),
    fun i => hl2 _ _ (hf₂ i)⟩

omit [NeZero n] in
lemma bp_inl {i : Y₁.toExtendedSurface.boundaryIndex}
    {j : Z.toExtendedSurface.boundaryIndex}
    (he : ∀ t, e (Z.toExtendedSurface.param j t) = .inl (Y₁.toExtendedSurface.param i t)) :
    bp Z.toExtendedSurface j = inlC e (bp Y₁.toExtendedSurface i) := by
  show _ = e.symm (.inl _)
  rw [bp, bp, ← he, e.symm_apply_apply]

omit [NeZero n] in
lemma bp_inr {i : Y₂.toExtendedSurface.boundaryIndex}
    {j : Z.toExtendedSurface.boundaryIndex}
    (he : ∀ t, e (Z.toExtendedSurface.param j t) = .inr (Y₂.toExtendedSurface.param i t)) :
    bp Z.toExtendedSurface j = inrC e (bp Y₂.toExtendedSurface i) := by
  show _ = e.symm (.inr _)
  rw [bp, bp, ← he, e.symm_apply_apply]

omit [NeZero n] in
lemma hol_inl {i : Y₁.toExtendedSurface.boundaryIndex}
    {j : Z.toExtendedSurface.boundaryIndex}
    (h1 : SurfTop)
    (he : ∀ t, e (Z.toExtendedSurface.param j t) = .inl (Y₁.toExtendedSurface.param i t))
    (ρ : Coc (ZMod n) Z.toExtendedSurface.carrier) :
    hol Z.toExtendedSurface j ρ = hol Y₁.toExtendedSurface i (pull (inlC e) ρ) := by
  have : paramC Z.toExtendedSurface j = (inlC e).comp (paramC Y₁.toExtendedSurface i) := by
    ext t
    rw [ContinuousMap.comp_apply, paramC_apply h1, paramC_apply h1]
    show _ = e.symm (.inl _)
    rw [← he, e.symm_apply_apply]
  rw [hol, hol, this, pull_comp]

omit [NeZero n] in
lemma hol_inr {i : Y₂.toExtendedSurface.boundaryIndex}
    {j : Z.toExtendedSurface.boundaryIndex}
    (h1 : SurfTop)
    (he : ∀ t, e (Z.toExtendedSurface.param j t) = .inr (Y₂.toExtendedSurface.param i t))
    (ρ : Coc (ZMod n) Z.toExtendedSurface.carrier) :
    hol Z.toExtendedSurface j ρ = hol Y₂.toExtendedSurface i (pull (inrC e) ρ) := by
  have : paramC Z.toExtendedSurface j = (inrC e).comp (paramC Y₂.toExtendedSurface i) := by
    ext t
    rw [ContinuousMap.comp_apply, paramC_apply h1, paramC_apply h1]
    show _ = e.symm (.inr _)
    rw [← he, e.symm_apply_apply]
  rw [hol, hol, this, pull_comp]

lemma wt_split (h1 : SurfTop) (he : Y₁.IsDisjointUnionVia Y₂ Z e)
    (g : Z.toExtendedSurface.carrier → ZMod n) :
    wt n Z g = wt n Y₁ (g ∘ inlC e) * wt n Y₂ (g ∘ inrC e) := by
  obtain ⟨σ, hs₁, hs₂, hl₁, hl₂⟩ := exists_equiv he
  have := (h1 Y₁.toExtendedSurface).2.2.2.1
  have := (h1 Y₂.toExtendedSurface).2.2.2.1
  have := (h1 Z.toExtendedSurface).2.2.2.1
  have := Fintype.ofFinite Y₁.toExtendedSurface.boundaryIndex
  have := Fintype.ofFinite Y₂.toExtendedSurface.boundaryIndex
  have := Fintype.ofFinite Z.toExtendedSurface.boundaryIndex
  simp only [wt, finprod_eq_prod_of_fintype]
  rw [← σ.prod_comp, Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_
  · rw [hl₁, bp_inl (hs₁ i)]; rfl
  · rw [hl₂, bp_inr (hs₂ i)]; rfl

lemma wt_vanish (Y : LES n) (g : Y.toExtendedSurface.carrier → ZMod n)
    (hg : ∀ i, g (bp Y.toExtendedSurface i) = 0) : wt n Y g = 1 := by
  simp [wt, hg, chi_zero]

lemma vspFinite (h3 : BunFinite (ZMod n)) (Y : LES n) : FiniteDimensional ℂ (Vsp n Y) := by
  have := (h3 Y.toExtendedSurface).1
  let T : Vsp n Y →ₗ[ℂ]
      (Bun (ZMod n) Y.toExtendedSurface.carrier (marks Y.toExtendedSurface) → ℂ) :=
    { toFun := fun φ q => φ.1 q.out, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective T fun φ ψ h => Subtype.ext (funext fun ρ => ?_)
  have hq := QuotientAddGroup.out_eq'
    (s := gauge (ZMod n) (marks Y.toExtendedSurface)) (ρ : Bun _ _ _)
  rw [QuotientAddGroup.eq] at hq
  obtain ⟨g, hg, hgρ⟩ := AddSubgroup.mem_map.1 hq
  have hρ : ρ = (QuotientAddGroup.mk ρ : Bun _ _ (marks Y.toExtendedSurface)).out + cob g := by
    rw [hgρ]; abel
  have hw : wt n Y g = 1 := wt_vanish Y g fun i => hg _ ⟨i, rfl⟩
  have hT := congrFun h (QuotientAddGroup.mk ρ)
  simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at hT
  rw [hρ, (mem_Vsp n).1 φ.2 |>.equiv, (mem_Vsp n).1 ψ.2 |>.equiv, hw, hT]

end DisjointUnion

namespace DisjointUnion
theorem duMem (h1 : SurfTop) : DuMem n := by
  intro Y₁ Y₂ Z e he φ₁ hφ₁ φ₂ hφ₂
  rw [mem_Vsp] at hφ₁ hφ₂ ⊢
  obtain ⟨σ, hs₁, hs₂, hl₁, hl₂⟩ := exists_equiv he
  refine ⟨fun ρ g => ?_, fun ρ j hj => ?_⟩
  · simp only [Pi.mul_apply, res_apply, map_add, pull_cob, hφ₁.equiv, hφ₂.equiv,
      wt_split h1 he g]
    ring
  · obtain ⟨k, rfl⟩ := σ.surjective j
    rcases k with i | i
    · rw [hol_inl h1 (hs₁ i), hl₁] at hj
      simp [res_apply, hφ₁.supp _ i hj]
    · rw [hol_inr h1 (hs₂ i), hl₂] at hj
      simp [res_apply, hφ₂.supp _ i hj]
end DisjointUnion

namespace DisjointUnion

variable {n} {Y₁ Y₂ Z : LES n} {e : Z.toExtendedSurface.carrier ≃ₜ
    Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier}

lemma duBack_apply (hm : DuMem n) (he : Y₁.IsDisjointUnionVia Y₂ Z e) {ι : Type} [Fintype ι]
    (a : ι → Vsp n Y₁) (b : ι → Vsp n Y₂) (ρ : Coc (ZMod n) Z.toExtendedSurface.carrier) :
    (duBack hm e he (∑ i, a i ⊗ₜ b i)).1 ρ =
      ∑ i, (a i).1 (pull (inlC e) ρ) * (b i).1 (pull (inrC e) ρ) := by
  simp [duBack, res_apply]

def Phi (h2 : SumSplit (ZMod n)) (e : Z.toExtendedSurface.carrier ≃ₜ
    Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier)
    (φ : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ)
    (ρ₁ : Coc (ZMod n) Y₁.toExtendedSurface.carrier)
    (ρ₂ : Coc (ZMod n) Y₂.toExtendedSurface.carrier) : ℂ :=
  φ ((lamE h2 e).symm (ρ₁, ρ₂))

lemma Phi_equiv (h1 : SurfTop) (h2 : SumSplit (ZMod n)) (he : Y₁.IsDisjointUnionVia Y₂ Z e)
    {φ} (hφ : φ ∈ Vsp n Z) (ρ₁ ρ₂ g₁ g₂) :
    Phi h2 e φ (ρ₁ + cob g₁) (ρ₂ + cob g₂) = wt n Y₁ g₁ * wt n Y₂ g₂ * Phi h2 e φ ρ₁ ρ₂ := by
  rw [Phi, Phi, lamE_symm_cob, ((mem_Vsp n).1 hφ).equiv, wt_split h1 he, elim_inl, elim_inr]

lemma Phi_supp₁ (h1 : SurfTop) (h2 : SumSplit (ZMod n)) (he : Y₁.IsDisjointUnionVia Y₂ Z e)
    {φ} (hφ : φ ∈ Vsp n Z) (ρ₁ ρ₂ i) (hi : hol Y₁.toExtendedSurface i ρ₁ ≠ (Y₁.label i).1) :
    Phi h2 e φ ρ₁ ρ₂ = 0 := by
  obtain ⟨σ, hs₁, hs₂, hl₁, hl₂⟩ := exists_equiv he
  refine ((mem_Vsp n).1 hφ).supp _ (σ (.inl i)) ?_
  rwa [hol_inl h1 (hs₁ i), hl₁, pull_inl_symm]

lemma Phi_supp₂ (h1 : SurfTop) (h2 : SumSplit (ZMod n)) (he : Y₁.IsDisjointUnionVia Y₂ Z e)
    {φ} (hφ : φ ∈ Vsp n Z) (ρ₁ ρ₂ i) (hi : hol Y₂.toExtendedSurface i ρ₂ ≠ (Y₂.label i).1) :
    Phi h2 e φ ρ₁ ρ₂ = 0 := by
  obtain ⟨σ, hs₁, hs₂, hl₁, hl₂⟩ := exists_equiv he
  refine ((mem_Vsp n).1 hφ).supp _ (σ (.inr i)) ?_
  rwa [hol_inr h1 (hs₂ i), hl₂, pull_inr_symm]

def slice (h1 : SurfTop) (h2 : SumSplit (ZMod n)) (he : Y₁.IsDisjointUnionVia Y₂ Z e)
    (φ : Vsp n Z) (ρ₂ : Coc (ZMod n) Y₂.toExtendedSurface.carrier) : Vsp n Y₁ :=
  ⟨fun ρ₁ => Phi h2 e φ.1 ρ₁ ρ₂, (mem_Vsp n).2
    ⟨fun ρ₁ g => by
      have := Phi_equiv h1 h2 he φ.2 ρ₁ ρ₂ g 0
      rwa [map_zero, add_zero, wt_vanish Y₂ 0 fun _ => rfl, mul_one] at this,
    fun ρ₁ i hi => Phi_supp₁ h1 h2 he φ.2 ρ₁ ρ₂ i hi⟩⟩

lemma slice_cob (h1 : SurfTop) (h2 : SumSplit (ZMod n)) (he : Y₁.IsDisjointUnionVia Y₂ Z e)
    (φ : Vsp n Z) (ρ₂ g) :
    slice h1 h2 he φ (ρ₂ + cob g) = wt n Y₂ g • slice h1 h2 he φ ρ₂ := by
  refine Subtype.ext (funext fun ρ₁ => ?_)
  have := Phi_equiv h1 h2 he φ.2 ρ₁ ρ₂ 0 g
  rw [map_zero, add_zero, wt_vanish Y₁ 0 fun _ => rfl, one_mul] at this
  exact this

end DisjointUnion

namespace DisjointUnion
theorem duBij (h1 : SurfTop) (h2 : SumSplit (ZMod n)) (h3 : BunFinite (ZMod n))
    (hm : DuMem n) : DuBij n hm := by
  intro Y₁ Y₂ Z e he
  have := vspFinite h3 Y₁
  let B := Module.finBasis ℂ (Vsp n Y₁)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨ψ, rfl⟩ := tensor_eq_sum B x
    have hψ : ∀ i, ψ i = 0 := by
      intro i
      refine Subtype.ext (funext fun ρ₂ => ?_)
      refine Fintype.linearIndependent_iff.1 B.linearIndependent (fun k => (ψ k).1 ρ₂) ?_ i
      refine Subtype.ext (funext fun ρ₁ => ?_)
      have := congrArg (fun v : Vsp n Z => v.1 ((lamE h2 e).symm (ρ₁, ρ₂))) hx
      simp only [duBack_apply, pull_inl_symm, pull_inr_symm] at this
      simpa [Finset.sum_apply, mul_comm] using this
    simp [hψ]
  · intro φ
    let c : Fin (Module.finrank ℂ (Vsp n Y₁)) → Vsp n Y₂ := fun k =>
      ⟨fun ρ₂ => B.repr (slice h1 h2 he φ ρ₂) k, (mem_Vsp n).2
        ⟨fun ρ₂ g => by simp [slice_cob],
        fun ρ₂ i hi => by
          have : slice h1 h2 he φ ρ₂ = 0 :=
            Subtype.ext (funext fun ρ₁ => Phi_supp₂ h1 h2 he φ.2 ρ₁ ρ₂ i hi)
          simp [this]⟩⟩
    refine ⟨∑ k, B k ⊗ₜ c k, Subtype.ext (funext fun ρ => ?_)⟩
    rw [duBack_apply]
    have := congrArg (fun v : Vsp n Y₁ => v.1 (pull (inlC e) ρ))
      (B.sum_repr (slice h1 h2 he φ (pull (inrC e) ρ)))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    simp only [c, mul_comm ((B _).1 _)]
    rw [this]
    show φ.1 ((lamE h2 e).symm (lamE h2 e ρ)) = φ.1 ρ
    rw [Equiv.symm_apply_apply]

end DisjointUnion

end DijkgraafWitten
