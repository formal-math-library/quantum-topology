/-
Null-homotopic morphisms of p-DG modules are those that factor through `H ⊗ M`.
-/
import Canon.Lemmas.Checks.PDG.ComplexTensor
import Canon.Lemmas.PDG.Derived.ConeHomotopy

/-!
# Null-homotopic morphisms factor through the free module

The morphisms out of the p-DG module `H ⊗ M` are the linear maps `h` out of `M`, by
`∂ⁱ ⊗ m ↦ ad(∂)ⁱ(h) m`.  Hence a morphism out of `M` is null-homotopic in the sense of
`PDG.IsNullHomotopic` exactly when it factors through the embedding `m ↦ ∂^(p-1) ⊗ m` of `M` into
`H ⊗ M`, shifted so that the embedding has degree zero.
-/

noncomputable section

open CategoryTheory TensorProduct PDG

namespace Checks.PComplexHopf

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {M N : Mod A}

/-- The module `(H ⊗ M){-(p-1)δ}`, in the source's case `δ = 2` the module `H{2-2p} ⊗ M`. -/
def hull (M : Mod A) : Mod A :=
  (tensor (free k p δ) M).shift (-(((p : ℤ) - 1) * δ))

/-- The embedding `m ↦ ∂^(p-1) ⊗ m` of `M` into `H{2-2p} ⊗ M`. -/
def embed (M : Mod A) : M ⟶ hull M where
  toLinearMap :=
    { toFun := fun m => (del k p ^ (p - 1)) ⊗ₜ[k] m
      map_add' := fun m n => TensorProduct.tmul_add _ m n
      map_smul' := fun _ _ => rfl }
  map_mem i m hm := by
    have h := Submodule.tmul_mem_tensorGrading (del_pow_mem (k := k) (p := p) δ (p - 1)) hm
    rw [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one, add_comm] at h
    change _ ∈ Submodule.tensorGrading (piece k p δ) M.grading (i - -(((p : ℤ) - 1) * δ))
    rwa [sub_neg_eq_add]
  map_d m := by
    change (del k p ^ (p - 1)) ⊗ₜ[k] M.d m =
      (del k p * del k p ^ (p - 1)) ⊗ₜ[k] m + (del k p ^ (p - 1)) ⊗ₜ[k] M.d m
    rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le, del_pow_self, zero_tmul,
      zero_add]

/-- The commutator with the differentials as an endomorphism of the space of linear maps. -/
def adEnd (M N : Mod A) : Module.End k (M.carrier →ₗ[k] N.carrier) where
  toFun := Mod.commD
  map_add' f g := LinearMap.ext fun m => by simp [Mod.commD]; abel
  map_smul' c f := LinearMap.ext fun m => by simp [Mod.commD, smul_sub]

/-- The commutator with the differentials is `p`-nilpotent. -/
theorem adEnd_pow (M N : Mod A) : adEnd M N ^ p = 0 := by
  let X : Module.End k (M.carrier →ₗ[k] N.carrier) :=
    LinearMap.llcomp k M.carrier N.carrier N.carrier N.d
  let Y : Module.End k (M.carrier →ₗ[k] N.carrier) := LinearMap.lcomp k N.carrier M.d
  have hX : ∀ j f, (X ^ j) f = (N.d ^ j).comp f := fun j f => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl
  have hY : ∀ j f, (Y ^ j) f = f.comp (M.d ^ j) := fun j f => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ, Module.End.mul_apply, ih]; rfl
  have hcomm : Commute X (-Y) := (show Commute X Y from rfl).neg_right
  have had : adEnd M N = X + -Y :=
    LinearMap.ext fun f => LinearMap.ext fun m => sub_eq_add_neg _ _
  obtain ⟨r, hr⟩ := hcomm.exists_add_pow_prime_eq (Fact.out : p.Prime)
  have hp : (p : Module.End k (M.carrier →ₗ[k] N.carrier)) = 0 := by
    rw [← map_natCast (algebraMap k (Module.End k (M.carrier →ₗ[k] N.carrier))), CharP.cast_eq_zero,
      map_zero]
  have hYp : Y ^ p = 0 := LinearMap.ext fun f => by rw [hY, M.pow_eq_zero, LinearMap.comp_zero]; rfl
  rw [had, hr, hp, zero_mul, zero_mul, zero_mul, add_zero,
    show X ^ p = 0 from LinearMap.ext fun f => by rw [hX, N.pow_eq_zero]; rfl, zero_add]
  exact (neg_pow Y p).trans (by rw [hYp, mul_zero])

/-- The action of `H` on the linear maps from `M` to `N`: the differential acts as the
commutator. -/
def homAction (M N : Mod A) : H k p →ₐ[k] Module.End k (M.carrier →ₗ[k] N.carrier) :=
  lift (adEnd M N) (adEnd_pow M N)

/-- The powers of the differential act as the iterated commutators. -/
theorem homAction_pow (i : ℕ) (h : M.carrier →ₗ[k] N.carrier) :
    homAction M N (del k p ^ i) h = Mod.commD^[i] h := by
  rw [map_pow, homAction, lift_del, Module.End.pow_apply]
  rfl

/-- The morphism out of `H{2-2p} ⊗ M` with a given value `h m` at `1 ⊗ m`. -/
def desc (h : M.carrier →ₗ[A.carrier] N.carrier)
    (hh : ∀ i, ∀ m ∈ M.grading i, h m ∈ N.grading (i - ((p : ℤ) - 1) * δ)) : hull M ⟶ N :=
  let g : H k p ⊗[k] M.carrier →ₗ[k] N.carrier :=
    TensorProduct.lift ((homAction M N).toLinearMap.flip (h.restrictScalars k))
  have hg : ∀ (i : ℕ) m, g ((del k p ^ i) ⊗ₜ m) = Mod.commA^[i] h m := fun i m => by
    rw [← LinearMap.restrictScalars_apply k (Mod.commA^[i] h), Mod.restrictScalars_commA_iterate,
      ← homAction_pow]
    rfl
  { toLinearMap :=
      { toFun := g
        map_add' := g.map_add
        map_smul' := fun a (t : H k p ⊗[k] M.carrier) => by
          change g (tensorAction (H k p) M a t) = a • g t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, smul_add]
          | tmul x m =>
            rw [tensorAction_tmul]
            induction x using induction_on with
            | hpow i => rw [hg, hg, map_smul]
            | hadd x y hx hy => rw [add_tmul, add_tmul, map_add, map_add, hx, hy, smul_add]
            | hsmul c x hx => rw [← smul_tmul', ← smul_tmul', map_smul, map_smul, hx, smul_comm] }
    map_mem := fun i (t : H k p ⊗[k] M.carrier) ht => by
      change t ∈ Submodule.tensorGrading (piece k p δ) M.grading (i - -(((p : ℤ) - 1) * δ)) at ht
      change g t ∈ N.grading i
      refine Submodule.tensorGrading_induction (p := fun t => g t ∈ N.grading i) (by simp)
        (fun a b hab x hx m hm => ?_) (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
        (fun c t ht => by rw [map_smul]; exact Submodule.smul_mem _ c ht) ht
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl, rfl⟩ := hx
        rw [hg]
        have := Mod.commA_iterate_mem (c := -(((p : ℤ) - 1) * δ))
          (fun i m hm => by simpa [sub_eq_add_neg] using hh i m hm) j b m hm
        rwa [show b + -(((p : ℤ) - 1) * δ) + j * δ = i by linarith] at this
      | zero => rw [zero_tmul, map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [add_tmul, map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [← smul_tmul', map_smul]; exact Submodule.smul_mem _ c hx
    map_d := fun (t : H k p ⊗[k] M.carrier) => by
      change g (TensorProduct.map (LinearMap.mulLeft k (del k p)) LinearMap.id t +
        TensorProduct.map LinearMap.id M.d t) = N.d (g t)
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht =>
        simp only [map_add] at hs ht ⊢
        rw [add_add_add_comm, hs, ht]
      | tmul x m =>
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
        change g ((del k p * x) ⊗ₜ m + x ⊗ₜ M.d m) = _
        rw [map_add]
        induction x using induction_on with
        | hpow i =>
          rw [← pow_succ', hg, hg, hg, Function.iterate_succ_apply']
          exact sub_add_cancel _ _
        | hadd x y hx hy =>
          rw [mul_add, add_tmul, add_tmul, add_tmul, map_add, map_add, map_add, map_add, ← hx, ← hy]
          abel
        | hsmul c x hx =>
          rw [mul_smul_comm, ← smul_tmul', ← smul_tmul', ← smul_tmul', map_smul, map_smul, map_smul,
            map_smul, ← hx, smul_add] }

omit [Fact p.Prime] [CharP k p] in
/-- The values of a map out of `H ⊗ M` that commutes with the differentials are the iterated
commutators of its value at `1 ⊗ m`. -/
theorem apply_pow_tmul {g : H k p ⊗[k] M.carrier →ₗ[k] N.carrier}
    (hg : ∀ x m, g ((del k p * x) ⊗ₜ m + x ⊗ₜ M.d m) = N.d (g (x ⊗ₜ m)))
    {h : M.carrier →ₗ[k] N.carrier} (hh : ∀ m, h m = g (1 ⊗ₜ m)) (i : ℕ) (m : M.carrier) :
    g ((del k p ^ i) ⊗ₜ m) = Mod.commD^[i] h m := by
  induction i generalizing m with
  | zero => rw [pow_zero]; exact (hh m).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change _ = N.d (Mod.commD^[i] h m) - Mod.commD^[i] h (M.d m)
    rw [← ih, ← ih, ← hg, map_add, ← pow_succ', add_sub_cancel_right]

/-- **A morphism of p-DG modules is null-homotopic exactly when it factors through the embedding
`m ↦ ∂^(p-1) ⊗ m` of `M` into the free module `H{2-2p} ⊗ M`.** -/
theorem isNullHomotopic_iff_exists_embed_comp (f : M ⟶ N) :
    IsNullHomotopic A.carrier ⇑f.toLinearMap ↔
      ∃ g : hull M ⟶ N, embed M ≫ g = f := by
  constructor
  · rintro ⟨h, hh, hf⟩
    refine ⟨desc h hh, Mod.hom_ext fun m => ?_⟩
    rw [hf m]
    change TensorProduct.lift _ ((del k p ^ (p - 1)) ⊗ₜ[k] m) = Mod.homotopySum h m
    rw [Mod.homotopySum_eq_commA, ← LinearMap.restrictScalars_apply k (Mod.commA^[p - 1] h),
      Mod.restrictScalars_commA_iterate, ← homAction_pow]
    rfl
  · rintro ⟨g, rfl⟩
    let e : M.carrier →ₗ[A.carrier] (hull M).carrier :=
      { toFun := fun m => (1 : H k p) ⊗ₜ[k] m
        map_add' := fun m n => TensorProduct.tmul_add _ m n
        map_smul' := fun _ _ => rfl }
    let h : M.carrier →ₗ[A.carrier] N.carrier := g.toLinearMap.comp e
    refine ⟨h, fun i m hm => g.map_mem _ _ ?_, fun m => ?_⟩
    · have := Submodule.tmul_mem_tensorGrading (del_pow_mem (k := k) (p := p) δ 0) hm
      change _ ∈ Submodule.tensorGrading (piece k p δ) M.grading
        (i - ((p : ℤ) - 1) * δ - -(((p : ℤ) - 1) * δ))
      rwa [pow_zero, Nat.cast_zero, zero_mul, zero_add, ← sub_add_cancel i (((p : ℤ) - 1) * δ),
        ← sub_neg_eq_add] at this
    · refine (apply_pow_tmul (g := Mod.Hom.base g) (fun x m => g.map_d (x ⊗ₜ[k] m))
        (h := h.restrictScalars k) (fun _ => rfl) (p - 1) m).trans ?_
      rw [← Mod.homotopySum_eq_commD]
      rfl

end Checks.PComplexHopf
