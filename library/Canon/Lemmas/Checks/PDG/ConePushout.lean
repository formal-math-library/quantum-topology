import Canon.Algebra.PDG.Triangle
import Canon.Lemmas.Checks.PDG.NullHomotopic
import Canon.Lemmas.PDG.Box.Cone
import Canon.Lemmas.PDG.Derived.ConeRetract
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The cone of a morphism of p-DG modules is a push-out

Khovanov and Qi define the cone of `u : M → N` as the push-out of `u` along the embedding
`m ↦ ∂^(p-1) ⊗ m` of `M` into `H{2-2p} ⊗ M`.  Here this is proved of `PDG.Mod.cone`, in the
category of p-DG modules: the cone of an identity is `H{2-2p} ⊗ M`, and every cone is the push-out
of that one.
-/

noncomputable section

open CategoryTheory Limits TensorProduct PDG PDG.Mod Checks.PComplexHopf

namespace Checks.PDGCone

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {M N Z : Mod A}

/-- The map out of a cone given on the target and on the cone of the identity. -/
def desc (u : M ⟶ N) (f : N ⟶ Z) (g : cone (𝟙 M) ⟶ Z) (h : u ≫ f = coneIncl (𝟙 M) ≫ g) :
    cone u ⟶ Z where
  toLinearMap := f.toLinearMap.comp (LinearMap.fst A.carrier N.carrier (Fin (p - 1) → M.carrier)) +
    g.toLinearMap.comp ((LinearMap.inr A.carrier M.carrier (Fin (p - 1) → M.carrier)).comp
      (LinearMap.snd A.carrier N.carrier (Fin (p - 1) → M.carrier)))
  map_mem e x hx := by
    obtain ⟨h₁, h₂⟩ := Submodule.mem_prod.1 hx
    exact add_mem (f.map_mem e _ h₁) (g.map_mem e _ (Submodule.mem_prod.2 ⟨zero_mem _, h₂⟩))
  map_d x := by
    let y : (cone (𝟙 M)).carrier := ((0 : M.carrier), x.2)
    let s : M.carrier := ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then x.2 i else 0
    let z : (cone (𝟙 M)).carrier := ((0 : M.carrier), ((cone u).d x).2)
    have hy : (cone (𝟙 M)).d y = (coneIncl (𝟙 M)).toLinearMap s + z := by
      refine Prod.ext ?_ (zero_add ((cone u).d x).2).symm
      refine (cone_d_fst (𝟙 M) y).trans ?_
      rw [map_zero, zero_add]
      exact (add_zero s).symm
    have hs : g.toLinearMap ((coneIncl (𝟙 M)).toLinearMap s) = f.toLinearMap (u.toLinearMap s) :=
      (congrArg (fun q : M ⟶ Z => q.toLinearMap s) h).symm
    have hd : ((cone u).d x).1 = N.d x.1 + u.toLinearMap s := by
      rw [cone_d_fst, map_sum]
      simp only [apply_ite u.toLinearMap, map_zero]
    change f.toLinearMap ((cone u).d x).1 + g.toLinearMap z =
      Z.d (f.toLinearMap x.1 + g.toLinearMap y)
    rw [map_add, ← f.map_d, ← g.map_d, hy, map_add, hs, hd, map_add, add_assoc]

/-- The cone of `u` is the push-out of `u` along the embedding of `M` into the cone of its
identity. -/
theorem isPushout_coneMap (u : M ⟶ N) :
    IsPushout u (coneIncl (𝟙 M)) (coneIncl u)
      (coneMap (𝟙 M) u (Category.id_comp u)) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => desc u s.inl s.inr s.condition)
    (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · exact hom_ext fun m => Prod.ext rfl (funext fun _ => rfl)
  · refine hom_ext fun n => ?_
    change s.inl.toLinearMap n + s.inr.toLinearMap 0 = s.inl.toLinearMap n
    rw [map_zero, add_zero]
  · refine hom_ext fun x => ?_
    change s.inl.toLinearMap (u.toLinearMap x.1) + s.inr.toLinearMap ((0 : M.carrier), x.2) =
      s.inr.toLinearMap x
    refine (congrArg (· + _)
      (congrArg (fun q : M ⟶ s.pt => q.toLinearMap x.1) s.condition)).trans ?_
    exact (map_add s.inr.toLinearMap _ _).symm.trans
      (congrArg s.inr.toLinearMap (Prod.ext (add_zero x.1) (zero_add x.2)))
  · refine hom_ext fun x => ?_
    change m.toLinearMap x = s.inl.toLinearMap x.1 + s.inr.toLinearMap ((0 : M.carrier), x.2)
    rw [← h₁, ← h₂]
    refine (congrArg m.toLinearMap (Prod.ext ?_ ?_)).trans (map_add m.toLinearMap _ _)
    · exact ((congrArg (x.1 + ·) (map_zero u.toLinearMap)).trans (add_zero x.1)).symm
    · exact (zero_add x.2).symm

/-- The components of the cone of an identity as tensors: component `i` goes to `∂ⁱ ⊗ M` and the
target to `∂^(p-1) ⊗ M`. -/
def toTensor (M : Mod A) :
    M.carrier × (Fin (p - 1) → M.carrier) →ₗ[k] H k p ⊗[k] M.carrier :=
  (TensorProduct.mk k (H k p) M.carrier (del k p ^ (p - 1))).comp (LinearMap.fst k _ _) +
    ∑ i : Fin (p - 1), (TensorProduct.mk k (H k p) M.carrier (del k p ^ (i : ℕ))).comp
      ((LinearMap.proj i).comp (LinearMap.snd k _ _))

omit [Fact p.Prime] [CharP k p] in
/-- The values of `toTensor`. -/
theorem toTensor_apply (x : M.carrier × (Fin (p - 1) → M.carrier)) :
    toTensor M x =
      (del k p ^ (p - 1)) ⊗ₜ[k] x.1 + ∑ i : Fin (p - 1), (del k p ^ (i : ℕ)) ⊗ₜ[k] x.2 i := by
  simp [toTensor]

/-- Every tensor has unique components. -/
theorem bijective_toTensor (M : Mod A) : Function.Bijective (toTensor (p := p) M) := by
  have := CharP.nontrivial_of_char_ne_one (R := k) (Fact.out : p.Prime).ne_one
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).one_le; omega⟩
  let P := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := k) (q + 1))
  let b : Module.Basis (Fin (q + 1)) k (H k (q + 1)) :=
    P.basis.reindex (finCongr (Polynomial.natDegree_X_pow (q + 1)))
  have hb (i : Fin (q + 1)) : b i = del k (q + 1) ^ (i : ℕ) :=
    (Module.Basis.reindex_apply _ _ _).trans (P.basis_eq_pow _)
  let e := (Fin.snocEquiv fun _ : Fin (q + 1) => M.carrier).trans
    (Finsupp.equivFunOnFinite.symm.trans (equivFinsuppOfBasisLeft b).symm.toEquiv)
  have h : ⇑(toTensor M) = e := funext fun x => by
    refine (toTensor_apply x).trans (Eq.symm ((equivFinsuppOfBasisLeft_symm_apply b _).trans ?_))
    rw [Finsupp.sum_fintype _ _ fun i => tmul_zero _ _, Fin.sum_univ_castSucc]
    refine (add_comm _ _).trans ?_
    simp [hb]
  exact h ▸ e.bijective

/-- The cone of an identity as the module `H{2-2p} ⊗ M`. -/
def coneToHull (M : Mod A) : cone (𝟙 M) ⟶ hull M where
  toLinearMap :=
    { toFun := toTensor M
      map_add' := (toTensor M).map_add
      map_smul' := fun a x => by
        refine (toTensor_apply _).trans (Eq.symm ?_)
        refine (congrArg (tensorAction (H k p) M a) (toTensor_apply x)).trans ?_
        rw [map_add, map_sum]
        rfl }
  map_mem e x hx := by
    obtain ⟨h₁, h₂⟩ := Submodule.mem_prod.1 hx
    refine (toTensor_apply x).symm ▸ add_mem ((embed M).map_mem e _ h₁)
      (Submodule.sum_mem _ fun i _ => ?_)
    have h := Submodule.tmul_mem_tensorGrading (del_pow_mem (k := k) (p := p) δ i)
      (Submodule.mem_pi.1 h₂ i (Set.mem_univ i))
    rwa [show (i : ℤ) * δ + (e + ((p : ℤ) - 1 - i) * δ) = e - -(((p : ℤ) - 1) * δ) by ring] at h
  map_d x := by
    let D : Module.End k (H k p ⊗[k] M.carrier) :=
      TensorProduct.map (LinearMap.mulLeft k (del k p)) LinearMap.id +
        TensorProduct.map LinearMap.id M.d
    have hD (i : ℕ) (m : M.carrier) : D ((del k p ^ i) ⊗ₜ m) =
        (del k p ^ (i + 1)) ⊗ₜ m + (del k p ^ i) ⊗ₜ M.d m := by
      rw [pow_succ']
      rfl
    refine (toTensor_apply _).trans (Eq.symm ((congrArg D (toTensor_apply x)).trans ?_))
    rw [map_add, map_sum, hD,
      Nat.sub_add_cancel (Fact.out : p.Prime).one_le, del_pow_self, zero_tmul, zero_add]
    simp only [hD, Finset.sum_add_distrib, cone_d_fst, cone_d_snd, tmul_add, tmul_sum]
    rw [sum_shift (fun i m => (del k p ^ i) ⊗ₜ[k] m) (fun i => tmul_zero _ _) x.2]
    simp only [tmul_ite, id_toLinearMap, LinearMap.id_apply]
    abel

/-- **The cone of `u : M → N` is the push-out of `u` along the embedding `m ↦ ∂^(p-1) ⊗ m` of `M`
into `H{2-2p} ⊗ M`**, for a map whose values are `∂ⁱ ⊗ m ↦ ∂ⁱ ⊗ m`, `i < p - 1`, and
`∂^(p-1) ⊗ m ↦ u m`. -/
theorem exists_isPushout_cone (u : M ⟶ N) :
    ∃ w : hull M ⟶ cone u, IsPushout u (embed M) (coneIncl u) w ∧
      (∀ (i : Fin (p - 1)) m, w.toLinearMap ((del k p ^ (i : ℕ)) ⊗ₜ[k] m) = (0, Pi.single i m)) ∧
        ∀ m, w.toLinearMap ((del k p ^ (p - 1)) ⊗ₜ[k] m) = (u.toLinearMap m, 0) := by
  have : IsIso (coneToHull M) := isIso_of_bijective _ (bijective_toTensor M)
  let w := inv (coneToHull M) ≫ coneMap (𝟙 M) u (Category.id_comp u)
  have hw (x : (cone (𝟙 M)).carrier) :
      w.toLinearMap ((coneToHull M).toLinearMap x) = (u.toLinearMap x.1, x.2) :=
    congrArg (fun q : cone (𝟙 M) ⟶ cone u => q.toLinearMap x)
      (IsIso.hom_inv_id_assoc (coneToHull M) (coneMap (𝟙 M) u (Category.id_comp u)))
  refine ⟨w, ?_, fun i m => ?_, fun m => ?_⟩
  · refine (isPushout_coneMap u).of_iso (Iso.refl M) (Iso.refl N) (asIso (coneToHull M))
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · refine hom_ext fun m => (toTensor_apply (M := M) (m, 0)).trans ?_
      simp
      rfl
    · simp
    · simp [w]
  · refine (congrArg w.toLinearMap (Eq.symm
      ((toTensor_apply (M := M) (0, Pi.single i m)).trans ?_))).trans
        ((hw (0, Pi.single i m)).trans (Prod.ext (map_zero u.toLinearMap) rfl))
    simp [Pi.single_apply, tmul_ite]
    rfl
  · refine (congrArg w.toLinearMap (Eq.symm ((toTensor_apply (M := M) (m, 0)).trans ?_))).trans
      (hw (m, 0))
    simp
    rfl

end Checks.PDGCone
