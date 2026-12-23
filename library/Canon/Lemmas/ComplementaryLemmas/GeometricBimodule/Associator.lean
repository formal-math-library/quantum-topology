import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Part
import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Tensor

/-!
# The tensor product of bimodules is associative
-/

open CategoryTheory Khovanov

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {k l m n : ℕ} (M : ArcBimodule k l) (N : ArcBimodule l m) (P : ArcBimodule m n)

/-- The map `(v ⊗ w) ⊗ p ↦ v ⊗ (w ⊗ p)`, as a bilinear map. -/
def assocMap : (tensor M N).carrier →ₗ[ℤ] P.carrier →ₗ[ℤ] (tensor M (tensor N P)).carrier :=
  balancedLift (LinearMap.mk₂ ℤ (fun v w => (tmul M (tensor N P) v).comp (tmul N P w))
    (fun v v' w => LinearMap.ext fun p => by simp) (fun c v w => LinearMap.ext fun p => by simp)
    (fun v w w' => LinearMap.ext fun p => by simp) fun c v w => LinearMap.ext fun p => by simp)
    fun v x w => LinearMap.ext fun p => tmul_act (N := tensor N P) v x (tmul N P w p)

/-- Its values on elementary tensors. -/
theorem assocMap_tmul (v : M.carrier) (w : N.carrier) (p : P.carrier) :
    assocMap M N P (tmul M N v w) p = tmul M (tensor N P) v (tmul N P w p) :=
  rfl

/-- The map `(v ⊗ w) ⊗ p ↦ v ⊗ (w ⊗ p)` of bimodules. -/
def assocHom : tensor (tensor M N) P ⟶ tensor M (tensor N P) :=
  tensorLift (assocMap M N P)
    (fun t x p => tensor_congr
      (f := ((assocMap M N P).flip p).comp ((tensor M N).actRight.flip x))
      (g := (assocMap M N P).flip (P.actLeft x p))
      (fun v w => congrArg (tmul M (tensor N P) v) (tmul_act w x p)) t)
    (fun x t p => tensor_congr
      (f := ((assocMap M N P).flip p).comp ((tensor M N).actLeft x))
      (g := ((tensor M (tensor N P)).actLeft x).comp ((assocMap M N P).flip p)) (fun _ _ => rfl) t)
    (fun t p y => tensor_congr
      (f := (assocMap M N P).flip (P.actRight p y))
      (g := ((tensor M (tensor N P)).actRight.flip y).comp ((assocMap M N P).flip p))
      (fun _ _ => rfl) t)
    fun a b t ht p hp => by
      refine (Submodule.span_le (p := ((tensor M (tensor N P)).grading (a + b)).comap
        ((assocMap M N P).flip p))).2 ?_ ht
      rintro _ ⟨i, j, v, hv, w, hw, rfl, rfl⟩
      rw [add_assoc]
      exact tmul_mem (N := tensor N P) hv (tmul_mem hw hp)

/-- The map `w ⊗ p ↦ (v ⊗ w) ⊗ p`. -/
def assocInvAt (v : M.carrier) : (tensor N P).carrier →ₗ[ℤ] (tensor (tensor M N) P).carrier :=
  balancedLift ((tmul (tensor M N) P).comp (tmul M N v)) fun w =>
    tmul_act (M := tensor M N) (tmul M N v w)

/-- The map `v ⊗ (w ⊗ p) ↦ (v ⊗ w) ⊗ p`. -/
def assocInv : (tensor M (tensor N P)).carrier →ₗ[ℤ] (tensor (tensor M N) P).carrier :=
  balancedLift (AddMonoidHom.mk' (assocInvAt M N P) fun v v' => tensor_ext fun w p =>
      LinearMap.congr_fun ((congrArg (tmul (tensor M N) P)
        (LinearMap.congr_fun (map_add (tmul M N) v v') w)).trans
          (map_add (tmul (tensor M N) P) _ _)) p).toIntLinearMap
    fun v x => tensor_congr (f := assocInvAt M N P (M.actRight v x))
      (g := (assocInvAt M N P v).comp ((tensor N P).actLeft x))
      fun w p => congrArg (fun t => tmul (tensor M N) P t p) (tmul_act v x w)

/-- **The tensor product of bimodules is associative.** -/
def assocIso : tensor (tensor M N) P ≅ tensor M (tensor N P) :=
  have h1 : (assocInv M N P).comp (assocHom M N P).1 = LinearMap.id := tensor_ext fun t p =>
    tensor_congr (f := (assocInv M N P).comp ((assocMap M N P).flip p))
      (g := (tmul (tensor M N) P).flip p) (fun _ _ => rfl) t
  have h2 : (assocHom M N P).1.comp (assocInv M N P) = LinearMap.id := tensor_ext fun v =>
    tensor_congr (f := (assocHom M N P).1.comp (assocInvAt M N P v))
      (g := tmul M (tensor N P) v) fun _ _ => rfl
  isoOfEquiv (LinearEquiv.ofLinearMap (assocHom M N P).1 (assocInv M N P) h2 h1)
    (assocHom M N P).2.1 (assocHom M N P).2.2.1 fun j v => ⟨mem_grading_of_map_mem (assocHom M N P)
      (Function.LeftInverse.injective (LinearMap.congr_fun h1)), (assocHom M N P).2.2.2 j v⟩

variable {M N P}

/-- Maps out of a triple tensor product that agree on elementary tensors are equal. -/
theorem tensor_hom_ext₃ {Q : ArcBimodule k n} {f g : tensor (tensor M N) P ⟶ Q}
    (h : ∀ v w p, f.1 (tmul (tensor M N) P (tmul M N v w) p) =
      g.1 (tmul (tensor M N) P (tmul M N v w) p)) : f = g :=
  tensor_hom_ext fun t p => tensor_congr (f := f.1.comp ((tmul (tensor M N) P).flip p))
    (g := g.1.comp ((tmul (tensor M N) P).flip p)) (fun v w => h v w p) t

/-- Maps out of a triple tensor product that agree on elementary tensors are equal. -/
theorem tensor_hom_ext₃' {Q : ArcBimodule k n} {f g : tensor M (tensor N P) ⟶ Q}
    (h : ∀ v w p, f.1 (tmul M (tensor N P) v (tmul N P w p)) =
      g.1 (tmul M (tensor N P) v (tmul N P w p))) : f = g :=
  tensor_hom_ext fun v => tensor_congr (f := f.1.comp (tmul M (tensor N P) v))
    (g := g.1.comp (tmul M (tensor N P) v)) fun w p => h v w p

/-- Maps out of a fourfold tensor product that agree on elementary tensors are equal. -/
theorem tensor_hom_ext₄' {h : ℕ} {L : ArcBimodule h k} {Q : ArcBimodule h n}
    {f g : tensor L (tensor M (tensor N P)) ⟶ Q}
    (H : ∀ u v w p, f.1 (tmul L _ u (tmul M _ v (tmul N P w p))) =
      g.1 (tmul L _ u (tmul M _ v (tmul N P w p)))) : f = g :=
  tensor_hom_ext₃' fun u v => tensor_congr
    (f := f.1.comp ((tmul L (tensor M (tensor N P)) u).comp (tmul M (tensor N P) v)))
    (g := g.1.comp ((tmul L (tensor M (tensor N P)) u).comp (tmul M (tensor N P) v))) fun w p =>
      H u v w p

end ComplementaryLemmas.GeometricBimodule
