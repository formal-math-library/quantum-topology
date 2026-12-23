import Canon.Lemmas.ComplementaryLemmas.SmoothCoalgebra.UniversalPoint

/-!
# The cospectrum determines the coalgebra

If a coalgebra is the union of an increasing sequence of subcoalgebras of finite rank, onto which it
projects, then the maps from its cospectrum to the cospectrum of another coalgebra come from maps of
coalgebras. So isomorphic cospectra have isomorphic coalgebras.

## Main results

* `ComplementaryLemmas.SmoothCoalgebra.Exhaustion.nonempty_coalgEquiv`
-/

universe u

open Coalgebra TensorProduct CategoryTheory

noncomputable section

namespace ComplementaryLemmas.SmoothCoalgebra

variable {R C N : Type u} [CommRing R] [AddCommGroup C] [Module R C] [AddCommGroup N] [Module R N]

theorem map_lid_rTensor {A : Type*} [AddCommGroup A] [Module R A] (l : A →ₗ[R] R) (F : C →ₗ[R] N)
    (y : A ⊗[R] C) : F (TensorProduct.lid R C (l.rTensor C y)) =
      TensorProduct.lid R N (l.rTensor N (F.lTensor A y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a c => simp
  | add y z hy hz => simp only [map_add, hy, hz]

theorem lTensor_smulRight {A : Type*} [AddCommGroup A] [Module R A] (l : C →ₗ[R] R) (x : N)
    (y : A ⊗[R] C) : (l.smulRight x).lTensor A y = TensorProduct.rid R A (l.lTensor A y) ⊗ₜ x := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | tmul a c => simp [TensorProduct.smul_tmul]
  | add y z hy hz => simp only [map_add, hy, hz, TensorProduct.add_tmul]

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]

theorem distribBaseChange_map (F : C →ₗ[R] N) (y : S ⊗[R] (C ⊗[R] C)) :
    TensorProduct.AlgebraTensorModule.distribBaseChange R S N N
      ((TensorProduct.map F F).lTensor S y) =
        TensorProduct.map (F.baseChange S) (F.baseChange S)
          (TensorProduct.AlgebraTensorModule.distribBaseChange R S C C y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul s w =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
    | tmul c d => simp

variable [Coalgebra R C]

theorem counit_baseChange (y : S ⊗[R] C) :
    counit (R := S) y = TensorProduct.rid R S ((counit (R := R) (A := C)).lTensor S y) := rfl

theorem comul_baseChange (y : S ⊗[R] C) : comul (R := S) y =
    TensorProduct.AlgebraTensorModule.distribBaseChange R S C C
      ((comul (R := R) (A := C)).lTensor S y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul s c =>
    rw [TensorProduct.comul_tmul, LinearMap.lTensor_tmul]
    generalize comul (R := R) c = w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
    | tmul c d =>
      have h (c : C) : s ⊗ₜ[R] c = s • ((1 : S) ⊗ₜ[R] c) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [CommSemiring.comul_apply,
        TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, h, h, TensorProduct.smul_tmul]

end BaseChange

variable [Coalgebra R C]

namespace UniversalPoint

variable {p : C →ₗ[R] C} (U : UniversalPoint p)

/-- The linear map on the image of `p` given by an element of the base change. -/
def toLinearMap : U.ring ⊗[R] N →ₗ[R] C →ₗ[R] N :=
  (LinearMap.compr₂ (LinearMap.rTensorHom N ∘ₗ U.eval) (TensorProduct.lid R N).toLinearMap).flip

theorem toLinearMap_apply (t : U.ring ⊗[R] N) (c : C) :
    U.toLinearMap t c = TensorProduct.lid R N ((U.eval c).rTensor N t) := rfl

theorem lTensor_toLinearMap (t : U.ring ⊗[R] N) :
    (U.toLinearMap t).lTensor U.ring U.point.val = t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.lTensor_zero, LinearMap.zero_apply]
  | tmul a x =>
    have h : U.toLinearMap (a ⊗ₜ x) = (U.eval.flip a).smulRight x := LinearMap.ext fun c => by
      rw [toLinearMap_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      rfl
    rw [h, lTensor_smulRight, U.rid_eval]
  | add t t' h h' => rw [map_add, LinearMap.lTensor_add, LinearMap.add_apply, h, h']

/-- The universal point is fixed by the projection. -/
theorem lTensor_point : p.lTensor U.ring U.point.val = U.point.val := by
  have h : U.toLinearMap U.point.val = p := LinearMap.ext fun c => U.lid_eval c
  exact (congrArg (fun F : C →ₗ[R] C => F.lTensor U.ring U.point.val) h).symm.trans
    (U.lTensor_toLinearMap _)

/-- Linear maps are equal on the image of `p` if they are equal at the universal point. -/
theorem map_eq_map {F G : C →ₗ[R] N}
    (h : F.lTensor U.ring U.point.val = G.lTensor U.ring U.point.val) (c : C) :
    F (p c) = G (p c) := by
  rw [← U.lid_eval, map_lid_rTensor, map_lid_rTensor, h]

end UniversalPoint

variable (R C) in
/-- Projections of a coalgebra onto an increasing sequence of subcoalgebras of finite rank with
union the whole coalgebra. -/
structure Exhaustion where
  /-- The projections. -/
  proj : ℕ → C →ₗ[R] C
  proj_proj {m n : ℕ} (h : n ≤ m) (c : C) : proj m (proj n c) = proj n c
  exists_proj_eq (c : C) : ∃ n, proj n c = c
  /-- The universal points of the parts of the cospectrum. -/
  point (n : ℕ) : UniversalPoint (proj n)

namespace Exhaustion

variable (E : Exhaustion R C)

theorem proj_eq {m n : ℕ} (h : n ≤ m) {c : C} (hc : E.proj n c = c) : E.proj m c = c :=
  (congrArg (E.proj m) hc.symm).trans ((E.proj_proj h c).trans hc)

theorem lTensor_proj_eq {A : Type*} [AddCommGroup A] [Module R A] {m n : ℕ} (h : n ≤ m)
    {y : A ⊗[R] C} (hy : (E.proj n).lTensor A y = y) : (E.proj m).lTensor A y = y := by
  have h' : E.proj m ∘ₗ E.proj n = E.proj n := LinearMap.ext (E.proj_proj h)
  rw [← hy, ← LinearMap.lTensor_comp_apply, h']

theorem exists_lTensor_proj_eq {A : Type*} [AddCommGroup A] [Module R A] (y : A ⊗[R] C) :
    ∃ n, (E.proj n).lTensor A y = y := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a c =>
    obtain ⟨n, hn⟩ := E.exists_proj_eq c
    exact ⟨n, by rw [LinearMap.lTensor_tmul, hn]⟩
  | add y z hy hz =>
    obtain ⟨n, hn⟩ := hy
    obtain ⟨m, hm⟩ := hz
    exact ⟨max n m, by rw [map_add, E.lTensor_proj_eq (le_max_left n m) hn,
      E.lTensor_proj_eq (le_max_right n m) hm]⟩

include E in
/-- Linear maps on the coalgebra are equal if they are equal on the points of its cospectrum. -/
theorem linearMap_ext {F G : C →ₗ[R] N} (h : ∀ (S : CommAlgCat.{u} R) (g : (cospectrum R C).obj S),
    F.lTensor S g.val = G.lTensor S g.val) : F = G :=
  LinearMap.ext fun c => by
    obtain ⟨n, hn⟩ := E.exists_proj_eq c
    rw [← hn]
    exact (E.point n).map_eq_map (h _ _) c

include E in
/-- A natural map from the points of the cospectrum to the base changes of a module comes from a
linear map. -/
theorem exists_linearMap (θ : ∀ S : CommAlgCat.{u} R, (cospectrum R C).obj S → S ⊗[R] N)
    (hθ : ∀ {S T : CommAlgCat.{u} R} (φ : S ⟶ T) (g : (cospectrum R C).obj S),
      θ T ((cospectrum R C).map φ g) = φ.hom.toLinearMap.rTensor N (θ S g)) :
    ∃ F : C →ₗ[R] N, ∀ (S : CommAlgCat.{u} R) (g : (cospectrum R C).obj S),
      F.lTensor S g.val = θ S g := by
  let F (n : ℕ) : C →ₗ[R] N := (E.point n).toLinearMap (θ _ (E.point n).point)
  have hF (n : ℕ) (S : CommAlgCat.{u} R) (g : (cospectrum R C).obj S)
      (hg : (E.proj n).lTensor S g.val = g.val) : (F n).lTensor S g.val = θ S g := by
    obtain ⟨φ, rfl⟩ := (E.point n).exists_map g hg
    have h₁ : (F n).lTensor S (φ.hom.toLinearMap.rTensor C (E.point n).point.val) =
        φ.hom.toLinearMap.rTensor N ((F n).lTensor _ (E.point n).point.val) := by
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
        LinearMap.comp_apply]
    exact h₁.trans ((congrArg _ ((E.point n).lTensor_toLinearMap _)).trans (hθ φ _).symm)
  have hle {n m : ℕ} (h : n ≤ m) {c : C} (hc : E.proj n c = c) : F m c = F n c := by
    rw [← hc]
    have h₁ := hF m _ (E.point n).point (E.lTensor_proj_eq h (E.point n).lTensor_point)
    have h₂ := hF n _ (E.point n).point (E.point n).lTensor_point
    exact (E.point n).map_eq_map (h₁.trans h₂.symm) c
  choose d hd using E.exists_proj_eq
  have hle' {n : ℕ} {c : C} (hc : E.proj n c = c) : F (d c) c = F n c :=
    (hle (le_max_left (d c) n) (hd c)).symm.trans (hle (le_max_right (d c) n) hc)
  let G : C →ₗ[R] N :=
    { toFun := fun c => F (d c) c
      map_add' := fun b c => by
        have hb := E.proj_eq (le_max_left (d b) (d c)) (hd b)
        have hc := E.proj_eq (le_max_right (d b) (d c)) (hd c)
        rw [hle' hb, hle' hc, ← map_add, hle' (by rw [map_add, hb, hc])]
      map_smul' := fun r c => by
        have h : E.proj (d c) (r • c) = r • c := by rw [map_smul, hd]
        rw [hle' h, map_smul, RingHom.id_apply] }
  refine ⟨G, fun S g => ?_⟩
  obtain ⟨n, hn⟩ := E.exists_lTensor_proj_eq g.val
  have h : G ∘ₗ E.proj n = F n ∘ₗ E.proj n :=
    LinearMap.ext fun c => hle' (E.proj_proj le_rfl c)
  rw [← hF n S g hn, ← hn, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, h]

include E in
/-- **The functions on the cospectrum are the functionals on the coalgebra.** -/
theorem existsUnique_functional (θ : cospectrum R C ⟶ forget (CommAlgCat.{u} R)) :
    ∃! f : C →ₗ[R] R, ∀ (S : CommAlgCat.{u} R) (g : (cospectrum R C).obj S),
      TensorProduct.rid R S (f.lTensor S g.val) = θ.app S g := by
  obtain ⟨f, hf⟩ := E.exists_linearMap (fun S g => θ.app S g ⊗ₜ (1 : R)) fun φ g =>
    congrArg (· ⊗ₜ (1 : R)) (NatTrans.naturality_apply θ φ g)
  refine ⟨f, fun S g => ?_, fun f' hf' => E.linearMap_ext fun S g => ?_⟩
  · rw [hf, TensorProduct.rid_tmul, one_smul]
  · refine (TensorProduct.rid R S).injective ((hf' S g).trans ?_)
    rw [hf, TensorProduct.rid_tmul, one_smul]

variable {D : Type u} [AddCommGroup D] [Module R D] [Coalgebra R D]

include E in
/-- **A map from the cospectrum of the coalgebra to another cospectrum comes from a map of
coalgebras.** -/
theorem exists_coalgHom (θ : cospectrum R C ⟶ cospectrum R D) : ∃ F : C →ₗc[R] D,
    ∀ (S : CommAlgCat.{u} R) (g : (cospectrum R C).obj S),
      F.toLinearMap.lTensor S g.val = (θ.app S g).val := by
  obtain ⟨F, hF⟩ := E.exists_linearMap (fun S g => (θ.app S g).val) fun φ g =>
    congrArg GroupLike.val (NatTrans.naturality_apply θ φ g)
  refine ⟨{ F with counit_comp := ?_, map_comp_comul := ?_ }, hF⟩
  · refine E.linearMap_ext fun S g => (TensorProduct.rid R S).injective ?_
    rw [LinearMap.lTensor_comp_apply, hF, ← counit_baseChange, ← counit_baseChange,
      (θ.app S g).2.counit_eq_one, g.2.counit_eq_one]
  · refine E.linearMap_ext fun S g =>
      (TensorProduct.AlgebraTensorModule.distribBaseChange R S D D).injective ?_
    rw [LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply, hF, distribBaseChange_map,
      ← comul_baseChange, ← comul_baseChange, (θ.app S g).2.comul_eq_tmul_self,
      g.2.comul_eq_tmul_self, TensorProduct.map_tmul]
    exact congrArg₂ _ (hF S g) (hF S g)

include E in
/-- **Coalgebras with isomorphic cospectra are isomorphic.** -/
theorem nonempty_coalgEquiv (E' : Exhaustion R D) (i : cospectrum R C ≅ cospectrum R D) :
    Nonempty (C ≃ₗc[R] D) := by
  obtain ⟨F, hF⟩ := E.exists_coalgHom i.hom
  obtain ⟨G, hG⟩ := E'.exists_coalgHom i.inv
  have h₁ : G.toLinearMap ∘ₗ F.toLinearMap = LinearMap.id := E.linearMap_ext fun S g => by
    rw [LinearMap.lTensor_comp_apply, hF, hG, LinearMap.lTensor_id, LinearMap.id_apply]
    exact congrArg GroupLike.val (i.hom_inv_id_app_apply S g)
  have h₂ : F.toLinearMap ∘ₗ G.toLinearMap = LinearMap.id := E'.linearMap_ext fun S g => by
    rw [LinearMap.lTensor_comp_apply, hG, hF, LinearMap.lTensor_id, LinearMap.id_apply]
    exact congrArg GroupLike.val (i.inv_hom_id_app_apply S g)
  exact ⟨.ofCoalgHom F G (CoalgHom.ext (LinearMap.congr_fun h₂))
    (CoalgHom.ext (LinearMap.congr_fun h₁))⟩

end Exhaustion

end ComplementaryLemmas.SmoothCoalgebra
