/-
Induction of p-DG modules commutes with cones.
-/
import Canon.Lemmas.PDG.Box.Cone
import Canon.Lemmas.PDG.Derived.ConeRetract
import Canon.Lemmas.PDG.InductionAdjunction

/-!
# Induction and cones

For a morphism `φ : B → A` of p-DG algebras the functor `A ⊗_B -` takes the cone of a morphism to
the cone of its image (`Checks.PDGResolution.nonempty_induce_cone_iso`).
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Checks.PDGResolution

open PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  (φ : AlgHom B A)

/-- The cone of a restriction as the restriction of the cone. -/
def coneRestrict {M N : Mod A} (v : M ⟶ N) :
    Mod.cone ((restrictMod φ).map v) ⟶ (Mod.cone v).restrict φ where
  toLinearMap :=
    { toFun := fun x => ⟨(x.1.1, fun i => (x.2 i).1),
        Prod.ext x.1.2 (funext fun i => (x.2 i).2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_mem _ _ hx := hx
  map_d x := by
    refine Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
    · refine (congrArg Subtype.val (Mod.cone_d_fst ((restrictMod φ).map v) x)).trans
        (Eq.trans ?_ (Mod.cone_d_fst v _).symm)
      refine congrArg (N.d x.1.1 + ·) ((AddSubmonoidClass.coe_finsetSum _ _).trans
        (Finset.sum_congr rfl fun i _ => ?_))
      split_ifs <;> rfl
    · refine (congrArg Subtype.val (Mod.cone_d_snd ((restrictMod φ).map v) x i)).trans
        (Eq.trans ?_ (Mod.cone_d_snd v _ i).symm)
      refine congrArg (M.d (x.2 i).1 + ·) ?_
      split_ifs <;> rfl

/-- The morphism `n ↦ 1 ⊗ n`. -/
def induceUnit (N : Mod B) : N ⟶ (N.induce φ).restrict φ :=
  AlgHom.indCurry φ (𝟙 _)

/-- The components of a vector of `A ⊗_B cone u`. -/
def induceCone {M N : Mod B} (u : M ⟶ N) :
    (Mod.cone u).induce φ ⟶ Mod.cone (Mod.induceHom φ u) :=
  AlgHom.indUncurry φ (Mod.coneMap (induceUnit φ M) (induceUnit φ N)
    (Mod.hom_ext fun _ => rfl) ≫ coneRestrict φ (Mod.induceHom φ u))

/-- The components of `a ⊗ x`. -/
theorem induceCone_tmul {M N : Mod B} (u : M ⟶ N) (a : A.carrier) (x : (Mod.cone u).carrier) :
    (induceCone φ u).toLinearMap (AlgHom.indTmul φ (Mod.cone u) a x) =
      (AlgHom.indTmul φ N a x.1, fun i => AlgHom.indTmul φ M a (x.2 i)) := by
  have h : ∀ (K : Mod B) n, a • AlgHom.indTmul φ K 1 n = AlgHom.indTmul φ K a n := fun K n => by
    rw [AlgHom.smul_indTmul, mul_one]
  exact Prod.ext (h N x.1) (funext fun i => h M (x.2 i))

/-- Linear maps out of `A ⊗_B N` that agree on the vectors `a ⊗ n` agree. -/
theorem induce_ext {N : Mod B} {W : Type*} [AddCommGroup W] [Module A.carrier W]
    {f g : (N.induce φ).carrier →ₗ[A.carrier] W}
    (h : ∀ a n, f (AlgHom.indTmul φ N a n) = g (AlgHom.indTmul φ N a n)) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨t, rfl⟩ := (N.inductionRel φ).mkQ_surjective x
  induction t using TensorProduct.induction_on with
  | zero => exact (map_zero f).trans (map_zero g).symm
  | tmul a n => exact h a n
  | add s t hs ht =>
    rw [map_add]
    exact (map_add f _ _).trans ((congrArg₂ (· + ·) hs ht).trans (map_add g _ _).symm)

/-- An additive map on `V × (Fin q → W)` is the sum of its values on the components. -/
theorem map_components {q : ℕ} {V W X F : Type*} [AddCommMonoid V] [AddCommMonoid W]
    [AddCommMonoid X] [FunLike F (V × (Fin q → W)) X] [AddMonoidHomClass F (V × (Fin q → W)) X]
    (f : F) (x : V × (Fin q → W)) : f (x.1, 0) + ∑ i, f (0, Pi.single i (x.2 i)) = f x := by
  rw [← map_sum, ← map_add]
  refine congrArg f (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Finset.univ_sum_single]

/-- A vector of `A ⊗_B cone u` is given by its components. -/
theorem bijective_induceCone {M N : Mod B} (u : M ⟶ N) :
    Function.Bijective (induceCone φ u).toLinearMap := by
  let t (K : Mod B) (a : A.carrier) : K.carrier →ₗ[k] (K.induce φ).carrier :=
    (K.inductionMk φ).comp (TensorProduct.mk k A.carrier K.carrier a)
  let b : (N.induce φ).carrier →ₗ[A.carrier] ((Mod.cone u).induce φ).carrier :=
    Mod.induceMap φ (N := N) (N' := Mod.cone u)
      (LinearMap.inl B.carrier N.carrier (Fin (p - 1) → M.carrier))
  let c (i : Fin (p - 1)) : (M.induce φ).carrier →ₗ[A.carrier] ((Mod.cone u).induce φ).carrier :=
    Mod.induceMap φ (N := M) (N' := Mod.cone u)
      ((LinearMap.inr B.carrier N.carrier (Fin (p - 1) → M.carrier)).comp
        (LinearMap.single B.carrier (fun _ => M.carrier) i))
  have hb : (induceCone φ u).toLinearMap.comp b =
      LinearMap.inl A.carrier (N.induce φ).carrier (Fin (p - 1) → (M.induce φ).carrier) :=
    induce_ext φ fun a n => (induceCone_tmul φ u a (n, 0)).trans
      (Prod.ext rfl (funext fun i => map_zero (t M a)))
  have hc : ∀ i, (induceCone φ u).toLinearMap.comp (c i) =
      (LinearMap.inr A.carrier (N.induce φ).carrier (Fin (p - 1) → (M.induce φ).carrier)).comp
        (LinearMap.single A.carrier (fun _ => (M.induce φ).carrier) i) := fun i =>
    induce_ext φ fun a m => (induceCone_tmul φ u a (0, Pi.single i m)).trans
      (Prod.ext (map_zero (t N a)) (funext fun j =>
        Pi.apply_single (fun _ => t M a) (fun _ => map_zero (t M a)) i m j))
  let e : (Mod.cone (Mod.induceHom φ u)).carrier →ₗ[A.carrier] ((Mod.cone u).induce φ).carrier :=
    b.coprod (∑ i, (c i).comp (LinearMap.proj i))
  have he : ∀ y, e y = b y.1 + ∑ i, c i (y.2 i) := fun y =>
    congrArg (b y.1 + ·) (LinearMap.sum_apply _ _ _)
  refine Function.bijective_iff_has_inverse.2 ⟨e, LinearMap.congr_fun (f := e.comp
    (induceCone φ u).toLinearMap) (g := LinearMap.id) (induce_ext φ fun a x => ?_), fun y => ?_⟩
  · refine (congrArg e (induceCone_tmul φ u a x)).trans ((he _).trans ?_)
    exact map_components (t (Mod.cone u) a) x
  · rw [he, map_add, map_sum]
    refine Eq.trans ?_ (map_components (LinearMap.id (R := k)) y)
    exact congrArg₂ (· + ·) (LinearMap.congr_fun hb y.1)
      (Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (hc i) (y.2 i))

/-- **Induction takes the cone of a morphism to the cone of its image.** -/
theorem nonempty_induce_cone_iso {M N : Mod B} (u : M ⟶ N) :
    Nonempty ((Mod.cone u).induce φ ≅ Mod.cone (Mod.induceHom φ u)) :=
  have := Mod.isIso_of_bijective _ (bijective_induceCone φ u)
  ⟨asIso (induceCone φ u)⟩

end Checks.PDGResolution
