/-
Projections that remove units, as morphisms.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Normalisation

/-!
# The projection of a list of idempotents

For idempotents `e j` of an object, the composite of the `𝟙 - e j` is an idempotent when each
absorbs the later ones.

* `unitProjection`: the composite, acting as the normalisation.
* `unitProjection_tensor`, `unitProjection_conj`: its behaviour under tensor product and
  conjugation.
-/

universe w v u

noncomputable section

namespace ChainFactorization.AnnulusFreeness

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  {ι : Type*} {T : A}

/-- The composite of the `𝟙 - e j`, the first of the list applied last. -/
def unitProjection (e : ι → (T ⟶ T)) : List ι → (T ⟶ T)
  | [] => 𝟙 T
  | j :: l => unitProjection e l ≫ (𝟙 T - e j)

theorem unitProjection_append (e : ι → (T ⟶ T)) (l l' : List ι) :
    unitProjection e (l ++ l') = unitProjection e l' ≫ unitProjection e l := by
  induction l with
  | nil => simp [unitProjection]
  | cons j l ih => simp [unitProjection, ih]

theorem unitProjection_map {κ : Type*} (e : ι → (T ⟶ T)) (g : κ → ι) (l : List κ) :
    unitProjection e (l.map g) = unitProjection (e ∘ g) l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [unitProjection, ih]

variable (R) in
/-- The normalisation of post-composition with the idempotents is post-composition with the
projection. -/
theorem normalisation_rightComp (e : ι → (T ⟶ T)) (l : List ι) (g : T ⟶ T) :
    normalisation (fun j => (Linear.rightComp R T (e j) : Module.End R (T ⟶ T))) l g =
      g ≫ unitProjection e l := by
  induction l with
  | nil => simp [normalisation, unitProjection]
  | cons j l ih =>
    have hp : normalisation (fun j => (Linear.rightComp R T (e j) : Module.End R (T ⟶ T)))
          (j :: l) g
        = normalisation (fun j => (Linear.rightComp R T (e j) : Module.End R (T ⟶ T))) l g -
          normalisation (fun j => (Linear.rightComp R T (e j) : Module.End R (T ⟶ T))) l g ≫
            e j := by
      simp [normalisation]
    rw [hp, ih]
    simp [unitProjection, Preadditive.comp_sub, Category.assoc]

variable (R) in
include R in
/-- The projection is idempotent. -/
theorem unitProjection_comp_self {e : ι → (T ⟶ T)} {l : List ι} (he : ∀ j ∈ l, e j ≫ e j = e j)
    (hl : l.Pairwise fun j m => e j ≫ e m ≫ e j = e j ≫ e m) :
    unitProjection e l ≫ unitProjection e l = unitProjection e l := by
  let E : ι → Module.End R (T ⟶ T) := fun j => Linear.rightComp R T (e j)
  have key := normalisation_apply_of_mem (E := E)
    (fun j hj => LinearMap.ext fun g => by simp [E, he j hj])
    (hl.imp fun {j m} h => LinearMap.ext fun g => by simp [E, h])
    (sub_normalisation_mem E l (𝟙 T))
  rw [map_sub, normalisation_rightComp, normalisation_rightComp, Category.id_comp, sub_eq_zero]
    at key
  exact key.symm

variable (R) in
/-- Linear maps that fix nothing of the idempotents fix the projection. -/
theorem map_unitProjection {X : Type*} [AddCommGroup X] [Module R X] (F : (T ⟶ T) →ₗ[R] X →ₗ[R] X)
    (hid : F (𝟙 T) = LinearMap.id) (hcomp : ∀ p q, F (p ≫ q) = F q ∘ₗ F p) (e : ι → (T ⟶ T))
    (l : List ι) :
    F (unitProjection e l) = normalisation (fun j => (F (e j) : Module.End R X)) l := by
  induction l with
  | nil => simp [unitProjection, normalisation, hid, Module.End.one_eq_id]
  | cons j l ih =>
    rw [unitProjection, hcomp, ih, map_sub, hid]
    simp [normalisation, Module.End.mul_eq_comp, Module.End.one_eq_id]

/-- Conjugation by an isomorphism. -/
theorem unitProjection_conj {T' : A} {e : ι → (T ⟶ T)} {e' : ι → (T' ⟶ T')} (σ : T ⟶ T')
    {l : List ι} (h : ∀ j ∈ l, e j ≫ σ = σ ≫ e' j) :
    unitProjection e l ≫ σ = σ ≫ unitProjection e' l := by
  induction l with
  | nil => simp [unitProjection]
  | cons j l ih =>
    rw [unitProjection, Category.assoc, Preadditive.sub_comp, Category.id_comp,
      h j List.mem_cons_self, show σ - σ ≫ e' j = σ ≫ (𝟙 T' - e' j) by simp [Preadditive.comp_sub],
      ← Category.assoc, ih fun i hi => h i (List.mem_cons_of_mem _ hi), Category.assoc]
    rfl

variable [ChainDGCategory R A]

/-- The projection is a cycle of degree zero. -/
theorem closedDegZero_unitProjection {e : ι → (T ⟶ T)} (he : ∀ j, closedDegZero A (e j)) :
    ∀ l : List ι, closedDegZero A (unitProjection e l)
  | [] => (closedDegZero A).id_mem T
  | j :: l => (closedDegZero A).comp_mem _ _ (closedDegZero_unitProjection he l)
      ⟨sub_mem (id_mem T) (he j).1, by
        rw [map_sub, ((closedDegZero A).id_mem T).2, (he j).2, sub_zero]⟩

variable [DGSymmetricMonoidalCategory R A]

/-- The projection of idempotents tensored with an identity. -/
theorem unitProjection_tensor_right {e : ι → (T ⟶ T)} (he : ∀ j, closedDegZero A (e j)) (U : A)
    (l : List ι) :
    unitProjection (fun j => tensorHom (e j) (𝟙 U)) l = tensorHom (unitProjection e l) (𝟙 U) := by
  induction l with
  | nil => simp [unitProjection, tensorHom_id]
  | cons j l ih =>
    rw [unitProjection, unitProjection, ih, ← tensorHom_id, ← LinearMap.sub_apply, ← map_sub,
      tensorHom_comp _ _ (closedDegZero_unitProjection he l).1 (id_mem U), mul_zero,
      Int.negOnePow_zero, one_smul, Category.id_comp]

/-- The projection of idempotents tensored on the other side with an identity. -/
theorem unitProjection_tensor_left {e : ι → (T ⟶ T)} (he : ∀ j, closedDegZero A (e j)) (U : A)
    (l : List ι) :
    unitProjection (fun j => tensorHom (𝟙 U) (e j)) l = tensorHom (𝟙 U) (unitProjection e l) := by
  induction l with
  | nil => simp [unitProjection, tensorHom_id]
  | cons j l ih =>
    rw [unitProjection, unitProjection, ih, ← tensorHom_id, ← map_sub,
      tensorHom_comp _ _ (id_mem U) (show 𝟙 T - e j ∈ homDeg T T 0 from
        sub_mem (id_mem T) (he j).1), mul_zero, Int.negOnePow_zero, one_smul, Category.id_comp]

/-- Two families, tensored with identities, project to the tensor product of the projections. -/
theorem unitProjection_tensor {κ : Type*} {U : A} {e : ι → (T ⟶ T)} {e' : κ → (U ⟶ U)}
    (he : ∀ j, closedDegZero A (e j)) (he' : ∀ j, closedDegZero A (e' j)) (l : List ι)
    (l' : List κ) :
    unitProjection (Sum.elim (fun j => tensorHom (e j) (𝟙 U)) (fun j => tensorHom (𝟙 T) (e' j)))
        (l.map Sum.inl ++ l'.map Sum.inr) =
      tensorHom (unitProjection e l) (unitProjection e' l') := by
  rw [unitProjection_append, unitProjection_map, unitProjection_map, Sum.elim_comp_inl,
    Sum.elim_comp_inr, unitProjection_tensor_right he, unitProjection_tensor_left he',
    tensorHom_comp _ _ (id_mem T) (id_mem U), mul_zero, Int.negOnePow_zero, one_smul,
    Category.id_comp, Category.comp_id]

end ChainFactorization.AnnulusFreeness
