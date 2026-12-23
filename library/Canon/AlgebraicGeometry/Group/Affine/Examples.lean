import Canon.AlgebraicGeometry.Group.Affine.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


universe u

open CategoryTheory

namespace Matrix.GeneralLinearGroup

variable (ι R : Type*) [Fintype ι] [LinearOrder ι] [CommRing R]

def upperUnitriangularOfLinearOrder : Subgroup (GL ι R) :=
  have diag : ∀ {M N : Matrix ι ι R}, M.IsUpperTriangular → N.IsUpperTriangular →
      ∀ i, (M * N) i i = M i i * N i i := fun {M N} hM hN i => by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h | h
      · rw [hM h, zero_mul]
      · rw [hN h, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
  { carrier := {g | (g : Matrix ι ι R).IsUpperTriangular ∧ ∀ i, (g : Matrix ι ι R) i i = 1}
    one_mem' := ⟨by rw [Units.val_one]; exact Matrix.blockTriangular_one,
      fun i => by rw [Units.val_one, Matrix.one_apply_eq]⟩
    mul_mem' := fun {g h} hg hh => ⟨by rw [Units.val_mul]; exact hg.1.mul hh.1, fun i => by
      rw [Units.val_mul, diag hg.1 hh.1, hg.2, hh.2, one_mul]⟩
    inv_mem' := fun {g} hg => by
      have hu : (↑g⁻¹ : Matrix ι ι R).IsUpperTriangular := by
        rw [Matrix.coe_units_inv]
        exact Matrix.blockTriangular_inv_of_blockTriangular hg.1
      refine ⟨hu, fun i => ?_⟩
      have h : ((g⁻¹ * g : GL ι R) : Matrix ι ι R) i i = (1 : Matrix ι ι R) i i := by
        rw [inv_mul_cancel, Units.val_one]
      rwa [Units.val_mul, diag hu hg.1, hg.2, mul_one, Matrix.one_apply_eq] at h }

end Matrix.GeneralLinearGroup

namespace AlgebraicGeometry.AffineGroupScheme

variable (k : Type u) [CommRing k]

noncomputable def generalLinear (n : ℕ) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Matrix.GeneralLinearGroup (Fin n) R)
  map φ := GrpCat.ofHom (Matrix.GeneralLinearGroup.map φ.hom.toRingHom)
  map_id _ := GrpCat.ext fun _ => Matrix.GeneralLinearGroup.ext fun _ _ => rfl
  map_comp _ _ := GrpCat.ext fun _ => Matrix.GeneralLinearGroup.ext fun _ _ => rfl

variable {k}

structure SubgroupScheme (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) where
  carrier (R : CommAlgCat.{u} k) : Subgroup (G.obj R)
  map_mem {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {g : G.obj R} :
    g ∈ carrier R → (G.map φ).hom g ∈ carrier S
  isClosed (B : CommAlgCat.{u} k) (x : G.obj B) : ∃ I : Ideal B,
    ∀ (A : CommAlgCat.{u} k) (φ : B ⟶ A), (G.map φ).hom x ∈ carrier A ↔ ∀ i ∈ I, φ.hom i = 0

def SubgroupScheme.toFunctor {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (H : SubgroupScheme G) :
    CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (H.carrier R)
  map {R S} φ := GrpCat.ofHom <| ((G.map φ).hom.comp (H.carrier R).subtype).codRestrict
    (H.carrier S) fun x => H.map_mem φ x.2
  map_id R := GrpCat.ext fun x => Subtype.ext <| by
    change (G.map (𝟙 R)).hom x.1 = x.1
    rw [G.map_id]
    rfl
  map_comp φ ψ := GrpCat.ext fun x => Subtype.ext <| by
    change (G.map (φ ≫ ψ)).hom x.1 = (G.map ψ).hom ((G.map φ).hom x.1)
    rw [G.map_comp]
    rfl

def SubgroupScheme.ι {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (H : SubgroupScheme G) :
    H.toFunctor ⟶ G where
  app R := GrpCat.ofHom (H.carrier R).subtype

def SubgroupScheme.IsNormal {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (H : SubgroupScheme G) : Prop :=
  ∀ R : CommAlgCat.{u} k, (H.carrier R).Normal

variable (k)

noncomputable def specialLinear (n : ℕ) : SubgroupScheme (generalLinear k n) where
  carrier R := (Matrix.GeneralLinearGroup.det (n := Fin n) (R := R)).ker
  map_mem := fun {R _} φ {g : Matrix.GeneralLinearGroup (Fin n) R} hg => by
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map φ.hom.toRingHom g) = 1
    rw [Matrix.GeneralLinearGroup.map_det]
    exact (congrArg _ (MonoidHom.mem_ker.1 hg)).trans (map_one _)
  isClosed := fun B (x : Matrix.GeneralLinearGroup (Fin n) B) => by
    let M : Matrix (Fin n) (Fin n) B := x
    refine ⟨Ideal.span {M.det - 1}, fun A φ => ?_⟩
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map φ.hom.toRingHom x) = 1 ↔ _
    rw [Matrix.GeneralLinearGroup.map_det, ← Units.val_eq_one, Units.coe_map,
      Matrix.GeneralLinearGroup.val_det_apply]
    change φ.hom M.det = 1 ↔ _
    refine ⟨fun h i hi => ?_, fun h => ?_⟩
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hi
      rw [map_mul, map_sub, map_one, show φ.hom M.det = 1 from h, sub_self, mul_zero]
    · have h1 := h _ (Ideal.mem_span_singleton_self (M.det - 1))
      rwa [map_sub, map_one, sub_eq_zero] at h1

noncomputable def upperUnitriangular (n : ℕ) : SubgroupScheme (generalLinear k n) where
  carrier R := Matrix.GeneralLinearGroup.upperUnitriangularOfLinearOrder (Fin n) R
  map_mem := fun {R _} φ {g : Matrix.GeneralLinearGroup (Fin n) R} hg => ⟨fun i j hij => by
      change φ.hom ((g : Matrix (Fin n) (Fin n) R) i j) = 0
      rw [hg.1 hij, map_zero], fun i => by
      change φ.hom ((g : Matrix (Fin n) (Fin n) R) i i) = 1
      rw [hg.2 i, map_one]⟩
  isClosed := fun B (x : Matrix.GeneralLinearGroup (Fin n) B) => by
    let M : Matrix (Fin n) (Fin n) B := x
    refine ⟨Ideal.span (Set.range (fun p : {p : Fin n × Fin n // p.2 < p.1} => M p.1.1 p.1.2) ∪
      Set.range fun i => M i i - 1), fun A φ => ?_⟩
    change ((∀ ⦃i j : Fin n⦄, j < i → φ.hom (M i j) = 0) ∧ ∀ i, φ.hom (M i i) = 1) ↔ _
    have key : ∀ s : Set B, (∀ i ∈ Ideal.span s, φ.hom i = 0) ↔ ∀ i ∈ s, φ.hom i = 0 := fun s =>
      ⟨fun h i hi => h i (Ideal.subset_span hi), fun h i hi => RingHom.mem_ker.1
        ((Ideal.span_le (I := RingHom.ker φ.hom)).2 (fun j hj => RingHom.mem_ker.2 (h j hj)) hi)⟩
    rw [key]
    simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range, map_sub, map_one,
      sub_eq_zero, Subtype.forall, Prod.forall]

variable {k}

structure Action (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (X : CommAlgCat.{u} k ⥤ Type u) where
  smul (R : CommAlgCat.{u} k) : G.obj R → X.obj R → X.obj R
  one_smul (R : CommAlgCat.{u} k) (x : X.obj R) : smul R 1 x = x
  mul_smul (R : CommAlgCat.{u} k) (g h : G.obj R) (x : X.obj R) :
    smul R (g * h) x = smul R g (smul R h x)
  map_smul {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : G.obj R) (x : X.obj R) :
    X.map φ (smul R g x) = smul S ((G.map φ).hom g) (X.map φ x)

def Action.IsFaithful {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {X : CommAlgCat.{u} k ⥤ Type u}
    (a : Action G X) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (g : G.obj R), g ≠ 1 →
    ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S) (x : X.obj S), a.smul S ((G.map φ).hom g) x ≠ x

end AlgebraicGeometry.AffineGroupScheme
