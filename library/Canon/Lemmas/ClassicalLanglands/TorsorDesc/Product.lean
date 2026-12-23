import Canon.ClassicalLanglands.Torsor
import Mathlib.CategoryTheory.Monoidal.Grp

/-!
# The fibre product of two torsors

A `G`-torsor and a `G'`-torsor on the same base give a torsor under `G × G'`: their fibre
product, on which the pairs act factor by factor.

* `AlgebraicGeometry.SchemeTorsor.prod`: the torsor under the product.
* `AlgebraicGeometry.SchemeTorsor.prodMap`: its functoriality.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {Y : Over B}
  (P : SchemeTorsor G Y) (Q : SchemeTorsor G' Y)

/-- The pairs act on the fibre product factor by factor. -/
def prodAction : GrpObj.RightAction (G ⊗ G') (Limits.pullback P.proj Q.proj) :=
  .ofPoints (Limits.pullback.lift
      (lift (fst _ _ ≫ pullback.fst _ _) (snd _ _ ≫ fst G G') ≫ P.act)
      (lift (fst _ _ ≫ pullback.snd _ _) (snd _ _ ≫ snd G G') ≫ Q.act)
      (by simp [P.act_proj, Q.act_proj, pullback.condition]))
    (fun x => by
      apply Limits.pullback.hom_ext <;>
        simp [pullback.lift_fst, pullback.lift_snd, MonObj.one_comp,
          P.action.act_one_point, Q.action.act_one_point])
    (fun x g h => by
      apply Limits.pullback.hom_ext <;>
        simp [pullback.lift_fst, pullback.lift_snd, MonObj.mul_comp,
          P.action.act_mul, Q.action.act_mul])

@[reassoc]
theorem prodAction_fst :
    (P.prodAction Q).act ≫ pullback.fst P.proj Q.proj =
      lift (fst _ _ ≫ pullback.fst _ _) (snd _ _ ≫ fst G G') ≫ P.act :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem prodAction_snd :
    (P.prodAction Q).act ≫ pullback.snd P.proj Q.proj =
      lift (fst _ _ ≫ pullback.snd _ _) (snd _ _ ≫ snd G G') ≫ Q.act :=
  pullback.lift_snd _ _ _

theorem isPullback_prodAction :
    IsPullback (P.prodAction Q).act (fst (Limits.pullback P.proj Q.proj) (G ⊗ G'))
      (pullback.fst P.proj Q.proj ≫ P.proj) (pullback.fst P.proj Q.proj ≫ P.proj) := by
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · simp [prodAction_fst_assoc, P.act_proj]
  · exact fun s => lift s.snd (lift
      (P.isPullback.lift (s.fst ≫ pullback.fst _ _) (s.snd ≫ pullback.fst _ _)
        (by simpa using s.condition) ≫ snd _ _)
      (Q.isPullback.lift (s.fst ≫ pullback.snd _ _) (s.snd ≫ pullback.snd _ _)
        (by simpa [← pullback.condition] using s.condition) ≫ snd _ _))
  · intro s
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, prodAction_fst, comp_lift_assoc]
      conv_rhs => rw [← P.isPullback.lift_fst (s.fst ≫ pullback.fst _ _)
        (s.snd ≫ pullback.fst _ _) (by simpa using s.condition)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp
    · rw [Category.assoc, prodAction_snd, comp_lift_assoc]
      conv_rhs => rw [← Q.isPullback.lift_fst (s.fst ≫ pullback.snd _ _)
        (s.snd ≫ pullback.snd _ _) (by simpa [← pullback.condition] using s.condition)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp
  · exact fun s => lift_fst _ _
  · intro s m h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa using h₂
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_snd, lift_fst]
      have : lift (m ≫ fst _ _ ≫ pullback.fst P.proj Q.proj) (m ≫ snd _ _ ≫ fst G G') =
          P.isPullback.lift (s.fst ≫ pullback.fst _ _) (s.snd ≫ pullback.fst _ _)
            (by simpa using s.condition) := by
        apply P.isPullback.hom_ext
        · rw [IsPullback.lift_fst, ← h₁, Category.assoc, prodAction_fst, comp_lift_assoc]
        · simp [← h₂]
      simp [← this]
    · rw [lift_snd, lift_snd]
      have : lift (m ≫ fst _ _ ≫ pullback.snd P.proj Q.proj) (m ≫ snd _ _ ≫ snd G G') =
          Q.isPullback.lift (s.fst ≫ pullback.snd _ _) (s.snd ≫ pullback.snd _ _)
            (by simpa [← pullback.condition] using s.condition) := by
        apply Q.isPullback.hom_ext
        · rw [IsPullback.lift_fst, ← h₁, Category.assoc, prodAction_snd, comp_lift_assoc]
        · simp [← h₂]
      simp [← this]

/-- The fibre product of a `G`-torsor and a `G'`-torsor on `Y`, as a torsor under `G × G'`. -/
def prod : SchemeTorsor (G ⊗ G') Y where
  tot := Limits.pullback P.proj Q.proj
  proj := pullback.fst P.proj Q.proj ≫ P.proj
  action := P.prodAction Q
  act_proj := by simp [prodAction_fst_assoc, P.act_proj]
  isPullback := P.isPullback_prodAction Q
  flat := by
    rw [Over.comp_left]
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback P.proj Q.proj).flip.map (Over.forget B)) Q.flat) P.flat
  surjective := by
    rw [Over.comp_left]
    have := P.surjective
    have : Surjective (pullback.fst P.proj Q.proj).left := MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback P.proj Q.proj).flip.map (Over.forget B)) Q.surjective
    infer_instance
  locallyOfFinitePresentation := by
    rw [Over.comp_left]
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback P.proj Q.proj).flip.map (Over.forget B))
        Q.locallyOfFinitePresentation) P.locallyOfFinitePresentation

/-- The projection of the product torsor to its first factor. -/
def prodFst : (P.prod Q).tot ⟶ P.tot :=
  pullback.fst P.proj Q.proj

/-- The projection of the product torsor to its second factor. -/
def prodSnd : (P.prod Q).tot ⟶ Q.tot :=
  pullback.snd P.proj Q.proj

theorem prod_proj : (P.prod Q).proj = P.prodFst Q ≫ P.proj :=
  rfl

theorem isPullback_prodFst : IsPullback (P.prodFst Q) (P.prodSnd Q) P.proj Q.proj :=
  IsPullback.of_hasPullback P.proj Q.proj

@[reassoc]
theorem act_prodFst : (P.prod Q).act ≫ P.prodFst Q =
    lift (fst _ _ ≫ P.prodFst Q) (snd _ _ ≫ fst G G') ≫ P.act :=
  P.prodAction_fst Q

@[reassoc]
theorem act_prodSnd : (P.prod Q).act ≫ P.prodSnd Q =
    lift (fst _ _ ≫ P.prodSnd Q) (snd _ _ ≫ snd G G') ≫ Q.act :=
  P.prodAction_snd Q

variable {P Q} {P' : SchemeTorsor G Y} {Q' : SchemeTorsor G' Y}

/-- A pair of maps of torsors gives a map of the products. -/
def prodMap (φ : P ⟶ P') (ψ : Q ⟶ Q') : P.prod Q ⟶ P'.prod Q' where
  hom := (P'.isPullback_prodFst Q').lift (P.prodFst Q ≫ φ.hom) (P.prodSnd Q ≫ ψ.hom)
    (by simpa using (P.isPullback_prodFst Q).w)
  hom_proj := by simp [prod_proj]
  act_hom := by
    apply (P'.isPullback_prodFst Q').hom_ext
    · simp [act_prodFst, act_prodFst_assoc, φ.act_hom, comp_lift_assoc]
    · simp [act_prodSnd, act_prodSnd_assoc, ψ.act_hom, comp_lift_assoc]

@[reassoc (attr := simp)]
theorem prodMap_fst (φ : P ⟶ P') (ψ : Q ⟶ Q') :
    (prodMap φ ψ).hom ≫ P'.prodFst Q' = P.prodFst Q ≫ φ.hom :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
theorem prodMap_snd (φ : P ⟶ P') (ψ : Q ⟶ Q') :
    (prodMap φ ψ).hom ≫ P'.prodSnd Q' = P.prodSnd Q ≫ ψ.hom :=
  IsPullback.lift_snd _ _ _ _

variable (G G' Y) in
/-- Products of torsors, as a functor of the pair. -/
def prodFunctor : SchemeTorsor G Y × SchemeTorsor G' Y ⥤ SchemeTorsor (G ⊗ G') Y where
  obj P := P.1.prod P.2
  map φ := prodMap φ.1 φ.2
  map_id P := Hom.ext ((P.1.isPullback_prodFst P.2).hom_ext (by simp) (by simp))
  map_comp {P Q R} φ ψ := Hom.ext ((R.1.isPullback_prodFst R.2).hom_ext (by simp) (by simp))

end AlgebraicGeometry.SchemeTorsor
