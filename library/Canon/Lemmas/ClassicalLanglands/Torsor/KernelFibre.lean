import Canon.ClassicalLanglands.Torsor

/-!
# The fibre of a homomorphism as a torsor under the kernel

The kernel of a homomorphism `φ : P ⟶ Q` of group schemes is a group scheme, and it acts simply
transitively on the fibre of `φ` over a point `q` of `Q` by multiplication on the right.  The
fibre is trivial as a torsor only if `q` is the image of a point of `P`.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.Kernel φ`: the kernel, with its group structure.
* `AlgebraicGeometry.SchemeTorsor.fibreTorsor φ q`: the torsor of the fibre over `q`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_point_of_section`: a section gives a preimage of `q`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {P Q : Over B} [GrpObj P] [GrpObj Q] (φ : P ⟶ Q) [IsMonHom φ]

/-- The kernel of a homomorphism of group schemes. -/
def Kernel : Over B :=
  Limits.pullback φ η[Q]

/-- The inclusion of the kernel. -/
def kernelι : Kernel φ ⟶ P :=
  pullback.fst φ η[Q]

variable {φ} in
omit [GrpObj P] [IsMonHom φ] in
/-- A point of the kernel maps to the unit. -/
theorem comp_kernelι_comp {T : Over B} (g : T ⟶ Kernel φ) : (g ≫ kernelι φ) ≫ φ = 1 := by
  refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) pullback.condition).trans ?_)
  refine (Category.assoc g (pullback.snd φ η[Q]) η[Q]).symm.trans ?_
  rw [Hom.one_def]
  exact congrArg (· ≫ η[Q]) (toUnit_unique _ _)

variable {φ} in
/-- The point of the kernel given by a point that maps to the unit. -/
def kernelLift {T : Over B} (x : T ⟶ P) (hx : x ≫ φ = 1) : T ⟶ Kernel φ :=
  pullback.lift x (toUnit T) (hx.trans (Hom.one_def (M := Q)))

variable {φ} in
omit [GrpObj P] [IsMonHom φ] in
/-- It is that point in the group. -/
theorem kernelLift_ι {T : Over B} (x : T ⟶ P) (hx : x ≫ φ = 1) :
    kernelLift x hx ≫ kernelι φ = x :=
  pullback.lift_fst _ _ _

variable {φ} in
omit [GrpObj P] [IsMonHom φ] in
/-- Points of the kernel are determined in the group. -/
theorem kernel_hom_ext {T : Over B} {g h : T ⟶ Kernel φ}
    (e : g ≫ kernelι φ = h ≫ kernelι φ) : g = h :=
  pullback.hom_ext e (toUnit_unique _ _)

/-- The points of the kernel are the kernel on points. -/
def kernelEquiv (T : Over B) :
    (T ⟶ Kernel φ) ≃ (IsMonHom.monoidHom φ T).ker where
  toFun g := ⟨g ≫ kernelι φ, comp_kernelι_comp g⟩
  invFun x := kernelLift x.1 x.2
  left_inv _ := kernel_hom_ext (kernelLift_ι _ _)
  right_inv _ := Subtype.ext (kernelLift_ι _ _)

/-- The kernel groups of points. -/
@[simps]
def kernelFunctor : (Over B)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (IsMonHom.monoidHom φ T.unop).ker
  map {T S} f := GrpCat.ofHom
    { toFun := fun x => ⟨f.unop ≫ x.1, by
        show (f.unop ≫ x.1) ≫ φ = 1
        rw [Category.assoc, show x.1 ≫ φ = 1 from x.2, MonObj.comp_one]⟩
      map_one' := Subtype.ext (MonObj.comp_one _)
      map_mul' := fun _ _ => Subtype.ext (MonObj.comp_mul _ _ _) }

instance kernelGrpObj : GrpObj (Kernel φ) :=
  GrpObj.ofRepresentableBy _ (kernelFunctor φ)
    { homEquiv := fun {T} => kernelEquiv φ T
      homEquiv_comp := fun _ _ => Subtype.ext (Category.assoc _ _ _) }

/-- Multiplication in the kernel is multiplication in the group. -/
theorem mul_kernelι {T : Over B} (g h : T ⟶ Kernel φ) :
    (g * h) ≫ kernelι φ = (g ≫ kernelι φ) * (h ≫ kernelι φ) := by
  refine (Category.assoc _ _ _).trans ((congrArg (lift g h ≫ ·) (show _ ≫ kernelι φ =
    (fst (Kernel φ) (Kernel φ) ≫ kernelι φ) * (snd _ _ ≫ kernelι φ) from
      pullback.lift_fst _ _ _)).trans ?_)
  rw [MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc]

/-- The unit of the kernel is that of the group. -/
theorem one_kernelι {T : Over B} : (1 : T ⟶ Kernel φ) ≫ kernelι φ = 1 := by
  refine (Category.assoc _ _ _).trans ((congrArg (toUnit T ≫ ·) (show _ ≫ kernelι φ =
    (1 : 𝟙_ (Over B) ⟶ P) from pullback.lift_fst _ _ _)).trans ?_)
  rw [MonObj.comp_one]

variable (q : 𝟙_ (Over B) ⟶ Q)

/-- The fibre over a point. -/
abbrev Fibre : Over B :=
  Limits.pullback φ q

variable {φ q} in
omit [GrpObj P] [GrpObj Q] [IsMonHom φ] in
/-- A point of the fibre maps to the point. -/
theorem comp_fst_comp {T : Over B} (x : T ⟶ Fibre φ q) :
    (x ≫ pullback.fst φ q) ≫ φ = toUnit T ≫ q := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  congr 1
  exact toUnit_unique _ _

/-- Multiplication on the right by the kernel keeps the fibre. -/
theorem mul_comp_eq {T : Over B} (x : T ⟶ Fibre φ q) (g : T ⟶ Kernel φ) :
    ((x ≫ pullback.fst φ q) * (g ≫ kernelι φ)) ≫ φ = toUnit T ≫ q := by
  change IsMonHom.monoidHom φ T (_ * _) = _
  rw [map_mul]
  change ((x ≫ _) ≫ φ) * ((g ≫ kernelι φ) ≫ φ) = _
  rw [comp_fst_comp, comp_kernelι_comp, mul_one]

/-- The map of the action. -/
def fibreActMap : Fibre φ q ⊗ Kernel φ ⟶ Fibre φ q :=
  pullback.lift ((fst _ _ ≫ pullback.fst φ q) * (snd _ _ ≫ kernelι φ)) (toUnit _)
    (mul_comp_eq φ q _ _)

/-- The action on points is multiplication. -/
theorem lift_fibreActMap_fst {T : Over B} (x : T ⟶ Fibre φ q) (g : T ⟶ Kernel φ) :
    (lift x g ≫ fibreActMap φ q) ≫ pullback.fst φ q =
      (x ≫ pullback.fst φ q) * (g ≫ kernelι φ) := by
  rw [fibreActMap, Category.assoc, pullback.lift_fst, MonObj.comp_mul, lift_fst_assoc,
    lift_snd_assoc]

omit [GrpObj P] [GrpObj Q] [IsMonHom φ] in
/-- Points of the fibre are determined in the group. -/
theorem fibre_hom_ext {T : Over B} {x y : T ⟶ Fibre φ q}
    (h : x ≫ pullback.fst φ q = y ≫ pullback.fst φ q) : x = y :=
  pullback.hom_ext h (toUnit_unique _ _)

/-- The action of the kernel on the fibre. -/
def fibreAction : GrpObj.RightAction (Kernel φ) (Fibre φ q) :=
  .ofPoints (fibreActMap φ q)
    (fun x => fibre_hom_ext φ q (by rw [lift_fibreActMap_fst, one_kernelι, mul_one]))
    (fun x g h => fibre_hom_ext φ q (by
      rw [lift_fibreActMap_fst, lift_fibreActMap_fst, lift_fibreActMap_fst, mul_kernelι,
        mul_assoc]))

/-- The action is simply transitive. -/
theorem isPullback_fibreAction :
    IsPullback (fibreAction φ q).act (fst (Fibre φ q) (Kernel φ)) (toUnit (Fibre φ q))
      (toUnit (Fibre φ q)) := by
  refine ⟨⟨toUnit_unique _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift s.snd (kernelLift
      ((s.snd ≫ pullback.fst φ q)⁻¹ * (s.fst ≫ pullback.fst φ q)) ?_))
    (fun s => fibre_hom_ext φ q ?_) (fun s => lift_fst _ _) (fun s m h₁ h₂ => ?_)⟩⟩
  · change IsMonHom.monoidHom φ _ (_ * _) = _
    rw [map_mul, map_inv]
    change ((s.snd ≫ _) ≫ φ)⁻¹ * ((s.fst ≫ _) ≫ φ) = _
    rw [comp_fst_comp, comp_fst_comp, inv_mul_cancel]
  · refine (lift_fibreActMap_fst φ q _ _).trans ?_
    rw [kernelLift_ι, mul_inv_cancel_left]
  · refine CartesianMonoidalCategory.hom_ext _ _ (h₂.trans (lift_fst _ _).symm) ?_
    rw [lift_snd]
    refine kernel_hom_ext ?_
    rw [kernelLift_ι, ← h₁]
    have e : m = lift s.snd (m ≫ snd _ _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]; exact h₂
      · rw [lift_snd]
    have e' : (m ≫ (fibreAction φ q).act) ≫ pullback.fst φ q =
        (s.snd ≫ pullback.fst φ q) * ((m ≫ snd _ _) ≫ kernelι φ) := by
      conv_lhs => rw [e]
      exact lift_fibreActMap_fst φ q _ _
    rw [e', inv_mul_cancel_left]

/-- The fibre over a point is a torsor under the kernel when it is faithfully flat and locally
of finite presentation. -/
def fibreTorsor (flat : Flat (Fibre φ q).hom) (surj : Surjective (Fibre φ q).hom)
    (lfp : LocallyOfFinitePresentation (Fibre φ q).hom) :
    SchemeTorsor (Kernel φ) (𝟙_ (Over B)) where
  tot := Fibre φ q
  proj := toUnit _
  action := fibreAction φ q
  act_proj := toUnit_unique _ _
  isPullback := isPullback_fibreAction φ q
  flat := by simpa using flat
  surjective := by simpa using surj
  locallyOfFinitePresentation := by simpa using lfp

variable {φ q} in
omit [GrpObj P] [GrpObj Q] [IsMonHom φ] in
/-- A point of the fibre is a preimage of the point. -/
theorem exists_point_of_section (s : 𝟙_ (Over B) ⟶ Fibre φ q) :
    ∃ p : 𝟙_ (Over B) ⟶ P, p ≫ φ = q :=
  ⟨s ≫ pullback.fst φ q, by rw [comp_fst_comp, toUnit_unit, Category.id_comp]⟩

end AlgebraicGeometry.SchemeTorsor
