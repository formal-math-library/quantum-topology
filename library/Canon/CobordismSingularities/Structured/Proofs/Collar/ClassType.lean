import Canon.CobordismSingularities.Structured.Proofs.Collar.PointRotate

/-!
# Values of configurations over a space of frames

For a space `P` with an action of `O(d)`, `d = n - (k + 1)`, a class is a value of the
configurations of a shape of length `k + 1`, in practice the point datum, together with a point
of `P`, up to rotating both at once.  The projection to the classes is open, and a map of `P` that
is constant on orbits gives a map of the classes.

## Main definitions

* `CobordismSingularities.Collar.classType X P`: the fields of classes.
* `CobordismSingularities.Collar.classMk`: the class of a representative.
* `CobordismSingularities.Collar.classCodim`, `classPointBase π hπ`: codimension and base point.
* `CobordismSingularities.Collar.classPointHomeomorph`: the classes over the group are values.

## Main results

* `CobordismSingularities.Collar.classMk_eq_classMk_iff`,
  `isOpenQuotientMap_classMk`: equality and topology of classes.
-/

open Set Canon.Bordism
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]

variable (X P) in
/-- A value of configurations and a point of `P`, up to rotating both. -/
def pointClassSetoid : Setoid (ConfigValue X × P) where
  r x y := ∃ g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ,
    pointRotate g x.1 = y.1 ∧ g • x.2 = y.2
  iseqv :=
    { refl := fun x ↦ ⟨1, pointRotate_one _, one_smul _ _⟩
      symm := fun {x y} ⟨g, h₁, h₂⟩ ↦ ⟨g⁻¹,
        by rw [← h₁, ← pointRotate_mul, inv_mul_cancel, pointRotate_one],
        by rw [← h₂, inv_smul_smul]⟩
      trans := fun {x y z} ⟨g, h₁, h₂⟩ ⟨g', h₁', h₂'⟩ ↦ ⟨g' * g,
        by rw [pointRotate_mul, h₁, h₁'], by rw [mul_smul, h₂, h₂']⟩ }

variable (X P) in
/-- The fields of classes: any class is admissible and linear maps move none. -/
def classType : FieldType n where
  Value := Quotient (pointClassSetoid X P)
  IsAdmissible _ _ := True
  map _ v := v
  map_id _ := rfl
  map_congr _ _ := rfl
  isAdmissible_map _ _ := trivial
  continuous_map _ hv := hv

/-- The class of a value and a point. -/
def classMk (v : ConfigValue X) (u : P) : (classType X P).Value :=
  Quotient.mk (pointClassSetoid X P) (v, u)

/-- Every class has a representative. -/
theorem exists_classMk_eq (c : (classType X P).Value) : ∃ v u, classMk v u = c :=
  Quotient.inductionOn c fun x ↦ ⟨x.1, x.2, rfl⟩

/-- Two representatives have one class when a matrix takes one to the other. -/
theorem classMk_eq_classMk_iff {v v' : ConfigValue X} {u u' : P} :
    classMk v u = classMk v' u' ↔
      ∃ g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ, pointRotate g v = v' ∧ g • u = u' :=
  Quotient.eq

/-- Rotating a representative keeps the class. -/
theorem classMk_pointRotate (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (v : ConfigValue X) (u : P) :
    classMk (pointRotate g v) (g • u) = classMk v u :=
  (classMk_eq_classMk_iff.2 ⟨g, rfl, rfl⟩).symm

/-- Representatives of one class have one codimension. -/
theorem codim_eq_of_classMk_eq {v v' : ConfigValue X} {u u' : P}
    (h : classMk v u = classMk v' u') : codim v = codim v' := by
  obtain ⟨g, rfl, -⟩ := classMk_eq_classMk_iff.1 h
  exact (codim_pointRotate g v).symm

/-- The codimension of a class. -/
def classCodim : (classType X P).Value → ℕ :=
  Quotient.lift (fun x ↦ codim x.1) fun x _ ⟨g, h, _⟩ ↦ h ▸ (codim_pointRotate g x.1).symm

/-- The codimension of a class is that of any representative. -/
theorem classCodim_classMk (v : ConfigValue X) (u : P) :
    classCodim (classMk v u) = codim v :=
  rfl

/-- The class varies continuously with the representative. -/
theorem continuous_classMk :
    Continuous fun x : ConfigValue X × P ↦ classMk x.1 x.2 :=
  continuous_quotient_mk'

/-- The projection to the classes is open. -/
theorem isOpenQuotientMap_classMk
    [ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] :
    IsOpenQuotientMap fun x : ConfigValue X × P ↦ classMk x.1 x.2 := by
  refine ⟨fun c ↦ ?_, continuous_classMk, fun U hU ↦ isOpen_coinduced.2 ?_⟩
  · obtain ⟨v, u, h⟩ := exists_classMk_eq c
    exact ⟨(v, u), h⟩
  show IsOpen ((fun x : ConfigValue X × P ↦ classMk x.1 x.2) ⁻¹' _)
  rw [show (fun x : ConfigValue X × P ↦ classMk x.1 x.2) ⁻¹'
      ((fun x : ConfigValue X × P ↦ classMk x.1 x.2) '' U) =
        ⋃ g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ,
          (fun x ↦ (pointRotate g x.1, g • x.2)) ⁻¹' U from Set.ext fun x ↦ by
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨g, h₁, h₂⟩ := classMk_eq_classMk_iff.1 h.symm
        exact ⟨g, by rwa [show (pointRotate g x.1, g • x.2) = y from Prod.ext h₁ h₂]⟩
      · exact fun ⟨g, hg⟩ ↦ ⟨_, hg, classMk_pointRotate g x.1 x.2⟩]
  exact isOpen_iUnion fun g ↦ hU.preimage
    ((continuous_pointRotate.comp (continuous_const.prodMk continuous_fst)).prodMk
      ((continuous_const_smul g).comp continuous_snd))

section Base

variable {B : Type} [TopologicalSpace B] (π : C(P, B))
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u)

/-- The point of the base of a class, for a map constant on orbits. -/
def classPointBase : C((classType X P).Value, B) where
  toFun := Quotient.lift (fun x ↦ π x.2) fun x _ ⟨g, _, h⟩ ↦
    (hπ g x.2).symm.trans (congrArg π h)
  continuous_toFun := (π.continuous.comp continuous_snd).quotient_lift _

/-- The point of the base of the class of a representative. -/
theorem classPointBase_classMk (v : ConfigValue X) (u : P) :
    classPointBase π hπ (classMk v u) = π u :=
  rfl

end Base

section Group

/-- **Classes over the group itself are values**: the class of `(v, g)` is the value `g⁻¹ v`. -/
def classPointHomeomorph :
    (classType X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).Value ≃ₜ
      ConfigValue X where
  toFun := Quotient.lift (fun x ↦ pointRotate x.2⁻¹ x.1) fun x y ⟨g, h₁, h₂⟩ ↦ by
    rw [← h₁, ← h₂, smul_eq_mul, ← pointRotate_mul, mul_inv_rev, inv_mul_cancel_right]
  invFun v := classMk v 1
  left_inv c := by
    obtain ⟨v, g, rfl⟩ := exists_classMk_eq c
    show classMk (pointRotate g⁻¹ v) 1 = classMk v g
    rw [← inv_mul_cancel g]
    exact classMk_pointRotate g⁻¹ v g
  right_inv v := by
    show pointRotate (1 : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)⁻¹ v = v
    rw [inv_one, pointRotate_one]
  continuous_toFun :=
    (continuous_pointRotate.comp ((continuous_inv.comp continuous_snd).prodMk
      continuous_fst)).quotient_lift _
  continuous_invFun := continuous_classMk.comp (continuous_id.prodMk continuous_const)

end Group

end CobordismSingularities.Collar
