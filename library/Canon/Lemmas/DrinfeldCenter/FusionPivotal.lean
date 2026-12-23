/-
The Müger centre of the Drinfeld centre of a fusion category is trivial; the centre of a
spherical fusion category of nonzero dimension is modular, of dimension the square, with Gauss
sums the dimension of the category.
-/
import Canon.Lemmas.Center.TrivialMugerCenter
import Canon.Lemmas.Center.TwistTrace
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.DrinfeldCenter.TwistKink
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.PivotalTwistModular
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.TensorCat.GaussSum

/-!
# The Müger centre of the Drinfeld centre of a fusion category

The results of `Canon.Lemmas.Center.TrivialMugerCenter` for the classes of
`Canon.TensorCat.Basic`. Let `C` be a fusion category over an algebraically closed field `k`,
with two-sided duals (`RigidCategory C`).

* `TensorCat.DrinfeldCenter.hasTrivialMugerCenter_of_isFusion`: the Müger centre of the
  Drinfeld centre of `C` is trivial. No pivotal structure and no hypothesis on the dimension of
  `C` is needed.
* `TensorCat.DrinfeldCenter.finite_simpleClass`: if `C` is spherical of nonzero dimension, the
  Drinfeld centre, a fusion category by `TensorCat.DrinfeldCenter.isFusion_of_isFusion`, has
  finitely many isomorphism classes of simple objects.
* `TensorCat.DrinfeldCenter.categoryDim_eq_sq`, `categoryDim_ne_zero`: the dimension of the
  centre, for the pivotal structure inherited from `C`, is the square of the dimension of `C`,
  hence not zero.
* `TensorCat.DrinfeldCenter.isModular_pivotalTwist`: the centre, with the twist of that pivotal
  structure, is a modular category.
* `TensorCat.DrinfeldCenter.induction`: the induction of an object of `C` to the centre, as an
  object of `DrinfeldCenter C`.
* `TensorCat.DrinfeldCenter.finsum_endScalar_app_mul_sq_scalarDim`: for a natural endomorphism
  `φ` of the identity functor of the centre, `∑ φ_Y d(Y)²` over the classes of simple objects of
  the centre is `∑ d(X i) tr(φ on the induction of X i)` over a split semisimple family of `C`.
* `TensorCat.DrinfeldCenter.scalarTrace_pivotalTwist_hom_app_induction`,
  `scalarTrace_pivotalTwist_inv_app_induction`: the trace of the twist of the centre, or of its
  inverse, on an induction is the closure on both strands of the half-braiding of the induced
  object, or of its inverse.
* `TensorCat.DrinfeldCenter.gaussSum_pivotalTwist_one_eq_of_scalarTrace`,
  `gaussSum_pivotalTwist_neg_one_eq_of_scalarTrace`: the Gauss sums of the centre are `D` as
  soon as the traces of the twist and of its inverse on the induction of `X i` are
  `dim Hom(X i, 𝟙) · D`.
* `TensorCat.DrinfeldCenter.gaussSum_pivotalTwist_one`, `gaussSum_pivotalTwist_neg_one`: the two
  Gauss sums of the centre of a spherical fusion category of nonzero dimension are the
  dimension of the category. The traces of the two kinks of the half-braiding of an induced
  object are those of `CenterInduction.leftTrace_rightPartialTrace_sigma` and
  `CenterInduction.rightTrace_leftPartialTrace_tau`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

namespace DrinfeldCenter

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C]

/-- **The Müger centre of the Drinfeld centre of a fusion category is trivial.** Over an
algebraically closed field, every transparent object of the Drinfeld centre of a fusion
category is a finite direct sum of copies of the unit object. -/
theorem hasTrivialMugerCenter_of_isFusion (hC : IsFusion k C) :
    HasTrivialMugerCenter (DrinfeldCenter C) := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple : Simple (𝟙_ C) := IsFusion.simple_unit k C
  exact hasTrivialMugerCenter_of_isSplitSemisimple (isSplitSemisimple_out k hC)
    (SimpleClass.mk (𝟙_ C)) (SimpleClass.nonempty_out_mk_iso (𝟙_ C)).some

variable [PivotalCategoryB C] [IsSpherical C]

/-- The Drinfeld centre of a spherical fusion category of nonzero dimension over an
algebraically closed field has finitely many isomorphism classes of simple objects. -/
theorem finite_simpleClass (hC : IsFusion k C)
    (hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0) :
    Finite (SimpleClass (DrinfeldCenter C)) := by
  have := isFusion_of_isFusion k hC hdim
  exact SimpleClass.finite_of_isFiniteAbelian k (DrinfeldCenter C)

/-- **The dimension of the Drinfeld centre.** Let `C` be a spherical fusion category over an
algebraically closed field whose dimension `dim C`, the sum of the squares of the dimensions of
its simple objects, one from each isomorphism class, is not zero. Then the dimension of the
Drinfeld centre of `C`, for the pivotal structure inherited from `C`, is `(dim C)²` (Müger,
*From subfactors to categories and topology II*, Theorem 1.2 (v)). -/
theorem categoryDim_eq_sq (hC : IsFusion k C)
    (hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0) :
    PivotalCategoryB.categoryDim k (fun a : SimpleClass (DrinfeldCenter C) => a.out) =
      PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ^ 2 := by
  have hZ : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k hC hdim
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) := finite_simpleClass k hC hdim
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have := IsLocallyFinite.hasFiniteBiproducts k C
  unfold PivotalCategoryB.categoryDim
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hY := isSplitSemisimple_out k hZ
  have hY0 : ∀ a : SimpleClass (DrinfeldCenter C), 𝟙 a.out ≠ 0 := fun a =>
    SimpleClass.id_out_ne_zero a
  have key := CenterInduction.sum_sq_scalarDim_center (k := k) hC.unit_end
    (isSplitSemisimple_out k hC) (fun i => SimpleClass.id_out_ne_zero i)
    (fun a : SimpleClass (DrinfeldCenter C) => a.out) hY hY0
  rw [← key]
  exact Finset.sum_congr rfl fun a _ => by rw [scalarDim_eq_forget]; rfl

/-- The dimension of the Drinfeld centre of a spherical fusion category of nonzero dimension
over an algebraically closed field is not zero (Müger, Theorem 1.2 (iii)). -/
theorem categoryDim_ne_zero (hC : IsFusion k C)
    (hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0) :
    PivotalCategoryB.categoryDim k (fun a : SimpleClass (DrinfeldCenter C) => a.out) ≠ 0 := by
  rw [categoryDim_eq_sq k hC hdim]
  exact pow_ne_zero 2 hdim

/-- **The Drinfeld centre of a spherical fusion category is modular.** Let `C` be a spherical
fusion category of nonzero dimension over an algebraically closed field. Then the Drinfeld
centre of `C`, with its braiding and the twist of the pivotal structure inherited from `C`, is a
modular category (Müger, Theorem 1.2 (iv)). -/
theorem isModular_pivotalTwist (hC : IsFusion k C)
    (hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0) :
    IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) := by
  have hZ : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k hC hdim
  exact (isModular_pivotalTwist_iff_categoryDim k).2
    ⟨categoryDim_ne_zero k hC hdim, hasTrivialMugerCenter_of_isFusion k hC⟩

end DrinfeldCenter

namespace DrinfeldCenter

/-! ### Gauss sums -/

section Gauss

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear
  PivotalCategoryB.leftDualPairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [HasFiniteBiproducts C] {ι : Type*} [Fintype ι] {X : ι → C}

/-- The induction of an object `V` of `C` to the Drinfeld centre, for a finite split semisimple
family `X` of `C`: the object `⨁ᵢ (X i)ᘁ ⊗ V ⊗ X i` with the half-braiding
`CenterInduction.halfBraiding`, as an object of `DrinfeldCenter C`. -/
noncomputable def induction (h : CenterInduction.IsSplitSemisimple k X) (V : C) :
    DrinfeldCenter C :=
  mk (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
    (CenterInduction.halfBraiding (fun i => ((X i)ᘁ : C)) V h)

variable (k) [PivotalCategoryB C]

/-- **Twisted dimension count for the Drinfeld centre.** Let `φ` be a natural endomorphism of
the identity functor of the Drinfeld centre of `C`, a fusion category itself, and `X` a finite
split semisimple family of `C`. The sum over the classes of simple objects `Y` of the centre of
the scalar of `φ` on `Y` times `d(Y)²` is the sum over `i` of `d(X i)` times the trace of `φ` on
the induction of `X i` to the centre. -/
theorem finsum_endScalar_app_mul_sq_scalarDim [IsAlgClosed k]
    (hZ : IsFusion k (DrinfeldCenter C))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (φ : 𝟭 (DrinfeldCenter C) ⟶ 𝟭 (DrinfeldCenter C)) :
    ∑ᶠ a : SimpleClass (DrinfeldCenter C),
        endScalar k (φ.app a.out) * PivotalCategoryB.scalarDim k a.out ^ 2 =
      ∑ i, PivotalCategoryB.scalarDim k (X i) *
        PivotalCategoryB.scalarTrace k (φ.app (induction h (X i))) := by
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian k (DrinfeldCenter C)
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hY := isSplitSemisimple_out k hZ
  have hY0 : ∀ a : SimpleClass (DrinfeldCenter C), 𝟙 a.out ≠ 0 := fun a =>
    SimpleClass.id_out_ne_zero a
  have hbij : ∀ a : SimpleClass (DrinfeldCenter C),
      Function.Bijective (algebraMap k (End a.out)) := fun a =>
    IsLocallyFinite.bijective_algebraMap_end k a.out
  have key := CenterInduction.sum_mul_sq_scalarDim_center (k := k) hunit h h0
    (fun a : SimpleClass (DrinfeldCenter C) => a.out) hY hY0
    (fun a => endScalar k (φ.app a.out))
    (fun i => (forget C).map (φ.app (induction h (X i))))
    (fun i E s => by
      have h1 : ∀ (a : SimpleClass (DrinfeldCenter C)) (T : DrinfeldCenter C) (ιs : a.out ⟶ T)
          (πs : T ⟶ a.out), ιs ≫ πs = 𝟙 _ →
          ιs ≫ φ.app T ≫ πs = endScalar k (φ.app a.out) • 𝟙 a.out := by
        intro a T ιs πs hιπ
        have hn := φ.naturality ιs
        simp only [Functor.id_map, Functor.id_obj] at hn
        rw [← Category.assoc, hn, Category.assoc, hιπ, Category.comp_id]
        exact (endScalar_smul_id_eq (hbij a) _).symm
      exact (congrArg (fun f => (forget C).map f)
        (h1 (E.idx s) (induction h (X i)) (E.ι s) (E.π s) (E.ι_π s))).trans
          (forget_map_smul k _ _))
  calc
    _ = ∑ a : SimpleClass (DrinfeldCenter C), endScalar k (φ.app a.out) *
          PivotalCategoryB.scalarDim k ((forget C).obj a.out) ^ 2 :=
      Finset.sum_congr rfl fun a _ => by rw [scalarDim_eq_forget]
    _ = _ := key
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [scalarTrace_eq_forget]; rfl

omit [RigidCategory C] [HasFiniteBiproducts C] in
/-- In a pivotal category with a finite split semisimple family `X`, the sum over `i` of
`d(X i)` times the dimension of the space of morphisms from `X i` to the unit object is `1`. -/
theorem sum_scalarDim_mul_finrank_hom_unit [RightRigidCategory C] [PivotalCategoryB C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) :
    ∑ i, PivotalCategoryB.scalarDim k (X i) * (Module.finrank k (X i ⟶ 𝟙_ C) : k) = 1 := by
  obtain ⟨D⟩ := h.decomp (𝟙_ C)
  have key := D.cyclic_id_eq_sum_finrank_smul h.orth h.scalar h0
    (fun (A : C) (f : A ⟶ A) => PivotalCategoryB.scalarTrace k f)
    (PivotalCategoryB.scalarTrace_zero k)
    (fun _ f g => PivotalCategoryB.scalarTrace_add k hunit f g)
    (fun _ _ f g => PivotalCategoryB.scalarTrace_comp_comm k f g)
  rw [← PivotalCategoryB.scalarDim_unit k hunit, PivotalCategoryB.scalarDim_eq_scalarTrace_id, key]
  exact Finset.sum_congr rfl fun i _ => by
    rw [nsmul_eq_mul, mul_comm, PivotalCategoryB.scalarDim_eq_scalarTrace_id]

/-- **The trace of the twist on an induction.** The scalar trace of the twist of the centre on
the induction of `V` is the scalar of the closure of the half-braiding `T ⊗ T ⟶ T ⊗ T` of the
underlying object `T` on both strands, the right one to the right and the left one to the
left. -/
theorem scalarTrace_pivotalTwist_hom_app_induction
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (V : C) (c : k)
    (hkink : Pivotal.leftTrace (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
        ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
        (Pivotal.rightPartialTrace (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
          ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
          (CenterInduction.sigma (fun i => ((X i)ᘁ : C)) V h
            (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
            ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C))) = c • 𝟙 (𝟙_ C)) :
    PivotalCategoryB.scalarTrace k ((pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality).hom.app (induction h V)) =
      c := by
  rw [scalarTrace_eq_forget, PivotalCategoryB.scalarTrace, PivotalCategoryB.leftTrace_eq,
    forget_map_pivotalTwist_hom_app]
  refine Eq.trans (congrArg (endScalar k) hkink) ?_
  exact endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hunit) c

/-- **The trace of the inverse twist on an induction.** In a spherical category, the scalar
trace of the inverse of the twist of the centre on the induction of `V` is the scalar of the
closure of the inverse half-braiding `T ⊗ T ⟶ T ⊗ T` of the underlying object `T` on both
strands, the left one to the left and the right one to the right. -/
theorem scalarTrace_pivotalTwist_inv_app_induction [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (V : C) (c : k)
    (hkink : Pivotal.rightTrace (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
        ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
        (Pivotal.leftPartialTrace (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
          ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
          (CenterInduction.tau (fun i => ((X i)ᘁ : C)) V h
            ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
            (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V))) = c • 𝟙 (𝟙_ C)) :
    PivotalCategoryB.scalarTrace k ((pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality).inv.app (induction h V)) =
      c := by
  have htau : (halfBraiding (induction h V) ((forget C).obj (induction h V))).inv =
      CenterInduction.tau (fun i => ((X i)ᘁ : C)) V h
        ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
        (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V) := by
    have hσ : (halfBraiding (induction h V) ((forget C).obj (induction h V))).hom =
        CenterInduction.sigma (fun i => ((X i)ᘁ : C)) V h
          (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
          ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C) := rfl
    have hστ := CenterInduction.sigma_tau (fun i => ((X i)ᘁ : C)) V h
      ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
      (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)
      ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
    rw [← hσ] at hστ
    exact ((Iso.hom_comp_eq_id _).1 hστ).symm
  rw [scalarTrace_eq_forget, PivotalCategoryB.scalarTrace, IsSpherical.leftTrace_eq_rightTrace,
    PivotalCategoryB.rightTrace_eq, forget_map_pivotalTwist_inv_app, htau]
  refine Eq.trans (congrArg (endScalar k) hkink) ?_
  exact endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hunit) c

variable [IsAlgClosed k] [IsSpherical C]

/-- **The Gauss sum `τ⁺` of the Drinfeld centre.** For a finite split semisimple family `X` of
a spherical category `C` whose Drinfeld centre is a fusion category, the Gauss sum
`∑ θ_Y d(Y)²` of the centre, for the twist of the pivotal structure inherited from `C`, is the
sum over `i` of `d(X i)` times the trace of the twist on the induction of `X i` to the
centre. -/
theorem gaussSum_pivotalTwist_one_eq_sum (hZ : IsFusion k (DrinfeldCenter C))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) :
    gaussSumAux k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) 1 =
      ∑ i, PivotalCategoryB.scalarDim k (X i) * PivotalCategoryB.scalarTrace k
        ((pivotalTwist (DrinfeldCenter C)
          pivotalIso pivotalIso_naturality).hom.app (induction h (X i))) := by
  rw [← finsum_endScalar_app_mul_sq_scalarDim k hZ hunit h h0 (pivotalTwist (DrinfeldCenter C)
    pivotalIso pivotalIso_naturality).hom]
  unfold gaussSumAux
  refine finsum_congr fun a => ?_
  rw [ribbonScalarDim_pivotalTwist, Units.val_one, zpow_one]
  rfl

/-- **The Gauss sum `τ⁻` of the Drinfeld centre.** For a finite split semisimple family `X` of
a spherical category `C` whose Drinfeld centre is a fusion category, the Gauss sum
`∑ θ_Y⁻¹ d(Y)²` of the centre, for the twist of the pivotal structure inherited from `C`, is
the sum over `i` of `d(X i)` times the trace of the inverse twist on the induction of `X i` to
the centre. -/
theorem gaussSum_pivotalTwist_neg_one_eq_sum (hZ : IsFusion k (DrinfeldCenter C))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) :
    gaussSumAux k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) (-1) =
      ∑ i, PivotalCategoryB.scalarDim k (X i) * PivotalCategoryB.scalarTrace k
        ((pivotalTwist (DrinfeldCenter C)
          pivotalIso pivotalIso_naturality).inv.app (induction h (X i))) := by
  rw [← finsum_endScalar_app_mul_sq_scalarDim k hZ hunit h h0 (pivotalTwist (DrinfeldCenter C)
    pivotalIso pivotalIso_naturality).inv]
  unfold gaussSumAux
  refine finsum_congr fun a => ?_
  rw [ribbonScalarDim_pivotalTwist, Units.val_neg, Units.val_one, zpow_neg_one]
  congr 1
  have hb : Function.Bijective (algebraMap k (End a.out)) :=
    IsLocallyFinite.bijective_algebraMap_end k a.out
  have h1 : twistScalar k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) a.out *
      endScalar k ((pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality).inv.app a.out) = 1 := by
    rw [twistScalar, ← endScalar_comp hb, Iso.hom_inv_id_app]
    exact endScalar_id k (SimpleClass.id_out_ne_zero a)
  exact inv_eq_of_mul_eq_one_right h1

/-- **The Gauss sum `τ⁺` of the Drinfeld centre from the traces of the twist on inductions.**
If the trace of the twist of the centre on the induction of each member `X i` of a finite split
semisimple family is `dim Hom(X i, 𝟙) · D`, then the Gauss sum `τ⁺` of the centre is `D`. -/
theorem gaussSum_pivotalTwist_one_eq_of_scalarTrace (hZ : IsFusion k (DrinfeldCenter C))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (D : k)
    (htr : ∀ i, PivotalCategoryB.scalarTrace k
        ((pivotalTwist (DrinfeldCenter C)
          pivotalIso pivotalIso_naturality).hom.app (induction h (X i))) =
      (Module.finrank k (X i ⟶ 𝟙_ C) : k) * D) :
    gaussSumAux k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) 1 = D := by
  rw [gaussSum_pivotalTwist_one_eq_sum k hZ hunit h h0]
  calc
    _ = (∑ i, PivotalCategoryB.scalarDim k (X i) * (Module.finrank k (X i ⟶ 𝟙_ C) : k)) * D := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [htr, mul_assoc]
    _ = D := by rw [sum_scalarDim_mul_finrank_hom_unit k hunit h h0, one_mul]

/-- **The Gauss sum `τ⁻` of the Drinfeld centre from the traces of the inverse twist on
inductions.** If the trace of the inverse twist of the centre on the induction of each member
`X i` of a finite split semisimple family is `dim Hom(X i, 𝟙) · D`, then the Gauss sum `τ⁻` of
the centre is `D`. -/
theorem gaussSum_pivotalTwist_neg_one_eq_of_scalarTrace (hZ : IsFusion k (DrinfeldCenter C))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (D : k)
    (htr : ∀ i, PivotalCategoryB.scalarTrace k
        ((pivotalTwist (DrinfeldCenter C)
          pivotalIso pivotalIso_naturality).inv.app (induction h (X i))) =
      (Module.finrank k (X i ⟶ 𝟙_ C) : k) * D) :
    gaussSumAux k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) (-1) = D := by
  rw [gaussSum_pivotalTwist_neg_one_eq_sum k hZ hunit h h0]
  calc
    _ = (∑ i, PivotalCategoryB.scalarDim k (X i) * (Module.finrank k (X i ⟶ 𝟙_ C) : k)) * D := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [htr, mul_assoc]
    _ = D := by rw [sum_scalarDim_mul_finrank_hom_unit k hunit h h0, one_mul]

end Gauss

section GaussValue

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear
  PivotalCategoryB.leftDualPairing

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- For an exact pairing `(V, V')`, morphisms from the unit object to `V'` and morphisms from
`V` to the unit object form spaces of the same dimension. -/
theorem finrank_unit_hom_eq_finrank_hom_unit [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (V V' : C) [ExactPairing V V'] :
    Module.finrank k (𝟙_ C ⟶ V') = Module.finrank k (V ⟶ 𝟙_ C) := by
  rw [← (Linear.homCongr k (Iso.refl (𝟙_ C)) (λ_ V')).finrank_eq,
    ← (tensorRightHomLinearEquiv (k := k) (𝟙_ C) V V' (𝟙_ C)).finrank_eq]
  exact (Linear.homCongr k (λ_ V) (Iso.refl _)).finrank_eq

variable [RigidCategory C] [PivotalCategoryB C] {ι : Type*} [Fintype ι] (X : ι → C)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] in
/-- A combination of the left traces of the identities of a family, with coefficients
`f · d(X j)`, is `f · ∑ d(X j)²` times the identity of the unit object. -/
theorem sum_smul_leftTrace_id [RightRigidCategory C] [PivotalCategoryB C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (f : k) :
    ∑ j, (f * PivotalCategoryB.scalarDim k (X j)) •
        Pivotal.leftTrace (X j) ((X j)ᘁ : C) (𝟙 (X j)) =
      (f * ∑ j, PivotalCategoryB.scalarDim k (X j) ^ 2) • 𝟙 (𝟙_ C) := by
  rw [Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PivotalCategoryB.leftTrace_leftDualPairing_id k hunit, smul_smul, mul_assoc, sq]

variable [IsAlgClosed k] [IsSpherical C]

/-- **The Gauss sum `τ⁺` of the Drinfeld centre of a spherical fusion category.** Let `C` be a
spherical fusion category of nonzero dimension over an algebraically closed field. The Gauss
sum `∑ θ_Y d(Y)²` of the Drinfeld centre of `C`, over the classes of its simple objects and for
the twist of the pivotal structure inherited from `C`, is the dimension of `C` (Müger,
Theorem 1.2 (vi)). -/
theorem gaussSum_pivotalTwist_one (hC : IsFusion k C)
    (hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0) :
    gaussSum k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) 1 =
      PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) := by
  have hZ : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k hC hdim
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have h := isSplitSemisimple_out k hC
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  have h0 : ∀ i : SimpleClass C, 𝟙 i.out ≠ 0 := fun i => SimpleClass.id_out_ne_zero i
  rw [gaussSum, if_pos (isModular_pivotalTwist k hC hdim).1]
  refine gaussSum_pivotalTwist_one_eq_of_scalarTrace k hZ hunit h h0 _ fun i => ?_
  refine scalarTrace_pivotalTwist_hom_app_induction k hunit h i.out _ ?_
  have : Module.Finite k (i.out ⟶ 𝟙_ C) := IsLocallyFinite.finite_hom _ _
  rw [CenterInduction.leftTrace_rightPartialTrace_sigma
      (fun j : SimpleClass C => ((j.out)ᘁ : C)) i.out ((i.out)ᘁ : C) h _ h0
      (CenterInduction.matesAgree_inj _ i.out) (CenterInduction.matesAgree_prj _ i.out)
      (fun j => PivotalCategoryB.scalarDim k j.out)
      (fun j => PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hunit j.out),
    sum_smul_leftTrace_id k _ hunit]
  unfold PivotalCategoryB.categoryDim
  rw [finsum_eq_sum_of_fintype]

/-- **The Gauss sum `τ⁻` of the Drinfeld centre of a spherical fusion category.** Let `C` be a
spherical fusion category of nonzero dimension over an algebraically closed field. The Gauss
sum `∑ θ_Y⁻¹ d(Y)²` of the Drinfeld centre of `C`, over the classes of its simple objects and
for the twist of the pivotal structure inherited from `C`, is the dimension of `C` (Müger,
Theorem 1.2 (vi)). -/
theorem gaussSum_pivotalTwist_neg_one (hC : IsFusion k C)
    (hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0) :
    gaussSum k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) (-1) =
      PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) := by
  have hZ : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k hC hdim
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have h := isSplitSemisimple_out k hC
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  have h0 : ∀ i : SimpleClass C, 𝟙 i.out ≠ 0 := fun i => SimpleClass.id_out_ne_zero i
  rw [gaussSum, if_pos (isModular_pivotalTwist k hC hdim).1]
  refine gaussSum_pivotalTwist_neg_one_eq_of_scalarTrace k hZ hunit h h0 _ fun i => ?_
  refine scalarTrace_pivotalTwist_inv_app_induction k hunit h i.out _ ?_
  have : Module.Finite k (𝟙_ C ⟶ ((i.out)ᘁ : C)) := IsLocallyFinite.finite_hom _ _
  rw [CenterInduction.rightTrace_leftPartialTrace_tau
      (fun j : SimpleClass C => ((j.out)ᘁ : C)) i.out ((i.out)ᘁ : C) h _ h0
      (CenterInduction.matesAgree_inj _ i.out) (CenterInduction.matesAgree_prj _ i.out)
      (fun j => PivotalCategoryB.scalarDim k j.out)
      (fun j => PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hunit j.out),
    sum_smul_leftTrace_id k _ hunit,
    finrank_unit_hom_eq_finrank_hom_unit k i.out ((i.out)ᘁ : C)]
  unfold PivotalCategoryB.categoryDim
  rw [finsum_eq_sum_of_fintype]

end GaussValue

end DrinfeldCenter

end TensorCat
