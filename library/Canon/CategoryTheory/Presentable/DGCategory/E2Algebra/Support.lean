import Canon.CategoryTheory.Presentable.DGCategory.Graded
import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Hochschild
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Shift.ShiftedHom

universe w v u

open CategoryTheory

open scoped TensorProduct

namespace PrimeSpectrum

variable {k A₁ A₂ A : Type u} [CommRing k] [CommRing A₁] [Algebra k A₁] [CommRing A₂]
  [Algebra k A₂] [CommRing A] [Algebra k A]

/-- The map `(p₁, p₂) : Spec(Ā'') → Spec(Ā₁) × Spec(Ā₂)` induced by `φ : Ā₁ ⊗ Ā₂ → Ā''`. Its
components are `Spec` of `φ` restricted to `Ā₁ ⊗ 1` and to `1 ⊗ Ā₂`. For a continuous functor
`F : C₁ → C₂`, viewed as an object of `C₁^∨ ⊗ C₂` acted on by `A₁^{op} ⊗ A₂`, the graded algebra
of `A₁^{op}` is `Ā₁`, so `p₁` lands in `Spec(Ā₁)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.5.8.
Catalogue: rt-con-support-data-continuous-functor-via-dual-category. -/
def tensorComponents (φ : A₁ ⊗[k] A₂ →ₐ[k] A) (x : PrimeSpectrum A) :
    PrimeSpectrum A₁ × PrimeSpectrum A₂ :=
  (comap (φ.comp (Algebra.TensorProduct.includeLeft : A₁ →ₐ[k] A₁ ⊗[k] A₂)).toRingHom x,
    comap (φ.comp (Algebra.TensorProduct.includeRight : A₂ →ₐ[k] A₁ ⊗[k] A₂)).toRingHom x)

/-- The support `Y ⊆ Spec(Ā)` for the action of `A = A₁ ⊗ A₂` on `C₁ ⊗ C₂`: the preimage of
`Y₁ × Y₂ ⊆ Spec(Ā₁) × Spec(Ā₂)` under the map induced by `φ : Ā₁ ⊗ Ā₂ → Ā`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.5.6.
Catalogue: rt-con-support-data-tensor-product-two-e2-actions. -/
def tensorSupport (φ : A₁ ⊗[k] A₂ →ₐ[k] A) (Y₁ : Set (PrimeSpectrum A₁))
    (Y₂ : Set (PrimeSpectrum A₂)) : Set (PrimeSpectrum A) :=
  {x | comap (φ.comp (Algebra.TensorProduct.includeLeft : A₁ →ₐ[k] A₁ ⊗[k] A₂)).toRingHom x ∈ Y₁ ∧
    comap (φ.comp (Algebra.TensorProduct.includeRight : A₂ →ₐ[k] A₁ ⊗[k] A₂)).toRingHom x ∈ Y₂}

end PrimeSpectrum

namespace CategoryTheory

variable {k : Type w} [Field k]

/-- A de-equivariantization `Vect ⊗_{Rep(𝔾_m)} C̃` of a graded category `C̃`, on compact
objects. It is a `k`-linear category with a `k`-linear functor `oblv : C̃ → C` that forgets the
weight, `oblv(k(n) ⊗ x) ≃ oblv(x)` (coherently with `k(0) ≃ k` and `k(m + n) ≃ k(n) ⊗ k(m)`), with
`Hom(oblv x, oblv y) ≃ ⊕ₙ Hom(x, k(n) ⊗ y)` through these isomorphisms, and every object a retract
of some `oblv x`. The carriers are the compact objects (the orbit-category shadow):
`homSum_bijective` fails for non-compact `x` such as `⊕ₙ k(n)`, where `Hom(oblv x, oblv k)` is
`∏ₙ k` and the sum is `⊕ₙ k`. These conditions determine the carrier only up to idempotent
completion (Morita equivalence): every de-equivariantization is equivalent to a full subcategory
of the Karoubi envelope of the orbit category `GmGradedCategory.orbit` containing it, and that
Karoubi envelope is itself one, not equivalent to the orbit category when the orbit category has
a non-split idempotent.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.3, unnumbered (A.5).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
structure GmGradedCategory.Deequivariantization (C : GmGradedCategory.{w, v, u} k) where
  /-- The underlying category. -/
  carrier : Type u
  [isCategory : Category.{v} carrier]
  [isPreadditive : Preadditive carrier]
  [isLinear : Linear k carrier]
  /-- The forgetful functor `oblv : C̃ → C`. -/
  oblv : C.carrier ⥤ carrier
  [oblv_additive : oblv.Additive]
  [oblv_linear : oblv.Linear k]
  /-- `oblv(k(n) ⊗ x) ≃ oblv(x)`. -/
  twist (n : ℤ) : shiftFunctor C.carrier ((0 : ℤ), n) ⋙ oblv ≅ oblv
  /-- `twist 0` is `oblv` of the unit isomorphism `k(0) ⊗ x ≃ x`. -/
  twist_zero (x : C.carrier) : (twist 0).hom.app x =
    oblv.map ((shiftFunctorZero' C.carrier ((0 : ℤ), (0 : ℤ)) rfl).hom.app x)
  /-- `twist (m + n)` is `twist n` followed by `twist m`, through `k(m + n) ≃ k(n) ⊗ k(m)`. -/
  twist_add (m n : ℤ) (x : C.carrier) : (twist (m + n)).hom.app x =
    oblv.map ((shiftFunctorAdd' C.carrier ((0 : ℤ), m) ((0 : ℤ), n) ((0 : ℤ), m + n)
      (Prod.ext (add_zero 0) rfl)).hom.app x) ≫
      (twist n).hom.app ((shiftFunctor C.carrier ((0 : ℤ), m)).obj x) ≫ (twist m).hom.app x
  homSum_bijective (x y : C.carrier) : Function.Bijective
    (DirectSum.toModule k ℤ (oblv.obj x ⟶ oblv.obj y) fun n =>
      Linear.rightComp k (oblv.obj x) ((twist n).hom.app y) ∘ₗ oblv.mapLinearMap k)
  /-- Generation: every object is a retract of some `oblv x`. -/
  retract_oblv (X : carrier) :
    ∃ (x : C.carrier) (i : X ⟶ oblv.obj x) (r : oblv.obj x ⟶ X), i ≫ r = 𝟙 X

attribute [instance] GmGradedCategory.Deequivariantization.isCategory
  GmGradedCategory.Deequivariantization.isPreadditive
  GmGradedCategory.Deequivariantization.isLinear
  GmGradedCategory.Deequivariantization.oblv_additive
  GmGradedCategory.Deequivariantization.oblv_linear

namespace GmGradedCategory

variable (C : GmGradedCategory.{w, v, u} k)

/-- The objects of the orbit category of `C̃`, which are those of `C̃`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.3, unnumbered (A.5).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
structure Orbit where
  /-- The object of `C̃`. -/
  obj : C.carrier

namespace Orbit

variable {C}

/-- Composition in the orbit category, `k`-bilinear. For `f : x → k(a) ⊗ y` and
`g : y → k(b) ⊗ z` it is `f ≫ k(a) ⊗ g ≫ (k(a) ⊗ k(b) ≃ k(b + a)) : x → k(b + a) ⊗ z`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.3, unnumbered (A.5).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
noncomputable def comp (x y z : C.Orbit) :
    (DirectSum ℤ fun n => ShiftedHom x.obj y.obj ((0 : ℤ), n)) →ₗ[k]
      (DirectSum ℤ fun n => ShiftedHom y.obj z.obj ((0 : ℤ), n)) →ₗ[k]
        DirectSum ℤ fun n => ShiftedHom x.obj z.obj ((0 : ℤ), n) :=
  DirectSum.toModule k ℤ _ fun a => LinearMap.flip (DirectSum.toModule k ℤ _ fun b =>
    LinearMap.flip (LinearMap.mk₂ k
      (fun (f : ShiftedHom x.obj y.obj ((0 : ℤ), a)) (g : ShiftedHom y.obj z.obj ((0 : ℤ), b)) =>
        DirectSum.lof k ℤ (fun n => ShiftedHom x.obj z.obj ((0 : ℤ), n)) (b + a)
          (f.comp g (Prod.ext (add_zero 0) rfl)))
      (fun f f' g => by rw [ShiftedHom.add_comp, map_add])
      (fun r f g => by rw [ShiftedHom.smul_comp, map_smul])
      (fun f g g' => by rw [ShiftedHom.comp_add, map_add])
      (fun r f g => by rw [ShiftedHom.comp_smul, map_smul])))

end Orbit

/-- The orbit category of `C̃`: `Hom(x, y) = ⊕ₙ Hom(x, k(n) ⊗ y)`, identities in weight `0`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.3, unnumbered (A.5).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
noncomputable instance : Category.{v} C.Orbit where
  Hom x y := DirectSum ℤ fun n => ShiftedHom x.obj y.obj ((0 : ℤ), n)
  id x := DirectSum.lof k ℤ _ 0 (ShiftedHom.mk₀ ((0 : ℤ), (0 : ℤ)) rfl (𝟙 x.obj))
  comp {x y z} f g := Orbit.comp x y z f g
  id_comp {x y} f := by
    refine LinearMap.congr_fun (?_ : Orbit.comp x x y _ = LinearMap.id) f
    refine DirectSum.linearMap_ext k fun b => LinearMap.ext fun g => ?_
    have key : ∀ (c : ℤ) (hc : c = b) (p : ((0 : ℤ), b) + ((0 : ℤ), (0 : ℤ)) = ((0 : ℤ), c)),
        DirectSum.lof k ℤ (fun n => ShiftedHom x.obj y.obj ((0 : ℤ), n)) c
          ((ShiftedHom.mk₀ ((0 : ℤ), (0 : ℤ)) rfl (𝟙 x.obj)).comp g p) =
        DirectSum.lof k ℤ _ b g := by
      rintro c rfl p
      rw [ShiftedHom.mk₀_id_comp]
    simp only [LinearMap.comp_apply, Orbit.comp, DirectSum.toModule_lof, LinearMap.flip_apply,
      LinearMap.mk₂_apply, LinearMap.id_apply]
    exact key _ (add_zero b) _
  comp_id {x y} f := by
    refine LinearMap.congr_fun (?_ : (Orbit.comp x y y).flip _ = LinearMap.id) f
    refine DirectSum.linearMap_ext k fun a => LinearMap.ext fun g => ?_
    have key : ∀ (c : ℤ) (hc : c = a) (p : ((0 : ℤ), (0 : ℤ)) + ((0 : ℤ), a) = ((0 : ℤ), c)),
        DirectSum.lof k ℤ (fun n => ShiftedHom x.obj y.obj ((0 : ℤ), n)) c
          (g.comp (ShiftedHom.mk₀ ((0 : ℤ), (0 : ℤ)) rfl (𝟙 y.obj)) p) =
        DirectSum.lof k ℤ _ a g := by
      rintro c rfl p
      rw [ShiftedHom.comp_mk₀_id]
    simp only [LinearMap.comp_apply, Orbit.comp, DirectSum.toModule_lof, LinearMap.flip_apply,
      LinearMap.mk₂_apply, LinearMap.id_apply]
    exact key _ (zero_add a) _
  assoc {x y z t} f g h := by
    induction f using DirectSum.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
    | of a f =>
      induction g using DirectSum.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
      | of b g =>
        induction h using DirectSum.induction_on with
        | zero => simp only [map_zero]
        | add h h' hh hh' => simp only [map_add, hh, hh']
        | of c h =>
          simp only [← DirectSum.lof_eq_of k, Orbit.comp, DirectSum.toModule_lof,
            LinearMap.flip_apply, LinearMap.mk₂_apply]
          have key : ∀ (d : ℤ) (hd : d = c + b + a)
              (p : ((0 : ℤ), c) + ((0 : ℤ), b + a) = ((0 : ℤ), d)),
              DirectSum.lof k ℤ (fun n => ShiftedHom x.obj t.obj ((0 : ℤ), n)) d
                ((f.comp g (Prod.ext (add_zero 0) rfl)).comp h p) =
              DirectSum.lof k ℤ _ (c + b + a)
                (f.comp (g.comp h (Prod.ext (add_zero 0) rfl)) (Prod.ext (add_zero 0) rfl)) := by
            rintro d rfl p
            rw [ShiftedHom.comp_assoc _ _ _ _ _ (Prod.ext (by simp) rfl)]
          exact key _ (add_assoc c b a).symm _

/-- The orbit category is preadditive, with the sum of the direct sum.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.3, unnumbered (A.5).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
noncomputable instance : Preadditive C.Orbit where
  homGroup x y := inferInstanceAs (AddCommGroup (DirectSum ℤ fun n =>
    ShiftedHom x.obj y.obj ((0 : ℤ), n)))
  add_comp x y z f f' g := LinearMap.congr_fun ((Orbit.comp x y z).map_add f f') g
  comp_add x y z f g g' := (Orbit.comp x y z f).map_add g g'

/-- The orbit category is `k`-linear.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.3, unnumbered (A.5).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
noncomputable instance : Linear k C.Orbit where
  homModule x y := inferInstanceAs (Module k (DirectSum ℤ fun n =>
    ShiftedHom x.obj y.obj ((0 : ℤ), n)))
  smul_comp x y z r f g := LinearMap.congr_fun ((Orbit.comp x y z).map_smul r f) g
  comp_smul x y z f r g := (Orbit.comp x y z f).map_smul r g

/-- `oblv : C̃ → Vect ⊗_{Rep(𝔾_m)} C̃` into the orbit category, `f ↦ f` in weight `0`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.3, unnumbered (A.5).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
noncomputable def Orbit.oblv : C.carrier ⥤ C.Orbit where
  obj x := ⟨x⟩
  map f := DirectSum.lof k ℤ _ 0 (ShiftedHom.mk₀ ((0 : ℤ), (0 : ℤ)) rfl f)
  map_id _ := rfl
  map_comp {x y z} f g := by
    change _ = Orbit.comp _ _ _ _ _
    simp only [Orbit.comp, DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.mk₂_apply,
      ShiftedHom.mk₀_comp_mk₀]
    rfl

/-- `oblv(k(n) ⊗ x) ≃ oblv(x)` in the orbit category: the identity of `k(n) ⊗ x`, read
in weight `n`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.3, unnumbered (A.5).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
noncomputable def Orbit.twist (n : ℤ) :
    shiftFunctor C.carrier ((0 : ℤ), n) ⋙ Orbit.oblv C ≅ Orbit.oblv C :=
  NatIso.ofComponents (fun x =>
    { hom := DirectSum.lof k ℤ _ n (𝟙 ((shiftFunctor C.carrier ((0 : ℤ), n)).obj x))
      inv := DirectSum.lof k ℤ _ (-n) ((shiftFunctorCompIsoId C.carrier ((0 : ℤ), n) ((0 : ℤ), -n)
          (Prod.ext (add_zero 0) (add_neg_cancel n))).inv.app x)
      hom_inv_id := by
        have comp_lof : ∀ {X Y Z : C.Orbit} (a b : ℤ) (f : ShiftedHom X.obj Y.obj ((0 : ℤ), a))
            (g : ShiftedHom Y.obj Z.obj ((0 : ℤ), b)) {c : ℤ} (hc : b + a = c),
            Orbit.comp X Y Z (DirectSum.lof k ℤ _ a f) (DirectSum.lof k ℤ _ b g) =
              DirectSum.lof k ℤ (fun m => ShiftedHom X.obj Z.obj ((0 : ℤ), m)) c
                (f.comp g (Prod.ext (add_zero 0) hc)) := by
          rintro X Y Z a b f g c rfl
          simp only [Orbit.comp, DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.mk₂_apply]
        refine (comp_lof _ _ _ _ (neg_add_cancel n)).trans ?_
        refine congrArg (DirectSum.lof k ℤ _ 0) ?_
        dsimp only [ShiftedHom.comp, ShiftedHom.mk₀, Orbit.oblv, Functor.comp_obj]
        rw [shift_shiftFunctorCompIsoId_inv_app]
        simp only [Prod.mk_zero_zero, shiftFunctorCompIsoId, Iso.trans_inv, Iso.symm_inv,
          NatTrans.comp_app, Functor.id_obj, Functor.comp_obj, Category.assoc,
          Iso.hom_inv_id_app, Category.comp_id, Category.id_comp, shiftFunctorZero',
          eqToIso_refl, Iso.refl_trans]
      inv_hom_id := by
        have comp_lof : ∀ {X Y Z : C.Orbit} (a b : ℤ) (f : ShiftedHom X.obj Y.obj ((0 : ℤ), a))
            (g : ShiftedHom Y.obj Z.obj ((0 : ℤ), b)) {c : ℤ} (hc : b + a = c),
            Orbit.comp X Y Z (DirectSum.lof k ℤ _ a f) (DirectSum.lof k ℤ _ b g) =
              DirectSum.lof k ℤ (fun m => ShiftedHom X.obj Z.obj ((0 : ℤ), m)) c
                (f.comp g (Prod.ext (add_zero 0) hc)) := by
          rintro X Y Z a b f g c rfl
          simp only [Orbit.comp, DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.mk₂_apply]
        refine (comp_lof _ _ _ _ (add_neg_cancel n)).trans ?_
        refine congrArg (DirectSum.lof k ℤ _ 0) ?_
        dsimp only [ShiftedHom.comp, ShiftedHom.mk₀, Orbit.oblv, Functor.comp_obj]
        simp only [Prod.mk_zero_zero, shiftFunctorCompIsoId, Iso.trans_inv, Iso.symm_inv,
          NatTrans.comp_app, Functor.id_obj, Functor.comp_obj, Functor.map_id, Category.id_comp,
          Category.assoc, Iso.hom_inv_id_app, Category.comp_id, shiftFunctorZero', eqToIso_refl,
          Iso.refl_trans] })
    fun {x y} f => by
      have comp_lof : ∀ {X Y Z : C.Orbit} (a b : ℤ) (f : ShiftedHom X.obj Y.obj ((0 : ℤ), a))
          (g : ShiftedHom Y.obj Z.obj ((0 : ℤ), b)) {c : ℤ} (hc : b + a = c),
          Orbit.comp X Y Z (DirectSum.lof k ℤ _ a f) (DirectSum.lof k ℤ _ b g) =
            DirectSum.lof k ℤ (fun m => ShiftedHom X.obj Z.obj ((0 : ℤ), m)) c
              (f.comp g (Prod.ext (add_zero 0) hc)) := by
        rintro X Y Z a b f g c rfl
        simp only [Orbit.comp, DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.mk₂_apply]
      refine (comp_lof _ _ _ _ (add_zero n)).trans
        ((comp_lof _ _ _ _ (zero_add n)).trans ?_).symm
      refine congrArg (DirectSum.lof k ℤ _ n) ?_
      dsimp only [ShiftedHom.comp, ShiftedHom.mk₀, Orbit.oblv, Functor.comp_obj]
      simp only [Prod.mk_zero_zero, shiftFunctorZero', eqToIso_refl, Iso.refl_trans,
        Functor.map_comp, shiftFunctorAdd'_zero_add_inv_app, Functor.id_obj, Category.assoc,
        cancelIso, Category.comp_id, Category.id_comp, Functor.map_id,
        shiftFunctorAdd'_add_zero_inv_app, Iso.inv_hom_id_app]

/-- The canonical de-equivariantization of `C̃`, its orbit category: objects of `C̃`,
`Hom(x, y) = ⊕ₙ Hom(x, k(n) ⊗ y)`, composition through the shift's additivity isomorphisms.
It is the non-idempotent-completed model: the compact objects of `Vect ⊗_{Rep(𝔾_m)} C̃` are its
idempotent completion, so it agrees with them up to Morita equivalence (the same `Ind`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.3, unnumbered (A.5).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
noncomputable def orbit : C.Deequivariantization where
  carrier := C.Orbit
  oblv := Orbit.oblv C
  oblv_additive := ⟨fun {x y} f g => by
    change DirectSum.lof k ℤ _ 0 _ = DirectSum.lof k ℤ _ 0 _ + DirectSum.lof k ℤ _ 0 _
    rw [ShiftedHom.mk₀_add, map_add]
    rfl⟩
  oblv_linear := ⟨fun {x y} f r => by
    change DirectSum.lof k ℤ _ 0 _ = r • DirectSum.lof k ℤ _ 0 _
    rw [ShiftedHom.mk₀_smul, map_smul]
    rfl⟩
  twist := Orbit.twist C
  twist_zero x := by
    change DirectSum.lof k ℤ _ 0 _ = DirectSum.lof k ℤ _ 0 _
    refine congrArg (DirectSum.lof k ℤ _ 0) ?_
    dsimp only [ShiftedHom.mk₀, Orbit.oblv, Functor.comp_obj]
    simp only [Functor.id_obj, Iso.hom_inv_id_app]
  twist_add m n x := by
    have comp_lof : ∀ {X Y Z : C.Orbit} (a b : ℤ) (f : ShiftedHom X.obj Y.obj ((0 : ℤ), a))
        (g : ShiftedHom Y.obj Z.obj ((0 : ℤ), b)) {c : ℤ} (hc : b + a = c),
        Orbit.comp X Y Z (DirectSum.lof k ℤ _ a f) (DirectSum.lof k ℤ _ b g) =
          DirectSum.lof k ℤ (fun m => ShiftedHom X.obj Z.obj ((0 : ℤ), m)) c
            (f.comp g (Prod.ext (add_zero 0) hc)) := by
      rintro X Y Z a b f g c rfl
      simp only [Orbit.comp, DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.mk₂_apply]
    refine Eq.trans ?_ ((congrArg (Orbit.comp _ _ _ _) (comp_lof _ _ _ _ rfl)).trans
      (comp_lof _ _ _ _ (add_zero (m + n)))).symm
    refine congrArg (DirectSum.lof k ℤ _ (m + n)) ?_
    dsimp only [ShiftedHom.comp, ShiftedHom.mk₀, Orbit.oblv, Functor.comp_obj]
    simp only [Prod.mk_zero_zero, shiftFunctorZero', eqToIso_refl, Iso.refl_trans,
      Functor.map_id, Category.id_comp, shiftFunctorAdd'_add_zero_inv_app, NatTrans.naturality,
      Functor.id_obj, Functor.id_map, Category.assoc, Iso.inv_hom_id_app_assoc,
      Iso.hom_inv_id_app]
  homSum_bijective x y := by
    refine Function.bijective_iff_has_inverse.2
      ((fun hl => ⟨fun v => v, hl, fun v => hl v⟩) fun v => ?_)
    dsimp only
    induction v using DirectSum.induction_on with
    | zero => exact map_zero _
    | add v v' hv hv' => rw [map_add, hv, hv']; rfl
    | of n w =>
      have comp_lof : ∀ {X Y Z : C.Orbit} (a b : ℤ) (f : ShiftedHom X.obj Y.obj ((0 : ℤ), a))
          (g : ShiftedHom Y.obj Z.obj ((0 : ℤ), b)) {c : ℤ} (hc : b + a = c),
          Orbit.comp X Y Z (DirectSum.lof k ℤ _ a f) (DirectSum.lof k ℤ _ b g) =
            DirectSum.lof k ℤ (fun m => ShiftedHom X.obj Z.obj ((0 : ℤ), m)) c
              (f.comp g (Prod.ext (add_zero 0) hc)) := by
        rintro X Y Z a b f g c rfl
        simp only [Orbit.comp, DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.mk₂_apply]
      rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
      refine (comp_lof _ _ _ _ (add_zero n)).trans ?_
      refine congrArg (DirectSum.lof k ℤ _ n) ?_
      dsimp only [ShiftedHom.comp, ShiftedHom.mk₀, Orbit.oblv, Functor.comp_obj]
      simp only [Prod.mk_zero_zero, shiftFunctorZero', eqToIso_refl, Iso.refl_trans,
        Functor.map_id, shiftFunctorAdd'_add_zero_inv_app, Category.id_comp, Category.assoc,
        Iso.inv_hom_id_app, Functor.id_obj, Category.comp_id]
  retract_oblv X := ⟨X.obj, 𝟙 X, 𝟙 X, Category.id_comp _⟩

end GmGradedCategory

set_option linter.checkUnivs false in
/-- A DG category acted on by `𝔾_m`, an object of `𝔾_m-mod`. By Theorem A.1.5 it is
recorded by its invariants `C^{𝔾_m}` (a `Rep(𝔾_m)`-module) and its underlying category, a
de-equivariantization of `C^{𝔾_m}`. Both carriers are the compact objects (the orbit-category
shadow): the de-equivariantization law fails for non-compact objects such as `⊕ₙ k(n)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.3, unnumbered (A.5).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
structure GmCategory (k : Type w) [Field k] where
  /-- The invariants `C^{𝔾_m}`. -/
  invariants : GmGradedCategory.{w, v, u} k
  /-- The underlying category `C = Vect ⊗_{Rep(𝔾_m)} C^{𝔾_m}`. -/
  underlying : invariants.Deequivariantization

/-- The auto-equivalence (A.5) of `𝔾_m-mod`, `C ↦ C^shift`, induced through Theorem A.1.5 by
(A.4). The invariants of `C^shift` are `(C^{𝔾_m})^shift`, on which `k(n)[m]` acts as
`k(n)[m + 2n]` acted on `C^{𝔾_m}`. Its underlying category is the orbit category of
`(C^{𝔾_m})^shift`, in which `k(n)[2n]`, not `k(n)`, becomes trivial. So (A.5) does not commute
with the forgetful functor to underlying categories.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.3, unnumbered (A.5).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
noncomputable def GmCategory.shift (C : GmCategory.{w, v, u} k) : GmCategory.{w, v, u} k :=
  ⟨C.invariants.shift, GmGradedCategory.orbit C.invariants.shift⟩

/-- The inverse of (A.5), `C ↦ C^unshift`, induced by the inverse of (A.4): the invariants are
`(C^{𝔾_m})^unshift`, on which `k(n)[m]` acts as `k(n)[m - 2n]` acted on `C^{𝔾_m}`, and the
underlying category is the orbit category of those.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §A.2.3, unnumbered (A.5).
Catalogue: rt-con-induced-shift-grading-auto-equivalence-g-m-mod. -/
noncomputable def GmCategory.unshift (C : GmCategory.{w, v, u} k) : GmCategory.{w, v, u} k :=
  ⟨C.invariants.unshift, GmGradedCategory.orbit C.invariants.unshift⟩

end CategoryTheory
