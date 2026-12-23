/-
The label of the unit of an adjunction with the evaluation of a finite tensor category.
-/
import Canon.FusionFieldTheory.Proofs.Dualizable.ReadingReflect
import Canon.Lemmas.FusionFieldTheory.Dualizable.LevelOne
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects
import Canon.Lemmas.FusionFieldTheory.Separable.Composite
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndProduct
import Canon.Lemmas.TensorCat.ZeroAdjunction
import Canon.TensorCat.FinBimodEnd
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The unit of the evaluation is simple

Let the tensor unit of `C` be simple. An endofunctor of the evaluation of `C` kills no non-zero
object unless it is zero. In a reading, with `c` left adjoint to the evaluation and a semisimple
composite `Q` of the two, these endofunctors are the objects of `Q`, by their action on the object
of the unit, so that object is simple and every endomorphism of the label of the unit is zero or
invertible.

* `FusionFieldTheory.Boundary.isZero_obj_of_evaluation`: endofunctors of the evaluation.
* `FusionFieldTheory.Boundary.simple_unit_adjunction`: the object of the unit is simple.
* `FusionFieldTheory.Boundary.eq_zero_or_isIso_unit_adjunction`: endomorphisms of the label.
* `FusionFieldTheory.Boundary.exists_unit_label`: the label of the unit, for a separable product.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open scoped MonoidalLeftAction MonoidalRightAction Bicategory

universe w w₁ v₁ u₁

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}
  (P : FinTensorCat.Product C C.mop E)

/-- **An endofunctor of the evaluation is zero as soon as it kills a non-zero object**, the unit
of `C` being simple. -/
theorem isZero_obj_of_evaluation [Simple (𝟙_ C.carrier)] (b : P.evaluation ⟶ P.evaluation)
    {y : P.evaluation.carrier} (hy : ¬ IsZero y) (hby : IsZero (b.toFunctor.obj y))
    (x : P.evaluation.carrier) : IsZero (b.toFunctor.obj x) := by
  have hact : ∀ (p : C.carrier × C.mop.carrier) (m : P.evaluation.carrier),
      IsZero (b.toFunctor.obj m) →
        IsZero (b.toFunctor.obj ((p.1 ⊗ (m : C.carrier)) ⊗ p.2.unmop : C.carrier)) := fun p m hm =>
    (isZero_leftAction P.evaluation (P.functor.obj p) hm).of_iso
      ((b.toFunctor.mapIso (P.evaluationIso p m)).symm ≪≫
        (Functor.LeftLinear.μₗIso b.toFunctor (P.functor.obj p) m).symm)
  obtain ⟨r⟩ := C.rigid
  let y' : C.carrier := y
  let f : ((y'ᘁ ⊗ y') ⊗ 𝟙_ C.carrier : C.carrier) ⟶ 𝟙_ C.carrier :=
    (MonoidalCategoryStruct.rightUnitor _).hom ≫ ε_ y' (y'ᘁ)
  have hf : f ≠ 0 := fun h => hy ((IsZero.iff_id_eq_zero _).2 (show 𝟙 y' = 0 from by
    have h0 : ε_ y' (y'ᘁ) = 0 := by
      simpa [f, Limits.comp_zero] using congrArg ((MonoidalCategoryStruct.rightUnitor _).inv ≫ ·) h
    calc 𝟙 y' = 𝟙 _ ⊗≫ (η_ y' (y'ᘁ) ▷ y' ⊗≫ y' ◁ ε_ y' (y'ᘁ)) ⊗≫ 𝟙 _ := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = 0 := by rw [h0]; simp [monoidalComp]))
  let _ := IsLocallyFinite.toAbelian k C.carrier
  have : Epi f := epi_of_nonzero_to_simple hf
  have := b.isRightExactLinear.2.2
  have h1 : IsZero (b.toFunctor.obj (𝟙_ C.carrier : C.carrier)) := by
    have hs := hact (y'ᘁ, MonoidalOpposite.mop (𝟙_ C.carrier)) y hby
    let f' : @Quiver.Hom P.evaluation.carrier _ ((y'ᘁ ⊗ y') ⊗ 𝟙_ C.carrier : C.carrier)
        (𝟙_ C.carrier : C.carrier) := f
    have : Epi f' := ‹Epi f›
    have : Epi (b.toFunctor.map f') := b.toFunctor.map_epi f'
    exact IsZero.of_epi (b.toFunctor.map f') hs
  exact (hact (x, MonoidalOpposite.mop (𝟙_ C.carrier)) (𝟙_ C.carrier : C.carrier) h1).of_iso
    (b.toFunctor.mapIso (((MonoidalCategoryStruct.rightUnitor (C := C.carrier) x).symm ≪≫
      (MonoidalCategoryStruct.rightUnitor (C := C.carrier) _).symm : _ ≅ _)))

variable {A D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A D}

/-- Two bimodule functors with only zero values are isomorphic. -/
def isoOfIsZero {f g : M ⟶ M} (hf : ∀ m, IsZero (f.toFunctor.obj m))
    (hg : ∀ m, IsZero (g.toFunctor.obj m)) : f ≅ g where
  hom := homOfIsZeroRight f g hg
  inv := homOfIsZeroRight g f hf
  hom_inv_id := hom_eq_of_isZero_right hf _ _
  inv_hom_id := hom_eq_of_isZero_right hg _ _

/-- The components of an isomorphism of bimodule functors. -/
def isoApp {f g : M ⟶ M} (i : f ≅ g) (m : M.carrier) : f.toFunctor.obj m ≅ g.toFunctor.obj m where
  hom := i.hom.1.app m
  inv := i.inv.1.app m
  hom_inv_id := congrArg (fun t => t.1.app m) i.hom_inv_id
  inv_hom_id := congrArg (fun t => t.1.app m) i.inv_hom_id

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B)
  [Simple (𝟙_ C.carrier)] {c : FinBimodCat k (vect k) E} {Q : FinBimodCat k (vect k) (vect k)}
  (adj : R.one c ⊣ R.one P.evaluation) (cQ : Composite c P.evaluation Q) [IsSemisimple Q.carrier]
  (s : regular (vect k) ⟶ Q) (hs : R.two s = (R.unit _).hom ≫ adj.unit ≫ (R.comp cQ).hom)

include adj hs in
/-- **The object of the unit of an adjunction with the evaluation is simple**, the composite being
semisimple. -/
theorem simple_unit_adjunction : Simple (s.toFunctor.obj (𝟙_ (vect k).carrier)) := by
  let o : (vect k).carrier := 𝟙_ _
  let X : Q.carrier := s.toFunctor.obj o
  let H : (P.evaluation ⟶ P.evaluation) → (Q ⟶ Q) := fun g => cQ.endProd (𝟙 c) g
  let u : (R.one P.evaluation ⟶ R.one P.evaluation) → (𝟙 _ ⟶ R.one c ≫ R.one P.evaluation) :=
    fun φ => adj.unit ≫ R.one c ◁ φ
  have hu : Function.Bijective u := by
    let e : (R.one P.evaluation ⟶ R.one P.evaluation) ≃ (𝟙 _ ⟶ R.one c ≫ R.one P.evaluation) :=
      ((Bicategory.rightUnitor (R.one P.evaluation)).symm.homCongr (Iso.refl _)).trans
        adj.homEquiv₁.symm
    have : u = e := funext fun φ => by simp [u, e, Bicategory.Adjunction.homEquiv₁_symm_apply]
    exact this ▸ e.bijective
  have hnat : ∀ g, R.one c ◁ R.two g ≫ (R.comp cQ).hom = (R.comp cQ).hom ≫ R.two (H g) :=
    fun g => by
      have h := R.comp_natural
        (show cQ.IsInduced cQ (𝟙 c) g (H g) from (cQ.exists_endProd (𝟙 c) g).choose_spec)
      simpa [R.two_id] using h
  have hval : ∀ g, R.two (s ≫ H g) = (R.unit _).hom ≫ u (R.two g) ≫ (R.comp cQ).hom :=
    fun g => by simp [R.two_comp, hs, u, hnat]
  have := isEquivalence_evalUnit_vect Q
  have hinj : ∀ {g g'}, Nonempty ((H g).toFunctor.obj X ≅ (H g').toFunctor.obj X) →
      Nonempty (g ≅ g') := fun {g g'} ⟨i⟩ => R.two_eq_iff.1 (hu.1 (by
    have h := R.two_eq_iff.2 ⟨(evalUnit Q).preimageIso (X := s ≫ H g) (Y := s ≫ H g') i⟩
    rwa [hval, hval, cancel_epi, cancel_mono] at h))
  have hsurj : ∀ Y : Q.carrier, ∃ g, Nonempty ((H g).toFunctor.obj X ≅ Y) := fun Y => by
    obtain ⟨φ, hφ⟩ := hu.2
      ((R.unit _).inv ≫ R.two ((evalUnit Q).objPreimage Y) ≫ (R.comp cQ).inv)
    obtain ⟨g, rfl⟩ := R.exists_two φ
    obtain ⟨i⟩ := R.two_eq_iff.1 (show R.two (s ≫ H g) = R.two ((evalUnit Q).objPreimage Y) by
      simp [hval, hφ])
    exact ⟨g, ⟨(evalUnit Q).mapIso i ≪≫ (evalUnit Q).objObjPreimageIso Y⟩⟩
  have hmul : ∀ g b, Nonempty ((H (g ≫ b)).toFunctor.obj X ≅
      (H b).toFunctor.obj ((H g).toFunctor.obj X)) := fun g b => by
    obtain ⟨i⟩ := R.two_eq_iff.1 (show R.two (s ≫ H (g ≫ b)) = R.two ((s ≫ H g) ≫ H b) by
      rw [hval, R.two_comp (s ≫ H g), hval, R.two_comp g b]
      simp [u, hnat, reassoc_of% hnat])
    exact ⟨(evalUnit Q).mapIso i⟩
  have hH0 : ∀ (g) {Y : Q.carrier}, IsZero Y → IsZero ((H g).toFunctor.obj Y) := fun g Y hY =>
    have := (H g).isRightExactLinear.1
    (H g).toFunctor.map_isZero hY
  let z : P.evaluation ⟶ P.evaluation := toZero P.evaluation ≫ ofZero P.evaluation
  have hz : ∀ m, IsZero (z.toFunctor.obj m) := fun _ => isZero_zeroObject P.evaluation
  obtain ⟨g₀, ⟨i₀⟩⟩ := hsurj (zeroObject Q)
  have hg₀ : ∀ m, IsZero (g₀.toFunctor.obj m) := fun m => by
    obtain ⟨j⟩ := hinj (g := g₀ ≫ z) (g' := g₀) ⟨(hmul g₀ z).some ≪≫
      (hH0 z ((isZero_zeroObject Q).of_iso i₀)).iso (isZero_zeroObject Q) ≪≫ i₀.symm⟩
    exact (hz (g₀.toFunctor.obj m)).of_iso (isoApp j m).symm
  -- the zero functors are those whose object is zero
  have hiff : ∀ g, IsZero ((H g).toFunctor.obj X) ↔ ∀ m, IsZero (g.toFunctor.obj m) :=
    fun g => ⟨fun h m => (hg₀ m).of_iso (isoApp (hinj (g := g) (g' := g₀)
      ⟨h.iso (isZero_zeroObject Q) ≪≫ i₀.symm⟩).some m), fun h => by
      obtain ⟨j⟩ := R.two_eq_iff.1 (show R.two (s ≫ H g) = R.two (s ≫ H g₀) by
        rw [hval, hval, R.two_eq_iff.2 ⟨isoOfIsZero h hg₀⟩])
      exact (isZero_zeroObject Q).of_iso ((evalUnit Q).mapIso j ≪≫ i₀)⟩
  have hX : ¬ IsZero X := fun h => Simple.not_isZero (𝟙_ C.carrier)
    ((hiff (𝟙 P.evaluation)).1 (hH0 _ h) (𝟙_ C.carrier : C.carrier))
  let _ := IsLocallyFinite.toAbelian k Q.carrier
  obtain ⟨n, S, bc, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject X
  obtain ⟨j⟩ : Nonempty (Fin n) := by
    by_contra hn
    have := not_nonempty_iff.1 hn
    exact hX (((IsZero.iff_id_eq_zero _).2
      (hb.isColimit.hom_ext fun i => isEmptyElim i.as)).of_iso e)
  obtain ⟨b, ⟨ib⟩⟩ := hsurj (S j)
  have := hS j
  have : Simple ((H b).toFunctor.obj X) := Simple.of_iso ib
  have hbreflect : ∀ W : Q.carrier, IsZero ((H b).toFunctor.obj W) → IsZero W := fun W h => by
    obtain ⟨g, ⟨ig⟩⟩ := hsurj W
    refine ((hiff g).2 fun m => ?_).of_iso ig.symm
    by_contra hm
    exact Simple.not_isZero ((H b).toFunctor.obj X) ((hiff b).2 (isZero_obj_of_evaluation P b hm
      ((hiff (g ≫ b)).1 (h.of_iso ((hmul g b).some ≪≫ (H b).toFunctor.mapIso ig)) m)))
  have := (H b).isRightExactLinear.1
  have := (H b).isRightExactLinear.2.2
  refine ⟨fun {Y} f _ => ⟨fun _ h => ?_, fun hf => ?_⟩⟩
  · subst h
    exact hX (IsZero.of_epi (0 : Y ⟶ X) (IsZero.of_mono_zero Y X))
  have := IsSemisimple.isSplitMono_of_mono f
  by_cases hHf : (H b).toFunctor.map f = 0
  · refine absurd ((hbreflect Y ?_).eq_of_src f 0) hf
    exact IsZero.of_mono_eq_zero _ hHf
  have := isIso_of_mono_of_nonzero hHf
  have hπ : IsZero (cokernel f) := by
    refine hbreflect _ (IsZero.of_epi_eq_zero ((H b).toFunctor.map (cokernel.π f)) ?_)
    rw [← cancel_epi ((H b).toFunctor.map f), ← Functor.map_comp, cokernel.condition,
      Functor.map_zero, comp_zero]
  have : Epi f := Abelian.epi_of_cokernel_π_eq_zero f (hπ.eq_of_tgt (cokernel.π f) 0)
  exact isIso_of_mono_of_epi f

include adj hs in
/-- **The endomorphisms of the label of the unit are zero or invertible.** -/
theorem eq_zero_or_isIso_unit_adjunction (a : s ⟶ s) : a = 0 ∨ IsIso a := by
  have := simple_unit_adjunction P R adj cQ s hs
  have := isEquivalence_evalUnit_vect Q
  by_cases h : (evalUnit Q).map a = 0
  · exact Or.inl ((evalUnit Q).map_injective h)
  · let _ := IsLocallyFinite.toAbelian k Q.carrier
    have : IsIso ((evalUnit Q).map a) :=
      isIso_of_hom_simple (X := s.toFunctor.obj (𝟙_ (vect k).carrier))
        (Y := s.toFunctor.obj (𝟙_ (vect k).carrier)) h
    exact Or.inr (isIso_of_reflects_iso a (evalUnit Q))

omit [Simple (𝟙_ C.carrier)] [IsSemisimple Q.carrier] in
include adj in
/-- Over a separable product with scalar simples the composite of the evaluation and a left
adjoint is semisimple. -/
theorem isSemisimple_composite_evaluation [PerfectField k] [IsSemisimple C.carrier]
    (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (hC : ∀ S : C.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (cQ : Composite c P.evaluation Q) : IsSemisimple Q.carrier := by
  have hev : IsSemisimple P.evaluation.carrier := ‹IsSemisimple C.carrier›
  obtain ⟨N, hN, -, ⟨adj'⟩⟩ :=
    Dualizable.exists_swap_adjunctions_toVect R hE hs P.evaluation hC
  obtain ⟨e⟩ := R.nonempty_iso_iff.1
    ⟨((Bicategory.conjugateIsoEquiv adj adj').symm (Iso.refl _))⟩
  have : IsSemisimple c.carrier := Separable.isSemisimple_of_equivalence e
  exact Separable.isSemisimple_composite hE cQ

omit [IsSemisimple Q.carrier] in
/-- **The label of the unit of an adjunction with the evaluation**, over a separable product with
scalar simples: its endomorphisms are zero or invertible. -/
theorem exists_unit_label [PerfectField k] [IsSemisimple C.carrier]
    (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (hC : ∀ S : C.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (adj : R.one c ⊣ R.one P.evaluation) (cQ : Composite c P.evaluation Q) :
    ∃ s : regular (vect k) ⟶ Q, R.two s = (R.unit _).hom ≫ adj.unit ≫ (R.comp cQ).hom ∧
      ∀ a : s ⟶ s, a = 0 ∨ IsIso a := by
  have := isSemisimple_composite_evaluation P R adj hE hs hC cQ
  obtain ⟨s, hs'⟩ := R.exists_two ((R.unit _).hom ≫ adj.unit ≫ (R.comp cQ).hom)
  exact ⟨s, hs', eq_zero_or_isIso_unit_adjunction P R adj cQ s hs'⟩

end FusionFieldTheory.Boundary
