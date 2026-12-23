/-
A selected endomorphism gives a unit which meets the counit.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.EvaluationDual
import Canon.FusionFieldTheory.Proofs.Boundary.RegularSelectedLoops
import Canon.FusionFieldTheory.Proofs.Boundary.UnitCounitValue
import Canon.Lemmas.FusionFieldTheory.Boundary.ProductInvertible
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.SimpleBasis
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndProduct
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# The witness of a selected endomorphism

Let `c` be left and right adjoint to the evaluation and let an invertible endomorphism `j` of `c`
have a non-zero transformation into an endomorphism `Y`. Such a transformation is a split
monomorphism, and so are the transformations it induces on composites with the evaluation. So the
values of the composites of a unit, `Y` and a counit are at least those at `j`, which are
non-zero for some adjunction's unit.

* `FusionFieldTheory.Boundary.exists_valueFunctor`: the values as a functor.
* `FusionFieldTheory.Boundary.finrank_value_le`: values grow along split monomorphisms.
* `FusionFieldTheory.Boundary.isSplitMono_of_ne_zero`: non-zero transformations split.
* `FusionFieldTheory.Boundary.exists_adjunction_value_self`: values of invertible endomorphisms.
* `FusionFieldTheory.Boundary.exists_transposed_halves`: a cell and a closing cell as two halves.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat TensorCat.FinBimodCat
open scoped Bicategory CategoryTheory.MonoidalCategory.MonoidalRightAction

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁

variable {k : Type} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  (R : Dualizable.TCReading k B)

/-- **Values.** Between a unit and a counit the values of the endomorphisms of `c` are the
objects of one additive functor. -/
theorem exists_valueFunctor [PerfectField k] {E : FinTensorCat.{0, 0, 1} k}
    {c : FinBimodCat k (vect k) E} {e : FinBimodCat k E (vect k)}
    (η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one e) (ε : R.one c ≫ R.one e ⟶ 𝟙 (R.pt (vect k))) :
    ∃ S : (c ⟶ c) ⥤ FGModuleCat.{0} k,
      (∀ {X Y : c ⟶ c} (α β : X ⟶ Y), S.map (α + β) = S.map α + S.map β) ∧
      ∀ (X : c ⟶ c) (f : regular (vect k) ⟶ regular (vect k)),
        η ≫ R.two X ▷ R.one e ≫ ε = (R.unit _).inv ≫ R.two f ≫ (R.unit _).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) =
            finrank k (S.obj X) := by
  obtain ⟨Q, ⟨cQ⟩⟩ := FinBimodCat.exists_composite c e
  obtain ⟨τ, hτ⟩ := R.exists_two ((R.unit _).hom ≫ η ≫ (R.comp cQ).hom)
  obtain ⟨L, hL⟩ := R.exists_two ((R.comp cQ).inv ≫ ε ≫ (R.unit _).inv)
  let X₀ := τ.toFunctor.obj (𝟙_ (FGModuleCat.{0} k))
  let S : (c ⟶ c) ⥤ (regular (vect k)).carrier :=
    { obj := fun X => L.toFunctor.obj ((cQ.endProd X (𝟙 e)).toFunctor.obj X₀)
      map := fun α => L.toFunctor.map ((cQ.endProdMap α (𝟙 (𝟙 e))).1.app X₀)
      map_id := fun X => by
        rw [cQ.endProdMap_id]
        exact L.toFunctor.map_id _
      map_comp := fun α β => by
        rw [← L.toFunctor.map_comp, ← comp₂_val_app, ← cQ.endProdMap_comp, Category.id_comp] }
  refine ⟨S, fun {X Y} α β => ?_, fun X f hf => ?_⟩
  · have := L.isRightExactLinear.1
    change L.toFunctor.map _ = _
    rw [cQ.endProdMap_add_left, add₂_val_app, L.toFunctor.map_add]
    rfl
  have h := R.comp_natural ⟨cQ.endProdIso X (𝟙 e), cQ.isInducedIso_endProdIso X (𝟙 e)⟩
  rw [R.two_id, Bicategory.whiskerLeft_id, Category.comp_id] at h
  have key : η ≫ R.two X ▷ R.one e ≫ ε =
      (R.unit _).inv ≫ R.two (τ ≫ cQ.endProd X (𝟙 e) ≫ L) ≫ (R.unit _).hom := by
    simp [R.two_comp, hτ, hL, ← reassoc_of% h]
  rw [key, cancel_epi, cancel_mono] at hf
  obtain ⟨i⟩ := R.two_eq_iff.1 hf
  exact (fgModuleCat_nonempty_iso_iff_finrank_eq _ _).1
    ⟨((evalUnit (regular (vect k))).mapIso i).symm⟩

/-- **Values grow.** Between a unit and a counit the values at a retract are at most those at the
whole. -/
theorem finrank_value_le [PerfectField k] {E : FinTensorCat.{0, 0, 1} k}
    {c : FinBimodCat k (vect k) E} {e : FinBimodCat k E (vect k)}
    (η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one e) (ε : R.one c ≫ R.one e ⟶ 𝟙 (R.pt (vect k)))
    {j Y : c ⟶ c} (σ : j ⟶ Y) [IsSplitMono σ]
    {f g : regular (vect k) ⟶ regular (vect k)}
    (hf : η ≫ R.two j ▷ R.one e ≫ ε = (R.unit _).inv ≫ R.two f ≫ (R.unit _).hom)
    (hg : η ≫ R.two Y ▷ R.one e ≫ ε = (R.unit _).inv ≫ R.two g ≫ (R.unit _).hom) :
    finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≤
      finrank k ((show FGModuleCat.{0} k from g.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) := by
  obtain ⟨S, -, hS⟩ := exists_valueFunctor R η ε
  rw [hS j f hf, hS Y g hg]
  refine LinearMap.finrank_le_finrank_of_injective (f := (S.map σ).hom.hom) fun x y h => ?_
  have := congrArg (fun t => t.hom.hom)
    (show S.map σ ≫ S.map (retraction σ) = 𝟙 _ by rw [← S.map_comp, IsSplitMono.id, S.map_id])
  exact (LinearMap.congr_fun this x).symm.trans
    ((congrArg (S.map (retraction σ)).hom.hom h).trans (LinearMap.congr_fun this y))

variable {G : Type} [Group G] [Finite G] [PerfectField k]
  {ω : groupCohomology.mulCocycles₃ G kˣ} [IsSemisimple (VecG.finTensorCat k ω).carrier]
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {c : FinBimodCat k (vect k) E}

include P in
/-- A non-zero transformation out of an invertible endomorphism of `c` is a split monomorphism. -/
theorem isSplitMono_of_ne_zero (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (hC : ∀ S : (VecG.finTensorCat k ω).carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (adj : R.one c ⊣ R.one P.evaluation) {j j' Y : c ⟶ c} (h : Nonempty (j ≫ j' ≅ 𝟙 c))
    (h' : Nonempty (j' ≫ j ≅ 𝟙 c)) {σ : j ⟶ Y} (hσ : σ ≠ 0) : IsSplitMono σ := by
  obtain ⟨hcs, o, hgen, hne, hend, hc⟩ := exists_generator_of_adjunction P R hE hs hC adj
  have : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  have : HasFiniteBiproducts c.carrier := by
    obtain ⟨ab, hab⟩ := c.isFiniteAbelian.abelian
    have key : ∀ (Q : Preadditive c.carrier), ab.toPreadditive = Q →
        letI := Q; HasFiniteBiproducts c.carrier := fun Q hQ => by
      subst hQ
      exact @Abelian.hasFiniteBiproducts _ _ ab
    exact key _ hab
  obtain ⟨F, _, _, hF⟩ := exists_lineFunctor P hgen hne hend hc
  have : Simple o := by
    obtain ⟨a, ⟨i⟩, -⟩ := hc 1
    have := simple_generator_pair P F hF hc a 1
    exact Simple.of_iso i.symm
  have := simple_obj_of_inverse j j' h h' o
  have hσo : σ.1.app o ≠ 0 := fun h0 => hσ (BimoduleFunctor.hom_ext (NatTrans.ext
    (funext fun X => eq_zero_of_app hgen σ h0 X)))
  have : Mono σ := Preadditive.mono_of_cancel_zero σ fun {Z} y hy => by
    have := mono_of_nonzero_from_simple hσo
    have hy₀ : y.1.app o = 0 :=
      zero_of_comp_mono (σ.1.app o) (congrArg (fun t => t.1.app o) hy)
    exact BimoduleFunctor.hom_ext (NatTrans.ext (funext fun X => eq_zero_of_app hgen y hy₀ X))
  have := Dualizable.splitMonoCategory_hom (M := c) (N := c) FinTensorCat.isSeparable_vect hE
  exact SplitMonoCategory.isSplitMono_of_mono σ

/-- **An invertible endomorphism has a value.** The unit of some adjunction with the evaluation,
followed by it and a counit of the evaluation, is a functor with non-zero value. -/
theorem exists_adjunction_value_self (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (hC : ∀ S : (VecG.finTensorCat k ω).carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (adj : R.one c ⊣ R.one P.evaluation) (adj' : R.one P.evaluation ⊣ R.one c)
    {j j' : c ⟶ c} (h : Nonempty (j ≫ j' ≅ 𝟙 c)) (h' : Nonempty (j' ≫ j ≅ 𝟙 c)) :
    ∃ (adj₁ : R.one c ⊣ R.one P.evaluation) (f₀ : regular (vect k) ⟶ regular (vect k)),
      adj₁.unit ≫ R.two j ▷ R.one P.evaluation ≫ adj'.counit =
          (R.unit (vect k)).inv ≫ R.two f₀ ≫ (R.unit (vect k)).hom ∧
        finrank k ((show FGModuleCat.{0} k from
          f₀.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≠ 0 := by
  have := simple_unit_vecG (k := k) ω
  obtain ⟨i, f₀, hi, hne₀⟩ := exists_value_ne_zero P R hE hs hC adj adj'
  have : IsIso (R.two j) := (R.isIso_two_iff j).2 ⟨j', h, h'⟩
  exact ⟨Canon.BicatAdjunction.ofIsoLeft adj (i ≪≫ (asIso (R.two j)).symm), f₀,
    by simp [Canon.BicatAdjunction.ofIsoLeft, ← hi], hne₀⟩

omit [PerfectField k] [IsSemisimple (VecG.finTensorCat k ω).carrier] in
/-- A cell out of `c` and a cell closing its target with the evaluation are read from two halves
between `c` and a boundary isomorphic to that target, the second transposed along a counit. -/
theorem exists_transposed_halves {N : FinBimodCat k (vect k) E}
    (adj' : R.one P.evaluation ⊣ R.one c) {X : R.pt (vect k) ⟶ R.pt E} (φ : R.one c ⟶ X)
    (ε : X ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))) (i : X ≅ R.one N) :
    ∃ (u : c ⟶ N) (u' : N ⟶ c), R.two u = φ ≫ i.hom ∧
      R.two u' ▷ R.one P.evaluation ≫ adj'.counit = i.inv ▷ R.one P.evaluation ≫ ε := by
  obtain ⟨u, hu⟩ := R.exists_two (φ ≫ i.hom)
  obtain ⟨u', hu'⟩ := R.exists_two
    (adj'.homEquiv₂ (i.inv ▷ R.one P.evaluation ≫ ε) ≫ (Bicategory.leftUnitor (R.one c)).hom)
  refine ⟨u, u', hu, ?_⟩
  rw [hu', ← adj'.homEquiv₂.symm_apply_apply (i.inv ▷ R.one P.evaluation ≫ ε),
    Equiv.apply_symm_apply, Bicategory.Adjunction.homEquiv₂_symm_apply]
  simp

end FusionFieldTheory.Boundary
