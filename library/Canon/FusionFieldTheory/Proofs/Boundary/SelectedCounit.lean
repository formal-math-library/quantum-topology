/-
The endomorphism of a counit moved by a symmetry of the circle.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedWitness
import Canon.FusionFieldTheory.Proofs.Boundary.UnitAdjoint

/-!
# The endomorphism of a moved counit

Let `ev` be left adjoint to `c`, with counit `ε'`, and let an invertible cell `θ` of `c ≫ ev` fix
the circle `V`. An endomorphism `l` of `c` whose functional `l ▷ ev ≫ ε'` is `θ` followed by that
of an invertible endomorphism has only split non-zero transformations out of it, and some cell
into `c ≫ ev` has non-zero value at `l` and value at most one at `V`. So such an `l` is the
selected endomorphism as soon as it has non-zero transformations fixed separately.

* `FusionFieldTheory.Boundary.isSplitMono_of_functor`: split transformations through a functor.
* `FusionFieldTheory.Boundary.eq_zero_or_isIso_comp`: endomorphisms beside an equivalence.
* `FusionFieldTheory.Boundary.nonempty_iso_of_counit_eq`: functionals determine endomorphisms.
* `FusionFieldTheory.Boundary.exists_cell_of_movedCounit`: **the moved counit.**
* `FusionFieldTheory.Boundary.movedCounit_eq_of_selected`: **the selected moved counit.**
-/

open CategoryTheory CategoryTheory.Limits Module TensorCat TensorCat.FinBimodCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁

/-- An object whose image under an additive functor which reflects isomorphism classes has only
zero or invertible endomorphisms has only split non-zero morphisms out of it, when monomorphisms
split. -/
theorem isSplitMono_of_functor {H H' : Type*} [Category H] [Category H'] [Preadditive H]
    [Preadditive H'] [HasKernels H] [SplitMonoCategory H] (T : H ⥤ H') [T.Additive]
    (hT : ∀ {X Y : H}, Nonempty (T.obj X ≅ T.obj Y) → Nonempty (X ≅ Y)) {l : H}
    (hl : ∀ a : T.obj l ⟶ T.obj l, a = 0 ∨ IsIso a) {Y : H} (τ : l ⟶ Y) (hτ : τ ≠ 0) :
    IsSplitMono τ := by
  have hz : IsZero (kernel (𝟙 l)) := (IsZero.iff_id_eq_zero _).2 <| by
    have : kernel.ι (𝟙 l) = 0 := by simpa using kernel.condition (𝟙 l)
    rw [← cancel_mono (kernel.ι (𝟙 l)), this]
    simp
  -- a subobject which becomes zero is zero
  have key : ∀ {K : H} (κ : K ⟶ l) [Mono κ], T.map κ = 0 → κ = 0 := fun {K} κ _ h => by
    have := SplitMonoCategory.isSplitMono_of_mono κ
    have hK : IsZero (T.obj K) := (IsZero.iff_id_eq_zero _).2 <| by
      rw [← T.map_id, ← IsSplitMono.id κ, T.map_comp, h, zero_comp]
    obtain ⟨i⟩ := hT (X := K) (Y := kernel (𝟙 l)) ⟨hK.iso (T.map_isZero hz)⟩
    exact (hz.of_iso i).eq_of_src _ _
  have := SplitMonoCategory.isSplitMono_of_mono (kernel.ι τ)
  let e := retraction (kernel.ι τ) ≫ kernel.ι τ
  have he : kernel.ι τ ≫ e = kernel.ι τ := by simp [e]
  suffices hι : kernel.ι τ = 0 by
    have : Mono τ := Preadditive.mono_of_cancel_zero τ fun g hg => by
      rw [← kernel.lift_ι τ g hg, hι, comp_zero]
    exact SplitMonoCategory.isSplitMono_of_mono τ
  rcases hl (T.map e) with h | h
  · refine key _ ?_
    rw [← he, T.map_comp, h, comp_zero]
  refine absurd ?_ hτ
  -- the kernel of an idempotent which becomes invertible is zero
  have hk : kernel.ι e = 0 := key _ <| by
    rw [← cancel_mono (T.map e), ← T.map_comp, kernel.condition, T.map_zero, zero_comp]
  have h1 : (𝟙 l - e) ≫ e = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, show e ≫ e = e by simp [e], sub_self]
  have h2 : 𝟙 l - e = 0 := by rw [← kernel.lift_ι e _ h1, hk, comp_zero]
  rw [← Category.id_comp τ, sub_eq_zero.1 h2]
  simp [e, kernel.condition]

/-- Composing with an equivalence keeps endomorphisms which are zero or invertible so. -/
theorem eq_zero_or_isIso_comp {B : Type*} [Bicategory B] {x y z : B}
    [HasZeroMorphisms (y ⟶ z)] [HasZeroMorphisms (x ⟶ z)] {a : x ⟶ y} {a' : y ⟶ x}
    (i : a ≫ a' ≅ 𝟙 x) (i' : a' ≫ a ≅ 𝟙 y) {L : y ⟶ z} (h : ∀ f : L ⟶ L, f = 0 ∨ IsIso f)
    (f : a ≫ L ⟶ a ≫ L) : f = 0 ∨ IsIso f := by
  let e : (y ⟶ z) ≌ (x ⟶ z) := CategoryTheory.Equivalence.mk (Bicategory.precomp z a)
    (Bicategory.precomp z a')
    ((Bicategory.leftUnitorNatIso y z).symm ≪≫
      (Bicategory.precomposing y y z).mapIso i'.symm ≪≫ Bicategory.associatorNatIsoRight a' a z)
    ((Bicategory.associatorNatIsoRight a a' z).symm ≪≫
      (Bicategory.precomposing x x z).mapIso i ≪≫ Bicategory.leftUnitorNatIso x z)
  refine eq_zero_or_isIso_of_equiv (e.fullyFaithfulFunctor.homEquiv.symm) (fun t => ?_) h f
  obtain ⟨s, rfl⟩ := e.fullyFaithfulFunctor.homEquiv.surjective t
  rw [Equiv.symm_apply_apply]
  exact ⟨fun hs => (isIso_iff_of_reflects_iso s e.functor).1 hs,
    fun hs => (isIso_iff_of_reflects_iso s e.functor).2 hs⟩

variable {k : Type} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B)
  {E : FinTensorCat.{0, 0, 1} k} {c : FinBimodCat k (vect k) E} {e : FinBimodCat k E (vect k)}

/-- Endomorphisms with the same functional, transposed along a counit, are isomorphic. -/
theorem nonempty_iso_of_counit_eq (adj' : R.one e ⊣ R.one c) {X Y : c ⟶ c}
    (h : R.two X ▷ R.one e ≫ adj'.counit = R.two Y ▷ R.one e ≫ adj'.counit) :
    Nonempty (X ≅ Y) := by
  have hsymm : ∀ Z : c ⟶ c, adj'.homEquiv₂.symm (R.two Z ≫ (λ_ (R.one c)).inv) =
      R.two Z ▷ R.one e ≫ adj'.counit := fun Z => by
    simp [Bicategory.Adjunction.homEquiv₂_symm_apply]
  rw [← hsymm, ← hsymm, Equiv.apply_eq_iff_eq, cancel_mono] at h
  exact R.two_eq_iff.1 h

variable {G : Type} [Group G] [Finite G] [PerfectField k]
  {ω : groupCohomology.mulCocycles₃ G kˣ} [IsSemisimple (VecG.finTensorCat k ω).carrier]
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)

/-- **The moved counit.** If the functional of `l` is an invertible cell `θ` fixing the circle
followed by that of an invertible endomorphism, then non-zero transformations out of `l` split and
some cell into `c ≫ ev` has non-zero value at `l` and value at most one at the circle, when every
adjunction with non-zero value there has value one. -/
theorem exists_cell_of_movedCounit (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (hC : ∀ S : (VecG.finTensorCat k ω).carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (adj : R.one c ⊣ R.one P.evaluation) (adj' : R.one P.evaluation ⊣ R.one c)
    {V : R.one c ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))}
    (hone : ∀ adj₁ : R.one c ⊣ R.one P.evaluation,
      (∀ f : regular (vect k) ⟶ regular (vect k),
        adj₁.unit ≫ V = (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
      adj₁.unit ≫ V = 𝟙 _)
    (θ : R.one c ≫ R.one P.evaluation ⟶ R.one c ≫ R.one P.evaluation) [IsIso θ]
    (hθ : θ ≫ V = V) {m m' l : c ⟶ c} (h : Nonempty (m ≫ m' ≅ 𝟙 c))
    (h' : Nonempty (m' ≫ m ≅ 𝟙 c))
    (hl : R.two l ▷ R.one P.evaluation ≫ adj'.counit =
      θ ≫ R.two m ▷ R.one P.evaluation ≫ adj'.counit) :
    (∀ {Y : c ⟶ c} (τ : l ⟶ Y), τ ≠ 0 → IsSplitMono τ) ∧
      ∃ η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one P.evaluation,
        (∀ f : regular (vect k) ⟶ regular (vect k),
          η ≫ R.two l ▷ R.one P.evaluation ≫ adj'.counit =
              (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
            finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
              (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) ∧
        ∀ f : regular (vect k) ⟶ regular (vect k),
          η ≫ V = (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
            finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
              (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≤ 1 := by
  have hrank : ∀ {f f' : regular (vect k) ⟶ regular (vect k)}, R.two f = R.two f' →
      finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
        (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) =
      finrank k ((show FGModuleCat.{0} k from f'.toFunctor.obj
        (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) := fun {f f'} hf =>
    (fgModuleCat_nonempty_iso_iff_finrank_eq _ _).1
      ⟨(evalUnit (regular (vect k))).mapIso (R.two_eq_iff.1 hf).some⟩
  refine ⟨?_, ?_⟩
  · -- the functional as a functor
    obtain ⟨Q, ⟨cQ⟩⟩ := FinBimodCat.exists_composite c P.evaluation
    have := simple_unit_vecG (k := k) ω
    obtain ⟨L, hL⟩ := R.exists_two
      ((R.comp cQ).inv ≫ adj'.counit ≫ (R.unit (vect k)).inv)
    let T : (c ⟶ c) ⥤ (Q ⟶ regular (vect k)) :=
      { obj := fun X => cQ.endProd X (𝟙 P.evaluation) ≫ L
        map := fun α => cQ.endProdMap α (𝟙 (𝟙 P.evaluation)) ▷ L
        map_id := fun X => by rw [cQ.endProdMap_id, Bicategory.id_whiskerRight]
        map_comp := fun α β => by
          rw [← Bicategory.comp_whiskerRight, ← cQ.endProdMap_comp, Category.id_comp] }
    have : T.Additive := ⟨fun {X Y α β} => by
      change cQ.endProdMap (α + β) (𝟙 (𝟙 P.evaluation)) ▷ L = _
      rw [cQ.endProdMap_add_left]
      have := L.isRightExactLinear.1
      exact BimoduleFunctor.hom_ext (NatTrans.ext (funext fun x => L.toFunctor.map_add))⟩
    have hT : ∀ X : c ⟶ c, R.two (T.obj X) = (R.comp cQ).inv ≫
        (R.two X ▷ R.one P.evaluation ≫ adj'.counit) ≫ (R.unit (vect k)).inv := fun X => by
      have hn := R.comp_natural
        ⟨cQ.endProdIso X (𝟙 P.evaluation), cQ.isInducedIso_endProdIso X (𝟙 P.evaluation)⟩
      rw [R.two_id, Bicategory.whiskerLeft_id, Category.comp_id] at hn
      have hn' : R.two X ▷ R.one P.evaluation =
          (R.comp cQ).hom ≫ R.two (cQ.endProd X (𝟙 P.evaluation)) ≫ (R.comp cQ).inv := by
        rw [← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id]
      simp [T, R.two_comp, hL, hn']
    have hcounit : adj'.counit = (R.comp cQ).hom ≫ R.two L ≫ (R.unit (vect k)).hom := by simp [hL]
    -- the functional of `m` is the label of a counit
    have hm : IsIso (R.two m) := (R.isIso_two_iff m).2 ⟨m', h, h'⟩
    let adjm : R.one P.evaluation ⊣ R.one c :=
      Canon.BicatAdjunction.ofIsoRight adj' (asIso (R.two m)).symm
    have hmc : adjm.counit = (R.comp cQ).hom ≫ R.two (T.obj m) ≫ (R.unit (vect k)).hom := by
      simp [adjm, Canon.BicatAdjunction.ofIsoRight, hT]
    obtain ⟨adj₀, s₀, hs₀, ⟨aL⟩⟩ := exists_unit_adjunction P R hE hs hC cQ adjm hmc
    have := isSemisimple_composite_evaluation P R adj hE hs hC cQ
    have hm₀ : ∀ b : T.obj m ⟶ T.obj m, b = 0 ∨ IsIso b :=
      eq_zero_or_isIso_of_equiv (Bicategory.conjugateEquiv aL aL)
        (fun b => ⟨fun _ => inferInstance, fun H => by
          have := (Bicategory.conjugateEquiv aL aL).symm_apply_apply b
          rw [← this]; infer_instance⟩)
        (eq_zero_or_isIso_unit_adjunction P R adj₀ cQ s₀ hs₀)
    -- so is that of `l`, beside an equivalence
    obtain ⟨a, ha⟩ := R.exists_two ((R.comp cQ).inv ≫ θ ≫ (R.comp cQ).hom)
    obtain ⟨a', ⟨i⟩, ⟨i'⟩⟩ := (R.isIso_two_iff a).1 (ha ▸ inferInstance)
    obtain ⟨il⟩ : Nonempty (T.obj l ≅ a ≫ T.obj m) := R.two_eq_iff.1 (by
      rw [hT, R.two_comp, hT, ha, hl]
      simp)
    have hl₀ : ∀ b : T.obj l ⟶ T.obj l, b = 0 ∨ IsIso b :=
      eq_zero_or_isIso_of_equiv (il.homCongr il)
        (fun b => ⟨fun _ => by simp only [Iso.homCongr_apply]; infer_instance, fun H => by
          simpa using H⟩)
        (eq_zero_or_isIso_comp i i' hm₀)
    have hQ' : ∀ {X Y : c ⟶ c}, Nonempty (T.obj X ≅ T.obj Y) → Nonempty (X ≅ Y) := fun hi =>
      nonempty_iso_of_counit_eq R adj' (by
        have := R.two_eq_iff.2 hi
        simpa [hT] using this)
    have : IsSemisimple c.carrier := by
      obtain ⟨hcs, -⟩ := exists_generator_of_adjunction P R hE hs hC adj
      exact hcs
    have := Dualizable.hasKernels_hom (M := c) (N := c) FinTensorCat.isSeparable_vect hE
    have := Dualizable.splitMonoCategory_hom (M := c) (N := c) FinTensorCat.isSeparable_vect hE
    exact fun {Y} τ hτ => isSplitMono_of_functor T hQ' hl₀ τ hτ
  · obtain ⟨adj₁, f₀, h₀, hne₀⟩ := exists_adjunction_value_self R P hE hs hC adj adj' h h'
    refine ⟨adj₁.unit ≫ inv θ, fun f hf => ?_, fun f hf => ?_⟩
    · rw [Category.assoc, hl, IsIso.inv_hom_id_assoc, h₀, cancel_epi, cancel_mono] at hf
      exact hrank hf ▸ hne₀
    rw [Category.assoc, (IsIso.inv_comp_eq θ).2 hθ.symm] at hf
    by_contra hgt
    push Not at hgt
    have hid := hone adj₁ fun f' hf' => by
      rw [hf, cancel_epi, cancel_mono] at hf'
      rw [← hrank hf']
      omega
    have hf₁ : R.two f = R.two (𝟙 (regular (vect k))) := by
      rw [hid] at hf
      rw [R.two_id, ← cancel_epi (R.unit (vect k)).inv, ← cancel_mono (R.unit (vect k)).hom,
        Category.assoc, ← hf]
      simp
    have h1 : finrank k ((show FGModuleCat.{0} k from
        BimoduleFunctor.toFunctor (𝟙 (regular (vect k))) |>.obj
          (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) = 1 := Module.finrank_self k
    rw [hrank hf₁, h1] at hgt
    omega

/-- **The selected moved counit.** Let `j` be the only endomorphism with property `Fixed` among
those with split transformations, non-zero value at some cell and value at most one there at the
circle `V`. If the endomorphism of a counit moved by a symmetry of `V` has that property, the
moved counit is the functional of `j`. -/
theorem movedCounit_eq_of_selected (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (hC : ∀ S : (VecG.finTensorCat k ω).carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (adj : R.one c ⊣ R.one P.evaluation) (adj' : R.one P.evaluation ⊣ R.one c)
    {V : R.one c ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))}
    (hone : ∀ adj₁ : R.one c ⊣ R.one P.evaluation,
      (∀ f : regular (vect k) ⟶ regular (vect k),
        adj₁.unit ≫ V = (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
      adj₁.unit ≫ V = 𝟙 _)
    {Fixed : (c ⟶ c) → Prop} {j : c ⟶ c}
    (huniq : ∀ (l : c ⟶ c) (η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one P.evaluation),
      (∀ {Y : c ⟶ c} (τ : l ⟶ Y), τ ≠ 0 → IsSplitMono τ) →
      (∀ f : regular (vect k) ⟶ regular (vect k),
        η ≫ R.two l ▷ R.one P.evaluation ≫ adj'.counit =
            (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
      (∀ f : regular (vect k) ⟶ regular (vect k),
        η ≫ V = (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≤ 1) →
      Fixed l → Nonempty (l ≅ j))
    (θ : R.one c ≫ R.one P.evaluation ⟶ R.one c ≫ R.one P.evaluation) [IsIso θ]
    (hθ : θ ≫ V = V) {m m' : c ⟶ c} (h : Nonempty (m ≫ m' ≅ 𝟙 c))
    (h' : Nonempty (m' ≫ m ≅ 𝟙 c))
    (hfix : ∀ l : c ⟶ c, R.two l ▷ R.one P.evaluation ≫ adj'.counit =
      θ ≫ R.two m ▷ R.one P.evaluation ≫ adj'.counit → Fixed l) :
    θ ≫ R.two m ▷ R.one P.evaluation ≫ adj'.counit =
      R.two j ▷ R.one P.evaluation ≫ adj'.counit := by
  obtain ⟨l, hl⟩ := R.exists_two (adj'.homEquiv₂
    (θ ≫ R.two m ▷ R.one P.evaluation ≫ adj'.counit) ≫ (λ_ (R.one c)).hom)
  have hl' : R.two l ▷ R.one P.evaluation ≫ adj'.counit =
      θ ≫ R.two m ▷ R.one P.evaluation ≫ adj'.counit := by
    refine Eq.trans ?_ (adj'.homEquiv₂.symm_apply_apply _)
    rw [hl, Bicategory.Adjunction.homEquiv₂_symm_apply]
    simp
  obtain ⟨hsplit, η, hne, hle⟩ :=
    exists_cell_of_movedCounit R P hE hs hC adj adj' hone θ hθ h h' hl'
  obtain ⟨i⟩ := huniq l η hsplit hne hle (hfix l hl')
  rw [← hl', R.two_eq_iff.2 ⟨i⟩]

end FusionFieldTheory.Boundary
