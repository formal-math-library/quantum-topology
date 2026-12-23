/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Abelian/GrothendieckCategory/EnoughInjectives.lean
  Copyright (c) 2025 Joël Riou. Authors: Joël Riou
-/
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.SmallAcyclic
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.TrivialCofibration
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# A set of generating trivial cofibrations

In the category of cochain complexes in a Grothendieck abelian category, a set of monomorphic
quasi-isomorphisms between small complexes generates all of them by pushouts and transfinite
compositions, so that the small object argument factors every map functorially as a monomorphic
quasi-isomorphism followed by a map with the right lifting property against all of these.
-/

open CategoryTheory Category Limits MorphismProperty

universe w v u

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- A complex of which the codomains of the generating trivial cofibrations are quotients. -/
noncomputable def generatingBound : CochainComplex C ℤ :=
  ∐ fun _ : Shrink.{w} (Subobject
    (acyclicBound.{w} (separator C) (separator (CochainComplex C ℤ)))) ↦
      separator (CochainComplex C ℤ)

/-- The index type of the generating trivial cofibrations: a subobject defining a quotient `S`
of `generatingBound C`, and a subobject of `S` whose inclusion is a quasi-isomorphism. -/
def GeneratingIndex : Type (max u v) :=
  Σ R : Subobject (generatingBound.{w} C),
    { A : Subobject (cokernel R.arrow) // QuasiIso A.arrow }

instance : Small.{w} (GeneratingIndex.{w} C) :=
  inferInstanceAs (Small.{w} (Σ R : Subobject (generatingBound.{w} C),
    { A : Subobject (cokernel R.arrow) // QuasiIso A.arrow }))

/-- A set of monomorphic quasi-isomorphisms between small complexes. -/
def generatingTrivialCofibrations : MorphismProperty (CochainComplex C ℤ) :=
  ofHoms fun i : GeneratingIndex.{w} C ↦ i.2.1.arrow

instance : MorphismProperty.IsSmall.{w} (generatingTrivialCofibrations.{w} C) := by
  dsimp [generatingTrivialCofibrations]
  infer_instance

lemma generatingTrivialCofibrations_le :
    generatingTrivialCofibrations.{w} C ≤ trivialCofibrations C := by
  rintro _ _ _ ⟨⟨R, A, hA⟩⟩
  exact ⟨inferInstanceAs (Mono A.arrow), hA⟩

variable {C}

/-- A monomorphic quasi-isomorphism out of a subobject of a quotient of `generatingBound C` is,
up to isomorphism, one of the generators. -/
lemma generatingTrivialCofibrations_of_epi {A S : CochainComplex C ℤ}
    (e : generatingBound.{w} C ⟶ S) [Epi e] (j : A ⟶ S) [Mono j] [QuasiIso j] :
    ∃ (A' S' : CochainComplex C ℤ) (j' : A' ⟶ S'),
      generatingTrivialCofibrations.{w} C j' ∧ Nonempty (Arrow.mk j' ≅ Arrow.mk j) := by
  let R := kernelSubobject e
  have hS : IsColimit (CokernelCofork.ofπ (f := R.arrow) e (kernelSubobject_arrow_comp e)) :=
    isCokernelEpiComp (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel e))
      (kernelSubobjectIso e).hom (kernelSubobject_arrow e).symm
  let φ : S ≅ cokernel R.arrow := IsColimit.coconePointUniqueUpToIso hS (colimit.isColimit _)
  let A' := Subobject.mk (j ≫ φ.hom)
  have : QuasiIso A'.arrow := by
    rw [show A'.arrow = (Subobject.underlyingIso _).hom ≫ j ≫ φ.hom from
      (Subobject.underlyingIso_hom_comp_eq_mk (j ≫ φ.hom)).symm]
    infer_instance
  exact ⟨_, _, A'.arrow, ⟨(⟨R, A', this⟩ : GeneratingIndex.{w} C)⟩,
    ⟨Arrow.isoMk (Subobject.underlyingIso _) φ.symm (by
      dsimp [A']
      rw [Iso.eq_comp_inv, assoc, Subobject.underlyingIso_hom_comp_eq_mk])⟩⟩

/-- A monomorphic quasi-isomorphism which is not an isomorphism can be enlarged by a pushout of
a generator. -/
lemma exists_pushouts_generating {K L : CochainComplex C ℤ} (i : K ⟶ L) [Mono i] [QuasiIso i]
    (hi : ¬ IsIso i) :
    ∃ (K' : CochainComplex C ℤ) (a : K ⟶ K') (b : K' ⟶ L)
      (_ : (generatingTrivialCofibrations.{w} C).pushouts a) (_ : ¬ IsIso a) (_ : Mono b),
      a ≫ b = i := by
  let G' := separator (CochainComplex C ℤ)
  have hG' : IsSeparator G' := isSeparator_separator _
  have hQ : (cokernel i).Acyclic := (quasiIso_iff_acyclic_cokernel i).1 inferInstance
  obtain ⟨g, hg⟩ : ∃ g : G' ⟶ cokernel i, g ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : cokernel.π i = 0 := IsSeparator.def hG' _ _ fun x ↦ by rw [h (x ≫ cokernel.π i), comp_zero]
    have : Epi i := Preadditive.epi_of_cokernel_zero this
    exact hi (isIso_of_mono_of_epi i)
  obtain ⟨T, t, e, _, _, hT, g', hg'⟩ := exists_small_acyclic_subcomplex.{w} (separator C) G'
    (isSeparator_separator C) hQ g
  -- lift `T` to a small subcomplex of `L`
  let p := pullback.snd (cokernel.π i) t
  obtain ⟨r, hr⟩ := Abelian.exists_lifts_indexed_by_subobjects.{w} hG' p e (𝟙 _) (by
    obtain ⟨W', π, hπ, f, hf⟩ := surjective_up_to_refinements_of_epi p e
    exact ⟨W', π, hπ, f, hf.symm⟩)
  change generatingBound.{w} C ⟶ _ at r
  have hrp : Epi (r ≫ p) := Preadditive.epi_of_cancel_zero _ fun h hh ↦
    (cancel_epi e).1 ((hr h (by rwa [assoc] at hh)).trans comp_zero.symm)
  let r₁ := r ≫ pullback.fst (cokernel.π i) t
  let S := image r₁
  let e₁ : generatingBound.{w} C ⟶ S := factorThruImage r₁
  have hS : image.ι r₁ ≫ cokernel.π i ≫ cokernel.π t = 0 := by
    rw [← cancel_epi (factorThruImage r₁), image.fac_assoc, comp_zero, assoc,
      pullback.condition_assoc, cokernel.condition, comp_zero, comp_zero]
  let s : S ⟶ T := Abelian.monoLift t (image.ι r₁ ≫ cokernel.π i) (by rw [assoc, hS])
  have hs : s ≫ t = image.ι r₁ ≫ cokernel.π i := Abelian.monoLift_comp _ _ _
  have he₁ : e₁ ≫ s = r ≫ p := by
    rw [← cancel_mono t, assoc, hs, image.fac_assoc]
    simp [r₁, p, pullback.condition]
  have : Epi (e₁ ≫ s) := he₁ ▸ hrp
  have : Epi s := epi_of_epi e₁ s
  -- the intersection with `K` is the kernel of `s`
  let j := pullback.snd i (image.ι r₁)
  have hj : j ≫ s = 0 := by
    rw [← cancel_mono t, assoc, hs, zero_comp, ← pullback.condition_assoc, cokernel.condition,
      comp_zero]
  have hex : (ShortComplex.mk j s hj).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    obtain ⟨A', π, hπ, y, hy⟩ := (shortExact_cokernelSequence i).exact.exact_up_to_refinements
      (x ≫ image.ι r₁) (by
        change (x ≫ image.ι r₁) ≫ cokernel.π i = 0
        rw [assoc, ← hs, reassoc_of% hx, zero_comp])
    exact ⟨A', π, hπ, pullback.lift y (π ≫ x) (by simpa using hy.symm),
      (pullback.lift_snd _ _ _).symm⟩
  have : QuasiIso j :=
    (quasiIso_f_iff_acyclic (S := ShortComplex.mk j s hj) (.mk' hex inferInstance inferInstance)).2
      hT
  obtain ⟨A', S', j', hj', ⟨φ⟩⟩ := generatingTrivialCofibrations_of_epi e₁ j
  refine ⟨pushout (pullback.fst i (image.ι r₁)) j, pushout.inl _ _,
    pushout.desc i (image.ι r₁) pullback.condition, ?_, ?_, ?_, pushout.inl_desc _ _ _⟩
  · refine ⟨A', S', j', Arrow.leftFunc.map φ.hom ≫ pullback.fst _ _,
      Arrow.rightFunc.map φ.hom ≫ pushout.inr _ _, hj', ?_⟩
    exact (IsPushout.of_hasPushout _ _).of_iso (Arrow.leftFunc.mapIso φ.symm) (Iso.refl _)
      (Arrow.rightFunc.mapIso φ.symm) (Iso.refl _)
      ((comp_id _).trans (Iso.inv_hom_id_assoc (Arrow.leftFunc.mapIso φ) _).symm)
      (φ.inv.w.symm) ((comp_id _).trans (id_comp _).symm)
      ((comp_id _).trans (Iso.inv_hom_id_assoc (Arrow.rightFunc.mapIso φ) _).symm)
  · intro h
    have hSK : image.ι r₁ =
        (pushout.inr (pullback.fst i (image.ι r₁)) j ≫ inv (pushout.inl _ _)) ≫ i := by
      conv_lhs => rw [← pushout.inr_desc i (image.ι r₁) pullback.condition]
      rw [assoc]
      congr 1
      rw [IsIso.eq_inv_comp, pushout.inl_desc]
    have hs0 : s ≫ t = 0 := by
      rw [hs, hSK, assoc, cokernel.condition, comp_zero]
    have ht : t = 0 := (cancel_epi s).1 (hs0.trans comp_zero.symm)
    exact hg (by rw [← hg', ht, comp_zero])
  · exact (IsPushout.of_hasPushout _ _).mono_of_isPullback_of_mono
      (IsPullback.of_hasPullback i (image.ι r₁)) _ (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)

lemma exists_larger_subobject {X : CochainComplex C ℤ} (A : Subobject X) (hA : A ≠ ⊤)
    [QuasiIso A.arrow] :
    ∃ (A' : Subobject X) (h : A < A'),
      (generatingTrivialCofibrations.{w} C).pushouts (Subobject.ofLE A A' h.le) := by
  obtain ⟨X', a, b, ha, ha', hb, fac⟩ := exists_pushouts_generating.{w} A.arrow
    (by rwa [Subobject.isIso_arrow_iff_eq_top])
  have h : A < Subobject.mk b := by
    conv_lhs => rw [← Subobject.mk_arrow A]
    exact Subobject.mk_lt_mk_of_comm a fac ha'
  refine ⟨Subobject.mk b, h, (MorphismProperty.arrow_mk_iso_iff _ ?_).2 ha⟩
  exact Arrow.isoMk (Iso.refl _) (Subobject.underlyingIso b) (by simp [← cancel_mono b, fac])

open scoped Classical in
/-- A larger subobject, obtained by a pushout of a generator when the inclusion is a
quasi-isomorphism. -/
noncomputable def largerSubobject {X : CochainComplex C ℤ} (A : Subobject X) : Subobject X :=
  if h : A ≠ ⊤ ∧ QuasiIso A.arrow then
    (have := h.2; exists_larger_subobject.{w} A h.1).choose
  else ⊤

variable {X : CochainComplex C ℤ}

lemma lt_largerSubobject (A : Subobject X) (hA : A ≠ ⊤) : A < largerSubobject.{w} A := by
  rw [largerSubobject]
  split_ifs with h
  · have := h.2
    exact (exists_larger_subobject.{w} A h.1).choose_spec.choose
  · exact lt_top_iff_ne_top.2 hA

lemma le_largerSubobject (A : Subobject X) : A ≤ largerSubobject.{w} A := by
  by_cases hA : A = ⊤
  · simp [largerSubobject, hA]
  · exact (lt_largerSubobject A hA).le

lemma pushouts_ofLE_largerSubobject (A : Subobject X) [hA : QuasiIso A.arrow] :
    (generatingTrivialCofibrations.{w} C).pushouts
      (Subobject.ofLE A (largerSubobject.{w} A) (le_largerSubobject A)) := by
  by_cases h : A = ⊤
  · subst h
    have : largerSubobject.{w} (⊤ : Subobject X) = ⊤ := by simp [largerSubobject]
    have : IsIso (Subobject.ofLE (⊤ : Subobject X) _ (le_largerSubobject.{w} ⊤)) := by
      have := (Subobject.isIso_arrow_iff_eq_top (largerSubobject.{w} (⊤ : Subobject X))).2 this
      exact IsIso.of_isIso_fac_right (Subobject.ofLE_arrow (le_largerSubobject.{w} (⊤ : Subobject X)))
    -- an isomorphism is a pushout of an identity among the generators
    let R : Subobject (generatingBound.{w} C) := ⊤
    exact MorphismProperty.isomorphisms_le_pushouts (generatingTrivialCofibrations.{w} C)
      (fun Y ↦ ⟨_, _, _, ⟨(⟨R, ⊤, inferInstance⟩ : GeneratingIndex.{w} C)⟩, 0, inferInstance⟩)
      _ this
  · obtain ⟨A', hlt, hA'⟩ := exists_larger_subobject.{w} A h
    refine (MorphismProperty.arrow_mk_iso_iff _ ?_).1
      (exists_larger_subobject.{w} A h).choose_spec.choose_spec
    exact Arrow.isoMk (Iso.refl _)
      (Subobject.isoOfEq _ _ (by simp [largerSubobject, h, hA]))

variable (A₀ : Subobject X) (J : Type w) [LinearOrder J] [OrderBot J] [SuccOrder J]
  [WellFoundedLT J]

/-- The transfinite iteration of `largerSubobject`, as a diagram of subobjects. -/
@[simps]
noncomputable def iterateFunctor : J ⥤ MonoOver X where
  obj j := MonoOver.mk (transfiniteIterate largerSubobject.{w} j A₀).arrow
  map f := MonoOver.homMk (Subobject.ofLE _ _
    (monotone_transfiniteIterate _ _ le_largerSubobject (leOfHom f)))

/-- The underlying diagram of complexes of `iterateFunctor`. -/
noncomputable abbrev iterateDiagram : J ⥤ CochainComplex C ℤ :=
  iterateFunctor.{w} A₀ J ⋙ MonoOver.forget _ ⋙ Over.forget _

/-- The stages of the iteration stay quasi-isomorphic to the whole complex. -/
lemma quasiIso_arrow_transfiniteIterate [QuasiIso A₀.arrow] (j : J) :
    QuasiIso (transfiniteIterate largerSubobject.{w} j A₀).arrow := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    rw [transfiniteIterate_bot]
    infer_instance
  | succ j hj hj' =>
    rw [transfiniteIterate_succ _ _ _ hj]
    let B := transfiniteIterate largerSubobject.{w} j A₀
    have hp := (generatingTrivialCofibrations_le C |> pushouts_monotone) _
      (pushouts_ofLE_largerSubobject.{w} B)
    have : QuasiIso (Subobject.ofLE B (largerSubobject.{w} B) (le_largerSubobject B)) :=
      ((trivialCofibrations C).pushouts_le _ hp).2
    exact quasiIso_of_comp_left (Subobject.ofLE B _ (le_largerSubobject B)) _
      (hφφ' := by rw [Subobject.ofLE_arrow]; exact hj')
  | isSuccLimit j hj hj' =>
    have := hj.nonempty_Iio.to_subtype
    let F := (Set.principalSegIio j).monotone.functor ⋙ iterateFunctor.{w} A₀ J
    let c := (Set.principalSegIio j).cocone (iterateFunctor.{w} A₀ J ⋙ MonoOver.forget _)
    have : Mono c.pt.hom :=
      inferInstanceAs (Mono (transfiniteIterate largerSubobject.{w} j A₀).arrow)
    have hc := IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup F c (by
      change Subobject.mk (transfiniteIterate largerSubobject.{w} j A₀).arrow =
        ⨆ k : Set.Iio j, Subobject.mk (transfiniteIterate largerSubobject.{w} k.1 A₀).arrow
      simp only [Subobject.mk_arrow]
      exact transfiniteIterate_limit largerSubobject.{w} A₀ j hj)
    have := IsFiltered.isConnected (Set.Iio j)
    let α : F ⋙ MonoOver.forget _ ⋙ Over.forget _ ⟶ (Functor.const _).obj X :=
      { app k := (F.obj k).obj.hom
        naturality k k' g := (MonoOver.w (F.map g)).trans (comp_id _).symm }
    have : ∀ k, QuasiIso (α.app k) := fun k ↦ hj' k.1 k.2
    have := (IsGrothendieckAbelian.ab5OfSize (C := C)).ofShape (Set.Iio j)
    exact HomologicalComplex.quasiIso_of_isColimit α hc (isColimitConstCocone _ X)
      (transfiniteIterate largerSubobject.{w} j A₀).arrow (fun k ↦ (Subobject.ofLE_arrow
        (monotone_transfiniteIterate _ _ le_largerSubobject k.2.le)).trans (comp_id _).symm)

instance : (iterateDiagram.{w} A₀ J).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨by
    have := hm.nonempty_Iio.to_subtype
    let c := (Set.principalSegIio m).cocone (iterateFunctor.{w} A₀ J ⋙ MonoOver.forget _)
    have : Mono c.pt.hom :=
      inferInstanceAs (Mono (transfiniteIterate largerSubobject.{w} m A₀).arrow)
    apply IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup
      ((Set.principalSegIio m).monotone.functor ⋙ iterateFunctor.{w} A₀ J) c
    change Subobject.mk (transfiniteIterate largerSubobject.{w} m A₀).arrow =
      ⨆ k : Set.Iio m, Subobject.mk (transfiniteIterate largerSubobject.{w} k.1 A₀).arrow
    simp only [Subobject.mk_arrow]
    exact transfiniteIterate_limit largerSubobject.{w} A₀ m hm⟩

/-- Each stage of the iteration is a transfinite composition of pushouts of generators. -/
noncomputable def iterateComposition [QuasiIso A₀.arrow] (j : J) :
    (generatingTrivialCofibrations.{w} C).pushouts.TransfiniteCompositionOfShape (Set.Iic j)
      ((iterateDiagram.{w} A₀ J).map (homOfLE bot_le : ⊥ ⟶ j)) where
  F := (Set.initialSegIic j).monotone.functor ⋙ iterateDiagram.{w} A₀ J
  isoBot := Iso.refl _
  incl :=
    { app k := (iterateDiagram.{w} A₀ J).map (homOfLE k.2)
      naturality k k' h := ((iterateDiagram.{w} A₀ J).map_comp
        ((Set.initialSegIic j).monotone.functor.map h) (homOfLE k'.2)).symm.trans (comp_id _).symm }
  isColimit := colimitOfDiagramTerminal isTerminalTop _
  fac := by
    rw [Iso.refl_inv]
    exact id_comp _
  map_mem k hk := by
    have := quasiIso_arrow_transfiniteIterate.{w} A₀ J k.1
    have h : transfiniteIterate largerSubobject.{w} (Order.succ k).1 A₀ =
        largerSubobject.{w} (transfiniteIterate largerSubobject.{w} k.1 A₀) := by
      rw [Set.Iic.succ_eq_of_not_isMax hk,
        transfiniteIterate_succ _ _ _ (Set.not_isMax_coe _ hk)]
    let B := transfiniteIterate largerSubobject.{w} k.1 A₀
    change (generatingTrivialCofibrations.{w} C).pushouts (Subobject.ofLE B
      (transfiniteIterate largerSubobject.{w} (Order.succ k).1 A₀) (monotone_transfiniteIterate _ _
        le_largerSubobject (show k.1 ≤ (Order.succ k).1 from Order.le_succ k)))
    have key : ∀ (B' : Subobject X) (hle : B ≤ B'), B' = largerSubobject.{w} B →
        (generatingTrivialCofibrations.{w} C).pushouts (Subobject.ofLE B B' hle) := by
      rintro _ _ rfl
      exact pushouts_ofLE_largerSubobject.{w} B
    exact key _ _ h

omit J in
/-- A monomorphic quasi-isomorphism is a transfinite composition of pushouts of generators. -/
lemma exists_transfiniteCompositionOfShape {K : CochainComplex C ℤ} (f : K ⟶ X) [Mono f]
    [QuasiIso f] :
    ∃ (I : Type w) (_ : LinearOrder I) (_ : OrderBot I) (_ : SuccOrder I) (_ : WellFoundedLT I),
      Nonempty ((generatingTrivialCofibrations.{w} C).pushouts.TransfiniteCompositionOfShape
        I f) := by
  let κ := Order.succ (Cardinal.mk (Shrink.{w} (Subobject X)))
  have : Nonempty κ.ord.ToType := by simp [κ]
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  obtain ⟨j, hj⟩ := top_mem_range_transfiniteIterate (J := κ.ord.ToType) largerSubobject.{w}
    (Subobject.mk f) lt_largerSubobject (by simp [largerSubobject]) (fun h ↦ by
      have hlt : HasCardinalLT (Subobject X) (Cardinal.mk κ.ord.ToType) :=
        lt_of_lt_of_le (Order.lt_succ _) (by simp [κ])
      simpa [hasCardinalLT_iff_cardinal_mk_lt] using hlt.of_injective _ h)
  let t := transfiniteIterate largerSubobject.{w} j (Subobject.mk f)
  have hiso : IsIso t.arrow := (Subobject.isIso_arrow_iff_eq_top t).2 hj
  have : QuasiIso (Subobject.mk f).arrow := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk f]
    infer_instance
  refine ⟨Set.Iic j, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(iterateComposition.{w} (Subobject.mk f) _ j).ofArrowIso ?_⟩⟩
  refine Arrow.isoMk ((Subobject.isoOfEq _ _ (transfiniteIterate_bot _ _) ≪≫
    Subobject.underlyingIso f)) (@asIso _ _ _ _ t.arrow hiso) ?_
  have key : ∀ (B : Subobject X) (hB : B = Subobject.mk f) (hle : B ≤ t),
      (Subobject.isoOfEq _ _ hB ≪≫ Subobject.underlyingIso f).hom ≫ f =
        Subobject.ofLE B t hle ≫ t.arrow := by
    rintro _ rfl hle
    simp
  exact key _ _ _

variable (C)

/-- The right lifting property against the generators is the one against all monomorphic
quasi-isomorphisms. -/
lemma generatingTrivialCofibrations_rlp :
    (generatingTrivialCofibrations.{w} C).rlp = (trivialCofibrations C).rlp := by
  refine le_antisymm (fun Y Z p hp A B i hi ↦ ?_)
    (antitone_rlp (generatingTrivialCofibrations_le C))
  have : Mono i := hi.1
  have : QuasiIso i := hi.2
  obtain ⟨I, _, _, _, _, ⟨h⟩⟩ := exists_transfiniteCompositionOfShape.{w} i
  exact transfiniteCompositionsOfShape_le_llp_rlp _ _ _ h.mem _ (by simpa)

instance : HasSmallObjectArgument.{w} (generatingTrivialCofibrations.{w} C) := by
  obtain ⟨κ, hκ', hκ⟩ := HasCardinalLT.exists_regular_cardinal.{w}
    (Σ i : GeneratingIndex.{w} C, Subobject (i.2.1 : CochainComplex C ℤ))
  have : Fact κ.IsRegular := ⟨hκ'⟩
  have : Nonempty κ.ord.ToType := by simpa using hκ'.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  exact ⟨κ, inferInstance, inferInstance,
    { preservesColimit {A B Y Z} i hi f hf := by
        let hf' : (monomorphisms (CochainComplex C ℤ)).TransfiniteCompositionOfShape
            κ.ord.ToType f :=
          { toTransfiniteCompositionOfShape := hf.toTransfiniteCompositionOfShape
            map_mem j hj := by
              have := (hf.attachCells j hj).pushouts_coproducts
              simp only [ofHoms_homFamily] at this
              refine (?_ : _ ≤ monomorphisms (CochainComplex C ℤ)) _ this
              simp only [pushouts_le_iff, coproducts_le_iff]
              exact (generatingTrivialCofibrations_le C).trans inf_le_left }
        have (j j' : κ.ord.ToType) (φ : j ⟶ j') : Mono (hf'.F.map φ) := hf'.mem_map φ
        apply IsGrothendieckAbelian.preservesColimit_coyoneda_obj_of_mono (Y := hf'.F) (κ := κ)
        obtain ⟨k⟩ := hi
        exact hκ.of_injective (fun S ↦ ⟨k, S⟩) (fun S S' h ↦ by simpa using h) }⟩

/-- Monomorphic quasi-isomorphisms are exactly the maps with the left lifting property against
the maps right orthogonal to them. -/
lemma trivialCofibrations_rlp_llp :
    (trivialCofibrations C).rlp.llp = trivialCofibrations C := by
  refine le_antisymm ?_ (le_llp_rlp _)
  rw [← generatingTrivialCofibrations_rlp, llp_rlp_of_hasSmallObjectArgument]
  refine (retracts_monotone (transfiniteCompositions_monotone ?_)).trans
    ((retracts_monotone (transfiniteCompositions_le _)).trans (retracts_le _))
  exact (pushouts_monotone ((coproducts_monotone (generatingTrivialCofibrations_le C)).trans
    (coproducts_le _))).trans pushouts_le

/-- Every map of complexes factors functorially as a monomorphic quasi-isomorphism followed by
a map with the right lifting property against all of these. -/
instance : HasFunctorialFactorization (trivialCofibrations C) (trivialCofibrations C).rlp := by
  rw [← generatingTrivialCofibrations_rlp.{w}, ← trivialCofibrations_rlp_llp.{w},
    ← generatingTrivialCofibrations_rlp.{w}]
  infer_instance

end CochainComplex
