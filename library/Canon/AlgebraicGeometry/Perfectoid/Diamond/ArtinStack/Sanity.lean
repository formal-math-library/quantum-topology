import Canon.AlgebraicGeometry.Perfectoid.Diamond.ArtinStack
import Canon.Lemmas.ComplementaryLemmas.GroupSite.Chart
import Canon.Lemmas.ComplementaryLemmas.SpatialIso
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.SingleObj

section

universe w u v

open CategoryTheory Opposite Limits Topology

namespace CategoryTheory.Limits

/-- The pullback of `f` along `g = k ≫ f`, `f` with a retraction, is the source of `g`. -/
noncomputable def pullbackIsoOfRetraction {D : Type*} [Category D] [HasPullbacks D] {P Q Y : D}
    (f : P ⟶ Q) (g : Y ⟶ Q) (r : Q ⟶ P) (hr : f ≫ r = 𝟙 P) (k : Y ⟶ P) (hk : k ≫ f = g) :
    pullback f g ≅ Y where
  hom := pullback.snd _ _
  inv := pullback.lift k (𝟙 _) (by rw [hk, Category.id_comp])
  hom_inv_id := pullback.hom_ext (by
    rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.comp_id (pullback.fst f g),
      ← hr, ← Category.assoc, pullback.condition, Category.assoc, ← hk, Category.assoc, hr,
      Category.comp_id]) (by rw [Category.assoc, pullback.lift_snd, Category.comp_id,
      Category.id_comp])
  inv_hom_id := pullback.lift_snd _ _ _

end CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {X : Cᵒᵖ ⥤ Cat.{v, v}}

/-- `g = 𝟙` acts trivially on isomorphisms. -/
theorem isosMap_id : isosMap (𝟙 X) = 𝟙 X.isos := by
  ext S e
  rfl

/-- The section `h_T → X.isos` of an isomorphism `ψ : a ≅ b` lies over `(a, b)`. -/
theorem yonedaEquiv_symm_comp_isosEnds {T : C} (e : X.isos.obj (op T)) :
    yonedaEquiv.symm e ≫ X.isosEnds =
      prod.lift (yonedaEquiv.symm e.1) (yonedaEquiv.symm e.2.1) := by
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst]
    unfold Functor.isosEnds
    rw [prod.lift_fst, yonedaEquiv_symm_naturality_right]
    rfl
  · rw [Category.assoc, prod.lift_snd]
    unfold Functor.isosEnds
    rw [prod.lift_snd, yonedaEquiv_symm_naturality_right]
    rfl

/-- `e ↦ ((a, b), g(e))` for `g = 𝟙` sends the section of `ψ` to `((a, b), ψ)`. -/
theorem yonedaEquiv_symm_comp_lift_isosMap_id {T : C} (e : X.isos.obj (op T)) :
    yonedaEquiv.symm e ≫ prod.lift X.isosEnds (isosMap (𝟙 X)) =
      prod.lift (prod.lift (yonedaEquiv.symm e.1) (yonedaEquiv.symm e.2.1))
        (yonedaEquiv.symm e) := by
  rw [prod.comp_lift, yonedaEquiv_symm_comp_isosEnds, isosMap_id, Category.comp_id]

/-- The relative diagonal of the identity is representable: `relIsom (𝟙 X) a b ψ ≅ h_T` (the
only `(h, φ)` over `h` is `φ = h^*ψ`). -/
noncomputable def relIsomIdIso {T : C} (a b : X.obj (op T)) (ψ : a ≅ b) :
    relIsom (𝟙 X) a b ψ ≅ yoneda.obj T :=
  Limits.pullbackIsoOfRetraction _ _ prod.snd (by rw [prod.lift_snd, isosMap_id])
    (yonedaEquiv.symm (⟨a, b, ψ⟩ : X.isos.obj (op T)))
    (yonedaEquiv_symm_comp_lift_isosMap_id (⟨a, b, ψ⟩ : X.isos.obj (op T)))

end CategoryTheory.Functor

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C)

/-- Isomorphisms form a class satisfying the laws of `CohomologicalSmoothness` (so the
carrier is not vacuous). -/
def isoSmoothness : CohomologicalSmoothness C where
  IsSmooth f := IsIso f
  isSmooth_of_isIso _ := inferInstance
  isSmooth_comp _ _ _ _ := inferInstance
  isSmooth_pullback_snd _ _ _ := inferInstance

/-- Identities are cohomologically smooth, for every `CohomologicalSmoothness`. -/
theorem CohomologicalSmoothness.isSmooth_id (sm : CohomologicalSmoothness C)
    (F : Cᵒᵖ ⥤ Type v) : sm.IsSmooth (𝟙 F) :=
  sm.isSmooth_of_isIso _

/-- The class of isomorphisms is a model of `CohomologicalSmoothness`, smooth maps being exactly
the isomorphisms. -/
theorem isoSmoothness_isSmooth_iff {F G : Cᵒᵖ ⥤ Type v} (f : F ⟶ G) :
    (isoSmoothness (C := C)).IsSmooth f ↔ IsIso f :=
  Iff.rfl

/-- The constant presheaf of categories with value the poset `0 < 1` (not a groupoid). -/
def constFinTwo : Cᵒᵖ ⥤ Cat.{v, v} :=
  (Functor.const Cᵒᵖ).obj (Cat.of (AsSmall.{v} (Fin 2)))

/-- A presheaf of categories with a non-invertible morphism is not a v-stack (if `Perf` is
nonempty). -/
theorem not_isVStack_constFinTwo (T : C) : ¬ P.IsVStack constFinTwo := by
  intro h
  have := h.1 (op T)
  let f : (AsSmall.up.obj (0 : Fin 2) : AsSmall.{v} (Fin 2)) ⟶ AsSmall.up.obj 1 :=
    AsSmall.up.map (homOfLE (by decide))
  have : IsIso f := IsGroupoid.all_isIso (C := constFinTwo.obj (op T)) f
  exact absurd (leOfHom (AsSmall.down.map (inv f))) (by decide : ¬ ((1 : Fin 2) ≤ 0))

/-- The same presheaf is not an Artin v-stack. -/
theorem not_isArtinVStack_constFinTwo (sm : CohomologicalSmoothness C) (T : C) :
    ¬ P.IsArtinVStack sm constFinTwo :=
  fun h => P.not_isVStack_constFinTwo T h.isSmallVStack.1

/-- A strict chart is a chart. -/
theorem IsChart.hasChart {sm : CohomologicalSmoothness C} {X : Cᵒᵖ ⥤ Cat.{v, v}}
    {U : Cᵒᵖ ⥤ Type v} {f : U ⟶ X ⋙ Cat.objects} (h : P.IsChart sm f) : P.HasChart sm X :=
  ⟨X, U, f, Relation.EqvGen.refl _, h⟩

/-- Whether there is a chart depends on `X` up to equivalence only: if `w : X → Y` is an equivalence
of categories over every space, then `X` has a chart exactly when `Y` has one. -/
theorem hasChart_iff_of_isEquivalence {sm : CohomologicalSmoothness C} {X Y : Cᵒᵖ ⥤ Cat.{v, v}}
    (w : X ⟶ Y) (hw : ∀ T, (w.app T).toFunctor.IsEquivalence) :
    P.HasChart sm X ↔ P.HasChart sm Y := by
  have h : X.IsEquivalentTo Y := Relation.EqvGen.rel _ _ ⟨w, hw⟩
  exact ⟨fun ⟨X', U, f, e, hf⟩ => ⟨X', U, f, (h.symm _ _).trans _ _ _ e, hf⟩,
    fun ⟨X', U, f, e, hf⟩ => ⟨X', U, f, h.trans _ _ _ e, hf⟩⟩

/-- An Artin v-stack has, up to equivalence, a chart which is v-locally surjective over every
perfectoid `T → X`. -/
theorem IsArtinVStack.exists_surjective_chart {sm : CohomologicalSmoothness C}
    {X : Cᵒᵖ ⥤ Cat.{v, v}} (h : P.IsArtinVStack sm X) :
    ∃ (X' : Cᵒᵖ ⥤ Cat.{v, v}) (U : Cᵒᵖ ⥤ Type v) (f : U ⟶ X' ⋙ Cat.objects),
      X.IsEquivalentTo X' ∧ ComplementaryLemmas.Diamond.IsLocallySpatialDiamond P U ∧
        ∀ (T : C) (t : X'.obj (op T)),
          Presheaf.IsLocallySurjective P.vTopology (X'.fiberProj f t) := by
  obtain ⟨X', U, f, e, hU, -, hs⟩ := h.hasChart
  exact ⟨X', U, f, e, hU, hs⟩

/-- The non-groupoid presheaf `constFinTwo` is not an Artin v-stack over any base. -/
theorem not_isArtinVStackOver_constFinTwo (sm : CohomologicalSmoothness C) (T : C)
    {S : Cᵒᵖ ⥤ Cat.{v, v}} (g : constFinTwo ⟶ S) : ¬ P.IsArtinVStackOver sm g :=
  fun h => P.not_isVStack_constFinTwo T h.isSmallVStack.1

/-- The base of a relative Artin v-stack is a v-stack. -/
theorem IsArtinVStackOver.isVStack_base {sm : CohomologicalSmoothness C}
    {X S : Cᵒᵖ ⥤ Cat.{v, v}} {g : X ⟶ S} (h : P.IsArtinVStackOver sm g) : P.IsVStack S :=
  h.isSmallVStack_base.1

/-- A small v-stack with a chart is an Artin v-stack over itself (the identity), once perfectoid
spaces are locally spatial diamonds: the relative diagonal of `𝟙` is representable (FS Remark
IV.1.6). -/
theorem isArtinVStackOver_id {sm : CohomologicalSmoothness C} {X : Cᵒᵖ ⥤ Cat.{v, v}}
    (hX : P.IsSmallVStack X) (hc : P.HasChart sm X)
    (hT : ∀ T : C, ComplementaryLemmas.Diamond.IsLocallySpatialDiamond P (yoneda.obj T)) :
    P.IsArtinVStackOver sm (𝟙 X) :=
  ⟨hX, hX, fun T a b ψ => (hT T).of_iso (Functor.relIsomIdIso a b ψ).symm, hc⟩

/-- The identity of a v-stack with a chart is cohomologically smooth. -/
theorem isCohomologicallySmooth_id {sm : CohomologicalSmoothness C} {Y : Cᵒᵖ ⥤ Cat.{v, v}}
    {V : Cᵒᵖ ⥤ Type v} {g : V ⟶ Y ⋙ Cat.objects} (hg : P.IsChart sm g) :
    P.IsCohomologicallySmooth sm (𝟙 Y) :=
  ⟨V, g, hg, by simpa [Functor.whiskerRight_id'] using hg.2.1⟩

/-- A cohomologically smooth `f : Y → X` has a chart `g` of `Y` with every base change of `f ∘ g`
to a perfectoid cohomologically smooth. -/
theorem IsCohomologicallySmooth.exists_chart_smooth {sm : CohomologicalSmoothness C}
    {X Y : Cᵒᵖ ⥤ Cat.{v, v}} {f : Y ⟶ X} (h : P.IsCohomologicallySmooth sm f) :
    ∃ (V : Cᵒᵖ ⥤ Type v) (g : V ⟶ Y ⋙ Cat.objects), P.IsChart sm g ∧
      ∀ (T : C) (t : X.obj (op T)),
        sm.IsSmooth (X.fiberProj (g ≫ Functor.whiskerRight f Cat.objects) t) := by
  obtain ⟨V, g, hg, hs⟩ := h
  exact ⟨V, g, hg, fun T t => (hs T t).2.2⟩

end AlgebraicGeometry.Perfectoid.PerfdData

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

omit [HasDerivedCategory A] in
/-- The homology of `M[-n]` vanishes outside degree `n`. -/
theorem isZero_homology_singleFunctor [HasDerivedCategory.{w} A] (M : A) {n i : ℤ} (hi : i ≠ n) :
    IsZero ((homologyFunctor A i).obj ((singleFunctor A n).obj M)) :=
  (HomologicalComplex.isZero_single_obj_homology (c := ComplexShape.up ℤ) (j := n) M i hi).of_iso
    ((homologyFunctorFactors A i).app _)

/-- `M` placed in cohomological degree `-2` (homological degree `2`) is pure of dimension `1`. -/
theorem isPureOfDimension_singleFunctor_neg_two (M : A) :
    ((singleFunctor A (-2)).obj M).IsPureOfDimension 1 :=
  ⟨2, by norm_num, fun _ hi => isZero_homology_singleFunctor M hi⟩

/-- `M` in cohomological degree `1` (homological degree `-1`) is pure of dimension `-1/2`:
half-integral dimensions occur. -/
theorem isPureOfDimension_singleFunctor_one (M : A) :
    ((singleFunctor A 1).obj M).IsPureOfDimension (-1 / 2) :=
  ⟨-1, by norm_num, fun _ hi => isZero_homology_singleFunctor M (by omega)⟩

/-- A nonzero `M` in cohomological degree `-2` is not pure of dimension `-1` (the sign: homological
degree `2d`, not cohomological). -/
theorem not_isPureOfDimension_singleFunctor_neg_two {M : A} (hM : ¬ IsZero M) :
    ¬ ((singleFunctor A (-2)).obj M).IsPureOfDimension (-1) := by
  rintro ⟨n, hn, h⟩
  have hn' : n = -2 := by exact_mod_cast (by linarith : (n : ℚ) = -2)
  subst hn'
  exact hM ((h (-2) (by decide)).of_iso ((singleFunctorCompHomologyFunctorIso A (-2)).app M).symm)

/-- The zero complex is pure of every dimension `d ∈ ½ℤ`. -/
theorem isPureOfDimension_of_isZero {K : DerivedCategory A} (hK : IsZero K) {d : ℚ} {n : ℤ}
    (hn : (n : ℚ) = 2 * d) : K.IsPureOfDimension d :=
  ⟨n, hn, fun i _ => (homologyFunctor A i).map_isZero hK⟩

/-- A nonzero complex is pure of at most one dimension. -/
theorem IsPureOfDimension.unique {K : DerivedCategory A} (hK : ¬ IsZero K) {d d' : ℚ}
    (h : K.IsPureOfDimension d) (h' : K.IsPureOfDimension d') : d = d' := by
  obtain ⟨n, hn, hK₁⟩ := h
  obtain ⟨n', hn', hK₂⟩ := h'
  by_contra hne
  have hnn : n ≠ n' := fun h => hne (by
    have : (n : ℚ) = n' := by rw [h]
    linarith)
  have hH : ∀ i, IsZero ((homologyFunctor A i).obj K) := fun i => by
    by_cases hi : i = -n
    · exact hK₂ i (by omega)
    · exact hK₁ i hi
  have : IsIso (0 : K ⟶ K) := (isIso_iff A (0 : K ⟶ K)).2 fun i => ⟨0, (hH i).eq_of_src _ _,
    (hH i).eq_of_src _ _⟩
  exact hK ((IsZero.iff_id_eq_zero K).2 (by rw [← IsIso.hom_inv_id (0 : K ⟶ K), zero_comp]))

/-- Agreement with Mathlib's t-structure: pure of dimension `d` iff concentrated (`IsGE ∧ IsLE`)
in cohomological degree `-2d`. -/
theorem isPureOfDimension_iff (K : DerivedCategory A) (d : ℚ) :
    K.IsPureOfDimension d ↔ ∃ n : ℤ, (n : ℚ) = 2 * d ∧ K.IsGE (-n) ∧ K.IsLE (-n) := by
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [isGE_iff, isLE_iff]
  exact ⟨fun h => ⟨fun i hi => h i (by omega), fun i hi => h i (by omega)⟩,
    fun ⟨h₁, h₂⟩ i hi => (lt_or_gt_of_ne hi).elim (h₁ i) (h₂ i)⟩

end DerivedCategory

namespace Spa

variable {A : Type u} [CommRing A] [TopologicalSpace A] {P : HuberPair A}

/-- `s ∈ S_s`. -/
theorem mem_generizations_self (s : Spa P) : s ∈ s.generizations :=
  specializes_rfl

/-- `S_s` is stable under generization. -/
theorem generizations_stable {s t t' : Spa P} (h : t' ⤳ t) (ht : t ∈ s.generizations) :
    t' ∈ s.generizations :=
  h.trans ht

/-- `S_s` lies in every open neighbourhood of `s`. -/
theorem generizations_subset_of_isOpen {s : Spa P} {U : Set (Spa P)} (hU : IsOpen U)
    (hs : s ∈ U) : s.generizations ⊆ U :=
  fun _ ht => Specializes.mem_open ht hU hs

end Spa

namespace AlgebraicGeometry.Perfectoid.PerfdData

namespace EmptySite

/-- The one-object site of the empty perfectoid space `Spa(0, 0)`: `|∅| = ∅`, `𝒪 = 0`. -/
def emptyData : PerfdData.{0, 0, 0} (Discrete PUnit.{1}) where
  space := (Functor.const _).obj (TopCat.of PEmpty)
  ring := (Functor.const _).obj (CommRingCat.of PUnit)
  IsAffinoid _ := True
  openImmersion := ⊤
  isOpenEmbedding _ _ := by
    simpa using (IsOpenEmbedding.id : IsOpenEmbedding (id : PEmpty → PEmpty))
  compactSpace _ := by change CompactSpace PEmpty; infer_instance
  exists_point _ _ x := by exact PEmpty.elim x

instance (X : Discrete PUnit.{1}) : IsEmpty (emptyData.space.obj X) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- On the empty site every sieve is v-covering (the empty family covers `∅`). -/
theorem mem_vTopology {Y : Discrete PUnit.{1}} (S : Sieve Y) : S ∈ emptyData.vTopology Y := by
  have h : (⊥ : Presieve Y) ∈ emptyData.vPrecoverage Y :=
    Or.inl ⟨fun _ _ h => h.elim, fun y => isEmptyElim y⟩
  have := Precoverage.generate_mem_toGrothendieck h
  rw [Sieve.generate_bot] at this
  exact emptyData.vTopology.superset_covering bot_le this

/-- A presheaf with exactly one section over every object. -/
def Triv (F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type) : Prop :=
  ∀ T, Subsingleton (F.obj T) ∧ Nonempty (F.obj T)

/-- The map to a presheaf with one section everywhere. -/
noncomputable def toTriv (G : (Discrete PUnit.{1})ᵒᵖ ⥤ Type) {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type}
    (hF : Triv F) : G ⟶ F where
  app T := TypeCat.ofHom fun _ => (hF T).2.some
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => (hF _).1.elim _ _

theorem hom_subsingleton {G F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (hF : Triv F) :
    Subsingleton (G ⟶ F) :=
  ⟨fun _ _ => NatTrans.ext (funext fun T => ConcreteCategory.hom_ext _ _ fun _ =>
    (hF T).1.elim _ _)⟩

theorem triv_prod {F G : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (hF : Triv F) (hG : Triv G) :
    Triv (F ⨯ G) := fun T =>
  ⟨⟨fun _ _ => yonedaEquiv.symm.injective (prod.hom_ext ((hom_subsingleton hF).elim _ _)
    ((hom_subsingleton hG).elim _ _))⟩,
    ⟨yonedaEquiv (prod.lift (toTriv (yoneda.obj T.unop) hF) (toTriv _ hG))⟩⟩

theorem triv_pullback {F G H : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (f : F ⟶ H) (g : G ⟶ H)
    (hF : Triv F) (hG : Triv G) (hH : Triv H) : Triv (pullback f g) := fun T =>
  ⟨⟨fun _ _ => yonedaEquiv.symm.injective (pullback.hom_ext ((hom_subsingleton hF).elim _ _)
    ((hom_subsingleton hG).elim _ _))⟩,
    ⟨yonedaEquiv (pullback.lift (toTriv (yoneda.obj T.unop) hF) (toTriv _ hG)
      ((hom_subsingleton hH).elim _ _))⟩⟩

theorem triv_yoneda (X : Discrete PUnit.{1}) : Triv (yoneda.obj X) := fun T =>
  ⟨inferInstanceAs (Subsingleton (T.unop ⟶ X)), ⟨eqToHom (Subsingleton.elim _ _)⟩⟩

theorem isSheaf_of_triv {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (hF : Triv F) :
    Presheaf.IsSheaf emptyData.vTopology F :=
  (isSheaf_iff_isSheaf_of_type _ _).2 fun X _ _ _ _ =>
    ⟨(hF (op X)).2.some, fun _ _ _ => (hF _).1.elim _ _, fun _ _ => (hF _).1.elim _ _⟩

theorem isLocallySurjective {F G : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (f : F ⟶ G) :
    Presheaf.IsLocallySurjective emptyData.vTopology f :=
  ⟨fun _ => mem_vTopology _⟩

theorem isQuasiCompact (F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type) : emptyData.IsQuasiCompact F :=
  fun _ _ _ _ => ⟨∅, fun _ _ => mem_vTopology _⟩

instance {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} {X : Discrete PUnit.{1}} (f : yoneda.obj X ⟶ F) :
    IsEmpty (emptyData.UnderlyingSpace f) :=
  ⟨fun q => by induction q using Quot.ind with | mk a => exact isEmptyElim a⟩

theorem isSpatial_of_triv {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (hF : Triv F) :
    emptyData.IsSpatial F :=
  ⟨isSheaf_of_triv hF, isQuasiCompact F, fun _ _ _ _ _ _ => isQuasiCompact _, ⟨⟨⟩⟩,
    toTriv _ hF, isLocallySurjective _, TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun u _ => by rw [Set.eq_empty_of_isEmpty u]; exact isOpen_empty)
      (fun a => isEmptyElim a)⟩

theorem isLocallySpatial_of_triv {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (hF : Triv F) :
    emptyData.IsLocallySpatial F := by
  refine ⟨isSheaf_of_triv hF, {⊤}, ?_, ?_⟩
  · rintro G rfl
    refine ⟨fun _ _ => ⟨Set.univ, isOpen_univ, fun _ _ => by simp⟩, isSpatial_of_triv ?_⟩
    intro T
    exact ⟨⟨fun a b => Subtype.ext ((hF T).1.elim _ _)⟩, ⟨⟨(hF T).2.some, by simp⟩⟩⟩
  · rw [sSup_singleton]
    exact top_le_iff.1 (Subfunctor.le_sheafify _ _)

/-- On the empty site every sieve is covering for the pro-étale topology. -/
theorem mem_proEtaleTopology {Y : Discrete PUnit.{1}} (S : Sieve Y) :
    S ∈ ComplementaryLemmas.Diamond.proEtaleTopology emptyData Y := by
  refine (ComplementaryLemmas.Diamond.proEtaleTopology emptyData).superset_covering bot_le ?_
  rw [← Sieve.generate_bot]
  exact Precoverage.generate_mem_toGrothendieck ⟨fun _ _ h => h.elim, fun U _ _ =>
    ⟨∅, fun _ => ∅, by simp, by simpa using Set.eq_empty_of_isEmpty U⟩⟩

/-- On the empty site a presheaf with one section is a locally spatial diamond. -/
theorem isLocallySpatialDiamond_of_triv {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (hF : Triv F) :
    ComplementaryLemmas.Diamond.IsLocallySpatialDiamond emptyData F := by
  have : IsIso (toTriv (yoneda.obj ⟨⟨⟩⟩) hF) :=
    ⟨toTriv _ (triv_yoneda _), (hom_subsingleton (triv_yoneda _)).elim _ _,
      (hom_subsingleton hF).elim _ _⟩
  refine ⟨⟨fun X _ _ _ _ => ⟨(hF (op X)).2.some, fun _ _ _ => (hF _).1.elim _ _,
    fun _ _ => (hF _).1.elim _ _⟩, ⟨⟨⟩⟩, ⟨⟨⟩⟩, 𝟙 _, 𝟙 _, toTriv _ hF, fun x => isEmptyElim x,
    fun x => isEmptyElim x, ?_, ⟨fun _ => mem_proEtaleTopology _⟩⟩, isLocallySpatial_of_triv hF⟩
  rw [CategoryTheory.Functor.map_id]
  exact IsKernelPair.id_of_mono _

theorem isClosedImmersion_of_triv {G F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (g : G ⟶ F)
    (hG : Triv G) (hF : Triv F) : emptyData.IsClosedImmersion g :=
  ⟨fun _ _ _ => isQuasiCompact _, fun T _ _ _ => (hG T).1.elim _ _, ⟨⟨⟩⟩, toTriv _ hG, ⟨⟨⟩⟩,
    toTriv _ hF, isLocallySurjective _, isLocallySurjective _, isEmptyElim,
    fun _ w => isEmptyElim w,
    ⟨.of_subsingleton _, by rw [Set.range_eq_empty]; exact isClosed_empty⟩⟩

theorem isIso_of_triv {G F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (g : G ⟶ F) (hG : Triv G)
    (hF : Triv F) : IsIso g :=
  ⟨toTriv _ hG, (hom_subsingleton hG).elim _ _, (hom_subsingleton hF).elim _ _⟩

/-- The point stack over the empty site: the constant presheaf with value the one-object
category. -/
def pointStack : (Discrete PUnit.{1})ᵒᵖ ⥤ Cat.{0, 0} :=
  (Functor.const _).obj (Cat.of (Discrete PUnit.{1}))

/-- The object of `pointStack` over `S`. -/
def pt (S : (Discrete PUnit.{1})ᵒᵖ) : pointStack.obj S := (⟨PUnit.unit⟩ : Discrete PUnit.{1})

theorem discrete_hom_subsingleton (x y : Discrete PUnit.{1}) : Subsingleton (x ⟶ y) :=
  inferInstance

theorem discrete_hom_nonempty (x y : Discrete PUnit.{1}) : Nonempty (x ⟶ y) :=
  ⟨eqToHom (Subsingleton.elim x y)⟩

theorem triv_objects : Triv (pointStack ⋙ Cat.objects) := fun S =>
  ⟨inferInstanceAs (Subsingleton (Discrete PUnit.{1})), ⟨pt S⟩⟩

theorem triv_isos : Triv pointStack.isos := fun S => by
  have : ∀ x y : pointStack.obj S, Subsingleton (x ⟶ y) := fun x y => discrete_hom_subsingleton x y
  refine ⟨⟨fun ⟨a, b, e⟩ ⟨a', b', e'⟩ => ?_⟩, ⟨⟨pt S, pt S, Iso.refl _⟩⟩⟩
  obtain rfl : a = a' := Subsingleton.elim (α := Discrete PUnit.{1}) _ _
  obtain rfl : b = b' := Subsingleton.elim (α := Discrete PUnit.{1}) _ _
  obtain rfl : e = e' := Iso.ext (Subsingleton.elim _ _)
  rfl

/-- A functor between categories in which every hom-set is a singleton, from a nonempty one, is
an equivalence. -/
theorem isEquivalence_of_trivial {A B : Type*} [Category A] [Category B] (G : A ⥤ B) (a : A)
    (hA : ∀ x y : A, Subsingleton (x ⟶ y)) (hA' : ∀ x y : A, Nonempty (x ⟶ y))
    (hB : ∀ x y : B, Subsingleton (x ⟶ y)) (hB' : ∀ x y : B, Nonempty (x ⟶ y)) :
    G.IsEquivalence := by
  have : G.Faithful := ⟨fun {_ _} _ _ _ => (hA _ _).elim _ _⟩
  have : G.Full := ⟨fun {x y} g => ⟨(hA' x y).some, (hB _ _).elim _ _⟩⟩
  have : G.EssSurj := ⟨fun b => ⟨a, ⟨⟨(hB' _ _).some, (hB' _ _).some, (hB _ _).elim _ _,
    (hB _ _).elim _ _⟩⟩⟩⟩
  exact { }

/-- The point stack is a v-stack. -/
theorem isVStack_pointStack : emptyData.IsVStack pointStack := by
  refine ⟨fun _ => inferInstanceAs (IsGroupoid (Discrete PUnit.{1})), ?_⟩
  refine Pseudofunctor.IsStack.of_isStackFor fun S R _ => ⟨?_⟩
  refine isEquivalence_of_trivial _ (pt (op S)) (fun x y => discrete_hom_subsingleton x y)
    (fun x y => discrete_hom_nonempty x y) (fun D₁ D₂ => ⟨fun φ φ' => ?_⟩) (fun D₁ D₂ => ⟨?_⟩)
  · ext i
    exact (discrete_hom_subsingleton _ _).elim _ _
  · exact ⟨fun i => (discrete_hom_nonempty _ _).some,
      fun _ _ _ _ _ _ _ _ => (discrete_hom_subsingleton _ _).elim _ _⟩

theorem triv_fiber {U : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (hU : Triv U)
    (f : U ⟶ pointStack ⋙ Cat.objects) {T : Discrete PUnit.{1}} (t : pointStack.obj (op T)) :
    Triv (pointStack.fiber f t) :=
  triv_pullback _ _ triv_isos (triv_prod hU (triv_yoneda T)) (triv_prod triv_objects triv_objects)

theorem isSmallVStack_pointStack : emptyData.IsSmallVStack pointStack :=
  ⟨isVStack_pointStack, ⟨⟨⟩⟩, pt _, isSheaf_of_triv (triv_fiber (triv_yoneda _) _ _),
    ⟨⟨⟨⟩⟩, toTriv _ (triv_fiber (triv_yoneda _) _ _), isLocallySurjective _⟩,
    fun _ _ => isLocallySurjective _⟩

/-- The identity chart `pointStack → pointStack`. -/
theorem isChart_id :
    emptyData.IsChart isoSmoothness (𝟙 (pointStack ⋙ Cat.objects)) :=
  ⟨isLocallySpatialDiamond_of_triv triv_objects, fun _ _ =>
    ⟨isLocallySpatialDiamond_of_triv (triv_fiber triv_objects _ _),
      isClosedImmersion_of_triv _ (triv_fiber triv_objects _ _)
        (triv_pullback _ _ (triv_fiber triv_objects _ _) (triv_fiber triv_objects _ _)
          (triv_yoneda _)),
      isIso_of_triv _ (triv_fiber triv_objects _ _) (triv_yoneda _)⟩,
    fun _ _ => isLocallySurjective _⟩

/-- On the empty site a sheaf has exactly one section everywhere (the empty sieve covers). -/
theorem triv_of_isSheaf {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type}
    (hF : Presheaf.IsSheaf emptyData.vTopology F) : Triv F := fun T => by
  have h := ((isSheaf_iff_isSheaf_of_type _ _).1 hF) (⊥ : Sieve T.unop) (mem_vTopology _)
  let x : Presieve.FamilyOfElements F (⊥ : Sieve T.unop).arrows := fun _ _ hf => hf.elim
  have hx : x.Compatible := fun _ _ _ _ _ _ _ h₁ => h₁.elim
  exact ⟨⟨fun _ _ => h.isSeparatedFor.ext fun _ _ hf => hf.elim⟩, ⟨h.amalgamate x hx⟩⟩

theorem triv_of_iso {F G : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (e : F ≅ G) (hG : Triv G) : Triv F :=
  fun T => ⟨⟨fun _ _ => (e.app T).toEquiv.injective ((hG T).1.elim _ _)⟩,
    ⟨(e.app T).inv (hG T).2.some⟩⟩

/-- `ℤ/2`. -/
abbrev G2 : Type := Multiplicative (ZMod 2)

/-- The classifying stack `B(ℤ/2)` over the empty site: the constant presheaf with value the
one-object groupoid with automorphism group `ℤ/2`. -/
def bZ2 : (Discrete PUnit.{1})ᵒᵖ ⥤ Cat.{0, 0} :=
  (Functor.const _).obj (Cat.of (SingleObj G2))

/-- The object of `B(ℤ/2)` over `S`. -/
def bZ2Obj (S : (Discrete PUnit.{1})ᵒᵖ) : bZ2.obj S := SingleObj.star G2

/-- The element of `ℤ/2` underlying an isomorphism triple of `B(ℤ/2)`. -/
def isoVal {S : (Discrete PUnit.{1})ᵒᵖ} (e : bZ2.isos.obj S) : G2 := e.2.2.hom

theorem isoVal_injective {S : (Discrete PUnit.{1})ᵒᵖ} :
    Function.Injective (isoVal (S := S)) := by
  rintro ⟨a, b, e⟩ ⟨a', b', e'⟩ h
  obtain rfl : a = a' := Subsingleton.elim (α := SingleObj G2) _ _
  obtain rfl : b = b' := Subsingleton.elim (α := SingleObj G2) _ _
  obtain rfl : e = e' := Iso.ext h
  rfl

/-- The isomorphism triple of `B(ℤ/2)` with value `m`. -/
def isoOf (S : (Discrete PUnit.{1})ᵒᵖ) (m : G2) : bZ2.isos.obj S :=
  ⟨bZ2Obj S, bZ2Obj S,
    (Groupoid.isoEquivHom (C := SingleObj G2) (SingleObj.star G2) (SingleObj.star G2)).symm m⟩

theorem isoVal_isoOf (S : (Discrete PUnit.{1})ᵒᵖ) (m : G2) : isoVal (isoOf S m) = m := rfl

theorem triv_objects_bZ2 : Triv (bZ2 ⋙ Cat.objects) := fun S =>
  ⟨inferInstanceAs (Subsingleton (SingleObj G2)), ⟨bZ2Obj S⟩⟩

/-- A pullback of `B(ℤ/2).isos` over its ends, along any `k` from a presheaf with a
section `w`, has a section over the point for each `m ∈ ℤ/2`, with first component `isoOf m`. -/
theorem exists_pullback_isosEnds {W : (Discrete PUnit.{1})ᵒᵖ ⥤ Type}
    (k : W ⟶ (bZ2 ⋙ Cat.objects) ⨯ (bZ2 ⋙ Cat.objects)) {T : Discrete PUnit.{1}}
    (w : W.obj (op T)) (m : G2) :
    ∃ s : (pullback bZ2.isosEnds k).obj (op T),
      (pullback.fst bZ2.isosEnds k).app _ s = isoOf (op T) m := by
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm (isoOf (op T) m)) (yonedaEquiv.symm w)
    ((hom_subsingleton (triv_prod triv_objects_bZ2 triv_objects_bZ2)).elim _ _)), ?_⟩
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- Sections of such a pullback over the point with the same `ℤ/2`-value are equal, when
the other factor has one section. -/
theorem pullback_isosEnds_ext {W : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (hW : Triv W)
    (k : W ⟶ (bZ2 ⋙ Cat.objects) ⨯ (bZ2 ⋙ Cat.objects)) {T : Discrete PUnit.{1}}
    (s s' : (pullback bZ2.isosEnds k).obj (op T))
    (h : isoVal ((pullback.fst bZ2.isosEnds k).app _ s) =
      isoVal ((pullback.fst bZ2.isosEnds k).app _ s')) : s = s' := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext (yonedaEquiv.injective ?_)
    ((hom_subsingleton hW).elim _ _))
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact isoVal_injective h

/-- `Isom(∗, ∗)` of `B(ℤ/2)` has two sections over the point: the diagonal of `B(ℤ/2)` is not
trivial. -/
theorem card_isom_bZ2 (T : Discrete PUnit.{1}) :
    Nat.card ((bZ2.isom (bZ2Obj (op T)) (bZ2Obj (op T))).obj (op T)) = 2 := by
  let k := prod.lift ((yonedaEquiv (X := T) (F := bZ2 ⋙ Cat.objects)).symm (bZ2Obj (op T)))
    ((yonedaEquiv (X := T) (F := bZ2 ⋙ Cat.objects)).symm (bZ2Obj (op T)))
  let φ : (pullback bZ2.isosEnds k).obj (op T) → G2 := fun s =>
    isoVal ((pullback.fst bZ2.isosEnds k).app _ s)
  have hφ : Function.Bijective φ :=
    ⟨fun s s' h => pullback_isosEnds_ext (triv_yoneda T) k s s' h, fun m => by
      obtain ⟨s, hs⟩ := exists_pullback_isosEnds k (𝟙 T) m
      exact ⟨s, by simp only [φ, hs, isoVal_isoOf]⟩⟩
  change Nat.card ((pullback bZ2.isosEnds k).obj (op T)) = 2
  rw [Nat.card_eq_of_bijective φ hφ, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The relative `Isom` of the identity of `B(ℤ/2)` has one section over the point: unlike the
absolute `Isom`, it is representable. -/
theorem card_relIsom_id_bZ2 (T : Discrete PUnit.{1}) (ψ : bZ2Obj (op T) ≅ bZ2Obj (op T)) :
    Nat.card ((Functor.relIsom (𝟙 bZ2) (bZ2Obj (op T)) (bZ2Obj (op T)) ψ).obj (op T)) = 1 := by
  rw [Nat.card_congr ((Functor.relIsomIdIso (bZ2Obj (op T)) (bZ2Obj (op T)) ψ).app (op T)).toEquiv,
    Nat.card_eq_one_iff_unique]
  exact ⟨(triv_yoneda T (op T)).1, (triv_yoneda T (op T)).2⟩

/-- The diagonal clause of `IsArtinVStack` excludes `B(ℤ/2)` on the empty site: its `Isom(∗, ∗)`
is not locally spatial. -/
theorem not_isLocallySpatial_isom_bZ2 (T : Discrete PUnit.{1}) :
    ¬ ComplementaryLemmas.Diamond.IsLocallySpatialDiamond emptyData
      (bZ2.isom (bZ2Obj (op T)) (bZ2Obj (op T))) := by
  rintro ⟨-, h⟩
  have := (triv_of_isSheaf h.1 (op T)).1
  have h2 := card_isom_bZ2 T
  rw [Nat.card_of_subsingleton (triv_of_isSheaf h.1 (op T)).2.some] at h2
  exact absurd h2 (by decide)

/-- The relative diagonal clause of `IsArtinVStackOver` holds for `𝟙 : B(ℤ/2) → B(ℤ/2)` on the
empty site, although the absolute diagonal clause fails. -/
theorem isLocallySpatial_relIsom_id_bZ2 (T : Discrete PUnit.{1}) (a b : bZ2.obj (op T))
    (ψ : a ≅ b) :
    ComplementaryLemmas.Diamond.IsLocallySpatialDiamond emptyData (Functor.relIsom (𝟙 bZ2) a b ψ) :=
  isLocallySpatialDiamond_of_triv (triv_of_iso (Functor.relIsomIdIso a b ψ) (triv_yoneda T))

/-- The map `pointStack → B(ℤ/2)`. -/
def toBZ2 : pointStack ⟶ bZ2 :=
  (Functor.const _).map ((Functor.const (Discrete PUnit.{1})).obj (SingleObj.star G2)).toCatHom

end EmptySite

open EmptySite

/-- Degenerate witness: smoothness the class of isomorphisms, on the one-object site of the empty
perfectoid space (every parameter concrete). -/
def isoSmoothness_emptySite : CohomologicalSmoothness (Discrete PUnit.{1}) :=
  isoSmoothness

/-- Degenerate witness: the point stack over the empty site is an Artin v-stack. -/
theorem isArtinVStack_pointStack :
    emptyData.IsArtinVStack isoSmoothness pointStack where
  isSmallVStack := isSmallVStack_pointStack
  isLocallySpatial_isom T _ _ := isLocallySpatialDiamond_of_triv
    (triv_pullback _ _ triv_isos (triv_yoneda T) (triv_prod triv_objects triv_objects))
  hasChart := isChart_id.hasChart

/-- The identity of the point stack is cohomologically smooth (smoothness the isomorphisms, empty
site): a concrete positive, not quantifying over `sm`. -/
theorem isCohomologicallySmooth_id_pointStack :
    emptyData.IsCohomologicallySmooth isoSmoothness (𝟙 pointStack) :=
  isCohomologicallySmooth_id _ isChart_id

/-- Degenerate witness: the point stack over itself (identity) is a relative Artin v-stack. -/
theorem isArtinVStackOver_id_pointStack :
    emptyData.IsArtinVStackOver isoSmoothness (𝟙 pointStack) where
  isSmallVStack := isSmallVStack_pointStack
  isSmallVStack_base := isSmallVStack_pointStack
  isLocallySpatial_relIsom T _ _ _ := isLocallySpatialDiamond_of_triv
    (triv_pullback _ _ triv_isos (triv_yoneda T)
      (triv_prod (triv_prod triv_objects triv_objects) triv_isos))
  hasChart := isChart_id.hasChart

/-- `pointStack → B(ℤ/2)` is not cohomologically smooth (smoothness the isomorphisms, empty
site): each base change along `∗ → B(ℤ/2)` has two sections over the point. -/
theorem not_isCohomologicallySmooth_toBZ2 :
    ¬ emptyData.IsCohomologicallySmooth isoSmoothness toBZ2 := by
  rintro ⟨V, g, hg, hs⟩
  have hV := triv_of_isSheaf hg.1.2.1
  have hF := (triv_of_isSheaf (hs ⟨⟨⟩⟩ (bZ2Obj _)).1.2.1 (op ⟨⟨⟩⟩)).1
  let k := prod.map (g ≫ Functor.whiskerRight toBZ2 Cat.objects)
    ((yonedaEquiv (X := ⟨⟨⟩⟩) (F := bZ2 ⋙ Cat.objects)).symm (bZ2Obj (op ⟨⟨⟩⟩)))
  let w : (V ⨯ yoneda.obj ⟨⟨⟩⟩).obj (op ⟨⟨⟩⟩) := yonedaEquiv (prod.lift (toTriv _ hV) (𝟙 _))
  obtain ⟨s₀, h₀⟩ := exists_pullback_isosEnds k w 1
  obtain ⟨s₁, h₁⟩ := exists_pullback_isosEnds k w (Multiplicative.ofAdd 1)
  have h := congrArg isoVal (h₀.symm.trans ((congrArg _ (hF.elim s₀ s₁)).trans h₁))
  exact absurd h (by decide)

end AlgebraicGeometry.Perfectoid.PerfdData

namespace AlgebraicGeometry.Perfectoid.PerfdData

open ComplementaryLemmas.GroupSite ComplementaryLemmas.Diamond

/-- A chart starts from a diamond. On the v-site with one space `X` and a finite group `G` of
automorphisms, the one-point sheaf is a locally spatial v-sheaf, covered by `X`. It is a diamond,
and then a chart of itself, only if `G` is trivial. -/
theorem isChart_id_groupPointStack_iff {G : Type} [Group G] [Finite G]
    (sm : CohomologicalSmoothness (SingleObj G)) :
    (data G).IsChart sm (𝟙 (pointStack G ⋙ Cat.objects)) ↔ Subsingleton G := by
  refine ⟨fun ⟨h, _⟩ => ?_, fun _ => isChart_of_unique sm (fun _ => unique_iso_discrete) (fun _ =>
    ⟨inferInstanceAs (Unique (Discrete PUnit.{1}))⟩) _⟩
  obtain ⟨e⟩ := (isDiamond_iff _).1 h.1
  exact (e.app (op (SingleObj.star G))).toEquiv.subsingleton_congr.2
    (inferInstanceAs (Subsingleton (Discrete PUnit.{1})))

end AlgebraicGeometry.Perfectoid.PerfdData

end
