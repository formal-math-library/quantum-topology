import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Filtered.FinallySmall
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Functors to a site that are flat locally

A functor `G` to a site is flat over an object `Z`, if the category of the maps from `Z` to the
values of `G` is cofiltered. It is locally flat, if every object is covered by such objects `Z`.
Inverse images of sheaves along a locally flat functor are exact.

## Main definitions

* `CategoryTheory.GrothendieckTopology.IsLocallyFlat T G`

## Main results

* `CategoryTheory.GrothendieckTopology.IsLocallyFlat.isContinuous`: a locally flat functor that
  preserves coverings is continuous.
* `CategoryTheory.GrothendieckTopology.exists_map_inverseImageUnit_eq`,
  `CategoryTheory.GrothendieckTopology.exists_map_eq_zero_of_map_inverseImageUnit`: the sections of
  an inverse image.
* `CategoryTheory.GrothendieckTopology.IsLocallyFlat.preservesMonomorphisms`
-/

universe w v v' u u'

open CategoryTheory Limits Opposite

noncomputable section

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E]

section

variable (T : GrothendieckTopology E) (G : C ⥤ E)

/-- A functor `G` to a site is locally flat, if every object of the site is covered by objects `Z`
over which `G` is flat: the category of the maps from `Z` to the values of `G` is cofiltered. -/
class IsLocallyFlat : Prop where
  generate_mem (Y : E) :
    Sieve.generate (fun Z (_ : Z ⟶ Y) ↦ IsCofiltered (StructuredArrow Z G)) ∈ T Y

instance [RepresentablyFlat G] : IsLocallyFlat T G where
  generate_mem Y := T.superset_covering
    (fun Z f _ ↦ ⟨Z, 𝟙 Z, f, RepresentablyFlat.cofiltered Z, Category.id_comp f⟩) (T.top_mem Y)

variable {T}

/-- A sieve is a covering, if it is one over the objects over which the functor is flat. -/
theorem IsLocallyFlat.mem [IsLocallyFlat T G] {Y : E} {S : Sieve Y}
    (h : ∀ ⦃Z : E⦄ (c : Z ⟶ Y), IsCofiltered (StructuredArrow Z G) → S.pullback c ∈ T Z) :
    S ∈ T Y := by
  refine T.transitive (generate_mem (G := G) Y) S ?_
  rintro Y' _ ⟨Z, b, c, hc, rfl⟩
  rw [Sieve.pullback_comp]
  exact T.pullback_stable b (h c hc)

theorem IsLocallyFlat.compatiblePreserving [IsLocallyFlat T G] :
    CompatiblePreserving.{w} T G where
  compatible ℱ {Z R x} hx {Y₁ Y₂ X} f₁ f₂ {g₁ g₂} hg₁ hg₂ e := by
    let s := ℱ.obj.map f₁.op (x g₁ hg₁)
    let t := ℱ.obj.map f₂.op (x g₂ hg₂)
    let S : Sieve X :=
      { arrows X' a := ℱ.obj.map a.op s = ℱ.obj.map a.op t
        downward_closed {_ _ a} h b := by
          rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h] }
    refine (((isSheaf_iff_isSheaf_of_type _ _).1 ℱ.property).isSeparated S
      (IsLocallyFlat.mem G fun X' c _ ↦ ?_)).ext fun X' a ha ↦ ha
    refine T.superset_covering (fun X'' b _ ↦ S.downward_closed ?_ b) (T.top_mem _)
    let A₁ : StructuredArrow X' G := StructuredArrow.mk (c ≫ f₁)
    let A₂ : StructuredArrow X' G := StructuredArrow.mk (c ≫ f₂)
    let A : StructuredArrow X' G := StructuredArrow.mk (c ≫ f₁ ≫ G.map g₁)
    let a₁ : A₁ ⟶ A := StructuredArrow.homMk g₁ (Category.assoc ..)
    let a₂ : A₂ ⟶ A := StructuredArrow.homMk g₂ ((Category.assoc ..).trans (by rw [← e]; rfl))
    obtain ⟨W, b₁, b₂, h⟩ := IsCofiltered.cospan a₁ a₂
    have h₁ : W.hom ≫ G.map b₁.right = c ≫ f₁ := StructuredArrow.w b₁
    have h₂ : W.hom ≫ G.map b₂.right = c ≫ f₂ := StructuredArrow.w b₂
    have h₃ := hx b₁.right b₂.right hg₁ hg₂ congr(($h).right)
    change ℱ.obj.map c.op (ℱ.obj.map f₁.op _) = ℱ.obj.map c.op (ℱ.obj.map f₂.op _)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, ← h₁, ← h₂,
      op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact congrArg (ℱ.obj.map W.hom.op) h₃

/-- A locally flat functor that preserves coverings is continuous. -/
theorem IsLocallyFlat.isContinuous [IsLocallyFlat T G] {J : GrothendieckTopology C}
    (hG : CoverPreserving J T G) : G.IsContinuous J T :=
  Functor.isContinuous_of_coverPreserving (IsLocallyFlat.compatiblePreserving G) hG

end

section

variable [EssentiallySmall.{w} C] [LocallySmall.{w} E] (G : C ⥤ E) {R : Type w} [Ring R]

theorem hasPointwiseLeftKanExtension_op (W : Cᵒᵖ ⥤ ModuleCat.{w} R) :
    G.op.HasPointwiseLeftKanExtension W := fun Y ↦
  have : FinallySmall.{w} (CostructuredArrow G.op Y) := finallySmall_of_essentiallySmall _
  have : HasColimitsOfShape (CostructuredArrow G.op Y) (ModuleCat.{w} R) :=
    hasColimitsOfShape_of_finallySmall _ _
  inferInstanceAs (HasColimit _)

variable {Y : E} [IsCofiltered (StructuredArrow Y G)]

omit [EssentiallySmall.{w} C] [LocallySmall.{w} E] in
theorem isFiltered_costructuredArrow_op : IsFiltered (CostructuredArrow G.op (op Y)) :=
  .of_equivalence (structuredArrowOpEquivalence G Y)

theorem preservesColimitsOfShape_costructuredArrow_op :
    PreservesColimitsOfShape (CostructuredArrow G.op (op Y)) (forget (ModuleCat.{w} R)) :=
  have := isFiltered_costructuredArrow_op G (Y := Y)
  have : FinallySmall.{w} (CostructuredArrow G.op (op Y)) := finallySmall_of_essentiallySmall _
  Functor.Final.preservesColimitsOfShape_of_final (FinallySmall.fromFilteredFinalModel.{w} _) _

variable {W : Cᵒᵖ ⥤ ModuleCat.{w} R} {P : Eᵒᵖ ⥤ ModuleCat.{w} R} (η : W ⟶ G.op ⋙ P)
  [P.IsLeftKanExtension η]

/-- The value of a left Kan extension at an object over which the functor is flat is a filtered
colimit, so every element comes from one value. -/
theorem exists_map_unit_eq (z : P.obj (op Y)) :
    ∃ (U : C) (a : Y ⟶ G.obj U) (s : W.obj (op U)), P.map a.op (η.app (op U) s) = z := by
  have := preservesColimitsOfShape_costructuredArrow_op G (Y := Y) (R := R)
  have := hasPointwiseLeftKanExtension_op G W
  obtain ⟨i, s, rfl⟩ := Concrete.isColimit_exists_rep _
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension P η (op Y)) z
  exact ⟨i.left.unop, i.hom.unop, s, rfl⟩

/-- An element vanishes in the filtered colimit, if it vanishes in one value. -/
theorem exists_map_eq_zero {U : C} (a : Y ⟶ G.obj U) (s : W.obj (op U))
    (h : P.map a.op (η.app (op U) s) = 0) :
    ∃ (U' : C) (f : U' ⟶ U) (a' : Y ⟶ G.obj U'), a' ≫ G.map f = a ∧ W.map f.op s = 0 := by
  have := isFiltered_costructuredArrow_op G (Y := Y)
  have := preservesColimitsOfShape_costructuredArrow_op G (Y := Y) (R := R)
  have := hasPointwiseLeftKanExtension_op G W
  let i : CostructuredArrow G.op (op Y) := CostructuredArrow.mk a.op
  obtain ⟨k, f, g, e⟩ := Concrete.isColimit_exists_of_rep_eq _
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension P η (op Y)) (i := i) (j := i) s 0
      (h.trans (map_zero _).symm)
  exact ⟨k.left.unop, f.left.unop, k.hom.unop, congrArg Quiver.Hom.unop (CostructuredArrow.w f),
    e.trans (map_zero _)⟩

end

section

variable [EssentiallySmall.{w} C] [LocallySmall.{w} E] {J : GrothendieckTopology C}
  {T : GrothendieckTopology E} {G : C ⥤ E} [IsLocallyFlat T G] {R : Type w} [Ring R]
  [T.WEqualsLocallyBijective (ModuleCat.{w} R)] [G.IsContinuous J T]
  {F : Sheaf J (ModuleCat.{w} R) ⥤ Sheaf T (ModuleCat.{w} R)}
  (adj : F ⊣ G.sheafPushforwardContinuous (ModuleCat.{w} R) J T) (L : Sheaf J (ModuleCat.{w} R))

/-- The map that takes the sections of a sheaf to their inverse images. -/
abbrev inverseImageUnit : L.obj ⟶ G.op ⋙ (F.obj L).obj := (adj.unit.app L).hom

omit [IsLocallyFlat T G] in
/-- The inverse image of a sheaf is locally the left Kan extension. -/
theorem exists_isLocallyBijective : ∃ (P : Eᵒᵖ ⥤ ModuleCat.{w} R) (η : L.obj ⟶ G.op ⋙ P)
    (c : P ⟶ (F.obj L).obj), P.IsLeftKanExtension η ∧ Presheaf.IsLocallyInjective T c ∧
      Presheaf.IsLocallySurjective T c ∧
        η ≫ Functor.whiskerLeft G.op c = inverseImageUnit adj L := by
  have := hasPointwiseLeftKanExtension_op G L.obj
  let P := G.op.leftKanExtension L.obj
  let η : L.obj ⟶ G.op ⋙ P := G.op.leftKanExtensionUnit L.obj
  let c : P ⟶ (F.obj L).obj := P.descOfIsLeftKanExtension η _ (inverseImageUnit adj L)
  have hc : η ≫ Functor.whiskerLeft G.op c = inverseImageUnit adj L :=
    P.descOfIsLeftKanExtension_fac η _ _
  have hW : T.W c := fun M hM ↦ by
    let e : ((F.obj L).obj ⟶ M) ≃ (P ⟶ M) :=
      ((fullyFaithfulSheafToPresheaf T _).homEquiv (Y := ⟨M, hM⟩)).symm.trans <|
        (adj.homEquiv L ⟨M, hM⟩).trans <| (fullyFaithfulSheafToPresheaf J _).homEquiv.trans
          (P.homEquivOfIsLeftKanExtension η M).symm
    have he (β : (F.obj L).obj ⟶ M) : c ≫ β = e β := by
      refine (P.homEquivOfIsLeftKanExtension η M).eq_symm_apply.2 ?_
      have h : adj.homEquiv L ⟨M, hM⟩ ⟨β⟩ = adj.unit.app L ≫
        (G.sheafPushforwardContinuous (ModuleCat.{w} R) J T).map ⟨β⟩ := adj.homEquiv_unit ..
      exact (congrArg (· ≫ Functor.whiskerLeft G.op β) hc).trans congr(($h).hom).symm
    exact (funext he : (fun β ↦ c ≫ β) = e) ▸ e.bijective
  obtain ⟨h₁, h₂⟩ := (T.W_iff_isLocallyBijective c).1 hW
  exact ⟨P, η, c, inferInstance, h₁, h₂, hc⟩

variable {L} {Y : E}

/-- The sections of the inverse image of a sheaf along a locally flat functor are locally inverse
images of sections. -/
theorem exists_map_inverseImageUnit_eq (z : (F.obj L).obj.obj (op Y)) :
    ∃ S ∈ T Y, ∀ ⦃Y' : E⦄ (a : Y' ⟶ Y), S a → ∃ (U : C) (g : Y' ⟶ G.obj U) (s : L.obj.obj (op U)),
      (F.obj L).obj.map a.op z =
        (F.obj L).obj.map g.op ((inverseImageUnit adj L).app (op U) s) := by
  obtain ⟨P, η, c, _, -, hc, h⟩ := exists_isLocallyBijective adj L
  let S : Sieve Y :=
    { arrows Y' a := ∃ (U : C) (g : Y' ⟶ G.obj U) (s : L.obj.obj (op U)),
        (F.obj L).obj.map a.op z = (F.obj L).obj.map g.op ((inverseImageUnit adj L).app (op U) s)
      downward_closed := by
        rintro Y' Y'' a ⟨U, g, s, h⟩ b
        exact ⟨U, b ≫ g, s, by
          rw [op_comp, Functor.map_comp_apply, h, op_comp, Functor.map_comp_apply]⟩ }
  refine ⟨S, T.transitive (hc.imageSieve_mem z) S ?_, fun _ _ h ↦ h⟩
  rintro Y' a ⟨y, hy⟩
  refine IsLocallyFlat.mem G fun Z b _ ↦ T.superset_covering (fun Z' d _ ↦ ?_) (T.top_mem _)
  obtain ⟨U, g, s, hs⟩ := exists_map_unit_eq G η (P.map b.op y)
  refine (S.pullback a).downward_closed (f := b) ⟨U, g, s, ?_⟩ d
  rw [op_comp, Functor.map_comp_apply]
  refine (congrArg ((F.obj L).obj.map b.op) hy.symm).trans ?_
  refine (congr($(c.naturality b.op) y)).symm.trans ((congrArg (c.app (op Z)) hs.symm).trans ?_)
  refine (congr($(c.naturality g.op) (η.app (op U) s))).trans ?_
  exact congrArg ((F.obj L).obj.map g.op) congr(($h).app (op U) s)

/-- An inverse image of a section is locally zero only if the section is. -/
theorem exists_map_eq_zero_of_map_inverseImageUnit {U : C} (g : Y ⟶ G.obj U)
    (s : L.obj.obj (op U))
    (h : (F.obj L).obj.map g.op ((inverseImageUnit adj L).app (op U) s) = 0) :
    ∃ S ∈ T Y, ∀ ⦃Y' : E⦄ (a : Y' ⟶ Y), S a → ∃ (U' : C) (f : U' ⟶ U) (g' : Y' ⟶ G.obj U'),
      a ≫ g = g' ≫ G.map f ∧ L.obj.map f.op s = 0 := by
  obtain ⟨P, η, c, _, hc, -, h'⟩ := exists_isLocallyBijective adj L
  let S : Sieve Y :=
    { arrows Y' a := ∃ (U' : C) (f : U' ⟶ U) (g' : Y' ⟶ G.obj U'),
        a ≫ g = g' ≫ G.map f ∧ L.obj.map f.op s = 0
      downward_closed := by
        rintro Y' Y'' a ⟨U', f, g', h, h'⟩ b
        exact ⟨U', f, b ≫ g', by rw [Category.assoc, h, Category.assoc], h'⟩ }
  refine ⟨S, T.transitive (hc.equalizerSieve_mem (P.map g.op (η.app (op U) s)) 0 ?_) S ?_,
    fun _ _ h ↦ h⟩
  · rw [map_zero]
    refine (congr($(c.naturality g.op) (η.app (op U) s))).trans (Eq.trans ?_ h)
    exact congrArg ((F.obj L).obj.map g.op) congr(($h').app (op U) s)
  · intro Y' a ha
    refine IsLocallyFlat.mem G fun Z b _ ↦ T.superset_covering (fun Z' d _ ↦ ?_) (T.top_mem _)
    have h₀ : P.map (b ≫ a ≫ g).op (η.app (op U) s) = 0 := by
      have ha : P.map a.op (P.map g.op (η.app (op U) s)) = P.map a.op 0 := ha
      rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ha, map_zero, map_zero]
    obtain ⟨U', f, g', hg, hs⟩ := exists_map_eq_zero G η _ s h₀
    exact (S.pullback a).downward_closed (f := b)
      ⟨U', f, g', (Category.assoc ..).trans hg.symm, hs⟩ d

include adj in
/-- The inverse image of sheaves of modules along a locally flat functor preserves monomorphisms. -/
theorem IsLocallyFlat.preservesMonomorphisms [T.HasSheafCompose (forget (ModuleCat.{w} R))] :
    F.PreservesMonomorphisms := by
  refine ⟨fun {L L'} f hf ↦ ?_⟩
  have hm : Mono f.hom := (sheafToPresheaf J (ModuleCat.{w} R)).map_mono f
  have hf' (U : Cᵒᵖ) : Function.Injective (f.hom.app U) :=
    (ModuleCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hm U)
  have hn (U : Cᵒᵖ) (s : L.obj.obj U) : (F.map f).hom.app _ ((inverseImageUnit adj L).app U s) =
      (inverseImageUnit adj L').app U (f.hom.app U s) :=
    congr(($(adj.unit.naturality f)).hom.app U s).symm
  suffices Sheaf.IsLocallyInjective (F.map f) from Sheaf.mono_of_isLocallyInjective _
  refine ⟨fun {Y} x y h ↦ ?_⟩
  obtain ⟨S, hS, h₁⟩ := exists_map_inverseImageUnit_eq adj (x - y)
  refine T.transitive hS _ fun Y' a ha ↦ ?_
  obtain ⟨U, g, s, hs⟩ := h₁ a ha
  obtain ⟨S', hS', h₂⟩ := exists_map_eq_zero_of_map_inverseImageUnit adj g (f.hom.app _ s) <| by
    rw [← hn]
    refine (congr($((F.map f).hom.naturality g.op) _)).symm.trans ?_
    refine (congrArg ((F.map f).hom.app _) hs.symm).trans ?_
    refine (congr($((F.map f).hom.naturality a.op) (x - y))).trans ?_
    exact (congrArg ((F.obj L').obj.map a.op) ((map_sub _ x y).trans (sub_eq_zero.2 h))).trans
      (map_zero _)
  refine T.superset_covering (fun Y'' b hb ↦ ?_) hS'
  obtain ⟨U', f', g', e, h₃⟩ := h₂ b hb
  have h₄ : L.obj.map f'.op s = 0 := hf' _ <| by
    rw [map_zero]
    exact (congr($(f.hom.naturality f'.op) s)).trans h₃
  have h₅ : (F.obj L).obj.map (b ≫ a).op (x - y) = 0 := by
    rw [op_comp, Functor.map_comp_apply, hs, ← Functor.map_comp_apply, ← op_comp, e, op_comp,
      Functor.map_comp_apply]
    have e' : (F.obj L).obj.map (G.map f').op ((inverseImageUnit adj L).app (op U) s) =
        (inverseImageUnit adj L).app (op U') (L.obj.map f'.op s) :=
      congr($((inverseImageUnit adj L).naturality f'.op) s).symm
    rw [e', h₄, map_zero, map_zero]
  rwa [map_sub, sub_eq_zero] at h₅

end

end CategoryTheory.GrothendieckTopology
