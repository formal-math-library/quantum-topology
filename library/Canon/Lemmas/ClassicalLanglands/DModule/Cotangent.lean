import Canon.Lemmas.ClassicalLanglands.DModule.SymbolLocalization

/-!
# The charts of the cotangent bundle

For a smooth scheme `X` in characteristic zero the algebra `gr D_X` is quasi-coherent, so that the
chart `Spec gr D_X(U)` of `T*X` over an affine open `U` is the part of `T*X` over `U`.

## Main results

* `ClassicalLanglands.functionSymbols_coequifibered`: `gr D_X` is quasi-coherent.
* `ClassicalLanglands.isPullback_cotangentChartHom`, `ClassicalLanglands.range_cotangentChart`: the
  charts are the parts over the affine opens.
* `ClassicalLanglands.isOpenEmbedding_comap_restrictSymbols`,
  `ClassicalLanglands.range_comap_restrictSymbols`: smaller charts in larger ones.
* `ClassicalLanglands.cotangentChart_eq_iff`: two chart points agree when they come from one point
  of a smaller chart.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Topology

attribute [local instance] sectionsAlgebra operatorsRing symbolRingCommRing

/-- What holds of the object, the maps and the projection in both cases holds of those given by
cases. -/
private theorem dite_over {C : Type*} [Category C] {S : C} {ι : Type*} {B : ι → Over S} {p : Prop}
    [Decidable p] {a : p → Σ T : Over S, ∀ i, B i ⟶ T} {b : ¬p → Σ T : Over S, ∀ i, B i ⟶ T}
    (P : ∀ T : C, (∀ i, (B i).left ⟶ T) → (T ⟶ S) → Prop)
    (ha : ∀ h, P (a h).1.left (fun i => ((a h).2 i).left) (a h).1.hom)
    (hb : ∀ h, P (b h).1.left (fun i => ((b h).2 i).left) (b h).1.hom) :
    P (dite p a b).1.left (fun i => ((dite p a b).2 i).left) (dite p a b).1.hom := by
  by_cases h : p
  · rw [dif_pos h]; exact ha h
  · rw [dif_neg h]; exact hb h

section Ring

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

open Scheme.AffineZariskiSite in
open scoped Classical in
/-- What holds of the scheme glued from the charts if `gr D_X` is quasi-coherent, and of `X`
otherwise, holds of the cotangent bundle with its charts and its projection. -/
private theorem cotangentBundle_cases (P : ∀ T : Scheme.{u}, (∀ U : X.left.affineOpens,
      Spec (CommRingCat.of (SymbolRing X U.1)) ⟶ T) → (T ⟶ X.left) → Prop)
    (h₁ : ∀ h : (functionSymbols X).Coequifibered,
      P (relativeGluingData h).glued (relativeGluingData h).cover.f (relativeGluingData h).toBase)
    (h₂ : ¬ (functionSymbols X).Coequifibered → P X.left (cotangentChartBase X) (𝟙 _)) :
    P (cotangentBundle X) (cotangentChartHom X) (cotangentProjection X) :=
  dite_over (B := fun U : X.left.affineOpens => Over.mk (cotangentChartBase X U)) P h₁ h₂

/-- The projection in a chart, as a map of schemes. -/
theorem cotangentChartHom_projection (U : X.left.affineOpens) :
    cotangentChartHom X U ≫ cotangentProjection X = cotangentChartBase X U :=
  Over.w ((cotangentGluing X).2 U)

/-- The projection in a chart. -/
theorem cotangentProjection_cotangentChart (U : X.left.affineOpens)
    (p : PrimeSpectrum (SymbolRing X U.1)) :
    cotangentProjection X (cotangentChart X U p) = cotangentChartBase X U p :=
  congr($(cotangentChartHom_projection X U) p)

/-- The maps to `X` of two charts agree, as maps of schemes. -/
theorem cotangentChartBase_restrict {U V : X.left.affineOpens} (h : V.1 ≤ U.1) :
    Spec.map (CommRingCat.ofHom (restrictSymbols X h)) ≫ cotangentChartBase X U =
      cotangentChartBase X V := by
  rw [cotangentChartBase, cotangentChartBase, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← functionSymbol_restrict, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc]
  exact congrArg _ (U.2.map_fromSpec V.2 (homOfLE h).op)

/-- The maps to `X` of two charts agree. -/
theorem cotangentChartBase_comap_restrictSymbols {U V : X.left.affineOpens} (h : V.1 ≤ U.1)
    (p : PrimeSpectrum (SymbolRing X V.1)) :
    cotangentChartBase X U (PrimeSpectrum.comap (restrictSymbols X h) p) =
      cotangentChartBase X V p :=
  congr($(cotangentChartBase_restrict X h) p)

/-- The chart over an affine open lies over it. -/
theorem cotangentChartBase_mem (U : X.left.affineOpens) (p : PrimeSpectrum (SymbolRing X U.1)) :
    cotangentChartBase X U p ∈ U.1 :=
  U.2.range_fromSpec.le ⟨PrimeSpectrum.comap (functionSymbol X U.1) p, rfl⟩

/-- Restriction of charts composes. -/
theorem comap_restrictSymbols_comap {U V W : X.left.Opens} (h : V ≤ U) (h' : W ≤ V)
    (p : PrimeSpectrum (SymbolRing X W)) :
    PrimeSpectrum.comap (restrictSymbols X h) (PrimeSpectrum.comap (restrictSymbols X h') p) =
      PrimeSpectrum.comap (restrictSymbols X (h'.trans h)) p := by
  rw [← PrimeSpectrum.comap_comp_apply, restrictSymbols_comp]

section Coequifibered

open Scheme.AffineZariskiSite

variable {X} (hX : (functionSymbols X).Coequifibered)
include hX

/-- If `gr D_X` is quasi-coherent, the chart over an affine open is the part of `T*X` over it. -/
theorem isPullback_cotangentChartHom_of_coequifibered (U : X.left.affineOpens) :
    IsPullback (cotangentChartHom X U)
      (Spec.map (CommRingCat.ofHom (functionSymbol X U.1)) ≫ U.2.isoSpec.inv)
      (cotangentProjection X) U.1.ι :=
  cotangentBundle_cases X (fun _ c π => IsPullback (c U) _ π _)
    (fun _ => ((relativeGluingData hX).isPullback_natTrans_ι_toBase U).flip) (absurd hX)

/-- If `gr D_X` is quasi-coherent, the charts of `T*X` are open immersions. -/
private theorem isOpenImmersion_cotangentChartHom_of_coequifibered (U : X.left.affineOpens) :
    IsOpenImmersion (cotangentChartHom X U) :=
  MorphismProperty.of_isPullback (isPullback_cotangentChartHom_of_coequifibered hX U).flip
    (inferInstanceAs (IsOpenImmersion U.1.ι))

/-- If `gr D_X` is quasi-coherent, the chart over a basic open is an open part of that over the
affine open. -/
theorem isOpenImmersion_specMap_restrictSymbols {U W : X.left.affineOpens} (g : Γ(X.left, U.1))
    (e : X.left.basicOpen g = W.1) (h : W.1 ≤ U.1) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (restrictSymbols X h))) ∧
      Spec.map (CommRingCat.ofHom (restrictSymbols X h)) ≫ cotangentChartHom X U =
        cotangentChartHom X W := by
  let i : (show X.left.AffineZariskiSite from W) ⟶ U :=
    homOfLE (show @LE.le X.left.AffineZariskiSite _ W U from ⟨g, e⟩)
  have : ((relativeGluingData hX).functor ⋙ Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
  have hw := cotangentBundle_cases X
    (fun _ c _ => Spec.map (CommRingCat.ofHom (restrictSymbols X h)) ≫ c U = c W)
    (fun _ => Limits.colimit.w (relativeGluingData hX).functor i) (absurd hX)
  have := isOpenImmersion_cotangentChartHom_of_coequifibered hX U
  have : IsOpenImmersion (_ ≫ cotangentChartHom X U) :=
    hw.symm ▸ isOpenImmersion_cotangentChartHom_of_coequifibered hX W
  exact ⟨.of_comp _ (cotangentChartHom X U), hw⟩

end Coequifibered

/-- A chart restricts to the charts inside it, as maps of schemes. -/
theorem cotangentChartHom_restrict {U V : X.left.affineOpens} (h : V.1 ≤ U.1) :
    Spec.map (CommRingCat.ofHom (restrictSymbols X h)) ≫ cotangentChartHom X U =
      cotangentChartHom X V := by
  by_cases hX : (functionSymbols X).Coequifibered
  · -- the two maps agree on the charts over common basic opens
    refine Scheme.hom_ext_of_forall _ _ fun p => ?_
    have hp := cotangentChartBase_mem X V p
    obtain ⟨f, g, e, hf⟩ := exists_basicOpen_le_affine_inter V.2 U.2 _ ⟨hp, h hp⟩
    let W : X.left.affineOpens := ⟨X.left.basicOpen f, V.2.basicOpen f⟩
    have hW : W.1 ≤ V.1 := X.left.basicOpen_le f
    obtain ⟨hj, h₁⟩ := isOpenImmersion_specMap_restrictSymbols hX (W := W) f rfl hW
    obtain ⟨-, h₂⟩ := isOpenImmersion_specMap_restrictSymbols hX (W := W) g e.symm (hW.trans h)
    let j := Spec.map (CommRingCat.ofHom (restrictSymbols X hW))
    refine ⟨j.opensRange, ?_, ?_⟩
    · have := isOpenImmersion_cotangentChartHom_of_coequifibered hX V
      obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback
        (isPullback_cotangentChartHom_of_coequifibered hX W) (cotangentChartHom X V p)
        ⟨cotangentChartBase X V p, hf⟩ (cotangentProjection_cotangentChart X V p)
      exact ⟨q, (cotangentChartHom X V).isOpenEmbedding.injective (congr($h₁ q).trans hq)⟩
    · rw [← cancel_epi j.isoOpensRange.hom, Scheme.Hom.isoOpensRange_hom_ι_assoc,
        Scheme.Hom.isoOpensRange_hom_ι_assoc, h₁, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, restrictSymbols_comp, h₂]
  · -- the charts are their maps to `X`
    exact cotangentBundle_cases X
      (fun _ c _ => Spec.map (CommRingCat.ofHom (restrictSymbols X h)) ≫ c U = c V)
      (fun h => absurd h hX) fun _ => cotangentChartBase_restrict X h

/-- A chart restricts to the charts inside it. -/
theorem cotangentChart_comap_restrictSymbols {U V : X.left.affineOpens} (h : V.1 ≤ U.1)
    (p : PrimeSpectrum (SymbolRing X V.1)) :
    cotangentChart X U (PrimeSpectrum.comap (restrictSymbols X h) p) = cotangentChart X V p :=
  congr($(cotangentChartHom_restrict X h) p)

end Ring

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

theorem isOpenEmbedding_comap_restrictSymbols_of_eq_basicOpen {U W : X.left.affineOpens}
    (g : Γ(X.left, U.1)) (e : W.1 = X.left.basicOpen g) (h : W.1 ≤ U.1) :
    IsOpenEmbedding (PrimeSpectrum.comap (restrictSymbols X h)) ∧
      Set.range (PrimeSpectrum.comap (restrictSymbols X h)) =
        cotangentChartBase X U ⁻¹' (W.1 : Set X.left) := by
  obtain ⟨W, hW⟩ := W
  subst e
  refine ⟨isOpenEmbedding_comap_restrictSymbols_basicOpen U.2 g,
    (range_comap_restrictSymbols_basicOpen U.2 g).trans ?_⟩
  ext p
  exact (cotangentChartBase_mem_basicOpen U g p).symm

/-- Around each point of `V ⊆ U` there is a common basic open of the two affine opens. -/
theorem exists_basicOpen_both {U V : X.left.affineOpens} (h : V.1 ≤ U.1) {x : X.left}
    (hx : x ∈ V.1) :
    ∃ (W : X.left.affineOpens) (hW : W.1 ≤ V.1), x ∈ W.1 ∧
      IsOpenEmbedding (PrimeSpectrum.comap (restrictSymbols X hW)) ∧
      Set.range (PrimeSpectrum.comap (restrictSymbols X hW)) =
        cotangentChartBase X V ⁻¹' (W.1 : Set X.left) ∧
      IsOpenEmbedding (PrimeSpectrum.comap (restrictSymbols X (hW.trans h))) := by
  obtain ⟨f, g, e, hxf⟩ := exists_basicOpen_le_affine_inter V.2 U.2 x ⟨hx, h hx⟩
  let W : X.left.affineOpens := ⟨X.left.basicOpen f, V.2.basicOpen f⟩
  obtain ⟨h₁, h₂⟩ := isOpenEmbedding_comap_restrictSymbols_of_eq_basicOpen (U := V) (W := W) f rfl
    (X.left.basicOpen_le f)
  exact ⟨W, X.left.basicOpen_le f, hxf, h₁, h₂,
    (isOpenEmbedding_comap_restrictSymbols_of_eq_basicOpen (W := W) g e _).1⟩

/-- For affine opens `V ⊆ U` the chart over `V` is open in the chart over `U`. -/
theorem isOpenEmbedding_comap_restrictSymbols {U V : X.left.affineOpens} (h : V.1 ≤ U.1) :
    IsOpenEmbedding (PrimeSpectrum.comap (restrictSymbols X h)) := by
  refine .of_continuous_injective_isOpenMap (PrimeSpectrum.continuous_comap _)
    (fun a b hab => ?_) fun O hO => ?_
  · have hbase : cotangentChartBase X V a = cotangentChartBase X V b := by
      rw [← cotangentChartBase_comap_restrictSymbols X h, hab,
        cotangentChartBase_comap_restrictSymbols X h]
    obtain ⟨W, hW, hxW, -, hr, hU⟩ := exists_basicOpen_both h (cotangentChartBase_mem X V a)
    obtain ⟨r, rfl⟩ : a ∈ Set.range (PrimeSpectrum.comap (restrictSymbols X hW)) := by
      rw [hr]; exact hxW
    obtain ⟨r', rfl⟩ : b ∈ Set.range (PrimeSpectrum.comap (restrictSymbols X hW)) :=
      hr.ge (hbase ▸ hxW : cotangentChartBase X V b ∈ W.1)
    rw [comap_restrictSymbols_comap, comap_restrictSymbols_comap] at hab
    rw [hU.injective hab]
  · refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨W, hW, hxW, -, hr, hU⟩ := exists_basicOpen_both h (cotangentChartBase_mem X V a)
    obtain ⟨r, rfl⟩ : a ∈ Set.range (PrimeSpectrum.comap (restrictSymbols X hW)) := by
      rw [hr]; exact hxW
    refine ⟨PrimeSpectrum.comap (restrictSymbols X (hW.trans h)) ''
      (PrimeSpectrum.comap (restrictSymbols X hW) ⁻¹' O), ?_,
      hU.isOpenMap _ (hO.preimage (PrimeSpectrum.continuous_comap _)), r, ha,
      (comap_restrictSymbols_comap X h hW r).symm⟩
    rintro _ ⟨r', hr', rfl⟩
    exact ⟨_, hr', comap_restrictSymbols_comap X h hW r'⟩

/-- For affine opens `V ⊆ U` the chart over `V` is the part over `V` of the chart over `U`. -/
theorem range_comap_restrictSymbols {U V : X.left.affineOpens} (h : V.1 ≤ U.1) :
    Set.range (PrimeSpectrum.comap (restrictSymbols X h)) =
      cotangentChartBase X U ⁻¹' (V.1 : Set X.left) := by
  ext p
  refine ⟨?_, fun hp => ?_⟩
  · rintro ⟨r, rfl⟩
    exact (congrArg (· ∈ V.1) (cotangentChartBase_comap_restrictSymbols X h r)).mpr
      (cotangentChartBase_mem X V r)
  · obtain ⟨f, g, e, hxf⟩ := exists_basicOpen_le_affine_inter V.2 U.2 (cotangentChartBase X U p)
      ⟨hp, cotangentChartBase_mem X U p⟩
    let W : X.left.affineOpens := ⟨X.left.basicOpen f, V.2.basicOpen f⟩
    obtain ⟨r, hr⟩ : p ∈ Set.range (PrimeSpectrum.comap
        (restrictSymbols X ((X.left.basicOpen_le f).trans h))) := by
      rw [(isOpenEmbedding_comap_restrictSymbols_of_eq_basicOpen (W := W) g e _).2]
      exact hxf
    exact ⟨PrimeSpectrum.comap (restrictSymbols X (X.left.basicOpen_le f)) r,
      (comap_restrictSymbols_comap X h _ r).trans hr⟩

/-- A point of the chart over `U` lying over `V ⊆ U` comes from the chart over `V`. -/
theorem exists_comap_restrictSymbols_eq {U V : X.left.affineOpens} (h : V.1 ≤ U.1)
    {p : PrimeSpectrum (SymbolRing X U.1)} (hp : cotangentChartBase X U p ∈ V.1) :
    ∃ r, PrimeSpectrum.comap (restrictSymbols X h) r = p :=
  (range_comap_restrictSymbols h).ge hp

/-- `isLocalization_restrictSymbols` with the basic open given up to equality. -/
private theorem isLocalization_restrictSymbols_of_eq {U W : X.left.Opens} (hU : IsAffineOpen U)
    (g : Γ(X.left, U)) (hW : W = X.left.basicOpen g) (h : W ≤ U) :
    letI := (restrictSymbols X h).toAlgebra
    IsLocalization.Away (functionSymbol X U g) (SymbolRing X W) := by
  subst hW
  exact isLocalization_restrictSymbols hU g

variable (X) in
/-- On a smooth scheme in characteristic zero `gr D_X` is quasi-coherent. -/
theorem functionSymbols_coequifibered : (functionSymbols X).Coequifibered :=
  Scheme.AffineZariskiSite.coequifibered_iff_forall_isLocalizationAway.2 fun U f =>
    isLocalization_restrictSymbols_of_eq (U := (Opposite.op U).unop.toOpens)
      (W := (Opposite.op (U.basicOpen f)).unop.toOpens) U.2 f rfl _

/-- The chart over `U` is the part of `T*X` over `U`, as a scheme. -/
theorem isPullback_cotangentChartHom (U : X.left.affineOpens) :
    IsPullback (cotangentChartHom X U)
      (Spec.map (CommRingCat.ofHom (functionSymbol X U.1)) ≫ U.2.isoSpec.inv)
      (cotangentProjection X) U.1.ι :=
  isPullback_cotangentChartHom_of_coequifibered (functionSymbols_coequifibered X) U

/-- The charts of `T*X` are open immersions. -/
theorem isOpenImmersion_cotangentChartHom (U : X.left.affineOpens) :
    IsOpenImmersion (cotangentChartHom X U) :=
  isOpenImmersion_cotangentChartHom_of_coequifibered (functionSymbols_coequifibered X) U

/-- The charts of `T*X` are open. -/
theorem isOpenEmbedding_cotangentChart (U : X.left.affineOpens) :
    IsOpenEmbedding (cotangentChart X U) :=
  have := isOpenImmersion_cotangentChartHom U
  (cotangentChartHom X U).isOpenEmbedding

/-- The chart over `U` is the part of `T*X` over `U`. -/
theorem range_cotangentChart (U : X.left.affineOpens) :
    Set.range (cotangentChart X U) = cotangentProjection X ⁻¹' (U.1 : Set X.left) := by
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨p, rfl⟩
    rw [Set.mem_preimage, cotangentProjection_cotangentChart]
    exact cotangentChartBase_mem X U p
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_cotangentChartHom U) x
      ⟨_, hx⟩ rfl
    exact ⟨p, hp⟩

/-- Two chart points give the same point of `T*X` exactly when they come from one point of a chart
inside both. -/
theorem cotangentChart_eq_iff {U V : X.left.affineOpens} {p : PrimeSpectrum (SymbolRing X U.1)}
    {q : PrimeSpectrum (SymbolRing X V.1)} :
    cotangentChart X U p = cotangentChart X V q ↔
      ∃ (W : X.left.affineOpens) (h₁ : W.1 ≤ U.1) (h₂ : W.1 ≤ V.1) (r : _),
        PrimeSpectrum.comap (restrictSymbols X h₁) r = p ∧
          PrimeSpectrum.comap (restrictSymbols X h₂) r = q := by
  refine ⟨fun e => ?_, fun ⟨W, h₁, h₂, r, e₁, e₂⟩ => ?_⟩
  · have hx : cotangentChartBase X U p = cotangentChartBase X V q := by
      rw [← cotangentProjection_cotangentChart, e, cotangentProjection_cotangentChart]
    obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
      (U := U.1 ⊓ V.1) (x := cotangentChartBase X U p)
      ⟨cotangentChartBase_mem X U p, hx ▸ cotangentChartBase_mem X V q⟩
    obtain ⟨r, rfl⟩ := exists_comap_restrictSymbols_eq (V := ⟨W, hW⟩) (hle.trans inf_le_left) hxW
    obtain ⟨r', rfl⟩ := exists_comap_restrictSymbols_eq (V := ⟨W, hW⟩) (hle.trans inf_le_right)
      (p := q) (hx ▸ hxW)
    obtain rfl := (isOpenEmbedding_cotangentChart ⟨W, hW⟩).injective
      ((cotangentChart_comap_restrictSymbols X (V := ⟨W, hW⟩) _ r).symm.trans
        (e.trans (cotangentChart_comap_restrictSymbols X (V := ⟨W, hW⟩) _ r')))
    exact ⟨_, _, _, r, rfl, rfl⟩
  · rw [← e₁, ← e₂, cotangentChart_comap_restrictSymbols X h₁,
      cotangentChart_comap_restrictSymbols X h₂]

/-- Subsets of `T*X` that are open in every chart are open. -/
theorem isOpen_of_forall_cotangentChart {s : Set (cotangentBundle X)}
    (hs : ∀ U, IsOpen (cotangentChart X U ⁻¹' s)) : IsOpen s := by
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨U, hU, hxU, -⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
    (U := ⊤) (x := cotangentProjection X x) trivial
  obtain ⟨p, rfl⟩ := (range_cotangentChart ⟨U, hU⟩).ge hxU
  exact ⟨_, Set.image_preimage_subset _ _,
    (isOpenEmbedding_cotangentChart ⟨U, hU⟩).isOpenMap _ (hs _), p, hx, rfl⟩

end ClassicalLanglands
