/-
Colimits of strong maps.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.CoCartesian
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackColimit
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.InfinityCat.Stable.JointlyConservative

/-!
# Colimits of strong maps

Let `d : A ⟶ B` be a monomorphism between coCartesian fibrations over the nerve of a category that
keeps coCartesian edges, and let the map between the fibres over `s` preserve the colimits of shape
`J`, which exist in the fibre of `A`.  Then the fibre over `s` of the strong maps from `K` to `B`
has colimits of shape `J`, and a cocone is a colimit cocone if and only if its values at the
vertices of `K` are.

## Main results

* `InfinityCat.strongMaps.exists_isPullback_fibre`
* `InfinityCat.strongMaps.exists_isColimitCocone`
* `InfinityCat.strongMaps.isColimitCocone_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.strongMaps

variable {A B N K J T : SSet.{u}} {d : A ⟶ B}

/-- A map out of the product with the union of the vertices is determined at the vertices. -/
theorem vertices_hom_ext {Y : SSet.{u}} {x y : (vertices K : SSet.{u}) ⊗ T ⟶ Y}
    (h : ∀ w : (vertices K : SSet.{u}) _⦋0⦌,
      lift (SSet.const w) (𝟙 T) ≫ x = lift (SSet.const w) (𝟙 T) ≫ y) : x = y := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨v, hv⟩ := (mem_vertices_iff _).1 z.1.2
  have hz : z = (lift (SSet.const ⟨v, (mem_vertices_iff _).2 ⟨v, const_app_vertex v v⟩⟩) (𝟙 T) :
      T ⟶ (vertices K : SSet.{u}) ⊗ T).app Δ z.2 := Prod.ext (Subtype.ext hv.symm) rfl
  rw [hz]
  exact congrArg (fun φ : T ⟶ Y => φ.app Δ z.2) (h _)

/-- In the fibre product of maps out of `K` to `E` and of maps out of a simplicial subset `L` to
`E₀`, along a map `m` that preserves colimits, colimits exist and are taken at the vertices. -/
theorem exists_isColimitCocone_of_isPullback {P E E₀ : SSet.{u}} [Quasicategory E]
    [Quasicategory E₀] {L : K.Subcomplex} {m : E₀ ⟶ E} {a : P ⟶ (ihom (L : SSet.{u})).obj E₀}
    {b : P ⟶ (ihom K).obj E}
    (sq : IsPullback a b ((ihom (L : SSet.{u})).map m) ((MonoidalClosed.pre L.ι).app E))
    (hc : HasColimitsOfShape J E₀) (hm : PreservesColimitsOfShape J m)
    {e : K _⦋0⦌ → (P ⟶ E₀)} (ha : ∀ w, a ≫ SSet.evalAt _ w = e w.1)
    (hb : ∀ v, b ≫ SSet.evalAt _ v = e v ≫ m) (hL : ∀ v, v ∈ L.obj (op ⦋0⦌)) (q : J ⟶ P) :
    ∃ (h : J ⊗ Δ[1] ⟶ P) (x : P _⦋0⦌), ι₀ ≫ h = q ∧ IsColimitCocone h x ∧
      ∀ v, IsColimitCocone (h ≫ e v) ((e v).app _ x) := by
  obtain ⟨h₁, x₁, hq₁, hh₁, hv₁⟩ := exists_isColimitCocone_evalAt (q ≫ a) fun w => hc _
  obtain ⟨h₂, x₂, hq₂, hh₂, hv₂⟩ := exists_isColimitCocone_evalAt (q ≫ b) fun v => by
    obtain ⟨c, y, hc₀, hy⟩ := hc (q ≫ e v)
    refine ⟨c ≫ m, _, ?_, hm _ _ hy⟩
    rw [← Category.assoc, hc₀, Category.assoc, Category.assoc, hb]
  let f := (ihom (L : SSet.{u})).map m
  let g := (MonoidalClosed.pre L.ι).app E
  have hf (w : (L : SSet.{u}) _⦋0⦌) : f ≫ SSet.evalAt _ w = SSet.evalAt _ w ≫ m :=
    map_evalVertex m w
  have hg (w : (L : SSet.{u}) _⦋0⦌) : g ≫ SSet.evalAt _ w = SSet.evalAt _ w.1 := by
    have h := MonoidalClosed.uncurry_pre_app E (𝟙 _) L.ι
    rw [Category.id_comp] at h
    refine (comp_evalAt g w).trans ((congrArg (_ ≫ ·) h).trans ?_)
    refine Eq.trans ?_ ((comp_evalAt (𝟙 _) w.1).symm.trans (Category.id_comp _))
    rw [lift_whiskerRight_assoc]
    rfl
  have hf₁ : IsColimitCocone (h₁ ≫ f) (f.app _ x₁) :=
    isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hh₁.1) fun w => by
      have := hm _ _ (hv₁ w)
      rw [Category.assoc, ← hf, ← Category.assoc] at this
      exact (congrArg (fun φ => IsColimitCocone ((h₁ ≫ f) ≫ SSet.evalAt _ w) (φ.app _ x₁))
        (hf w)).mpr this
  have hf₂ : IsColimitCocone (h₂ ≫ g) (g.app _ x₂) :=
    isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hh₂.1) fun w => by
      have := hv₂ w.1
      rw [← hg, ← Category.assoc] at this
      exact this
  obtain ⟨h, x, hhq, hh, rfl, rfl, -⟩ := exists_isColimitCocone_pullback
    (isIsofibration_pre L.ι) sq q hq₁ hh₁ hf₁ hq₂ hh₂ hf₂
  refine ⟨h, x, hhq, hh, fun v => ?_⟩
  have hv := hv₁ ⟨v, hL v⟩
  rw [Category.assoc] at hv
  exact (congrArg (fun φ => IsColimitCocone (h ≫ φ) (φ.app _ x)) (ha ⟨v, hL v⟩)).mp hv

variable [Mono d] {p : B ⟶ N} (v₀ : K _⦋0⦌) (s : N _⦋0⦌)

/-- The value of the strong maps over `s` at a vertex. -/
noncomputable abbrev fibreEval (v : K _⦋0⦌) :
    (fibre (proj d p v₀) s : SSet.{u}) ⟶ (fibre (d ≫ p) s : SSet.{u}) :=
  fibreMap (eval d p v) (eval_comp_comp d p v v₀) s

/-- **The strong maps over `s` are a fibre product**: maps from `K` to the fibre of `B`, with values
at the vertices of `K` in the fibre of `A`. -/
theorem exists_isPullback_fibre :
    ∃ (a : (fibre (proj d p v₀) s : SSet.{u}) ⟶
        (ihom (vertices K : SSet.{u})).obj (fibre (d ≫ p) s : SSet.{u}))
      (b : (fibre (proj d p v₀) s : SSet.{u}) ⟶ (ihom K).obj (fibre p s : SSet.{u})),
      IsPullback a b ((ihom _).map (fibreMap d rfl s))
        ((MonoidalClosed.pre (vertices K).ι).app (fibre p s : SSet.{u})) ∧
      (∀ w : (vertices K : SSet.{u}) _⦋0⦌, a ≫ SSet.evalAt _ w = fibreEval v₀ s w.1) ∧
      ∀ v : K _⦋0⦌, b ≫ SSet.evalAt _ v = fibreEval v₀ s v ≫ fibreMap d rfl s := by
  let P := (fibre (proj d p v₀) s : SSet.{u})
  obtain ⟨k, hk⟩ := exists_vertices_desc fun v : K _⦋0⦌ => fibreEval (d := d) (p := p) v₀ s v
  have hk' (w : (vertices K : SSet.{u}) _⦋0⦌) : lift (SSet.const w) (𝟙 P) ≫ k =
      fibreEval v₀ s w.1 :=
    SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun t => hk w.1 Δ _ t rfl
  let F : K ⊗ P ⟶ (fibre p s : SSet.{u}) :=
    Subcomplex.lift (family (fibre (proj d p v₀) s).ι) (range_le_fibre p s _ (by
      rw [family_comp _ v₀, fibre_ι_comp, comp_const]))
  have hF : F ≫ (fibre p s).ι = family (fibre (proj d p v₀) s).ι := rfl
  have hFv (v : K _⦋0⦌) : lift (SSet.const v) (𝟙 P) ≫ F = fibreEval v₀ s v ≫ fibreMap d rfl s := by
    rw [← cancel_mono (fibre p s).ι, Category.assoc, hF, const_family]
    rfl
  have hw : MonoidalClosed.curry k ≫ (ihom _).map (fibreMap d rfl s) =
      MonoidalClosed.curry F ≫ (MonoidalClosed.pre (vertices K).ι).app (fibre p s : SSet.{u}) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
    refine vertices_hom_ext fun w => ?_
    rw [reassoc_of% hk', lift_whiskerRight_assoc, ← hFv]
    rfl
  have hinj {T : SSet.{u}} {h h' : T ⟶ P} (e : h ≫ MonoidalClosed.curry F =
      h' ≫ MonoidalClosed.curry F) : h = h' := by
    rw [← cancel_mono (fibre (proj d p v₀) s).ι]
    refine hom_ext ?_
    have e' := congrArg MonoidalClosed.uncurry e =≫ (fibre p s).ι
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, Category.assoc, Category.assoc, hF] at e'
    exact (family_precomp _ _).trans (e'.trans (family_precomp _ _).symm)
  have H (c : PullbackCone ((ihom (vertices K : SSet.{u})).map (fibreMap d (rfl : d ≫ p = _) s))
      ((MonoidalClosed.pre (vertices K).ι).app (fibre p s : SSet.{u}))) :
      ∃ h : c.pt ⟶ P, h ≫ MonoidalClosed.curry k = c.fst ∧ h ≫ MonoidalClosed.curry F = c.snd := by
    have hv (v : K _⦋0⦌) : v ∈ (vertices K).obj (op ⦋0⦌) :=
      (mem_vertices_iff _).2 ⟨v, const_app_vertex v v⟩
    have hc (w : (vertices K : SSet.{u}) _⦋0⦌) : c.fst ≫ SSet.evalAt _ w ≫ fibreMap d rfl s =
        lift (SSet.const w.1) (𝟙 _) ≫ MonoidalClosed.uncurry c.snd := by
      have e := c.condition =≫ evalVertex _ w
      rw [Category.assoc, map_evalVertex] at e
      refine e.trans ((comp_evalAt _ w).trans ?_)
      rw [MonoidalClosed.uncurry_pre_app, lift_whiskerRight_assoc]
      rfl
    obtain ⟨h, hh, hhs, hha⟩ := exists_hom v₀ (MonoidalClosed.uncurry c.snd ≫ (fibre p s).ι)
      (SSet.const s) (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
      (fun v => c.fst ≫ SSet.evalAt _ ⟨v, hv v⟩ ≫ (fibre (d ≫ p) s).ι) fun v => by
        rw [← Category.assoc, ← hc ⟨v, hv v⟩]
        rfl
    let h' : c.pt ⟶ P := Subcomplex.lift h (range_le_fibre _ _ _ hhs)
    refine ⟨h', MonoidalClosed.uncurry_injective (vertices_hom_ext fun w => ?_),
      MonoidalClosed.uncurry_injective ?_⟩
    · have e : lift (SSet.const w) (𝟙 _) ≫ (vertices K : SSet.{u}) ◁ h' ≫ k =
          h' ≫ fibreEval v₀ s w.1 := by
        rw [← hk' w, comp_lift_assoc, comp_const, Category.comp_id, lift_whiskerLeft_assoc,
          Category.id_comp]
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, e, ← comp_evalAt,
        ← cancel_mono (fibre (d ≫ p) s).ι, Category.assoc]
      exact (hha w.1).trans (Category.assoc _ _ _).symm
    · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        ← cancel_mono (fibre p s).ι, Category.assoc, hF, ← family_precomp]
      exact hh
  refine ⟨MonoidalClosed.curry k, MonoidalClosed.curry F, ⟨⟨hw⟩, ⟨?_⟩⟩, fun w => ?_, fun v => ?_⟩
  · choose l hl₁ hl₂ using H
    exact PullbackCone.IsLimit.mk hw l hl₁ hl₂ fun c m _ h₂ => hinj (h₂.trans (hl₂ c).symm)
  · rw [comp_evalAt, MonoidalClosed.uncurry_curry, hk']
  · rw [comp_evalAt, MonoidalClosed.uncurry_curry, hFv]

section

variable {D : Type u} [Category.{0} D] {p : B ⟶ nerve D} (hA : IsCoCartesianFibration (d ≫ p))
  (hB : IsCoCartesianFibration p)
  (hd : ∀ e, IsCoCartesianEdge (d ≫ p) e → IsCoCartesianEdge p (d.app _ e))
  (s : (nerve D) _⦋0⦌)

include hA hB hd in
/-- The values at the vertices are jointly conservative. -/
theorem isInvertibleEdge_of_fibreEval {x y : (fibre (proj d p v₀) s : SSet.{u}) _⦋0⦌}
    (e : Edge x y) (he : ∀ v, IsInvertibleEdge (e.map (fibreEval v₀ s v))) :
    IsInvertibleEdge e := by
  have := hA.1
  have := innerFibration_proj hA.1 hB.1 v₀
  have := quasicategory_of_innerFibration (d ≫ p)
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre e (isCoCartesianEdge_proj hB hd v₀ fun v => by
    obtain ⟨f, g, ⟨c⟩, ⟨c'⟩⟩ := (he v).map (fibre (d ≫ p) s).ι
    exact isCoCartesianEdge_of_isInvertibleEdge hA.1 _ (isInvertibleEdge_of_left_right _ c c'))
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

omit hd in
include hA hB in
/-- **Colimits of strong maps exist and are taken at every vertex.** -/
theorem exists_isColimitCocone (hc : HasColimitsOfShape J (fibre (d ≫ p) s : SSet.{u}))
    (hdc : PreservesColimitsOfShape J (fibreMap d (rfl : d ≫ p = _) s))
    (q : J ⟶ (fibre (proj d p v₀) s : SSet.{u})) :
    ∃ (h : J ⊗ Δ[1] ⟶ (fibre (proj d p v₀) s : SSet.{u})) (x : _), ι₀ ≫ h = q ∧
      IsColimitCocone h x ∧
        ∀ v, IsColimitCocone (h ≫ fibreEval v₀ s v) ((fibreEval v₀ s v).app _ x) := by
  have := hA.1
  have := hB.1
  have := quasicategory_fibre (d ≫ p) s
  have := quasicategory_fibre p s
  obtain ⟨a, b, sq, ha, hb⟩ := exists_isPullback_fibre (d := d) (p := p) v₀ s
  exact exists_isColimitCocone_of_isPullback sq hc hdc ha hb
    (fun v => (mem_vertices_iff _).2 ⟨v, const_app_vertex v v⟩) q

include hA hB hd in
/-- **A cocone of strong maps is a colimit cocone if and only if it is one at every vertex.** -/
theorem isColimitCocone_iff (hc : HasColimitsOfShape J (fibre (d ≫ p) s : SSet.{u}))
    (hdc : PreservesColimitsOfShape J (fibreMap d (rfl : d ≫ p = _) s))
    {h : J ⊗ Δ[1] ⟶ (fibre (proj d p v₀) s : SSet.{u})}
    {x : (fibre (proj d p v₀) s : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x) :
    IsColimitCocone h x ↔
      ∀ v, IsColimitCocone (h ≫ fibreEval v₀ s v) ((fibreEval v₀ s v).app _ x) := by
  have := hA.1
  have := innerFibration_proj hA.1 hB.1 v₀
  have := quasicategory_fibre (d ≫ p) s
  have := quasicategory_fibre (proj d p v₀) s
  obtain ⟨c, y, hc₀, hcy, hcv⟩ := exists_isColimitCocone v₀ hA hB s hc hdc (ι₀ ≫ h)
  exact hcy.iff_forall_comp (isInvertibleEdge_of_fibreEval v₀ hA hB hd s) hcv hc₀.symm hx

end

end InfinityCat.strongMaps
