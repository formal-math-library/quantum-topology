import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityInverseImage
import Canon.Lemmas.DerivedGeometry.SmoothPoints.ValuePoints

/-!
# The singularities over a point with values in a ring

A point of a prestack with values in `K` is given by many affines over the prestack. The points of
the singularities over it are the same for all of them: along a map of affines that keeps the values
inverse images are an equivalence, and keep the subsets in which a point lies.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 8.1.5.

## Main results

* `DerivedGeometry.Prestack.bijective_inverseImage`
* `DerivedGeometry.Prestack.liesInCondition_inverseImage_iff`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat
open SSet (edgeClass)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {w w' w'' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

section Charts

variable {K K' K'' : Type u} [CommRing K] [CommRing K'] [CommRing K'']
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
  {ev' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'}
  {ev'' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w'')).1 →+* K''}
  {v : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K'}

/-- Functionals on one chart, through two homotopic maps. -/
private theorem apply_eq_of_edgeClass_eq (B : chartFunctionals Y w ev)
    {c : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {d d' : Edge c.1 w} {φ φ'}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ d.edge)
    (hφ' : (algebraEdge φ').edge = (dgPoints.algebra Y).app _ d'.edge)
    (h : edgeClass d = edgeClass d') (ξ) :
    (B.1 ⟨c, d, φ, hφ⟩).1 ξ = (B.1 ⟨c, d', φ', hφ'⟩).1 ξ := by
  have := quasicategory_dgPoints Y
  have t : Nonempty (Edge.CompStruct (Edge.id c.1) d' d) :=
    (TwoCells.nonempty_compStruct_iff _ _ _).2
      ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans
        ((Category.id_comp _).trans h.symm))
  exact (apply_eq_of_isRelatedClass ev B (c := ⟨c, d, φ, hφ⟩) (D := ⟨c, d', φ', hφ'⟩) (.id c) t
    (algebraEdge_id_dgPoints c.1) ξ ξ (isRelatedClass_self _ ξ)).symm

/-- Along a map that keeps the values all functionals are inverse images. -/
private theorem exists_isChartPullback {g : Edge w w'}
    (hev : CarriesEvaluation g (RingHom.id K') v ev') (B : chartFunctionals Y w' ev') :
    ∃ A : chartFunctionals Y w v, IsChartPullback g (RingHom.id K') A B := by
  have := quasicategory_dgPoints Y
  have hex := fun c : SmoothChartAt Y w => exists_pushChart c g
  choose d φ hφ hd using hex
  have hA := fun c : SmoothChartAt Y w => DG.exists_singularityFunctionals_map (v' := c.eval v)
    (RingHom.id K')
    (fun r => (apply_eval_eq_of_push (carriesEvaluation_iff.1 hev) (hφ c) (hd c) r).symm)
    (B.1 ⟨c.chart, d c, φ c, hφ c⟩)
  choose A hA using hA
  refine ⟨⟨A, agreeAlong_iff.2 fun c c' e a ψ ta ta' he ξ ξ' h => ?_⟩,
    carriesEvaluation_iff.1 hev, fun c d' φ' hφ' t ξ => ?_⟩
  · have t : Nonempty (Edge.CompStruct (chartEdge e) c'.edge c.edge) :=
      (TwoCells.nonempty_compStruct_iff _ _ _).2 <|
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ta').trans <|
          ((TwoCells.nonempty_compStruct_iff _ _ _).1 ta).symm.trans <|
            (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨.compId _⟩
    have key := apply_eq_of_isRelatedClass ev' B (c := ⟨c.chart, d c, φ c, hφ c⟩)
      (D := ⟨c'.chart, d c', φ c', hφ c'⟩) e (nonempty_compStruct_push t (hd c) (hd c')) he ξ ξ' h
    exact (hA c' ξ').trans (key.trans (hA c ξ).symm)
  · exact (apply_eq_of_edgeClass_eq B hφ' (hφ c)
      (((TwoCells.nonempty_compStruct_iff _ _ _).1 t).symm.trans
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 (hd c))) ξ).trans (hA c ξ).symm

/-- They are so for one family only. -/
private theorem IsChartPullback.unique {g : Edge w w'} {B : chartFunctionals Y w' ev'}
    {A A' : chartFunctionals Y w v} (h : IsChartPullback g (RingHom.id K') A B)
    (h' : IsChartPullback g (RingHom.id K') A' B) : A = A' :=
  Subtype.ext (funext fun c => Subtype.ext (AddMonoidHom.ext fun ξ =>
    (exists_pushChart c g).elim fun d hd => hd.elim fun φ hφ =>
      (h.2 c d φ hφ.1 hφ.2 ξ).symm.trans (h'.2 c d φ hφ.1 hφ.2 ξ)))

/-- Inverse images along a map, from those along its composite with an injective map of values. -/
private theorem IsChartPullback.of_comp {g : Edge w w'} {f : Edge w' w''} {d : Edge w w''}
    {γ : K →+* K'} {ν : K' →+* K''} (hν : Function.Injective ν)
    {A : chartFunctionals Y w ev} {A' : chartFunctionals Y w' ev'} {B : chartFunctionals Y w'' ev''}
    (t : Nonempty (Edge.CompStruct g f d)) (hev : CarriesEvaluation g γ ev ev')
    (h : IsChartPullback f ν A' B) (h' : IsChartPullback d (ν.comp γ) A B) :
    IsChartPullback g γ A A' := by
  have := quasicategory_dgPoints Y
  refine ⟨carriesEvaluation_iff.1 hev, fun c e φ hφ te ξ => hν ?_⟩
  obtain ⟨b, χ, hχ, tb⟩ := exists_pushChart ⟨c.chart, e, φ, hφ⟩ f
  refine (h.2 ⟨c.chart, e, φ, hφ⟩ b χ hχ tb ξ).symm.trans (h'.2 c b χ hχ ?_ ξ)
  rw [TwoCells.nonempty_compStruct_iff] at t te tb ⊢
  rw [← t, ← Category.assoc, te, tb]

end Charts

variable {K : Type u} [CommRing K]
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
  {ev' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K} {g : Edge w w'}

section Points

variable (hev : CarriesEvaluation g (RingHom.id K) ev ev')

include hev in
/-- Each point over `ev` maps to one over `ev'` with the same values. -/
private theorem exists_pointOver (v : PointAbove Y w ev) :
    ∃ (x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (b : Edge w' x)
      (ε : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →+* v.value)
      (f : Edge v.point x) (d : Edge w x), CarriesEvaluation b (algebraMap K v.value) ev' ε ∧
        Nonempty (Edge.CompStruct v.edge f d) ∧ Nonempty (Edge.CompStruct g b d) ∧
          CarriesEvaluation f (RingHom.id v.value) v.eval ε := by
  obtain ⟨x, b, ε, hx, hb⟩ := exists_isValuePoint ev' (algebraMap K v.value)
  obtain ⟨d, t⟩ := exists_composite_edge g b
  obtain ⟨f, s, hf⟩ := hx.exists_edge v.over (hev.comp t hb)
  exact ⟨x, b, ε, f, d, hb, s, t, hf⟩

/-- Two points over `ev'` got from one over `ev` map to a common one. -/
private theorem exists_common_target {v : PointAbove Y w ev} {v' : PointAbove Y w' ev'}
    {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {b : Edge w' x}
    {ε : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →+* v.value}
    {f₀ : Edge v.point x} {d₀ : Edge w x} {f : Edge v.point v'.point} {d : Edge w v'.point}
    {δ : v.value →+* v'.value} (hδ : ∀ r, δ (algebraMap K v.value r) = algebraMap K v'.value r)
    (hb : CarriesEvaluation b (algebraMap K v.value) ev' ε)
    (s₀ : Nonempty (Edge.CompStruct v.edge f₀ d₀)) (t₀ : Nonempty (Edge.CompStruct g b d₀))
    (h₀ : CarriesEvaluation f₀ (RingHom.id v.value) v.eval ε)
    (s : Nonempty (Edge.CompStruct v.edge f d)) (t : Nonempty (Edge.CompStruct g v'.edge d))
    (h : CarriesEvaluation f δ v.eval v'.eval) :
    ∃ (x' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (b' : Edge w' x')
      (ε' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x')).1 →+* v'.value)
      (m : Edge x x') (c : Edge v'.point x') (r : Edge v.point x'),
        CarriesEvaluation b' (algebraMap K v'.value) ev' ε' ∧
        Nonempty (Edge.CompStruct b m b') ∧ CarriesEvaluation m δ ε ε' ∧
        Nonempty (Edge.CompStruct v'.edge c b') ∧
        CarriesEvaluation c (RingHom.id v'.value) v'.eval ε' ∧
        Nonempty (Edge.CompStruct f₀ m r) ∧ Nonempty (Edge.CompStruct f c r) := by
  have := quasicategory_dgPoints Y
  obtain ⟨x', c, ε', hx', hc⟩ := exists_isValuePoint v'.eval (RingHom.id v'.value)
  obtain ⟨b', tb⟩ := exists_composite_edge v'.edge c
  have hb' : CarriesEvaluation b' (algebraMap K v'.value) ev' ε' := v'.over.comp tb hc
  have ha : CarriesEvaluation b (algebraMap K v'.value) ev' (δ.comp ε) :=
    fun r => (hδ (ev' r)).symm.trans (congrArg δ (hb r))
  obtain ⟨m, tm, hm⟩ := hx'.exists_edge ha hb'
  have hm : CarriesEvaluation m δ ε ε' := hm
  obtain ⟨r, hr⟩ := exists_composite_edge f c
  obtain ⟨r', hr'⟩ := exists_composite_edge f₀ m
  obtain ⟨d', hd'⟩ := exists_composite_edge g b'
  refine ⟨x', b', ε', m, c, r, hb', tm, hm, tb, hc, ?_, hr⟩
  have key : edgeClass r' = edgeClass r := by
    refine hx'.edgeClass_eq (a := v.edge) (c := d') (η := δ.comp v.eval) ?_ ?_
      (h₀.comp hr' hm) (h.comp hr hc)
    · rw [TwoCells.nonempty_compStruct_iff] at *
      rw [← hr', ← Category.assoc, s₀, ← t₀, Category.assoc, tm, hd']
    · rw [TwoCells.nonempty_compStruct_iff] at *
      rw [← hr, ← Category.assoc, s, ← t, Category.assoc, tb, hd']
  rw [TwoCells.nonempty_compStruct_iff] at hr' ⊢
  exact hr'.trans key

end Points

section Functionals

variable (B : singularityFibre Y w' ev') {v : PointAbove Y w ev} {u : PointAbove Y w' ev'}
  {A : chartFunctionals Y v.point v.eval}

/-- Inverse images along two ways to a common point. -/
private theorem isChartPullback_of_square {v' u' : PointAbove Y w' ev'} {f₀ : Edge v.point u.point}
    {f : Edge v.point v'.point} {m : Edge u.point u'.point} {c : Edge v'.point u'.point}
    {r : Edge v.point u'.point} {δ₀ : v.value →+* u.value} {δ : v.value →+* v'.value}
    {μ : u.value →+* u'.value} {ν : v'.value →+* u'.value} (hν : Function.Injective ν)
    (hμν : ∀ x, μ (δ₀ x) = ν (δ x)) (hA : IsChartPullback f₀ δ₀ A (functionalsAt u B))
    (hμ : ∀ x, μ (algebraMap K u.value x) = algebraMap K u'.value x)
    (hν' : ∀ x, ν (algebraMap K v'.value x) = algebraMap K u'.value x)
    (tm : Nonempty (Edge.CompStruct u.edge m u'.edge)) (hm : CarriesEvaluation m μ u.eval u'.eval)
    (tc : Nonempty (Edge.CompStruct v'.edge c u'.edge)) (hc : CarriesEvaluation c ν v'.eval u'.eval)
    (hr : Nonempty (Edge.CompStruct f₀ m r)) (hr' : Nonempty (Edge.CompStruct f c r))
    (h : CarriesEvaluation f δ v.eval v'.eval) : IsChartPullback f δ A (functionalsAt v' B) := by
  have h₂ := hA.comp hr (isChartPullback_functionalsAt B hμ tm hm)
  rw [show μ.comp δ₀ = ν.comp δ from RingHom.ext hμν] at h₂
  exact IsChartPullback.of_comp hν hr' h (isChartPullback_functionalsAt B hν' tc hc) h₂

/-- Functionals with common inverse images. -/
private theorem isChartPullback_of_target {v' : PointAbove Y w ev} {h : Edge v.point v'.point}
    {f : Edge v'.point u.point} {r : Edge v.point u.point} {γ : v.value →+* v'.value}
    {ν : v'.value →+* u.value} {μ : v.value →+* u.value} (hν : Function.Injective ν)
    (hμ : ∀ x, μ x = ν (γ x)) {A' : chartFunctionals Y v'.point v'.eval}
    (hr : Nonempty (Edge.CompStruct h f r)) (hh : CarriesEvaluation h γ v.eval v'.eval)
    (h₁ : IsChartPullback f ν A' (functionalsAt u B))
    (h₂ : IsChartPullback r μ A (functionalsAt u B)) : IsChartPullback h γ A A' := by
  obtain rfl : μ = ν.comp γ := RingHom.ext hμ
  exact IsChartPullback.of_comp hν hr hh h₁ h₂

end Functionals

variable (hev : CarriesEvaluation g (RingHom.id K) ev ev')

include hev in
/-- The functionals at a point over `ev`, from a point of the singularities over `ev'`. -/
private theorem exists_functionals (B : singularityFibre Y w' ev') (v : PointAbove Y w ev) :
    ∃ A : chartFunctionals Y v.point v.eval, ∀ (v' : PointAbove Y w' ev')
      (f : Edge v.point v'.point) (δ : v.value →+* v'.value) (d : Edge w v'.point),
        Nonempty (Edge.CompStruct v.edge f d) → Nonempty (Edge.CompStruct g v'.edge d) →
          (∀ r, δ (algebraMap K v.value r) = algebraMap K v'.value r) →
            CarriesEvaluation f δ v.eval v'.eval → IsChartPullback f δ A (functionalsAt v' B) := by
  obtain ⟨x, b, ε, f₀, d₀, hb, s₀, t₀, h₀⟩ := exists_pointOver hev v
  let u : PointAbove Y w' ev' := ⟨v.value, x, b, ε, hb⟩
  have h₀' : CarriesEvaluation (w := v.point) (w' := u.point) f₀ (RingHom.id v.value) v.eval
    u.eval := h₀
  have hex := exists_isChartPullback (w := v.point) (w' := u.point) (v := v.eval) (ev' := u.eval)
    (g := f₀) h₀' (functionalsAt u B)
  obtain ⟨A, hA⟩ := hex
  refine ⟨A, fun v' f δ d s t hδ h => ?_⟩
  have hct := exists_common_target hδ hb s₀ t₀ h₀ s t h
  obtain ⟨x', b', ε', m, c, r, hb', tm, hm, tb, hc, hr, hr'⟩ := hct
  let u' : PointAbove Y w' ev' := ⟨v'.value, x', b', ε', hb'⟩
  exact isChartPullback_of_square B (v := v) (v' := v') (u := u) (u' := u')
    (δ₀ := RingHom.id v.value) (ν := RingHom.id v'.value) Function.injective_id (fun _ => rfl) hA hδ
      (fun _ => rfl) tm hm tb hc hr hr' h

include hev in
/-- Every point of the singularities over `ev'` is an inverse image. -/
private theorem exists_isInverseImage (B : singularityFibre Y w' ev') :
    ∃ A : singularityFibre Y w ev, IsInverseImage g (RingHom.id K) A B := by
  have := quasicategory_dgPoints Y
  have hA := exists_functionals hev B
  choose A hA using hA
  have hcomp (v v' : PointAbove Y w ev) (h : Edge v.point v'.point) (γ : v.value →ₐ[K] v'.value)
      (th : Nonempty (Edge.CompStruct v.edge h v'.edge))
      (hh : CarriesEvaluation h γ v.eval v'.eval) : IsChartPullback h γ (A v) (A v') := by
    obtain ⟨x, b, ε, f, d, hb, s, t, hf⟩ := exists_pointOver hev v'
    let u : PointAbove Y w' ev' := ⟨v'.value, x, b, ε, hb⟩
    obtain ⟨r, hr⟩ := exists_composite_edge h f
    have h₁ := hA v' u f (RingHom.id v'.value) d s t (fun _ => rfl) hf
    have h₂ := hA v u r γ d ?_ t γ.commutes (hh.comp hr hf)
    · exact isChartPullback_of_target B (u := u) (ν := RingHom.id v'.value) (μ := γ)
        Function.injective_id (fun _ => rfl) hr hh h₁ h₂
    · rw [TwoCells.nonempty_compStruct_iff] at *
      rw [← hr, ← Category.assoc, th, s]
  let S : singularityFibre Y w ev :=
    ⟨fun v => (A v).1, fun v v' h γ th hh => (hcomp v v' h γ th hh).agreeAlong⟩
  exact ⟨S, hev, fun v v' f δ d t t' hδ h => (hA v v' f δ d t t' hδ h).agreeAlong⟩

/-- **Inverse images along a map of points that keeps the values are an equivalence.** -/
theorem bijective_inverseImage : Function.Bijective (inverseImage hev) := by
  refine ⟨fun A A' h => singularityFibre.ext (funext fun v => ?_), fun B =>
    (exists_isInverseImage hev B).imp fun _ h => h.eq_inverseImage.symm⟩
  obtain ⟨x, b, ε, f, d, hb, s, t, hf⟩ := exists_pointOver hev v
  let u : PointAbove Y w' ev' := ⟨v.value, x, b, ε, hb⟩
  have hA := (isInverseImage_inverseImage hev A).functionalsAt (u := v) (u' := u)
    (δ := RingHom.id v.value) s t (fun _ => rfl) hf
  have hA' := (isInverseImage_inverseImage hev A').functionalsAt (u := v) (u' := u)
    (δ := RingHom.id v.value) s t (fun _ => rfl) hf
  rw [h] at hA
  exact congrArg Subtype.val (hA.unique hA')

/-- They are linear. -/
theorem exists_linearEquiv_inverseImage :
    ∃ Φ : singularityFibre Y w ev ≃ₗ[K] singularityFibre Y w' ev',
      ∀ A, Φ A = inverseImage hev A := by
  have h (A : singularityFibre Y w ev) := (isInverseImage_inverseImage hev A).2
  let Φ : singularityFibre Y w ev →ₗ[K] singularityFibre Y w' ev' :=
    { toFun := inverseImage hev
      map_add' := fun A B => (IsInverseImage.eq_inverseImage ⟨hev,
        fun v v' f δ d t t' hδ hv c c' e d' s s' ξ ξ' hξ =>
          (congrArg₂ (· + ·) (h A v v' f δ d t t' hδ hv c c' e d' s s' ξ ξ' hξ)
            (h B v v' f δ d t t' hδ hv c c' e d' s s' ξ ξ' hξ)).trans (map_add δ _ _).symm⟩).symm
      map_smul' := fun r A => (IsInverseImage.eq_inverseImage ⟨hev,
        fun v v' f δ d t t' hδ hv c c' e d' s s' ξ ξ' hξ => by
          show r • ((inverseImage hev A).1 v' c').1 ξ' = δ (r • (A.1 v c).1 ξ)
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, hδ,
            h A v v' f δ d t t' hδ hv c c' e d' s s' ξ ξ' hξ, RingHom.id_apply]⟩).symm }
  exact ⟨LinearEquiv.ofBijective Φ (bijective_inverseImage hev), fun _ => rfl⟩

/-- **They keep the subsets of the singularities.** -/
theorem liesInCondition_inverseImage_iff {N : SupportCondition Y} {A : singularityFibre Y w ev} :
    LiesInCondition Y w' ev' N (inverseImage hev A) ↔ LiesInCondition Y w ev N A := by
  refine ⟨fun h v hv c => ?_, fun h v hv c => ?_⟩
  · obtain ⟨x, b, ε, f, d, hb, s, t, hf⟩ := exists_pointOver hev v
    let u : PointAbove Y w' ev' := ⟨v.value, x, b, ε, hb⟩
    have hA := (isInverseImage_inverseImage hev A).functionalsAt (u := v) (u' := u)
      (δ := RingHom.id v.value) s t (fun _ => rfl) hf
    obtain ⟨e, φ, hφ, te⟩ := exists_pushChart c f
    have : IsDomain u.value := hv
    have key := DG.functionalPoint_eq_of_injective (γ := RingHom.id v.value) Function.injective_id
      (apply_eval_eq_of_push hA.1 hφ te) (hA.2 c e φ hφ te)
    exact (congrArg (· ∈ N c.chart) key).mp (h u ⟨c.chart, e, φ, hφ⟩)
  · have : IsDomain (v.along hev).value := hv
    exact h (v.along hev) c

end DerivedGeometry.Prestack

end
