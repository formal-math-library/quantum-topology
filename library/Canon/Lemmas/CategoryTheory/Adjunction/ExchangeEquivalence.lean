import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionOfCounit

/-!
# Exchange maps and equivalences

Let `g ⊣ g'` and `p ⊣ p'` be adjunctions in a square `e : f p ⟶ g q`; at `w` its exchange map
`f (g' w) ⟶ p' (q w)` is adjunct to `e` followed by the counit of `g`.  Whether it is invertible
can be tested on any universal maps standing for the two values of the right adjoints, and so it
does not change when the category of `w` or the category of values of `p` is replaced by an
equivalent one.

## Main results

* `CategoryTheory.Adjunction.isIso_exchangeMap_iff_of_universal_counit`: the test.
* `CategoryTheory.Adjunction.isIso_exchangeMap_iff_of_natIso`: invariance under isomorphisms.
* `CategoryTheory.Adjunction.isIso_exchangeMap_of_source_equivalence`,
  `CategoryTheory.Adjunction.isIso_exchangeMap_of_target_equivalence`,
  `CategoryTheory.Adjunction.isIso_exchangeMap_of_domain_equivalence`: invariance under
  equivalences.
-/

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {C : Type u₃} [Category.{v₃} C] {T : Type u₄} [Category.{v₄} T]
  {g : A ⥤ C} {g' : C ⥤ A} (adjg : g ⊣ g') {f : A ⥤ B}
  {p : B ⥤ T} {p' : T ⥤ B} (adjp : p ⊣ p') {q : C ⥤ T} (e : f ⋙ p ⟶ g ⋙ q)

/-- The counit is universal among the maps out of values of the left adjoint. -/
theorem bijective_map_comp_counit (w : C) (V : A) :
    Function.Bijective fun z : V ⟶ g'.obj w => g.map z ≫ adjg.counit.app w :=
  (funext fun z => adjg.homEquiv_counit V w z : ⇑(adjg.homEquiv V w).symm = _) ▸
    (adjg.homEquiv V w).symm.bijective

/-- Invertibility of an exchange map, read on universal maps standing for the values of the two
right adjoints. -/
theorem isIso_exchangeMap_iff_of_universal_counit {w : C} {r : A} {r' : B} (c : g.obj r ⟶ w)
    (c' : p.obj r' ⟶ q.obj w) (hc : ∀ V, Function.Bijective fun z : V ⟶ r => g.map z ≫ c)
    (hc' : ∀ V, Function.Bijective fun z : V ⟶ r' => p.map z ≫ c') (d : f.obj r ⟶ r')
    (hd : p.map d ≫ c' = e.app r ≫ q.map c) :
    IsIso (exchangeMap adjg adjp e w) ↔ IsIso d := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_universal_counit adjg c hc
  obtain ⟨φ', hφ'⟩ := exists_iso_of_universal_counit adjp c' hc'
  have he := e.naturality φ.hom
  dsimp only [Functor.comp_obj, Functor.comp_map] at he
  have key : f.map φ.hom ≫ exchangeMap adjg adjp e w = d ≫ φ'.hom := by
    apply (adjp.homEquiv _ _).symm.injective
    rw [exchangeMap, ← adjp.homEquiv_naturality_left, Equiv.symm_apply_apply, adjp.homEquiv_counit,
      p.map_comp, Category.assoc, hφ', hd, reassoc_of% he, ← Functor.map_comp q, hφ]
  rw [← isIso_comp_left_iff (f.map φ.hom), key, isIso_comp_right_iff]

/-- An exchange map is invertible at an object if it is so at an isomorphic one. -/
theorem isIso_exchangeMap_of_iso {w w' : C} (i : w ≅ w') [IsIso (exchangeMap adjg adjp e w)] :
    IsIso (exchangeMap adjg adjp e w') :=
  IsIso.of_isIso_fac_left (exchangeMap_naturality adjg adjp e i.hom)

/-- Replacing `q` by an isomorphic functor does not change invertibility of exchange maps. -/
theorem isIso_exchangeMap_iff_of_natIso {q' : C ⥤ T} (θ : q ≅ q') (e' : f ⋙ p ⟶ g ⋙ q')
    (he : ∀ a, e'.app a = e.app a ≫ θ.hom.app (g.obj a)) (w : C) :
    IsIso (exchangeMap adjg adjp e' w) ↔ IsIso (exchangeMap adjg adjp e w) := by
  have hn := θ.hom.naturality (adjg.counit.app w)
  dsimp only [Functor.id_obj, Functor.comp_obj] at hn
  have key : exchangeMap adjg adjp e' w = exchangeMap adjg adjp e w ≫ p'.map (θ.hom.app w) := by
    rw [exchangeMap, exchangeMap, ← adjp.homEquiv_naturality_right, he, Category.assoc,
      Category.assoc, ← hn]
  rw [key, isIso_comp_right_iff]

/-- **Exchange maps along an equivalence of the sources.**  If `g` is `g₀` followed by an
equivalence `π`, the square of `g` has invertible exchange maps when that of `g₀` has. -/
theorem isIso_exchangeMap_of_source_equivalence {C₀ : Type u₅} [Category.{v₅} C₀] {g₀ : A ⥤ C₀}
    {g₀' : C₀ ⥤ A} (adj₀ : g₀ ⊣ g₀') {π : C₀ ⥤ C} [π.IsEquivalence] (β : g ≅ g₀ ⋙ π)
    (e₀ : f ⋙ p ⟶ g₀ ⋙ π ⋙ q) (he : ∀ a, e₀.app a = e.app a ≫ q.map (β.hom.app a))
    (h : ∀ w₀, IsIso (exchangeMap adj₀ adjp e₀ w₀)) (w : C) :
    IsIso (exchangeMap adjg adjp e w) := by
  let w₀ := π.objPreimage w
  suffices h₀ : IsIso (exchangeMap adjg adjp e (π.obj w₀)) from
    isIso_exchangeMap_of_iso adjg adjp e (π.objObjPreimageIso w)
  refine (isIso_exchangeMap_iff_of_universal_counit adjg adjp e
    (β.hom.app _ ≫ π.map (adj₀.counit.app w₀)) (adjp.counit.app _) (fun V => ?_) (fun V => ?_)
    (exchangeMap adj₀ adjp e₀ w₀) ?_).2 (h w₀)
  · simpa using bijective_transport_counit adj₀ (Functor.leftUnitor g ≪≫ β) w₀ V
  · exact adjp.bijective_map_comp_counit (q.obj (π.obj w₀)) V
  · refine ((adjp.homEquiv_counit _ _ _).symm.trans
      ((adjp.homEquiv _ _).symm_apply_apply _)).trans ?_
    rw [he, Category.assoc, Functor.map_comp]
    rfl

/-- **Exchange maps along an equivalence of the targets.**  If `p` and `q` are `p₀` and `q₀`
followed by an equivalence `Ψ`, the square has invertible exchange maps when that of `p₀` has. -/
theorem isIso_exchangeMap_of_target_equivalence {T₀ : Type u₅} [Category.{v₅} T₀] {p₀ : B ⥤ T₀}
    {p₀' : T₀ ⥤ B} (adj₀ : p₀ ⊣ p₀') {q₀ : C ⥤ T₀} {Ψ : T₀ ⥤ T} [Ψ.IsEquivalence]
    (βp : p ≅ p₀ ⋙ Ψ) (βq : q ≅ q₀ ⋙ Ψ) (e₀ : f ⋙ p₀ ⟶ g ⋙ q₀)
    (he : ∀ a, e.app a ≫ βq.hom.app (g.obj a) = βp.hom.app (f.obj a) ≫ Ψ.map (e₀.app a))
    (w : C) [IsIso (exchangeMap adjg adj₀ e₀ w)] :
    IsIso (exchangeMap adjg adjp e w) := by
  refine (isIso_exchangeMap_iff_of_universal_counit adjg adjp e (adjg.counit.app w)
    ((βp.hom.app _ ≫ Ψ.map (adj₀.counit.app (q₀.obj w))) ≫ βq.inv.app w)
    (fun V => ?_) (fun V => ?_) (exchangeMap adjg adj₀ e₀ w) ?_).2 inferInstance
  · exact adjg.bijective_map_comp_counit w V
  · have hb := ((βq.app w).symm.homToEquiv (Z := p.obj V)).bijective.comp
      (bijective_transport_counit adj₀ (Functor.leftUnitor p ≪≫ βp) (q₀.obj w) V)
    simpa [Function.comp_def] using hb
  · have hd : p₀.map (exchangeMap adjg adj₀ e₀ w) ≫ adj₀.counit.app (q₀.obj w) =
        e₀.app (g'.obj w) ≫ q₀.map (adjg.counit.app w) :=
      (adj₀.homEquiv_counit _ _ _).symm.trans ((adj₀.homEquiv _ _).symm_apply_apply _)
    have hb := βp.hom.naturality (exchangeMap adjg adj₀ e₀ w)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hb
    have hq := βq.hom.naturality (adjg.counit.app w)
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hq
    rw [← cancel_mono (βq.hom.app w)]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [reassoc_of% hb, Category.comp_id, ← Ψ.map_comp]
    dsimp only [Functor.id_obj] at hd ⊢
    rw [hd, Ψ.map_comp, ← reassoc_of% (he (g'.obj w)), hq]

/-- **Exchange maps along an equivalence into the first corner.**  If `g₁` and `f₁` are an
equivalence `π` followed by `g` and `f`, the square of `g₁` has invertible exchange maps when that
of `g` has. -/
theorem isIso_exchangeMap_of_domain_equivalence {A₁ : Type u₅} [Category.{v₅} A₁] {g₁ : A₁ ⥤ C}
    {g₁' : C ⥤ A₁} (adj₁ : g₁ ⊣ g₁') {f₁ : A₁ ⥤ B} {π : A₁ ⥤ A} [π.IsEquivalence]
    (βg : g₁ ≅ π ⋙ g) (βf : f₁ ≅ π ⋙ f) (e₁ : f₁ ⋙ p ⟶ g₁ ⋙ q)
    (he : ∀ a, e₁.app a ≫ q.map (βg.hom.app a) = p.map (βf.hom.app a) ≫ e.app (π.obj a))
    (w : C) [IsIso (exchangeMap adjg adjp e w)] : IsIso (exchangeMap adj₁ adjp e₁ w) := by
  have hd : p.map (exchangeMap adj₁ adjp e₁ w) ≫ adjp.counit.app (q.obj w) =
      e₁.app (g₁'.obj w) ≫ q.map (adj₁.counit.app w) :=
    (adjp.homEquiv_counit _ _ _).symm.trans ((adjp.homEquiv _ _).symm_apply_apply _)
  have h := (isIso_exchangeMap_iff_of_universal_counit adjg adjp e (w := w)
    (βg.inv.app (g₁'.obj w) ≫ adj₁.counit.app w) (adjp.counit.app (q.obj w))
    (fun V => ?_) (fun V => adjp.bijective_map_comp_counit (q.obj w) V)
    (βf.inv.app (g₁'.obj w) ≫ exchangeMap adj₁ adjp e₁ w) ?_).1 inferInstance
  · exact IsIso.of_isIso_comp_left (βf.inv.app (g₁'.obj w)) _
  · simpa using bijective_transport_counit adj₁ (βg.symm ≪≫ (Functor.rightUnitor g₁).symm) w V
  · rw [p.map_comp, Category.assoc, hd, ← cancel_epi (p.map (βf.hom.app (g₁'.obj w))),
      ← p.map_comp_assoc, Iso.hom_inv_id_app, p.map_id, Category.id_comp, ← reassoc_of% he,
      ← q.map_comp, Iso.hom_inv_id_app_assoc]

end CategoryTheory.Adjunction
