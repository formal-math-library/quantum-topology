/-
The Cauchy completion of a small linear category is the category of compact projective linear
presheaves on it.
-/
import Canon.CategoryTheory.Linear.CauchyTensor
import Canon.Lemmas.CategoryTheory.Linear.CompactProjectiveRetract
import Canon.Lemmas.CategoryTheory.Linear.LinearPresheafPresentable

/-!
# The Cauchy completion as the category of compact projective linear presheaves

Let `C` be a small `k`-linear category. An object of the Cauchy completion of `C` gives a linear
presheaf on `C`, by its morphisms from the objects of `C`. Every object of the Cauchy completion
is a retract of a finite sum of objects of `C`, so this functor is fully faithful and its values
are compact projective. Conversely, a compact projective linear presheaf is a quotient of a sum
of representable presheaves; the section of the quotient map factors through finitely many
summands, so the presheaf is a retract of a finite sum of representable presheaves, and the
idempotent splits in the Cauchy completion.

## Main definitions and results

* `CategoryTheory.cauchyCompletion.restrictedYoneda`
* `CategoryTheory.cauchyCompletion.compactProjectiveFunctor`, an equivalence.
* `CategoryTheory.cauchyCompletion.exists_equivalence_compactProjective`: the equivalence
  transported along a linear equivalence of the category of linear presheaves.
-/

noncomputable section

universe w v u

namespace CategoryTheory

open Limits Idempotents Opposite

namespace cauchyCompletion

section

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

instance : (incl k C).Full := inferInstanceAs (Mat_.embedding C ⋙ toKaroubi (Mat_ C)).Full

instance : (incl k C).Faithful :=
  inferInstanceAs (Mat_.embedding C ⋙ toKaroubi (Mat_ C)).Faithful

/-- Every object of the Cauchy completion is a retract of a finite sum of objects of `C`. -/
theorem exists_sum_comp_eq_id (P : cauchyCompletion k C) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → C) (p : ∀ i, P ⟶ (incl k C).obj (z i))
      (q : ∀ i, (incl k C).obj (z i) ⟶ P), ∑ i, p i ≫ q i = 𝟙 P := by
  let P' : Karoubi (Mat_ C) := P
  let e := Mat_.isoBiproductEmbedding P'.X
  let W (i : P'.X.ι) := (Mat_.embedding C).obj (P'.X.X i)
  refine ⟨P'.X.ι, inferInstance, P'.X.X,
    fun i => Karoubi.decompId_i P' ≫ (toKaroubi (Mat_ C)).map (e.hom ≫ biproduct.π W i),
    fun i => (toKaroubi (Mat_ C)).map (biproduct.ι W i ≫ e.inv) ≫ Karoubi.decompId_p P', ?_⟩
  change ∑ i : P'.X.ι, (Karoubi.decompId_i P' ≫ (toKaroubi (Mat_ C)).map
      (e.hom ≫ biproduct.π W i)) ≫ ((toKaroubi (Mat_ C)).map (biproduct.ι W i ≫ e.inv) ≫
      Karoubi.decompId_p P') = 𝟙 P'
  simp only [Category.assoc, ← Functor.map_comp_assoc, ← Preadditive.comp_sum,
    ← Preadditive.sum_comp, ← Functor.map_sum]
  rw [show e.hom ≫ ∑ j, biproduct.π W j ≫ biproduct.ι W j ≫ e.inv = 𝟙 P'.X from ?_]
  · rw [CategoryTheory.Functor.map_id, Category.id_comp, ← Karoubi.decompId]
  · simp only [← Category.assoc, ← Preadditive.sum_comp, W, biproduct.total]
    rw [Category.comp_id, e.hom_inv_id]

end

variable (k : Type w) [CommRing k] (C : Type w) [SmallCategory C] [Preadditive C] [Linear k C]

/-- An object of the Cauchy completion, as the linear presheaf of its morphisms from the objects
of `C`. -/
def restrictedYoneda : cauchyCompletion k C ⥤ Linear.LeftModule k C :=
  Linear.yonedaModule k (cauchyCompletion k C) ⋙ Linear.pullback k (incl k C)

instance : (restrictedYoneda k C).Additive where
  map_add {_ _ _ _} := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun h => Preadditive.comp_add _ _ _ h _ _)))

instance : (restrictedYoneda k C).Linear k where
  map_smul _ _ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun h => Linear.comp_smul _ _ _ h _ _)))

instance : (restrictedYoneda k C).Faithful where
  map_injective {P Q f g} h := by
    obtain ⟨ι, _, z, p, q, hs⟩ := exists_sum_comp_eq_id k C P
    have e (i : ι) : q i ≫ f = q i ≫ g :=
      congrArg (fun γ => (γ.hom.app (op (z i))).hom (q i)) h
    rw [← Category.id_comp f, ← Category.id_comp g, ← hs, Preadditive.sum_comp,
      Preadditive.sum_comp]
    simp only [Category.assoc, e]

instance : (restrictedYoneda k C).Full where
  map_surjective {P Q} φ := by
    obtain ⟨ι, _, z, p, q, hs⟩ := exists_sum_comp_eq_id k C P
    let val (i : ι) : (incl k C).obj (z i) ⟶ Q := (φ.hom.app (op (z i))).hom (q i)
    refine ⟨∑ i, p i ≫ val i, ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a =>
      ModuleCat.hom_ext (LinearMap.ext fun h => ?_)))⟩
    have e (h' : (incl k C).obj a.unop ⟶ P) :
        h' ≫ ∑ i, p i ≫ val i = (φ.hom.app a).hom h' := by
      have e' (i : ι) : h' ≫ p i ≫ val i = (φ.hom.app a).hom (h' ≫ p i ≫ q i) := by
        obtain ⟨f, hf⟩ := (incl k C).map_surjective (h' ≫ p i)
        have hn := congrArg (fun γ => γ.hom (q i)) (φ.hom.naturality f.op)
        rw [← Category.assoc, ← Category.assoc, ← hf]
        exact hn.symm
      refine (Preadditive.comp_sum ..).trans ((Finset.sum_congr rfl fun i _ => e' i).trans ?_)
      refine (map_sum (φ.hom.app a).hom _ _).symm.trans (congrArg (φ.hom.app a).hom ?_)
      exact (Preadditive.comp_sum Finset.univ h' fun i => p i ≫ q i).symm.trans
        ((congrArg (h' ≫ ·) hs).trans (Category.comp_id h'))
    exact e h

/-- The object of `C`, seen in the Cauchy completion, gives the presheaf that it represents. -/
def restrictedYonedaInclIso (x : C) :
    (restrictedYoneda k C).obj ((incl k C).obj x) ≅ (Linear.yonedaModule k C).obj x :=
  ((Linear.IsLinearPresheaf k C).isoMk (NatIso.ofComponents
    (fun a => (LinearEquiv.ofBijective
      ((incl k C).mapLinearMap k : (a.unop ⟶ x) →ₗ[k] _)
        ⟨(incl k C).map_injective, (incl k C).map_surjective⟩).toModuleIso)
    fun g => ModuleCat.hom_ext (LinearMap.ext fun f => (incl k C).map_comp g.unop f))).symm

/-- The presheaf of an object of the Cauchy completion is compact projective. -/
theorem isCompactProjective_restrictedYoneda (P : cauchyCompletion k C) :
    Linear.IsCompactProjective k ((restrictedYoneda k C).obj P) := by
  obtain ⟨ι, _, z, p, q, hs⟩ := exists_sum_comp_eq_id k C P
  refine Linear.isCompactProjective_of_sum (fun i => (Linear.yonedaModule k C).obj (z i))
    (fun i => Linear.isCompactProjective_yonedaModule k (z i))
    (fun i => (restrictedYonedaInclIso k C (z i)).inv ≫ (restrictedYoneda k C).map (q i))
    (fun i => (restrictedYoneda k C).map (p i) ≫ (restrictedYonedaInclIso k C (z i)).hom) ?_
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_sum, hs,
    CategoryTheory.Functor.map_id]

variable {C} in
/-- A compact projective linear presheaf is a retract of a finite sum of representable ones. -/
theorem exists_sum_comp_eq_id_of_isCompactProjective (F : Linear.LeftModule k C)
    (hF : Linear.IsCompactProjective k F) :
    ∃ (ι : Type w) (_ : Fintype ι) (z : ι → C) (v : ∀ i, F ⟶ (Linear.yonedaModule k C).obj (z i))
      (u : ∀ i, (Linear.yonedaModule k C).obj (z i) ⟶ F), ∑ i, v i ≫ u i = 𝟙 F := by
  classical
  let σ := Σ a : C, F.obj.obj (op a)
  let Y (j : σ) := (Linear.yonedaModule k C).obj j.1
  let p : ∐ Y ⟶ F := Sigma.desc fun j => Linear.yonedaModuleDesc F j.2
  have : Epi p := by
    refine ⟨fun {G} f g h => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a =>
      ModuleCat.hom_ext (LinearMap.ext fun s => ?_)))⟩
    have e := congrArg (fun γ => Sigma.ι Y ⟨a.unop, s⟩ ≫ γ) h
    dsimp only [p] at e
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc] at e
    have e' := congrArg (fun γ => (γ.hom.app a).hom (𝟙 a.unop)) e
    exact (congrArg (f.hom.app a).hom (Linear.yonedaModuleDesc_app_id F s)).symm.trans
      (e'.trans (congrArg (g.hom.app a).hom (Linear.yonedaModuleDesc_app_id F s)))
  have hproj : Projective F :=
    PrTensorLemmas.projective_of_preservesColimits_linearCoyoneda k F hF
  obtain ⟨s, hs⟩ := hproj.factors (𝟙 F) p
  have : PreservesColimitsOfSize.{w, w}
      ((linearCoyoneda k (Linear.LeftModule k C)).obj (op F)) := hF
  have hspan := PrTensorLemmas.iSup_range_ι_eq_top _ (isColimitOfPreserves
    ((linearCoyoneda k (Linear.LeftModule k C)).obj (op F)) (coproductIsCoproduct Y))
  let c := ((linearCoyoneda k (Linear.LeftModule k C)).obj (op F)).mapCocone
    (Cofan.mk _ (Sigma.ι Y))
  let s' : c.pt := s
  have hmem : s' ∈ ⨆ j : Discrete σ, LinearMap.range (c.ι.app j).hom := hspan ▸ Submodule.mem_top
  obtain ⟨t, ht, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ s').1 hmem
  choose v hv using ht
  let v' (i : t.support) : F ⟶ Y i.1.as := v i.1
  refine ⟨t.support, inferInstance, fun i => i.1.as.1, v',
    fun i => Linear.yonedaModuleDesc F i.1.as.2, ?_⟩
  rw [← hs, show s = ∑ i : t.support, v' i ≫ Sigma.ι Y i.1.as from ?_, Preadditive.sum_comp]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc]
    exact congrArg (v' i ≫ ·)
      (Sigma.ι_desc (fun j : σ => Linear.yonedaModuleDesc F j.2) i.1.as).symm
  · refine hsum.symm.trans ?_
    rw [Finsupp.sum, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun i _ => (hv i.1).symm

/-- The functor from the Cauchy completion to the compact projective linear presheaves. -/
def compactProjectiveFunctor : cauchyCompletion k C ⥤
    (Linear.IsCompactProjective k (X := Linear.LeftModule k C)).FullSubcategory :=
  (Linear.IsCompactProjective k).lift (restrictedYoneda k C)
    (isCompactProjective_restrictedYoneda k C)

instance : (compactProjectiveFunctor k C).Additive where
  map_add := ObjectProperty.hom_ext _ (restrictedYoneda k C).map_add

instance : (compactProjectiveFunctor k C).Linear k where
  map_smul f r := ObjectProperty.hom_ext _ ((restrictedYoneda k C).map_smul r f)

instance : (compactProjectiveFunctor k C).IsEquivalence where
  faithful := ⟨fun h => (restrictedYoneda k C).map_injective (congrArg (fun g => g.hom) h)⟩
  full := ⟨fun g => ⟨(restrictedYoneda k C).preimage g.hom,
    ObjectProperty.hom_ext _ ((restrictedYoneda k C).map_preimage g.hom)⟩⟩
  essSurj := ⟨fun F => by
    classical
    obtain ⟨ι, _, z, v, u, hs⟩ := exists_sum_comp_eq_id_of_isCompactProjective k F.obj F.property
    let e := Fintype.equivFin ι
    let Z (j : Fin (Fintype.card ι)) := (incl k C).obj (z (e.symm j))
    let Φ := restrictedYoneda k C
    let U : Φ.obj (⨁ Z) ⟶ F.obj := ∑ j, Φ.map (biproduct.π Z j) ≫
      (restrictedYonedaInclIso k C _).hom ≫ u (e.symm j)
    let V : F.obj ⟶ Φ.obj (⨁ Z) := ∑ j, v (e.symm j) ≫
      (restrictedYonedaInclIso k C _).inv ≫ Φ.map (biproduct.ι Z j)
    have hVU : V ≫ U = 𝟙 F.obj := by
      simp only [V, U, Preadditive.sum_comp, Category.assoc]
      simp only [Preadditive.comp_sum, ← Functor.map_comp_assoc, biproduct.ι_π]
      rw [← hs]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans (e.symm.sum_comp fun i => v i ≫ u i)
      rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl.symm])
        (fun h => (h (Finset.mem_univ _)).elim), dif_pos rfl, eqToHom_refl,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]
    obtain ⟨Q, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split (⨁ Z)
      (Φ.preimage (U ≫ V)) (Φ.map_injective (by simp [reassoc_of% hVU]))
    have h : U ≫ V = Φ.map (r ≫ i) := by rw [hri, Φ.map_preimage]
    let iso : Φ.obj Q ≅ F.obj :=
      { hom := Φ.map i ≫ U
        inv := V ≫ Φ.map r
        hom_inv_id := by
          rw [Category.assoc, reassoc_of% h, ← Functor.map_comp, ← Functor.map_comp,
            Category.assoc, hir, Category.comp_id, hir, Φ.map_id]
        inv_hom_id := by
          rw [Category.assoc, ← Functor.map_comp_assoc, hri, Φ.map_preimage, Category.assoc,
            reassoc_of% hVU, hVU] }
    exact ⟨Q, ⟨(Linear.IsCompactProjective k).isoMk iso⟩⟩⟩

variable {C} in
/-- **The Cauchy completion is the category of compact projective objects of the free
cocompletion**, in any category linearly equivalent to the latter. -/
theorem exists_equivalence_compactProjective {D : Type u} [Category.{w} D] [Preadditive D]
    [Linear k D] (e : Linear.LeftModule k C ≌ D) [e.functor.Additive] [e.functor.Linear k] :
    ∃ (e' : cauchyCompletion k C ≌ (Linear.IsCompactProjective k (X := D)).FullSubcategory)
      (_ : e'.functor.Additive), e'.functor.Linear k := by
  let G := compactProjectiveFunctor k C ⋙ Linear.compactProjectiveRestrict k e.functor
  exact ⟨G.asEquivalence, inferInstanceAs G.Additive, inferInstanceAs (G.Linear k)⟩

end cauchyCompletion

end CategoryTheory
