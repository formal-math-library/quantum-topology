import Canon.Lemmas.AlgebraicGeometry.GluedSpectra
import Canon.Lemmas.AlgebraicGeometry.SpecAction

/-!
# Actions on schemes glued from spectra

Let `X` be glued from the spectra of algebras over `k`. Actions of a group scheme on the spectra for
which the restriction maps are equivariant glue to an action on `X`.

## Main definitions and results

* `AlgebraicGeometry.GluedSpectra.overGlued`: the scheme `X` over the spectrum of `k`.
* `AlgebraicGeometry.GluedSpectra.exists_modObj_overGlued`: the gluing of actions.
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

universe u

namespace AlgebraicGeometry.GluedSpectra

open ComplementaryLemmas ComplementaryLemmas.CameralPresentation SpecAction

variable {I : Type u} [SemilatticeSup I] (A : I ⥤ CommRingCat.{u})

section Charts

variable {s : ∀ i, I → A.obj i} [IsAtlas A s] (i : I)

theorem top_le_preimage_chart : (⊤ : (Spec (A.obj i)).Opens) ≤ incl A i ⁻¹ᵁ chart A i :=
  ((incl A i).preimage_image_eq ⊤).ge

instance : Mono ((incl A i).appLE (chart A i) ⊤ (top_le_preimage_chart A i)) :=
  Scheme.Hom.appIso_hom' (incl A i) ⊤ ▸ (inferInstance : Mono ((incl A i).appIso ⊤).hom)

/-- The functions on a chart, pulled back to the spectrum. -/
theorem chartIso_comp_appLE : (chartIso A i).hom ≫ (incl A i).appLE (chart A i) ⊤
    (top_le_preimage_chart A i) = (Scheme.ΓSpecIso (A.obj i)).inv :=
  (Category.assoc _ _ _).trans ((congrArg _ ((congrArg _ (Scheme.Hom.appIso_hom' _ _).symm).trans
    ((incl A i).appIso ⊤).inv_hom_id)).trans (Category.comp_id _))

variable {i}

/-- An endomorphism that is given on a spectrum by a map of rings acts by it on the functions on the
chart. -/
theorem chartIso_appLE {f : glued A ⟶ glued A} {φ : A.obj i ⟶ A.obj i}
    (e : incl A i ≫ f = Spec.map φ ≫ incl A i) (h : chart A i ≤ f ⁻¹ᵁ chart A i) :
    (chartIso A i).hom ≫ f.appLE (chart A i) (chart A i) h = φ ≫ (chartIso A i).hom := by
  have hV := top_le_preimage_chart A i
  have e' : f.appLE (chart A i) (chart A i) h ≫ (incl A i).appLE (chart A i) ⊤ hV =
      (incl A i).appLE (chart A i) ⊤ hV ≫ (Spec.map φ).appTop := by
    refine (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ h hV).trans (Eq.trans ?_
      ((congrArg (_ ≫ ·) (Scheme.Hom.appLE_eq_app (Spec.map φ)).symm).trans
        (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ hV le_top)).symm)
    congr 1
  rw [← cancel_mono ((incl A i).appLE (chart A i) ⊤ hV), Category.assoc, e', ← Category.assoc,
    chartIso_comp_appLE, Category.assoc, chartIso_comp_appLE, Scheme.ΓSpecIso_inv_naturality]

/-- The functions that a map to an affine scheme gives on a chart. -/
theorem appLE_chart {R : CommRingCat} {f : glued A ⟶ Spec R} {φ : R ⟶ A.obj i}
    (e : incl A i ≫ f = Spec.map φ) :
    (Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ (chart A i) le_top = φ ≫ (chartIso A i).hom := by
  have hV := top_le_preimage_chart A i
  rw [← cancel_mono ((incl A i).appLE (chart A i) ⊤ hV), Category.assoc, Category.assoc,
    chartIso_comp_appLE, Scheme.ΓSpecIso_inv_naturality]
  refine congrArg _ ((Scheme.Hom.appLE_comp_appLE _ _ _ _ _ le_top hV).trans ?_)
  simp only [e]
  exact Scheme.Hom.appLE_eq_app _

end Charts

variable (k : Type u) [CommRing k] [∀ i, Algebra k (A.obj i)]

/-- The restriction maps are maps of algebras over `k`. -/
class IsAlgebraDiagram : Prop where
  map_algebraMap : ∀ {i j : I} (h : i ⟶ j) (c : k),
    A.map h (algebraMap k (A.obj i) c) = algebraMap k (A.obj j) c

variable {s : ∀ i, I → A.obj i} [hs : IsAtlas A s] [hA : IsAlgebraDiagram A k]

/-- The glued scheme over the spectrum of `k`. -/
def overGlued : Over (Spec (.of k)) :=
  Over.mk (colimit.desc (spectra A)
    { pt := Spec (.of k)
      ι :=
        { app := fun i => Spec.map (CommRingCat.ofHom (algebraMap k (A.obj i.unop)))
          naturality := fun i j h => by
            refine (Spec.map_comp _ _).symm.trans ?_
            refine Eq.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_)))
              (Category.comp_id _).symm
            exact hA.map_algebraMap h.unop c } })

variable {k} in
/-- A restriction map as a map of algebras. -/
def restrictHom {i j : I} (h : i ≤ j) : A.obj i →ₐ[k] A.obj j :=
  { (A.map (homOfLE h)).hom with commutes' := hA.map_algebraMap (homOfLE h) }

/-- The inclusion of a spectrum, over the spectrum of `k`. -/
def inclOver (i : I) : specOver k (A.obj i) ⟶ overGlued A k :=
  Over.homMk (incl A i) (colimit.ι_desc _ _)

theorem isOverCover_inclOver : IsOverCover (inclOver A k) where
  isOpenImmersion i := inferInstanceAs (IsOpenImmersion (incl A i))
  exists_eq x := by
    obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (spectra A) x
    exact ⟨i.unop, y, hy⟩

theorem specMap_inclOver {i j : I} (h : i ≤ j) :
    specMap (restrictHom A h) ≫ inclOver A k i = inclOver A k j :=
  Over.OverMorphism.ext (incl_naturality A (homOfLE h))

/-- Points of two spectra that agree on the glued scheme come from the intersection. -/
theorem exists_point_sup {i j : I} {T : Over (Spec (.of k))} {a : T ⟶ specOver k (A.obj i)}
    {b : T ⟶ specOver k (A.obj j)} (h : a ≫ inclOver A k i = b ≫ inclOver A k j) :
    ∃ c : T ⟶ specOver k (A.obj (i ⊔ j)), c ≫ specMap (restrictHom A le_sup_left) = a ∧
      c ≫ specMap (restrictHom A le_sup_right) = b := by
  have := (isOverCover_inclOver A k).isOpenImmersion
  have hr : Set.range (a ≫ inclOver A k i).left ⊆ Set.range (inclOver A k (i ⊔ j)).left := by
    rintro _ ⟨x, rfl⟩
    refine (mem_chart A).1 ((chart_sup A i j).ge ⟨(mem_chart A).2 ⟨a.left x, rfl⟩, ?_⟩)
    rw [h]
    exact (mem_chart A).2 ⟨b.left x, rfl⟩
  let c : T ⟶ specOver k (A.obj (i ⊔ j)) :=
    Over.homMk (IsOpenImmersion.lift (inclOver A k (i ⊔ j)).left (a ≫ inclOver A k i).left hr) (by
      rw [← Over.w (inclOver A k (i ⊔ j)), ← Over.w (a ≫ inclOver A k i), ← Category.assoc]
      exact congrArg (· ≫ (overGlued A k).hom) (IsOpenImmersion.lift_fac _ _ _))
  have hc : c ≫ inclOver A k (i ⊔ j) = a ≫ inclOver A k i :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have hm (i : I) : Mono (inclOver A k i) :=
    Over.mono_of_mono_left _
  refine ⟨c, (cancel_mono (inclOver A k i)).1 ?_, (cancel_mono (inclOver A k j)).1 ?_⟩
  · rw [Category.assoc, specMap_inclOver, hc]
  · rw [Category.assoc, specMap_inclOver, hc, h]

open scoped MonObj

variable {G : Over (Spec (.of k))} [MonObj G] [∀ i, ModObj G (specOver k (A.obj i))]

/-- **Actions on the spectra glue** if the restriction maps are equivariant. -/
theorem exists_modObj_overGlued
    (h : ∀ {i j : I} (h : i ≤ j), IsModHom G (specMap (k := k) (restrictHom A h))) :
    ∃ _ : ModObj G (overGlued A k), ∀ i, IsModHom G (inclOver A k i) := by
  refine exists_modObj (isOverCover_inclOver A k) fun i j T m a b hab => ?_
  obtain ⟨c, rfl, rfl⟩ := exists_point_sup A k hab
  have := h (le_sup_left : i ≤ i ⊔ j)
  have := h (le_sup_right : j ≤ i ⊔ j)
  rw [← IsModHom.map_smul, ← IsModHom.map_smul, Category.assoc, Category.assoc, specMap_inclOver,
    specMap_inclOver]

end AlgebraicGeometry.GluedSpectra
