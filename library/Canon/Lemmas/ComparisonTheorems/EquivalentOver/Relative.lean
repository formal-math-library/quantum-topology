import Canon.Lemmas.ComparisonTheorems.EquivalentOver.NaturallyEquivalent
import Canon.FurtherNotions.FunctorsOver

/-!
# Transformations over a base that are constant on a simplicial set

For a map `i : A ⟶ C` and an inner fibration `q : D ⟶ S`, two maps from `C` to `D` are equivalent
over `S` relative to `A` exactly when they are joined by a transformation over `S` that is constant
on `A` and has components that are equivalences in the fibres.

## Main results

* `ComparisonTheorems.EquivalentOver.areEquivalentOver_iff_exists_transformation`
* `ComparisonTheorems.EquivalentOver.areEquivalentOver_bot_iff`: the case in which `A` is empty.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  InfinityCat

namespace ComparisonTheorems.EquivalentOver

variable {A C D S K : SSet.{u}} {i : A ⟶ C} {q : D ⟶ S}

/-- Two families of maps from `C` to `D` have the same image in `D ^ A ×_{S ^ A} S ^ C` exactly when
they have the same composite with `q` and the same restriction along `i`. -/
theorem comp_restrictCompose_iff {f g : K ⟶ (ihom C).obj D} :
    f ≫ restrictCompose i q = g ≫ restrictCompose i q ↔
      uncurry f ≫ q = uncurry g ≫ q ∧ i ▷ K ≫ uncurry f = i ▷ K ≫ uncurry g := by
  have h₁ : restrictCompose i q ≫ pullback.fst _ _ = (pre i).app D := pullback.lift_fst _ _ _
  have h₂ : restrictCompose i q ≫ pullback.snd _ _ = (ihom C).map q := pullback.lift_snd _ _ _
  rw [← uncurry_natural_right, ← uncurry_natural_right, ← uncurry_pre_app, ← uncurry_pre_app,
    uncurry_injective.eq_iff, uncurry_injective.eq_iff, ← h₁, ← h₂]
  exact ⟨fun h => ⟨by rw [reassoc_of% h], by rw [reassoc_of% h]⟩,
    fun h => pullback.hom_ext (by simpa using h.2) (by simpa using h.1)⟩

/-- A family of objects of the fibre through a map `F` restricts along `i` and composes with `q` as
`F` does. -/
theorem uncurry_fst_comp {v} {x : (SSet.fiber (restrictCompose i q) v) _⦋0⦌} {F : C ⟶ D}
    (hx : (pullback.fst (restrictCompose i q) _).app _ x = diagramVertex F)
    (g : K ⟶ SSet.fiber (restrictCompose i q) v) :
    uncurry (g ≫ pullback.fst _ _) ≫ q = fst C K ≫ F ≫ q ∧
      i ▷ K ≫ uncurry (g ≫ pullback.fst _ _) = fst A K ≫ i ≫ F := by
  have hv : v = (restrictCompose i q).app _ (diagramVertex F) := by
    rw [← hx, ← NatTrans.comp_app_apply, pullback.condition]
    exact (SSet.const_app_vertex v ((pullback.snd (restrictCompose i q) _).app _ x)).symm
  have h := (comp_restrictCompose_iff (i := i) (q := q) (f := g ≫ pullback.fst _ _)
    (g := curry (fst C K ≫ F))).1 (by
      rw [FurtherTheory.curry_fst_comp, const_comp, Category.assoc, pullback.condition, comp_const,
        comp_const]
      exact congrArg SSet.const hv)
  rwa [uncurry_curry, Category.assoc, whiskerRight_fst_assoc] at h

/-- The objects of the fibre through a map `F`, as maps over the base. -/
noncomputable def toMapOver {v} {x : (SSet.fiber (restrictCompose i q) v) _⦋0⦌} {F : C ⟶ D}
    (hx : (pullback.fst (restrictCompose i q) _).app _ x = diagramVertex F) :
    SSet.fiber (restrictCompose i q) v ⟶ mapOver (F ≫ q) q :=
  mapOver.curry _ _ (uncurry (pullback.fst _ _)) (by
    simpa using (uncurry_fst_comp hx (𝟙 _)).1)

/-- The object of the fibre given by a map, as a family over the point. -/
theorem uncurry_fst_vertex {v} {y : (SSet.fiber (restrictCompose i q) v) _⦋0⦌} {G : C ⟶ D}
    (hy : (pullback.fst (restrictCompose i q) _).app _ y = diagramVertex G) :
    uncurry (SSet.yonedaEquiv.symm y ≫ pullback.fst (restrictCompose i q) _) =
      fst C Δ[0] ≫ G := by
  rw [← (SSet.yonedaEquiv (X := (ihom C).obj D)).symm_apply_apply (SSet.yonedaEquiv.symm y ≫ _),
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy, diagramVertex, Equiv.symm_apply_apply,
    uncurry_curry]

/-- For an inner fibration `q : D ⟶ S`, two maps `F` and `G` from `C` to `D` are equivalent over `S`
relative to `A` exactly when they are joined by a transformation over `S` that is constant on `A`
and whose components are equivalences in the fibres. -/
theorem areEquivalentOver_iff_exists_transformation [InnerFibration q] {F G : C ⟶ D} :
    AreEquivalentOver i q F G ↔
      ∃ h : C ⊗ Δ[1] ⟶ D, ι₀ ≫ h = F ∧ ι₁ ≫ h = G ∧ h ≫ q = fst C Δ[1] ≫ F ≫ q ∧
        i ▷ Δ[1] ≫ h = fst A Δ[1] ≫ i ≫ F ∧
        ∀ k : C _⦋0⦌, ∃ e : (fibre q ((F ≫ q).app _ k) : SSet.{u}) _⦋1⦌,
          e.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) ∧
            IsInvertibleEdge (Edge.mk' e) := by
  constructor
  · rintro ⟨v, x, y, e, hx, hy, he⟩
    have hG : G ≫ q = F ≫ q := by
      have : Epi (fst C Δ[0]) :=
        epi_of_epi_fac (lift_fst (𝟙 C) (SSet.stdSimplex.isTerminalObj₀.from C))
      rw [← cancel_epi (fst C Δ[0]), ← (uncurry_fst_comp hx (SSet.yonedaEquiv.symm y)).1,
        uncurry_fst_vertex hy, Category.assoc]
    have ha {z} {H : C ⟶ D} (hz : (pullback.fst (restrictCompose i q) _).app _ z = diagramVertex H)
        (hH : H ≫ q = F ≫ q) : (toMapOver hx).app _ z = vertexOfMap H hH :=
      Subtype.ext (by
        change C ◁ SSet.yonedaEquiv.symm z ≫ uncurry (pullback.fst _ _) = fst C Δ[0] ≫ H
        rw [← uncurry_natural_left, uncurry_fst_vertex hz])
    let e' : Edge (vertexOfMap F rfl) (vertexOfMap G hG) :=
      (e.map (toMapOver hx)).ofEq (ha hx rfl) (ha hy hG)
    have hi : (mapOver (F ≫ q) q).IsInvertibleEdge e'.edge :=
      LocalizationExistence.isInvertibleEdge_app (toMapOver hx)
        ((SSet.isInvertibleEdge_iff_isIso_homMk e).2 he)
    refine ⟨e'.edge.1, (FurtherTheory.ι_comp_edge e').1, (FurtherTheory.ι_comp_edge e').2,
      e'.edge.2, ?_, fun k => ⟨_, valueAt_app k e'.edge, (isInvertibleEdge_iff_edge _).2
        ((isInvertibleEdge_mapOver_iff e').1 hi k)⟩⟩
    change i ▷ Δ[1] ≫ C ◁ SSet.yonedaEquiv.symm e.edge ≫ uncurry (pullback.fst _ _) = _
    rw [← uncurry_natural_left]
    exact (uncurry_fst_comp hx _).2
  · rintro ⟨h, rfl, rfl, hq, hi, hh⟩
    let R := Subcomplex.range i
    have : InnerFibration (restrictCompose R.ι q) :=
      innerFibration_pullbackObjObjπ
        (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom R.ι q)
    have hR : R.ι ▷ Δ[1] ≫ h = fst _ Δ[1] ≫ R.ι ≫ ι₀ ≫ h := by
      ext Δ ⟨⟨_, a, rfl⟩, t⟩
      exact congrFun (congrArg (fun φ => φ.app Δ) hi) (a, t)
    let t := (restrictCompose R.ι q).app _ (diagramVertex (ι₀ ≫ h))
    have ht : curry h ≫ restrictCompose R.ι q = SSet.const t := by
      refine (comp_restrictCompose_iff (g := curry (fst C Δ[1] ≫ ι₀ ≫ h))).2 ?_ |>.trans ?_
      · rw [uncurry_curry, uncurry_curry, hq, hR, Category.assoc, whiskerRight_fst_assoc]
        exact ⟨rfl, rfl⟩
      · rw [FurtherTheory.curry_fst_comp, const_comp]
        rfl
    let e₀ : (mapOver ((ι₀ ≫ h) ≫ q) q) _⦋1⦌ := ⟨h, hq⟩
    obtain ⟨I⟩ := LocalizationExistence.isInvertibleEdge_app (curry (mapOver.ev _ q))
      ((isInvertibleEdge_mapOver_iff (Edge.mk' e₀)).2 fun k => by
        obtain ⟨f, hf, hi⟩ := hh k
        rw [Edge.mk'_edge, show (valueAt _ q k).app _ e₀ = f from
          Subtype.ext ((valueAt_app k e₀).trans hf.symm)]
        exact (isInvertibleEdge_iff_edge (Edge.mk' f)).1 hi)
    have h₀ : (curry (mapOver.ev _ q)).app _ e₀ = SSet.yonedaEquiv (curry h) := by
      refine Eq.trans ?_ (congrArg (fun φ => SSet.yonedaEquiv (curry φ))
        (mapOver.whiskerLeft_yonedaEquiv_symm_ev _ q e₀))
      rw [curry_natural_left, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := restrictCompose R.ι q) (s := t)
      (f := Edge.mk' ((curry (mapOver.ev _ q)).app _ e₀))
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩ (by
        rw [Edge.mk'_edge, h₀, ← SSet.yonedaEquiv_comp, ht]
        exact congrArg (fun θ => (pullback ((ihom _).map q) ((pre R.ι).app S)).map θ t)
          (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)))
    rw [Edge.mk'_edge, h₀] at he
    have hm : (fibre (restrictCompose R.ι q) t).ι ≫ restrictCompose i q =
        SSet.const ((restrictCompose i q).app _ (diagramVertex (ι₀ ≫ h))) := by
      have h' := (comp_restrictCompose_iff (f := (fibre (restrictCompose R.ι q) t).ι)
        (g := curry (fst C _ ≫ ι₀ ≫ h))).1 (by
          rw [fibre_ι_comp, FurtherTheory.curry_fst_comp, const_comp]
          rfl)
      refine (comp_restrictCompose_iff (g := curry (fst C _ ≫ ι₀ ≫ h))).2 ⟨h'.1, ?_⟩ |>.trans ?_
      · rw [← Subcomplex.toRange_ι i, comp_whiskerRight_assoc, comp_whiskerRight_assoc, h'.2]
      · rw [FurtherTheory.curry_fst_comp, const_comp]
        rfl
    let m : (fibre (restrictCompose R.ι q) t : SSet.{u}) ⟶ SSet.fiber (restrictCompose i q) _ :=
      pullback.lift (fibre (restrictCompose R.ι q) t).ι (stdSimplex.isTerminalObj₀.from _)
        (hm.trans (comp_const _ _).symm)
    have hj (j : Fin 2) (f : C ⟶ D) (hf : C ◁ stdSimplex.δ j ≫ h = fst C Δ[0] ≫ f) :
        (pullback.fst (restrictCompose i q) _).app _ (m.app _ ((fibre _ t : SSet.{u}).δ j e)) =
          diagramVertex f := by
      rw [← NatTrans.comp_app_apply, pullback.lift_fst]
      refine (congrArg (((ihom C).obj D).δ j) he).trans ?_
      rw [δ_yonedaEquiv_curry, hf]
      rfl
    exact ⟨_, _, _, (Edge.mk' e).map m,
      hj 1 _ (by rw [FurtherTheory.whiskerLeft_δ_one, Category.assoc]),
      hj 0 _ (by rw [FurtherTheory.whiskerLeft_δ_zero, Category.assoc]),
      (SSet.isInvertibleEdge_iff_isIso_homMk _).1
        (LocalizationExistence.isInvertibleEdge_app m ((isInvertibleEdge_iff_edge _).1 hei))⟩

/-- With nothing held fixed, two maps are equivalent over the base of an inner fibration exactly
when they are naturally equivalent over it. -/
theorem areEquivalentOver_bot_iff [InnerFibration q] {F G : C ⟶ D} :
    AreEquivalentOver (⊥ : C.Subcomplex).ι q F G ↔ AreNaturallyEquivalentOver q F G :=
  areEquivalentOver_iff_exists_transformation.trans
    ⟨fun ⟨h, h₀, h₁, hq, _, hh⟩ => ⟨inferInstance, h, h₀, h₁, hq, hh⟩,
      fun ⟨_, h, h₀, h₁, hq, hh⟩ => ⟨h, h₀, h₁, hq,
        (cancel_epi (β_ _ _).hom).1 (curry_injective (Subsingleton.elim _ _)), hh⟩⟩

end ComparisonTheorems.EquivalentOver
