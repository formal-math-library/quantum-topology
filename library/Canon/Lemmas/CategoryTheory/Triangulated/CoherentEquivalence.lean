import Canon.Lemmas.CategoryTheory.Triangulated.CoherentCompletion
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence
import Canon.Lemmas.CategoryTheory.Triangulated.TStructureComap

/-!
# When the completion of coherent objects changes nothing

In the setting of `IsCoherentPart` the functor `F` is an equivalence as soon as the images of the
generators are compact and detect zero objects; conversely, when it is one, every compact object
of the target is the image of an object of `K` and these images are compact. For ind-coherent
sheaves: `Ψ` is an equivalence exactly when coherent and perfect sheaves agree, since perfect
sheaves are compact generators of quasi-coherent sheaves.

## Main results

* `CategoryTheory.Triangulated.IsCoherentPart.isEquivalence_of_compact`
* `CategoryTheory.Triangulated.IsCoherentPart.exists_iso_of_compact`
-/

universe w v v' v'' u u'

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick

namespace IsCoherentPart

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasCoproducts.{w} T] [HasCoproducts.{w} D] [LocallySmall.{w} T] [IsTriangulated T]
  {ι : Type w} {G : ι → T} {K : ObjectProperty T} [K.IsTriangulated]
  [K.IsClosedUnderIsomorphisms] {F : T ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] {t : TStructure D} {β : Type*}
  {h : β → D ⥤ AddCommGrpCat.{v''}}
  (H : IsCoherentPart.{w} G K F t h) {Φ : D ⥤ T} (adj : F ⊣ Φ)

include H

omit [LocallySmall.{w} T] [IsTriangulated T] [K.IsTriangulated] [K.IsClosedUnderIsomorphisms] in
/-- Bijectivity on maps from an object of `K` with compact image passes to coproducts. -/
lemma bijective_map_sigma {X : T} (hX : K X) (hc : factorsFiniteSums.{w} D (F.obj X))
    {J : Type w} (Y : J → T) (hY : ∀ j, Function.Bijective (F.map : (X ⟶ Y j) → _))
 : Function.Bijective (F.map : (X ⟶ ∐ Y) → _) := by
  refine ⟨(injective_iff_map_eq_zero (F.mapAddHom (X := X) (Y := ∐ Y))).2 fun f hf => ?_,
    fun φ => ?_⟩
  · obtain ⟨s, hs⟩ := H.compact X hX Y f
    rw [← hs, sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : f ≫ sigmaProj Y j = 0 := (hY j).1 (by
      rw [F.map_comp, show F.map f = 0 from hf, zero_comp, F.map_zero])
    rw [← assoc, this, zero_comp]
  · obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict F Y hc φ
    choose f hf using fun j => (hY j).2 (φ ≫ F.map (sigmaProj Y j))
    refine ⟨∑ j ∈ s, f j ≫ Sigma.ι Y j, ?_⟩
    refine Eq.trans ?_ hs
    rw [sigmaRestrict, F.map_sum, F.map_sum, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [F.map_comp, F.map_comp, hf, assoc]

omit [K.IsClosedUnderIsomorphisms] in
/-- If the images of the generators are compact, the functor is bijective on maps out of their
shifts. -/
lemma bijective_map_from (hc : ∀ i, factorsFiniteSums.{w} D (F.obj (G i))) (i : ι) (n : ℤ)
    (X : T) : Function.Bijective (F.map : ((G i)⟦n⟧ ⟶ X) → _) := by
  let Q : ObjectProperty T := F.homBijectiveFrom ((G i)⟦n⟧)
  have hK : K ((G i)⟦n⟧) := K.le_shift n _ (H.mem i)
  have hcn : factorsFiniteSums.{w} D (F.obj ((G i)⟦n⟧)) :=
    (factorsFiniteSums.{w} D).prop_of_iso ((F.commShiftIso n).app (G i)).symm
      ((factorsFiniteSums.{w} D).le_shift n _ (hc i))
  have hQ : ∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J) := fun J =>
    ⟨fun X ⟨p⟩ m => by
      let Y : J → T := fun j => (p.diag.obj ⟨j⟩)⟦m⟧
      let e : ∐ Y ≅ X⟦m⟧ :=
        HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := p.diag ⋙ shiftFunctor T m)).symm ≪≫
          IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
            (isColimitOfPreserves (shiftFunctor T m) p.isColimit)
      exact F.map_bijective_of_iso (Iso.refl _) e
        (H.bijective_map_sigma hK hcn Y fun j => p.prop_diag_obj ⟨j⟩ m)⟩
  exact F.map_bijective_of_iso (Iso.refl _) ((shiftFunctorZero T ℤ).app X)
    (CompactLocalizing.prop_of_compact_generators Q G
      (fun j m => H.le_finitelySupported _ (K.le_shift m _ (H.mem j)))
      (fun j m => H.bijective_map _ _ hK (K.le_shift m _ (H.mem j))) H.detect X 0)

include adj in
omit [K.IsClosedUnderIsomorphisms] in
/-- The functor is an equivalence if the images of the generators are compact and detect zero
objects. -/
theorem isEquivalence_of_compact (hc : ∀ i, factorsFiniteSums.{w} D (F.obj (G i)))
    (hdetect : ∀ Y : D, (∀ (i : ι) (n : ℤ) (f : F.obj ((G i)⟦n⟧) ⟶ Y), f = 0) → IsZero Y) :
    F.IsEquivalence := by
  let s : ι × ℤ → T := fun p => (G p.1)⟦p.2⟧
  have : IsIso adj.counit := adj.isIso_counit_of_bijective_map s
    (fun p X => H.bijective_map_from hc p.1 p.2 X) fun X Y φ hφ => by
      obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle φ
      refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hdetect Z fun i n f => ?_)
      have hfδ : f ≫ δ = 0 := by
        let e : (F.obj ((G i)⟦n - 1⟧))⟦(1 : ℤ)⟧ ≅ F.obj ((G i)⟦n⟧) :=
          ((F.commShiftIso (1 : ℤ)).app _).symm ≪≫
            F.mapIso ((shiftFunctorAdd' T (n - 1) 1 n (by omega)).app (G i)).symm
        obtain ⟨g', hg'⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (e.hom ≫ f ≫ δ)
        have : g' = 0 := (hφ (i, n - 1)).1 (by
          change g' ≫ φ = 0 ≫ φ
          rw [zero_comp]
          apply (shiftFunctor D (1 : ℤ)).map_injective
          rw [Functor.map_comp, hg', Functor.map_zero, assoc, assoc,
            show δ ≫ (shiftFunctor D (1 : ℤ)).map φ = 0 from comp_distTriang_mor_zero₃₁ _ hT,
            comp_zero, comp_zero])
        rw [this, Functor.map_zero] at hg'
        exact (cancel_epi e.hom).1 (hg'.symm.trans comp_zero.symm)
      obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ hT f hfδ
      obtain ⟨x, hx⟩ := (hφ (i, n)).2 y
      refine hy.trans ((congrArg (· ≫ g) hx.symm).trans ((assoc x φ g).trans ?_))
      exact (congrArg (x ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero
  have hunit : ∀ W, IsIso (adj.unit.app W) := fun W => by
    obtain ⟨Z, b, c, hT⟩ := distinguished_cocone_triangle (adj.unit.app W)
    refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (H.detect Z fun i n f => ?_)
    refine (H.bijective_map_from hc i n Z).1 ?_
    have hZ : IsZero (F.obj Z) := by
      refine (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hT)).2 ?_
      have h₁ : F.map (adj.unit.app W) ≫ adj.counit.app (F.obj W) = 𝟙 (F.obj W) :=
        adj.left_triangle_components W
      have : IsIso (F.map (adj.unit.app W) ≫ adj.counit.app (F.obj W)) :=
        ⟨⟨𝟙 _, (comp_id _).trans h₁, (id_comp _).trans h₁⟩⟩
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ (F.map (adj.unit.app W))
        (adj.counit.app (F.obj W))
        ((NatTrans.isIso_iff_isIso_app adj.counit).1 inferInstance _) this
    exact hZ.eq_of_tgt _ _
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  exact adj.toEquivalence.isEquivalence_functor

include adj in
/-- If the functor is an equivalence, every compact object of its target is the image of an
object of `K`. -/
theorem exists_iso_of_compact [F.IsEquivalence] [∀ j, (h j).IsHomological]
    (hret : ∀ {X Y : T}, Retract X Y → K Y → ∃ X', K X' ∧ Nonempty (F.obj X' ≅ F.obj X))
    {Y : D} (hY : factorsFiniteSums.{w} D Y) : ∃ X, K X ∧ Nonempty (F.obj X ≅ Y) := by
  let e : F.obj (F.objPreimage Y) ≅ Y := F.objObjPreimageIso Y
  refine ⟨F.objPreimage Y, H.prop_of_compact adj hret fun J Z _ f => ?_, ⟨e⟩⟩
  have hY' : factorsFiniteSums.{w} D (F.obj (F.objPreimage Y)) :=
    (factorsFiniteSums.{w} D).prop_of_iso e.symm hY
  obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict F Z hY' (F.map f)
  exact ⟨s, F.map_injective (by rw [F.map_comp, hs])⟩

end IsCoherentPart

end CategoryTheory.Triangulated
