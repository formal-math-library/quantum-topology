/-
Factorization homology in locally finitely presentable categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceColimit
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Determined
import Canon.Bridge.Proofs.SkeinHomology.LFPColimit
import Canon.Bridge.Proofs.SkeinHomology.LFPValues

/-!
# Factorization homology in locally finitely presentable categories

For an algebra over disks with values in `LFPOp k` there is a functor on surfaces which is its
factorization homology there.  At a small surface its value is the vertex of a universal cocone
of the reading of the algebra in presentable linear categories.

* `hasCompactValues_diskReading`: the reading of such an algebra has compact values.
* `exists_isSurfaceFactorizationHomology_LFPOp`: the functor.
* `exists_isSurfaceFactorizationHomology_PrOp`: the functor for all cocontinuous functors in the
  place of the compact ones.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam DiskFunctor LinearStructure MonoidalCategory

variable {k : Type w} [CommRing k]

/-- A diagram of locally finitely presentable categories and compact morphisms is a simplex of
`LFPOp k`. -/
theorem toFunctor_mem_LFPOp {n : ℕ} (O : OrderData k (ULift.{w + 1} (Fin (n + 1))))
    (hobj : ∀ i j, IsLocallyFinitelyPresentable.{w} ((O.obj i).cat j))
    (hmap : ∀ {i j} (h : i ≤ j), Hom.IsCompact (O.map h)) :
    OrderData.toFunctor O ∈ (LFPOp.{w} k).obj (op ⦋n⦌) := by
  refine ⟨fun v i => hobj _ i, fun e => ?_⟩
  have key : (PrOp.{w} k).map e.op (OrderData.toFunctor O) =
      OrderData.toFunctor (O.comap e.toOrderHom.uliftMap) :=
    (OrderData.toFunctor_comap _ _).symm
  rw [key]
  have h := CellMap.underlying_toFunctor_map (O.comap e.toOrderHom.uliftMap)
    (i := (⟨0⟩ : ULift.{w + 1} (Fin 2))) (j := ⟨1⟩) (show (0 : Fin 2) ≤ 1 by decide)
  change Hom.IsCompact ((CoherentNerve.underlying _).map _)
  exact h ▸ hmap _

/-- A morphism of one-member families restricts to a compact functor if it is compact. -/
theorem isCompact_oneMap {X Y : PrOp.Fam.{w} k} {A B : Pr.{w, w, w + 1} k} (eX : X = single A)
    (eY : Y = single B) {f : X ⟶ Y} (hf : Hom.IsCompact f) :
    ((oneIncl eX ⋙ Hom.functor f) ⋙ oneEval eY).IsCompact.{w} := by
  subst eX eY
  exact fun a ha => hf _ (fun _ => ha) (0 : Fin 1)

/-- The composite of two edges of a triangle whose long edge is in `LFPOp k` is compact. -/
theorem isCompact_comp_of_two_simplex {X Y Z : PrOp.Fam.{w} k} {f : X ⟶ Y} {g : Y ⟶ Z}
    (t : (PrOp.{w} k) _⦋2⦌) (h₂ : (PrOp.{w} k).δ 2 t = PrOp.edge f)
    (h₀ : (PrOp.{w} k).δ 0 t = PrOp.edge g)
    (h₁ : (PrOp.{w} k).δ 1 t ∈ (LFPOp.{w} k).obj (op ⦋1⦌)) : Hom.IsCompact (f ≫ g) := by
  obtain ⟨X', Z', h, hh⟩ : ∃ (X' Z' : PrOp.Fam.{w} k) (h : X' ⟶ Z'),
      (PrOp.{w} k).δ 1 t = PrOp.edge h := ⟨_, _, PrOp.hom _, (PrOp.edge_hom _).symm⟩
  have e₁ := SSet.δ_comp_δ_self_apply (S := PrOp.{w} k) (i := (1 : Fin 2)) t
  have e₀ := SSet.δ_comp_δ_self_apply (S := PrOp.{w} k) (i := (0 : Fin 2)) t
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one,
    h₂, h₀, hh, PrOp.δ_one_edge, PrOp.δ_zero_edge] at e₁ e₀
  have e₁' := PrOp.vertex_injective e₁
  have e₀' := PrOp.vertex_injective e₀
  subst e₁' e₀'
  obtain ⟨-, ⟨e⟩⟩ := (PrOp.exists_two_simplex_iff_comp f g h).1 ⟨t, h₂, h₀, hh⟩
  exact Hom.isCompact_of_iso (g := f ≫ g) e ((PrOp.edge_mem_LFPOp_iff h).1 (hh ▸ h₁)).2.2

section Algebra

variable {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ (LFPOp.{w} k : SSet.{w + 2})}
  (hA : IsDiskAlgebra false false (PrOp.proj k) (𝔸 ≫ (LFPOp k).ι))

/-- The reading of an algebra with values in `LFPOp k` has locally finitely presentable values
and compact functors. -/
theorem hasCompactValues_diskReading : (diskReadingLinear hA).HasCompactValues := by
  have key (X Y : {X : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) // IsDiskFamily X}) (f : X.1 ⟶ Y.1) :
      PrOp.edge (readHom (diskData (𝔸 ≫ (LFPOp k).ι)) f) ∈ (LFPOp.{w} k).obj (op ⦋1⦌) := by
    have e := (diskData (𝔸 ≫ (LFPOp k).ι)).toHom_app_edge (partEdge f)
    rw [show (diskData (𝔸 ≫ (LFPOp k).ι)).toHom = _ from CellMap.toHom_ofHom _] at e
    change PrOp.edge ((diskData (𝔸 ≫ (LFPOp k).ι)).map (partEdge f)) ∈ _
    rw [← e]
    exact Subtype.property _
  refine ⟨fun D => ?_, fun {D D'} a => ?_⟩
  · exact ((PrOp.edge_mem_LFPOp_iff _).1
      (key (singlePart isDiskFamily_singleObj D) (singlePart isDiskFamily_singleObj D) (𝟙 _))).1 _
  · exact isCompact_oneMap _ _ ((PrOp.edge_mem_LFPOp_iff _).1 (key _ _ _)).2.2

/-- An algebra over disks with values in `LFPOp k` has a factorization homology functor there,
whose value at a small surface is the vertex of a universal cocone. -/
theorem exists_isSurfaceFactorizationHomology_LFPOp
    (h𝔸 : IsDiskAlgebra false false ((LFPOp k).ι ≫ PrOp.proj k) 𝔸) :
    ∃ Φ : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
        (underlying ((LFPOp.{w} k).ι ≫ PrOp.proj k) : SSet.{w + 2}),
      IsSurfaceFactorizationHomology.{w + 1, w} false false ((LFPOp k).ι ≫ PrOp.proj k) 𝔸 Φ ∧
      ∀ M : Surface.{w + 1} false, Small.{w} M →
        ∃ (D : Canon.PresentableLinearCategory.{w, w, w + 1} k)
          (G : (diskReading hA).PathCocone M D.carrier),
          (diskReadingLinear hA).IsUniversal G ∧
            (Φ.app _ (Mfld2Op.vertex M)).1.1 = PrOp.pt (asPr D) := by
  obtain ⟨pick, hpick, hc, hval⟩ := (hasCompactValues_diskReading hA).exists_pick
  let L := linearData (fun {_ _} => isLargeSurface_of_hom) pick
  let i : (underlying ((LFPOp.{w} k).ι ≫ PrOp.proj k) : SSet.{w + 2}) ⟶
      (underlying (PrOp.proj.{w} k) : SSet.{w + 2}) :=
    SSet.Subcomplex.lift ((underlying ((LFPOp.{w} k).ι ≫ PrOp.proj k)).ι ≫ (LFPOp k).ι)
      (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans (fibre_ι_comp _ _)))
  have : Mono i := mono_of_mono_fac (h := (underlying ((LFPOp.{w} k).ι ≫ PrOp.proj k)).ι ≫
    (LFPOp k).ι) (SSet.Subcomplex.lift_ι _ _)
  have hrange {d : SimplexCategoryᵒᵖ} (s : (underlying (PrOp.proj.{w} k) : SSet.{w + 2}).obj d) :
      s ∈ (SSet.Subcomplex.range i).obj d ↔ s.1 ∈ (LFPOp.{w} k).obj d :=
    ⟨fun ⟨b, hb⟩ => hb ▸ b.1.2, fun h => ⟨⟨⟨s.1, h⟩, s.2⟩, rfl⟩⟩
  -- the functors between the values are compact
  have hfn {M N : Surface.{w + 1} false} (f : M ⟶ N) : (L.fn f).IsCompact.{w} := by
    refine (hc M).detect (E := asPresentable (L.value N))
      { functor := L.fn f
        additive := (L.good f).1
        linear := (L.good f).2.1
        preservesColimits := (L.good f).2.2 } fun X d => ?_
    exact isCompact_of_iso
      (PathCocone.appIso ((extensionData (L := diskReadingLinear hA)
        (fun {_ _} => isLargeSurface_of_hom)).filler (i := ⟨M, pick M⟩) (j := ⟨N, pick N⟩) f)
          X d).symm
      ((hc N).isCompact_leg X (d ≫ f))
  have hmem : SSet.Subcomplex.range (L.toPrOp (Surface.forget.{w + 1} false)) ≤
      LFPOp.{w} k := by
    rintro d _ ⟨σ, rfl⟩
    exact toFunctor_mem_LFPOp (n := d.unop.len) _
      (fun _ _ => (hc _).isLocallyFinitelyPresentable)
      fun _ => (Hom.isCompact_ofFunctor_iff (L.fn _) (L.good _)).2 (hfn _)
  let Φ : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
      (underlying ((LFPOp.{w} k).ι ≫ PrOp.proj k) : SSet.{w + 2}) :=
    SSet.Subcomplex.lift (SSet.Subcomplex.lift _ hmem) (range_le_fibre _ _ _ (by
      rw [← Category.assoc, SSet.Subcomplex.lift_ι]
      exact L.toPrOp_proj))
  refine ⟨Φ, ⟨h𝔸, ?_, fun M hM => ?_⟩, fun M hM => ?_⟩
  · rw [← cancel_mono (LFPOp.{w} k).ι]
    have h := restrict_toUnderlying_eq (isStrictId_diskReading hA) pick hpick (𝔸 ≫ (LFPOp k).ι)
      (imageTri_eq_sideTriangle_diskReading hA)
    simp only [Category.assoc]
    exact h
  · refine isColimitCocone_of_comp_mono i (fun {d} s hs => ?_) (fun t ht₂ ht₀ => ?_) ?_
      fun f hf₁ hf₀ hlegs => ?_
    · rw [hrange, PrOp.mem_LFPOp_iff_forall_edge]
      exact fun e => (hrange _).1 (hs e)
    · rw [hrange] at ht₂ ht₀ ⊢
      exact (LFPOp.{w} k).map _ ((PrOp.mem_LFPOp_two_iff t.1).2 ⟨ht₂, ht₀⟩)
    · exact isColimitCocone_toUnderlying_surface (isStrictId_diskReading hA) pick hpick M hM
    -- an edge out of the value is a functor
    obtain ⟨X, Y, g, hg⟩ : ∃ (X Y : PrOp.Fam.{w} k) (g : X ⟶ Y), f.1 = PrOp.edge g :=
      ⟨_, _, PrOp.hom _, (PrOp.edge_hom _).symm⟩
    have hsrc : PrOp.vertex X = PrOp.pt (L.value M) :=
      (PrOp.δ_one_edge g).symm.trans ((congrArg _ hg.symm).trans ((congrArg Subtype.val hf₁).trans
        (toUnderlying_app_vertex L M)))
    obtain rfl := PrOp.vertex_injective hsrc
    obtain ⟨E, hEfam, hE⟩ : ∃ E : Pr.{w, w, w + 1} k, PrOp.vertex Y = PrOp.pt E ∧
        IsLocallyFinitelyPresentable.{w} E.carrier := by
      obtain ⟨E, hE, e⟩ := PrOp.exists_eq_pt_of_mem_LFPOp _ ((hrange _).1 hf₀)
        ((vertex_mem_fibre_iff _ _ _).1
          ((underlying (PrOp.proj.{w} k) : SSet.{w + 2}).δ 0 f).2)
      exact ⟨E, (PrOp.δ_zero_edge g).symm.trans ((congrArg _ hg.symm).trans e), hE⟩
    obtain rfl := PrOp.vertex_injective hEfam
    have hidx : Hom.index g (0 : Fin 1) = some 0 := by
      have h : ComposableArrows.mk₁ (X₀ := FinPtd.of.{w + 2} (single (L.value M)).1)
          (X₁ := FinPtd.of (single E).1) (Hom.index g) =
          (CategoryTheory.Functor.const _).obj (FinPtd.of 1) :=
        (PrOp.proj_app_edge g).symm.trans ((congrArg _ hg.symm).trans
          (ConcreteCategory.congr_hom (congr_app (fibre_ι_comp (PrOp.proj.{w} k) _) _) f))
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1
        (map_ne_none_of_eq_const h (i := 0) (j := 1) (homOfLE (by decide)) (0 : Fin 1))
      exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    obtain ⟨ha, hl, hp⟩ := Hom.additive_linear_preservesColimits_toFunctor g hidx
    let Ψ : asPresentable (L.value M) ⟶ asPresentable E :=
      { functor := Hom.toFunctor g, additive := ha, linear := hl, preservesColimits := hp }
    rw [hrange, hg, PrOp.edge_mem_LFPOp_iff]
    refine ⟨fun _ => (hc M).isLocallyFinitelyPresentable, fun _ => hE, ?_⟩
    rw [← Hom.ofFunctor_toFunctor g hidx, Hom.isCompact_ofFunctor_iff]
    refine (hc M).detect Ψ fun D d => ?_
    have hinj : ∀ ⦃X Y : Surface.{w + 1} false⦄ (f : X ⟶ Y),
        Function.Injective ((Surface.forget.{w + 1} false).map f) :=
      fun {_ _} f => Surface.injective_forget_false_map f
    obtain ⟨t, ht₂, ht₀, ht₁⟩ := hlegs
      (readingVertex hinj pt_mem_disks_iff (m := Mfld2Op.vertex M) rfl D d)
    let T := sliceData {S : (Mfld2Op.{w + 1} false).1 _⦋0⦌ |
      ∀ i, Surface.IsDiskUnion false ((OperadicNerve.family S).2 i)} (Mfld2Op.vertex M) L
    let leg := Hom.ofFunctor (C := asPr ((diskReadingLinear hA).value D)) (D := L.value M)
      ((pick M).col.cocone.leg D d) ⟨((pick M).isLinearLeg D d).additive,
        ((pick M).isLinearLeg D d).linear, ((pick M).isLinearLeg D d).preservesColimits⟩
    have hleg : (PrOp.{w} k).δ 2 t.1 = PrOp.edge leg := by
      refine (congrArg Subtype.val ht₂).trans ?_
      refine Eq.trans ?_ (congrArg (fun T' : Tri k => PrOp.edge T'.hom₁₂)
        (tri_sliceData_down hinj _ pt_mem_disks_iff (m := Mfld2Op.vertex M) rfl
          (extendsCocone_linearData (fun {_ _} => isLargeSurface_of_hom) pick
            (fun D => not_isLargeSurface_of_isDiskUnion D.2) hpick (isStrictId_diskReading hA) M)
          (𝟙 D.1) d
          ((Path.refl d).cast rfl (Category.id_comp d))))
      refine Eq.trans ?_ (CellMap.toHom_app_edge T _)
      rw [CellMap.toHom_ofHom]
      exact congrArg ((subcomplexOverCocone (Mfld2Op.{w + 1} false).2
        (Disk2Op.{w + 1} false false) (Mfld2Op.vertex M) ≫ L.toPrOp _).app (op ⦋1⦌))
        (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl))
    have hcomp := isCompact_comp_of_two_simplex t.1 hleg
      ((congrArg Subtype.val ht₀).trans hg) ((hrange _).1 ht₁)
    rw [← Hom.ofFunctor_toFunctor g hidx] at hcomp
    have hl' : IsCocontinuousLinear (D := asPr ((diskReadingLinear hA).value D)) (E := L.value M)
        ((pick M).col.cocone.leg D d) :=
      ⟨((pick M).isLinearLeg D d).additive, ((pick M).isLinearLeg D d).linear,
        ((pick M).isLinearLeg D d).preservesColimits⟩
    exact (Hom.isCompact_ofFunctor_iff _ _).1 ((congrArg Hom.IsCompact
      (Hom.ofFunctor_comp _ _ hl' ⟨ha, hl, hp⟩
        (IsCocontinuousLinear.comp hl' ⟨ha, hl, hp⟩))).mp hcomp)
  · exact ⟨asPresentable (pick M).value, (pick M).col, hval M hM, toUnderlying_app_vertex L M⟩

/-- An algebra over disks with values in `LFPOp k` has a factorization homology functor in all
presentable categories with all cocontinuous functors.  Its value at a small surface is the vertex
of a universal cocone and is locally finitely presentable. -/
theorem exists_isSurfaceFactorizationHomology_PrOp :
    ∃ Φ : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
        (underlying (PrOp.proj.{w} k) : SSet.{w + 2}),
      IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) (𝔸 ≫ (LFPOp k).ι) Φ ∧
      ∀ M : Surface.{w + 1} false, Small.{w} M →
        ∃ (D : Canon.PresentableLinearCategory.{w, w, w + 1} k)
          (G : (diskReading hA).PathCocone M D.carrier),
          (diskReadingLinear hA).IsUniversal G ∧
            (Φ.app _ (Mfld2Op.vertex M)).1 = PrOp.pt (asPr D) ∧
              IsLocallyFinitelyPresentable.{w} D.carrier := by
  obtain ⟨pick, hpick, hc, hval⟩ := (hasCompactValues_diskReading hA).exists_pick
  exact ⟨(linearData (fun {_ _} => isLargeSurface_of_hom) pick).toUnderlying
      (Surface.forget.{w + 1} false),
    ⟨hA, restrict_toUnderlying_eq (isStrictId_diskReading hA) pick hpick (𝔸 ≫ (LFPOp k).ι)
      (imageTri_eq_sideTriangle_diskReading hA),
      isColimitCocone_toUnderlying_surface (isStrictId_diskReading hA) pick hpick⟩,
    fun M hM => ⟨asPresentable (pick M).value, (pick M).col, hval M hM,
      toUnderlying_app_vertex _ M, (hc M).isLocallyFinitelyPresentable⟩⟩

end Algebra

end FactorizationHomology.Bridge

end
