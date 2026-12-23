import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.FibreTransformations
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Squares
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.EquivalentMaps
import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.InfinityCat.LinearTransform.Spans

/-!
# The tensored family of a square over `[0]` is the tensor product

A family of squares of an integral transform over `[0]` is a family over `[2]` with its two
entries and its coCartesian pushforward along the inner face, so its tensored family is
equivalent to the tensor product of the marked entry and the kernel, naturally in the square.

## Main results

* `InfinityCat.transformSquares.areEquivalentMaps_output`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1}

/-- **The tensored family over `[0]`.** For a family of squares over `[0]` the tensored family is
equivalent to the tensor product of the marked entry and the kernel. -/
theorem transformSquares.areEquivalentMaps_output
    {P : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})} (hP : IsMonoidalProduct qE P)
    {K : SSet.{u}} (x : K ⟶ transformSquares qE)
    (hx : x ≫ output qE ≫ selfTensored.toBase qE = SSet.const (NDelta.pt fun _ => ⦋0⦌))
    {a b o : K ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (ha : a ≫ (deltaUnderlying 1 qE).ι = x ≫ inputs qE ≫ fst _ _ ≫ arrowEnd E 0)
    (hb : b ≫ (deltaUnderlying 1 qE).ι = x ≫ inputs qE ≫ snd _ _)
    (ho : o ≫ (deltaUnderlying 1 qE).ι = x ≫ output qE ≫ selfTensored.source qE) :
    AreEquivalentMaps o (lift a b ≫ P) := by
  obtain ⟨hE, F₀, F₁, D, G, hF₀, hF₁, hD, hunit, -, hGD⟩ := hP
  have hp := hE.isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  have := hp.1
  have := quasicategory_fibre qE (NDelta.corolla.{u} 1)
  have := quasicategory_fibre qE (NDelta.pt.{u} fun _ : Fin 1 => ⦋2⦌)
  let n₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let y : K ⟶ (selfTensored (selfTensored.toBase qE) : SSet.{u}) := x ≫ pullback.snd _ _
  have hy : y ≫ selfTensored.toBase (selfTensored.toBase qE) = SSet.const n₀ := by
    refine Eq.trans ?_ hx
    simp only [y, output, selfTensored.toBase]
    exact (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (Category.assoc _ _ _).symm)
  -- the edge that forgets the marked entry, the edge to the kernel and the pushforward
  let l : K ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    y ≫ selfTensored.source (selfTensored.toBase qE) ≫ (selfTensored qE).ι
  let r : K ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    x ≫ pullback.fst _ _ ≫ (coCartesianArrows qE).ι
  let s : K ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    y ≫ (selfTensored (selfTensored.toBase qE)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE)
  have hc := pullback.condition
    (f := (coCartesianArrows qE).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map qE))
    (g := CartesianMonoidalCategory.lift
      (selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
      (selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.lastIntervalArrow))
  have hc₀ := congrArg (x ≫ · ≫ fst _ _) hc
  have hc₁ := congrArg (x ≫ · ≫ snd _ _) hc
  simp only [Category.assoc, lift_fst, lift_snd] at hc₀ hc₁
  have hl : l ≫ (ihom (Δ[1] : SSet.{u})).map qE =
      SSet.const (NDelta.markedArrow.app _ (NDelta.pt fun _ => ⦋1⦌)) := by
    simp only [l, Category.assoc, selfTensored.ι_map]
    rw [reassoc_of% selfTensored.source_comp, reassoc_of% hy, const_comp,
      NatTrans.comp_app_apply, NDelta.addMarked_pt]
  have hr : r ≫ (ihom (Δ[1] : SSet.{u})).map qE =
      SSet.const (NDelta.lastIntervalArrow.app _ n₀) := by
    simp only [r, Category.assoc]
    rw [hc₁, ← Category.assoc x, reassoc_of% hy, const_comp]
  have hs : s ≫ (ihom (Δ[1] : SSet.{u})).map qE =
      SSet.const (((ihom (Δ[1] : SSet.{u})).map NDelta.addMarked).app _
        (NDelta.markedArrow.app _ n₀)) := by
    simp only [s, Category.assoc, ← Functor.map_comp, selfTensored.source_comp]
    simp only [Functor.map_comp]
    rw [reassoc_of% selfTensored.ι_map, reassoc_of% hy, const_comp, NatTrans.comp_app_apply]
  have hlc : ∀ k : K _⦋0⦌, IsCoCartesianEdge qE (ihomEdge (l.app _ k)) := fun k =>
    selfTensored.isCoCartesianEdge_vertex _
  have hrc : ∀ k : K _⦋0⦌, IsCoCartesianEdge qE (ihomEdge (r.app _ k)) := fun k =>
    (vertex_mem_fullSubcomplex_iff _).1
      ((pullback.fst _ _ : transformSquares qE ⟶ (coCartesianArrows qE : SSet.{u})).app _
        (x.app _ k)).2
  have hsc : ∀ k : K _⦋0⦌, IsCoCartesianEdge qE (ihomEdge (s.app _ k)) := fun k => by
    simp only [s, NatTrans.comp_app_apply]
    rw [ihomEdge_ihomMap]
    exact selfTensored.isCoCartesianEdge_source hp (selfTensored.isCoCartesianEdge_vertex _)
  obtain ⟨Gl, hGl, hGl₀, hGl₁⟩ := exists_transformation qE l
    (f := (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)).edge) _ (by
      rw [NDelta.ihomEdge_markedArrow]
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
      refine congrArg Quiver.Hom.op (funext fun k => ?_)
      ext i : 3
      fin_cases i <;> rfl) hl hlc
  obtain ⟨Gr, hGr, hGr₀, hGr₁⟩ := exists_transformation qE r
    (f := (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)).edge) _ (by
      refine (ihomEdge_curry_nerveHomotopy _ (op (DeltaN.of fun _ => ⦋0⦌))).trans ?_
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
      refine congrArg Quiver.Hom.op (funext fun k => ?_)
      ext i : 3
      fin_cases i <;> rfl) hr hrc
  obtain ⟨Gs, hGs, hGs₀, hGs₁⟩ := exists_transformation qE s
    (f := (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3))).edge) _ (by
      rw [ihomEdge_ihomMap, NDelta.ihomEdge_markedArrow]
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
      refine congrArg Quiver.Hom.op (funext fun k => ?_)
      ext i : 3
      fin_cases i <;> rfl) hs hsc
  -- the family over `[2]`
  have hwq : (l ≫ arrowEnd E 0) ≫ qE = SSet.const (NDelta.pt fun _ => ⦋2⦌) := by
    rw [Category.assoc, ← map_arrowEnd, reassoc_of% hl, const_comp,
      ← NatTrans.comp_app_apply, NDelta.markedArrow_arrowEnd_zero]
    exact congrArg SSet.const (NDelta.addMarked_pt 1)
  let w : K ⟶ (fibre qE (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) :=
    Subcomplex.lift (l ≫ arrowEnd E 0) (range_le_fibre _ _ _ hwq)
  have hw : w ≫ (fibre qE _).ι = l ≫ arrowEnd E 0 := Subcomplex.lift_ι _ _
  have hla : l ≫ arrowEnd E 1 = a ≫ (deltaUnderlying 1 qE).ι := by
    rw [ha]
    simp only [l, y, inputs, lift_fst_assoc, Category.assoc]
    rw [map_arrowEnd]
    rfl
  have hrb : r ≫ arrowEnd E 1 = b ≫ (deltaUnderlying 1 qE).ι := by
    simp only [hb, r, inputs, lift_snd, Category.assoc]
  have hrw : r ≫ arrowEnd E 0 = l ≫ arrowEnd E 0 := by
    simp only [r, l, y, selfTensored.source, Category.assoc] at hc₀ ⊢
    exact hc₀
  have hsw : s ≫ arrowEnd E 0 = l ≫ arrowEnd E 0 := by
    simp only [s, l, selfTensored.source, Category.assoc, map_arrowEnd]
  have hso : s ≫ arrowEnd E 1 = o ≫ (deltaUnderlying 1 qE).ι := by
    simp only [ho, s, y, output, selfTensored.toOperad, Category.assoc, map_arrowEnd]
  have ea : AreEquivalentMaps a (w ≫ F₀) :=
    hF₀.areEquivalentMaps_of_transformation hp hGl (hGl₀.trans hw.symm) (hGl₁.trans hla)
  have eb : AreEquivalentMaps b (w ≫ F₁) :=
    hF₁.areEquivalentMaps_of_transformation hp hGr (hGr₀.trans (hrw.trans hw.symm))
      (hGr₁.trans hrb)
  have eo : AreEquivalentMaps o (w ≫ D) :=
    hD.areEquivalentMaps_of_transformation hp hGs (hGs₀.trans (hsw.trans hw.symm))
      (hGs₁.trans hso)
  have eab : AreEquivalentMaps (lift a b) (w ≫ lift F₀ F₁) := by
    refine SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst]
      exact ea
    · rw [Category.assoc, lift_snd, lift_snd]
      exact eb
  refine eo.trans ((?_ : AreEquivalentMaps (w ≫ D) ((w ≫ lift F₀ F₁) ≫ G ≫ D)).trans
    ((eab.symm.postcomp (G ≫ D)).trans ((AreNaturallyEquivalent.areEquivalentMaps hGD).precomp _)))
  have hu := ((AreNaturallyEquivalent.areEquivalentMaps hunit).precomp w).postcomp D
  simpa only [Category.assoc, Category.id_comp] using hu

end InfinityCat
