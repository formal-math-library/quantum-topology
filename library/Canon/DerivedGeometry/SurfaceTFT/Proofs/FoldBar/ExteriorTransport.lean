import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.EquivalentFactor
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Existence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.InfinityCat.LinearFunctors

/-!
# Exterior products followed by a monoidal functor

A monoidal functor `e : E ⟶ E'` carries the squares of exterior products in `E` to those in `E'`,
with their sides and values.  So an exterior product of `hB` and `hC`, followed by `e`, is one of
`hB ≫ e` and `hC ≫ e`.  Exhibiting a relative tensor product is kept when `e` is an equivalence,
and when the second factor is replaced by an equivalent one.

## Main results

* `FieldTheoryResults.SurfaceTFT.isExteriorProduct_comp`
* `FieldTheoryResults.SurfaceTFT.isStableRelativeTensor_of_equivalences`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {E E' : SSet.{u}} {p : E ⟶ NDelta.{u} 1} {p' : E' ⟶ NDelta.{u} 1} {e : E ⟶ E'}
  (he : IsMonoidalFunctor p p' e)

include he

/-- A monoidal functor maps families with a marked first entry to such families. -/
theorem range_rightSelfTensored_le :
    Subcomplex.range ((rightSelfTensored p).ι ≫ (ihom (Δ[1] : SSet.{u})).map e) ≤
      rightSelfTensored p' := by
  refine rightSelfTensored.range_le _ ?_ fun y => ?_
  · rw [Category.assoc, ← Functor.map_comp, he.1, rightSelfTensored.ι_map]
    simp only [Category.assoc, reassoc_of% (map_arrowEnd e 1), he.1]
    simp [rightSelfTensored.toBase, rightSelfTensored.toOperad]
  · rw [NatTrans.comp_app_apply, ihomEdge_map_app]
    exact he.2 _ (rightSelfTensored.isCoCartesianEdge_vertex y)

/-- A monoidal functor maps families with a marked last entry to such families. -/
theorem range_selfTensored_le :
    Subcomplex.range ((selfTensored p).ι ≫ (ihom (Δ[1] : SSet.{u})).map e) ≤ selfTensored p' := by
  refine selfTensored.range_le _ ?_ fun y => ?_
  · rw [Category.assoc, ← Functor.map_comp, he.1, selfTensored.ι_map]
    simp only [Category.assoc, reassoc_of% (map_arrowEnd e 1), he.1]
    simp [selfTensored.toBase, selfTensored.toOperad]
  · rw [NatTrans.comp_app_apply, ihomEdge_map_app]
    exact he.2 _ (selfTensored.isCoCartesianEdge_vertex y)

/-- The map of families with a marked last entry. -/
def selfTensoredMap : (selfTensored p : SSet.{u}) ⟶ selfTensored p' :=
  Subcomplex.lift _ (range_selfTensored_le he)

theorem selfTensoredMap_ι :
    selfTensoredMap he ≫ (selfTensored p').ι =
      (selfTensored p).ι ≫ (ihom (Δ[1] : SSet.{u})).map e :=
  Subcomplex.lift_ι _ _

theorem selfTensoredMap_source :
    selfTensoredMap he ≫ selfTensored.source p' = selfTensored.source p ≫ e := by
  rw [selfTensored.source, ← Category.assoc, selfTensoredMap_ι, Category.assoc, map_arrowEnd,
    selfTensored.source, Category.assoc]

theorem selfTensoredMap_toBase :
    selfTensoredMap he ≫ selfTensored.toBase p' = selfTensored.toBase p := by
  rw [selfTensored.toBase, selfTensored.toOperad, Category.assoc, reassoc_of% selfTensoredMap_ι he,
    reassoc_of% (map_arrowEnd e 1), he.1]
  rfl

/-- The map of families with a marked last entry preserves coCartesian edges. -/
theorem isMonoidalFunctor_selfTensoredMap (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration p') :
    IsMonoidalFunctor (selfTensored.toBase p) (selfTensored.toBase p') (selfTensoredMap he) := by
  refine ⟨selfTensoredMap_toBase he, fun x hx => selfTensored.isCoCartesianEdge_toBase hp' ?_⟩
  rw [← NatTrans.comp_app_apply, selfTensoredMap_source, NatTrans.comp_app_apply]
  exact he.2 _ (selfTensored.isCoCartesianEdge_source hp hx)

omit he

/-- A monoidal functor carries the squares of exterior products to squares, with their sides and
values. -/
theorem exists_exteriorSquaresMap (he : IsMonoidalFunctor p p' e) (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration p') :
    ∃ M : exteriorSquares p ⟶ exteriorSquares p',
      M ≫ exteriorSquares.sides p' = exteriorSquares.sides p ≫
        ((ihom (Δ[1] : SSet.{u})).map e ⊗ₘ (ihom (Δ[1] : SSet.{u})).map e) ∧
      M ≫ exteriorSquares.value p' = exteriorSquares.value p ≫ e := by
  let S := selfTensoredMap he
  have hS := isMonoidalFunctor_selfTensoredMap he hp hp'
  let R : (rightSelfTensored (selfTensored.toBase p) : SSet.{u}) ⟶
      rightSelfTensored (selfTensored.toBase p') :=
    Subcomplex.lift _ (range_rightSelfTensored_le hS)
  have hRι : R ≫ (rightSelfTensored (selfTensored.toBase p')).ι =
      (rightSelfTensored (selfTensored.toBase p)).ι ≫ (ihom (Δ[1] : SSet.{u})).map S :=
    Subcomplex.lift_ι _ _
  have hR₁ : R ≫ rightSelfTensored.toOperad (selfTensored.toBase p') =
      rightSelfTensored.toOperad (selfTensored.toBase p) ≫ S := by
    rw [rightSelfTensored.toOperad, reassoc_of% hRι, map_arrowEnd]
    rfl
  have hR₀ : R ≫ rightSelfTensored.source (selfTensored.toBase p') =
      rightSelfTensored.source (selfTensored.toBase p) ≫ S := by
    rw [rightSelfTensored.source, reassoc_of% hRι, map_arrowEnd]
    rfl
  have hc : Subcomplex.range ((coCartesianArrows p).ι ≫ (ihom (Δ[1] : SSet.{u})).map e) ≤
      coCartesianArrows p' :=
    range_le_fullSubcomplex _ fun y => by
      rw [Set.mem_ofPred_eq, NatTrans.comp_app_apply, ihomEdge_map_app]
      exact he.2 _ ((vertex_mem_fullSubcomplex_iff _).1 y.2)
  let M : exteriorSquares p ⟶ exteriorSquares p' :=
    pullback.map _ _ _ _ (Subcomplex.lift _ hc) R
      (e ⊗ₘ 𝟙 ((ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1)))
      (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
          rw [reassoc_of% Subcomplex.lift_ι _ hc, map_arrowEnd]
        · simp only [Category.assoc, tensorHom_snd, lift_snd, Category.comp_id]
          rw [reassoc_of% Subcomplex.lift_ι _ hc, ← Functor.map_comp, he.1])
      (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
          rw [reassoc_of% hR₀, selfTensoredMap_source he]
        · simp only [Category.assoc, tensorHom_snd, lift_snd, Category.comp_id]
          rw [rightSelfTensored.toBase, rightSelfTensored.toBase, Category.assoc,
            Category.assoc, reassoc_of% hR₁, reassoc_of% hS.1])
  refine ⟨M, ?_, ?_⟩
  · rw [exteriorSquares.sides, exteriorSquares.sides, pullback.lift_snd_assoc, Category.assoc,
      Category.assoc, lift_map]
    congr 1
  · rw [exteriorSquares.value, exteriorSquares.value, pullback.lift_fst_assoc,
      Category.assoc, Category.assoc, Category.assoc, reassoc_of% Subcomplex.lift_ι _ hc,
      map_arrowEnd]

variable {A B C : SSet.{u}} {qA : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}

/-- **An exterior product followed by a monoidal functor is an exterior product.** -/
theorem isExteriorProduct_comp (hp : IsDeltaMonoidal 1 p) (hp' : IsDeltaMonoidal 1 p')
    (he : IsMonoidalFunctor p p' e)
    {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 p : SSet.{u})}
    (hP : IsExteriorProduct qB qC p f g hB hC qA P) :
    IsExteriorProduct qB qC p' f g (hB ≫ e) (hC ≫ e) qA
      (P ≫ fibreMap e he.1 (NDelta.corolla 1)) := by
  obtain ⟨hf, hg, hhB, hhC, hfg, h⟩ := hP
  have comp : ∀ {D : SSet.{u}} {qD : D ⟶ NDelta.{u} 1} {d : D ⟶ E},
      IsMonoidalFunctor qD p d → IsMonoidalFunctor qD p' (d ≫ e) := fun {D qD d} hd =>
    ⟨by rw [Category.assoc, he.1, hd.1], fun x hx => he.2 _ (hd.2 x hx)⟩
  have hfg' : f ≫ hB ≫ e = g ≫ hC ≫ e := by rw [reassoc_of% hfg]
  refine ⟨hf, hg, comp hhB, comp hhC, hfg', ?_⟩
  obtain ⟨M, hM, hMv⟩ := exists_exteriorSquaresMap he hp.isCoCartesianFibration
    hp'.isCoCartesianFibration
  have hb : functorBar.sides qB qC f g hB hC ≫
      ((ihom (Δ[1] : SSet.{u})).map e ⊗ₘ (ihom (Δ[1] : SSet.{u})).map e) =
        functorBar.sides qB qC f g (hB ≫ e) (hC ≫ e) := by
    simp [functorBar.sides, lift_map]
  have ht := exteriorSquares.trivialFibrations_fst hp' (comp hhB) (comp hhC) hfg'
  have ht₀ := exteriorSquares.trivialFibrations_fst hp hhB hhC hfg
  let m : pullback (functorBar.sides qB qC f g hB hC) (exteriorSquares.sides p) ⟶
      pullback (functorBar.sides qB qC f g (hB ≫ e) (hC ≫ e)) (exteriorSquares.sides p') :=
    pullback.map _ _ _ _ (𝟙 _) M _ (by rw [Category.id_comp]; exact hb) hM.symm
  have := hp'.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory E' := quasicategory_of_innerFibration p'
  have hι : fibreMap e he.1 (NDelta.corolla 1) ≫ (deltaUnderlying 1 p').ι =
      (deltaUnderlying 1 p).ι ≫ e :=
    Subcomplex.lift_ι _ _
  have h₁ := h.comp_right e
  have hv : pullback.snd _ _ ≫ exteriorSquares.value p ≫ e =
      m ≫ pullback.snd _ _ ≫ exteriorSquares.value p' := by
    rw [pullback.lift_snd_assoc, Category.assoc, hMv]
  have hs : (trivialFibrationSection ht₀ ≫ m) ≫ pullback.fst _ _ = 𝟙 _ := by
    rw [Category.assoc, pullback.lift_fst, Category.comp_id, trivialFibrationSection_comp]
  have hid := areNaturallyEquivalent_of_comp_eq ht
    (f := pullback.fst _ _ ≫ trivialFibrationSection ht₀ ≫ m) (g := 𝟙 _)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have h₂ := h₁.comp_left (pullback.fst (functorBar.sides qB qC f g (hB ≫ e) (hC ≫ e))
    (exteriorSquares.sides p') ≫ trivialFibrationSection ht₀)
  have h₃ := hid.comp_right (pullback.snd _ _ ≫ exteriorSquares.value p')
  simp only [Category.assoc, trivialFibrationSection_comp_assoc, Category.id_comp, hv] at h₂ h₃
  rw [Category.assoc, hι]
  exact h₂.trans h₃

open leftModuleOfFunctor in
/-- **Relative tensor products along equivalences of the second factor and of the target.**  If an
exterior product on `B ×_A C` into `E` exhibits a relative tensor product and `v : C ⟶ C'`,
`e : E ⟶ E'` are monoidal equivalences, then so does every exterior product on `B ×_A C'` into
`E'` of maps that are the given ones followed by `e`. -/
theorem isStableRelativeTensor_of_equivalences {C' : SSet.{u}} {qC' : C' ⟶ NDelta.{u} 1}
    {v : C ⟶ C'} {g' : A ⟶ C'} {hB' : B ⟶ E'} {hC' : C' ⟶ E'}
    (hA : IsDeltaMonoidal 1 qA) (hqB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC)
    (hqC' : IsDeltaMonoidal 1 qC') (hp : IsDeltaMonoidal 1 p) (hp' : IsDeltaMonoidal 1 p')
    (hv : IsMonoidalFunctor qC qC' v) (hgv : g ≫ v = g')
    (hve : IsEquivalence (fibreMap v hv.1 (NDelta.corolla 1)))
    (he : IsMonoidalFunctor p p' e) (hee : IsEquivalence (fibreMap e he.1 (NDelta.corolla 1)))
    {P₀ : functorBar qB qC f g ⟶ (deltaUnderlying 1 p : SSet.{u})}
    (hP₀ : IsExteriorProduct qB qC p f g hB hC qA P₀)
    (hR₀ : IsStableRelativeTensor.{w} qA (rightModuleOfFunctor.toAlgebra qB f) (toAlgebra qC g) P₀)
    (hB'e : hB ≫ e = hB') (hC'e : hC ≫ e = v ≫ hC')
    {P : functorBar qB qC' f g' ⟶ (deltaUnderlying 1 p' : SSet.{u})}
    (hP : IsExteriorProduct qB qC' p' f g' hB' hC' qA P) :
    IsStableRelativeTensor.{w} qA (rightModuleOfFunctor.toAlgebra qB f) (toAlgebra qC' g') P := by
  have hX : IsExteriorProduct qB qC p' f g hB' (v ≫ hC') qA
      (P₀ ≫ fibreMap e he.1 (NDelta.corolla 1)) :=
    hB'e ▸ hC'e ▸ isExteriorProduct_comp hp hp' he hP₀
  obtain ⟨hf, hg', -, hhC', -, hPeq⟩ := hP
  have hg := hP₀.2.1
  have hAc := hA.isCoCartesianFibration
  obtain ⟨S, hS, hSl⟩ := IsInducedModuleMap.exists_of_monoidalFunctor hAc
    hqC.isCoCartesianFibration hqC'.isCoCartesianFibration hg hv hgv
  have hN := hg.isLeftTensored_module hA hqC
  have hN' := hg'.isLeftTensored_module hA hqC'
  have hSe := hS.isEquivalence_underlying hA hqC hqC' hg hv hgv hSl hve
  obtain ⟨G, hG, H, K, -, -, K₀, K₁, hK, hKi⟩ := hSl.exists_linear_inverse hN hN' hSe
  obtain ⟨hE, hE', e', h₁, h₂⟩ := id hee
  have he' : IsEquivalence e' := ⟨hE', hE, _, h₂.symm, h₁.symm⟩
  obtain ⟨⟨hTq, hTp⟩, hTs, -⟩ := id hR₀
  have hR₁ := hR₀.comp_equivalence ((hee.isPresentable_iff).1 hTp)
    (isStableCategory_of_isEquivalence hee hTs) hee.preservesSmallColimits
    he'.preservesSmallColimits h₁ h₂
  obtain ⟨P₂, hP₂, hJP₂⟩ := hR₁.exists_of_linearEquivalence
    (hf.isCoCartesianFibration_rightModule hAc hqB.isCoCartesianFibration)
    (fun x => hf.isCoCartesianEdge_rightModule_toAlgebra hAc hqB.isCoCartesianFibration)
    hN hN' hSl hSe
  let J := barMap (rightModuleOfFunctor.toAlgebra qB f) S hS.1
  -- the exterior product on the new factor, restricted, is one on the old factor
  have hJP : IsExteriorProduct qB qC p' f g hB' (v ≫ hC') qA (J ≫ P) := by
    refine ⟨hf, hg, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, ?_⟩
    let k := pullback.map (functorBar.sides qB qC f g hB' (v ≫ hC')) (exteriorSquares.sides p')
      (functorBar.sides qB qC' f g' hB' hC') (exteriorSquares.sides p') J (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, functorBar.barMap_sides hS])
      (by rw [Category.comp_id, Category.id_comp])
    have h := hPeq.comp_left k
    simp only [k, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc,
      Category.comp_id] at h
    simpa only [Category.assoc] using h
  have huniq : AreNaturallyEquivalent (P₀ ≫ fibreMap e he.1 (NDelta.corolla 1)) (J ≫ P) :=
    areNaturallyEquivalent_of_comp_deltaUnderlying_ι hp'
      (IsExteriorProduct.areNaturallyEquivalent_comp_ι hp' hX hJP)
  have := hN'.isIsofibration.2.2.1
  have hGS := areNaturallyEquivalent_barMap_comp (r := rightModuleOfFunctor.toAlgebra qB f)
    hG.1 hSl.1 K₀ K₁ hK hKi
  have := hP₂.1.1
  have h₃ := (hJP₂.trans huniq).comp_left (barMap _ G hG.1)
  have h₄ := hGS.comp_right P₂
  have h₅ := hGS.comp_right P
  simp only [Category.assoc, Category.id_comp] at h₄ h₅
  exact hP₂.of_areNaturallyEquivalent (h₄.symm.trans (h₃.trans h₅))

end FieldTheoryResults.SurfaceTFT

end
