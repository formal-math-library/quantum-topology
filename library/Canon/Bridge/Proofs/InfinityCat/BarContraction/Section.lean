import Canon.Bridge.Proofs.InfinityCat.BarContraction.Product
import Canon.InfinityCat.MonoidalTensor

/-!
# The entries of the section of the contraction

For a monoidal functor `f : A ⟶ B` a lift to an object with a square of the transport
`b ↦ (b, 1)` has, over `[0]`, marked entries `b` in `B` and the unit in `A`, up to natural
equivalence.

## Main results

* `InfinityCat.IsDeltaMonoidal.areNaturallyEquivalent_pt_zero`: maps into the fibre over `[0]`.
* `InfinityCat.functorBar.areNaturallyEquivalent_section_fst`: the entry in `B`.
* `InfinityCat.functorBar.exists_areNaturallyEquivalent_section_snd`: the entry in `A`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- Any two maps into the fibre over `[0]` of a monoidal infinity-category are naturally
equivalent. -/
theorem IsDeltaMonoidal.areNaturallyEquivalent_pt_zero (hp : IsDeltaMonoidal 1 p) {K : SSet.{u}}
    (x y : K ⟶ (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})) : AreNaturallyEquivalent x y := by
  have := hp.isCoCartesianFibration.1
  let F : SSet.{u} := (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})
  have : Quasicategory F := quasicategory_fibre p (NDelta.pt fun _ => ⦋0⦌)
  have := quasicategory_tensor (X := F) (Y := F)
  obtain ⟨-, -, r, hr, -⟩ := (isEquivalence_iff_isCategoricalEquivalence _).2
    (hp.isCategoricalEquivalence_snd_pt_zero F)
  have h₁ := hr.comp_left (lift x y)
  have h₂ := hr.comp_left (lift y y)
  simp only [Category.comp_id, lift_snd_assoc] at h₁ h₂
  have h := (h₁.trans h₂.symm).comp_right (fst F F)
  simpa only [lift_fst] using h

/-- The fibre over `[0]` of a monoidal infinity-category has a vertex. -/
theorem IsDeltaMonoidal.exists_vertex_pt_zero (hp : IsDeltaMonoidal 1 p) :
    Nonempty ((fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) := by
  have := hp.isCoCartesianFibration.1
  have := quasicategory_fibre p (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  have : Quasicategory (Δ[0] : SSet.{u}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have := quasicategory_tensor (X := (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}))
    (Y := (Δ[0] : SSet.{u}))
  obtain ⟨-, -, r, -, -⟩ := (isEquivalence_iff_isCategoricalEquivalence _).2
    (hp.isCategoricalEquivalence_snd_pt_zero (Δ[0] : SSet.{u}))
  exact ⟨(r.app _ (stdSimplex.obj₀Equiv.symm 0)).1⟩

namespace functorBar

variable {β : functorBar qB p f (𝟙 A) ⟶ exteriorSquares.pairs qB}

/-- The map `[1] ⟶ [0]` with a first vertex added splits leaving out the last vertex. -/
theorem toPoint_skipMarked :
    DeltaN.addMarkedFirst.{u}.op.map DeltaN.toPoint ≫
      (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _).app
        (op (DeltaN.corolla 1)) = 𝟙 (op (DeltaN.corolla.{u} 1)) :=
  Quiver.Hom.unop_inj (funext fun k => by
    ext i : 3
    fin_cases i <;> rfl)

/-- The edge of the unit is transport to a point. -/
theorem edgeOf_toPoint : (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1))).edge =
    ComposableArrows.mk₁ DeltaN.toPoint := by
  refine congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun k => ?_))
  ext i : 3
  fin_cases i <;> rfl

variable (hB : IsCoCartesianFibration qB) (hf : IsMonoidalFunctor p qB f)
  (hβ : β ≫ exteriorSquares.pairsToArrows qB = functorBar.sides qB p f (𝟙 A) (𝟙 B) f)
  {σ : (fibre (rightModuleOfFunctor.toAlgebra qB f ≫ p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
    pullback (rightModuleOfFunctor.toAlgebra qB f ≫ p) (nerveMap DeltaN.addMarked.{u}.op)}
  {s : (fibre (rightModuleOfFunctor.toAlgebra qB f ≫ p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⊗
    Δ[1] ⟶ rightModuleOfFunctor qB f}
  (hsp : s ≫ rightModuleOfFunctor.toAlgebra qB f ≫ p = SSet.const (NDelta.pt fun _ => ⦋0⦌) ▷ Δ[1] ≫
    nerveHomotopy ((Functor.const (DeltaN.{u} 1)ᵒᵖ).map DeltaN.toPoint))
  (hsc : ∀ v, IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra qB f ≫ p)
    (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ s)))
  (hs₀ : ι₀ ≫ s = (fibre _ _).ι) (hσ : σ ≫ pullback.fst _ _ = ι₁ ≫ s)
  (hσb : σ ≫ pullback.snd _ _ = SSet.const (NDelta.pt fun _ => ⦋0⦌))
  {U : SSet.{u}} {v : U ⟶ fibre (rightModuleOfFunctor.toAlgebra qB f ≫ p)
    (NDelta.pt fun _ => ⦋0⦌)}
  {k : U ⟶ pullback β (exteriorSquares.toPairs hB)} (hk : k ≫ shift hβ hB = v ≫ σ)

include hsp hsc hs₀ hσ hσb hk hf in
/-- **The entry in `B` of the section is the given object.** -/
theorem areNaturallyEquivalent_section_fst (hp : IsCoCartesianFibration p)
    {x : U ⟶ fibre qB (NDelta.pt fun _ => ⦋0 + 1⦌)}
    (hx : x ≫ (fibre _ _).ι =
      k ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.source qB f) :
    AreNaturallyEquivalent
      (v ≫ fibreMapTo (rightModuleOfFunctor.source qB f)
        (rightModuleOfFunctor.source_comp hf.1) (NDelta.addMarkedFirst_pt 0)) x := by
  have := quasicategory_nDelta_one.{u}
  have := hB.1
  let S := selfTensored.toBase qB
  let z : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.corolla 1)
  let g₁ := DeltaN.addMarkedFirst.{u}.op.map DeltaN.toPoint
  let g₂ := (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _).app z
  let a : U ⊗ Δ[1] ⟶ B := v ▷ Δ[1] ≫ s ≫ rightModuleOfFunctor.source qB f
  let e : U ⊗ Δ[1] ⟶ B := ofPath (k ≫ pullback.snd _ _ ≫ rightSelfTensored.source S ≫
    (selfTensored qB).ι)
  let start : U ⟶ B := v ≫ (fibre _ _).ι ≫ rightModuleOfFunctor.source qB f
  have hstart : start ≫ qB = SSet.const (nerveEquiv.symm z) := by
    simp only [start, Category.assoc, rightModuleOfFunctor.source_comp hf.1]
    rw [reassoc_of% (fibre_ι_comp (rightModuleOfFunctor.toAlgebra qB f ≫ p)
      (NDelta.pt fun _ => ⦋0⦌)), const_comp, comp_const]
    exact congrArg SSet.const (NDelta.addMarkedFirst_pt 0)
  have hbb : k ≫ pullback.snd _ _ ≫ rightSelfTensored.toBase S =
      SSet.const (NDelta.pt fun _ => ⦋0⦌) :=
    (congrArg (k ≫ ·) (snd_toBase hβ hB hf)).trans
      ((reassoc_of% hk) _ |>.trans ((congrArg (v ≫ ·) hσb).trans (comp_const _ _)))
  obtain ⟨m, m₀, m₁, mq, mi⟩ := hB.exists_invertible_transport_trans
    ((Functor.const (DeltaN.{u} 1)ᵒᵖ).map g₁) ((Functor.const (DeltaN.{u} 1)ᵒᵖ).map g₂)
    (𝟙 ((Functor.const (DeltaN.{u} 1)ᵒᵖ).obj z))
    (by
      refine ((Functor.const (DeltaN.{u} 1)ᵒᵖ).map_comp g₁ g₂).symm.trans ?_
      exact (congrArg _ toPoint_skipMarked).trans ((Functor.const _).map_id _))
    (SSet.const (nerveEquiv.symm z) : U ⟶ nerve (DeltaN.{u} 1)ᵒᵖ)
    (a := a) (h := fst _ _ ≫ start) (h' := e)
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (v ▷ Δ[1] ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
          (rightModuleOfFunctor.source_comp hf.1)).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ NDelta.addMarkedFirst) hsp))))).trans
              ?_)
      refine ((congrArg (v ▷ Δ[1] ≫ ·) (Category.assoc _ _ _)).trans
        ((MonoidalCategory.comp_whiskerRight_assoc v _ Δ[1] _).symm.trans
          (congrArg (fun c => c ▷ Δ[1] ≫ _ ≫ NDelta.addMarkedFirst)
            (comp_const v (NDelta.pt fun _ => ⦋0⦌))))).trans ?_
      refine (congrArg (fun m => (SSet.const (NDelta.pt fun _ => ⦋0⦌) : U ⟶ _) ▷ Δ[1] ≫ m)
        (nerveHomotopy_whiskerRight _ DeltaN.addMarkedFirst.{u}.op)).trans ?_
      exact (const_whiskerRight_nerveHomotopy _ DeltaN.opPoint U).trans
        (const_whiskerRight_nerveHomotopy ((Functor.const (DeltaN.{u} 1)ᵒᵖ).map g₁) z U).symm)
    (fun w => by
      simp only [a]
      rw [lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact hf.isCoCartesianEdge_rightModule_source hp hB (hsc _))
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (fst U Δ[1] ≫ ·) hstart).trans ?_)
      refine Eq.trans ?_
        ((congrArg (_ ≫ ·) (nerveHomotopy_id _)).trans (whiskerRight_fst_assoc _ _ _)).symm
      exact congrArg (fst U Δ[1] ≫ ·)
        ((congrArg (_ ≫ ·) (nerveMap_const z)).trans (comp_const _ _)).symm)
    (fun w => by
      refine cast (congrArg (IsCoCartesianEdge qB) ?_)
        (isCoCartesianEdge_σ (p := qB) hB.1 (start.app _ w))
      rw [component_fst_comp])
    (by
      have hpath : (k ≫ pullback.snd _ _ ≫ rightSelfTensored.source S ≫ (selfTensored qB).ι) ≫
          (ihom (Δ[1] : SSet.{u})).map qB = (SSet.const (NDelta.addMarkedFirst.app _
            (NDelta.pt fun _ => ⦋0⦌)) : U ⟶ _) ≫ NDelta.markedArrow := by
        simp only [Category.assoc, selfTensored.ι_map]
        refine (congrArg (fun m => k ≫ pullback.snd _ _ ≫ m)
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ NDelta.markedArrow)
            (rightSelfTensored.source_comp (p := S))).trans (Category.assoc _ _ _)))).trans ?_
        exact ((reassoc_of% hbb) _).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (const_comp _ _)))
      refine ((ofPath_comp_map _ _).trans (congrArg ofPath hpath)).trans ?_
      refine (ofPath_comp _ _).trans ?_
      have hm : ofPath (NDelta.markedArrow.{u}) = nerveHomotopy
          (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _) := ofPath_toPath _
      refine (congrArg (_ ≫ ·) hm).trans ?_
      refine (congrArg (fun x => (SSet.const x : U ⟶ _) ▷ Δ[1] ≫ _)
        (NDelta.addMarkedFirst_pt.{u} 0)).trans ?_
      exact (const_whiskerRight_nerveHomotopy _ z U).trans
        (const_whiskerRight_nerveHomotopy
          ((Functor.const (DeltaN.{u} 1)ᵒᵖ).map g₂) z U).symm)
    (fun w => by
      simp only [e, ofPath]
      rw [← Category.assoc, comp_lift, lift_fst, lift_snd, ← ihomEdge_app]
      exact selfTensored.isCoCartesianEdge_vertex _)
    (by
      refine (ι₀_fst_assoc (h := start)).trans (Eq.symm ?_)
      exact (ι₀_comp_assoc v _).trans (congrArg (v ≫ ·) ((reassoc_of% hs₀) _)))
    (by
      refine Eq.trans (ι₀_ofPath _) ?_
      refine Eq.trans ?_ ((congrArg (v ≫ ·) ((reassoc_of% hσ) _)).trans
        (ι₁_comp_assoc v _).symm)
      refine Eq.trans ?_ ((reassoc_of% hk) _)
      simp only [rightModuleOfFunctor.source, Category.assoc]
      rw [reassoc_of% (shift_fst_snd hβ hB)]
      simp only [rightSelfTensored.source]
      rw [reassoc_of% (exteriorSquares.topSide_ι hB), map_arrowEnd]
      rfl)
  refine areNaturallyEquivalent_fibre m (m₀.trans ?_) (m₁.trans ?_) ?_ mi
  · exact (ι₁_fst_assoc (h := start)).trans ((congrArg (v ≫ ·) (fibreMapTo_ι _ _ _).symm).trans
      (Category.assoc _ _ _).symm)
  · refine Eq.trans ?_ hx.symm
    refine (ι₁_ofPath _).trans ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) ?_))
    simp only [Category.assoc]
    change pullback.snd _ _ ≫ rightSelfTensored.source S ≫ selfTensored.toOperad qB = _
    rw [← exteriorSquares.toPairs_fst_source hB, ← pullback.condition_assoc]
    refine congrArg (pullback.fst _ _ ≫ ·) ?_
    rw [reassoc_of% barPairs_fst hβ]
    rfl
  · exact mq.trans ((congrArg (fun m => fst _ _ ≫ m) ((congrArg (_ ≫ ·)
      (nerveMap_const z)).trans (comp_const _ _))).trans (comp_const _ _))

include hsp hsc hs₀ hσ hk hf in
/-- **The entry in `A` of the section is the unit.** -/
theorem exists_areNaturallyEquivalent_section_snd (hp : IsDeltaMonoidal 1 p)
    (hq : IsCoCartesianFibration qB) {y : U ⟶ fibre p (NDelta.pt fun _ => ⦋1⦌)}
    (hy : y ≫ (fibre _ _).ι =
      k ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.source p (𝟙 A)) :
    ∃ a₀, IsMonoidalUnit p a₀ ∧ AreNaturallyEquivalent y (SSet.const a₀) := by
  have := quasicategory_nDelta_one.{u}
  have hpc := hp.isCoCartesianFibration
  have := hpc.1
  have := fun s => quasicategory_fibre p s
  obtain ⟨a⟩ := hp.exists_vertex_pt_zero
  obtain ⟨G, hG⟩ := hpc.exists_isAssociatedFunctor
    (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1)))
  obtain ⟨T, ⟨Tp, Tc⟩, T₀, T₁⟩ := id hG
  refine ⟨G.app _ a, ⟨hp, G, a, Edge.id _, hG, isInvertibleEdge_id _⟩, ?_⟩
  let x : U ⟶ (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) :=
    v ≫ fibreMap (rightModuleOfFunctor.toAlgebra qB f) rfl _
  have h₀ := (hp.areNaturallyEquivalent_pt_zero x (SSet.const a)).comp_right G
  rw [const_comp] at h₀
  refine AreNaturallyEquivalent.trans ?_ h₀
  have Tp' : T ≫ p = SSet.const (NDelta.pt fun _ => ⦋0⦌) ▷ Δ[1] ≫
      nerveHomotopy ((Functor.const (DeltaN.{u} 1)ᵒᵖ).map DeltaN.toPoint) :=
    Tp.trans ((congrArg (fun w => snd _ _ ≫ SSet.yonedaEquiv.symm w) edgeOf_toPoint).trans
      (const_whiskerRight_nerveHomotopy
        ((Functor.const (DeltaN.{u} 1)ᵒᵖ).map DeltaN.toPoint) DeltaN.opPoint _).symm)
  obtain ⟨m, m₀, m₁, mp, mi⟩ := hpc.exists_invertible_between_ends
    (x ▷ Δ[1] ≫ T) (v ▷ Δ[1] ≫ s ≫ rightModuleOfFunctor.toAlgebra qB f)
    (by
      refine Eq.symm ?_
      refine (Category.assoc _ _ _).trans ((congrArg (x ▷ Δ[1] ≫ ·) Tp').trans (Eq.trans ?_
        ((congrArg (v ▷ Δ[1] ≫ ·) hsp).symm.trans ((congrArg (v ▷ Δ[1] ≫ ·)
          (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))))
      refine (MonoidalCategory.comp_whiskerRight_assoc _ _ _ _).symm.trans (Eq.trans ?_
        (MonoidalCategory.comp_whiskerRight_assoc _ _ _ _))
      rw [comp_const, comp_const])
    (by
      refine Eq.symm ?_
      refine (ι₀_comp_assoc x T).trans ((congrArg (x ≫ ·) T₀).trans ?_)
      refine Eq.trans ?_ ((congrArg (v ≫ ·) ((reassoc_of% hs₀) _).symm).trans
        (ι₀_comp_assoc v _).symm)
      exact (Category.assoc _ _ _).trans (congrArg (v ≫ ·) (Subcomplex.lift_ι _ _)))
    (fun w => by rw [lift_whiskerRight_assoc, SSet.const_comp]; exact Tc _)
    (fun w => by
      rw [lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact hf.isCoCartesianEdge_rightModule_toAlgebra hpc hq (hsc _))
  refine AreNaturallyEquivalent.symm (areNaturallyEquivalent_fibre m (m₀.trans ?_) (m₁.trans ?_)
    ?_ mi)
  · exact (ι₁_comp_assoc x T).trans ((congrArg (x ≫ ·) T₁).trans (Category.assoc _ _ _).symm)
  · refine (ι₁_comp_assoc v _).trans (Eq.trans ?_ hy.symm)
    refine (congrArg (v ≫ ·) ((reassoc_of% hσ) _)).symm.trans
      (((reassoc_of% hk) _).symm.trans ?_)
    refine congrArg (k ≫ ·) ?_
    exact (shift_fst_fst hβ hB).trans rfl
  · refine mp.trans ((congrArg (fun m => fst _ _ ≫ m) ?_).trans (comp_const _ _))
    refine (congrArg (ι₁ ≫ ·) (Category.assoc _ _ _)).trans ((ι₁_comp_assoc x _).trans
      ((congrArg (x ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) T₁).trans
        ((Category.assoc _ _ _).trans ((congrArg (G ≫ ·) (fibre_ι_comp p _)).trans
          (comp_const _ _)))))).trans (comp_const _ _)))

end functorBar

end InfinityCat
