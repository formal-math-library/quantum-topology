import Canon.Bridge.Proofs.FactorizationHomology.Agree.Sections
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Total
import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Extension
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.Transport
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy

/-!
# The cocone of a section on the cubes over a family, in a fibre

The cocone of the section of a lift on the cubes over a family of pieces is a colimit cocone
exactly when its evaluation at the identity, restricted to the active cubes, is one in the fibre.
For a family with one piece this evaluation is the end of the transport along the folds, as maps
to a set with one element sending no point to the base point are unique.

## Main results

* `FactorizationHomology.CubeCollage.isColimitCylinder_sliceCocone_iff_fibre`
* `FactorizationHomology.CubeCollage.activeIncl_sliceCocone_evalFibre`
* `FactorizationHomology.CubeCollage.evalFibre_vertexValue`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.Rectification
open Canon (SegalGamma NerveSection)
open Canon.RelativeExtension
open SSet.overVertex (collapseMap)

universe u

noncomputable section

namespace FactorizationHomology.CubeCollage

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The cocone of the section of a lift on the cubes over a family is a colimit cocone exactly
when its evaluation on the active cubes is one in the fibre. -/
theorem isColimitCylinder_sliceCocone_iff_fibre (hq : IsCoCartesianFibration q)
    (g : SSet.uliftFunctor.{u + 1, 0}.obj (nerve n) ⟶ elements q)
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map (toGamma n).toNerve ≫ segalNerve)
    (X : FrFam.{0} n) {c : SegalGamma}
    (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (familyPoint X) ⟶ c) :
    SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsCubesPoint)
          (PartialSection.ofSection (sectionOfLift (toGamma n).toNerve g hg)) (familyPoint X) h)
        (vertexValue (upMap.{u + 1} (toGamma n).toNerve)
          (PartialSection.ofSection (sectionOfLift (toGamma n).toNerve g hg)) (familyPoint X) h) ↔
      SSet.IsColimitCylinder
        (activeIncl X ▷ Δ[1] ≫
          sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsCubesPoint)
            (PartialSection.ofSection (sectionOfLift (toGamma n).toNerve g hg)) (familyPoint X) h ≫
          evalFibre q (FinPtd.ofSegal.{u + 1}.obj c))
        ((evalFibre q (FinPtd.ofSegal.{u + 1}.obj c)).app _
          (vertexValue (upMap.{u + 1} (toGamma n).toNerve)
            (PartialSection.ofSection (sectionOfLift (toGamma n).toNerve g hg)) (familyPoint X)
            h)) := by
  set Φ := PartialSection.ofSection (sectionOfLift (toGamma n).toNerve g hg)
  set k := sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsCubesPoint) Φ (familyPoint X) h
  set z := vertexValue (upMap.{u + 1} (toGamma n).toNerve) Φ (familyPoint X) h
  have : SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj c) :=
    quasicategory_straightenObj hq _
  have := hq.1
  have := quasicategory_fibre q (nerveEquiv.symm (FinPtd.ofSegal.{u + 1}.obj c))
  have hk : SSet.ι₁ ≫ k = SSet.const z := ι₁_comp_sliceCocone Φ (familyPoint X) h
  have hm : Mono (activeIncl.{u + 1} X) :=
    SSet.rightAnodyne_le_monomorphisms _ (rightAnodyne_activeIncl.{u + 1} X)
  refine (@SSet.IsColimitCylinder.precomp_iff_rightAnodyne _ _ _ _ k z hk (activeIncl.{u + 1} X)
    hm (rightAnodyne_activeIncl X)).symm.trans ?_
  let H : SSet.Homotopy (SSet.ι₀ ≫ activeIncl X ▷ Δ[1] ≫ k) (SSet.const z) :=
    { h := activeIncl X ▷ Δ[1] ≫ k
      rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim
      h₀ := rfl
      h₁ := (SSet.ι₁_comp_assoc _ _).trans
        ((congrArg (activeIncl X ≫ ·) hk).trans (SSet.comp_const _ _)) }
  exact (SSet.isColimitCylinder_comp_iff_of_rlp
    (rlp_evalFibre hq (FinPtd.ofSegal.{u + 1}.obj c)) H).symm.trans
      (iff_of_eq (congrArg (SSet.IsColimitCylinder · _) (Category.assoc _ _ _)))

end FactorizationHomology.CubeCollage

namespace InfinityCat.Rectification

section

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} {p : C ⟶ nerve I}

/-- The component at the last vertex, pushed forward and evaluated at the identity, is the value
of the slice section at the arrows to the object. -/
theorem evalId_map_valueAtLast {k : ℕ} (s : SectionSimplex p k) {c₀ c : I}
    (h : s.base.obj (Fin.last k) = c₀) (φ : c₀ ⟶ c) (A : ComposableArrows (Arrow I) k)
    (hA : ((genericSimplex (op ⦋k⦌), A) :
        ((Δ[k] : SSet.{u}) ⊗ nerve (Arrow I) : SSet.{u}).obj (op ⦋k⦌)) ∈
      (arrOver (SSet.yonedaEquiv.symm s.base : (Δ[k] : SSet.{u}) ⟶ nerve I)).obj (op ⦋k⦌))
    (hA' : A = pushChain s.base (Fin.last k) OrderHom.id Fin.le_last
      ((Functor.const _).obj (Under.mk (eqToHom h ≫ φ)))) :
    (evalId p c).app (op ⦋k⦌) (((straighten p).map φ).app (op ⦋k⦌)
      (Canon.RelativeNerve.valueAtLast (F := straighten p)
        ((elementsToRelativeNerve p).app (op ⦋k⦌) s) h)) =
      s.sect.app (op ⦋k⦌) ⟨(genericSimplex (op ⦋k⦌), A), hA⟩ := by
  obtain rfl := h
  subst hA'
  simp only [Canon.RelativeNerve.valueAtLast, eqToHom_refl]
  refine congrArg (s.sect.app (op ⦋k⦌)) (Subtype.ext (Prod.ext ?_ ?_))
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
  · refine CategoryTheory.Functor.ext (fun l => congrArg Arrow.mk ?_) fun l l' g => ?_
    · show _ ≫ eqToHom rfl ≫ φ ≫ 𝟙 _ = _ ≫ 𝟙 _ ≫ φ
      rw [Category.comp_id, eqToHom_refl]
      rfl
    · refine Arrow.hom_ext _ _ ?_ ?_
      · refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ _ ≫ b)
          (arrow_eqToHom_left _) (arrow_eqToHom_left _)).symm
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      · refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ _ ≫ b)
          (arrow_eqToHom_right _) (arrow_eqToHom_right _)).symm
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end

/-- Chains of arrows of pointed sets to sets with one element sending no point to the base point
are determined by their sources. -/
theorem arrowChain_ext_of_active {k : ℕ} {A A' : ComposableArrows (Arrow FinPtd.{u}) k}
    (hs : A ⋙ Arrow.leftFunc = A' ⋙ Arrow.leftFunc) (hc : ∀ l, (A.obj l).right.card = 1)
    (hc' : ∀ l, (A'.obj l).right.card = 1) (hA : ∀ l i, (A.obj l).hom i ≠ none)
    (hA' : ∀ l i, (A'.obj l).hom i ≠ none) (hr : ∀ {l l'} (g : l ⟶ l') i, (A.map g).right i ≠ none)
    (hr' : ∀ {l l'} (g : l ⟶ l') i, (A'.map g).right i ≠ none) : A = A' := by
  have key : ∀ {a b a' b' : FinPtd.{u}} (f : a ⟶ b) (f' : a' ⟶ b'), a = a' → b.card = 1 →
      b'.card = 1 → (∀ i, f i ≠ none) → (∀ i, f' i ≠ none) → HEq f f' := by
    rintro a ⟨b⟩ _ ⟨b'⟩ f f' rfl hb hb' hf hf'
    change b = 1 at hb
    change b' = 1 at hb'
    subst hb hb'
    refine heq_of_eq (funext fun i => ?_)
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hf i)
    obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 (hf' i)
    exact hx.trans ((congrArg some (Subsingleton.elim (α := Fin 1) x x')).trans hx'.symm)
  have hl : ∀ l, (A.obj l).left = (A'.obj l).left := Functor.congr_obj hs
  have hright : ∀ l, (A.obj l).right = (A'.obj l).right := fun l =>
    ULift.ext _ _ ((hc l).trans (hc' l).symm)
  have obj_ext : ∀ B B' : Arrow FinPtd.{u}, B.left = B'.left → B.right = B'.right →
      HEq B.hom B'.hom → B = B' := by
    rintro ⟨a, b, f⟩ ⟨a', b', f'⟩ (rfl : a = a') (rfl : b = b') h
    obtain rfl := eq_of_heq h
    rfl
  have hobj : ∀ l, A.obj l = A'.obj l := fun l => obj_ext _ _ (hl l) (hright l)
    (key _ _ (hl l) (hc l) (hc' l) (hA l) (hA' l))
  have hom : ∀ {B₁ B₂ B₁' B₂' : Arrow FinPtd.{u}}, B₁ = B₁' → B₂ = B₂' → ∀ (f : B₁ ⟶ B₂)
      (f' : B₁' ⟶ B₂'), HEq f.left f'.left → HEq f.right f'.right → HEq f f' := by
    rintro _ _ _ _ rfl rfl f f' h₁ h₂
    exact heq_of_eq (Arrow.hom_ext _ _ (eq_of_heq h₁) (eq_of_heq h₂))
  exact CategoryTheory.Functor.hext hobj fun l l' g => hom (hobj l) (hobj l') _ _
    (congr_arg_heq (fun F : ComposableArrows FinPtd.{u} k => F.map g) hs)
    (key _ _ (hright l) (hc l') (hc' l') (hr g) (hr' g))

end InfinityCat.Rectification

namespace FactorizationHomology.CubeCollage

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The index maps of a foldable simplex send no point to the base point. -/
theorem index_singles_ne_none {m : SimplexCategoryᵒᵖ}
    (S : (SSet.uliftFunctor.{u, 0}.obj (foldable n : SSet.{0})).obj m)
    {l l' : Fin (m.unop.len + 1)} (g : l ⟶ l') (i) :
    ((FrOp.proj n).app m ((singles n).app m S)).map g i ≠ none := by
  have hle : (⟨l⟩ : ULift.{0} (Fin (m.unop.len + 1))) ≤ ⟨l'⟩ := leOfHom g
  let e := CoherentNerve.Chains.edge (⟨l⟩ : ULift.{0} (Fin (m.unop.len + 1))) ⟨l'⟩ hle (op ⦋0⦌)
  refine (congrFun (FrFam.index_simplexMap ((singles n).app m S) (i := ⟨⟨l⟩⟩) (j := ⟨⟨l'⟩⟩) hle e
    (stdSimplex.vertex 0)).symm i).trans_ne ?_
  exact S.down.2.2 ⟨⟨l⟩⟩ ⟨⟨l'⟩⟩ (op ⦋0⦌) e (stdSimplex.vertex 0) i

/-- The index maps of the union of a foldable simplex send no point to the base point. -/
theorem index_unionEnd_ne_none {m : SimplexCategoryᵒᵖ}
    (S : (SSet.uliftFunctor.{u, 0}.obj (foldable n : SSet.{0})).obj m)
    {l l' : Fin (m.unop.len + 1)} (g : l ⟶ l') (i) :
    ((FrOp.proj n).app m ((unionEnd n).app m S)).map g i ≠ none := by
  have hle : (⟨l⟩ : ULift.{0} (Fin (m.unop.len + 1))) ≤ ⟨l'⟩ := leOfHom g
  let e := CoherentNerve.Chains.edge (⟨l⟩ : ULift.{0} (Fin (m.unop.len + 1))) ⟨l'⟩ hle (op ⦋0⦌)
  refine (congrFun (FrFam.index_simplexMap ((unionEnd n).app m S) (i := ⟨⟨l⟩⟩) (j := ⟨⟨l'⟩⟩) hle e
    (stdSimplex.vertex 0)).symm i).trans_ne ?_
  exact (isSideLift_unionEnd S.down ⟨⟨l⟩⟩ ⟨⟨l'⟩⟩ e (stdSimplex.vertex 0)).2 i

/-- At an arrow sending no point to the base point the evaluated section of a lift at a foldable
simplex is the end of the transport along the folds. -/
theorem evalId_sectionOfLift_val {Fl : FrOp.{u + 1} n ⟶ elements q}
    (hl : Fl ≫ elementsBase q = FrOp.proj n)
    (hg : (upToFrOp n ≫ Fl) ≫ elementsBase q =
      SSet.uliftFunctor.map (toGamma n).toNerve ≫ segalNerve)
    {m : SimplexCategoryᵒᵖ} (S : (SSet.uliftFunctor.{u + 1, 0}.obj (foldable n : SSet.{0})).obj m)
    (φ : (baseChain (upMap.{u + 1} (toGamma n).toNerve) (m := m) ⟨S.down.1⟩).obj (Fin.last _) ⟶
      SegalGamma.mk 1) (hφ : ∀ i, φ.toFun i ≠ none) :
    (evalId q (FinPtd.ofSegal.{u + 1}.obj (SegalGamma.mk 1))).app m
        ((PartialSection.ofSection (sectionOfLift (toGamma n).toNerve (upToFrOp n ≫ Fl) hg)).val _
          (Canon.RelativeExtension.mk (upMap.{u + 1} (toGamma n).toNerve) (m := m) ⟨S.down.1⟩ φ)
          trivial) =
      (SSet.ι₁ ≫ transport Fl hl).app m S := by
  let A := (foldIndex n).app m (SSet.ι₁.app m S)
  have hbase : ((upToFrOp.{u + 1} n ≫ Fl).app m (upSimplex S.down.1)).base =
      (srcNerve FinPtd.{u + 1}).app m A :=
    base_eq_src _ _ (singles_base Fl hl) (SSet.ι₁.app m S)
  refine (congrArg (fun w => ((evalId q (FinPtd.ofSegal.{u + 1}.obj (SegalGamma.mk 1))).app m) w)
    (PartialSection.ofSection_val
      (sectionOfLift (toGamma n).toNerve (upToFrOp n ≫ Fl) hg) _)).trans ?_
  refine (evalId_map_valueAtLast ((upToFrOp.{u + 1} n ≫ Fl).app m (upSimplex S.down.1)) _ _ A
    (generic_mem _ hbase) ?_).trans rfl
  have key : ∀ {k : ℕ} {B B' : ComposableArrows FinPtd.{u + 1} k}, B = B' →
      (∀ {l l' : Fin (k + 1)} (f : l ⟶ l') i, B'.map f i ≠ none) →
      ∀ {l l' : Fin (k + 1)} (f : l ⟶ l') i, B.map f i ≠ none := by
    rintro k B _ rfl hB
    exact hB
  have e : ((upToFrOp.{u + 1} n ≫ Fl).app m (upSimplex S.down.1)).base =
      (FrOp.proj n).app m ((singles n).app m S) :=
    congrArg (fun k : FrOp.{u + 1} n ⟶ NFin.{u + 1} => k.app m ((singles n).app m S)) hl
  have comp_ne : ∀ {a b c : FinPtd.{u + 1}} (f : a ⟶ b) (f' : b ⟶ c), (∀ i, f i ≠ none) →
      (∀ i, f' i ≠ none) → ∀ i, (f ≫ f') i ≠ none := by
    intro a b c f f' hf hf' i
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
    show (f i).bind f' ≠ none
    rw [hj]
    exact hf' j
  have eq_ne : ∀ {a b : FinPtd.{u + 1}} (e : a = b) i, (eqToHom e : a ⟶ b) i ≠ none := by
    rintro a _ rfl i
    exact Option.some_ne_none i
  refine arrowChain_ext_of_active hbase.symm (fun l => card_unionObj (S.down.2.1 ⟨⟨l⟩⟩))
    (fun _ => rfl) (fun l i => index_sideFold _ _ i)
    (fun l => comp_ne _ _ (key e (fun {l l'} f => index_singles_ne_none S f) _)
      (comp_ne _ _ (eq_ne _) fun i => ?_))
    (fun f i => index_unionEnd_ne_none S f i) (fun _ _ => Option.some_ne_none _)
  exact (congrFun (congrArg SegalGamma.Hom.toFun
    (lastHom_mk (p := upMap.{u + 1} (toGamma n).toNerve) (m := m) ⟨S.down.1⟩ φ)) i).trans_ne (hφ i)

/-- On the active cubes over a family with one piece the evaluated cocone of the section of a
lift is the end of the transport along the folds. -/
theorem activeIncl_sliceCocone_evalFibre {Fl : FrOp.{u + 1} n ⟶ elements q}
    (hl : Fl ≫ elementsBase q = FrOp.proj n)
    (hg : (upToFrOp n ≫ Fl) ≫ elementsBase q =
      SSet.uliftFunctor.map (toGamma n).toNerve ≫ segalNerve)
    {X : FrFam.{0} n} (hX : X.card = 1)
    (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (familyPoint X) ⟶ SegalGamma.mk 1)
    (hh : ∀ i, h.toFun i ≠ none) :
    (activeIncl X ▷ Δ[1] ≫
      sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsCubesPoint)
        (PartialSection.ofSection (sectionOfLift (toGamma n).toNerve (upToFrOp n ≫ Fl) hg))
        (familyPoint X) h ≫
      evalFibre q (FinPtd.ofSegal.{u + 1}.obj (SegalGamma.mk 1))) ≫ (fibre q _).ι =
      collapseFoldable hX ≫ SSet.ι₁ ≫ transport Fl hl := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
  obtain ⟨⟨x⟩, t⟩ := z
  let g := (collapseMap m.unop (SSet.stdSimplex.objEquiv t)).op
  let W : (SSet.uliftFunctor.{u + 1, 0}.obj (foldable n : SSet.{0})).obj
      (op ⦋m.unop.len + 1⦌) := ⟨⟨x.1.1, mem_foldable hX x⟩⟩
  refine (congrArg (fun w => ((evalId q (FinPtd.ofSegal.{u + 1}.obj (SegalGamma.mk 1))).app m) w)
    (PartialSection.val_congr (PartialSection.ofSection
      (sectionOfLift (toGamma n).toNerve (upToFrOp n ≫ Fl) hg))
      (map_mk g _ _) trivial trivial)).trans ?_
  refine evalId_sectionOfLift_val hl hg ((collapseFoldable.{u + 1} hX).app m (⟨x⟩, t)) _ ?_
  have comp_ne : ∀ {a b c : SegalGamma} (f : a ⟶ b) (f' : b ⟶ c), (∀ i, f.toFun i ≠ none) →
      (∀ i, f'.toFun i ≠ none) → ∀ i, (f ≫ f').toFun i ≠ none := by
    intro a b c f f' hf hf' i
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
    show (f.toFun i).bind f'.toFun ≠ none
    rw [hj]
    exact hf' j
  have eq_ne : ∀ {a b : SegalGamma} (e : a = b) i, (eqToHom e : a ⟶ b).toFun i ≠ none := by
    rintro a _ rfl i
    exact Option.some_ne_none i
  refine comp_ne _ _ (comp_ne _ _ (eq_ne _) ?_) (comp_ne _ _ (eq_ne _) hh)
  have key : ∀ {k : ℕ} {B B' : ComposableArrows FinPtd.{u + 1} k}, B = B' →
      (∀ {l l' : Fin (k + 1)} (f : l ⟶ l') i, B'.map f i ≠ none) →
      ∀ {l l' : Fin (k + 1)} (f : l ⟶ l') i, B.map f i ≠ none := by
    rintro k B _ rfl hB
    exact hB
  have e : NerveSection.chain (toGamma n).toNerve x.1.1 ⋙ FinPtd.ofSegal.{u + 1} =
      (FrOp.proj n).app _ ((singles n).app _ W) :=
    (congrArg (fun k : SSet.uliftFunctor.{u + 1, 0}.obj (nerve n) ⟶ NFin.{u + 1} =>
      k.app _ (upSimplex x.1.1)) (upToFrOp_proj (n := n))).symm
  exact key e (fun {l l'} f => index_singles_ne_none W f)
    (homOfLE (Fin.le_last (g.unop.toOrderHom (Fin.last m.unop.len))))

/-- At a family with one piece the evaluated value of the section of a lift is the end of the
transport along the folds. -/
theorem evalFibre_vertexValue {Fl : FrOp.{u + 1} n ⟶ elements q}
    (hl : Fl ≫ elementsBase q = FrOp.proj n)
    (hg : (upToFrOp n ≫ Fl) ≫ elementsBase q =
      SSet.uliftFunctor.map (toGamma n).toNerve ≫ segalNerve)
    {X : FrFam.{0} n} (hX : X.card = 1)
    (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (familyPoint X) ⟶ SegalGamma.mk 1)
    (hh : ∀ i, h.toFun i ≠ none) :
    ((evalFibre q (FinPtd.ofSegal.{u + 1}.obj (SegalGamma.mk 1))).app _
      (vertexValue (upMap.{u + 1} (toGamma n).toNerve)
        (PartialSection.ofSection (sectionOfLift (toGamma n).toNerve (upToFrOp n ≫ Fl) hg))
        (familyPoint X) h)).1 =
      (SSet.ι₁ ≫ transport Fl hl).app _ ⟨⟨familyVertex X, familyVertex_mem_foldable hX⟩⟩ :=
  evalId_sectionOfLift_val hl hg ⟨⟨familyVertex X, familyVertex_mem_foldable hX⟩⟩ h hh

end FactorizationHomology.CubeCollage
