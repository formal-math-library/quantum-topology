import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerNatural
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerTransfer
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ModuleBijection

/-!
# Whiskering is bijective after a corner given at the action

Cells with one more index over a right module that are fixed away from the steps into the module
give natural endomorphisms, all determined by the one at the degenerate step on the module. So it
is enough to know that at the action the endomorphism is the image of the idempotent of a retract,
along a whiskering into which composition is fully faithful.

## Main results

* `HigherFusion.hasWhiskerBijection_of_actionCorner`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink BraidedDualizability.Reading
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

open CellElements

variable {X : NUpleSimplicialSpace.{0} 3}
  {μ μ' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}

/-- The degenerate step on the last row has the words of that row. -/
theorem hasShape_lastStep {w : rightModuleCells₂.obj (op (biIndex 1 1))} {o : Fin 3} {n m : ℕ}
    (hw : HasShape w o n m) : HasShape (CornerCells.lastStep (S := rightModuleCells₂) w) o m m :=
  ⟨hw.1, hw.2.1, hw.2.2.2, hw.2.2.2⟩

/-- Steps into the module have the same last row if it has the same words. -/
theorem map_lastRow_eq {w w' : rightModuleCells₂.obj (op (biIndex 1 1))} {n n' m : ℕ}
    (hw : HasShape w 2 n m) (hw' : HasShape w' 2 n' m) :
    rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w' := by
  have s : Shaped (𝟙 rightModuleCells₂) w 2 n m := hw
  have s' : Shaped (𝟙 rightModuleCells₂) w' 2 n' m := hw'
  refine eq_of_row (funext fun i => ?_) fun i => ?_
  · fin_cases i
    exacts [hw.1.trans hw'.1.symm, hw.2.1.trans hw'.2.1.symm]
  · fin_cases i
    exact s.len_one.trans s'.len_one.symm

/-- Whiskering by an arrow, then composing with a fixed 2-morphism at it. -/
abbrev moduleAction {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hC : IsCompleteNFoldSegal X)
    {x y z : X.Obj} (hV : IsCompleteNFoldSegal (X.homSpace x z)) {a a' : (X.homSpace x y).Obj}
    {U : (X.homSpace y z).Obj} {p p' U' : (X.homSpace x z).Obj}
    (σ : SpanPoint (X.compFirst x y z)
      (X.compSecond x y z) (X.compComposite x y z) a U p) (σ' : SpanPoint (X.compFirst x y z)
      (X.compSecond x y z) (X.compComposite x y z) a' U p')
    (e : hoCat ((X.homSpace x z).homSpace p' U')) :
    hoCat ((X.homSpace x y).homSpace a a') ⥤ hoCat ((X.homSpace x z).homSpace p U') :=
  (arrowSpan hC x y z).swap.whiskerFst (show (arrowSpan hC x y z).Point _ _ _ from σ).swap
      (show (arrowSpan hC x y z).Point _ _ _ from σ').swap
      (hoCat.mk ((X.homSpace y z).idHom U)) ⋙
    compRight hV p e

/-- **Bijectivity after a corner at the action**, for whiskering by an arrow and composing with a
2-morphism that is, up to the corner, the image of a retract of full and faithful composition. -/
theorem exists_reading_of_corner {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hC : IsCompleteNFoldSegal X) {x y z : X.Obj} (hxy : IsCompleteNFoldSegal (X.homSpace x y))
    (hxz : IsCompleteNFoldSegal (X.homSpace x z)) {a t t₁ : (X.homSpace x y).Obj}
    {U : (X.homSpace y z).Obj} {p p' p₁ U' : (X.homSpace x z).Obj}
    (τ : SpanPoint (X.compFirst x y z)
      (X.compSecond x y z) (X.compComposite x y z) a U p) (τ' : SpanPoint (X.compFirst x y z)
      (X.compSecond x y z) (X.compComposite x y z) t U p')
    (τ₁ : SpanPoint (X.compFirst x y z)
      (X.compSecond x y z) (X.compComposite x y z) t₁ U p₁)
    (e : hoCat ((X.homSpace x z).homSpace p₁ U'))
    [(moduleAction hC hxz τ τ₁ e).Full] [(moduleAction hC hxz τ τ₁ e).Faithful]
    {c c₀ : hoCat ((X.homSpace x y).homSpace t t₁)} [(compRight hxy a c₀).Full]
    [(compRight hxy a c₀).Faithful] (i : c₀ ⟶ c) (r : c ⟶ c₀) (hir : i ≫ r = 𝟙 c₀)
    {d : hoCat ((X.homSpace x z).homSpace p' U')} (k : (moduleAction hC hxz τ' τ₁ e).obj c ≅ d)
    (εd : d ⟶ d) (hk : (moduleAction hC hxz τ' τ₁ e).map (r ≫ i) ≫ k.hom = k.hom ≫ εd)
    (ε : 𝟭 (hoCat ((X.homSpace x z).homSpace p U')) ⟶ 𝟭 _)
    (hε : ∀ q : hoCat ((X.homSpace x z).homSpace p p'),
      ε.app ((compFunctor hxz p p' U').obj (q, d)) =
        (compFunctor hxz p p' U').map (Prod.mkHom (𝟙 q) εd)) :
    ∃ (Φ : hoCat ((X.homSpace x y).homSpace a t) × hoCat ((X.homSpace y z).homSpace U U) ⥤
        hoCat ((X.homSpace x z).homSpace p p'))
      (_ : (hoCat.map (homSpaceMapOfEq (X.compFirst x y z) τ.fst_eq τ'.fst_eq)).prod'
        (hoCat.map (homSpaceMapOfEq (X.compSecond x y z) τ.snd_eq τ'.snd_eq)) ⋙ Φ ≅
        hoCat.map (homSpaceMapOfEq (X.compComposite x y z) τ.third_eq τ'.third_eq)),
      ∃ G : hoCat ((X.homSpace x y).homSpace a t) ⥤ hoCat ((X.homSpace x z).homSpace p U'),
        G = whiskerThen Φ (compFunctor hxz p p' U')
          (hoCat.mk ((X.homSpace y z).idHom U)) d ∧
        ∀ (P Q : hoCat ((X.homSpace x y).homSpace a t)) (g : G.obj P ⟶ G.obj Q),
          ∃! f : P ⟶ Q, CategoryStruct.comp (X := G.obj P) (Y := G.obj P) (Z := G.obj Q)
            (ε.app (G.obj P)) (G.map f) = ε.app (G.obj P) ≫ g := by
  let σ : (arrowSpan hC x y z).Point a U p := τ
  let σ' : (arrowSpan hC x y z).Point t U p' := τ'
  let σ₁ : (arrowSpan hC x y z).Point t₁ U p₁ := τ₁
  let S := (arrowSpan hC x y z).swap
  let idU := hoCat.mk ((X.homSpace y z).idHom U)
  let s := arrowSpan hC x y z
  refine ⟨s.comp σ σ', spanCompIso (isPairSpan_homSpaceMapOfEq s.isPairSpan τ.fst_eq τ'.fst_eq
    τ.snd_eq τ'.snd_eq) (homSpaceMapOfEq s.third τ.third_eq τ'.third_eq), _, rfl, fun P Q g => ?_⟩
  obtain ⟨sw⟩ := s.nonempty_comp_swap σ σ'
  obtain ⟨v⟩ := nonempty_compFunctor_leftUnit (isCompleteNFoldSegal_homSpace hC y z) (a := U)
    (b := U)
  obtain ⟨θ⟩ := S.nonempty_whiskerAction_comp hxz σ.swap σ'.swap σ₁.swap (k'' := idU) (v.app idU) e
  refine existsUnique_comp_map_of_iso
    (G' := S.whiskerFst σ.swap σ'.swap idU ⋙ compRight hxz p d)
    (Functor.isoWhiskerRight ((NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
        Prod.sectL _ idU ⋙ s.comp σ σ' ≅
          Prod.sectR idU _ ⋙ CategoryTheory.Prod.swap _ _ ⋙ s.comp σ σ') ≪≫
      Functor.isoWhiskerLeft (Prod.sectR idU _) sw.symm) _) _ (fun P Q g => ?_) g
  exact existsUnique_comp_map_of_corner _ (S.whiskerFst σ.swap σ'.swap idU) _ _ _ θ _ i r hir k
    εd hk hε g

namespace CornerCells

variable {S : (MultiSimplex 2)ᵒᵖ ⥤ Type} {ν ν' : S ⋙ discrete ⟶ (truncation 2 1).obj X}
  (E : CornerCells ν) {a : ℕ} {o : Fin (a + 1) → X.Obj} {N : ObjectsSpan X o} (hN : HasCells N)
  (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → ν.app k = ν'.app k)

/-- The endomorphism of the identity of a row depends only on its degenerate step. -/
theorem unitEndo_congr {w w' : S.obj (op (biIndex a 1))} (e : lastStep w = lastStep w')
    (hw : IsOver ν o w) (hw' : IsOver ν o w') {T : N.space.Obj}
    (hT : IsRow ν N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)
    (hT' : IsRow ν N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w') T) :
    E.unitEndo hN h w hw hT = E.unitEndo hN h w' hw' hT' := by
  have key : ∀ {u u' : S.obj (op (biIndex a 1))} (_ : u = u') (hu : IsOver ν o u)
      (hu' : IsOver ν o u') (r₀ r₁ r₀' r₁')
      (k : (pairsChart ν ν' h N u hu T T r₀ r₁).self = N.space.idHom T)
      (k' : (pairsChart ν ν' h N u' hu' T T r₀' r₁').self = N.space.idHom T),
      eqToHom (congrArg hoCat.mk k).symm ≫ E.endo hN u hu r₀ r₁ h (𝟙 _) ≫
          eqToHom (congrArg hoCat.mk k) =
        eqToHom (congrArg hoCat.mk k').symm ≫ E.endo hN u' hu' r₀' r₁' h (𝟙 _) ≫
          eqToHom (congrArg hoCat.mk k') := by
    rintro u _ rfl hu hu' r₀ r₁ r₀' r₁' k k'
    rfl
  exact key e _ _ _ _ _ _ (lastStep_self h w hw hT) (lastStep_self h w' hw' hT')

end CornerCells

section Step

variable {x y : X.Obj} {A T : (X.homSpace x y).Obj}
  {w : rightModuleCells₂.obj (op (biIndex 1 1))} (hw : IsOver μ ![x, y] w)
  (hA : IsRow μ (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
  (hT : IsRow μ (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)
  (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)

/-- The value at a step, among the arrows between its rows. -/
abbrev stepSelf : hoCat ((X.homSpace x y).homSpace A T) :=
  hoCat.mk (pairSelf μ μ' h (arrowsSpan x y) w hw A T hA hT)

/-- The endomorphism at a step, among the arrows between its rows. -/
abbrev stepEndo (E : CornerCells μ) : stepSelf hw hA hT h ⟶ stepSelf hw hA hT h :=
  E.endo (hasCells_arrowsSpan x y) w hw hA hT h (𝟙 _)

end Step

/-- The value at an idle step is the identity of its row. -/
theorem stepSelf_idle {x y : X.Obj} {T : (X.homSpace x y).Obj}
    {w : rightModuleCells₂.obj (op (biIndex 1 1))} (e : CornerCells.lastStep w = w)
    (hw : IsOver μ ![x, y] w)
    (hA : IsRow μ (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) T)
    (hT : IsRow μ (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k) :
    stepSelf hw hA hT h = hoCat.mk ((X.homSpace x y).idHom T) := by
  have key : ∀ {u : rightModuleCells₂.obj (op (biIndex 1 1))} (_ : u = w) (hu : IsOver μ ![x, y] u)
      (r₀ r₁), (pairsChart μ μ' h (arrowsSpan x y) u hu T T r₀ r₁).self =
        pairSelf μ μ' h (arrowsSpan x y) w hw T T hA hT := by
    rintro _ rfl hu r₀ r₁
    rfl
  exact congrArg hoCat.mk ((key e (hw.map μ (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1))
    (CornerCells.isRow_lastStep w 0 hT) (CornerCells.isRow_lastStep w 1 hT)).symm.trans
      (CornerCells.lastStep_self h w hw hT))

-- Values on charts and arrow spaces agree only after unfolding the charts.
set_option maxHeartbeats 1600000 in
/-- **The endomorphism at a module step is natural and, at a composite with the action, the
composite with that at the action.** -/
theorem exists_natural_stepEndo (E : CornerCells μ)
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k) {x z : X.Obj}
    (hxz : IsCompleteNFoldSegal (X.homSpace x z)) {U p p' : (X.homSpace x z).Obj}
    {w₃ w₄ : rightModuleCells₂.obj (op (biIndex 1 1))} {n : ℕ} (s₃ : HasShape w₃ 2 1 0)
    (s₄ : HasShape w₄ 2 n 0) (h₃ : IsOver μ ![x, z] w₃) (h₄ : IsOver μ ![x, z] w₄)
    (hE₃ : IsRow μ (arrowsSpan x z) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₃) p')
    (hU : IsRow μ (arrowsSpan x z) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₃) U)
    (hE₄ : IsRow μ (arrowsSpan x z) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₄) p)
    (hU₄ : IsRow μ (arrowsSpan x z) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₄) U) :
    ∃ ε : 𝟭 (hoCat ((X.homSpace x z).homSpace p U)) ⟶ 𝟭 _,
      stepEndo h₄ hE₄ hU₄ h E = ε.app (stepSelf h₄ hE₄ hU₄ h) ∧
      ∀ q : hoCat ((X.homSpace x z).homSpace p p'),
        ε.app ((compFunctor (n := 0) hxz p p' U).obj (q, stepSelf h₃ hE₃ hU h)) =
          (compFunctor (n := 0) hxz p p' U).map
            (Prod.mkHom (𝟙 q) (stepEndo h₃ hE₃ hU h E)) := by
  let ρ := (nonempty_compFunctor_rightUnit (n := 0) hxz (a := p) (b := U)).some
  let ρ' := (nonempty_compFunctor_rightUnit (n := 0) hxz (a := p') (b := U)).some
  let e₀ := E.unitEndo (hasCells_arrowsSpan x z) h w₄ h₄ hU₄
  have hd : stepEndo h₃ hE₃ hU h E = (rightCorner ρ'
      (E.unitEndo (hasCells_arrowsSpan x z) h w₃ h₃ hU)).app (stepSelf h₃ hE₃ hU h) :=
    E.endo_eq_rightCorner (hasCells_arrowsSpan x z) h w₃ h₃ hE₃ hU _
      (compFunctorIso (n := 0) hxz p' U U) ρ'
  have he : e₀ = E.unitEndo (hasCells_arrowsSpan x z) h w₃ h₃ hU := E.unitEndo_congr _ h
    (eq_of_hasShape (hasShape_lastStep s₄) (hasShape_lastStep s₃) (by simp)) h₄ h₃ hU₄ hU
  refine ⟨rightCorner ρ e₀, E.endo_eq_rightCorner (hasCells_arrowsSpan x z) h w₄ h₄ hE₄ hU₄ _
    (compFunctorIso (n := 0) hxz p U U) ρ, fun q => ?_⟩
  rw [hd, ← he]
  exact rightCorner_app_comp (n := 0) hxz ρ ρ' e₀ q _

-- Values on charts and arrow spaces agree only after unfolding the charts.
set_option maxHeartbeats 2000000 in
/-- **Whiskering by the module, then composing with the action, is bijective on classes after a
corner given at the action.** -/
theorem hasWhiskerBijection_of_actionCorner (E : CornerCells μ)
    (hfix : ∀ w : rightModuleCells₂.obj (op (biIndex 1 1)),
      (gridOf w).obj 0 = (gridOf w).obj 1 → E.IsFixed w (𝟙 _))
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)
    (hX : ∀ k, SSet.KanComplex (X.obj k)) (hC : IsCompleteNFoldSegal X)
    (hV : ∀ x y : X.Obj, IsCompleteNFoldSegal (X.homSpace x y))
    (hp : IsProductOverSteps (cellClassesπ μ μ' h)) (o : Fin 3 → X.Obj)
    (hμ : ∀ v : rightModuleCells₂.obj (op (biIndex 0 0)),
      IsOver μ (fun _ => o ((gridOf v).obj 0)) v)
    (H : ∀ {w : rightModuleCells₂.obj (op (biIndex 1 1))}, HasShape w 2 1 0 →
      ∀ (hw : IsOver μ ![o 1, o 2] w) {t : (X.homSpace (o 1) (o 1)).Obj}
        {p U : (X.homSpace (o 1) (o 2)).Obj}
        (τ : SpanPoint (X.compFirst (o 1) (o 1) (o 2))
          (X.compSecond (o 1) (o 1) (o 2)) (X.compComposite (o 1) (o 1) (o 2)) t U p)
        (hp₀ : IsRow μ (arrowsSpan (o 1) (o 2)) (rightModuleCells₂.map (biHom (K := biIndex 1 1)
          (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) p)
        (hU : IsRow μ (arrowsSpan (o 1) (o 2)) (rightModuleCells₂.map (biHom (K := biIndex 1 1)
          (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) U)
        (R : rightModuleCells₂.obj (op (biIndex 2 0)))
        (_ : IsRow μ (compsSpan (o 1) (o 1) (o 2)) R τ.pt)
        (_ : rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op R =
          rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w)
        (_ : rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op R =
          rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w),
        ∃ (t₁ : (X.homSpace (o 1) (o 1)).Obj) (p₁ : (X.homSpace (o 1) (o 2)).Obj)
          (τ₁ : SpanPoint (X.compFirst (o 1) (o 1) (o 2))
            (X.compSecond (o 1) (o 1) (o 2)) (X.compComposite (o 1) (o 1) (o 2)) t₁ U p₁)
          (e : hoCat ((X.homSpace (o 1) (o 2)).homSpace p₁ U))
          (y y₀ : hoCat ((X.homSpace (o 1) (o 1)).homSpace t t₁)) (i : y₀ ⟶ y) (r : y ⟶ y₀),
          i ≫ r = 𝟙 y₀ ∧
          (∀ (s : (X.homSpace (o 1) (o 1)).Obj) (q : (X.homSpace (o 1) (o 2)).Obj)
            (σ : SpanPoint (X.compFirst (o 1) (o 1) (o 2))
              (X.compSecond (o 1) (o 1) (o 2)) (X.compComposite (o 1) (o 1) (o 2)) s U q),
            (moduleAction (n := 0) hC (hV (o 1) (o 2)) σ τ₁ e).Full ∧
              (moduleAction (n := 0) hC (hV (o 1) (o 2)) σ τ₁ e).Faithful) ∧
          (∀ s, (compRight (n := 0) (hV (o 1) (o 1)) s y₀).Full ∧
            (compRight (n := 0) (hV (o 1) (o 1)) s y₀).Faithful) ∧
          ∃ k : (moduleAction (n := 0) hC (hV (o 1) (o 2)) τ τ₁ e).obj y ≅
                stepSelf hw hp₀ hU h,
            (moduleAction (n := 0) hC (hV (o 1) (o 2)) τ τ₁ e).map (r ≫ i) ≫ k.hom =
                k.hom ≫ stepEndo hw hp₀ hU h E) :
    HasWhiskerBijection (cellClassesπ μ μ' h) := by
  refine hasWhiskerBijection_of_corner h hX hC hV hp o hμ
    (fun F => E.endo (hasCells_arrowsSpan F.fst F.snd) _ F.over F.isRow_source F.isRow_target h
      (𝟙 _))
    (E.isNatural_family h hV (o := fun u => o ((gridOf u).obj 0)) hμ hC hfix) ?_
  intro n w₁ w₃ w₄ s₁ s₃ s₄ h₁ h₃ h₄ A A' B B' E₀ E' U τ τ' hB hB' hE₃ hU hE₄ hU₄ R hR R₀ R₁
  -- the module steps have one last row
  obtain rfl : B' = U := hB'.unique ((map_lastRow_eq s₁ s₃).symm ▸ hU)
  have e₁ : CornerCells.lastStep (S := rightModuleCells₂) w₁ = w₁ :=
    eq_of_hasShape (hasShape_lastStep s₁) s₁ (by simp)
  have row₁ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₁ = rightModuleCells₂.map (biHom (K := biIndex 1 1)
        (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₁ := by
    conv_lhs => rw [← e₁]
    refine (Functor.map_comp_apply _ _ _ _).symm.trans ?_
    rw [← op_comp]
    exact congrArg (fun t => rightModuleCells₂.map (Quiver.Hom.op t) w₁)
      (funext fun i => by fin_cases i <;> rfl)
  obtain rfl : B = B' := hB.unique (row₁.symm ▸ hB')
  have b₀ := stepSelf_idle e₁ h₁ hB hB' h
  -- the data are taken for an abstract goal, whose re-checking is cheap
  suffices key : ∀ P : Prop, (_ → P) → P from key _ id
  intro P hP
  obtain ⟨t₁, p₁, τ₁, e, y, y₀, i, r, hir, hT, hy, k, hk⟩ :=
    H s₃ h₃ τ' hE₃ hU R hR (R₀.trans (map_lastRow_eq s₁ s₃)) R₁
  have := (hy A).1
  have := (hy A).2
  have hε := exists_natural_stepEndo E h (hV (o 1) (o 2)) s₃ s₄ h₃ h₄ hE₃ hU hE₄ hU₄
  obtain ⟨ε, hε₄, hε₃⟩ := hε
  let τa : SpanPoint (X.compFirst (o 1) (o 1) (o 2))
    (X.compSecond (o 1) (o 1) (o 2)) (X.compComposite (o 1) (o 1) (o 2)) A B E₀ :=
    ⟨τ.pt, τ.fst_eq, τ.snd_eq, τ.third_eq⟩
  let τt : SpanPoint (X.compFirst (o 1) (o 1) (o 2))
    (X.compSecond (o 1) (o 1) (o 2)) (X.compComposite (o 1) (o 1) (o 2)) A' B E' :=
    ⟨τ'.pt, τ'.fst_eq, τ'.snd_eq, τ'.third_eq⟩
  have := (hT _ _ τa).1
  have := (hT _ _ τa).2
  have hr := exists_reading_of_corner (n := 0) hC (hV (o 1) (o 1)) (hV (o 1) (o 2)) τa τt
    τ₁ e i r hir k (stepEndo h₃ hE₃ hU h E) hk ε (by with_reducible exact hε₃)
  obtain ⟨Φ, eΦ, G, hG, key⟩ := hr
  rw [← b₀] at hG
  exact hP ⟨ε, hε₄, Φ, eΦ, compFunctor (n := 0) (hV (o 1) (o 2)) E₀ E' B,
    compFunctorIso (n := 0) (hV (o 1) (o 2)) E₀ E' B, G, hG, key⟩

end HigherFusion
