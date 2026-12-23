import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory.EkMonoidal
import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory.EkMonoidal.Witnesses.JoinModules
import Canon.Lemmas.SSet.TerminalMonoidal

/-!
# Tests for the `E_k`-monoidal category of modules over an `E_k`-algebra

* `SSet.OperadModuleMonoidalStructure_null_value`: on a null semi-inert arrow a module takes the
  value of the algebra at the target.
* `SSet.OperadModuleMonoidalStructure_ext_zero`: so over `⟨0⟩` there is one module only.
* `SSet.OperadModuleMonoidalStructure_terminal`: over the terminal symmetric monoidal ∞-category
  the modules over an algebra form `E_k^⊗` itself.
* `SSet.OperadModuleMonoidalStructure_join`: in a semilattice with the join as tensor product an
  element `c` is an algebra, and every element `m ≥ c` is a module over it.
-/

namespace SSet

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite
open Operad.LittleCubesTensor

/-- A vertex of the modules over `A` is a pair whose module part has, at every null arrow, the
value of the algebra part at the target, and whose algebra part is `A`. -/
theorem OperadModuleMonoidalStructure_null_value {C : SSet.{u}} (k : ℕ)
    (q : C ⟶ finPointedNerve.{u}) (hq : IsSymmetricMonoidalInfinityCategory q)
    (hc : IsCompatibleWithColimitsOfShape (𝟙 finPointedNerve.{u}) q deltaOpNerve.{u})
    (A : (ekAlgebraSections k q) _⦋0⦌)
    (M : (OperadModuleMonoidalStructure k q hq hc A).left _⦋0⦌) :
    ∃ s : ((modObjects (ekNerveProj.{u} k) (pullback.snd q (ekNerveProj.{u} k)) : SSet.{u}) ⊗
        ekAlgebraSections k q) _⦋0⦌,
      s.2 = A ∧
      (OperadModuleMonoidalStructure k q hq hc A).hom.app _ M =
        (fiberwiseSections.proj _ _ _).app _ s.1.1 ∧
      ∀ y c, y ∈ (nullArrows (ekNerveProj.{u} k)).obj (op ⦋0⦌) →
        s.1.1.1.2 ⦋0⦌ (𝟙 _) y = some c →
        c = (uncurry (yonedaEquiv.symm ((algSections.toFun
            (pullback.snd q (ekNerveProj.{u} k))).app _ s.2.1))).app _
          ((semiInertArrowCategory.eval (ekNerveProj.{u} k) 1).app _ y,
            stdSimplex.objEquiv.symm (𝟙 _)) := by
  let s := (pullback.fst ((modObjectsOperad (ekNerveProj.{u} k)
    (pullback.snd q (ekNerveProj.{u} k))).ι ≫ snd _ _) (const A)).app _ M
  refine ⟨s.1, ?_, rfl, fun y c hy hval => ?_⟩
  · have h := congrArg (fun f => f.app (op ⦋0⦌) M)
      (pullback.condition (f := (modObjectsOperad (ekNerveProj.{u} k)
        (pullback.snd q (ekNerveProj.{u} k))).ι ≫ snd _ _) (g := const A))
    refine h.trans ?_
    have key : ∀ t : (Δ[0] : SSet.{u}).obj (op ⦋0⦌), (const A : Δ[0] ⟶ _).app (op ⦋0⦌) t = A := by
      intro t
      have hf : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, (ekAlgebraSections k q).map f.op A = A := fun f => by
        rw [Subsingleton.elim f (𝟙 _)]
        simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
      exact hf _
    exact key ((pullback.snd ((modObjectsOperad (ekNerveProj.{u} k)
      (pullback.snd q (ekNerveProj.{u} k))).ι ≫ snd _ _) (const A)).app _ M)
  · have hs : s.1 ∈ (modObjectsOperad (ekNerveProj.{u} k)
        (pullback.snd q (ekNerveProj.{u} k))).obj (op ⦋0⦌) := s.2
    generalize s.1 = x at hs hval ⊢
    unfold modObjectsOperad at hs
    rw [Subfunctor.sSup_obj] at hs
    obtain ⟨_, ⟨T, hT, rfl⟩, hsT⟩ := hs
    exact hT _ x hsT ⦋0⦌ (𝟙 _) y c hy hval

noncomputable section

/-- The semi-inert arrows out of an object over `⟨0⟩` are null. -/
theorem mem_nullArrows_of_source_zero {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) {x : O _⦋0⦌}
    (hx : pO.app _ x = finStarVertex 0) {n : SimplexCategory}
    (y : (semiInertArrowCategory pO : SSet.{u}).obj (op n)) (a : n ⟶ ⦋0⦌)
    (hy : O.map a.op x = (semiInertArrowCategory.eval pO 0).app _ y) :
    y ∈ (nullArrows pO).obj (op n) := by
  intro f i
  let v := (semiInertArrowCategory pO : SSet.{u}).map f.op y
  let e := edgeOfArrowVertex ((semiInertArrowCategory pO).ι.app _ v)
  have h : O.δ 1 e = x := by
    refine (BimoduleSanity.edgeOfArrowVertex_δ_one' _).trans ?_
    change (semiInertArrowCategory.eval pO 0).app _ v = x
    rw [NatTrans.naturality_apply, ← hy, ← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (f ≫ a) (𝟙 _)]
    exact Functor.map_id_apply _ _ _
  have h' : (pO.app _ e).down.obj 0 = FinPointed.of 0 := by
    have := congrArg (fun z => (pO.app _ z).down.obj 0) h
    rw [δ_naturality_apply] at this
    exact this.trans (congrArg (fun z => z.down.obj 0) hx)
  cases i with
  | none => exact (pO.app _ e).down.hom.hom.map_point
  | some i => exact (Fin.cast h' i).elim0

theorem eq_of_mem_modObjectsOperad {C O : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}} {q : C ⟶ O}
    {n : SimplexCategoryᵒᵖ} {s : ((modObjects pO q : SSet.{u}) ⊗ (algSections pO q : SSet.{u})).obj n}
    (hs : s ∈ (modObjectsOperad pO q).obj n) {k : SimplexCategory} {a : k ⟶ n.unop}
    {y : (semiInertArrowCategory pO : SSet.{u}).obj (op k)} {c : C.obj (op k)}
    (hy : y ∈ (nullArrows pO).obj (op k)) (hc : s.1.1.1.2 k a y = some c) :
    c = (uncurry (yonedaEquiv.symm ((algSections.toFun q).app _ s.2.1))).app _
      ((semiInertArrowCategory.eval pO 1).app _ y, stdSimplex.objEquiv.symm a) := by
  rw [modObjectsOperad, Subfunctor.sSup_obj] at hs
  obtain ⟨_, ⟨T, hT, rfl⟩, hsT⟩ := hs
  exact hT _ s hsT k a y c hy hc

/-- A module is determined over an object above `⟨0⟩`. -/
theorem modObjectsOver_ext_of_source_zero {C O : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}}
    {q : C ⟶ O} {A : (algSections pO q : SSet.{u}) _⦋0⦌} {N N' : (modObjectsOver pO q A) _⦋0⦌}
    {x : O _⦋0⦌} (hx : pO.app _ x = finStarVertex 0)
    (h : ((pullback.fst ((modObjectsOperad pO q).ι ≫ snd _ _) (const A)).app _ N).1.1.1.1.1 = x)
    (h' : ((pullback.fst ((modObjectsOperad pO q).ι ≫ snd _ _) (const A)).app _ N').1.1.1.1.1 = x) :
    N = N' := by
  have hA (N : (modObjectsOver pO q A) _⦋0⦌) :
      ((pullback.fst ((modObjectsOperad pO q).ι ≫ snd _ _) (const A)).app _ N).1.2 = A :=
    (congrArg (fun f => f.app (op ⦋0⦌) N) (pullback.condition
      (f := (modObjectsOperad pO q).ι ≫ snd _ _) (g := const A))).trans
        (BimoduleSanity.const_app_zero' A
          ((pullback.snd ((modObjectsOperad pO q).ι ≫ snd _ _) (const A)).app _ N))
  have hN := hA N
  have hN' := hA N'
  refine BimoduleSanity.pullback_obj_ext ?_ (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  generalize (pullback.fst ((modObjectsOperad pO q).ι ≫ snd _ _) (const A)).app _ N = s at h hN ⊢
  generalize (pullback.fst ((modObjectsOperad pO q).ι ≫ snd _ _) (const A)).app _ N' = s' at h' hN' ⊢
  refine Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext (Prod.ext (h.trans h'.symm) ?_)))
    (hN.trans hN'.symm))
  have key (s s' : (modObjectsOperad pO q : SSet.{u}) _⦋0⦌) (h : s.1.1.1.1.1 = x)
      (h' : s'.1.1.1.1.1 = x) (hA : s.1.2 = s'.1.2) (k : SimplexCategory) (a : k ⟶ ⦋0⦌)
      (y : (semiInertArrowCategory pO : SSet.{u}).obj (op k)) (c : C.obj (op k))
      (hc : s.1.1.1.1.2 k a y = some c) : s'.1.1.1.1.2 k a y = some c := by
    have hy : O.map a.op x = (semiInertArrowCategory.eval pO 0).app _ y :=
      h ▸ (s.1.1.1.2.1 k a y).1 (by rw [hc]; rfl)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 ((s'.1.1.1.2.1 k a y).2 (h' ▸ hy))
    have hn := mem_nullArrows_of_source_zero pO hx y a hy
    rw [hc', eq_of_mem_modObjectsOperad s.2 hn hc, eq_of_mem_modObjectsOperad s'.2 hn hc', hA]
  funext k a y
  exact Option.ext fun c => ⟨key s s' h h' (hN.trans hN'.symm) k a y c,
    key s' s h' h (hN'.trans hN.symm) k a y c⟩

/-- Two modules over the same object above `⟨0⟩` agree. -/
theorem OperadModuleMonoidalStructure_ext_zero {C : SSet.{u}} (k : ℕ)
    (q : C ⟶ finPointedNerve.{u}) (hq : IsSymmetricMonoidalInfinityCategory q)
    (hc : IsCompatibleWithColimitsOfShape (𝟙 finPointedNerve.{u}) q deltaOpNerve.{u})
    (A : (ekAlgebraSections k q) _⦋0⦌)
    (N N' : (OperadModuleMonoidalStructure k q hq hc A).left _⦋0⦌)
    (h : (OperadModuleMonoidalStructure k q hq hc A).hom.app _ N =
      (OperadModuleMonoidalStructure k q hq hc A).hom.app _ N')
    (h₀ : (ekNerveProj k).app _ ((OperadModuleMonoidalStructure k q hq hc A).hom.app _ N) =
      finStarVertex 0) : N = N' :=
  modObjectsOver_ext_of_source_zero h₀ rfl h.symm

section Terminal

open BimoduleSanity

/-- The fibres of an isomorphism are points. -/
def isTerminalFiber {X S : SSet.{u}} (q : X ⟶ S) [IsIso q] (x : S _⦋0⦌) : IsTerminal (fiber q x) :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd q (const (X := Δ[0]) x))).symm

/-- The cocones on a diagram in a point form a point. -/
def isTerminalCoconeSpace {K X : SSet.{u}} (hX : IsTerminal X) (d : K ⟶ X) :
    IsTerminal (coconeSpace d) :=
  isTerminalPullbackOf _ _ (isTerminalIhomOf _ (isTerminalSHomOf _ hX)) hX
    (isTerminalTensorOf (isTerminalIhomOf _ (isTerminalSHomOf _ hX))
      (isTerminalIhomOf _ (isTerminalSHomOf _ hX)))

theorem eq_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) {n : ℕ} (a b : X _⦋n⦌) : a = b :=
  yonedaEquiv.symm.injective (hX.hom_ext _ _)

/-- In the terminal symmetric monoidal ∞-category every colimit exists and is kept. -/
theorem isCompatibleWithColimitsOfShape_id (K : SSet.{u}) :
    IsCompatibleWithColimitsOfShape (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u}) K := by
  refine ⟨fun X _ d => ?_, fun f n i c x y G _ d cc _ => ?_⟩
  · have h := isTerminalCoconeSpace (isTerminalFiber (𝟙 finPointedNerve.{u}) X) d
    exact ⟨yonedaEquiv (h.from Δ[0]), isHomInitial_of_isTerminal' h _⟩
  · have hy := isTerminalFiber (𝟙 finPointedNerve.{u}) y
    have h := isTerminalCoconeSpace hy (d ≫ G)
    exact ⟨yonedaEquiv (h.from Δ[0]), eq_of_isTerminal hy _ _,
      eq_of_isTerminal (isTerminalIhomOf _ (isTerminalSHomOf _ hy)) _ _,
      isHomInitial_of_isTerminal' h _⟩

theorem injective_app_of_isIso {X Y : SSet.{u}} (q : X ⟶ Y) [IsIso q] (n : SimplexCategoryᵒᵖ) :
    Function.Injective (q.app n) :=
  ((isIso_iff_bijective _).1 inferInstance).1

open Classical in
/-- The family over `x` with the one possible value wherever it is defined. -/
def onlySection {B C S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S) [IsIso q]
    {n : SimplexCategoryᵒᵖ} (x : B.obj n) : (fiberwiseSections π r q).obj n :=
  ⟨(x, fun _ a y => if B.map a.op x = π.app _ y then some ((inv q).app _ (r.app _ y)) else none),
    fun k a y => by by_cases h : B.map a.op x = π.app _ y <;> simp [h],
    fun k j b a y c h => by
      dsimp only at h ⊢
      by_cases hx : B.map a.op x = π.app _ y
      · rw [if_pos hx, Option.some.injEq] at h
        subst h
        have e : B.map (b ≫ a).op x = π.app _ (Y.map b.op y) := by
          rw [op_comp, Functor.map_comp_apply, hx, NatTrans.naturality_apply]
        rw [if_pos e, NatTrans.naturality_apply, NatTrans.naturality_apply]
      · rw [if_neg hx] at h; exact absurd h (by simp),
    fun k a y c h => by
      dsimp only at h
      by_cases hx : B.map a.op x = π.app _ y
      · rw [if_pos hx, Option.some.injEq] at h
        rw [← h, ← NatTrans.comp_app_apply, IsIso.inv_hom_id]
        rfl
      · rw [if_neg hx] at h; exact absurd h (by simp)⟩

theorem sections_eq_of_isIso {B C S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S) [IsIso q]
    (n : SimplexCategoryᵒᵖ) (m m' : (fiberwiseSections π r q).obj n) (h : m.1.1 = m'.1.1) :
    m = m' := by
  refine Subtype.ext (Prod.ext h ?_)
  funext k a y
  refine Option.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 ((m'.2.1 k a y).2 (by
      rw [← h]; exact (m.2.1 k a y).1 (Option.isSome_iff_exists.2 ⟨c, hc⟩)))
    rw [hc', injective_app_of_isIso q _ ((m.2.2.2 k a y c hc).trans (m'.2.2.2 k a y c' hc').symm)]
  · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 ((m.2.1 k a y).2 (by
      rw [h]; exact (m'.2.1 k a y).1 (Option.isSome_iff_exists.2 ⟨c, hc⟩)))
    rw [hc', injective_app_of_isIso q _ ((m'.2.2.2 k a y c hc).trans (m.2.2.2 k a y c' hc').symm)]

variable {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) 

theorem modObjects_eq_top [IsIso q] : modObjects pO q = ⊤ := by
  refine eq_top_iff.2 fun n m _ f a y c hy hc => ?_
  have hc' : q.app _ c = (semiInertArrowCategory.eval pO 1).app _ y :=
    ((modObjectsTilde pO q).map f.op m).2.2.2 _ _ _ _ hc
  have h2 := hy.2
  rw [← hc'] at h2
  exact ⟨h2.1, BimoduleSanity.isCocartesianEdge_iso_comp q pO c h2.2⟩

/-- An algebra is a section of `q`. -/
theorem algebra_comp {n : SimplexCategory} (s : (relativeFunctorSpace (𝟙 O) q).obj (op n)) :
    uncurry (yonedaEquiv.symm ((algSections.toFun q).app _ s)) ≫ q = fst O _ := by
  have h := pullback.condition (f := (ihom O).map q)
    (g := const (X := Δ[0]) (yonedaEquiv (curry (fst O Δ[0] ≫ 𝟙 O))))
  rw [BimoduleSanity.yonedaEquiv_symm_app, ← uncurry_natural_right, Category.assoc, h,
    ← Category.assoc, uncurry_natural_left, uncurry_const_base]
  exact (whiskerLeft_fst_assoc _ _ _).trans (Category.comp_id _)

theorem isIso_modProj [IsIso q] (A : (algSections pO q : SSet.{u}) _⦋0⦌) :
    IsIso ((pullback.fst _ _ ≫ (modObjectsOperad _ _).ι ≫ fst _ _ ≫ (modObjects _ _).ι ≫
      fiberwiseSections.proj _ _ q : modObjectsOver pO q A ⟶ O)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  constructor
  · intro z z' h
    have hw (z : (modObjectsOver pO q A).obj n) := congrArg (fun f => f.app n z)
      (pullback.condition (f := (modObjectsOperad pO q).ι ≫ snd _ _) (g := const A))
    have hsnd : (pullback.snd ((modObjectsOperad pO q).ι ≫ snd _ _) (const A)).app n z =
        (pullback.snd ((modObjectsOperad pO q).ι ≫ snd _ _) (const A)).app n z' :=
      stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    refine pullback_obj_ext ?_ hsnd
    have h2 := (hw z).trans (Eq.trans (congrArg (fun w => (const A : Δ[0] ⟶ _).app n w) hsnd)
      (hw z').symm)
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · exact sections_eq_of_isIso _ _ q n _ _ h
    · exact h2
  · intro x
    let t : (Δ[0] : SSet.{u}).obj n := yonedaEquiv (stdSimplex.isTerminalObj₀.from _)
    let s : (modObjectsOperad pO q : SSet.{u}).obj n :=
      ⟨(⟨onlySection _ _ q x, by rw [modObjects_eq_top]; trivial⟩, (const A).app n t), by
        have h : (⊤ : ((modObjects pO q : SSet.{u}) ⊗ (algSections pO q : SSet.{u})).Subcomplex) ≤
            modObjectsOperad pO q := le_sSup fun n s _ k a y c _ hc =>
          injective_app_of_isIso q _ ((s.1.1.2.2.2 k a y c hc).trans (congrArg (fun f => f.app _
            ((semiInertArrowCategory.eval pO 1).app _ y, stdSimplex.objEquiv.symm a))
              (algebra_comp q s.2.1)).symm)
        exact h _ trivial⟩
    refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm s) (stdSimplex.isTerminalObj₀.from _)
      (yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl))), ?_⟩
    rw [NatTrans.comp_app_apply, ← yonedaEquiv_comp, pullback.lift_fst,
      Equiv.apply_symm_apply]
    rfl

/-- For an isomorphism `q` there is an algebra. -/
theorem nonempty_algSections [IsIso q] : Nonempty ((algSections pO q : SSet.{u}) _⦋0⦌) :=
  ⟨⟨vertexOfHom' (inv q) (IsIso.inv_hom_id q), (mem_edgePreservingFunctors_iff _).2 fun e he => by
    rw [toHom_vertexOfHom']
    have h : q.app _ ((inv q).app _ e) = e := congrArg (fun φ => φ.app _ e) (IsIso.inv_hom_id q)
    exact ⟨by rw [NatTrans.comp_app_apply, h]; exact he.1,
      BimoduleSanity.isCocartesianEdge_iso_comp q pO _ (by rw [h]; exact he.2)⟩⟩⟩

/-- Over the terminal symmetric monoidal ∞-category there is an `E_k`-algebra, and the modules over
each one form `E_k^⊗`. -/
theorem OperadModuleMonoidalStructure_terminal (k : ℕ) :
    Nonempty ((ekAlgebraSections k (𝟙 finPointedNerve.{u})) _⦋0⦌) ∧
      ∀ A, IsIso (OperadModuleMonoidalStructure k (𝟙 finPointedNerve.{u})
        TerminalMonoidal.isSymmetricMonoidal (isCompatibleWithColimitsOfShape_id _) A).hom :=
  ⟨nonempty_algSections _ _, fun A => isIso_modProj _ _ A⟩

end Terminal

section Join

open Supplements FoundationalLemmas.MaxOrder

variable {M : Type} [SemilatticeSup M] [OrderBot M] {c m : M}

/-- For `c ≤ m` the algebra `c` has a module whose family, at a semi-inert arrow, has the member
`m` at the elements in the image of the arrow and the member `c` at the others. -/
theorem OperadModuleMonoidalStructure_join (k : ℕ) (h : c ≤ m) (x : (ekNerve.{0} k) _⦋0⦌) :
    ∃ N : (OperadModuleMonoidalStructure k (proj M) (isSymmetricMonoidal_proj M)
        (JoinModules.isCompatibleWithColimitsOfShape_proj M)
        (JoinModules.algebra (ekNerveProj k) c)).left _⦋0⦌,
      (OperadModuleMonoidalStructure k (proj M) (isSymmetricMonoidal_proj M)
        (JoinModules.isCompatibleWithColimitsOfShape_proj M) _).hom.app _ N = x ∧
      ∀ y, (semiInertArrowCategory.eval (ekNerveProj k) 0).app _ y = x →
        ∃ v, ((pullback.fst ((modObjectsOperad (ekNerveProj.{0} k)
            (pullback.snd (proj M) (ekNerveProj.{0} k))).ι ≫ snd _ _)
            (const (JoinModules.algebra (ekNerveProj.{0} k) c))).app _ N).1.1.1.1.2 ⦋0⦌
            (𝟙 _) y = some v ∧
          ((pullback.fst (proj M) (ekNerveProj k)).app _ v).down.obj 0 =
            ⟨((ekNerveProj k).app _ ((semiInertArrowCategory.eval _ 1).app _ y)).down.obj 0,
              fun z => JoinModules.mark (ekNerveProj k) c m y.1 z⟩ := by
  refine ⟨JoinModules.moduleAt _ h x, ?_, fun y hy => ⟨(JoinModules.values _ h).app _ y, ?_, ?_⟩⟩
  · exact congrArg (fun s => s.1.1.1.1.1) (JoinModules.moduleAt_fst (ekNerveProj k) h x)
  · rw [JoinModules.moduleAt_fst]
    exact JoinModules.pairAt_value _ h x y hy
  · rw [← NatTrans.comp_app_apply, JoinModules.values_fst]
    exact JoinModules.toTotal_vertex _ _ _ _

end Join

end

end SSet
