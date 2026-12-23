import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModuleOperad

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.ActionSanity

variable {C : SSet.{u}}

/-- A simplex of a `largestWith` subcomplex satisfies its predicate. -/
private lemma of_mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {x : X _⦋n⦌}
    (hx : x ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R x := by
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB x hxB

/-- A vertex satisfying the predicate lies in `largestWith _ 0`. -/
private lemma mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (hx : R x) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hx
  exact hle _ (Subcomplex.mem_ofSimplex_obj x)

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
private def vertexOfHom {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The functor named by `vertexOfHom F` is `F`. -/
private lemma toHom_vertexOfHom {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- An unfolding of `rightModuleObjects`: a section
lies in `RMod(C_m)` iff it carries inert edges of `RM^⊗` to inert edges. -/
theorem mem_rightModuleObjects_iff (r : C ⟶ rmNerve.{u})
    (v : (relativeFunctorSpace (𝟙 rmNerve.{u}) r) _⦋0⦌) :
    v ∈ (rightModuleObjects r).obj (op ⦋0⦌) ↔ ∀ e, IsInertOver rmProj e →
      IsInertOver (r ≫ rmProj) ((relativeFunctorSpace.toHom v).app _ e) :=
  ⟨fun hv => of_mem_largestWith hv, fun h => mem_largestWith_zero h⟩

/-- Degenerate case: `RM^⊗` is a right module over itself (`r = 𝟙`, the identity section).
Catches conditions no identity satisfies. Catalogue: ht-def-right-module-object. -/
theorem exists_rightModuleObjects_id :
    ∃ A : (rightModuleObjects (𝟙 rmNerve.{u}) : SSet.{u}) _⦋0⦌,
      relativeFunctorSpace.toHom A.1 = 𝟙 _ := by
  refine ⟨⟨vertexOfHom (𝟙 _) (Category.id_comp _), mem_largestWith_zero fun e he => ?_⟩,
    toHom_vertexOfHom _ (Category.id_comp _)⟩
  rw [toHom_vertexOfHom, Category.id_comp]
  exact he

/-- `const y` evaluated at a vertex is `y`. -/
private lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
private lemma toHom_comp' {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A vertex of `Fun(A, D)` is determined by the map it names. -/
private lemma homOfVertex_injective {A D : SSet.{u}} {F G : ((ihom A).obj D) _⦋0⦌}
    (h : homOfVertex F = homOfVertex G) : F = G := by
  have key : ∀ H : ((ihom A).obj D) _⦋0⦌,
      uncurry (yonedaEquiv.symm H) = fst A Δ[0] ≫ homOfVertex H := fun H => by
    rw [homOfVertex, ← Category.assoc]
    conv_lhs => rw [← Category.id_comp (uncurry _)]
    congr 1
    exact CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.id_comp, comp_lift, Category.comp_id, lift_fst])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply yonedaEquiv.symm.injective
  rw [← curry_uncurry (yonedaEquiv.symm F), ← curry_uncurry (yonedaEquiv.symm G), key, key, h]

/-- A vertex of `Fun_S(A, C)` is determined by the functor it names. -/
private lemma relFun_vertex_ext {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    {v w : (relativeFunctorSpace f q) _⦋0⦌}
    (h : relativeFunctorSpace.toHom v = relativeFunctorSpace.toHom w) : v = w := by
  apply yonedaEquiv.symm.injective
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  exact congrArg _ (homOfVertex_injective h)

/-- For `r = 𝟙 : RM^⊗ → RM^⊗`, every fibre `RMod_A` of the restriction `RMod(C_m) → Alg(C_a)` is
inhabited: `C_a^⊗ → Assoc^⊗` is an isomorphism, so its section space has one vertex, which the
identity right module restricts to. Catches a restriction landing off the algebra vertices, or a
fibre taken over the wrong map. Catalogue: ht-def-right-module-object. -/
theorem rightModuleObjectsOver_id_nonempty
    (A : (assocAlgebras (rmAlgebraProj (𝟙 rmNerve.{u})) : SSet.{u}) _⦋0⦌) :
    Nonempty ((rightModuleObjectsOver (𝟙 rmNerve.{u}) A) _⦋0⦌) := by
  obtain ⟨v, -⟩ := exists_rightModuleObjects_id.{u}
  have key : (rightModuleRestriction (𝟙 rmNerve.{u})).app _ v = A.1 := by
    refine relFun_vertex_ext ?_
    rw [← cancel_mono (rmAlgebraProj (𝟙 rmNerve.{u})), toHom_comp', toHom_comp']
  exact ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm v) (𝟙 Δ[0])
    (yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Category.id_comp, key,
        ← Category.id_comp (const _), yonedaEquiv_comp, const_app_zero])))⟩

/-- The object `(⟨2⟩, {1})` of `RM^⊗`: the colour sequence `(m, a)`, the source of the right action
`m ⊗ a → m`. Genuine: a module colour and an algebra colour, not the empty sequence.
Catalogue: ht-con-the-operad-rm-for-right-modules. -/
abbrev rmModAlg : RM := ⟨2, ![.m, .a]⟩

/-- The object `(⟨1⟩, ⟨1⟩°)` of `RM^⊗`: the module colour `m`.
Catalogue: ht-con-the-operad-rm-for-right-modules. -/
abbrev rmMod : RM := ⟨1, fun _ => .m⟩

/-- The right action `(m, a) → m` of `RM^⊗`: the active map `⟨2⟩ → ⟨1⟩` of `Assoc^⊗` ordering its
fibre `0 < 1` (module first, minimal in the fibre); its reversal `1 < 0` reads `a m`, an operation
of `LM`. Catches a reversal condition no active right action satisfies.
Catalogue: ht-con-the-operad-rm-for-right-modules. -/
def rmAct : RM.Hom rmModAlg rmMod where
  toAss := Ass.ofOrdering (m := 2) [0, 1] (by decide)
  reverse_mem :=
    ⟨⟨Ass.reverse.map (Ass.ofOrdering (m := 2) [0, 1] (by decide)), fun _ => ⟨1, rfl⟩⟩, rfl⟩

/-- The right action carries the module colour first in its fibre. -/
example : rmAct.toAss.fibre (0 : Fin 1) = [(0 : Fin 2), 1] := rfl

/-- In a terminal category every cone is a limit cone. -/
theorem nonempty_isLimit_of_isTerminal {D : Cat.{u, u}} (hD : IsTerminal D) {J : Type}
    [Category J] {F : J ⥤ D} (c : Cone F) : Nonempty (IsLimit c) := by
  let e := Cat.equivOfIso (hD.uniqueUpToIso isTerminalHoFunctorDeltaZero.{u})
  have hdisc : IsDiscrete (hoFunctor.{u}.obj Δ[0]) :=
    inferInstanceAs (IsDiscrete ((truncation.{u} 2).obj Δ[0]).HomotopyCategory)
  have hsub : ∀ a b : D, Subsingleton (a ⟶ b) := fun a b =>
    ⟨fun f g => e.functor.map_injective
      ((hdisc.subsingleton (e.functor.obj a) (e.functor.obj b)).elim _ _)⟩
  have hne : ∀ a b : D, Nonempty (a ⟶ b) := fun a b => ⟨e.functor.preimage (eqToHom (by
    exact Subsingleton.elim (α := ((truncation.{u} 2).obj Δ[0]).HomotopyCategory) _ _))⟩
  exact ⟨{ lift s := (hne s.pt c.pt).some
           fac s j := (hsub _ _).elim _ _
           uniq s m _ := (hsub _ _).elim _ _ }⟩

/-- Over a terminal simplicial set every cone of `hX` is a product cone. -/
theorem isProductCone_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) {ι : Type}
    {D : Discrete ι ⥤ hoFunctor.obj X} (c : Cone D) : IsProductCone c := fun K =>
  nonempty_isLimit_of_isTerminal
    (IsTerminal.isTerminalObj hoFunctor _ (IsTerminal.isTerminalObj (ihom K) X hX)) _

/-- Degenerate case: every `M : N(Δ)ᵒᵖ → Δ⁰` is a monoid object.
Catalogue: ht-def-left-action-object. -/
theorem isMonoidObject_of_terminal (M : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ Δ[0]) :
    IsMonoidObject M := fun _ => isProductCone_of_isTerminal stdSimplex.isTerminalObj₀ _

/-- Degenerate case: every `H : N(Δ)ᵒᵖ × Δ¹ → Δ⁰` is a left action object.
Catalogue: ht-def-left-action-object. -/
theorem isLeftActionObject_of_terminal (H : deltaOpArrowNerve.{u} ⟶ Δ[0]) :
    IsLeftActionObject H :=
  ⟨isMonoidObject_of_terminal _, fun _ => isProductCone_of_isTerminal stdSimplex.isTerminalObj₀ _⟩

/-- The two-object discrete category `{0, 1}`. -/
abbrev Two : Type u := Discrete (ULift.{u} Bool)

/-- Evaluation `C^{Δ⁰} → C` at the vertex of `Δ⁰`. -/
def ev0 (C : SSet.{u}) : (ihom Δ[0]).obj C ⟶ C :=
  lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev Δ[0]).app C

theorem curry_snd_ev0 (C : SSet.{u}) : curry (snd Δ[0] C) ≫ ev0 C = 𝟙 C := by
  have h1 : lift (stdSimplex.isTerminalObj₀.from C) (𝟙 C) ≫ uncurry (curry (snd Δ[0] C)) = 𝟙 C := by
    rw [uncurry_curry, lift_snd]
  rw [← h1, uncurry_eq, ← Category.assoc, lift_whiskerLeft, Category.id_comp, ev0,
    ← Category.assoc, comp_lift, Category.comp_id]
  congr 2

/-- The comparison `h(N({0, 1})) ⥤ {0, 1}`. -/
def twoDesc : hoFunctor.obj (nerve Two.{u}) ⥤ Two.{u} :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 _)

theorem twoDesc_obj (b : ULift.{u} Bool) :
    twoDesc.obj ((nerveToHomotopyCategory Two.{u}).obj ⟨b⟩) = ⟨b⟩ := rfl

/-- `C = N({0, 1})`, the nerve of the discrete category on two objects, has no monoid objects:
`M([0])` would be final in `hC`, and neither object is. Catches the empty product (`n = 0`) being
dropped from the monoid condition. Catalogue: ht-def-left-action-object. -/
theorem not_isMonoidObject_two (M : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ nerve Two.{u}) :
    ¬ IsMonoidObject M := by
  intro h
  obtain ⟨L⟩ := h 0 Δ[0]
  let G := (hoFunctor.map (curry (snd Δ[0] (nerve Two.{u})))).toFunctor
  let E := (hoFunctor.map (ev0 (nerve Two.{u}))).toFunctor
  have hGE : G ⋙ E = 𝟭 _ := by
    rw [← Cat.Hom.comp_toFunctor, ← CategoryTheory.Functor.map_comp, curry_snd_ev0,
      CategoryTheory.Functor.map_id]
    rfl
  have hobj : ∀ z, (G ⋙ E ⋙ twoDesc).obj z = twoDesc.obj z := fun z => by
    rw [← Functor.assoc, hGE]; rfl
  have key : ∀ b : ULift.{u} Bool, (G ⋙ E ⋙ twoDesc).obj
      ((nerveToHomotopyCategory Two.{u}).obj ⟨b⟩) =
        (G ⋙ E ⋙ twoDesc).obj ((hoShadow M).obj (op ⦋0⦌)) := fun b =>
    Discrete.ext (Discrete.eq_of_hom ((E ⋙ twoDesc).map (L.lift
      { pt := G.obj ((nerveToHomotopyCategory Two.{u}).obj ⟨b⟩)
        π := { app j := j.as.elim0, naturality j := j.as.elim0 } } :
          G.obj ((nerveToHomotopyCategory Two.{u}).obj ⟨b⟩) ⟶
            G.obj ((hoShadow M).obj (op ⦋0⦌)))))
  have hb := (key ⟨true⟩).trans (key ⟨false⟩).symm
  rw [hobj, hobj, twoDesc_obj, twoDesc_obj] at hb
  exact Bool.noConfusion (congrArg ULift.down (congrArg Discrete.as hb))

/-- `N({0, 1})` has no left action objects (its `M` would be a monoid object). Catches condition
(i) dropped. Catalogue: ht-def-left-action-object. -/
theorem not_isLeftActionObject_two (H : deltaOpArrowNerve.{u} ⟶ nerve Two.{u}) :
    ¬ IsLeftActionObject H := fun h => not_isMonoidObject_two _ h.1

/-- The vertex `([n], i)` of `N(Δᵒᵖ × [1])`. -/
abbrev vtx (n : ℕ) (i : Fin 2) : deltaOpArrowNerve.{u} _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj (op ⦋n⦌, i))

/-- The monoid condition at `n = 0` makes `M([0])` final in `hC`. -/
theorem isTerminal_of_isMonoidObject {M : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ C}
    (hM : IsMonoidObject M) : Nonempty (IsTerminal ((hoShadow M).obj (op ⦋0⦌))) := by
  obtain ⟨L⟩ := hM 0 Δ[0]
  let G := (hoFunctor.map (curry (snd Δ[0] C))).toFunctor
  let E := (hoFunctor.map (ev0 C)).toFunctor
  have hGE : G ⋙ E = 𝟭 _ := by
    rw [← Cat.Hom.comp_toFunctor, ← CategoryTheory.Functor.map_comp,
      curry_snd_ev0, CategoryTheory.Functor.map_id]
    rfl
  let P := (hoShadow M).obj (op ⦋0⦌)
  let lift (Y : hoFunctor.obj C) : G.obj Y ⟶ G.obj P := L.lift
    { pt := G.obj Y
      π := { app j := j.as.elim0, naturality j := j.as.elim0 } }
  have huniq : ∀ {Y} (f g : G.obj Y ⟶ G.obj P), f = g := fun f g =>
    L.hom_ext fun j => j.as.elim0
  refine ⟨IsTerminal.ofUniqueHom (fun Y => eqToHom (Functor.congr_obj hGE Y).symm ≫
    E.map (lift Y) ≫ eqToHom (Functor.congr_obj hGE P)) fun Y f => ?_⟩
  have hf := Functor.congr_hom hGE f
  rw [Functor.comp_map, huniq (G.map f) (lift Y)] at hf
  rw [hf]
  simp only [Functor.comp_obj, Functor.id_obj, Functor.id_map, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp]

/-- Test, converse half (C = N(Set)): every left action object of `N(Type u)` has `M([0])` a
singleton, the final object of `Set`, as for `[n] ↦ Mⁿ` of a monoid `M`. Catches the empty
product (`n = 0`) dropped from condition (i), or the ends of `Δ¹` swapped.
Catalogue: ht-def-left-action-object. -/
theorem test_leftAction_unit (H : deltaOpArrowNerve.{u + 1} ⟶ nerve (Type u))
    (hH : IsLeftActionObject H) : Nonempty (Unique (nerveEquiv (H.app _ (vtx 0 1)))) := by
  obtain ⟨hP⟩ := isTerminal_of_isMonoidObject hH.1
  let w : (nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ)) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj (op ⦋0⦌))
  have hv : (deltaOpArrowEnd.{u + 1} 1).app _ w = vtx 0 1 := ComposableArrows.ext₀ rfl
  rw [← hv]
  set X := nerveEquiv (H.app _ ((deltaOpArrowEnd.{u + 1} 1).app _ w))
  have hPX : (hoShadow (deltaOpArrowEnd 1 ≫ H)).obj (op ⦋0⦌) =
      (nerveToHomotopyCategory (Type u)).obj X := by
    rw [show (hoShadow (deltaOpArrowEnd 1 ≫ H)).obj (op ⦋0⦌) =
      Truncated.HomotopyCategory.mk (H.app _ ((deltaOpArrowEnd.{u + 1} 1).app _ w)) from rfl]
    exact congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve (Type u))))
      (Equiv.symm_apply_apply nerveEquiv _).symm
  have hT : IsTerminal ((nerveToHomotopyCategory (Type u)).obj X) := hP.ofIso (eqToIso hPX)
  let desc : hoFunctor.obj (nerve (Type u)) ⥤ Type u :=
    Truncated.HomotopyCategory.lift (V := (truncation 2).obj (nerve (Type u)))
      (fun x ↦ nerveEquiv x) (fun e ↦ nerve.homEquiv e)
      (fun x ↦ by simpa using! nerve.homEquiv_id x) (fun h ↦ nerve.homEquiv_comp h)
  have hdesc : ∀ {Y Z : Type u} (f : Y ⟶ Z),
      desc.map ((nerveToHomotopyCategory (Type u)).map f) = f := fun f => by
    exact (Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _).trans
      (nerve.homEquiv_edgeMk f)
  let x0 : X := desc.map (hT.from ((nerveToHomotopyCategory (Type u)).obj PUnit)) ⟨⟩
  refine ⟨⟨⟨x0⟩, fun a => ?_⟩⟩
  have h := congrArg desc.map (hT.hom_ext
    ((nerveToHomotopyCategory (Type u)).map (↾fun _ : PUnit => a))
    ((nerveToHomotopyCategory (Type u)).map (↾fun _ : PUnit => x0)))
  rw [hdesc, hdesc] at h
  exact congrArg (fun g => g ⟨⟩) h

/-- `Mon(N({0, 1}))` has no vertices. Catches `Mon(C)` taken to be all of `Fun(N(Δ)ᵒᵖ, C)`.
Catalogue: ht-not-forgetful-functor-from-left-action-objects-to-monoid-objects. -/
theorem isEmpty_monoidObjects_two : IsEmpty ((monoidObjects (nerve Two.{u}) : SSet.{u}) _⦋0⦌) :=
  ⟨fun v => not_isMonoidObject_two _ (v.2 (𝟙 _))⟩

/-- A terminal simplicial set has at most one vertex. -/
theorem subsingleton_vertex_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) :
    Subsingleton (T _⦋0⦌) :=
  ⟨fun _ _ => yonedaEquiv.symm.injective (hT.hom_ext _ _)⟩

/-- Degenerate case `C = Δ⁰`: `LMon(Δ⁰) → Mon(Δ⁰)` is surjective on vertices, so every fibre
`LMon_M(Δ⁰)` is inhabited. Catches a forgetful map into the wrong end or an empty `LMon`.
Catalogue: ht-not-forgetful-functor-from-left-action-objects-to-monoid-objects. -/
theorem leftActionForget_surjective_terminal (M : (monoidObjects Δ[0] : SSet.{u}) _⦋0⦌) :
    ∃ v : (leftActionObjects Δ[0] : SSet.{u}) _⦋0⦌, (leftActionForget Δ[0]).app _ v = M := by
  have hT := IsTerminal.isTerminalObj (ihom deltaOpArrowNerve.{u}) _ stdSimplex.isTerminalObj₀
  have hT' := IsTerminal.isTerminalObj (ihom (nerve (AsSmall.{u} SimplexCategoryᵒᵖ))) _
    stdSimplex.isTerminalObj₀
  let w : ((ihom deltaOpArrowNerve.{u}).obj Δ[0]) _⦋0⦌ := yonedaEquiv (hT.from _)
  exact ⟨⟨w, fun _ => isLeftActionObject_of_terminal _⟩,
    Subtype.ext ((subsingleton_vertex_of_isTerminal hT').elim _ _)⟩

/-- The right action `(m, a) → m` (fibre `[0, 1]`, module input first) is a map of `RM^⊗`.
Catalogue: ht-con-the-operad-rm-for-right-modules. -/
theorem rm_hom_module_first : Nonempty (RM.Hom (RM.mk 2 ![.m, .a]) (RM.mk 1 ![.m])) := by
  refine ⟨⟨Ass.ofOrdering (m := 2) [0, 1] (by decide), ⟨⟨Ass.reverse.map
    (Ass.ofOrdering (m := 2) [0, 1] (by decide)), fun j => ⟨1, by fin_cases j; decide⟩⟩, rfl⟩⟩⟩

/-- The left-module ordering `(a, m) → m` with fibre `[0, 1]` (module input last) is not a map of
`RM^⊗`. Catches the reversal dropped (`RM^⊗` taken to be `LM^⊗`).
Catalogue: ht-con-the-operad-rm-for-right-modules. -/
theorem rm_hom_module_last_false (f : RM.Hom (RM.mk 2 ![.a, .m]) (RM.mk 1 ![.m])) :
    f.toAss.fibre 0 ≠ [0, 1] := by
  intro hf
  obtain ⟨⟨t, hc⟩, hg⟩ := f.reverse_mem
  have h0 := hc 0
  simp only at hg
  subst hg
  change ∃ k, List.map ![LM.Color.a, LM.Color.m] (f.toAss.fibre 0).reverse =
    List.replicate k .a ++ [.m] at h0
  rw [hf] at h0
  obtain ⟨k, hk⟩ := h0
  have := congrArg List.getLast? hk
  simp at this

/-- The underlying category `RM` is discrete on `{a, m}`: no map `a → m`.
Catalogue: ht-con-the-operad-rm-for-right-modules. -/
theorem rm_no_hom_a_to_m : IsEmpty (RM.Hom (RM.mk 1 ![.a]) (RM.mk 1 ![.m])) := by
  constructor
  intro f
  obtain ⟨⟨t, hc⟩, -⟩ := f.reverse_mem
  obtain ⟨k, hk⟩ := hc 0
  have e1 : (RM.mk 1 ![.m]).toLM.col 0 = .m := rfl
  have e2 : (RM.mk 1 ![.a]).toLM.col = fun _ => .a := by
    funext i; fin_cases i; rfl
  have hm : LM.Color.m ∈ List.map (RM.mk 1 ![.a]).toLM.col (t.fibre 0) := by
    rw [hk, e1]; simp
  rw [e2] at hm
  simp at hm

/-- `LCut(δ¹) : (a, m) → (m)` is active with fibre `[0, 1]` (algebra then module), and
`LCut(δ⁰) : (a, m) → (m)` is inert with fibre `[1]`: for `α = δ⁰ : [0] → [1]`, `α⁻¹{0} = ∅`.
Catalogue: ht-con-the-functor-lcut-op-lm. -/
theorem lcut_map_delta :
    (show List (Fin 2) from
        (lcut.map (SimplexCategory.δ (1 : Fin 2)).op).toAss.fibre (0 : Fin 1)) = [0, 1] ∧
      (show List (Fin 2) from
        (lcut.map (SimplexCategory.δ (0 : Fin 2)).op).toAss.fibre (0 : Fin 1)) = [1] := by
  constructor <;> decide

open SimplexCategory in
/-- On `k + 1 ≤ n + 1`, the cut thresholds of `α⁺` and `α` agree. -/
private lemma cutThreshold_coneHom' {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (k : Fin (n + 1)) :
    cutThreshold (LCut.coneHom α) (k.val + 1) = cutThreshold α (k.val + 1) := by
  unfold cutThreshold
  refine Eq.trans (congrArg Finset.card (Finset.ext fun x => ?_ : _ = Finset.map Fin.castSuccEmb
    (Finset.univ.filter fun x : Fin (m + 1) => (α x).val < k.val + 1))) (Finset.card_map _)
  induction x using Fin.lastCases with
  | last =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castSuccEmb]
    change (LCut.coneFun α (Fin.last _)).val < _ ↔ _
    simp only [LCut.coneFun, Fin.lastCases_last, Fin.val_last]
    constructor
    · intro h; omega
    · rintro ⟨y, -, hy⟩; exact absurd hy (Fin.castSucc_ne_last y)
  | cast j =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castSuccEmb_apply,
      Fin.castSucc_inj, exists_eq_right]
    change (LCut.coneFun α j.castSucc).val < _ ↔ _
    simp only [LCut.coneFun, Fin.lastCases_castSucc, Fin.val_castSucc]

open SimplexCategory in
/-- `i < #{x | α x ≤ k}` iff `α i ≤ k` (`α` monotone). -/
private lemma lt_cutThreshold_iff {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (k : Fin (n + 1))
    (i : Fin (m + 1)) : i.val < cutThreshold α (k.val + 1) ↔ α i ≤ k := by
  unfold cutThreshold
  constructor
  · intro h
    by_contra hik
    have hsub : (Finset.univ.filter fun x : Fin (m + 1) => (α x).val < k.val + 1) ⊆
        Finset.Iio i := fun x hx => by
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_Iio]
      by_contra hxi
      have h1 := α.monotone (not_lt.1 hxi)
      rw [Fin.le_def] at h1
      rw [Fin.le_def] at hik
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic i ⊆
        (Finset.univ.filter fun x : Fin (m + 1) => (α x).val < k.val + 1) := fun x hx => by
      rw [Finset.mem_Iic] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := (α.monotone hx).trans h
      rw [Fin.le_def] at h1
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

open SimplexCategory in
/-- The defining formula, linking `LCut₀` to `lcut`: under `⟨n + 1⟩ ≃ LCut₀([n])`,
`LCut(α)` is the preimage map `S ↦ α⁻¹ S` (with `∗ = ∅`). Catches an off-by-one identification,
`∗` sent to `[n]`, or `LCut(α)` not `Cut(α⁺)`.
Catalogue: ht-con-the-functor-lcut-op-lm. -/
theorem lcut_map_preimage {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (o : Option (Fin (n + 1))) :
    ((lcut₀Equiv m ((lcut.map α.op).toAss.toFinPointed.hom.toFun o) : LCut₀ m) :
        Set (Fin (m + 1))) = α.toOrderHom ⁻¹' (lcut₀Equiv n o : Set (Fin (n + 1))) := by
  cases o with
  | none => rfl
  | some k =>
    ext i
    change i ∈ ((cutMap (LCut.coneHom α.toOrderHom) k).elim ⊥ LowerSet.Iic : LowerSet _) ↔
      α.toOrderHom i ∈ LowerSet.Iic k
    have hle : cutThreshold α.toOrderHom (k.val + 1) ≤ m + 1 :=
      (Finset.card_filter_le _ _).trans (Finset.card_univ.trans (Fintype.card_fin _)).le
    rw [LowerSet.mem_Iic_iff, ← lt_cutThreshold_iff, ← cutThreshold_coneHom']
    rw [← cutThreshold_coneHom'] at hle
    unfold cutMap
    split_ifs with h
    · simp only [Option.elim, LowerSet.mem_Iic_iff, Fin.le_def]
      omega
    · simp only [SimplexCategory.len_mk] at h
      simp only [Option.elim, LowerSet.notMem_bot, false_iff, not_lt]
      omega

/-- `γ_[n] = θ` sends the module point `n + 1` to `∗` and fixes the others.
Catalogue: ht-con-the-comparison-map-lcut-cut-and-its-approximation-property. -/
theorem lcutGamma_app_apply (n : ℕ) :
    (lcutGamma.app (op ⦋n⦌)).toAss.toFinPointed.hom.toFun (some (Fin.last n)) = none ∧
      ∀ k : Fin n, (lcutGamma.app (op ⦋n⦌)).toAss.toFinPointed.hom.toFun (some k.castSucc) =
        some k := by
  exact ⟨dif_neg (lt_irrefl n), fun k => dif_pos k.isLt⟩

/-- The nerve form of `γ` carries the edge `([n], 0) → ([n], 1)` of `N(Δᵒᵖ × [1])` to `γ_[n]`, so
its ends are `LCut([n])` and `Cut([n])`.
Catalogue: ht-con-the-comparison-map-lcut-cut-and-its-approximation-property. -/
theorem lcutGammaNerve_edge (n : ℕ) :
    lcutGammaNerve.{u}.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map
      (Prod.mkHom (𝟙 (op ⦋n⦌)) (homOfLE (by decide : (0 : Fin 2) ≤ 1))))) =
      lmEdge (lcutGamma.app (op ⦋n⦌)) := by
  refine ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl ?_)
  change lcutGammaFunctor.map (Prod.mkHom (𝟙 (op ⦋n⦌)) (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
    𝟙 _ ≫ lcutGamma.app (op ⦋n⦌) ≫ 𝟙 _
  simp [lcutGammaFunctor]
  exact Category.id_comp _

/-- `B_X^M` has the points of `X` as vertices and an edge `x → y` exactly when some `m • x = y`.
Catalogue: ht-con-the-simplicial-set-b-x-m-classifying-a-left-m-set. -/
theorem actionClassifyingSpace_vertices_edges (M X : Type u) [Monoid M] [MulAction M X] :
    ∃ e : (actionClassifyingSpace M X) _⦋0⦌ ≃ X, ∀ a b : X,
      Nonempty ((actionClassifyingSpace M X).Edge (e.symm a) (e.symm b)) ↔
        ∃ m : M, m • a = b := by
  refine ⟨nerveEquiv.trans (ActionCategory.objEquiv M X).symm, fun a b => ?_⟩
  exact (nerve.homEquiv (C := ActionCategory M X)).nonempty_congr.trans
    ⟨fun ⟨⟨m, hm⟩⟩ => ⟨m, hm⟩, fun ⟨m, hm⟩ => ⟨⟨m, hm⟩⟩⟩

/-- For `X` empty, `B_X^M` has no vertices (unlike `BM`).
Catalogue: ht-con-the-simplicial-set-b-x-m-classifying-a-left-m-set. -/
theorem actionClassifyingSpace_empty (M X : Type u) [Monoid M] [MulAction M X] [IsEmpty X] :
    IsEmpty ((actionClassifyingSpace M X) _⦋0⦌) :=
  ⟨fun x => IsEmpty.false ((ActionCategory.objEquiv M X).symm (nerveEquiv x))⟩

/-- `B_X^M → BM` carries the edge `m : x → m • x` to the edge `m` of `BM`.
Catalogue: ht-con-the-simplicial-set-b-x-m-classifying-a-left-m-set. -/
theorem actionClassifyingProj_edge (M X : Type u) [Monoid M] [MulAction M X] (x : X) (m : M) :
    (actionClassifyingProj M X).app (op ⦋1⦌) (ComposableArrows.mk₁
      (show ActionCategory.objEquiv M X x ⟶ ActionCategory.objEquiv M X (m • x) from ⟨m, rfl⟩)) =
      ComposableArrows.mk₁ (show SingleObj.star M ⟶ SingleObj.star M from m) :=
  ComposableArrows.ext₁ rfl rfl (by simp [actionClassifyingProj]; rfl)

/-- The printed criterion of Remark 4.2.2.1 at `n = 1`, injective half: an edge of `B_X M` is fixed
by its image in `BM` and its LAST vertex (`{1} ↪ [1]`). The covariant nerve fails it: at
`M = X = ZMod 2` acting by multiplication, the edges `0 : 0 → 0` and `0 : 1 → 0` of
`nerve (ActionCategory M X)` have one label and one last vertex.
Catalogue: ht-con-the-simplicial-set-b-x-m-classifying-a-left-m-set. -/
theorem leftActionClassifyingSpace_edge_ext (M X : Type u) [Monoid M] [MulAction M X]
    (e e' : (leftActionClassifyingSpace M X) _⦋1⦌)
    (hp : (leftActionClassifyingProj M X).app _ e = (leftActionClassifyingProj M X).app _ e')
    (hv : (leftActionClassifyingSpace M X).δ 0 e = (leftActionClassifyingSpace M X).δ 0 e') :
    e = e' := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨a', b', f', rfl⟩ := ComposableArrows.mk₁_surjective e'
  have hb : b = b' := congrArg (fun F : ComposableArrows _ 0 => F.obj 0) hv
  subst hb
  have hm : ((ActionCategory.π M X).map f.unop : M) = (ActionCategory.π M X).map f'.unop :=
    MulOpposite.op_injective (congrArg (fun F : ComposableArrows (SingleObj Mᵐᵒᵖ) 1 =>
      (F.hom : Mᵐᵒᵖ)) hp)
  have ha : a = a' := by
    have h1 := f.unop.2
    have h2 := f'.unop.2
    apply Opposite.unop_injective
    refine Sigma.ext (Subsingleton.elim _ _) (heq_of_eq ?_)
    refine h1.symm.trans (Eq.trans ?_ h2)
    change HSMul.hSMul (α := M) (β := X) (γ := X) f.unop.1 b.unop.2 =
      HSMul.hSMul (α := M) (β := X) (γ := X) f'.unop.1 b.unop.2
    exact congrArg (fun m : M => m • ActionCategory.back b.unop) hm
  subst ha
  have hf : f = f' := Quiver.Hom.unop_inj (Subtype.ext hm)
  rw [hf]

/-- The printed criterion of Remark 4.2.2.1 at `n = 1`, onto half: over every edge `m` of `BM` and
every vertex `x` there is an edge of `B_X M` with label `m` and LAST vertex `x` (it starts at
`m • x`). The covariant nerve fails it at `M = X = ZMod 2`: no edge labelled `0` ends at `1`.
Catalogue: ht-con-the-simplicial-set-b-x-m-classifying-a-left-m-set. -/
theorem leftActionClassifyingSpace_edge_exists (M X : Type u) [Monoid M] [MulAction M X] :
    ∀ b v, ∃ e : (leftActionClassifyingSpace M X) _⦋1⦌,
      (leftActionClassifyingProj M X).app (op ⦋1⦌) e = b ∧
        (leftActionClassifyingSpace M X).δ 0 e = v := by
  intro b v
  obtain ⟨s, t, g, rfl⟩ := ComposableArrows.mk₁_surjective b
  refine ⟨ComposableArrows.mk₁ (show op (ActionCategory.objEquiv M X
      ((MulOpposite.unop (g : Mᵐᵒᵖ)) • ActionCategory.back (v.obj 0).unop)) ⟶ v.obj 0 from
    (show (v.obj 0).unop ⟶ ActionCategory.objEquiv M X
      ((MulOpposite.unop (g : Mᵐᵒᵖ)) • ActionCategory.back (v.obj 0).unop) from
        ⟨MulOpposite.unop g, rfl⟩).op),
    ComposableArrows.ext₁ rfl rfl (by simp [leftActionClassifyingProj]; rfl),
    ComposableArrows.ext₀ rfl⟩

/-- The auxiliary covariant nerve `actionClassifyingSpace` fails the last-vertex bijection of
Remark 4.2.2.1 at `n = 1`: at `M = X = ZMod 2` acting by multiplication, the edges `0 : 0 → 0` and
`0 : 1 → 0` are distinct, with one image under `actionClassifyingProj` and one last vertex.
Catalogue: ht-con-the-simplicial-set-b-x-m-classifying-a-left-m-set. -/
theorem old_lastVertex_not_injective :
    ∃ e e' : (actionClassifyingSpace (ZMod 2) (ZMod 2)) _⦋1⦌, e ≠ e' ∧
      (actionClassifyingProj (ZMod 2) (ZMod 2)).app (op ⦋1⦌) e =
        (actionClassifyingProj (ZMod 2) (ZMod 2)).app (op ⦋1⦌) e' ∧
      (actionClassifyingSpace (ZMod 2) (ZMod 2)).δ 0 e =
        (actionClassifyingSpace (ZMod 2) (ZMod 2)).δ 0 e' := by
  refine ⟨ComposableArrows.mk₁ (⟨(0 : ZMod 2), zero_mul (0 : ZMod 2)⟩ :
      ActionCategory.objEquiv (ZMod 2) (ZMod 2) 0 ⟶ ActionCategory.objEquiv (ZMod 2) (ZMod 2) 0),
    ComposableArrows.mk₁ (⟨(0 : ZMod 2), zero_mul (1 : ZMod 2)⟩ :
      ActionCategory.objEquiv (ZMod 2) (ZMod 2) 1 ⟶ ActionCategory.objEquiv (ZMod 2) (ZMod 2) 0),
    ?_, ComposableArrows.ext₁ rfl rfl ?_, ComposableArrows.ext₀ rfl⟩
  · intro h
    have h0 := congrArg (fun F : ComposableArrows (ActionCategory (ZMod 2) (ZMod 2)) 1 =>
      ActionCategory.back (F.obj 0)) h
    exact absurd h0 (by decide)
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl

/-- The printed criterion of Remark 4.2.2.1 holds for `B_X M` at every `n`: the inclusion
`{n} ↪ [n]` and `leftActionClassifyingProj` give a bijection from the `n`-simplices of `B_X M`
to the `n`-simplices of `BM` times the vertices of `B_X M`.
Catalogue: ht-con-the-simplicial-set-b-x-m-classifying-a-left-m-set. -/
theorem leftActionClassifyingSpace_lastVertex_bijective (M X : Type u) [Monoid M]
    [MulAction M X] (n : ℕ) :
    Function.Bijective fun e : (leftActionClassifyingSpace M X) _⦋n⦌ =>
      ((leftActionClassifyingProj M X).app (op ⦋n⦌) e,
        (leftActionClassifyingSpace M X).map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op e) := by
  constructor
  · intro e e' h
    obtain ⟨hp, hv⟩ := Prod.mk.inj h
    have hback : ∀ (F : ComposableArrows (ActionCategory M X)ᵒᵖ n) (i : ℕ) (hi : i < n),
        ActionCategory.back (F.obj ⟨i, by omega⟩).unop =
          ((F.map' i (i + 1)).unop.1 : M) • ActionCategory.back (F.obj ⟨i + 1, by omega⟩).unop :=
      fun F i hi => (F.map' i (i + 1)).unop.2.symm
    have hobj' : ∀ k : ℕ, ∀ i : Fin (n + 1), i.val + k = n → e.obj i = e'.obj i := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have hi' : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        subst hi'
        exact congrArg (fun F : ComposableArrows (ActionCategory M X)ᵒᵖ 0 => F.obj 0) hv
      | succ k ih =>
        intro i hi
        have hlt : i.val < n := by omega
        have hb := ih ⟨i.val + 1, by omega⟩ (by rw [Fin.val_mk]; omega)
        have hl : ((e.map' i.val (i.val + 1)).unop.1 : M) = (e'.map' i.val (i.val + 1)).unop.1 :=
          MulOpposite.op_injective (congrArg (fun F : ComposableArrows (SingleObj Mᵐᵒᵖ) n =>
            (F.map' i.val (i.val + 1) : Mᵐᵒᵖ)) hp)
        apply Opposite.unop_injective
        refine Sigma.ext (Subsingleton.elim _ _) (heq_of_eq ?_)
        refine (hback e i.val hlt).trans (Eq.trans ?_ (hback e' i.val hlt).symm)
        rw [hl, hb]
    have hobj : ∀ i : Fin (n + 1), e.obj i = e'.obj i :=
      fun i => hobj' (n - i.val) i (by omega)
    have hom_heq : ∀ {a b a' b' : (ActionCategory M X)ᵒᵖ} (_ : a = a') (_ : b = b') (f : a ⟶ b)
        (g : a' ⟶ b'), (f.unop.1 : M) = g.unop.1 → f ≍ g := by
      intro a b a' b' ha hb f g hfg
      subst ha hb
      exact heq_of_eq (Quiver.Hom.unop_inj (CategoryOfElements.ext _ _ _ hfg))
    refine Functor.hext hobj fun i j f => hom_heq (hobj i) (hobj j) _ _ ?_
    exact MulOpposite.op_injective (congrArg (fun F : ComposableArrows (SingleObj Mᵐᵒᵖ) n =>
      (F.map f : Mᵐᵒᵖ)) hp)
  · rintro ⟨b, v⟩
    let x : X := ActionCategory.back (v.obj 0).unop
    let w : Fin (n + 1) → M := fun i => MulOpposite.unop (b.map (homOfLE (Fin.le_last i)) : Mᵐᵒᵖ)
    have hw : ∀ {i j : Fin (n + 1)} (f : i ⟶ j),
        w i = MulOpposite.unop (b.map f : Mᵐᵒᵖ) * w j := fun {i j} f =>
      congrArg MulOpposite.unop (b.map_comp f (homOfLE (Fin.le_last j)))
    let E : Fin (n + 1) ⥤ (ActionCategory M X)ᵒᵖ :=
      { obj := fun i => op (ActionCategory.objEquiv M X (w i • x))
        map := fun {i j} f => Quiver.Hom.op (⟨MulOpposite.unop (b.map f : Mᵐᵒᵖ), by
            change MulOpposite.unop (b.map f : Mᵐᵒᵖ) • (w j • x) = w i • x
            rw [hw f, mul_smul]⟩ :
              ActionCategory.objEquiv M X (w j • x) ⟶ ActionCategory.objEquiv M X (w i • x))
        map_id := fun i => Quiver.Hom.unop_inj (CategoryOfElements.ext _ _ _
          (congrArg MulOpposite.unop (b.map_id i)))
        map_comp := fun f g => Quiver.Hom.unop_inj (CategoryOfElements.ext _ _ _
          (congrArg MulOpposite.unop (b.map_comp f g))) }
    refine ⟨E, Prod.ext ?_ ?_⟩
    · exact Functor.hext (fun _ => Subsingleton.elim _ _) (fun _ _ _ => HEq.rfl)
    · refine ComposableArrows.ext₀ ?_
      change op (ActionCategory.objEquiv M X (w (Fin.last n) • x)) = v.obj 0
      have h1 : w (Fin.last n) = 1 := congrArg MulOpposite.unop (b.map_id (Fin.last n))
      rw [h1, one_smul]
      rfl

/-! ### Objects of `RM^⊗`, reversal, the fibre condition and the projection to `N(Fin∗)` -/

/-- The subset `S ⊆ ⟨n⟩°` of an object `(⟨n⟩, S)` of `RM^⊗` is arbitrary: `(⟨2⟩, ⟨2⟩°)`, the
colour sequence `(m, m)`, is an object. -/
theorem rm_exists_two_modules : ∃ x : RM, x.n = 2 ∧ ∀ i, x.col i = .m :=
  ⟨⟨2, fun _ => .m⟩, rfl, fun _ => rfl⟩

/-- There are `2 ^ n` objects of `RM^⊗` over `⟨n⟩`, one for each subset of `⟨n⟩°`. -/
theorem rm_card_over (n : ℕ) : Nat.card {x : RM // x.n = n} = 2 ^ n := by
  have e : {x : RM // x.n = n} ≃ (Fin n → Bool) :=
    { toFun := fun x i => decide (x.1.col (Fin.cast x.2.symm i) = .m)
      invFun := fun c => ⟨⟨n, fun i => if c i then .m else .a⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨k, c⟩, rfl⟩
        refine Subtype.ext (congrArg (RM.mk k) (funext fun i => ?_))
        change (if decide (c i = .m) then LM.Color.m else .a) = c i
        cases c i <;> rfl
      right_inv := fun c => funext fun i => by
        change decide ((if c i then LM.Color.m else .a) = .m) = c i
        cases c i <;> rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_bool, Fintype.card_fin]

/-- Reversing the linear orders of the fibres turns a map of `RM^⊗` into a map of `LM^⊗` between
the same coloured sets. -/
def rmToLM : RM ⥤ LM where
  obj x := x.toLM
  map {x y} f := ⟨Ass.reverse.map f.toAss, fun j => by
    obtain ⟨g, hg⟩ := f.reverse_mem
    exact hg ▸ g.coloring j⟩
  map_id _ := LM.Hom.ext (Ass.reverse.map_id _)
  map_comp _ _ := LM.Hom.ext (Ass.reverse.map_comp _ _)

/-- `RM^⊗` is `LM^⊗` with the fibre orders reversed: reversal is an equivalence of categories,
bijective on objects. -/
theorem rmToLM_isEquivalence : rmToLM.IsEquivalence ∧ Function.Bijective rmToLM.obj := by
  have hrev : ∀ {m n : ℕ} (f : Ass.Hom m n), Ass.Hom.reverse (Ass.Hom.reverse f) = f :=
    fun f => Ass.Hom.ext rfl (funext fun j => List.reverse_reverse _)
  have hfaithful : rmToLM.Faithful := ⟨fun {x y} f g h => RM.Hom.ext (by
    have h' := congrArg (fun t : x.toLM ⟶ y.toLM => Ass.Hom.reverse t.toAss) h
    exact (hrev _).symm.trans (h'.trans (hrev _)))⟩
  have hfull : rmToLM.Full := ⟨fun {x y} g =>
    ⟨⟨Ass.Hom.reverse g.toAss, g, (hrev _).symm⟩, LM.Hom.ext (hrev _)⟩⟩
  have hess : rmToLM.EssSurj := ⟨fun y => ⟨⟨y.n, y.col⟩, ⟨Iso.refl _⟩⟩⟩
  exact ⟨{ }, fun x y h => by cases x; cases y; cases h; rfl, fun y => ⟨⟨y.n, y.col⟩, rfl⟩⟩

/-- The fibre condition of `RM^⊗` in colours: a map `⟨n⟩ → ⟨n'⟩` of `Assoc^⊗` is a map
`(⟨n⟩, S) → (⟨n'⟩, S')` of `RM^⊗` exactly when every fibre over a place of `S'`, read in its linear
order, is coloured `m, a, …, a` and every other fibre is coloured `a, …, a`. -/
theorem rm_hom_iff_colours {x y : RM} (f : Ass.Hom x.n y.n) :
    (∃ g : RM.Hom x y, g.toAss = f) ↔
      ∀ j, ∃ k, (f.fibre j).map x.col =
        (if y.col j = .m then [LM.Color.m] else []) ++ List.replicate k .a := by
  constructor
  · rintro ⟨g, rfl⟩ j
    obtain ⟨t, ht⟩ := g.reverse_mem
    obtain ⟨k, hk⟩ := t.coloring j
    rw [ht] at hk
    change List.map x.col (g.toAss.fibre j).reverse = _ at hk
    refine ⟨k, ?_⟩
    have := congrArg List.reverse hk
    rw [List.map_reverse, List.reverse_reverse, List.reverse_append, List.reverse_replicate] at this
    rw [this]
    change _ = (if y.col j = .m then _ else _) ++ _
    split_ifs <;> rfl
  · intro h
    refine ⟨⟨f, ⟨Ass.Hom.reverse f, fun j => ?_⟩, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := h j
    refine ⟨k, ?_⟩
    change List.map x.col (f.fibre j).reverse = _ ++ if y.col j = .m then _ else _
    rw [List.map_reverse, hk, List.reverse_append, List.reverse_replicate]
    split_ifs <;> rfl

/-- The two conditions of Variant 4.2.1.36: a map `α : ⟨n⟩ → ⟨n'⟩` of `Assoc^⊗` is a map
`(⟨n⟩, S) → (⟨n'⟩, S')` of `RM^⊗` exactly when (i) `α` carries `S ∪ {∗}` into `S' ∪ {∗}` and
(ii) for `s' ∈ S'` the fibre `α⁻¹{s'}` contains exactly one element of `S`, and that element is
the least of the fibre. -/
theorem rm_hom_iff {x y : RM} (f : Ass.Hom x.n y.n) :
    (∃ g : RM.Hom x y, g.toAss = f) ↔
      (∀ i j, x.col i = .m → i ∈ f.fibre j → y.col j = .m) ∧
        ∀ j, y.col j = .m → ∃ i l, f.fibre j = i :: l ∧ x.col i = .m ∧ ∀ i' ∈ l, x.col i' = .a := by
  rw [rm_hom_iff_colours]
  constructor
  · intro h
    refine ⟨fun i j hi hij => ?_, fun j hj => ?_⟩
    · obtain ⟨k, hk⟩ := h j
      by_contra hj
      rw [if_neg hj, List.nil_append] at hk
      have hmem : x.col i ∈ List.replicate k LM.Color.a := hk ▸ List.mem_map_of_mem hij
      rw [hi] at hmem
      exact absurd (List.eq_of_mem_replicate hmem) (by simp only [reduceCtorEq, not_false_eq_true])
    · obtain ⟨k, hk⟩ := h j
      rw [if_pos hj, List.singleton_append] at hk
      cases hf : f.fibre j with
      | nil => rw [hf] at hk; exact absurd hk (by simp only [List.map_nil, reduceCtorEq,
          not_false_eq_true])
      | cons i l =>
        rw [hf, List.map_cons, List.cons.injEq] at hk
        exact ⟨i, l, rfl, hk.1, fun i' hi' =>
          List.eq_of_mem_replicate (hk.2 ▸ List.mem_map_of_mem hi')⟩
  · rintro ⟨h1, h2⟩ j
    have hrep : ∀ l : List (Fin x.n), (∀ i ∈ l, x.col i = .a) →
        l.map x.col = List.replicate l.length .a := fun l hl =>
      List.eq_replicate_iff.2 ⟨List.length_map _, fun c hc => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
        exact hl i hi⟩
    by_cases hj : y.col j = .m
    · obtain ⟨i, l, hf, hi, hl⟩ := h2 j hj
      exact ⟨l.length, by rw [if_pos hj, hf, List.map_cons, hi, hrep l hl]; rfl⟩
    · refine ⟨(f.fibre j).length, ?_⟩
      rw [if_neg hj, List.nil_append]
      refine hrep _ fun i hi => ?_
      cases hc : x.col i with
      | a => rfl
      | m => exact absurd (h1 i j hc hi) hj

/-- No map `(m) → (a)` of `RM^⊗` sends the module input into the fibre of the algebra output
(condition (i): `S` goes into `S' ∪ {∗}`). -/
theorem rm_hom_m_to_a_fibre (f : RM.Hom (RM.mk 1 ![.m]) (RM.mk 1 ![.a])) :
    f.toAss.fibre 0 = [] := by
  obtain ⟨k, hk⟩ := (rm_hom_iff_colours f.toAss).1 ⟨f, rfl⟩ 0
  have hnil : ∀ l : List (Fin 1), l.map ![LM.Color.m] = List.replicate k .a → l = [] := by
    intro l hl
    cases l with
    | nil => rfl
    | cons i l =>
      have : LM.Color.m ∈ List.replicate k LM.Color.a := by
        rw [← hl, Subsingleton.elim i 0]
        exact List.mem_cons_self
      exact absurd (List.eq_of_mem_replicate this) (by simp only [reduceCtorEq, not_false_eq_true])
  exact hnil _ hk

/-- The map `(m) → (a)` sending the module input to the base point is a map of `RM^⊗`. -/
theorem rm_hom_m_to_a_basepoint :
    ∃ f : RM.Hom (RM.mk 1 ![.m]) (RM.mk 1 ![.a]), f.toAss.fibre 0 = [] := by
  obtain ⟨g, hg⟩ := (rm_hom_iff_colours (x := RM.mk 1 ![.m]) (y := RM.mk 1 ![.a])
    (Ass.ofOrdering (m := 1) [] List.nodup_nil)).2 fun j => ⟨0, by fin_cases j; rfl⟩
  exact ⟨g, by rw [hg]; rfl⟩

/-- Among the orderings `l` of a fibre, the maps `(m, a) → (m)` of `RM^⊗` are exactly the inert
map `l = [0]` forgetting the algebra input and the right action `l = [0, 1]`, module input first:
`[1, 0]` (the action of `LM^⊗`), `[1]` and `[]` are excluded. -/
theorem rm_hom_act_iff (l : List (Fin 2)) (hl : l.Nodup) :
    (∃ f : RM.Hom (RM.mk 2 ![.m, .a]) (RM.mk 1 ![.m]), f.toAss = Ass.ofOrdering l hl) ↔
      l = [0] ∨ l = [0, 1] := by
  rw [rm_hom_iff_colours]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 0
    change l.map ![LM.Color.m, LM.Color.a] = [LM.Color.m] ++ List.replicate k .a at hk
    cases l with
    | nil => simp at hk
    | cons i l =>
      simp only [List.map_cons, List.singleton_append, List.cons.injEq] at hk
      obtain ⟨hi, hl'⟩ := hk
      have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · exact absurd hi (by simp)
      subst hi0
      have hall : ∀ j ∈ l, j = 1 := by
        intro j hj
        have hmem : ![LM.Color.m, LM.Color.a] j ∈ List.replicate k LM.Color.a :=
          hl' ▸ List.mem_map_of_mem hj
        have hja := List.eq_of_mem_replicate hmem
        fin_cases j
        · exact absurd hja (by simp)
        · rfl
      cases l with
      | nil => exact Or.inl rfl
      | cons j l =>
        obtain rfl := hall j List.mem_cons_self
        cases l with
        | nil => exact Or.inr rfl
        | cons j' l =>
          obtain rfl := hall j' (List.mem_cons_of_mem _ List.mem_cons_self)
          simp at hl
  · rintro (rfl | rfl) j
    · exact ⟨0, by fin_cases j; rfl⟩
    · exact ⟨1, by fin_cases j; rfl⟩

/-- Inert maps: for each place `i` the map `ρⁱ : ⟨n⟩ → ⟨1⟩` of `Assoc^⊗` with fibre `[i]` is a map
`(⟨n⟩, S) → (⟨1⟩, S ∩ {i})` of `RM^⊗`, whatever `S`. -/
theorem rm_hom_inert (x : RM) (i : Fin x.n) :
    ∃ f : RM.Hom x (RM.mk 1 fun _ => x.col i),
      f.toAss = Ass.ofOrdering [i] (List.nodup_singleton i) :=
  (rm_hom_iff_colours (y := RM.mk 1 fun _ => x.col i) _).2 fun j => by
    change ∃ k, [x.col i] = (if x.col i = .m then [LM.Color.m] else []) ++ List.replicate k .a
    cases h : x.col i
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

/-- A vertex `(⟨n⟩, S)` of `N(RM^⊗)` lies over the vertex `⟨n⟩` of `N(Fin∗)`. -/
theorem rmProj_app_vertex (x : RM) :
    rmProj.{u}.app _ (ULift.up (ComposableArrows.mk₀ x) : rmNerve.{u} _⦋0⦌) = finStarVertex x.n :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The edge of a map of `RM^⊗` lies over the edge of `N(Fin∗)` given by its pointed map. -/
theorem rmProj_app_edge {x y : RM} (f : x ⟶ y) :
    rmProj.{u}.app _ (ULift.up (ComposableArrows.mk₁ f) : rmNerve.{u} _⦋1⦌) =
      finStarEdge f.toAss.toFinPointed :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- On `Assoc^⊗ ⊆ RM^⊗` (no place coloured `m`) the projection is that of `Assoc^⊗`. -/
theorem assToRM_comp_rmProj : assToRM.{u} ≫ rmProj = assProj := rfl

/-- The right action `(m, a) → m` lies over the active map `⟨2⟩ → ⟨1⟩` sending both places to
the place `1` of `⟨1⟩`. -/
theorem rmProj_app_rmAct :
    rmProj.{u}.app _ (ULift.up (ComposableArrows.mk₁ (X₀ := rmModAlg) (X₁ := rmMod) rmAct) :
      rmNerve.{u} _⦋1⦌) = finStarEdge (FinPointed.fold 2) := by
  rw [rmProj_app_edge]
  exact congrArg finStarEdge (congrArg FinPointed.ofPartial (funext fun i => by
    fin_cases i <;> rfl))

/-- On the algebra part `Assoc^⊗ ⊆ RM^⊗` the forgetful functor `RM^⊗ → Assoc^⊗` is the identity: a map
of `Assoc^⊗`, seen in `RM^⊗`, is sent back to itself with its fibre orders, not to its reversal, so
that a right module restricts to its algebra and not to the opposite algebra. -/
theorem toAss_map_toRM_map {m n : ℕ} (f : Ass.Hom m n) :
    RM.toAss.map (Ass.toRM.map (X := (m : Assoc)) (Y := (n : Assoc)) f) = f :=
  rfl

/-- The forgetful functor `RM^⊗ → Assoc^⊗` keeps the fibre orders: the right action `(m, a) → m`
goes to the map `⟨2⟩ → ⟨1⟩` with fibre `[0, 1]`. -/
theorem toAss_map_rmAct :
    Ass.Hom.fibre (m := 2) (n := 1) (RM.toAss.map (X := rmModAlg) (Y := rmMod) rmAct) 0 = [0, 1] :=
  rfl

/-! ### `RM^⊗` is an ∞-operad -/

private theorem reverse_reverse {m n : ℕ} (f : Ass.Hom m n) :
    Ass.Hom.reverse (Ass.Hom.reverse f) = f :=
  Ass.Hom.ext rfl (funext fun _ => List.reverse_reverse _)

/-- The inverse of `rmToLM`: reversing the fibre orders of a map of `LM^⊗`. -/
def lmToRM : LM ⥤ RM where
  obj x := ⟨x.n, x.col⟩
  map {x y} g := ⟨Ass.reverse.map g.toAss, g, (reverse_reverse _).symm⟩
  map_id _ := RM.Hom.ext (Ass.reverse.map_id _)
  map_comp _ _ := RM.Hom.ext (Ass.reverse.map_comp _ _)

/-- The isomorphism `N(RM^⊗) ≅ N(LM^⊗)` given by reversing the fibre orders. -/
def rmLMNerveIso : rmNerve.{0} ≅ lmNerve.{0} where
  hom := uliftFunctor.map (nerveMap rmToLM)
  inv := uliftFunctor.map (nerveMap lmToRM)
  hom_inv_id := by
    rw [← Functor.map_comp]
    refine Eq.trans (congrArg uliftFunctor.map ?_) (uliftFunctor.map_id _)
    exact congrArg nerveMap (show rmToLM ⋙ lmToRM = 𝟭 RM from
      Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (RM.Hom.ext (reverse_reverse f.toAss)))
  inv_hom_id := by
    rw [← Functor.map_comp]
    refine Eq.trans (congrArg uliftFunctor.map ?_) (uliftFunctor.map_id _)
    exact congrArg nerveMap (show lmToRM ⋙ rmToLM = 𝟭 LM from
      Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (LM.Hom.ext (reverse_reverse f.toAss)))

/-- The reversal lies over `N(Fin∗)`. -/
theorem rmLMNerveIso_hom_comp : rmLMNerveIso.hom ≫ lmProj = rmProj := rfl

/-- A coCartesian edge for `p` gives one for the composite of `p` with an isomorphism. -/
private theorem isCocartesianEdge_iso {C D X : SSet.{u}} (i : C ≅ D) (p : D ⟶ X) (e : C _⦋1⦌)
    (h : IsCocartesianEdge p (i.hom.app _ e)) : IsCocartesianEdge (i.hom ≫ p) e := by
  intro n σ τ hσ sq
  obtain ⟨⟨l⟩⟩ := h n (σ ≫ i.hom) τ (by rw [← hσ]; rfl) ⟨by rw [Category.assoc, sq.w]⟩
  exact ⟨⟨CommSq.LiftStruct.mk (l.l ≫ i.inv)
    (by rw [← Category.assoc, l.fac_left, Category.assoc, i.hom_inv_id, Category.comp_id])
    (by rw [Category.assoc, i.inv_hom_id_assoc, l.fac_right])⟩⟩

/-- **`RM^⊗` is an ∞-operad**: `rmProj` is the projection of `LM^⊗` read through the reversal of
the fibre orders, so it has the coCartesian lifts of inert maps and the two Segal conditions. -/
theorem isInfinityOperad_rmProj : IsInfinityOperad rmProj.{0} := by
  obtain ⟨hI, hL, hR, hS⟩ :=
    HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModuleOperad.isInfinityOperad_lmProj
  let i := rmLMNerveIso
  have inv_app : ∀ {k : SimplexCategoryᵒᵖ} (y : lmNerve.{0}.obj k),
      i.hom.app k (i.inv.app k y) = y := fun {k} y => ConcreteCategory.congr_hom
        (congrArg (fun t : lmNerve.{0} ⟶ lmNerve.{0} => t.app k) i.inv_hom_id) y
  have hom_app : ∀ {k : SimplexCategoryᵒᵖ} (y : rmNerve.{0}.obj k),
      i.inv.app k (i.hom.app k y) = y := fun {k} y => ConcreteCategory.congr_hom
        (congrArg (fun t : rmNerve.{0} ⟶ rmNerve.{0} => t.app k) i.hom_inv_id) y
  have cocart : ∀ e : rmNerve.{0} _⦋1⦌, IsCocartesianEdge lmProj (i.hom.app _ e) →
      IsCocartesianEdge rmProj e := fun e h => isCocartesianEdge_iso i _ e h
  have cocart' : ∀ e : rmNerve.{0} _⦋1⦌, IsCocartesianEdge rmProj e →
      IsCocartesianEdge lmProj (i.hom.app _ e) := fun e h => by
    have := isCocartesianEdge_iso i.symm (i.hom ≫ lmProj) (i.hom.app _ e) (by
      rw [Iso.symm_hom, hom_app]; exact h)
    rwa [Iso.symm_hom, i.inv_hom_id_assoc] at this
  refine ⟨?_, fun x g hg hx => ?_, fun n x e hx he => ?_, fun n c hc => ?_⟩
  · exact (MorphismProperty.cancel_left_of_respectsIso innerFibrations i.hom lmProj).2 hI
  · obtain ⟨e, h1, h2, h3⟩ := hL (i.hom.app _ x) g hg hx
    refine ⟨i.inv.app _ e, ?_, ?_, cocart _ (by rw [inv_app]; exact h3)⟩
    · rw [← δ_naturality_apply, h1, hom_app]
    · change lmProj.app _ (i.hom.app _ (i.inv.app _ e)) = g
      rw [inv_app, h2]
  · have h := hR n (i.hom.app _ x) (fun j => i.hom.app _ (e j)) hx fun j =>
      ⟨by rw [← δ_naturality_apply, (he j).1], (he j).2.1, cocart' _ (he j).2.2⟩
    intro k ω₀ σ τ₀ τ hω hσe hσω hτ₀ hτ hττ
    obtain ⟨ω, a, b, c⟩ := h k (ω₀ ≫ i.hom) (fun j => σ j ≫ i.hom) τ₀ τ
      (fun v hv => congrArg (i.hom.app _) (hω v hv)) (fun j => congrArg (i.hom.app _) (hσe j))
      (fun j m s t ht => congrArg (i.hom.app _) (hσω j m s t ht)) hτ₀ hτ hττ
    refine ⟨ω ≫ i.inv, by rw [← Category.assoc, a, Category.assoc, i.hom_inv_id,
      Category.comp_id], ?_, fun j => ?_⟩
    · change (ω ≫ i.inv) ≫ i.hom ≫ lmProj = τ₀
      rw [Category.assoc, i.inv_hom_id_assoc, b]
    · obtain ⟨σ', a', b', c'⟩ := c j
      refine ⟨σ' ≫ i.inv, by rw [← Category.assoc, a', Category.assoc, i.hom_inv_id,
        Category.comp_id], ?_, by rw [← Category.assoc, c']⟩
      change (σ' ≫ i.inv) ≫ i.hom ≫ lmProj = τ j
      rw [Category.assoc, i.inv_hom_id_assoc, b']
  · obtain ⟨x, e, hx, he⟩ := hS n (fun j => i.hom.app _ (c j)) hc
    refine ⟨i.inv.app _ x, fun j => i.inv.app _ (e j), ?_, fun j => ⟨?_, ?_, ?_, ?_⟩⟩
    · change lmProj.app _ (i.hom.app _ (i.inv.app _ x)) = _
      rw [inv_app, hx]
    · rw [← δ_naturality_apply, (he j).1]
    · rw [← δ_naturality_apply, (he j).2.1, hom_app]
    · change lmProj.app _ (i.hom.app _ (i.inv.app _ (e j))) = _
      rw [inv_app, (he j).2.2.1]
    · exact cocart _ (by rw [inv_app]; exact (he j).2.2.2)

end SSet.ActionSanity

