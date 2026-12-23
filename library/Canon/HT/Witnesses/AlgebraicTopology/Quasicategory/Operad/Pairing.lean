import Canon.AlgebraicTopology.Quasicategory.Operad.Pairing
import Canon.AlgebraicTopology.Quasicategory.Operad.Pairing.Sanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite SSet SimplicialCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Pairing

open SSet.PairingSanity (isTerminal_stdSimplex_zero_op isIso_of_isTerminal
  simplex_eq_of_isTerminal)

/-- The vertex `i` of `Δ[1]`. -/
abbrev vtx₁ (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

theorem hom_ext_stdSimplex {Y : SSet.{u}} {n : ℕ} {f g : Y ⟶ Δ[n]}
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  ext d y
  induction d using Opposite.rec with | op d => ?_
  apply SSet.stdSimplex.ext
  intro k
  have := congrArg (fun s : (Δ[n] : SSet.{u}) _⦋0⦌ => s 0)
    (h (Y.map (SimplexCategory.const ⦋0⦌ d k).op y))
  simp only [NatTrans.naturality_apply] at this
  exact this

theorem vertex_prod_eq {W : SSet.{u}} (i : Fin 2) (w : W _⦋0⦌) :
    ((stdSimplex.obj₀Equiv.symm i, w) : ((Δ[1] : SSet.{u}) ⊗ W) _⦋0⦌) =
      (lift (const (vtx₁ i)) (𝟙 W)).app _ w := by
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun k => ?_) rfl
  fin_cases k
  rfl

theorem comp_eval {W X : SSet.{u}} (g : W ⟶ (ihom Δ[1]).obj X)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X = lift (const v) (𝟙 W) ≫ uncurry g := by
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

theorem homSpace_eval {W : SSet.{u}} {a b : (Δ[1] : SSet.{u}) _⦋0⦌}
    (z : W ⟶ homSpace Δ[1] a b) :
    lift (const (vtx₁ 0)) (𝟙 W) ≫ uncurry (z ≫ pullback.fst _ _) = const a ∧
      lift (const (vtx₁ 1)) (𝟙 W) ≫ uncurry (z ≫ pullback.fst _ _) = const b := by
  rw [← comp_eval, ← comp_eval]
  exact ⟨z ≫= pullback.condition_assoc (fst _ _), z ≫= pullback.condition_assoc (snd _ _)⟩

theorem homSpace_hom_ext {W : SSet.{u}} {a b : (Δ[1] : SSet.{u}) _⦋0⦌}
    (x y : W ⟶ homSpace Δ[1] a b) : x = y := by
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply uncurry_injective
  apply hom_ext_stdSimplex
  rintro ⟨p, w⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  rw [vertex_prod_eq]
  fin_cases i
  · exact congrArg (fun f => f.app _ w) ((homSpace_eval x).1.trans (homSpace_eval y).1.symm)
  · exact congrArg (fun f => f.app _ w) ((homSpace_eval x).2.trans (homSpace_eval y).2.symm)

theorem const_app_vtx₁ {X : SSet.{u}} (i : Fin 2) (x : X _⦋0⦌) :
    (const (vtx₁ i) : X ⟶ Δ[1]).app _ x = vtx₁ i :=
  SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl

/-- A map into a mapping space of `Δ[1]` from a self-map with the given endpoints. -/
def homSpaceLift (W : SSet.{u}) {a b : (Δ[1] : SSet.{u}) _⦋0⦌}
    (m : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (h0 : m.app _ (vtx₁ 0) = a) (h1 : m.app _ (vtx₁ 1) = b) :
    W ⟶ homSpace Δ[1] a b :=
  pullback.lift (curry (fst _ _ ≫ m)) (stdSimplex.isTerminalObj₀.from W) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, comp_const, comp_eval, uncurry_curry,
        lift_fst_assoc, const_comp, h0]
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, comp_const, comp_eval, uncurry_curry,
        lift_fst_assoc, const_comp, h1])

theorem trivialFibrations_toUnit_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    trivialFibrations (toUnit X) :=
  have := isIso_of_isTerminal (toUnit X) hX isTerminalTensorUnit
  MorphismProperty.rlp_of_isIso _ _

/-- The vertex `1` of `Δ[1]` is final. -/
theorem isHomTerminal_vtx₁_one : IsHomTerminal (Δ[1] : SSet.{u}) (vtx₁ 1) := by
  intro w
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
  fin_cases j
  · exact trivialFibrations_toUnit_of_isTerminal (IsTerminal.ofUniqueHom
      (fun W => homSpaceLift W (𝟙 _) rfl rfl) (fun _ _ => homSpace_hom_ext _ _))
  · exact trivialFibrations_toUnit_of_isTerminal (IsTerminal.ofUniqueHom
      (fun W => homSpaceLift W (const (vtx₁ 1)) (const_app_vtx₁ _ _) (const_app_vtx₁ _ _))
      (fun _ _ => homSpace_hom_ext _ _))

/-- A map `f : X ⟶ Y` induces maps of mapping spaces. -/
def homSpaceMap {X Y : SSet.{u}} (f : X ⟶ Y) (a b : X _⦋0⦌) :
    homSpace X a b ⟶ homSpace Y (f.app _ a) (f.app _ b) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])

instance isIso_homSpaceMap {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌) :
    IsIso (homSpaceMap f a b) := by
  unfold homSpaceMap
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  apply pullback.map_isIso

theorem trivialFibrations_toUnit_of_iso {H H' : SSet.{u}} (e : H ≅ H')
    (h : trivialFibrations (toUnit H)) : trivialFibrations (toUnit H') := by
  rw [show toUnit H' = e.inv ≫ toUnit H from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h

/-- Final vertices are invariant under isomorphism. -/
theorem isHomTerminal_of_iso {P Q : SSet.{u}} (e : P ≅ Q) {v : P _⦋0⦌}
    (h : IsHomTerminal P v) : IsHomTerminal Q (e.hom.app _ v) := by
  intro w
  obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
    ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
  exact trivialFibrations_toUnit_of_iso (asIso (homSpaceMap e.hom w v)) (h w)

/-- Over a terminal base, a final vertex of `M` is final in its fibre. -/
theorem isFinalInFiber_of_isTerminal_base {M C : SSet.{u}} (p : M ⟶ C) (hC : IsTerminal C)
    {m : M _⦋0⦌} (hm : IsHomTerminal M m) : IsFinalInFiber p m := by
  have : IsIso (const (X := Δ[0]) (p.app _ m)) :=
    isIso_of_isTerminal _ stdSimplex.isTerminalObj₀ hC
  refine ⟨(inv (pullback.fst p (const (X := Δ[0]) (p.app _ m)))).app _ m, ?_,
    isHomTerminal_of_iso (asIso (pullback.fst _ _)).symm hm⟩
  change NatTrans.app (inv (pullback.fst p (const (X := Δ[0]) (p.app _ m))) ≫
    pullback.fst p (const (X := Δ[0]) (p.app _ m))) _ m = m
  rw [IsIso.inv_hom_id]
  rfl

/-- A simplicial set isomorphic to a quasi-category is one. -/
theorem quasicategory_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [Quasicategory X] : Quasicategory Y where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ e.inv) h0 hn
    exact ⟨σ ≫ e.hom, by rw [← Category.assoc, ← hσ, Category.assoc, e.inv_hom_id,
      Category.comp_id]⟩

instance quasicategory_stdSimplex (n : ℕ) : Quasicategory (Δ[n] : SSet.{u}) :=
  quasicategory_of_iso (stdSimplex.isoNerve.{u} n).symm

/-- The span `Δ⁰ ← Δ¹ → Δ¹` (the unique map and the identity). -/
def terminalSpan : DiagramCategory QCat.KanCore.{u} PairingShape.{u} :=
  AsSmall.down ⋙ span (C := QCat.KanCore.{u}) (X := (⟨Δ[1], inferInstance⟩ : QCat.{u}))
    (Y := (⟨Δ[0], inferInstance⟩ : QCat.{u})) (Z := (⟨Δ[1], inferInstance⟩ : QCat.{u}))
    (ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from Δ[1])) (ObjectProperty.homMk (𝟙 _))

theorem isPairing_terminalSpan : IsPairing terminalSpan.{u} := by
  change rightHornInclusions.rlp (lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]))
  have : IsIso (lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 Δ[1])) :=
    ⟨⟨snd _ _, lift_snd _ _, CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- The pairing `Δ¹ → Δ⁰ × Δ¹` of `Δ⁰` with `Δ¹`. -/
def terminalPairing : Pairing.{u} := ⟨terminalSpan, isPairing_terminalSpan⟩

/-- Its left universal object: the final vertex `1` of `Δ¹`. -/
theorem terminalPairing_isFinalInFiber :
    IsFinalInFiber terminalPairing.{u}.projLeft (vtx₁ 1) :=
  isFinalInFiber_of_isTerminal_base _ stdSimplex.isTerminalObj₀ isHomTerminal_vtx₁_one

/-- The monotone map `⦋n⦌ᵒᵖ ⋆ ⦋n⦌ → ⦋1⦌` that is `g` on the first summand and `1` on the
second. -/
def extendOne {d : SimplexCategory} (g : d ⟶ ⦋1⦌) : SimplexCategory.edgewise.obj d ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun j => if h : (j : ℕ) ≤ d.len then g.toOrderHom ⟨j, by omega⟩ else Fin.last 1
      monotone' := by
        intro i j hij
        have hij' : (i : ℕ) ≤ j := hij
        dsimp only
        split_ifs with hi hj hj
        · exact g.toOrderHom.monotone (Fin.mk_le_mk.2 hij')
        · exact Fin.le_last _
        · omega
        · exact le_rfl }

theorem extendOne_apply {d : SimplexCategory} (g : d ⟶ ⦋1⦌)
    (j : Fin ((SimplexCategory.edgewise.obj d).len + 1)) :
    (extendOne g).toOrderHom j =
      if h : (j : ℕ) ≤ d.len then g.toOrderHom ⟨j, by omega⟩ else Fin.last 1 :=
  rfl

theorem inl'_extendOne {d : SimplexCategory} (g : d ⟶ ⦋1⦌) :
    AugmentedSimplexCategory.inl' d d ≫ extendOne g = g := by
  ext i : 3
  change (extendOne g).toOrderHom ((AugmentedSimplexCategory.inl' d d).toOrderHom i) =
    g.toOrderHom i
  rw [AugmentedSimplexCategory.inl'_eval]
  exact (extendOne_apply g _).trans ((dif_pos (show (i : ℕ) ≤ d.len from i.is_le)).trans rfl)

theorem inr'_extendOne {d : SimplexCategory} (g : d ⟶ ⦋1⦌) (i : Fin (d.len + 1)) :
    (AugmentedSimplexCategory.inr' d d ≫ extendOne g).toOrderHom i = Fin.last 1 := by
  change (extendOne g).toOrderHom ((AugmentedSimplexCategory.inr' d d).toOrderHom i) = _
  rw [AugmentedSimplexCategory.inr'_eval]
  exact (extendOne_apply g _).trans
    (dif_neg (show ¬ (d.len + 1 + (i : ℕ) ≤ d.len) by omega))

theorem hom_ext_edgewise {d : SimplexCategory} (x y : SimplexCategory.edgewise.obj d ⟶ ⦋1⦌)
    (h₁ : AugmentedSimplexCategory.inl' d d ≫ x = AugmentedSimplexCategory.inl' d d ≫ y)
    (h₂ : AugmentedSimplexCategory.inr' d d ≫ x = AugmentedSimplexCategory.inr' d d ≫ y) :
    x = y :=
  AugmentedSimplexCategory.tensorObj_hom_ext (x := .of d) (y := .of d) (z := .of ⦋1⦌) x y h₁ h₂

/-- The duality functor's underlying map `(Δ⁰)ᵒᵖ → Δ¹`: the constant map at `1`. -/
abbrev terminalDualityMap : (Δ[0] : SSet.{u}).op ⟶ Δ[1] := const (vtx₁ 1)

/-- The comparison `sd_e Δ¹ ×_{Δ¹} (Δ⁰)ᵒᵖ → (Δ¹)ᵒᵖ`, an edge `D → 1` ↦ its source `D`. -/
abbrev commaSource : dualityComma terminalDualityMap.{u} ⟶ (Δ[1] : SSet.{u}).op :=
  pullback.fst _ _ ≫ edgewiseSubdivision.toOp _

/-- The leg `sd_e Δ¹ ×_{Δ¹} (Δ⁰)ᵒᵖ → sd_e Δ¹`. -/
abbrev commaFst : dualityComma terminalDualityMap.{u} ⟶ edgewiseSubdivision.obj Δ[1] :=
  pullback.fst _ _

/-- The leg `sd_e Δ¹ ×_{Δ¹} (Δ⁰)ᵒᵖ → (Δ⁰)ᵒᵖ`. -/
abbrev commaSnd : dualityComma terminalDualityMap.{u} ⟶ (Δ[0] : SSet.{u}).op :=
  pullback.snd _ _

theorem edgewise_ext {d : SimplexCategory}
    (a a' : (edgewiseSubdivision.obj (Δ[1] : SSet.{u})).obj (op d))
    (h₁ : (edgewiseSubdivision.toOp _).app _ a = (edgewiseSubdivision.toOp _).app _ a')
    (h₂ : (edgewiseSubdivision.toSelf _).app _ a = (edgewiseSubdivision.toSelf _).app _ a') :
    a = a' :=
  (stdSimplex.objEquiv (n := ⦋1⦌) (m := op (SimplexCategory.edgewise.obj d))).injective
    (hom_ext_edgewise _ _ (congrArg (stdSimplex.objEquiv (m := op d)) h₁)
      (congrArg (stdSimplex.objEquiv (m := op d)) h₂))

theorem toSelf_fst_app {d : SimplexCategory}
    (z : (dualityComma terminalDualityMap.{u}).obj (op d)) :
    (edgewiseSubdivision.toSelf _).app _ (commaFst.app _ z) =
      (terminalDualityMap.{u}).app _ (commaSnd.app _ z) := by
  change (pullback.fst _ _ ≫ edgewiseSubdivision.toSelf _).app _ z =
    (pullback.snd _ _ ≫ terminalDualityMap).app _ z
  rw [pullback.condition]

theorem comma_ext {d : SimplexCategory} (z z' : (dualityComma terminalDualityMap.{u}).obj (op d))
    (h : commaFst.app _ z = commaFst.app _ z') : z = z' := by
  obtain ⟨f, rfl⟩ := SSet.yonedaEquiv.surjective z
  obtain ⟨f', rfl⟩ := SSet.yonedaEquiv.surjective z'
  congr 1
  refine pullback.hom_ext (SSet.yonedaEquiv.injective ?_)
    (isTerminal_stdSimplex_zero_op.hom_ext _ _)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, h]

theorem isIso_commaSource : IsIso commaSource.{u} := by
  have (n : SimplexCategoryᵒᵖ) : IsIso (commaSource.{u}.app n) := by
    induction n using Opposite.rec with | op d => ?_
    rw [isIso_iff_bijective]
    constructor
    · intro z z' h
      refine comma_ext z z' (edgewise_ext _ _ h ?_)
      rw [toSelf_fst_app, toSelf_fst_app]
      rfl
    · intro y
      let g : d ⟶ ⦋1⦌ := stdSimplex.objEquiv (opObjEquiv y)
      let a : (edgewiseSubdivision.obj (Δ[1] : SSet.{u})).obj (op d) :=
        (stdSimplex.objEquiv (n := ⦋1⦌) (m := op (SimplexCategory.edgewise.obj d))).symm
          (extendOne g)
      let b : (Δ[0] : SSet.{u}).op.obj (op d) :=
        opObjEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0))
      have cond : SSet.yonedaEquiv.symm a ≫ edgewiseSubdivision.toSelf _ =
          SSet.yonedaEquiv.symm b ≫ terminalDualityMap.{u} := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op d)).injective
        ext i : 3
        exact (inr'_extendOne g i).trans rfl
      refine ⟨SSet.yonedaEquiv (pullback.lift _ _ cond), ?_⟩
      have hfst : commaFst.app _ (SSet.yonedaEquiv (pullback.lift _ _ cond)) = a := by
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
      change (edgewiseSubdivision.toOp _).app _ (commaFst.app _ _) = y
      rw [hfst]
      apply opObjEquiv.injective
      apply (stdSimplex.objEquiv (n := ⦋1⦌) (m := op d)).injective
      exact inl'_extendOne g
  exact NatIso.isIso_of_isIso_app _

theorem commaSource_mem : trivialFibrations commaSource.{u} := by
  have := isIso_commaSource.{u}
  exact MorphismProperty.rlp_of_isIso _ _

theorem comma_id_mem : trivialFibrations (𝟙 (dualityComma terminalDualityMap.{u})) :=
  have : IsIso (𝟙 (dualityComma terminalDualityMap.{u})) := IsIso.id _
  MorphismProperty.rlp_of_isIso _ _

/-- The duality functor of the left representable pairing `Δ¹ → Δ⁰ × Δ¹`: `D_λ : (Δ⁰)ᵒᵖ → Δ¹`
picks the final object `1`, the left universal object is `1 ∈ Δ¹`, and the representing span
`(Δ¹)ᵒᵖ ← W → sd_e Δ¹ ×_{Δ¹} (Δ⁰)ᵒᵖ` has apex the comma itself, its left leg the isomorphism
sending an edge `D → 1` of `Δ¹` to `D` and its right leg the identity.
See more: Lurie, Higher Algebra, Construction 5.2.1.9 (a pairing over `Δ⁰` with total
∞-category `D` is left representable iff `D` has a final object, which `D_λ` picks).
Catalogue: ht-con-duality-functor-of-a-representable-pairing. -/
def terminalDuality : terminalPairing.{u}.DualityFunctor where
  toFun := terminalDualityMap
  univ _ := vtx₁ 1
  univ_final _ := terminalPairing_isFinalInFiber
  projLeft_univ _ := simplex_eq_of_isTerminal stdSimplex.isTerminalObj₀ _ _
  projRight_univ _ := (const_app_vtx₁ 1 _).symm
  apex := dualityComma terminalDualityMap
  toTotal := commaSource
  toComma := 𝟙 _
  toTotal_mem := commaSource_mem
  toComma_mem := comma_id_mem
  toTotal_left := isTerminal_stdSimplex_zero_op.hom_ext _ _
  toTotal_right := by
    change commaSource ≫ opFunctor.map (𝟙 _) = 𝟙 _ ≫ commaSource
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

end HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Pairing
