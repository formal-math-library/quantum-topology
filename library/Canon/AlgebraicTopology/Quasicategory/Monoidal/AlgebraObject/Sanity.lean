import Canon.AlgebraicTopology.Quasicategory.Monoidal.AlgebraObject

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

namespace CategoryTheory.DeltaPlus

/-- There are no morphisms `[n]+ → [m]` in `Δ+`. -/
theorem isEmpty_hom_plusPt_bare (n m : ℕ) : IsEmpty (plusPt n ⟶ bare m) :=
  ⟨fun f => PEmpty.elim f⟩

/-- `[0] → [0]+` is unique: its image must miss `+`. -/
theorem subsingleton_hom_bare_plusPt : Subsingleton (bare 0 ⟶ plusPt 0) := by
  show Subsingleton (Hom (bare 0) (plusPt 0))
  refine ⟨fun f g => Subtype.ext (OrderHom.ext _ _ (funext fun i => ?_))⟩
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (f.2 i)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 (g.2 i)
  rw [← ha, ← hb]
  exact congrArg _ (Subsingleton.elim (α := Fin 1) a b)

end CategoryTheory.DeltaPlus

namespace SSet

/-- Every edge is coCartesian for an identity map. -/
theorem isCocartesianEdge_identity {S : SSet.{u}} (e : S _⦋1⦌) : IsCocartesianEdge (𝟙 S) e :=
  fun _ _ τ _ sq => ⟨⟨⟨τ, (by rw [← sq.w, Category.comp_id]), Category.comp_id τ⟩⟩⟩

/-- The edge of `N(Δᵒᵖ)` named by a map `f : ⦋m⦌ ⟶ ⦋n⦌` of `Δ`. -/
abbrev deltaOpEdge {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : deltaOpNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f.op)

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
theorem toHom_comp' {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Evaluating `curry g` at a point `a` is `g` at `a`. -/
theorem lift_curry_ev' {S T : SSet.{u}} (a : Δ[0] ⟶ S) (g : S ⊗ Δ[0] ⟶ T) :
    lift a (curry g) ≫ (ihom.ev S).app T = lift a (𝟙 _) ≫ g := by
  calc lift a (curry g) ≫ (ihom.ev S).app T
      = lift a (𝟙 _ ≫ curry g) ≫ (ihom.ev S).app T := by rw [Category.id_comp]
    _ = lift a (𝟙 _) ≫ uncurry (curry g) := by
      rw [← lift_whiskerLeft, Category.assoc, uncurry_eq]
    _ = lift a (𝟙 _) ≫ g := by rw [uncurry_curry]

/-- On the sections of `q : C ⟶ S`, evaluation at a vertex `x` of `S` lands over `x`. -/
theorem fst_evalAt_comp {S C : SSet.{u}} (q : C ⟶ S) (x : S _⦋0⦌) :
    pullback.fst ((ihom S).map q)
        (const (X := Δ[0]) (yonedaEquiv (curry (fst S Δ[0] ≫ 𝟙 S)))) ≫
      lift (const x) (𝟙 _) ≫ (ihom.ev S).app C ≫ q = const x := by
  rw [← ihom.ev_naturality, ← Category.assoc (lift _ _), lift_whiskerLeft, Category.id_comp,
    comp_lift_assoc, pullback.condition, comp_const, ← comp_const (pullback.snd _ _) x,
    ← comp_lift_assoc, ← yonedaEquiv_symm_zero, ← yonedaEquiv_symm_zero,
    Equiv.symm_apply_apply, SSet.lift_curry_ev', lift_fst_assoc, yonedaEquiv_symm_zero,
    Category.comp_id, Category.comp_id, comp_const]

/-- `rev` exchanges the Segal legs `{0, 1}` and `{1, 2}` of `[2]`: `x ⊗^rev y = y ⊗ x`. -/
theorem deltaOpRev_mkOfSucc :
    deltaOpRev.{u}.app _ (deltaOpEdge (SimplexCategory.mkOfSucc (0 : Fin 2))) =
      deltaOpEdge (SimplexCategory.mkOfSucc (1 : Fin 2)) := by
  have h : SimplexCategory.rev.map (SimplexCategory.mkOfSucc (0 : Fin 2)) =
      SimplexCategory.mkOfSucc 1 := by
    ext j : 3; fin_cases j <;> rfl
  refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
  change (SimplexCategory.rev.map (SimplexCategory.mkOfSucc (0 : Fin 2))).op =
    𝟙 _ ≫ (SimplexCategory.mkOfSucc 1).op ≫ 𝟙 _
  rw [h, Category.id_comp, Category.comp_id]

/-- `A^rev-mult` is not `A`: `N(revᵒᵖ) ≠ 𝟙`. -/
theorem deltaOpRev_ne_id : deltaOpRev.{u} ≠ 𝟙 _ := by
  intro h
  have h1 := deltaOpRev_mkOfSucc.{u}
  rw [h] at h1
  have h2 := congrArg (fun e : deltaOpNerve.{u} _⦋1⦌ =>
    ((e.down.hom.unop.toOrderHom 0 : Fin _) : ℕ)) h1
  revert h2; decide

/-- The opposite is an involution: `(A^op)^op ≅ A` over `N(Δᵒᵖ)`. -/
theorem monoidalOpposite_monoidalOpposite {X : SSet.{u}} (q : X ⟶ deltaOpNerve.{u}) :
    opFunctor.map (monoidalOpposite q) ≫ opFunctorCompOpFunctorIso.hom.app _ =
      opFunctorCompOpFunctorIso.hom.app X ≫ q :=
  opFunctorCompOpFunctorIso.hom.naturality q

/-- The inert map `[1] → [2]`, `0 ↦ 0, 1 ↦ 1` (the first Segal leg) is a map of the
form (3.1). -/
theorem isSegalDeltaOpEdge_mkOfSucc_zero :
    IsSegalDeltaOpEdge.{u} (deltaOpEdge (SimplexCategory.mkOfSucc (0 : Fin 2))) :=
  ⟨2, 0, rfl⟩

/-- The active map `[1] → [2]`, `0 ↦ 0, 1 ↦ 2` (the multiplication) is not of the
form (3.1). -/
theorem not_isSegalDeltaOpEdge_δ_one :
    ¬ IsSegalDeltaOpEdge.{u} (deltaOpEdge (SimplexCategory.δ (1 : Fin 3))) := by
  rintro ⟨n, i, h⟩
  have h0 := congrArg (fun e : deltaOpNerve.{u} _⦋1⦌ =>
    ((e.down.hom.unop.toOrderHom 0 : Fin _) : ℕ)) h
  have h1 := congrArg (fun e : deltaOpNerve.{u} _⦋1⦌ =>
    ((e.down.hom.unop.toOrderHom 1 : Fin _) : ℕ)) h
  change (0 : ℕ) = i.val at h0
  change (2 : ℕ) = i.val + 1 at h1
  omega

/-- The point `𝟙 N(Δᵒᵖ)` is an associative algebra in itself (the trivial algebra). -/
theorem isAssocAlgebraObject_id : IsAssocAlgebraObject (𝟙 deltaOpNerve.{u}) (𝟙 _) :=
  ⟨Category.id_comp _, fun _ _ _ => isCocartesianEdge_identity _⟩

/-- `N(revᵒᵖ)` is not an associative algebra in the point: it is not a section. -/
theorem not_isAssocAlgebraObject_deltaOpRev :
    ¬ IsAssocAlgebraObject (𝟙 deltaOpNerve.{u}) deltaOpRev :=
  fun h => deltaOpRev_ne_id ((Category.comp_id _).symm.trans h.1)

/-- A section that is not an associative algebra because it fails the coCartesian clause: the
diagonal of `fst : N(Δᵒᵖ) × N(Δᵒᵖ) ⟶ N(Δᵒᵖ)`. Over `e = (mkOfSucc 0 : [1] → [2])ᵒᵖ` the
Segal edge `(e, e)` is not `fst`-coCartesian: the horn with edges `(e, e)` and `(e, id_[2])`
over the degenerate 2-simplex `(e, id_[1])` has no filler, since `e ≫ g = id_[2]` in `Δᵒᵖ`
would make `mkOfSucc 0 : [1] → [2]` surjective. -/
theorem not_isAssocAlgebraObject_diagonal :
    ¬ IsAssocAlgebraObject (fst deltaOpNerve.{u} deltaOpNerve.{u}) (lift (𝟙 _) (𝟙 _)) := by
  rintro ⟨-, h⟩
  let e := deltaOpEdge.{u} (SimplexCategory.mkOfSucc (0 : Fin 2))
  let c := deltaOpEdge.{u} (𝟙 ⦋2⦌)
  have hcoc := h e ⟨2, 0, rfl⟩ (isCocartesianEdge_identity e)
  have hv : deltaOpNerve.{u}.δ 1 e = deltaOpNerve.{u}.δ 1 c :=
    congrArg ULift.up (ComposableArrows.ext₀ rfl)
  let σ₂ : (Λ[2, 0] : SSet.{u}) ⟶ deltaOpNerve.{u} :=
    horn₂₀.isPushout.desc (yonedaEquiv.symm e) (yonedaEquiv.symm c) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hv])
  let τ : Δ[2] ⟶ deltaOpNerve.{u} := yonedaEquiv.symm
    (ULift.up (ComposableArrows.mk₂ (SimplexCategory.mkOfSucc (0 : Fin 2)).op (𝟙 _)))
  have h01 : horn.face.{u} (0 : Fin 3) 2 (by decide) =
      horn.edge 2 0 0 1 (Fin.zero_le _) (by decide) :=
    Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  have hσ₂ : σ₂.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) = e := by
    rw [← h01, ← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc,
      Equiv.apply_symm_apply]
  have hτ : (Λ[2, 0].ι ≫ τ).app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) = e := by
    rw [← h01, ← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, horn.ι_ι_assoc,
      stdSimplex.yonedaEquiv_δ_comp]
    erw [Equiv.apply_symm_apply]
    refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨⟨l, hl, -⟩⟩ :=
    hcoc 0 (lift (Λ[2, 0].ι ≫ τ) σ₂) τ (Prod.ext hτ hσ₂) ⟨lift_fst _ _⟩
  have hs : ∀ (i : Fin 3) (hi : i ≠ 0) (x : deltaOpNerve.{u} _⦋1⦌),
      horn.ι 0 i hi ≫ σ₂ = yonedaEquiv.symm x →
      deltaOpNerve.{u}.δ i (yonedaEquiv (l ≫ snd _ _)) = x := fun i hi x hx => by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 0 i hi, reassoc_of% hl, lift_snd,
      hx, Equiv.apply_symm_apply]
  have h2 := hs 2 (by decide) e (horn₂₀.isPushout.inl_desc _ _ _)
  have h1 := hs 1 (by decide) c (horn₂₀.isPushout.inr_desc _ _ _)
  set s := yonedaEquiv (l ≫ snd _ _)
  have v1 := congrArg (fun x : deltaOpNerve.{u} _⦋1⦌ =>
    ((x.down.hom.unop.toOrderHom (Fin.last _) : Fin _) : ℕ)) h1
  have v2 := congrArg (fun x : deltaOpNerve.{u} _⦋1⦌ =>
    ((x.down.hom.unop.toOrderHom (Fin.last _) : Fin _) : ℕ)) h2
  change ((s.down.map' 0 2 (by decide) (by decide)).unop.toOrderHom (Fin.last _) : ℕ) = 2 at v1
  change ((s.down.map' 0 1 (by decide) (by decide)).unop.toOrderHom (Fin.last _) : ℕ) = 1 at v2
  rw [ComposableArrows.map'_comp s.down 0 1 2] at v1
  change ((s.down.map' 0 1 (by decide) (by decide)).unop.toOrderHom
    ((s.down.map' 1 2 (by decide) (by decide)).unop.toOrderHom (Fin.last _)) : ℕ) = 2 at v1
  have hm := Fin.le_def.1 ((s.down.map' 0 1 (by decide) (by decide)).unop.toOrderHom.monotone
    (Fin.le_last ((s.down.map' 1 2 (by decide) (by decide)).unop.toOrderHom (Fin.last _))))
  omega

/-- In the point `𝟙 N(Δᵒᵖ)` every section is an algebra:
`AssocAlg(∗) = Fun_{N(Δᵒᵖ)}(N(Δᵒᵖ), ∗)`. -/
theorem assocAlg_id_eq_top : assocAlg (𝟙 deltaOpNerve.{u}) = ⊤ :=
  top_le_iff.1 (le_sSup fun v _ => by
    have hv : relativeFunctorSpace.toHom v = 𝟙 _ := by
      simpa using SSet.toHom_comp' v
    show IsAssocAlgebraObject _ _
    rw [hv]
    exact isAssocAlgebraObject_id)

/-- `oblv^Assoc` lands in the fibre `A = X_[1]`: `assocAlgOblv q ≫ q` is the vertex `[1]`. -/
theorem assocAlgOblv_comp {X : SSet.{u}} (q : X ⟶ deltaOpNerve.{u}) :
    assocAlgOblv q ≫ q = const (ULift.up (ComposableArrows.mk₀ (op ⦋1⦌))) :=
  (Category.assoc _ _ _).trans ((congrArg ((assocAlg q).ι ≫ ·) (SSet.fst_evalAt_comp q _)).trans
    (comp_const _ _))

/-- The identity of any Cartesian presentation is left-lax monoidal. -/
theorem isLeftLaxMonoidalFunctor_id {Y : SSet.{u}} (p : Y ⟶ deltaOpNerve.{u}.op) :
    IsLeftLaxMonoidalFunctor p p (𝟙 Y) :=
  ⟨by erw [CategoryTheory.Functor.map_id, Category.id_comp],
    fun _ _ h => by erw [CategoryTheory.Functor.map_id]; exact h⟩

/-- `N(revᵒᵖ)ᵒᵖ` is not left-lax from the point to itself: it is not over
`N(Δᵒᵖ)ᵒᵖ`. -/
theorem not_isLeftLaxMonoidalFunctor_rev :
    ¬ IsLeftLaxMonoidalFunctor (𝟙 deltaOpNerve.{u}.op) (𝟙 _) (opFunctor.map deltaOpRev) := by
  rintro ⟨h, -⟩
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  apply deltaOpRev_ne_id
  rw [← cancel_epi (opFunctorCompOpFunctorIso.hom.app deltaOpNerve.{u})]
  exact ((opFunctorCompOpFunctorIso.hom.naturality deltaOpRev).symm.trans h).trans
    (Category.comp_id _).symm

/-- `(F ⊗ G)(c) = F(G(c))`: the product of `Funct(C, C)` applies `G` first, then `F`. -/
theorem endMonObj_mul_ev (C : SSet.{u}) :
    C ◁ MonObj.mul (X := (ihom C).obj C) ≫ (ihom.ev C).app C =
      C ◁ (β_ ((ihom C).obj C) ((ihom C).obj C)).hom ≫
        (α_ C ((ihom C).obj C) ((ihom C).obj C)).inv ≫
          (ihom.ev C).app C ▷ (ihom C).obj C ≫ (ihom.ev C).app C := by
  change C ◁ ((β_ _ _).hom ≫ MonoidalClosed.comp C C C) ≫ _ = _
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq]

/-- The unit of `Funct(C, C)` is `id_C`: evaluating it at `c` gives `c`. -/
theorem endMonObj_one_ev (C : SSet.{u}) :
    C ◁ MonObj.one (X := (ihom C).obj C) ≫ (ihom.ev C).app C = (ρ_ C).hom := by
  change C ◁ MonoidalClosed.id C ≫ _ = _
  rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry]

section Cartesian

variable (C : SSet.{u}) (t : C _⦋0⦌) (ht : C.IsHomTerminal t)

/-- The fold map `⟨2⟩ → ⟨1⟩`. -/
abbrev fold₂ : FinPointed.of 2 ⟶ FinPointed.of 1 := FinPointed.ofPartial fun _ => some 0

/-- `ρ : ⟨2⟩ → ⟨1⟩`, `1 ↦ 1`, `0 ↦ ∗`. -/
abbrev rho₂ : FinPointed.of 2 ⟶ FinPointed.of 1 :=
  FinPointed.ofPartial fun i => if i = 1 then some 0 else none

/-- The value at `⟨0⟩` is a point: the unit of the Cartesian structure is the final object. -/
theorem cartesianDiagram_zero_subsingleton (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((cartesianDiagram C t ht).obj (op (FinPointed.of 0))).obj k) :=
  ⟨fun x y => Subtype.ext (funext fun i => by
    cases i with
    | none => exact x.2.trans y.2.symm
    | some j => exact j.elim0)⟩

/-- The equivalence `C×_⟨1⟩ ≃ C` in diagram form: the value at `⟨1⟩` is `C` (evaluation
at `1`). -/
theorem nonempty_cartesianDiagram_one_iso :
    Nonempty ((cartesianDiagram C t ht).obj (op (FinPointed.of 1)) ≅ C) :=
  ⟨NatIso.ofComponents (fun k => Equiv.toIso
    { toFun := fun x => x.1 (some 0)
      invFun := fun c =>
        ⟨fun i => i.elim (C.map (SimplexCategory.isTerminalZero.from k.unop).op t)
          fun _ => c, rfl⟩
      left_inv := fun x => Subtype.ext (funext fun i => by
        cases i with
        | none => exact x.2.symm
        | some j => exact congrArg (fun j => x.1 (some j)) (Subsingleton.elim _ _))
      right_inv := fun _ => rfl })
    fun _ => rfl⟩

/-- `fold : ⟨2⟩ → ⟨1⟩` induces the diagonal `C → C × C` (whose right adjoint is
`×`). -/
theorem cartesianDiagram_fold (k : SimplexCategoryᵒᵖ)
    (x : ((cartesianDiagram C t ht).obj (op (FinPointed.of 1))).obj k) (i : Fin 2) :
    (((cartesianDiagram C t ht).map (fold₂).op).app k x).1 (some i) = x.1 (some 0) := rfl

/-- `ρ : ⟨2⟩ → ⟨1⟩` puts the final object `t` in the coordinate it sends to `∗`. -/
theorem cartesianDiagram_rho (k : SimplexCategoryᵒᵖ)
    (x : ((cartesianDiagram C t ht).obj (op (FinPointed.of 1))).obj k) :
    (((cartesianDiagram C t ht).map (rho₂).op).app k x).1 (some 0) =
      C.map (SimplexCategory.isTerminalZero.from k.unop).op t := x.2

end Cartesian

/-- The base point is final: at `⟨0⟩` the value of `cartesianDiagram C t ht` at `∗` is a final
vertex of `C`, for every `C` and every final vertex `t`. -/
theorem cartesianDiagram_base_isHomTerminal :
    ∀ (C : SSet.{u}) (t : C _⦋0⦌) (ht : C.IsHomTerminal t)
      (x : ((cartesianDiagram C t ht).obj (op (FinPointed.of 0))).obj (op ⦋0⦌)),
      C.IsHomTerminal (x.1 none) := by
  intro C t ht x
  have h : (SimplexCategory.isTerminalZero.from ⦋0⦌).op = 𝟙 (op ⦋0⦌) :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  rw [x.2]
  erw [h]
  rw [CategoryTheory.Functor.map_id]
  exact ht

/-- An instance whose premise holds: the vertex of `Δ[0]` is final, and the value of the
diagram at `⟨1⟩` is `Δ[0]`. -/
theorem exists_cartesianDiagram_stdSimplex_zero :
    ∃ (t : (Δ[0] : SSet.{u}) _⦋0⦌) (ht : (Δ[0] : SSet.{u}).IsHomTerminal t),
      Nonempty ((cartesianDiagram Δ[0] t ht).obj (op (FinPointed.of 1)) ≅ Δ[0]) := by
  have hT := stdSimplex.isTerminalObj₀.{u}
  have hI : IsTerminal ((ihom Δ[1]).obj (Δ[0] : SSet.{u})) :=
    IsTerminal.ofUniqueHom (fun _ => curry (hT.from _)) (fun _ m => by
      rw [← curry_uncurry m]; exact congrArg curry (hT.hom_ext _ _))
  have hP : IsTerminal ((Δ[0] : SSet.{u}) ⊗ Δ[0]) :=
    IsTerminal.ofUniqueHom (fun A => lift (hT.from A) (hT.from A))
      (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hT.hom_ext _ _) (hT.hom_ext _ _))
  refine ⟨stdSimplex.obj₀Equiv.symm 0, fun w => ?_, nonempty_cartesianDiagram_one_iso _ _ _⟩
  have hH : IsTerminal ((Δ[0] : SSet.{u}).homSpace w (stdSimplex.obj₀Equiv.symm 0)) :=
    IsTerminal.ofUniqueHom (fun A => pullback.lift (hI.from A) (hT.from A) (hP.hom_ext _ _))
      (fun _ _ => pullback.hom_ext (hI.hom_ext _ _) (hT.hom_ext _ _))
  have : IsIso (SemiCartesianMonoidalCategory.toUnit
      ((Δ[0] : SSet.{u}).homSpace w (stdSimplex.obj₀Equiv.symm 0))) :=
    ⟨⟨hH.from _, hH.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
  intro _ _ _ _
  exact HasLiftingProperty.of_right_iso _ _

end SSet
