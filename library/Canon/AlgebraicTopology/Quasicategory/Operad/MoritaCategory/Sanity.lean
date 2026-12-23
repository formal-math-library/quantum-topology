import Canon.AlgebraicTopology.Quasicategory.Operad.MoritaCategory

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

/-- On the simplex of `Map(X, Y)` constant at `F : X ⟶ Y` (for `n = 0`, the vertex of `F`),
`F ↦ F^op` is the constant simplex at `e.hom ≫ F^op ≫ e'.inv`: fails if the simplex is not sent
to `opFunctor.map F` conjugated by `e`, `e'`.
Catalogue: qt-con-topological-model-cat-of-cat-and-the-opposite-category-invol. -/
theorem sHomOpSimplex_const {X Y X' Y' : SSet.{u}} (e : X' ≅ X.op) (e' : Y' ≅ Y.op) {n : ℕ}
    (F : X ⟶ Y) :
    sHomOpSimplex e e' (yonedaEquiv ((FunctorToTypes.functorHomEquiv X Δ[n] Y).symm
      (fst X Δ[n] ≫ F))) =
    yonedaEquiv ((FunctorToTypes.functorHomEquiv X' Δ[n] Y').symm
      (fst X' Δ[n] ≫ e.hom ≫ opFunctor.map F ≫ e'.inv)) := by
  unfold sHomOpSimplex
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

/-- `F ↦ F^op` is an involution on `n`-simplices: applied with `X^op = X^op` and then with
`X ≅ (X^op)^op` it returns `σ` (`Δ[n]^op ≅ Δ[n]` reverses the vertices twice). Fails if the
`Δ[n]` coordinate is moved by a map that is not undone by a second application.
Catalogue: qt-con-topological-model-cat-of-cat-and-the-opposite-category-invol. -/
theorem sHomOpSimplex_involutive {X Y : SSet.{u}} {n : ℕ}
    (σ : (SimplicialCategory.sHom X Y) _⦋n⦌) :
    sHomOpSimplex (opFunctorCompOpFunctorIso.app X).symm (opFunctorCompOpFunctorIso.app Y).symm
      (sHomOpSimplex (Iso.refl X.op) (Iso.refl Y.op) σ) = σ := by
  unfold sHomOpSimplex
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  apply yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply (FunctorToTypes.functorHomEquiv X Δ[n] Y).injective
  refine (Equiv.apply_symm_apply (FunctorToTypes.functorHomEquiv X Δ[n] Y) _).trans ?_
  generalize (FunctorToTypes.functorHomEquiv X Δ[n] Y) (yonedaEquiv.symm σ) = s
  ext k ⟨x, d⟩
  induction k using Opposite.rec with | op k => ?_
  obtain ⟨m⟩ := k
  change s.app _ (x, _) = s.app _ (x, d)
  congr 2
  apply stdSimplex.ext
  intro i
  show Fin.rev (Fin.rev (d (Fin.rev (Fin.rev i)))) = d i
  rw [Fin.rev_rev, Fin.rev_rev]

/-- Composition in `|Cat∞^Δ|` is unital: `(𝟙_C, f) ↦ 𝟙_C ∘ f` is the identity of `|Map(C, D)|`.
Fails if `comp` is not the realised composition of mapping complexes.
Catalogue: qt-con-topological-model-cat-of-cat-and-the-opposite-category-invol. -/
theorem QCat.TopologicalModel.comp_id_left (M : QCat.TopologicalModel.{u})
    (C D : QCat.KanCore.{u}) :
    toTop.map (lift (toUnit _ ≫ eId SSet C) (𝟙 (C ⟶[SSet] D))) ≫ M.comp C C D = 𝟙 _ := by
  rw [M.comp_realize, ← Functor.map_comp, ← toTop.map_id]
  congr 1

/-- `R` sends the point of the identity `𝟙_C` to the point of the identity `𝟙_{R(C)}`: fails if
`R` on mapping spaces is not tied to `F ↦ F^op` on vertices.
Catalogue: qt-con-topological-model-cat-of-cat-and-the-opposite-category-invol. -/
theorem QCat.TopologicalModel.opHom_vertex_id (M : QCat.TopologicalModel.{u})
    (C : QCat.KanCore.{u}) :
    toTop.map (eHomEquiv SSet (𝟙 C)) ≫ (M.opHom C C).hom =
      toTop.map (eHomEquiv SSet (𝟙 (M.op C))) := by
  rw [M.opHom_vertex]
  congr 2
  apply ObjectProperty.hom_ext
  show (M.opIso C).hom ≫ opFunctor.map (𝟙 _) ≫ (M.opIso C).inv = 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]

/-- A vertex of `largestWith X 0 R` satisfies `R`. -/
theorem largestWith_zero_spec'' {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {s : X _⦋0⦌}
    (hs : s ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌)) : R s := by
  rw [Subcomplex.largestWith, Subfunctor.sSup_obj] at hs
  obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := hs
  exact hA s hs

/-- Every point `Δ⁰` of `S` lies in `S(K)`, for every `K`.
Catalogue: qt-not-the-unit-infinity-category-s-k-and-the-canonical-left-s-k-mo. -/
theorem isUnitSpace_of_iso_point (𝒦 : Set SSet.{u}) (s : kanComplexNerve.{u} _⦋0⦌)
    (h : Nonempty (kanComplexNerveObj s ≅ Δ[0])) : IsUnitSpace 𝒦 s :=
  fun _ hP _ => hP s h

/-- `S(K)` is closed under `K`-indexed colimits, `K ∈ 𝒦`.
Catalogue: qt-not-the-unit-infinity-category-s-k-and-the-canonical-left-s-k-mo. -/
theorem isUnitSpace_colimit (𝒦 : Set SSet.{u}) {K : SSet.{u}} (hK : K ∈ 𝒦)
    (p : uliftFunctor.{u + 1}.obj K ⟶ kanComplexNerve.{u}) (hp : ∀ k, IsUnitSpace 𝒦 (p.app _ k))
    (c : (coconeSpace p) _⦋0⦌) (hc : IsColimitCocone c) : IsUnitSpace 𝒦 (coconeApex c) :=
  fun P hP hcl => hcl K hK p (fun k => hp k P hP hcl) c hc

/-- `S(∅)` (no colimits required) contains only points: every vertex is a Kan complex `≅ Δ⁰`.
Catalogue: qt-not-the-unit-infinity-category-s-k-and-the-canonical-left-s-k-mo. -/
theorem unitSpaces_empty (s : kanComplexNerve.{u} _⦋0⦌) (hs : s ∈ (unitSpaces ∅).obj (op ⦋0⦌)) :
    Nonempty (kanComplexNerveObj s ≅ Δ[0]) :=
  largestWith_zero_spec'' hs (fun t => Nonempty (kanComplexNerveObj t ≅ Δ[0])) (fun _ h => h)
    fun _ hK => absurd hK (Set.notMem_empty _)

/-- The empty simplicial set, one universe up. -/
abbrev moritaEmptySSet : SSet.{u + 1} := ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})

/-- The empty simplicial set is small. -/
theorem emptySSet_mem : moritaEmptySSet.{u} ∈ smallSimplicialSets.{u} := fun n =>
  have : IsEmpty (moritaEmptySSet.{u}.obj n) := ⟨fun x => by simpa only [Subfunctor.bot_obj,
      Set.bot_eq_empty, Set.mem_empty_iff_false] using x.2⟩
  ⟨⟨PEmpty, ⟨Equiv.equivPEmpty _⟩⟩⟩

/-- A pair over the small simplicial sets with empty underlying `C` is not in `Pr^Alg` (`C` has no
initial object, the colimit of the empty diagram, already by `colimitComplete`): a test of
`smallSimplicialSets`, failing if `K` is left free (e.g. `∅`) instead of the small simplicial sets.
Catalogue: qt-not-large-versions-chat-infty-chat-alg-infty-k-chat-mod-infty-k. -/
theorem MonoidalAlgebraPair.not_isPresentable_of_isEmpty
    (X : MonoidalAlgebraPair.{u + 1} smallSimplicialSets.{u})
    (h : IsEmpty ((monoidalUnderlying X.q) _⦋0⦌)) : ¬ X.IsPresentable := fun _ => by
  obtain ⟨c, -⟩ := X.colimitComplete _ emptySSet_mem (Subcomplex.isInitialBot.to _)
  exact h.false (coconeApex c)

/-- In `Ĉat^Alg_∞(K)` (`K` the small simplicial sets), `- ⊗ c` preserves small colimits: a test
of `MonoidalAlgebraPair.distributes` (presentability is not used), failing if `Cat^Alg_∞(K)` omits
the distributivity of `⊗` over `K`-colimits.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
theorem MonoidalAlgebraPair.IsPresentable.preserves_tensorRight
    {X : MonoidalAlgebraPair.{u + 1} smallSimplicialSets.{u}} (_ : X.IsPresentable)
    (T : MonoidalTensorUnit X.q) (c : (monoidalUnderlying X.q) _⦋0⦌) {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n)) : PreservesColimitCoconesOfShape (tensorRight T c) K :=
  (X.distributes K hK T c).2

/-- In `Pr^Alg` the underlying `C` is a quasi-category: fails if presentability is dropped from
`Pr^Alg` (a pair of `Ĉat^Alg_∞(K)` only has `C^⊗ → Assoc^⊗` a coCartesian fibration).
Catalogue: qt-not-large-versions-chat-infty-chat-alg-infty-k-chat-mod-infty-k. -/
theorem MonoidalAlgebraPair.IsPresentable.quasicategory
    {X : MonoidalAlgebraPair.{u + 1} smallSimplicialSets.{u}} (h : X.IsPresentable) :
    (monoidalUnderlying X.q).Quasicategory :=
  h.1

/-- In `Pr^Alg` every object of `C` is the colimit of a small diagram (in the source, a diagram
of `κ`-compact objects): fails if presentability is dropped from `Pr^Alg` (`colimitComplete`
gives colimits, not that every object is one).
Catalogue: qt-not-large-versions-chat-infty-chat-alg-infty-k-chat-mod-infty-k. -/
theorem MonoidalAlgebraPair.IsPresentable.exists_isColimitCocone
    {X : MonoidalAlgebraPair.{u + 1} smallSimplicialSets.{u}} (h : X.IsPresentable)
    (x : (monoidalUnderlying X.q) _⦋0⦌) :
    ∃ (K : SSet.{u + 1}) (_ : K ∈ smallSimplicialSets.{u}) (p : K ⟶ monoidalUnderlying X.q)
      (c : (coconeSpace p) _⦋0⦌), IsColimitCocone c ∧ coconeApex c = x := by
  obtain ⟨-, -, -, κ, S, -, -, -, hx⟩ := h
  obtain ⟨K, hK, p, c, -, hc, hcx⟩ := hx x
  exact ⟨K, hK, p, c, hc, hcx⟩

/-- In `Pr^Mod`, `c ⊗ -` on the algebra part preserves colimits of the empty diagram (initial
objects): fails if `Pr^Mod` asks colimit preservation of the action `C × M → M` only (then
`(Set^⊔, pt)`, with `X ⊔ -` not preserving the initial object, would be in `Pr^Mod`).
Catalogue: qt-not-large-versions-chat-infty-chat-alg-infty-k-chat-mod-infty-k. -/
theorem IsPresentableLeftTensored.preserves_tensorLeft_empty {O : SSet.{u + 1}}
    {q : O ⟶ lmNerve.{u + 1}} (h : IsPresentableLeftTensored q)
    (T : MonoidalTensorUnit (lmAlgebraProj q)) (c : (monoidalUnderlying (lmAlgebraProj q)) _⦋0⦌) :
    PreservesColimitCoconesOfShape (lift (const c) (𝟙 _) ≫ T.tensor) moritaEmptySSet.{u} :=
  (h.2.2.2.1 _ emptySSet_mem T c).1

/-- In `Pr^Mod` the algebra colour `C` is nonempty (it has an initial object): fails if only the
module colour `M` is required to be presentable.
Catalogue: qt-not-large-versions-chat-infty-chat-alg-infty-k-chat-mod-infty-k. -/
theorem IsPresentableLeftTensored.nonempty_algebra {O : SSet.{u + 1}}
    {q : O ⟶ lmNerve.{u + 1}} (h : IsPresentableLeftTensored q) :
    Nonempty ((lmAlgebraFiber q) _⦋0⦌) := by
  obtain ⟨c, -⟩ := h.2.1.2.1 _ emptySSet_mem (Subcomplex.isInitialBot.to _)
  exact ⟨coconeApex c⟩

/-- In `Pr^Mod` the module colour `M` is nonempty (it has an initial object).
Catalogue: qt-not-large-versions-chat-infty-chat-alg-infty-k-chat-mod-infty-k. -/
theorem IsPresentableLeftTensored.nonempty_module {O : SSet.{u + 1}}
    {q : O ⟶ lmNerve.{u + 1}} (h : IsPresentableLeftTensored q) :
    Nonempty ((lmModuleFiber q) _⦋0⦌) := by
  obtain ⟨c, -⟩ := h.2.2.1.2.1 _ emptySSet_mem (Subcomplex.isInitialBot.to _)
  exact ⟨coconeApex c⟩

/-- `RM^⊗ → Assoc^⊗` restricted along `Assoc^⊗ ⊆ RM^⊗` (`assReverse ≫ assToLM`) is the identity.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
theorem rmToAss_restrict : assReverse.{u} ≫ assToLM ≫ rmToAss = 𝟙 assNerve.{u} := by
  have h : Ass.reverse ⋙ Ass.toLM ⋙ LM.toAss ⋙ Ass.reverse = 𝟭 Assoc :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
      heq_of_eq (Ass.Hom.ext rfl (funext fun j => List.reverse_reverse (f.fibre j)))
  show uliftFunctor.map (nerveMap Ass.reverse) ≫ uliftFunctor.map (nerveMap Ass.toLM) ≫
    uliftFunctor.map (nerveMap LM.toAss) ≫ uliftFunctor.map (nerveMap Ass.reverse) = 𝟙 _
  simp only [← CategoryTheory.Functor.map_comp]
  have h' : nerveMap Ass.reverse ≫ nerveMap Ass.toLM ≫ nerveMap LM.toAss ≫
      nerveMap Ass.reverse = nerveMap (Ass.reverse ⋙ Ass.toLM ⋙ LM.toAss ⋙ Ass.reverse) := rfl
  rw [h', h]
  exact (congrArg uliftFunctor.map (rfl : nerveMap (𝟭 Assoc) = 𝟙 _)).trans
    (uliftFunctor.map_id _)

/-- `Θ` does not exist for `K = ∅`: fails if the hypothesis `N(Δ)^op ∈ K` is dropped.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
theorem RightModuleFunctor.isEmpty_empty : IsEmpty (RightModuleFunctor.{u} ∅) :=
  ⟨fun Θ => Set.notMem_empty _ Θ.simplexCategoryOp_mem⟩

/-- If `𝒦` contains the empty simplicial set, every `Θ(C^⊗, A)` has nonempty module fibre
`RMod_A(C)` (it has an initial object): fails if `RMod_A(C)` is not required `𝒦`-cocomplete.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
theorem RightModuleFunctor.nonempty_module {𝒦 : Set SSet.{u}} (Θ : RightModuleFunctor 𝒦)
    (h : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ∈ 𝒦) (X : MonoidalAlgebraPair 𝒦) :
    Nonempty ((lmModuleFiber (Θ.obj X).q) _⦋0⦌) := by
  obtain ⟨c, -⟩ := Θ.colimitComplete X _ h (Subcomplex.isInitialBot.to _)
  exact ⟨coconeApex c⟩

/-- `Θ_C` does not exist for `K = ∅`: fails if the hypothesis `N(Δ)^op ∈ K` is dropped.
Catalogue: qt-con-the-symmetric-monoidal-functor-theta-c-alg-c-lmod-c-cat-inft. -/
theorem LeftModuleFunctor.isEmpty_empty {C : SSet.{u}} (p : C ⟶ finPointedNerve.{u}) :
    IsEmpty (LeftModuleFunctor ∅ p) :=
  ⟨fun Θ => Set.notMem_empty _ Θ.simplexCategoryOp_mem⟩

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
theorem moritaToHom_comp {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Every vertex of `S(K)` (here: the image of a vertex of `O^⊗`) is a unit space: a test of
`unitSpaces` (it holds for every `UnitSpacesModule` by the typing of `toSpaces`), failing if
`S(K)` is all of `S`.
Catalogue: qt-not-the-unit-infinity-category-s-k-and-the-canonical-left-s-k-mo. -/
theorem UnitSpacesModule.isUnitSpace_toSpaces {𝒦 : Set SSet.{u}} (M : UnitSpacesModule 𝒦)
    (v : M.total _⦋0⦌) : IsUnitSpace 𝒦 (M.toSpaces.app _ v).1 :=
  largestWith_zero_spec'' (M.toSpaces.app _ v).2

/-- For `K = ∅` every vertex of `S(∅)` (here: the image of a vertex of `O^⊗`) is a point `Δ⁰`: a
test of `unitSpaces` (it holds for every `UnitSpacesModule` by the typing of `toSpaces`), failing
if `S(∅)` is larger than the points.
Catalogue: qt-not-the-unit-infinity-category-s-k-and-the-canonical-left-s-k-mo. -/
theorem UnitSpacesModule.toSpaces_empty (M : UnitSpacesModule.{u} ∅) (v : M.total _⦋0⦌) :
    Nonempty (kanComplexNerveObj (M.toSpaces.app _ v).1 ≅ Δ[0]) :=
  unitSpaces_empty _ (M.toSpaces.app _ v).2

/-- A vertex of `O^⊗` over `⟨0⟩` goes to a terminal object of `h(S(K))` (and of every `h(S(K)^L)`
after the constant-diagram map), by `isLaxCartesian` at `n = 0` (the empty product): fails if the
lax Cartesian structure `O^⊗ → S(K)` is dropped from `M`.
Catalogue: qt-not-the-unit-infinity-category-s-k-and-the-canonical-left-s-k-mo. -/
theorem UnitSpacesModule.isTerminal_of_over_zero {𝒦 : Set SSet.{u}} (M : UnitSpacesModule 𝒦)
    (x : M.total _⦋0⦌) (hx : (M.q ≫ lmProj).app _ x = finStarVertex 0) (L : SSet.{u + 1}) :
    Nonempty (IsTerminal ((hoFunctor.map (curry (snd L (unitSpaces 𝒦 : SSet.{u + 1})))).toFunctor
      |>.obj (hoObj (M.toSpaces.app _ x)))) := by
  obtain ⟨h⟩ := M.isLaxCartesian.2.2 0 x Fin.elim0 (fun i => i.elim0) hx (fun i => i.elim0) L
  have : IsEmpty (Discrete (Fin 0)) := ⟨fun i => i.as.elim0⟩
  exact ⟨isLimitEquivIsTerminalOfIsEmpty _ _ h⟩

/-- A categorical equivalence `f : X → Y` reflects nonemptiness (essential surjectivity of
`h(Fun(Δ⁰, X)) → h(Fun(Δ⁰, Y))`). -/
theorem nonempty_of_isCategoricalEquivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : IsCategoricalEquivalence f) (y : Y _⦋0⦌) : Nonempty (X _⦋0⦌) := by
  have := hf Δ[0]
  let y' : hoFunctor.obj (SimplicialCategory.sHom Δ[0] Y) :=
    (hoFunctor.obj.equiv _).symm (Y.toEHomStdSimplexZero.app _ y)
  let v : (SimplicialCategory.sHom Δ[0] X) _⦋0⦌ :=
    hoFunctor.obj.equiv _ ((hoEHomMap Δ[0] f).objPreimage y')
  exact ⟨v.app _ (𝟙 _) (stdSimplex.obj₀Equiv.symm 0)⟩

/-- The point `Δ⁰` as a vertex of `S` (as Canon's `kanComplexNerve.pointVertex`, which is
outside this module's import closure). -/
def moritaPointVertex : kanComplexNerve.{u} _⦋0⦌ where
  obj _ := ⟨Δ[0], by
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀.{u} terminalIsTerminal _
    infer_instance⟩
  map _ _ := toUnit _ ≫ eId SSet.{u} _
  map_id _ := by
    rw [← Category.assoc, comp_toUnit, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  map_comp _ _ _ := by
    rw [comp_toUnit_assoc, ← tensorHom_comp_tensorHom,
      show toUnit _ ⊗ₘ toUnit _ = toUnit _ ≫ (λ_ (𝟙_ SSet.{u})).inv from
        CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _),
      Category.assoc, Category.assoc, MonoidalCategory.tensorHom_def', Category.assoc,
      ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]

/-- The point vertex lies in `S(K)`, for every `𝒦`. -/
theorem moritaPointVertex_mem (𝒦 : Set SSet.{u}) :
    moritaPointVertex.{u} ∈ (unitSpaces 𝒦).obj (op ⦋0⦌) := by
  rw [unitSpaces, Subcomplex.largestWith, Subfunctor.sSup_obj]
  refine ⟨_, ⟨Subcomplex.ofSimplex moritaPointVertex.{u}, ?_, rfl⟩,
    Subcomplex.mem_ofSimplex_obj _⟩
  intro s hs
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]
  exact isUnitSpace_of_iso_point 𝒦 _ ⟨Iso.refl _⟩

/-- The module fibre `O_m` of `M` is nonempty: it is `≃ S(K)`, which contains `Δ⁰`. Fails if
`isEquivalence_module` is dropped or points at an empty fibre.
Catalogue: qt-not-the-unit-infinity-category-s-k-and-the-canonical-left-s-k-mo. -/
theorem UnitSpacesModule.nonempty_moduleFiber {𝒦 : Set SSet.{u}} (M : UnitSpacesModule 𝒦) :
    Nonempty ((pullback M.q (const (X := Δ[0]) (lmVertex (LM.ofColor .m)))) _⦋0⦌) :=
  nonempty_of_isCategoricalEquivalence _ M.isEquivalence_module
    ⟨moritaPointVertex, moritaPointVertex_mem 𝒦⟩

/-- The underlying `C` of a pair is nonempty: it contains the underlying object `A(⟨1⟩)` of the
algebra. Fails if the algebra is dropped or not a section of `C^⊗ → Assoc^⊗`.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
theorem MonoidalAlgebraPair.nonempty_underlying {𝒦 : Set SSet.{u}} (X : MonoidalAlgebraPair 𝒦) :
    Nonempty ((monoidalUnderlying X.q) _⦋0⦌) :=
  ⟨(relativeFunctorSpace.eval (𝟙 assNerve.{u}) X.q (assVertex 1)).app _
    ((assocAlgebras X.q).ι.app _ X.algebra)⟩

/-- A right `A`-module has its underlying object in `C` (over `⟨1⟩`): fails if `RM^⊗ → Assoc^⊗`
sends the module colour elsewhere.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
theorem MonoidalAlgebraPair.rightModuleForget_over {𝒦 : Set SSet.{u}}
    (X : MonoidalAlgebraPair 𝒦) (M : X.rightModules _⦋0⦌) :
    X.q.app _ (X.rightModuleForget M) = assVertex 1 := by
  rw [MonoidalAlgebraPair.rightModuleForget, ← FunctorToTypes.comp, moritaToHom_comp]
  rfl

/-- The forgetful `Θ(C^⊗, A) → C^⊗ ×_{Assoc^⊗} LM^⊗` is `C`-linear on action edges: a coCartesian
edge `e` of `Θ(C^⊗, A)` ending at a module vertex `M` goes to a coCartesian edge of `C` acting on
itself, over the same edge `q(e)` of `LM^⊗`, ending at `θ(M)`. Fails if the forgetful functor is
not required to preserve coCartesian edges. This tests only that the forgetful functor is
`C`-linear for some `C`-module structure on `RMod_A(C)`, not its compatibility with the right
`A`-action (`RightModuleFunctor.exists_aLinearSquare`), so the twist `M(G, ε)` of
`Vec_{ℤ/2 × ℤ/2}` also passes it.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
theorem RightModuleFunctor.forget_isCocartesianEdge {𝒦 : Set SSet.{u}}
    (Θ : RightModuleFunctor 𝒦) (X : MonoidalAlgebraPair 𝒦) (e : (Θ.obj X).total _⦋1⦌)
    (he : IsCocartesianEdge (Θ.obj X).q e) (M : (lmModuleFiber (Θ.obj X).q) _⦋0⦌)
    (hM : (Θ.obj X).total.δ 0 e =
      (pullback.fst _ _ : lmModuleFiber (Θ.obj X).q ⟶ _).app _ M) :
    IsCocartesianEdge (pullback.snd X.q lmToAss) ((Θ.forget X).app _ e) ∧
      (pullback.snd X.q lmToAss).app _ ((Θ.forget X).app _ e) = (Θ.obj X).q.app _ e ∧
      (pullback.fst X.q lmToAss).app _ ((pullback X.q lmToAss).δ 0 ((Θ.forget X).app _ e)) =
        X.rightModuleForget ((Θ.obj X).toModule.app _ M) := by
  refine ⟨Θ.forget_cocart X e he, ?_, ?_⟩
  · rw [← NatTrans.comp_app_apply, Θ.forget_over]
  · rw [← δ_naturality_apply, hM, Θ.forget_module]

/-- The `A`-linearity square of `RightModuleFunctor.forget_aLinear` for the action `T` and
the transports `Hf`, `Hs`, `Ha`. -/
def RightModuleFunctor.ALinearSquare {𝒦 : Set SSet.{u}} (Θ : RightModuleFunctor 𝒦)
    (X : MonoidalAlgebraPair 𝒦) (T : LeftTensorAction (Θ.obj X).q)
    (Hf Hs Ha : (lmAlgebraFiber (Θ.obj X).q ⊗ lmModuleFiber (Θ.obj X).q) ⊗ Δ[1] ⟶
      (Θ.obj X).total) : Prop :=
  ∀ (c : (lmAlgebraFiber (Θ.obj X).q) _⦋0⦌) (M : (lmModuleFiber (Θ.obj X).q) _⦋0⦌),
    let cM : (lmAlgebraFiber (Θ.obj X).q ⊗ lmModuleFiber (Θ.obj X).q) _⦋0⦌ := (c, M)
    let rm (M' : (lmModuleFiber (Θ.obj X).q) _⦋0⦌) : lmNerve.{u} ⟶ X.total :=
      relativeFunctorSpace.toHom ((edgePreservingFunctors rmToAss X.q (IsInertOver lmProj)
        (IsInertOver (X.q ≫ assProj))).ι.app _
          ((pullback.fst _ _ : X.rightModules ⟶ _).app _ ((Θ.obj X).toModule.app _ M')))
    let tr (H : (lmAlgebraFiber (Θ.obj X).q ⊗ lmModuleFiber (Θ.obj X).q) ⊗ Δ[1] ⟶
        (Θ.obj X).total) : X.total _⦋1⦌ :=
      (Θ.forget X ≫ pullback.fst _ _).app _ (yonedaEquiv (lift (const cM) (𝟙 Δ[1]) ≫ H))
    let P := (Θ.forget X ≫ pullback.fst _ _).app _ (T.pair.app _ cM)
    let N := T.act.app _ cM
    ∀ (w a x₁ x₃ y m c₀ : X.total _⦋0⦌) (p₀ : Edge w a) (p₁₂ h₂ : Edge w P) (p₀₂ : Edge w x₃)
      (h₁ : Edge w x₁) (k₁a : Edge x₁ a) (k₁m ρN : Edge x₁ y) (k₃a : Edge x₃ a)
      (k₃m ρM : Edge x₃ m) (kc : Edge P c₀) (km : Edge P m) (ef : Edge P y)
      (g₀ : Ass.Hom 3 1) (g₁₂ g₀₂ g₁ g₂ : Ass.Hom 3 2),
    k₁a.edge = (rm N).app _ (lmEdge (LM.inertA 0)) → k₁m.edge = (rm N).app _ (lmEdge LM.inertM) →
    ρN.edge = (rm N).app _ (lmEdge (LM.act 1)) → k₃a.edge = (rm M).app _ (lmEdge (LM.inertA 0)) →
    k₃m.edge = (rm M).app _ (lmEdge LM.inertM) → ρM.edge = (rm M).app _ (lmEdge (LM.act 1)) →
    kc.edge = tr Hf → km.edge = tr Hs → ef.edge = tr Ha →
    g₀.fibre = ![[0]] → g₁₂.fibre = ![[1], [2]] → g₀₂.fibre = ![[0], [2]] →
    g₁.fibre = ![[0], [1, 2]] → g₂.fibre = ![[1], [2, 0]] →
    X.q.app _ p₀.edge = assEdge g₀ → IsCocartesianEdge X.q p₀.edge →
    X.q.app _ p₁₂.edge = assEdge g₁₂ → IsCocartesianEdge X.q p₁₂.edge →
    X.q.app _ p₀₂.edge = assEdge g₀₂ → IsCocartesianEdge X.q p₀₂.edge →
    X.q.app _ h₁.edge = assEdge g₁ → X.q.app _ h₂.edge = assEdge g₂ →
    hoHom p₀₂ ≫ hoHom k₃a = hoHom p₀ → hoHom p₀₂ ≫ hoHom k₃m = hoHom p₁₂ ≫ hoHom km →
    hoHom h₁ ≫ hoHom k₁a = hoHom p₀ → hoHom h₁ ≫ hoHom k₁m = hoHom p₁₂ ≫ hoHom ef →
    hoHom h₂ ≫ hoHom kc = hoHom p₁₂ ≫ hoHom kc → hoHom h₂ ≫ hoHom km = hoHom p₀₂ ≫ hoHom ρM →
    hoHom h₁ ≫ hoHom ρN = hoHom h₂ ≫ hoHom ef

/-- The forgetful `RMod_A(C) → C` is `A`-linear for the coCartesian transports that every action
`T` of `Θ(C^⊗, A)` carries: there are transports `Hf`, `Hs`, `Ha` of `T` meeting the premises of
`forget_aLinear`, and for them the two routes `c ⊗ θ(M) ⊗ A → θ(c ⊳ M)` agree in `h(C^⊗)`. Fails
if the `C`-linear structure is not required to be compatible with the right `A`-action (the twist
`M(G, ε)` of `Vec_{ℤ/2 × ℤ/2}` meets every other field).
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
theorem RightModuleFunctor.exists_aLinearSquare {𝒦 : Set SSet.{u}} (Θ : RightModuleFunctor 𝒦)
    (X : MonoidalAlgebraPair 𝒦) (T : LeftTensorAction (Θ.obj X).q) :
    ∃ Hf Hs Ha, IsCocartesianTransportOver (Θ.obj X).q (lmEdge (LM.inertA 0)) T.pair
        (fst _ _ ≫ pullback.fst _ _) Hf ∧
      IsCocartesianTransportOver (Θ.obj X).q (lmEdge LM.inertM) T.pair
        (snd _ _ ≫ pullback.fst _ _) Hs ∧
      IsCocartesianTransportOver (Θ.obj X).q (lmEdge (LM.act 1)) T.pair
        (T.act ≫ pullback.fst _ _) Ha ∧ Θ.ALinearSquare X T Hf Hs Ha := by
  obtain ⟨Hf, hf⟩ := T.transport_fst
  obtain ⟨Hs, hs⟩ := T.transport_snd
  obtain ⟨Ha, ha⟩ := T.transport_act
  exact ⟨Hf, Hs, Ha, hf, hs, ha, Θ.forget_aLinear X T Hf Hs Ha hf hs ha⟩

/-- If `𝒦` contains the empty simplicial set, every `Θ_C(A)` has nonempty module fibre `RMod_A(C)`
(it has an initial object): fails if `RMod_A(C)` is not required to be `𝒦`-cocomplete.
Catalogue: qt-con-the-symmetric-monoidal-functor-theta-c-alg-c-lmod-c-cat-inft. -/
theorem LeftModuleFunctor.nonempty_module {𝒦 : Set SSet.{u}} {C : SSet.{u}}
    {p : C ⟶ finPointedNerve.{u}} (Θ : LeftModuleFunctor 𝒦 p)
    (h : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ∈ 𝒦)
    (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) :
    Nonempty ((lmModuleFiber (Θ.obj A).q) _⦋0⦌) := by
  obtain ⟨c, -⟩ := Θ.colimitComplete A _ h (Subcomplex.isInitialBot.to _)
  exact ⟨coconeApex c⟩

/-- A right `A`-module has its underlying object in `C` (over `⟨1⟩ ∈ Fin∗`): fails if `RMod_A(C)`
is read at a colour not over `⟨1⟩` or not through `C^⊗ ×_{Fin∗} Assoc^⊗ → C^⊗`.
Catalogue: qt-con-the-symmetric-monoidal-functor-theta-c-alg-c-lmod-c-cat-inft. -/
theorem rightModuleForget_over {C : SSet.{u}} {p : C ⟶ finPointedNerve.{u}}
    {A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌} (M : (rightModulesOver p A) _⦋0⦌) :
    p.app _ (rightModuleForget M) = finStarVertex 1 := by
  rw [rightModuleForget, ← FunctorToTypes.comp, pullback.condition]
  change assProj.app _ ((relativeFunctorSpace.toHom _ ≫ pullback.snd p assProj).app _ _) = _
  rw [moritaToHom_comp]
  rfl

/-- The forgetful `Θ_C(A) → (C^⊗ ×_{Fin∗} Assoc^⊗) ×_{Assoc^⊗} LM^⊗` is `C`-linear on action
edges: a coCartesian edge `e` of `Θ_C(A)` ending at a module vertex `M` goes to a coCartesian edge
of `C` acting on itself, over the same edge `q(e)` of `LM^⊗`, ending at `θ(M)` in `C`. Fails if
the forgetful functor is not required to preserve coCartesian edges. This tests only that the
forgetful functor is `C`-linear for some `C`-module structure on `RMod_A(C)`, not its
compatibility with the right `A`-action (`LeftModuleFunctor.exists_aLinearSquare`), so the twist
`M(G, ε)` of `Vec_{ℤ/2 × ℤ/2}` also passes it.
Catalogue: qt-con-the-symmetric-monoidal-functor-theta-c-alg-c-lmod-c-cat-inft. -/
theorem LeftModuleFunctor.forget_isCocartesianEdge {𝒦 : Set SSet.{u}} {C : SSet.{u}}
    {p : C ⟶ finPointedNerve.{u}} (Θ : LeftModuleFunctor 𝒦 p)
    (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) (e : (Θ.obj A).total _⦋1⦌)
    (he : IsCocartesianEdge (Θ.obj A).q e) (M : (lmModuleFiber (Θ.obj A).q) _⦋0⦌)
    (hM : (Θ.obj A).total.δ 0 e =
      (pullback.fst _ _ : lmModuleFiber (Θ.obj A).q ⟶ _).app _ M) :
    IsCocartesianEdge (pullback.snd (pullback.snd p assProj) lmToAss) ((Θ.forget A).app _ e) ∧
      (pullback.snd (pullback.snd p assProj) lmToAss).app _ ((Θ.forget A).app _ e) =
        (Θ.obj A).q.app _ e ∧
      (pullback.fst p assProj).app _ ((pullback.fst _ lmToAss).app _
        ((pullback (pullback.snd p assProj) lmToAss).δ 0 ((Θ.forget A).app _ e))) =
        rightModuleForget ((Θ.obj A).toModule.app _ M) := by
  refine ⟨Θ.forget_cocart A e he, ?_, ?_⟩
  · rw [← NatTrans.comp_app_apply, Θ.forget_over]
  · rw [← δ_naturality_apply, hM, Θ.forget_module]

/-- The `A`-linearity square of `LeftModuleFunctor.forget_aLinear` for the action `T` and
the transports `Hf`, `Hs`, `Ha`. -/
def LeftModuleFunctor.ALinearSquare {𝒦 : Set SSet.{u}} {C : SSet.{u}}
    {p : C ⟶ finPointedNerve.{u}} (Θ : LeftModuleFunctor 𝒦 p)
    (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) (T : LeftTensorAction (Θ.obj A).q)
    (Hf Hs Ha : (lmAlgebraFiber (Θ.obj A).q ⊗ lmModuleFiber (Θ.obj A).q) ⊗ Δ[1] ⟶
      (Θ.obj A).total) : Prop :=
  ∀ (c : (lmAlgebraFiber (Θ.obj A).q) _⦋0⦌) (M : (lmModuleFiber (Θ.obj A).q) _⦋0⦌),
    let cM : (lmAlgebraFiber (Θ.obj A).q ⊗ lmModuleFiber (Θ.obj A).q) _⦋0⦌ := (c, M)
    let rm (M' : (lmModuleFiber (Θ.obj A).q) _⦋0⦌) : lmNerve.{u} ⟶ pullback p assProj :=
      relativeFunctorSpace.toHom ((edgePreservingFunctors rmToAss (pullback.snd p assProj)
        (IsInertOver lmProj) (IsInertOver (pullback.snd p assProj ≫ assProj))).ι.app _
          ((pullback.fst _ _ : rightModulesOver p A ⟶ _).app _ ((Θ.obj A).toModule.app _ M')))
    let tr (H : (lmAlgebraFiber (Θ.obj A).q ⊗ lmModuleFiber (Θ.obj A).q) ⊗ Δ[1] ⟶
        (Θ.obj A).total) : (pullback p assProj) _⦋1⦌ :=
      (Θ.forget A ≫ pullback.fst _ _).app _ (yonedaEquiv (lift (const cM) (𝟙 Δ[1]) ≫ H))
    let P := (Θ.forget A ≫ pullback.fst _ _).app _ (T.pair.app _ cM)
    let N := T.act.app _ cM
    ∀ (w a x₁ x₃ y m c₀ : (pullback p assProj) _⦋0⦌) (p₀ : Edge w a) (p₁₂ h₂ : Edge w P)
      (p₀₂ : Edge w x₃) (h₁ : Edge w x₁) (k₁a : Edge x₁ a) (k₁m ρN : Edge x₁ y)
      (k₃a : Edge x₃ a) (k₃m ρM : Edge x₃ m) (kc : Edge P c₀) (km : Edge P m) (ef : Edge P y)
      (g₀ : Ass.Hom 3 1) (g₁₂ g₀₂ g₁ g₂ : Ass.Hom 3 2),
    k₁a.edge = (rm N).app _ (lmEdge (LM.inertA 0)) → k₁m.edge = (rm N).app _ (lmEdge LM.inertM) →
    ρN.edge = (rm N).app _ (lmEdge (LM.act 1)) → k₃a.edge = (rm M).app _ (lmEdge (LM.inertA 0)) →
    k₃m.edge = (rm M).app _ (lmEdge LM.inertM) → ρM.edge = (rm M).app _ (lmEdge (LM.act 1)) →
    kc.edge = tr Hf → km.edge = tr Hs → ef.edge = tr Ha →
    g₀.fibre = ![[0]] → g₁₂.fibre = ![[1], [2]] → g₀₂.fibre = ![[0], [2]] →
    g₁.fibre = ![[0], [1, 2]] → g₂.fibre = ![[1], [2, 0]] →
    (pullback.snd p assProj).app _ p₀.edge = assEdge g₀ →
      IsCocartesianEdge (pullback.snd p assProj) p₀.edge →
    (pullback.snd p assProj).app _ p₁₂.edge = assEdge g₁₂ →
      IsCocartesianEdge (pullback.snd p assProj) p₁₂.edge →
    (pullback.snd p assProj).app _ p₀₂.edge = assEdge g₀₂ →
      IsCocartesianEdge (pullback.snd p assProj) p₀₂.edge →
    (pullback.snd p assProj).app _ h₁.edge = assEdge g₁ →
      (pullback.snd p assProj).app _ h₂.edge = assEdge g₂ →
    hoHom p₀₂ ≫ hoHom k₃a = hoHom p₀ → hoHom p₀₂ ≫ hoHom k₃m = hoHom p₁₂ ≫ hoHom km →
    hoHom h₁ ≫ hoHom k₁a = hoHom p₀ → hoHom h₁ ≫ hoHom k₁m = hoHom p₁₂ ≫ hoHom ef →
    hoHom h₂ ≫ hoHom kc = hoHom p₁₂ ≫ hoHom kc → hoHom h₂ ≫ hoHom km = hoHom p₀₂ ≫ hoHom ρM →
    hoHom h₁ ≫ hoHom ρN = hoHom h₂ ≫ hoHom ef

/-- The forgetful `RMod_A(C) → C` of `Θ_C(A)` is `A`-linear for the coCartesian transports that
every action `T` carries: there are transports `Hf`, `Hs`, `Ha` of `T` meeting the premises of
`forget_aLinear`, and for them the two routes `c ⊗ θ(M) ⊗ A → θ(c ⊳ M)` agree in
`h(C^⊗ ×_{Fin∗} Assoc^⊗)`. Fails if the `C`-linear structure is not required to be compatible with
the right `A`-action (the twist `M(G, ε)` of `Vec_{ℤ/2 × ℤ/2}` meets every other field).
Catalogue: qt-con-the-symmetric-monoidal-functor-theta-c-alg-c-lmod-c-cat-inft. -/
theorem LeftModuleFunctor.exists_aLinearSquare {𝒦 : Set SSet.{u}} {C : SSet.{u}}
    {p : C ⟶ finPointedNerve.{u}} (Θ : LeftModuleFunctor 𝒦 p)
    (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) (T : LeftTensorAction (Θ.obj A).q) :
    ∃ Hf Hs Ha, IsCocartesianTransportOver (Θ.obj A).q (lmEdge (LM.inertA 0)) T.pair
        (fst _ _ ≫ pullback.fst _ _) Hf ∧
      IsCocartesianTransportOver (Θ.obj A).q (lmEdge LM.inertM) T.pair
        (snd _ _ ≫ pullback.fst _ _) Hs ∧
      IsCocartesianTransportOver (Θ.obj A).q (lmEdge (LM.act 1)) T.pair
        (T.act ≫ pullback.fst _ _) Ha ∧ Θ.ALinearSquare A T Hf Hs Ha := by
  obtain ⟨Hf, hf⟩ := T.transport_fst
  obtain ⟨Hs, hs⟩ := T.transport_snd
  obtain ⟨Ha, ha⟩ := T.transport_act
  exact ⟨Hf, Hs, Ha, hf, hs, ha, Θ.forget_aLinear A T Hf Hs Ha hf hs ha⟩

/-- The map `Alg(T) → Fun(Assoc^⊗, C) × Fun(Assoc^⊗, D)` whose fibres are the `χ(A, B)`. -/
abbrev pairingMap {T C D : SSet.{u}} (qT : T ⟶ assNerve.{u}) (l₁ : T ⟶ C) (l₂ : T ⟶ D) :
    (assocAlgebras qT : SSet.{u}) ⟶ (ihom assNerve.{u}).obj C ⊗ (ihom assNerve.{u}).obj D :=
  (assocAlgebras qT).ι ≫ pullback.fst _ _ ≫
    lift ((ihom assNerve.{u}).map l₁) ((ihom assNerve.{u}).map l₂)

/-- The functor `Assoc^⊗ → C^⊗` underlying an algebra, as a vertex of `Fun`. -/
abbrev algFun {C : SSet.{u}} {q : C ⟶ assNerve.{u}} (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    ((ihom assNerve.{u}).obj C) _⦋0⦌ :=
  ((assocAlgebras q).ι ≫ pullback.fst _ _).app _ A

/-- A vertex of `χ(A, B)` lies over `(A, B)`. -/
theorem algebraPairings_over {T C D : SSet.{u}} {qT : T ⟶ assNerve.{u}} {qC : C ⟶ assNerve.{u}}
    {qD : D ⟶ assNerve.{u}} {l₁ : T ⟶ C} {l₂ : T ⟶ D} {h₁ : l₁ ≫ qC = qT} {h₂ : l₂ ≫ qD = qT}
    {A : (assocAlgebras qC : SSet.{u}) _⦋0⦌} {B : (assocAlgebras qD : SSet.{u}) _⦋0⦌}
    (v : (algebraPairings qT qC qD l₁ l₂ h₁ h₂ A B) _⦋0⦌) :
    (pairingMap qT l₁ l₂).app _ ((pullback.fst (pairingMap qT l₁ l₂)
      (const (X := Δ[0]) ((algFun A, algFun B) :
        ((ihom assNerve.{u}).obj C ⊗ (ihom assNerve.{u}).obj D) _⦋0⦌))).app _ v) =
      (algFun A, algFun B) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := pairingMap qT l₁ l₂)
    (g := const (X := Δ[0]) ((algFun A, algFun B) : ((ihom assNerve.{u}).obj C ⊗
      (ihom assNerve.{u}).obj D) _⦋0⦌))) (op ⦋0⦌)) v).trans
    (by
      show ((ihom assNerve.{u}).obj C ⊗ (ihom assNerve.{u}).obj D).map
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (algFun A, algFun B) = (algFun A, algFun B)
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
      rfl)

/-- For the diagonal pairing `C ← C → C`, `χ(A, B)` is empty unless `A` and `B` have the same
underlying functor: fails if `χ(A, B)` forgets one of `A`, `B`.
Catalogue: qt-con-functor-classifying-algebra-object-pairings-in-twarr-c. -/
theorem algebraPairings_diagonal {C : SSet.{u}} {q : C ⟶ assNerve.{u}}
    {A B : (assocAlgebras q : SSet.{u}) _⦋0⦌}
    (v : (algebraPairings q q q (𝟙 C) (𝟙 C) (Category.id_comp q) (Category.id_comp q) A B) _⦋0⦌) :
    algFun A = algFun B :=
  (congrArg Prod.fst (algebraPairings_over v)).symm.trans
    (congrArg Prod.snd (algebraPairings_over v))

/-- For the diagonal pairing, `χ(A, A)` is nonempty: `A` itself pairs with `A`. Fails if `χ` is
taken over the wrong legs or over non-algebras.
Catalogue: qt-con-functor-classifying-algebra-object-pairings-in-twarr-c. -/
theorem algebraPairings_diagonal_nonempty {C : SSet.{u}} {q : C ⟶ assNerve.{u}}
    (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    Nonempty ((algebraPairings q q q (𝟙 C) (𝟙 C) (Category.id_comp q) (Category.id_comp q)
      A A) _⦋0⦌) := by
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm A) (𝟙 _) ?_)⟩
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Category.id_comp]
  erw [yonedaEquiv_const]
  simp only [CategoryTheory.Functor.map_id]
  rfl

end SSet

namespace CategoryTheory

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- A functor to `Type` with an empty value has no pointing (`𝟙 = PUnit` must map into it).
Catalogue: qt-def-pointing-in-a-higher-morita-theory. -/
theorem Pointing.nonempty_obj {J : Type*} [Category J] {F : J ⥤ Type v} (p : Pointing F) (j : J) :
    Nonempty (F.obj j) :=
  ⟨p.app j PUnit.unit⟩

/-- The canonical pointing of a `Disc`-algebra at the empty disc is the unit `𝟙 ≅ A(∅)`.
Catalogue: qt-def-pointing-in-a-higher-morita-theory. -/
theorem IsotopyDiscAlgebra.pointing_app_self {n : ℕ} {D : Type*} [Category D]
    [∀ X Y : D, TopologicalSpace (X ⟶ Y)] {U : D ⥤ SmoothMfld n} (A : IsotopyDiscAlgebra U C)
    {X : D}
    (hX : IsEmpty (U.obj X).carrier) (h : IsInitial X) :
    (A.pointing hX h : Pointing A.toFunctor).app X = A.unit X hX := by
  show A.unit X hX ≫ A.toFunctor.map (h.to X) = _
  rw [h.hom_ext (h.to X) (𝟙 X), Functor.map_id, Category.comp_id]

end CategoryTheory

open CategoryTheory MonoidalCategory

noncomputable section

open Limits Simplicial Opposite SSet CartesianMonoidalCategory

namespace MoritaDegenerate

section Arrows
variable {D : Type} [Category.{0} D]

theorem arrow_conj {X Y X' Y' : D} (f : X ⟶ Y) (p : X' = X) (q : Y = Y') :
    Arrow.mk (eqToHom p ≫ f ≫ eqToHom q) = Arrow.mk f := by
  subst p q; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

theorem arrow_comp {X₀ X₁ X₂ Y₀ Y₁ Y₂ : D} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (u : Y₀ ⟶ Y₁)
    (v : Y₁ ⟶ Y₂) (hf : Arrow.mk f = Arrow.mk u) (hg : Arrow.mk g = Arrow.mk v) :
    Arrow.mk (f ≫ g) = Arrow.mk (u ≫ v) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
  obtain ⟨_, rfl, h₂⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h h₂
  rw [h, h₂]

theorem arrow_map {E : Type} [Category.{0} E] (P : D ⥤ E) {X Y X' Y' : D} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) : Arrow.mk (P.map f) = Arrow.mk (P.map g) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

theorem arrow_eq {X Y : D} {f g : X ⟶ Y} (h : Arrow.mk f = Arrow.mk g) : f = g :=
  (Arrow.mk_inj _ _).1 h

end Arrows

/-- `f : x ⟶ y` is coCartesian for `P` in the strong (1-categorical) sense. -/
def IsStrongCocart {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E) {x y : D}
    (f : x ⟶ y) : Prop :=
  ∀ {z : D} (g : x ⟶ z) (β : P.obj y ⟶ P.obj z), P.map f ≫ β = P.map g →
    ∃! h : y ⟶ z, f ≫ h = g ∧ P.map h = β

theorem IsStrongCocart.of_arrow {D E : Type} [Category.{0} D] [Category.{0} E] {P : D ⥤ E}
    {x y x' y' : D} {f : x ⟶ y} {f' : x' ⟶ y'} (hf : IsStrongCocart P f)
    (h : Arrow.mk f' = Arrow.mk f) : IsStrongCocart P f' := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h; exact hf

section Horn
variable {D E : Type} [Category.{0} D] [Category.{0} E] {n : ℕ}

/-- The simplex of `Λ[n+2, 0]` given by `g`, which misses a vertex `j ≠ 0`. -/
def hs {d : ℕ} (g : ⦋d⦌ ⟶ ⦋n + 2⦌) (h : ∃ j, j ≠ 0 ∧ ∀ k, g.toOrderHom k ≠ j) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌ :=
  ⟨stdSimplex.objMk g.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j, hj, hk⟩ := h
    exact ⟨j, hj, fun ⟨k, hk'⟩ => hk k hk'⟩⟩

variable (σ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve D)

/-- The arrow `k → k'` of `σ` on a horn simplex `t`. -/
def ar {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k') :
    Arrow D :=
  Arrow.mk ((σ.app _ t).map (homOfLE h))

theorem ar_map {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (g : ⦋d'⦌ ⟶ ⦋d⦌)
    (k k' : Fin (d' + 1)) (h : k ≤ k') :
    ar σ ((Λ[n + 2, 0] : SSet.{0}).map g.op t) k k' h =
      ar σ t (g.toOrderHom k) (g.toOrderHom k') (g.toOrderHom.monotone h) := by
  unfold ar; rw [NatTrans.naturality_apply]; rfl

theorem ar_eq_of {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌)
    (t' : (Λ[n + 2, 0] : SSet.{0}) _⦋d'⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (l l' : Fin (d' + 1)) (h' : l ≤ l') (e₁ : t.1 k = t'.1 l) (e₂ : t.1 k' = t'.1 l') :
    ar σ t k k' h = ar σ t' l l' h' := by
  have h₁ := ar_map σ t (SimplexCategory.mkOfLe k k' h) 0 1 (Fin.zero_le _)
  have h₂ := ar_map σ t' (SimplexCategory.mkOfLe l l' h') 0 1 (Fin.zero_le _)
  have he : (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t =
      (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe l l' h').op t' :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exacts [e₁, e₂])
  rw [he] at h₁
  exact h₂.symm.trans h₁ |>.symm

theorem one_ne_zero' : (1 : Fin (n + 3)) ≠ 0 := fun h => by
  simpa only [Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.zero_mod, one_ne_zero] using congrArg Fin.val h

theorem two_ne_zero' : (2 : Fin (n + 3)) ≠ 0 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, OfNat.ofNat_ne_zero] at this

theorem one_ne_two' : (1 : Fin (n + 3)) ≠ 2 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, OfNat.one_ne_ofNat] at this

/-- A vertex `j ≠ 0` of `Λ[n+2, 0]` different from `a` and `b`, when `a ≠ 1`. -/
def jOf (b : Fin (n + 3)) : Fin (n + 3) := if b = 1 then 2 else 1

theorem jOf_ne_zero (b : Fin (n + 3)) : jOf b ≠ 0 := by
  unfold jOf; split_ifs; exacts [two_ne_zero', one_ne_zero']

theorem jOf_ne (b : Fin (n + 3)) : jOf b ≠ b := by
  unfold jOf; split_ifs with h
  · rw [h]; exact one_ne_two'.symm
  · exact Ne.symm h

/-- The vertex `a` of the horn. -/
def vtx (a : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ a) ⟨jOf a, jOf_ne_zero a, fun _ => (jOf_ne a).symm⟩

/-- The object of `σ` at the vertex `a`. -/
def V (a : Fin (n + 3)) : D := (σ.app _ (vtx a)).obj 0

theorem obj_eq {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k : Fin (d + 1)) :
    (σ.app _ t).obj k = V σ (t.1 k) :=
  congrArg Arrow.left (ar_eq_of σ t (vtx (t.1 k)) k k le_rfl 0 0 le_rfl rfl rfl)

/-- The edge `a → b` of the horn. -/
def edg (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe a b hab) (by
    obtain ⟨j, h0, ha, hb⟩ := hm
    exact ⟨j, h0, fun k => by fin_cases k; exacts [ha.symm, hb.symm]⟩)

/-- The morphism `V a ⟶ V b` of `σ` on the edge `a → b`. -/
def A (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) : V σ a ⟶ V σ b :=
  eqToHom (obj_eq σ (edg a b hab hm) 0).symm ≫
    (σ.app _ (edg a b hab hm)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq σ (edg a b hab hm) 1)

theorem ar_eq_A {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (hm : ∃ j, j ≠ 0 ∧ j ≠ t.1 k ∧ j ≠ t.1 k') :
    ar σ t k k' h = Arrow.mk (A σ (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 h) hm) := by
  exact (ar_eq_of σ t _ k k' h 0 1 (Fin.zero_le 1) rfl rfl).trans (arrow_conj _ _ _).symm

theorem A_self (a : Fin (n + 3)) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ a) :
    A σ a a le_rfl hm = 𝟙 _ := by
  refine arrow_eq ?_
  exact (ar_eq_A σ (vtx a) 0 0 le_rfl hm).symm.trans
    (congrArg Arrow.mk ((σ.app _ (vtx a)).map_id 0))

theorem A_comp (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (n + 3))
    (h0 : j ≠ 0) (ha : j ≠ a) (hb : j ≠ b) (hc : j ≠ c) :
    A σ a b hab ⟨j, h0, ha, hb⟩ ≫ A σ b c hbc ⟨j, h0, hb, hc⟩ =
      A σ a c (hab.trans hbc) ⟨j, h0, ha, hc⟩ := by
  let T := hs (SimplexCategory.mkOfLeComp a b c hab hbc) ⟨j, h0, fun k => by
    fin_cases k; exacts [ha.symm, hb.symm, hc.symm]⟩
  have h01 := ar_eq_A σ T 0 1 (by decide) ⟨j, h0, ha, hb⟩
  have h12 := ar_eq_A σ T 1 2 (by decide) ⟨j, h0, hb, hc⟩
  have h02 := ar_eq_A σ T 0 2 (by decide) ⟨j, h0, ha, hc⟩
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ h01.symm h12.symm).trans
    (((congrArg Arrow.mk ((σ.app _ T).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).symm).trans h02)

theorem jOf_ne_of {a b : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ b) : jOf b ≠ a := by
  unfold jOf; split_ifs with hb
  · subst hb
    intro h
    have h₁ : a.val ≤ 1 := by simpa only [Fin.le_iff_val_le_val, Fin.coe_ofNat_eq_mod,
        Nat.one_mod] using hab
    have h₂ : a.val ≠ 1 := fun h' => ha (Fin.ext (by simpa only [Fin.coe_ofNat_eq_mod,
        Nat.one_mod] using h'))
    have h₃ := congrArg Fin.val h
    rw [Fin.val_two] at h₃
    omega
  · exact Ne.symm ha

theorem eq_zero_of_le_one {a : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ 1) : a = 0 := by
  have h₁ : a.val ≤ 1 := by simpa only [Fin.le_iff_val_le_val, Fin.coe_ofNat_eq_mod,
      Nat.one_mod] using hab
  have h₂ : a.val ≠ 1 := fun h' => ha (Fin.ext (by simpa only [Fin.coe_ofNat_eq_mod,
      Nat.one_mod] using h'))
  exact Fin.ext (by rw [Fin.val_zero]; omega)

end Horn

section Lift
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

/-- A strongly `P`-coCartesian morphism gives a `N(P)`-coCartesian edge of the nerve. -/
theorem isCocartesianEdge_nerveMap {x y : D} (f : x ⟶ y) (hf : IsStrongCocart P f) :
    IsCocartesianEdge (nerveMap P) (ComposableArrows.mk₁ f : (nerve D) _⦋1⦌) := by
  intro n σ τ hσ sq
  obtain ⟨G, rfl⟩ := yonedaEquiv.symm.surjective τ
  have hP : ∀ {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k'),
      Arrow.mk (P.map (ar σ t k k' h).hom) =
        Arrow.mk (G.map (homOfLE (stdSimplex.monotone_apply t.1 h))) := fun t k k' h =>
    congrArg (fun φ => Arrow.mk ((φ.app _ t : ComposableArrows E _).map (homOfLE h))) sq.w
  have PV : ∀ a, P.obj (V σ a) = G.obj a := fun a =>
    congrArg Arrow.left (hP (vtx a) 0 0 le_rfl)
  have hPA : ∀ a b hab hm, Arrow.mk (P.map (A σ a b hab hm)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab hm
    exact (arrow_map P (ar_eq_A σ (edg a b hab hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (hP (edg a b hab hm) 0 1 (Fin.zero_le 1))
  have hm01 : ∃ j, j ≠ 0 ∧ j ≠ (0 : Fin (n + 3)) ∧ j ≠ 1 :=
    ⟨2, two_ne_zero', two_ne_zero', one_ne_two'.symm⟩
  have hA01 : IsStrongCocart P (A σ 0 1 (Fin.zero_le 1) hm01) := by
    refine hf.of_arrow ((ar_eq_A σ (edg 0 1 (Fin.zero_le 1) hm01) 0 1 (Fin.zero_le 1)
      hm01).symm.trans ?_)
    have he : horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega)) = edg 0 1 (Fin.zero_le 1) hm01 :=
      Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i <;> rfl)
    unfold ar
    rw [← he, hσ]
    rfl
  let β : ∀ b, (1 : Fin (n + 3)) ≤ b → (P.obj (V σ 1) ⟶ P.obj (V σ b)) := fun b hb =>
    eqToHom (PV 1) ≫ G.map (homOfLE hb) ≫ eqToHom (PV b).symm
  have hmb : ∀ b : Fin (n + 3), ∃ j, j ≠ 0 ∧ j ≠ (0 : Fin (n + 3)) ∧ j ≠ b := fun b =>
    ⟨jOf b, jOf_ne_zero b, jOf_ne_zero b, jOf_ne b⟩
  have hex : ∀ b (hb : (1 : Fin (n + 3)) ≤ b), ∃! h : V σ 1 ⟶ V σ b,
      A σ 0 1 (Fin.zero_le 1) hm01 ≫ h = A σ 0 b (Fin.zero_le b) (hmb b) ∧
        P.map h = β b hb := by
    intro b hb
    refine hA01 _ _ (arrow_eq ?_)
    refine (arrow_comp _ _ _ _ (hPA _ _ _ _) (arrow_conj _ _ _)).trans ?_
    refine Eq.trans ?_ (hPA _ _ _ _).symm
    exact congrArg Arrow.mk (G.map_comp _ _).symm
  choose H hH using hex
  let L : ∀ a b : Fin (n + 3), a ≤ b → (V σ a ⟶ V σ b) := fun a b hab =>
    if ha : a = 1 then eqToHom (congrArg (V σ) ha) ≫ H b (ha ▸ hab) ≫ 𝟙 _
    else A σ a b hab ⟨jOf b, jOf_ne_zero b, jOf_ne_of ha hab, jOf_ne b⟩
  have L1 : ∀ b hb, L 1 b hb = H b hb := fun b hb => by
    simp only [L, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have L2 : ∀ a b hab (ha : a ≠ 1), L a b hab =
      A σ a b hab ⟨jOf b, jOf_ne_zero b, jOf_ne_of ha hab, jOf_ne b⟩ := fun a b hab ha => by
    simp only [L, dif_neg ha]
  have LA : ∀ a b hab (j : Fin (n + 3)) (hj0 : j ≠ 0) (hja : j ≠ a) (hjb : j ≠ b),
      L a b hab = A σ a b hab ⟨j, hj0, hja, hjb⟩ := by
    intro a b hab j hj0 hja hjb
    by_cases ha : a = 1
    · subst ha
      rw [L1]
      refine ((hH b hab).2 _ ⟨A_comp σ 0 1 b (Fin.zero_le 1) hab j hj0 hj0 hja hjb,
        arrow_eq ((hPA _ _ _ _).trans (arrow_conj _ _ _).symm)⟩).symm
    · rw [L2 a b hab ha]
  have PL : ∀ a b hab, Arrow.mk (P.map (L a b hab)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab
    by_cases ha : a = 1
    · subst ha
      rw [L1, (hH b hab).1.2, arrow_conj]
    · rw [L2 a b hab ha]; exact hPA _ _ _ _
  have key0 : ∀ b c (hbc : b ≤ c), A σ 0 b (Fin.zero_le b) (hmb b) ≫ L b c hbc =
      A σ 0 c (Fin.zero_le c) (hmb c) := by
    intro b c hbc
    by_cases hb : b = 1
    · subst hb
      rw [L1]; exact (hH c hbc).1.1
    · rw [L2 b c hbc hb]
      exact A_comp σ 0 b c _ hbc (jOf c) (jOf_ne_zero c) (jOf_ne_zero c) (jOf_ne_of hb hbc)
        (jOf_ne c)
  let l : ComposableArrows D (n + 2) :=
    { obj := V σ
      map := fun {a b} φ => L a b (leOfHom φ)
      map_id := fun a => by
        by_cases ha : a = 1
        · subst ha
          rw [L1]
          refine ((hH 1 le_rfl).2 _ ⟨Category.comp_id _, ?_⟩).symm
          simp only [β]
          erw [G.map_id]
          simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
        · rw [L2 a a le_rfl ha]; exact A_self σ a _
      map_comp := fun {a b c} φ ψ => by
        have hab := leOfHom φ
        have hbc := leOfHom ψ
        by_cases ha : a = 1
        · subst ha
          rw [L1, L1]
          refine ((hH c _).2 _ ⟨?_, ?_⟩).symm
          · rw [← Category.assoc, (hH b hab).1.1]; exact key0 b c hbc
          · refine arrow_eq ?_
            rw [Functor.map_comp]
            refine (arrow_comp _ _ (G.map (homOfLE hab)) _ ?_ (PL b c hbc)).trans ?_
            · rw [← L1 b hab]; exact PL 1 b hab
            · exact (congrArg Arrow.mk (G.map_comp _ _).symm).trans (arrow_conj _ _ _).symm
        · by_cases hb : b = 1
          · subst hb
            obtain rfl := eq_zero_of_le_one ha hab
            rw [L2 0 c _ ha, L2 0 1 _ ha, L1]
            exact (hH c hbc).1.1.symm
          · rw [L2 a b hab ha, L2 b c hbc hb, L2 a c _ ha]
            exact (A_comp σ a b c hab hbc (jOf c) (jOf_ne_zero c) (jOf_ne_of ha (hab.trans hbc))
              (jOf_ne_of hb hbc) (jOf_ne c)).symm }
  refine CommSq.HasLift.mk'
    (CommSq.LiftStruct.mk ((SSet.yonedaEquiv (X := nerve D) (n := ⦋n + 2⦌)).symm l) ?_ ?_)
  · ext m t
    induction m using Opposite.rec with | op m => ?_
    obtain ⟨d⟩ := m
    obtain ⟨j, hj0, hj⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    show (_ : ComposableArrows D d) = _
    refine CategoryTheory.Functor.ext (fun k => (obj_eq σ t k).symm) (fun k k' φ => ?_)
    have hjk : ∀ k, j ≠ t.1 k := fun k h => hj ⟨k, h.symm⟩
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 ((congrArg Arrow.mk
      (LA (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 (leOfHom φ)) j hj0 (hjk k)
        (hjk k'))).trans (ar_eq_A σ t k k' (leOfHom φ) ⟨j, hj0, hjk k, hjk k'⟩).symm)
    exact h
  · apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    show (_ : ComposableArrows E (n + 2)) = _
    refine CategoryTheory.Functor.ext (fun a => PV a) (fun a b φ => ?_)
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (PL a b (leOfHom φ))
    exact h

end Lift

section Transfer

/-- `X ≅ ULift X`, forward. -/
def up (X : SSet.{0}) : X ⟶ uliftFunctor.{0}.obj X where
  app _ := TypeCat.ofHom ULift.up

/-- `X ≅ ULift X`, backward. -/
def down (X : SSet.{0}) : uliftFunctor.{0}.obj X ⟶ X where
  app _ := TypeCat.ofHom ULift.down

theorem up_down (X : SSet.{0}) : up X ≫ down X = 𝟙 X := rfl

theorem down_up (X : SSet.{0}) : down X ≫ up X = 𝟙 _ := rfl

theorem isCocartesianEdge_comp_up {X Y : SSet.{0}} (p : X ⟶ Y) (e : X _⦋1⦌)
    (h : IsCocartesianEdge p e) : IsCocartesianEdge (p ≫ up Y) e := by
  intro n σ τ he sq
  have w : σ ≫ p = Λ[n + 2, 0].ι ≫ τ ≫ down Y := by
    rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, up_down, Category.comp_id]
  obtain ⟨⟨l⟩⟩ := h n σ (τ ≫ down Y) he ⟨w⟩
  exact CommSq.HasLift.mk' (CommSq.LiftStruct.mk l.l l.fac_left (by
    rw [← Category.assoc, l.fac_right, Category.assoc, down_up, Category.comp_id]))

end Transfer

section NerveExt
variable {D : Type} [Category.{0} D]

/-- Maps into a nerve agreeing on edges are equal. -/
theorem nerve_hom_ext {X : SSet.{0}} {f g : X ⟶ nerve D}
    (h : ∀ e : X _⦋1⦌, f.app _ e = g.app _ e) : f = g := by
  have h0 : ∀ v : X _⦋0⦌, f.app _ v = g.app _ v := fun v => by
    have := congrArg ((nerve D).δ 0) (h (X.σ 0 v))
    simp only [SimplicialObject.δ] at this
    rwa [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← SimplicialObject.δ,
      show (0 : Fin 2) = Fin.castSucc 0 from rfl, SSet.δ_comp_σ_self_apply] at this
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ m => ?_
  apply (Nerve.strictSegal D).spineInjective
  cases m with
  | zero =>
    exact Path.ext₀ (congrArg (fun y => ((Nerve.strictSegal D).spineEquiv 0 y).vertex 0) (h0 x))
  | succ m =>
    refine Path.ext' fun i => ?_
    change (nerve D).map _ (f.app _ x) = (nerve D).map _ (g.app _ x)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact h _

/-- Maps `Δ[m] ⟶ N(D)` agreeing on a subcomplex containing the spine are equal. -/
theorem nerve_simplex_ext {m : ℕ} {f g : Δ[m] ⟶ nerve D} (S : (Δ[m] : SSet.{0}).Subcomplex)
    (hS : ∀ i : Fin m, stdSimplex.objMk (SimplexCategory.mkOfSucc i).toOrderHom ∈ S.obj _)
    (hS0 : stdSimplex.obj₀Equiv.symm 0 ∈ S.obj (op ⦋0⦌)) (h : S.ι ≫ f = S.ι ≫ g) : f = g := by
  have key : ∀ {d : ℕ} (t : Δ[m] _⦋d⦌), t ∈ S.obj _ → f.app _ t = g.app _ t := fun t ht =>
    congrArg (fun φ => φ.app _ ⟨t, ht⟩) h
  apply SSet.yonedaEquiv.injective
  apply (Nerve.strictSegal D).spineInjective
  cases m with
  | zero =>
    refine Path.ext₀ ?_
    show (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (f.app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) =
      (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (g.app _ (SSet.yonedaEquiv (𝟙 Δ[0])))
    refine congrArg _ (key _ ?_)
    convert hS0 using 1
    exact stdSimplex.obj₀Equiv.injective (Fin.ext (by simp only [Nat.reduceAdd,
        stdSimplex.obj₀Equiv_apply, Fin.isValue, Fin.val_eq_zero, stdSimplex.obj₀Equiv_symm_apply]))
  | succ m =>
    refine Path.ext' fun i => ?_
    show (nerve D).map (SimplexCategory.mkOfSucc i).op (f.app _ (SSet.yonedaEquiv (𝟙 _))) =
      (nerve D).map (SimplexCategory.mkOfSucc i).op (g.app _ (SSet.yonedaEquiv (𝟙 _)))
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact key _ (hS i)

end NerveExt

section Inner

theorem vertex_mem_horn {n : ℕ} (i j : Fin (n + 3)) :
    stdSimplex.obj₀Equiv.symm j ∈ (horn.{0} (n + 2) i).obj (op ⦋0⦌) := by
  rw [mem_horn_iff_notMem_range]
  have : ∃ k : Fin (n + 3), k ≠ i ∧ k ≠ j := by
    by_contra hne
    push Not at hne
    have h0 := hne ⟨0, by omega⟩
    have h1 := hne ⟨1, by omega⟩
    have h2 := hne ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
    omega
  obtain ⟨k, hki, hkj⟩ := this
  refine ⟨k, hki, fun ⟨a, ha⟩ => hkj ?_⟩
  rw [← ha]; rfl

theorem spine_mem_horn {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (j : Fin (n + 2)) :
    stdSimplex.objMk (SimplexCategory.mkOfSucc j).toOrderHom ∈ (horn.{0} (n + 2) i).obj _ := by
  rw [mem_horn_iff_notMem_range]
  have hr : ∀ k, k ∈ Set.range (stdSimplex.objMk.{0} (SimplexCategory.mkOfSucc j).toOrderHom) →
      k = j.castSucc ∨ k = j.succ := by
    rintro k ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_contra hne
  push Not at hne
  have hk : ∀ k : Fin (n + 3), k ≠ i → (k : ℕ) = j ∨ (k : ℕ) = j + 1 := fun k hk => by
    rcases hr k (hne k hk) with h | h <;> simp only [h, Fin.val_castSucc, Nat.left_eq_add,
        one_ne_zero, or_false, Fin.val_succ, Nat.add_eq_left, Nat.add_left_cancel_iff, or_true]
  have hi0 : (0 : ℕ) < i := h0
  have hin : (i : ℕ) < n + 2 := hn
  rcases Nat.lt_or_ge (n + 3) 4 with h | h
  · have a := hk ⟨0, by omega⟩ (fun h => by simp only [Fin.zero_eta, Fin.ext_iff,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod] at h; omega)
    have b := hk ⟨2, by omega⟩ (fun h => by simp only [Fin.ext_iff] at h; omega)
    simp only [Nat.right_eq_add, Nat.add_eq_zero_iff, Fin.val_eq_zero_iff, one_ne_zero, and_false,
        or_false, Nat.reduceEqDiff] at a b; omega
  · by_cases hi1 : (i : ℕ) = 1
    · have a := hk ⟨0, by omega⟩ (fun h => by simp only [Fin.zero_eta, Fin.ext_iff,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod] at h; omega)
      have b := hk ⟨2, by omega⟩ (fun h => by simp only [Fin.ext_iff] at h; omega)
      have c := hk ⟨3, by omega⟩ (fun h => by simp only [Fin.ext_iff] at h; omega)
      simp only [Nat.right_eq_add, Nat.add_eq_zero_iff, Fin.val_eq_zero_iff, one_ne_zero,
          and_false, or_false, Nat.reduceEqDiff] at a b c; omega
    · have a := hk ⟨0, by omega⟩ (fun h => by simp only [Fin.zero_eta, Fin.ext_iff,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod] at h; omega)
      have b := hk ⟨1, by omega⟩ (fun h => by simp only [Fin.mk_one, Fin.ext_iff,
          Fin.coe_ofNat_eq_mod, Nat.one_mod] at h; omega)
      have c := hk ⟨n + 2, by omega⟩ (fun h => by simp only [Fin.ext_iff] at h; omega)
      simp only [Nat.right_eq_add, Nat.add_eq_zero_iff, Fin.val_eq_zero_iff, one_ne_zero,
          and_false, or_false, Nat.reduceEqDiff] at a b c; omega

/-- The nerve of any functor, read in `SSet.{0}` through `ULift`, is an inner fibration. -/
theorem innerFibrations_nerveMap {D E : Type} [Category.{0} D] [Category.{0} E] (F : D ⥤ E) :
    innerFibrations (nerveMap F ≫ up (nerve E)) := by
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨σ', hσ'⟩ := Quasicategory.hornFilling h0 hn σ
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk σ' hσ'.symm ?_)
  have : σ' ≫ nerveMap F = τ ≫ down _ := by
    refine nerve_simplex_ext _ (spine_mem_horn h0 hn) (vertex_mem_horn i 0) ?_
    rw [← Category.assoc, ← hσ', ← Category.assoc, ← sq.w, Category.assoc, Category.assoc,
      up_down, Category.comp_id]
  rw [← Category.assoc, this, Category.assoc, down_up, Category.comp_id]

end Inner

section AssModel

/-- `⟨n⟩` as an object of `Assoc^⊗`. -/
abbrev assObj (n : ℕ) : Assoc := n

theorem ofPartial_apply {m n : ℕ} (f : Fin m → Option (Fin n)) (a : Fin m) :
    (FinPointed.ofPartial f).hom.toFun (some a) = f a := rfl

/-- The lift to `Assoc^⊗` of a based map `g` whose fibres over `j ≠ ∗` are the points `s j`. -/
def inertLift {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n) (s : Fin n → Fin m)
    (hs : ∀ a j, g.hom.toFun (some a) = some j ↔ a = s j) : Ass.Hom m n where
  toFinPointed := g
  fibre j := [s j]
  nodup _ := List.nodup_singleton _
  mem_fibre a j := by rw [List.mem_singleton, hs]

/-- `ρⁱ : ⟨n⟩ → ⟨1⟩` in `Assoc^⊗`, with fibre `[i]`. -/
def assLeg (n : ℕ) (i : Fin n) : Ass.Hom n 1 :=
  inertLift (FinPointed.proj n i) (fun _ => i) fun a j => by
    change (if a = i then some 0 else none) = some j ↔ a = i
    rw [Subsingleton.elim j 0]
    split_ifs with h <;> simp only [Fin.isValue, h]

/-- An inert based map has a section of its non-basepoint fibres. -/
theorem exists_inert_section {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n)
    (hg : FinPointed.inert g) :
    ∃ s : Fin n → Fin m, ∀ a j, g.hom.toFun (some a) = some j ↔ a = s j := by
  have hne : ∀ j, ∃ a : Fin m, g.hom.toFun (some a) = some j := fun j => by
    obtain ⟨a, ha, -⟩ := hg j
    cases a with
    | none => exact absurd (g.hom.map_point.symm.trans ha) (by simp only [reduceCtorEq,
        not_false_eq_true])
    | some a => exact ⟨a, ha⟩
  choose s hs using hne
  refine ⟨s, fun a j => ⟨fun h => ?_, fun h => h ▸ hs j⟩⟩
  obtain ⟨_, -, hu⟩ := hg j
  exact Option.some_injective _ ((hu (some a) h).trans (hu (some (s j)) (hs j)).symm)

theorem flatMap_inertLift {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n) (s : Fin n → Fin m)
    (hs : ∀ a j, g.hom.toFun (some a) = some j ↔ a = s j) (l : List (Fin m))
    (hl : ∀ a ∈ l, g.hom.toFun (some a) ≠ none) :
    (l.filterMap fun a => g.hom.toFun (some a)).flatMap (fun j => [s j]) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hl a (List.mem_cons_self ..))
    rw [List.filterMap_cons_some (f := fun a => g.hom.toFun (some a)) hj, List.flatMap_cons,
      ih fun b hb => hl b (List.mem_cons_of_mem _ hb),
      ← (hs a j).1 hj]
    rfl

theorem isStrongCocart_inertLift {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n)
    (s : Fin n → Fin m) (hs : ∀ a j, g.hom.toFun (some a) = some j ↔ a = s j) :
    IsStrongCocart Ass.toFinPointed
      (show assObj m ⟶ assObj n from inertLift g s hs) := by
  intro z g' β hβ
  have hβ' : ∀ a, g'.toFinPointed.hom.toFun a = β.hom.toFun (g.hom.toFun a) := fun a =>
    (congrArg (fun φ : FinPointed.of m ⟶ _ => φ.hom.toFun a) hβ).symm
  have hnone : ∀ k, ∀ a ∈ g'.fibre k, g.hom.toFun (some a) ≠ none := fun k a ha h => by
    have := (g'.mem_fibre a k).1 ha
    rw [hβ', h] at this
    exact absurd (β.hom.map_point.symm.trans this) (by simp only [reduceCtorEq, not_false_eq_true])
  let h : Ass.Hom n z :=
    { toFinPointed := β
      fibre k := (g'.fibre k).filterMap fun a => g.hom.toFun (some a)
      nodup k := (g'.nodup k).filterMap fun a a' j ha ha' =>
        ((hs a j).1 ha).trans ((hs a' j).1 ha').symm
      mem_fibre j k := by
        rw [List.mem_filterMap]
        constructor
        · rintro ⟨a, ha, hj⟩
          have := (g'.mem_fibre a k).1 ha
          rwa [hβ', hj] at this
        · intro hk
          refine ⟨s j, (g'.mem_fibre _ _).2 ?_, (hs _ _).2 rfl⟩
          rw [hβ', (hs _ _).2 rfl, hk] }
  refine ⟨h, ⟨Ass.Hom.ext hβ (funext fun k => flatMap_inertLift g s hs _ (hnone k)), rfl⟩, ?_⟩
  rintro h₁ ⟨hc, hP⟩
  have hf : ∀ k, (h₁.fibre k).flatMap (fun j => [s j]) = g'.fibre k := fun k =>
    congrArg (fun φ : Ass.Hom m z => φ.fibre k) hc
  refine Ass.Hom.ext hP (funext fun k => ?_)
  change h₁.fibre k = (g'.fibre k).filterMap fun a => g.hom.toFun (some a)
  rw [← hf k, ← List.map_eq_flatMap, List.filterMap_map]
  conv_lhs => rw [← List.filterMap_some (l := h₁.fibre k)]
  exact List.filterMap_congr fun j _ => ((hs _ _).2 rfl).symm

/-- `ρⁱ` is strongly coCartesian. -/
theorem isStrongCocart_assLeg (n : ℕ) (i : Fin n) :
    IsStrongCocart Ass.toFinPointed (show assObj n ⟶ assObj 1 from assLeg n i) :=
  isStrongCocart_inertLift _ _ _

/-- `⟨n⟩` with the `ρⁱ` is a relative product in `Assoc^⊗` over `Fin∗`. -/
theorem assRelProd {n y : ℕ} (β : FinPointed.of y ⟶ FinPointed.of n)
    (g : ∀ i : Fin n, Ass.Hom y 1) (hg : ∀ i, (g i).toFinPointed = β ≫ FinPointed.proj n i) :
    ∃! h : Ass.Hom y n, h.toFinPointed = β ∧
      ∀ i, (show assObj y ⟶ assObj 1 from
        (show assObj y ⟶ assObj n from h) ≫ (show assObj n ⟶ assObj 1 from assLeg n i)) = g i := by
  let h : Ass.Hom y n :=
    { toFinPointed := β
      fibre i := (g i).fibre 0
      nodup i := (g i).nodup 0
      mem_fibre a i := by
        rw [(g i).mem_fibre, hg]
        change (β.hom.toFun (some a)).bind _ = _ ↔ _
        cases β.hom.toFun (some a) with
        | none => simp only [Fin.isValue, Option.bind_none, reduceCtorEq]
        | some j => by_cases hj : j = i <;> simp only [hj, Fin.isValue, Option.bind_some,
            ↓reduceIte, reduceCtorEq, Option.some.injEq] }
  refine ⟨h, ⟨rfl, fun i => Ass.Hom.ext (by exact (hg i).symm) (funext fun j => ?_)⟩, ?_⟩
  · rw [Subsingleton.elim j 0]; exact List.flatMap_singleton _ _
  · rintro h₁ ⟨hP, hc⟩
    refine Ass.Hom.ext hP (funext fun i => ?_)
    have := congrArg (fun φ : Ass.Hom y 1 => φ.fibre 0) (hc i)
    exact (List.flatMap_singleton _ _).symm.trans this

end AssModel

section Sub
variable {D : Type} [Category.{0} D] {d : ℕ} {S : (Δ[d] : SSet.{0}).Subcomplex}
  (φ : (S : SSet.{0}) ⟶ nerve D)

/-- The simplex of `S` given by `g`. -/
def ss {e : ℕ} (g : ⦋e⦌ ⟶ ⦋d⦌) (h : stdSimplex.objMk g.toOrderHom ∈ S.obj (op ⦋e⦌)) :
    (S : SSet.{0}) _⦋e⦌ := ⟨_, h⟩

/-- The arrow `k → k'` of `φ` on a simplex `t` of `S`. -/
def sAr {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k') : Arrow D :=
  Arrow.mk ((φ.app _ t).map (homOfLE h))

theorem sAr_eq_of {e e' : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (t' : (S : SSet.{0}) _⦋e'⦌)
    (k k' : Fin (e + 1)) (h : k ≤ k') (l l' : Fin (e' + 1)) (h' : l ≤ l')
    (e₁ : t.1 k = t'.1 l) (e₂ : t.1 k' = t'.1 l') : sAr φ t k k' h = sAr φ t' l l' h' := by
  have hm : ∀ {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k'),
      sAr φ ((S : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t) 0 1 (Fin.zero_le _) =
        sAr φ t k k' h := fun t k k' h => by
    unfold sAr; rw [NatTrans.naturality_apply]; rfl
  have he : (S : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t =
      (S : SSet.{0}).map (SimplexCategory.mkOfLe l l' h').op t' :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exacts [e₁, e₂])
  rw [← hm t, ← hm t', he]

variable (hV : ∀ a : Fin (d + 1),
  stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋d⦌ a).toOrderHom ∈ S.obj (op ⦋0⦌))

/-- The object of `φ` at the vertex `a`. -/
def sV (a : Fin (d + 1)) : D := (φ.app _ (ss _ (hV a))).obj 0

theorem sObj_eq {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k : Fin (e + 1)) :
    (φ.app _ t).obj k = sV φ hV (t.1 k) :=
  congrArg Arrow.left (sAr_eq_of φ t (ss _ (hV (t.1 k))) k k le_rfl 0 0 le_rfl rfl rfl)

/-- The morphism `sV a ⟶ sV b` of `φ` on the edge `a → b`. -/
def sA (a b : Fin (d + 1)) (hab : a ≤ b)
    (hm : stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈ S.obj (op ⦋1⦌)) :
    sV φ hV a ⟶ sV φ hV b :=
  eqToHom (sObj_eq φ hV (ss _ hm) 0).symm ≫ (φ.app _ (ss _ hm)).map (homOfLE (Fin.zero_le 1)) ≫
    eqToHom (sObj_eq φ hV (ss _ hm) 1)

theorem sAr_eq_A {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k')
    (hm : stdSimplex.objMk (SimplexCategory.mkOfLe (t.1 k) (t.1 k')
      (stdSimplex.monotone_apply t.1 h)).toOrderHom ∈ S.obj (op ⦋1⦌)) :
    sAr φ t k k' h = Arrow.mk (sA φ hV (t.1 k) (t.1 k') _ hm) :=
  (sAr_eq_of φ t (ss _ hm) k k' h 0 1 (Fin.zero_le 1) rfl rfl).trans (arrow_conj _ _ _).symm

theorem sA_self (a : Fin (d + 1))
    (hm : stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈ S.obj (op ⦋1⦌)) :
    sA φ hV a a le_rfl hm = 𝟙 _ :=
  arrow_eq ((sAr_eq_A φ hV (ss _ (hV a)) 0 0 le_rfl hm).symm.trans
    (congrArg Arrow.mk ((φ.app _ (ss _ (hV a))).map_id 0)))

theorem sA_comp (a b c : Fin (d + 1)) (hab : a ≤ b) (hbc : b ≤ c)
    (hT : stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈
      S.obj (op ⦋2⦌)) (h₁ h₂ h₃) :
    sA φ hV a b hab h₁ ≫ sA φ hV b c hbc h₂ = sA φ hV a c (hab.trans hbc) h₃ := by
  let T := ss _ hT
  have h01 := sAr_eq_A φ hV T 0 1 (by decide) h₁
  have h12 := sAr_eq_A φ hV T 1 2 (by decide) h₂
  have h02 := sAr_eq_A φ hV T 0 2 (by decide) h₃
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ h01.symm h12.symm).trans
    (((congrArg Arrow.mk ((φ.app _ T).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).symm).trans h02)

theorem sA_congr {a a' b b' : Fin (d + 1)} (ha : a = a') (hb : b = b') (hab hm hab' hm') :
    Arrow.mk (sA φ hV a b hab hm) = Arrow.mk (sA φ hV a' b' hab' hm') := by
  subst ha hb; rfl

theorem mem_face {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k') :
    stdSimplex.objMk (SimplexCategory.mkOfLe (t.1 k) (t.1 k')
      (stdSimplex.monotone_apply t.1 h)).toOrderHom ∈ S.obj (op ⦋1⦌) := by
  convert ((S : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t).2 using 1
  exact DFunLike.ext _ _ fun i => by fin_cases i <;> rfl

end Sub

section Realize
variable {D E : Type} [Category.{0} D] [Category.{0} E]

theorem composable_ext {m : ℕ} {F G : ComposableArrows D m}
    (h : ∀ a b (hab : a ≤ b), Arrow.mk (F.map (homOfLE hab)) = Arrow.mk (G.map (homOfLE hab))) :
    F = G :=
  CategoryTheory.Functor.ext (fun a => congrArg Arrow.left (h a a le_rfl)) fun a b φ => by
    obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).1 (h a b (leOfHom φ))
    exact h'

theorem arrow_idx {m : ℕ} (F : ComposableArrows D m) {a a' b b' : Fin (m + 1)} (ha : a = a')
    (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    Arrow.mk (F.map (homOfLE h)) = Arrow.mk (F.map (homOfLE h')) := by
  subst ha hb; rfl

theorem arrow_comp_eqToHom {X Y Y' : D} (f : X ⟶ Y) (q : Y = Y') :
    Arrow.mk (f ≫ eqToHom q) = Arrow.mk f := by
  subst q; simp only [eqToHom_refl, Category.comp_id]

theorem realize {d : ℕ} {S : (Δ[d] : SSet.{0}).Subcomplex} (φ : (S : SSet.{0}) ⟶ nerve D) (hV)
    (F : ComposableArrows D d)
    (hF : ∀ a b hab hm, Arrow.mk (F.map (homOfLE hab)) = Arrow.mk (sA φ hV a b hab hm)) :
    S.ι ≫ SSet.yonedaEquiv.symm F = φ := by
  ext m t
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨e⟩ := m
  show (_ : ComposableArrows D e) = _
  exact composable_ext fun a b hab =>
    (hF _ _ _ (mem_face t a b hab)).trans (sAr_eq_A φ hV t a b hab _).symm

theorem realize_base (P : D ⥤ E) {m : ℕ} (F : ComposableArrows D m) (G : ComposableArrows E m)
    (h : ∀ a b (hab : a ≤ b),
      Arrow.mk (P.map (F.map (homOfLE hab))) = Arrow.mk (G.map (homOfLE hab))) :
    SSet.yonedaEquiv.symm F ≫ nerveMap P = SSet.yonedaEquiv.symm G := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  show (_ : ComposableArrows E m) = _
  exact composable_ext h

theorem realize_delta {k : ℕ} (F : ComposableArrows D (k + 2)) (G : ComposableArrows D (k + 1))
    (h : ∀ (a b : Fin (k + 2)) (hab : a ≤ b), Arrow.mk (F.map (homOfLE
      (Fin.castSucc_le_castSucc_iff.2 hab))) = Arrow.mk (G.map (homOfLE hab))) :
    stdSimplex.δ (Fin.last (k + 2)) ≫ (SSet.yonedaEquiv (X := nerve D) (n := ⦋k + 2⦌)).symm F =
      (SSet.yonedaEquiv (X := nerve D) (n := ⦋k + 1⦌)).symm G := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  show (_ : ComposableArrows D (k + 1)) = _
  exact composable_ext fun a b hab => (arrow_idx F (Fin.succAbove_last_apply a)
    (Fin.succAbove_last_apply b) _ _).trans (h a b hab)

end Realize

section RelLim
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

/-- `f i : x ⟶ X i` is a `P`-relative product cone. -/
def IsRelProd {n : ℕ} {x : D} {X : Fin n → D} (f : ∀ i, x ⟶ X i) : Prop :=
  ∀ (y : D) (β : P.obj y ⟶ P.obj x) (g : ∀ i, y ⟶ X i), (∀ i, P.map (g i) = β ≫ P.map (f i)) →
    ∃! h : y ⟶ x, P.map h = β ∧ ∀ i, h ≫ f i = g i

theorem mem_bd {k e : ℕ} (g : ⦋e⦌ ⟶ ⦋k + 1⦌) (j : Fin (k + 2)) (hj : ∀ l, g.toOrderHom l ≠ j) :
    stdSimplex.objMk g.toOrderHom ∈ (boundary.{0} (k + 1)).obj (op ⦋e⦌) :=
  (mem_boundary_iff_notMem_range _).2 ⟨j, fun ⟨l, hl⟩ => hj l hl⟩

theorem mem_hn {k e : ℕ} (g : ⦋e⦌ ⟶ ⦋k + 2⦌) (j : Fin (k + 3)) (hj0 : j ≠ Fin.last _)
    (hj : ∀ l, g.toOrderHom l ≠ j) :
    stdSimplex.objMk g.toOrderHom ∈ (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋e⦌) :=
  (mem_horn_iff_notMem_range _ _).2 ⟨j, hj0, fun ⟨l, hl⟩ => hj l hl⟩

theorem hVB (k : ℕ) (a : Fin (k + 2)) :
    stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ a).toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋0⦌) :=
  mem_bd _ (if a = 0 then Fin.last _ else 0) fun _ h => by
    change a = _ at h
    split_ifs at h with h0
    · subst h0; exact absurd h (by simp only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        Fin.val_last, Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true])
    · exact h0 h

theorem hVH (k : ℕ) (a : Fin (k + 3)) :
    stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ a).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋0⦌) :=
  mem_hn _ (if a = 0 then 1 else 0) (by split_ifs <;> simp only [ne_eq, Fin.ext_iff,
      Fin.coe_ofNat_eq_mod, Nat.one_mod, Fin.val_last, Nat.right_eq_add, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, Nat.zero_mod, OfNat.ofNat_ne_zero]) fun _ h => by
    change a = _ at h
    split_ifs at h with h0
    · subst h0; exact absurd h (by simp only [zero_ne_one, not_false_eq_true])
    · exact h0 h

theorem hmBself {k : ℕ} (a : Fin (k + 2)) :
    stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋1⦌) :=
  mem_bd _ (if a = 0 then Fin.last _ else 0) fun l h => by
    fin_cases l <;>
    · change a = _ at h
      split_ifs at h with h0
      · subst h0; exact absurd h (by simp only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
          Fin.val_last, Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true])
      · exact h0 h

theorem hmHself {k : ℕ} (a : Fin (k + 3)) :
    stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) :=
  mem_hn _ (if a = 0 then 1 else 0) (by split_ifs <;> simp only [ne_eq, Fin.ext_iff,
      Fin.coe_ofNat_eq_mod, Nat.one_mod, Fin.val_last, Nat.right_eq_add, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, Nat.zero_mod, OfNat.ofNat_ne_zero]) fun l h => by
    fin_cases l <;>
    · change a = _ at h
      split_ifs at h with h0
      · subst h0; exact absurd h (by simp only [zero_ne_one, not_false_eq_true])
      · exact h0 h

/-- The algebraic core of `isDiscreteRelativeLimit_nerve`. -/
theorem relLim_core {n k : ℕ} {x : D} {X : Fin n → D} {f : ∀ i, x ⟶ X i} (hf : IsRelProd P f)
    (ω₀ : (∂Δ[k + 1] : SSet.{0}) ⟶ nerve D)
    (σ : Fin n → ((Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ nerve D))
    (G₀ : ComposableArrows E (k + 1)) (G : Fin n → ComposableArrows E (k + 2))
    (hx : sV ω₀ (hVB k) (Fin.last _) = x)
    (he : ∀ i hle hm, Arrow.mk (sA (σ i) (hVH k) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
      hle hm) = Arrow.mk (f i))
    (hc : ∀ i (a b : Fin (k + 2)) hab hm hab' hm', Arrow.mk (sA (σ i) (hVH k) a.castSucc b.castSucc
      hab' hm') = Arrow.mk (sA ω₀ (hVB k) a b hab hm))
    (hB : ∀ a b hab hm, Arrow.mk (P.map (sA ω₀ (hVB k) a b hab hm)) =
      Arrow.mk (G₀.map (homOfLE hab)))
    (hH : ∀ i a b hab hm, Arrow.mk (P.map (sA (σ i) (hVH k) a b hab hm)) =
      Arrow.mk ((G i).map (homOfLE hab)))
    (hG : ∀ i (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk ((G i).map (homOfLE hab')) =
      Arrow.mk (G₀.map (homOfLE hab))) :
    ∃ Ω : ComposableArrows D (k + 1),
      (∀ (a b : Fin (k + 2)) (hab : a ≤ b) hm,
        Arrow.mk (Ω.map (homOfLE hab)) = Arrow.mk (sA ω₀ (hVB k) a b hab hm)) ∧
      (∀ (a b : Fin (k + 2)) (hab : a ≤ b),
        Arrow.mk (P.map (Ω.map (homOfLE hab))) = Arrow.mk (G₀.map (homOfLE hab))) ∧
      ∀ i, ∃ Sg : ComposableArrows D (k + 2),
        (∀ (a b : Fin (k + 3)) (hab : a ≤ b) hm,
          Arrow.mk (Sg.map (homOfLE hab)) = Arrow.mk (sA (σ i) (hVH k) a b hab hm)) ∧
        (∀ (a b : Fin (k + 3)) (hab : a ≤ b),
          Arrow.mk (P.map (Sg.map (homOfLE hab))) = Arrow.mk ((G i).map (homOfLE hab))) ∧
        ∀ (a b : Fin (k + 2)) (hab : a ≤ b), Arrow.mk (Sg.map (homOfLE
          (Fin.castSucc_le_castSucc_iff.2 hab))) = Arrow.mk (Ω.map (homOfLE hab)) := by
  set L := Fin.last (k + 1)
  set W := sV ω₀ (hVB k)
  have hL0 : L.castSucc ≠ Fin.last (k + 2) := Fin.castSucc_ne_last _
  have h0L : (0 : Fin (k + 3)) ≠ L.castSucc := fun h => by simp only [Fin.ext_iff,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_castSucc, Fin.val_last, Nat.right_eq_add,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, L] at h
  have h0l : (0 : Fin (k + 3)) ≠ Fin.last _ := fun h => by simp only [Fin.ext_iff,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_last, Nat.right_eq_add, Nat.add_eq_zero_iff,
      OfNat.ofNat_ne_zero, and_false] at h
  have hmB : ∀ a b (hab : a ≤ b), b ≠ L →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (boundary.{0} (k + 1)).obj (op ⦋1⦌) := fun a b hab hb =>
    mem_bd _ L fun l => by
      fin_cases l
      · exact fun h => hb (le_antisymm (Fin.le_last _) (h ▸ hab))
      · exact hb
  have hmHl : ∀ a : Fin (k + 3), stdSimplex.objMk (SimplexCategory.mkOfLe a (Fin.last _)
      (Fin.le_last _)).toOrderHom ∈ (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a =>
    mem_hn _ (if a = L.castSucc then 0 else L.castSucc) (by split_ifs; exacts [h0l, hL0])
      fun l => by
        fin_cases l
        · change a ≠ _; split_ifs with h
          · exact fun h' => h0L (h'.symm.trans h)
          · exact fun h' => h h'
        · change Fin.last _ ≠ _; split_ifs; exacts [h0l.symm, hL0.symm]
  have hmH : ∀ (a b : Fin (k + 3)) (hab : a ≤ b), b < L.castSucc →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a b hab hb =>
    mem_hn _ L.castSucc hL0 fun l => by
      fin_cases l
      · exact (lt_of_le_of_lt hab hb).ne
      · exact hb.ne
  have hTB : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c), c ≠ L →
      stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈
        (boundary.{0} (k + 1)).obj (op ⦋2⦌) := fun a b c hab hbc hc =>
    mem_bd _ L fun l => by
      have hc' : c < L := Fin.lt_last_iff_ne_last.2 hc
      fin_cases l
      · exact (lt_of_le_of_lt (hab.trans hbc) hc').ne
      · exact (lt_of_le_of_lt hbc hc').ne
      · exact hc
  have hTH : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (k + 3)), j ≠ Fin.last _ → j ≠ a →
      j ≠ b → j ≠ c → stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋2⦌) := fun a b c hab hbc j hj ha hb hc =>
    mem_hn _ j hj fun l => by
      fin_cases l
      · exact ha.symm
      · exact hb.symm
      · exact hc.symm
  have hPV : ∀ a, P.obj (W a) = G₀.obj a := fun a =>
    congrArg Arrow.left (hB a a le_rfl (hmBself a))
  have hWH : ∀ i a, W a = sV (σ i) (hVH k) a.castSucc := fun i a =>
    (congrArg Arrow.left (hc i a a le_rfl (hmBself a) le_rfl (hmHself _))).symm
  have hXH : ∀ i, sV (σ i) (hVH k) (Fin.last _) = X i := fun i =>
    congrArg Arrow.right (he i (Fin.le_last _) (hmHl _))
  have hxH : ∀ i, sV (σ i) (hVH k) L.castSucc = x := fun i =>
    congrArg Arrow.left (he i (Fin.le_last _) (hmHl _))
  have hmHcs : ∀ (a b : Fin (k + 2)) (hab : a.castSucc ≤ b.castSucc) (j : Fin (k + 2)), j ≠ a →
      j ≠ b → stdSimplex.objMk (SimplexCategory.mkOfLe a.castSucc b.castSucc hab).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a b hab j ha hb =>
    mem_hn _ j.castSucc (Fin.castSucc_ne_last _) fun l => by
      fin_cases l
      · exact fun h => ha (Fin.castSucc_injective _ h).symm
      · exact fun h => hb (Fin.castSucc_injective _ h).symm
  have hlt : ∀ b : Fin (k + 3), b ≠ Fin.last _ → b ≠ L.castSucc → b < L.castSucc := by
    intro b h1 h2
    simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc, L] at h1 h2
    rw [Fin.lt_iff_val_lt_val]; simp only [Fin.coe_castSucc, Fin.val_last, L]; omega
  have hne : ∀ a : Fin (k + 3), a ≤ L.castSucc → a ≠ Fin.last _ := fun a ha h =>
    hL0 (le_antisymm (Fin.le_last _) (h ▸ ha))
  let gg : ∀ a i, W a ⟶ X i := fun a i => eqToHom (hWH i a) ≫
    sA (σ i) (hVH k) a.castSucc (Fin.last _) (Fin.le_last _) (hmHl _) ≫ eqToHom (hXH i)
  let β : ∀ a, P.obj (W a) ⟶ P.obj x := fun a => eqToHom (hPV a) ≫
    G₀.map (homOfLE (Fin.le_last a)) ≫ eqToHom ((hPV L).symm.trans (congrArg P.obj hx))
  have hg : ∀ a i, P.map (gg a i) = β a ≫ P.map (f i) := fun a i => by
    refine arrow_eq ((arrow_map P (arrow_conj _ _ _)).trans ((hH i _ _ _ _).trans ?_))
    refine Eq.trans (by rw [← Functor.map_comp]; rfl) (arrow_comp
      ((G i).map (homOfLE (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a))))
      ((G i).map (homOfLE (Fin.le_last L.castSucc))) _ _
      ((hG i a L (Fin.le_last a) _).trans (arrow_conj _ _ _).symm)
      ((hH i _ _ (Fin.le_last _) (hmHl _)).symm.trans (arrow_map P (he i _ _))))
  choose hA hAspec using fun a => hf (W a) (β a) (fun i => gg a i) (hg a)
  have K2 : ∀ a hm, hA a = sA ω₀ (hVB k) a L (Fin.le_last a) hm ≫ eqToHom hx := fun a hm => by
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 hm
    have hja : j ≠ a := fun h => hj ⟨0, h.symm⟩
    have hjL : j ≠ L := fun h => hj ⟨1, h.symm⟩
    refine ((hAspec a).2 _ ⟨?_, fun i => ?_⟩).symm
    · exact arrow_eq ((arrow_map P (arrow_comp_eqToHom _ _)).trans
        ((hB _ _ _ _).trans (arrow_conj _ _ _).symm))
    · refine arrow_eq ((arrow_comp _ _ _ _ ((arrow_comp_eqToHom _ _).trans
        (hc i a L _ hm (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a))
          (hmHcs _ _ _ j hja hjL)).symm) (he i (Fin.le_last _) (hmHl _)).symm).trans ?_)
      refine (congrArg Arrow.mk (sA_comp _ _ _ _ _ _ _ (hTH _ _ _ _ _ j.castSucc
        (Fin.castSucc_ne_last _) (fun h => hja (Fin.castSucc_injective _ h))
        (fun h => hjL (Fin.castSucc_injective _ h)) (Fin.castSucc_ne_last _)) _ _
        (hmHl _))).trans ?_
      exact (arrow_conj _ _ _).symm
  let Ωm : ∀ a b : Fin (k + 2), a ≤ b → (W a ⟶ W b) := fun a b hab =>
    if hb : b = L then hA a ≫ eqToHom (hx.symm.trans (congrArg W hb.symm))
    else sA ω₀ (hVB k) a b hab (hmB a b hab hb)
  have ΩmL : ∀ a hab, Arrow.mk (Ωm a L hab) = Arrow.mk (hA a) := fun a hab => by
    simp only [Ωm]; rw [dif_pos trivial]; exact arrow_comp_eqToHom _ _
  have ΩmB : ∀ a b hab (hb : b ≠ L), Ωm a b hab = sA ω₀ (hVB k) a b hab (hmB a b hab hb) :=
    fun a b hab hb => by simp only [Ωm]; rw [dif_neg hb]
  have Ω_id : ∀ a, Ωm a a le_rfl = 𝟙 _ := fun a => by
    by_cases ha : a = L
    · subst ha
      exact arrow_eq ((ΩmL _ _).trans ((congrArg Arrow.mk (K2 _ (hmBself _))).trans
        ((arrow_comp_eqToHom _ _).trans (congrArg Arrow.mk (sA_self _ _ _ _)))))
    · rw [ΩmB a a le_rfl ha]; exact sA_self _ _ _ _
  have Ω_comp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c),
      Ωm a c (hab.trans hbc) = Ωm a b hab ≫ Ωm b c hbc := by
    intro a b c hab hbc
    by_cases hc' : c = L
    · subst hc'
      by_cases hb : b = L
      · subst hb; rw [Ω_id, Category.comp_id]
      · have haL : a.castSucc ≠ L.castSucc := fun h =>
          hb (le_antisymm (Fin.le_last _) ((Fin.castSucc_injective _ h) ▸ hab))
        have key : sA ω₀ (hVB k) a b hab (hmB a b hab hb) ≫ hA b = hA a := by
          refine (hAspec a).2 _ ⟨?_, fun i => ?_⟩
          · rw [P.map_comp, (hAspec b).1.1]
            refine arrow_eq ((arrow_comp _ _ _ _ (hB _ _ _ _) (arrow_conj _ _ _)).trans ?_)
            exact (Eq.trans (by rw [← Functor.map_comp]; rfl) (arrow_conj _ _ _).symm)
          · rw [Category.assoc, (hAspec b).1.2 i]
            refine arrow_eq ((arrow_comp _ _ _ _ (hc i a b hab _
              (Fin.castSucc_le_castSucc_iff.2 hab) (hmHcs _ _ _ L (Ne.symm (fun h =>
                haL (congrArg Fin.castSucc h))) (Ne.symm hb))).symm (arrow_conj _ _ _)).trans ?_)
            refine (congrArg Arrow.mk (sA_comp _ _ _ _ _ _ _ (hTH _ _ _ _ _ L.castSucc hL0
              (Ne.symm haL) (fun h => hb (Fin.castSucc_injective _ h).symm) hL0) _ _
              (hmHl _))).trans ?_
            exact (arrow_conj _ _ _).symm
        simp only [Ωm]; rw [dif_pos trivial, dif_pos trivial, dif_neg hb, ← key, Category.assoc]
    · have hb : b ≠ L := (lt_of_le_of_lt hbc (Fin.lt_last_iff_ne_last.2 hc')).ne
      rw [ΩmB a c _ hc', ΩmB a b hab hb, ΩmB b c hbc hc']
      exact (sA_comp _ _ _ _ _ hab hbc (hTB a b c hab hbc hc') _ _ _).symm
  let Ω : ComposableArrows D (k + 1) :=
    { obj := W
      map := fun {a b} φ => Ωm a b (leOfHom φ)
      map_id := Ω_id
      map_comp := fun {a b c} φ ψ => Ω_comp a b c (leOfHom φ) (leOfHom ψ) }
  have Ω1 : ∀ (a b : Fin (k + 2)) (hab : a ≤ b) hm,
      Arrow.mk (Ω.map (homOfLE hab)) = Arrow.mk (sA ω₀ (hVB k) a b hab hm) := by
    intro a b hab hm
    change Arrow.mk (Ωm a b hab) = _
    by_cases hb : b = L
    · subst hb
      exact (ΩmL _ _).trans ((congrArg Arrow.mk (K2 a hm)).trans (arrow_comp_eqToHom _ _))
    · rw [ΩmB a b hab hb]
  have Ω2 : ∀ (a b : Fin (k + 2)) (hab : a ≤ b),
      Arrow.mk (P.map (Ω.map (homOfLE hab))) = Arrow.mk (G₀.map (homOfLE hab)) := by
    intro a b hab
    change Arrow.mk (P.map (Ωm a b hab)) = _
    by_cases hb : b = L
    · subst hb
      exact (arrow_map P (ΩmL _ _)).trans ((congrArg Arrow.mk (hAspec a).1.1).trans
        (arrow_conj _ _ _))
    · rw [ΩmB a b hab hb]; exact hB _ _ _ _
  refine ⟨Ω, Ω1, Ω2, fun i => ?_⟩
  let V := sV (σ i) (hVH k)
  have memS : ∀ (a b : Fin (k + 3)) (hab : a ≤ b), b ≠ L.castSucc →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a b hab hb => by
    by_cases hbl : b = Fin.last _
    · subst hbl; exact hmHl a
    · exact hmH a b hab (hlt b hbl hb)
  let Sm : ∀ a b : Fin (k + 3), a ≤ b → (V a ⟶ V b) := fun a b hab =>
    if hb : b = L.castSucc then
      eqToHom ((congrArg V (Fin.castSucc_castPred a (hne a (hb ▸ hab)))).symm.trans
        (hWH i _).symm) ≫ hA (a.castPred (hne a (hb ▸ hab))) ≫
          eqToHom ((hxH i).symm.trans (congrArg V hb.symm))
    else sA (σ i) (hVH k) a b hab (memS a b hab hb)
  have SmL : ∀ a hab, Arrow.mk (Sm a L.castSucc hab) = Arrow.mk (hA (a.castPred (hne a hab))) :=
    fun a hab => by simp only [Sm]; rw [dif_pos trivial]; exact arrow_conj _ _ _
  have SmB : ∀ a b hab (hb : b ≠ L.castSucc),
      Sm a b hab = sA (σ i) (hVH k) a b hab (memS a b hab hb) :=
    fun a b hab hb => by simp only [Sm]; rw [dif_neg hb]
  have hv' : ∀ (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk (Sm a.castSucc b.castSucc hab') = Arrow.mk (Ωm a b hab) := by
    intro a b hab hab'
    by_cases hb : b = L
    · subst hb
      refine (SmL _ _).trans (Eq.trans ?_ (ΩmL a hab).symm)
      rw [Fin.castPred_castSucc]
    · rw [SmB _ _ _ (fun h => hb (Fin.castSucc_injective _ h)), ΩmB a b hab hb]
      exact hc i a b hab _ hab' _
  have Sm_id : ∀ a, Sm a a le_rfl = 𝟙 _ := fun a => by
    by_cases ha : a = Fin.last _
    · rw [SmB a a le_rfl (fun h => hL0 (h.symm.trans ha))]; exact sA_self _ _ _ _
    · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 ha
      exact arrow_eq ((hv' a' a' le_rfl le_rfl).trans ((congrArg Arrow.mk (Ω_id a')).trans
        (congrArg (fun Z => Arrow.mk (𝟙 Z)) (hWH i a'))))
  have Sm_comp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c),
      Sm a c (hab.trans hbc) = Sm a b hab ≫ Sm b c hbc := by
    intro a b c hab hbc
    by_cases hc' : c = Fin.last _
    · subst hc'
      by_cases hb : b = Fin.last _
      · subst hb; rw [Sm_id, Category.comp_id]
      · rw [SmB a _ _ hL0.symm, SmB b _ hbc hL0.symm]
        by_cases hb' : b = L.castSucc
        · subst hb'
          refine arrow_eq (Eq.symm ?_)
          refine (arrow_comp _ _ _ _ (SmL a hab) (he i _ _)).trans ?_
          refine (congrArg Arrow.mk ((hAspec _).1.2 i)).trans ((arrow_conj _ _ _).trans ?_)
          exact sA_congr _ _ (Fin.castSucc_castPred _ _) rfl _ _ _ _
        · have hbl := hlt b hb hb'
          rw [SmB a b hab hb']
          exact (sA_comp _ _ _ _ _ hab hbc (hTH _ _ _ _ _ L.castSucc hL0
            (lt_of_le_of_lt hab hbl).ne' hbl.ne' hL0) _ _ _).symm
    · obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.2 hc'
      obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.2 (fun h : b = Fin.last _ =>
        hc' (le_antisymm (Fin.le_last _) (h ▸ hbc)))
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (fun h : a = Fin.last _ =>
        hc' (le_antisymm (Fin.le_last _) (h ▸ hab.trans hbc)))
      have hab₀ := Fin.castSucc_le_castSucc_iff.1 hab
      have hbc₀ := Fin.castSucc_le_castSucc_iff.1 hbc
      refine arrow_eq ((hv' a' c' (hab₀.trans hbc₀) _).trans ?_)
      rw [Ω_comp a' b' c' hab₀ hbc₀]
      exact arrow_comp _ _ _ _ (hv' a' b' hab₀ hab).symm (hv' b' c' hbc₀ hbc).symm
  let Sg : ComposableArrows D (k + 2) :=
    { obj := V
      map := fun {a b} φ => Sm a b (leOfHom φ)
      map_id := Sm_id
      map_comp := fun {a b c} φ ψ => Sm_comp a b c (leOfHom φ) (leOfHom ψ) }
  refine ⟨Sg, fun a b hab hm => ?_, fun a b hab => ?_, fun a b hab => hv' a b hab _⟩
  · change Arrow.mk (Sm a b hab) = _
    by_cases hb : b = L.castSucc
    · subst hb
      obtain ⟨j, hj0, hj⟩ := (mem_horn_iff_notMem_range _ _).1 hm
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (hne a hab)
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj0
      have hm' := mem_bd (SimplexCategory.mkOfLe a' L (Fin.le_last a')) j' fun l => by
        fin_cases l
        · exact fun h => hj ⟨0, congrArg Fin.castSucc h⟩
        · exact fun h => hj ⟨1, congrArg Fin.castSucc h⟩
      exact (hv' a' L (Fin.le_last a') hab).trans ((Ω1 a' L _ hm').trans
        (hc i a' L _ hm' _ hm).symm)
    · rw [SmB a b hab hb]
  · change Arrow.mk (P.map (Sm a b hab)) = _
    by_cases hb : b = L.castSucc
    · subst hb
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (hne a hab)
      exact (arrow_map P (hv' a' L (Fin.le_last a') hab)).trans ((Ω2 a' L (Fin.le_last a')).trans
        (hG i a' L (Fin.le_last a') hab).symm)
    · rw [SmB a b hab hb]; exact hH _ _ _ _ _

theorem up_cancel {X Y : SSet.{0}} {f g : X ⟶ Y} (h : f ≫ up Y = g ≫ up Y) : f = g := by
  have := congrArg (· ≫ down Y) h
  simpa only [Category.assoc, up_down, Category.comp_id] using this

/-- The nerve of a `P`-relative product cone is a `p`-limit cone. -/
theorem isDiscreteRelativeLimit_nerve {n : ℕ} {x : D} {X : Fin n → D} (f : ∀ i, x ⟶ X i)
    (hf : IsRelProd P f) :
    IsDiscreteRelativeLimit (nerveMap P ≫ up (nerve E)) (ComposableArrows.mk₀ x)
      (fun i => ComposableArrows.mk₁ (f i)) := by
  intro k ω₀ σ τ₀ τ hω hσe hσω hτ₀ hτ hττ
  obtain ⟨G₀, rfl⟩ : ∃ G₀, SSet.yonedaEquiv.symm G₀ ≫ up (nerve E) = τ₀ :=
    ⟨SSet.yonedaEquiv (τ₀ ≫ down _), by
      rw [Equiv.symm_apply_apply, Category.assoc, down_up, Category.comp_id]⟩
  choose G hG using fun i => (⟨SSet.yonedaEquiv (τ i ≫ down _), by
      rw [Equiv.symm_apply_apply, Category.assoc, down_up, Category.comp_id]⟩ :
    ∃ G, SSet.yonedaEquiv.symm G ≫ up (nerve E) = τ i)
  obtain rfl : τ = fun i => SSet.yonedaEquiv.symm (G i) ≫ up (nerve E) :=
    funext fun i => (hG i).symm
  have hτ₀' : ∂Δ[k + 1].ι ≫ SSet.yonedaEquiv.symm G₀ = ω₀ ≫ nerveMap P :=
    up_cancel (by simpa only [Category.assoc] using hτ₀)
  have hτ' : ∀ i, Λ[k + 2, Fin.last (k + 2)].ι ≫ SSet.yonedaEquiv.symm (G i) =
      σ i ≫ nerveMap P := fun i => up_cancel (by simpa only [Category.assoc] using hτ i)
  have hττ' : ∀ i, stdSimplex.δ (Fin.last (k + 2)) ≫ SSet.yonedaEquiv.symm (G i) =
      SSet.yonedaEquiv.symm G₀ := fun i => up_cancel (by simpa only [Category.assoc] using hττ i)
  have hx : sV ω₀ (hVB k) (Fin.last _) = x :=
    congrArg (fun z : ComposableArrows D 0 => z.obj 0) (hω _
      (stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; rfl)))
  have he : ∀ i hle hm, Arrow.mk (sA (σ i) (hVH k) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
      hle hm) = Arrow.mk (f i) := fun i hle hm => by
    have hq : (σ i).app _ (ss _ hm) = ComposableArrows.mk₁ (f i) := by
      refine Eq.trans ?_ (hσe i)
      congr 1
      exact Subtype.ext (DFunLike.ext _ _ fun l => by fin_cases l <;> rfl)
    exact (sAr_eq_A (σ i) (hVH k) (ss _ hm) 0 1 (Fin.zero_le 1) hm).symm.trans
      (congrArg (fun z : ComposableArrows D 1 => Arrow.mk (z.map (homOfLE (Fin.zero_le 1)))) hq)
  have hc : ∀ i (a b : Fin (k + 2)) hab hm hab' hm', Arrow.mk (sA (σ i) (hVH k) a.castSucc
      b.castSucc hab' hm') = Arrow.mk (sA ω₀ (hVB k) a b hab hm) := by
    intro i a b hab hm hab' hm'
    have ht : (stdSimplex.δ (Fin.last (k + 2))).app _ (ss _ hm).1 =
        stdSimplex.objMk (SimplexCategory.mkOfLe a.castSucc b.castSucc hab').toOrderHom :=
      DFunLike.ext _ _ fun l => by fin_cases l <;> exact Fin.succAbove_last_apply _
    exact (sAr_eq_A (σ i) (hVH k) (ss _ hm') 0 1 (Fin.zero_le 1) hm').symm.trans
      ((congrArg (fun z : ComposableArrows D 1 => Arrow.mk (z.map (homOfLE (Fin.zero_le 1))))
        (hσω i _ (ss _ hm) (ss _ hm') ht.symm)).trans
          (sAr_eq_A ω₀ (hVB k) (ss _ hm) 0 1 (Fin.zero_le 1) hm))
  have hB : ∀ a b hab hm, Arrow.mk (P.map (sA ω₀ (hVB k) a b hab hm)) =
      Arrow.mk (G₀.map (homOfLE hab)) := fun a b hab hm =>
    (arrow_map P (sAr_eq_A ω₀ (hVB k) (ss _ hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (congrArg (fun φ : (∂Δ[k + 1] : SSet.{0}) ⟶ nerve E => Arrow.mk
        ((φ.app _ (ss _ hm) : ComposableArrows E 1).map (homOfLE (Fin.zero_le 1)))) hτ₀'.symm)
  have hH : ∀ i a b hab hm, Arrow.mk (P.map (sA (σ i) (hVH k) a b hab hm)) =
      Arrow.mk ((G i).map (homOfLE hab)) := fun i a b hab hm =>
    (arrow_map P (sAr_eq_A (σ i) (hVH k) (ss _ hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (congrArg (fun φ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ nerve E => Arrow.mk
        ((φ.app _ (ss _ hm) : ComposableArrows E 1).map (homOfLE (Fin.zero_le 1))))
          (hτ' i).symm)
  have hGG : ∀ i (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk ((G i).map (homOfLE hab')) = Arrow.mk (G₀.map (homOfLE hab)) := by
    intro i a b hab hab'
    have h := congrArg SSet.yonedaEquiv (hττ' i)
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact (arrow_idx (G i) (Fin.succAbove_last_apply a).symm (Fin.succAbove_last_apply b).symm
      hab' _).trans (congrArg (fun z : ComposableArrows E (k + 1) =>
        Arrow.mk (z.map (homOfLE hab))) h)
  obtain ⟨Ω, hΩ1, hΩ2, hS⟩ := relLim_core P hf ω₀ σ G₀ G hx he hc hB hH hGG
  refine ⟨SSet.yonedaEquiv.symm Ω, realize ω₀ (hVB k) Ω hΩ1,
    by rw [← Category.assoc, realize_base P Ω G₀ hΩ2], fun i => ?_⟩
  obtain ⟨Sg, h1, h2, h3⟩ := hS i
  exact ⟨SSet.yonedaEquiv.symm Sg, realize (σ i) (hVH k) Sg h1,
    by rw [← Category.assoc, realize_base P Sg (G i) h2], realize_delta Sg Ω h3⟩

end RelLim

section IntModel

/-- Summing `ℤ`-labels along the ordered fibres. -/
def push {m n : ℕ} (f : Ass.Hom m n) (s : Fin m → ℤ) (j : Fin n) : ℤ := ((f.fibre j).map s).sum

/-- `Assoc^⊗ → Set`, `⟨n⟩ ↦ ℤⁿ`, a map summing labels over its ordered fibres: the monoid
`(ℤ, +)` as an associative algebra in `(Set, ×)`. -/
def sumFunctor : Assoc ⥤ Type where
  obj n := Fin (show ℕ from n) → ℤ
  map f := TypeCat.ofHom (push f)
  map_id n := by
    ext s j
    change (([j] : List (Fin _)).map s).sum = s j
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
  map_comp f g := by
    ext s k
    change (((Ass.Hom.fibre g k).flatMap (Ass.Hom.fibre f)).map s).sum =
      ((Ass.Hom.fibre g k).map (push f s)).sum
    induction Ass.Hom.fibre g k with
    | nil => rfl
    | cons j l ih => simp only [List.flatMap_cons, List.map_append,
        List.sum_append, ih, List.map_cons, push, List.sum_cons]

/-- `C^⊗ = ∫ sumFunctor`: objects `(⟨n⟩, (a₁, …, aₙ))`, the discrete monoidal category `(ℤ, +)`
unstraightened over `Assoc^⊗`. -/
abbrev IntOb : Type := sumFunctor.Elements

/-- `C^⊗ → Assoc^⊗`. -/
abbrev piA : IntOb ⥤ Assoc := CategoryOfElements.π sumFunctor

/-- The map of `C^⊗` over `φ` out of `(⟨m⟩, s)`. -/
abbrev intHom {m n : ℕ} (φ : assObj m ⟶ assObj n) (s : Fin m → ℤ) :
    sumFunctor.elementsMk (assObj m) s ⟶ sumFunctor.elementsMk (assObj n) (push φ s) :=
  CategoryOfElements.homMk _ _ φ rfl

/-- A map of `∫ sumFunctor` lying over a strongly `Q`-coCartesian map is strongly
`π ⋙ Q`-coCartesian (`π` is a discrete opfibration). -/
theorem isStrongCocart_comp {E : Type} [Category.{0} E] (Q : Assoc ⥤ E) {x y : IntOb}
    (f : x ⟶ y) (hf : IsStrongCocart Q (piA.map f)) : IsStrongCocart (piA ⋙ Q) f := by
  intro z g β hβ
  obtain ⟨h', ⟨hc, hQ⟩, hu⟩ := hf (piA.map g) β hβ
  have hz : sumFunctor.map h' y.2 = z.2 := by
    have hc' : f.1 ≫ h' = g.1 := hc
    rw [← f.2, ← g.2, ← hc']
    exact (FunctorToTypes.map_comp_apply sumFunctor f.1 h' x.2).symm
  refine ⟨⟨h', hz⟩, ⟨Subtype.ext hc, hQ⟩, fun h₁ ⟨hc₁, hQ₁⟩ => Subtype.ext ?_⟩
  exact hu h₁.1 ⟨congrArg Subtype.val hc₁, hQ₁⟩

/-- Every map of `Assoc^⊗` is strongly coCartesian for the identity. -/
theorem isStrongCocart_id_ass {x y : Assoc} (f : x ⟶ y) : IsStrongCocart (𝟭 Assoc) f :=
  fun _ β hβ => ⟨β, ⟨hβ, rfl⟩, fun _ ⟨_, h'⟩ => h'⟩

/-- Every map of `∫ sumFunctor` is strongly `π`-coCartesian. -/
theorem isStrongCocart_piA {x y : IntOb} (f : x ⟶ y) : IsStrongCocart piA f := by
  have h₀ : IsStrongCocart (𝟭 Assoc) (piA.map f) := isStrongCocart_id_ass (piA.map f)
  have h₁ : IsStrongCocart (piA ⋙ 𝟭 Assoc) f := isStrongCocart_comp (𝟭 Assoc) f @h₀
  rwa [Functor.comp_id] at h₁

/-- A map of `Assoc^⊗` over an inert map of `Fin∗` is strongly coCartesian over `Fin∗`. -/
theorem isStrongCocart_of_inert {m n : ℕ} (φ : assObj m ⟶ assObj n)
    (hφ : FinPointed.inert φ.toFinPointed) : IsStrongCocart Ass.toFinPointed φ := by
  obtain ⟨s, hs⟩ := exists_inert_section _ hφ
  have : φ = inertLift φ.toFinPointed s hs := by
    refine Ass.Hom.ext rfl (funext fun j => ?_)
    have hmem : ∀ l, l ∈ φ.fibre j ↔ l ∈ [s j] := fun l => by
      rw [φ.mem_fibre, hs, List.mem_singleton]
    exact List.perm_singleton.1
      ((List.perm_ext_iff_of_nodup (φ.nodup j) (List.nodup_singleton _)).2 hmem)
  have h₂ : IsStrongCocart Ass.toFinPointed (inertLift φ.toFinPointed s hs) :=
    isStrongCocart_inertLift φ.toFinPointed s hs
  rw [this]
  exact @h₂

end IntModel

section IntMonoidal

open MonoidalClosed

/-- `C^⊗ = N(∫ sumFunctor)`. -/
abbrev intTotal : SSet.{0} := nerve IntOb

/-- `q : C^⊗ → N(Assoc^⊗)`, the nerve of `∫ sumFunctor → Assoc^⊗`. -/
def intQ : intTotal ⟶ assNerve.{0} := nerveMap piA ≫ up (nerve Assoc)

/-- `C^⊗ → N(Fin∗)` is the nerve of `∫ sumFunctor → Assoc^⊗ → Fin∗`. -/
theorem intQ_comp :
    intQ ≫ assProj.{0} = nerveMap (piA ⋙ Ass.toFinPointed) ≫ up (nerve FinPointed) := rfl

/-- `ρⁱ` lifted to `∫ sumFunctor` at `(⟨n⟩, s)`. -/
abbrev intLeg (n : ℕ) (s : Fin n → ℤ) (i : Fin n) :
    sumFunctor.elementsMk (assObj n) s ⟶
      sumFunctor.elementsMk (assObj 1) (push (assLeg n i) s) :=
  intHom (assLeg n i) s

theorem push_assLeg (n : ℕ) (i : Fin n) (s : Fin n → ℤ) (j : Fin 1) :
    push (assLeg n i) s j = s i := by
  change (([i] : List (Fin n)).map s).sum = s i
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem push_comp {l m n : ℕ} (f : assObj l ⟶ assObj m) (g : assObj m ⟶ assObj n)
    (s : Fin l → ℤ) : push (f ≫ g) s = push g (push f s) :=
  FunctorToTypes.map_comp_apply sumFunctor f g s

/-- The legs `ρⁱ` at `(⟨n⟩, s)` form a relative product cone over `Fin∗`. -/
theorem intRelProd (n : ℕ) (s : Fin n → ℤ) :
    IsRelProd (piA ⋙ Ass.toFinPointed) (intLeg n s) := by
  intro y β g hg
  obtain ⟨h₀, ⟨hβ, hc⟩, hu⟩ := assRelProd β (fun i => (g i).1) hg
  have hz : push h₀ y.2 = s := funext fun i => by
    have e1 := push_assLeg n i (push h₀ y.2) 0
    have e2 := push_comp h₀ (assLeg n i) y.2
    have hci : (h₀ ≫ assLeg n i : assObj _ ⟶ assObj 1) = (g i).1 := hc i
    have e3 : push (g i).1 y.2 = push (assLeg n i) (push h₀ y.2) := by rw [← hci]; exact e2
    exact e1.symm.trans ((congrFun e3 0).symm.trans
      ((congrFun (g i).2 0).trans (push_assLeg n i s 0)))
  refine ⟨⟨h₀, hz⟩, ⟨hβ, fun i => Subtype.ext (hc i)⟩, fun h₁ ⟨hβ₁, hc₁⟩ => Subtype.ext ?_⟩
  exact hu h₁.1 ⟨hβ₁, fun i => congrArg Subtype.val (hc₁ i)⟩

theorem intQ_mk₁' {x y : IntOb} (f : x ⟶ y) :
    intQ.app (op ⦋1⦌) (ComposableArrows.mk₁ f : (nerve IntOb) _⦋1⦌) =
      ULift.up (ComposableArrows.mk₁ f.1) :=
  ULift.ext _ _ (nerveMap_app_mk₁ piA f)

theorem intQ_mk₁ {x y : IntOb} (f : x ⟶ y) :
    (intQ ≫ assProj.{0}).app (op ⦋1⦌) (ComposableArrows.mk₁ f : (nerve IntOb) _⦋1⦌) =
      ULift.up (ComposableArrows.mk₁ f.1.toFinPointed) :=
  congrArg ULift.up (ComposableArrows.ext₁ rfl rfl (by
    simp only [ComposableArrows.mk₁_map, ComposableArrows.Mk₁.map]
    rfl))

/-- `∫ sumFunctor → Assoc^⊗` is a coCartesian fibration. -/
theorem isCocartesianFibration_intQ : IsCocartesianFibration intQ := by
  refine ⟨innerFibrations_nerveMap piA, fun x g hg => ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨g⟩ := g
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
  have hb : b = a := congrArg (fun z : assNerve.{0} _⦋0⦌ => z.down.obj 0) hg
  subst hb
  refine ⟨ComposableArrows.mk₁ (intHom (m := b) (n := c) φ s), ComposableArrows.ext₀ rfl,
    intQ_mk₁' _,
    isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ (isStrongCocart_piA _))⟩

/-- `∫ sumFunctor → Assoc^⊗ → Fin∗` is an ∞-operad. -/
theorem isInfinityOperad_intQ : IsInfinityOperad (intQ ≫ assProj.{0}) := by
  rw [intQ_comp]
  refine ⟨innerFibrations_nerveMap _, ?_, ?_, ?_⟩
  · intro x g hg hx
    obtain ⟨⟨a, s⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨g⟩ := g
    obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
    have hb : b = a := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    subst hb
    obtain ⟨t, ht⟩ := exists_inert_section φ hg
    have hL : IsStrongCocart Ass.toFinPointed (inertLift φ t ht : assObj b ⟶ assObj c) :=
      isStrongCocart_inertLift φ t ht
    refine ⟨ComposableArrows.mk₁ (intHom (m := b) (n := c) (inertLift φ t ht) s),
      ComposableArrows.ext₀ rfl, congrArg ULift.up (ComposableArrows.ext₁ rfl rfl (by
        simp only [ComposableArrows.mk₁_map, ComposableArrows.Mk₁.map]
        rfl)),
      isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _
        (isStrongCocart_comp Ass.toFinPointed (intHom (m := b) (n := c) (inertLift φ t ht) s)
          @hL))⟩
  · intro m x e hx he
    obtain ⟨⟨a, s⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
    have ha : a = m := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    subst ha
    have he' : e = fun i => ComposableArrows.mk₁ (intLeg a s i) := funext fun i => by
      obtain ⟨h1, h2, -⟩ := he i
      obtain ⟨b, c, φ, hφ⟩ := ComposableArrows.mk₁_surjective (e i)
      rw [hφ] at h1 h2 ⊢
      have hb : b = ⟨a, s⟩ := congrArg (fun z : ComposableArrows IntOb 0 => z.obj 0) h1
      subst hb
      obtain ⟨c₁, c₂⟩ := c
      obtain rfl : c₁ = assObj 1 :=
        congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => z.down.obj 1) h2
      have hφ' : φ.1.toFinPointed = FinPointed.proj a i :=
        arrow_eq (congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => Arrow.mk z.down.hom) h2)
      have hφ1 : φ.1 = assLeg a i := by
        refine Ass.Hom.ext hφ' (funext fun j => ?_)
        have hmem : ∀ l, l ∈ φ.1.fibre j ↔ l ∈ [i] := fun l => by
          rw [φ.1.mem_fibre, hφ', Subsingleton.elim j 0]
          exact ((assLeg a i).mem_fibre l 0).symm
        exact List.perm_singleton.1
          ((List.perm_ext_iff_of_nodup (φ.1.nodup j) (List.nodup_singleton i)).2 hmem)
      obtain ⟨φ₁, hφ₂⟩ := φ
      change φ₁ = _ at hφ1
      subst hφ1
      change push (assLeg a i) s = c₂ at hφ₂
      subst hφ₂
      rfl
    rw [he']
    exact isDiscreteRelativeLimit_nerve _ _ (intRelProd a s)
  · intro m c hc
    have hci : ∀ i, ∃ t : Fin 1 → ℤ,
        c i = ComposableArrows.mk₀ (sumFunctor.elementsMk (assObj 1) t) := fun i => by
      obtain ⟨⟨k, t⟩, hk⟩ := ComposableArrows.mk₀_surjective (c i)
      have h := hc i
      rw [hk] at h
      have h1 : k = assObj 1 := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) h
      subst h1
      exact ⟨t, by rw [← hk]⟩
    choose t ht using hci
    let s : Fin m → ℤ := fun i => t i 0
    refine ⟨ComposableArrows.mk₀ (sumFunctor.elementsMk (assObj m) s),
      fun i => ComposableArrows.mk₁ (intLeg m s i), rfl, fun i => ⟨ComposableArrows.ext₀ rfl,
        ?_, intQ_mk₁ _, ?_⟩⟩
    swap
    · have hl : IsStrongCocart Ass.toFinPointed (piA.map (intLeg m s i)) :=
        isStrongCocart_assLeg m i
      exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _
        (isStrongCocart_comp Ass.toFinPointed (intLeg m s i) @hl))
    rw [ht i]
    refine ComposableArrows.ext₀ ?_
    change sumFunctor.elementsMk (assObj 1) (push (assLeg m i) s) = _
    congr 1
    funext j
    rw [push_assLeg, Subsingleton.elim j 0]

/-- Transfer of a coCartesian edge along `X ≅ ULift X`, to `uliftFunctor.map p`. -/
theorem isCocartesianEdge_ulift {X Y : SSet.{0}} (p : X ⟶ Y) (e : X _⦋1⦌)
    (he : IsCocartesianEdge (p ≫ up Y) e) :
    IsCocartesianEdge (uliftFunctor.{0}.map p) ((up X).app _ e) := by
  intro n σ τ hσ sq
  obtain ⟨⟨l⟩⟩ := he n (σ ≫ down X) τ (by
    show (down X).app _ (σ.app _ _) = e
    rw [hσ]; rfl) ⟨by rw [Category.assoc]; exact sq.w⟩
  exact CommSq.HasLift.mk' (CommSq.LiftStruct.mk (l.l ≫ up X)
    (by rw [← Category.assoc, l.fac_left, Category.assoc, down_up, Category.comp_id])
    (by rw [Category.assoc]; exact l.fac_right))

/-- An edge of `N(Assoc^⊗)` over an inert map is `N(Assoc^⊗) → N(Fin∗)`-coCartesian. -/
theorem isCocartesianEdge_assProj {m n : ℕ} (φ : assObj m ⟶ assObj n)
    (hφ : FinPointed.inert φ.toFinPointed) :
    IsCocartesianEdge assProj.{0} (ULift.up (ComposableArrows.mk₁ φ) : assNerve.{0} _⦋1⦌) := by
  have h : IsStrongCocart Ass.toFinPointed φ := isStrongCocart_of_inert φ hφ
  exact isCocartesianEdge_ulift _ _ (isCocartesianEdge_comp_up _ _
    (isCocartesianEdge_nerveMap _ _ @h))

theorem assProj_mk₁ {b c : Assoc} (φ : b ⟶ c) :
    assProj.{0}.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ φ)) =
      ULift.up (ComposableArrows.mk₁ (Ass.toFinPointed.map φ)) :=
  ULift.ext _ _ (nerveMap_app_mk₁ Ass.toFinPointed φ)

/-- `∫ sumFunctor → Assoc^⊗` is a monoidal ∞-category: the discrete monoidal category `(ℤ, +)`. -/
theorem isMonoidal_intQ : IsMonoidalInfinityCategory intQ := by
  refine ⟨isCocartesianFibration_intQ, isInfinityOperad_intQ, fun e he => ?_⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hi : FinPointed.inert f.1.toFinPointed := by
    have h := he.1
    rw [intQ_mk₁] at h
    exact h
  refine ⟨he.1, ?_⟩
  rw [intQ_mk₁']
  exact isCocartesianEdge_assProj f.1 hi

/-- The zero section `⟨n⟩ ↦ (⟨n⟩, (0, …, 0))` of `∫ sumFunctor → Assoc^⊗`. -/
def zeroSec : Assoc ⥤ IntOb where
  obj n := sumFunctor.elementsMk n (fun _ => 0)
  map f := ⟨f, funext fun j => by
    change ((Ass.Hom.fibre f j).map fun _ => (0 : ℤ)).sum = 0
    simp only [List.map_const', List.sum_replicate, nsmul_zero]⟩

/-- The unit algebra `0 ∈ (ℤ, +)` as a section `N(Assoc^⊗) → C^⊗`. -/
def intSec : assNerve.{0} ⟶ intTotal := down (nerve Assoc) ≫ nerveMap zeroSec

theorem intSec_q : intSec ≫ intQ = 𝟙 assNerve.{0} := rfl

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
def vertexOfHom' {A S C : SSet.{0}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (SSet.yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

theorem toHom_vertexOfHom' {A S C : SSet.{0}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom' F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom',
    ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

theorem mem_largestWith' {X : SSet.{0}} {n : ℕ} {R : X _⦋n⦌ → Prop} {x : X _⦋n⦌}
    (h : ∀ g : ⦋n⦌ ⟶ ⦋n⦌, R (X.map g.op x)) :
    x ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌) := by
  have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X n R := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    exact h g
  exact hle _ (Subcomplex.mem_ofSimplex_obj x)

theorem mem_largestWith_zero' {X : SSet.{0}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (hx : R x) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) :=
  mem_largestWith' fun g => by
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hx

/-- The unit algebra `0` of `(ℤ, +)`, a vertex of `Alg(C)`. -/
def intAlgebra : (assocAlgebras intQ : SSet.{0}) _⦋0⦌ :=
  ⟨vertexOfHom' intSec intSec_q, mem_largestWith_zero' fun e he => by
    rw [toHom_vertexOfHom']
    obtain ⟨e⟩ := e
    obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    have h1 := he.1
    rw [assProj_mk₁] at h1
    have hs : intSec.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ φ) : assNerve.{0} _⦋1⦌) =
        (ComposableArrows.mk₁ (zeroSec.map φ) : (nerve IntOb) _⦋1⦌) :=
      nerveMap_app_mk₁ zeroSec φ
    rw [hs]
    refine ⟨?_, ?_⟩
    · rw [intQ_mk₁]; exact h1
    · have hφ : IsStrongCocart Ass.toFinPointed (piA.map (zeroSec.map φ)) :=
        isStrongCocart_of_inert φ h1
      rw [intQ_comp]
      exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _
        (isStrongCocart_comp Ass.toFinPointed (zeroSec.map φ) @hφ))⟩

/-- `(C^⊗, A) = ((ℤ, +), 0)` in `Cat^Alg_∞(∅)` (Lurie, Higher Algebra, Construction 4.8.3.24,
`K = ∅`): the discrete monoidal category of the monoid `(ℤ, +)`, as the coCartesian fibration of
∞-operads `N(∫ sumFunctor) → N(Assoc^⊗)` (the nerve of its Grothendieck construction), with its
unit algebra `A = 0` (the only algebra of a discrete monoidal category).
Degenerate example (`𝒦 = ∅`: no colimits required, outside the source's `N(Δ)^op ∈ K`).
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
def intMonoidalAlgebraPair : MonoidalAlgebraPair.{0} ∅ where
  total := intTotal
  q := intQ
  isMonoidal := isMonoidal_intQ
  colimitComplete K hK := absurd hK (Set.notMem_empty K)
  distributes K hK := absurd hK (Set.notMem_empty K)
  algebra := intAlgebra

/-- `Cat^Alg_∞(∅)` is inhabited, by `((ℤ, +), 0)`: fails if the fields of a pair are
unsatisfiable (e.g. if `C` is required to be empty or the algebra to be non-unital).
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
theorem _root_.SSet.MonoidalAlgebraPair.nonempty_empty : Nonempty (MonoidalAlgebraPair.{0} ∅) :=
  ⟨intMonoidalAlgebraPair⟩

end IntMonoidal

end MoritaDegenerate

