import Canon.AlgebraicTopology.Quasicategory.Calculus.SeveralVariables

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory Opposite

set_option hygiene false in
/-- `P = P_{>0}([n])`, as in the module. -/
local notation "𝒫[" n "]" =>
  Set.Elem (Set.ofPred fun U : ULift.{u} (Finset (Fin (n + 1))) ↦ Finset.Nonempty (ULift.down U))

namespace SSet

namespace SeveralVariablesSanity

/-- A product of terminal simplicial sets is terminal. -/
noncomputable def isTerminal_tensor_of_isTerminal {A B : SSet.{u}} (hA : IsTerminal A)
    (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun Y ↦ lift (hA.from Y) (hB.from Y))
    fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A pullback of terminal simplicial sets is terminal. -/
noncomputable def isTerminal_pullback {A B Z : SSet.{u}} (f : A ⟶ Z) (g : B ⟶ Z) (hA : IsTerminal A)
    (hB : IsTerminal B) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun Y ↦ pullback.lift (hA.from Y) (hB.from Y) (hZ.hom_ext _ _))
    fun _ _ ↦ pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- `(X^L)^K` is terminal when `X` is. -/
noncomputable def isTerminal_ihom {X : SSet.{u}} (hX : IsTerminal X) (K L : SSet.{u}) :
    IsTerminal ((ihom K).obj ((ihom L).obj X)) :=
  (hX.isTerminalObj (ihom L)).isTerminalObj (ihom K)

/-- Mapping spaces of a terminal simplicial set are terminal. -/
noncomputable def isTerminal_homSpace {X : SSet.{u}} (hX : IsTerminal X) (x y : X _⦋0⦌) :
    IsTerminal (homSpace X x y) := by
  unfold homSpace
  exact isTerminal_pullback _ _ (hX.isTerminalObj (ihom Δ[1])) stdSimplex.isTerminalObj₀
    (isTerminal_tensor_of_isTerminal hX hX)

/-- The map from a terminal simplicial set to the unit is a trivial fibration. -/
lemma trivialFibrations_toUnit {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) := ⟨⟨hY.from _, hY.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- Every vertex of a terminal simplicial set is a terminal vertex. -/
lemma isHomTerminal_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomTerminal X v :=
  fun w ↦ trivialFibrations_toUnit (isTerminal_homSpace hX w v)

/-- Every vertex of a terminal simplicial set is an initial vertex. -/
lemma isHomInitial_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomInitial X v :=
  fun w ↦ trivialFibrations_toUnit (isTerminal_homSpace hX v w)

/-- A terminal simplicial set has at most one simplex in each degree. -/
lemma excisive_subsingleton_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X)
    (m : SimplexCategory) :
    Subsingleton (X.obj (op m)) :=
  ⟨fun _ _ ↦ yonedaEquiv.symm.injective (hX.hom_ext _ _)⟩

/-- The cocone space of a diagram in a terminal simplicial set is terminal. -/
noncomputable def isTerminal_coconeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coconeSpace p) :=
  isTerminal_pullback _ _ (isTerminal_ihom hX K Δ[1]) hX
    (isTerminal_tensor_of_isTerminal (isTerminal_ihom hX K Δ[0]) (isTerminal_ihom hX K Δ[0]))

/-- A vertex lies in a full subcomplex iff it satisfies the defining predicate. -/
lemma mem_fullSubcomplex_zero {Y : SSet.{u}} {S : Y _⦋0⦌ → Prop} {v : Y _⦋0⦌} :
    v ∈ (fullSubcomplex Y S).obj (op ⦋0⦌) ↔ S v := by
  constructor
  · intro h
    have h' : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, S (Y.map f.op v) := h
    simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h' (𝟙 _)
  · intro h
    have h' : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, S (Y.map f.op v) := fun f ↦ by
      rw [Subsingleton.elim f (𝟙 _)]
      simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h
    exact h'

/-- A constant map takes its value at every vertex. -/
lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have key : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Y.map f.op y = y := fun f ↦ by
    rw [Subsingleton.elim f (𝟙 _)]; simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
  exact key _

/-- `homOfVertex` inverts `diagramVertex`. -/
lemma homOfVertex_diagramVertex {K X : SSet.{u}} (p : K ⟶ X) :
    homOfVertex (diagramVertex p) = p := by
  simp only [homOfVertex, diagramVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

/-- In a terminal simplicial set every poset diagram is a colimit diagram. -/
lemma isColimitOver_of_isTerminal {P : Type u} [Preorder P] {X : SSet.{u}} (hX : IsTerminal X)
    (q : nerve P ⟶ X) (A : Set P) (t : P) (ht : ∀ a ∈ A, a ≤ t) : IsColimitOver q A t ht := by
  let hC := isTerminal_coconeSpace hX (nerveIncl A ≫ q)
  refine ⟨yonedaEquiv (hC.from Δ[0]), ?_, hX.hom_ext _ _, isHomInitial_of_isTerminal hC _⟩
  exact (excisive_subsingleton_of_isTerminal hX ⦋0⦌).elim _ _

/-- Restriction of exponentials is precomposition. -/
theorem curry_eHomWhiskerRight_eq {A A' W B : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B) :
    curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- The constant map `B ⟶ B^{Δ⁰}` is `curry snd`. -/
theorem toEHomStdSimplexZero_eq_curry (B : SSet.{u}) :
    B.toEHomStdSimplexZero = curry (snd _ _) := by
  ext n x
  rfl

/-- The leg condition `ev_i ∘ legs = apex` of a cone or cocone, uncurried. -/
theorem evVertex_cond_apex {K X W : SSet.{u}} (ℓ : W ⟶ (ihom K).obj (sHom Δ[1] X)) (α : W ⟶ X)
    (i : Fin 2)
    (h : ℓ ≫ (ihom K).map (X.evVertex i) = α ≫ curry (snd K X ≫ X.toEHomStdSimplexZero)) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ W) ≫
      uncurry (uncurry ℓ) = snd Δ[0] (K ⊗ W) ≫ snd K W ≫ α := by
  apply curry_injective
  rw [← curry_eHomWhiskerRight_eq, curry_uncurry]
  change uncurry ℓ ≫ X.evVertex i = _
  rw [← uncurry_natural_right, h, uncurry_natural_left, uncurry_curry, whiskerLeft_snd_assoc,
    toEHomStdSimplexZero_eq_curry]
  refine (Category.assoc _ _ _).symm.trans ((curry_natural_left _ _).symm.trans (congrArg curry ?_))
  exact (whiskerLeft_snd _ _).trans (Category.assoc _ _ _).symm

/-- The leg condition `ev_i ∘ legs = p` of a cone or cocone, uncurried. -/
theorem evVertex_cond_diagram {K X W : SSet.{u}} (ℓ : W ⟶ (ihom K).obj (sHom Δ[1] X)) (α : W ⟶ X)
    (p : K ⟶ X) (i : Fin 2)
    (h : ℓ ≫ (ihom K).map (X.evVertex i) = α ≫ const (diagramVertex (p ≫ X.toEHomStdSimplexZero))) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ W) ≫
      uncurry (uncurry ℓ) = snd Δ[0] (K ⊗ W) ≫ fst K W ≫ p := by
  apply curry_injective
  rw [← curry_eHomWhiskerRight_eq, curry_uncurry]
  change uncurry ℓ ≫ X.evVertex i = _
  have hc : (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) : W ⟶ (ihom K).obj _) =
      curry (fst K W ≫ p ≫ X.toEHomStdSimplexZero) := by
    rw [show (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) : W ⟶ (ihom K).obj _) =
        stdSimplex.isTerminalObj₀.from W ≫ const (diagramVertex (p ≫ X.toEHomStdSimplexZero))
        from (comp_const _ _).symm, ← yonedaEquiv_symm_zero, diagramVertex,
      Equiv.symm_apply_apply, ← curry_natural_left, whiskerLeft_fst_assoc]
  rw [comp_const] at h
  rw [← uncurry_natural_right, h, hc, uncurry_curry, toEHomStdSimplexZero_eq_curry]
  refine (Category.assoc _ _ _).symm.trans ((curry_natural_left _ _).symm.trans (congrArg curry ?_))
  exact (whiskerLeft_snd _ _).trans (Category.assoc _ _ _).symm

/-- A map into the nerve of a poset is determined by its values on vertices. -/
theorem hom_ext_nerve_of_vertices {Y : SSet.{u}} {P : Type u} [PartialOrder P] {f g : Y ⟶ nerve P}
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  ext d y k
  induction d using Opposite.rec with | op d => ?_
  have := congrArg (fun s : (nerve P) _⦋0⦌ ↦ s.obj 0)
    (h (Y.map (SimplexCategory.const ⦋0⦌ d k).op y))
  simp only [NatTrans.naturality_apply] at this
  exact this

/-- Along `Δ¹ × Z ⟶ N(P)`, the value at `(0, z)` is below the value at `(1, z)`. -/
theorem le_of_stdSimplex_one_tensor {Z : SSet.{u}} {P : Type u} [PartialOrder P]
    (M : Δ[1] ⊗ Z ⟶ nerve P) (z : Z _⦋0⦌) :
    (M.app _ (stdSimplex.obj₀Equiv.symm 0, z)).obj 0 ≤
      (M.app _ (stdSimplex.obj₀Equiv.symm 1, z)).obj 0 := by
  let e : ((Δ[1] : SSet.{u}) ⊗ Z) _⦋1⦌ :=
    (stdSimplex.objMk OrderHom.id, Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
  have key (j : Fin 2) :
      (M.app _ e).obj j = (M.app _ (stdSimplex.obj₀Equiv.symm j, z)).obj 0 := by
    have he : ((Δ[1] : SSet.{u}) ⊗ Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e =
        (stdSimplex.obj₀Equiv.symm j, z) := by
      refine Prod.ext (stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl) ?_
      change Z.map _ (Z.map _ z) = z
      rw [← Functor.map_comp_apply, Subsingleton.elim (_ ≫ _) (𝟙 _),
        Functor.map_id_apply]
    rw [← he, NatTrans.naturality_apply]
    rfl
  rw [← key 0, ← key 1]
  exact leOfHom ((M.app _ e).map (homOfLE (by decide)))

/-- A vertex of `N(0 < 1)` below `0` is `0`. -/
theorem eq_zero_of_obj_le_zero {s : (nerve (Fin 2)) _⦋0⦌} (h : s.obj 0 ≤ 0) :
    s = nerveEquiv.symm 0 := by
  ext k
  fin_cases k
  exact le_antisymm h (Fin.zero_le _)

/-- Over a constant diagram at `0` in `N(0 < 1)`, every map to the cone space has its legs
constant at `0`. -/
theorem coneSpace_const_zero_legs {K W : SSet.{0}}
    (x : W ⟶ coneSpace (const (nerveEquiv.symm (0 : Fin 2)) : K ⟶ nerve (Fin 2))) :
    uncurry (uncurry (x ≫ pullback.fst _ _)) = const (nerveEquiv.symm 0) := by
  have hcond := x ≫= pullback.condition
  have h1 := evVertex_cond_diagram (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) _ 1
    (by simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hcond)
  have hv (k : K _⦋0⦌) (w : W _⦋0⦌) :
      (uncurry (uncurry (x ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm 1, (k, w)) =
        nerveEquiv.symm 0 := by
    have e : ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ▷ (K ⊗ W)).app _
        (stdSimplex.obj₀Equiv.symm 0, (k, w)) = (stdSimplex.obj₀Equiv.symm 1, (k, w)) :=
      Prod.ext (const_app_zero (X := (Δ[0] : SSet.{0})) (Y := Δ[1]) _
        (stdSimplex.obj₀Equiv.symm 0)) rfl
    refine Eq.trans (congrArg (fun y ↦ (uncurry (uncurry (x ≫ pullback.fst _ _))).app _ y)
      e.symm) ?_
    exact (congrArg (fun f ↦ f.app _ (stdSimplex.obj₀Equiv.symm 0, (k, w))) h1).trans
      (const_app_zero _ _)
  apply hom_ext_nerve_of_vertices
  rintro ⟨i, k, w⟩
  refine (?_ : _ = nerveEquiv.symm (0 : Fin 2)).trans
    (const_app_zero (Y := nerve (Fin 2)) _ _).symm
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases i
  · exact eq_zero_of_obj_le_zero ((le_of_stdSimplex_one_tensor
      (uncurry (uncurry (x ≫ pullback.fst _ _))) (k, w)).trans
      (congrArg (fun s : (nerve (Fin 2)) _⦋0⦌ ↦ s.obj 0) (hv k w)).le)
  · exact hv k w

/-- Over a constant diagram at `0` in `N(0 < 1)` with a vertex, every map to the cone space has
apex constant at `0`. -/
theorem coneSpace_const_zero_apex {K W : SSet.{0}} (k : K _⦋0⦌)
    (x : W ⟶ coneSpace (const (nerveEquiv.symm (0 : Fin 2)) : K ⟶ nerve (Fin 2))) :
    x ≫ pullback.snd _ _ = const (nerveEquiv.symm 0) := by
  have hcond := x ≫= pullback.condition
  have h0 := evVertex_cond_apex (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) 0
    (by simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hcond)
  replace h0 := (congrArg (_ ≫ ·) (coneSpace_const_zero_legs x)).symm.trans h0
  erw [comp_const] at h0
  have e : (lift (const (stdSimplex.obj₀Equiv.symm 0)) (lift (const k) (𝟙 W)) :
      W ⟶ Δ[0] ⊗ (K ⊗ W)) ≫ snd _ _ ≫ snd _ _ ≫ x ≫ pullback.snd _ _ = x ≫ pullback.snd _ _ := by
    rw [lift_snd_assoc, lift_snd_assoc, Category.id_comp]
  rw [← e, ← h0]
  erw [comp_const]

/-- The legs of a cone or cocone, uncurried twice. -/
theorem legsMap_eq {K X : SSet.{u}} (v : ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌) :
    legsMap v = Δ[1] ◁ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
      uncurry (uncurry (yonedaEquiv.symm v)) := by
  rw [legsMap, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← uncurry_eq]

/-- The map `X ⟶ X^{Δ¹}` to constant paths. -/
noncomputable abbrev constPathMap (X : SSet.{u}) : X ⟶ sHom Δ[1] X :=
  X.toEHomStdSimplexZero ≫ eHomWhiskerRight SSet (stdSimplex.isTerminalObj₀.from Δ[1]) X

/-- A constant path evaluates to its value at either end. -/
lemma constPathMap_evVertex (X : SSet.{u}) (i : Fin 2) :
    constPathMap X ≫ X.evVertex i = X.toEHomStdSimplexZero := by
  rw [constPathMap, evVertex, Category.assoc, ← eHomWhiskerRight_comp,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), eHomWhiskerRight_id, Category.comp_id]

/-- The constant cone over a constant diagram at `x`, with apex `x`. -/
noncomputable def constCone {K X : SSet.{u}} (x : X _⦋0⦌) :
    Δ[0] ⟶ coneSpace (const x : K ⟶ X) :=
  pullback.lift (curry (const x ≫ constPathMap X)) (const x) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← curry_natural_right,
        ← curry_natural_left, whiskerLeft_snd_assoc, Category.assoc, constPathMap_evVertex,
        ← Category.assoc, comp_const]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← curry_natural_right,
        Category.assoc, constPathMap_evVertex, comp_const, diagramVertex, ← yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply, ← Category.assoc, comp_const])

/-- Over a constant diagram at `0` in `N(0 < 1)` with a vertex, the cone space is final. -/
noncomputable def isTerminalConeSpaceConstZero {K : SSet.{0}} (k : K _⦋0⦌) :
    IsTerminal (coneSpace (const (nerveEquiv.symm (0 : Fin 2)) : K ⟶ nerve (Fin 2))) :=
  IsTerminal.ofUniqueHom (fun W ↦ stdSimplex.isTerminalObj₀.from W ≫ constCone _)
    fun _ a ↦ pullback.hom_ext
      (uncurry_injective (uncurry_injective
        ((coneSpace_const_zero_legs a).trans (coneSpace_const_zero_legs _).symm)))
      ((coneSpace_const_zero_apex k a).trans (coneSpace_const_zero_apex k _).symm)

/-- A constant diagram at `0` in `N(0 < 1)` is a limit diagram over every nonempty `A`. -/
theorem isLimitOver_const_zero {P : Type} [Preorder P] (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a)
    (a : A) :
    IsLimitOver (const (nerveEquiv.symm (0 : Fin 2)) : nerve P ⟶ nerve (Fin 2)) A b hb := by
  unfold IsLimitOver
  erw [comp_const, comp_const]
  refine ⟨yonedaEquiv (constCone _), ?_, ?_,
    isHomTerminal_of_isTerminal (isTerminalConeSpaceConstZero (nerveEquiv.symm a)) _⟩
  · refine Eq.trans ?_ (const_app_zero _ _).symm
    exact (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv
      (coneSpace_const_zero_apex (nerveEquiv.symm a) _)).trans (yonedaEquiv_const _))
  · have hl : yonedaEquiv.symm (coneLegs (yonedaEquiv (constCone (K := nerve A)
        (X := nerve (Fin 2)) (nerveEquiv.symm 0)))) = constCone _ ≫ pullback.fst _ _ :=
      (Equiv.symm_apply_eq _).2 (yonedaEquiv_comp _ _).symm
    refine (legsMap_eq _).trans ((congrArg (fun g ↦ Δ[1] ◁ lift (𝟙 _)
      (stdSimplex.isTerminalObj₀.from _) ≫ uncurry (uncurry g)) hl).trans ?_)
    exact (congrArg (_ ≫ ·) (coneSpace_const_zero_legs _)).trans (comp_const _ _)

/-- A trivial fibration to the point has a vertex in its source. -/
theorem nonempty_of_trivialFibrations {Y : SSet.{u}} (h : trivialFibrations (toUnit Y)) :
    Nonempty (Y _⦋0⦌) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to Y) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit Y) (toUnit Δ[0]) := ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

/-- A vertex of `homSpace X a b` gives an edge `a → b` of `X`: evaluate along `Δ¹`. -/
theorem exists_edge_of_homSpace {X : SSet.{u}} {a b : X _⦋0⦌} (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := yonedaEquiv.symm h
  have hm : const (yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      yonedaEquiv_const]

/-- An edge of the nerve of a poset goes up. -/
theorem le_of_edge_nerve {P : Type u} [PartialOrder P] {a b : (nerve P) _⦋0⦌}
    (e : (nerve P) _⦋1⦌) (h1 : (nerve P).δ 1 e = a) (h0 : (nerve P).δ 0 e = b) :
    a.obj 0 ≤ b.obj 0 := by
  subst h1 h0
  exact leOfHom (e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

/-- Along a map to the nerve of a poset, a vertex of `Map(v, w)` gives `f(v) ≤ f(w)`. -/
theorem le_of_homSpace {Q : SSet.{u}} {P : Type u} [PartialOrder P] (f : Q ⟶ nerve P)
    {v w : Q _⦋0⦌} (h : (homSpace Q v w) _⦋0⦌) : (f.app _ v).obj 0 ≤ (f.app _ w).obj 0 := by
  obtain ⟨e, h1, h0⟩ := exists_edge_of_homSpace h
  exact le_of_edge_nerve (f.app _ e) (by rw [← h1, δ_naturality_apply])
    (by rw [← h0, δ_naturality_apply])

/-- A vertex of `N(0 < 1)` above `1` is `1`. -/
theorem eq_one_of_one_le_obj {s : (nerve (Fin 2)) _⦋0⦌} (h : 1 ≤ s.obj 0) :
    s = nerveEquiv.symm 1 := by
  ext k
  fin_cases k
  exact le_antisymm (Fin.le_last _) h

/-- The constant cocone under a constant diagram at `x`, with apex `x`. -/
noncomputable def constCocone {K X : SSet.{u}} (x : X _⦋0⦌) :
    Δ[0] ⟶ coconeSpace (const x : K ⟶ X) :=
  pullback.lift (curry (const x ≫ constPathMap X)) (const x) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← curry_natural_right,
        Category.assoc, constPathMap_evVertex, comp_const, diagramVertex, ← yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply, ← Category.assoc, comp_const]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← curry_natural_right,
        ← curry_natural_left, whiskerLeft_snd_assoc, Category.assoc, constPathMap_evVertex,
        ← Category.assoc, comp_const])

/-- The apex of the constant cocone at `x` is `x`. -/
theorem coconeApex_constCocone {K X : SSet.{u}} (x : X _⦋0⦌) :
    coconeApex (yonedaEquiv (constCocone (K := K) x)) = x := by
  rw [coconeApex, ← yonedaEquiv_comp, constCocone, pullback.lift_snd, yonedaEquiv_const]

/-- Evaluation at `x` is the value at `x` of the represented functor. -/
theorem evalAt_app {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) (x : C _⦋0⦌) :
    (evalAt D x).app _ F = (homOfVertex F).app _ x := by
  rw [homOfVertex, uncurry_eq, yonedaEquiv_symm_zero]
  change ((ihom.ev C).app D).app _ ((const x).app _ F, F) =
    ((ihom.ev C).app D).app _ (x, (const F).app _ ((stdSimplex.isTerminalObj₀.from C).app _ x))
  rw [const_app_zero, const_app_zero]

noncomputable def isTerminal_coneSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coneSpace p) :=
  isTerminal_pullback _ _ (isTerminal_ihom hX K Δ[1]) hX
    (isTerminal_tensor_of_isTerminal (isTerminal_ihom hX K Δ[0]) (isTerminal_ihom hX K Δ[0]))

/-- A subcomplex containing every simplex of a terminal simplicial set is terminal. -/
noncomputable def isTerminal_toSSet {X : SSet.{u}} (hX : IsTerminal X) (A : X.Subcomplex)
    (hA : ∀ m σ, σ ∈ A.obj m) : IsTerminal (A : SSet.{u}) :=
  IsTerminal.ofUniqueHom (fun Y ↦ Subcomplex.lift (hX.from Y) fun m _ _ ↦ hA m _)
    fun _ _ ↦ by rw [← cancel_mono A.ι]; exact hX.hom_ext _ _

/-- In a terminal simplicial set every poset diagram is a limit diagram. -/
lemma isLimitOver_of_isTerminal {P : Type u} [Preorder P] {X : SSet.{u}} (hX : IsTerminal X)
    (q : nerve P ⟶ X) (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a) : IsLimitOver q A b hb := by
  let hC := isTerminal_coneSpace hX (nerveIncl A ≫ q)
  refine ⟨yonedaEquiv (hC.from Δ[0]), ?_, hX.hom_ext _ _, isHomTerminal_of_isTerminal hC _⟩
  exact (excisive_subsingleton_of_isTerminal hX ⦋0⦌).elim _ _

/-- Every functor into a terminal simplicial set is `n`-excisive. -/
lemma isNExcisive_of_isTerminal {C D : SSet.{u}} (hD : IsTerminal D) (n : ℕ) (F : C ⟶ D) :
    IsNExcisive n F :=
  fun _ _ ↦ isLimitOver_of_isTerminal hD _ _ _ _

/-- In a terminal simplicial set every cocone is a reflection into a class containing everything. -/
lemma isReflection_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (S : X _⦋0⦌ → Prop)
    (hS : ∀ v, S v) {x : X _⦋0⦌} (c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌) :
    IsReflection S c := by
  have hA : ∀ m σ, σ ∈ (fullSubcomplex (coconeSpace (yonedaEquiv.symm x))
      fun d ↦ S (coconeApex d)).obj m := fun _ _ _ ↦ hS _
  exact ⟨hA _ c, isHomInitial_of_isTerminal (isTerminal_toSSet (isTerminal_coconeSpace hX _) _ hA)
    _⟩

/-- A vertex, as a map from `Δ⁰`, is the constant map. -/
theorem yonedaEquiv_symm_eq_const {X : SSet.{u}} (x : X _⦋0⦌) : yonedaEquiv.symm x = const x :=
  yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, yonedaEquiv_const])

/-- A constant functor evaluates to its value. -/
theorem evalAt_diagramVertex_const {C X : SSet.{u}} (y : X _⦋0⦌) (x : C _⦋0⦌) :
    (evalAt X x).app _ (diagramVertex (const y : C ⟶ X)) = y := by
  rw [evalAt_app, homOfVertex_diagramVertex, const_app_zero]

/-- The only final vertex of `N(0 < 1)` is `1`. -/
theorem eq_one_of_isHomTerminal {v : (nerve (Fin 2)) _⦋0⦌} (h : IsHomTerminal (nerve (Fin 2)) v) :
    v = nerveEquiv.symm 1 := by
  obtain ⟨e⟩ := nonempty_of_trivialFibrations (h (nerveEquiv.symm 1))
  exact eq_one_of_one_le_obj (le_of_homSpace (𝟙 _) e)

/-- A constant functor at `0 ∈ N(0 < 1)` is `k`-excisive. -/
theorem isNExcisive_diagramVertex_const_zero (C : SSet.{0}) (k : ℕ) :
    IsNExcisive k (homOfVertex (diagramVertex
      (const (nerveEquiv.symm (0 : Fin 2)) : C ⟶ nerve (Fin 2)))) := by
  rw [homOfVertex_diagramVertex]
  intro q _
  erw [comp_const]
  exact isLimitOver_const_zero _ _ _ ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩

/-- The apex of the constant cone at `x` is `x`. -/
theorem coneApex_constCone {K X : SSet.{u}} (x : X _⦋0⦌) :
    coneApex (yonedaEquiv (constCone (K := K) x)) = x := by
  rw [coneApex, ← yonedaEquiv_comp, constCone, pullback.lift_snd, yonedaEquiv_const]

/-- Over a constant diagram at `v`, a limit cone has apex above `v` along any map to the nerve
of a poset: the constant cone at `v` maps to it. -/
theorem le_coneApex_of_isLimitCone {K X : SSet.{u}} {P : Type u} [PartialOrder P]
    (g : X ⟶ nerve P) (v : X _⦋0⦌) {p : K ⟶ X} (hp : p = const v) (c : (coneSpace p) _⦋0⦌)
    (hc : IsLimitCone c) : (g.app _ v).obj 0 ≤ (g.app _ (coneApex c)).obj 0 := by
  subst hp
  obtain ⟨e⟩ := nonempty_of_trivialFibrations (hc (yonedaEquiv (constCone v)))
  have h := le_of_homSpace (pullback.snd _ _ ≫ g) e
  change (g.app _ (coneApex _)).obj 0 ≤ (g.app _ (coneApex c)).obj 0 at h
  rwa [coneApex_constCone] at h

/-- In `Fun(C, N(0 < 1))`, a reflection of `F` into a class containing `F` has its apex below `F`
(it maps to the identity cocone). -/
theorem reflection_apex_le_aux {C : SSet.{0}} {F : ((ihom C).obj (nerve (Fin 2))) _⦋0⦌}
    {S : ((ihom C).obj (nerve (Fin 2))) _⦋0⦌ → Prop} (hF : S F)
    (p : (Δ[0] : SSet.{0}) ⟶ (ihom C).obj (nerve (Fin 2))) (hp : p = const F)
    (c : (coconeSpace p) _⦋0⦌)
    (h : c ∈ (fullSubcomplex (coconeSpace p) fun d ↦ S (coconeApex d)).obj (op ⦋0⦌))
    (hi : IsHomInitial (fullSubcomplex (coconeSpace p) fun d ↦ S (coconeApex d)) ⟨c, h⟩)
    (x : C _⦋0⦌) :
    ((evalAt (nerve (Fin 2)) x).app _ (coconeApex c)).obj 0 ≤
      ((evalAt (nerve (Fin 2)) x).app _ F).obj 0 := by
  subst hp
  have hd : yonedaEquiv (constCocone (K := Δ[0]) F) ∈
      (fullSubcomplex (coconeSpace (const F : (Δ[0] : SSet.{0}) ⟶ _))
        fun d ↦ S (coconeApex d)).obj (op ⦋0⦌) :=
    mem_fullSubcomplex_zero.2 (by show S _; rw [coconeApex_constCocone]; exact hF)
  obtain ⟨e⟩ := nonempty_of_trivialFibrations (hi ⟨_, hd⟩)
  exact (le_of_homSpace ((fullSubcomplex _ fun d ↦ S (coconeApex d)).ι ≫ pullback.snd _ _ ≫
    evalAt (nerve (Fin 2)) x) e).trans_eq
    (congrArg (fun G ↦ ((evalAt (nerve (Fin 2)) x).app _ G).obj 0) (coconeApex_constCocone F))

/-- Composition of maps of simplicial sets, on a simplex. -/
theorem comp_app_apply' {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) {n : SimplexCategoryᵒᵖ}
    (a : A.obj n) : (f ≫ g).app _ a = g.app _ (f.app _ a) := rfl

/-- A map to a product, on a simplex. -/
theorem lift_app' {A B D : SSet.{u}} (f : A ⟶ B) (g : A ⟶ D) {n : SimplexCategoryᵒᵖ}
    (a : A.obj n) : (lift f g).app _ a = (f.app _ a, g.app _ a) := rfl

/-- A constant map to a nerve takes its value at every vertex. -/
theorem const_nerveEquiv_symm_app {X : SSet.{u}} {P : Type u} [Preorder P] (a : P)
    (x : X _⦋0⦌) : (const (nerveEquiv.symm a) : X ⟶ nerve P).app _ x = nerveEquiv.symm a :=
  const_app_zero _ _

/-- `P(Fin k) ⟶ Fin^i` sends `U` to `U ⊆ ℕ`. -/
theorem cubeIncl_app_zero (k : ℕ) (U : ULift.{u} (Finset (Fin k))) :
    (FinInj.cubeIncl.{u} k).app (op ⦋0⦌) (nerveEquiv.symm U) =
      nerveEquiv.symm ⟨U.down.map Fin.valEmbedding⟩ :=
  nerveEquiv.injective rfl

/-- Test (HA 6.1.1.19, `|S| ≤ 1`): for every pointed cone on `N(0 < 1)`, `C_∅(0) = 0` and
`C_{5}(0) = 1`, the final vertex. -/
theorem pointedConeFunctor_obj_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2))) :
    J.obj.app (op ⦋0⦌) (nerveEquiv.symm 0, nerveEquiv.symm ⟨∅⟩) = nerveEquiv.symm 0 ∧
    J.obj.app (op ⦋0⦌) (nerveEquiv.symm 0, nerveEquiv.symm ⟨{5}⟩) = nerveEquiv.symm 1 := by
  refine ⟨?_, eq_one_of_isHomTerminal (J.isFinal _ ⟨{5}⟩ (by decide))⟩
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2))) J.obj_empty
  have e : (const (nerveEquiv.symm (⟨∅⟩ : FinInj.{0})) : nerve (Fin 2) ⟶ nerve FinInj.{0}).app
      (op ⦋0⦌) (nerveEquiv.symm 0) = nerveEquiv.symm ⟨∅⟩ := const_app_zero _ _
  rw [← e]
  exact h

/-- On `N(0 < 1)`, `C_S(x) = 1` for every nonempty `S`. -/
theorem PointedConeFunctor.obj_nonempty_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2)))
    (x : (nerve (Fin 2)) _⦋0⦌) (S : FinInj.{0}) (hS : S.set.Nonempty) :
    J.obj.app (op ⦋0⦌) (x, nerveEquiv.symm S) = nerveEquiv.symm 1 := by
  obtain ⟨s, hs⟩ := hS
  let f : (⟨{s}⟩ : FinInj.{0}) ⟶ S := ⟨⟨fun _ ↦ ⟨s, hs⟩, fun a b _ ↦
    Subtype.ext ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm)⟩⟩
  let e : (nerve (Fin 2) ⊗ nerve FinInj.{0}) _⦋1⦌ :=
    ((nerve (Fin 2)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, ComposableArrows.mk₁ f)
  have hx (i : Fin 2) : ((nerve (Fin 2) ⊗ nerve FinInj.{0}).δ i e).1 = x := by
    change (nerve (Fin 2)).map _ ((nerve (Fin 2)).map _ x) = x
    rw [← Functor.map_comp_apply, Subsingleton.elim (_ ≫ _) (𝟙 _),
      Functor.map_id_apply]
  have hd0 : (nerve (Fin 2) ⊗ nerve FinInj.{0}).δ 0 e = (x, nerveEquiv.symm S) :=
    Prod.ext (hx 0) (ComposableArrows.ext₀ rfl)
  have hd1 : (nerve (Fin 2) ⊗ nerve FinInj.{0}).δ 1 e = (x, nerveEquiv.symm ⟨{s}⟩) :=
    Prod.ext (hx 1) (ComposableArrows.ext₀ rfl)
  refine eq_one_of_one_le_obj ?_
  have h1 := eq_one_of_isHomTerminal (J.isFinal x ⟨{s}⟩ (Finset.card_singleton s))
  have hle := le_of_edge_nerve (J.obj.app _ e) (by rw [← δ_naturality_apply, hd1])
    (by rw [← δ_naturality_apply, hd0])
  exact (congrArg (fun v : (nerve (Fin 2)) _⦋0⦌ ↦ v.obj 0) h1).symm.le.trans hle

/-- On `N(0 < 1)`, `C_S(x) = 1` at every nonempty `S ⊆ [m]`, read through `P([m]) ⟶ Fin^i`. -/
theorem PointedConeFunctor.obj_cubeIncl_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2)))
    (x : (nerve (Fin 2)) _⦋0⦌) {m : ℕ}
    (k : (nerve ({U | U.down.Nonempty} : Set (ULift.{0} (Finset (Fin m))))) _⦋0⦌) :
    J.obj.app _ (x, (FinInj.cubeIncl m).app _ ((nerveIncl _).app _ k)) = nerveEquiv.symm 1 := by
  have hk : (nerveIncl ({U | U.down.Nonempty} : Set (ULift.{0} (Finset (Fin m))))).app _ k =
      nerveEquiv.symm (nerveEquiv k).1 :=
    nerveEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
  have hS : (FinInj.cubeIncl m).app _ ((nerveIncl _).app _ k) =
      nerveEquiv.symm ⟨(nerveEquiv k).1.down.map Fin.valEmbedding⟩ :=
    (congrArg _ hk).trans (cubeIncl_app_zero _ _)
  exact (congrArg (fun S ↦ J.obj.app _ (x, S)) hS).trans
    (PointedConeFunctor.obj_nonempty_nerve_fin_two J x _ (nerveEquiv k).2.map)

/-- On `N(0 < 1)`, a `k`-excisive functor has `G(1) ≤ G(0)`: it carries the strongly cocartesian
cube `U ↦ C_U(0)` of a pointed cone (`0` at `∅`, `1` elsewhere) to a cartesian one. -/
theorem le_of_isNExcisive_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2))) (k : ℕ)
    (G : nerve (Fin 2) ⟶ nerve (Fin 2)) (hG : IsNExcisive k G) :
    (G.app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2) : (nerve (Fin 2)) _⦋0⦌)).obj 0 ≤
      (G.app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2) : (nerve (Fin 2)) _⦋0⦌)).obj 0 := by
  let q := lift (const (nerveEquiv.symm (0 : Fin 2))) (FinInj.cubeIncl.{0} (k + 1)) ≫ J.obj
  obtain ⟨c, hc, -, hlim⟩ := hG q (J.isStronglyCocartesian (k + 1) _)
  have hp : nerveIncl ({U | U.down.Nonempty} : Set (ULift.{0} (Finset (Fin (k + 1))))) ≫ q ≫ G =
      const (G.app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2) : (nerve (Fin 2)) _⦋0⦌)) := by
    refine hom_ext_nerve_of_vertices fun a ↦ ?_
    rw [const_app_zero, comp_app_apply', comp_app_apply', comp_app_apply', lift_app',
      const_nerveEquiv_symm_app]
    exact congrArg (G.app _) (PointedConeFunctor.obj_cubeIncl_nerve_fin_two J _ a)
  have h := le_coneApex_of_isLimitCone (𝟙 _) _ hp c hlim
  have e0 : (const (nerveEquiv.symm (0 : Fin 2)) : cube (k + 1) ⟶ nerve (Fin 2)).app (op ⦋0⦌)
      (nerveEquiv.symm ⟨∅⟩) = nerveEquiv.symm 0 := const_nerveEquiv_symm_app _ _
  have e1 : (FinInj.cubeIncl.{0} (k + 1)).app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩) =
      nerveEquiv.symm ⟨∅⟩ :=
    (cubeIncl_app_zero _ _).trans
      (congrArg (fun s ↦ nerveEquiv.symm (⟨s⟩ : FinInj.{0})) (Finset.map_empty _))
  have hq : q.app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩) = nerveEquiv.symm 0 :=
    (congrArg₂ (fun a b ↦ J.obj.app _ (a, b)) e0 e1).trans
      (pointedConeFunctor_obj_nerve_fin_two J).1
  exact h.trans_eq (congrArg (fun v : (nerve (Fin 2)) _⦋0⦌ ↦ v.obj 0)
    (hc.trans (congrArg (G.app _) hq)))

/-- Test (HA 6.1.2.1): a constant functor at a final object is `n`-reduced; here every functor
into a terminal simplicial set, for every `n`. -/
theorem isNReduced_of_isTerminal {C D : SSet.{u}} (hD : IsTerminal D) (n : ℕ+) (F : C ⟶ D) :
    IsNReduced n F := by
  have hF : IsTerminal ((ihom C).obj D) := hD.isTerminalObj (ihom C)
  exact ⟨yonedaEquiv ((isTerminal_coconeSpace hF _).from Δ[0]),
    isReflection_of_isTerminal hF _ (fun _ ↦ isNExcisive_of_isTerminal hD _ _) _,
    isHomTerminal_of_isTerminal hF _⟩

/-- A non-instance: the constant functor `Δ⁰ ⟶ N(0 < 1)` at the non-final vertex `0` is not
`1`-reduced: it is its own `0`-excisive approximation, and `0` is not final. -/
theorem not_isNReduced_one_const_zero_fin_two :
    ¬ IsNReduced 1 (const (nerveEquiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) := by
  rintro ⟨c, ⟨h, hi⟩, hT⟩
  have hle := reflection_apex_le_aux
    (S := fun G ↦ IsNExcisive ((1 : ℕ+) - 1 : ℕ) (homOfVertex G))
    (isNExcisive_diagramVertex_const_zero _ _) _ (yonedaEquiv_symm_eq_const _) c h hi
    (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨e⟩ := nonempty_of_trivialFibrations (hT (diagramVertex
    (const (nerveEquiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))))
  have hge := le_of_homSpace (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)) e
  have h0 := evalAt_diagramVertex_const (C := (Δ[0] : SSet.{0})) (X := nerve (Fin 2))
    (nerveEquiv.symm (0 : Fin 2))    (stdSimplex.obj₀Equiv.symm 0)
  have h1 := evalAt_diagramVertex_const (C := (Δ[0] : SSet.{0})) (X := nerve (Fin 2))
    (nerveEquiv.symm (1 : Fin 2))    (stdSimplex.obj₀Equiv.symm 0)
  exact absurd ((congrArg (fun s : (nerve (Fin 2)) _⦋0⦌ ↦ s.obj 0) h1).symm.le.trans
    (hge.trans (hle.trans (congrArg (fun s : (nerve (Fin 2)) _⦋0⦌ ↦ s.obj 0) h0).le)))
    (by decide)

/-- Two maps out of the nerve of an empty preorder agree. -/
theorem hom_ext_nerve_of_isEmpty {A : Type u} [Preorder A] [IsEmpty A] {X : SSet.{u}}
    (f g : nerve A ⟶ X) : f = g := by
  ext k x
  exact isEmptyElim (x.obj 0)

/-- With one variable, the slice `X ⟶ ∏_{pt} X` followed by the projection is the identity. -/
theorem sliceIncl_punit_comp {X D : SSet.{u}} (x : (∏ᶜ fun _ : PUnit.{u + 1} ↦ X) _⦋0⦌)
    (i : PUnit.{u + 1}) (F : X ⟶ D) :
    sliceIncl (fun _ : PUnit.{u + 1} ↦ X) x i ≫ Pi.π (fun _ : PUnit.{u + 1} ↦ X) PUnit.unit ≫ F =
      F := by
  cases i
  simp [sliceIncl]

/-- The join functor `C_S = id` on `Δ⁰`, `n = 0`. -/
noncomputable def joinFunctorPt : JoinFunctor 0 (Δ[0] : SSet.{0}) where
  obj := snd _ _
  obj_empty := by simp only [lift_snd]
  isStronglyCocartesian := fun _ _ ↦ isColimitOver_of_isTerminal stdSimplex.isTerminalObj₀ _ _ _ _
  isFinal := fun _ _ ↦ isHomTerminal_of_isTerminal stdSimplex.isTerminalObj₀ _

/-- `{0}`, `{1}` and `{0, 1}` as elements of `P_{>0}([1])`. -/
def pZero : 𝒫[1] := ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩

/-- `{1}` in `P_{>0}([1])`. -/
def pOne : 𝒫[1] := ⟨⟨{1}⟩, Finset.singleton_nonempty 1⟩

/-- `{0, 1}` in `P_{>0}([1])`. -/
def pZeroOne : 𝒫[1] := ⟨⟨{0, 1}⟩, Finset.insert_nonempty 0 {1}⟩

end SeveralVariablesSanity

open SeveralVariablesSanity

variable {ι : Type u}

/-- Degenerate case `n = 0`: `[n - 1] = ∅`, so no subset of `[0]` meets it and `B = ∅`. -/
theorem subsetsMeetingInit_zero : subsetsMeetingInit.{u} 0 = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun S hS ↦ by
    obtain ⟨i, -, hi⟩ := hS
    exact absurd hi (Nat.not_lt_zero _)

/-- Test, `n = 1`: `B = {{0}, {0, 1}}` — `{0}` and `{0, 1}` meet `[0] = {0}`, `{1}` does not. -/
theorem subsetsMeetingInit_one :
    pZero.{u} ∈ subsetsMeetingInit 1 ∧ pOne.{u} ∉ subsetsMeetingInit 1 ∧
      pZeroOne.{u} ∈ subsetsMeetingInit 1 :=
  ⟨show ∃ i ∈ ({0} : Finset (Fin 2)), (i : ℕ) < 1 by decide,
    show ¬ ∃ i ∈ ({1} : Finset (Fin 2)), (i : ℕ) < 1 by decide,
    show ∃ i ∈ ({0, 1} : Finset (Fin 2)), (i : ℕ) < 1 by decide⟩

/-- Degenerate case `m = 0`: the empty tuple has no entry containing `n`, so `A_0 = ∅`. -/
theorem tuplesContainingLast_zero_right (n : ℕ) : tuplesContainingLast.{u} n 0 = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun S hS ↦ by
    obtain ⟨i, -⟩ := hS
    exact i.elim0

/-- Test, `n = 1`, `m = 2`: `({0}, {0, 1}) ∈ A_2` and `({0}, {0}) ∉ A_2`. -/
theorem tuplesContainingLast_one_two :
    ![pZero.{u}, pZeroOne.{u}] ∈ tuplesContainingLast 1 2 ∧
      ![pZero.{u}, pZero.{u}] ∉ tuplesContainingLast 1 2 :=
  ⟨show ∃ i : Fin 2, Fin.last 1 ∈ (![pZero.{u}, pZeroOne.{u}] i).1.down by decide,
    show ¬ ∃ i : Fin 2, Fin.last 1 ∈ (![pZero.{u}, pZero.{u}] i).1.down by decide⟩

/-- Characterisation (HA 6.1.2.13, proof): `Pᵐ − Bᵐ ⊆ A_m` — a nonempty subset missing `[n - 1]`
is `{n}`. -/
theorem mem_tuplesContainingLast_of_exists_not_mem {n m : ℕ} (S : Fin m → 𝒫[n])
    (h : ∃ i, S i ∉ subsetsMeetingInit n) : S ∈ tuplesContainingLast n m := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := (S i).2
  have hj' : j = Fin.last n := by
    have hn : ¬ (j : ℕ) < n := fun hlt ↦
      hi (show ∃ k ∈ (S i).1.down, (k : ℕ) < n from ⟨j, hj, hlt⟩)
    have := j.isLt
    exact Fin.ext (by rw [Fin.val_last]; omega)
  exact show ∃ k, Fin.last n ∈ (S k).1.down from ⟨i, hj' ▸ hj⟩

/-- `m = 1`: `(a, F) ↦ (F, f(a)_1)`, the domain `Fun(C, E) × N(P)` of `χ_1`. -/
theorem crossEffectDomainOfTuple_one_app {n : ℕ} {C E : SSet.{u}} {A : Type u} [Preorder A]
    (f : A →o (Fin 1 → 𝒫[n])) (a : A) (F : ((ihom C).obj E) _⦋0⦌) :
    (crossEffectDomainOfTuple (C := C) E 1 f).app (op ⦋0⦌) (nerveEquiv.symm a, F) =
      (F, nerveEquiv.symm (f a 0)) :=
  rfl

/-- Test, `m = 2`: `(a, F) ↦ ((F, f(a)_1), f(a)_2)`, so `χ_2` is `F ∘ C_{S_1} ∘ C_{S_2}` with the
last coordinate outermost. -/
theorem crossEffectDomainOfTuple_two_app {n : ℕ} {C E : SSet.{u}} {A : Type u} [Preorder A]
    (f : A →o (Fin 2 → 𝒫[n])) (a : A) (F : ((ihom C).obj E) _⦋0⦌) :
    (crossEffectDomainOfTuple (C := C) E 2 f).app (op ⦋0⦌) (nerveEquiv.symm a, F) =
      ((F, nerveEquiv.symm (f a 0)), nerveEquiv.symm (f a 1)) :=
  rfl

/-- Degenerate: into a terminal `E` every `U_I` exists. -/
theorem nonempty_restrictedLimit_of_isTerminal {n m : ℕ} {C E : SSet.{u}} (J : JoinFunctor n C)
    (hE : IsTerminal E) (I : Set (Fin m → 𝒫[n])) : Nonempty (J.RestrictedLimit E I) := by
  have hF : IsTerminal ((ihom C).obj E) := hE.isTerminalObj (ihom C)
  exact ⟨{ obj := 𝟙 _
           legs := hF.from _
           legs_zero := hF.hom_ext _ _
           legs_one := hF.hom_ext _ _
           isLimit := fun F ↦ by
             let hC := isTerminal_coneSpace hF (lift (𝟙 _) (const F) ≫
               crossEffectDomainOfTuple E m (OrderHom.Subtype.val (· ∈ I)) ≫ J.crossEffect E m)
             exact ⟨yonedaEquiv (hC.from Δ[0]),
               (excisive_subsingleton_of_isTerminal hF ⦋0⦌).elim _ _, hF.hom_ext _ _,
               isHomTerminal_of_isTerminal hC _⟩ }⟩

/-- Degenerate inhabitant: `U_{P^1}` for the join functor on `Δ⁰`, into `Δ⁰`. -/
theorem nonempty_restrictedLimit_pt :
    Nonempty (joinFunctorPt.RestrictedLimit (Δ[0] : SSet.{0}) (Set.univ : Set (Fin 1 → _))) :=
  nonempty_restrictedLimit_of_isTerminal _ stdSimplex.isTerminalObj₀ _

/-- `U_∅(F)` is the final functor `const 1` into `N(0 < 1)` — the limit of the empty
diagram is a final object, whatever `F`, `C` and the join functor. -/
theorem JoinFunctor.RestrictedLimit.obj_empty_nerve_fin_two {n m : ℕ} {C : SSet.{0}}
    {J : JoinFunctor n C} (U : J.RestrictedLimit (nerve (Fin 2)) (∅ : Set (Fin m → _)))
    (F : ((ihom C).obj (nerve (Fin 2))) _⦋0⦌) (x : C _⦋0⦌) :
    (evalAt (nerve (Fin 2)) x).app _ (U.obj.app _ F) = nerveEquiv.symm 1 := by
  obtain ⟨c, hc, -, hlim⟩ := U.isLimit F
  have h := le_coneApex_of_isLimitCone (evalAt (nerve (Fin 2)) x)
    (diagramVertex (const (nerveEquiv.symm (1 : Fin 2)) : C ⟶ nerve (Fin 2)))
    (hom_ext_nerve_of_isEmpty _ _) c hlim
  have h1 := evalAt_diagramVertex_const (C := C) (X := nerve (Fin 2))
    (nerveEquiv.symm (1 : Fin 2)) x
  have h2 := eq_one_of_one_le_obj
    ((congrArg (fun s : (nerve (Fin 2)) _⦋0⦌ ↦ s.obj 0) h1).symm.le.trans h)
  exact hc ▸ h2

/-- Degenerate case, no variables: every functor is `n⃗`-excisive, `Exc_n⃗(∏_∅, D) = Fun(∗, D)`. -/
theorem excSeparately_of_isEmpty [IsEmpty ι] (n : ι → ℕ) (C : ι → SSet.{u}) (D : SSet.{u}) :
    excSeparately n C D = ⊤ :=
  le_antisymm le_top fun _ _ _ _ i ↦ isEmptyElim i

/-- Degenerate case `D = Δ⁰`: `Exc_n⃗(∏ C_i, Δ⁰) = Fun(∏ C_i, Δ⁰)`. -/
theorem excSeparately_stdSimplex_zero (n : ι → ℕ) (C : ι → SSet.{u}) :
    excSeparately n C Δ[0] = ⊤ :=
  le_antisymm le_top fun _ _ _ _ _ _ ↦ isNExcisive_of_isTerminal stdSimplex.isTerminalObj₀ _ _

/-- Agreement, one variable: `F ∘ pr ∈ Exc_{(k)}(∏_{pt} C, D)` iff `F ∈ Exc_k(C, D)`. -/
theorem mem_excSeparately_punit_iff (k : ℕ) {X D : SSet.{u}} (x₀ : X _⦋0⦌) (F : X ⟶ D) :
    diagramVertex (Pi.π (fun _ : PUnit.{u + 1} ↦ X) PUnit.unit ≫ F) ∈
        (excSeparately (fun _ ↦ k) (fun _ : PUnit.{u + 1} ↦ X) D).obj (op ⦋0⦌) ↔
      IsNExcisive k F := by
  rw [excSeparately, mem_fullSubcomplex_zero, homOfVertex_diagramVertex]
  constructor
  · intro h
    simpa only [sliceIncl_punit_comp] using h PUnit.unit ((Pi.lift fun _ ↦ 𝟙 X).app _ x₀)
  · intro h i x
    rw [sliceIncl_punit_comp]
    exact h

/-- Test, a non-instance: `id : N(0 < 1) ⟶ N(0 < 1)`, as a functor of one variable, is not in
`Exc_{(k)}`: a pointed cone would force `1 = id(1) ≤ id(0) = 0`. -/
theorem diagramVertex_id_not_mem_excSeparately (J : PointedConeFunctor (nerve (Fin 2))) (k : ℕ) :
    diagramVertex (Pi.π (fun _ : PUnit.{1} ↦ nerve (Fin 2)) PUnit.unit ≫ 𝟙 _) ∉
      (excSeparately (fun _ ↦ k) (fun _ : PUnit.{1} ↦ nerve (Fin 2)) (nerve (Fin 2))).obj
        (op ⦋0⦌) := by
  rw [mem_excSeparately_punit_iff k (nerveEquiv.symm 0)]
  intro h
  exact absurd (le_of_isNExcisive_nerve_fin_two J k (𝟙 _) h : (1 : Fin 2) ≤ 0) (by decide)

/-- Agreement, one variable: `F ∘ pr ∈ Fun_*(∏_{pt} C, D)` iff `F` is `1`-reduced. -/
theorem mem_funReducedSeparately_punit_iff {X D : SSet.{u}} (x₀ : X _⦋0⦌) (F : X ⟶ D) :
    diagramVertex (Pi.π (fun _ : PUnit.{u + 1} ↦ X) PUnit.unit ≫ F) ∈
        (funReducedSeparately (fun _ : PUnit.{u + 1} ↦ X) D).obj (op ⦋0⦌) ↔
      IsNReduced 1 F := by
  rw [funReducedSeparately, mem_fullSubcomplex_zero, homOfVertex_diagramVertex]
  constructor
  · intro h
    simpa only [sliceIncl_punit_comp] using h PUnit.unit ((Pi.lift fun _ ↦ 𝟙 X).app _ x₀)
  · intro h i x
    rw [sliceIncl_punit_comp]
    exact h

/-- Test, a non-instance: `const 0 : ∏_{pt} Δ⁰ ⟶ N(0 < 1)` is not reduced (its `P_0` is itself,
and `0` is not final). -/
theorem diagramVertex_const_zero_not_mem_funReducedSeparately :
    diagramVertex (const (nerveEquiv.symm (0 : Fin 2)) :
        (∏ᶜ fun _ : PUnit.{1} ↦ (Δ[0] : SSet.{0})) ⟶ nerve (Fin 2)) ∉
      (funReducedSeparately (fun _ : PUnit.{1} ↦ (Δ[0] : SSet.{0})) (nerve (Fin 2))).obj
        (op ⦋0⦌) := fun h ↦ by
  rw [funReducedSeparately, mem_fullSubcomplex_zero, homOfVertex_diagramVertex] at h
  have h' := h PUnit.unit
    ((Pi.lift fun _ ↦ 𝟙 (Δ[0] : SSet.{0})).app _ (stdSimplex.obj₀Equiv.symm 0))
  exact not_isNReduced_one_const_zero_fin_two (by
    convert h' using 2
    exact (comp_const _ _).symm)

/-- Degenerate case `D = Δ⁰`: every functor is reduced, `Fun_*(∏ C_i, Δ⁰) = Fun(∏ C_i, Δ⁰)`. -/
theorem funReducedSeparately_stdSimplex_zero (C : ι → SSet.{u}) :
    funReducedSeparately C Δ[0] = ⊤ :=
  le_antisymm le_top fun _ _ _ _ _ _ ↦ isNReduced_of_isTerminal stdSimplex.isTerminalObj₀ _ _

/-- `Exc_*(∏ C_i, D) ⊆ Exc(∏ C_i, D)`. -/
theorem excReducedSeparately_le_excSeparately (C : ι → SSet.{u}) (D : SSet.{u}) :
    excReducedSeparately C D ≤ excSeparately (fun _ ↦ 1) C D :=
  inf_le_left

/-- `Exc_*(∏ C_i, D) ⊆ Fun_*(∏ C_i, D)`. -/
theorem excReducedSeparately_le_funReducedSeparately (C : ι → SSet.{u}) (D : SSet.{u}) :
    excReducedSeparately C D ≤ funReducedSeparately C D :=
  inf_le_right

/-- Test, a non-instance: `const 0 : ∏_{pt} Δ⁰ ⟶ N(0 < 1)` is excisive but not multilinear. -/
theorem diagramVertex_const_zero_not_mem_excReducedSeparately :
    diagramVertex (const (nerveEquiv.symm (0 : Fin 2)) :
        (∏ᶜ fun _ : PUnit.{1} ↦ (Δ[0] : SSet.{0})) ⟶ nerve (Fin 2)) ∉
      (excReducedSeparately (fun _ : PUnit.{1} ↦ (Δ[0] : SSet.{0})) (nerve (Fin 2))).obj
        (op ⦋0⦌) := fun h ↦
  diagramVertex_const_zero_not_mem_funReducedSeparately
    (excReducedSeparately_le_funReducedSeparately _ _ _ h)

/-- Degenerate case `D = Δ⁰`: `Exc_*(∏ C_i, Δ⁰) = Fun(∏ C_i, Δ⁰)`. -/
theorem excReducedSeparately_stdSimplex_zero (C : ι → SSet.{u}) :
    excReducedSeparately C Δ[0] = ⊤ := by
  rw [excReducedSeparately, excSeparately_stdSimplex_zero, funReducedSeparately_stdSimplex_zero,
    inf_idem]

end SSet

