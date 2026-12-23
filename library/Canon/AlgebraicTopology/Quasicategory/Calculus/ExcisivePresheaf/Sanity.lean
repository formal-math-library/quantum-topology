import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Exodromy
import Canon.Models.PosetalReflection

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory Opposite

namespace SSet

namespace ExcisivePresheafSanity

/-- A product of final simplicial sets is final. -/
noncomputable def isTerminal_tensor {A B : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun Y ↦ lift (hA.from Y) (hB.from Y))
    fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A pullback of final simplicial sets is final. -/
noncomputable def isTerminal_pullback {A B Z : SSet.{u}} (f : A ⟶ Z) (g : B ⟶ Z) (hA : IsTerminal A)
    (hB : IsTerminal B) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun Y ↦ pullback.lift (hA.from Y) (hB.from Y) (hZ.hom_ext _ _))
    fun _ _ ↦ pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- An iterated exponential `(X^L)^K` of a final `X` is final. -/
noncomputable def isTerminal_ihom {X : SSet.{u}} (hX : IsTerminal X) (K L : SSet.{u}) :
    IsTerminal ((ihom K).obj ((ihom L).obj X)) :=
  (hX.isTerminalObj (ihom L)).isTerminalObj (ihom K)

/-- The mapping spaces of a final simplicial set are final. -/
noncomputable def isTerminal_homSpace {X : SSet.{u}} (hX : IsTerminal X) (x y : X _⦋0⦌) :
    IsTerminal (homSpace X x y) := by
  unfold homSpace
  exact isTerminal_pullback _ _ (hX.isTerminalObj (ihom Δ[1])) stdSimplex.isTerminalObj₀
    (isTerminal_tensor hX hX)

lemma trivialFibrations_toUnit {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) := ⟨⟨hY.from _, hY.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

lemma isHomTerminal_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomTerminal X v :=
  fun w ↦ trivialFibrations_toUnit (isTerminal_homSpace hX w v)

lemma isHomInitial_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomInitial X v :=
  fun w ↦ trivialFibrations_toUnit (isTerminal_homSpace hX v w)

lemma subsingleton_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (m : SimplexCategory) :
    Subsingleton (X.obj (op m)) :=
  ⟨fun _ _ ↦ yonedaEquiv.symm.injective (hX.hom_ext _ _)⟩

/-- The cone space of a diagram in a final simplicial set is final. -/
noncomputable def isTerminal_coneSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coneSpace p) :=
  isTerminal_pullback _ _ (isTerminal_ihom hX K Δ[1]) hX
    (isTerminal_tensor (isTerminal_ihom hX K Δ[0]) (isTerminal_ihom hX K Δ[0]))

/-- The cocone space of a diagram in a final simplicial set is final. -/
noncomputable def isTerminal_coconeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coconeSpace p) :=
  isTerminal_pullback _ _ (isTerminal_ihom hX K Δ[1]) hX
    (isTerminal_tensor (isTerminal_ihom hX K Δ[0]) (isTerminal_ihom hX K Δ[0]))

/-- A subcomplex of a final simplicial set containing every simplex is final. -/
noncomputable def isTerminal_toSSet {X : SSet.{u}} (hX : IsTerminal X) (A : X.Subcomplex)
    (hA : ∀ m σ, σ ∈ A.obj m) : IsTerminal (A : SSet.{u}) :=
  IsTerminal.ofUniqueHom (fun Y ↦ Subcomplex.lift (hX.from Y) fun m _ _ ↦ hA m _)
    fun _ _ ↦ by rw [← cancel_mono A.ι]; exact hX.hom_ext _ _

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

lemma reflection_apex {X : SSet.{u}} {S : X _⦋0⦌ → Prop} {x : X _⦋0⦌}
    {c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌} (h : IsReflection S c) : S (coconeApex c) :=
  (mem_fullSubcomplex_zero (S := fun d ↦ S (coconeApex d))).1 h.1

lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have key : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Y.map f.op y = y := fun f ↦ by
    rw [Subsingleton.elim f (𝟙 _)]; simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
  exact key _

lemma homOfVertex_diagramVertex {K X : SSet.{u}} (p : K ⟶ X) :
    homOfVertex (diagramVertex p) = p := by
  simp only [homOfVertex, diagramVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

lemma isLimitOver_of_isTerminal {P : Type u} [Preorder P] {X : SSet.{u}} (hX : IsTerminal X)
    (q : nerve P ⟶ X) (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a) : IsLimitOver q A b hb := by
  let hC := isTerminal_coneSpace hX (nerveIncl A ≫ q)
  refine ⟨yonedaEquiv (hC.from Δ[0]), ?_, hX.hom_ext _ _, isHomTerminal_of_isTerminal hC _⟩
  exact (subsingleton_of_isTerminal hX ⦋0⦌).elim _ _

lemma isNExcisive_of_isTerminal {C D : SSet.{u}} (hD : IsTerminal D) (n : ℕ) (F : C ⟶ D) :
    IsNExcisive n F :=
  fun _ _ ↦ isLimitOver_of_isTerminal hD _ _ _ _

lemma isReflection_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (S : X _⦋0⦌ → Prop)
    (hS : ∀ v, S v) {x : X _⦋0⦌} (c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌) :
    IsReflection S c := by
  have hA : ∀ m σ, σ ∈ (fullSubcomplex (coconeSpace (yonedaEquiv.symm x))
      fun d ↦ S (coconeApex d)).obj m := fun _ _ _ ↦ hS _
  exact ⟨hA _ c, isHomInitial_of_isTerminal (isTerminal_toSSet (isTerminal_coconeSpace hX _) _ hA)
    _⟩

lemma mapsToColimit_of_isTerminal {K X Y : SSet.{u}} (hY : IsTerminal Y) (G : X ⟶ Y)
    {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) : MapsToColimit G c := by
  let hC := isTerminal_coconeSpace hY (p ≫ G)
  exact ⟨yonedaEquiv (hC.from Δ[0]), (subsingleton_of_isTerminal hY ⦋0⦌).elim _ _,
    (subsingleton_of_isTerminal (isTerminal_ihom hY K Δ[1]) ⦋0⦌).elim _ _,
    isHomInitial_of_isTerminal hC _⟩

lemma isEquivalenceEdge_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (s : X _⦋1⦌) :
    IsEquivalenceEdge s := by
  suffices h : ∀ (x y : X _⦋0⦌) (e : Edge x y),
      IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) from h _ _ (Edge.mk' s)
  intro x y e
  obtain rfl : y = x := (subsingleton_of_isTerminal hX ⦋0⦌).elim _ _
  obtain rfl : e = Edge.id y := Edge.ext ((subsingleton_of_isTerminal hX ⦋1⦌).elim _ _)
  rw [Edge.toTruncated_id]
  erw [Truncated.HomotopyCategory.homMk_id]
  infer_instance

lemma preservesSmallColimits_id (X : SSet.{u}) : PreservesSmallColimits.{w} (𝟙 X) := by
  intro K _ p c hc
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩

lemma nonempty_edge_of_homSpace' (X : SSet.{u}) (x y : X _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) ⟶ X.homSpace x y) : Nonempty (Edge x y) := by
  unfold homSpace at v
  have hv : v ≫ pullback.snd _ _ = 𝟙 _ := stdSimplex.ext₀
  have h' := v ≫= pullback.condition
  rw [← Category.assoc, ← Category.assoc, hv, Category.id_comp] at h'
  obtain ⟨w, hw_def⟩ : ∃ w, w = v ≫ pullback.fst _ _ := ⟨_, rfl⟩
  rw [← hw_def] at h'
  let f : (Δ[1] : SSet.{u}) ⟶ X :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ w) ≫ (ihom.ev Δ[1]).app X
  have key (i : Fin 2) : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f =
      w ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
    simp only [f, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Nat.reduceAdd, stdSimplex.obj₀Equiv_symm_apply, comp_lift, Category.comp_id,
        const_comp, NatTrans.comp_app, comp_apply, lift_fst, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id]
      have hΔ : ∀ g : (Δ[0] : SSet.{u}) ⟶ Δ[0], g = 𝟙 _ := fun _ ↦ stdSimplex.ext₀
      rw [← Category.assoc, hΔ (_ ≫ _), Category.id_comp]
  have h0 : w ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      const x := by
    have := congrArg (· ≫ fst X X) h'
    simp only [Category.assoc] at this
    exact this
  have h1 : w ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      const y := by
    have := congrArg (· ≫ snd X X) h'
    simp only [Category.assoc] at this
    exact this
  refine ⟨Edge.mk (yonedaEquiv f) ?_ ?_⟩
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      stdSimplex.δ_one_eq_const, key, yonedaEquiv_symm_zero]
    exact h0
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      stdSimplex.δ_zero_eq_const, key, yonedaEquiv_symm_zero]
    exact h1

lemma not_isHomTerminal_zero : ¬ IsHomTerminal (nerve (Fin 2)) (nerveEquiv.symm 0) := by
  intro h
  have := h (nerveEquiv.symm 1) (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to ((nerve (Fin 2)).homSpace (nerveEquiv.symm 1)
      (nerveEquiv.symm 0))) (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (toUnit _) (toUnit Δ[0]) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨e⟩ := nonempty_edge_of_homSpace' _ _ _ sq.lift
  have hle := leOfHom (nerve.homEquiv e)
  simp only [Equiv.apply_symm_apply] at hle
  exact absurd hle (by decide)

lemma not_isHomTerminal_of_eq_zero {v : (nerve (Fin 2)) _⦋0⦌} (hv : v = nerveEquiv.symm 0) :
    ¬ IsHomTerminal (nerve (Fin 2)) v :=
  hv ▸ not_isHomTerminal_zero

lemma evalAt_diagramVertex {K X : SSet.{u}} (p : K ⟶ X) (k : K _⦋0⦌) :
    (evalAt X k).app _ (diagramVertex p) = p.app _ k := by
  rw [diagramVertex, ← yonedaEquiv_comp, evalAt, ← Category.assoc]
  have : curry (fst K Δ[0] ≫ p) ≫ lift (const k) (𝟙 _) =
      lift (const k) (𝟙 _) ≫ K ◁ curry (fst K Δ[0] ≫ p) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [comp_lift, comp_const, Category.comp_id, lift_fst, lift_snd, lift_whiskerLeft,
        Category.id_comp]
  rw [this, Category.assoc, ← uncurry_eq, uncurry_curry, lift_fst_assoc, yonedaEquiv_comp,
    yonedaEquiv_const]

lemma evalAt_homEquiv' {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (evalAt Y x).app _ (SimplicialCategory.homEquiv' _ _ f) = f.app _ x := by
  have key : ∀ g : ⦋0⦌ ⟶ ⦋0⦌, X.map g.op x = x := fun g ↦ by
    rw [Subsingleton.elim g (𝟙 _)]; simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
  exact congrArg (f.app _) (key (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))

/-- A map `S ⟶ N(0 < 1)` induces a functor from the homotopy category of `S` to `0 < 1`. -/
noncomputable def hoFunctorToFin2 {S : SSet.{0}} (φ : S ⟶ nerve (Fin 2)) :
    hoFunctor.obj S ⥤ Fin 2 :=
  Truncated.HomotopyCategory.lift (fun x ↦ nerveEquiv (φ.app (op ⦋0⦌) x))
    (fun e ↦ nerve.homEquiv ((Edge.ofTruncated e).map φ)) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ Subsingleton.elim _ _)

/-- `Fun(Δ⁰, N(0 < 1))`, the target of `f_!`, `f_*` along `∅ ⟶ Δ⁰`. -/
abbrev FunPt : SSet.{0} := (ihom (Δ[0] : SSet.{0})).obj (nerve (Fin 2))

/-- The vertex `const i` of `Fun(Δ⁰, N(0 < 1))`. -/
noncomputable abbrev constPt (i : Fin 2) : FunPt _⦋0⦌ :=
  diagramVertex (const (nerveEquiv.symm i) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))

/-- Evaluation `Fun(FunPt, FunPt) ⟶ N(0 < 1)` at `const i`, then at the point. -/
noncomputable abbrev evPt (i : Fin 2) : (ihom FunPt).obj FunPt ⟶ nerve (Fin 2) :=
  evalAt FunPt (constPt i) ≫ evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)

lemma evPt_homEquiv' (i : Fin 2) (g : FunPt ⟶ FunPt) :
    (evPt i).app _ (SimplicialCategory.homEquiv' _ _ g) =
      (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)).app _ (g.app _ (constPt i)) := by
  change (evalAt _ _).app _ ((evalAt FunPt (constPt i)).app _ _) = _
  rw [evalAt_homEquiv']

lemma evalAt_constPt (i : Fin 2) :
    (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)).app _ (constPt i) =
      nerveEquiv.symm i :=
  (evalAt_diagramVertex _ _).trans (const_app_zero _ _)

/-- Restriction of exponentials is precomposition. -/
theorem curry_eHomWhiskerRight {A A' W B : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B) :
    curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- The constant map `B ⟶ B^{Δ⁰}` is `curry snd`. -/
theorem toEHomStdSimplexZero_eq (B : SSet.{u}) :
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
  rw [← curry_eHomWhiskerRight, curry_uncurry]
  change uncurry ℓ ≫ X.evVertex i = _
  rw [← uncurry_natural_right, h, uncurry_natural_left, uncurry_curry, whiskerLeft_snd_assoc,
    toEHomStdSimplexZero_eq]
  refine (Category.assoc _ _ _).symm.trans ((curry_natural_left _ _).symm.trans (congrArg curry ?_))
  exact (whiskerLeft_snd _ _).trans (Category.assoc _ _ _).symm

/-- The leg condition `ev_i ∘ legs = p` of a cone or cocone, uncurried. -/
theorem evVertex_cond_diagram {K X W : SSet.{u}} (ℓ : W ⟶ (ihom K).obj (sHom Δ[1] X)) (α : W ⟶ X)
    (p : K ⟶ X) (i : Fin 2)
    (h : ℓ ≫ (ihom K).map (X.evVertex i) = α ≫ const (diagramVertex (p ≫ X.toEHomStdSimplexZero))) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ W) ≫
      uncurry (uncurry ℓ) = snd Δ[0] (K ⊗ W) ≫ fst K W ≫ p := by
  apply curry_injective
  rw [← curry_eHomWhiskerRight, curry_uncurry]
  change uncurry ℓ ≫ X.evVertex i = _
  have hc : (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) : W ⟶ (ihom K).obj _) =
      curry (fst K W ≫ p ≫ X.toEHomStdSimplexZero) := by
    rw [show (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) : W ⟶ (ihom K).obj _) =
        stdSimplex.isTerminalObj₀.from W ≫ const (diagramVertex (p ≫ X.toEHomStdSimplexZero))
        from (comp_const _ _).symm, ← yonedaEquiv_symm_zero, diagramVertex,
      Equiv.symm_apply_apply, ← curry_natural_left, whiskerLeft_fst_assoc]
  rw [comp_const] at h
  rw [← uncurry_natural_right, h, hc, uncurry_curry, toEHomStdSimplexZero_eq]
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

/-- The target of the edge `x ⟶ apex c` of a cocone under a vertex is the apex. -/
theorem coconeEdge_δ₀ {Y : SSet.{u}} {x : Y _⦋0⦌} (c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌) :
    Y.δ 0 (coconeEdge c) = coconeApex c := by
  have hcond := yonedaEquiv.symm c ≫= pullback.condition
  have h1 := evVertex_cond_apex (yonedaEquiv.symm c ≫ pullback.fst _ _)
    (yonedaEquiv.symm c ≫ pullback.snd _ _) 1
    (by simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hcond)
  have hl : yonedaEquiv.symm (coconeLegs c) = yonedaEquiv.symm c ≫ pullback.fst _ _ :=
    (Equiv.symm_apply_eq _).2
      ((yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))).symm
  have ha : yonedaEquiv.symm (coconeApex c) = yonedaEquiv.symm c ≫ pullback.snd _ _ :=
    (Equiv.symm_apply_eq _).2
      ((yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))).symm
  have e : (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        Δ[1] ◁ lift (𝟙 Δ[0]) (stdSimplex.isTerminalObj₀.from Δ[0]) =
      lift (𝟙 Δ[0]) (lift (𝟙 Δ[0]) (𝟙 Δ[0])) ≫
        (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (Δ[0] ⊗ Δ[0]) :=
    CartesianMonoidalCategory.hom_ext _ _ (by
      simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply,
        IsTerminal.from_self, lift_whiskerLeft, comp_lift, Category.comp_id, IsTerminal.comp_from,
        lift_fst, whiskerRight_tensor, lift_lift_associator_inv_assoc, lift_whiskerRight_assoc,
        lift_whiskerRight, Category.id_comp, lift_lift_associator_hom])
      ((isTerminal_tensor stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀).hom_ext _ _)
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0)]
  unfold coconeEdge
  rw [Equiv.symm_apply_apply, stdSimplex.δ_zero_eq_const, ha]
  refine (congrArg (_ ≫ _ ≫ ·) ((legsMap_eq _).trans (congrArg (fun g ↦ Δ[1] ◁ lift (𝟙 _)
    (stdSimplex.isTerminalObj₀.from _) ≫ uncurry (uncurry g)) hl))).trans ?_
  refine ((reassoc_of% e) (uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _)))).trans
    ((congrArg (_ ≫ ·) h1).trans ?_)
  simp only [lift_snd_assoc, Category.id_comp]

/-- A contractible mapping space has a vertex, hence an edge. -/
lemma nonempty_edge_of_trivialFibrations {X : SSet.{u}} {x y : X _⦋0⦌}
    (h : trivialFibrations (toUnit (X.homSpace x y))) : Nonempty (Edge x y) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to (X.homSpace x y))
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit _) (toUnit Δ[0]) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact nonempty_edge_of_homSpace' _ _ _ sq.lift

/-- The identity cocone under a constant diagram at `x`, with apex `x`. -/
noncomputable def constCocone {K X : SSet.{u}} (x : X _⦋0⦌) (p : K ⟶ X) (hp : p = const x) :
    Δ[0] ⟶ coconeSpace p := by
  subst hp
  exact pullback.lift (curry (const x ≫ constPathMap X)) (const x) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← curry_natural_right,
        Category.assoc, constPathMap_evVertex, comp_const, diagramVertex, ← yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply, ← Category.assoc, comp_const]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← curry_natural_right,
        ← curry_natural_left, whiskerLeft_snd_assoc, Category.assoc, constPathMap_evVertex,
        ← Category.assoc, comp_const])

/-- The apex of the identity cocone at `x` is `x`. -/
lemma coconeApex_constCocone {K X : SSet.{u}} (x : X _⦋0⦌) (p : K ⟶ X) (hp : p = const x) :
    coconeApex (yonedaEquiv (constCocone x p hp)) = x := by
  subst hp
  exact (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv (pullback.lift_snd _ _ _)).trans
    (yonedaEquiv_const _))

/-- The constant functor `Δ⁰ ⟶ N(0 < 1)` at `0` is `0`-excisive: the degenerate edge at `0` is a
limit cone over a one-point diagram. -/
theorem isNExcisive_zero_const_zero :
    IsNExcisive 0 (const (nerveEquiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) := by
  intro q _
  erw [comp_const]
  exact isLimitOver_const_zero _ _ _ ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩

/-- Evaluation `Fun(Δ⁰, N(0 < 1)) ⟶ N(0 < 1)` at the point. -/
noncomputable abbrev evZero : FunPt ⟶ nerve (Fin 2) :=
  evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)

/-- The value in `0 < 1` of a vertex of `Fun(Δ⁰, N(0 < 1))`. -/
noncomputable abbrev valPt (x : FunPt _⦋0⦌) : Fin 2 :=
  nerveEquiv (evZero.app _ x)

lemma valPt_constPt (i : Fin 2) : valPt (constPt i) = i := by
  rw [valPt, evalAt_constPt, Equiv.apply_symm_apply]

lemma valPt_δ_δ (σ : FunPt _⦋2⦌) (i : Fin 2) (j : Fin 3) :
    valPt (FunPt.δ i (FunPt.δ j σ)) =
      nerveEquiv ((nerve (Fin 2)).δ i ((nerve (Fin 2)).δ j (evZero.app _ σ))) := by
  rw [valPt, SimplicialObject.δ, SimplicialObject.δ, NatTrans.naturality_apply,
    NatTrans.naturality_apply]
  rfl

lemma valPt_le_of_isEquivalenceEdge {e : FunPt _⦋1⦌} (he : IsEquivalenceEdge e) :
    valPt (FunPt.δ 0 e) ≤ valPt (FunPt.δ 1 e) := by
  obtain ⟨g, -, -⟩ := he.out
  exact leOfHom ((hoFunctorToFin2 evZero).map g)

/-- An `0`-excisive approximation of `const 0 : Δ⁰ ⟶ N(0 < 1)` has its apex over `0`: the identity
cocone has a `0`-excisive apex, and initiality gives an edge `P_0 F ⟶ F`. -/
lemma valPt_apex_le_zero {x : FunPt _⦋0⦌} (hx : x = constPt 0)
    (c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌) (hc : IsExcisiveApproximation 0 c) :
    valPt (coconeApex c) ≤ 0 := by
  subst hx
  obtain ⟨_, hinit⟩ := hc
  let S := fullSubcomplex (coconeSpace (yonedaEquiv.symm (constPt 0)))
    fun d ↦ IsNExcisive 0 (homOfVertex (coconeApex d))
  let d := yonedaEquiv (constCocone (constPt 0) _ (yonedaEquiv_symm_zero _))
  have hd_apex : coconeApex d = constPt 0 := coconeApex_constCocone _ _ _
  have hd : d ∈ S.obj (op ⦋0⦌) := mem_fullSubcomplex_zero.2 (by
    rw [hd_apex, homOfVertex_diagramVertex]; exact isNExcisive_zero_const_zero)
  obtain ⟨e₁⟩ := nonempty_edge_of_trivialFibrations (hinit ⟨d, hd⟩)
  have h₁ := leOfHom (nerve.homEquiv (e₁.map (S.ι ≫ pullback.snd _ _ ≫ evZero)))
  change valPt (coconeApex c) ≤ valPt (coconeApex d) at h₁
  rwa [hd_apex, valPt_constPt] at h₁

/-- The constant-functor map `N(0 < 1) ⟶ Fun(Δ⁰, N(0 < 1))` sends `v` to `const v`. -/
lemma curry_snd_app (v : (nerve (Fin 2)) _⦋0⦌) :
    (curry (snd (Δ[0] : SSet.{0}) (nerve (Fin 2)))).app _ v =
      diagramVertex (const v : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) := by
  conv_lhs => rw [← yonedaEquiv.apply_symm_apply v]
  rw [← yonedaEquiv_comp, yonedaEquiv_symm_zero, ← curry_natural_left, whiskerLeft_snd,
    comp_const, diagramVertex, comp_const]

/-- The levels of `N(ℤ≥0)` are countable, hence `w`-small. -/
lemma small_seqIndex_obj (n : SimplexCategoryᵒᵖ) : Small.{w} ((seqIndex.{u}).obj n) := by
  have : Countable ((seqIndex.{u}).obj n) :=
    Function.Injective.countable (f := fun F : ComposableArrows (ULift.{u} ℕ) n.unop.len ↦ F.obj)
      fun F G h ↦ CategoryTheory.Functor.ext (congrFun h) fun _ _ _ ↦ Subsingleton.elim _ _
  exact Countable.toSmall _

/-- `N(ℤ≥0)` is `ℵ₀`-filtered: a diagram with finitely many nondegenerate simplices has finitely
many vertices, and the thin cocone at their maximum is a cocone. -/
lemma isCardinalFiltered_seqIndex : IsCardinalFiltered.{w} Cardinal.aleph0 (seqIndex.{u}) := by
  refine ⟨inferInstance, fun A p hA ↦ ?_⟩
  rw [Cardinal.lift_aleph0, Cardinal.lift_lt_aleph0, Cardinal.lt_aleph0_iff_finite] at hA
  have : Finite (A _⦋0⦌) := Finite.of_injective
    (fun a ↦ (⟨0, ⟨a, by rw [nondegenerate_zero]; trivial⟩⟩ : Σ n : ℕ, A.nonDegenerate n))
    fun a b h ↦ by simpa only [Sigma.mk.injEq, heq_eq_eq, Subtype.mk.injEq, true_and] using h
  have := Fintype.ofFinite (A _⦋0⦌)
  let f : A _⦋0⦌ → ℕ := fun a ↦ (nerveEquiv (C := ULift.{u} ℕ) (p.app _ a)).down
  let M : ℕ := Finset.univ.sup f
  exact ⟨HT.Witnesses.AlgebraicTopology.Quasicategory.Exodromy.mkCocone p
    (HT.Witnesses.AlgebraicTopology.Quasicategory.Exodromy.thinNerve _) (nerveEquiv.symm ⟨M⟩)
    fun a ↦ by
      change nerveEquiv (p.app _ a) ≤ nerveEquiv (nerveEquiv.symm _)
      rw [Equiv.apply_symm_apply]
      exact Finset.le_sup (f := f) (Finset.mem_univ a)⟩

noncomputable def homSpaceMap {X Y : SSet.{u}} (f : X ⟶ Y) (a b : X _⦋0⦌) :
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

instance {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌) : IsIso (homSpaceMap f a b) := by
  unfold homSpaceMap
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso (𝟙 (Δ[0] : SSet.{u})) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  apply pullback.map_isIso

/-- Contractibility (`toUnit` a trivial fibration) is invariant under isomorphism. -/
theorem trivialFibrations_toUnit_of_iso {H H' : SSet.{u}} (e : H ≅ H')
    (h : trivialFibrations (toUnit H)) : trivialFibrations (toUnit H') := by
  rw [show toUnit H' = e.inv ≫ toUnit H from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h

/-- Initial vertices are invariant under isomorphism. -/
theorem isHomInitial_of_iso {P Q : SSet.{u}} (e : P ≅ Q) {v : P _⦋0⦌}
    (h : IsHomInitial P v) : IsHomInitial Q (e.hom.app _ v) := by
  intro w
  obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
    ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
  exact trivialFibrations_toUnit_of_iso (asIso (homSpaceMap e.hom v w)) (h w)

/-- An initial simplicial set has no simplices. -/
theorem isEmpty_obj_of_isInitial {K : SSet.{u}} (hK : IsInitial K) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (K.obj n) :=
  ⟨fun k ↦ by
    have := ((hK.to (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet).app n k).2
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at this⟩

/-- An exponential with initial exponent is final. -/
noncomputable def isTerminalIhomOfIsInitial {K : SSet.{u}} (hK : IsInitial K) (Y : SSet.{u}) :
    IsTerminal ((ihom K).obj Y) :=
  IsTerminal.ofUniqueHom (fun W ↦ curry (fst K W ≫ hK.to Y)) fun _ _ ↦
    uncurry_injective (by ext n ⟨k, _⟩; exact (isEmpty_obj_of_isInitial hK n).elim k)

/-- Under a diagram indexed by an initial simplicial set, a cocone is its apex: the projection
`coconeSpace p ⟶ X` is an isomorphism. -/
theorem isIso_coconeSpace_snd_of_isInitial {K X : SSet.{u}} (hK : IsInitial K) (p : K ⟶ X) :
    IsIso (pullback.snd _ _ : coconeSpace p ⟶ X) := by
  have h₁ := isTerminalIhomOfIsInitial hK (sHom Δ[1] X)
  have h₂ := isTerminal_tensor (isTerminalIhomOfIsInitial hK (sHom Δ[0] X))
    (isTerminalIhomOfIsInitial hK (sHom Δ[0] X))
  have : IsIso (lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1))) :=
    ⟨⟨h₁.from _, h₁.hom_ext _ _, h₂.hom_ext _ _⟩⟩
  infer_instance

/-- The coproduct of the empty family of points is initial. -/
noncomputable def isInitialSigmaFinZero :
    IsInitial (∐ (fun _ : ULift.{u} (Fin 0) ↦ (Δ[0] : SSet.{u}))) :=
  IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc fun i ↦ i.down.elim0) fun _ _ ↦
    Sigma.hom_ext _ _ fun i ↦ i.down.elim0

/-- The vertex `1` of `N(0 < 1)` is not initial: `Map(1, 0)` is empty. -/
lemma not_isHomInitial_one : ¬ IsHomInitial (nerve (Fin 2)) (nerveEquiv.symm 1) := by
  intro h
  obtain ⟨e⟩ := nonempty_edge_of_trivialFibrations (h (nerveEquiv.symm 0))
  have hle := leOfHom (nerve.homEquiv e)
  simp only [Equiv.apply_symm_apply] at hle
  exact absurd hle (by decide)

/-- The constant-functor map `S ⟶ Fun(Δ⁰, S)` on an `n`-simplex `x`, through the Yoneda
bijection. -/
theorem curry_snd_app_eq_yonedaEquiv {S : SSet.{u}} {n : ℕ} (x : S _⦋n⦌) :
    (curry (snd (Δ[0] : SSet.{u}) S)).app _ x =
      yonedaEquiv (curry (snd (Δ[0] : SSet.{u}) Δ[n] ≫ yonedaEquiv.symm x)) := by
  conv_lhs => rw [← yonedaEquiv.apply_symm_apply x]
  rw [← yonedaEquiv_comp, ← curry_natural_left, whiskerLeft_snd]

/-- The degenerate edge `σ₀ s` classifies the constant map `Δ[1] ⟶ S` at `s`. -/
theorem yonedaEquiv_symm_σ_zero {S : SSet.{u}} (s : S _⦋0⦌) :
    yonedaEquiv.symm (S.σ 0 s) = (const s : Δ[1] ⟶ S) := by
  rw [SimplicialObject.σ, ← yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_zero, comp_const]

/-- The value at a vertex `a` of a vertex of `Fun(A, B)` is its component at `a`. -/
lemma evalAt_app_eq_happ {A B : SSet.{u}} (a : A _⦋0⦌) (x : ((ihom A).obj B) _⦋0⦌) :
    (evalAt B a).app _ x = AdditiveInvariantSanity.Pos.happ x _ (𝟙 _) a := by
  have key : ∀ g : ⦋0⦌ ⟶ ⦋0⦌, A.map g.op a = a := fun g ↦ by
    rw [Subsingleton.elim g (𝟙 _)]; simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
  exact congrArg (AdditiveInvariantSanity.Pos.happ x _ (𝟙 _))
    (key (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))

/-- The component of `const i : Δ⁰ ⟶ N(0 < 1)` at a vertex of `Δ⁰` is `i`. -/
lemma happ_constPt (i : Fin 2) (a : (Δ[0] : SSet.{0}) _⦋0⦌) :
    AdditiveInvariantSanity.Pos.happ (constPt i) _ (𝟙 _) a = nerveEquiv.symm i :=
  (evalAt_app_eq_happ a (constPt i)).symm.trans
    ((evalAt_diagramVertex _ _).trans (const_app_zero _ _))

/-- `Fun(∅, N(0 < 1))`, the source of `f_!` and `f_*` along `∅ ⟶ Δ⁰`, is posetal. -/
noncomputable def posetalFunBot : AdditiveInvariantSanity.Pos.Posetal
    ((ihom ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})).obj (nerve (Fin 2))) :=
  AdditiveInvariantSanity.Pos.ihomPosetal (AdditiveInvariantSanity.Pos.nervePosetal (Fin 2)) _

/-- `Fun(Δ⁰, N(0 < 1))` is posetal. -/
noncomputable def posetalFunPt : AdditiveInvariantSanity.Pos.Posetal FunPt :=
  AdditiveInvariantSanity.Pos.ihomPosetal (AdditiveInvariantSanity.Pos.nervePosetal (Fin 2)) _

/-- Evaluating at the point and taking the constant functor is the identity of
`Fun(Δ⁰, N(0 < 1))`. -/
lemma evZero_comp_curry_snd : evZero ≫ curry (snd _ _) = 𝟙 FunPt := by
  change evalAt (K := Δ[0]) (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0) ≫ curry (snd _ _) = _
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_id_eq_ev, evalAt,
    ← Category.assoc]
  conv_rhs => rw [← Category.id_comp ((ihom.ev Δ[0]).app (nerve (Fin 2)))]
  congr 1
  exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl

/-- A vertex of `Fun(Δ⁰, N(0 < 1))` is determined by its value at the point. -/
lemma eq_of_valPt_eq {a b : FunPt _⦋0⦌} (h : valPt a = valPt b) : a = b := by
  have ha : (evZero ≫ curry (snd _ _)).app _ a = a := by rw [evZero_comp_curry_snd]; rfl
  have hb : (evZero ≫ curry (snd _ _)).app _ b = b := by rw [evZero_comp_curry_snd]; rfl
  rw [← ha, ← hb]
  exact congrArg ((curry (snd (Δ[0] : SSet.{0}) (nerve (Fin 2)))).app _)
    (nerveEquiv.injective h)

end ExcisivePresheafSanity

open ExcisivePresheafSanity

/-- A vertex of `Exc^n_c(C, D)` is an `n`-excisive functor.
Catalogue: ht-not-exc-n-c-c-d-n-excisive-functors-preserving-filtered-colimits. -/
theorem isNExcisive_of_mem_excFiltered {n : ℕ} {C D : SSet.{u}} {F : ((ihom C).obj D) _⦋0⦌}
    (h : F ∈ (excFiltered.{w} n C D).obj (op ⦋0⦌)) : IsNExcisive n (homOfVertex F) :=
  (mem_fullSubcomplex_zero.1 h).1

/-- A vertex of `Exc^n_c(C, D)` preserves small filtered colimits.
Catalogue: ht-not-exc-n-c-c-d-n-excisive-functors-preserving-filtered-colimits. -/
theorem preservesFilteredColimits_of_mem_excFiltered {n : ℕ} {C D : SSet.{u}}
    {F : ((ihom C).obj D) _⦋0⦌} (h : F ∈ (excFiltered.{w} n C D).obj (op ⦋0⦌)) :
    PreservesFilteredColimits.{w} (homOfVertex F) :=
  (mem_fullSubcomplex_zero.1 h).2

/-- Into a final ∞-category, `Exc^n_c(C, D)` is all of `Fun(C, D)`.
Catalogue: ht-not-exc-n-c-c-d-n-excisive-functors-preserving-filtered-colimits. -/
theorem excFiltered_eq_top_of_isTerminal (n : ℕ) (C : SSet.{u}) {D : SSet.{u}}
    (hD : IsTerminal D) : excFiltered.{w} n C D = ⊤ :=
  le_antisymm le_top fun _ _ _ _ ↦
    ⟨isNExcisive_of_isTerminal hD _ _, fun _ _ _ c _ _ ↦ mapsToColimit_of_isTerminal hD _ c⟩

/-- A functor preserving small filtered colimits preserves sequential colimits: `N(ℤ≥0)` has
countable levels and is `ℵ₀`-filtered.
Catalogue: ht-not-exc-n-c-c-d-n-excisive-functors-preserving-filtered-colimits. -/
theorem PreservesFilteredColimits.preservesSequentialColimits {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : PreservesFilteredColimits.{w} F) : PreservesSequentialColimits F :=
  fun p c hc ↦ hF _ small_seqIndex_obj p c isCardinalFiltered_seqIndex hc

/-- The `n = 0` piece of `boundedCoproductsAlong j` is spanned by the initial objects: a vertex is
an empty coproduct iff it is initial.
Catalogue: ht-not-p-n-c-presheaves-that-are-coproducts-of-at-most-n-representa. -/
theorem mem_boundedCoproductsAlong_zero_iff {C X : SSet.{u}} (j : C ⟶ X) (x : X _⦋0⦌) :
    x ∈ (boundedCoproductsAlong j 0).obj (op ⦋0⦌) ↔ IsHomInitial X x := by
  unfold boundedCoproductsAlong
  rw [mem_fullSubcomplex_zero]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨m, hm, p, c, -, hc, rfl⟩
    obtain rfl : m = 0 := Nat.le_zero.1 hm
    have := isIso_coconeSpace_snd_of_isInitial isInitialSigmaFinZero p
    exact isHomInitial_of_iso (asIso (pullback.snd _ _ : coconeSpace p ⟶ X)) hc
  · let p := isInitialSigmaFinZero.{u}.to X
    have := isIso_coconeSpace_snd_of_isInitial isInitialSigmaFinZero p
    let e := (asIso (pullback.snd _ _ : coconeSpace p ⟶ X)).symm
    refine ⟨0, le_rfl, p, e.hom.app _ x, fun i ↦ i.down.elim0, ?_, ?_⟩
    · exact isHomInitial_of_iso e hx
    · exact e.hom_inv_id_app_apply _ x

/-- In `X = N(0 < 1)` the vertex `1` is not in the `n = 0` piece: it is not initial.
Catalogue: ht-not-p-n-c-presheaves-that-are-coproducts-of-at-most-n-representa. -/
theorem not_mem_boundedCoproductsAlong_zero_one :
    nerveEquiv.symm 1 ∉
      (boundedCoproductsAlong (𝟙 (nerve (Fin 2))) 0).obj (op ⦋0⦌) :=
  fun h ↦ not_isHomInitial_one ((mem_boundedCoproductsAlong_zero_iff _ _).1 h)

/-- `f^*` sends the functor `g : Y ⟶ C` to `g ∘ f`.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem restrictAlong_diagramVertex {X Y C : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ C) :
    (restrictAlong f C).app _ (diagramVertex g) = diagramVertex (f ≫ g) := by
  rw [diagramVertex, diagramVertex, restrictAlong, ← yonedaEquiv_comp]
  congr 1

/-- Along the identity, the identity is a left Kan extension.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem nonempty_leftKanExtension_id (X C : SSet.{u}) [Quasicategory C] :
    Nonempty (LeftKanExtension (𝟙 X) C) :=
  ⟨{ obj := 𝟙 _
     adj := by
       rw [show restrictAlong (𝟙 X) C = 𝟙 _ by rw [restrictAlong, pre_id]; rfl]
       exact Bicategory.Adjunction.id _ }⟩

/-- Along the identity, the identity is a right Kan extension.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem nonempty_rightKanExtension_id (X C : SSet.{u}) [Quasicategory C] :
    Nonempty (RightKanExtension (𝟙 X) C) :=
  ⟨{ obj := 𝟙 _
     adj := by
       rw [show restrictAlong (𝟙 X) C = 𝟙 _ by rw [restrictAlong, pre_id]; rfl]
       exact Bicategory.Adjunction.id _ }⟩

/-- Along `∅ ⟶ Δ⁰` into `N(0 < 1)`, `f_!` picks an initial object, so the functor picking `1` is
not a left Kan extension: the counit `f_! f^* ⟶ id` at `const 0` would be an edge `1 ⟶ 0`.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem not_exists_leftKanExtension_const_one :
    ¬ ∃ L : LeftKanExtension (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (nerve (Fin 2)),
      L.obj = const (constPt 1) := by
  rintro ⟨L, hL⟩
  have h := leOfHom ((hoFunctorToFin2 (evPt 0)).map L.adj.counit.base)
  change nerveEquiv ((evPt 0).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _
      (restrictAlong _ _ ≫ L.obj))) ≤
    nerveEquiv ((evPt 0).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (𝟙 FunPt))) at h
  have e₁ : (evPt 0).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _
      (restrictAlong (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (nerve (Fin 2)) ≫
        L.obj)) = nerveEquiv.symm 1 := by
    rw [evPt_homEquiv', hL]
    exact (congrArg (fun z ↦ (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)).app
      (op ⦋0⦌) z) (const_app_zero (constPt 1) _)).trans (evalAt_constPt 1)
  have e₀ : (evPt 0).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (𝟙 FunPt)) =
      nerveEquiv.symm 0 :=
    (evPt_homEquiv' 0 _).trans (evalAt_constPt 0)
  rw [e₁, e₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact absurd h (by decide)

/-- Along `∅ ⟶ Δ⁰` into `N(0 < 1)`, `f_*` picks a final object, so the functor picking `0` is not
a right Kan extension: the unit `id ⟶ f_* f^*` at `const 1` would be an edge `1 ⟶ 0`.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem not_exists_rightKanExtension_const_zero :
    ¬ ∃ R : RightKanExtension (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (nerve (Fin 2)),
      R.obj = const (constPt 0) := by
  rintro ⟨R, hR⟩
  have h := leOfHom ((hoFunctorToFin2 (evPt 1)).map R.adj.unit.base)
  change nerveEquiv ((evPt 1).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (𝟙 FunPt))) ≤
    nerveEquiv ((evPt 1).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _
      (restrictAlong _ _ ≫ R.obj))) at h
  have e₀ : (evPt 1).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _
      (restrictAlong (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (nerve (Fin 2)) ≫
        R.obj)) = nerveEquiv.symm 0 := by
    rw [evPt_homEquiv', hR]
    exact (congrArg (fun z ↦ (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)).app
      (op ⦋0⦌) z) (const_app_zero (constPt 0) _)).trans (evalAt_constPt 0)
  have e₁ : (evPt 1).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (𝟙 FunPt)) =
      nerveEquiv.symm 1 :=
    (evPt_homEquiv' 1 _).trans (evalAt_constPt 1)
  rw [e₁, e₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact absurd h (by decide)

/-- Along `∅ ⟶ Δ⁰` into `N(0 < 1)`, the constant functor at `0` is a left Kan extension: the
colimit of the empty diagram is the initial object `0`. The unit lives over `Fun(∅, N(0 < 1))`,
a point; the counit at `x` is the edge `0 ⟶ x`.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem exists_leftKanExtension_const_zero :
    ∃ L : LeftKanExtension (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (nerve (Fin 2)),
      L.obj = const (constPt 0) :=
  ⟨{ obj := const (constPt 0)
     adj := AdditiveInvariantSanity.Pos.adjOfLe (A := ⟨_, inferInstance⟩)
       (B := ⟨_, inferInstance⟩) posetalFunBot posetalFunPt _ _
       (fun _ x ↦ ((isEmpty_obj_of_isInitial Subcomplex.isInitialBot _).false x).elim)
       (fun b a ↦ by
         change (AdditiveInvariantSanity.Pos.happ
           ((const (constPt 0) : _ ⟶ FunPt).app _ _) _ (𝟙 _) a).obj 0 ≤ _
         rw [const_app_zero, happ_constPt]
         exact Fin.zero_le _) }, rfl⟩

/-- Along `∅ ⟶ Δ⁰` into `N(0 < 1)`, the constant functor at `1` is a right Kan extension: the
limit of the empty diagram is the final object `1`. The unit at `x` is the edge `x ⟶ 1`; the
counit lives over `Fun(∅, N(0 < 1))`, a point.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem exists_rightKanExtension_const_one :
    ∃ R : RightKanExtension (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (nerve (Fin 2)),
      R.obj = const (constPt 1) :=
  ⟨{ obj := const (constPt 1)
     adj := AdditiveInvariantSanity.Pos.adjOfLe (A := ⟨_, inferInstance⟩)
       (B := ⟨_, inferInstance⟩) posetalFunPt posetalFunBot _ _
       (fun b a ↦ by
         change _ ≤ (AdditiveInvariantSanity.Pos.happ
           ((const (constPt 1) : _ ⟶ FunPt).app _ _) _ (𝟙 _) a).obj 0
         rw [const_app_zero, happ_constPt]
         exact Fin.le_last _)
       (fun _ x ↦ ((isEmpty_obj_of_isInitial Subcomplex.isInitialBot _).false x).elim) }, rfl⟩

/-- Along `∅ ⟶ Δ⁰` into `N(0 < 1)`, the left Kan extension is the constant functor at `0` and
nothing else: the counit at `const 0` is an edge `f_! ⟶ 0`, and `0` is least.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem leftKanExtension_obj_eq_const_zero
    (L : LeftKanExtension (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (nerve (Fin 2))) :
    L.obj = const (constPt 0) := by
  refine posetalFunPt.hom_ext _ _ fun v ↦ (eq_of_valPt_eq ?_).trans (const_app_zero _ _).symm
  rw [valPt_constPt]
  have h := leOfHom ((hoFunctorToFin2 (evPt 0)).map L.adj.counit.base)
  change nerveEquiv ((evPt 0).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _
      (restrictAlong _ _ ≫ L.obj))) ≤
    nerveEquiv ((evPt 0).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (𝟙 FunPt))) at h
  have hv : (restrictAlong (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (nerve (Fin 2))).app _
      (constPt 0) = v :=
    (subsingleton_of_isTerminal (isTerminalIhomOfIsInitial Subcomplex.isInitialBot _) ⦋0⦌).elim
      _ _
  have e₁ : (evPt 0).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _
      (restrictAlong (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (nerve (Fin 2)) ≫ L.obj)) =
        evZero.app _ (L.obj.app _ v) := by
    rw [evPt_homEquiv', ← hv]
    rfl
  have e₀ : (evPt 0).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (𝟙 FunPt)) =
      nerveEquiv.symm 0 :=
    (evPt_homEquiv' 0 _).trans (evalAt_constPt 0)
  rw [e₁, e₀, Equiv.apply_symm_apply] at h
  exact le_antisymm h (Fin.zero_le _)

/-- Along `∅ ⟶ Δ⁰` into `N(0 < 1)`, the right Kan extension is the constant functor at `1` and
nothing else: the unit at `const 1` is an edge `1 ⟶ f_*`, and `1` is greatest.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem rightKanExtension_obj_eq_const_one
    (R : RightKanExtension (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (nerve (Fin 2))) :
    R.obj = const (constPt 1) := by
  refine posetalFunPt.hom_ext _ _ fun v ↦ (eq_of_valPt_eq ?_).trans (const_app_zero _ _).symm
  rw [valPt_constPt]
  have h := leOfHom ((hoFunctorToFin2 (evPt 1)).map R.adj.unit.base)
  change nerveEquiv ((evPt 1).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (𝟙 FunPt))) ≤
    nerveEquiv ((evPt 1).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _
      (restrictAlong _ _ ≫ R.obj))) at h
  have hv : (restrictAlong (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (nerve (Fin 2))).app _
      (constPt 1) = v :=
    (subsingleton_of_isTerminal (isTerminalIhomOfIsInitial Subcomplex.isInitialBot _) ⦋0⦌).elim
      _ _
  have e₀ : (evPt 1).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _
      (restrictAlong (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (nerve (Fin 2)) ≫ R.obj)) =
        evZero.app _ (R.obj.app _ v) := by
    rw [evPt_homEquiv', ← hv]
    rfl
  have e₁ : (evPt 1).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (𝟙 FunPt)) =
      nerveEquiv.symm 1 :=
    (evPt_homEquiv' 1 _).trans (evalAt_constPt 1)
  rw [e₀, e₁, Equiv.apply_symm_apply] at h
  exact le_antisymm (Fin.le_last _) h

/-- Handedness of a left Kan extension: its unit is a 2-cell `𝟙 ⟶ f_! ≫ f^*` on `C^X`, its counit
a 2-cell `f^* ≫ f_! ⟶ 𝟙` on `C^Y`, and their zigzag at `f_!` is the identity of `f_!` (up to the
unitors): `f_!` is the left adjoint.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem leftKanExtension_leftZigzag {X Y : SSet.{u}} (f : X ⟶ Y) (C : SSet.{u}) [Quasicategory C]
    (L : LeftKanExtension f C) :
    Bicategory.leftZigzag L.adj.unit L.adj.counit =
      (Bicategory.leftUnitor (ObjectProperty.homMk L.obj :
        (⟨(ihom X).obj C, inferInstance⟩ : QCat.{u}) ⟶ ⟨(ihom Y).obj C, inferInstance⟩)).hom ≫
        (Bicategory.rightUnitor _).inv :=
  L.adj.left_triangle

/-- Handedness of a right Kan extension: its unit is a 2-cell `𝟙 ⟶ f^* ≫ f_*` on `C^Y`, its
counit a 2-cell `f_* ≫ f^* ⟶ 𝟙` on `C^X`, and their zigzag at `f_*` is the identity of `f_*` (up
to the unitors): `f_*` is the right adjoint.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem rightKanExtension_rightZigzag {X Y : SSet.{u}} (f : X ⟶ Y) (C : SSet.{u})
    [Quasicategory C] (R : RightKanExtension f C) :
    Bicategory.rightZigzag R.adj.unit R.adj.counit =
      (Bicategory.rightUnitor (ObjectProperty.homMk R.obj :
        (⟨(ihom X).obj C, inferInstance⟩ : QCat.{u}) ⟶ ⟨(ihom Y).obj C, inferInstance⟩)).hom ≫
        (Bicategory.leftUnitor _).inv :=
  R.adj.right_triangle

/-- The functors named by the vertices of `Fun_S(C, D)` are the maps over `S`.
Catalogue: ht-not-exc-c-d. -/
theorem diagramVertex_mem_funRelative_iff {S C D : SSet.{u}} (p : C ⟶ S) (q : D ⟶ S)
    (F : C ⟶ D) : diagramVertex F ∈ (funRelative p q).obj (op ⦋0⦌) ↔ F ≫ q = p := by
  change uncurry (yonedaEquiv.symm (diagramVertex F)) ≫ q = fst _ _ ≫ p ↔ _
  simp only [diagramVertex, Equiv.symm_apply_apply, uncurry_curry, Category.assoc]
  constructor
  · intro h
    simpa only [lift_fst_assoc, Category.id_comp] using
      lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫= h
  · intro h
    rw [h]

/-- Over `p = const s : Δ⁰ ⟶ S` and `q = 𝟙 S`, the constant functor at an `n`-simplex `x` of `S`
is an `n`-simplex of `Fun_S(Δ⁰, S)` iff `x` is the constant simplex at `s`.
Catalogue: ht-not-exc-c-d. -/
theorem curry_snd_app_mem_funRelative_const_iff {S : SSet.{u}} (s : S _⦋0⦌) {n : ℕ}
    (x : S _⦋n⦌) : (curry (snd (Δ[0] : SSet.{u}) S)).app _ x ∈
        (funRelative (const s : (Δ[0] : SSet.{u}) ⟶ S) (𝟙 S)).obj (op ⦋n⦌) ↔
      yonedaEquiv.symm x = const s := by
  change uncurry (yonedaEquiv.symm _) ≫ 𝟙 S = fst _ _ ≫ const s ↔ _
  rw [curry_snd_app_eq_yonedaEquiv, Equiv.symm_apply_apply, uncurry_curry, Category.comp_id,
    comp_const]
  constructor
  · intro h
    simpa only [lift_snd_assoc, comp_const, Category.id_comp] using
      lift (stdSimplex.isTerminalObj₀.from Δ[n]) (𝟙 Δ[n]) ≫= h
  · intro h
    rw [h, comp_const]

/-- `Fun_S(C, D)` is not full in `Fun(C, D)`: a loop `e ≠ id` at `s` gives an edge of
`Fun(Δ⁰, S)` whose endpoints lie over `S` (along `p = const s`, `q = 𝟙 S`) but which does not.
Catalogue: ht-not-exc-c-d. -/
theorem edge_not_mem_funRelative_of_ne_id {S : SSet.{u}} {s : S _⦋0⦌} (e : S.Edge s s)
    (he : e ≠ Edge.id s) :
    (∀ i : Fin 2, ((ihom Δ[0]).obj S).δ i ((curry (snd (Δ[0] : SSet.{u}) S)).app _ e.edge) ∈
        (funRelative (const s : (Δ[0] : SSet.{u}) ⟶ S) (𝟙 S)).obj (op ⦋0⦌)) ∧
      (curry (snd (Δ[0] : SSet.{u}) S)).app _ e.edge ∉
        (funRelative (const s : (Δ[0] : SSet.{u}) ⟶ S) (𝟙 S)).obj (op ⦋1⦌) := by
  refine ⟨fun i ↦ ?_, fun h ↦ he (Edge.ext ?_)⟩
  · have : ((ihom Δ[0]).obj S).δ i ((curry (snd (Δ[0] : SSet.{u}) S)).app _ e.edge) =
        (curry (snd (Δ[0] : SSet.{u}) S)).app _ (S.δ i e.edge) :=
      (NatTrans.naturality_apply (curry (snd (Δ[0] : SSet.{u}) S)) _ e.edge).symm
    rw [this, curry_snd_app_mem_funRelative_const_iff, yonedaEquiv_symm_zero]
    fin_cases i
    · exact congrArg const e.tgt_eq
    · exact congrArg const e.src_eq
  · rw [curry_snd_app_mem_funRelative_const_iff, ← yonedaEquiv_symm_σ_zero] at h
    rw [Edge.id_edge]
    exact yonedaEquiv.symm.injective h

/-- `Fun_S(C, D)` is the fibre, not the full subcategory on the maps over `S`: in the nerve `S`
of the one-object category `ℤ/2`, with `C = Δ⁰`, `D = S`, `p = const s`, `q = 𝟙 S`, the edge of
`Fun(Δ⁰, S)` at the non-identity loop `f` is not in `Fun_S(Δ⁰, S)`, although both its endpoints
are.
Catalogue: ht-not-exc-c-d. -/
theorem curry_snd_loop_not_mem_funRelative :
    let S := nerve (SingleObj (Multiplicative (ZMod 2)))
    let s : S _⦋0⦌ := nerveEquiv.symm (SingleObj.star _)
    let f : SingleObj.star (Multiplicative (ZMod 2)) ⟶ SingleObj.star _ :=
      Multiplicative.ofAdd (1 : ZMod 2)
    let E := (curry (snd (Δ[0] : SSet.{0}) S)).app _ (nerve.edgeMk f).edge
    (∀ i : Fin 2, ((ihom Δ[0]).obj S).δ i E ∈ (funRelative (const s) (𝟙 S)).obj (op ⦋0⦌)) ∧
      E ∉ (funRelative (const s) (𝟙 S)).obj (op ⦋1⦌) := by
  intro S s f E
  refine edge_not_mem_funRelative_of_ne_id (nerve.edgeMk f) fun h ↦ ?_
  have h' := congrArg nerve.homEquiv (h.trans (nerve.edgeMk_id _).symm)
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk, SingleObj.id_as_one] at h'
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  exact hne h'

/-- `Exc^?(∏ C_s, D) ⊆ Fun^?(∏ C_s, D)`: multilinear functors are reduced.
Catalogue: ht-not-the-subcategories-fun-d-and-exc-d. -/
theorem excSequential_le_funReducedSequential {ι : Type u} (C : ι → SSet.{u}) (D : SSet.{u}) :
    excSequential C D ≤ funReducedSequential C D := by
  intro _ _ h f
  exact ⟨(h f).1.1, (h f).2⟩

/-- The constant functor `Δ⁰ ⟶ N(0 < 1)` at `0` (one variable) is not in `Fun^?`: it is not
reduced.
Catalogue: ht-not-the-subcategories-fun-d-and-exc-d. -/
theorem diagramVertex_const_zero_not_mem_funReducedSequential :
    diagramVertex (const (nerveEquiv.symm (0 : Fin 2)) :
      ∏ᶜ (fun _ : PUnit.{1} ↦ (Δ[0] : SSet.{0})) ⟶ nerve (Fin 2)) ∉
      (funReducedSequential (fun _ : PUnit.{1} ↦ (Δ[0] : SSet.{0})) (nerve (Fin 2))).obj
        (op ⦋0⦌) := by
  intro h
  have h1 := (mem_fullSubcomplex_zero.1 h).1
  rw [homOfVertex_diagramVertex] at h1
  have h2 := h1 (yonedaEquiv (Pi.lift fun _ ↦ 𝟙 _))
    ⟨PUnit.unit, isHomTerminal_of_isTerminal stdSimplex.isTerminalObj₀ _⟩
  exact not_isHomTerminal_of_eq_zero (const_app_zero _ _) h2

/-- Into a final ∞-category, `Exc^?(∏ C_s, D)` is all of `Fun(∏ C_s, D)`.
Catalogue: ht-not-the-subcategories-fun-d-and-exc-d. -/
theorem excSequential_eq_top_of_isTerminal {ι : Type u} (C : ι → SSet.{u}) {D : SSet.{u}}
    (hD : IsTerminal D) : excSequential C D = ⊤ :=
  le_antisymm le_top fun _ _ _ _ ↦
    ⟨⟨fun _ _ ↦ isHomTerminal_of_isTerminal hD _,
      fun _ _ ↦ isNExcisive_of_isTerminal hD _ _⟩, fun _ c _ ↦ mapsToColimit_of_isTerminal hD _ c⟩

/-- Into a final ∞-category every transformation is a jet equivalence.
Catalogue: ht-def-jet-equivalence. -/
theorem isJetEquivalence_of_isTerminal {C D : SSet.{u}} (hD : IsTerminal D)
    (α : ((ihom C).obj D) _⦋1⦌) : IsJetEquivalence α := by
  intro n
  let hE : IsTerminal ((ihom C).obj D) := hD.isTerminalObj (ihom C)
  have hs := subsingleton_of_isTerminal hE
  exact ⟨yonedaEquiv ((isTerminal_coconeSpace hE _).from Δ[0]),
    yonedaEquiv ((isTerminal_coconeSpace hE _).from Δ[0]), yonedaEquiv (hE.from Δ[2]),
    yonedaEquiv (hE.from Δ[2]),
    isReflection_of_isTerminal hE _ (fun _ ↦ isNExcisive_of_isTerminal hD _ _) _,
    isReflection_of_isTerminal hE _ (fun _ ↦ isNExcisive_of_isTerminal hD _ _) _,
    (hs ⦋1⦌).elim _ _, (hs ⦋1⦌).elim _ _, (hs ⦋1⦌).elim _ _, (hs ⦋1⦌).elim _ _,
    isEquivalenceEdge_of_isTerminal hE _⟩

/-- An edge `const 0 ⟶ const 1` of `Fun(Δ⁰, N(0 < 1))` is not a jet equivalence: `const 0` is
`0`-excisive, so `P_0(const 0)` lies over `0`, while `P_0(const 1)` lies over `1` and an
equivalence `P_0(const 0) ⟶ P_0(const 1)` would give `1 ≤ 0`.
Catalogue: ht-def-jet-equivalence. -/
theorem not_isJetEquivalence_const_zero_one {α : FunPt _⦋1⦌} (h₁ : FunPt.δ 1 α = constPt 0)
    (h₀ : FunPt.δ 0 α = constPt 1) : ¬ IsJetEquivalence α := by
  intro h
  obtain ⟨cF, cG, σ, τ, hF, -, hσ₂, -, hτ₂, hτ₁, he⟩ := h 0
  have hs1 : valPt (FunPt.δ 0 (FunPt.δ 2 σ)) = 1 := by rw [hσ₂, h₀, valPt_constPt]
  have hs : valPt (FunPt.δ 0 (FunPt.δ 2 σ)) ≤ valPt (FunPt.δ 0 (FunPt.δ 1 σ)) := by
    rw [valPt_δ_δ, valPt_δ_δ]
    exact leOfHom ((evZero.app _ σ).map (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  have ht2 : valPt (FunPt.δ 0 (FunPt.δ 1 σ)) = valPt (FunPt.δ 0 (FunPt.δ 0 τ)) := by
    rw [← hτ₁, valPt_δ_δ, valPt_δ_δ]
    rfl
  have ht1 : valPt (FunPt.δ 1 (FunPt.δ 0 τ)) = valPt (FunPt.δ 0 (FunPt.δ 2 τ)) := by
    rw [valPt_δ_δ, valPt_δ_δ]
    rfl
  have hF0 : valPt (FunPt.δ 0 (FunPt.δ 2 τ)) ≤ 0 := by
    rw [hτ₂, coconeEdge_δ₀]
    exact valPt_apex_le_zero h₁ cF hF
  have key := hs.trans (ht2.le.trans ((valPt_le_of_isEquivalenceEdge he).trans (ht1.le.trans hF0)))
  rw [hs1] at key
  exact absurd key (by decide)

/-- The edge `const 0 ⟶ const 1` of `Fun(Δ⁰, N(0 < 1))` (the image of `0 ⟶ 1` under the constant
functor map) exists and is not a jet equivalence: jet equivalences exclude a non-invertible edge.
Catalogue: ht-def-jet-equivalence. -/
theorem exists_not_isJetEquivalence :
    ∃ α : FunPt _⦋1⦌, FunPt.δ 1 α = constPt 0 ∧ FunPt.δ 0 α = constPt 1 ∧
      ¬ IsJetEquivalence α := by
  let E := (nerve.edgeMk (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)).map
    (curry (snd (Δ[0] : SSet.{0}) (nerve (Fin 2))))
  have h₁ : FunPt.δ 1 E.edge = constPt 0 := E.src_eq.trans (curry_snd_app _)
  have h₀ : FunPt.δ 0 E.edge = constPt 1 := E.tgt_eq.trans (curry_snd_app _)
  exact ⟨E.edge, h₁, h₀, not_isJetEquivalence_const_zero_one h₁ h₀⟩

/-- The source of a jet equivalence has an `n`-excisive approximation `P_n F` for every `n`.
Catalogue: ht-def-jet-equivalence. -/
theorem IsJetEquivalence.exists_approximation {C D : SSet.{u}} {α : ((ihom C).obj D) _⦋1⦌}
    (h : IsJetEquivalence α) (n : ℕ) :
    ∃ c : (coconeSpace (yonedaEquiv.symm (((ihom C).obj D).δ 1 α))) _⦋0⦌,
      IsExcisiveApproximation n c :=
  let ⟨c, _, _, _, hc, _⟩ := h n
  ⟨c, hc⟩

end SSet
