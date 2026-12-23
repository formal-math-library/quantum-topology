import Canon.AlgebraicTopology.Quasicategory.Enriched.Basic

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {N V : SSet.{u}}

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

/-- Every edge is coCartesian for an identity map. -/
private lemma isCocartesianEdge_id' {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ
        fac_left := sq.w.symm.trans (Category.comp_id _)
        fac_right := Category.comp_id _ }⟩⟩

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A → C` over `S`. -/
private def vertexOfHom {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The functor named by `vertexOfHom F` is `F`. -/
private lemma toHom_vertexOfHom {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
private lemma toHom_comp' {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- `Δ[0]` is a Kan complex. -/
private instance kanComplex_stdSimplex_zero : (Δ[0] : SSet.{u}).KanComplex := by
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  infer_instance

/-- The empty simplicial set. -/
abbrev enrichedBasicEmptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

/-- The empty simplicial set has no simplices. -/
private lemma emptySSet_isEmpty (n : SimplexCategoryᵒᵖ) :
    IsEmpty (enrichedBasicEmptySSet.{u}.obj n) :=
  ⟨fun x => by simpa only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] using x.2⟩

/-- The empty simplicial set is a Kan complex (no horn maps into it). -/
private instance kanComplex_emptySSet : enrichedBasicEmptySSet.{u}.KanComplex :=
  KanComplex.iff.2 fun _ i f _ => ((emptySSet_isEmpty _).false
    (yonedaEquiv (f (i.succAbove 0) (Fin.succAbove_ne i 0)))).elim

/-- Over the identity, `Fun_S(A, S)` has at most one simplex in each degree. -/
private lemma subsingleton_relativeFunctorSpace_id {A S : SSet.{u}} (f : A ⟶ S)
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((relativeFunctorSpace f (𝟙 S)).obj n) := by
  induction n using Opposite.rec with | op n => ?_
  obtain ⟨n⟩ := n
  refine ⟨fun x y => yonedaEquiv.symm.injective ?_⟩
  have key : ∀ z : (relativeFunctorSpace f (𝟙 S)) _⦋n⦌, yonedaEquiv.symm z ≫ pullback.fst _ _ =
      yonedaEquiv.symm z ≫ pullback.snd _ _ ≫ const (yonedaEquiv (curry (fst A Δ[0] ≫ f))) :=
    fun z => by
      rw [← pullback.condition, ((congrArg (pullback.fst ((ihom A).map (𝟙 S))
        (const (yonedaEquiv (curry (fst A Δ[0] ≫ f)))) ≫ ·)
          (CategoryTheory.Functor.map_id (ihom A) S)).trans (Category.comp_id _))]
  have hs : yonedaEquiv.symm x ≫ pullback.snd _ _ = yonedaEquiv.symm y ≫ pullback.snd _ _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  apply pullback.hom_ext
  · rw [key, key, ← Category.assoc, hs, Category.assoc]
  · exact hs

/-- If every set of `n`-simplices of `X` has at most one element, then so does every set
of `n`-simplices of a simplicial subset `A` of `X`. -/
private lemma subsingleton_subcomplex {X : SSet.{u}} (A : X.Subcomplex)
    (h : ∀ n, Subsingleton (X.obj n)) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((A : SSet.{u}).obj n) :=
  ⟨fun a b => Subtype.ext ((h n).elim _ _)⟩

/-- The algebra `Δ_Sᵒᵖ → Δᵒᵖ` in the terminal monoidal ∞-category `𝟙 : Δᵒᵖ → Δᵒᵖ`. -/
def terminalAlgebra (S : SSet.{u}) : (enrichedCategoriesOn S (𝟙 deltaOpNerve.{u})) _⦋0⦌ :=
  ⟨vertexOfHom (q := 𝟙 deltaOpNerve.{u}) (operatorsOnSpace S)
      (Category.comp_id (operatorsOnSpace S)),
    mem_largestWith_zero
    (R := fun v => ∀ e, IsPlanarInertEdge (operatorsOnSpace S) e →
      IsPlanarInertEdge (𝟙 _) ((relativeFunctorSpace.toHom v).app _ e))
    fun e he => by rw [toHom_vertexOfHom]; exact ⟨he.1, isCocartesianEdge_id' _⟩⟩

/-- `Alg_{Δ_Sᵒᵖ}(Δᵒᵖ)` has at most one simplex in each degree. -/
private lemma subsingleton_categories (S : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((enrichedCategoriesOn S (𝟙 deltaOpNerve.{u})).obj n) :=
  subsingleton_subcomplex _ (subsingleton_relativeFunctorSpace_id _) n

/-- The functor named by `terminalAlgebra S` is the structure map of `Δ_Sᵒᵖ`. -/
private lemma terminalAlgebra_toHom (S : SSet.{u}) :
    relativeFunctorSpace.toHom (terminalAlgebra S).1 = operatorsOnSpace S :=
  toHom_vertexOfHom _ (Category.comp_id (operatorsOnSpace S))

/-- The V-∞-category on a Kan complex `S` in the terminal monoidal ∞-category. -/
def terminalCategoricalAlgebra (S : SSet.{u}) [S.KanComplex] :
    CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u}) :=
  ⟨S, inferInstance, terminalAlgebra S⟩

/-- The V-∞-category with one object in the terminal monoidal ∞-category (`V = *`).
-/
def pointCategoricalAlgebra : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u}) :=
  terminalCategoricalAlgebra Δ[0]

/-- For `V = *` the functor of a V-∞-category is the structure map of `Δ_Sᵒᵖ`. -/
private lemma toHom_terminal (C : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})) :
    C.toHom = operatorsOnSpace C.obj :=
  (Category.comp_id _).symm.trans (toHom_comp' C.alg.1)

/-- For `V = *` every map of spaces of objects is a V-functor. -/
def terminalHomOf (C D : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})) (f : C.obj ⟶ D.obj) :
    C.Hom D where
  map := f
  trans := fst _ _ ≫ operatorsOnSpace C.obj
  trans_zero := by rw [ι₀_fst_assoc, toHom_terminal]
  trans_one := by rw [ι₁_fst_assoc, toHom_terminal D]; rfl
  trans_over := Category.comp_id _

/-- The two-point discrete simplicial set `{a, b}` (constant on `Bool`). -/
abbrev enrichedBasicTwoPoint : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The vertex `a` of the two-point set. -/
abbrev twoPointA : enrichedBasicTwoPoint.{u} _⦋0⦌ := ULift.up false

/-- The vertex `b` of the two-point set. -/
abbrev twoPointB : enrichedBasicTwoPoint.{u} _⦋0⦌ := ULift.up true

private lemma twoPoint_app {k : ℕ} (f : Δ[k] ⟶ enrichedBasicTwoPoint.{u})
    {m : SimplexCategoryᵒᵖ} (t : Δ[k].obj m) : f.app m t = yonedaEquiv f := by
  have := yonedaEquiv_symm_app_objEquiv_symm (X := enrichedBasicTwoPoint.{u}) (yonedaEquiv f)
    (stdSimplex.objEquiv t)
  simpa only [Functor.const_obj_obj, Equiv.symm_apply_apply, Functor.const_obj_map, id_apply]
    using this

private lemma twoPoint_comp {k m : ℕ} (a : Δ[m] ⟶ Δ[k]) (f : Δ[k] ⟶ enrichedBasicTwoPoint.{u}) :
    yonedaEquiv (a ≫ f) = yonedaEquiv f := by
  rw [yonedaEquiv_comp]
  exact twoPoint_app f _

/-- The two-point discrete set is a Kan complex (horns in it are constant). -/
instance kanComplex_twoPoint : enrichedBasicTwoPoint.{u}.KanComplex := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  have key : ∀ j (hj : j ≠ i), yonedaEquiv (f j hj) = yonedaEquiv (f j₀ hj₀) := by
    cases n with
    | zero =>
      intro j hj
      have h1 := Fin.val_ne_of_ne hj
      have h2 := Fin.val_ne_of_ne hj₀
      have h3 := j.isLt
      have h4 := j₀.isLt
      obtain rfl : j = j₀ := Fin.ext (by omega)
      rfl
    | succ n =>
      have h2 : ∀ j k (hj : j ≠ i) (hk : k ≠ i), j < k →
          yonedaEquiv (f j hj) = yonedaEquiv (f k hk) := fun j k hj hk hjk => by
        have := congrArg yonedaEquiv (hf j k hj hk hjk)
        rwa [twoPoint_comp, twoPoint_comp] at this
      intro j hj
      rcases lt_trichotomy j j₀ with h | rfl | h
      · exact h2 _ _ _ _ h
      · rfl
      · exact (h2 _ _ _ _ h).symm
  obtain ⟨v, hv⟩ : ∃ v : ULift.{u} Bool, yonedaEquiv (f j₀ hj₀) = v := ⟨_, rfl⟩
  rw [hv] at key
  refine ⟨(yonedaEquiv (X := enrichedBasicTwoPoint.{u}) (n := ⦋n + 1⦌)).symm v,
    fun j hj => yonedaEquiv.injective ?_⟩
  rw [twoPoint_comp, Equiv.apply_symm_apply, key]

/-- The two-point set is a set of objects. -/
theorem isSetOfObjects_twoPoint : IsSetOfObjects enrichedBasicTwoPoint.{u} := fun _ x => ⟨x, rfl⟩

/-- The two vertices of the two-point set differ. -/
theorem twoPoint_ne : twoPointA.{u} ≠ twoPointB :=
  fun h => Bool.false_ne_true (congrArg ULift.down h)

/-- Every vertex of the two-point set is `a` or `b`. -/
theorem twoPoint_cases (x : enrichedBasicTwoPoint.{u} _⦋0⦌) : x = twoPointA ∨ x = twoPointB := by
  obtain ⟨b⟩ := x
  cases b
  exacts [Or.inl rfl, Or.inr rfl]

/-- The V-∞-category with two objects `a`, `b` in the terminal monoidal ∞-category (`V = *`).
Degenerate: every mapping object is trivial. -/
def twoPointCategoricalAlgebra : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u}) :=
  terminalCategoricalAlgebra enrichedBasicTwoPoint

/-- A functor `Δ_Sᵒᵖ → N` over `Δᵒᵖ` is an `N`-enriched ∞-category iff it preserves inert edges:
fails if the inert condition is dropped (every functor) or strengthened (all edges to inert).
Catalogue: ht-def-enrichment-in-a-generalized-non-symmetric-operad. -/
theorem exists_enrichedCategoriesOn_iff (S : SSet.{u}) (ρ : N ⟶ deltaOpNerve.{u})
    (F : (relativeFunctorSpace (operatorsOnSpace S) ρ) _⦋0⦌) :
    (∃ C : (enrichedCategoriesOn S ρ) _⦋0⦌, C.1 = F) ↔
      ∀ e, IsPlanarInertEdge (operatorsOnSpace S) e →
        IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom F).app _ e) := by
  constructor
  · rintro ⟨C, rfl⟩
    exact of_mem_largestWith (R := fun v => ∀ e, IsPlanarInertEdge (operatorsOnSpace S) e →
      IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e)) C.2
  · exact fun h => ⟨⟨F, mem_largestWith_zero (R := fun v => ∀ e,
      IsPlanarInertEdge (operatorsOnSpace S) e →
        IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e)) h⟩, rfl⟩

/-- Degenerate case `N = Δᵒᵖ` (the terminal operad): `Alg_{Δ_Sᵒᵖ}(Δᵒᵖ)` has exactly one vertex,
and its functor is the structure map `Δ_Sᵒᵖ → Δᵒᵖ`; fails if all edges (not only inert ones) must
go to inert edges (the structure map is then no algebra).
Catalogue: ht-def-enrichment-in-a-generalized-non-symmetric-operad. -/
theorem existsUnique_enrichedCategoriesOn_id (S : SSet.{u}) :
    ∃! C : (enrichedCategoriesOn S (𝟙 deltaOpNerve.{u})) _⦋0⦌,
      relativeFunctorSpace.toHom C.1 = operatorsOnSpace S :=
  ⟨terminalAlgebra S, terminalAlgebra_toHom S,
    fun C _ => (subsingleton_categories S _).elim C (terminalAlgebra S)⟩

/-- For `V = *`, a simplicial set `S` is the space of objects of a V-∞-category iff `S` is a Kan
complex; fails if an ∞-category (not a space) of objects is allowed.
Catalogue: ht-def-v-enriched-category-2. -/
theorem exists_categoricalAlgebraOnSpace_obj_iff (S : SSet.{u}) :
    (∃ C : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u}), C.obj = S) ↔ S.KanComplex := by
  constructor
  · rintro ⟨C, rfl⟩
    exact C.kan
  · exact fun h => ⟨⟨S, h, terminalAlgebra S⟩, rfl⟩

/-- A V-∞-category is an algebra: its functor `Δ_Sᵒᵖ → V^⊗` carries inert edges to inert edges;
fails if the carrier is any functor over `Δᵒᵖ`.
Catalogue: ht-def-v-enriched-category-2. -/
theorem CategoricalAlgebraOnSpace.toHom_preservesInert {ρ : N ⟶ deltaOpNerve.{u}}
    (C : CategoricalAlgebraOnSpace ρ) (e : (operatorsOn C.obj) _⦋1⦌)
    (he : IsPlanarInertEdge (operatorsOnSpace C.obj) e) :
    IsPlanarInertEdge ρ (C.toHom.app _ e) :=
  (exists_enrichedCategoriesOn_iff C.obj ρ C.alg.1).1 ⟨C.alg, rfl⟩ e he

/-- A V-∞-category lies over `Δᵒᵖ`: `Δ_Sᵒᵖ → V^⊗ → Δᵒᵖ` is the structure map of `Δ_Sᵒᵖ`.
Catalogue: ht-def-v-enriched-category-2. -/
theorem CategoricalAlgebraOnSpace.toHom_comp_proj {ρ : N ⟶ deltaOpNerve.{u}}
    (C : CategoricalAlgebraOnSpace ρ) : C.toHom ≫ ρ = operatorsOnSpace C.obj :=
  toHom_comp' C.alg.1

/-- The simplices of a space isomorphic to `Δ[0]` are unique in each degree. -/
private lemma eq_of_iso_stdSimplex_zero {S : SSet.{u}} (i : S ≅ Δ[0]) (n : SimplexCategoryᵒᵖ)
    (s t : S.obj n) : s = t := by
  induction n using Opposite.rec with | op n => ?_
  obtain ⟨n⟩ := n
  have hs : i.hom.app _ s = i.hom.app _ t :=
    stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  simpa only [Iso.hom_inv_id_app_apply] using congrArg (i.inv.app _) hs

/-- Two partial labels with the same domain of definition, valued in a type with at most
one element, agree. -/
private lemma option_eq_of_isSome_iff {α : Type*} (h : ∀ a b : α, a = b) {o₁ o₂ : Option α}
    (ho : o₁.isSome = true ↔ o₂.isSome = true) : o₁ = o₂ := by
  cases o₁ with
  | none => cases o₂ with
    | none => rfl
    | some b => simp only [Option.isSome_none, Bool.false_eq_true, Option.isSome_some,
        iff_true] at ho
  | some a => cases o₂ with
    | none => simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, iff_false,
        not_true_eq_false] at ho
    | some b => rw [h a b]

/-- The structure map `N((el [n] ↦ {0,…,n})ᵒᵖ) → N(Δᵒᵖ)` underlying `Δ_Sᵒᵖ`. -/
private abbrev elemsProj : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) :
    SSet.{u}) ⟶ deltaOpNerve.{u} :=
  uliftFunctor.map (nerveMap (CategoryOfElements.π (forget SimplexCategory)).op)

/-- Over a space with one simplex in each degree, a simplex `g` of `Δᵒᵖ` lifts to `Δ_Sᵒᵖ`
(every label that may be defined is). -/
private def liftOperatorsOn {S : SSet.{u}} (pt : ∀ n, S.obj n) (hS : ∀ n (s t : S.obj n), s = t)
    {k : ℕ} (g : deltaOpNerve.{u} _⦋k⦌) : (operatorsOn S) _⦋k⦌ := by
  classical
  exact ⟨(g, fun m f v =>
      if deltaOpNerve.map f.op g = elemsProj.app m v then some (pt m) else none),
    fun m f v => by dsimp only; split <;> simp_all,
    fun m m' θ f v s hs => by
      dsimp only at hs ⊢
      split_ifs at hs with h
      rw [if_pos, hS _ (pt m') (S.map θ s)]
      rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply, h]
      exact (NatTrans.naturality_apply elemsProj θ v).symm⟩

/-- Test (GH Example 2.4.6): in `[0]_V` (one object `a`, the unit algebra) the endomorphism
object `C(a, a)` is a unit of `V`; fails if `[0]_V` only sends inert edges to coCartesian edges, or
if the pair `(a, a)` need not lie over `[1]`.
Catalogue: ht-def-v-enriched-category-2. -/
theorem CategoricalAlgebraOnSpace.isMonoidalUnit_toHom_of_isUnit {q : V ⟶ deltaOpNerve.{u}}
    {C : CategoricalAlgebraOnSpace q} (hC : C.IsUnit) {x : (operatorsOn C.obj) _⦋0⦌}
    {a : C.obj _⦋0⦌} (hx : IsObjectPair x a a) : IsMonoidalUnit q (C.toHom.app _ x) := by
  obtain ⟨i⟩ := hC.1
  have hS := eq_of_iso_stdSimplex_zero i
  let g : deltaOpNerve.{u} _⦋1⦌ :=
    ULift.up (ComposableArrows.mk₁ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
  let e := liftOperatorsOn (fun n => C.obj.map (SimplexCategory.const n.unop ⦋0⦌ 0).op a) hS g
  have hg : deltaOpNerve.map (SimplexCategory.δ (0 : Fin 2)).op g = x.1.1 := by
    rw [hx.1]
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have he : (operatorsOn C.obj).δ 0 e = x := by
    apply Subtype.ext
    apply Prod.ext
    · exact hg
    · funext m f v
      have h1 := ((operatorsOn C.obj).δ 0 e).2.1 m f v
      rw [show ((operatorsOn C.obj).δ 0 e).1.1 = x.1.1 from hg, ← x.2.1 m f v] at h1
      exact option_eq_of_isSome_iff (hS m) h1
  refine ⟨C.toHom.app _ e, ?_, hC.2 e, ?_⟩
  · rw [← he]
    exact (NatTrans.naturality_apply C.toHom _ e).symm
  · exact congrArg (fun φ => φ.app _ e) C.toHom_comp_proj

/-- `Δ_fᵒᵖ` preserves identities.
Catalogue: ht-con-alg-cat-n-the-category-of-categorical-algebras-space-of-obje. -/
theorem operatorsOnSpaceMap_id (S : SSet.{u}) : operatorsOnSpaceMap (𝟙 S) = 𝟙 _ := by
  ext n x
  all_goals first
    | rfl
    | (rename_i m g v; cases x.1.2 m g v <;> rfl)
    | (simp only [op_unop, operatorsOnSpaceMap, NatTrans.id_app, TypeCat.hom_ofHom,
        TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, Option.map_eq_some_iff, id_apply,
        exists_eq_right])

/-- `Δ_fᵒᵖ` preserves composition: `Δ_{f ≫ g}ᵒᵖ = Δ_fᵒᵖ ≫ Δ_gᵒᵖ`.
Catalogue: ht-con-alg-cat-n-the-category-of-categorical-algebras-space-of-obje. -/
theorem operatorsOnSpaceMap_comp {S T W : SSet.{u}} (f : S ⟶ T) (g : T ⟶ W) :
    operatorsOnSpaceMap (f ≫ g) = operatorsOnSpaceMap f ≫ operatorsOnSpaceMap g := by
  ext n x
  all_goals first
    | rfl
    | (rename_i m g v; cases x.1.2 m g v <;> rfl)
    | (simp only [op_unop, operatorsOnSpaceMap, NatTrans.comp_app, TypeCat.hom_ofHom,
        TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, Option.map_eq_some_iff, comp_apply,
        Option.map_map, Function.comp_apply])

/-- For `V = *` a V-functor is determined by its map of spaces of objects: the transformation is
pinned over `Δᵒᵖ`; fails if the transformation need not lie over `Δᵒᵖ`.
Catalogue: ht-con-alg-cat-n-the-category-of-categorical-algebras-space-of-obje. -/
theorem CategoricalAlgebraOnSpace.Hom.ext_terminal
    {C D : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})} {F G : C.Hom D} (h : F.map = G.map) :
    F = G := by
  obtain ⟨m, t, _, _, ht⟩ := F
  obtain ⟨m', t', _, _, ht'⟩ := G
  obtain rfl : m = m' := h
  obtain rfl : t = t' := (Category.comp_id t).symm.trans (ht.trans (ht'.symm.trans
    (Category.comp_id t')))
  rfl

/-- For `V = *` every map of spaces `f : S → T` is a V-functor, with the constant
transformation. -/
def terminalHom {S T : SSet.{u}} [S.KanComplex] [T.KanComplex] (f : S ⟶ T) :
    (terminalCategoricalAlgebra S).Hom (terminalCategoricalAlgebra T) where
  map := f
  trans := fst _ _ ≫ operatorsOnSpace S
  trans_zero := (terminalAlgebra_toHom S).symm
  trans_one := (congrArg (operatorsOnSpaceMap f ≫ ·) (terminalAlgebra_toHom T)).symm
  trans_over := Category.comp_id _

/-- For `V = *` there is a V-functor between the V-∞-categories on Kan complexes `S`, `T` iff there
is a map of spaces `S → T`; fails if V-functors run from `T` to `S`.
Catalogue: ht-con-alg-cat-n-the-category-of-categorical-algebras-space-of-obje. -/
theorem nonempty_hom_terminalCategoricalAlgebra_iff (S T : SSet.{u}) [S.KanComplex]
    [T.KanComplex] : Nonempty ((terminalCategoricalAlgebra S).Hom (terminalCategoricalAlgebra T)) ↔
      Nonempty (S ⟶ T) :=
  ⟨fun ⟨F⟩ => ⟨F.map⟩, fun ⟨f⟩ => ⟨terminalHom f⟩⟩

/-- The identity V-functor of the one-object V-∞-category for `V = *`. -/
def pointHom : (pointCategoricalAlgebra.{u}).Hom pointCategoricalAlgebra :=
  terminalHom (𝟙 _)

/-- The V-functor `[0]_* → {a, b}` picking out the object `b`, for `V = *` (not an identity).
Degenerate: `V = *`, constant transformation. -/
def pointToTwoPointHom : (pointCategoricalAlgebra.{u}).Hom twoPointCategoricalAlgebra :=
  terminalHom (yonedaEquiv.symm twoPointB)

/-- Test for `V = *`: the arrows of `Algcat(*)` over a map of spaces `f : S → T` exist, and go
from the algebra on `S` to the one on `T`; fails if the arrows are reversed.
Catalogue: ht-def-category-of-categorical-algebras-algcat-v. -/
theorem exists_hom_terminalCategoricalAlgebra {S T : SSet.{u}} [S.KanComplex] [T.KanComplex]
    (f : S ⟶ T) : ∃ F : terminalCategoricalAlgebra S ⟶ terminalCategoricalAlgebra T,
      CategoricalAlgebraOnSpace.Hom.map F = f :=
  ⟨terminalHom f, rfl⟩

/-- A functor `(Δ_Sᵒᵖ)_triv → V^⊗` over `Δᵒᵖ` is a V-graph iff it preserves inert edges; fails if
the inert condition is dropped or if the source is `Δ_Sᵒᵖ` instead of `(Δ_Sᵒᵖ)_triv`.
Catalogue: ht-def-category-of-v-graphs-graph-v. -/
theorem exists_enrichedGraphsOn_iff (S : SSet.{u}) (q : V ⟶ deltaOpNerve.{u})
    (F : (relativeFunctorSpace (trivialGeneralizedOperadProj (operatorsOnSpace S)) q) _⦋0⦌) :
    (∃ G : (enrichedGraphsOn S q) _⦋0⦌, G.1 = F) ↔
      ∀ e, IsPlanarInertEdge (trivialGeneralizedOperadProj (operatorsOnSpace S)) e →
        IsPlanarInertEdge q ((relativeFunctorSpace.toHom F).app _ e) := by
  constructor
  · rintro ⟨G, rfl⟩
    exact of_mem_largestWith (R := fun v => ∀ e,
      IsPlanarInertEdge (trivialGeneralizedOperadProj (operatorsOnSpace S)) e →
        IsPlanarInertEdge q ((relativeFunctorSpace.toHom v).app _ e)) G.2
  · exact fun h => ⟨⟨F, mem_largestWith_zero (R := fun v => ∀ e,
      IsPlanarInertEdge (trivialGeneralizedOperadProj (operatorsOnSpace S)) e →
        IsPlanarInertEdge q ((relativeFunctorSpace.toHom v).app _ e)) h⟩, rfl⟩

/-- Restriction along `g` precomposes the functor with `g`. -/
private lemma toHom_precomp' {A A' S C : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S} (g : A' ⟶ A)
    (h : g ≫ f = f') (q : C ⟶ S) (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp g h q).app _ v) =
      g ≫ relativeFunctorSpace.toHom v := by
  have e : (pullback.fst _ _ : relativeFunctorSpace f' q ⟶ _).app _
      ((relativeFunctorSpace.precomp g h q).app _ v) =
        ((pre g).app C).app _ ((pullback.fst _ _ : relativeFunctorSpace f q ⟶ _).app _ v) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, relativeFunctorSpace.precomp,
      pullback.lift_fst, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, homOfVertex, e,
    ← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
    ← uncurry_eq, ← Category.assoc, lift_whiskerRight, ← Category.assoc, comp_lift,
    Category.id_comp, Category.comp_id,
    stdSimplex.isTerminalObj₀.hom_ext (g ≫ stdSimplex.isTerminalObj₀.from A)]

/-- Restricting a V-∞-category `C` along `τ : (Δ_Sᵒᵖ)_triv → Δ_Sᵒᵖ` (`U = τ*`) gives the V-graph
whose functor is `τ ≫ C`; fails if V-graphs are all functors `(Δ_Sᵒᵖ)_triv → V^⊗` over `Δᵒᵖ`
(the restriction then does not land in `Graph∞(V)_S`).
Catalogue: ht-def-category-of-v-graphs-graph-v. -/
theorem toHom_restriction_enrichedGraphsOn {q : V ⟶ deltaOpNerve.{u}}
    (C : CategoricalAlgebraOnSpace q)
    (hτ : ∀ e, IsPlanarInertEdge (trivialGeneralizedOperadProj (operatorsOnSpace C.obj)) e →
      IsCocartesianEdge (operatorsOnSpace C.obj) ((trivialGeneralizedOperadι _).app _ e)) :
    relativeFunctorSpace.toHom ((trivialAlgebraRestriction (operatorsOnSpace C.obj) q hτ).app _
      C.alg : (enrichedGraphsOn C.obj q) _⦋0⦌).1 = trivialGeneralizedOperadι _ ≫ C.toHom :=
  toHom_precomp' (trivialGeneralizedOperadι _) pullback.condition q C.alg.1

/-- The V-graph `(Δ_Sᵒᵖ)_triv → Δᵒᵖ` in the terminal monoidal ∞-category. -/
def terminalGraph (S : SSet.{u}) : (enrichedGraphsOn S (𝟙 deltaOpNerve.{u})) _⦋0⦌ :=
  ⟨vertexOfHom (q := 𝟙 deltaOpNerve.{u}) (trivialGeneralizedOperadProj (operatorsOnSpace S))
      (Category.comp_id _),
    mem_largestWith_zero
    (R := fun v => ∀ e, IsPlanarInertEdge (trivialGeneralizedOperadProj (operatorsOnSpace S)) e →
      IsPlanarInertEdge (𝟙 _) ((relativeFunctorSpace.toHom v).app _ e))
    fun e he => by rw [toHom_vertexOfHom]; exact ⟨he.1, isCocartesianEdge_id' _⟩⟩

/-- `Graph∞(*)_S` has at most one simplex in each degree. -/
private lemma subsingleton_graphs (S : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((enrichedGraphsOn S (𝟙 deltaOpNerve.{u})).obj n) :=
  subsingleton_subcomplex _ (subsingleton_relativeFunctorSpace_id _) n

/-- Degenerate case `V = *`: `Graph∞(*)_S` has exactly one vertex (the structure map of
`(Δ_Sᵒᵖ)_triv`); fails if the inert condition is strengthened to all edges.
Catalogue: ht-def-category-of-v-graphs-graph-v. -/
theorem existsUnique_enrichedGraphsOn_id (S : SSet.{u}) :
    ∃! _ : (enrichedGraphsOn S (𝟙 deltaOpNerve.{u})) _⦋0⦌, True :=
  ⟨terminalGraph S, trivial, fun G _ => (subsingleton_graphs S _).elim G (terminalGraph S)⟩

/-- Every object of `Algcat,co` has a unit: `V^⊗` has an object over `[0]` and a coCartesian lift
of `[0] → [1]`; fails if `V^⊗ → Δᵒᵖ` need only be a planar ∞-operad (no coCartesian lifts of
active edges).
Catalogue: ht-def-the-cocartesian-fibration-algcat-co-classifying-v-algcat-v. -/
theorem MonoidalCategoricalAlgebra.exists_isMonoidalUnit (X : MonoidalCategoricalAlgebra.{u}) :
    ∃ I, IsMonoidalUnit X.proj I := by
  obtain ⟨x, _, hx, _⟩ := X.monoidal.1.2.2.2 0 Fin.elim0 (fun i => i.elim0)
  obtain ⟨e, _, he, hcc⟩ := X.monoidal.2.2 x
    (ULift.up (ComposableArrows.mk₁ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op))
    (by rw [hx]; exact ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  exact ⟨_, e, rfl, hcc, he⟩

/-- Test (`V = *`): the one-object V-∞-category is `[0]_V`; fails if `[0]_V` must send every
edge to an inert (not merely coCartesian) edge, or have a different space of objects.
Catalogue: ht-def-object-of-an-enriched-category. -/
theorem isUnit_pointCategoricalAlgebra : (pointCategoricalAlgebra.{u}).IsUnit :=
  ⟨⟨Iso.refl _⟩, fun _ => isCocartesianEdge_id' _⟩

/-- `[0]_V` has exactly one object: any two vertices of its space of objects agree; fails if
`[0]_V` only needs some object.
Catalogue: ht-def-object-of-an-enriched-category. -/
theorem CategoricalAlgebraOnSpace.IsUnit.vertex_eq {q : V ⟶ deltaOpNerve.{u}}
    {C : CategoricalAlgebraOnSpace q} (h : C.IsUnit) (x y : C.obj _⦋0⦌) : x = y := by
  obtain ⟨i⟩ := h.1
  have hs : i.hom.app _ x = i.hom.app _ y :=
    stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  simpa only [Iso.hom_inv_id_app_apply] using congrArg (i.inv.app _) hs

/-- `[0]_V` is the unit algebra: every edge (not only the inert ones) goes to a coCartesian edge.
Catalogue: ht-def-object-of-an-enriched-category. -/
theorem CategoricalAlgebraOnSpace.IsUnit.isCocartesian {q : V ⟶ deltaOpNerve.{u}}
    {C : CategoricalAlgebraOnSpace q} (h : C.IsUnit) (e : (operatorsOn C.obj) _⦋1⦌) :
    IsCocartesianEdge q (C.toHom.app _ e) :=
  h.2 e

/-- The one-object V-∞-category for `V = *` has an object (the identity). -/
def pointObject : (pointCategoricalAlgebra.{u}).Object :=
  ⟨pointCategoricalAlgebra, isUnit_pointCategoricalAlgebra, pointHom⟩

/-- The object `b` of the two-object V-∞-category `{a, b}` for `V = *`. Degenerate (`V = *`). -/
def twoPointObject : (twoPointCategoricalAlgebra.{u}).Object :=
  ⟨pointCategoricalAlgebra, isUnit_pointCategoricalAlgebra, pointToTwoPointHom⟩

/-- Test, `V = *` instance (`[0]_V` is terminal): every V-∞-category has a V-functor to the
one-object V-∞-category.
Catalogue: ht-def-object-of-an-enriched-category. -/
theorem nonempty_hom_pointCategoricalAlgebra (C : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})) :
    Nonempty (C ⟶ pointCategoricalAlgebra) :=
  ⟨terminalHomOf C _ (stdSimplex.isTerminalObj₀.from _)⟩

/-- For `V = *`, a V-∞-category has an object iff its space of objects has a vertex; fails if an
object is a V-functor `C → [0]_V`.
Catalogue: ht-def-object-of-an-enriched-category. -/
theorem nonempty_object_terminal_iff (C : CategoricalAlgebraOnSpace (𝟙 deltaOpNerve.{u})) :
    Nonempty C.Object ↔ Nonempty (C.obj _⦋0⦌) := by
  constructor
  · rintro ⟨o⟩
    obtain ⟨i⟩ := o.isUnit.1
    exact ⟨o.hom.map.app _ (i.inv.app _ (stdSimplex.obj₀Equiv.symm 0))⟩
  · rintro ⟨x⟩
    exact ⟨⟨pointCategoricalAlgebra, isUnit_pointCategoricalAlgebra,
      terminalHomOf _ C (yonedaEquiv.symm x)⟩⟩

/-- Degenerate case: the V-∞-category with empty space of objects has no objects; fails if an
object is a V-functor `C → [0]_V` (the wrong direction).
Catalogue: ht-def-object-of-an-enriched-category. -/
theorem isEmpty_object_terminalCategoricalAlgebra_empty :
    IsEmpty (terminalCategoricalAlgebra enrichedBasicEmptySSet.{u}).Object := by
  refine ⟨fun o => ?_⟩
  obtain ⟨i⟩ := o.isUnit.1
  exact (emptySSet_isEmpty _).false
    (o.hom.map.app _ (i.inv.app _ (stdSimplex.obj₀Equiv.symm 0)))

/-- A pair `(a, b)` of `Δ_Sᵒᵖ` determines its source and target.
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
theorem IsObjectPair.unique {S : SSet.{u}} {x : (operatorsOn S) _⦋0⦌} {a b a' b' : S _⦋0⦌}
    (h : IsObjectPair x a b) (h' : IsObjectPair x a' b') : a = a' ∧ b = b' := by
  have h0 := (h.2 0).symm.trans (h'.2 0)
  have h1 := (h.2 1).symm.trans (h'.2 1)
  simp only [Option.some.injEq] at h0
  simp only [Fin.one_eq_zero_iff, Option.some.injEq] at h1
  exact ⟨h0, h1⟩

/-- Non-instance: for distinct `a`, `b` the pair `(a, b)` is not the pair `(b, a)` (the pair is
ordered); fails if `IsObjectPair` forgets which end is which.
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
theorem IsObjectPair.not_swap {S : SSet.{u}} {x : (operatorsOn S) _⦋0⦌} {a b : S _⦋0⦌}
    (h : IsObjectPair x a b) (hab : a ≠ b) : ¬ IsObjectPair x b a :=
  fun h' => hab (h.unique h').1

/-- The unit `I_V` lies over `[1]`: it is the target, not the source, of the unit edge.
Catalogue: ht-def-morphism-hom-in-an-enriched-category. -/
theorem IsMonoidalUnit.over_one {q : V ⟶ deltaOpNerve.{u}} {I : V _⦋0⦌}
    (h : IsMonoidalUnit q I) : (q.app _ I).down.obj 0 = op ⦋1⦌ := by
  obtain ⟨e, rfl, -, he⟩ := h
  have hn : q.app _ (V.δ 0 e) = deltaOpNerve.δ 0 (q.app _ e) := NatTrans.naturality_apply q _ e
  rw [hn, he]
  rfl

/-- Test (`V = *`): the unique object `[1]` over `[1]` is the unit of the terminal monoidal
∞-category; fails if the unit is the source of the unit edge.
Catalogue: ht-def-morphism-hom-in-an-enriched-category. -/
theorem isMonoidalUnit_id : IsMonoidalUnit (𝟙 deltaOpNerve.{u}) (deltaOpVertex 1) :=
  ⟨ULift.up (ComposableArrows.mk₁ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op),
    ULift.ext _ _ (ComposableArrows.ext₀ rfl), isCocartesianEdge_id' _, rfl⟩

/-- The fibre of the identity has at most one simplex in each degree. -/
private lemma subsingleton_fiber_id {X : SSet.{u}} (x : X _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((fiber (𝟙 X) x).obj n) := by
  induction n using Opposite.rec with | op n => ?_
  obtain ⟨n⟩ := n
  refine ⟨fun a b => yonedaEquiv.symm.injective ?_⟩
  have key : ∀ z : (fiber (𝟙 X) x) _⦋n⦌, yonedaEquiv.symm z ≫ pullback.fst _ _ =
      yonedaEquiv.symm z ≫ pullback.snd _ _ ≫ const x :=
    fun z => by rw [← pullback.condition, Category.comp_id]
  have hs : yonedaEquiv.symm a ≫ pullback.snd _ _ = yonedaEquiv.symm b ≫ pullback.snd _ _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  apply pullback.hom_ext
  · rw [key, key, ← Category.assoc, hs, Category.assoc]
  · exact hs

/-- A simplicial set with a vertex and at most one simplex in each degree is a
quasicategory. -/
private lemma quasicategory_of_subsingleton {X : SSet.{u}} (x : X _⦋0⦌)
    (h : ∀ n, Subsingleton (X.obj n)) : X.Quasicategory :=
  ⟨fun _ _ σ₀ _ _ => ⟨stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm x, by
    ext n t; exact (h n).elim _ _⟩⟩

/-- Two maps into a simplicial set with at most one simplex in each degree agree. -/
private lemma hom_ext_of_subsingleton {X Y : SSet.{u}} (h : ∀ n, Subsingleton (Y.obj n))
    (f g : X ⟶ Y) : f = g := by
  ext n t; exact (h n).elim _ _

/-- An adjunction of quasicategories from 2-isomorphisms `𝟙 ≅ f ≫ g`, `g ≫ f ≅ 𝟙`. -/
private def adjunctionOfIso {A B : QCat.{u}} {f : A ⟶ B} {g : B ⟶ A} (η : 𝟙 A ≅ f ≫ g)
    (ε : g ≫ f ≅ 𝟙 B) : Bicategory.Adjunction f g :=
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  { unit := e.unit.hom
    counit := e.counit.hom
    left_triangle := e.left_triangle_hom
    right_triangle := e.right_triangle_hom }

/-- `Graph∞(*)_S` as a quasicategory (it is a point). -/
abbrev terminalGraphsQCat (S : SSet.{u}) : QCat.{u} :=
  ⟨enrichedGraphsOn S (𝟙 deltaOpNerve.{u}),
    quasicategory_of_subsingleton (terminalGraph S) (subsingleton_graphs S)⟩

/-- `Alg_{Δ_Sᵒᵖ}(*)` as a quasicategory (it is a point). -/
abbrev terminalCategoriesQCat (S : SSet.{u}) : QCat.{u} :=
  ⟨enrichedCategoriesOn S (𝟙 deltaOpNerve.{u}),
    quasicategory_of_subsingleton (terminalAlgebra S) (subsingleton_categories S)⟩

/-- The free functor `Graph∞(*)_S → Alg_{Δ_Sᵒᵖ}(*)` (a map of points). -/
def terminalFree (S : SSet.{u}) : terminalGraphsQCat S ⟶ terminalCategoriesQCat S :=
  ObjectProperty.homMk (const (terminalAlgebra S))

/-- The forgetful functor `Alg_{Δ_Sᵒᵖ}(*) → Graph∞(*)_S` (a map of points). -/
def terminalForget (S : SSet.{u}) : terminalCategoriesQCat S ⟶ terminalGraphsQCat S :=
  ObjectProperty.homMk (const (terminalGraph S))

/-- The vertex of the fibre of the identity over `x`. -/
def fiberIdVertex {X : SSet.{u}} (x : X _⦋0⦌) : (fiber (𝟙 X) x) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (const x) (𝟙 Δ[0]) (by rw [Category.comp_id, Category.id_comp]))

/-- Every vertex of the fibre of the identity over `x` lies over `x`. -/
private lemma fiber_id_fst {X : SSet.{u}} (x : X _⦋0⦌) (w : (fiber (𝟙 X) x) _⦋0⦌) :
    (pullback.fst (𝟙 X) (const (X := Δ[0]) x)).app _ w = x := by
  have := congrArg (fun φ => φ.app _ w) (pullback.condition (f := 𝟙 X) (g := const (X := Δ[0]) x))
  simpa only [Category.comp_id, comp_const, const_app, Fin.isValue, SimplexCategory.const_eq_id,
    op_id, CategoryTheory.Functor.map_id, id_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    using this

/-- Maps into fibres of the identity over equal vertices agree after the inclusion. -/
private lemma fiber_id_comp_fst {X A : SSet.{u}} {x x' : X _⦋0⦌} (hx : x = x')
    (g : A ⟶ fiber (𝟙 X) x) (g' : A ⟶ fiber (𝟙 X) x') :
    g ≫ pullback.fst (𝟙 X) (const (X := Δ[0]) x) =
      g' ≫ pullback.fst (𝟙 X) (const (X := Δ[0]) x') := by
  subst hx
  have k : ∀ h : A ⟶ fiber (𝟙 X) x, h ≫ pullback.fst (𝟙 X) (const (X := Δ[0]) x) =
      (h ≫ pullback.snd _ _) ≫ const x :=
    fun h => by rw [Category.assoc, ← pullback.condition, Category.comp_id]
  rw [k, k, stdSimplex.isTerminalObj₀.hom_ext (g ≫ _) (g' ≫ _)]

/-- The fibre of `V^⊗ = Δᵒᵖ` over `[1]`, as a quasicategory (a point). -/
private lemma quasicategory_fiber_id_one :
    (fiber (𝟙 deltaOpNerve.{u}) (deltaOpVertex 1)).Quasicategory :=
  quasicategory_of_subsingleton (fiberIdVertex _) (subsingleton_fiber_id _)

/-- The identity V-functor of a V-∞-category. -/
def CategoricalAlgebraOnSpace.idHom {ρ : N ⟶ deltaOpNerve.{u}} (C : CategoricalAlgebraOnSpace ρ) :
    C.Hom C where
  map := 𝟙 _
  trans := fst _ _ ≫ C.toHom
  trans_zero := by rw [ι₀_fst_assoc]
  trans_one := by rw [ι₁_fst_assoc, operatorsOnSpaceMap_id, Category.id_comp]
  trans_over := by rw [Category.assoc, C.toHom_comp_proj]

/-- The identity of `N(Δᵒᵖ)` is a planar ∞-operad (every cone is a relative limit). -/
private lemma isPlanarInfinityOperad_id' : IsPlanarInfinityOperad (𝟙 deltaOpNerve.{u}) := by
  refine ⟨MorphismProperty.rlp_of_isIso _ _, ?_, ?_, ?_⟩
  · intro x g _ hg
    exact ⟨g, hg, rfl, isCocartesianEdge_id' g⟩
  · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h0 hτ hδ
    exact ⟨τ₀, by simpa only [Category.comp_id] using h0, by simp only [Category.comp_id],
      fun i => ⟨τ i, by simpa only [Category.comp_id] using hτ i, by simp only [Category.comp_id],
        hδ i⟩⟩
  · intro n c hc
    refine ⟨deltaOpVertex n, deltaOpRho n, rfl, fun i => ⟨?_, ?_, rfl, isCocartesianEdge_id' _⟩⟩
    · apply ULift.ext
      exact ComposableArrows.ext₀ rfl
    · refine Eq.trans ?_ (hc i).symm
      apply ULift.ext
      exact ComposableArrows.ext₀ rfl

/-- `V = *` is a monoidal ∞-category. -/
private lemma monoidal_id : IsPlanarInfinityOperad (𝟙 deltaOpNerve.{u}) ∧
    IsCocartesianFibration (𝟙 deltaOpNerve.{u}) :=
  ⟨isPlanarInfinityOperad_id',
    ⟨fun _ _ _ _ => inferInstance, fun _ g h => ⟨g, h, rfl, isCocartesianEdge_id' g⟩⟩⟩

/-- The object of `Algcat,co` given by the terminal monoidal ∞-category `V = *` and the
one-object V-∞-category. Degenerate. -/
def pointMonoidalCategoricalAlgebra : MonoidalCategoricalAlgebra.{u} where
  proj := 𝟙 deltaOpNerve.{u}
  monoidal := monoidal_id
  cat := pointCategoricalAlgebra

/-- The object of `Algcat,co` given by `V = *` and the two-object V-∞-category `{a, b}`. -/
def twoPointMonoidalCategoricalAlgebra : MonoidalCategoricalAlgebra.{u} where
  proj := 𝟙 deltaOpNerve.{u}
  monoidal := monoidal_id
  cat := twoPointCategoricalAlgebra

namespace EnrichedBasicZ

section Elements
variable {C : Type} [Category.{0} C] {F : C ⥤ Type}
theorem eqToHom_val' {e e' : F.Elements} (h : e = e') :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by
  subst h; rfl

theorem elem_eq {e₀ e e' : F.Elements} (f : e₀ ⟶ e) (g : e₀ ⟶ e') (h : e.1 = e'.1)
    (hfg : f.1 ≫ eqToHom h = g.1) : e = e' := by
  obtain ⟨c, x⟩ := e
  obtain ⟨c', x'⟩ := e'
  obtain rfl : c = c' := h
  simp only [eqToHom_refl, Category.comp_id] at hfg
  have h1 := f.2
  have h2 := g.2
  rw [hfg] at h1
  exact Functor.Elements.ext _ _ rfl (by simpa only [eqToHom_refl, CategoryTheory.Functor.map_id,
                                           id_apply] using h1.symm.trans h2)

theorem eqToHom_sandwich {a b c d : C} (x : b ⟶ c) (p : a = b) (q : c = d) (r : d = c)
    (p' : a = b) : (eqToHom p ≫ x ≫ eqToHom q) ≫ eqToHom r = eqToHom p' ≫ x := by
  subst p q; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Simplices of `N(∫F)` are determined by their image in `N(C)` and their first vertex. -/
theorem simplex_eq {k : ℕ} (L L' : ComposableArrows F.Elements k)
    (hπ : L ⋙ CategoryOfElements.π F = L' ⋙ CategoryOfElements.π F)
    (h0 : L.obj 0 = L'.obj 0) : L = L' := by
  have hobj : ∀ i, L.obj i = L'.obj i := fun i =>
    elem_eq (L.map (homOfLE (Fin.zero_le i))) (eqToHom h0 ≫ L'.map (homOfLE (Fin.zero_le i)))
      (Functor.congr_obj hπ i) (by
        have := Functor.congr_hom hπ (homOfLE (Fin.zero_le i))
        simp only [Functor.comp_map] at this
        change (L.map _).1 = _ at this
        rw [this, CategoryOfElements.comp_val, eqToHom_val']
        exact eqToHom_sandwich _ _ _ _ _)
  refine CategoryTheory.Functor.ext hobj fun i j φ => (CategoryOfElements.π F).map_injective ?_
  have := Functor.congr_hom hπ φ
  simp only [Functor.comp_map] at this
  rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

/-- The lift of a simplex of `N(C)` to `N(∫F)` with prescribed first vertex. -/
def liftSimplex {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements) (h : e₀.1 = G.obj 0) :
    ComposableArrows F.Elements k where
  obj i := ⟨G.obj i, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le i))) e₀.2⟩
  map {i j} φ := ⟨G.map φ, by
    rw [← Functor.map_comp_apply, Category.assoc, ← G.map_comp]; rfl⟩
  map_id i := CategoryOfElements.ext _ _ _ (G.map_id i)
  map_comp φ ψ := CategoryOfElements.ext _ _ _ (G.map_comp φ ψ)

theorem liftSimplex_π {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : liftSimplex G e₀ h ⋙ CategoryOfElements.π F = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm)

theorem liftSimplex_obj_zero {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : (liftSimplex G e₀ h).obj 0 = e₀ := by
  obtain ⟨c, x⟩ := e₀
  change (⟨G.obj 0, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le 0))) x⟩ : F.Elements) = _
  rw [show (homOfLE (Fin.zero_le (0 : Fin (k + 1)))) = 𝟙 _ from rfl, G.map_id,
    Category.comp_id]
  simp only at h
  generalize G.obj 0 = d at h ⊢
  subst h
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, id_apply]

/-- The vertex `0` of the horn `Λ[n+2, 0]`. -/
def hornVertexZero (n : ℕ) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [mem_horn_iff_notMem_range]
    exact ⟨1, by simp only [ne_eq, one_ne_zero, not_false_eq_true], by
      rintro ⟨i, hi⟩
      change (0 : Fin (n + 3)) = 1 at hi
      simp only [zero_ne_one] at hi⟩⟩

/-- Prepending the vertex `0` to a simplex of `Λ[n+2, 0]`. -/
def hornCone {n d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d + 1⦌ :=
  ⟨stdSimplex.objMk ⟨Fin.cons 0 fun i => t.1 i, by
      intro a b hab
      induction a using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (by simp only [nonpos_iff_eq_zero, Fin.succ_ne_zero,
                                         not_false_eq_true])
        | succ b => simpa only [Fin.cons_succ]
                      using stdSimplex.monotone_apply t.1 (Fin.succ_le_succ_iff.1 hab)⟩, by
    obtain ⟨j, hj, hr⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hj, ?_⟩
    rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3)) 0 = j :=
        hi
      exact hj (by simpa only [Fin.cons_zero] using hi'.symm)
    | succ i =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        i.succ = j := hi
      exact hr ⟨i, by simpa only [Fin.cons_succ] using hi'⟩⟩

variable (F) in
/-- The map `N(∫F) ⟶ N(C)` (ulifted). -/
abbrev elemProj : uliftFunctor.{0}.obj (nerve F.Elements) ⟶ uliftFunctor.{0}.obj (nerve C) :=
  uliftFunctor.map (nerveMap (CategoryOfElements.π F))

/-- Every edge of `N(∫F) ⟶ N(C)` is coCartesian (it is a left fibration). -/
theorem isCocartesianEdge_elemProj (e : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋1⦌) :
    IsCocartesianEdge (elemProj F) e := by
  intro n σ τ _ sq
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  let e₀ := (σ.app _ (hornVertexZero n)).down.obj 0
  have h : e₀.1 = g.down.obj 0 :=
    congrArg (fun φ => ((φ.app _ (hornVertexZero n)).down.obj 0 : C)) sq.w
  let s : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋n + 2⦌ :=
    ULift.up (liftSimplex g.down e₀ h)
  have hs : SSet.yonedaEquiv.symm s ≫ elemProj F = SSet.yonedaEquiv.symm g := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ULift.ext _ _ (liftSimplex_π _ _ _)
  refine ⟨⟨⟨SSet.yonedaEquiv.symm s, ?_, hs⟩⟩⟩
  ext m t
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨d⟩ := m
  have ht : t = (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.δ 0).op (hornCone t) :=
    Subtype.ext (DFunLike.ext _ _ fun i => by
      change _ = (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        ((SimplexCategory.δ (0 : Fin (d + 2))).toOrderHom i)
      simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
        OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.zero_succAbove,
        Fin.cons_succ])
  have hp : Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s ≫ elemProj F = σ ≫ elemProj F := by
    rw [hs, sq.w]
  have key : (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ (hornCone t) =
      σ.app _ (hornCone t) := by
    apply ULift.ext
    apply simplex_eq
    · exact congrArg (fun φ => (φ.app _ (hornCone t)).down) hp
    · have hv : (Λ[n + 2, 0] : SSet.{0}).map (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t) =
          hornVertexZero n := Subtype.ext (DFunLike.ext _ _ fun i => by
            fin_cases i; rfl)
      have h1 := congrArg (fun x => x.down.obj 0) (σ.naturality_apply
        (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t))
      simp only [hv] at h1
      refine Eq.trans ?_ h1
      exact liftSimplex_obj_zero _ _ _
  have n1 := NatTrans.naturality_apply (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s)
    (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  have n2 := NatTrans.naturality_apply σ (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  show (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ t = σ.app _ t
  rw [ht, n1, n2, key]

end Elements

/-- The bar construction of `(ℤ, +)`, GR's `A⊗ : Δᵒᵖ → Set` for the discrete monoidal category
`ℤ`: `[n] ↦ ℤⁿ`, written as normalised partial sums `v : [n] → ℤ`, `v 0 = 0`; `f : [m] → [n]`
acts by `v ↦ v ∘ f - v (f 0)`. -/
def barZ : SimplexCategoryᵒᵖ ⥤ Type where
  obj n := {v : Fin (n.unop.len + 1) → ℤ // v 0 = 0}
  map f := TypeCat.ofHom fun v =>
    ⟨fun j => v.1 (f.unop.toOrderHom j) - v.1 (f.unop.toOrderHom 0), sub_self _⟩
  map_id n := by
    ext v j
    change v.1 j - v.1 0 = v.1 j
    simp only [v.2, sub_zero]
  map_comp f g := by
    ext v j
    change v.1 (f.unop.toOrderHom (g.unop.toOrderHom j)) -
        v.1 (f.unop.toOrderHom (g.unop.toOrderHom 0)) =
      (v.1 (f.unop.toOrderHom (g.unop.toOrderHom j)) - v.1 (f.unop.toOrderHom 0)) -
        (v.1 (f.unop.toOrderHom (g.unop.toOrderHom 0)) - v.1 (f.unop.toOrderHom 0))
    ring

/-- `A⊗ = N(∫ barZ) ⟶ N(Δᵒᵖ)`, the discrete monoidal category `(ℤ, +)`. -/
abbrev qZ : uliftFunctor.{0}.obj (nerve barZ.Elements) ⟶ deltaOpNerve.{0} := elemProj barZ

/-- The unit `0 ∈ (ℤ, +)` on the bar construction: `[n] ↦ (0, …, 0) ∈ ℤⁿ`. -/
def unitZ : SimplexCategoryᵒᵖ ⥤ barZ.Elements where
  obj c := ⟨c, ⟨0, rfl⟩⟩
  map f := ⟨f, Subtype.ext (funext fun _ => sub_self 0)⟩

/-- The unit algebra `N(Δᵒᵖ) ⟶ A⊗` of `(ℤ, +)`, a section of `qZ`. -/
def unitSection : deltaOpNerve.{0} ⟶ uliftFunctor.{0}.obj (nerve barZ.Elements) :=
  uliftFunctor.map (nerveMap unitZ)

theorem unitSection_qZ : unitSection ≫ qZ = 𝟙 _ := rfl

namespace NerveTools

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
                                                        stdSimplex.obj₀Equiv_apply, Fin.isValue,
                                                        Fin.val_eq_zero,
                                                        stdSimplex.obj₀Equiv_symm_apply]))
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
                                            one_ne_zero, or_false, Fin.val_succ, Nat.add_eq_left,
                                            Nat.add_left_cancel_iff, or_true]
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
      simp only [Nat.right_eq_add, Nat.add_eq_zero_iff, Fin.val_eq_zero_iff, one_ne_zero, and_false,
        or_false, Nat.reduceEqDiff] at a b c; omega
    · have a := hk ⟨0, by omega⟩ (fun h => by simp only [Fin.zero_eta, Fin.ext_iff,
                                                Fin.coe_ofNat_eq_mod, Nat.zero_mod] at h; omega)
      have b := hk ⟨1, by omega⟩ (fun h => by simp only [Fin.mk_one, Fin.ext_iff,
                                                Fin.coe_ofNat_eq_mod, Nat.one_mod] at h; omega)
      have c := hk ⟨n + 2, by omega⟩ (fun h => by simp only [Fin.ext_iff] at h; omega)
      simp only [Nat.right_eq_add, Nat.add_eq_zero_iff, Fin.val_eq_zero_iff, one_ne_zero, and_false,
        or_false, Nat.reduceEqDiff] at a b c; omega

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
                                     Fin.val_last, Nat.right_eq_add, Nat.add_eq_zero_iff,
                                     one_ne_zero, and_false, not_false_eq_true])
    · exact h0 h

theorem hVH (k : ℕ) (a : Fin (k + 3)) :
    stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ a).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋0⦌) :=
  mem_hn _ (if a = 0 then 1 else 0) (by split_ifs <;> simp only [ne_eq, Fin.ext_iff,
                                                        Fin.coe_ofNat_eq_mod, Nat.one_mod,
                                                        Fin.val_last, Nat.right_eq_add,
                                                        Nat.add_eq_zero_iff, one_ne_zero, and_false,
                                                        not_false_eq_true, Nat.zero_mod,
                                                        OfNat.ofNat_ne_zero]) fun _ h => by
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
                                       Fin.val_last, Nat.right_eq_add, Nat.add_eq_zero_iff,
                                       one_ne_zero, and_false, not_false_eq_true])
      · exact h0 h

theorem hmHself {k : ℕ} (a : Fin (k + 3)) :
    stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) :=
  mem_hn _ (if a = 0 then 1 else 0) (by split_ifs <;> simp only [ne_eq, Fin.ext_iff,
                                                        Fin.coe_ofNat_eq_mod, Nat.one_mod,
                                                        Fin.val_last, Nat.right_eq_add,
                                                        Nat.add_eq_zero_iff, one_ne_zero, and_false,
                                                        not_false_eq_true, Nat.zero_mod,
                                                        OfNat.ofNat_ne_zero]) fun l h => by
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
                                                             Fin.coe_ofNat_eq_mod, Nat.zero_mod,
                                                             Fin.val_castSucc, Fin.val_last,
                                                             Nat.right_eq_add, Nat.add_eq_zero_iff,
                                                             one_ne_zero, and_false, L] at h
  have h0l : (0 : Fin (k + 3)) ≠ Fin.last _ := fun h => by simp only [Fin.ext_iff,
                                                             Fin.coe_ofNat_eq_mod, Nat.zero_mod,
                                                             Fin.val_last, Nat.right_eq_add,
                                                             Nat.add_eq_zero_iff,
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

end NerveTools

/-- `ULift X ≅ X`. -/
def downIso (X : SSet.{0}) : uliftFunctor.{0}.obj X ≅ X where
  hom := NerveTools.down X
  inv := NerveTools.up X

/-- `qZ` is an inner fibration (it is the nerve of a functor). -/
theorem innerFibrations_qZ : innerFibrations qZ := by
  have : IsIso (NerveTools.down (nerve barZ.Elements)) := ⟨NerveTools.up _, rfl, rfl⟩
  exact MorphismProperty.RespectsIso.precomp _ (NerveTools.down (nerve barZ.Elements)) _
    (NerveTools.innerFibrations_nerveMap (CategoryOfElements.π barZ))

/-- Relative limit cones transfer along an isomorphism of total spaces. -/
theorem isDiscreteRelativeLimit_precomp {O O' S : SSet.{0}} (i : O' ≅ O) (p : O ⟶ S)
    (x : O' _⦋0⦌) {n : ℕ} (e : Fin n → O' _⦋1⦌)
    (h : IsDiscreteRelativeLimit p (i.hom.app _ x) (fun j => i.hom.app _ (e j))) :
    IsDiscreteRelativeLimit (i.hom ≫ p) x e := by
  intro k ω₀ σ τ₀ τ hω hσe hσω hτ₀ hτ hττ
  obtain ⟨ω, h1, h2, h3⟩ := h k (ω₀ ≫ i.hom) (fun j => σ j ≫ i.hom) τ₀ τ
    (fun v hv => congrArg (i.hom.app _) (hω v hv)) (fun j => congrArg (i.hom.app _) (hσe j))
    (fun j m s t ht => congrArg (i.hom.app _) (hσω j m s t ht))
    (by rw [hτ₀, Category.assoc]) (fun j => by rw [hτ j, Category.assoc]) hττ
  refine ⟨ω ≫ i.inv, by rw [← Category.assoc, h1, Category.assoc, i.hom_inv_id,
    Category.comp_id], by rw [Category.assoc, i.inv_hom_id_assoc, h2], fun j => ?_⟩
  obtain ⟨σ', a, b, c⟩ := h3 j
  exact ⟨σ' ≫ i.inv, by rw [← Category.assoc, a, Category.assoc, i.hom_inv_id,
    Category.comp_id], by rw [Category.assoc, i.inv_hom_id_assoc, b], by rw [← Category.assoc, c]⟩

/-- The Segal coordinates of `barZ`: `ρⁱ(v) = (0, v(i+1) - v(i))`. -/
theorem barZ_rho_val {n : ℕ} (i : Fin n) (v : barZ.obj (op ⦋n⦌)) :
    (barZ.map (SimplexCategory.subinterval (n := n) i 1 (by omega)).op v).1 1 =
      v.1 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ - v.1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
  have e1 : ((SimplexCategory.subinterval (n := n) i 1 (by omega)).toOrderHom 1 : Fin (n + 1)) =
      ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
    ext
    show ((1 : Fin 2) : ℕ) + i.1 = i.1 + 1
    omega
  have e0 : ((SimplexCategory.subinterval (n := n) i 1 (by omega)).toOrderHom 0 : Fin (n + 1)) =
      ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
    ext
    show ((0 : Fin 2) : ℕ) + i.1 = i.1
    omega
  change v.1 _ - v.1 _ = _
  rw [← e1, ← e0]
  rfl

/-- The Segal maps of `barZ` are injective: `v ∈ ℤⁿ` is determined by its `n` coordinates. -/
theorem barZ_segal_inj {n : ℕ} (u v : barZ.obj (op ⦋n⦌))
    (h : ∀ i : Fin n, barZ.map (SimplexCategory.subinterval (n := n) i 1 (by omega)).op u =
      barZ.map (SimplexCategory.subinterval (n := n) i 1 (by omega)).op v) : u = v := by
  have key : ∀ (j : ℕ) (hj : j < n + 1), u.1 ⟨j, hj⟩ = v.1 ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _; exact u.2.trans v.2.symm
    | succ j ih =>
      intro hj
      have h1 : u.1 ⟨j + 1, hj⟩ - u.1 ⟨j, Nat.lt_of_succ_lt hj⟩ =
          v.1 ⟨j + 1, hj⟩ - v.1 ⟨j, Nat.lt_of_succ_lt hj⟩ :=
        (barZ_rho_val ⟨j, Nat.lt_of_succ_lt_succ hj⟩ u).symm.trans
          ((congrArg (fun w => w.1 1) (h ⟨j, Nat.lt_of_succ_lt_succ hj⟩)).trans
            (barZ_rho_val ⟨j, Nat.lt_of_succ_lt_succ hj⟩ v))
      have h2 := ih (Nat.lt_of_succ_lt hj)
      linarith
  exact Subtype.ext (funext fun j => key j.1 j.2)

/-- The Segal injectivity of `barZ`, for maps only equal to the `ρⁱ` as arrows. -/
theorem barZ_segal_inj' {n : ℕ} {c : SimplexCategoryᵒᵖ} (hc : c = op ⦋n⦌)
    {d : Fin n → SimplexCategoryᵒᵖ} (φ : ∀ i, c ⟶ d i)
    (hφ : ∀ i, Arrow.mk (φ i) =
      Arrow.mk (SimplexCategory.subinterval (n := n) i 1 (by omega)).op)
    (u v : barZ.obj c) (h : ∀ i, barZ.map (φ i) u = barZ.map (φ i) v) : u = v := by
  subst hc
  refine barZ_segal_inj u v fun i => ?_
  obtain ⟨h1, h2, h3⟩ := (Arrow.mk_eq_mk_iff _ _).1 (hφ i)
  have h4 := h i
  rw [h3] at h4
  simp only [eqToHom_refl, Category.id_comp, FunctorToTypes.map_comp_apply] at h4
  have h5 := congrArg (barZ.map (eqToHom h2)) h4
  simpa only [← FunctorToTypes.map_comp_apply, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id] using h5

/-- In `∫F`, a cone whose legs are jointly injective on fibres is a `π`-relative product. -/
theorem isRelProd_elements {C : Type} [Category.{0} C] {F : C ⥤ Type} {n : ℕ} {x : F.Elements}
    {X : Fin n → F.Elements} (f : ∀ i, x ⟶ X i)
    (hinj : ∀ u v : F.obj x.1, (∀ i, F.map (f i).1 u = F.map (f i).1 v) → u = v) :
    NerveTools.IsRelProd (CategoryOfElements.π F) f := by
  intro y β g hg
  have hβ : F.map β y.2 = x.2 := hinj _ _ fun i =>
    (Functor.map_comp_apply F β (f i).1 y.2).symm.trans
      ((congrArg (fun φ => F.map φ y.2) (hg i).symm).trans ((g i).2.trans (f i).2.symm))
  refine ⟨⟨β, hβ⟩, ⟨rfl, fun i => CategoryOfElements.ext _ _ _ (hg i).symm⟩,
    fun h hh => CategoryOfElements.ext _ _ _ hh.1⟩

/-- Every edge of `N(Δᵒᵖ)` lifts, from any vertex over its source, to a coCartesian edge. -/
theorem exists_lift_qZ (x : (uliftFunctor.{0}.obj (nerve barZ.Elements)) _⦋0⦌)
    (g : deltaOpNerve.{0} _⦋1⦌) (hg : deltaOpNerve.δ 1 g = qZ.app _ x) :
    ∃ f, (uliftFunctor.{0}.obj (nerve barZ.Elements)).δ 1 f = x ∧ qZ.app _ f = g ∧
      IsCocartesianEdge qZ f := by
  have h : (x.down.obj 0).1 = g.down.obj 0 := (congrArg (fun s => s.down.obj 0) hg).symm
  let f : (uliftFunctor.{0}.obj (nerve barZ.Elements)) _⦋1⦌ :=
    ULift.up (liftSimplex g.down (x.down.obj 0) h)
  have hf : qZ.app _ f = g := ULift.ext _ _ (liftSimplex_π _ _ _)
  refine ⟨f, ?_, hf, isCocartesianEdge_elemProj _⟩
  apply ULift.ext
  apply simplex_eq
  · have e1 := NatTrans.naturality_apply qZ (SimplexCategory.δ (1 : Fin 2)).op f
    rw [hf] at e1
    exact congrArg ULift.down (e1.trans hg)
  · exact liftSimplex_obj_zero _ _ _

theorem arrow_eqToHom_comp {D : Type} [Category.{0} D] {X X' Y : D} (f : X ⟶ Y) (p : X' = X) :
    Arrow.mk (eqToHom p ≫ f) = Arrow.mk f := by
  subst p; simp only [eqToHom_refl, Category.id_comp]

/-- The Segal condition: coCartesian lifts `x → xᵢ` of the `ρⁱ` form a `qZ`-limit cone. -/
theorem isDiscreteRelativeLimit_qZ {n : ℕ} (x : (uliftFunctor.{0}.obj (nerve barZ.Elements)) _⦋0⦌)
    (e : Fin n → (uliftFunctor.{0}.obj (nerve barZ.Elements)) _⦋1⦌)
    (hx : qZ.app _ x = deltaOpVertex n)
    (he : ∀ i, (uliftFunctor.{0}.obj (nerve barZ.Elements)).δ 1 (e i) = x ∧
      qZ.app _ (e i) = deltaOpRho n i) :
    IsDiscreteRelativeLimit qZ x e := by
  have hL : ∀ i, (e i).down.obj 0 = x.down.obj 0 := fun i =>
    congrArg (fun s => s.down.obj 0) (he i).1
  let f : ∀ i, x.down.obj 0 ⟶ (e i).down.obj 1 := fun i =>
    eqToHom (hL i).symm ≫ (e i).down.hom
  have hc : (x.down.obj 0).1 = op ⦋n⦌ := congrArg (fun s => s.down.obj 0) hx
  have H := NerveTools.isDiscreteRelativeLimit_nerve (CategoryOfElements.π barZ) f
    (isRelProd_elements f fun u v huv => barZ_segal_inj' hc (fun i => (f i).1) (fun i => by
      have := congrArg (fun s => Arrow.mk s.down.hom) (he i).2
      refine Eq.trans ?_ this
      simp only [f, CategoryOfElements.comp_val, eqToHom_val']
      exact arrow_eqToHom_comp _ _) u v huv)
  refine isDiscreteRelativeLimit_precomp (downIso _)
    (nerveMap (CategoryOfElements.π barZ) ≫ NerveTools.up _) x e ?_
  have e1 : (downIso _).hom.app _ x = ComposableArrows.mk₀ (x.down.obj 0) :=
    ComposableArrows.ext₀ rfl
  have e2 : (fun i => (downIso _).hom.app _ (e i)) = fun i => ComposableArrows.mk₁ (f i) :=
    funext fun i => by
      change (e i).down = ComposableArrows.mk₁ (eqToHom (hL i).symm ≫ (e i).down.hom)
      rw [ComposableArrows.mk₁_eqToHom_comp]
      exact (ComposableArrows.mk₁_hom _).symm
  rw [e1, e2]
  exact H

/-- The partial sums `[n] → ℤ` of `a : Fin n → ℤ`. -/
def partialSums {n : ℕ} (a : Fin n → ℤ) : barZ.obj (op ⦋n⦌) :=
  ⟨fun j => ∑ l ∈ Finset.range j.1, if h : l < n then a ⟨l, h⟩ else 0,
    by simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Finset.range_zero, Finset.sum_empty]⟩

theorem partialSums_rho {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    (barZ.map (SimplexCategory.subinterval (n := n) i 1 (by omega)).op (partialSums a)).1 1 =
      a i := by
  rw [barZ_rho_val]
  simp only [partialSums, Finset.sum_range_succ, i.2, ↓reduceDIte, Fin.eta, add_sub_cancel_left]

/-- The element of `barZ(c)` of an object of `∫ barZ` over `c`. -/
def toFibZ {c : SimplexCategoryᵒᵖ} (e : barZ.Elements) (h : e.1 = c) : barZ.obj c :=
  barZ.map (eqToHom h) e.2

theorem mk_toFibZ {c : SimplexCategoryᵒᵖ} (e : barZ.Elements) (h : e.1 = c) :
    (⟨c, toFibZ e h⟩ : barZ.Elements) = e := by
  obtain ⟨d, x⟩ := e
  subst h
  simp only [toFibZ, eqToHom_refl, CategoryTheory.Functor.map_id, id_apply]

/-- `(ℤ, +)` is a planar ∞-operad: `qZ : N(∫ barZ) ⟶ N(Δᵒᵖ)` satisfies the Segal conditions. -/
theorem isPlanarInfinityOperad_qZ : IsPlanarInfinityOperad qZ := by
  refine ⟨innerFibrations_qZ, fun x g _ hg => exists_lift_qZ x g hg,
    fun n x e hx he => isDiscreteRelativeLimit_qZ x e hx fun i => ⟨(he i).1, (he i).2.1⟩,
    fun n c hc => ?_⟩
  have hc1 : ∀ i, ((c i).down.obj 0).1 = op ⦋1⦌ := fun i =>
    congrArg (fun s => s.down.obj 0) (hc i)
  let a : Fin n → ℤ := fun i => (toFibZ ((c i).down.obj 0) (hc1 i)).1 1
  let x' : barZ.Elements := ⟨op ⦋n⦌, partialSums a⟩
  refine ⟨ULift.up (ComposableArrows.mk₀ x'),
    fun i => ULift.up (liftSimplex (deltaOpRho.{0} n i).down x' rfl),
    ULift.ext _ _ (ComposableArrows.ext₀ rfl), fun i => ⟨?_, ?_,
      ULift.ext _ _ (liftSimplex_π _ _ _), isCocartesianEdge_elemProj _⟩⟩
  · exact ULift.ext _ _ (ComposableArrows.ext₀ (liftSimplex_obj_zero _ _ _))
  · refine ULift.ext _ _ (ComposableArrows.ext₀ ?_)
    refine Eq.trans ?_ (mk_toFibZ ((c i).down.obj 0) (hc1 i))
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j => ?_)))
    fin_cases j
    · exact ((barZ.map _ _).2).trans (toFibZ ((c i).down.obj 0) (hc1 i)).2.symm
    · exact (partialSums_rho a i).trans rfl

/-- `(ℤ, +)` is a coCartesian fibration over `N(Δᵒᵖ)`. -/
theorem isCocartesianFibration_qZ : IsCocartesianFibration qZ :=
  ⟨innerFibrations_qZ, fun x g hg => exists_lift_qZ x g hg⟩

/-- The vertex `(c, j)` of `N((el Δ)ᵒᵖ)`. -/
abbrev elemVertex (c : SimplexCategoryᵒᵖ) (j : Fin (c.unop.len + 1)) :
    (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}) _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ (op (Sigma.mk (β := fun c : SimplexCategory =>
    (forget SimplexCategory).obj c) c.unop j)))

/-- The potential `φ(a) = 0`, `φ(b) = 1` on the two-point set. -/
def potential (x : enrichedBasicTwoPoint.{0} _⦋0⦌) : ℤ := (x.down.toNat : ℤ)

/-- The value of a potential `ψ` at the label of the vertex `j` of the `i`-th object. -/
def twoLabel (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ) {k : SimplexCategoryᵒᵖ}
    (x : (operatorsOn enrichedBasicTwoPoint.{0}).obj k)
    (i : Fin (k.unop.len + 1)) (j : Fin ((x.1.1.down.obj i).unop.len + 1)) : ℤ :=
  ((x.1.2 (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ k.unop i) (elemVertex _ j)).map ψ).getD 0

theorem twoLabel_edge (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ) {k : SimplexCategoryᵒᵖ}
    (x : (operatorsOn enrichedBasicTwoPoint.{0}).obj k)
    (i i' : Fin (k.unop.len + 1)) (h : i ≤ i') (j : Fin ((x.1.1.down.obj i').unop.len + 1)) :
    twoLabel ψ x i' j = twoLabel ψ x i ((x.1.1.down.map (homOfLE h)).unop.toOrderHom j) := by
  let g := x.1.1.down
  let f : ⦋1⦌ ⟶ k.unop := SimplexCategory.mkOfLe i i' h
  let m : (forget SimplexCategory).elementsMk (g.obj i').unop j ⟶
      (forget SimplexCategory).elementsMk (g.obj i).unop
        ((g.map (homOfLE h)).unop.toOrderHom j) :=
    CategoryOfElements.homMk _ _ (g.map (homOfLE h)).unop rfl
  let w : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}) _⦋1⦌ :=
    ULift.up (ComposableArrows.mk₁ m.op)
  have hw : deltaOpNerve.map f.op x.1.1 = (uliftFunctor.map (nerveMap (CategoryOfElements.π
      (forget SimplexCategory)).op)).app _ w := by
    apply ULift.ext
    exact ComposableArrows.ext₁ rfl rfl (by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ((x.2.1 _ f w).2 hw)
  have h0 := x.2.2 (op ⦋1⦌) (op ⦋0⦌) (SimplexCategory.δ 1).op f w s hs
  have h1 := x.2.2 (op ⦋1⦌) (op ⦋0⦌) (SimplexCategory.δ 0).op f w s hs
  have e0 : (SimplexCategory.δ (1 : Fin 2)).op.unop ≫ f = SimplexCategory.const ⦋0⦌ k.unop i := by
    ext a; fin_cases a; rfl
  have e1 : (SimplexCategory.δ (0 : Fin 2)).op.unop ≫ f = SimplexCategory.const ⦋0⦌ k.unop i' := by
    ext a; fin_cases a; rfl
  have v0 : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}).map
      (SimplexCategory.δ (1 : Fin 2)).op w = elemVertex _ ((g.map (homOfLE h)).unop.toOrderHom j) :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have v1 : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}).map
      (SimplexCategory.δ (0 : Fin 2)).op w = elemVertex _ j :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  rw [e0, v0] at h0
  rw [e1, v1] at h1
  simp only [twoLabel]
  rw [h0, h1]
  rfl

/-- The object of `∫ barZ` over the first object of a simplex `x` of `Δ_{a,b}ᵒᵖ`: the
potential `ψ` of its labels, normalised at `0`. -/
def twoElem (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ) {k : SimplexCategoryᵒᵖ}
    (x : (operatorsOn enrichedBasicTwoPoint.{0}).obj k) : barZ.Elements :=
  ⟨x.1.1.down.obj 0, ⟨fun j => twoLabel ψ x 0 j - twoLabel ψ x 0 0, sub_self _⟩⟩

theorem twoLabel_map (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ) {k k' : SimplexCategoryᵒᵖ}
    (θ : k ⟶ k') (x : (operatorsOn enrichedBasicTwoPoint.{0}).obj k)
    (j : Fin ((((operatorsOn enrichedBasicTwoPoint.{0}).map θ x).1.1.down.obj 0).unop.len + 1)) :
    twoLabel ψ ((operatorsOn enrichedBasicTwoPoint.{0}).map θ x) 0 j =
      twoLabel ψ x (θ.unop.toOrderHom 0) j := by
  have e : SimplexCategory.const ⦋0⦌ k'.unop 0 ≫ θ.unop =
      SimplexCategory.const ⦋0⦌ k.unop (θ.unop.toOrderHom 0) := by
    ext a; fin_cases a; rfl
  change ((x.1.2 _ (SimplexCategory.const ⦋0⦌ k'.unop 0 ≫ θ.unop) _).map ψ).getD 0 = _
  rw [e]
  rfl

theorem liftSimplex_twoElem_map (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ)
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x : (operatorsOn enrichedBasicTwoPoint.{0}).obj k) :
    liftSimplex ((operatorsOn enrichedBasicTwoPoint.{0}).map θ x).1.1.down
      (twoElem ψ ((operatorsOn enrichedBasicTwoPoint.{0}).map θ x)) rfl =
      (nerve barZ.Elements).map θ (liftSimplex x.1.1.down (twoElem ψ x) rfl) := by
  apply simplex_eq
  · refine (liftSimplex_π _ _ _).trans ?_
    exact (congrArg (fun G => (nerve SimplexCategoryᵒᵖ).map θ G)
      (liftSimplex_π x.1.1.down (twoElem ψ x) rfl)).symm
  · refine (liftSimplex_obj_zero _ _ _).trans ?_
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j => ?_)))
    have h1 := twoLabel_map ψ θ x j
    have h2 := twoLabel_edge ψ x 0 _ (Fin.zero_le (θ.unop.toOrderHom 0)) j
    have h3 := twoLabel_edge ψ x 0 _ (Fin.zero_le (θ.unop.toOrderHom 0)) 0
    change twoLabel ψ ((operatorsOn enrichedBasicTwoPoint.{0}).map θ x) 0 j -
      twoLabel ψ ((operatorsOn enrichedBasicTwoPoint.{0}).map θ x) 0 0 =
        (twoLabel ψ x 0 ((x.1.1.down.map (homOfLE (Fin.zero_le _))).unop.toOrderHom j) -
          twoLabel ψ x 0 0) -
        (twoLabel ψ x 0 ((x.1.1.down.map (homOfLE (Fin.zero_le _))).unop.toOrderHom 0) -
          twoLabel ψ x 0 0)
    rw [twoLabel_map ψ θ x 0]
    rw [h1, h2, sub_sub_sub_cancel_right]
    exact congrArg (_ - ·) h3

/-- The functor `C_ψ : Δ_{a,b}ᵒᵖ → (ℤ, +)^⊗` of the two-object algebra of a potential
`ψ` on `{a, b}`: a simplex with labels `x₀, …, xₙ` on its first object goes to the partial sums
`ψ(xᵢ) - ψ(x₀)`, so `C_ψ(x, y) = ψ(y) - ψ(x)`. -/
def twoObjectFunctor (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ) :
    operatorsOn enrichedBasicTwoPoint.{0} ⟶ uliftFunctor.{0}.obj (nerve barZ.Elements) where
  app _ := ↾fun x => ULift.up (liftSimplex x.1.1.down (twoElem ψ x) rfl)
  naturality k k' θ := by
    ext x
    exact congrArg ULift.up (liftSimplex_twoElem_map ψ θ x)

/-- The two-object functor lies over `Δᵒᵖ`. -/
theorem twoObjectFunctor_qZ (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ) :
    twoObjectFunctor ψ ≫ qZ = operatorsOnSpace enrichedBasicTwoPoint.{0} := by
  ext k x
  exact ULift.ext _ _ (liftSimplex_π _ _ _)

/-- The `Δ_{a,b}ᵒᵖ`-algebra `C_ψ` of the two-object V-∞-category in `(ℤ, +)` of a
potential `ψ`. -/
def twoObjectAlgebra (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ) :
    (enrichedCategoriesOn enrichedBasicTwoPoint.{0} qZ) _⦋0⦌ :=
  ⟨vertexOfHom (twoObjectFunctor ψ) (twoObjectFunctor_qZ ψ),
    mem_largestWith_zero
    (R := fun v => ∀ e, IsPlanarInertEdge (operatorsOnSpace enrichedBasicTwoPoint.{0}) e →
      IsPlanarInertEdge qZ ((relativeFunctorSpace.toHom v).app _ e))
    fun e he => by
      rw [toHom_vertexOfHom]
      refine ⟨?_, isCocartesianEdge_elemProj _⟩
      have h := congrArg (fun φ => φ.app _ e) (twoObjectFunctor_qZ ψ)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      rw [h]
      exact he.1⟩

/-- The unit section lies over `Δᵒᵖ`. -/
theorem unitFunctor_qZ :
    (operatorsOnSpace (Δ[0] : SSet.{0}) ≫ unitSection) ≫ qZ = operatorsOnSpace Δ[0] := rfl

/-- The unit algebra of `(ℤ, +)` on the point. -/
def unitAlgebra : (enrichedCategoriesOn (Δ[0] : SSet.{0}) qZ) _⦋0⦌ :=
  ⟨vertexOfHom (operatorsOnSpace Δ[0] ≫ unitSection) unitFunctor_qZ,
    mem_largestWith_zero
    (R := fun v => ∀ e, IsPlanarInertEdge (operatorsOnSpace (Δ[0] : SSet.{0})) e →
      IsPlanarInertEdge qZ ((relativeFunctorSpace.toHom v).app _ e))
    fun e he => by rw [toHom_vertexOfHom]; exact ⟨he.1, isCocartesianEdge_elemProj _⟩⟩

/-- `[0]_V` for `V = (ℤ, +)`. -/
def unitCategory : CategoricalAlgebraOnSpace qZ :=
  ⟨Δ[0], inferInstance, unitAlgebra⟩

/-- `[0]_V` is a unit V-∞-category. -/
theorem isUnit_unitCategory : unitCategory.IsUnit :=
  ⟨⟨Iso.refl _⟩, fun _ => isCocartesianEdge_elemProj _⟩

/-- The functor of `[0]_V` is the unit section. -/
theorem unitCategory_toHom : unitCategory.toHom = operatorsOnSpace Δ[0] ≫ unitSection :=
  toHom_vertexOfHom _ unitFunctor_qZ

/-- The label of a vertex of an object of a simplex of `Δ_Sᵒᵖ` is defined. -/
theorem isSome_label {S : SSet.{0}} {k : SimplexCategoryᵒᵖ} (x : (operatorsOn S).obj k)
    (i : Fin (k.unop.len + 1)) (j : Fin ((x.1.1.down.obj i).unop.len + 1)) :
    (x.1.2 (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ k.unop i) (elemVertex _ j)).isSome :=
  (x.2.1 _ _ _).2 (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

/-- Relabelling every object as `b` gives the unit algebra of `(ℤ, +)`. -/
theorem operatorsOnSpaceMap_b_twoObjectFunctor :
    operatorsOnSpaceMap (yonedaEquiv.symm twoPointB) ≫ twoObjectFunctor potential =
      operatorsOnSpace (Δ[0] : SSet.{0}) ≫ unitSection := by
  have hb : ∀ {k : SimplexCategoryᵒᵖ} (x : (operatorsOn (Δ[0] : SSet.{0})).obj k) j,
      twoLabel potential ((operatorsOnSpaceMap (yonedaEquiv.symm twoPointB)).app k x) 0 j = 1 := by
    intro k x j
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (isSome_label x 0 j)
    change (((x.1.2 (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ k.unop 0)
      (elemVertex (x.1.1.down.obj 0) j)).map _).map potential).getD 0 = 1
    rw [hs]
    change potential ((yonedaEquiv.symm twoPointB).app _ s) = 1
    rw [twoPoint_app, Equiv.apply_symm_apply]
    rfl
  ext k x
  apply ULift.ext
  apply simplex_eq
  · exact (liftSimplex_π _ _ _).trans rfl
  · refine (liftSimplex_obj_zero _ _ _).trans ?_
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j => ?_)))
    exact (congrArg₂ (· - ·) (hb x j) (hb x 0)).trans (sub_self 1)

/-- The doubling map `v ↦ 2v` of the bar construction of `(ℤ, +)`. -/
def doubleZ : barZ ⟶ barZ where
  app _ := TypeCat.ofHom fun v => ⟨fun j => 2 * v.1 j, (congrArg (2 * ·) v.2).trans (mul_zero 2)⟩
  naturality _ _ f := by
    ext v
    refine Subtype.ext (funext fun j => ?_)
    change 2 * (v.1 (f.unop.toOrderHom j) - v.1 (f.unop.toOrderHom 0)) =
      2 * v.1 (f.unop.toOrderHom j) - 2 * v.1 (f.unop.toOrderHom 0)
    ring

/-- The doubling functor `(ℤ, +)^⊗ → (ℤ, +)^⊗`, the nerve of the map `∫ barZ → ∫ barZ`
of categories of elements induced by `v ↦ 2v`. -/
def doubleSection :
    uliftFunctor.{0}.obj (nerve barZ.Elements) ⟶ uliftFunctor.{0}.obj (nerve barZ.Elements) :=
  uliftFunctor.map (nerveMap (CategoryOfElements.map doubleZ))

/-- The doubling functor lies over `Δᵒᵖ`. -/
theorem doubleSection_qZ : doubleSection ≫ qZ = qZ := rfl

/-- The label of the doubled potential is twice the label. -/
theorem twoLabel_double (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ) {k : SimplexCategoryᵒᵖ}
    (x : (operatorsOn enrichedBasicTwoPoint.{0}).obj k) (i : Fin (k.unop.len + 1))
    (j : Fin ((x.1.1.down.obj i).unop.len + 1)) :
    twoLabel (fun s => 2 * ψ s) x i j = 2 * twoLabel ψ x i j := by
  unfold twoLabel
  cases x.1.2 (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ k.unop i) (elemVertex _ j) with
  | none => exact (mul_zero 2).symm
  | some s => rfl

/-- The algebra of the doubled potential is the algebra of `ψ` followed by doubling,
`C_{2ψ} = F ∘ C_ψ`. -/
theorem twoObjectFunctor_double (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ) :
    twoObjectFunctor (fun s => 2 * ψ s) = twoObjectFunctor ψ ≫ doubleSection := by
  ext k x
  apply ULift.ext
  apply simplex_eq
  · exact (liftSimplex_π _ _ _).trans (liftSimplex_π x.1.1.down (twoElem ψ x) rfl).symm
  · refine (liftSimplex_obj_zero _ _ _).trans (Eq.trans ?_
      (congrArg (CategoryOfElements.map doubleZ).obj (liftSimplex_obj_zero _ _ _)).symm)
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j => ?_)))
    change twoLabel (fun s => 2 * ψ s) x 0 j - twoLabel (fun s => 2 * ψ s) x 0 0 =
      2 * (twoLabel ψ x 0 j - twoLabel ψ x 0 0)
    rw [twoLabel_double ψ x 0 0, mul_sub]
    exact congrArg (· - _) (twoLabel_double ψ x 0 j)

/-- The label in `{a, b}` of a simplex of `N((el Δ)ᵒᵖ)`: `b` iff its first vertex `(c, j)`
has `j ≠ 0`. -/
def pairLabel (m : SimplexCategoryᵒᵖ)
    (v : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}).obj m) :
    enrichedBasicTwoPoint.{0}.obj m :=
  ULift.up (decide (0 < (show Fin _ from (v.down.obj 0).unop.2).val))

/-- A simplex of `N((el Δ)ᵒᵖ)` over a totally degenerate simplex of `N(Δᵒᵖ)` at `[1]` is
constant. -/
theorem obj_eq_of_over {m : SimplexCategoryᵒᵖ} (f : m.unop ⟶ ⦋0⦌)
    (v : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}).obj m)
    (h : deltaOpNerve.map f.op (deltaOpVertex 1) = elemsProj.app m v)
    (i : Fin (m.unop.len + 1)) : v.down.obj i = v.down.obj 0 := by
  have hc := Functor.congr_hom (congrArg ULift.down h) (homOfLE (Fin.zero_le i))
  have e := elem_eq (𝟙 (v.down.obj i).unop) (v.down.map (homOfLE (Fin.zero_le i))).unop
    (congrArg unop (Functor.congr_obj (congrArg ULift.down h) i).symm |>.trans
      (congrArg unop (Functor.congr_obj (congrArg ULift.down h) 0))) (by
    have ho : ((CategoryOfElements.π (forget SimplexCategory)).op.obj (v.down.obj 0)) =
        (CategoryOfElements.π (forget SimplexCategory)).op.obj (v.down.obj i) :=
      (Functor.congr_obj (congrArg ULift.down h) 0).symm.trans
        (Functor.congr_obj (congrArg ULift.down h) i)
    have h1 : (CategoryOfElements.π (forget SimplexCategory)).op.map
        (v.down.map (homOfLE (Fin.zero_le i))) = eqToHom ho := by
      have h2 := hc.symm
      rw [eqToHom_comp_iff, comp_eqToHom_iff] at h2
      have hid : (deltaOpNerve.map f.op (deltaOpVertex 1)).down.map
          (homOfLE (Fin.zero_le i)) = 𝟙 _ := rfl
      exact h2.trans (by rw [hid]; erw [Category.comp_id, eqToHom_trans]; rfl)
    change _ = ((CategoryOfElements.π (forget SimplexCategory)).op.map
      (v.down.map (homOfLE (Fin.zero_le i)))).unop
    rw [h1, eqToHom_unop]
    simp
    rfl)
  exact congrArg op e

/-- Over a totally degenerate simplex of `N(Δᵒᵖ)` at `[1]`, `pairLabel` is natural. -/
theorem pairLabel_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (f : m.unop ⟶ ⦋0⦌)
    (v : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}).obj m)
    (h : deltaOpNerve.map f.op (deltaOpVertex 1) = elemsProj.app m v) :
    pairLabel m' ((uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) :
      SSet.{0}).map θ v) = pairLabel m v := by
  change ULift.up (decide (0 < (show Fin _ from
    (v.down.obj (θ.unop.toOrderHom 0)).unop.2).val)) = _
  rw [obj_eq_of_over f v h]
  rfl

/-- The vertex `(a, b)` of `Δ_{a,b}ᵒᵖ`: the object `[1]` of `Δᵒᵖ` with label `a` at `0`
and `b` at `1`. -/
def pairVertex : (operatorsOn enrichedBasicTwoPoint.{0}) _⦋0⦌ := by
  classical
  exact ⟨(deltaOpVertex 1, fun m f v => if deltaOpNerve.map f.op (deltaOpVertex 1) =
      elemsProj.app m v then some (pairLabel m v) else none),
    fun m f v => by dsimp only; split <;> simp_all,
    fun m m' θ f v s hs => by
      dsimp only at hs ⊢
      split_ifs at hs with h
      cases hs
      rw [if_pos, pairLabel_map θ f v h]
      · rfl
      rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply, h]
      exact (NatTrans.naturality_apply elemsProj θ v).symm⟩

/-- The labels of `pairVertex` are defined over `[1]`, by `pairLabel`. -/
theorem pairVertex_label {m : SimplexCategoryᵒᵖ} {f : m.unop ⟶ ⦋0⦌}
    {v : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}).obj m}
    (h : deltaOpNerve.map f.op (deltaOpVertex 1) = elemsProj.app m v) :
    pairVertex.1.2 m f v = some (pairLabel m v) :=
  if_pos h

/-- The potential `φ` at the labels of `pairVertex`: `φ(a) = 0`, `φ(b) = 1`. -/
theorem twoLabel_pairVertex (j : Fin 2) :
    twoLabel potential pairVertex 0 j = (j : ℤ) := by
  unfold twoLabel
  rw [pairVertex_label (ULift.ext _ _ (ComposableArrows.ext₀ rfl))]
  fin_cases j <;> rfl

/-- An identity between two `eqToHom`s is an `eqToHom`. -/
theorem eqToHom_id_sandwich {C : Type*} [Category C] {a b c : C} (p : a = b) (q : b = c) :
    eqToHom p ≫ 𝟙 b ≫ eqToHom q = eqToHom (p.trans q) := by
  simp

end EnrichedBasicZ

section ZModels

open EnrichedBasicZ

/-- The V-∞-category with two objects `a`, `b` in the discrete monoidal category `V = (ℤ, +)`:
`C(a, b) = 1`, `C(b, a) = -1`, `C(a, a) = C(b, b) = 0`. It is the algebra of the potential
`φ(a) = 0`, `φ(b) = 1`: a simplex of `Δ_{a,b}ᵒᵖ` with labels `x₀, …, xₙ` on its first object goes
to the partial sums `φ(xᵢ) - φ(x₀)`; every edge of `N(∫ barZ)` is coCartesian, so inert edges go
to inert edges. Non-degenerate (`V` non-trivial, two objects). -/
def zTwoObjectCategoricalAlgebra : CategoricalAlgebraOnSpace EnrichedBasicZ.qZ :=
  ⟨enrichedBasicTwoPoint, inferInstance, twoObjectAlgebra potential⟩

/-- The functor of the two-object V-∞-category. -/
theorem zTwoObjectCategoricalAlgebra_toHom :
    zTwoObjectCategoricalAlgebra.toHom = twoObjectFunctor potential :=
  toHom_vertexOfHom _ (twoObjectFunctor_qZ potential)

/-- The V-functor `[0]_V → C` picking out the object `b` of the two-object V-∞-category `C` in
`V = (ℤ, +)` (the map of objects `* ↦ b`; the transformation is constant at the unit, since
`C(b, b) = 0`). Non-degenerate (`V` non-trivial, not an identity). -/
def zUnitToTwoObjectHom : unitCategory.Hom zTwoObjectCategoricalAlgebra where
  map := yonedaEquiv.symm twoPointB
  trans := fst _ _ ≫ unitCategory.toHom
  trans_zero := by rw [ι₀_fst_assoc]
  trans_one := by
    rw [ι₁_fst_assoc, zTwoObjectCategoricalAlgebra_toHom, unitCategory_toHom]
    exact operatorsOnSpaceMap_b_twoObjectFunctor.symm
  trans_over := by rw [Category.assoc, CategoricalAlgebraOnSpace.toHom_comp_proj]

/-- The object `b` of the two-object V-∞-category in `V = (ℤ, +)`: the V-functor `[0]_V → C`
picking `b`. Non-degenerate. -/
def zTwoObjectObject : zTwoObjectCategoricalAlgebra.Object :=
  ⟨unitCategory, isUnit_unitCategory, zUnitToTwoObjectHom⟩

/-- The object `((ℤ, +), [0]_V)` of `Algcat,co`. -/
def zUnitMonoidalCategoricalAlgebra : MonoidalCategoricalAlgebra.{0} where
  proj := qZ
  monoidal := ⟨isPlanarInfinityOperad_qZ, isCocartesianFibration_qZ⟩
  cat := unitCategory

/-- The two-object V-∞-category `C_ψ` in `V = (ℤ, +)` of a potential `ψ` on `{a, b}`,
with `C_ψ(x, y) = ψ(y) - ψ(x)`. -/
def zPotentialCategoricalAlgebra (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ) :
    CategoricalAlgebraOnSpace EnrichedBasicZ.qZ :=
  ⟨enrichedBasicTwoPoint, inferInstance, twoObjectAlgebra ψ⟩

/-- The functor of `C_ψ`. -/
theorem zPotentialCategoricalAlgebra_toHom (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ) :
    (zPotentialCategoricalAlgebra ψ).toHom = twoObjectFunctor ψ :=
  toHom_vertexOfHom _ (twoObjectFunctor_qZ ψ)

/-- The object `((ℤ, +), C_ψ)` of `Algcat,co`. -/
def zPotentialMonoidalCategoricalAlgebra (ψ : enrichedBasicTwoPoint.{0} _⦋0⦌ → ℤ) :
    MonoidalCategoricalAlgebra.{0} where
  proj := qZ
  monoidal := ⟨isPlanarInfinityOperad_qZ, isCocartesianFibration_qZ⟩
  cat := zPotentialCategoricalAlgebra ψ

/-- The object `((ℤ, +), C_φ)` of `Algcat,co`: the discrete monoidal category `V = (ℤ, +)` with the
two-object V-∞-category `C_φ` on `{a, b}` of the potential `φ(a) = 0`, `φ(b) = 1`
(`C_φ(a, b) = 1`, `C_φ(b, a) = -1`), the codomain of `zDoublingMonoidalHom`. Non-degenerate: `V`
non-trivial, two objects, and a mapping object that is not the unit. -/
def zTwoObjectMonoidalCategoricalAlgebra : MonoidalCategoricalAlgebra.{0} :=
  zPotentialMonoidalCategoricalAlgebra potential

/-- In `V = (ℤ, +)` there is no arrow `C_φ ⟶ [0]_V` of `Algcat(V)` from the two-object
V-∞-category to the unit one (although `zUnitToTwoObjectHom : [0]_V ⟶ C_φ` exists): its
transformation would give, at the object `(a, b)` of `Δ_{a,b}ᵒᵖ`, a morphism of `∫ barZ` over an
identity of `Δᵒᵖ` from `C_φ(a, b) = 1` to the unit `0`, and the fibres of `(ℤ, +)^⊗` are discrete.
Fails if the arrows of `Algcat(V)` are reversed.
Catalogue: ht-def-category-of-categorical-algebras-algcat-v. -/
theorem isEmpty_hom_zTwoObjectCategoricalAlgebra_unitCategory :
    IsEmpty (zTwoObjectCategoricalAlgebra ⟶ unitCategory) := by
  refine ⟨fun F => ?_⟩
  let X := operatorsOn enrichedBasicTwoPoint.{0}
  let e : (X ⊗ Δ[1] : SSet.{0}) _⦋1⦌ := (X.σ 0 pairVertex, stdSimplex.edge 1 0 1 (by decide))
  let E := (F.trans.app _ e).down
  have h0 : (X ⊗ Δ[1] : SSet.{0}).δ 1 e = ι₀.app _ pairVertex :=
    Prod.ext (X.δ_comp_σ_succ_apply 0 pairVertex) (stdSimplex.ext _ _ fun j => by
      fin_cases j; rfl)
  have h1 : (X ⊗ Δ[1] : SSet.{0}).δ 0 e = ι₁.app _ pairVertex :=
    Prod.ext (X.δ_comp_σ_self_apply 0 pairVertex) (stdSimplex.ext _ _ fun j => by
      fin_cases j; rfl)
  have hE0 : E.obj 0 = twoElem potential pairVertex := by
    have hn := NatTrans.naturality_apply F.trans (SimplexCategory.δ (1 : Fin 2)).op e
    have hz : F.trans.app _ (ι₀.app _ pairVertex) =
        zTwoObjectCategoricalAlgebra.toHom.app _ pairVertex :=
      congrArg (fun φ => φ.app _ pairVertex) F.trans_zero
    have hw : (F.trans.app _ ((X ⊗ Δ[1] : SSet.{0}).δ 1 e)).down.obj 0 = E.obj 0 := by
      erw [hn]; rfl
    refine hw.symm.trans ((congrArg (fun y => (F.trans.app _ y).down.obj 0) h0).trans
      ((congrArg (fun y => y.down.obj 0) hz).trans ?_))
    rw [zTwoObjectCategoricalAlgebra_toHom]
    exact liftSimplex_obj_zero _ _ _
  have hE1 : ∀ j, (E.obj 1).2.1 j = 0 := by
    have hn := NatTrans.naturality_apply F.trans (SimplexCategory.δ (0 : Fin 2)).op e
    have hz : F.trans.app _ (ι₁.app _ pairVertex) =
        unitCategory.toHom.app _ ((operatorsOnSpaceMap F.map).app _ pairVertex) :=
      congrArg (fun φ => φ.app _ pairVertex) F.trans_one
    have hw : (F.trans.app _ ((X ⊗ Δ[1] : SSet.{0}).δ 0 e)).down.obj 0 = E.obj 1 := by
      erw [hn]; rfl
    have h2 := hw.symm.trans ((congrArg (fun y => (F.trans.app _ y).down.obj 0) h1).trans
      (congrArg (fun y => y.down.obj 0) hz))
    rw [h2, unitCategory_toHom]
    exact fun _ => rfl
  have hov := congrArg (fun φ => φ.app _ e) F.trans_over
  simp only [NatTrans.comp_app] at hov
  have hc := Functor.congr_hom (congrArg ULift.down hov) (homOfLE (Fin.zero_le (1 : Fin 2)))
  have heq : E.obj 0 = E.obj 1 := elem_eq (𝟙 (E.obj 0)) (E.map (homOfLE (Fin.zero_le 1)))
    (Functor.congr_obj (congrArg ULift.down hov) 0 |>.trans
      (Functor.congr_obj (congrArg ULift.down hov) 1).symm) (by
    have h3 : (E.map (homOfLE (Fin.zero_le 1))).1 = eqToHom _ :=
      hc.trans (eqToHom_id_sandwich _ _)
    refine Eq.trans ?_ h3.symm
    simp)
  have := hE1 1
  rw [← heq, hE0] at this
  change twoLabel potential pairVertex 0 1 - twoLabel potential pairVertex 0 0 = 0 at this
  exact absurd this (by erw [twoLabel_pairVertex, twoLabel_pairVertex]; decide)

end ZModels

/-- The point is a set of objects.
Catalogue: ht-con-ordinary-enriched-categories-and-ordinary-categories-as-a-su. -/
theorem isSetOfObjects_stdSimplex_zero : IsSetOfObjects (Δ[0] : SSet.{u}) := fun _ _ =>
  ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _⟩

/-- The interval `Δ[1]` is not a set of objects: its edge `0 → 1` is not degenerate; fails if
only vertices are checked.
Catalogue: ht-con-ordinary-enriched-categories-and-ordinary-categories-as-a-su. -/
theorem not_isSetOfObjects_stdSimplex_one : ¬ IsSetOfObjects (Δ[1] : SSet.{u}) := fun h => by
  obtain ⟨y, hy⟩ := h 1 (stdSimplex.edge 1 0 1 (by decide))
  have h0 : y 0 = 0 := congrArg (fun z : Δ[1] _⦋1⦌ => z 0) hy
  have h1 : y 0 = 1 := congrArg (fun z : Δ[1] _⦋1⦌ => z 1) hy
  exact absurd (h0.symm.trans h1) (by decide)

namespace EnrichedBasicChecks

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
theorem relativeFunctorSpace_toHom_comp {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- `N((el [n] ↦ {0,…,n})ᵒᵖ) → N(Δᵒᵖ)`, the map under `Δ_Sᵒᵖ`. -/
abbrev elementsProj : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) :
    SSet.{u}) ⟶ deltaOpNerve.{u} :=
  uliftFunctor.map (nerveMap (CategoryOfElements.π (forget SimplexCategory)).op)

/-- Over a constant simplex at `[n]`, all vertices of a simplex of `N(elᵒᵖ)` agree. -/
theorem obj_eq_of_const {k n : ℕ}
    (v : ComposableArrows (forget SimplexCategory).Elementsᵒᵖ k)
    (hv : ∀ j, (v.obj j).unop.1 = ⦋n⦌)
    (hm : ∀ j, (v.map (homOfLE (Fin.zero_le j))).unop.1 = eqToHom (by rw [hv, hv]))
    (j : Fin (k + 1)) : v.obj j = v.obj 0 := by
  have := EnrichedBasicZ.elem_eq (𝟙 (v.obj j).unop) (v.map (homOfLE (Fin.zero_le j))).unop
    (by rw [hv, hv]) (by rw [hm, CategoryOfElements.id_val, Category.id_comp])
  exact congrArg op this

/-- A map caught between two `eqToHom`s and equal there to an `eqToHom` is one. -/
theorem eqToHom_of_sandwich {C : Type*} [Category C] {a b c d : C} (F : a ⟶ d) (G : b ⟶ c)
    (p : a = b) (q : c = d) (h : F = eqToHom p ≫ G ≫ eqToHom q) (r : a = d)
    (hF : F = eqToHom r) : G = eqToHom (p.symm.trans (r.trans q.symm)) := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact h ▸ hF

/-- A simplex of `N(elᵒᵖ)` over a constant simplex at `[n]` lies over `[n]` at each
vertex, and its edges from the vertex `0` lie over identities. -/
theorem over_const {m : SimplexCategoryᵒᵖ} {n : ℕ} (f : m.unop ⟶ ⦋0⦌)
    (v : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{u}).obj m)
    (h : deltaOpNerve.{u}.map f.op (deltaOpVertex n) = elementsProj.{u}.app m v) :
    ∃ hv : ∀ j, (v.down.obj j).unop.1 = ⦋n⦌,
      ∀ j, (v.down.map (homOfLE (Fin.zero_le j))).unop.1 = eqToHom (by rw [hv, hv]) := by
  have h' := congrArg ULift.down h
  have hv : ∀ j, (v.down.obj j).unop.1 = ⦋n⦌ := fun j =>
    (congrArg unop (Functor.congr_obj h' j)).symm
  refine ⟨hv, fun j => ?_⟩
  have := Functor.congr_hom h' (homOfLE (Fin.zero_le j))
  have hG := eqToHom_of_sandwich _ _ _ _ this rfl rfl
  apply Quiver.Hom.op_inj
  rw [eqToHom_op]
  exact hG

/-- The point `i ∈ {0, …, n}` of an element `([n], i)`. -/
def objLabel {n : ℕ} (e : (forget SimplexCategory).Elements) (he : e.1 = ⦋n⦌) : Fin (n + 1) :=
  cast (congrArg (fun c => (forget SimplexCategory).obj c) he) e.2

/-- `objLabel` depends only on the element. -/
theorem objLabel_congr {n : ℕ} {e e' : (forget SimplexCategory).Elements} (h : e = e')
    (he : e.1 = ⦋n⦌) (he' : e'.1 = ⦋n⦌) : objLabel e he = objLabel e' he' := by
  subst h; rfl

/-- The vertex of `Δ_Sᵒᵖ` over `[n]` with objects `a 0, …, a n`. -/
noncomputable def tupleVertex {S : SSet.{u}} {n : ℕ} (a : Fin (n + 1) → S _⦋0⦌) :
    (operatorsOn S) _⦋0⦌ := by
  classical
  exact ⟨(deltaOpVertex n, fun m f v =>
      if h : deltaOpNerve.{u}.map f.op (deltaOpVertex n) = elementsProj.{u}.app m v then
        some (S.map f.op (a (objLabel (v.down.obj 0).unop ((over_const f v h).1 0))))
      else none),
    fun m f v => by
      dsimp only
      split
      · exact ⟨fun _ => by assumption, fun _ => rfl⟩
      · exact ⟨fun h' => absurd h' Bool.false_ne_true, fun h' => absurd h' (by assumption)⟩,
    fun m m' θ f v s hs => by
      dsimp only at hs ⊢
      split_ifs at hs with h
      cases hs
      have h' : deltaOpNerve.{u}.map (θ.unop ≫ f).op (deltaOpVertex n) =
          elementsProj.{u}.app m'
            ((uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{u}).map
              θ v) := by
        rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply, h]
        exact (NatTrans.naturality_apply elementsProj θ v).symm
      rw [dif_pos h', op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply]
      congr 3
      obtain ⟨hv, hm⟩ := over_const f v h
      exact congrArg a (objLabel_congr (congrArg unop (obj_eq_of_const v.down hv hm _)) _ _)⟩

/-- Functors into a faithful functor's source agree when their objects and their
composites agree. -/
theorem functor_eq_of_faithful {J C D : Type*} [Category J] [Category C] [Category D]
    (P : C ⥤ D) [P.Faithful] (G H : J ⥤ C) (hobj : ∀ j, G.obj j = H.obj j)
    (hP : G ⋙ P = H ⋙ P) : G = H :=
  CategoryTheory.Functor.ext hobj fun j j' φ => P.map_injective (by
    have := Functor.congr_hom hP φ
    simp only [Functor.comp_map] at this
    rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map])

/-- A simplex of `N(elᵒᵖ)` over a constant simplex at `[n]` is degenerate on its first
vertex `([n], i)`. -/
theorem eq_map_vertex {m : SimplexCategoryᵒᵖ} {n : ℕ} (f : m.unop ⟶ ⦋0⦌)
    (v : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{u}).obj m)
    (h : deltaOpNerve.{u}.map f.op (deltaOpVertex n) = elementsProj.{u}.app m v) :
    v = (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{u}).map f.op
      (ULift.up (ComposableArrows.mk₀ (op (Sigma.mk
        (β := fun c : SimplexCategory => (forget SimplexCategory).obj c) ⦋n⦌
          (objLabel (v.down.obj 0).unop ((over_const f v h).1 0)))))) := by
  obtain ⟨hv, hm⟩ := over_const f v h
  have h0 : v.down.obj 0 = op (Sigma.mk
      (β := fun c : SimplexCategory => (forget SimplexCategory).obj c) ⦋n⦌
        (objLabel (v.down.obj 0).unop ((over_const f v h).1 0))) := by
    apply congrArg op
    exact Sigma.ext (hv 0) (cast_heq _ _).symm
  have hobj : ∀ j, v.down.obj j = op (Sigma.mk
      (β := fun c : SimplexCategory => (forget SimplexCategory).obj c) ⦋n⦌
        (objLabel (v.down.obj 0).unop ((over_const f v h).1 0))) := fun j =>
    (obj_eq_of_const v.down hv hm j).trans h0
  apply ULift.ext
  refine functor_eq_of_faithful (CategoryOfElements.π (forget SimplexCategory)).op _ _ hobj ?_
  exact congrArg ULift.down h.symm

/-- A vertex over `[n]` with objects `a`. -/
theorem exists_of_objects {S : SSet.{u}} (n : ℕ) (a : Fin (n + 1) → S _⦋0⦌) :
    ∃ x : (operatorsOn S) _⦋0⦌, x.1.1 = deltaOpVertex n ∧ ∀ i : Fin (n + 1),
      x.1.2 (op ⦋0⦌) (𝟙 _) (ULift.up (ComposableArrows.mk₀ (op (Sigma.mk
        (β := fun c : SimplexCategory => (forget SimplexCategory).obj c) ⦋n⦌ i)))) =
        some (a i) := by
  refine ⟨tupleVertex a, rfl, fun i => ?_⟩
  simp only [tupleVertex]
  rw [dif_pos (by rw [op_id, Functor.map_id_apply]; rfl)]
  simp only [op_id, Functor.map_id_apply]
  rfl

/-- Two vertices over `[n]` with the same objects are equal. -/
theorem ext_of_objects {S : SSet.{u}} {n : ℕ} (x y : (operatorsOn S) _⦋0⦌)
    (hx : x.1.1 = deltaOpVertex n) (hy : y.1.1 = deltaOpVertex n)
    (h : ∀ i : Fin (n + 1), x.1.2 (op ⦋0⦌) (𝟙 _) (ULift.up (ComposableArrows.mk₀ (op (Sigma.mk
        (β := fun c : SimplexCategory => (forget SimplexCategory).obj c) ⦋n⦌ i)))) =
      y.1.2 (op ⦋0⦌) (𝟙 _) (ULift.up (ComposableArrows.mk₀ (op (Sigma.mk
        (β := fun c : SimplexCategory => (forget SimplexCategory).obj c) ⦋n⦌ i))))) :
    x = y := by
  apply Subtype.ext
  refine Prod.ext (hx.trans hy.symm) ?_
  funext m f v
  by_cases hov : deltaOpNerve.{u}.map f.op (deltaOpVertex n) = elementsProj.{u}.app m v
  · rw [eq_map_vertex f v hov]
    set i := objLabel (v.down.obj 0).unop ((over_const f v hov).1 0)
    have hsx := (x.2.1 (op ⦋0⦌) (𝟙 _) (ULift.up (ComposableArrows.mk₀ (op (Sigma.mk
      (β := fun c : SimplexCategory => (forget SimplexCategory).obj c) ⦋n⦌ i))))).2
        (by rw [op_id, Functor.map_id_apply, hx]; rfl)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hsx
    have hs' := (h i).symm.trans hs
    have e1 := x.2.2 _ _ f.op (𝟙 _) _ s hs
    have e2 := y.2.2 _ _ f.op (𝟙 _) _ s hs'
    simp only [Quiver.Hom.unop_op, Category.comp_id] at e1 e2
    rw [e1, e2]
  · have ex : x.1.2 m f v = none := Option.not_isSome_iff_eq_none.1 fun hs => hov (by
      have := (x.2.1 m f v).1 hs
      rwa [hx] at this)
    have ey : y.1.2 m f v = none := Option.not_isSome_iff_eq_none.1 fun hs => hov (by
      have := (y.2.1 m f v).1 hs
      rwa [hy] at this)
    rw [ex, ey]

end EnrichedBasicChecks

/-- Definition 2.4.2 in its own words: a functor `F : Δ_Sᵒᵖ → N` over `Δᵒᵖ` is an `N`-enriched
∞-category iff it carries every coCartesian edge of `Δ_Sᵒᵖ` over an inert map of `Δᵒᵖ` to a
`ρ`-coCartesian edge (its image lies over the same inert map, `F` being over `Δᵒᵖ`); fails if the
inert condition is dropped (every functor) or asks more than coCartesian images.
Catalogue: ht-def-enrichment-in-a-generalized-non-symmetric-operad. -/
theorem exists_enrichedCategoriesOn_iff_isCocartesianEdge (S : SSet.{u})
    (ρ : N ⟶ deltaOpNerve.{u}) (F : (relativeFunctorSpace (operatorsOnSpace S) ρ) _⦋0⦌) :
    (∃ C : (enrichedCategoriesOn S ρ) _⦋0⦌, C.1 = F) ↔
      ∀ e, IsPlanarInertEdge (operatorsOnSpace S) e →
        IsCocartesianEdge ρ ((relativeFunctorSpace.toHom F).app _ e) := by
  rw [exists_enrichedCategoriesOn_iff]
  refine forall_congr' fun e => imp_congr_right fun he => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 : ρ.app _ ((relativeFunctorSpace.toHom F).app _ e) = (operatorsOnSpace S).app _ e :=
    congrArg (fun φ : operatorsOn S ⟶ deltaOpNerve.{u} => φ.app _ e)
      (EnrichedBasicChecks.relativeFunctorSpace_toHom_comp F)
  rw [h1]
  exact he.1

/-- On vertices only: the fibre of `Δ_Sᵒᵖ → Δᵒᵖ` over `[n]` is `S^{n+1}` (§4.1, Remark 4.1.2),
not `S^n`: a vertex `x` of `Δ_Sᵒᵖ` over `[n]` carries an object of `S` at each of the `n + 1`
points `i ∈ {0, …, n}`, its value at the vertex `([n], i)`.
Catalogue: ht-def-enrichment-in-a-generalized-non-symmetric-operad. -/
theorem operatorsOn_exists_objects_of_over {S : SSet.{u}} (n : ℕ) (x : (operatorsOn S) _⦋0⦌)
    (hx : x.1.1 = deltaOpVertex n) :
    ∃ a : Fin (n + 1) → S _⦋0⦌, ∀ i : Fin (n + 1), x.1.2 (op ⦋0⦌) (𝟙 _)
      (ULift.up (ComposableArrows.mk₀ (op (Sigma.mk
        (β := fun c : SimplexCategory => (forget SimplexCategory).obj c) ⦋n⦌ i)))) =
        some (a i) := by
  have hs : ∀ i : Fin (n + 1), (x.1.2 (op ⦋0⦌) (𝟙 _)
      (ULift.up (ComposableArrows.mk₀ (op (Sigma.mk
        (β := fun c : SimplexCategory => (forget SimplexCategory).obj c) ⦋n⦌ i))))).isSome :=
    fun i => (x.2.1 _ _ _).2 (by rw [op_id, Functor.map_id_apply, hx]; rfl)
  exact ⟨fun i => (x.1.2 _ _ _).get (hs i), fun i => (Option.some_get (hs i)).symm⟩

/-- The vertices of `Δ_Sᵒᵖ` over `[n]` are the `(n + 1)`-tuples of objects of `S` (§4.1, Remark
4.1.2: the fibre over `[n]` is `S^{n+1}`): each tuple `a` is the tuple of objects of exactly one
vertex over `[n]`; fails for a fibre `S^n`, or if the objects do not determine the vertex. Not
claimed: the higher simplices of the fibre, or that `Δ_Sᵒᵖ → Δᵒᵖ` is a left fibration.
Catalogue: ht-def-enrichment-in-a-generalized-non-symmetric-operad. -/
theorem operatorsOn_existsUnique_of_objects {S : SSet.{u}} (n : ℕ) (a : Fin (n + 1) → S _⦋0⦌) :
    ∃! x : (operatorsOn S) _⦋0⦌, x.1.1 = deltaOpVertex n ∧ ∀ i : Fin (n + 1),
      x.1.2 (op ⦋0⦌) (𝟙 _) (ULift.up (ComposableArrows.mk₀ (op (Sigma.mk
        (β := fun c : SimplexCategory => (forget SimplexCategory).obj c) ⦋n⦌ i)))) =
        some (a i) := by
  obtain ⟨x, hx, hxa⟩ := EnrichedBasicChecks.exists_of_objects n a
  exact ⟨x, ⟨hx, hxa⟩, fun y hy =>
    EnrichedBasicChecks.ext_of_objects y x hy.1 hx fun i => (hy.2 i).trans (hxa i).symm⟩

end SSet
