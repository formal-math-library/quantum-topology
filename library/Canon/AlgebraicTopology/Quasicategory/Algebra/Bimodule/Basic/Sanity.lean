import Canon.AlgebraicTopology.Quasicategory.Algebra.Bimodule.Basic
import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.BarConstruction.Sanity
import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Ek.Sanity

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.BimoduleSanity

variable {C O O' M P O'' : SSet.{u}}

/-- A trivial fibration of simplicial sets is surjective on vertices (lift against `∅ → Δ⁰`). -/
theorem exists_app_eq_of_trivialFibrations' {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : trivialFibrations f) (y : Y _⦋0⦌) : ∃ x : X _⦋0⦌, f.app _ x = y := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to X) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι f
      (yonedaEquiv.symm y) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨yonedaEquiv sq.lift, ?_⟩
  rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- The target of the edge named by a vertex of `Fun(Δ¹, O)` is its value at `1`. -/
theorem edgeOfArrowVertex_δ_zero' {O : SSet.{u}} (v : ((ihom Δ[1]).obj O) _⦋0⦌) :
    O.δ 0 (edgeOfArrowVertex v) = (evalArrow O 1).app _ v := by
  conv_rhs => rw [← SSet.yonedaEquiv.apply_symm_apply v]
  rw [edgeOfArrowVertex, ← stdSimplex.yonedaEquiv_δ_comp, ← yonedaEquiv_comp]
  congr 1
  rw [stdSimplex.δ_zero_eq_const, evalArrow, uncurry_eq]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [comp_const]
  · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, Category.comp_id]
    rw [← Category.assoc]
    convert Category.id_comp _
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The source of the edge named by a vertex of `Fun(Δ¹, O)` is its evaluation at `0`. -/
theorem edgeOfArrowVertex_δ_one' {O : SSet.{u}} (v : ((ihom Δ[1]).obj O) _⦋0⦌) :
    O.δ 1 (edgeOfArrowVertex v) = (evalArrow O 0).app _ v := by
  conv_rhs => rw [← SSet.yonedaEquiv.apply_symm_apply v]
  rw [edgeOfArrowVertex, ← stdSimplex.yonedaEquiv_δ_comp, ← yonedaEquiv_comp]
  congr 1
  rw [stdSimplex.δ_one_eq_const, evalArrow, uncurry_eq]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [comp_const]
  · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, Category.comp_id]
    rw [← Category.assoc]
    convert Category.id_comp _
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A constant map takes its value at every vertex. -/
theorem const_app_zero' {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have key : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Y.map f.op y = y := fun f ↦ by
    rw [Subsingleton.elim f (𝟙 _)]; simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
  exact key _

/-- The vertex of `Fun_S(A, S)` (over `𝟙 S`), the functor `f` itself. -/
def relativeFunctorSpaceIdVertex {A S : SSet.{u}} (f : A ⟶ S) :
    (relativeFunctorSpace f (𝟙 S)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (const _) (𝟙 _) (by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]))

/-- Every vertex of `Fun_S(A, S)` (over `𝟙 S`) names `f`. -/
theorem relativeFunctorSpace_id_toHom {A S : SSet.{u}} {f : A ⟶ S}
    (v : (relativeFunctorSpace f (𝟙 S)) _⦋0⦌) : relativeFunctorSpace.toHom v = f := by
  simpa only [Category.comp_id] using relativeFunctorSpace.toHom_comp v

/-- A vertex lies in a full simplicial subset iff it satisfies the predicate. -/
theorem mem_fullSubcomplex_zero {X : SSet.{u}} {S : X _⦋0⦌ → Prop} {x : X _⦋0⦌} :
    x ∈ (fullSubcomplex X S).obj (op ⦋0⦌) ↔ S x := by
  constructor
  · intro h; simpa using h (𝟙 _)
  · intro h f
    have hf : f = 𝟙 _ := Subsingleton.elim _ _
    subst hf
    simpa using h

/-- A simplex map applied to a simplex, through the Yoneda bijection. -/
theorem yonedaEquiv_symm_app {X Y : SSet.{u}} (F : X ⟶ Y) {n : SimplexCategory}
    (x : X.obj (op n)) : yonedaEquiv.symm (F.app _ x) = yonedaEquiv.symm x ≫ F := by
  rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Simplices of a pullback are determined by their two projections. -/
theorem pullback_obj_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {n : SimplexCategory}
    {z z' : (pullback f g).obj (op n)}
    (h₁ : (pullback.fst f g).app _ z = (pullback.fst f g).app _ z')
    (h₂ : (pullback.snd f g).app _ z = (pullback.snd f g).app _ z') : z = z' :=
  yonedaEquiv.symm.injective (pullback.hom_ext
    (by rw [← yonedaEquiv_symm_app, ← yonedaEquiv_symm_app, h₁])
    (by rw [← yonedaEquiv_symm_app, ← yonedaEquiv_symm_app, h₂]))

open Classical in
/-- The family over `x` with value `r y` wherever it is defined, a simplex of
`Fun_B(-, S)` over `x` for `q = 𝟙 S`. -/
noncomputable def idSection {B S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S)
    {n : SimplexCategoryᵒᵖ} (x : B.obj n) : (fiberwiseSections π r (𝟙 S)).obj n :=
  ⟨(x, fun _ a y => if B.map a.op x = π.app _ y then some (r.app _ y) else none),
    fun k a y => by by_cases h : B.map a.op x = π.app _ y <;> simp [h],
    fun k j b a y c h => by
      dsimp only at h ⊢
      by_cases hx : B.map a.op x = π.app _ y
      · rw [if_pos hx, Option.some.injEq] at h
        subst h
        have e : B.map (b ≫ a).op x = π.app _ (Y.map b.op y) := by
          rw [op_comp, Functor.map_comp_apply, hx, NatTrans.naturality_apply]
        rw [if_pos e, NatTrans.naturality_apply]
      · rw [if_neg hx] at h; exact absurd h (by simp),
    fun k a y c h => by
      dsimp only at h
      by_cases hx : B.map a.op x = π.app _ y
      · rw [if_pos hx, Option.some.injEq] at h; exact h.symm
      · rw [if_neg hx] at h; exact absurd h (by simp)⟩

/-- For `C^⊗ = O^⊗`, `Mod~^O(O)^⊗ → O^⊗` is injective on simplices. -/
theorem modObjectsTilde_id_injective {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (n : SimplexCategoryᵒᵖ) (m m' : (modObjectsTilde pO (𝟙 O)).obj n) (h : m.1.1 = m'.1.1) :
    m = m' := by
  refine Subtype.ext (Prod.ext h ?_)
  funext k a y
  by_cases hs : (m.1.2 k a y).isSome
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
    have hs' : (m'.1.2 k a y).isSome :=
      (m'.2.1 k a y).2 (by rw [← h]; exact (m.2.1 k a y).1 hs)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs'
    rw [hc, hc']
    exact congrArg some ((m.2.2.2 k a y c hc).trans (m'.2.2.2 k a y c' hc').symm)
  · have hs' : ¬ (m'.1.2 k a y).isSome := fun h' =>
      hs ((m.2.1 k a y).2 (by rw [h]; exact (m'.2.1 k a y).1 h'))
    rw [Option.not_isSome_iff_eq_none] at hs hs'
    rw [hs, hs']

/-- For `C^⊗ = O^⊗`, every simplex of `Mod~^O(O)^⊗` lies in `Mod^O(O)^⊗`. -/
theorem modObjects_id_eq_top {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) :
    modObjects pO (𝟙 O) = ⊤ := by
  refine eq_top_iff.2 fun n m _ f a y c hy hc => ?_
  have hc' : c = (semiInertArrowCategory.eval pO 1).app _ y :=
    ((modObjectsTilde pO (𝟙 O)).map f.op m).2.2.2 _ _ _ _ hc
  rw [hc', Category.id_comp]
  exact hy.2

/-- `Mod^O_A(C)^⊗ → O^⊗`. -/
noncomputable def modObjectsOverProj {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (A : (algSections pO q : SSet.{u}) _⦋0⦌) : modObjectsOver pO q A ⟶ O :=
  pullback.fst _ _ ≫ (modObjectsOperad pO q).ι ≫ fst _ _ ≫ (modObjects pO q).ι ≫
    fiberwiseSections.proj _ _ q

/-- The pairs `(M, A)` of `Mod^O(O)^⊗ ⊗ Alg_O(O)` whose second component is (degenerate at) `A`. -/
noncomputable def idAlgebraPairs {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (A : (algSections pO (𝟙 O) : SSet.{u}) _⦋0⦌) :
    ((modObjects pO (𝟙 O) : SSet.{u}) ⊗ (algSections pO (𝟙 O) : SSet.{u})).Subcomplex where
  obj n := {s | ∃ t, s.2 = (const (X := Δ[0]) A).app n t}
  map g _ := fun ⟨t, ht⟩ => ⟨Δ[0].map g t,
    (congrArg ((algSections pO (𝟙 O) : SSet.{u}).map g) ht).trans
      (NatTrans.naturality_apply (const A) g t).symm⟩

/-- For the identity algebra, `A ∘ pr : O^⊗ × Δⁿ → O^⊗` is the projection. -/
theorem uncurry_const_id {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (A : (algSections pO (𝟙 O) : SSet.{u}) _⦋0⦌) (hA : relativeFunctorSpace.toHom A.1 = 𝟙 O)
    {n : SimplexCategory} (t : (Δ[0] : SSet.{u}).obj (op n)) :
    uncurry (yonedaEquiv.symm ((algSections.toFun (𝟙 O)).app _
      ((algSections pO (𝟙 O)).ι.app _ ((const (X := Δ[0]) A).app _ t)))) = fst O _ := by
  have hu : uncurry (yonedaEquiv.symm ((algSections.toFun (𝟙 O)).app _ A.1)) = fst O Δ[0] := by
    have h1 : fst O Δ[0] ≫ lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [← Category.id_comp (uncurry _), ← h1, Category.assoc]
    change fst O Δ[0] ≫ relativeFunctorSpace.toHom A.1 = _
    rw [hA, Category.comp_id]
  have e : yonedaEquiv.symm A ≫ (algSections pO (𝟙 O)).ι ≫ algSections.toFun (𝟙 O) =
      yonedaEquiv.symm ((algSections.toFun (𝟙 O)).app _ A.1) := by
    rw [← Category.assoc, ← yonedaEquiv_symm_app, ← yonedaEquiv_symm_app]; rfl
  rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app, yonedaEquiv_symm_app, ← yonedaEquiv_symm_zero,
    Category.assoc, Category.assoc, e, uncurry_natural_left, hu, whiskerLeft_fst]

theorem idAlgebraPairs_le {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (A : (algSections pO (𝟙 O) : SSet.{u}) _⦋0⦌) (hA : relativeFunctorSpace.toHom A.1 = 𝟙 O) :
    idAlgebraPairs pO A ≤ modObjectsOperad pO (𝟙 O) :=
  le_sSup fun n s ⟨t, ht⟩ k a y c _ hc => by
    change c = (uncurry (yonedaEquiv.symm ((algSections.toFun (𝟙 O)).app _
      ((algSections pO (𝟙 O)).ι.app _ s.2)))).app _ _
    rw [ht, uncurry_const_id pO A hA]
    exact s.1.1.2.2.2 k a y c hc

/-- For `C^⊗ = O^⊗` and `A` the identity algebra,
`Mod^O_A(O)^⊗ → O^⊗` is an isomorphism. -/
theorem isIso_modObjectsOverProj_id {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (A : (algSections pO (𝟙 O) : SSet.{u}) _⦋0⦌) (hA : relativeFunctorSpace.toHom A.1 = 𝟙 O) :
    IsIso (modObjectsOverProj pO (𝟙 O) A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  constructor
  · intro z z' h
    have hw (z : (modObjectsOver pO (𝟙 O) A).obj n) := congrArg (fun f => f.app n z)
      (pullback.condition (f := (modObjectsOperad pO (𝟙 O)).ι ≫ snd _ _) (g := const A))
    have hsnd : (pullback.snd ((modObjectsOperad pO (𝟙 O)).ι ≫ snd _ _) (const A)).app n z =
        (pullback.snd ((modObjectsOperad pO (𝟙 O)).ι ≫ snd _ _) (const A)).app n z' :=
      stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    refine pullback_obj_ext ?_ hsnd
    have h2 := (hw z).trans (Eq.trans (congrArg (fun w => (const A : Δ[0] ⟶ _).app n w) hsnd)
      (hw z').symm)
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · exact modObjectsTilde_id_injective pO n _ _ h
    · exact h2
  · intro x
    let t : (Δ[0] : SSet.{u}).obj n := yonedaEquiv (stdSimplex.isTerminalObj₀.from _)
    let s : (modObjectsOperad pO (𝟙 O) : SSet.{u}).obj n :=
      ⟨(⟨idSection _ _ x, by rw [modObjects_id_eq_top]; trivial⟩, (const A).app n t),
        idAlgebraPairs_le pO A hA n ⟨t, rfl⟩⟩
    refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm s) (stdSimplex.isTerminalObj₀.from _)
      (yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl))), ?_⟩
    rw [modObjectsOverProj, NatTrans.comp_app_apply, ← yonedaEquiv_comp, pullback.lift_fst,
      Equiv.apply_symm_apply]
    rfl

/-- On a vertex `(M, A)` of `Mod^O(C)^⊗` (HA 3.3.3.8), `M` at a null arrow `y` is `A(e₁ y)`. -/
theorem modObjectsOperad_null {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (s : ((modObjects pO q : SSet.{u}) ⊗ (algSections pO q : SSet.{u})) _⦋0⦌)
    (hs : s ∈ (modObjectsOperad pO q).obj (op ⦋0⦌))
    (y : (semiInertArrowCategory pO : SSet.{u}) _⦋0⦌)
    (hy : y ∈ (nullArrows pO).obj (op ⦋0⦌)) (c : C _⦋0⦌) (hc : s.1.1.1.2 ⦋0⦌ (𝟙 _) y = some c) :
    c = (uncurry (yonedaEquiv.symm ((algSections.toFun q).app _ s.2.1))).app _
      ((semiInertArrowCategory.eval pO 1).app _ y, stdSimplex.objEquiv.symm (𝟙 _)) := by
  rw [modObjectsOperad, Subfunctor.sSup_obj] at hs
  obtain ⟨_, ⟨T, hT, rfl⟩, hsT⟩ := hs
  exact hT _ s hsT ⦋0⦌ (𝟙 _) y c hy hc

/-- Test (degenerate): with no values (`C = ∅`) there is no section over the vertex of `Δ⁰`,
since a section has a value at every `(a, y)` with `a^*σ = π y`; fails if values were only
required to lie over matching simplices (partial sections).
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem dependentSections_isEmpty :
    IsEmpty ((dependentSections (𝟙 (Δ[0] : SSet.{u})) (𝟙 _)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι).obj (op ⦋0⦌)) := by
  refine ⟨fun p => ?_⟩
  have hb : (Δ[0] : SSet.{u}).map (𝟙 ⦋0⦌).op p.1.1 =
      NatTrans.app (𝟙 (Δ[0] : SSet.{u})) (op ⦋0⦌) p.1.1 := by
    simp
  obtain ⟨c, -⟩ := Option.isSome_iff_exists.1 ((p.2.1 ⦋0⦌ (𝟙 _) p.1.1).2 hb)
  have hc := c.2
  simp at hc

/-- Test (degenerate): over the empty `Y` every simplex of `B` carries exactly one section, so
the projection is a bijection on vertices.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem dependentSections_proj_bijective :
    Function.Bijective ((dependentSections.proj (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (𝟙 (Δ[0] : SSet.{u}))).app (op ⦋0⦌)) := by
  refine ⟨fun p p' h => Subtype.ext (Prod.ext h (funext fun k => funext fun a => funext
    fun y => absurd y.2 (by simp))), fun σ => ?_⟩
  exact ⟨⟨(σ, fun _ _ y => absurd y.2 (by simp)), fun _ _ y => absurd y.2 (by simp),
    fun _ _ _ _ y => absurd y.2 (by simp), fun _ _ y => absurd y.2 (by simp)⟩, rfl⟩

/-- With no marked edges of `Y` every vertex is inert-preserving (here over `Δ⁰`, where
every edge carries a value); fails if ALL values at edges had to be marked.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem inertPreserving_vacuous :
    dependentSections.inertPreserving (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) (𝟙 (Δ[0] : SSet.{u}))
      (fun _ => False) (fun _ => False) = ⊤ :=
  top_le_iff.1 (le_sSup fun _ _ _ _ _ h _ => h.elim)

/-- Non-instance: the fold `⟨2⟩ → ⟨1⟩` (both points to `1`) is not semi-inert in
`Comm^⊗ = N(Fin∗)`; fails if the idle (at most one preimage) clause were dropped.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem not_isSemiInertOver_fold :
    ¬ IsSemiInertOver (𝟙 finPointedNerve.{u})
      (finStarEdge (FinPointed.ofPartial fun _ : Fin 2 => (some 0 : Option (Fin 1)))) := by
  rintro ⟨h, -⟩
  have h01 := h ⟨0, Nat.zero_lt_one⟩ (some 0 : Option (Fin 2)) (some 1 : Option (Fin 2)) rfl rfl
  exact absurd (Option.some.inj (h01 : (some 0 : Option (Fin 2)) = some 1)) (by decide)

/-- Non-instance: a vertex of `Fun(Δ¹, N(Fin∗))` naming the fold is not in `K_Comm`; fails if
`K_O` were all of `Fun(Δ¹, O^⊗)`.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem fold_not_mem_modOperadSemiInertArrows
    (v : ((ihom Δ[1]).obj finPointedNerve.{u}) _⦋0⦌)
    (hv : edgeOfArrowVertex v =
      finStarEdge (FinPointed.ofPartial fun _ : Fin 2 => (some 0 : Option (Fin 1)))) :
    v ∉ (modOperadSemiInertArrows (𝟙 finPointedNerve.{u})).obj (op ⦋0⦌) := by
  intro hm
  have h : IsSemiInertOver (𝟙 finPointedNerve.{u}) (edgeOfArrowVertex v) :=
    mem_fullSubcomplex_zero.1 hm
  rw [hv] at h
  exact not_isSemiInertOver_fold h

/-- A vertex of `Fun(Δ¹, N(Fin∗))` naming the identity of `⟨1⟩` lies in `K_Comm` (the
identity is idle, and a composite `g ∘ id` with `g` inert is inert); fails if `K_O` were empty or
cut down to the non-identity arrows.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem id_mem_modOperadSemiInertArrows
    (v : ((ihom Δ[1]).obj finPointedNerve.{u}) _⦋0⦌)
    (hv : edgeOfArrowVertex v = finStarEdge (𝟙 (FinPointed.of 1))) :
    v ∈ (modOperadSemiInertArrows (𝟙 finPointedNerve.{u})).obj (op ⦋0⦌) := by
  refine mem_fullSubcomplex_zero.2 ⟨?_, fun τ _ _ h1 => ⟨h1, fun _ _ τ _ sq =>
    ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := Category.comp_id _ }⟩⟩⟩⟩
  rw [hv]
  intro j i i' h h'
  exact (show i = some j from h).trans (show i' = some j from h').symm

/-- Non-instance: a vertex of `Fun(Δ¹, N(Fin∗))` naming the fold is not in the upstream `K_Comm`
(`semiInertArrowCategory`, which the constructions of the module use); fails if `K_O` were all of
`Fun(Δ¹, O^⊗)` or the idle clause of `IsSemiInertOver` were dropped.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem fold_not_mem_semiInertArrowCategory
    (v : ((ihom Δ[1]).obj finPointedNerve.{u}) _⦋0⦌)
    (hv : edgeOfArrowVertex v =
      finStarEdge (FinPointed.ofPartial fun _ : Fin 2 => (some 0 : Option (Fin 1)))) :
    v ∉ (semiInertArrowCategory (𝟙 finPointedNerve.{u})).obj (op ⦋0⦌) := by
  intro hm
  have h : IsSemiInertOver (𝟙 finPointedNerve.{u}) (edgeOfArrowVertex v) :=
    mem_fullSubcomplex_zero.1 hm
  rw [hv] at h
  exact not_isSemiInertOver_fold h

/-- Non-instance: the identity arrow of `⟨1⟩` is not a null arrow (it sends `1` to `1`, not to
the base point). The statement would fail if being null were read as a condition that the base
point always satisfies, or if the null condition were dropped.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem id_not_mem_operadNullArrows
    (y : (semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋0⦌)
    (hy : edgeOfArrowVertex ((semiInertArrowCategory (𝟙 _)).ι.app _ y) =
      finStarEdge (𝟙 (FinPointed.of 1))) :
    y ∉ (operadNullArrows (𝟙 finPointedNerve.{u})).obj (op ⦋0⦌) := by
  intro h
  have h0 : ∀ i, (edgeOfArrowVertex ((semiInertArrowCategory (𝟙 finPointedNerve.{u})).ι.app _
      y)).down.hom.hom.toFun i = none := mem_fullSubcomplex_zero.1 h
  rw [hy] at h0
  exact Option.some_ne_none _ (h0 (some (0 : Fin 1)))

/-- `e₀` of an arrow `⟨0⟩ → ⟨1⟩` of `K_Comm` is its source `⟨0⟩`, not its target; fails if
the evaluations were swapped.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem semiInertEval_zero_of_source_zero
    (y : (semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋0⦌)
    (g : FinPointed.of 0 ⟶ FinPointed.of 1)
    (hy : edgeOfArrowVertex ((semiInertArrowCategory (𝟙 _)).ι.app _ y) = finStarEdge g) :
    (semiInertEval (𝟙 finPointedNerve.{u}) 0).app _ y = finStarVertex 0 := by
  change (evalArrow _ 0).app _ ((semiInertArrowCategory (𝟙 _)).ι.app _ y) = _
  rw [← edgeOfArrowVertex_δ_one', hy]
  exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The identity `N(Fin∗) → N(Fin∗)`, the unit algebra of `Comm^⊗` over itself. -/
def commIdAlgebra : (relativeAlgebras (𝟙 _) (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋0⦌ :=
  ⟨relativeFunctorSpaceIdVertex _, (mem_edgePreservingFunctors_iff _).2 fun e he => by
    rw [relativeFunctorSpace_id_toHom, Category.id_comp]; exact he⟩

/-- `Alg_{/Comm}(Comm)` has the unit algebra `𝟙 : N(Fin∗) → N(Fin∗)` as a vertex (an
explicit term, naming the identity), not `∅`.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem commIdAlgebra_toHom :
    relativeFunctorSpace.toHom (commIdAlgebra.{u}).1 = 𝟙 finPointedNerve.{u} :=
  relativeFunctorSpace_id_toHom _

/-- Test for the direction of HA 3.3.3.1 (fibre along `e₀`, values over `e₁`): a vertex of
`Mod-bar(C)^⊗` over `⟨1⟩` has a value at EVERY semi-inert arrow out of `⟨1⟩` (at the inclusion
`⟨1⟩ → ⟨2⟩`, the pair `(M, A)`); fails under the reversed encoding (fibre along `e₁`), where a
vertex over `⟨1⟩` has values only at the arrows into `⟨1⟩`.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem value_isSome_of_source_one (q : C ⟶ finPointedNerve.{u})
    (p : (moduleOperadBar (𝟙 finPointedNerve.{u}) q : SSet.{u}) _⦋0⦌)
    (hp : p.1.1.1 = finStarVertex 1)
    (y : (semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋0⦌)
    (hy : (semiInertEval (𝟙 finPointedNerve.{u}) 0).app _ y = finStarVertex 1) :
    (p.1.1.2 ⦋0⦌ (𝟙 _) y).isSome :=
  (p.1.2.1 ⦋0⦌ (𝟙 _) y).2 (by rw [op_id, CategoryTheory.Functor.map_id_apply, hp, hy])

/-- On a vertex `(M, A)` of `Mod^O(C)^⊗` (HA 3.3.3.8), `M` at a null arrow `y` is `A(e₁ y)`, the
algebra at the TARGET of `y`; fails if the null-arrow values were read at `A ∘ e₀`.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem moduleOperad_null_value (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (s : (moduleOperad pO q : SSet.{u}) _⦋0⦌) (y : (semiInertArrowCategory pO : SSet.{u}) _⦋0⦌)
    (hy : y ∈ (operadNullArrows pO).obj (op ⦋0⦌)) (c : C _⦋0⦌)
    (hc : s.1.1.1.1.2 ⦋0⦌ (𝟙 _) y = some c) :
    c = (relativeFunctorSpace.toHom s.1.2.1).app _ ((semiInertEval pO 1).app _ y) := by
  rw [modObjectsOperad_null pO q s.1 s.2 y hy c hc,
    relativeFunctorSpace.toHom, homOfVertex]
  refine congrArg (fun t => (uncurry (yonedaEquiv.symm ((algSections.toFun q).app _ s.1.2.1))).app
    _ ((semiInertEval pO 1).app _ y, t)) ?_
  exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- The vertex `(M, A)` of `Mod(C)^⊗` underlying a vertex of `Mod_A(C)`. -/
abbrev pairOf {q : C ⟶ finPointedNerve.{u}} {A : (relativeAlgebras (𝟙 _) q : SSet.{u}) _⦋0⦌}
    (M : (commModuleCategory q A) _⦋0⦌) : (moduleOperad (𝟙 _) q : SSet.{u}) _⦋0⦌ :=
  (pullback.fst _ _ : commModuleOperadOver q A ⟶ (moduleOperad (𝟙 _) q : SSet.{u})).app _
    ((pullback.fst _ _ : commModuleCategory q A ⟶ commModuleOperadOver q A).app _ M)

/-- The `Mod-bar` part `M` of a vertex of `Mod_A(C)`. -/
abbrev barPart {q : C ⟶ finPointedNerve.{u}} {A : (relativeAlgebras (𝟙 _) q : SSet.{u}) _⦋0⦌}
    (M : (commModuleCategory q A) _⦋0⦌) : (moduleOperadBar (𝟙 _) q : SSet.{u}) _⦋0⦌ :=
  (pairOf M).1.1

/-- The algebra part of a vertex of `Mod_A(C)` is `A`. -/
theorem algPart_eq {q : C ⟶ finPointedNerve.{u}} {A : (relativeAlgebras (𝟙 _) q : SSet.{u}) _⦋0⦌}
    (M : (commModuleCategory q A) _⦋0⦌) : (pairOf M).1.2 = A := by
  have h := congrArg (fun φ => φ.app _
    ((pullback.fst _ _ : commModuleCategory q A ⟶ commModuleOperadOver q A).app _ M))
    (pullback.condition (f := (moduleOperad (𝟙 _) q).ι ≫ snd _ _) (g := const A))
  exact h.trans (const_app_zero' _ _)

/-- Exclusion of a non-module: a vertex `M` of `Mod-bar(C)^⊗` whose value at some null arrow `y`
out of `⟨1⟩` is not `A(e₁ y)` is the `Mod-bar` part of no vertex of `Mod_A(C)`; fails if
`Mod_A(C)` forgot `A` (the fibre of `Mod-bar` or of `Mod(C)^⊗` over all algebras).
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem commModuleCategory_excludes (q : C ⟶ finPointedNerve.{u})
    (A : (relativeAlgebras (𝟙 _) q : SSet.{u}) _⦋0⦌)
    (m : (moduleOperadBar (𝟙 finPointedNerve.{u}) q : SSet.{u}) _⦋0⦌)
    (y : (semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋0⦌)
    (hy : y ∈ (operadNullArrows (𝟙 _)).obj (op ⦋0⦌)) (c : C _⦋0⦌)
    (hc : m.1.1.2 ⦋0⦌ (𝟙 _) y = some c)
    (hne : c ≠ (relativeFunctorSpace.toHom A.1).app _ ((semiInertEval (𝟙 _) 1).app _ y))
    (M : (commModuleCategory q A) _⦋0⦌) : barPart M ≠ m := by
  intro hM
  refine hne ?_
  have h := moduleOperad_null_value (𝟙 _) q (pairOf M) y hy c (by rw [← hc, ← hM])
  rwa [algPart_eq M] at h

/-- Test (HA 3.3.3.8 at the unit): for `C^⊗ = Comm^⊗` and its unit algebra,
`Mod_A(C)^⊗ → N(Fin∗)` is an isomorphism; fails if the projection read the algebra part, or if
`Mod_A(C)^⊗` were empty.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem isIso_commModuleOperadOver_id :
    IsIso (pullback.fst _ _ ≫ moduleOperadProj (𝟙 _) (𝟙 finPointedNerve.{u}) :
      commModuleOperadOver (𝟙 finPointedNerve.{u}) commIdAlgebra ⟶ _) :=
  isIso_modObjectsOverProj_id (𝟙 _) commIdAlgebra commIdAlgebra_toHom

/-- Over `Comm^⊗` itself (`q = 𝟙`) and its unit algebra, `Mod_A(C)` has a vertex (the unit
module), not `∅`.
Catalogue: ht-def-mod-c-and-moda-c. -/
theorem commModuleCategory_nonempty_id :
    Nonempty ((commModuleCategory (𝟙 finPointedNerve.{u}) commIdAlgebra) _⦋0⦌) := by
  have := isIso_commModuleOperadOver_id.{u}
  let m := (inv (pullback.fst _ _ ≫ moduleOperadProj (𝟙 _) (𝟙 finPointedNerve.{u}) :
    commModuleOperadOver (𝟙 finPointedNerve.{u}) commIdAlgebra ⟶ _)).app _ (finStarVertex 1)
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm m) (𝟙 _) (yonedaEquiv.injective ?_))⟩
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← NatTrans.comp_app_apply, IsIso.inv_hom_id,
    Category.id_comp, ← yonedaEquiv_symm_zero (finStarVertex 1), Equiv.apply_symm_apply]
  rfl

/-- The arrow map `F : K_{O'} → K_O` of a comparison is unique (it is `Fun(Δ¹, f)`); fails if `F`
were pinned only at one end of each arrow.
Catalogue: ht-con-modo-c-and-the-comparison-functor-to-modo-c. -/
theorem comparison_arrowMap_unique {pO : O ⟶ finPointedNerve.{u}} {q : C ⟶ O}
    {pO' : O' ⟶ finPointedNerve.{u}} {f : O' ⟶ O} (c₁ c₂ : ModuleOperadComparison pO q pO' f) :
    c₁.arrowMap = c₂.arrowMap :=
  (cancel_mono (semiInertArrowCategory pO).ι).1 (c₁.arrowMap_ι.trans c₂.arrowMap_ι.symm)

/-- For `f = id` the arrow map `K_O → K_O` is the identity.
Catalogue: ht-con-modo-c-and-the-comparison-functor-to-modo-c. -/
theorem comparison_arrowMap_id {pO : O ⟶ finPointedNerve.{u}} {q : C ⟶ O}
    (c : ModuleOperadComparison pO q pO (𝟙 O)) : c.arrowMap = 𝟙 _ :=
  (cancel_mono (semiInertArrowCategory pO).ι).1 (by
    rw [c.arrowMap_ι, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])

/-- HA 4.5.1.2 for `f = id`: the comparison is the canonical identification. On every simplex `z`
of `Mod^O(C)^⊗ ×_{O^⊗} O^⊗` the `Mod-bar` part of its image, read in `C` through
`C ×_O O ≅ C`, is the `Mod-bar` part of `z`: same simplex of `O^⊗`, same values; fails if `map`
were unpinned, or pinned at `F(y)` for a different `F`.
Catalogue: ht-con-modo-c-and-the-comparison-functor-to-modo-c. -/
theorem comparison_map_id {pO : O ⟶ finPointedNerve.{u}} {q : C ⟶ O}
    (T : ModuleOperadComparison pO q pO (𝟙 O)) (n z) :
    ((pullback.fst (moduleOperadProj pO q) (𝟙 O)).app n z).1.1.1.1 =
      ((T.map.app n z).1.1.1.1.1, fun k a y =>
        ((T.map.app n z).1.1.1.1.2 k a y).map ((pullback.fst q (𝟙 O)).app _)) := by
  have hb : ((pullback.fst (moduleOperadProj pO q) (𝟙 O)).app n z).1.1.1.1.1 =
      (T.map.app n z).1.1.1.1.1 := by
    have h1 := congrArg (fun φ => φ.app n z) T.map_proj
    have h2 := congrArg (fun φ => φ.app n z)
      (pullback.condition (f := moduleOperadProj pO q) (g := 𝟙 O))
    exact h2.trans h1.symm
  refine Prod.ext hb (funext fun k => funext fun a => funext fun y => ?_)
  have hv : ∀ c, (T.map.app n z).1.1.1.1.2 k a y = some c →
      ((pullback.fst (moduleOperadProj pO q) (𝟙 O)).app n z).1.1.1.1.2 k a y =
        some ((pullback.fst q (𝟙 O)).app _ c) := fun c h => by
    have := T.map_value n z k a y c h
    rwa [comparison_arrowMap_id T] at this
  show _ = Option.map _ ((T.map.app n z).1.1.1.1.2 k a y)
  rcases ht : (T.map.app n z).1.1.1.1.2 k a y with _ | c
  · change _ = none
    rw [← Option.not_isSome_iff_eq_none]
    intro hs
    refine (Option.not_isSome_iff_eq_none.2 ht) (((T.map.app n z).1.1.1.2.1 k a y).2 ?_)
    rw [← hb]
    exact (((pullback.fst (moduleOperadProj pO q) (𝟙 O)).app n z).1.1.1.2.1 k a y).1 hs
  · exact hv c ht

/-- HA 4.5.1.2 on the algebra coordinate: for every vertex `z` of `Mod^O(C)^⊗ ×_{O^⊗} O'^⊗`, the
functor `O' → C ×_O O'` of the algebra of its image, read in `C`, is `f` followed by the functor
`O → C` of the algebra of `z`; fails if the algebra coordinate were unpinned (over `O' = Δ⁰` at
`⟨1⟩`, which has no null arrows, a constant algebra would pass every other field).
Catalogue: ht-con-modo-c-and-the-comparison-functor-to-modo-c. -/
theorem comparison_algebra_toHom : ∀ {C O O' : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (q : C ⟶ O) (pO' : O' ⟶ finPointedNerve.{u}) (f : O' ⟶ O)
    (T : ModuleOperadComparison pO q pO' f) (z : (pullback (moduleOperadProj pO q) f) _⦋0⦌),
    relativeFunctorSpace.toHom (T.map.app _ z).1.2.1 ≫ pullback.fst q f =
      f ≫ relativeFunctorSpace.toHom ((pullback.fst (moduleOperadProj pO q) f).app _ z).1.2.1 := by
  intro C O O' pO q pO' f T z
  have h := T.map_algebra _ z
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, homOfVertex,
    Category.assoc]
  erw [h]
  have e : lift (𝟙 O') (stdSimplex.isTerminalObj₀.from O') ≫ (f ▷ Δ[0]) =
      f ≫ lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O) := by
    rw [lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id]
    congr 1
  exact (reassoc_of% e) _

/-- The value of `Θ(M)` at the colour `col`, as an object of `C^⊗`. -/
abbrev thetaAt {q : C ⟶ finPointedNerve.{u}} (T : ModuleToLeftModule q)
    (M : (fiber (moduleOperadProj (𝟙 _) q) (finStarVertex 1)) _⦋0⦌)
    (col : LM.Color) : C _⦋0⦌ :=
  (pullback.fst q lmProj).app _ ((relativeFunctorSpace.toHom ((leftModuleObjects _).ι.app _
    (T.toFun.app _ M))).app _ (lmVertex (LM.ofColor col)))

/-- The vertex of `Mod(C)^⊗` (the pair `(M, A)`) underlying `M ∈ Mod(C)`. -/
abbrev modulePair {q : C ⟶ finPointedNerve.{u}}
    (M : (fiber (moduleOperadProj (𝟙 _) q) (finStarVertex 1)) _⦋0⦌) :
    (commModuleOperad q : SSet.{u}) _⦋0⦌ :=
  (pullback.fst _ _ : fiber (moduleOperadProj (𝟙 _) q) (finStarVertex 1) ⟶
    (commModuleOperad q : SSet.{u})).app _ M

/-- The value of a module `M ∈ Mod(C)` at a semi-inert arrow `y` out of `⟨1⟩`. -/
abbrev moduleValue {q : C ⟶ finPointedNerve.{u}}
    (M : (fiber (moduleOperadProj (𝟙 _) q) (finStarVertex 1)) _⦋0⦌)
    (y : (semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋0⦌) : Option (C _⦋0⦌) :=
  (modulePair M).1.1.1.1.2 _ (𝟙 _) y

/-- `M ∈ Mod(C)` lies in `Mod_A(C)^⊗`: its algebra is `A`. -/
abbrev IsModuleOver {q : C ⟶ finPointedNerve.{u}} (A : (relativeAlgebras (𝟙 _) q : SSet.{u}) _⦋0⦌)
    (M : (fiber (moduleOperadProj (𝟙 _) q) (finStarVertex 1)) _⦋0⦌) : Prop :=
  (modulePair M).1.2 = A

/-- The underlying object `A⟨1⟩` of `A ∈ CAlg(C)`. -/
abbrev algebraObj {q : C ⟶ finPointedNerve.{u}}
    (A : (relativeAlgebras (𝟙 _) q : SSet.{u}) _⦋0⦌) : C _⦋0⦌ :=
  (relativeFunctorSpace.toHom ((relativeAlgebras (𝟙 _) q).ι.app _ A)).app _ (finStarVertex 1)

/-- For `M ∈ Mod_A(C)`, `Θ(M)` at the algebra colour `a` is the underlying object `A⟨1⟩` of `A`
(derived from the algebra pin at the vertex `⟨1⟩` of `Assoc^⊗`, which `Assoc^⊗ ↪ LM^⊗` sends to
`a` and `Assoc^⊗ → Comm^⊗` to `⟨1⟩`); fails if the algebra pin were dropped or placed at `m`.
Catalogue: ht-con-forgetful-functor-mod-c-lmoda-c. -/
theorem theta_algebra_eq {q : C ⟶ finPointedNerve.{u}} (T : ModuleToLeftModule q)
    (A : (relativeAlgebras (𝟙 _) q : SSet.{u}) _⦋0⦌) (M) (hM : IsModuleOver A M) :
    thetaAt T M .a = algebraObj A := by
  have hv : assToLM.{u}.app _ (assVertex 1) = lmVertex (LM.ofColor .a) :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have hp : assProj.{u}.app _ (assVertex 1) = finStarVertex 1 :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) (assVertex 1)) (T.toFun_assoc A M hM)
  simp only [NatTrans.comp_app, types_comp_apply, hv, hp] at h
  exact h

/-- For `M ∈ Mod_A(C)`, `M` at any null arrow `⟨1⟩ → ⟨1⟩` is `A⟨1⟩`, read off through `Θ` (the
`a`-pin followed by the algebra pin); fails if the colours of the pins were swapped.
Catalogue: ht-con-forgetful-functor-mod-c-lmoda-c. -/
theorem theta_algebra_value {q : C ⟶ finPointedNerve.{u}} (T : ModuleToLeftModule q)
    (A : (relativeAlgebras (𝟙 _) q : SSet.{u}) _⦋0⦌) (M) (hM : IsModuleOver A M) (y c)
    (hy : y ∈ (operadNullArrows (𝟙 _)).obj _)
    (h1 : (semiInertEval (𝟙 _) 1).app _ y = finStarVertex 1) (hc : moduleValue M y = some c) :
    c = algebraObj A :=
  (T.toFun_algebra M y c hy h1 hc).symm.trans (theta_algebra_eq T A M hM)

/-- For `M ∈ Mod_A(C)` whose underlying object `M(id_⟨1⟩)` is not `A⟨1⟩`, `Θ(M)` has different
objects at `m` and `a`; fails if the `m`-pin were read at the algebra colour (colours swapped).
Catalogue: ht-con-forgetful-functor-mod-c-lmoda-c. -/
theorem theta_module_ne_algebra {q : C ⟶ finPointedNerve.{u}} (T : ModuleToLeftModule q)
    (A : (relativeAlgebras (𝟙 _) q : SSet.{u}) _⦋0⦌) (M) (hM : IsModuleOver A M) (y c)
    (hy : edgeOfArrowVertex ((semiInertArrowCategory (𝟙 _)).ι.app _ y) =
      finStarEdge (𝟙 (FinPointed.of 1))) (hc : moduleValue M y = some c)
    (hne : c ≠ algebraObj A) : thetaAt T M .m ≠ thetaAt T M .a := fun h =>
  hne ((T.toFun_module M y c hy hc).symm.trans (h.trans (theta_algebra_eq T A M hM)))

/-- The action edge of `Θ(M)` ends at `Θ(M)` at `m`, i.e. at `M(id_⟨1⟩)`: it is an arrow
`A ⊗ M → M` of `C^⊗` (the target of `M` on the `K_Comm` edge from the inclusion `⟨1⟩ → ⟨2⟩` to
`id_⟨1⟩` is `M` at `id_⟨1⟩`); fails if the action edge were unpinned.
Catalogue: ht-con-forgetful-functor-mod-c-lmoda-c. -/
theorem theta_action_target {q : C ⟶ finPointedNerve.{u}} (T : ModuleToLeftModule q) (M)
    (a : ⦋1⦌ ⟶ ⦋0⦌) (y : (semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋1⦌) (c)
    (h1 : (semiInertEval (𝟙 _) 1).app _ y = lmProj.app _ (lmEdge (LM.act 1)))
    (hs : edgeOfArrowVertex ((semiInertArrowCategory (𝟙 _)).ι.app _
      ((semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}).δ 1 y)) =
      finStarEdge (FinPointed.ofPartial fun _ : Fin 1 => (some 1 : Option (Fin 2))))
    (ht : edgeOfArrowVertex ((semiInertArrowCategory (𝟙 _)).ι.app _
      ((semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}).δ 0 y)) =
      finStarEdge (𝟙 (FinPointed.of 1)))
    (hc : (modulePair M).1.1.1.1.2 ⦋1⦌ a y = some c) :
    C.δ 0 ((pullback.fst q lmProj).app _ ((relativeFunctorSpace.toHom ((leftModuleObjects _).ι.app
      _ (T.toFun.app _ M))).app _ (lmEdge (LM.act 1)))) = thetaAt T M .m := by
  rw [T.toFun_action M a y c h1 hs ht hc]
  have h0 := (modulePair M).1.1.1.2.2.1 ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 0) a y c hc
  rw [show SimplexCategory.δ 0 ≫ a = 𝟙 ⦋0⦌ from Subsingleton.elim _ _] at h0
  exact (T.toFun_module M _ _ ht h0).symm

/-- For `Assoc^⊗` with both algebra colours the identity, the reversal is forced to be
`σ` (fibre orders reversed); fails if `rev` only swapped `a₋ ↔ a₊` without reversing orderings.
Catalogue: ht-con-opposite-bimodule. -/
theorem reversal_rev_eq_assReverse {c : assNerve.{u} _⦋0⦌}
    (R : BimoduleReversal assProj (fun _ => 𝟙 assNerve.{u}) c) : R.rev = assReverse := by
  simpa only [Category.id_comp, Category.comp_id] using R.col_rev 0

/-- `M^rev` is `M ∘ rev` (precomposition, not the identity); fails if `reverse` restricted along
the identity.
Catalogue: ht-con-opposite-bimodule. -/
theorem toHom_reverse {p : M ⟶ finPointedNerve.{u}} {col : Fin 2 → (assNerve.{u} ⟶ M)}
    {c : M _⦋0⦌} (R : BimoduleReversal p col c) (q : C ⟶ finPointedNerve.{u})
    (v : (operadAlgebras p q : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom ((R.reverse q).app _ v).1 =
      R.rev ≫ relativeFunctorSpace.toHom v.1 :=
  EkSanity.toHom_restrict q R.rev R.rev_p R.rev_inert v

/-- On `Assoc^⊗`, `A ↦ A^rev` is the opposite algebra `σ ∘ A` of HA 4.1.1.7 (the library's
`oppositeAlgebra`), not `A`.
Catalogue: ht-con-opposite-bimodule. -/
theorem toHom_reverse_ass {c : assNerve.{u} _⦋0⦌}
    (R : BimoduleReversal assProj (fun _ => 𝟙 assNerve.{u}) c) (q : C ⟶ finPointedNerve.{u})
    (v : (operadAlgebras assProj q : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom ((R.reverse q).app _ v).1 =
      oppositeAlgebra (relativeFunctorSpace.toHom v.1) := by
  rw [toHom_reverse, reversal_rev_eq_assReverse, oppositeAlgebra]

/-- The empty simplicial set `⊥ ⊆ Δ⁰`. -/
abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

/-- A simplicial set with a vertex, into which any two maps agree, is terminal. -/
def isTerminalOfVertex {X : SSet.{u}} (x : X _⦋0⦌)
    (h : ∀ {W : SSet.{u}} (a b : W ⟶ X), a = b) : IsTerminal X :=
  IsTerminal.ofUniqueHom (fun W => stdSimplex.isTerminalObj₀.from W ≫ yonedaEquiv.symm x)
    fun _ _ => h _ _

/-- A pullback of terminal simplicial sets is terminal. -/
def isTerminalPullbackOf {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (hX : IsTerminal X)
    (hY : IsTerminal Y) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun W => pullback.lift (hX.from W) (hY.from W) (hZ.hom_ext _ _))
    fun _ _ => pullback.hom_ext (hX.hom_ext _ _) (hY.hom_ext _ _)

/-- A product of terminal simplicial sets is terminal. -/
def isTerminalTensorOf {X Y : SSet.{u}} (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun W => lift (hX.from W) (hY.from W))
    fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _)

/-- `Fun(K, X)` is terminal for terminal `X`. -/
def isTerminalIhomOf (K : SSet.{u}) {X : SSet.{u}} (hX : IsTerminal X) :
    IsTerminal ((ihom K).obj X) :=
  IsTerminal.ofUniqueHom (fun W => curry (hX.from _)) fun _ _ =>
    uncurry_injective (by rw [uncurry_curry]; exact hX.hom_ext _ _)

open SimplicialCategory in
/-- The simplicial mapping space `sHom K X` is terminal for terminal `X`. -/
def isTerminalSHomOf (K : SSet.{u}) {X : SSet.{u}} (hX : IsTerminal X) :
    IsTerminal (sHom K X) :=
  IsTerminal.ofUniqueHom
    (fun W => ((Functor.functorHomEquiv K X W).trans (Functor.homObjEquiv K X W)).symm
      (hX.from _))
    fun W _ => ((Functor.functorHomEquiv K X W).trans (Functor.homObjEquiv K X W)).injective
      (by rw [Equiv.apply_symm_apply]; exact hX.hom_ext _ _)

/-- Every vertex of a terminal simplicial set is initial. -/
theorem isHomInitial_of_isTerminal' {X : SSet.{u}} (hX : IsTerminal X) (a : X _⦋0⦌) :
    IsHomInitial X a := fun b => by
  have hH : IsTerminal (homSpace X a b) := isTerminalPullbackOf _ _ (isTerminalIhomOf _ hX)
    stdSimplex.isTerminalObj₀ (isTerminalTensorOf hX hX)
  have := isIso_of_isTerminal hH isTerminalTensorUnit (toUnit (homSpace X a b))
  exact MorphismProperty.rlp_of_isIso _ _

/-- Any two maps into `Fun_S(A, S)` (over `𝟙 S`) agree. -/
theorem relativeFunctorSpace_id_hom_ext {A S W : SSet.{u}} (f : A ⟶ S)
    (a b : W ⟶ relativeFunctorSpace f (𝟙 S)) : a = b := by
  have hsnd : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  refine pullback.hom_ext ?_ hsnd
  have ha := a ≫= pullback.condition
  have hb := b ≫= pullback.condition
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at ha hb
  rw [ha, hb, reassoc_of% hsnd]

/-- Any two maps into `Fun(∅, C)` agree. -/
theorem ihom_empty_hom_ext {C W : SSet.{u}} (a b : W ⟶ (ihom emptySSet.{u}).obj C) : a = b :=
  uncurry_injective (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun x => absurd x.1.2 (by simp)))

/-- No algebra colours, `∅ → Assoc^⊗`. -/
abbrev emptyColours : emptySSet.{u} ⟶ assNerve.{u} :=
  (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ const (assVertex 1)

/-- The identity `Assoc^⊗ → Assoc^⊗`, the unique algebra of the trivial monoidal
∞-category `𝟙 : Assoc^⊗ → Assoc^⊗`. -/
def trivialAssAlgebra : (assocAlgebras (𝟙 assNerve.{u}) : SSet.{u}) _⦋0⦌ :=
  ⟨relativeFunctorSpaceIdVertex _, (mem_edgePreservingFunctors_iff _).2 fun e he => by
    rw [relativeFunctorSpace_id_toHom, Category.id_comp]; exact he⟩

/-- The identity `Assoc^⊗ → Assoc^⊗` as a module object of `𝟙 : Assoc^⊗ → Assoc^⊗`. -/
def trivialAssModule : (moduleObjects (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) : SSet.{u}) _⦋0⦌ :=
  ⟨relativeFunctorSpaceIdVertex _, (mem_edgePreservingFunctors_iff _).2 fun e he => by
    rw [relativeFunctorSpace_id_toHom]; exact he⟩

/-- Any two maps into the module objects of `𝟙 : Assoc^⊗ → Assoc^⊗` agree. -/
theorem trivialModuleObjects_hom_ext {W : SSet.{u}}
    (a b : W ⟶ (moduleObjects (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) : SSet.{u})) : a = b :=
  (cancel_mono (moduleObjects (𝟙 assNerve.{u}) (𝟙 assNerve.{u})).ι).1
    (relativeFunctorSpace_id_hom_ext _ _ _)

/-- Modules over any algebra of `𝟙 : Assoc^⊗ → Assoc^⊗`, with no algebra colours, form a
point. -/
def trivialModulesOver_isTerminal (A : (assocAlgebras (𝟙 assNerve.{u}) : SSet.{u}) _⦋0⦌) :
    IsTerminal (modulesOver (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) emptyColours A) :=
  isTerminalOfVertex (yonedaEquiv (pullback.lift (yonedaEquiv.symm trivialAssModule) (𝟙 _)
      (ihom_empty_hom_ext _ _)))
    fun _ _ => pullback.hom_ext (trivialModuleObjects_hom_ext _ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The identity arrow of the trivial algebra. -/
abbrev trivialAlgebraArrow :
    ((ihom Δ[1]).obj (assocAlgebras (𝟙 assNerve.{u}) : SSet.{u})) _⦋0⦌ :=
  (constArrow _).app _ trivialAssAlgebra

/-- The empty ∞-operad `∅ → N(Fin∗)`. -/
abbrev emptyOperad : emptySSet.{u} ⟶ finPointedNerve.{u} :=
  (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ const (finStarVertex 1)

/-- `Alg_∅(N(Fin∗))^⊗` over `Comm^⊗`, for the projection `N(Fin∗) × ∅ → N(Fin∗)`. -/
abbrev emptyAlgOperad : SSet.{u} :=
  (algebraTensorOperad emptyOperad (fst finPointedNerve.{u} emptySSet.{u}) (𝟙 _)
    (𝟙 finPointedNerve.{u}) : SSet.{u})

/-- Its structure map to `N(Fin∗)`. -/
abbrev emptyAlgProj : emptyAlgOperad.{u} ⟶ finPointedNerve.{u} :=
  algebraTensorProj emptyOperad (fst finPointedNerve.{u} emptySSet.{u}) (𝟙 _) (𝟙 _)

/-- With no colours there is no inert edge to preserve. -/
theorem emptyAlgOperad_eq_top :
    algebraTensorOperad emptyOperad (fst finPointedNerve.{u} emptySSet.{u}) (𝟙 _)
      (𝟙 finPointedNerve.{u}) = ⊤ :=
  top_le_iff.1 (le_sSup fun _ _ _ y => absurd y.2.2 (by simp))

/-- The section `N(Fin∗) → Alg_∅(N(Fin∗))^⊗`, `σ ↦ (σ, ∅)`. -/
def emptyAlgSection : finPointedNerve.{u} ⟶ emptyAlgOperad.{u} where
  app _ := ↾fun σ => ⟨⟨(σ, fun _ _ y => absurd y.2.2 (by simp)), fun _ _ y => absurd y.2.2
      (by simp), fun _ _ _ _ y => absurd y.2.2 (by simp), fun _ _ y => absurd y.2.2 (by simp)⟩,
    by rw [emptyAlgOperad_eq_top]; exact Set.mem_univ _⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Subtype.ext
    (Prod.ext rfl (funext fun _ => funext fun _ => funext fun y => absurd y.2.2 (by simp))))

/-- The structure map is injective on simplices. -/
theorem emptyAlgProj_injective {n : SimplexCategoryᵒᵖ} :
    Function.Injective (emptyAlgProj.{u}.app n) := fun p p' h => Subtype.ext (Subtype.ext
  (Prod.ext h (funext fun _ => funext fun _ => funext fun y => absurd y.2.2 (by simp))))

instance : IsIso emptyAlgProj.{u} :=
  ⟨⟨emptyAlgSection, NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    emptyAlgProj_injective (show emptyAlgProj.app _ (emptyAlgSection.app _
      (emptyAlgProj.app _ x)) = emptyAlgProj.app _ x from rfl)), rfl⟩⟩

/-- Every edge is coCartesian for an isomorphism. -/
theorem isCocartesianEdge_of_isIso' {X Y : SSet.{u}} (q : X ⟶ Y) [IsIso q] (e : X _⦋1⦌) :
    IsCocartesianEdge q e :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ ≫ inv q
                        fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc,
                          IsIso.hom_inv_id, Category.comp_id]
                        fac_right := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }⟩⟩

/-- The section commutes with faces. -/
theorem emptyAlgSection_δ {n : ℕ} (i : Fin (n + 2)) (x : finPointedNerve.{u} _⦋n + 1⦌) :
    emptyAlgOperad.{u}.δ i (emptyAlgSection.app _ x) =
      emptyAlgSection.app _ (finPointedNerve.{u}.δ i x) :=
  emptyAlgProj_injective rfl

/-- The fold `⟨2⟩ → ⟨1⟩` is active. -/
theorem isActive_fold_two : FinPointed.IsActive (FinPointed.ofPartial fun _ : Fin 2 =>
    (some 0 : Option (Fin 1))) := fun i hi => by
  cases i with
  | none => rfl
  | some a => exact absurd hi (by simp [FinPointed.ofPartial])

/-- `ρⁱ : ⟨2⟩ → ⟨1⟩` is inert. -/
theorem inert_proj_two (i : Fin 2) : FinPointed.inert (FinPointed.proj 2 i) := by
  intro j
  refine ⟨some i, ?_, ?_⟩
  · change (if i = i then some (0 : Fin 1) else none) = some j
    rw [if_pos rfl, Subsingleton.elim j 0]
  · rintro (_ | k) hk
    · change (none : Option (Fin 1)) = some j at hk
      exact absurd hk (Option.some_ne_none j).symm
    · change (if k = i then some (0 : Fin 1) else none) = some j at hk
      by_cases h : k = i
      · rw [h]
      · rw [if_neg h] at hk
        exact absurd hk (Option.some_ne_none j).symm

/-- Exclusion: a vertex of `Fun_{O^⊗}(– ×_{O^⊗} (O^⊗ × O'^⊗), C^⊗)` whose functor `O'^⊗ → C^⊗`
carries an inert edge of `O'^⊗` to a non-inert edge is not in `Alg_{O'/O''}(C)^⊗`; fails if the
inert-preservation clause were dropped.
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
theorem algebraTensorOperad_excludes (pO' : O' ⟶ finPointedNerve.{u}) (f : O ⊗ O' ⟶ O'')
    (pO'' : O'' ⟶ finPointedNerve.{u}) (q : C ⟶ O'')
    (p : (dependentSections (fst O O') f q) _⦋0⦌) (a : ⦋1⦌ ⟶ ⦋0⦌) (y : (O ⊗ O') _⦋1⦌)
    (c : C _⦋1⦌) (hy : IsInertOver pO' ((snd O O').app _ y)) (hc : p.1.2 ⦋1⦌ a y = some c)
    (hnc : ¬ IsInertOver (q ≫ pO'') c) :
    p ∉ (algebraTensorOperad pO' f pO'' q).obj (op ⦋0⦌) := by
  intro hp
  simp only [algebraTensorOperad, dependentSections.inertPreserving, Subcomplex.largestWith,
    Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hp
  obtain ⟨_, ⟨B, hB, rfl⟩, hpB⟩ := hp
  exact hnc (hB p hpB a y c hy hc)

/-- For the empty ∞-operad `O' = ∅` (no colours), `Alg_∅(N(Fin∗))^⊗ → N(Fin∗)` is an
isomorphism (the only algebra is the empty one, over every object); fails if the structure map
forgot the base or `Alg_∅` were cut down.
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
theorem isIso_algebraTensorProj_empty :
    IsIso (algebraTensorProj emptyOperad (fst finPointedNerve.{u} emptySSet.{u}) (𝟙 _)
      (𝟙 finPointedNerve.{u})) :=
  inferInstanceAs (IsIso emptyAlgProj.{u})

/-- `Fun(Δ¹, ∅)` has no simplices (its vertex below names an edge of `∅`). -/
theorem ihom_empty_elim {n : SimplexCategoryᵒᵖ} (x : ((ihom Δ[1]).obj emptySSet.{u}).obj n) :
    False :=
  absurd (edgeOfArrowVertex (((ihom Δ[1]).obj emptySSet.{u}).map
    (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).2 (by simp)

/-- A pullback over `∅` has no simplices. -/
theorem pullback_empty_elim {X Z : SSet.{u}} {g : X ⟶ Z} {f : emptySSet.{u} ⟶ Z}
    {n : SimplexCategoryᵒᵖ} (z : (pullback g f).obj n) : False :=
  absurd ((pullback.snd g f).app n z).2 (by simp)

/-- Degenerate witness: the comparison along `∅ → Comm^⊗` (the empty ∞-operad `O' = ∅`) for
`C^⊗ = Comm^⊗`: `K_∅` and `Mod^Comm(C)^⊗ ×_{Comm^⊗} ∅` are empty, so both maps are empty.
Catalogue: ht-con-modo-c-and-the-comparison-functor-to-modo-c. -/
def degenerateComparison :
    ModuleOperadComparison (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u}) emptyOperad
      emptyOperad where
  arrowMap :=
    { app _ := ↾fun z => (ihom_empty_elim z.1).elim
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun z => (ihom_empty_elim z.1).elim }
  arrowMap_ι := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    (ihom_empty_elim z.1).elim)
  map :=
    { app _ := ↾fun z => (pullback_empty_elim z).elim
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun z => (pullback_empty_elim z).elim }
  map_proj := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    (pullback_empty_elim z).elim)
  map_value _ z := (pullback_empty_elim z).elim
  map_algebra _ z := (pullback_empty_elim z).elim

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
def vertexOfHom' {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (SSet.yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

theorem toHom_vertexOfHom' {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom' F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom',
    ← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- Precomposing with an isomorphism keeps coCartesian edges. -/
theorem isCocartesianEdge_iso_comp {X Y Z : SSet.{u}} (i : X ⟶ Y) [IsIso i] (p : Y ⟶ Z)
    (x : X _⦋1⦌) (h : IsCocartesianEdge p (i.app _ x)) : IsCocartesianEdge (i ≫ p) x := by
  intro n σ τ hσ sq
  obtain ⟨⟨l⟩⟩ := h n (σ ≫ i) τ (by rw [NatTrans.comp_app_apply, hσ])
    ⟨by rw [Category.assoc, sq.w]⟩
  refine ⟨⟨⟨l.l ≫ inv i, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, l.fac_left, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, IsIso.inv_hom_id_assoc, l.fac_right]

/-- The section `LM^⊗ → N(Fin∗) ×_{N(Fin∗)} LM^⊗`. -/
def commLMSection : lmNerve.{u} ⟶ pullback (𝟙 finPointedNerve.{u}) lmProj.{u} :=
  pullback.lift lmProj.{u} (𝟙 _) (by rw [Category.comp_id, Category.id_comp])

theorem commLMSection_snd : commLMSection.{u} ≫ pullback.snd (𝟙 _) lmProj.{u} = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- `LM^⊗` as a left module over `Comm^⊗`: the vertex of `LMod(Comm^⊗)` named by the
identity section. -/
def commLMVertex : (leftModuleObjects (pullback.snd (𝟙 finPointedNerve.{u}) lmProj.{u}) :
    SSet.{u}) _⦋0⦌ :=
  ⟨vertexOfHom' commLMSection commLMSection_snd, (mem_edgePreservingFunctors_iff _).2
    fun e he => by
      rw [toHom_vertexOfHom']
      have h2 : (pullback.snd (𝟙 _) lmProj.{u}).app _ (commLMSection.{u}.app _ e) = e :=
        congrArg (fun φ => φ.app _ e) commLMSection_snd.{u}
      refine ⟨?_, isCocartesianEdge_iso_comp _ _ _ (by rw [h2]; exact he.2)⟩
      rw [← NatTrans.comp_app_apply, ← Category.assoc, commLMSection_snd.{u}, Category.id_comp]
      exact he.1⟩

/-- A vertex of `Fun_{LM}(LM^⊗, N(Fin∗) ×_{N(Fin∗)} LM^⊗)` composed with the first
projection is `LM^⊗ → N(Fin∗)`. -/
theorem toHom_fst_commLM
    (w : (relativeFunctorSpace (𝟙 lmNerve.{u}) (pullback.snd (𝟙 finPointedNerve.{u}) lmProj.{u}))
      _⦋0⦌) : relativeFunctorSpace.toHom w ≫ pullback.fst (𝟙 _) lmProj.{u} = lmProj.{u} := by
  rw [← Category.comp_id (pullback.fst _ _), pullback.condition, ← Category.assoc,
    relativeFunctorSpace.toHom_comp, Category.id_comp]

/-- Degenerate witness: `Θ` for `C^⊗ = Comm^⊗ = N(Fin∗)` (`q = 𝟙`, the terminal ∞-operad): every
module goes to `LM^⊗` over `Comm^⊗`, whose values at `m` and `a` are `⟨1⟩`, as are all values of
a module over `⟨1⟩`.
Catalogue: ht-con-forgetful-functor-mod-c-lmoda-c. -/
def degenerateModuleToLeft : ModuleToLeftModule (𝟙 finPointedNerve.{u}) where
  toFun := const commLMVertex
  toFun_module M y c hy hc := by
    rw [← NatTrans.comp_app_apply, toHom_fst_commLM]
    have hq := (modulePair M).1.1.1.2.2.2 _ _ _ c hc
    have h0 := edgeOfArrowVertex_δ_zero' ((semiInertArrowCategory (𝟙 _)).ι.app _ y)
    rw [hy] at h0
    refine Eq.trans ?_ (hq.trans h0.symm).symm
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  toFun_algebra M y c _ h1 hc := by
    rw [← NatTrans.comp_app_apply, toHom_fst_commLM]
    have hq := (modulePair M).1.1.1.2.2.2 _ _ _ c hc
    refine Eq.trans ?_ (hq.trans h1).symm
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  toFun_action M a y c h1 _ _ hc := by
    rw [← NatTrans.comp_app_apply, toHom_fst_commLM]
    exact (((modulePair M).1.1.1.2.2.2 _ _ _ c hc).trans h1).symm
  toFun_assoc A M _ := by
    rw [toHom_fst_commLM, relativeFunctorSpace_id_toHom, Category.comp_id]
    rfl

/-- An edge of `X ×_Z Y` with coCartesian components is coCartesian over `Z`. -/
theorem isCocartesianEdge_pullback {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {w : (pullback f g) _⦋1⦌} (h₁ : IsCocartesianEdge f ((pullback.fst f g).app _ w))
    (h₂ : IsCocartesianEdge g ((pullback.snd f g).app _ w)) :
    IsCocartesianEdge (pullback.snd f g ≫ g) w := by
  intro n σ τ hσ sq
  obtain ⟨⟨l₁⟩⟩ := h₁ n (σ ≫ pullback.fst f g) τ (by rw [← hσ]; rfl)
    ⟨by rw [Category.assoc, pullback.condition]; exact sq.w⟩
  obtain ⟨⟨l₂⟩⟩ := h₂ n (σ ≫ pullback.snd f g) τ (by rw [← hσ]; rfl)
    ⟨by rw [Category.assoc]; exact sq.w⟩
  refine ⟨⟨⟨pullback.lift l₁.l l₂.l (l₁.fac_right.trans l₂.fac_right.symm), ?_, ?_⟩⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, l₁.fac_left]
    · rw [Category.assoc, pullback.lift_snd, l₂.fac_left]
  · rw [← Category.assoc, pullback.lift_snd, l₂.fac_right]

theorem range_le_largestWith {X Y : SSet.{u}} {n : ℕ} {R : Y _⦋n⦌ → Prop} (g : X ⟶ Y)
    (h : ∀ x, R (g.app _ x)) : Subcomplex.range g ≤ Subcomplex.largestWith Y n R := by
  refine le_sSup fun s hs => ?_
  obtain ⟨x, rfl⟩ := hs
  exact h x

theorem uncurry_const_base {A S : SSet.{u}} (f : A ⟶ S) :
    uncurry (const (X := Δ[0]) (SSet.yonedaEquiv (curry (fst A Δ[0] ≫ f)))) = fst A Δ[0] ≫ f := by
  rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply, uncurry_curry]

/-- The map `W → Fun_S(A, C)` of a map `A × W → C` over `f`. -/
def relLift {A S W : SSet.{u}} {f : A ⟶ S} {p : C ⟶ S} (G : A ⊗ W ⟶ C)
    (hG : G ≫ p = fst A W ≫ f) : W ⟶ relativeFunctorSpace f p :=
  pullback.lift (curry G) (stdSimplex.isTerminalObj₀.from W) (uncurry_injective (by
    rw [uncurry_natural_right, uncurry_curry, hG, uncurry_natural_left, uncurry_const_base,
      whiskerLeft_fst_assoc]))

theorem relLift_fst {A S W : SSet.{u}} {f : A ⟶ S} {p : C ⟶ S} (G : A ⊗ W ⟶ C)
    (hG : G ≫ p = fst A W ≫ f) : relLift G hG ≫ pullback.fst _ _ = curry G :=
  pullback.lift_fst _ _ _

theorem toHom_relLift {A S W : SSet.{u}} {f : A ⟶ S} {p : C ⟶ S} (G : A ⊗ W ⟶ C)
    (hG : G ≫ p = fst A W ≫ f) (x : W _⦋0⦌) :
    relativeFunctorSpace.toHom ((relLift G hG).app _ x) =
      lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ (A ◁ yonedaEquiv.symm x) ≫ G := by
  simp only [relativeFunctorSpace.toHom, homOfVertex, yonedaEquiv_symm_app, Category.assoc,
    relLift_fst, uncurry_natural_left, uncurry_curry]

theorem mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (hx : R x) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hx
  exact hle _ (Subcomplex.mem_ofSimplex_obj x)

theorem edgeOfArrowVertex_injective {O : SSet.{u}} {v w : ((ihom Δ[1]).obj O) _⦋0⦌}
    (h : edgeOfArrowVertex v = edgeOfArrowVertex w) : v = w := by
  have h' := SSet.yonedaEquiv.injective h
  have hl : fst Δ[1] Δ[0] ≫ lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hu : uncurry (SSet.yonedaEquiv.symm v) = uncurry (SSet.yonedaEquiv.symm w) := by
    rw [← Category.id_comp (uncurry _), ← hl, Category.assoc, h', ← Category.assoc, hl,
      Category.id_comp]
  exact SSet.yonedaEquiv.symm.injective (uncurry_injective hu)

theorem map_map_zero (X : SSet.{u}) {k : SimplexCategory} (v : ⦋0⦌ ⟶ k) (c : k ⟶ ⦋0⦌)
    (z : X _⦋0⦌) : X.map v.op (X.map c.op z) = z := by
  rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (v ≫ c) (𝟙 _), op_id,
    Functor.map_id_apply]

/-- A map to the nerve of a preorder from a monotone function on vertices. -/
def toPreorderNerve {X : SSet.{0}} {P : Type} [Preorder P] (v : X _⦋0⦌ → P)
    (hv : ∀ e : X _⦋1⦌, v (X.δ 1 e) ≤ v (X.δ 0 e)) : X ⟶ nerve P where
  app n := TypeCat.ofHom fun x => Monotone.functor (f := fun i : Fin (n.unop.len + 1) =>
    v (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)) (by
      intro i j hij
      have e1 : X.δ 1 (X.map (SimplexCategory.mkOfLe i j hij).op x) =
          X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x := by
        change X.map (SimplexCategory.δ 1).op (X.map _ x) = _
        rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.eq_const_of_zero
          (SimplexCategory.δ 1 ≫ _)]
        rfl
      have e0 : X.δ 0 (X.map (SimplexCategory.mkOfLe i j hij).op x) =
          X.map (SimplexCategory.const ⦋0⦌ n.unop j).op x := by
        change X.map (SimplexCategory.δ 0).op (X.map _ x) = _
        rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.eq_const_of_zero
          (SimplexCategory.δ 0 ≫ _)]
        rfl
      have := hv (X.map (SimplexCategory.mkOfLe i j hij).op x)
      rwa [e1, e0] at this)
  naturality n n' θ := by
    ext x
    change v (X.map _ (X.map θ x)) = v (X.map _ x)
    rw [← Functor.map_comp_apply]
    refine congrArg (fun g => v (X.map g x)) (Quiver.Hom.unop_inj ?_)
    exact SimplexCategory.const_comp _ _ _

/-- `(i, j) ↦ i · (1 + j)` on `[1] × [1] → [2]`. -/
def collapseFun (a b : Fin 2) : Fin 3 := if a = 0 then 0 else if b = 0 then 1 else 2

theorem collapseFun_mono : ∀ a a' b b' : Fin 2, a ≤ a' → b ≤ b' →
    collapseFun a b ≤ collapseFun a' b' := by decide

/-- The collapse `Δ¹ × Δ¹ → Δ²`, `(i, j) ↦ i · (1 + j)`: pulling a 2-simplex `(f, v)` back along
it gives the square with top edge an identity, left edge `f`, right edge `f ≫ v`, bottom `v`. -/
def squareCollapse : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app n := ↾fun p => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun k => collapseFun ((stdSimplex.objEquiv p.1).toOrderHom k)
        ((stdSimplex.objEquiv p.2).toOrderHom k)
      monotone' := fun _ _ h => collapseFun_mono _ _ _ _
        ((stdSimplex.objEquiv p.1).toOrderHom.monotone h)
        ((stdSimplex.objEquiv p.2).toOrderHom.monotone h) })
  naturality _ _ _ := rfl

/-- The vertex of `Fun(Δ¹, X)` naming an edge `e` of `X`. -/
def arrowVertex {X : SSet.{u}} (e : X _⦋1⦌) : ((ihom Δ[1]).obj X) _⦋0⦌ :=
  yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm e))

theorem edgeOfArrowVertex_arrowVertex {X : SSet.{u}} (e : X _⦋1⦌) :
    edgeOfArrowVertex (arrowVertex e) = e := by
  rw [edgeOfArrowVertex, arrowVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp, Equiv.apply_symm_apply]

/-- The edge of `Fun(Δ¹, X)` of a 2-simplex `z` (the square with identity top edge). -/
def squareEdge {X : SSet.{u}} (z : X _⦋2⦌) : ((ihom Δ[1]).obj X) _⦋1⦌ :=
  yonedaEquiv (curry (squareCollapse ≫ yonedaEquiv.symm z))

theorem lift_squareCollapse_one :
    lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 1) ≫
      squareCollapse.{u} = stdSimplex.δ 2 := by
  apply yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext k; fin_cases k <;> rfl

theorem lift_squareCollapse_zero :
    lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 0) ≫
      squareCollapse.{u} = stdSimplex.δ 1 := by
  apply yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext k; fin_cases k <;> rfl

theorem lift_const_squareCollapse_one :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ squareCollapse.{u} =
      stdSimplex.δ 0 := by
  apply yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext k; fin_cases k <;> rfl

theorem lift_const_squareCollapse_zero :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ squareCollapse.{u} =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 0) := by
  apply yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext k; fin_cases k <;> rfl

theorem edgeOfArrowVertex_δ_squareEdge {X : SSet.{u}} (z : X _⦋2⦌) (j : Fin 2) :
    edgeOfArrowVertex (((ihom Δ[1]).obj X).δ j (squareEdge z)) =
      X.δ (if j = 1 then 2 else 1) z := by
  have h : yonedaEquiv.symm (((ihom Δ[1]).obj X).δ j (squareEdge z)) =
      stdSimplex.δ j ≫ curry (squareCollapse ≫ yonedaEquiv.symm z) := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, squareEdge, Equiv.symm_apply_apply]
  rw [edgeOfArrowVertex, h, uncurry_natural_left, uncurry_curry, ← Category.assoc,
    ← Category.assoc, lift_whiskerLeft]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte]
    rw [lift_squareCollapse_zero, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte]
    rw [lift_squareCollapse_one, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]

theorem evalArrow_squareEdge_one {X : SSet.{u}} (z : X _⦋2⦌) :
    (evalArrow X 1).app _ (squareEdge z) = X.δ 0 z := by
  rw [squareEdge, ← yonedaEquiv_comp, evalArrow, ← Category.assoc, comp_lift, Category.comp_id,
    comp_const, ← Category.id_comp (curry _), ← lift_whiskerLeft, Category.assoc,
    ← uncurry_eq, uncurry_curry, ← Category.assoc, lift_const_squareCollapse_one,
    stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]

theorem evalArrow_squareEdge_zero {X : SSet.{u}} (z : X _⦋2⦌) :
    (evalArrow X 0).app _ (squareEdge z) = X.map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 0).op z := by
  rw [squareEdge, ← yonedaEquiv_comp, evalArrow, ← Category.assoc, comp_lift, Category.comp_id,
    comp_const, ← Category.id_comp (curry _), ← lift_whiskerLeft, Category.assoc,
    ← uncurry_eq, uncurry_curry, ← Category.assoc, lift_const_squareCollapse_zero,
    yonedaEquiv_comp]
  rfl

theorem edgeOfArrowVertex_δ_zero_squareEdge {X : SSet.{u}} (z : X _⦋2⦌) :
    edgeOfArrowVertex (((ihom Δ[1]).obj X).δ 0 (squareEdge z)) = X.δ 1 z :=
  edgeOfArrowVertex_δ_squareEdge z 0

theorem edgeOfArrowVertex_δ_one_squareEdge {X : SSet.{u}} (z : X _⦋2⦌) :
    edgeOfArrowVertex (((ihom Δ[1]).obj X).δ 1 (squareEdge z)) = X.δ 2 z :=
  edgeOfArrowVertex_δ_squareEdge z 1

/-- An edge lies in a full simplicial subset iff both its vertices do. -/
theorem mem_fullSubcomplex_one {X : SSet.{u}} {S : X _⦋0⦌ → Prop} {x : X _⦋1⦌}
    (h0 : S (X.δ 0 x)) (h1 : S (X.δ 1 x)) : x ∈ (fullSubcomplex X S).obj (op ⦋1⦌) := by
  intro f
  generalize hv : f.toOrderHom 0 = v
  fin_cases v
  · rw [show f = SimplexCategory.δ 1 from SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun (i : Fin 1) => by fin_cases i; exact hv))]
    exact h1
  · rw [show f = SimplexCategory.δ 0 from SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun (i : Fin 1) => by fin_cases i; exact hv))]
    exact h0

/-- Every based map out of `⟨1⟩` is idle. -/
theorem idle_of_one {n : ℕ} (f : FinPointed.of 1 ⟶ FinPointed.of n) : FinPointed.idle f := by
  intro j i i' h h'
  cases i with
  | none => rw [f.hom.map_point] at h; exact absurd h (by simp)
  | some a =>
    cases i' with
    | none => rw [f.hom.map_point] at h'; exact absurd h' (by simp)
    | some b => rw [Subsingleton.elim a b]

/-- The degenerate edge at `⟨1⟩` is the identity edge. -/
theorem finStar_map_one (a : ⦋1⦌ ⟶ ⦋0⦌) :
    finPointedNerve.{u}.map a.op (finStarVertex 1) = finStarEdge (𝟙 (FinPointed.of 1)) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- `ρⁱ : ⟨n⟩ → ⟨1⟩` is inert. -/
theorem inert_proj_n (n : ℕ) (i : Fin n) : FinPointed.inert (FinPointed.proj n i) := by
  intro j
  refine ⟨some i, ?_, ?_⟩
  · change (if i = i then some (0 : Fin 1) else none) = some j
    rw [if_pos rfl, Subsingleton.elim j 0]
  · rintro (_ | k) hk
    · change (none : Option (Fin 1)) = some j at hk
      exact absurd hk (Option.some_ne_none j).symm
    · change (if k = i then some (0 : Fin 1) else none) = some j at hk
      by_cases h : k = i
      · rw [h]
      · rw [if_neg h] at hk
        exact absurd hk (Option.some_ne_none j).symm

/-- Pushing an `n`-tuple along a based map, taking the maximum over fibres. -/
def maxPush {X Y : FinPointed} (f : X ⟶ Y) (a : Fin X → ℕ) (j : Fin Y) : ℕ :=
  (Finset.univ.filter fun i => f.hom.toFun (some i) = some j).sup a

theorem maxPush_id_le (X : FinPointed) (a : Fin X → ℕ) (j : Fin X) : maxPush (𝟙 X) a j ≤ a j :=
  Finset.sup_le fun i hi => by
    obtain rfl : i = j := Option.some.inj (Finset.mem_filter.1 hi).2
    exact le_rfl

theorem maxPush_mono {X Y : FinPointed} (f : X ⟶ Y) {a b : Fin X → ℕ} (h : ∀ i, a i ≤ b i)
    (j : Fin Y) : maxPush f a j ≤ maxPush f b j :=
  Finset.sup_mono_fun fun i _ => h i

theorem maxPush_comp_le {X Y Z : FinPointed} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Fin X → ℕ)
    (l : Fin Z) : maxPush (f ≫ g) a l ≤ maxPush g (maxPush f a) l := by
  refine Finset.sup_le fun i hi => ?_
  have hi : g.hom.toFun (f.hom.toFun (some i)) = some l := (Finset.mem_filter.1 hi).2
  cases hf : f.hom.toFun (some i) with
  | none => rw [hf, g.hom.map_point] at hi; exact absurd hi (by simp)
  | some k =>
    rw [hf] at hi
    exact (Finset.le_sup (f := a) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)).trans
      (Finset.le_sup (f := maxPush f a) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))

/-- An object of `(ℕ, ≤, max, 0)^⊗`: `⟨n⟩` and `a : ℕⁿ`. -/
structure MaxObj where
  /-- The underlying `⟨n⟩`. -/
  n : ℕ
  /-- The entries. -/
  val : Fin n → ℕ

/-- `(ℕ, ≤, max, 0)^⊗` as a category over `Fin∗` (HA Construction 2.0.0.1). -/
instance : Category MaxObj where
  Hom X Y := {f : FinPointed.of X.n ⟶ FinPointed.of Y.n // ∀ j, maxPush f X.val j ≤ Y.val j}
  id X := ⟨𝟙 _, maxPush_id_le _ X.val⟩
  comp f g := ⟨f.1 ≫ g.1, fun l => (maxPush_comp_le f.1 g.1 _ l).trans
    ((maxPush_mono g.1 f.2 l).trans (g.2 l))⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The projection `(ℕ, ≤, max, 0)^⊗ ⥤ Fin∗`. -/
def MaxObj.proj : MaxObj ⥤ FinPointed where
  obj X := FinPointed.of X.n
  map f := f.1

/-- `N((ℕ, ≤, max, 0)^⊗)`. -/
abbrev maxTotal : SSet.{0} := uliftFunctor.{0}.obj (nerve MaxObj)

/-- `(ℕ, ≤, max, 0)^⊗ ⟶ N(Fin∗)`. -/
def maxProj : maxTotal ⟶ finPointedNerve.{0} := uliftFunctor.map (nerveMap MaxObj.proj)

/-- The commutative algebra `n` of `(ℕ, ≤, max, 0)`: its multiplication over the fold
`⟨2⟩ → ⟨1⟩` is `max n n ≤ n`. -/
def maxMul (n : ℕ) : (⟨2, fun _ => n⟩ : MaxObj) ⟶ ⟨1, fun _ => n⟩ :=
  ⟨FinPointed.fold 2, fun _ => Finset.sup_le fun _ _ => le_rfl⟩

/-- The action `max n M ≤ M` of the algebra `n` on a module `M ≥ n`. -/
def maxAct {n M : ℕ} (h : n ≤ M) : (⟨2, ![n, M]⟩ : MaxObj) ⟶ ⟨1, fun _ => M⟩ :=
  ⟨FinPointed.fold 2, fun _ => Finset.sup_le fun i _ => by fin_cases i <;> simp [h]⟩

theorem maxPush_comp_ge {X Y Z : FinPointed} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Fin X → ℕ)
    (l : Fin Z) : maxPush g (maxPush f a) l ≤ maxPush (f ≫ g) a l := by
  refine Finset.sup_le fun k hk => Finset.sup_le fun i hi => ?_
  have hk : g.hom.toFun (some k) = some l := (Finset.mem_filter.1 hk).2
  have hi : f.hom.toFun (some i) = some k := (Finset.mem_filter.1 hi).2
  refine Finset.le_sup (f := a) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
  change g.hom.toFun (f.hom.toFun (some i)) = some l
  rw [hi, hk]

/-- Simplices of `N((ℕ, ≤, max, 0)^⊗)` are determined by their image in `N(Fin∗)` and their
vertices (the fibres are posets). -/
theorem maxSimplex_eq {k : ℕ} (L L' : ComposableArrows MaxObj k)
    (hπ : L ⋙ MaxObj.proj = L' ⋙ MaxObj.proj) (hobj : ∀ i, L.obj i = L'.obj i) : L = L' := by
  refine CategoryTheory.Functor.ext hobj fun i j φ => Subtype.ext ?_
  have := Functor.congr_hom hπ φ
  simp only [Functor.comp_map] at this
  change MaxObj.proj.map (L.map φ) = MaxObj.proj.map (eqToHom _ ≫ L'.map φ ≫ eqToHom _)
  rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

/-- Transport of a property of an edge of `(ℕ, ≤, max, 0)^⊗` to named ends and base map. -/
theorem edge_transport (E : ComposableArrows MaxObj 1) {X Y : MaxObj}
    (f : FinPointed.of X.n ⟶ FinPointed.of Y.n) (h0 : E.obj 0 = X) (h1 : E.obj 1 = Y)
    (hf : (E.map' 0 1).1 = eqToHom (congrArg (fun Z : MaxObj => FinPointed.of Z.n) h0) ≫ f ≫
      eqToHom (congrArg (fun Z : MaxObj => FinPointed.of Z.n) h1).symm)
    (Φ : ∀ X Y : MaxObj, (FinPointed.of X.n ⟶ FinPointed.of Y.n) → Prop)
    (hΦ : Φ (E.obj 0) (E.obj 1) (E.map' 0 1).1) : Φ X Y f := by
  subst h0 h1
  have hf' : (E.map' 0 1).1 = f := by simpa using hf
  rw [← hf']
  exact hΦ

/-- A vertex `i` of `Λ[n+2, 0]`. -/
def hornVertex (n : ℕ) (i : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by
    rw [mem_horn_iff_notMem_range]
    by_cases h : i.1 = 1
    · refine ⟨⟨2, by omega⟩, by simp [Fin.ext_iff], ?_⟩
      rintro ⟨a, ha⟩
      change i = _ at ha
      rw [Fin.ext_iff] at ha
      simp at ha
      omega
    · refine ⟨⟨1, by omega⟩, by simp, ?_⟩
      rintro ⟨a, ha⟩
      change i = _ at ha
      exact h (by rw [ha])⟩

theorem horn_obj {n d : ℕ} (σ : (Λ[n + 2, 0] : SSet.{0}) ⟶ maxTotal)
    (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k : Fin (d + 1)) :
    (σ.app _ t).down.obj k = (σ.app _ (hornVertex n (t.1 k))).down.obj 0 := by
  have hv : (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op t =
      hornVertex n (t.1 k) :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; rfl)
  have h1 := congrArg (fun x => x.down.obj 0)
    (σ.naturality_apply (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op t)
  simp only [hv] at h1
  exact h1.symm

open Finset in
/-- An edge `e` of `(ℕ, ≤, max, 0)^⊗` whose target is exactly the pushforward of its source
(`bⱼ = max_{α(i) = j} aᵢ`) is coCartesian over `N(Fin∗)`. -/
theorem isCocartesianEdge_maxProj (e : maxTotal _⦋1⦌)
    (he : ∀ l, (e.down.obj 1).val l ≤ maxPush (e.down.map' 0 1).1 (e.down.obj 0).val l) :
    IsCocartesianEdge maxProj e := by
  intro n σ τ hσ sq
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  let g' : ComposableArrows FinPointed (n + 2) := g.down
  let x : Fin (n + 3) → MaxObj := fun i => (σ.app _ (hornVertex n i)).down.obj 0
  have hx : ∀ i, FinPointed.of (x i).n = g'.obj i := fun i =>
    congrArg (fun φ => (φ.app _ (hornVertex n i)).down.obj 0) sq.w
  let G : ∀ i j : Fin (n + 3), i ≤ j → (FinPointed.of (x i).n ⟶ FinPointed.of (x j).n) :=
    fun i j h => eqToHom (hx i) ≫ g'.map (homOfLE h) ≫ eqToHom (hx j).symm
  have hG : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k), G i j hij ≫ G j k hjk = G i k (hij.trans hjk) :=
    fun i j k hij hjk => by
      simp only [G, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← g'.map_comp_assoc]
      rfl
  have hedge : ∀ i j (hij : i ≤ j) (H : #{(0 : Fin (n + 3)), i, j} ≤ n + 2)
      (Φ : ∀ X Y : MaxObj, (FinPointed.of X.n ⟶ FinPointed.of Y.n) → Prop),
      Φ ((σ.app _ (horn.edge (n + 2) 0 i j hij H)).down.obj 0)
        ((σ.app _ (horn.edge (n + 2) 0 i j hij H)).down.obj 1)
        ((σ.app _ (horn.edge (n + 2) 0 i j hij H)).down.map' 0 1).1 →
      Φ (x i) (x j) (G i j hij) := by
    intro i j hij H Φ hΦ
    let t := horn.edge (n + 2) 0 i j hij H
    let E := (σ.app _ t).down
    have hPQ := congrArg (fun φ => (φ.app _ t).down) sq.w
    have hc := Functor.congr_hom hPQ (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
    refine edge_transport E (G i j hij) (horn_obj σ t 0) (horn_obj σ t 1) ?_ Φ hΦ
    refine hc.trans ?_
    simp only [G, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl
  have h0j : ∀ j : Fin (n + 3), #{(0 : Fin (n + 3)), 0, j} ≤ n + 2 := fun j => by
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    exact Finset.card_le_two.trans (by omega)
  have ineq : ∀ i j (hij : i ≤ j) l, maxPush (G i j hij) (x i).val l ≤ (x j).val l := by
    intro i j hij
    by_cases hH : #{(0 : Fin (n + 3)), i, j} ≤ n + 2
    · exact hedge i j hij hH (fun X Y f => ∀ l, maxPush f X.val l ≤ Y.val l)
        ((σ.app _ (horn.edge (n + 2) 0 i j hij hH)).down.map' 0 1).2
    · have hi0 : i ≠ 0 := by
        rintro rfl; exact hH (h0j j)
      have hij' : i ≠ j := by
        rintro rfl
        apply hH
        rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self i)]
        exact Finset.card_le_two.trans (by omega)
      have h3 := Finset.card_le_three (a := (0 : Fin (n + 3))) (b := i) (c := j)
      obtain rfl : n = 0 := by omega
      obtain rfl : i = 1 := by
        have h1 := Fin.val_ne_of_ne hi0
        have h2 := Fin.val_ne_of_ne hij'
        have h4 := Fin.le_iff_val_le_val.1 hij
        have h5 := j.2
        apply Fin.ext
        simp only [Fin.val_zero] at h1
        change i.val = 1
        omega
      have tight := hedge 0 1 (Fin.zero_le 1) (h0j 1)
        (fun X Y f => ∀ l, Y.val l ≤ maxPush f X.val l) (by rw [hσ]; exact he)
      have e0j := hedge 0 j (Fin.zero_le j) (h0j j)
        (fun X Y f => ∀ l, maxPush f X.val l ≤ Y.val l)
        ((σ.app _ (horn.edge (0 + 2) 0 0 j (Fin.zero_le j) (h0j j))).down.map' 0 1).2
      intro l
      calc maxPush (G 1 j hij) (x 1).val l
          ≤ maxPush (G 1 j hij) (maxPush (G 0 1 (Fin.zero_le 1)) (x 0).val) l :=
            maxPush_mono _ tight l
        _ ≤ maxPush (G 0 1 (Fin.zero_le 1) ≫ G 1 j hij) (x 0).val l := maxPush_comp_ge _ _ _ _
        _ = maxPush (G 0 j (Fin.zero_le j)) (x 0).val l := by rw [hG]
        _ ≤ (x j).val l := e0j l
  let L : ComposableArrows MaxObj (n + 2) :=
    { obj := x
      map := fun {i j} φ => ⟨G i j (leOfHom φ), ineq i j (leOfHom φ)⟩
      map_id := fun i => Subtype.ext (by
        change eqToHom _ ≫ g'.map (𝟙 i) ≫ eqToHom _ = 𝟙 _
        simp)
      map_comp := fun φ ψ => Subtype.ext (hG _ _ _ _ _).symm }
  have hL : L ⋙ MaxObj.proj = g' := CategoryTheory.Functor.ext hx (fun i j φ => rfl)
  let s : maxTotal _⦋n + 2⦌ := ULift.up L
  have hs : SSet.yonedaEquiv.symm s ≫ maxProj = SSet.yonedaEquiv.symm g := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ULift.ext _ _ hL
  refine ⟨⟨⟨SSet.yonedaEquiv.symm s, ?_, hs⟩⟩⟩
  ext m t
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨d⟩ := m
  apply ULift.ext
  apply maxSimplex_eq
  · have hp : Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s ≫ maxProj = σ ≫ maxProj := by
      rw [hs, sq.w]
    exact congrArg (fun φ => (φ.app _ t).down) hp
  · intro k
    exact (horn_obj σ t k).symm

/-- The constant section `⟨k⟩ ↦ (c, …, c)` of `(ℕ, ≤, max, 0)^⊗ ⥤ Fin∗`. -/
def maxConst (c : ℕ) : FinPointed ⥤ MaxObj where
  obj X := ⟨X, fun _ => c⟩
  map f := ⟨f, fun _ => Finset.sup_le fun _ _ => le_rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `N(Fin∗) ⟶ (ℕ, ≤, max, 0)^⊗`, `⟨k⟩ ↦ (c, …, c)`. -/
def maxConstSection (c : ℕ) : finPointedNerve.{0} ⟶ maxTotal :=
  uliftFunctor.map (nerveMap (maxConst c))

theorem maxConstSection_proj (c : ℕ) : maxConstSection c ≫ maxProj = 𝟙 _ := rfl

theorem maxConst_tight (c : ℕ) {X Y : FinPointed} (f : X ⟶ Y) (hf : FinPointed.inert f)
    (l : Fin Y) : c ≤ maxPush f (fun _ => c) l := by
  obtain ⟨i, hi, -⟩ := hf l
  cases i with
  | none => rw [f.hom.map_point] at hi; exact absurd hi (by simp)
  | some i => exact Finset.le_sup (f := fun _ => c) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)

/-- The commutative algebra `c` of `(ℕ, ≤, max, 0)` (`0 ≤ c`, `max c c ≤ c`), a vertex of
`CAlg(C) = Alg_{/Comm}(C)`: the constant section, inert edges to coCartesian edges. -/
def maxAlgebra (c : ℕ) : (relativeAlgebras (𝟙 _) maxProj : SSet.{0}) _⦋0⦌ :=
  ⟨vertexOfHom' (maxConstSection c) (maxConstSection_proj c), mem_largestWith_zero fun e he => by
    show IsInertOver (maxProj ≫ 𝟙 _) ((relativeFunctorSpace.toHom
      (vertexOfHom' (maxConstSection c) (maxConstSection_proj c))).app _ e)
    rw [toHom_vertexOfHom', Category.comp_id]
    exact ⟨he.1, isCocartesianEdge_maxProj _ fun l => maxConst_tight c _ he.1 l⟩⟩

/-- The algebra `maxAlgebra c` has underlying object `c` (so `maxAlgebra 1` is not the
unit algebra `0`). -/
theorem maxAlgebra_value (c : ℕ) :
    (relativeFunctorSpace.toHom ((relativeAlgebras (𝟙 _) maxProj).ι.app _ (maxAlgebra c))).app _
      (finStarVertex 1) = ULift.up (ComposableArrows.mk₀ ⟨1, fun _ => c⟩) := by
  change (relativeFunctorSpace.toHom (vertexOfHom' (maxConstSection c)
    (maxConstSection_proj c))).app _ _ = _
  rw [toHom_vertexOfHom']
  exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The edge of `N((ℕ, ≤, max, 0)^⊗)` of a morphism. -/
abbrev maxEdge {X Y : MaxObj} (f : X ⟶ Y) : maxTotal _⦋1⦌ := ULift.up (ComposableArrows.mk₁ f)

theorem maxProj_edge {X Y : MaxObj} (f : X ⟶ Y) :
    maxProj.app _ (maxEdge f) = ULift.up (ComposableArrows.mk₁ f.1) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- The tight edge `X → f_! X` over `f`. -/
def maxPushHom (X : MaxObj) {m : ℕ} (f : FinPointed.of X.n ⟶ FinPointed.of m) :
    X ⟶ (⟨m, maxPush f X.val⟩ : MaxObj) := ⟨f, fun _ => le_rfl⟩

theorem maxPush_id_ge (X : FinPointed) (a : Fin X → ℕ) (j : Fin X) : a j ≤ maxPush (𝟙 X) a j :=
  Finset.le_sup (f := a) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)

theorem horn_edge_eq' : horn.edge.{0} 2 0 0 1 (Fin.zero_le _) (by decide) =
    (horn₂₀.ι₀₁).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) :=
  Subtype.ext (by decide)

/-- A coCartesian edge of `N((ℕ, ≤, max, 0)^⊗) → N(Fin∗)` is tight: its target is at most the
pushforward of its source. -/
theorem tight_of_isCocartesianEdge {X Y : MaxObj} (h : X ⟶ Y)
    (hc : IsCocartesianEdge maxProj (maxEdge h)) (l : Fin Y.n) :
    Y.val l ≤ maxPush h.1 X.val l := by
  let g := maxPushHom X h.1
  have w : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm (maxEdge h) =
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm (maxEdge g) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  let σ : (Λ[2, 0] : SSet.{0}) ⟶ maxTotal := horn₂₀.isPushout.desc _ _ w
  let z : finPointedNerve.{0} _⦋2⦌ :=
    ULift.up (ComposableArrows.mk₂ h.1 (𝟙 (FinPointed.of Y.n)))
  let τ : Δ[2] ⟶ finPointedNerve.{0} := SSet.yonedaEquiv.symm z
  have hτ : ∀ i, stdSimplex.δ i ≫ τ = SSet.yonedaEquiv.symm (finPointedNerve.{0}.δ i z) := fun i =>
    stdSimplex.δ_comp_yonedaEquiv_symm _ _
  have sq : CommSq σ Λ[2, 0].ι maxProj τ := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, hτ,
        ← yonedaEquiv_symm_app, maxProj_edge]
      exact congrArg (fun t : ComposableArrows FinPointed 1 =>
        (SSet.yonedaEquiv.symm (show finPointedNerve.{0} _⦋1⦌ from ULift.up t) :
          Δ[1] ⟶ finPointedNerve.{0})) (nerve.δ₂_mk₂_eq _ _).symm
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, hτ,
        ← yonedaEquiv_symm_app, maxProj_edge]
      refine congrArg (fun t : ComposableArrows FinPointed 1 =>
        (SSet.yonedaEquiv.symm (show finPointedNerve.{0} _⦋1⦌ from ULift.up t) :
          Δ[1] ⟶ finPointedNerve.{0}))
        ((nerve.δ₁_mk₂_eq _ _).trans ?_).symm
      rw [Category.comp_id]
      rfl⟩
  have hσ : σ.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) = maxEdge h := by
    rw [horn_edge_eq', ← NatTrans.comp_app_apply horn₂₀.ι₀₁ σ, horn₂₀.isPushout.inl_desc,
      SSet.yonedaEquiv_symm_app_id]
  obtain ⟨⟨l'⟩⟩ := hc 0 σ τ hσ sq
  let s : maxTotal _⦋2⦌ := SSet.yonedaEquiv l'.l
  have hl : l'.l = SSet.yonedaEquiv.symm s := (Equiv.symm_apply_apply _ _).symm
  have h01 : stdSimplex.δ 2 ≫ l'.l = SSet.yonedaEquiv.symm (maxEdge h) := by
    rw [← horn.ι_ι 0 2 (by decide), Category.assoc, l'.fac_left]
    exact horn₂₀.isPushout.inl_desc _ _ w
  have h02 : stdSimplex.δ 1 ≫ l'.l = SSet.yonedaEquiv.symm (maxEdge g) := by
    rw [← horn.ι_ι 0 1 (by decide), Category.assoc, l'.fac_left]
    exact horn₂₀.isPushout.inr_desc _ _ w
  rw [hl, stdSimplex.δ_comp_yonedaEquiv_symm] at h01 h02
  have e1 := SSet.yonedaEquiv.symm.injective h01
  have e2 := SSet.yonedaEquiv.symm.injective h02
  have hp : maxProj.app _ s = z := by
    have := l'.fac_right
    rw [hl, ← yonedaEquiv_symm_app] at this
    exact SSet.yonedaEquiv.symm.injective this
  have hp0 : maxProj.app _ (maxTotal.δ 0 s) = finPointedNerve.{0}.δ 0 z := by
    rw [← hp]; exact (maxProj.naturality_apply _ s)
  let E := (maxTotal.δ 0 s).down
  have h0 : E.obj 0 = Y := congrArg (fun t : maxTotal _⦋1⦌ => t.down.obj 1) e1
  have h1 : E.obj 1 = (⟨Y.n, maxPush h.1 X.val⟩ : MaxObj) :=
    congrArg (fun t : maxTotal _⦋1⦌ => t.down.obj 1) e2
  have hE : E ⋙ MaxObj.proj = ComposableArrows.mk₁ (𝟙 (FinPointed.of Y.n)) :=
    (congrArg ULift.down hp0).trans (nerve.δ₀_mk₂_eq _ _)
  have hc' := Functor.congr_hom hE (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
  have key := edge_transport E (X := Y) (Y := ⟨Y.n, maxPush h.1 X.val⟩) (𝟙 _) h0 h1
    (hc'.trans (by congr 2))
    (fun X Y f => ∀ l, maxPush f X.val l ≤ Y.val l) (E.map' 0 1).2 l
  exact (maxPush_id_ge _ _ l).trans key

/-- The value of an object of `(ℕ, ≤, max, 0)^⊗`: the maximum of its entries. -/
def objVal (X : MaxObj) : ℕ := Finset.univ.sup X.val

theorem eq_of_n_one (X : MaxObj) (h : X.n = 1) : X = ⟨1, fun _ => objVal X⟩ := by
  obtain ⟨n, v⟩ := X
  subst h
  congr 1
  funext i
  fin_cases i
  simp [objVal]

/-- The poset of pairs `α ≤ μ` (an algebra and a module over it). -/
abbrev MaxPair := {p : ℕ × ℕ // p.1 ≤ p.2}

/-- The value of a colour of `LM`: `α` at `a`, `μ` at `m`. -/
def pairVal (p : ℕ × ℕ) (c : LM.Color) : ℕ := if c = .m then p.2 else p.1

theorem col_m_of_fibre {x y : LM} (f : x ⟶ y) {i : Fin x.n} {j : Fin y.n}
    (hij : (LM.Hom.toAss f).toFinPointed.hom.toFun (some i) = some j) (hi : x.col i = .m) :
    y.col j = .m := by
  obtain ⟨k, hk⟩ := LM.Hom.coloring f j
  have hmem : i ∈ (LM.Hom.toAss f).fibre j := by simpa [Ass.Hom.mem_fibre] using hij
  by_contra hne
  have h := List.mem_map_of_mem (f := x.col) hmem
  rw [hk, if_neg hne, List.append_nil, hi] at h
  exact absurd (List.eq_of_mem_replicate h) (by decide)

theorem col_m_of_inert {x y : LM} (f : x ⟶ y) {j : Fin y.n} (hj : y.col j = .m) :
    ∃ i, (LM.Hom.toAss f).toFinPointed.hom.toFun (some i) = some j ∧ x.col i = .m := by
  obtain ⟨k, hk⟩ := LM.Hom.coloring f j
  have h : LM.Color.m ∈ ((LM.Hom.toAss f).fibre j).map x.col := by
    rw [hk, if_pos hj]; simp
  obtain ⟨i, hi, hc⟩ := List.mem_map.1 h
  exact ⟨i, by simpa [Ass.Hom.mem_fibre] using hi, hc⟩

theorem pairVal_le {x y : LM} (f : x ⟶ y) {p p' : MaxPair} (hp : p ≤ p') (j : Fin y.n) :
    maxPush (LM.Hom.toAss f).toFinPointed (fun i => pairVal p.1 (x.col i)) j ≤
      pairVal p'.1 (y.col j) := by
  refine Finset.sup_le fun i hi => ?_
  have hij := (Finset.mem_filter.1 hi).2
  by_cases hc : x.col i = .m
  · rw [pairVal, if_pos hc, pairVal, if_pos (col_m_of_fibre f hij hc)]
    exact hp.2
  · rw [pairVal, if_neg hc, pairVal]
    split_ifs
    · exact p.2.trans hp.2
    · exact hp.1

/-- `LM^⊗ × {α ≤ μ} ⥤ (ℕ, ≤, max, 0)^⊗`: the left module `α ↻ μ`. -/
def lmPairFunctor : LM × MaxPair ⥤ MaxObj where
  obj x := ⟨x.1.n, fun i => pairVal x.2.1 (x.1.col i)⟩
  map {x y} φ := ⟨(LM.Hom.toAss φ.1).toFinPointed, pairVal_le φ.1 (leOfHom φ.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `N(LM^⊗) × N({α ≤ μ}) ⟶ N((ℕ, ≤, max, 0)^⊗)`. -/
def lmPairMap : lmNerve.{0} ⊗ nerve MaxPair ⟶ maxTotal where
  app _ := TypeCat.ofHom fun x => ULift.up (x.1.down.prod' x.2 ⋙ lmPairFunctor)
  naturality _ _ _ := rfl

theorem lmPairMap_proj : lmPairMap ≫ maxProj = fst _ _ ≫ lmProj.{0} := rfl

/-- `N(LM^⊗) × N({α ≤ μ}) ⟶ C^⊗ ×_{N(Fin∗)} LM^⊗`. -/
def lmPairLift : lmNerve.{0} ⊗ nerve MaxPair ⟶ pullback maxProj lmProj.{0} :=
  pullback.lift lmPairMap (fst _ _) lmPairMap_proj

theorem lmPairLift_snd : lmPairLift ≫ pullback.snd _ _ = fst _ _ ≫ 𝟙 _ := by
  rw [lmPairLift, pullback.lift_snd, Category.comp_id]

/-- `N({α ≤ μ}) ⟶ Fun_{LM}(LM^⊗, C^⊗ ×_{N(Fin∗)} LM^⊗)`. -/
def pairToFun : nerve MaxPair ⟶ relativeFunctorSpace (𝟙 lmNerve.{0})
    (pullback.snd maxProj lmProj.{0}) :=
  relLift lmPairLift lmPairLift_snd

theorem pairToFun_inert (x : (nerve MaxPair) _⦋0⦌) (e : lmNerve.{0} _⦋1⦌)
    (he : IsInertOver lmProj e) : IsInertOver (pullback.snd maxProj lmProj ≫ lmProj)
      ((relativeFunctorSpace.toHom (pairToFun.app _ x)).app _ e) := by
  rw [pairToFun, toHom_relLift]
  set w := (SSet.yonedaEquiv.symm x).app _ ((stdSimplex.isTerminalObj₀.from lmNerve.{0}).app _ e)
  have hw : ∀ k, w.obj k = x.obj 0 := fun k => congrArg x.obj (@Subsingleton.elim (Fin 1) _ _ _)
  have h2 : (pullback.snd maxProj lmProj.{0}).app _ (lmPairLift.app _ (e, w)) = e :=
    congrArg (fun φ => φ.app _ (e, w)) lmPairLift_snd
  change IsInertOver _ (lmPairLift.app _ (e, w))
  refine ⟨?_, isCocartesianEdge_pullback ?_ (by rw [h2]; exact he.2)⟩
  · change FinPointed.inert (lmProj.app _ ((pullback.snd maxProj lmProj).app _
      (lmPairLift.app _ (e, w)))).down.hom
    rw [h2]; exact he.1
  · have h1 : (pullback.fst maxProj lmProj.{0}).app _ (lmPairLift.app _ (e, w)) =
        lmPairMap.app _ (e, w) := congrArg (fun φ => φ.app _ (e, w))
          (show lmPairLift ≫ pullback.fst _ _ = lmPairMap from pullback.lift_fst _ _ _)
    rw [h1]
    refine isCocartesianEdge_maxProj _ fun l => ?_
    change pairVal (w.obj 1).1 ((e.down.obj 1).col l) ≤
      maxPush (LM.Hom.toAss (e.down.map' 0 1)).toFinPointed
        (fun i => pairVal (w.obj 0).1 ((e.down.obj 0).col i)) l
    rw [hw, hw]
    obtain ⟨i, hi, -⟩ := he.1 l
    cases i with
    | none =>
      exact absurd (((lmProj.app _ e).down.hom).hom.map_point.symm.trans hi) (by simp)
    | some i =>
      refine le_trans ?_ (Finset.le_sup (f := fun i => pairVal (x.obj 0).1 ((e.down.obj 0).col i))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
      by_cases hm : (e.down.obj 1).col l = .m
      · obtain ⟨i', hi', hc⟩ := col_m_of_inert (e.down.map' 0 1) hm
        obtain rfl : i' = i := Option.some.inj ((he.1 l).unique hi' hi)
        unfold pairVal
        split_ifs
        all_goals first
          | exact le_rfl
          | exact absurd hc ‹_›
          | exact absurd hm ‹_›
      · unfold pairVal
        split_ifs
        all_goals first
          | exact absurd ‹_› hm
          | exact (x.obj 0).2
          | exact le_rfl

/-- `N({α ≤ μ}) ⟶ LMod(C)`, `(α, μ) ↦ (α ↻ μ)`. -/
def pairToLeft : nerve MaxPair ⟶
    (leftModuleObjects (pullback.snd maxProj lmProj.{0}) : SSet.{0}) :=
  Subcomplex.lift pairToFun (range_le_largestWith _ fun x => pairToFun_inert x)

/-- Over `𝟙 N(Fin∗)`, an idle edge is semi-inert (every edge is coCartesian over an iso). -/
theorem isSemiInertArrow_id_of_idle {e : finPointedNerve.{u} _⦋1⦌}
    (h : FinPointed.idle e.down.hom) : IsSemiInertArrow (𝟙 finPointedNerve.{u}) e :=
  ⟨h, fun _ _ _ h => ⟨h, isCocartesianEdge_of_isIso' _ _⟩⟩

/-- A commuting square of `Fin∗` with identity top edge (a 2-simplex `(f, v)`, `f` out of `⟨1⟩`)
gives a 1-simplex of `K_Comm`. -/
def kCommSquare {n m : ℕ} (f : FinPointed.of 1 ⟶ FinPointed.of n)
    (v : FinPointed.of n ⟶ FinPointed.of m) :
    (semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋1⦌ :=
  ⟨squareEdge (ULift.up (ComposableArrows.mk₂ f v) : finPointedNerve.{u} _⦋2⦌),
    mem_fullSubcomplex_one
      (by convert isSemiInertArrow_id_of_idle (e := finStarEdge (f ≫ v))
            (idle_of_one (f ≫ v)) using 1
          exact (edgeOfArrowVertex_δ_zero_squareEdge _).trans
            (congrArg ULift.up (nerve.δ₁_mk₂_eq _ _)))
      (by convert isSemiInertArrow_id_of_idle (e := finStarEdge f) (idle_of_one f) using 1
          exact (edgeOfArrowVertex_δ_one_squareEdge _).trans
            (congrArg ULift.up (nerve.δ₂_mk₂_eq _ _)))⟩

/-- Step 2: the faces and evaluations of the `K_Comm` edge of a commuting square: its source
vertex names `f`, its target vertex `f ≫ v`, `e₀` is the identity of `⟨1⟩` (degenerate) and
`e₁` is `v`; fails if `K_Comm` edges were read off the diagonal or `e₀`, `e₁` swapped.
Catalogue: ht-con-forgetful-functor-mod-c-lmoda-c. -/
theorem kCommSquare_spec {n m : ℕ} (f : FinPointed.of 1 ⟶ FinPointed.of n)
    (v : FinPointed.of n ⟶ FinPointed.of m) :
    edgeOfArrowVertex ((semiInertArrowCategory (𝟙 _)).ι.app _
        ((semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}).δ 1 (kCommSquare f v))) =
      finStarEdge f ∧
    edgeOfArrowVertex ((semiInertArrowCategory (𝟙 _)).ι.app _
        ((semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}).δ 0 (kCommSquare f v))) =
      finStarEdge (f ≫ v) ∧
    (semiInertEval (𝟙 finPointedNerve.{u}) 0).app _ (kCommSquare f v) =
      finStarEdge (𝟙 (FinPointed.of 1)) ∧
    (semiInertEval (𝟙 finPointedNerve.{u}) 1).app _ (kCommSquare f v) = finStarEdge v := by
  refine ⟨(edgeOfArrowVertex_δ_one_squareEdge _).trans (congrArg ULift.up (nerve.δ₂_mk₂_eq _ _)),
    (edgeOfArrowVertex_δ_zero_squareEdge _).trans (congrArg ULift.up (nerve.δ₁_mk₂_eq _ _)),
    ?_, ?_⟩
  · rw [show (semiInertEval (𝟙 finPointedNerve.{u}) 0).app _ (kCommSquare f v) =
      (evalArrow _ 0).app _ (squareEdge (ULift.up (ComposableArrows.mk₂ f v) :
        finPointedNerve.{u} _⦋2⦌)) from rfl]
    exact (evalArrow_squareEdge_zero _).trans
      (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  · rw [show (semiInertEval (𝟙 finPointedNerve.{u}) 1).app _ (kCommSquare f v) =
      (evalArrow _ 1).app _ (squareEdge (ULift.up (ComposableArrows.mk₂ f v) :
        finPointedNerve.{u} _⦋2⦌)) from rfl]
    exact (evalArrow_squareEdge_one _).trans (congrArg ULift.up (nerve.δ₀_mk₂_eq _ _))

/-- Every edge of `N((ℕ, ≤, max, 0)^⊗)` is the edge of a morphism. -/
theorem maxEdge_eta (e : maxTotal _⦋1⦌) : e = maxEdge (e.down.map' 0 1) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

theorem exists_maxEdge_over_aux {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n)
    {X Y : MaxObj} (g : X ⟶ Y) (hp : maxProj.app _ (maxEdge g) = finStarEdge f) :
    ∃ (a : Fin m → ℕ) (b : Fin n → ℕ) (h : (⟨m, a⟩ : MaxObj) ⟶ ⟨n, b⟩),
      h.1 = f ∧ maxEdge g = maxEdge h := by
  obtain ⟨m', a⟩ := X
  obtain ⟨n', b⟩ := Y
  rw [maxProj_edge] at hp
  have hm : m' = m := by
    simpa using congrArg (fun t : finPointedNerve.{0} _⦋1⦌ => t.down.obj 0) hp
  have hn : n' = n := by
    simpa using congrArg (fun t : finPointedNerve.{0} _⦋1⦌ => t.down.obj 1) hp
  subst hm hn
  refine ⟨a, b, g, ?_, rfl⟩
  have := Functor.congr_hom (congrArg ULift.down hp) (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
  simp only [ComposableArrows.mk₁_map] at this
  refine this.trans ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- An edge of `N((ℕ, ≤, max, 0)^⊗)` over `f : ⟨m⟩ → ⟨n⟩` is a morphism `(m, a) → (n, b)`
over `f`. -/
theorem exists_maxEdge_over {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n)
    (e : maxTotal _⦋1⦌) (hp : maxProj.app _ e = finStarEdge f) :
    ∃ (a : Fin m → ℕ) (b : Fin n → ℕ) (h : (⟨m, a⟩ : MaxObj) ⟶ ⟨n, b⟩),
      h.1 = f ∧ e = maxEdge h := by
  rw [maxEdge_eta e] at hp ⊢
  exact exists_maxEdge_over_aux f _ hp

theorem maxPush_proj {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    maxPush (FinPointed.proj n j) x 0 = x j := by
  unfold maxPush
  rw [show (Finset.univ.filter fun i => (FinPointed.proj n j).hom.toFun (some i) = some 0) =
    {j} from ?_, Finset.sup_singleton]
  ext i
  simp [FinPointed.proj, FinPointed.ofPartial]

theorem le_maxPush_fold {n : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    x i ≤ maxPush (FinPointed.fold n) x 0 :=
  Finset.le_sup (f := x) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)

/-- The inclusion `ι : ⟨1⟩ → ⟨2⟩` at the second point. -/
abbrev incl₂ : FinPointed.of 1 ⟶ FinPointed.of 2 :=
  FinPointed.ofPartial fun _ : Fin 1 => (some 1 : Option (Fin 2))

/-- The null arrow `⟨1⟩ → ⟨1⟩`. -/
abbrev null₁ : FinPointed.of 1 ⟶ FinPointed.of 1 := FinPointed.ofPartial fun _ => none

theorem incl₂_proj_zero : incl₂ ≫ FinPointed.proj 2 0 = null₁ := by
  ext i; rcases i with _ | ⟨i⟩ <;> rfl

theorem incl₂_proj_one : incl₂ ≫ FinPointed.proj 2 1 = 𝟙 (FinPointed.of 1) := by
  ext i; rcases i with _ | ⟨i⟩; rfl; fin_cases i; rfl

theorem incl₂_fold : incl₂ ≫ FinPointed.fold 2 = 𝟙 (FinPointed.of 1) := by
  ext i; rcases i with _ | ⟨i⟩; rfl; fin_cases i; rfl

/-- `Mod(C)` for `C = (ℕ, ≤, max, 0)`: the fibre of `Mod(C)^⊗` over `⟨1⟩`. -/
abbrev maxFib : SSet.{0} := fiber (moduleOperadProj (𝟙 _) maxProj) (finStarVertex 1)

/-- `K_Comm`. -/
abbrev kComm : SSet.{0} := (semiInertArrowCategory (𝟙 finPointedNerve.{0}) : SSet.{0})

/-- The pair `(M, A)` of a simplex of `Mod(C)`. -/
abbrev fibD {n : SimplexCategoryᵒᵖ} (M : maxFib.obj n) :
    (commModuleOperad maxProj : SSet.{0}).obj n :=
  (pullback.fst _ _ : maxFib ⟶ (commModuleOperad maxProj : SSet.{0})).app n M

theorem fibD_base {k : ℕ} (M : maxFib _⦋k⦌) (a : ⦋k⦌ ⟶ ⦋0⦌) :
    (fibD M).1.1.1.1.1 = finPointedNerve.{0}.map a.op (finStarVertex 1) := by
  have h := congrArg (fun φ => φ.app _ M)
    (pullback.condition (f := moduleOperadProj (𝟙 _) maxProj) (g := const (finStarVertex 1)))
  refine h.trans ?_
  change finPointedNerve.{0}.map _ _ = _
  rw [Subsingleton.elim (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0) a]

/-- The vertex of `K_Comm` naming `f : ⟨1⟩ → ⟨n⟩`. -/
def kVertex {n : ℕ} (f : FinPointed.of 1 ⟶ FinPointed.of n) : kComm _⦋0⦌ :=
  ⟨arrowVertex (finStarEdge f), mem_fullSubcomplex_zero.2 (by
    convert isSemiInertArrow_id_of_idle (e := finStarEdge f) (idle_of_one f) using 1
    exact edgeOfArrowVertex_arrowVertex _)⟩

theorem kVertex_eval_zero {n : ℕ} (f : FinPointed.of 1 ⟶ FinPointed.of n) :
    (semiInertEval (𝟙 finPointedNerve.{0}) 0).app _ (kVertex f) = finStarVertex 1 := by
  have := edgeOfArrowVertex_δ_one' (arrowVertex (finStarEdge f : finPointedNerve.{0} _⦋1⦌))
  rw [edgeOfArrowVertex_arrowVertex] at this
  exact this.symm.trans (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

theorem kVertex_eval_one {n : ℕ} (f : FinPointed.of 1 ⟶ FinPointed.of n) :
    (semiInertEval (𝟙 finPointedNerve.{0}) 1).app _ (kVertex f) = finStarVertex n := by
  have := edgeOfArrowVertex_δ_zero' (arrowVertex (finStarEdge f : finPointedNerve.{0} _⦋1⦌))
  rw [edgeOfArrowVertex_arrowVertex] at this
  exact this.symm.trans (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

theorem kVertex_eq {n : ℕ} {f : FinPointed.of 1 ⟶ FinPointed.of n} {y : kComm _⦋0⦌}
    (h : edgeOfArrowVertex ((semiInertArrowCategory (𝟙 _)).ι.app _ y) = finStarEdge f) :
    y = kVertex f :=
  Subtype.ext (edgeOfArrowVertex_injective (h.trans (edgeOfArrowVertex_arrowVertex _).symm))

theorem fibD_isSome (M : maxFib _⦋0⦌) (y : kComm _⦋0⦌)
    (hy : (semiInertEval (𝟙 finPointedNerve.{0}) 0).app _ y = finStarVertex 1) :
    ((fibD M).1.1.1.1.2 _ (𝟙 _) y).isSome :=
  ((fibD M).1.1.1.2.1 _ (𝟙 _) y).2 (by
    rw [op_id, CategoryTheory.Functor.map_id_apply, fibD_base M (𝟙 _), op_id,
      CategoryTheory.Functor.map_id_apply, hy])

/-- The value of a module `M ∈ Mod(C)` at a vertex `y` of `K_Comm` out of `⟨1⟩`. -/
def valAt (M : maxFib _⦋0⦌) (y : kComm _⦋0⦌)
    (hy : (semiInertEval (𝟙 finPointedNerve.{0}) 0).app _ y = finStarVertex 1) :
    maxTotal _⦋0⦌ :=
  ((fibD M).1.1.1.1.2 _ (𝟙 _) y).get (fibD_isSome M y hy)

theorem valAt_spec (M : maxFib _⦋0⦌) (y : kComm _⦋0⦌) (hy) :
    (fibD M).1.1.1.1.2 _ (𝟙 _) y = some (valAt M y hy) := (Option.some_get _).symm

theorem valAt_proj (M : maxFib _⦋0⦌) (y : kComm _⦋0⦌) (hy) :
    maxProj.app _ (valAt M y hy) = (semiInertEval (𝟙 finPointedNerve.{0}) 1).app _ y :=
  (fibD M).1.1.1.2.2.2 _ _ _ _ (valAt_spec M y hy)

/-- The object of `(ℕ, ≤, max, 0)^⊗` at a vertex. -/
abbrev vObj (c : maxTotal _⦋0⦌) : MaxObj := c.down.obj 0

theorem vertex_eta (c : maxTotal _⦋0⦌) : c = ULift.up (ComposableArrows.mk₀ (vObj c)) :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

theorem vObj_n {c : maxTotal _⦋0⦌} {n : ℕ} (h : maxProj.app _ c = finStarVertex n) :
    (vObj c).n = n :=
  congrArg (fun t : finPointedNerve.{0} _⦋0⦌ => t.down.obj 0) h

/-- The algebra value `α = A⟨1⟩` of `M ∈ Mod(C)`, read at the null arrow `⟨1⟩ → ⟨1⟩`. -/
def algVal (M : maxFib _⦋0⦌) : ℕ := objVal (vObj (valAt M (kVertex null₁) (kVertex_eval_zero _)))

/-- The module value `μ = M(id_⟨1⟩)` of `M ∈ Mod(C)`. -/
def modVal (M : maxFib _⦋0⦌) : ℕ :=
  objVal (vObj (valAt M (kVertex (𝟙 _)) (kVertex_eval_zero _)))

theorem vObj_valAt_one (M : maxFib _⦋0⦌) (f : FinPointed.of 1 ⟶ FinPointed.of 1) :
    vObj (valAt M (kVertex f) (kVertex_eval_zero _)) =
      ⟨1, fun _ => objVal (vObj (valAt M (kVertex f) (kVertex_eval_zero _)))⟩ :=
  eq_of_n_one _ (vObj_n ((valAt_proj _ _ _).trans (kVertex_eval_one f)))

/-- The `K_Comm` edge of the square `ι ≫ v` (`ι : ⟨1⟩ → ⟨2⟩` at the second point). -/
abbrev kEdge (v : FinPointed.of 2 ⟶ FinPointed.of 1) : kComm _⦋1⦌ := kCommSquare incl₂ v

theorem kEdge_δ_one (v : FinPointed.of 2 ⟶ FinPointed.of 1) :
    kComm.δ 1 (kEdge v) = kVertex incl₂ := kVertex_eq (kCommSquare_spec incl₂ v).1

theorem kEdge_δ_zero (v : FinPointed.of 2 ⟶ FinPointed.of 1) :
    kComm.δ 0 (kEdge v) = kVertex (incl₂ ≫ v) := kVertex_eq (kCommSquare_spec incl₂ v).2.1

theorem fibD_isSome_edge (M : maxFib _⦋0⦌) (v : FinPointed.of 2 ⟶ FinPointed.of 1)
    (a : ⦋1⦌ ⟶ ⦋0⦌) : ((fibD M).1.1.1.1.2 _ a (kEdge v)).isSome :=
  ((fibD M).1.1.1.2.1 _ a (kEdge v)).2 (by
    rw [fibD_base M (𝟙 _), op_id, CategoryTheory.Functor.map_id_apply, finStar_map_one]
    exact (kCommSquare_spec incl₂ v).2.2.1.symm)

/-- The value of `M` on the `K_Comm` edge of the square `ι ≫ v`. -/
def edgeVal (M : maxFib _⦋0⦌) (v : FinPointed.of 2 ⟶ FinPointed.of 1) : maxTotal _⦋1⦌ :=
  ((fibD M).1.1.1.1.2 _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (kEdge v)).get
    (fibD_isSome_edge M v _)

theorem edgeVal_spec (M : maxFib _⦋0⦌) (v : FinPointed.of 2 ⟶ FinPointed.of 1) :
    (fibD M).1.1.1.1.2 _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (kEdge v) = some (edgeVal M v) :=
  (Option.some_get _).symm

theorem edgeVal_proj (M : maxFib _⦋0⦌) (v : FinPointed.of 2 ⟶ FinPointed.of 1) :
    maxProj.app _ (edgeVal M v) = finStarEdge v :=
  ((fibD M).1.1.1.2.2.2 _ _ _ _ (edgeVal_spec M v)).trans (kCommSquare_spec incl₂ v).2.2.2

theorem edgeVal_δ (M : maxFib _⦋0⦌) (v : FinPointed.of 2 ⟶ FinPointed.of 1) (i : Fin 2)
    (yt : kComm _⦋0⦌) (hyt : kComm.δ i (kEdge v) = yt) (hyt0) :
    maxTotal.δ i (edgeVal M v) = valAt M yt hyt0 := by
  have h := (fibD M).1.1.1.2.2.1 ⦋1⦌ ⦋0⦌ (SimplexCategory.δ i) _ (kEdge v) _ (edgeVal_spec M v)
  rw [Subsingleton.elim (SimplexCategory.δ i ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _)] at h
  change (fibD M).1.1.1.1.2 _ (𝟙 _) (kComm.δ i (kEdge v)) = some (maxTotal.δ i (edgeVal M v)) at h
  rw [hyt, valAt_spec] at h
  exact (Option.some.inj h).symm

theorem isInertOver_id_edge_one :
    IsInertOver (𝟙 finPointedNerve.{0}) (finStarEdge (𝟙 (FinPointed.of 1))) :=
  ⟨fun j => ⟨some j, rfl, fun _ h => h⟩, isCocartesianEdge_of_isIso' _ _⟩

theorem edgeVal_cocartesian (M : maxFib _⦋0⦌) (i : Fin 2) :
    IsCocartesianEdge maxProj (edgeVal M (FinPointed.proj 2 i)) := by
  have hmem := (mem_fullSubcomplex_zero (X := modObjectsTilde (𝟙 _) maxProj)
    (S := fun p => ∀ (a : ⦋1⦌ ⟶ ⦋0⦌) y c, semiInertArrowCategory.IsInert (𝟙 _) y →
      p.1.2 ⦋1⦌ a y = some c → IsInertOver (maxProj ≫ 𝟙 _) c)).1 (fibD M).1.1.2
  have h := hmem (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (kEdge (FinPointed.proj 2 i)) _
    ⟨by rw [(kCommSquare_spec incl₂ _).2.2.1]; exact isInertOver_id_edge_one,
      by rw [(kCommSquare_spec incl₂ _).2.2.2]
         exact ⟨inert_proj_two i, isCocartesianEdge_of_isIso' _ _⟩⟩ (edgeVal_spec M _)
  exact (Category.comp_id maxProj) ▸ h.2

theorem square_analysis (M : maxFib _⦋0⦌) (v : FinPointed.of 2 ⟶ FinPointed.of 1)
    (yt : kComm _⦋0⦌) (hyt : kComm.δ 0 (kEdge v) = yt) (hyt0) :
    ∃ (x : Fin 2 → ℕ) (t : Fin 1 → ℕ) (h : (⟨2, x⟩ : MaxObj) ⟶ ⟨1, t⟩),
      vObj (valAt M (kVertex incl₂) (kVertex_eval_zero _)) = ⟨2, x⟩ ∧
      vObj (valAt M yt hyt0) = ⟨1, t⟩ ∧ h.1 = v ∧ edgeVal M v = maxEdge h := by
  obtain ⟨x, t, h, h1, he⟩ := exists_maxEdge_over v _ (edgeVal_proj M v)
  refine ⟨x, t, h, ?_, ?_, h1, he⟩
  · rw [← edgeVal_δ M v 1 _ (kEdge_δ_one v), he]; rfl
  · rw [← edgeVal_δ M v 0 yt hyt hyt0, he]; rfl

theorem maxObj_val_eq {n : ℕ} {x y : Fin n → ℕ} (h : (⟨n, x⟩ : MaxObj) = ⟨n, y⟩) : x = y := by
  cases h; rfl

/-- Step 3: `M(ι) = (α, μ)` and `α ≤ μ` for every `M ∈ Mod(C)`, from the `K_Comm` edges of the
squares out of `ι : ⟨1⟩ → ⟨2⟩` over `ρ¹` (to the null arrow), `ρ²` and the fold (to `id_⟨1⟩`).
Catalogue: ht-con-forgetful-functor-mod-c-lmoda-c. -/
theorem valAt_incl₂ (M : maxFib _⦋0⦌) :
    vObj (valAt M (kVertex incl₂) (kVertex_eval_zero _)) = ⟨2, ![algVal M, modVal M]⟩ ∧
      algVal M ≤ modVal M := by
  obtain ⟨x, t, h, hx, ht, h1, he⟩ := square_analysis M (FinPointed.proj 2 0) (kVertex null₁)
    ((kEdge_δ_zero _).trans (congrArg kVertex incl₂_proj_zero)) (kVertex_eval_zero _)
  obtain ⟨x', t', h', hx', ht', h1', he'⟩ := square_analysis M (FinPointed.proj 2 1)
    (kVertex (𝟙 _)) ((kEdge_δ_zero _).trans (congrArg kVertex incl₂_proj_one))
    (kVertex_eval_zero _)
  obtain ⟨x'', t'', h'', hx'', ht'', h1'', he''⟩ := square_analysis M (FinPointed.fold 2)
    (kVertex (𝟙 _)) ((kEdge_δ_zero _).trans (congrArg kVertex incl₂_fold))
    (kVertex_eval_zero _)
  have e' : x = x' := maxObj_val_eq (hx.symm.trans hx')
  have e'' : x = x'' := maxObj_val_eq (hx.symm.trans hx'')
  subst e' e''
  have ta : t = fun _ => algVal M := maxObj_val_eq (ht.symm.trans (vObj_valAt_one M _))
  have tm : t' = fun _ => modVal M := maxObj_val_eq (ht'.symm.trans (vObj_valAt_one M _))
  have tm' : t'' = fun _ => modVal M := maxObj_val_eq (ht''.symm.trans (vObj_valAt_one M _))
  subst ta tm tm'
  have c0 := tight_of_isCocartesianEdge h (he ▸ edgeVal_cocartesian M 0) 0
  have c1 := tight_of_isCocartesianEdge h' (he' ▸ edgeVal_cocartesian M 1) 0
  have l0 := h.2 0
  have l1 := h'.2 0
  have lf := h''.2 0
  rw [h1, maxPush_proj] at c0 l0
  rw [h1', maxPush_proj] at c1 l1
  rw [h1''] at lf
  have hx0 : x 0 = algVal M := le_antisymm l0 c0
  have hx1 : x 1 = modVal M := le_antisymm l1 c1
  refine ⟨hx.trans (congrArg _ (funext fun i => by fin_cases i; exacts [hx0, hx1])), ?_⟩
  exact hx0 ▸ (le_maxPush_fold x 0).trans lf

/-- Step 3: the algebra value of a module of `(ℕ, ≤, max, 0)` is at most its module value.
Catalogue: ht-con-forgetful-functor-mod-c-lmoda-c. -/
theorem algVal_le_modVal (M : maxFib _⦋0⦌) : algVal M ≤ modVal M := (valAt_incl₂ M).2

theorem objVal_one (a : Fin 1 → ℕ) : objVal ⟨1, a⟩ = a 0 := by
  simp [objVal]

/-- Values at a vertex `⟨1⟩ → ⟨1⟩` of `K_Comm` increase along edges of `Mod(C)`. -/
theorem valAt_mono (f : FinPointed.of 1 ⟶ FinPointed.of 1) (e : maxFib _⦋1⦌) :
    objVal (vObj (valAt (maxFib.δ 1 e) (kVertex f) (kVertex_eval_zero f))) ≤
      objVal (vObj (valAt (maxFib.δ 0 e) (kVertex f) (kVertex_eval_zero f))) := by
  have hsome : ((fibD e).1.1.1.1.2 ⦋1⦌ (𝟙 _)
      (kComm.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (kVertex f))).isSome :=
    ((fibD e).1.1.1.2.1 _ _ _).2 (by
      rw [op_id, CategoryTheory.Functor.map_id_apply, fibD_base e (SimplexCategory.const _ _ 0)]
      change _ = (semiInertEval (𝟙 finPointedNerve.{0}) 0).app _
        (kComm.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (kVertex f))
      rw [NatTrans.naturality_apply, kVertex_eval_zero])
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hsome
  have face : ∀ i : Fin 2,
      valAt (maxFib.δ i e) (kVertex f) (kVertex_eval_zero f) = maxTotal.δ i c := by
    intro i
    have h := (fibD e).1.1.1.2.2.1 ⦋1⦌ ⦋0⦌ (SimplexCategory.δ i) (𝟙 _) _ c hc
    rw [map_map_zero] at h
    have hf : (fibD (maxFib.δ i e)).1.1.1.1.2 ⦋0⦌ (𝟙 _) (kVertex f) =
        (fibD e).1.1.1.1.2 ⦋0⦌ (SimplexCategory.δ i ≫ 𝟙 _) (kVertex f) := by
      rw [show fibD (maxFib.δ i e) = (commModuleOperad maxProj : SSet.{0}).δ i (fibD e) from
        NatTrans.naturality_apply _ _ _, Category.comp_id]
      rfl
    rw [← hf, valAt_spec _ _ (kVertex_eval_zero f)] at h
    exact Option.some.inj h
  have hp : maxProj.app _ c = finStarEdge (𝟙 (FinPointed.of 1)) := by
    rw [(fibD e).1.1.1.2.2.2 _ _ _ _ hc]
    change (semiInertEval (𝟙 finPointedNerve.{0}) 1).app _
      (kComm.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (kVertex f)) = _
    rw [NatTrans.naturality_apply, kVertex_eval_one, finStar_map_one]
  obtain ⟨p, r, h, h1, rfl⟩ := exists_maxEdge_over _ c hp
  rw [face 1, face 0]
  change objVal ⟨1, p⟩ ≤ objVal ⟨1, r⟩
  rw [objVal_one, objVal_one]
  have h2 := h.2 0
  rw [h1] at h2
  exact (maxPush_id_ge _ p 0).trans h2

/-- `(α, μ)`, the pair of a module `M ∈ Mod(C)` (`α ≤ μ` by step 3). -/
def modulePairVal (M : maxFib _⦋0⦌) : MaxPair := ⟨(algVal M, modVal M), algVal_le_modVal M⟩

/-- `Mod(C) → N({α ≤ μ})`, `M ↦ (α, μ)`. -/
def maxPairMap : maxFib ⟶ nerve MaxPair :=
  toPreorderNerve modulePairVal fun e =>
    show (_ : ℕ × ℕ) ≤ _ from Prod.mk_le_mk.2 ⟨valAt_mono null₁ e, valAt_mono (𝟙 _) e⟩

theorem toHom_pairToLeft_fst (x : (nerve MaxPair) _⦋0⦌) :
    relativeFunctorSpace.toHom ((leftModuleObjects _).ι.app _ (pairToLeft.app _ x)) ≫
      pullback.fst maxProj lmProj.{0} =
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ (lmNerve ◁ yonedaEquiv.symm x) ≫
      lmPairMap := by
  change relativeFunctorSpace.toHom (pairToFun.app _ x) ≫ _ = _
  rw [pairToFun, toHom_relLift, Category.assoc, Category.assoc, lmPairLift, pullback.lift_fst]

/-- `Θ(M)` on a simplex `w` of `LM^⊗` is `w` coloured by `(α, μ)`. -/
theorem theta_fst (M : maxFib _⦋0⦌) {k : ℕ} (w : lmNerve.{0} _⦋k⦌) :
    (pullback.fst maxProj lmProj).app _ ((relativeFunctorSpace.toHom ((leftModuleObjects _).ι.app
      _ ((maxPairMap ≫ pairToLeft).app _ M))).app _ w) =
    lmPairMap.app _ (w, (nerve MaxPair).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op
      (maxPairMap.app _ M)) :=
  congrArg (fun φ => φ.app _ w) (toHom_pairToLeft_fst (maxPairMap.app _ M))

theorem maxPairMap_obj (M : maxFib _⦋0⦌) : (maxPairMap.app _ M).obj 0 = modulePairVal M := by
  change modulePairVal (maxFib.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op M) = _
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
    CategoryTheory.Functor.map_id_apply]

theorem vObj_theta (M : maxFib _⦋0⦌) (w : lmNerve.{0} _⦋0⦌) :
    vObj ((pullback.fst maxProj lmProj).app _ ((relativeFunctorSpace.toHom
      ((leftModuleObjects _).ι.app _ ((maxPairMap ≫ pairToLeft).app _ M))).app _ w)) =
    ⟨(w.down.obj 0).n, fun i => pairVal (modulePairVal M).1 ((w.down.obj 0).col i)⟩ := by
  rw [theta_fst]
  change (⟨_, fun i => pairVal ((maxPairMap.app _ M).obj 0).1 _⟩ : MaxObj) = _
  rw [maxPairMap_obj]
  rfl

theorem kVertex_null_mem : kVertex null₁ ∈ (operadNullArrows (𝟙 finPointedNerve.{0})).obj _ := by
  refine mem_fullSubcomplex_zero.2 fun i => ?_
  have key : ∀ e : finPointedNerve.{0} _⦋1⦌, e = finStarEdge null₁ →
      ∀ i, e.down.hom.hom.toFun i = none := by
    rintro e rfl i; cases i <;> rfl
  exact key _ (edgeOfArrowVertex_arrowVertex _) i

/-- `M` at the null arrow is `A⟨1⟩`. -/
theorem valAt_null (M : maxFib _⦋0⦌) :
    valAt M (kVertex null₁) (kVertex_eval_zero _) =
      (relativeFunctorSpace.toHom (fibD M).1.2.1).app _ (finStarVertex 1) := by
  have h := moduleOperad_null_value (𝟙 _) maxProj (fibD M) (kVertex null₁) kVertex_null_mem _
    (valAt_spec M _ (kVertex_eval_zero _))
  rwa [kVertex_eval_one] at h

theorem maxObj_eta {n : ℕ} (X : MaxObj) (h : X.n = n) : ∃ x, X = ⟨n, x⟩ := by
  obtain ⟨m, x⟩ := X
  subst h
  exact ⟨x, rfl⟩

/-- Every commutative algebra `A` of `(ℕ, ≤, max, 0)` is constant: `A⟨n⟩ = (α, …, α)`, through
the inert `ρʲ`. -/
theorem algebra_const (A : (relativeAlgebras (𝟙 _) maxProj : SSet.{0}) _⦋0⦌) (n : ℕ) :
    vObj ((relativeFunctorSpace.toHom A.1).app _ (finStarVertex n)) =
      ⟨n, fun _ => objVal (vObj ((relativeFunctorSpace.toHom A.1).app _ (finStarVertex 1)))⟩ := by
  have hF : relativeFunctorSpace.toHom A.1 ≫ maxProj = 𝟙 _ := relativeFunctorSpace.toHom_comp _
  have hv : ∀ m, maxProj.app _ ((relativeFunctorSpace.toHom A.1).app _ (finStarVertex m)) =
      finStarVertex m := fun m => by rw [← NatTrans.comp_app_apply, hF]; rfl
  have h1 := eq_of_n_one _ (vObj_n (hv 1))
  obtain ⟨x, hx⟩ := maxObj_eta _ (vObj_n (hv n))
  rw [hx]
  refine congrArg _ (funext fun j => ?_)
  have hin := (mem_edgePreservingFunctors_iff _).1 A.2 (finStarEdge (FinPointed.proj n j))
    ⟨inert_proj_n n j, isCocartesianEdge_of_isIso' _ _⟩
  have hp : maxProj.app _ ((relativeFunctorSpace.toHom A.1).app _
      (finStarEdge (FinPointed.proj n j))) = finStarEdge (FinPointed.proj n j) := by
    rw [← NatTrans.comp_app_apply, hF]; rfl
  obtain ⟨x', t, h, hh, he⟩ := exists_maxEdge_over _ _ hp
  have hs : vObj ((relativeFunctorSpace.toHom A.1).app _ (finStarVertex n)) = ⟨n, x'⟩ := by
    rw [show finStarVertex n = finPointedNerve.{0}.δ 1 (finStarEdge (FinPointed.proj n j)) from
      ULift.ext _ _ (ComposableArrows.ext₀ rfl)]
    change vObj ((relativeFunctorSpace.toHom A.1).app _ (finPointedNerve.{0}.map
      (SimplexCategory.δ 1).op _)) = _
    rw [NatTrans.naturality_apply, he]; rfl
  have ht : vObj ((relativeFunctorSpace.toHom A.1).app _ (finStarVertex 1)) = ⟨1, t⟩ := by
    rw [show finStarVertex 1 = finPointedNerve.{0}.δ 0 (finStarEdge (FinPointed.proj n j)) from
      ULift.ext _ _ (ComposableArrows.ext₀ rfl)]
    change vObj ((relativeFunctorSpace.toHom A.1).app _ (finPointedNerve.{0}.map
      (SimplexCategory.δ 0).op _)) = _
    rw [NatTrans.naturality_apply, he]; rfl
  obtain rfl := maxObj_val_eq (hx.symm.trans hs)
  have hc : IsCocartesianEdge maxProj (maxEdge h) := by
    have := (Category.comp_id maxProj) ▸ hin.2
    rwa [he] at this
  have c0 := tight_of_isCocartesianEdge h hc 0
  have l0 := h.2 0
  rw [hh, maxPush_proj] at c0 l0
  rw [ht, objVal_one]
  exact le_antisymm l0 c0

/-- A map into `N((ℕ, ≤, max, 0)^⊗)` is determined by its projection and its vertices. -/
theorem maxTotal_hom_ext {X : SSet.{0}} {F G : X ⟶ maxTotal} (hp : F ≫ maxProj = G ≫ maxProj)
    (hv : ∀ x : X _⦋0⦌, vObj (F.app _ x) = vObj (G.app _ x)) : F = G := by
  ext n s
  induction n using Opposite.rec with | op n => ?_
  obtain ⟨k⟩ := n
  apply ULift.ext
  apply maxSimplex_eq
  · exact congrArg (fun φ => (φ.app _ s).down) hp
  · intro i
    have hF := NatTrans.naturality_apply F (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op s
    have hG := NatTrans.naturality_apply G (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op s
    have := hv (X.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op s)
    rw [hF, hG] at this
    exact this

/-- The model: `Θ : Mod(C) → LMod(C)` for `C = (ℕ, ≤, max, 0)`, `M ↦ (α ↻ μ)` with `α = A⟨1⟩`
the algebra of `M` and `μ = M(id_⟨1⟩)` (`α ≤ μ` by step 3); not degenerate (`α`, `μ` range over
`ℕ`, the algebras `A⟨n⟩ = (α, …, α)` are all the commutative algebras of `C`).
See more: Lurie, Higher Algebra, Construction 4.5.1.3 and Construction 2.0.0.1.
Catalogue: ht-con-forgetful-functor-mod-c-lmoda-c. -/
def maxModuleToLeft : ModuleToLeftModule maxProj where
  toFun := maxPairMap ≫ pairToLeft
  toFun_module M y c hy hc := by
    obtain rfl := kVertex_eq hy
    rw [valAt_spec M _ (kVertex_eval_zero _)] at hc
    obtain rfl := Option.some.inj hc
    rw [vertex_eta (valAt _ _ _), vObj_valAt_one]
    refine (vertex_eta _).trans (congrArg ULift.up (ComposableArrows.ext₀ ?_))
    rw [vObj_theta]
    rfl
  toFun_algebra M y c hy h1 hc := by
    have hcv := moduleOperad_null_value (𝟙 _) maxProj (fibD M) y hy c hc
    rw [h1, ← valAt_null] at hcv
    subst hcv
    rw [vertex_eta (valAt _ _ _), vObj_valAt_one]
    refine (vertex_eta _).trans (congrArg ULift.up (ComposableArrows.ext₀ ?_))
    rw [vObj_theta]
    rfl
  toFun_action M a y c h1 hs ht hc := by
    have f1 := (fibD M).1.1.1.2.2.1 ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 1) a y c hc
    have f0 := (fibD M).1.1.1.2.2.1 ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 0) a y c hc
    rw [Subsingleton.elim (SimplexCategory.δ 1 ≫ a) (𝟙 _)] at f1
    rw [Subsingleton.elim (SimplexCategory.δ 0 ≫ a) (𝟙 _)] at f0
    change (fibD M).1.1.1.1.2 _ (𝟙 _) (kComm.δ 1 y) = some (maxTotal.δ 1 c) at f1
    change (fibD M).1.1.1.1.2 _ (𝟙 _) (kComm.δ 0 y) = some (maxTotal.δ 0 c) at f0
    rw [kVertex_eq hs, valAt_spec M _ (kVertex_eval_zero _)] at f1
    rw [kVertex_eq ht, valAt_spec M _ (kVertex_eval_zero _)] at f0
    have hpc := ((fibD M).1.1.1.2.2.2 _ _ _ _ hc).trans h1
    rw [theta_fst]
    apply ULift.ext
    apply maxSimplex_eq
    · exact congrArg ULift.down hpc.symm
    · intro i
      fin_cases i
      · change _ = vObj (maxTotal.δ 1 c)
        rw [← Option.some.inj f1, (valAt_incl₂ M).1]
        change (⟨2, fun i => pairVal ((maxPairMap.app _ M).obj 0).1 ((LM.tuple 1).col i)⟩ :
          MaxObj) = _
        rw [maxPairMap_obj]
        exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
      · change _ = vObj (maxTotal.δ 0 c)
        rw [← Option.some.inj f0, vObj_valAt_one]
        change (⟨1, fun _ => pairVal ((maxPairMap.app _ M).obj 0).1 LM.Color.m⟩ : MaxObj) = _
        rw [maxPairMap_obj]
        rfl
  toFun_assoc A M hA := by
    apply maxTotal_hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition,
        ← Category.assoc (relativeFunctorSpace.toHom _), relativeFunctorSpace.toHom_comp,
        Category.id_comp, relativeFunctorSpace.toHom_comp, Category.comp_id]
      rfl
    · intro x
      change vObj ((pullback.fst maxProj lmProj).app _ ((relativeFunctorSpace.toHom
        ((leftModuleObjects _).ι.app _ ((maxPairMap ≫ pairToLeft).app _ M))).app _
          (assToLM.app _ x))) = vObj ((relativeFunctorSpace.toHom A.1).app _ (assProj.app _ x))
      rw [vObj_theta, show assProj.app _ x = finStarVertex (x.down.obj 0 : ℕ) from
        ULift.ext _ _ (ComposableArrows.ext₀ rfl), algebra_const A (x.down.obj 0), ← hA,
        ← valAt_null]
      rfl

end SSet.BimoduleSanity
