import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Bimodule
import Canon.AlgebraicTopology.Quasicategory.Enriched.Equivalence

universe u

namespace SSet.HaugsengBimoduleSanity

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

/-- Every edge is coCartesian for an identity map. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
theorem toHom_comp {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- The vertex named by a functor `F` names `F`. -/
theorem toHom_ofHom {A B C : SSet.{u}} {f : A ⟶ B} {p : C ⟶ B} (F : A ⟶ C) (hF : F ≫ p = f) :
    relativeFunctorSpace.toHom (relativeFunctorSpace.ofHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, relativeFunctorSpace.ofHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A vertex lies in `Alg_M(N)` exactly when its functor carries inert edges to inert edges. -/
theorem mem_planarOperadAlgebras_iff {M N : SSet.{u}} {π : M ⟶ deltaOpNerve.{u}}
    {ρ : N ⟶ deltaOpNerve.{u}} (v : (relativeFunctorSpace π ρ) _⦋0⦌) :
    v ∈ (planarOperadAlgebras π ρ).obj (op ⦋0⦌) ↔
      ∀ e, IsPlanarInertEdge π e →
        IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e) := by
  constructor
  · intro hv
    simp only [planarOperadAlgebras, edgePreservingFunctors, Subcomplex.largestWith,
      Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
    obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
    exact hB v hvB
  · intro h
    have hle : Subcomplex.ofSimplex v ≤ planarOperadAlgebras π ρ := by
      refine le_sSup fun s hs => ?_
      rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
      obtain ⟨g, rfl⟩ := hs
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      simp only [op_id, Functor.map_id_apply]
      exact h
    exact hle _ (Subcomplex.mem_ofSimplex_obj v)

/-- The functor named by a restriction of a vertex along `g` over `S` is `g` followed by it. -/
theorem toHom_precomp {A A' S C : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S} (g : A' ⟶ A)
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

/-- The left end of the restriction of a bimodule names `bimoduleEndpoint 0` followed by it. -/
theorem toHom_restrict_fst {C : SSet.{u}} (q : C ⟶ deltaOpNerve.{u})
    (w : (monoidalBimodules q : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom ((monoidalBimodulesRestrict q ≫ fst _ _).app _ w) =
      bimoduleEndpoint 0 ≫ relativeFunctorSpace.toHom w.1 := by
  have h : monoidalBimodulesRestrict q ≫ fst _ _ = (monoidalBimodules q).ι ≫
      relativeFunctorSpace.precomp (bimoduleEndpoint 0) (bimoduleEndpoint_comp_proj 0) q :=
    CartesianMonoidalCategory.lift_fst _ _
  rw [h]
  exact toHom_precomp _ _ _ w.1

/-- The right end of the restriction of a bimodule names `bimoduleEndpoint 1` followed by it. -/
theorem toHom_restrict_snd {C : SSet.{u}} (q : C ⟶ deltaOpNerve.{u})
    (w : (monoidalBimodules q : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom ((monoidalBimodulesRestrict q ≫ snd _ _).app _ w) =
      bimoduleEndpoint 1 ≫ relativeFunctorSpace.toHom w.1 := by
  have h : monoidalBimodulesRestrict q ≫ snd _ _ = (monoidalBimodules q).ι ≫
      relativeFunctorSpace.precomp (bimoduleEndpoint 1) (bimoduleEndpoint_comp_proj 1) q :=
    CartesianMonoidalCategory.lift_snd _ _
  rw [h]
  exact toHom_precomp _ _ _ w.1

/-- The vertex `[0]` of `N(Δᵒᵖ)`. -/
abbrev deltaOpVertexZero : deltaOpNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋0⦌))

/-- The object `([1], id)` of `Δ_{/[1]}`. -/
abbrev idOverOne : Over (⦋1⦌ : SimplexCategory) := Over.mk (𝟙 ⦋1⦌)

/-- The object `([k], const i)` of `Δ_{/[1]}`: all of `[k]` sent to the vertex `i`. -/
abbrev constOverOne (k : ℕ) (i : Fin 2) : Over (⦋1⦌ : SimplexCategory) :=
  Over.mk (SimplexCategory.const ⦋k⦌ ⦋1⦌ i)

/-- The map `([0], const 0) ⟶ ([1], id)` of `Δ_{/[1]}`: the inclusion of the vertex `0`. -/
def vertexZeroIncl : constOverOne 0 0 ⟶ idOverOne :=
  Over.homMk (SimplexCategory.δ 1) (by ext i; fin_cases i; rfl)

/-- The map `([1], const 0) ⟶ ([0], const 0)` of `Δ_{/[1]}`: the degeneracy `σ₀`. -/
def degeneracyOverOne : constOverOne 1 0 ⟶ constOverOne 0 0 :=
  Over.homMk (SimplexCategory.σ 0) (by ext i; fin_cases i <;> rfl)

/-- The edge of `N((Δ_{/[1]})ᵒᵖ)` given by a map of `Δ_{/[1]}` (read in the opposite). -/
def sliceEdge {X Y : Over (⦋1⦌ : SimplexCategory)} (g : X ⟶ Y) :
    (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ)) _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map g.op)

/-- The comparison of the two nerves of `Δᵒᵖ` is bijective on `n`-simplices. A constant map or a
map through a proper subcategory of `Δᵒᵖ` fails this. -/
theorem deltaOpNerveOfAsSmall_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (deltaOpNerveOfAsSmall.{u}.app n) := by
  refine ⟨fun x y h => ?_, fun y => ⟨y.down ⋙ AsSmall.up, rfl⟩⟩
  have h' : x ⋙ AsSmall.down = y ⋙ AsSmall.down := congrArg ULift.down h
  have := congrArg (· ⋙ AsSmall.up) h'
  exact this

/-- Lemma 4.10: the inclusion of the vertex `0` into `[1]`, an edge of `Δᵒᵖ_{/[1]}`, lies over an
inert edge of `Δᵒᵖ` (the inert map `[0] → [1]`, `0 ↦ 0`). -/
theorem isInert_proj_vertexZeroEdge :
    IsInertDeltaOpEdge (bimodulePatternProj.{u}.app _ (sliceEdge vertexZeroIncl)) := by
  change SimplexCategory.IsInert (SimplexCategory.δ (n := 0) 1)
  refine ⟨0, by simp, ?_⟩
  ext i
  fin_cases i
  rfl

/-- Non-example: the degeneracy `σ₀ : [1] → [0]` over `[1]` lies over an edge of `Δᵒᵖ` that is not
inert (inert maps of `Δ` are injective). -/
theorem not_isInert_proj_degeneracyEdge :
    ¬ IsInertDeltaOpEdge (bimodulePatternProj.{u}.app _ (sliceEdge degeneracyOverOne)) := by
  change ¬ SimplexCategory.IsInert (SimplexCategory.σ (n := 0) 0)
  rintro ⟨j, h, -⟩
  simp only at h
  omega

/-- Definition 4.12 in the trivial monoidal ∞-category `𝟙 : N(Δᵒᵖ) ⟶ N(Δᵒᵖ)` (the terminal
category): the projection `Δᵒᵖ_{/[1]} ⟶ Δᵒᵖ` is a bimodule, the inert clause checked edge by
edge. -/
theorem proj_mem_monoidalBimodules_trivial :
    relativeFunctorSpace.ofHom bimodulePatternProj.{u} (Category.comp_id _) ∈
      (monoidalBimodules (𝟙 deltaOpNerve.{u})).obj (op ⦋0⦌) := by
  rw [monoidalBimodules, mem_planarOperadAlgebras_iff, toHom_ofHom]
  intro e he
  exact ⟨he.1, isCocartesianEdge_id _⟩

/-- In the trivial monoidal ∞-category every bimodule names the projection: `Bimod(*)` has one
functor. -/
theorem toHom_eq_of_mem_monoidalBimodules_trivial
    (v : (relativeFunctorSpace bimodulePatternProj.{u} (𝟙 deltaOpNerve.{u})) _⦋0⦌) :
    relativeFunctorSpace.toHom v = bimodulePatternProj := by
  simpa using toHom_comp v

/-- Bimodules push forward: if `φ : C^⊗ ⟶ D^⊗` lies over `Δᵒᵖ` and carries inert edges to inert
edges, a bimodule `v` in `C` gives the bimodule `φ ∘ v` in `D`. The inert clause of `v` is used. -/
theorem monoidalBimodules_pushforward {C D : SSet.{u}} {q : C ⟶ deltaOpNerve.{u}}
    {r : D ⟶ deltaOpNerve.{u}} (φ : C ⟶ D) (hφ : φ ≫ r = q)
    (hI : ∀ e, IsPlanarInertEdge q e → IsPlanarInertEdge r (φ.app _ e))
    (v : (relativeFunctorSpace bimodulePatternProj.{u} q) _⦋0⦌)
    (hv : v ∈ (monoidalBimodules q).obj (op ⦋0⦌)) :
    relativeFunctorSpace.ofHom (relativeFunctorSpace.toHom v ≫ φ)
        (by rw [Category.assoc, hφ, toHom_comp]) ∈
      (monoidalBimodules r).obj (op ⦋0⦌) := by
  rw [monoidalBimodules, mem_planarOperadAlgebras_iff, toHom_ofHom]
  rw [monoidalBimodules, mem_planarOperadAlgebras_iff] at hv
  intro e he
  exact hI _ (hv e he)

/-- The comparison `N(Δᵒᵖ) ⟶ N(AsSmall Δᵒᵖ)` is bijective on `n`-simplices. A constant map fails
this. -/
theorem asSmallOfDeltaOpNerve_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (asSmallOfDeltaOpNerve.{u}.app n) := by
  refine ⟨fun x y h => ?_, fun y => ⟨ULift.up (y ⋙ AsSmall.down), rfl⟩⟩
  have h' := congrArg (· ⋙ AsSmall.down) h
  exact congrArg ULift.up h'

/-- The two ends differ: at the vertex `[0]` the inclusion at `0` gives `([0], const 0)` and the
inclusion at `1` gives `([0], const 1)`. Reading both ends at the same vertex fails this. -/
theorem bimoduleEndpoint_zero_ne_one :
    (bimoduleEndpoint.{u} 0).app _ deltaOpVertexZero ≠
      (bimoduleEndpoint.{u} 1).app _ deltaOpVertexZero := by
  intro h
  have h' := congrArg (fun x : (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ)) _⦋0⦌ =>
    ((AsSmall.down.obj (x.obj 0)).unop.hom.toOrderHom 0 : Fin 2)) h
  change (0 : Fin 2) = 1 at h'
  exact absurd h' (by decide)

/-- The identity of `Δᵒᵖ_{/[1]}` is a `Δᵒᵖ_{/[1]}`-algebra in `Δᵒᵖ_{/[1]}`. -/
theorem id_mem_monoidalBimodules_pattern :
    relativeFunctorSpace.ofHom (𝟙 _) (Category.id_comp bimodulePatternProj.{u}) ∈
      (monoidalBimodules bimodulePatternProj.{u}).obj (op ⦋0⦌) := by
  rw [monoidalBimodules, mem_planarOperadAlgebras_iff, toHom_ofHom]
  intro e he
  simpa using he

/-- The identity of `Δᵒᵖ_{/[1]}` as a vertex of `Bimod` of `Δᵒᵖ_{/[1]}`. -/
noncomputable def idBimodulePattern : (monoidalBimodules bimodulePatternProj.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨_, id_mem_monoidalBimodules_pattern⟩

/-- The vertex `idBimodulePattern` names the identity. -/
theorem toHom_idBimodulePattern :
    relativeFunctorSpace.toHom idBimodulePattern.{u}.1 = 𝟙 _ :=
  toHom_ofHom _ (Category.id_comp _)

/-- The restriction of the identity algebra of `Δᵒᵖ_{/[1]}` has two different ends (the two
inclusions of `Δᵒᵖ`): a restriction that used one end twice fails this. -/
theorem restrict_id_ends_ne :
    relativeFunctorSpace.toHom ((monoidalBimodulesRestrict bimodulePatternProj.{u} ≫ fst _ _).app _
        idBimodulePattern) ≠
      relativeFunctorSpace.toHom ((monoidalBimodulesRestrict bimodulePatternProj.{u} ≫
        snd _ _).app _ idBimodulePattern) := by
  rw [toHom_restrict_fst, toHom_restrict_snd, toHom_idBimodulePattern, Category.comp_id,
    Category.comp_id]
  intro h
  exact bimoduleEndpoint_zero_ne_one (congrArg (fun F => F.app _ deltaOpVertexZero) h)

/-- The pair `(A, B)` of algebras as a map from `Δ[0]`. -/
noncomputable abbrev algebraPair {C : SSet.{u}} (q : C ⟶ deltaOpNerve.{u})
    (A B : (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) q : SSet.{u}) _⦋0⦌) :
    Δ[0] ⟶
      relativeFunctorSpace (𝟙 deltaOpNerve.{u}) q ⊗ relativeFunctorSpace (𝟙 deltaOpNerve.{u}) q :=
  CartesianMonoidalCategory.lift (const (X := Δ[0]) A.1) (const (X := Δ[0]) B.1)

/-- Corollary 5.45 at `n = 0`: an `A`-`B`-bimodule restricts to `A` at the vertex `0` and to `B`
at the vertex `1`. Swapping the two algebras fails this. -/
theorem restrict_of_mem_over {C : SSet.{u}} (q : C ⟶ deltaOpNerve.{u})
    (A B : (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) q : SSet.{u}) _⦋0⦌)
    (x : (monoidalBimodulesOver q A B) _⦋0⦌) :
    bimoduleEndpoint 0 ≫ relativeFunctorSpace.toHom
        ((pullback.fst (monoidalBimodulesRestrict q) (algebraPair q A B)).app _ x).1 =
        relativeFunctorSpace.toHom A.1 ∧
      bimoduleEndpoint 1 ≫ relativeFunctorSpace.toHom
        ((pullback.fst (monoidalBimodulesRestrict q) (algebraPair q A B)).app _ x).1 =
        relativeFunctorSpace.toHom B.1 := by
  have hc := pullback.condition (f := monoidalBimodulesRestrict q) (g := algebraPair q A B)
  have h0 := congrArg (fun φ : monoidalBimodulesOver q A B ⟶
    relativeFunctorSpace (𝟙 deltaOpNerve.{u}) q ⊗ relativeFunctorSpace (𝟙 deltaOpNerve.{u}) q =>
      (φ ≫ fst _ _).app _ x) hc
  have h1 := congrArg (fun φ : monoidalBimodulesOver q A B ⟶
    relativeFunctorSpace (𝟙 deltaOpNerve.{u}) q ⊗ relativeFunctorSpace (𝟙 deltaOpNerve.{u}) q =>
      (φ ≫ snd _ _).app _ x) hc
  simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd, comp_const] at h0 h1
  constructor
  · rw [← toHom_restrict_fst]
    exact congrArg relativeFunctorSpace.toHom (h0.trans (by simp))
  · rw [← toHom_restrict_snd]
    exact congrArg relativeFunctorSpace.toHom (h1.trans (by simp))

end SSet.HaugsengBimoduleSanity
