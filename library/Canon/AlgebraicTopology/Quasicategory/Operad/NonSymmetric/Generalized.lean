import Canon.AlgebraicTopology.Quasicategory.Algebra.Monoidal
import Canon.AlgebraicTopology.Quasicategory.Cosmos.VirtualEquipment
import Canon.AlgebraicTopology.Quasicategory.Algebra.Cut
import Canon.AlgebraicTopology.Quasicategory.Operad.TensK
import Mathlib.CategoryTheory.Join.Basic
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.CategoryTheory.Elements

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SimplexCategory

/-- Inert maps (`SimplexCategory.inert`, `j ↦ c + j`) contain identities and are closed under
composition. See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads,
Definition 2.3.1.
Catalogue: ht-not-op-int-g-and-g-n. -/
instance : inert.IsMultiplicative where
  id_mem a := ⟨0, fun j => by simp⟩
  comp_mem f g := by
    rintro ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨d + c, fun j => by
      simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, hd, hc]; omega⟩

/-- `Δᵒᵖ_int`: the subcategory of `Δᵒᵖ` whose morphisms are the inert ones.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.1.
Catalogue: ht-not-op-int-g-and-g-n. -/
abbrev InertOp : Type := WideSubcategory inert.op

/-- `G`: the full subcategory of `Δᵒᵖ_int` on `[0]` and `[1]`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.1.
Catalogue: ht-not-op-int-g-and-g-n. -/
abbrev ElementaryOp : Type := ObjectProperty.FullSubcategory fun X : InertOp => X.obj.unop.len ≤ 1

/-- `G_{[n]/} = (Δᵒᵖ_int)_{[n]/} ×_{Δᵒᵖ_int} G`: inert maps from `[n]` to `[1]`
and `[0]`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.1.
Catalogue: ht-not-op-int-g-and-g-n. -/
abbrev ElementaryUnder (n : ℕ) : Type :=
  StructuredArrow (⟨op ⦋n⦌⟩ : InertOp)
    (ObjectProperty.ι fun X : InertOp => X.obj.unop.len ≤ 1)

/-- The cone `p_{[n]} : (G_{[n]/})^◁ → Δᵒᵖ`, cone point `[n]`, legs the inert maps
`[n] → [i]`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.1.
Catalogue: ht-not-op-int-g-and-g-n. -/
def elementaryCone (n : ℕ) : WithInitial (ElementaryUnder n) ⥤ SimplexCategoryᵒᵖ :=
  WithInitial.lift (StructuredArrow.proj _ _ ⋙ ObjectProperty.ι _ ⋙ wideSubcategoryInclusion _)
    (fun x => x.hom.hom) fun _ _ f => congrArg (fun g => g.hom) (StructuredArrow.w f)

end SimplexCategory

namespace SSet

open SimplexCategory

variable {M N O C : SSet.{u}}

/-- `∂Δ^{m+1} ⋆ N(K) ⊆ N([m+1] ⋆ K)`: the simplices whose vertices in `[m+1]` miss
some `j`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.4.1.
Catalogue: ht-def-generalized-non-symmetric-operad. -/
def joinBoundary (m : ℕ) (K : Type) [SmallCategory K] :
    (uliftFunctor.obj (nerve (Join (Fin (m + 2)) K)) : SSet.{u}).Subcomplex where
  obj _ := {σ | ∃ j : Fin (m + 2), ∀ i, σ.down.obj i ≠ Join.left j}
  map _ := fun _ ⟨j, hj⟩ => ⟨j, fun _ => hj _⟩

/-- `K^◁ = {m+1} ⋆ K ⊆ [m+1] ⋆ K`: the cone point goes to the last vertex `m + 1`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.4.1.
Catalogue: ht-def-generalized-non-symmetric-operad. -/
def joinConeIncl (m : ℕ) (K : Type) [SmallCategory K] : WithInitial K ⥤ Join (Fin (m + 2)) K :=
  WithInitial.lift (Join.inclRight _ _) (fun _ => Join.edge (Fin.last _) _)
    fun _ _ _ => Subsingleton.elim (α := (Join.left (Fin.last (m + 1)) : Join (Fin (m + 2)) K) ⟶
      Join.right _) _ _

/-- A cone `c : N(K^◁) → M` is a `π`-limit (HTT 4.3.1.1): every
`σ : ∂Δ^{m+1} ⋆ N(K) → M` equal to `c` on `{m+1} ⋆ N(K)`, over
`τ : Δ^{m+1} ⋆ N(K) → S`, extends to `Δ^{m+1} ⋆ N(K)` over `τ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.4.1.
Catalogue: ht-def-generalized-non-symmetric-operad. -/
def IsRelativeLimitCone {S : SSet.{u}} {K : Type} [SmallCategory K] (π : M ⟶ S)
    (c : (uliftFunctor.obj (nerve (WithInitial K)) : SSet.{u}) ⟶ M) : Prop :=
  ∀ (m : ℕ) (σ : (joinBoundary.{u} m K : SSet.{u}) ⟶ M)
    (τ : (uliftFunctor.obj (nerve (Join (Fin (m + 2)) K)) : SSet.{u}) ⟶ S),
    (∀ (k : ℕ) (s : (uliftFunctor.obj (nerve (WithInitial K)) : SSet.{u}) _⦋k⦌)
      (t : (joinBoundary.{u} m K : SSet.{u}) _⦋k⦌),
      t.1 = ULift.up (s.down ⋙ joinConeIncl m K) → σ.app _ t = c.app _ s) →
    (joinBoundary m K).ι ≫ τ = σ ≫ π →
      ∃ ω, (joinBoundary m K).ι ≫ ω = σ ∧ ω ≫ π = τ

/-- `N(p_{[n]}) : N((G_{[n]/})^◁) → N(Δᵒᵖ)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.4.1.
Catalogue: ht-def-generalized-non-symmetric-operad. -/
abbrev elementaryConeNerve (n : ℕ) :
    (uliftFunctor.obj (nerve (WithInitial (ElementaryUnder n))) : SSet.{u}) ⟶ deltaOpNerve.{u} :=
  uliftFunctor.map (nerveMap (elementaryCone n))

/-- `π : M → N(Δᵒᵖ)` is a *generalized non-symmetric ∞-operad*: an inner fibration
with (i) coCartesian lifts of inert edges, (ii) coCartesian diagrams over
`p_{[n]}|G_{[n]/}` extend to coCartesian cones over `p_{[n]}`, (iii) such cones are
`π`-limits.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.4.1.
Catalogue: ht-def-generalized-non-symmetric-operad. -/
def IsGeneralizedNonSymmetricOperad (π : M ⟶ deltaOpNerve.{u}) : Prop :=
  innerFibrations π ∧
  (∀ (x : M _⦋0⦌) (g : deltaOpNerve.{u} _⦋1⦌), IsInertDeltaOpEdge g →
    deltaOpNerve.δ 1 g = π.app _ x →
    ∃ e : M _⦋1⦌, M.δ 1 e = x ∧ π.app _ e = g ∧ IsCocartesianEdge π e) ∧
  (∀ (n : ℕ) (d : (uliftFunctor.obj (nerve (ElementaryUnder n)) : SSet.{u}) ⟶ M),
    d ≫ π = uliftFunctor.map (nerveMap WithInitial.incl) ≫ elementaryConeNerve n →
    (∀ e, IsCocartesianEdge π (d.app _ e)) →
      ∃ c, uliftFunctor.map (nerveMap WithInitial.incl) ≫ c = d ∧
        c ≫ π = elementaryConeNerve n ∧ ∀ e, IsCocartesianEdge π (c.app _ e)) ∧
  ∀ (n : ℕ)
    (c : (uliftFunctor.obj (nerve (WithInitial (ElementaryUnder n))) : SSet.{u}) ⟶ M),
    c ≫ π = elementaryConeNerve n → (∀ e, IsCocartesianEdge π (c.app _ e)) →
      IsRelativeLimitCone π c

/-- A *morphism of generalized non-symmetric ∞-operads* (an `M`-algebra in `N`): `φ`
over `Δᵒᵖ` carrying coCartesian edges over inert edges to coCartesian edges.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.4.2.
Catalogue: ht-def-morphism-of-generalized-operads. -/
def IsGeneralizedOperadMap (π : M ⟶ deltaOpNerve.{u}) (ρ : N ⟶ deltaOpNerve.{u})
    (φ : M ⟶ N) : Prop :=
  φ ≫ ρ = π ∧ ∀ e, IsPlanarInertEdge π e → IsCocartesianEdge ρ (φ.app _ e)

/-- An edge of `π : M → N(Δᵒᵖ)` is *active* if it lies over an active map (inert edges are
`SSet.IsPlanarInertEdge`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.15.
Catalogue: ht-def-inert-and-active-morphisms-in-a-generalized-non-symmetric-op. -/
def IsPlanarActiveEdge (π : M ⟶ deltaOpNerve.{u}) (e : M _⦋1⦌) : Prop :=
  SimplexCategory.IsActive (π.app _ e).down.hom.unop

/-- A *fibration of generalized non-symmetric ∞-operads*: a morphism that is a
categorical fibration.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.19.
Catalogue: ht-def-fibration-and-cocartesian-fibration-of-generalized-non-symme. -/
def IsGeneralizedOperadFibration (π : M ⟶ deltaOpNerve.{u}) (ρ : N ⟶ deltaOpNerve.{u})
    (φ : M ⟶ N) : Prop :=
  IsGeneralizedOperadMap π ρ φ ∧ joyalFibrations φ

/-- A *coCartesian fibration of generalized non-symmetric ∞-operads*.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.19.
Catalogue: ht-def-fibration-and-cocartesian-fibration-of-generalized-non-symme. -/
def IsGeneralizedOperadCocartesianFibration (π : M ⟶ deltaOpNerve.{u})
    (ρ : N ⟶ deltaOpNerve.{u}) (φ : M ⟶ N) : Prop :=
  IsGeneralizedOperadMap π ρ φ ∧ IsCocartesianFibration φ

/-- A *double ∞-category*: a generalized non-symmetric ∞-operad that is a coCartesian fibration.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.4.3.
Catalogue: ht-def-double-category-2. -/
def IsDoubleInfinityCategory (π : M ⟶ deltaOpNerve.{u}) : Prop :=
  IsGeneralizedNonSymmetricOperad π ∧ IsCocartesianFibration π

/-- The inclusion `N(Δᵒᵖ_int) ⟶ N(Δᵒᵖ)`. `Δᵒᵖ_int = InertOp` is the wide subcategory of
`Δᵒᵖ` on the opposites of `SimplexCategory.inert` (`j ↦ c + j`; Definition 2.3.1).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.4.1.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, p. 30, prose.
Catalogue: ht-def-the-trivial-generalized-non-symmetric-operad-mtriv-over-m. -/
def inertDeltaOpInclusion : (uliftFunctor.obj (nerve InertOp) : SSet.{u}) ⟶ deltaOpNerve.{u} :=
  uliftFunctor.map (nerveMap (wideSubcategoryInclusion _))

/-- `M_triv = M ×_{Δᵒᵖ} Δᵒᵖ_int`; `τ_M : M_triv → M` is `trivialGeneralizedOperadι`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.4.1.
Catalogue: ht-def-the-trivial-generalized-non-symmetric-operad-mtriv-over-m. -/
abbrev trivialGeneralizedOperad (π : M ⟶ deltaOpNerve.{u}) : SSet.{u} :=
  pullback π inertDeltaOpInclusion

/-- `τ_M : M_triv → M`, the projection of the pullback `M ×_{Δᵒᵖ} Δᵒᵖ_int` to `M`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.4.1.
Catalogue: ht-def-the-trivial-generalized-non-symmetric-operad-mtriv-over-m. -/
def trivialGeneralizedOperadι (π : M ⟶ deltaOpNerve.{u}) : trivialGeneralizedOperad π ⟶ M :=
  pullback.fst π inertDeltaOpInclusion

/-- The structure map `M_triv → Δᵒᵖ_int ⊆ Δᵒᵖ` of the trivial generalized operad
over `M`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.4.1.
Catalogue: ht-def-the-trivial-generalized-non-symmetric-operad-mtriv-over-m. -/
def trivialGeneralizedOperadProj (π : M ⟶ deltaOpNerve.{u}) :
    trivialGeneralizedOperad π ⟶ deltaOpNerve.{u} :=
  pullback.snd _ _ ≫ inertDeltaOpInclusion

/-- A *`C`-family of generalized non-symmetric ∞-operads*: a categorical fibration
`π : O → Δᵒᵖ × C` with (i) coCartesian lifts of inert edges in the fibres `O_c`,
(ii) coCartesian cones over `p_{[n]}` in `O_c` are `π`-limits, (iii) each
`O_c → Δᵒᵖ` is a generalized operad.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition A.3.1.
Catalogue: ht-def-c-family-of-generalized-non-symmetric-operads-correspondence. -/
def IsGeneralizedOperadFamily (π : O ⟶ deltaOpNerve.{u} ⊗ C) : Prop :=
  Quasicategory C ∧ joyalFibrations π ∧
  (∀ (x : O _⦋0⦌) (g : deltaOpNerve.{u} _⦋1⦌), IsInertDeltaOpEdge g →
    deltaOpNerve.δ 1 g = (π ≫ fst _ _).app _ x → ∃ e : O _⦋1⦌, O.δ 1 e = x ∧
      (π ≫ fst _ _).app _ e = g ∧
      (π ≫ snd _ _).app _ e = C.σ 0 ((π ≫ snd _ _).app _ x) ∧
      IsCocartesianEdge π e) ∧
  (∀ (n : ℕ) (y : C _⦋0⦌)
    (c : (uliftFunctor.obj (nerve (WithInitial (ElementaryUnder n))) : SSet.{u}) ⟶ O),
    c ≫ π = lift (elementaryConeNerve n) (const y) →
      (∀ e, IsCocartesianEdge π (c.app _ e)) → IsRelativeLimitCone π c) ∧
  ∀ y : C _⦋0⦌,
    IsGeneralizedNonSymmetricOperad
      (pullback.fst (π ≫ snd _ _) (const (X := Δ[0]) y) ≫ π ≫ fst _ _)

/-- A *`C`-family of non-symmetric ∞-operads*: a categorical fibration `π : O → Δᵒᵖ × C`
with (i) coCartesian lifts of inert edges in the fibres `O_c`, (ii) coCartesian lifts
`x → xᵢ` in `O_c` of the `ρⁱ` form a `π`-limit cone, (iii) each `O_c → Δᵒᵖ` is a
non-symmetric ∞-operad.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition A.3.1.
Catalogue: ht-def-c-family-of-generalized-non-symmetric-operads-correspondence. -/
def IsNonSymmetricOperadFamily (π : O ⟶ deltaOpNerve.{u} ⊗ C) : Prop :=
  Quasicategory C ∧ joyalFibrations π ∧
  (∀ (x : O _⦋0⦌) (g : deltaOpNerve.{u} _⦋1⦌), IsInertDeltaOpEdge g →
    deltaOpNerve.δ 1 g = (π ≫ fst _ _).app _ x → ∃ e : O _⦋1⦌, O.δ 1 e = x ∧
      (π ≫ fst _ _).app _ e = g ∧
      (π ≫ snd _ _).app _ e = C.σ 0 ((π ≫ snd _ _).app _ x) ∧
      IsCocartesianEdge π e) ∧
  (∀ (n : ℕ) (x : O _⦋0⦌) (e : Fin n → O _⦋1⦌), (π ≫ fst _ _).app _ x = deltaOpVertex n →
    (∀ i, O.δ 1 (e i) = x ∧ (π ≫ fst _ _).app _ (e i) = deltaOpRho n i ∧
      (π ≫ snd _ _).app _ (e i) = C.σ 0 ((π ≫ snd _ _).app _ x) ∧
      IsCocartesianEdge π (e i)) →
      IsDiscreteRelativeLimit π x e) ∧
  ∀ y : C _⦋0⦌,
    IsPlanarInfinityOperad (pullback.fst (π ≫ snd _ _) (const (X := Δ[0]) y) ≫ π ≫ fst _ _)

/-- A *correspondence* of generalized non-symmetric ∞-operads: a `Δ¹`-family.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition A.3.1.
Catalogue: ht-def-c-family-of-generalized-non-symmetric-operads-correspondence. -/
abbrev IsGeneralizedOperadCorrespondence (π : O ⟶ deltaOpNerve.{u} ⊗ Δ[1]) : Prop :=
  IsGeneralizedOperadFamily π

/-- The restriction `M_{[0]} → Δ¹` of a correspondence `π : M → Δᵒᵖ × Δ¹`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition A.3.2.
Catalogue: ht-def-correspondence-constant-over-0. -/
abbrev correspondenceZeroFibre (π : O ⟶ deltaOpNerve.{u} ⊗ Δ[1]) :
    pullback (π ≫ fst _ _) (const (X := Δ[0]) (deltaOpVertex 0)) ⟶ Δ[1] :=
  pullback.fst _ _ ≫ π ≫ snd _ _

/-- A correspondence `π : M → Δᵒᵖ × Δ¹` of generalized non-symmetric ∞-operads
(`IsGeneralizedOperadCorrespondence π`) is *constant over `[0]`*: `M_{[0]} → Δ¹` is a
coCartesian fibration whose associated functor `Δ¹ → Cat∞` is an equivalence, that functor
being read as the coCartesian transport `F` along `0 → 1` (HTT 5.2.1.1): some transport `F`
is a categorical equivalence. Not claimed: that transports along `0 → 1` are unique up to
equivalence, so that the choice of `F` does not matter.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition A.3.2.
Catalogue: ht-def-correspondence-constant-over-0. -/
def IsConstantOverZero (π : O ⟶ deltaOpNerve.{u} ⊗ Δ[1]) : Prop :=
  IsGeneralizedOperadCorrespondence π ∧
  IsCocartesianFibration (correspondenceZeroFibre π) ∧
  ∃ (F : fiber (correspondenceZeroFibre π) (stdSimplex.obj₀Equiv.symm 0) ⟶
      fiber (correspondenceZeroFibre π) (stdSimplex.obj₀Equiv.symm 1)) (H : _ ⊗ Δ[1] ⟶ _),
    IsCocartesianTransportOver (correspondenceZeroFibre π) (yonedaEquiv (𝟙 Δ[1]))
      (pullback.fst _ _) (F ≫ pullback.fst _ _) H ∧ IsWeakCategoricalEquivalence F

/-- `[n] ↦ S^{n+1}`, faces projections and degeneracies diagonals (`N` of the chaotic
category). This is the presheaf that classifies `Δ_Sᵒᵖ`, not `Δ_Sᵒᵖ` itself: the printed
category is `OperatorsOn S = (sequences S).Elements`, over `Δᵒᵖ` by `CategoryOfElements.π`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, p. 15, prose.
Catalogue: ht-con-s-op-the-double-category-of-operators-on-a-set-s-with-trivia. -/
def sequences (S : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → S
  map f := ↾fun x => x ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Δ_Sᵒᵖ`: sequences `(X₀, …, Xₙ)` in `S`, one morphism `(Xᵢ) → (X_{φ(j)})` per
`φ : [m] → [n]`; its functor to `Δᵒᵖ` is `CategoryOfElements.π (sequences S)`. An arrow
`(n, x) ⟶ (m, y)` is a `φ : [m] → [n]` with `x ∘ φ = y`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, p. 15, prose.
Catalogue: ht-con-s-op-the-double-category-of-operators-on-a-set-s-with-trivia. -/
abbrev OperatorsOn (S : Type u) : Type u := (sequences S).Elements

/-- The relative exponential `q_*(V × S) → B` (HTT 3.2.2.13): a `k`-simplex is
`b ∈ B_k` with a map `Δ^k ×_B V → S`, recorded on `(f, v)` (`f : [m] → [k]`,
`v ∈ V_m`) as `some` iff `f^*b = q(v)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, p. 17, prose.
Catalogue: ht-con-s-op-for-s-a-space-the-generalized-virtual-double-category-o. -/
abbrev relativeExponential {V B : SSet.{u}} (q : V ⟶ B) (S : SSet.{u}) : SSet.{u} where
  obj k := {x : B.obj k × ((m : SimplexCategoryᵒᵖ) → (m.unop ⟶ k.unop) → V.obj m →
      Option (S.obj m) : Type u) //
    (∀ m f v, (x.2 m f v).isSome ↔ B.map f.op x.1 = q.app m v) ∧
    ∀ m m' (θ : m ⟶ m') f v s, x.2 m f v = some s →
      x.2 m' (θ.unop ≫ f) (V.map θ v) = some (S.map θ s)}
  map θ := ↾fun x => ⟨(B.map θ x.1.1, fun m f v => x.1.2 m (f ≫ θ.unop) v),
    fun m f v => (x.2.1 m (f ≫ θ.unop) v).trans (by simp),
    fun m m' θ' f v s h => by simpa using x.2.2 m m' θ' (f ≫ θ.unop) v s h⟩
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- `Δ_Sᵒᵖ → Δᵒᵖ` for a (Kan) simplicial set `S`: `q_*(V × S)` for the right fibration
`q : N((el [n] ↦ {0,…,n})ᵒᵖ) → N(Δᵒᵖ)`; it classifies `[n] ↦ S^{n+1}`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, p. 17, prose.
Catalogue: ht-con-s-op-for-s-a-space-the-generalized-virtual-double-category-o. -/
def operatorsOnSpace (S : SSet.{u}) :
    relativeExponential (uliftFunctor.map (nerveMap (CategoryOfElements.π
      (forget SimplexCategory)).op) :
        (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{u}) ⟶
          deltaOpNerve.{u}) S ⟶ deltaOpNerve.{u} where
  app _ := ↾fun x => x.1.1
  naturality _ _ _ := rfl

end SSet
