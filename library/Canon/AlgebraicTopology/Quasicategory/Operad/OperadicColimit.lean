import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Free
import Canon.AlgebraicTopology.Quasicategory.Operad.TensK
import Canon.AlgebraicTopology.Quasicategory.Operad.Generalized

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace SSet

variable {K X C O M : SSet.{u}}

/-- The base inclusion `K → K▷`.
See more: Lurie, Higher Algebra, Definition 3.1.1.2 (first part).
Catalogue: ht-con-slice-categories-o-p-and-o-act-p-associated-to-a-diagram-int. -/
abbrev coneIncl (K : SSet.{u}) : K ⟶ rightCone K := rightConeIncl.app K

/-- The cone point `Δ⁰ → K▷`.
See more: Lurie, Higher Algebra, Definition 3.1.1.2 (first part).
Catalogue: ht-con-slice-categories-o-p-and-o-act-p-associated-to-a-diagram-int. -/
abbrev conePt (K : SSet.{u}) : Δ[0] ⟶ rightCone K := rightConePoint.app K

/-- `O_{d/} = O ×_{O^⊗} O^⊗_{d/}` for `d : K → O^⊗`, `r : O^⊗ → N(Fin∗)`: cocones `K▷ → O^⊗` under
`d` with cone point over `⟨1⟩`, `Fun(K▷, O^⊗) ×_{Fun(K, O^⊗) × Fun(Δ⁰, N(Fin∗))} {(d, ⟨1⟩)}`.
See more: Lurie, Higher Algebra, Definition 3.1.1.2 (first part).
Catalogue: ht-con-slice-categories-o-p-and-o-act-p-associated-to-a-diagram-int. -/
abbrev operadUnderSlice (r : X ⟶ finPointedNerve.{u}) (d : K ⟶ X) : SSet.{u} :=
  pullback (lift ((pre (coneIncl K)).app X) ((pre (conePt K)).app X ≫ (ihom Δ[0]).map r))
    (lift (curry (fst K Δ[0] ≫ d))
      (curry (const (finStarVertex.{u} 1) : Δ[0] ⊗ Δ[0] ⟶ finPointedNerve.{u})))

/-- `O^act_{d/} = O_act ×_{O^⊗_act} (O^⊗_act)_{d/}` for `d : K → O^⊗_act`: `O_{d/}` computed in
`O^⊗_act` (the full subcategory of `O_{d/}` on the active cocones).
See more: Lurie, Higher Algebra, Definition 3.1.1.2 (first part).
Catalogue: ht-con-slice-categories-o-p-and-o-act-p-associated-to-a-diagram-int. -/
abbrev activeOperadUnderSlice (pO : O ⟶ finPointedNerve.{u})
    (d : K ⟶ (activeSubcategory pO : SSet.{u})) : SSet.{u} :=
  operadUnderSlice ((activeSubcategory pO).ι ≫ pO) d

/-- `T : C^⊗_act → C^⊗_act` is `• ⊕ C` (HA Remark 2.2.4.6): inert transformations
`T → id`, `T → C` with components at `X` over `⟨m + n⟩ → ⟨m⟩`, `⟨m + n⟩ → ⟨n⟩` (`X` over `⟨m⟩`,
`C` over `⟨n⟩`).
See more: Lurie, Higher Algebra, Definition 3.1.1.2 (operadic q-colimit diagram).
Catalogue: ht-def-operadic-colimit-diagram-3. -/
def IsConcatWith (r : C ⟶ finPointedNerve.{u}) (c : C _⦋0⦌)
    (T : (activeSubcategory r : SSet.{u}) ⟶ activeSubcategory r) : Prop :=
  ∃ πl πr : (activeSubcategory r : SSet.{u}) ⊗ Δ[1] ⟶ C,
    ι₀ ≫ πl = T ≫ (activeSubcategory r).ι ∧ ι₀ ≫ πr = T ≫ (activeSubcategory r).ι ∧
    ι₁ ≫ πl = (activeSubcategory r).ι ∧ ι₁ ≫ πr = const c ∧ ∀ x, ∃ m n : ℕ,
      r.app _ ((activeSubcategory r).ι.app _ x) = finStarVertex m ∧ r.app _ c = finStarVertex n ∧
      IsInertOver r (natTransComponent πl x) ∧ IsInertOver r (natTransComponent πr x) ∧
      r.app _ (natTransComponent πl x) = finStarEdge (FinPointed.collapseLeft m n) ∧
      r.app _ (natTransComponent πr x) = finStarEdge (FinPointed.collapseRight m n)

/-- `p : K▷ → C^⊗_act` is an *operadic `q`-colimit diagram*: `(• ⊕ C) ∘ p` is a weak operadic
`q`-colimit diagram (`IsWeakOperadicColimit`) for every `C ∈ C^⊗` and every `• ⊕ C`.
See more: Lurie, Higher Algebra, Definition 3.1.1.2 (operadic q-colimit diagram).
Catalogue: ht-def-operadic-colimit-diagram-3. -/
def IsOperadicColimitDiagram (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (p : rightCone K ⟶ (activeSubcategory (q ≫ pO) : SSet.{u})) : Prop :=
  ∀ (c : C _⦋0⦌) (T : (activeSubcategory (q ≫ pO) : SSet.{u}) ⟶ activeSubcategory (q ≫ pO)),
    IsConcatWith (q ≫ pO) c T → IsWeakOperadicColimit pO q (p ≫ T)

/-- `G : C_X → C_Y` is `⊗_f(C₁, …, •, …, Cₙ)` (`•` in place `i`) for `f ∈ Mul_O(…, Y)`: a
transformation `H` over `f` with `q`-coCartesian components from `T : C_X → C^⊗` to `G`, and inert
transformations over `ρʲ` from `T` to the constant `Cⱼ` (`j ≠ i`) and to `C_X ⊆ C^⊗` (`j = i`).
See more: Lurie, Higher Algebra, Definition 3.1.1.18.
Catalogue: ht-def-compatibility-of-a-monoidal-operadic-structure-with-k-indexe. -/
def IsPartialTensorFunctor (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) (f : O _⦋1⦌) {n : ℕ}
    (i : Fin n) (c : Fin n → C _⦋0⦌) {x y : O _⦋0⦌} (G : fiber q x ⟶ fiber q y) : Prop :=
  IsMultimorphism pO f ∧ pO.app _ (O.δ 1 f) = finStarVertex n ∧
    ∃ (H : fiber q x ⊗ Δ[1] ⟶ C) (π : Fin n → (fiber q x ⊗ Δ[1] ⟶ C)),
      H ≫ q = snd _ _ ≫ yonedaEquiv.symm f ∧ ι₁ ≫ H = G ≫ pullback.fst _ _ ∧
      (∀ v, IsCocartesianEdge q (natTransComponent H v)) ∧ ∀ j, ι₀ ≫ π j = ι₀ ≫ H ∧
        ι₁ ≫ π j = (if j = i then pullback.fst _ _ else const (c j)) ∧ ∀ v,
          IsInertOver (q ≫ pO) (natTransComponent (π j) v) ∧
          pO.app _ (q.app _ (natTransComponent (π j) v)) = finStarEdge (FinPointed.proj n j)

/-- `q : C^⊗ → O^⊗` is *compatible with `K`-indexed colimits*: (1) every `C_X` (`X ∈ O`) has
`K`-indexed colimits; (2) every `⊗_f` preserves them separately in each variable.
Regime, not asked here: `pO` an ∞-operad, `q` a coCartesian fibration of ∞-operads (HA 2.1.2.13).
Outside it clause (2) may hold vacuously. Every user carries the regime; the statements of
HA 3.1.1.20 and 3.1.1.21(1) carry it.
See more: Lurie, Higher Algebra, Definition 3.1.1.18.
Catalogue: ht-def-compatibility-of-a-monoidal-operadic-structure-with-k-indexe. -/
def IsCompatibleWithColimitsOfShape (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) (K : SSet.{u}) :
    Prop :=
  (∀ X : O _⦋0⦌, pO.app _ X = finStarVertex 1 →
    ∀ d : K ⟶ fiber q X, ∃ c : (coconeSpace d) _⦋0⦌, IsColimitCocone c) ∧
  ∀ (f : O _⦋1⦌) (n : ℕ) (i : Fin n) (c : Fin n → C _⦋0⦌) (x y : O _⦋0⦌)
    (G : fiber q x ⟶ fiber q y), IsPartialTensorFunctor pO q f i c G →
      ∀ (d : K ⟶ fiber q x) (cc : (coconeSpace d) _⦋0⦌), IsColimitCocone cc → MapsToColimit G cc

/-- `q` is *compatible with `𝒦`-indexed colimits* (filtered, sifted, coproducts, `κ`-small for the
corresponding `𝒦`): compatible with `K`-indexed colimits for every `K ∈ 𝒦`.
Regime, not asked here: `pO` an ∞-operad, `q` a coCartesian fibration of ∞-operads (HA 2.1.2.13).
Outside it clause (2) may hold vacuously. Every user carries the regime; the statements of
HA 3.1.1.20 and 3.1.1.21(1) carry it.
See more: Lurie, Higher Algebra, Variant 3.1.1.19.
Catalogue: ht-def-compatibility-of-a-monoidal-operadic-structure-with-filtered. -/
def IsCompatibleWithColimits (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) (𝒦 : Set SSet.{u}) :
    Prop :=
  ∀ K ∈ 𝒦, IsCompatibleWithColimitsOfShape pO q K

/-- A *correspondence of ∞-operads*: a `Δ¹`-family of ∞-operads `p : M^⊗ → N(Fin∗) × Δ¹` in the
sense of HA 2.3.2.10, i.e. `IsCFamilyOfOperads` at `C = Δ¹` with the factors swapped.
See more: Lurie, Higher Algebra, Definition 3.1.2.1.
See more: Lurie, Higher Algebra, Definition 6.3.1.1.
Catalogue: ht-def-correspondence-of-infinity-operads. -/
def IsOperadCorrespondence (p : M ⟶ finPointedNerve.{u} ⊗ Δ[1]) : Prop :=
  IsCFamilyOfOperads (p ≫ (β_ _ _).hom)

/-- The ends `A^⊗ = M^⊗ ×_{Δ¹} {0}` (`i = 0`) and `B^⊗ = M^⊗ ×_{Δ¹} {1}` of a correspondence.
See more: Lurie, Higher Algebra, Definition 3.1.2.1.
See more: Lurie, Higher Algebra, Definition 6.3.1.1.
Catalogue: ht-def-correspondence-of-infinity-operads. -/
abbrev operadCorrespondenceEnd (p : M ⟶ finPointedNerve.{u} ⊗ Δ[1]) (i : Fin 2) : SSet.{u} :=
  fiber (p ≫ snd _ _) (stdSimplex.obj₀Equiv.symm i)

/-- `k : K▷ → M^⊗_act` is a cone over `B` with base in `A^⊗` (cone point `B`, active edges,
`K` over `0 ∈ Δ¹`): a map `K → (M^⊗_act)_{/B} ×_{M^⊗} A^⊗` by the join–slice adjunction.
See more: Lurie, Higher Algebra, Definition 3.1.2.2.
Catalogue: ht-def-operadic-left-kan-extension-2. -/
def IsSourceCone (p : M ⟶ finPointedNerve.{u} ⊗ Δ[1]) (B : M _⦋0⦌) (k : rightCone K ⟶ M) : Prop :=
  conePt K ≫ k = const B ∧ (∀ e, IsActiveOver (p ≫ fst _ _) (k.app _ e)) ∧
    coneIncl K ≫ k ≫ p ≫ snd _ _ = const (stdSimplex.obj₀Equiv.symm 0)

/-- `F : M^⊗ → C^⊗` is an *operadic `q`-left Kan extension* of `F|A^⊗`: `F` is a map of generalized
∞-operads (over `N(Fin∗)`: `F ≫ q ≫ pO = p ≫ fst`; inert edges to inert edges), and for `B ∈ B^⊗`
and `K = (M^⊗_act)_{/B} ×_{M^⊗} A^⊗` (the universal source cone `k`), `F ∘ k : K▷ → C^⊗` lifts to
`C^⊗_act` as an operadic `q`-colimit diagram.
The first two conjuncts record the condition of HA Definition 3.1.2.2 that `F` be a map of
generalized ∞-operads (cf. HA Theorem 3.1.2.3(A)(a)); and in (∗) the lift `k'` is asserted
(`∃ k'`), so that a composite that does not land in `C^⊗_act` falsifies the predicate.
Not assumed here: `p` a correspondence of ∞-operads (`IsOperadCorrespondence`), `q` a
fibration of ∞-operads (`IsFibrationOfOperads`); every use carries them as hypotheses (as the
statements of HA Theorem 3.1.2.3 do).
See more: Lurie, Higher Algebra, Definition 3.1.2.2.
Catalogue: ht-def-operadic-left-kan-extension-2. -/
def IsOperadicLeftKanExtension (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (p : M ⟶ finPointedNerve.{u} ⊗ Δ[1]) (F : M ⟶ C) : Prop :=
  F ≫ q ≫ pO = p ≫ fst _ _ ∧
    (∀ e : M _⦋1⦌, IsInertOver (p ≫ fst _ _) e → IsInertOver (q ≫ pO) (F.app _ e)) ∧
  ∀ B : M _⦋0⦌, (p ≫ snd _ _).app _ B = stdSimplex.obj₀Equiv.symm 1 →
    ∀ (K : SSet.{u}) (k : rightCone K ⟶ M), IsSourceCone p B k →
      (∀ (K' : SSet.{u}) (k' : rightCone K' ⟶ M), IsSourceCone p B k' →
        ∃! g : K' ⟶ K, rightConeFunctor.map g ≫ k = k') →
      ∃ k' : rightCone K ⟶ (activeSubcategory (q ≫ pO) : SSet.{u}),
        k' ≫ (activeSubcategory (q ≫ pO)).ι = k ≫ F ∧ IsOperadicColimitDiagram pO q k'

end SSet
