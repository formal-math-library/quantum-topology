/-
Decorated defect bordisms and decorated surfaces.
-/
import Canon.AlgebraicTopology.TQFT.Defect.GrayCategory
import Canon.Lemmas.TQFT.Defect.FoldingMap

/-!
# Decorated defect bordisms

For defect data `D` a decoration labels the strata of an admissible stratified bordism so that
the labels of the surfaces around each surface and each line are those prescribed by `D`.

## Main definitions

* `OrientedStratified.Stratification.sourceTarget`: the map `m₂` of an admissible stratification.
* `OrientedStratified.Stratification.foldingMap`: the map `m₁`.
* `OrientedStratified.Stratification.IsMorphism`: morphisms of stratified manifolds with boundary.
* `DefectData₃.Decoration`: labels of the strata of a bordism compatible with `D`.
* `DefectData₃.DecoratedBordism`, with `IsMorphism` and `Equiv`.
* `DefectData₃.DecoratedSurface`: a surface with a decoration of its cylinder, and the labels
  `DecoratedSurface.label` that this puts on the strata of the surface.
-/

open Set Filter Topology TopologicalSpace SignedModel OrientedStratified
open scoped ContDiff

noncomputable section

universe u

namespace OrientedStratified.Stratification

variable {X : Type u} [TopologicalSpace X] {S : Stratification halfSpace 3 X}

/-- The map `m₂`: a surface stratum with a sign goes to the pair of its source and its target for
the orientation of the surface times that sign.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.12
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.12
Convention: the sides are read in wall charts, which flatten the surface preserving orientation; the pair is unique by `existsUnique_sourceTarget`, so the choice does not matter. -/
def sourceTarget (hS : S.IsAdmissible) (p : S.strataOfDim 2 × ℤˣ) :
    S.strataOfDim 3 × S.strataOfDim 3 :=
  Classical.choose (p := fun r : S.strataOfDim 3 × S.strataOfDim 3 =>
    S.IsSourceTarget p.2 p.1 r.1 r.2) (existsUnique_sourceTarget hS p).exists

theorem isSourceTarget_sourceTarget (hS : S.IsAdmissible) (p : S.strataOfDim 2 × ℤˣ) :
    S.IsSourceTarget p.2 p.1 (sourceTarget hS p).1 (sourceTarget hS p).2 :=
  (existsUnique_sourceTarget hS p).exists.choose_spec

theorem sourceTarget_eq_iff (hS : S.IsAdmissible) (p : S.strataOfDim 2 × ℤˣ)
    (r : S.strataOfDim 3 × S.strataOfDim 3) :
    sourceTarget hS p = r ↔ S.IsSourceTarget p.2 p.1 r.1 r.2 :=
  ⟨fun h => h ▸ isSourceTarget_sourceTarget hS p,
    fun h => (existsUnique_sourceTarget hS p).unique (isSourceTarget_sourceTarget hS p) h⟩

theorem sourceTarget_neg (hS : S.IsAdmissible) (T : S.strataOfDim 2) (σ : ℤˣ) :
    sourceTarget hS (T, -σ) = (sourceTarget hS (T, σ)).swap :=
  (sourceTarget_eq_iff hS _ _).2
    (isSourceTarget_neg_iff.2 (isSourceTarget_sourceTarget hS (T, σ)))

/-- The map `m₁`: a line stratum goes to the bulk stratum around it if it meets no surface, and
otherwise to the cyclic list of the signed surfaces that a small positive loop around it crosses.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.12
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.12
Convention: the loop is read in a star chart and turns right-handedly about the oriented line; cyclic lists of all lengths form one type, and the empty one never occurs; the value is unique by `existsUnique_folding`, so the choice does not matter. -/
def foldingMap (hS : S.IsAdmissible) (s : S.strataOfDim 1) :
    S.strataOfDim 3 ⊕ Cycle (S.strataOfDim 2 × ℤˣ) :=
  Classical.choose (p := fun w : S.strataOfDim 3 ⊕ Cycle (S.strataOfDim 2 × ℤˣ) =>
    S.IsFolding s (w.map Subtype.val (Cycle.map (Prod.map Subtype.val id))))
    (existsUnique_folding hS s).exists

theorem isFolding_foldingMap (hS : S.IsAdmissible) (s : S.strataOfDim 1) :
    S.IsFolding s ((foldingMap hS s).map Subtype.val (Cycle.map (Prod.map Subtype.val id))) :=
  (existsUnique_folding hS s).exists.choose_spec

theorem foldingMap_eq_iff (hS : S.IsAdmissible) (s : S.strataOfDim 1)
    (w : S.strataOfDim 3 ⊕ Cycle (S.strataOfDim 2 × ℤˣ)) :
    foldingMap hS s = w ↔
      S.IsFolding s (w.map Subtype.val (Cycle.map (Prod.map Subtype.val id))) :=
  ⟨fun h => h ▸ isFolding_foldingMap hS s,
    fun h => (existsUnique_folding hS s).unique (isFolding_foldingMap hS s) h⟩

/-- Near `x` the map `f` sends strata into strata of the same dimension, smoothly and without
reversing orientations, also along the boundary. -/
def IsSmoothMapAt {n n' : ℕ} {Y : Type u} [TopologicalSpace Y] (S : Stratification halfSpace n X)
    (S' : Stratification halfSpace n' Y) (f : X → Y) (x : X) : Prop :=
  ∀ j (hx : x ∈ S.stratum j), ∃ hfx : f x ∈ S'.stratum j, ∀ c ∈ (S.strataAtlas j).charts,
    ∀ c' ∈ (S'.strataAtlas j).charts, ⟨x, hx⟩ ∈ c.source → ⟨f x, hfx⟩ ∈ c'.source →
      ∃ g : (Fin j → ℝ) → Fin j → ℝ, ContDiffAt ℝ ∞ g (c ⟨x, hx⟩).2 ∧
        (∀ᶠ y in 𝓝 (⟨x, hx⟩ : S.stratum j), ∀ hy : f y.1 ∈ S'.stratum j,
          g (c y).2 = (c' ⟨f y, hy⟩).2) ∧
        0 ≤ sign ((c ⟨x, hx⟩).1 * (c' ⟨f x, hfx⟩).1) * (fderiv ℝ g (c ⟨x, hx⟩).2).det ∧
        ∀ k, (hk : k + 1 = j) → x ∉ S.interior →
          0 ≤ sign ((c ⟨x, hx⟩).1 * (c' ⟨f x, hfx⟩).1) *
            ((LinearMap.toMatrix' (fderiv ℝ g (c ⟨x, hx⟩).2).toLinearMap).submatrix
              (fun i : Fin k => Fin.cast hk i.castSucc) fun i => Fin.cast hk i.castSucc).det

/-- A morphism of stratified manifolds with boundary: a continuous map that sends boundary to
boundary, is on each stratum a smooth orientation-preserving map into the strata of the same
dimension, and restricts on the boundary to such a map of the boundary strata.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
Convention: as the constant map in the source's example of a morphism shows, a smooth map between strata preserves orientation when its Jacobian is nowhere negative in positive frames; boundaries are oriented by the outward vector. -/
def IsMorphism {n n' : ℕ} {Y : Type u} [TopologicalSpace Y] (S : Stratification halfSpace n X)
    (S' : Stratification halfSpace n' Y) (f : X → Y) : Prop :=
  Continuous f ∧ MapsTo f S.interiorᶜ S'.interiorᶜ ∧ ∀ x, S.IsSmoothMapAt S' f x

end OrientedStratified.Stratification

namespace DefectData₃

open OrientedStratified.Stratification

variable (D : DefectData₃.{u})

/-- A decoration by `D` of a bordism `W` of admissible stratified surfaces, the triple of maps
that turns `W` into a decorated bordism: a label in `Dⱼ` for each `j`-stratum of `W`, such that
the source and the target of a surface carry the source and the target of its label and the
folding of a line carries the folding of its label.  The bordism together with its decoration is
`DefectData₃.DecoratedBordism`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13
Convention: only the maps `ℓⱼ` with their two conditions, the decorated bordism being `DecoratedBordism`; admissibility (no point strata, standard charts, bulk oriented as the manifold) is what the category of admissible bordisms asks of `W`; it is taken as a proof about `W`. -/
structure Decoration {M N : Closed.{u} 2} (W : Bord M N) (hS : W.strat.IsAdmissible) where
  /-- The labels `ℓ₃` of the bulk strata. -/
  bulk : W.strat.strataOfDim 3 → D.D3
  /-- The labels `ℓ₂` of the surface strata. -/
  surface : W.strat.strataOfDim 2 → D.D2
  /-- The labels `ℓ₁` of the line strata. -/
  line : W.strat.strataOfDim 1 → D.D1
  source_target : ∀ T, Prod.map bulk bulk (sourceTarget hS (T, 1)) =
    (D.source (surface T), D.target (surface T))
  fold_line : ∀ s, D.fold (line s) =
    (foldingMap hS s).map bulk (Cycle.map (Prod.map surface id))

/-- A `D`-decorated bordism: a stratified bordism between stratified surfaces that is admissible
(no point strata, standard charts at lines and surfaces, bulk oriented as the manifold), with a
decoration by `D`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.14
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13
Convention: the admissibility of the two ends is asked of decorated surfaces and is no condition on the bordism. -/
structure DecoratedBordism (M N : Closed.{u} 2) extends Bord M N where
  admissible : strat.IsAdmissible
  decoration : D.Decoration toBord admissible

variable {D}

/-- The map `f` sends each stratum to strata with the same label. -/
def Decoration.Agree {M N M' N' : Closed.{u} 2} {W : Bord M N} {W' : Bord M' N'}
    {hS : W.strat.IsAdmissible} {hS' : W'.strat.IsAdmissible} (ℓ : D.Decoration W hS)
    (ℓ' : D.Decoration W' hS') (f : W.carrier → W'.carrier) : Prop :=
  (∀ (T : W.strat.strataOfDim 3) (T' : W'.strat.strataOfDim 3), (∃ x ∈ T.1, f x ∈ T'.1) →
      ℓ.bulk T = ℓ'.bulk T') ∧
    (∀ (T : W.strat.strataOfDim 2) (T' : W'.strat.strataOfDim 2), (∃ x ∈ T.1, f x ∈ T'.1) →
      ℓ.surface T = ℓ'.surface T') ∧
    ∀ (T : W.strat.strataOfDim 1) (T' : W'.strat.strataOfDim 1), (∃ x ∈ T.1, f x ∈ T'.1) →
      ℓ.line T = ℓ'.line T'

namespace DecoratedBordism

variable {M N M' N' : Closed.{u} 2}

/-- A morphism of decorated bordisms: a morphism of the underlying stratified bordisms that
sends every stratum into strata with the same label.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.14
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13 -/
def IsMorphism (W : D.DecoratedBordism M N) (W' : D.DecoratedBordism M' N')
    (f : W.carrier → W'.carrier) : Prop :=
  W.strat.IsMorphism W'.strat f ∧ W.decoration.Agree W'.decoration f

/-- Two decorated bordisms with the same ends are equivalent when an isomorphism of stratified
bordisms between them that respects the parametrisations of the boundary keeps all labels.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.14
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13
Convention: as for stratified bordisms, respecting the parametrisations is equality of the germs of the collars. -/
def Equiv (W W' : D.DecoratedBordism M N) : Prop :=
  ∃ h : W.carrier ≃ₜ W'.carrier, (∀ x, W.strat.IsIsoAt W'.strat h x) ∧
    W.decoration.Agree W'.decoration h ∧
    ∃ δ : ℝ, 0 < δ ∧
      (∀ p : M.carrier × (Ici 0 : Set ℝ),
        (p.2 : ℝ) < δ → h (W.inCollar.toFun p) = W'.inCollar.toFun p) ∧
      ∀ p : N.carrier × (Ici 0 : Set ℝ),
        (p.2 : ℝ) < δ → h (W.outCollar.toFun p) = W'.outCollar.toFun p

end DecoratedBordism

variable (D)

/-- A `D`-decorated surface: a stratified surface whose point strata have star disc charts,
together with the structure of a `D`-decorated bordism on its cylinder with the interval.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13
Convention: a stratum of the cylinder is oriented by a frame of the stratum of the surface followed by the upward direction. -/
structure DecoratedSurface where
  /-- The stratified surface. -/
  surface : Closed.{u} 2
  hasStarDiscs : surface.HasStarDiscs
  admissible : (Bord.cylinder surface).strat.IsAdmissible
  /-- The decoration of the cylinder. -/
  decoration : D.Decoration (Bord.cylinder surface) admissible

variable {D}

/-- The decorated bordism on the cylinder of a decorated surface. -/
def DecoratedSurface.cylinder (A : D.DecoratedSurface) : D.DecoratedBordism A.surface A.surface :=
  { Bord.cylinder A.surface with
    admissible := A.admissible
    decoration := A.decoration }

/-- The label of a stratum of a decorated surface: the one carried by its product with the
interval, one dimension higher; the labels of the three dimensions form one family indexed by the
dimension. -/
def DecoratedSurface.label (A : D.DecoratedSurface) :
    ∀ j, A.surface.strat.strataOfDim j → D.labels (j + 1)
  | 0, T => A.decoration.line ⟨_, Cylinder.prod_mem_strataOfDim A.surface.toMfd T.2⟩
  | 1, T => A.decoration.surface ⟨_, Cylinder.prod_mem_strataOfDim A.surface.toMfd T.2⟩
  | 2, T => A.decoration.bulk ⟨_, Cylinder.prod_mem_strataOfDim A.surface.toMfd T.2⟩
  | j + 3, T => absurd T.2 fun ⟨x, hx, _⟩ => by
      rw [Stratification.stratum_eq_empty _ (by omega : 2 < j + 3)] at hx
      exact hx

end DefectData₃
