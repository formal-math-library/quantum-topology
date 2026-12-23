import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.Topology.Homotopy.HomotopyGroup
import Canon.Lemmas.ComplementaryLemmas.TotTower.Obstruction
import Canon.Lemmas.ComplementaryLemmas.TotTower.PointedTower

noncomputable section

universe w₁ w v u u₁ v₁ u₂ v₂

open CategoryTheory Limits Opposite Simplicial ComplementaryLemmas
open SimplexCategory (Truncated)

namespace CategoryTheory

variable {M : Type u₁} [Category.{v₁} M] {W : Type u₂} [Category.{v₂} W]

namespace SimplicialObject

variable (T : M ⥤ W ⥤ M) (D : SimplexCategory ⥤ W) (k : ℕ) (X : SimplicialObject M)

/-- The `k`-skeleton `|X|_k = ∫^{[n] ∈ Δ_{≤k}} T(Xₙ, Dⁿ)` of the realization of a simplicial
object `X` of `M`, for a frame `D : Δ ⥤ W` and a tensoring `T : M × W → M`: the quotient of
`⊔_{n ≤ k} T(Xₙ, Dⁿ)` by the simplicial identifications among simplices of dimension `≤ k`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered.
Catalogue: ht-con-skeletal-filtration-2. -/
def skeletalRealization
    [HasCoend (functorTensorProductDiagram T ((truncation k).obj X) (Truncated.inclusion k ⋙ D))] :
    M :=
  functorTensorProduct T ((truncation k).obj X) (Truncated.inclusion k ⋙ D)

/-- The map `|X|_k ⟶ |X| = ∫^{[n]} T(Xₙ, Dⁿ)`, the identity on each `T(Xₙ, Dⁿ)`, `n ≤ k` (its
domain is the coend `skeletalRealization T D k X` unfolds to).
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered.
Catalogue: ht-con-skeletal-filtration-2. -/
def skeletalRealizationι
    [HasCoend (functorTensorProductDiagram T ((truncation k).obj X) (Truncated.inclusion k ⋙ D))]
    [HasCoend (functorTensorProductDiagram T X D)] :
    functorTensorProduct T ((truncation k).obj X) (Truncated.inclusion k ⋙ D) ⟶
      functorTensorProduct T X D :=
  coend.desc (fun j ↦ coend.ι (functorTensorProductDiagram T X D) ((Truncated.inclusion _).obj j))
    (fun _ _ g ↦ coend.condition (functorTensorProductDiagram T X D)
      ((Truncated.inclusion _).map g))

/-- The map `|X|_k ⟶ |X|_{k+1}` of the skeletal filtration, the identity on each `T(Xₙ, Dⁿ)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered.
Catalogue: ht-con-skeletal-filtration-2. -/
def skeletalRealizationMap
    [HasCoend (functorTensorProductDiagram T ((truncation k).obj X) (Truncated.inclusion k ⋙ D))]
    [HasCoend (functorTensorProductDiagram T ((truncation (k + 1)).obj X)
      (Truncated.inclusion (k + 1) ⋙ D))] :
    functorTensorProduct T ((truncation k).obj X) (Truncated.inclusion k ⋙ D) ⟶
      functorTensorProduct T ((truncation (k + 1)).obj X) (Truncated.inclusion (k + 1) ⋙ D) :=
  coend.desc (fun j ↦ coend.ι (functorTensorProductDiagram T ((truncation (k + 1)).obj X)
      (Truncated.inclusion (k + 1) ⋙ D)) ((Truncated.incl k (k + 1)).obj j))
    (fun _ _ g ↦ coend.condition (functorTensorProductDiagram T ((truncation (k + 1)).obj X)
      (Truncated.inclusion (k + 1) ⋙ D)) ((Truncated.incl k (k + 1)).map g))

end SimplicialObject

namespace CosimplicialObject

variable (P : Wᵒᵖ ⥤ M ⥤ M) (D : SimplexCategory ⥤ W) (k : ℕ) (Y : CosimplicialObject M)

/-- The `k`-th stage `Tot^k Y = ∫_{[n] ∈ Δ_{≤k}} P(Dⁿ, Yⁿ)` of the Tot tower of a cosimplicial
object `Y`, for a frame `D` and a cotensoring `P`: for spaces, the subspace of
`∏_{n ≤ k} map(Δⁿ, Yⁿ)` of families compatible with the cosimplicial operators of `Δ_{≤k}`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered (continued from p. 30).
Catalogue: ht-con-tot-tower-totalization-tower-of-a-cosimplicial-space. -/
def totalizationStage
    [HasEnd (functorCotensorProductDiagram P (Truncated.inclusion k ⋙ D)
      (Truncated.inclusion k ⋙ Y))] : M :=
  functorCotensorProduct P (Truncated.inclusion k ⋙ D) (Truncated.inclusion k ⋙ Y)

/-- The projection `Tot Y = ∫_{[n]} P(Dⁿ, Yⁿ) ⟶ Tot^k Y`, restricting a family to `n ≤ k`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered (continued from p. 30).
Catalogue: ht-con-tot-tower-totalization-tower-of-a-cosimplicial-space. -/
def totalizationStageπ
    [HasEnd (functorCotensorProductDiagram P (Truncated.inclusion k ⋙ D)
      (Truncated.inclusion k ⋙ Y))]
    [HasEnd (functorCotensorProductDiagram P D Y)] :
    functorCotensorProduct P D Y ⟶
      functorCotensorProduct P (Truncated.inclusion k ⋙ D) (Truncated.inclusion k ⋙ Y) :=
  end_.lift (fun j ↦ end_.π (functorCotensorProductDiagram P D Y) ((Truncated.inclusion _).obj j))
    (fun _ _ g ↦ end_.condition (functorCotensorProductDiagram P D Y)
      ((Truncated.inclusion _).map g))

/-- The map `Tot^{k+1} Y ⟶ Tot^k Y` of the Tot tower, restricting a family to `n ≤ k`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered (continued from p. 30).
Catalogue: ht-con-tot-tower-totalization-tower-of-a-cosimplicial-space. -/
def totalizationStageMap
    [HasEnd (functorCotensorProductDiagram P (Truncated.inclusion k ⋙ D)
      (Truncated.inclusion k ⋙ Y))]
    [HasEnd (functorCotensorProductDiagram P (Truncated.inclusion (k + 1) ⋙ D)
      (Truncated.inclusion (k + 1) ⋙ Y))] :
    functorCotensorProduct P (Truncated.inclusion (k + 1) ⋙ D) (Truncated.inclusion (k + 1) ⋙ Y) ⟶
      functorCotensorProduct P (Truncated.inclusion k ⋙ D) (Truncated.inclusion k ⋙ Y) :=
  end_.lift (fun j ↦ end_.π _ ((Truncated.incl k (k + 1)).obj j))
    (fun _ _ g ↦ end_.condition _ ((Truncated.incl k (k + 1)).map g))

/-- The corner `E₂^{0,0} = π⁰π₀Y = Ker(π₀Y⁰ ⇉ π₀Y¹)` of the Bousfield–Kan spectral sequence of a
cosimplicial space: the path components `σ` of `Y⁰` whose images under the cofaces `d⁰, d¹` agree.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered.
Catalogue: ht-con-bousfield-kan-spectral-sequence-2. -/
def pi0Equalizer (Y : CosimplicialObject TopCat.{u}) : Set (ZerothHomotopy (Y.obj ⦋0⦌)) :=
  {σ | ∀ x, ZerothHomotopy.mk x = σ →
    ZerothHomotopy.mk ((Y.δ (n := 0) 0).hom x) = ZerothHomotopy.mk ((Y.δ (n := 0) 1).hom x)}

/-- A point of a stage `Totᵐ Y` of the tower of total spaces that lies over a class
`σ ∈ Ker(π₀Y⁰ ⇉ π₀Y¹)`. The points of `Totᵐ Y` are families of maps `Δᵏ → Yᵏ`, `k ≤ m`, that agree
along the cofaces; nothing is asked about the codegeneracies.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.2, unnumbered. -/
structure StagePoint (Y : CosimplicialObject TopCat.{u}) (σ : Y.pi0Equalizer) where
  /-- The number `m` of the stage. -/
  stage : ℕ
  /-- The point of `Totᵐ Y`. -/
  point : TotFamily Y (stage + 1 : ℕ)
  /-- The point lies over the class `σ`. -/
  mk_point (z : stdSimplex ℝ (Fin 1)) :
    ZerothHomotopy.mk (point.1 ⟨0, Nat.cast_lt.2 stage.succ_pos⟩ z) = σ.1

variable {Y : CosimplicialObject TopCat.{u}} {σ : Y.pi0Equalizer} (p : Y.StagePoint σ)

/-- Bousfield's obstruction spectral sequence of a cosimplicial space `Y` at a class
`σ ∈ Ker(π₀Y⁰ ⇉ π₀Y¹)`: its term `E_{r+1}^{s,t}` for `t = s + n`, a group for `n ≥ 1` and a based
set for `n = 0`. No point of the total space of `Y` need be known: a point of `Totᵐ Y` over `σ`
gives the terms with `s + r ≤ m`. For the terms with `t = s - 1`, where the obstructions lie, see
`obstructions`.
Rezk's instance is `Yⁿ = map_{oper↓L}(FKₙ, E_E)`, `C̃ = FK_•` a cofibrant `A∞`-operad over `L`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.2 and §22.3, unnumbered.
Catalogue: ht-con-obstruction-spectral-sequence-for-maps-c-e-e-of-operads-over. -/
def ObstructionSpectralSequence (r s n : ℕ) (_ : s + r ≤ p.stage) :=
  PointedTower.page (totTower p.point) r s n

namespace ObstructionSpectralSequence

/-- The differential `d_{r+1} : E_{r+1}^{s,t} → E_{r+1}^{s+r+1,t+r}` for `t = s + n + 1`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered. -/
def differential (r s n : ℕ) (h : s + r + 1 + r ≤ p.stage)
    (x : ObstructionSpectralSequence p r s (n + 1) (by omega)) :
    ObstructionSpectralSequence p r (s + r + 1) n h :=
  PointedTower.differential (totTower p.point) r s n x

/-- The obstructions in `E_{r+1}^{m+1,m}`: the maps `∂Δᵐ⁺¹ → Yᵐ⁺¹` that belong to the points of
`Totᵐ Y` with the same image in `Totᵐ⁻ʳ Y` as the given one. Where the groups `π₁(Yˢ)` do not act
trivially, these maps need not form one class of a group: as Rezk says, the obstruction is then a
relation.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.2, unnumbered. -/
def obstructions (r : ℕ) : Set C(SimplexBoundary (p.stage + 1), Y.obj ⦋p.stage + 1⦌) :=
  TotFamily.obstruction '' {f | TotFamily.restrict (Nat.cast_le.2 (Nat.sub_le _ r)) f =
    TotFamily.restrict (M := (p.stage + 1 - r : ℕ)) (Nat.cast_le.2 (Nat.sub_le _ r)) p.point}

/-- The image of a point of `Totᵐ Y` in `Totᵐ⁻ʳ Y` lifts to `Totᵐ⁺¹ Y` if and only if one of its
obstructions in `E_{r+1}^{m+1,m}` is null-homotopic.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.2, unnumbered. -/
theorem exists_lift_iff (r : ℕ) : (∃ g : TotFamily Y (p.stage + 1 + 1 : ℕ),
    TotFamily.restrict (Nat.cast_le.2 ((Nat.sub_le _ r).trans (Nat.le_succ _))) g =
      TotFamily.restrict (M := (p.stage + 1 - r : ℕ)) (Nat.cast_le.2 (Nat.sub_le _ r)) p.point) ↔
      ∃ o ∈ obstructions p r, o.Nullhomotopic := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, ⟨TotFamily.restrict (Nat.cast_le.2 (Nat.le_succ _)) g, hg, rfl⟩,
      (TotFamily.exists_restrict_eq_iff _).1 ⟨g, rfl⟩⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, ho⟩
    obtain ⟨g, rfl⟩ := (TotFamily.exists_restrict_eq_iff f).2 ho
    exact ⟨g, hf⟩

end ObstructionSpectralSequence

end CosimplicialObject

end CategoryTheory

namespace ComplementaryLemmas.OperadMonad

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {C : OperadOverL.{u, w} U} (T : OperadMonad.{u, v, w} C)

/-- The pointed cosimplicial space `Yⁿ = C-alg(Cⁿ⁺¹X, E)` of a cotriple resolution, pointed by a
`C`-algebra map `f : X → E`: the base point of `Yⁿ` is `Cⁿ⁺¹X → X → E` (augmentation, then `f`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered.
Catalogue: ht-con-bousfield-kan-spectral-sequence-2. -/
def pointedMappingSpace {X : T.toMonad.Algebra} (B : T.CotripleResolution X)
    (E : T.toMonad.Algebra) (f : X ⟶ E) : CosimplicialObject PointedTopCat.{max u v} :=
  (T.mappingSpace B E).toUnder (TopCat.of PUnit.{max u v + 1})
    (fun n ↦ TopCat.ofHom (ContinuousMap.const _
      (B.toAugmented.hom.app (op n) ≫ B.isoRight.hom ≫ f : B.toAugmented.left.obj (op n) ⟶ E)))
    (fun g ↦ by
      have h := B.toAugmented.hom.naturality g.op
      simp only [Functor.id_obj, Functor.const_obj_obj, Functor.const_obj_map,
        Category.comp_id] at h
      ext
      change B.toAugmented.left.map g.op ≫ B.toAugmented.hom.app _ ≫ B.isoRight.hom ≫ f =
        B.toAugmented.hom.app _ ≫ B.isoRight.hom ≫ f
      rw [reassoc_of% h])

variable {X : T.toMonad.Algebra} (B : T.CotripleResolution X) (E : T.toMonad.Algebra) (f : X ⟶ E)

/-- The tower of total spaces `Totᵐ Y` of the cosimplicial space `Yⁿ = C-alg(Cⁿ⁺¹X, E)`, based at a
`C`-algebra map `f : X → E`. A point of `Totᵐ Y` is a family of maps `Δᵏ → Yᵏ`, `k ≤ m`, that agree
along the cofaces; nothing is asked about the codegeneracies. The space of number `m + 1` in the
tower is `Totᵐ Y`, and the space of number `0` is a point.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered. -/
def mappingSpaceTower : ℕᵒᵖ ⥤ PointedTop.{max u v} :=
  totTower (TotFamily.ofPointed (T.pointedMappingSpace B E f) ⊤)

/-- The Bousfield–Kan spectral sequence of the pointed cosimplicial space `Yⁿ = C-alg(Cⁿ⁺¹X, E)`,
with base points from a map `f : X → E`: its term `E_{r+1}^{s,t}` for `t = s + n` is that of the
homotopy spectral sequence of the tower of total spaces of `Y`. It is a group for `n ≥ 1` and a
based set for `n = 0`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered.
Catalogue: ht-con-bousfield-kan-spectral-sequence-2. -/
def BousfieldKanSpectralSequence (r s n : ℕ) := PointedTower.page (T.mappingSpaceTower B E f) r s n

namespace BousfieldKanSpectralSequence

/-- The differential `d_{r+1} : E_{r+1}^{s,t} → E_{r+1}^{s+r+1,t+r}` for `t = s + n + 1`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered. -/
def differential (r s n : ℕ) (x : T.BousfieldKanSpectralSequence B E f r s (n + 1)) :
    T.BousfieldKanSpectralSequence B E f r (s + r + 1) n :=
  PointedTower.differential (T.mappingSpaceTower B E f) r s n x

/-- The spectral sequence converges completely to `πₙ(Tot Y, f)`. Rezk speaks of converging in
quotation marks: this does not hold for every `X` and `E`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §14.1, unnumbered. -/
def ConvergesCompletely (n : ℕ) : Prop :=
  PointedTower.ConvergesCompletely
    (totCone (TotFamily.ofPointed (T.pointedMappingSpace B E f) ⊤)) n

end BousfieldKanSpectralSequence

end ComplementaryLemmas.OperadMonad
