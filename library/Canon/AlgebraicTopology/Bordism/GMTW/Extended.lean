import Canon.AlgebraicTopology.Bordism.GMTW.MadsenTillmann
import Canon.HigherCat.Gamma
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The groupoid completion and the deloopings of a Madsen–Tillmann spectrum as `Γ`-objects

A symmetric monoidal `(∞, n)`-category is a `Γ`-object of `n`-uple simplicial spaces; its
groupoid completion is the `Γ`-space of their realisations. The infinite loop space
`Ω^{∞-d} MTθ(d)` is the value at `⟨1⟩` of the `Γ`-space `⟨k⟩ ↦ colim_m Ω^m (⟨k⟩ ∧ Th_{d+m})`.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.realization n`: the realisation of `n`-uple simplicial spaces.
* `GMTW.infiniteLoopGamma θ`: the `Γ`-space of `Ω^{∞-d} MTθ(d)`.
-/

open CategoryTheory Limits Opposite Topology
open scoped Topology.Homotopy unitInterval

noncomputable section

universe u

/-- The geometric realisation of an `n`-uple simplicial space, as a simplicial set: the diagonal,
whose `p`-simplices are the `p`-simplices of the value at `([p], …, [p])`. It is the homotopy
type of the `∞`-groupoid completion of the higher category.

See more: schommer-pries-invertible-tft p.12
Convention: spaces are simplicial sets and the realisation is the diagonal, which is homotopy equivalent to the iterated realisation. -/
def HigherCat.NUpleSimplicialSpace.realization (n : ℕ) :
    HigherCat.NUpleSimplicialSpace.{u} n ⥤ SSet.{u} :=
  (Functor.whiskeringLeft SimplexCategoryᵒᵖ (Fin n → SimplexCategory)ᵒᵖ SSet.{u}).obj
      (Functor.pi' fun _ : Fin n => 𝟭 SimplexCategory).op ⋙
    Functor.uncurry ⋙
      (Functor.whiskeringLeft SimplexCategoryᵒᵖ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)
        (Type u)).obj (Functor.diag SimplexCategoryᵒᵖ)

namespace GMTW

open HigherCat

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- `⟨k⟩ ∧ Th_n`: `k` copies of the `n`-th space joined at infinity. -/
def Copies (k n : ℕ) : Type :=
  Quot fun a b : Fin (k + 1) × thomLevel θ n =>
    (a.1 = 0 ∨ a.2 = infinity θ n) ∧ (b.1 = 0 ∨ b.2 = infinity θ n)

instance (k n : ℕ) : TopologicalSpace (Copies θ k n) := instTopologicalSpaceQuot

/-- The common point at infinity of the copies. -/
def copiesInfinity (k n : ℕ) : Copies θ k n := Quot.mk _ (0, infinity θ n)

/-- A pointed map of index sets acts on the copies. -/
def copiesMap {k l : ℕ} (g : Fin (k + 1) → Fin (l + 1)) (hg : g 0 = 0) (n : ℕ) :
    C(Copies θ k n, Copies θ l n) where
  toFun := Quot.map (fun p => (g p.1, p.2)) fun a b h =>
    ⟨h.1.imp_left fun e => (congrArg g e).trans hg, h.2.imp_left fun e => (congrArg g e).trans hg⟩
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd))

theorem copiesMap_infinity {k l : ℕ} (g : Fin (k + 1) → Fin (l + 1)) (hg : g 0 = 0) (n : ℕ) :
    copiesMap θ g hg n (copiesInfinity θ k n) = copiesInfinity θ l n :=
  congrArg (fun i => Quot.mk _ (i, infinity θ n)) hg

/-- The structure maps of the spectrum on each copy. -/
def copiesStructureMap (k n : ℕ) (p : Copies θ k n × I) : Copies θ k (n + 1) :=
  Quot.map (fun q => (q.1, structureMap θ n (q.2, p.2)))
    (fun a b h => ⟨h.1.imp_right fun e => by rw [e, structureMap_infinity],
      h.2.imp_right fun e => by rw [e, structureMap_infinity]⟩) p.1

theorem copiesStructureMap_infinity (k n : ℕ) (s : I) :
    copiesStructureMap θ k n (copiesInfinity θ k n, s) = copiesInfinity θ k (n + 1) :=
  rfl

theorem copiesStructureMap_end (k n : ℕ) (t : Copies θ k n) {s : I} (h : s = 0 ∨ s = 1) :
    copiesStructureMap θ k n (t, s) = copiesInfinity θ k (n + 1) := by
  induction t using Quot.ind with
  | mk q => exact Quot.sound ⟨.inr (structureMap_end θ n q.2 h), .inl rfl⟩

theorem continuous_copiesStructureMap (k n : ℕ) : Continuous (copiesStructureMap θ k n) :=
  isQuotientMap_quot_mk.continuous_lift_prod_left
    (continuous_quot_mk.comp (((continuous_fst.comp continuous_fst).prodMk
      ((continuous_structureMap θ n).comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd)))) :
      Continuous fun q : (Fin (k + 1) × thomLevel θ n) × I =>
        (Quot.mk _ (q.1.1, structureMap θ n (q.1.2, q.2)) : Copies θ k (n + 1)))

/-- `Ω^m (⟨k⟩ ∧ Th_{d+m})`. -/
abbrev copiesLoops (k m : ℕ) : Type :=
  Ω^ (Fin m) (Copies θ k (d + m)) (copiesInfinity θ k (d + m))

/-- `f ↦ ((p, s) ↦ σ (f p, s))` on each copy. -/
def copiesLoopsSucc (k m : ℕ) : C(copiesLoops θ k m, copiesLoops θ k (m + 1)) where
  toFun f := ⟨⟨fun p => copiesStructureMap θ k (d + m) (f.1 (Fin.init p), p (Fin.last m)),
      (continuous_copiesStructureMap θ k (d + m)).comp
        ((f.1.continuous.comp (continuous_pi fun i => continuous_apply i.castSucc)).prodMk
          (continuous_apply _))⟩, by
    rintro p ⟨i, hi⟩
    show copiesStructureMap θ k (d + m) (f.1 (Fin.init p), p (Fin.last m)) = _
    induction i using Fin.lastCases with
    | last => exact copiesStructureMap_end θ k _ _ hi
    | cast i => rw [f.2 _ ⟨i, hi⟩]; exact copiesStructureMap_infinity θ k _ _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    refine (continuous_copiesStructureMap θ k (d + m)).comp (Continuous.prodMk ?_ (by fun_prop))
    exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_pi fun i : Fin m => continuous_apply i.castSucc).comp continuous_snd))

/-- The loops of the copies, as a sequence. -/
abbrev copiesStages (k : ℕ) : ℕ ⥤ TopCat.{0} :=
  Functor.ofSequence (X := fun m => TopCat.of (copiesLoops θ k m))
    fun m => TopCat.ofHom (copiesLoopsSucc θ k m)

/-- A pointed map of index sets acts on the loops. -/
def copiesLoopsMap {k l : ℕ} (g : Fin (k + 1) → Fin (l + 1)) (hg : g 0 = 0) (m : ℕ) :
    C(copiesLoops θ k m, copiesLoops θ l m) where
  toFun f := ⟨(copiesMap θ g hg (d + m)).comp f.1, fun p hp =>
    (congrArg (copiesMap θ g hg (d + m)) (f.2 p hp)).trans (copiesMap_infinity θ g hg _)⟩
  continuous_toFun :=
    (((copiesMap θ g hg (d + m)).continuous_postcomp).comp continuous_subtype_val).subtype_mk _

/-- The action of a morphism of `Γ` on the sequences. -/
def copiesStagesMap {k l : SegalGamma} (φ : k ⟶ l) :
    copiesStages θ (show ℕ from k) ⟶ copiesStages θ (show ℕ from l) :=
  NatTrans.ofSequence (fun m => TopCat.ofHom (copiesLoopsMap θ φ.hom.toFun φ.hom.map_point m))
    fun m => by
      simp only [Functor.ofSequence_map_homOfLE_succ]
      refine ConcreteCategory.hom_ext _ _ fun f => GenLoop.ext _ _ fun p => ?_
      show copiesMap θ φ.hom.toFun φ.hom.map_point (d + m + 1)
          (copiesStructureMap θ _ (d + m) (f.1 (Fin.init p), p (Fin.last m))) =
        copiesStructureMap θ _ (d + m)
          (copiesMap θ φ.hom.toFun φ.hom.map_point (d + m) (f.1 (Fin.init p)), p (Fin.last m))
      generalize f.1 (Fin.init p) = t
      induction t using Quot.ind with
      | mk q => rfl

/-- The `Γ`-space of the infinite loop space `Ω^{∞-d} MTθ(d) = Ω^∞ Σ^d MTθ(d)`: at `⟨k⟩` the
colimit over `m` of `Ω^m` of the wedge of `k` copies of the `(d + m)`-th space of `MTθ(d)`, a
pointed map of `Γ` permuting, collapsing and folding the copies. Its value at `⟨1⟩` is the
infinite loop space, and the `Γ`-structure is the standard infinite loop space structure.

See more: schommer-pries-invertible-tft p.12
Convention: the E∞-structure of the infinite loop space of a spectrum E is given as Segal's special Γ-space k ↦ Ω^∞(⟨k⟩ ∧ E); the new loop coordinate is the last one. -/
def infiniteLoopGamma : SegalGamma ⥤ TopCat.{0} :=
  { obj := fun k => copiesStages θ (show ℕ from k)
    map := fun φ => copiesStagesMap θ φ
    map_id := fun k => NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun f =>
      GenLoop.ext _ _ fun p => by
        show copiesMap θ (𝟙 k : k ⟶ k).hom.toFun (𝟙 k : k ⟶ k).hom.map_point (d + m) (f.1 p) = f.1 p
        generalize f.1 p = t
        induction t using Quot.ind with
        | mk q => rfl)
    map_comp := fun φ ψ => NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun f =>
      GenLoop.ext _ _ fun p => by
        show copiesMap θ (φ ≫ ψ).hom.toFun (φ ≫ ψ).hom.map_point (d + m) (f.1 p) =
          copiesMap θ ψ.hom.toFun ψ.hom.map_point (d + m)
            (copiesMap θ φ.hom.toFun φ.hom.map_point (d + m) (f.1 p))
        generalize f.1 p = t
        induction t using Quot.ind with
        | mk q => rfl) : SegalGamma ⥤ (ℕ ⥤ TopCat.{0}) } ⋙ colim

end GMTW
