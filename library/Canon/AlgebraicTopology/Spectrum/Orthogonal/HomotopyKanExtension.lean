import Canon.FurtherTheory.StolzTeichner.CohomologyRing
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Homotopy Kan extensions of diagrams of ring spectra

Let `C` be a small topological category, a category whose maps form spaces. For a continuous functor
`F` from `C` to orthogonal ring spectra and a continuous functor `G` from `C` to spaces, the cobar
construction `C(G, C, F)` is the homotopy limit of `F` with weight `G`. For a continuous functor
`K : C ⥤ D` and an object `d` of `D`, the weight `D(d, K(-))` gives the value at `d` of the homotopy
right Kan extension of `F` along `K`.

## Main definitions

* `ComplementaryLemmas.cobar F`: the functor `G ↦ C(G, C, F)`.
* `ComplementaryLemmas.homotopyRightKan hD K F`: the homotopy right Kan extension.
-/

open CategoryTheory Opposite Topology FurtherTheory FurtherNotions

noncomputable section

namespace ComplementaryLemmas

/-- The space of maps `A ⟶ B` of orthogonal ring spectra: a subspace of the product of the spaces of
all maps `A_n → B_n`. -/
instance (A B : OrthogonalRing) : TopologicalSpace (A ⟶ B) :=
  .induced (fun φ n => (⟨φ.f n, (φ.continuous_f n).continuousGeneratedBy⟩ :
    MapSpace (A.X n) (B.X n))) inferInstance

variable {C : Type} [Category.{0} C]

/-- The space `G(E₀) × C(E₀, E₁) × ⋯ × C(Eₙ₋₁, Eₙ)` of the chains `E₀ ⟶ ⋯ ⟶ Eₙ` of maps through
given objects, each with a point of `G(E₀)`. -/
abbrev ChainSpace (G : C ⥤ TopCat.{0}) {n : ℕ} (E : Fin (n + 1) → C) : Type :=
  G.obj (E 0) × ∀ i : Fin n, E i.castSucc ⟶ E i.succ

namespace ChainSpace

variable {G : C ⥤ TopCat.{0}} {k n : ℕ} {E : Fin (n + 1) → C}

/-- The composite `Eᵢ ⟶ Eⱼ` of maps of a chain. -/
def arrow (c : ChainSpace G E) {i j : Fin (n + 1)} (h : i ≤ j) : E i ⟶ E j :=
  (ComposableArrows.mkOfObjOfMapSucc E c.2).map (homOfLE h)

/-- The chain through the objects `E_{α 0}, …, E_{α k}`, for a monotone map `α`: its maps are
composites of maps of the given chain, and the point is carried to `G(E_{α 0})`. -/
def comp (c : ChainSpace G E) (α : Fin (k + 1) →o Fin (n + 1)) : ChainSpace G (E ∘ α) :=
  (G.map (c.arrow (Fin.zero_le (α 0))) c.1, fun i => c.arrow (α.monotone i.castSucc_lt_succ.le))

end ChainSpace

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

/-- The ring spectrum of the maps `G(E₀) × C(E₀, E₁) × ⋯ × C(Eₙ₋₁, Eₙ) × Δⁿ → F(Eₙ)`. -/
abbrev chainRing (G : C ⥤ TopCat.{0}) (F : C ⥤ OrthogonalRing) (n : ℕ) (E : Fin (n + 1) → C) :
    OrthogonalRing :=
  functionRingObj (F.obj (E (Fin.last n))) (ChainSpace G E × stdSimplex ℝ (Fin (n + 1)))

/-- The points of level `m` of the cobar construction: the families of maps
`G(E₀) × C(E₀, E₁) × ⋯ × C(Eₙ₋₁, Eₙ) × Δⁿ → F(Eₙ)_m`, for all `n` and all `E₀, …, Eₙ`, that are
compatible with all monotone maps `α` from `{0, …, k}` to `{0, …, n}`. -/
def CoherentFamily (G : C ⥤ TopCat.{0}) (F : C ⥤ OrthogonalRing) (m : ℕ) : Type :=
  {θ : ∀ n (E : Fin (n + 1) → C), MapSpace (ChainSpace G E × stdSimplex ℝ (Fin (n + 1)))
      ((F.obj (E (Fin.last n))).X m) //
    ∀ k n (α : Fin (k + 1) →o Fin (n + 1)) E (c : ChainSpace G E) t, θ n E (c, stdSimplex.map α t) =
      (F.map (c.arrow (Fin.le_last (α (Fin.last k))))).f m (θ k (E ∘ α) (c.comp α, t))}

namespace CoherentFamily

variable {G : C ⥤ TopCat.{0}} {F : C ⥤ OrthogonalRing} {m : ℕ}

instance : TopologicalSpace (CoherentFamily G F m) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- The members of a family depend continuously on the family. -/
theorem continuous_apply (n : ℕ) (E : Fin (n + 1) → C) :
    Continuous fun θ : CoherentFamily G F m => θ.1 n E :=
  (_root_.continuous_apply E).comp ((_root_.continuous_apply n).comp continuous_subtype_val)

end CoherentFamily

/-- The cobar construction `C(G, C, F)`, with the pointwise structure of a ring spectrum. -/
def cobarObj (G : C ⥤ TopCat.{0}) (F : C ⥤ OrthogonalRing) : OrthogonalRing where
  X := CoherentFamily G F
  base m := ⟨fun n E => (chainRing G F n E).base m, fun _ _ _ _ _ _ => ((F.map _).f_base m).symm⟩
  act m g θ := ⟨fun n E => (chainRing G F n E).act m g (θ.1 n E), fun _ _ _ _ _ _ =>
    (congrArg _ (θ.2 _ _ _ _ _ _)).trans ((F.map _).f_act m g _).symm⟩
  σ m l k h θ v := ⟨fun n E => (chainRing G F n E).σ m l k h (θ.1 n E) v, fun _ _ _ _ _ _ =>
    (congrArg (fun y => (F.obj _).σ m l k h y v) (θ.2 _ _ _ _ _ _)).trans
      ((F.map _).f_σ m l k h _ v).symm⟩
  μ m l k h θ η := ⟨fun n E => (chainRing G F n E).μ m l k h (θ.1 n E) (η.1 n E), fun _ _ _ _ _ _ =>
    (congrArg₂ (OrthogonalRing.μ _ m l k h) (θ.2 _ _ _ _ _ _) (η.2 _ _ _ _ _ _)).trans
      ((F.map _).f_μ m l k h _ _).symm⟩
  ι := ⟨fun n E => (chainRing G F n E).ι, fun _ _ _ _ _ _ => (F.map _).f_ι.symm⟩
  act_one m _ := Subtype.ext (funext₂ fun n E => (chainRing G F n E).act_one m _)
  act_mul m g g' _ := Subtype.ext (funext₂ fun n E => (chainRing G F n E).act_mul m g g' _)
  act_base m g := Subtype.ext (funext₂ fun n E => (chainRing G F n E).act_base m g)
  continuous_act m := .subtype_mk (continuous_pi fun n => continuous_pi fun E =>
    ((chainRing G F n E).continuous_act m).comp
      (continuous_fst.prodMk ((CoherentFamily.continuous_apply n E).comp continuous_snd))) _
  continuous_σ m l k h := .subtype_mk (continuous_pi fun n => continuous_pi fun E =>
    ((chainRing G F n E).continuous_σ m l k h).comp
      (((CoherentFamily.continuous_apply n E).comp continuous_fst).prodMk continuous_snd)) _
  kcont_μ _ _ _ h _ f := .subtype_mk (continuous_pi fun n => continuous_pi fun E =>
    (chainRing G F n E).continuous_mul h
      ((CoherentFamily.continuous_apply n E).comp (continuous_fst.comp f.continuous))
      ((CoherentFamily.continuous_apply n E).comp (continuous_snd.comp f.continuous))) _
  σ_base m l k h v := Subtype.ext (funext₂ fun n E => (chainRing G F n E).σ_base m l k h v)
  σ_infty m l k h _ := Subtype.ext (funext₂ fun n E => (chainRing G F n E).σ_infty m l k h _)
  σ_zero m _ := Subtype.ext (funext₂ fun n E => (chainRing G F n E).σ_zero m _)
  σ_assoc m l p k r h h' _ a b := Subtype.ext (funext₂ fun n E =>
    (chainRing G F n E).σ_assoc m l p k r h h' _ a b)
  σ_equivariant m l k h g g' g'' hg _ v := Subtype.ext (funext₂ fun n E =>
    (chainRing G F n E).σ_equivariant m l k h g g' g'' hg _ v)
  μ_base m l k h θ η := ⟨Subtype.ext (funext₂ fun n E =>
      ((chainRing G F n E).μ_base m l k h (θ.1 n E) (η.1 n E)).1),
    Subtype.ext (funext₂ fun n E => ((chainRing G F n E).μ_base m l k h (θ.1 n E) (η.1 n E)).2)⟩
  μ_equivariant m l k h g g' g'' hg _ _ := Subtype.ext (funext₂ fun n E =>
    (chainRing G F n E).μ_equivariant m l k h g g' g'' hg _ _)
  μ_assoc m l p k r h h' _ _ _ := Subtype.ext (funext₂ fun n E =>
    (chainRing G F n E).μ_assoc m l p k r h h' _ _ _)
  μ_unit m θ := ⟨Subtype.ext (funext₂ fun n E => ((chainRing G F n E).μ_unit m (θ.1 n E)).1),
    Subtype.ext (funext₂ fun n E => ((chainRing G F n E).μ_unit m (θ.1 n E)).2)⟩
  σ_eq_μ m l k h _ v := Subtype.ext (funext₂ fun n E => (chainRing G F n E).σ_eq_μ m l k h _ v)
  central m g hg _ t := Subtype.ext (funext₂ fun n E => (chainRing G F n E).central m g hg _ t)

/-- The restriction of the maps out of the spaces of chains along a map of weights. -/
def chainRingMap {G G' : C ⥤ TopCat.{0}} (τ : G' ⟶ G) (F : C ⥤ OrthogonalRing) (n : ℕ)
    (E : Fin (n + 1) → C) : chainRing G F n E ⟶ chainRing G' F n E :=
  (functionRing.obj (F.obj (E (Fin.last n)))).map (TopCat.ofHom
    (((τ.app (E 0)).hom.prodMap (.id _)).prodMap (.id (stdSimplex ℝ (Fin (n + 1)))))).op

/-- The cobar construction `C(G, C, F)`, as a contravariant functor of the weight `G`: the
totalization of the cosimplicial ring spectrum of the maps from the spaces
`G(E₀) × C(E₀, E₁) × ⋯ × C(Eₙ₋₁, Eₙ)` to `F(Eₙ)`. If `G` is constant with value a point, this is the
homotopy limit of `F`.

Original citation: Riehl (2014), Categorical homotopy theory, p.126.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definitions 19.5, 19.6
Original citation: Riehl (2014), Categorical homotopy theory, p.127.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definitions 19.5, 19.6
Convention: for spaces and orthogonal ring spectra in place of the general `V` and `M`; `G` and `F` are meant to be continuous, but the formula does not need it. -/
def cobar (F : C ⥤ OrthogonalRing) : (C ⥤ TopCat.{0})ᵒᵖ ⥤ OrthogonalRing where
  obj G := cobarObj G.unop F
  map τ :=
    { f m θ := ⟨fun n E => (chainRingMap τ.unop F n E).f m (θ.1 n E), fun k n α E c t =>
        (θ.2 k n α E (τ.unop.app _ c.1, c.2) t).trans (congrArg (fun x =>
          (F.map (c.arrow (Fin.le_last (α (Fin.last k))))).f m
            (θ.1 k (E ∘ α) ((x, (c.comp α).2), t)))
          (ConcreteCategory.congr_hom (τ.unop.naturality _) c.1).symm)⟩
      continuous_f m := .subtype_mk (continuous_pi fun n => continuous_pi fun E =>
        ((chainRingMap τ.unop F n E).continuous_f m).comp (CoherentFamily.continuous_apply n E)) _
      f_base _ := rfl
      f_act _ _ _ := rfl
      f_σ _ _ _ _ _ _ := rfl
      f_μ _ _ _ _ _ _ := rfl
      f_ι := rfl }

/-- The weights `D(d, K(-))` for a functor `K` to a topological category `D`. -/
def homWeight {D : Type*} [Category.{0} D] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
    (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) (K : C ⥤ D) :
    Dᵒᵖ ⥤ C ⥤ TopCat.{0} where
  obj d :=
    { obj E := TopCat.of (d.unop ⟶ K.obj E)
      map f := TopCat.ofHom ⟨fun x => x ≫ K.map f,
        (hD _ _ _).comp (continuous_id.prodMk continuous_const)⟩ }
  map g :=
    { app E := TopCat.ofHom ⟨fun x => g.unop ≫ x,
        (hD _ _ _).comp (continuous_const.prodMk continuous_id)⟩ }

/-- The homotopy right Kan extension of a continuous functor `F`, from a small topological category
`C` to ring spectra, along a continuous functor `K` from `C` to a topological category `D`. Its value
at `d` is the cobar construction `C(D(d, K(-)), C, F)`.

See more: rezk-hopkins-miller-notes p.16
Original citation: Riehl (2014), Categorical homotopy theory, p.130.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040; Malkiewich, Spectra and stable homotopy theory
Original citation: Riehl (2014), Categorical homotopy theory, p.131.
See more: Blumberg, Cohen, Schlichtkrull, Topological Hochschild homology of Thom spectra and the free
loop space, arXiv:0811.0553; Malkiewich, Spectra and stable homotopy theory
Convention: ring spectra are orthogonal; the values of `F` are meant to be Ω-spectra, as all of Rezk's spectra are, and the spaces of maps cofibrant, so that `F` need not be replaced by `RF`; for other `F`, outside this domain, the same formula is a default. -/
def homotopyRightKan {D : Type*} [Category.{0} D] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
    (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) (K : C ⥤ D)
    (F : C ⥤ OrthogonalRing) : D ⥤ OrthogonalRing :=
  (homWeight hD K).rightOp ⋙ cobar F

end ComplementaryLemmas
