import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreHoPullback
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests of fibre products by fibrewise paths

The fibre product by paths has the universal property of pairs of maps with a vertical homotopy
between their composites.  Its fibres are the homotopy fibre products of the fibres, and with one
map the identity it replaces the other one up to a trivial fibration.

A strict cone maps in by constant paths, in one way only and naturally.  Over a point the two ends
of an interval give a point of the fibre product in one order only, although their strict fibre
product is empty, and the loops at the vertex of the nerve of `ℕ` give several points where the
strict fibre product has one.  Over the nerve of `ℕ` itself those loops are not vertical, and the
fibre product of a vertex with itself is a single point.  For the classifying space of a group, or
the nerve of any monoid, the point times itself over it is the monoid as a discrete set.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet Opposite
open SSet.modelCategoryQuillen

namespace InfinityCat.FibrewisePathsSanity

variable {B : SSet.{u}} {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V)

/-- The homotopy starts at the image of the first projection. -/
theorem homotopy_zero :
    ι₀ ≫ pathFibreProduct.homotopy f g = ((pathFibreProduct.fst f g) ≫ f).left := by
  change ι₀ ≫ pullback.snd (imagesOfPair f g) (VerticalPath.ends V.hom) ▷ Δ[1] ≫ _ =
    (pullback.fst _ _ ≫ pullback.fst X.hom U.hom) ≫ f.left
  rw [← VerticalPath.comp_source, ← VerticalPath.ends_fst, ← pullback.condition_assoc]
  erw [pullback.lift_fst]
  rfl

/-- The homotopy ends at the image of the second projection. -/
theorem homotopy_one :
    ι₁ ≫ pathFibreProduct.homotopy f g = ((pathFibreProduct.snd f g) ≫ g).left := by
  change ι₁ ≫ pullback.snd (imagesOfPair f g) (VerticalPath.ends V.hom) ▷ Δ[1] ≫ _ =
    (pullback.fst _ _ ≫ pullback.snd X.hom U.hom) ≫ g.left
  rw [← VerticalPath.comp_target, ← VerticalPath.ends_snd, ← pullback.condition_assoc]
  erw [pullback.lift_snd]
  rfl

/-- The homotopy lies over the constant path of the base. -/
theorem homotopy_over :
    pathFibreProduct.homotopy f g ≫ V.hom =
      CartesianMonoidalCategory.fst _ _ ≫ (pathFibreProduct f g).hom := by
  unfold pathFibreProduct.homotopy
  erw [Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc]
  rw [← VerticalPath.source_comp, ← VerticalPath.ends_fst]
  erw [Category.assoc, ← pullback.condition_assoc]
  congr 2
  erw [pullback.lift_fst_assoc]
  rw [Category.assoc, Over.w f]

variable {f g} {T : Over B} (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g)

/-- A strict cone maps to the fibre product with its own projections. -/
theorem lift_fst_snd :
    pathFibreProduct.lift a b h ≫ pathFibreProduct.fst f g = a ∧
      pathFibreProduct.lift a b h ≫ pathFibreProduct.snd f g = b := by
  constructor <;> ext1
  · change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom = _
    erw [pullback.lift_fst_assoc, pullback.lift_fst]
  · change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.snd X.hom U.hom = _
    erw [pullback.lift_fst_assoc, pullback.lift_snd]

/-- Along a strict cone the paths are constant. -/
theorem lift_homotopy :
    (pathFibreProduct.lift a b h).left ▷ Δ[1] ≫ pathFibreProduct.homotopy f g =
      CartesianMonoidalCategory.fst _ _ ≫ (a ≫ f).left := by
  unfold pathFibreProduct.homotopy pathFibreProduct.lift
  erw [← comp_whiskerRight_assoc, pullback.lift_snd, comp_whiskerRight, Category.assoc,
    VerticalPath.refl, VerticalPath.whiskerRight_curry_ev, whiskerRight_fst]

/-- The interval, over a point. -/
abbrev interval : Over (Δ[0] : SSet.{u}) :=
  Over.mk (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))

/-- A point, over a point. -/
abbrev point : Over (Δ[0] : SSet.{u}) := Over.mk (𝟙 _)

/-- An end of the interval. -/
def endPoint (i : Fin 2) : point.{u} ⟶ interval.{u} :=
  Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm i)) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The ends `0`, `1` of the interval give a point of the fibre product, by the interval
itself. -/
theorem exists_point_forwards :
    Nonempty ((pathFibreProduct (endPoint.{u} 0) (endPoint.{u} 1)).left _⦋0⦌) := by
  let E : pullback (point.{u}).hom (point.{u}).hom ⊗ Δ[1] ⟶ (interval.{u}).left :=
    CartesianMonoidalCategory.snd _ _
  have hE : E ≫ (interval.{u}).hom = CartesianMonoidalCategory.fst _ _ ≫ pullback.fst _ _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  let z : (Δ[0] : SSet.{u}) ⟶ pullback (point.{u}).hom (point.{u}).hom :=
    pullback.lift (𝟙 _) (𝟙 _) rfl
  refine ⟨yonedaEquiv (pullback.lift z (z ≫ VerticalPath.curry _ E hE) ?_)⟩
  apply pullback.hom_ext
  · simp only [imagesOfPair, Category.assoc]
    erw [pullback.lift_fst, VerticalPath.ends_fst, VerticalPath.comp_source,
      VerticalPath.whiskerRight_curry_ev]
    simp only [E, endPoint]
    ext1
    rfl
  · simp only [imagesOfPair, Category.assoc]
    erw [pullback.lift_snd, VerticalPath.ends_snd, VerticalPath.comp_target,
      VerticalPath.whiskerRight_curry_ev]
    simp only [E, endPoint]
    ext1
    rfl

/-- In the other order the fibre product has no point: paths have a direction. -/
theorem no_point_backwards :
    IsEmpty ((pathFibreProduct (endPoint.{u} 1) (endPoint.{u} 0)).left _⦋0⦌) := by
  refine ⟨fun v => ?_⟩
  let γ : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
    CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫
      pathFibreProduct.homotopy (endPoint.{u} 1) (endPoint.{u} 0)
  have hv : ∀ e, (SSet.const v : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌) e = v := fun e => by simp
  have h0 : γ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 1 := by
    refine Eq.trans ?_ (Eq.trans (congrArg (fun F : (pathFibreProduct (endPoint.{u} 1)
        (endPoint.{u} 0)).left ⟶ (interval.{u}).left => F.app (op ⦋0⦌) v)
      (homotopy_zero (endPoint.{u} 1) (endPoint.{u} 0))) ?_)
    · exact congrArg ((pathFibreProduct.homotopy (endPoint.{u} 1) (endPoint.{u} 0)).app (op ⦋0⦌))
        (Prod.ext (hv _) (by simp; rfl))
    · simp [endPoint]
      rfl
  have h1 : γ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.obj₀Equiv.symm 0 := by
    refine Eq.trans ?_ (Eq.trans (congrArg (fun F : (pathFibreProduct (endPoint.{u} 1)
        (endPoint.{u} 0)).left ⟶ (interval.{u}).left => F.app (op ⦋0⦌) v)
      (homotopy_one (endPoint.{u} 1) (endPoint.{u} 0))) ?_)
    · exact congrArg ((pathFibreProduct.homotopy (endPoint.{u} 1) (endPoint.{u} 0)).app (op ⦋0⦌))
        (Prod.ext (hv _) (by simp; rfl))
    · simp [endPoint]
      rfl
  obtain ⟨x, hx⟩ : ∃ x, γ = yonedaEquiv.symm x := ⟨yonedaEquiv γ, (Equiv.symm_apply_apply _ _).symm⟩
  rw [hx] at h0 h1
  have e0 : x 0 = 1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ => z 0) h0
  have e1 : x 1 = 0 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ => z 0) h1
  have hle : x 0 ≤ x 1 := stdSimplex.monotone_apply x (show (0 : Fin 2) ≤ 1 by decide)
  rw [e0, e1] at hle
  exact absurd hle (by decide)

/-- **Universal property**: a map to the fibre product by paths is a pair of maps with a vertical
homotopy from the first composite to the second, in exactly one way. -/
theorem existsUnique_hom (H : T.left ⊗ Δ[1] ⟶ V.left) (h₀ : ι₀ ≫ H = (a ≫ f).left)
    (h₁ : ι₁ ≫ H = (b ≫ g).left)
    (hH : H ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ T.hom) :
    ∃! φ : T ⟶ pathFibreProduct f g,
      φ ≫ pathFibreProduct.fst f g = a ∧ φ ≫ pathFibreProduct.snd f g = b ∧
        φ.left ▷ Δ[1] ≫ pathFibreProduct.homotopy f g = H := by
  have w : pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm) ≫ imagesOfPair f g =
      VerticalPath.curry V.hom H hH ≫ VerticalPath.ends V.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, imagesOfPair, pullback.lift_fst, pullback.lift_fst_assoc,
        VerticalPath.ends_fst, VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev, h₀]
      rfl
    · rw [Category.assoc, Category.assoc, imagesOfPair, pullback.lift_snd, pullback.lift_snd_assoc,
        VerticalPath.ends_snd, VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev, h₁]
      rfl
  let φ : T ⟶ pathFibreProduct f g := Over.homMk (pullback.lift _ _ w) (by
    change pullback.lift _ _ w ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom ≫ X.hom = T.hom
    rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Over.w a])
  have hφ₁ : φ ≫ pathFibreProduct.fst f g = a := by
    ext1
    exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  have hφ₂ : φ ≫ pathFibreProduct.snd f g = b := by
    ext1
    exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  have hφ₃ : φ.left ▷ Δ[1] ≫ pathFibreProduct.homotopy f g = H := by
    change pullback.lift _ _ w ▷ Δ[1] ≫ pullback.snd _ _ ▷ Δ[1] ≫ _ = H
    rw [← comp_whiskerRight_assoc, pullback.lift_snd, VerticalPath.whiskerRight_curry_ev]
  refine ⟨φ, ⟨hφ₁, hφ₂, hφ₃⟩, fun ψ hψ => Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)⟩
  · exact congrArg CommaMorphism.left (hψ.1.trans hφ₁.symm)
  · exact congrArg CommaMorphism.left (hψ.2.1.trans hφ₂.symm)
  · exact hψ.2.2.trans hφ₃.symm

/-- The map of a strict cone is the only one with its projections and constant paths. -/
theorem lift_unique (φ : T ⟶ pathFibreProduct f g) (h₁ : φ ≫ pathFibreProduct.fst f g = a)
    (h₂ : φ ≫ pathFibreProduct.snd f g = b)
    (h₃ : φ.left ▷ Δ[1] ≫ pathFibreProduct.homotopy f g =
      CartesianMonoidalCategory.fst _ _ ≫ (a ≫ f).left) :
    φ = pathFibreProduct.lift a b h := by
  refine Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)
  · exact congrArg CommaMorphism.left (h₁.trans (lift_fst_snd a b h).1.symm)
  · exact congrArg CommaMorphism.left (h₂.trans (lift_fst_snd a b h).2.symm)
  · exact h₃.trans (lift_homotopy a b h).symm

/-- The map of a strict cone is natural in the cone point. -/
theorem comp_lift {W : Over B} (c : W ⟶ T) :
    c ≫ pathFibreProduct.lift a b h = pathFibreProduct.lift (c ≫ a) (c ≫ b)
      ((Category.assoc _ _ _).trans ((congrArg (c ≫ ·) h).trans (Category.assoc _ _ _).symm)) := by
  refine lift_unique _ _ _ _ ?_ ?_ ?_
  · rw [Category.assoc, (lift_fst_snd a b h).1]
  · rw [Category.assoc, (lift_fst_snd a b h).2]
  · rw [Over.comp_left, comp_whiskerRight_assoc, lift_homotopy, whiskerRight_fst_assoc,
      Category.assoc, Over.comp_left]
    rfl

/-- The diagonal is a section of both projections, hence a monomorphism. -/
theorem diagonal_section (f : X ⟶ V) :
    pathFibreProduct.lift (𝟙 X) (𝟙 X) rfl ≫ pathFibreProduct.fst f f = 𝟙 X ∧
      pathFibreProduct.lift (𝟙 X) (𝟙 X) rfl ≫ pathFibreProduct.snd f f = 𝟙 X ∧
        Mono (pathFibreProduct.lift (f := f) (g := f) (𝟙 X) (𝟙 X) rfl) :=
  have e := lift_fst_snd (f := f) (g := f) (𝟙 X) (𝟙 X) rfl
  ⟨e.1, e.2, (IsSplitMono.mk' ⟨pathFibreProduct.fst f f, e.1⟩).mono⟩

/-- The fibre over a vertex is the homotopy fibre product of the maps of fibres. -/
theorem fibre_iso_hoPullback (f : X ⟶ V) (g : U ⟶ V) (s : B _⦋0⦌) :
    Nonempty (pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) s) ≅
      HigherCat.hoPullback (SSet.pullbackFibreMap f.left (Over.w f) (SSet.const (X := Δ[0]) s))
        (SSet.pullbackFibreMap g.left (Over.w g) (SSet.const (X := Δ[0]) s))) :=
  ⟨asIso (pathFibreProduct.toFibreHoPullback f g s)⟩

/-- With the identity of a left fibration on one side it replaces the other map up to a trivial
fibration. -/
theorem replacement (g : U ⟶ V) (hV : leftFibrations V.hom) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pathFibreProduct.snd (𝟙 V) g).left :=
  pathFibreProduct.trivialFibrations_snd_id g hV

/-- The nerve of the additive natural numbers: one vertex and many loops. -/
abbrev loops : SSet.{0} := nerve (SingleObj (Multiplicative ℕ))

/-- The vertex of `loops`. -/
abbrev vertex : loops _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℕ))

/-- The loop `n` of `loops`, as a family of paths with a point as parameter. -/
def loop (n : ℕ) : (Δ[0] : SSet.{0}) ⊗ Δ[1] ⟶ loops :=
  CartesianMonoidalCategory.snd _ _ ≫ yonedaEquiv.symm
    (ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
      (Multiplicative.ofAdd n))

/-- Both ends of a loop are at the vertex. -/
theorem comp_loop (n : ℕ) (e : (Δ[0] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}) ⊗ Δ[1]) :
    e ≫ loop n = SSet.const vertex :=
  yonedaEquiv.injective (ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _))

/-- Different numbers give different loops. -/
theorem loop_injective : Function.Injective loop := by
  intro m n e
  have e₀ := congrArg (CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _) ≫ ·) e
  simp only [loop, lift_snd_assoc, Category.id_comp] at e₀
  have e₁ := yonedaEquiv.symm.injective e₀
  have e₂ := congrArg (fun w : ComposableArrows (SingleObj (Multiplicative ℕ)) 1 =>
    (⟨_, _, w.hom⟩ : Σ x y : SingleObj (Multiplicative ℕ), x ⟶ y)) e₁
  exact congrArg Multiplicative.toAdd
    (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e₂).2)).2)

/-- The vertex of `loops` as a map over a point. -/
def basePoint : point.{0} ⟶ Over.mk (stdSimplex.isTerminalObj₀.from loops) :=
  Over.homMk (SSet.const vertex) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Over a point, every loop at the vertex is a point of the fibre product of the vertex with
itself, and different loops give different points. -/
theorem exists_injective_loops :
    ∃ v : ℕ → (point.{0} ⟶ pathFibreProduct basePoint basePoint), Function.Injective v := by
  have hb : (𝟙 point.{0} ≫ basePoint).left = SSet.const vertex :=
    congrArg CommaMorphism.left (Category.id_comp basePoint)
  have hex (n : ℕ) := existsUnique_hom (f := basePoint) (g := basePoint) (𝟙 point.{0}) (𝟙 point.{0})
    (loop n) ((comp_loop n ι₀).trans hb.symm) ((comp_loop n ι₁).trans hb.symm)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  choose v hv using fun n => (hex n).exists
  refine ⟨v, fun m n e => loop_injective ?_⟩
  have hm := (hv m).2.2
  rw [e, (hv n).2.2] at hm
  exact hm.symm

/-- The vertex of `loops` as a map to the base `loops` itself. -/
def baseVertex : Over.mk (SSet.const (X := (Δ[0] : SSet.{0})) vertex) ⟶ Over.mk (𝟙 loops) :=
  Over.homMk (SSet.const vertex) (Category.comp_id _)

/-- Over the nerve of `ℕ` itself only constant paths are vertical, so the fibre product of the
vertex with itself is a single point: loops of the base do not count. -/
theorem subsingleton_not_vertical :
    Subsingleton ((Δ[0] : SSet.{0}) ⟶ (pathFibreProduct baseVertex baseVertex).left) := by
  refine ⟨fun v w => pathFibreProduct.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_⟩
  have h (z : (Δ[0] : SSet.{0}) ⟶ (pathFibreProduct baseVertex baseVertex).left) :
      z ▷ Δ[1] ≫ pathFibreProduct.homotopy baseVertex baseVertex = SSet.const vertex := by
    have e := congrArg (z ▷ Δ[1] ≫ ·) (homotopy_over baseVertex baseVertex)
    rw [← Category.comp_id (z ▷ Δ[1] ≫ pathFibreProduct.homotopy baseVertex baseVertex),
      Category.assoc]
    refine e.trans ?_
    rw [← Over.w (pathFibreProduct.fst baseVertex baseVertex)]
    rfl
  rw [h v, h w]

section Classifying

variable {M : Type} [Monoid M]

/-- The nerve of a monoid, a model of its classifying space. -/
abbrev classifying (M : Type) [Monoid M] : SSet.{0} := nerve (SingleObj M)

/-- Its vertex. -/
abbrev classifyingVertex (M : Type) [Monoid M] : (classifying M) _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star M)

/-- The element of the monoid that an edge carries. -/
def label (e : (classifying M) _⦋1⦌) : M := ComposableArrows.hom e

/-- The edge of an element. -/
def edgeOf (m : M) : (classifying M) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) m

/-- An edge is determined by its element. -/
theorem label_injective : Function.Injective (label (M := M)) := fun x y h =>
  ComposableArrows.ext₁ (Subsingleton.elim (α := Unit) _ _) (Subsingleton.elim (α := Unit) _ _)
    (by simpa [label] using h)

/-- An edge of a triangle carries the product of the other two. -/
theorem label_triangle (w : (classifying M) _⦋2⦌) :
    label ((classifying M).δ 1 w) = label ((classifying M).δ 0 w) * label ((classifying M).δ 2 w) := by
  exact w.map'_comp 0 1 2

/-- A map to the nerve is fixed by the elements that it gives to the edges. -/
theorem hom_ext_label {X : SSet.{0}} {f g : X ⟶ classifying M}
    (h : ∀ e, label (f.app (op ⦋1⦌) e) = label (g.app (op ⦋1⦌) e)) : f = g := by
  ext ⟨Δ⟩ x
  induction Δ using SimplexCategory.rec with
  | _ k =>
    apply (Nerve.strictSegal (SingleObj M)).spineInjective
    refine SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _)
    · refine label_injective ?_
      refine (congrArg label (NatTrans.naturality_apply f (SimplexCategory.mkOfSucc i).op x)).symm.trans ?_
      exact (h _).trans (congrArg label (NatTrans.naturality_apply g (SimplexCategory.mkOfSucc i).op x))

/-- An edge of the prism `Δ[n] ⊗ Δ[1]`, by its vertices in both factors. -/
def prismEdge {n : ℕ} (a b : Fin (n + 1)) (hab : a ≤ b) (c d : Fin 2) (hcd : c ≤ d) :
    ((Δ[n] : SSet.{0}) ⊗ Δ[1]) _⦋1⦌ :=
  (stdSimplex.edge n a b hab, stdSimplex.edge 1 c d hcd)

/-- A family of paths with both ends at the vertex is the path of one element. -/
theorem label_eq_of_ends {n : ℕ} (H : (Δ[n] : SSet.{0}) ⊗ Δ[1] ⟶ classifying M)
    (h₀ : ι₀ ≫ H = SSet.const (classifyingVertex M))
    (h₁ : ι₁ ≫ H = SSet.const (classifyingVertex M)) :
    H = CartesianMonoidalCategory.snd _ _ ≫
      SSet.yonedaEquiv.symm (edgeOf (label (H.app _ (prismEdge 0 0 le_rfl 0 1 (by decide))))) := by
  have hc : ∀ (a b : Fin (n + 1)) (hab : a ≤ b) (c : Fin 2),
      label (H.app _ (prismEdge a b hab c c le_rfl)) = 1 := by
    intro a b hab c
    fin_cases c
    · have := congrArg (fun F : (Δ[n] : SSet.{0}) ⟶ classifying M =>
        label (F.app _ (stdSimplex.edge n a b hab))) h₀
      refine Eq.trans ?_ (this.trans ?_)
      · refine congrArg (fun z => label (H.app _ z)) (Prod.ext rfl ?_)
        ext i; fin_cases i <;> rfl
      · rfl
    · have := congrArg (fun F : (Δ[n] : SSet.{0}) ⟶ classifying M =>
        label (F.app _ (stdSimplex.edge n a b hab))) h₁
      refine Eq.trans ?_ (this.trans ?_)
      · refine congrArg (fun z => label (H.app _ z)) (Prod.ext rfl ?_)
        ext i; fin_cases i <;> rfl
      · rfl
  have hd : ∀ (a b : Fin (n + 1)) (hab : a ≤ b),
      label (H.app _ (prismEdge a b hab 0 1 (by decide))) =
        label (H.app _ (prismEdge a a le_rfl 0 1 (by decide))) ∧
      label (H.app _ (prismEdge a b hab 0 1 (by decide))) =
        label (H.app _ (prismEdge b b le_rfl 0 1 (by decide))) := by
    intro a b hab
    have ht : ∀ (w : ((Δ[n] : SSet.{0}) ⊗ Δ[1]) _⦋2⦌) (e₀ e₁ e₂),
        ((Δ[n] : SSet.{0}) ⊗ Δ[1]).δ 0 w = e₀ → ((Δ[n] : SSet.{0}) ⊗ Δ[1]).δ 1 w = e₁ →
        ((Δ[n] : SSet.{0}) ⊗ Δ[1]).δ 2 w = e₂ →
          label (H.app _ e₁) = label (H.app _ e₀) * label (H.app _ e₂) := by
      rintro w _ _ _ rfl rfl rfl
      rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, SSet.δ_naturality_apply]
      exact label_triangle _
    constructor
    · refine (ht (stdSimplex.triangle a a b le_rfl hab, stdSimplex.triangle 0 1 1 (by decide) le_rfl)
        (prismEdge a b hab 1 1 le_rfl) _ (prismEdge a a le_rfl 0 1 (by decide)) ?_ ?_ ?_).trans
        (by rw [hc, one_mul])
      all_goals (refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> rfl))
    · refine (ht (stdSimplex.triangle a b b hab le_rfl, stdSimplex.triangle 0 0 1 le_rfl (by decide))
        (prismEdge b b le_rfl 0 1 (by decide)) _ (prismEdge a b hab 0 0 le_rfl) ?_ ?_ ?_).trans
        (by rw [hc, mul_one])
      all_goals (refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> rfl))
  refine hom_ext_label fun e => ?_
  obtain ⟨x, y⟩ := e
  have hx : x = stdSimplex.edge n (x 0) (x 1) (stdSimplex.monotone_apply x (Fin.zero_le 1)) := by
    ext i; fin_cases i <;> rfl
  have hy : y = stdSimplex.edge 1 (y 0) (y 1) (stdSimplex.monotone_apply y (Fin.zero_le 1)) := by
    ext i; fin_cases i <;> rfl
  suffices key : ∀ (a b : Fin (n + 1)) (hab : a ≤ b) (c d : Fin 2) (hcd : c ≤ d),
      label (H.app _ (prismEdge a b hab c d hcd)) =
        label ((CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm
          (edgeOf (label (H.app _ (prismEdge 0 0 le_rfl 0 1 (by decide)))))).app _
            (prismEdge a b hab c d hcd)) by
    rw [hx, hy]
    exact key _ _ _ _ _ _
  intro a b hab c d hcd
  fin_cases c <;> fin_cases d
  · exact (hc a b hab 0).trans rfl
  · exact ((hd a b hab).1.trans ((hd 0 a (Fin.zero_le a)).2.symm.trans (hd 0 a (Fin.zero_le a)).1)).trans rfl
  · exact absurd hcd (by decide)
  · exact (hc a b hab 1).trans rfl

/-- The vertex of the nerve of a monoid as a map over a point. -/
def classifyingPoint (M : Type) [Monoid M] :
    point.{0} ⟶ Over.mk (stdSimplex.isTerminalObj₀.from (classifying M)) :=
  Over.homMk (SSet.const (classifyingVertex M)) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The fibre product by paths of the point with itself over the nerve of a monoid `M`, in
particular over the classifying space of a group, is the set `M`: in each dimension its simplices
are the elements of `M`, one for the family of paths along the edge of the element. -/
theorem simplices_equiv_of_classifying (n : ℕ) :
    ∃ e : M ≃ ((Δ[n] : SSet.{0}) ⟶
        (pathFibreProduct (classifyingPoint M) (classifyingPoint M)).left),
      ∀ m, e m ▷ Δ[1] ≫ pathFibreProduct.homotopy (classifyingPoint M) (classifyingPoint M) =
        CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm (edgeOf m) := by
  let P := pathFibreProduct (classifyingPoint M) (classifyingPoint M)
  let T : Over (Δ[0] : SSet.{0}) := Over.mk (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{0}))
  let a : T ⟶ point.{0} := Over.homMk (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let K : M → ((Δ[n] : SSet.{0}) ⊗ Δ[1] ⟶ classifying M) := fun m =>
    CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm (edgeOf m)
  have hv : ∀ F G : (Δ[n] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}), F = G := fun F G =>
    stdSimplex.isTerminalObj₀.hom_ext F G
  have hK : ∀ m (i : (Δ[n] : SSet.{0}) ⟶ (Δ[n] : SSet.{0}) ⊗ Δ[1]) (c : (Δ[1] : SSet.{0}) _⦋0⦌),
      i ≫ CartesianMonoidalCategory.snd _ _ = SSet.const c →
        i ≫ K m = (a ≫ classifyingPoint M).left := by
    intro m i c hi
    rw [← Category.assoc, hi, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _))
  have hex (m : M) := existsUnique_hom (f := classifyingPoint M) (g := classifyingPoint M) a a (K m) (hK m _ _ (SSet.ι₀_snd _))
    (hK m _ _ (SSet.ι₁_snd _)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  choose v hv₁ using fun m => (hex m).exists
  refine ⟨Equiv.ofBijective (fun m => (v m).left) ⟨fun m m' h => ?_, fun z => ?_⟩,
    fun m => (hv₁ m).2.2⟩
  · have h' := (hv₁ m).2.2
    rw [show (v m).left = (v m').left from h, (hv₁ m').2.2] at h'
    have := congrArg (fun F => label (F.app _ (prismEdge (n := n) 0 0 le_rfl 0 1 (by decide)))) h'
    exact this.symm
  · let H := z ▷ Δ[1] ≫ pathFibreProduct.homotopy (classifyingPoint M) (classifyingPoint M)
    have h₀ : ι₀ ≫ H = SSet.const (classifyingVertex M) := by
      refine (ι₀_comp_assoc z _).trans ?_
      rw [homotopy_zero]
      exact (congrArg (· ≫ SSet.const (classifyingVertex M)) (hv
        (z ≫ (pathFibreProduct.fst (classifyingPoint M) (classifyingPoint M)).left)
        (stdSimplex.isTerminalObj₀.from _))).trans (SSet.comp_const _ _)
    have h₁ : ι₁ ≫ H = SSet.const (classifyingVertex M) := by
      refine (ι₁_comp_assoc z _).trans ?_
      rw [homotopy_one]
      exact (congrArg (· ≫ SSet.const (classifyingVertex M)) (hv
        (z ≫ (pathFibreProduct.snd (classifyingPoint M) (classifyingPoint M)).left)
        (stdSimplex.isTerminalObj₀.from _))).trans (SSet.comp_const _ _)
    refine ⟨label (H.app _ (prismEdge (n := n) 0 0 le_rfl 0 1 (by decide))), ?_⟩
    refine pathFibreProduct.hom_ext (hv _ _) (hv _ _) ((hv₁ _).2.2.trans ?_)
    exact (label_eq_of_ends H h₀ h₁).symm

end Classifying

end InfinityCat.FibrewisePathsSanity

end
