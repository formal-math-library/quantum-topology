/-
The varieties of Cautis and Kamnitzer as diagrams of graded rings.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Torus
import Canon.AlgebraicGeometry.EquivariantSheaf.GradedRingDiagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Weight
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Stack

/-!
# The torus-stable affine cover of `Y_n`

A word in the two blocks gives a chart of `Y_n`: the chains framed by the basis vectors which the
word stacks up.  These `2 ^ n` charts are stable under the torus and cover `Y_n`, and the
intersection of a set of them is affine, with the ring over which the chain framed by all of them
is universal.  This gives `Y_n` with its action as a diagram of graded rings.

## Main definitions

* `CautisKamnitzer.ChartSet n`: the sets of charts.
* `CautisKamnitzer.chartChain`: the universal chain over an intersection of charts.
* `CautisKamnitzer.chartDiagram`: the diagram of graded rings.
-/

noncomputable section

open LaurentPolynomial LaurentCoaction AlgebraicGeometry

namespace CautisKamnitzer

open Chain

/-- The non-empty sets of words of length `n` in the two blocks.  They index the opens of the
cover of `Y_n` by `2 ^ n` charts that is closed under intersections.

See more: standard textbooks
Convention: a set of charts stands for their intersection, also when two sets have the same intersection. -/
abbrev ChartSet (n : ℕ) : Type := {S : Finset (Fin n → Fin 2) // S.Nonempty}

variable {N n : ℕ} (hn : n ≤ N)

/-- The frame of a word. -/
def wordFrame (v : Fin n → Fin 2) : Frame N n :=
  stackFrame (fun k => if h : k < n then v ⟨k, h⟩ else 0) hn

/-- The frames of a set of words. -/
def chartFrames (U : ChartSet n) : Finset (Frame N n) :=
  U.1.image (wordFrame hn)

/-- The functions on the intersection of the charts of `U`: a localisation of those on one of
them. -/
abbrev chartOverlap (U : ChartSet n) : Type :=
  OverlapRing (wordFrame hn U.2.choose) (chartFrames hn U)

/-- The universal chain over the intersection of the charts of `U`. -/
def chartChain (U : ChartSet n) : Chain (chartOverlap hn U) N n :=
  overlapChain (wordFrame hn U.2.choose) (chartFrames hn U)

/-- It is universal. -/
theorem isUniversalFor_chartChain (U : ChartSet n) :
    (chartChain hn U).IsUniversalFor (chartFrames hn U) :=
  isUniversalFor_overlapChain (Finset.mem_image_of_mem _ U.2.choose_spec)

section Restriction

variable {U V : ChartSet n} (h : U ≤ V)

include h in
/-- A smaller intersection has a universal chain in each chart of the larger. -/
theorem isFramedBy_chartChain_of_le (s : Frame N n) (hs : s ∈ chartFrames hn U) :
    (chartChain hn V).IsFramedBy s :=
  (isUniversalFor_chartChain hn V).1 s (Finset.image_subset_image h hs)

include h in
/-- Exactly one map carries the universal chain on an intersection to that on a smaller one. -/
theorem existsUnique_chartRes :
    ∃! φ : chartOverlap hn U →ₐ[ℂ] chartOverlap hn V,
      (chartChain hn U).map φ.toRingHom = chartChain hn V :=
  (isUniversalFor_chartChain hn U).2 _ (chartChain hn V) (isFramedBy_chartChain_of_le hn h)

/-- The restriction to a smaller intersection: the map which classifies its universal chain. -/
def chartRes : chartOverlap hn U →ₐ[ℂ] chartOverlap hn V :=
  Exists.choose (existsUnique_chartRes hn h)

/-- The restriction carries one universal chain to the other. -/
theorem map_chartRes :
    (chartChain hn U).map (chartRes hn h).toRingHom = chartChain hn V :=
  (Exists.choose_spec (existsUnique_chartRes hn h)).1

/-- Points of a smaller intersection are points of the larger one with the same chain. -/
theorem map_comp_chartRes {A : Type} [CommRing A] [Algebra ℂ A] (ψ : chartOverlap hn V →ₐ[ℂ] A) :
    (chartChain hn U).map (ψ.comp (chartRes hn h)).toRingHom =
      (chartChain hn V).map ψ.toRingHom :=
  ((chartChain hn U).map_map (chartRes hn h).toRingHom ψ.toRingHom).symm.trans
    (congrArg (fun M => Chain.map ψ.toRingHom M) (map_chartRes hn h))

end Restriction

variable (d : ℤ) (w : Fin 2 → ℤ)

/-- The negatives of the weights grow by `-d`. -/
theorem isWeight_neg_torusWeight :
    IsWeight (fun p : Fin 2 × Fin N => -torusWeight d w p) (-d) := fun b j h => by
  simp only [torusWeight]
  push_cast
  ring

/-- Exactly one coaction carries every member `L` of the universal chain to `T ^ (-weight) L`, the
coordinate of a basis vector being multiplied by `T` to the power minus its weight. -/
theorem existsUnique_chartCoaction (U : ChartSet n) :
    ∃! ρ : chartOverlap hn U →ₐ[ℂ] (chartOverlap hn U)[T;T⁻¹],
      (∀ i, ((chartChain hn U).map ρ.toRingHom).space i = (((chartChain hn U).map C).space i).map
        (scaleEquiv fun p => unitT (chartOverlap hn U) ^ (-torusWeight d w p)).toLinearMap) ∧
      IsCoaction ρ := by
  obtain ⟨ρ, hρ, hco⟩ :=
    (isUniversalFor_chartChain hn U).exists_isCoaction (isWeight_neg_torusWeight d w)
  exact ⟨ρ, ⟨fun i => congrArg (fun L : Chain _ N n => L.space i) hρ, hco⟩, fun σ hσ =>
    (isUniversalFor_chartChain hn U).algHom_ext ((Chain.ext (funext hσ.1)).trans hρ.symm)⟩

/-- The coaction of the torus on an intersection: it classifies the universal chain moved by
`T⁻¹`, as `t` sends a function `f` to `x ↦ f (t⁻¹ x)`. -/
def chartCoaction (U : ChartSet n) :
    chartOverlap hn U →ₐ[ℂ] (chartOverlap hn U)[T;T⁻¹] :=
  Exists.choose (existsUnique_chartCoaction hn d w U)

/-- What the coaction classifies, and that it is a coaction. -/
theorem chartCoaction_spec (U : ChartSet n) :
    (chartChain hn U).map (chartCoaction hn d w U).toRingHom =
        ((chartChain hn U).map C).scale
          ((isWeight_neg_torusWeight d w).isShiftCompatible (unitT (chartOverlap hn U))) ∧
      IsCoaction (chartCoaction hn d w U) :=
  ⟨Chain.ext (funext (Exists.choose_spec (existsUnique_chartCoaction hn d w U)).1.1),
    (Exists.choose_spec (existsUnique_chartCoaction hn d w U)).1.2⟩

/-- **`Y_n` with its torus action**, as the diagram of the graded rings of functions on the
intersections of its stack charts, smaller intersections coming later in the order.  A function
has weight `k` when `f (t⁻¹ x) = t ^ k f x` for the action with weights `d` and `w`.

See more: cautis-kamnitzer-knot-homology-derived p.4
Convention: the variety is recorded by its cover by 2^n stable affine charts and their intersections; any weights d, w are allowed; the page's action is d = -2, w = ![-2, -2]; functions transform by (t f)(x) = f(t⁻¹ x). -/
def chartDiagram : GradedRingDiagram (ChartSet n) where
  ring := chartOverlap hn
  res h := chartRes hn h
  res_self U f := DFunLike.congr_fun
    ((isUniversalFor_chartChain hn U).algHom_ext (φ := chartRes hn le_rfl) (ψ := AlgHom.id ℂ _)
      ((map_chartRes hn le_rfl).trans (chartChain hn U).map_id.symm)) f
  res_trans {U V W} h h' f := DFunLike.congr_fun
    ((isUniversalFor_chartChain hn U).algHom_ext
      (φ := (chartRes hn h').comp (chartRes hn h)) (ψ := chartRes hn (h.trans h'))
      ((((chartChain hn U).map_map (chartRes hn h).toRingHom (chartRes hn h').toRingHom).symm.trans
        (by rw [map_chartRes, map_chartRes])).trans (map_chartRes hn (h.trans h')).symm)) f
  coaction := chartCoaction hn d w
  isCoaction U := (chartCoaction_spec hn d w U).2
  res_equivariant {U V} h f :=
    (isUniversalFor_chartChain hn U).coaction_natural (isWeight_neg_torusWeight d w)
      (map_chartRes hn h) (chartCoaction_spec hn d w U).1 (chartCoaction_spec hn d w V).1 f

end CautisKamnitzer

end
