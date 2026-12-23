/-
The locus of a cap composed with its cup.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Diagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPairIdeal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.StructureSheafSections

/-!
# The locus of a cap composed with its cup

In `Y_{n+2} × (Y_n × Y_n)` the longer chains related by the cap at `i` to both shorter ones form
the intersection of the two correspondences in the composite of a cap with its cup, the factor of
the middle chains first.  Over a product of intersections of charts it is cut out by
`CautisKamnitzer.capPairIdeal` of the universal chains, and its structure sheaf is coherent.

## Main definitions and results

* `CautisKamnitzer.bubbleIdeal`, with `forall_mem_bubbleIdeal_iff`, `res_mem_bubbleIdeal`,
  `coeff_mem_bubbleIdeal`.
* `CautisKamnitzer.bubbleSheaf`: the structure sheaf, with `isCoherent_bubbleSheaf`.
* `CautisKamnitzer.isLocusRing_bubbleIdeal`: its rings.
-/

noncomputable section

open LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace CautisKamnitzer

open Chain Algebra.TensorProduct

variable {N n : ℕ} (hN : n + 2 ≤ N) (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- The product of the chart diagrams of the middle and the two outer factors. -/
abbrev bubbleDiagram : GradedRingDiagram (ChartSet (n + 2) × (ChartSet n × ChartSet n)) :=
  (chartDiagram hN d w).prod ((chartDiagram hn d w).prod (chartDiagram hn d w))

/-- The functions that vanish wherever the longer chain is related to both shorter ones. -/
def bubbleIdeal (i : ℕ) (U : ChartSet (n + 2) × (ChartSet n × ChartSet n)) :
    Ideal ((bubbleDiagram hN hn d w).ring U) :=
  capPairIdeal (chartChain hN U.1) (chartChain hn U.2.1) (chartChain hn U.2.2) i

variable {i : ℕ}

/-- The ideal cuts out the locus. -/
theorem forall_mem_bubbleIdeal_iff (U : ChartSet (n + 2) × (ChartSet n × ChartSet n)) {A : Type}
    [CommRing A] [Algebra ℂ A] (φ : (bubbleDiagram hN hn d w).ring U →ₐ[ℂ] A) :
    (∀ x ∈ bubbleIdeal hN hn d w i U, φ x = 0) ↔
      IsCapPairPoint (chartChain hN U.1) (chartChain hn U.2.1) (chartChain hn U.2.2) i φ :=
  forall_mem_capPairIdeal_iff hN
    ((isUniversalFor_chartChain hN U.1).1 _ (nonempty_chartFrames hN U.1).choose_spec)
    ((isUniversalFor_chartChain hn U.2.1).1 _ (nonempty_chartFrames hn U.2.1).choose_spec)
    ((isUniversalFor_chartChain hn U.2.2).1 _ (nonempty_chartFrames hn U.2.2).choose_spec) φ

/-- Restriction keeps these ideals. -/
theorem res_mem_bubbleIdeal {U V : ChartSet (n + 2) × (ChartSet n × ChartSet n)} (h : U ≤ V)
    (x) (hx : x ∈ bubbleIdeal hN hn d w i U) :
    (bubbleDiagram hN hn d w).res h x ∈ bubbleIdeal hN hn d w i V :=
  map_mem_capPairIdeal (map_chartRes hN h.1) (map_chartRes hn h.2.1) (map_chartRes hn h.2.2) hx

/-- Restriction moves a point of the locus to one of the locus. -/
theorem isCapPairPoint_comp_res {U V : ChartSet (n + 2) × (ChartSet n × ChartSet n)} (h : U ≤ V)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (φ : chartOverlap hN V.1 ⊗[ℂ] (chartOverlap hn V.2.1 ⊗[ℂ] chartOverlap hn V.2.2) →ₐ[ℂ] A) :
    IsCapPairPoint (chartChain hN U.1) (chartChain hn U.2.1) (chartChain hn U.2.2) i
        (φ.comp (map (chartRes hN h.1) (map (chartRes hn h.2.1) (chartRes hn h.2.2)))) ↔
      IsCapPairPoint (chartChain hN V.1) (chartChain hn V.2.1) (chartChain hn V.2.2) i φ := by
  rw [isCapPairPoint_comp_map, map_chartRes hN h.1, map_chartRes hn h.2.1, map_chartRes hn h.2.2]

/-- The ideals contain the parts of pure weight of their functions. -/
theorem coeff_mem_bubbleIdeal {U : ChartSet (n + 2) × (ChartSet n × ChartSet n)}
    (x : (bubbleDiagram hN hn d w).ring U) (hx : x ∈ bubbleIdeal hN hn d w i U) (e : ℤ) :
    ((bubbleDiagram hN hn d w).coaction U x).coeff e ∈ bubbleIdeal hN hn d w i U := by
  refine coeff_mem_of_closed ((bubbleDiagram hN hn d w).coaction U)
    (I := bubbleIdeal hN hn d w i U) (fun A _ _ φ hφ y hy => hy A[T;T⁻¹] _ ?_) hx e
  obtain ⟨hl, hr⟩ := (forall_mem_bubbleIdeal_iff hN hn d w U
      ((IsScalarTower.toAlgHom ℂ A A[T;T⁻¹]).comp φ)).1
    fun y hy => by
      show IsScalarTower.toAlgHom ℂ A A[T;T⁻¹] (φ y) = 0
      rw [hφ y hy, map_zero]
  have hu := (isWeight_neg_torusWeight (N := N) d w).isShiftCompatible (unitT A)
  have hscale {M : Chain A[T;T⁻¹] N n} {L : Chain A[T;T⁻¹] N (n + 2)} (h : CapRel i M L) :
      CapRel i (M.scale hu) (L.scale hu) :=
    ⟨fun k hk => by rw [member_scale, member_scale, h.1 k hk], fun k hk hk' => by
      rw [member_scale, member_scale, h.2 k hk hk', map_scaleEquiv_comap_shift hu]⟩
  have e₀ : ((mapCoeff φ).comp ((bubbleDiagram hN hn d w).coaction U)).comp includeLeft =
      (mapCoeff (φ.comp includeLeft)).comp (chartCoaction hN d w U.1) :=
    mapCoeff_prodCoaction_left (X := chartDiagram hN d w)
      (Y := (chartDiagram hn d w).prod (chartDiagram hn d w)) φ
  have e' : ((mapCoeff φ).comp ((bubbleDiagram hN hn d w).coaction U)).comp includeRight =
      (mapCoeff (φ.comp includeRight)).comp
        (((chartDiagram hn d w).prod (chartDiagram hn d w)).coaction U.2) :=
    mapCoeff_prodCoaction_right (X := chartDiagram hN d w)
      (Y := (chartDiagram hn d w).prod (chartDiagram hn d w)) φ
  have e₁ : ((mapCoeff φ).comp ((bubbleDiagram hN hn d w).coaction U)).comp (fstOfPair _ _ _) =
      (mapCoeff (φ.comp (fstOfPair _ _ _))).comp (chartCoaction hn d w U.2.1) :=
    (congrArg (·.comp includeLeft) e').trans
      (mapCoeff_prodCoaction_left (X := chartDiagram hn d w) (Y := chartDiagram hn d w) _)
  have e₂ : ((mapCoeff φ).comp ((bubbleDiagram hN hn d w).coaction U)).comp (sndOfPair _ _ _) =
      (mapCoeff (φ.comp (sndOfPair _ _ _))).comp (chartCoaction hn d w U.2.2) :=
    (congrArg (·.comp includeRight) e').trans
      (mapCoeff_prodCoaction_right (X := chartDiagram hn d w) (Y := chartDiagram hn d w) _)
  refine ⟨?_, ?_⟩
  · erw [e₁, e₀, map_mapCoeff_chartCoaction, map_mapCoeff_chartCoaction]
    refine hscale ?_
    rw [Chain.map_map _ C, Chain.map_map _ C]
    exact hl
  · erw [e₂, e₀, map_mapCoeff_chartCoaction, map_mapCoeff_chartCoaction]
    refine hscale ?_
    rw [Chain.map_map _ C, Chain.map_map _ C]
    exact hr

/-- **The structure sheaf of the locus.** -/
abbrev bubbleSheaf (i : ℕ) : (bubbleDiagram hN hn d w).Modules :=
  structureSheaf (X := bubbleDiagram hN hn d w) (bubbleIdeal hN hn d w i)
    fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx

/-- The ideals are generated by restrictions of their homogeneous functions. -/
theorem bubbleIdeal_le_span {U V : ChartSet (n + 2) × (ChartSet n × ChartSet n)} (h : U ≤ V) :
    bubbleIdeal hN hn d w i V ≤ Ideal.span ((bubbleDiagram hN hn d w).res h ''
      {x | x ∈ bubbleIdeal hN hn d w i U ∧ ∃ e, x ∈ (bubbleDiagram hN hn d w).piece U e}) :=
  ideal_le_span_homogeneous (X := bubbleDiagram hN hn d w) h
    (I := bubbleIdeal hN hn d w i U)
    (fun x hx => mem_span_image_of_closed ((bubbleDiagram hN hn d w).res h)
      (fun A _ _ φ => (forall_mem_bubbleIdeal_iff hN hn d w U φ).1)
      fun A _ _ φ hφ => hx A φ ((isCapPairPoint_comp_res hN hn h φ).1 hφ))
    fun x hx e => coeff_mem_bubbleIdeal hN hn d w x hx e

/-- **The structure sheaf of the locus is coherent.** -/
theorem isCoherent_bubbleSheaf [IsNoetherianFlat (bubbleDiagram hN hn d w)] :
    IsCoherent (bubbleSheaf hN hn d w i) :=
  Subquotient.isCoherent_toModule ((Subquotient.isQuasicoherent_unit _).restrictTo fun h =>
    bubbleIdeal_le_span hN hn d w h)

/-- **The rings of the locus** are those of the correspondence over the charts of both shorter
factors. -/
theorem isLocusRing_bubbleIdeal (U : ChartSet (n + 2) × (ChartSet n × ChartSet n)) {B : Type}
    [CommRing B] [Algebra ℂ B] (π : (bubbleDiagram hN hn d w).ring U →ₐ[ℂ] B)
    (hπ : Function.Surjective π) (hker : ∀ x, π x = 0 ↔ x ∈ bubbleIdeal hN hn d w i U) :
    (chartChain hn U.2.1).map (π.comp (fstOfPair _ _ _)).toRingHom =
        (chartChain hn U.2.2).map (π.comp (sndOfPair _ _ _)).toRingHom ∧
      IsLocusRing (fun C _ M L => CapRel i (A := C) M L)
        (chartFrames hn U.2.1 ∪ chartFrames hn U.2.2) (chartFrames hN U.1)
        ((chartChain hn U.2.1).map (π.comp (fstOfPair _ _ _)).toRingHom)
        ((chartChain hN U.1).map (π.comp includeLeft).toRingHom) :=
  isLocusRing_capPairIdeal hN (nonempty_chartFrames hN U.1) (nonempty_chartFrames hn U.2.1)
    (nonempty_chartFrames hn U.2.2) (isUniversalFor_chartChain hN U.1)
    (isUniversalFor_chartChain hn U.2.1) (isUniversalFor_chartChain hn U.2.2) π hπ hker

end CautisKamnitzer
