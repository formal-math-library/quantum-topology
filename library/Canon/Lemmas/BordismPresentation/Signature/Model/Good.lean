/-
Representatives of 2-morphisms whose closed-up 3-manifold retracts onto an end.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.Bordism.BoundingRestrict

/-!
# Good representatives

A representative `x` of a 2-morphism from `f` to `g` is good at its target when its closed-up
3-manifold retracts onto the bounding 3-manifold of `g`, each cylinder over the bounding surface
of an end being projected to that surface.  Then the cohomology of the bounding manifold of `g`
restricts into that of the rest of the closed-up manifold, so that the signature weights of a
vertical composite along `g` add.

## Main definitions

* `BordismPresentation.Signature.IsTargetGood`, `BordismPresentation.Signature.IsSourceGood`.

## Main results

* `IsTargetGood.of_equiv`, `IsSourceGood.of_equiv`: goodness passes to equivalent
  representatives.
* `exists_continuous_of_images`: maps defined on the halves of a gluing give maps on a space
  whose image lies in the halves.
* `exists_boundaryPoint_of_mem_boundary`: boundary points of a piece gluing come from boundary
  points of the halves.
-/

open scoped Manifold ContDiff
open Set Function Topology BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

variable {A B : Obj} {f g : Hom A B}

/-- The closed-up 3-manifold of `x` retracts onto the bounding 3-manifold of the target, each
cylinder over the bounding surface of an end going to that surface by the projection. -/
def IsTargetGood (x : TwoHom f g) : Prop :=
  ∃ r : x.closed.carrier → g.bounding.carrier, Continuous r ∧
    (∀ w, r (x.inclTarget w) = w) ∧
    (∀ u p, r (x.inclIn (u, p)) = g.boundaryIncl (g.inclIn p)) ∧
    ∀ u p, r (x.inclOut (u, p)) = g.boundaryIncl (g.inclOut p)

/-- The closed-up 3-manifold of `x` retracts onto the bounding 3-manifold of the source, each
cylinder over the bounding surface of an end going to that surface by the projection. -/
def IsSourceGood (x : TwoHom f g) : Prop :=
  ∃ r : x.closed.carrier → f.bounding.carrier, Continuous r ∧
    (∀ w, r (x.inclSource w) = w) ∧
    (∀ u p, r (x.inclIn (u, p)) = f.boundaryIncl (f.inclIn p)) ∧
    ∀ u p, r (x.inclOut (u, p)) = f.boundaryIncl (f.inclOut p)

/-- A representative equivalent to one good at the target is good at the target. -/
theorem IsTargetGood.of_equiv {x y : TwoHom f g} (hx : IsTargetGood x) (h : x.Equiv y) :
    IsTargetGood y := by
  obtain ⟨r, hr, hT, hI, hO⟩ := hx
  obtain ⟨-, φ, -, ⟨-, -, -, eI, eO, eT⟩, -⟩ := h
  refine ⟨r ∘ φ.symm, hr.comp φ.symm.continuous, fun w => ?_, fun u p => ?_, fun u p => ?_⟩
  · rw [comp_apply, ← eT w, φ.symm_apply_apply, hT]
  · exact (congrArg r ((congrArg φ.symm (eI (u, p))).symm.trans (φ.symm_apply_apply _))).trans
      (hI u p)
  · exact (congrArg r ((congrArg φ.symm (eO (u, p))).symm.trans (φ.symm_apply_apply _))).trans
      (hO u p)

/-- A representative equivalent to one good at the source is good at the source. -/
theorem IsSourceGood.of_equiv {x y : TwoHom f g} (hx : IsSourceGood x) (h : x.Equiv y) :
    IsSourceGood y := by
  obtain ⟨r, hr, hS, hI, hO⟩ := hx
  obtain ⟨-, φ, -, ⟨-, -, eS, eI, eO, -⟩, -⟩ := h
  refine ⟨r ∘ φ.symm, hr.comp φ.symm.continuous, fun w => ?_, fun u p => ?_, fun u p => ?_⟩
  · rw [comp_apply, ← eS w, φ.symm_apply_apply, hS]
  · exact (congrArg r ((congrArg φ.symm (eI (u, p))).symm.trans (φ.symm_apply_apply _))).trans
      (hI u p)
  · exact (congrArg r ((congrArg φ.symm (eO (u, p))).symm.trans (φ.symm_apply_apply _))).trans
      (hO u p)

/-- A representative to which one good at the target is equivalent is good at the target. -/
theorem IsTargetGood.of_equiv' {x y : TwoHom f g} (hy : IsTargetGood y) (h : x.Equiv y) :
    IsTargetGood x := by
  obtain ⟨r, hr, hT, hI, hO⟩ := hy
  obtain ⟨-, φ, -, ⟨-, -, -, eI, eO, eT⟩, -⟩ := h
  exact ⟨r ∘ φ, hr.comp φ.continuous, fun w => by rw [comp_apply, eT, hT],
    fun u p => (congrArg r (eI (u, p))).trans (hI u p),
    fun u p => (congrArg r (eO (u, p))).trans (hO u p)⟩

/-- A representative to which one good at the source is equivalent is good at the source. -/
theorem IsSourceGood.of_equiv' {x y : TwoHom f g} (hy : IsSourceGood y) (h : x.Equiv y) :
    IsSourceGood x := by
  obtain ⟨r, hr, hS, hI, hO⟩ := hy
  obtain ⟨-, φ, -, ⟨-, -, eS, eI, eO, -⟩, -⟩ := h
  exact ⟨r ∘ φ, hr.comp φ.continuous, fun w => by rw [comp_apply, eS, hS],
    fun u p => (congrArg r (eI (u, p))).trans (hI u p),
    fun u p => (congrArg r (eO (u, p))).trans (hO u p)⟩

/-- Goodness at the target belongs to the class of the representative. -/
theorem isTargetGood_iff_of_mk_eq {x y : TwoHom f g} (h : TwoClass.mk x = TwoClass.mk y) :
    IsTargetGood x ↔ IsTargetGood y := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact ⟨fun hx => hx.of_equiv h, fun hy => hy.of_equiv' h⟩
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Goodness at the source belongs to the class of the representative. -/
theorem isSourceGood_iff_of_mk_eq {x y : TwoHom f g} (h : TwoClass.mk x = TwoClass.mk y) :
    IsSourceGood x ↔ IsSourceGood y := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact ⟨fun hx => hx.of_equiv h, fun hy => hy.of_equiv' h⟩
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two maps on closed pieces of `Z` which agree where the pieces meet give a map on a space
whose image lies in the pieces. -/
theorem exists_continuous_of_images {X P Q Z T : Type*} [TopologicalSpace X] [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace Z] [TopologicalSpace T] {e : P → Z} {e' : Q → Z}
    (he : IsClosedEmbedding e) (he' : IsClosedEmbedding e') {b : X → Z} (hb : Continuous b)
    (hcov : ∀ x, b x ∈ range e ∪ range e') {u : P → T} {v : Q → T} (hu : Continuous u)
    (hv : Continuous v) (huv : ∀ p q, e p = e' q → u p = v q) :
    ∃ w : X → T, Continuous w ∧ (∀ x p, b x = e p → w x = u p) ∧
      ∀ x q, b x = e' q → w x = v q := by
  have hmem : ∀ x, ∃ t, (∀ p, b x = e p → u p = t) ∧ ∀ q, b x = e' q → v q = t := fun x => by
    rcases hcov x with ⟨p, hp⟩ | ⟨q, hq⟩
    · exact ⟨u p, fun p' h => by rw [he.injective (h.symm.trans hp.symm)],
        fun q h => (huv p q (hp.trans h)).symm⟩
    · exact ⟨v q, fun p h => huv p q (h.symm.trans hq.symm),
        fun q' h => by rw [he'.injective (h.symm.trans hq.symm)]⟩
  choose w hwu hwv using hmem
  refine ⟨w, continuous_iff_isClosed.2 fun C hC => ?_, fun x p h => (hwu x p h).symm,
    fun x q h => (hwv x q h).symm⟩
  have hpre : w ⁻¹' C = b ⁻¹' (e '' (u ⁻¹' C) ∪ e' '' (v ⁻¹' C)) := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · rcases hcov x with ⟨p, hp⟩ | ⟨q, hq⟩
      · exact Or.inl ⟨p, show u p ∈ C by rw [hwu x p hp.symm]; exact hx, hp⟩
      · exact Or.inr ⟨q, show v q ∈ C by rw [hwv x q hq.symm]; exact hx, hq⟩
    · rintro (⟨p, hp, h⟩ | ⟨q, hq, h⟩)
      · show w x ∈ C
        rw [← hwu x p h.symm]
        exact hp
      · show w x ∈ C
        rw [← hwv x q h.symm]
        exact hq
  rw [hpre]
  exact ((he.isClosedMap _ (hC.preimage hu)).union (he'.isClosedMap _ (hC.preimage hv))).preimage hb

section Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) Z]
  [IsManifold ((𝓡∂ 1).prod I) ∞ Z] {oZ : Manifold.Orientation ((𝓡∂ 1).prod I) Z}
  {W : Bounding I P o} {Y : Bounding I P' o'} {e : F → P} {e' : F → P'}
  {j : W.carrier → Z} {j' : Y.carrier → Z}

/-- A boundary point of a piece gluing lies in the image of the boundary of a half. -/
theorem exists_boundaryPoint_of_mem_boundary
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation oZ j j')
    {z : Z} (hz : z ∈ ((𝓡∂ 1).prod I).boundary Z) :
    z ∈ range (fun p => j (W.collar (Manifold.halfLineMk 0, p))) ∪
      range fun p => j' (Y.collar (Manifold.halfLineMk 0, p)) := by
  have h0 : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = Manifold.halfLineMk 0 := fun t ht =>
    Manifold.halfLine_ext (ht.trans (by simp))
  rcases hj.2.2.1.1.ge (mem_univ z) with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · by_cases ha : a ∈ (W.collar ∘ Prod.map id e) '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, y⟩, ht, rfl⟩ := ha
      exact Or.inl ⟨e y, by simp [h0 t ht]⟩
    · have h : a ∈ ((𝓡∂ 1).prod I).boundary W.carrier :=
        ((hj.2.2.2.1 a ha).1.isBoundaryPoint_iff (by simp)).2 hz
      rw [W.boundary_eq] at h
      obtain ⟨⟨t, x⟩, ht, rfl⟩ := h
      exact Or.inl ⟨x, by simp [h0 t ht]⟩
  · by_cases ha : a ∈ (Y.collar ∘ Prod.map id e') '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, y⟩, ht, rfl⟩ := ha
      exact Or.inr ⟨e' y, by simp [h0 t ht]⟩
    · have h : a ∈ ((𝓡∂ 1).prod I).boundary Y.carrier :=
        ((hj.2.2.2.2.1 a ha).1.isBoundaryPoint_iff (by simp)).2 hz
      rw [Y.boundary_eq] at h
      obtain ⟨⟨t, x⟩, ht, rfl⟩ := h
      exact Or.inr ⟨x, by simp [h0 t ht]⟩

end Boundary

/-- The inclusion of a closed-up 3-manifold as the boundary of its bounding 4-manifold is a
closed embedding. -/
theorem isClosedEmbedding_boundaryIncl (x : TwoHom f g) : IsClosedEmbedding x.boundaryIncl :=
  (x.bounding.isOpenEmbedding_collar.continuous.comp
      (continuous_const.prodMk continuous_id)).isClosedEmbedding
    fun _ _ h => congrArg Prod.snd (x.bounding.injective_collar h)

/-- The closed-up 3-manifold is the boundary of the bounding 4-manifold. -/
theorem boundaryIncl_mem_boundary (x : TwoHom f g) (q : x.closed.carrier) :
    x.boundaryIncl q ∈
      ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))).boundary x.bounding.carrier :=
  (x.bounding.collar_mem_boundary_iff _ _).2 (by simp)

end BordismPresentation.Signature
