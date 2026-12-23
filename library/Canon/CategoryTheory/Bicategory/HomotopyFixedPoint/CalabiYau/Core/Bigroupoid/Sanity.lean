import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint.CalabiYau.Core.Bigroupoid
import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint.CalabiYau.Core.Sanity
import Canon.Models.ScaledIdentity
import Canon.Models.LineTwist

universe w v

namespace CalabiYauBigroupoidSanity

open CategoryTheory Bicategory Limits VectFdCalabiYau ScaledIdentity CalabiYauBigroupoid

/-- The object clauses (Definition 4.4), read off any object of the bigroupoid: the
trace of its Calabi–Yau category is cyclic, additive on direct sums, and its pairings are
non-degenerate.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18,
Definition 4.4.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem printed_objectClauses {K : Type w} [Field K] (C : CalabiYauBigroupoid.{w, v} K) :
    (∀ {X Y : C.cat.carrier} (f : X ⟶ Y) (g : Y ⟶ X),
      C.cat.trace X (f ≫ g) = C.cat.trace Y (g ≫ f)) ∧
    (∀ {X Y : C.cat.carrier} (f : X ⟶ X) (g : Y ⟶ Y),
      C.cat.trace (X ⊞ Y) (biprod.map f g) = C.cat.trace X f + C.cat.trace Y g) ∧
    ∀ X Y : C.cat.carrier, ((Linear.comp X Y X).compr₂ (C.cat.trace X)).Nondegenerate :=
  ⟨C.cat.trace_comp_comm, C.cat.trace_biprod, C.cat.nondegenerate⟩

/-- The object of the bigroupoid given by `Vect^fd_ℚ` with its ordinary trace `tr`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
noncomputable abbrev lineTrace : CalabiYauBigroupoid.{0, 0} ℚ :=
  ⟨⟨⟨vectFdScaled ℚ 1 one_ne_zero⟩⟩⟩

/-- The object of the bigroupoid given by `Vect^fd_ℚ` with the trace `2 tr`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
noncomputable abbrev twiceTrace : CalabiYauBigroupoid.{0, 0} ℚ :=
  ⟨⟨⟨vectFdScaled ℚ 2 two_ne_zero⟩⟩⟩

/-- There is no 1-cell of the bigroupoid from `(Vect^fd_ℚ, tr)` to `(Vect^fd_ℚ, 2 tr)`: a
Calabi–Yau functor `F` would give `2 · dim F(ℚ) = tr(𝟙_ℚ) = 1`. An object of the bigroupoid is
a category with its trace, not the bare category.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem isEmpty_oneCell_lineTrace_twiceTrace : IsEmpty (lineTrace ⟶ twiceTrace) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨_, _, htr⟩ := F.of.1.2
  have h1 : (vectFdScaled ℚ 2 two_ne_zero).trace _ ((Hom.functor F).map (𝟙 fdUnit)) =
      (vectFdScaled ℚ 1 one_ne_zero).trace fdUnit (𝟙 fdUnit) :=
    htr fdUnit (𝟙 _)
  have hL : Module.finrank ℚ (fdUnit : FGModuleCat.{0} ℚ) = 1 := by
    change Module.finrank ℚ (ULift.{0} ℚ) = 1
    simp
  rw [(Hom.functor F).map_id, vectFdScaled_trace_id, vectFdScaled_trace_id, hL] at h1
  generalize Module.finrank ℚ ((Hom.functor F).obj fdUnit) = n at h1
  have h3 : ((2 * n : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by
    push_cast at h1 ⊢
    linarith
  have h4 := Nat.cast_injective h3
  omega

/-- Through `objEquiv`, the Calabi–Yau categories `(Vect^fd_ℚ, tr)` and `(Vect^fd_ℚ, 2 tr)` give
two objects of the bigroupoid with the same underlying category that are different objects.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem objEquiv_symm_ne :
    (objEquiv.symm (vectFdScaled ℚ 1 one_ne_zero)).cat.carrier =
        (objEquiv.symm (vectFdScaled ℚ 2 two_ne_zero)).cat.carrier ∧
      objEquiv.symm (vectFdScaled ℚ 1 one_ne_zero) ≠
        objEquiv.symm (vectFdScaled ℚ 2 two_ne_zero) := by
  refine ⟨rfl, fun h => ?_⟩
  have h' : lineTrace = twiceTrace := h
  have := isEmpty_oneCell_lineTrace_twiceTrace
  rw [← h'] at this
  exact this.false (𝟙 lineTrace)

/-- The doubling 1-cell of `CY` from `(Vect^fd_ℚ, 2 tr)` to `(Vect^fd_ℚ, tr)`, a Calabi–Yau
functor, is not the Calabi–Yau functor of any 1-cell of the bigroupoid.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem doublingCell_not_mem_range_oneCellEquiv :
    (⟨InducedBicategory.mkHom (doubling (vectFdScaled ℚ 1 one_ne_zero)).toCatHom,
        CalabiYauCoreSanity.doubling_isCalabiYauFunctor⟩ :
        twiceTrace.as.as ⟶ lineTrace.as.as) ∉
      Set.range (fun F : twiceTrace ⟶ lineTrace => ((oneCellEquiv _ _) F).1) := by
  rintro ⟨F, hF⟩
  apply CalabiYauCoreSanity.doubling_not_isEquivalence
  have h := ((oneCellEquiv _ _) F).2
  rw [show ((oneCellEquiv _ _) F).1 = _ from hF] at h
  exact h

/-- Every 1-cell of the bigroupoid is an equivalence inside the bigroupoid: its Calabi–Yau
quasi-inverse is again a 1-cell of the bigroupoid, with unit and counit 2-cells of it.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem oneCell_mem_equivalenceClass {K : Type w} [Field K] {C D : CalabiYauBigroupoid.{w, v} K}
    (F : C ⟶ D) : (equivalenceClass (CalabiYauBigroupoid.{w, v} K)).mem F := by
  obtain ⟨G, ⟨η⟩, ⟨ε⟩⟩ := F.of.2
  let G' : D ⟶ C := ⟨⟨G, ⟨F.of.1, ⟨ε.symm⟩, ⟨η.symm⟩⟩⟩⟩
  exact ⟨G', ⟨Core.isoMk (PredicateSubbicategory.isoMk (f := 𝟙 C.as) (g := F.of ≫ G'.of) η)⟩,
    ⟨Core.isoMk (PredicateSubbicategory.isoMk (f := G'.of ≫ F.of) (g := 𝟙 D.as) ε)⟩⟩

/-- Every 2-cell of the bigroupoid is invertible.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem twoCell_isIso {K : Type w} [Field K] {C D : CalabiYauBigroupoid.{w, v} K} {F G : C ⟶ D}
    (α : F ⟶ G) : IsIso α :=
  inferInstance

/-- Composition of 1-cells of the bigroupoid is composition of the underlying functors, as in
`CY`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem functor_comp {K : Type w} [Field K] {C D E : CalabiYauBigroupoid.{w, v} K} (F : C ⟶ D)
    (G : D ⟶ E) : Hom.functor (F ≫ G) = Hom.functor F ⋙ Hom.functor G :=
  rfl

/-- Vertical composition of 2-cells of the bigroupoid is composition of natural isomorphisms.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem twoCellEquiv_comp {K : Type w} [Field K] {C D : CalabiYauBigroupoid.{w, v} K}
    {F G H : C ⟶ D} (α : F ⟶ G) (β : G ⟶ H) :
    twoCellEquiv F H (α ≫ β) = twoCellEquiv F G α ≪≫ twoCellEquiv G H β := by
  ext
  rfl

/-- The 2-cell `2 · id` of the bigroupoid on the identity 1-cell of `(Vect^fd_ℚ, tr)`: the natural
isomorphism of the identity functor that multiplies every object by `2`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
noncomputable def doubleTwoCell : 𝟙 lineTrace ⟶ 𝟙 lineTrace :=
  (twoCellEquiv _ _).symm (scaledIdIso (C := FGModuleCat.{0} ℚ) (2 : ℚ) two_ne_zero)

/-- The 2-cell `2 · id` is not the identity 2-cell: its component at the line `ℚ` has trace `2`,
the identity's has trace `1`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem doubleTwoCell_ne_id : doubleTwoCell ≠ 𝟙 (𝟙 lineTrace) := by
  intro h
  have h1 := congrArg (fun β => (vectFdScaled ℚ 1 one_ne_zero).trace fdUnit
    ((twoCellEquiv _ _ β).hom.app fdUnit)) h
  change (vectFdScaled ℚ 1 one_ne_zero).trace fdUnit ((2 : ℚ) • 𝟙 fdUnit) =
    (vectFdScaled ℚ 1 one_ne_zero).trace fdUnit (𝟙 fdUnit) at h1
  have hL : Module.finrank ℚ (fdUnit : FGModuleCat.{0} ℚ) = 1 := by
    change Module.finrank ℚ (ULift.{0} ℚ) = 1
    simp
  rw [map_smul, vectFdScaled_trace_id, hL] at h1
  norm_num at h1

/-- The component of the 2-cell `2 · id` at `ℚ²`, read through `twoCellEquiv`, has ordinary
trace `2 · dim ℚ² = 4`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem doubleTwoCell_trace_ratSq :
    (vectFdScaled ℚ 1 one_ne_zero).trace (FGModuleCat.of ℚ (ℚ × ℚ))
      ((twoCellEquiv _ _ doubleTwoCell).hom.app (FGModuleCat.of ℚ (ℚ × ℚ))) = 4 := by
  change (vectFdScaled ℚ 1 one_ne_zero).trace (FGModuleCat.of ℚ (ℚ × ℚ))
    ((2 : ℚ) • 𝟙 (FGModuleCat.of ℚ (ℚ × ℚ))) = 4
  have h2 : Module.finrank ℚ (FGModuleCat.of ℚ (ℚ × ℚ)) = 2 := by
    change Module.finrank ℚ (ℚ × ℚ) = 2
    simp [Module.finrank_prod, Module.finrank_self]
  rw [map_smul, vectFdScaled_trace_id, h2]
  norm_num

/-- A near-miss: the natural transformation of the identity functor of `Vect^fd_ℚ` with all
components zero is a 2-cell of `CY` (every natural transformation is), but no 2-cell of the
bigroupoid has it as its natural isomorphism: the 2-cells of the bigroupoid are invertible.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem no_twoCell_zero :
    ¬ ∃ α : 𝟙 lineTrace ⟶ 𝟙 lineTrace, ∀ X, (twoCellEquiv _ _ α).hom.app X = 0 := by
  rintro ⟨α, hα⟩
  have h := (twoCellEquiv _ _ α).hom_inv_id_app fdUnit
  rw [hα, Limits.zero_comp] at h
  have h2 := congrArg ((vectFdScaled ℚ 1 one_ne_zero).trace fdUnit) h
  have hL : Module.finrank ℚ (fdUnit : FGModuleCat.{0} ℚ) = 1 := by
    change Module.finrank ℚ (ULift.{0} ℚ) = 1
    simp
  rw [map_zero] at h2
  change (0 : ℚ) = (vectFdScaled ℚ 1 one_ne_zero).trace fdUnit (𝟙 fdUnit) at h2
  rw [vectFdScaled_trace_id, hL] at h2
  norm_num at h2

open ConjugationFunctor LineTwist in
/-- A 1-cell of the bigroupoid from `(Vect^fd_ℚ, tr)` to itself that is not the identity:
conjugation by `lineTwist` (`2 · 𝟙` on the lines, `𝟙` elsewhere), a Calabi–Yau functor by
cyclicity of the trace and an equivalence of categories.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
noncomputable def twistCell : lineTrace ⟶ lineTrace :=
  (oneCellEquiv _ _).symm ⟨⟨InducedBicategory.mkHom (conjFunctor lineTwist).toCatHom,
    isCalabiYauFunctor_conj (vectFdScaled ℚ 1 one_ne_zero) lineTwist⟩,
    inferInstanceAs (conjFunctor lineTwist).IsEquivalence⟩

open LineTwist in
/-- The 1-cell `twistCell` sends the morphism `(1, 0) : ℚ → ℚ²` to half of it: the value of its
functor on that morphism is `2⁻¹ • (1, 0)`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem twistCell_map_lineToPlane :
    (Hom.functor twistCell).map lineToPlane = (2 : ℚ)⁻¹ • lineToPlane := by
  have hL : Module.finrank ℚ (fdUnit : FGModuleCat.{0} ℚ) = 1 := by
    change Module.finrank ℚ (ULift.{0} ℚ) = 1
    simp
  have h2 : Module.finrank ℚ (FGModuleCat.of ℚ (ℚ × ℚ)) ≠ 1 := by
    change Module.finrank ℚ (ℚ × ℚ) ≠ 1
    simp [Module.finrank_prod, Module.finrank_self]
  change (lineTwist fdUnit).inv ≫ lineToPlane ≫ (lineTwist (FGModuleCat.of ℚ (ℚ × ℚ))).hom = _
  rw [lineTwist_of_finrank_eq_one hL, lineTwist_of_finrank_ne_one h2, Iso.app_inv,
    ScaledIdentity.scaledIdIso_inv_app, Iso.refl_hom, Category.comp_id, Linear.smul_comp,
    Category.id_comp]

open LineTwist in
/-- The 1-cell `twistCell` is not the identity 1-cell of `(Vect^fd_ℚ, tr)`: its functor moves
the morphism `(1, 0) : ℚ → ℚ²` to `2⁻¹ • (1, 0)`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem twistCell_ne_id : twistCell ≠ 𝟙 lineTrace := by
  intro h
  have hv := Functor.congr_hom (congrArg Hom.functor h) lineToPlane
  rw [twistCell_map_lineToPlane] at hv
  change (2 : ℚ)⁻¹ • lineToPlane =
    eqToHom (rfl : (fdUnit : FGModuleCat.{0} ℚ) = fdUnit) ≫ lineToPlane ≫
      eqToHom (rfl : FGModuleCat.of ℚ (ℚ × ℚ) = FGModuleCat.of ℚ (ℚ × ℚ)) at hv
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hv
  have h3 : ((2 : ℚ)⁻¹ - 1) • lineToPlane = 0 := by
    rw [sub_smul, hv, one_smul, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · norm_num at h4
  · exact lineToPlane_ne_zero h4

open ConjugationFunctor LineTwist in
/-- The 1-cell `twistCell` is isomorphic to the identity 1-cell in the bigroupoid: the family
`lineTwist` is a natural isomorphism from the identity functor to its functor.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, pdf p. 18, proof
of Corollary 4.6.
Catalogue: qt-def-bigroupoid-of-calabi-yau-objects. -/
theorem twistCell_twoCell_from_id : Nonempty (𝟙 lineTrace ⟶ twistCell) :=
  ⟨(twoCellEquiv _ _).symm (conjIso lineTwist)⟩

end CalabiYauBigroupoidSanity
