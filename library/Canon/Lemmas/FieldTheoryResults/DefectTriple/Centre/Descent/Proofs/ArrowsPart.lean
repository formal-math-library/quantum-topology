/-
Parts of spaces of arrows of a right fibration.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalCofinal

/-!
# Parts of spaces of arrows of a right fibration

The maps from a shape `P` into a right fibration `π : A ⟶ X` lift along a right anodyne inclusion
with any given values at a vertex of `P`.  So the part of them with values at that vertex in a
Kan part of a fibre and images in a class of maps into `X` is a right fibration over that class.

## Main definitions and results

* `SSet.arrowsPart`: the part of `(ihom P).obj A` given by a part at a vertex and a part of
  `(ihom P).obj X`.
* `SSet.exists_arrows_lift`: lifts with given values at a vertex.
* `SSet.isRightFibration_arrowsPartToBase`: the part is a right fibration over its base.

See more: Lurie, *Higher topos theory*, Corollary 2.1.2.9.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet

variable {P A X D : SSet.{u}}

/-- The simplicial subset at a vertex. -/
abbrev vertexImage (v : P _⦋0⦌) : P.Subcomplex :=
  Subcomplex.range (SSet.const v : (Δ[0] : SSet.{u}) ⟶ P)

/-- The endpoint `1` of the interval, as the image of its vertex. -/
theorem vertexImage_one :
    vertexImage (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) =
      Λ[1, Fin.last 1] := by
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩)
  · rintro ⟨z, rfl⟩
    rw [mem_horn_iff, ne_eq, Set.eq_univ_iff_forall, not_forall]
    refine ⟨(0 : Fin 2), ?_⟩
    rintro (⟨k, hk⟩ | h)
    · exact absurd (show (1 : Fin 2) = 0 from hk) (by simp)
    · exact absurd h (by decide)
  · refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), stdSimplex.ext _ _ fun k ↦ ?_⟩
    by_contra hne
    rw [mem_horn_iff] at hx
    refine hx (Set.eq_univ_of_forall fun j ↦ ?_)
    fin_cases j
    · exact Or.inl ⟨k, (Fin.exists_fin_two.1 ⟨stdSimplex.asOrderHom x k, rfl⟩).resolve_right
        fun h ↦ hne h.symm⟩
    · exact Or.inr rfl

/-- The product of a vertex with a horn of positive index is right anodyne. -/
theorem rightAnodyne_vertexImage_unionProd (v : P _⦋0⦌) {C : D.Subcomplex}
    (hC : rightAnodyne C.ι) : rightAnodyne ((vertexImage v).unionProd C).ι := by
  refine (rightAnodyne.arrow_mk_iso_iff ?_).1 (rightAnodyne_unionProd hC (vertexImage v))
  exact Arrow.isoMk (Subcomplex.unionProd.symmIso _ _) (β_ _ _) rfl

/-- Maps from a shape into a right fibration lift with given values at a vertex. -/
theorem exists_arrows_lift {π : A ⟶ X} (hπ : IsRightFibration_o π) (v : P _⦋0⦌)
    {C : D.Subcomplex} (hC : rightAnodyne ((vertexImage v).unionProd C).ι)
    (f : (C : SSet.{u}) ⟶ (ihom P).obj A) (g : D ⟶ (ihom P).obj X) (h : D ⟶ A)
    (hfg : f ≫ (ihom P).map π = C.ι ≫ g) (hfh : f ≫ Canon.evalVertex v A = C.ι ≫ h)
    (hgh : g ≫ Canon.evalVertex v X = h ≫ π) :
    ∃ l : D ⟶ (ihom P).obj A, C.ι ≫ l = f ∧ l ≫ (ihom P).map π = g ∧
      l ≫ Canon.evalVertex v A = h := by
  let V := vertexImage v
  let k₀ : (V : SSet.{u}) ⊗ D ⟶ A := snd _ _ ≫ h
  rw [Canon.comp_evalVertex] at hfh hgh
  have hV : V.ι = SSet.const v := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    obtain ⟨z, hz⟩ := x.2
    exact hz.symm
  have hsnd : ∀ W : SSet.{u}, V.ι ▷ W = snd _ _ ≫ lift (SSet.const v) (𝟙 W) := fun W ↦ by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [hV]
      simp
    · simp
  have w : V.ι ▷ (C : SSet.{u}) ≫ uncurry f = (V : SSet.{u}) ◁ C.ι ≫ k₀ := by
    rw [hsnd, Category.assoc, hfh]
    simp [k₀]
  let c := (Subcomplex.unionProd.isPushout V C).desc (uncurry f) k₀ w
  have sq : CommSq c (V.unionProd C).ι π (uncurry g) := by
    refine ⟨(Subcomplex.unionProd.isPushout V C).hom_ext ?_ ?_⟩
    · rw [IsPushout.inl_desc_assoc, reassoc_of% Subcomplex.unionProd.ι₁_ι,
        ← uncurry_natural_right, hfg, uncurry_natural_left]
    · rw [IsPushout.inr_desc_assoc, reassoc_of% Subcomplex.unionProd.ι₂_ι, hsnd]
      simp only [k₀, Category.assoc, hgh]
  have := hC π hπ
  refine ⟨curry sq.lift, uncurry_injective ?_, uncurry_injective ?_, ?_⟩
  · rw [uncurry_natural_left, uncurry_curry, ← reassoc_of% Subcomplex.unionProd.ι₁_ι (S := V),
      sq.fac_left, IsPushout.inl_desc]
  · rw [uncurry_natural_right, uncurry_curry, sq.fac_right]
  · let e : D ⟶ (V : SSet.{u}) ⊗ D := lift (Subcomplex.lift (SSet.const v) (by
      rintro m - ⟨z, rfl⟩
      exact ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), rfl⟩)) (𝟙 D)
    have he : e ≫ V.ι ▷ D = lift (SSet.const v) (𝟙 D) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [e, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
        rfl
      · simp [e]
    rw [Canon.comp_evalVertex, uncurry_curry, ← he, Category.assoc,
      ← reassoc_of% Subcomplex.unionProd.ι₂_ι, sq.fac_left, IsPushout.inr_desc]
    simp [e, k₀]

/-- The maps from a shape with values at a vertex in a part and images in a part. -/
abbrev arrowsPart (π : A ⟶ X) (v : P _⦋0⦌) (H : A.Subcomplex)
    (B : ((ihom P).obj X).Subcomplex) : ((ihom P).obj A).Subcomplex :=
  H.preimage (Canon.evalVertex v A) ⊓ B.preimage ((ihom P).map π)

/-- The image of an element of the part, in the base. -/
abbrev arrowsPartToBase (π : A ⟶ X) (v : P _⦋0⦌) (H : A.Subcomplex)
    (B : ((ihom P).obj X).Subcomplex) :
    (arrowsPart π v H B : SSet.{u}) ⟶ (B : SSet.{u}) :=
  Subcomplex.lift ((arrowsPart π v H B).ι ≫ (ihom P).map π) (by
    rintro m - ⟨z, rfl⟩
    exact z.2.2)

/-- The value at the vertex of an element of the part, in its part. -/
abbrev arrowsPartEval (π : A ⟶ X) (v : P _⦋0⦌) (H : A.Subcomplex)
    (B : ((ihom P).obj X).Subcomplex) :
    (arrowsPart π v H B : SSet.{u}) ⟶ (H : SSet.{u}) :=
  Subcomplex.lift ((arrowsPart π v H B).ι ≫ Canon.evalVertex v A) (by
    rintro m - ⟨z, rfl⟩
    exact z.2.1)

variable {π : A ⟶ X} {v : P _⦋0⦌} {H : A.Subcomplex} {B : ((ihom P).obj X).Subcomplex}

/-- A part with values at a vertex in a Kan part of a fibre, and images in maps with that vertex
at the point below, is a right fibration over them. -/
theorem isRightFibration_arrowsPartToBase (hπ : IsRightFibration_o π)
    [KanComplex (H : SSet.{u})] {x : X _⦋0⦌} (hH : H.ι ≫ π = SSet.const x)
    (hB : B.ι ≫ Canon.evalVertex v X = SSet.const x) :
    IsRightFibration_o (arrowsPartToBase π v H B) := by
  intro n i hi
  constructor
  intro f g sq
  let h₀ := f ≫ arrowsPartEval π v H B
  obtain ⟨h, hh⟩ := KanComplex.hornFilling h₀
  obtain ⟨l, hl, hlg, hlh⟩ := exists_arrows_lift hπ v (C := Λ[n + 1, i])
    (rightAnodyne_vertexImage_unionProd v (rightAnodyne_horn hi.ne'))
    (f ≫ (arrowsPart π v H B).ι) (g ≫ B.ι) (h ≫ H.ι)
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (Subcomplex.lift_ι _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((sq.w =≫ B.ι).trans (Category.assoc _ _ _)))))
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (Subcomplex.lift_ι _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((hh =≫ H.ι).trans (Category.assoc _ _ _)))))
    (by rw [Category.assoc, hB, Category.assoc, hH, comp_const, comp_const])
  refine ⟨⟨⟨Subcomplex.lift l ?_, ?_, ?_⟩⟩⟩
  · rintro m - ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · show (l ≫ Canon.evalVertex v A).app m z ∈ H.obj m
      rw [hlh]
      exact (h.app m z).2
    · show (l ≫ (ihom P).map π).app m z ∈ B.obj m
      rw [hlg]
      exact (g.app m z).2
  · rw [← cancel_mono (arrowsPart π v H B).ι]
    exact hl
  · rw [← cancel_mono B.ι]
    exact hlg

/-- The part is a right fibration over the values at the vertex, over one point of the base. -/
theorem isRightFibration_arrowsPartEval (hπ : IsRightFibration_o π) {b : ((ihom P).obj X) _⦋0⦌}
    (hH : H.ι ≫ π = SSet.const ((Canon.evalVertex v X).app _ b))
    (hB : B.ι = SSet.const b) (hb : b ∈ B.obj _) :
    IsRightFibration_o (arrowsPartEval π v H B) := by
  intro n i hi
  constructor
  intro f h sq
  obtain ⟨l, hl, hlg, hlh⟩ := exists_arrows_lift hπ v (C := Λ[n + 1, i])
    (rightAnodyne_vertexImage_unionProd v (rightAnodyne_horn hi.ne'))
    (f ≫ (arrowsPart π v H B).ι) (SSet.const b) (h ≫ H.ι)
    (by
      have e : (f ≫ arrowsPartToBase π v H B) ≫ B.ι = SSet.const b := by rw [hB, comp_const]
      rw [Category.assoc, ← Subcomplex.lift_ι ((arrowsPart π v H B).ι ≫ (ihom P).map π),
        ← Category.assoc, comp_const]
      exact e)
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (Subcomplex.lift_ι _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((sq.w =≫ H.ι).trans (Category.assoc _ _ _)))))
    (by rw [SSet.const_comp, Category.assoc, hH, comp_const])
  refine ⟨⟨⟨Subcomplex.lift l ?_, ?_, ?_⟩⟩⟩
  · rintro m - ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · show (l ≫ Canon.evalVertex v A).app m z ∈ H.obj m
      rw [hlh]
      exact (h.app m z).2
    · show (l ≫ (ihom P).map π).app m z ∈ B.obj m
      rw [hlg]
      exact B.map _ hb
  · rw [← cancel_mono (arrowsPart π v H B).ι]
    exact hl
  · rw [← cancel_mono H.ι]
    exact hlh

/-- Evaluation at the end of an arrow is a trivial fibration on the arrows over one arrow of the
base. -/
theorem rlp_arrowsPartEval_one {π : A ⟶ X} (hπ : IsRightFibration_o π) {H : A.Subcomplex}
    {B : ((ihom (Δ[1] : SSet.{u})).obj X).Subcomplex}
    {b : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌}
    (hH : H.ι ≫ π =
      SSet.const ((Canon.evalVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) X).app _ b))
    (hB : B.ι = SSet.const b) (hb : b ∈ B.obj _) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (arrowsPartEval π (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) H B) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro f h sq
  have hC : rightAnodyne ((vertexImage (stdSimplex.obj₀Equiv.symm (1 : Fin 2) :
      (Δ[1] : SSet.{u}) _⦋0⦌)).unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)).ι := by
    rw [vertexImage_one]
    refine (rightAnodyne.arrow_mk_iso_iff ?_).1
      (rightAnodyne_unionProd_endpoint (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex))
    exact Arrow.isoMk (Subcomplex.unionProd.symmIso _ _) (β_ _ _) rfl
  obtain ⟨l, hl, hlg, hlh⟩ := exists_arrows_lift hπ _ hC
    (f ≫ (arrowsPart π _ H B).ι) (SSet.const b) (h ≫ H.ι)
    (by
      have e : (f ≫ arrowsPartToBase π (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) H B) ≫ B.ι =
        SSet.const b := by rw [hB, comp_const]
      rw [comp_const]
      exact ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (Subcomplex.lift_ι _ _).symm).trans
        (Category.assoc _ _ _).symm)).trans e)
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (Subcomplex.lift_ι _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((sq.w =≫ H.ι).trans (Category.assoc _ _ _)))))
    (by rw [SSet.const_comp, Category.assoc, hH, comp_const])
  refine ⟨⟨⟨Subcomplex.lift l ?_, ?_, ?_⟩⟩⟩
  · rintro m - ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · show (l ≫ Canon.evalVertex _ A).app m z ∈ H.obj m
      rw [hlh]
      exact (h.app m z).2
    · show (l ≫ (ihom _).map π).app m z ∈ B.obj m
      rw [hlg]
      exact B.map _ hb
  · rw [← cancel_mono (arrowsPart π _ H B).ι]
    exact hl
  · rw [← cancel_mono H.ι]
    exact hlh

end SSet
