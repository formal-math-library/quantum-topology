import Canon.ClassicalLanglands.DModule.Transfer
import Canon.Lemmas.ClassicalLanglands.TopForm.FrameEquiv

/-!
# Differential operators of the canonical bundle

On a smooth scheme over a field of characteristic zero every operator on top forms whose order is
bounded near every point is the transpose of exactly one differential operator: in a chart top
forms are functions and the transpose is the transposition of the frame.

## Main results

* `ClassicalLanglands.existsUnique_transposeOn_eq`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry MulOpposite

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

/-- An operator of bounded order for semilinear maps into functions is a differential operator. -/
lemma isDifferentialOperatorLE_conj_of_isOrderLE {k A M : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (e : M ≃ₗ[A] A) {n : ℕ} {φ : Module.End k M}
    (hφ : IsOrderLE (Algebra.lsmul k k M (A := A)) (Algebra.lsmul k k M (A := A)) n φ) :
    IsDifferentialOperatorLE A n ((e.restrictScalars k).conj φ) := by
  induction n generalizing φ with
  | zero =>
    intro a x
    change e (φ (e.symm (a • x))) = a • e (φ (e.symm x))
    rw [map_smul]
    exact (congrArg e (isOrderLE_zero_iff.1 hφ a (e.symm x))).trans (map_smul e a _)
  | succ n ih =>
    intro a
    have h := ih (isOrderLE_succ_iff.1 hφ a)
    convert h using 1
    refine LinearMap.ext fun x => ?_
    change e (φ (e.symm (a • x))) - a • e (φ (e.symm x)) =
      e (φ (a • e.symm x) - a • φ (e.symm x))
    rw [map_sub, map_smul e, map_smul e.symm]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {n : ℕ} {W : X.left.Opens} (hW : IsAffineOpen W) (c : CoordinateSystem k Γ(X.left, W) (Fin n))
  (hn : W ≤ dimensionLocus X n)

/-- An operator on forms in a chart, read in the frame. -/
abbrev frameFamily (ψ : formOperatorsOn X W) : SectionwiseEnd X W := fun V =>
  ((formCoordEquiv hW c hn V.2).restrictScalars k).conj (ψ.1 V)

lemma frameFamily_apply (ψ : formOperatorsOn X W) (V : {V : X.left.Opens // V ≤ W})
    (η : TopForm X V.1) :
    frameFamily hW c hn ψ V (formCoordEquiv hW c hn V.2 η) =
      formCoordEquiv hW c hn V.2 (ψ.1 V η) :=
  congrArg (fun ζ => formCoordEquiv hW c hn V.2 (ψ.1 V ζ))
    ((formCoordEquiv hW c hn V.2).symm_apply_apply η)

lemma frameFamily_mem (ψ : BoundedFormOperator (Y := X) W) :
    frameFamily hW c hn ψ.1 ∈ differentialOperatorsOn X W := by
  refine ⟨fun V V' h a => ?_, fun x hx => ?_⟩
  · obtain ⟨η, rfl⟩ := (formCoordEquiv hW c hn V.2).surjective a
    rw [frameFamily_apply]
    refine (formCoordEquiv_restrict hW c hn V.2 h (ψ.1.1 V η)).symm.trans
      ((congrArg (formCoordEquiv hW c hn V'.2) (ψ.1.2 V V' h η)).trans ?_)
    exact (frameFamily_apply hW c hn ψ.1 V' (TopForm.restrict h η)).symm.trans
      (congrArg (frameFamily hW c hn ψ.1 V') (formCoordEquiv_restrict hW c hn V.2 h η))
  · obtain ⟨W', hxW, m, hm⟩ := ψ.2 x hx
    exact ⟨W', hxW, m, fun V hV =>
      isDifferentialOperatorLE_conj_of_isOrderLE (formCoordEquiv hW c hn V.2) (hm V hV)⟩

include hW c hn in
/-- In a chart every operator on forms of bounded order is the transpose of exactly one
operator. -/
theorem existsUnique_transposeOn_eq_chart (ψ : BoundedFormOperator (Y := X) W) :
    ∃! P, transposeOn le_rfl P = ψ := by
  let Φ := differentialFrameOn X hW c
  let Q : differentialOperatorsOn X W := ⟨frameFamily hW c hn ψ.1, frameFamily_mem hW c hn ψ⟩
  have key : ∀ P, transposeOn le_rfl P = ψ ↔ (Φ.transposeEquiv P).unop = Q := fun P => by
    refine ⟨fun h => Subtype.ext (funext fun V => LinearMap.ext fun a => ?_),
      fun h => Subtype.ext (Subtype.ext (funext fun V => LinearMap.ext fun η => ?_))⟩
    · obtain ⟨η, rfl⟩ := (formCoordEquiv hW c hn V.2).surjective a
      refine (formCoord_transpose hW c hn P V η).symm.trans ?_
      exact ((frameFamily_apply hW c hn ψ.1 V η).trans
        (congrArg (fun G : BoundedFormOperator (Y := X) W =>
          formCoordEquiv hW c hn V.2 (G.1.1 V η)) h.symm)).symm
    · apply (formCoordEquiv hW c hn V.2).injective
      refine (formCoord_transpose hW c hn P V η).trans ?_
      exact (congrArg (fun R : differentialOperatorsOn X W => R.1 V _) h).trans
        (frameFamily_apply hW c hn ψ.1 V η)
  refine ⟨(Φ.transposeEquiv.symm (MulOpposite.op Q)), (key _).2 ?_, fun P hP => ?_⟩
  · rw [RingEquiv.apply_symm_apply]
    rfl
  · apply Φ.transposeEquiv.injective
    rw [RingEquiv.apply_symm_apply, ← (key P).1 hP]
    rfl

/-- An operator on forms of bounded order, restricted. -/
abbrev restrictBoundedFormOperator {U U' : X.left.Opens} (h : U' ≤ U)
    (ψ : BoundedFormOperator (Y := X) U) : BoundedFormOperator (Y := X) U' :=
  ⟨restrictFormOperators X h ψ.1, fun x hx => by
    obtain ⟨W', hW', m, hm⟩ := ψ.2 x (h hx)
    exact ⟨W', hW', m, fun V hV => hm ⟨V.1, V.2.trans h⟩ hV⟩⟩

lemma transposeOn_restrictOperators {U U' : X.left.Opens} (h : U' ≤ U)
    (P : differentialOperatorsOn X U) :
    transposeOn (le_refl U') (restrictOperators X h P) =
      restrictBoundedFormOperator h (transposeOn (le_refl U) P) :=
  (transposeOn_map h le_rfl h P).trans (Subtype.ext (Subtype.ext (funext fun _ => rfl)))

/-- Transposition of operators is injective. -/
theorem transposeOn_injective (U : X.left.Opens) :
    Function.Injective (transposeOn (Y := X) (le_refl U)) := by
  intro P Q h
  have hloc : ∀ x : U, ∃ (V : X.left.Opens) (hV : V ≤ U), x.1 ∈ V ∧
      restrictOperators X hV P = restrictOperators X hV Q := fun x => by
    obtain ⟨m, V, hV, hxV, hVa, ⟨c⟩⟩ := exists_coordinateChart (X := X) x.2
    obtain ⟨R, -, hR⟩ := existsUnique_transposeOn_eq_chart hVa c (hV.trans inf_le_right)
      (restrictBoundedFormOperator (hV.trans inf_le_left) (transposeOn le_rfl P))
    refine ⟨V, hV.trans inf_le_left, hxV, (hR _ (transposeOn_restrictOperators _ P)).trans
      (hR _ ?_).symm⟩
    rw [h]
    exact transposeOn_restrictOperators _ Q
  choose V hV hxV hVe using hloc
  exact TopCat.Sheaf.eq_of_locally_eq'
    (⟨_, differentialOperatorPresheaf_isSheaf X⟩ : TopCat.Sheaf RingCat X.left) V U
    (fun x => homOfLE (hV x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) P Q hVe

omit [CharZero k] [Smooth X.hom] in
/-- Operators on forms of bounded order agree if they agree on the members of a cover. -/
theorem eq_of_restrictBoundedFormOperator_eq {ι : Type*} {U : X.left.Opens} {V : ι → X.left.Opens}
    (hV : ∀ i, V i ≤ U) (hcover : U ≤ iSup V) {ψ φ : BoundedFormOperator (Y := X) U}
    (h : ∀ i, restrictBoundedFormOperator (hV i) ψ = restrictBoundedFormOperator (hV i) φ) :
    ψ = φ := by
  refine Subtype.ext (Subtype.ext (funext fun T => LinearMap.ext fun η =>
    TopForm.ext_nhds fun y hy => ?_))
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover (T.2 hy))
  refine ⟨T.1 ⊓ V i, inf_le_left, ⟨hy, hi⟩, ?_⟩
  refine (ψ.1.2 T ⟨T.1 ⊓ V i, inf_le_left.trans T.2⟩ inf_le_left η).trans (Eq.trans ?_
    (φ.1.2 T ⟨T.1 ⊓ V i, inf_le_left.trans T.2⟩ inf_le_left η).symm)
  exact congrArg (fun G : BoundedFormOperator (Y := X) (V i) =>
    G.1.1 ⟨T.1 ⊓ V i, inf_le_right⟩ (TopForm.restrict inf_le_left η)) (h i)

/-- An injective map of presheaves which is onto on the members of a cover, where the sections of
its source glue and those of its target are separated, is bijective. -/
theorem existsUnique_of_cover {L ι : Type*} [SemilatticeInf L] {A B : L → Type*}
    (rA : ∀ {V W : L}, W ≤ V → A V → A W) (rB : ∀ {V W : L}, W ≤ V → B V → B W)
    (hrB : ∀ {V W Z : L} (h : W ≤ V) (h' : Z ≤ W) (x : B V), rB h' (rB h x) = rB (h'.trans h) x)
    (t : ∀ V, A V → B V) (ht : ∀ {V W : L} (h : W ≤ V) (a : A V), t W (rA h a) = rB h (t V a))
    (hinj : ∀ V, Function.Injective (t V)) {U : L} {V : ι → L} (hV : ∀ i, V i ≤ U)
    (hglue : ∀ a : ∀ i, A (V i), (∀ i j, rA (inf_le_left : V i ⊓ V j ≤ V i) (a i) =
      rA inf_le_right (a j)) → ∃ b, ∀ i, rA (hV i) b = a i)
    (hsep : ∀ x y : B U, (∀ i, rB (hV i) x = rB (hV i) y) → x = y) (ψ : B U)
    (hψ : ∀ i, ∃ a, t (V i) a = rB (hV i) ψ) : ∃! a, t U a = ψ := by
  choose a ha using hψ
  obtain ⟨b, hb⟩ := hglue a fun i j => hinj _ (by rw [ht, ht, ha, ha, hrB, hrB])
  have h : t U b = ψ := hsep _ _ fun i => by rw [← ht, hb, ha]
  exact ⟨b, h, fun c hc => hinj U (hc.trans h.symm)⟩

/-- **Every operator on forms of bounded order is the transpose of exactly one operator.** -/
theorem existsUnique_transposeOn_eq {U : X.left.Opens} (ψ : BoundedFormOperator (Y := X) U) :
    ∃! P, transposeOn le_rfl P = ψ := by
  have hloc (x : U) : ∃ (V : X.left.Opens), V ≤ U ∧ x.1 ∈ V ∧ ∀ φ : BoundedFormOperator (Y := X) V,
      ∃ P, transposeOn le_rfl P = φ := by
    obtain ⟨m, V, hV, hxV, hVa, ⟨c⟩⟩ := exists_coordinateChart (X := X) x.2
    exact ⟨V, hV.trans inf_le_left, hxV, fun φ =>
      (existsUnique_transposeOn_eq_chart hVa c (hV.trans inf_le_right) φ).exists⟩
  choose V hV hxV hP using hloc
  have hcover : U ≤ iSup V := fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  exact existsUnique_of_cover (A := fun V => differentialOperatorsOn X V)
    (B := fun V => BoundedFormOperator (Y := X) V) (fun h => restrictOperators X h)
    restrictBoundedFormOperator (fun _ _ _ => rfl) (fun V => transposeOn (le_refl V))
    transposeOn_restrictOperators transposeOn_injective hV
    (fun P h => (TopCat.Sheaf.existsUnique_gluing'
      (FC := fun R S : RingCat.{u} => R →+* S) (CC := fun R : RingCat.{u} => R)
      (⟨_, differentialOperatorPresheaf_isSheaf X⟩ : TopCat.Sheaf RingCat X.left) V U
      (fun x => homOfLE (hV x)) hcover P h).exists)
    (fun _ _ => eq_of_restrictBoundedFormOperator_eq hV hcover) ψ fun x => hP x _

end ClassicalLanglands
