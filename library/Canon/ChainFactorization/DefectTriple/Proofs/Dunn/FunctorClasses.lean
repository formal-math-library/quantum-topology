import Canon.HomologyTheories.Proofs.Currying.Basic
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.Powers
import Canon.Lemmas.FieldTheoryResults.DefectTriple.UncurriedEquivalence
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve

/-!
# Families of functors over pointed finite sets and equivalences of their values

A family of functors over one map to pointed finite sets, each satisfying a condition, is a map of
two variables over that map whose restrictions satisfy it, and two families are naturally
equivalent when the maps of two variables are naturally equivalent over the base.  The same holds
for maps to powers and their values.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.functorsOver`, with `FunTensor` and `FunBitensor` among its cases.
* `FieldTheoryResults.DefectTriple.exists_functorsOver_hom`,
  `FieldTheoryResults.DefectTriple.areNaturallyEquivalent_of_uncurry`
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_eval`,
  `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_of_eval`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X L O V : SSet.{u}} {c : X ⟶ NFin.{u}} {q : V ⟶ NFin.{u}} {P : (X ⟶ V) → Prop}

/-- The maps from `X` over `c` that satisfy `P`. -/
abbrev functorsOver (c : X ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (P : (X ⟶ V) → Prop) :
    ((ihom X).obj V).Subcomplex :=
  fibre ((ihom X).map q) (homVertexEquiv X NFin.{u} c) ⊓
    InfinityCat.fullSubcomplex ((ihom X).obj V) {x | P ((homVertexEquiv X V).symm x)}

/-- The values of a family lie over `c`. -/
theorem uncurry_functorsOver_comp (φ : L ⟶ (functorsOver c q P : SSet.{u})) :
    MonoidalClosed.uncurry (φ ≫ (functorsOver c q P).ι) ≫ q = fst _ _ ≫ c := by
  have h : φ ≫ (functorsOver c q P).ι ≫ (ihom X).map q =
      MonoidalClosed.curry (fst X L ≫ c) := by
    rw [HomologyTheories.curry_fst_comp]
    change φ ≫ (Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι) ≫ _ = _
    rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, h, MonoidalClosed.uncurry_curry]

/-- The members of a family satisfy `P`. -/
theorem functorsOver_slice (φ : L ⟶ (functorsOver c q P : SSet.{u})) (l : L _⦋0⦌) :
    P (lift (𝟙 X) (SSet.const l) ≫
      MonoidalClosed.uncurry (φ ≫ (functorsOver c q P).ι)) := by
  rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  exact (vertex_mem_fullSubcomplex_iff _).1 (φ.app _ l).2.2

/-- A map of two variables over `c` whose restrictions satisfy `P` is a family. -/
theorem exists_functorsOver_hom (G : X ⊗ L ⟶ V) (hG : G ≫ q = fst _ _ ≫ c)
    (hP : ∀ l : L _⦋0⦌, P (lift (𝟙 X) (SSet.const l) ≫ G)) :
    ∃ φ : L ⟶ (functorsOver c q P : SSet.{u}),
      MonoidalClosed.uncurry (φ ≫ (functorsOver c q P).ι) = G := by
  have h : Subcomplex.range (MonoidalClosed.curry G) ≤ functorsOver c q P := by
    refine le_inf (HomologyTheories.range_curry_le_fibre q c G hG)
      (range_le_fullSubcomplex _ fun l => ?_)
    refine (congrArg P ?_).mpr (hP l)
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  exact ⟨Subcomplex.lift _ h, by rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]⟩

/-- Families with naturally equivalent values over the base are naturally equivalent. -/
theorem areNaturallyEquivalent_of_uncurry [InnerFibration q] [Quasicategory V]
    {φ ψ : L ⟶ (functorsOver c q P : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (MonoidalClosed.uncurry (φ ≫ (functorsOver c q P).ι))
      (MonoidalClosed.uncurry (ψ ≫ (functorsOver c q P).ι))) :
    AreNaturallyEquivalent φ ψ := by
  obtain ⟨H, h₀, h₁, hHq, hH⟩ := h.exists_invertibleTransformation
  let G : X ⊗ (L ⊗ Δ[1]) ⟶ V := (α_ X L Δ[1]).inv ≫ H
  have e₀ : X ◁ (ι₀ : L ⟶ L ⊗ Δ[1]) ≫ (α_ X L Δ[1]).inv = ι₀ := by ext d x <;> rfl
  have e₁ : X ◁ (ι₁ : L ⟶ L ⊗ Δ[1]) ≫ (α_ X L Δ[1]).inv = ι₁ := by ext d x <;> rfl
  have hG : G ≫ q = fst _ _ ≫ c := by
    rw [Category.assoc, hHq, uncurry_functorsOver_comp φ]
    ext d x
    rfl
  have hslice : ∀ (l : L _⦋0⦌) (i : L ⟶ L ⊗ Δ[1]),
      lift (𝟙 X) (SSet.const (i.app _ l)) ≫ G = lift (𝟙 X) (SSet.const l) ≫ X ◁ i ≫ G :=
    fun l i => by rw [lift_whiskerLeft_assoc, const_comp]
  obtain ⟨T, hT⟩ := exists_functorsOver_hom (P := P) G hG fun y => by
    obtain ⟨l, t⟩ := y
    obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    match b with
    | 0 =>
      rw [← ι₀_app_zero l, hslice, ← Category.assoc (X ◁ ι₀), e₀, h₀]
      exact functorsOver_slice φ l
    | 1 =>
      rw [← ι₁_app_zero l, hslice, ← Category.assoc (X ◁ ι₁), e₁, h₁]
      exact functorsOver_slice ψ l
  have hend : ∀ (χ : L ⟶ (functorsOver c q P : SSet.{u})) (i : L ⟶ L ⊗ Δ[1]),
      X ◁ i ≫ G = MonoidalClosed.uncurry (χ ≫ (functorsOver c q P).ι) → i ≫ T = χ :=
    fun χ i hi => by
      rw [← cancel_mono (functorsOver c q P).ι]
      apply MonoidalClosed.uncurry_injective
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hT, hi]
  refine ⟨T, hend φ ι₀ (by rw [← Category.assoc, e₀, h₀]),
    hend ψ ι₁ (by rw [← Category.assoc, e₁, h₁]), fun l => ?_⟩
  let e := SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ T)
  have he : IsInvertibleEdge (Edge.mk' e.1) := by
    refine HomologyTheories.isInvertibleTransformation_ihom (T ≫ (functorsOver c q P).ι) ?_ l
    rw [hT, Iso.hom_inv_id_assoc]
    exact hH
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.2.1
  obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
  obtain ⟨e', he', hinv⟩ := exists_invertible_fibre_edge (q := (ihom X).map q) he
    (s := homVertexEquiv X NFin.{u} c) hf.symm
  obtain rfl : (Subcomplex.homOfLE (inf_le_left :
      functorsOver c q P ≤ fibre _ (homVertexEquiv X NFin.{u} c))).app _ e = e' :=
    Subtype.ext he'.symm
  exact HomologyTheories.isInvertibleEdge_inf_fullSubcomplex _ _ e hinv

variable {β : O ⊗ NFin.{u} ⟶ NFin.{u}}

/-- Maps to a power that are naturally equivalent over the base have naturally equivalent
values. -/
theorem areNaturallyEquivalentOver_eval [InnerFibration q] {h h' : X ⟶ powers q β}
    (e : AreNaturallyEquivalentOver (powers.proj q β) h h') :
    AreNaturallyEquivalentOver q (O ◁ h ≫ powers.eval q β) (O ◁ h' ≫ powers.eval q β) := by
  obtain ⟨H, h₀, h₁, hH, hi⟩ := e.exists_invertibleTransformation
  have e₀ : (ι₀ : O ⊗ X ⟶ _) ≫ (α_ O X Δ[1]).hom = O ◁ ι₀ := by ext d x <;> rfl
  have e₁ : (ι₁ : O ⊗ X ⟶ _) ≫ (α_ O X Δ[1]).hom = O ◁ ι₁ := by ext d x <;> rfl
  refine areNaturallyEquivalentOver_of_transformation
    ((α_ O X Δ[1]).hom ≫ O ◁ H ≫ powers.eval q β) ?_ ?_ ?_ fun k => ?_
  · rw [← Category.assoc, e₀, ← MonoidalCategory.whiskerLeft_comp_assoc, h₀]
  · rw [← Category.assoc, e₁, ← MonoidalCategory.whiskerLeft_comp_assoc, h₁]
  · simp only [Category.assoc, powers.eval_comp]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hH, ← MonoidalCategory.whiskerLeft_comp_assoc]
    ext d x
    rfl
  · refine isInvertibleEdge_of_edge_eq ?_ ((IsInvertibleEdge.of_prod
      (e := Edge.mk' (X := (O ⊗ powers q β : SSet.{u}))
        (O.σ 0 k.1, SSet.yonedaEquiv (lift (SSet.const k.2) (𝟙 Δ[1]) ≫ H)))
      (isInvertibleEdge_of_edge_eq (f := Edge.id k.1) rfl (isInvertibleEdge_id _))
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hi k.2))).map (powers.eval q β))
    change (powers.eval q β).app (op ⦋1⦌) _ = (powers.eval q β).app (op ⦋1⦌) (_, _)
    refine congrArg ((powers.eval q β).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
    change O.map _ k.1 = O.map _ k.1
    exact congrArg (fun t => O.map (Quiver.Hom.op t) k.1) (Subsingleton.elim _ _)

/-- Maps to a power over one map with naturally equivalent values are naturally equivalent over
the base. -/
theorem areNaturallyEquivalentOver_of_eval (hq : IsCoCartesianFibration q)
    {h h' : X ⟶ powers q β} (hh : h ≫ powers.proj q β = h' ≫ powers.proj q β)
    (e : AreNaturallyEquivalentOver q (O ◁ h ≫ powers.eval q β) (O ◁ h' ≫ powers.eval q β)) :
    AreNaturallyEquivalentOver (powers.proj q β) h h' := by
  have := hq.1
  have hW := isCoCartesianFibration_powers (β := β) hq
  have := hW.1
  have : Quasicategory (powers q β) := quasicategory_of_innerFibration (powers.proj q β)
  obtain ⟨H, h₀, h₁, hH, hi⟩ := e.exists_invertibleTransformation
  have e₀ : O ◁ (ι₀ : X ⟶ X ⊗ Δ[1]) ≫ (α_ O X Δ[1]).inv = ι₀ := by ext d x <;> rfl
  have e₁ : O ◁ (ι₁ : X ⟶ X ⊗ Δ[1]) ≫ (α_ O X Δ[1]).inv = ι₁ := by ext d x <;> rfl
  obtain ⟨l, hlp, hle⟩ := exists_powers_hom q β (fst X Δ[1] ≫ h ≫ powers.proj q β)
    ((α_ O X Δ[1]).inv ≫ H) (by
      rw [Category.assoc, hH, Category.assoc (O ◁ h), powers.eval_comp]
      ext d x
      rfl)
  refine areNaturallyEquivalentOver_of_transformation l ?_ ?_ hlp fun k => ?_
  · refine powers_hom_ext (by rw [Category.assoc, hlp, ι₀_fst_assoc]) ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hle, ← Category.assoc, e₀, h₀]
  · refine powers_hom_ext (by rw [Category.assoc, hlp, ι₁_fst_assoc, hh]) ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hle, ← Category.assoc, e₁, h₁]
  · let w := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ l)
    have hc : IsCoCartesianEdge (powers.proj q β) w := by
      refine isCoCartesianEdge_powers hq fun o => ?_
      have hv : (powers.eval q β).app _ (O.σ 0 o, w) =
          SSet.yonedaEquiv (lift (SSet.const (o, k)) (𝟙 Δ[1]) ≫ H) := by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hle (op ⦋1⦌))
          ((O.σ 0 o, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]))) :
            (O ⊗ (X ⊗ Δ[1]) : SSet.{u}) _⦋1⦌) :).trans ?_
        rw [SSet.yonedaEquiv_comp]
        refine congrArg (H.app (op ⦋1⦌)) (Prod.ext (Prod.ext ?_ rfl) rfl)
        change O.map _ o = O.map _ o
        exact congrArg (fun t => O.map (Quiver.Hom.op t) o) (Subsingleton.elim _ _)
      rw [hv]
      have : Quasicategory V := quasicategory_of_innerFibration q
      exact isCoCartesianEdge_of_isInvertibleEdge hq.1 (Edge.mk' _)
        ((isInvertibleEdge_iff_edge _).1 (hi (o, k)))
    have hdeg : (powers.proj q β).app _ w =
        NFin.{u}.σ 0 ((powers.proj q β).app _ (h.app _ k)) := by
      change (l ≫ powers.proj q β).app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]))) = _
      rw [hlp]
      refine Eq.trans ?_ (σ_naturality_apply (h ≫ powers.proj q β) 0 k)
      exact congrArg ((h ≫ powers.proj q β).app (op ⦋1⦌)) (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => X.map r.op k) (Subsingleton.elim _ _))
    obtain ⟨I⟩ := hc.invStruct_of_degenerate hdeg
    exact (isInvertibleEdge_iff_edge (Edge.mk' w)).2 ⟨I⟩

end FieldTheoryResults.DefectTriple

end
