import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Colimit
import Canon.Lemmas.InfinityCat.DerivedCategory.HomotopyCategory

/-!
# The legs of a colimit cocone from a universal apex

The colimit cocone given by a universal apex and a monomorphic quasi-isomorphism into a fibrant
complex has, at each vertex of the shape, the composite of the leg with that quasi-isomorphism
as its edge to the apex.

## Main results

* `InfinityCat.exists_isColimitCocone_legs`
-/

universe v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  CochainComplex.HomComplex

noncomputable section

namespace InfinityCat

open EnrichedDGCategory DGNerve Simplex

variable {A : Type u} [Category.{v} A] [Abelian A] {K : SSet.{max u v}}

/-- A colimit cocone from a universal apex, with its legs. -/
theorem exists_isColimitCocone_legs {p : K ⟶ derivedInfinityCategory A} {T : ChainComplex A ℤ}
    (c : TopCocone (p ≫ (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
      {x | IsFibrantComplex A (x.obj 0)}).ι) T)
    (hc : c.IsUniversal {M | IsFibrantComplex A M}) {R : ChainComplex A ℤ}
    (hR : IsFibrantComplex A R) (i : T ⟶ R) [Mono i] [QuasiIso i] :
    ∃ (h : K ⊗ Δ[1] ⟶ derivedInfinityCategory A) (x : (derivedInfinityCategory A) _⦋0⦌),
      ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ derivedUnderlying A x = R ∧
        ∀ (κ : K _⦋0⦌) (φ : reindexUp A (derivedUnderlying A (p.app _ κ)) ⟶ reindexUp A T),
          HEq (c.leg κ) (Cochain.ofHom φ : Cochain _ _ 0) →
            (h.app (op ⦋1⦌) (K.σ 0 κ, SSet.yonedaEquiv (𝟙 Δ[1]))).1 =
              chainEdge (φ ≫ (ChainComplex.cochainComplexEquivalence A).functor.map i) := by
  have : Quasicategory (objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v}) :=
    quasicategory_derivedInfinityCategory A
  let i' := (ChainComplex.cochainComplexEquivalence A).functor.map i
  let y₀ : Simplex ℤ (ChainComplex A ℤ) 1 := chainEdge i'
  have he : HEq (y₀.rawValue 0 0 1 Fin.elim0) (Cochain.ofHom i' : Cochain _ _ 0) :=
    heq_of_eq (y₀.rawValue_eq DerivedRectification.isChain_zero_one)
  obtain ⟨s, hs⟩ := exists_of_tail (P := {M | IsFibrantComplex A M}) (p := p) (c := c) y₀ rfl
      fun j => by
    obtain rfl := Fin.fin_one_eq_zero j
    exact hR
  obtain ⟨h, hp, hh, hcyl⟩ := slimSlice.exists_isColimitCocone
    (isStronglyInitial_of_isExtensionEdge hc (fun V hV => isExtensionEdge_of_mono_quasiIso i hV)
      hs rfl he)
  refine ⟨h, slimSlice.apex s, hp, hh,
    (congrFun (congrArg Simplex.obj hs.2.1) 0).symm, fun κ φ hφ => ?_⟩
  let z : Simplex ℤ (ChainComplex A ℤ) 1 := ((slimSlice.family s).app (op ⦋0⦌) κ).1
  have hedge : (h.app (op ⦋1⦌) (K.σ 0 κ, SSet.yonedaEquiv (𝟙 Δ[1]))).1 = z := by
    have e := congrArg (fun f : (K ⊗ Δ[0]) ⊗ Δ[1] ⟶ _ => f.app (op ⦋1⦌)
      ((K.σ 0 κ, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) hcyl
    refine (congrArg Subtype.val (e.trans (slimSlice.cylinderMap_app s _ _ _))).trans ?_
    refine congrArg Subtype.val ((congrArg _ (NatTrans.naturality_apply (slimSlice.family s)
      (SimplexCategory.σ (0 : Fin 1)).op κ)).trans ?_)
    refine (Functor.map_comp_apply _ _ _ _).symm.trans
      (Eq.trans ?_ ((objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v}).map_id_apply _ _))
    refine congrArg (fun f => _root_.CategoryTheory.ConcreteCategory.hom
      ((objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v}).map f) _) ?_
    exact congrArg Quiver.Hom.op (Canon.RelativeJoin.hom_ext fun w => by fin_cases w <;> rfl)
  have hth : IsThrough (c.simplex κ) y₀ z := hs.2.2 0 κ
  have hz₀ : z.obj 0 = derivedUnderlying A (p.app _ κ) :=
    congrFun (congrArg Simplex.obj (hth.map_left.trans (c.map_castSucc κ))) 0
  have hz₁ : z.obj 1 = R := congrFun (congrArg Simplex.obj hth.map_right) 0
  obtain ⟨ψ, hψ⟩ := exists_eq_chainEdge z hz₀ hz₁
  suffices ψ = φ ≫ i' from hedge.trans (hψ.trans (congrArg chainEdge this))
  have hi : z.obj (joinLeft 0 0 0) = (c.simplex κ).obj 0 :=
    hz₀.trans (congrFun (congrArg Simplex.obj (c.map_castSucc κ)) 0).symm
  have hval := TopCocone.valueAt_of_isThrough (c := c) hth rfl (m := 0) 0 Fin.elim0
    ⟨Fin.succ_pos _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩ (V := R) rfl hi hz₁
  have hu : Cochain.ofHom ψ = (Cochain.ofHom φ).comp (Cochain.ofHom i') (zero_add 0) := by
    refine eq_of_heq (HEq.trans ?_ (((valueAt_heq z hi hz₁ _).symm.trans (heq_of_eq hval)).trans ?_))
    · rw [hψ]
      exact (heq_of_eq ((chainEdge ψ).rawValue_eq DerivedRectification.isChain_zero_one)).symm.trans
        (rawValue_heq rfl rfl rfl rfl fun t => t.elim0)
    · rw [show y₀.valueAt 0 (U := T) (V := R) (i := 0) (j := (0 : Fin 1).succ) rfl rfl
          (Fin.succ ∘ Fin.elim0) = (Cochain.ofHom i' : Cochain _ _ 0) from eq_of_heq
          (((valueAt_heq y₀ rfl rfl _).trans
            (rawValue_heq rfl rfl rfl rfl fun t => t.elim0)).trans he)]
      generalize c.leg κ = l at hφ ⊢
      revert l
      rw [show (c.simplex κ).obj 0 = derivedUnderlying A (p.app _ κ) from hi.symm.trans hz₀]
      intro l hl
      obtain rfl := eq_of_heq hl
      exact HEq.refl _
  rw [← Cochain.ofHom_comp] at hu
  exact Cocycle.equivHom _ _ |>.injective (Cocycle.ext hu)

end InfinityCat
