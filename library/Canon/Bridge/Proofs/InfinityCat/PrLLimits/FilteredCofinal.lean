import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalCriterion
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.SSet.FilteredContractible

/-!
# Cofinal full subsets of filtered quasicategories

In a filtered quasicategory a full simplicial subset into which every object has an edge is
cofinal (Lurie, *Higher topos theory*, Theorem 4.1.3.1 and Lemma 5.3.1.20): a finite diagram in
it under an object has a cocone with apex in it, which contracts it in the comma simplicial set.

## Main results

* `InfinityCat.isCofinal_fullSubcomplex_of_filtered`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {D : SSet.{u}} {κ : Cardinal.{w}}

/-- Finite diagrams in a filtered quasicategory have cocones ending at an object of a set into
which every object has an edge. -/
theorem exists_cocone_into (hκ : Cardinal.aleph0 ≤ κ) (hD : IsCardinalFiltered.{w} κ D)
    {S : Set (D _⦋0⦌)} (hS : ∀ d, ∃ s ∈ S, Nonempty (Edge d s)) (Q : SSet.{u}) [Q.Finite]
    (q : Q ⟶ D) :
    ∃ (s : D _⦋0⦌) (G : Q ⊗ Δ[1] ⟶ D), s ∈ S ∧ ι₀ ≫ G = q ∧ ι₁ ≫ G = SSet.const s := by
  have : Quasicategory D := hD.1
  have hg : Function.Surjective fun t : Q.N =>
      (⟨t.dim, t.simplex, t.nonDegenerate⟩ : Σ n : ℕ, Q.nonDegenerate n) :=
    fun x => ⟨SSet.N.mk x.2.1 x.2.2, rfl⟩
  have := Finite.of_surjective _ hg
  obtain ⟨c⟩ := hD.2 Q q (lt_of_lt_of_le
    (Cardinal.lift_lt_aleph0.2 (Cardinal.lt_aleph0_of_finite _))
    (Cardinal.aleph0_le_lift.2 hκ))
  obtain ⟨s, hs, ⟨e⟩⟩ := hS (coconeApex c)
  obtain ⟨G, hG₀, hG₁, -⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls (coconeCylinder c) (ι₀_coconeCylinder c) (ι₁_coconeCylinder c) ≫
      MapEdge.cls (constEdge Q e) (ι₀_constEdge e) (ι₁_constEdge e))
  exact ⟨s, G, hs, hG₀, hG₁⟩

/-- A full simplicial subset of a filtered quasicategory into which every object has an edge is
cofinal. -/
theorem isCofinal_fullSubcomplex_of_filtered [Quasicategory D] (hκ : Cardinal.aleph0 ≤ κ)
    (hD : IsCardinalFiltered.{w} κ D) {S : Set (D _⦋0⦌)}
    (hS : ∀ d, ∃ s ∈ S, Nonempty (Edge d s)) : SSet.IsCofinal (fullSubcomplex D S).ι := by
  refine KanExtensions.isCofinal_of_isContractible_underSlices _ fun d =>
    isContractible_of_finite_eqvGen_homotopy fun T _ t => ?_
  obtain ⟨b, c, hb, hc₀, hc₁, -⟩ := KanExtensions.exists_contraction_sliceUnderVertex d
  let P := pullback (fullSubcomplex D S).ι (InfinityFoundations.sliceUnderVertexForget d)
  let t₂ : T ⟶ sliceUnderVertex d := t ≫ pullback.snd _ _
  let Q := pushout (ι₀ : T ⟶ T ⊗ Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from T)
  have : Q.Finite :=
    finite_of_isColimit (colimit.isColimit
      (span (ι₀ : T ⟶ T ⊗ Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from T))) <| by
      rintro (_ | _ | _) <;> dsimp <;> infer_instance
  let ψ : Q ⟶ sliceUnderVertex d := pushout.desc (t₂ ▷ Δ[1] ≫ c) b (by
    rw [ι₀_comp_assoc, hc₀, ← Category.assoc]
    exact congrArg (· ≫ b) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  obtain ⟨s, G, hs, hG₀, hG₁⟩ := exists_cocone_into hκ hD hS Q
    (ψ ≫ InfinityFoundations.sliceUnderVertexForget d)
  obtain ⟨Φ, hΦ₀, hΦ⟩ := KanExtensions.exists_lift_sliceUnderVertex d ψ G hG₀
  let top : T ⟶ Q := ι₁ ≫ pushout.inl _ _
  let body : T ⊗ Δ[1] ⟶ Q := pushout.inl _ _
  have hend : ∀ z : (Δ[1] : SSet.{u}) _⦋0⦌,
      z = SSet.stdSimplex.obj₀Equiv.symm 0 ∨ z = SSet.stdSimplex.obj₀Equiv.symm 1 := fun z => by
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective z
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hA : ∀ z : (T ⊗ Δ[1] : SSet.{u}) _⦋0⦌, (top ▷ Δ[1] ≫ G).app _ z ∈ S := by
    rintro ⟨v, r⟩
    obtain rfl | rfl := hend r
    · have e : ι₀ ≫ top ▷ Δ[1] ≫ G = t ≫ pullback.fst _ _ ≫ (fullSubcomplex D S).ι := by
        rw [ι₀_comp_assoc, hG₀, pullback.condition]
        simp only [top, ψ, Category.assoc, pushout.inl_desc_assoc]
        rw [ι₁_comp_assoc, reassoc_of% hc₁]
        exact Category.assoc _ _ _
      have h := congrArg (fun φ => φ.app (op ⦋0⦌) v) e
      refine Eq.subst (motive := fun x => x ∈ S) (Eq.trans ?_ h).symm
        ((vertex_mem_fullSubcomplex_iff _).1 ((t ≫ pullback.fst _ _).app _ v).2)
      rfl
    · have e : ι₁ ≫ top ▷ Δ[1] ≫ G = SSet.const s := by
        rw [ι₁_comp_assoc, hG₁, comp_const]
      have h := congrArg (fun φ => φ.app (op ⦋0⦌) v) e
      exact Eq.subst (motive := fun x => x ∈ S)
        ((const_app_zero s v).symm.trans (h.symm.trans rfl)) hs
  let hA' := range_le_fullSubcomplex (P := S) (top ▷ Δ[1] ≫ G) hA
  let A : T ⊗ Δ[1] ⟶ P := pullback.lift (Subcomplex.lift _ hA') (top ▷ Δ[1] ≫ Φ)
    (by rw [Subcomplex.lift_ι, Category.assoc, hΦ])
  let s' : (fullSubcomplex D S : SSet.{u}) _⦋0⦌ := ⟨s, (vertex_mem_fullSubcomplex_iff s).2 hs⟩
  have hb₁ : (ι₁ ≫ Φ : Q ⟶ _) ≫ InfinityFoundations.sliceUnderVertexForget d = SSet.const s := by
    rw [Category.assoc, hΦ, hG₁]
  let B : T ⊗ Δ[1] ⟶ P := pullback.lift (SSet.const s') (body ≫ ι₁ ≫ Φ)
    (by rw [Category.assoc, hb₁, comp_const, const_comp]; rfl)
  let pt : Δ[0] ⟶ P := pullback.lift (SSet.const s') (pushout.inr _ _ ≫ ι₁ ≫ Φ)
    (by rw [Category.assoc, hb₁, comp_const, const_comp]; rfl)
  have hm : ∀ (f g : T ⟶ P) (H : T ⊗ Δ[1] ⟶ P), ι₀ ≫ H = f → ι₁ ≫ H = g →
      Nonempty (Homotopy f g) := fun f g H h₀ h₁ =>
    ⟨RelativeMorphism.Homotopy.mk H h₀ h₁ (by ext k ⟨⟨x, hx⟩, _⟩ <;> exact False.elim hx)⟩
  have hA₀ : ι₀ ≫ A = t := by
    refine pullback.hom_ext ((cancel_mono (fullSubcomplex D S).ι).1 ?_) ?_
    · simp only [A, Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι]
      rw [ι₀_comp_assoc, hG₀, pullback.condition]
      simp only [top, ψ, Category.assoc, pushout.inl_desc_assoc]
      rw [ι₁_comp_assoc, reassoc_of% hc₁]
      exact Category.assoc _ _ _
    · rw [Category.assoc, pullback.lift_snd, ι₀_comp_assoc, hΦ₀]
      simp only [top, ψ, Category.assoc, pushout.inl_desc]
      rw [ι₁_comp_assoc, hc₁, Category.comp_id]
  have hAB : ι₁ ≫ A = ι₁ ≫ B := by
    refine pullback.hom_ext ((cancel_mono (fullSubcomplex D S).ι).1 ?_) ?_
    · simp only [A, B, Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι]
      rw [ι₁_comp_assoc, hG₁, comp_const, const_comp, comp_const]
      rfl
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, ι₁_comp_assoc]
      exact Category.assoc _ _ _
  have hB₀ : ι₀ ≫ B = SSet.const (SSet.yonedaEquiv pt) := by
    have e : ι₀ ≫ B = SSet.stdSimplex.isTerminalObj₀.from T ≫ pt := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, comp_const,
          comp_const]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
          reassoc_of% (pushout.condition (f := (ι₀ : T ⟶ T ⊗ Δ[1]))
            (g := SSet.stdSimplex.isTerminalObj₀.from T))]
    rw [e, ← Equiv.symm_apply_apply SSet.yonedaEquiv pt, SSet.yonedaEquiv_symm_zero, comp_const,
      yonedaEquiv_const]
  exact ⟨SSet.yonedaEquiv pt, .trans _ _ _ (.rel _ _ (hm _ _ A hA₀ hAB))
    (.symm _ _ (.rel _ _ (hm _ _ B hB₀ rfl)))⟩

end InfinityCat
