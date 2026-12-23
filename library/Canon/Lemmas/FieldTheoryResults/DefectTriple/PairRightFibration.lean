/-
Horns lifted along one of two projections, over invertible edges of the other.
-/
import Canon.InfinityCat.Cofinal
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# One projection, right fibred over invertible edges of the other

Let `(a, b) : X ⟶ A ⊗ B` be an inner fibration along which invertible edges lift, such that the
edges with invertible image in `B` are `a`-Cartesian and suffice to lift every edge of `A` from
its end.  Then horns other than the initial ones lift along `(a, b)` over simplices with
invertible edges in `B`: over the core of `B` the map to `A ⊗ B` is a right fibration (Lurie,
*Higher topos theory*, 2.4.1.3 and 2.4.2.4).

## Main results

* `FieldTheoryResults.DefectTriple.isCartesianEdge_of_comp`.
* `FieldTheoryResults.DefectTriple.exists_hornFiller_of_pair`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- An edge that is Cartesian for a composite and has Cartesian image for the second map is
Cartesian for the inner fibration that is the first. -/
theorem isCartesianEdge_of_comp {X Y S : SSet.{u}} [Quasicategory Y] {p : X ⟶ Y} {r : Y ⟶ S}
    (hp : InnerFibration p) {e : X _⦋1⦌} (he : SSet.IsCartesianEdge (p ≫ r) e)
    (hpe : SSet.IsCartesianEdge r (p.app _ e)) : SSet.IsCartesianEdge p e := by
  have := hp
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  refine isCartesianEdge_of_isCoCartesianEdge_op ?_
  refine IsCoCartesianEdge.of_comp (q := opFunctor.map r) SSet.JoyalHorn.innerFibration_op ?_ ?_
  · have h := (isCartesianEdge_iff_isCoCartesianEdge_op e).1 he
    rwa [Functor.map_comp] at h
  · exact (isCartesianEdge_iff_isCoCartesianEdge_op _).1 hpe

/-- An edge with invertible second component is Cartesian for the projection to the first
factor. -/
theorem isCartesianEdge_fst {A B : SSet.{u}} [Quasicategory B] {f : (A ⊗ B : SSet.{u}) _⦋1⦌}
    (hf : B.IsInvertibleEdge f.2) : SSet.IsCartesianEdge (fst A B) f := by
  intro n σ τ hσ sq
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  have hB : SSet.IsCartesianEdge (stdSimplex.isTerminalObj₀.from B) f.2 :=
    isCartesianEdge_of_isInvertibleEdge
      ((quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from B)
        stdSimplex.isTerminalObj₀).1 ‹_›)
      (Edge.mk' f.2) ((isInvertibleEdge_iff_edge (Edge.mk' f.2)).2 hf)
  have sq' : CommSq (σ ≫ snd A B) Λ[n + 2, Fin.last (n + 2)].ι
      (stdSimplex.isTerminalObj₀.from B) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have := hB n (σ ≫ snd A B) _ ((congrArg (fun z : (A ⊗ B : SSet.{u}) _⦋1⦌ => z.2) hσ :)) sq'
  refine CommSq.HasLift.mk' ⟨lift τ sq'.lift, ?_, lift_fst _ _⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, sq.w]
  · rw [Category.assoc, lift_snd, sq'.fac_left]

/-- Every simplex of the horn `Λ[1, 1]` is the vertex `1`. -/
theorem horn_one_one_hom_ext {Z : SSet.{u}} {f g : (Λ[1, 1] : SSet.{u}) ⟶ Z}
    (h : ∀ v : (Λ[1, 1] : SSet.{u}) _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  have hx : x = (Λ[1, 1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      ((Λ[1, 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ d.unop 0).op x) := by
    refine Subtype.ext ?_
    have h₁ := congrArg (fun φ : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1] => φ.app d x)
      horn_one_one_ι.{u}
    have h₂ := congrArg (fun φ : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1] => φ.app d
      ((Λ[1, 1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        ((Λ[1, 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ d.unop 0).op x))) horn_one_one_ι.{u}
    exact h₁.trans h₂.symm
  rw [hx, NatTrans.naturality_apply, NatTrans.naturality_apply g, h]

/-- **Horns lift over invertible edges of the second factor.** -/
theorem exists_hornFiller_of_pair {X A B : SSet.{u}} [Quasicategory X] [Quasicategory A]
    [Quasicategory B] (a : X ⟶ A) (b : X ⟶ B) (hab : InnerFibration (lift a b))
    (hlift : ∀ (x : X _⦋0⦌) {y : (A ⊗ B : SSet.{u}) _⦋0⦌} (f : Edge ((lift a b).app _ x) y),
      IsInvertibleEdge f → ∃ (x' : X _⦋0⦌) (e : Edge x x'), IsInvertibleEdge e ∧
        (lift a b).app _ e.edge = f.edge)
    (hcart : ∀ e : X _⦋1⦌, B.IsInvertibleEdge (b.app _ e) → SSet.IsCartesianEdge a e)
    (hedge : ∀ (y : X _⦋0⦌) {z : A _⦋0⦌} (f : Edge z (a.app _ y)),
      ∃ (x : X _⦋0⦌) (e : Edge x y), a.app _ e.edge = f.edge ∧ B.IsInvertibleEdge (b.app _ e.edge))
    {n : ℕ} {i : Fin (n + 2)} (hi : 0 < i) (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ X)
    (τ : Δ[n + 1] ⟶ A ⊗ B)
    (hτ : ∀ e : (Δ[n + 1] : SSet.{u}) _⦋1⦌, B.IsInvertibleEdge ((τ ≫ snd A B).app _ e))
    (w : σ₀ ≫ lift a b = Λ[n + 1, i].ι ≫ τ) :
    ∃ σ : Δ[n + 1] ⟶ X, Λ[n + 1, i].ι ≫ σ = σ₀ ∧ σ ≫ lift a b = τ := by
  have : InnerFibration (lift a b) := hab
  have : Quasicategory (A ⊗ B : SSet.{u}) := quasicategory_tensorObj A B
  obtain _ | n := n
  · obtain rfl : i = 1 := by
      fin_cases i
      · exact absurd hi (lt_irrefl _)
      · rfl
    let v : (Λ[1, 1] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 1, by
      rw [horn_eq_iSup]
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
      exact ⟨⟨0, by simp⟩, (stdSimplex.mem_face_iff _ _).2 fun i => by decide +revert⟩⟩
    let y := σ₀.app _ v
    let s := τ.app _ (stdSimplex.obj₀Equiv.symm 0)
    let T := SSet.yonedaEquiv τ
    have hτv : τ.app _ (stdSimplex.obj₀Equiv.symm 1) = (lift a b).app _ y :=
      (congrArg (fun φ => φ.app _ v) w).symm
    let F : Edge s ((lift a b).app _ y) :=
      Edge.mk T (by rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply])
        (by rw [← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply, hτv])
    let f : Edge s.1 (a.app _ y) :=
      Edge.mk T.1 (congrArg Prod.fst F.src_eq) (congrArg Prod.fst F.tgt_eq)
    let g₀ : Edge s.2 (b.app _ y) :=
      Edge.mk T.2 (congrArg Prod.snd F.src_eq) (congrArg Prod.snd F.tgt_eq)
    obtain ⟨x, e, hea, heb⟩ := hedge y f
    let g₁ : Edge (b.app _ x) (b.app _ y) := e.map b
    have := (isInvertibleEdge_iff_isIso_homMk g₀).1 (hτ (SSet.yonedaEquiv (𝟙 _)))
    have := (isInvertibleEdge_iff_isIso_homMk g₁).1 heb
    obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk g₁.toTruncated ≫
      inv (Truncated.HomotopyCategory.homMk g₀.toTruncated))
    obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff g g₀ g₁).2
      (by rw [hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
    have hgi : IsInvertibleEdge g :=
      (isInvertibleEdge_iff_isIso_class g).2 (by rw [hg]; infer_instance)
    have hσf : a.app _ x = s.1 := by
      exact (congrArg (a.app _) e.src_eq.symm).trans ((δ_naturality_apply a 1 e.edge).trans
        ((congrArg (A.δ 1) hea).trans f.src_eq))
    let k : Edge (X := (A ⊗ B : SSet.{u})) ((lift a b).app _ x) (s.1, s.2) :=
      Edge.mk (A.σ 0 s.1, g.edge)
        (Prod.ext ((δ_comp_σ_succ_apply (0 : Fin 1) _).trans hσf.symm) g.src_eq)
        (Prod.ext (δ_comp_σ_self_apply (0 : Fin 1) _) g.tgt_eq)
    have hk : IsInvertibleEdge k := by
      obtain ⟨g', l, ⟨s₁⟩, ⟨t₁⟩⟩ := hgi
      let ea := Edge.id s.1
      let sA := Edge.CompStruct.idComp ea
      exact ⟨Edge.mk (A.σ 0 s.1, g'.edge) (Prod.ext ea.src_eq g'.src_eq)
          (Prod.ext (ea.tgt_eq.trans hσf.symm) g'.tgt_eq),
        Edge.mk (A.σ 0 s.1, l.edge) (Prod.ext ea.src_eq l.src_eq)
          (Prod.ext (ea.tgt_eq.trans hσf.symm) l.tgt_eq),
        ⟨Edge.CompStruct.mk (sA.simplex, s₁.simplex) (Prod.ext sA.d₂ s₁.d₂) (Prod.ext sA.d₀ s₁.d₀)
          (Prod.ext (sA.d₁.trans (congrArg (A.σ 0) hσf.symm)) s₁.d₁)⟩,
        ⟨Edge.CompStruct.mk (sA.simplex, t₁.simplex) (Prod.ext sA.d₂ t₁.d₂) (Prod.ext sA.d₀ t₁.d₀)
          (Prod.ext sA.d₁ t₁.d₁)⟩⟩
    obtain ⟨x₁, k₁, hk₁, hk₁r⟩ := hlift x k hk
    have hcoc : IsCoCartesianEdge (lift a b) k₁.edge :=
      isCoCartesianEdge_of_isInvertibleEdge hab k₁ ((isInvertibleEdge_iff_edge _).1 hk₁)
    obtain ⟨t, ht₂, ht₁, ht⟩ := hcoc.exists_two_simplex e.edge (e.src_eq.trans k₁.src_eq.symm)
      ((A.σ 0 f.edge, c.simplex) : (A ⊗ B : SSet.{u}) _⦋2⦌)
      ((Prod.ext ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
          (congrArg (A.σ 0) f.src_eq)) c.d₂).trans hk₁r.symm)
      (Prod.ext ((δ_comp_σ_succ_apply (0 : Fin 2) _).trans hea.symm) c.d₁)
    refine ⟨SSet.yonedaEquiv.symm (X.δ 0 t), horn_one_one_hom_ext fun z => ?_,
      SSet.yonedaEquiv.injective ?_⟩
    · have hz : z = v := Subtype.ext ((congrArg (fun φ : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1] =>
          φ.app _ z) horn_one_one_ι.{u}).trans (SSet.const_app_vertex _ _))
      subst hz
      change (SSet.yonedaEquiv.symm (X.δ 0 t)).app _ (stdSimplex.obj₀Equiv.symm 1) = y
      rw [yonedaEquiv_symm_app_one]
      exact ((δ_comp_δ_self_apply (i := (0 : Fin 2)) t).trans
        ((congrArg (X.δ 0) ht₁).trans e.tgt_eq))
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, δ_naturality_apply, ht]
      exact Prod.ext (δ_comp_σ_self_apply (0 : Fin 2) f.edge) c.d₀
  · by_cases hlast : i = Fin.last (n + 2)
    · subst hlast
      let l : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋1⦌ :=
        horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
          (Fin.le_last _) (by
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
            exact Finset.card_le_two.trans (by omega))
      let e : X _⦋1⦌ := σ₀.app _ l
      have hinv : B.IsInvertibleEdge (b.app _ e) :=
        (congrArg B.IsInvertibleEdge
          (congrArg (fun φ : _ ⟶ A ⊗ B => ((φ.app _ l) : (A ⊗ B : SSet.{u}) _⦋1⦌).2) w)).mpr
          (hτ l.1)
      have hc : SSet.IsCartesianEdge (lift a b) e := by
        refine isCartesianEdge_of_comp hab (r := fst A B) ?_ ?_
        · rw [lift_fst]; exact hcart _ hinv
        · exact isCartesianEdge_fst hinv
      have sq : CommSq σ₀ Λ[n + 2, Fin.last (n + 2)].ι (lift a b) τ := ⟨w⟩
      have := hc n _ _ rfl sq
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    · exact exists_inner_horn_lift (lift a b) hi (Fin.lt_last_iff_ne_last.2 hlast) _ _ w

end FieldTheoryResults.DefectTriple

end
