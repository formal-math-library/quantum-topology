import Canon.InfinityCat.AltSlice
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.CatLimits.SimplexSheaf
import Mathlib.Logic.Relation

/-!
# Homotopies of cylinders that keep both ends

Two maps on `(K ⊗ B) ⊗ Δ[1]` are related over a subcomplex `D` of `B` if a homotopy between them
is constant over `D` and at both ends of the cylinder.  In a quasicategory such a homotopy given
over a subcomplex extends when one of its ends is given on the whole of `B`: its edges at the
vertices, all of which are at the ends, are degenerate.

## Main definitions and results

* `InfinityCat.CylinderHomotopy.RelStep`: the relation.
* `InfinityCat.CylinderHomotopy.exists_extension`: extension of homotopies.
* `InfinityCat.CylinderHomotopy.exists_glue`: gluing a homotopy on a simplex to the constant one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat.CylinderHomotopy

variable {K Y B : SSet.{u}}

/-- The part of a cylinder over a subcomplex, with both ends. -/
def fixedPart (K : SSet.{u}) (D : B.Subcomplex) : ((K ⊗ B) ⊗ Δ[1]).Subcomplex :=
  (D.preimage (snd K B)).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)

/-- Membership in the fixed part. -/
theorem mem_fixedPart_iff {D : B.Subcomplex} {d : SimplexCategoryᵒᵖ}
    (x : ((K ⊗ B) ⊗ Δ[1]).obj d) :
    x ∈ (fixedPart K D).obj d ↔
      x.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d ∨ x.1.2 ∈ D.obj d :=
  Subcomplex.mem_unionProd_iff _ _ _

/-- The homotopy `H` is constant at `G` on the subcomplex `A`. -/
def IsConstantOn {W : SSet.{u}} (H : Δ[1] ⊗ W ⟶ Y) (A : W.Subcomplex) (G : W ⟶ Y) : Prop :=
  ∀ (d : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj d) (x : W.obj d),
    x ∈ A.obj d → H.app d (e, x) = G.app d x

/-- A homotopy from `G` to `G'` constant over `D` and at both ends. -/
def RelStep (D : B.Subcomplex) (G G' : (K ⊗ B) ⊗ Δ[1] ⟶ Y) : Prop :=
  ∃ H : Δ[1] ⊗ ((K ⊗ B) ⊗ Δ[1]) ⟶ Y,
    HomInitial.endMap 0 _ ≫ H = G ∧ HomInitial.endMap 1 _ ≫ H = G' ∧
      IsConstantOn H (fixedPart K D) G

/-- Related cylinders agree over the fixed part. -/
theorem RelStep.eq_on {D : B.Subcomplex} {G G' : (K ⊗ B) ⊗ Δ[1] ⟶ Y} (h : RelStep D G G')
    {d : SimplexCategoryᵒᵖ} (x : ((K ⊗ B) ⊗ Δ[1]).obj d) (hx : x ∈ (fixedPart K D).obj d) :
    G'.app d x = G.app d x := by
  obtain ⟨H, -, h₁, hc⟩ := h
  rw [← h₁]
  exact hc d _ x hx

/-- A relation over a larger subcomplex gives one over a smaller one. -/
theorem RelStep.mono {D D' : B.Subcomplex} (hD : D' ≤ D) {G G' : (K ⊗ B) ⊗ Δ[1] ⟶ Y}
    (h : RelStep D G G') : RelStep D' G G' := by
  obtain ⟨H, h₀, h₁, hc⟩ := h
  refine ⟨H, h₀, h₁, fun d e x hx ↦ hc d e x ?_⟩
  rw [mem_fixedPart_iff] at hx ⊢
  exact hx.imp id (hD d ·)

/-- A homotopy over a subcomplex, constant at both ends, with one of its ends given on the whole
of `B` extends to `B`, constant at both ends. -/
theorem exists_extension [Quasicategory Y] (D : B.Subcomplex) (i : Fin 2)
    (H : Δ[1] ⊗ ((K ⊗ (D : SSet.{u})) ⊗ Δ[1]) ⟶ Y) (w : (K ⊗ B) ⊗ Δ[1] ⟶ Y)
    (hw : HomInitial.endMap i _ ≫ H = (K ◁ D.ι) ▷ Δ[1] ≫ w)
    (hH : ∀ (d : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj d)
      (x : ((K ⊗ (D : SSet.{u})) ⊗ Δ[1]).obj d),
      x.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d →
        H.app d (e, x) = w.app d ((x.1.1, x.1.2.1), x.2)) :
    ∃ H' : Δ[1] ⊗ ((K ⊗ B) ⊗ Δ[1]) ⟶ Y, Δ[1] ◁ ((K ◁ D.ι) ▷ Δ[1]) ≫ H' = H ∧
      HomInitial.endMap i _ ≫ H' = w ∧ IsConstantOn H' (fixedPart K ⊥) w := by
  let L : SSet.{u} := Δ[1] ⊗ (K ⊗ B)
  let S : L.Subcomplex := (D.preimage (snd K B)).preimage (snd Δ[1] (K ⊗ B))
  let G : (S : SSet.{u}) ⊗ Δ[1] ⟶ Y :=
    { app := fun d ↦ ↾fun q ↦ H.app d ((q.1.1.1,
          ((q.1.1.2.1, (⟨q.1.1.2.2, q.1.2⟩ : (D : SSet.{u}).obj d)), q.2)) :
            (Δ[1] ⊗ ((K ⊗ (D : SSet.{u})) ⊗ Δ[1])).obj d)
      naturality := fun d d' f ↦ ConcreteCategory.hom_ext _ _ fun q ↦
        NatTrans.naturality_apply H f
          ((q.1.1.1, ((q.1.1.2.1, (⟨q.1.1.2.2, q.1.2⟩ : (D : SSet.{u}).obj d)), q.2)) :
            (Δ[1] ⊗ ((K ⊗ (D : SSet.{u})) ⊗ Δ[1])).obj d) }
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (j : Fin 2),
      endSimplex d j ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d := fun d j ↦
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S G (snd _ _ ≫ ι₀ ≫ w) (snd _ _ ≫ ι₁ ≫ w)
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun q ↦ hH d q.1.1
      ((q.1.2.1, ⟨q.1.2.2, q.2⟩), endSimplex d 0) (hends d 0))
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun q ↦ hH d q.1.1
      ((q.1.2.1, ⟨q.1.2.2, q.2⟩), endSimplex d 1) (hends d 1))
  let A : ((K ⊗ B) ⊗ Δ[1]).Subcomplex := fixedPart K D
  let g : Δ[1] ⊗ (A : SSet.{u}) ⟶ Y :=
    { app := fun d ↦ ↾fun q ↦ f.app d ⟨((q.1, q.2.1.1), q.2.1.2),
        (Subcomplex.mem_unionProd_iff _ _ _).2 ((mem_fixedPart_iff _).1 q.2.2)⟩
      naturality := fun d d' φ ↦ ConcreteCategory.hom_ext _ _ fun q ↦
        NatTrans.naturality_apply f φ (⟨((q.1, q.2.1.1), q.2.1.2),
          (Subcomplex.mem_unionProd_iff _ _ _).2 ((mem_fixedPart_iff _).1 q.2.2)⟩ :
            (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).obj d) }
  have hgend : ∀ (d : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj d) (x : (A : SSet.{u}).obj d),
      x.1.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d → g.app d (e, x) = w.app d x.1 := by
    intro d e x hx
    obtain ⟨j, hj⟩ := exists_eq_endSimplex_of_mem_boundary hx
    have hx' : (x.1.1, endSimplex d j) = x.1 := Prod.ext rfl hj.symm
    fin_cases j
    · exact (hf₀ d _ hj).trans (congrArg (w.app d) hx')
    · exact (hf₁ d _ hj).trans (congrArg (w.app d) hx')
  have hgw : HomInitial.endMap i _ ≫ g = A.ι ≫ w := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain hx | hx := (mem_fixedPart_iff _).1 x.2
    · exact hgend d _ x hx
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hw d)
        (((x.1.1.1, (⟨x.1.1.2, hx⟩ : (D : SSet.{u}).obj d)), x.1.2) :
          ((K ⊗ (D : SSet.{u})) ⊗ Δ[1]).obj d))
      exact hfG d ⟨((_, x.1.1), x.1.2),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)⟩ hx
  have hA : ∀ b : ((K ⊗ B) ⊗ Δ[1]) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b ↦
    (mem_fixedPart_iff _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  have hedge : ∀ (b : (A : SSet.{u}) _⦋0⦌), ∃ z,
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (X := Δ[1]) b) ≫ g) = Y.σ 0 z := fun b ↦
    ⟨w.app _ b.1, by
      refine (hgend _ _ _ ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _
        (by simp [boundary_obj_eq_univ]))).trans ?_
      refine (NatTrans.naturality_apply w _ b.1).trans ?_
      exact congrArg (fun f ↦ Y.map f (w.app _ b.1))
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _))⟩
  obtain ⟨l, hl, hli⟩ : ∃ l : Δ[1] ⊗ ((K ⊗ B) ⊗ Δ[1]) ⟶ Y, Δ[1] ◁ A.ι ≫ l = g ∧
      HomInitial.endMap i _ ≫ l = w := by
    fin_cases i
    · exact HomInitial.exists_extension_zero A hA g w hgw fun n b _ _ ↦ hedge _
    · exact HomInitial.exists_extension_one A hA g w hgw fun n b _ _ ↦ hedge _
  refine ⟨l, SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_, hli,
    fun d e x hx ↦ ?_⟩
  · have hq : ((q.2.1.1, q.2.1.2.1), q.2.2) ∈ A.obj d :=
      (mem_fixedPart_iff _).2 (Or.inr q.2.1.2.2)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl d)
      ((q.1, (⟨_, hq⟩ : (A : SSet.{u}).obj d)) : (Δ[1] ⊗ (A : SSet.{u})).obj d)).trans
      (hfG d ⟨((q.1, (q.2.1.1, q.2.1.2.1)), q.2.2),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr q.2.1.2.2)⟩ q.2.1.2.2)
  · obtain hx | hx := (mem_fixedPart_iff _).1 hx
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl d)
        ((e, (⟨x, (mem_fixedPart_iff _).2 (Or.inl hx)⟩ : (A : SSet.{u}).obj d)) :
          (Δ[1] ⊗ (A : SSet.{u})).obj d)).trans (hgend d e _ hx)
    · exact (Set.notMem_empty _ hx).elim

/-- A map on the product of a union of a subcomplex and a simplex with a fixed simplicial set is
given by maps on the two parts that agree on the boundary of the simplex. -/
theorem exists_glue {J : SSet.{u}} (C : B.Subcomplex) {n : ℕ} {x : B _⦋n⦌}
    (hx : x ∈ B.nonDegenerate n) (hxC : x ∉ C.obj _) (β : (∂Δ[n] : SSet.{u}) ⟶ C)
    (hβ : β ≫ C.ι = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x) (c : J ⊗ (C : SSet.{u}) ⟶ Y)
    (b : J ⊗ Δ[n] ⟶ Y) (hb : J ◁ ∂Δ[n].ι ≫ b = J ◁ β ≫ c) :
    ∃ c' : J ⊗ ((C ⊔ Subcomplex.ofSimplex x : B.Subcomplex) : SSet.{u}) ⟶ Y,
      J ◁ Subcomplex.homOfLE (le_sup_left : C ≤ C ⊔ Subcomplex.ofSimplex x) ≫ c' = c ∧
      J ◁ SSet.yonedaEquiv.symm (⟨x, Or.inr (Subcomplex.mem_ofSimplex_obj x)⟩ :
        ((C ⊔ Subcomplex.ofSimplex x : B.Subcomplex) : SSet.{u}) _⦋n⦌) ≫ c' = b := by
  obtain ⟨c', h₁, h₂⟩ := (isSheafOnSimplices_yoneda ((ihom J).obj Y)).exists_glue_simplex C hx hxC
    β hβ (curry c) (curry b) (by
      show ∂Δ[n].ι ≫ curry b = β ≫ curry c
      rw [← curry_natural_left, ← curry_natural_left, hb])
  refine ⟨uncurry c', ?_, ?_⟩
  · rw [← uncurry_natural_left]
    exact (congrArg uncurry h₁).trans (uncurry_curry c)
  · rw [← uncurry_natural_left]
    exact (congrArg uncurry h₂).trans (uncurry_curry b)

/-- The coordinates of a homotopy of cylinders, the one of `B` last. -/
def split (K L : SSet.{u}) :
    Δ[1] ⊗ ((K ⊗ L) ⊗ Δ[1]) ⟶ (Δ[1] ⊗ (K ⊗ Δ[1])) ⊗ L where
  app _ := ↾fun q ↦ ((q.1, (q.2.1.1, q.2.2)), q.2.1.2)

/-- The inverse of `split`. -/
def merge (K L : SSet.{u}) :
    (Δ[1] ⊗ (K ⊗ Δ[1])) ⊗ L ⟶ Δ[1] ⊗ ((K ⊗ L) ⊗ Δ[1]) where
  app _ := ↾fun q ↦ (q.1.1, ((q.1.2.1, q.2), q.1.2.2))

/-- The constant homotopy over a subcomplex and a homotopy on a simplex constant on its boundary
glue to a homotopy over their union. -/
theorem exists_homotopy_on_union (C : B.Subcomplex) {n : ℕ} {x : B _⦋n⦌}
    (hx : x ∈ B.nonDegenerate n) (hxC : x ∉ C.obj _)
    (hβ : Subcomplex.range (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x) ≤ C)
    (G : (K ⊗ B) ⊗ Δ[1] ⟶ Y) (S : Δ[1] ⊗ ((K ⊗ Δ[n]) ⊗ Δ[1]) ⟶ Y) (N : (K ⊗ Δ[n]) ⊗ Δ[1] ⟶ Y)
    (hS : IsConstantOn S (fixedPart K ∂Δ[n]) N)
    (hN : ∀ (d : SimplexCategoryᵒᵖ) (y : ((K ⊗ Δ[n]) ⊗ Δ[1]).obj d),
      y ∈ (fixedPart K ∂Δ[n]).obj d →
        N.app d y = G.app d ((y.1.1, (SSet.yonedaEquiv.symm x).app d y.1.2), y.2)) :
    ∃ H : Δ[1] ⊗ ((K ⊗ ((C ⊔ Subcomplex.ofSimplex x : B.Subcomplex) : SSet.{u})) ⊗ Δ[1]) ⟶ Y,
      (∀ (d : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj d)
        (z : ((K ⊗ ((C ⊔ Subcomplex.ofSimplex x : B.Subcomplex) : SSet.{u})) ⊗ Δ[1]).obj d),
        (z.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d ∨ z.1.2.1 ∈ C.obj d) →
          H.app d (e, z) = G.app d ((z.1.1, z.1.2.1), z.2)) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj d)
        (y : ((K ⊗ Δ[n]) ⊗ Δ[1]).obj d),
          H.app d (e, ((y.1.1, (SSet.yonedaEquiv.symm (⟨x, Or.inr (Subcomplex.mem_ofSimplex_obj x)⟩ :
            ((C ⊔ Subcomplex.ofSimplex x : B.Subcomplex) : SSet.{u}) _⦋n⦌)).app d y.1.2), y.2)) =
              S.app d (e, y) := by
  let β : (∂Δ[n] : SSet.{u}) ⟶ C := Subcomplex.lift _ hβ
  have hβι : β ≫ C.ι = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x := Subcomplex.lift_ι _ _
  obtain ⟨c', h₁, h₂⟩ := exists_glue C hx hxC β hβι
    (merge K C ≫ snd _ _ ≫ (K ◁ C.ι) ▷ Δ[1] ≫ G) (merge K Δ[n] ≫ S) (by
      refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
      have hq : ((q.1.2.1, q.2.1), q.1.2.2) ∈ (fixedPart K ∂Δ[n]).obj d :=
        (mem_fixedPart_iff _).2 (Or.inr q.2.2)
      refine (hS d q.1.1 _ hq).trans ((hN d _ hq).trans ?_)
      exact congrArg (fun z ↦ G.app d ((q.1.2.1, z), q.1.2.2))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hβι d) q.2).symm)
  refine ⟨split K _ ≫ c', fun d e z hz ↦ ?_, fun d e y ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d)
      (((e, (y.1.1, y.2)), y.1.2) : ((Δ[1] ⊗ (K ⊗ Δ[1])) ⊗ Δ[n]).obj d)⟩
  by_cases hC : z.1.2.1 ∈ C.obj d
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d)
      (((e, (z.1.1, z.2)), (⟨z.1.2.1, hC⟩ : (C : SSet.{u}).obj d)) :
        ((Δ[1] ⊗ (K ⊗ Δ[1])) ⊗ (C : SSet.{u})).obj d)
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff x _).1 (z.1.2.2.resolve_left hC)
  let y : ((K ⊗ Δ[n]) ⊗ Δ[1]).obj d := ((z.1.1, stdSimplex.objEquiv.symm φ), z.2)
  have hy : y ∈ (fixedPart K ∂Δ[n]).obj d := (mem_fixedPart_iff _).2 (Or.inl (hz.resolve_right hC))
  have hφ' : (SSet.yonedaEquiv.symm x).app d (stdSimplex.objEquiv.symm φ) = z.1.2.1 := by
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    exact hφ
  have hzy : z = ((z.1.1, (SSet.yonedaEquiv.symm (⟨x, Or.inr (Subcomplex.mem_ofSimplex_obj x)⟩ :
      ((C ⊔ Subcomplex.ofSimplex x : B.Subcomplex) : SSet.{u}) _⦋n⦌)).app d
        (stdSimplex.objEquiv.symm φ)), z.2) := by
    exact Prod.ext (Prod.ext rfl (Subtype.ext
      ((congrArg Subtype.val (SSet.yonedaEquiv_symm_app_objEquiv_symm _ φ)).trans hφ).symm)) rfl
  refine Eq.trans ?_ ((hS d e y hy).trans ((hN d y hy).trans
    (congrArg (fun b ↦ G.app d ((z.1.1, b), z.2)) hφ')))
  rw [hzy]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d)
    (((e, (z.1.1, z.2)), stdSimplex.objEquiv.symm φ) :
      ((Δ[1] ⊗ (K ⊗ Δ[1])) ⊗ Δ[n]).obj d)

end InfinityCat.CylinderHomotopy
