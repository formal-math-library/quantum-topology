import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.LeadingBar

/-!
# Composites beside leading indices of length at most one

When the leading indices of a multi-simplex have length at most one, a section over the maps into
it is composite exactly when its restrictions along adjoining unit cells in these directions are.

## Main definitions

* `Canon.NerveSection.leadingRestrict`

## Main results

* `Canon.NerveSection.isCompositeAlgebra_iff_forall_leadingRestrict`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {r k : ℕ}

/-- Joining with the unit cell in front. -/
abbrev unitJoinLeadingOp (r k : ℕ) : (MultiSimplex k)ᵒᵖ ⥤ (MultiSimplex (r + k))ᵒᵖ :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj (op (one r))) ⋙ joinLeadingOp k r

/-- Adjoining a unit cell of the leading block to the maps into the other one. -/
abbrev leadingBeside {a : MultiSimplex r} (v : MultiSimplex k) (u : one r ⟶ a) :
    Over v ⥤ Over ((joinIndex r k).obj (a, v)) :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj (Over.mk u)) ⋙ leadingOver a v

/-- Moving both ends along equalities and back. -/
theorem comp_eqToHom_conj {C : Type*} [Category C] {A B X X' : C} (f : A ⟶ X) (e₁ : A = B)
    (e₂ : B = A) (e₃ : X = X') (e₄ : X' = X) :
    (eqToHom e₁ ≫ eqToHom e₂ ≫ f ≫ eqToHom e₃) ≫ eqToHom e₄ = f := by
  subst e₁ e₃
  simp

end MultiSimplex

open MultiSimplex

namespace NerveSection

variable {r k : ℕ} {F : (MultiSimplex (r + k))ᵒᵖ ⥤ SSet.{u}} {a : MultiSimplex r}
  {v : MultiSimplex k}

/-- A section over the maps into a join, on the maps into the last block beside a unit cell. -/
noncomputable def leadingRestrict
    (T : NerveSection (nerveMap (Over.forget ((joinIndex r k).obj (a, v))).op) F)
    (u : one r ⟶ a) :
    NerveSection (nerveMap (Over.forget v).op) (unitJoinLeadingOp r k ⋙ F) :=
  toComp (G₀ := unitJoinLeadingOp r k) (T.pullback (nerveMap (leadingBeside v u).op))

/-- The bar cylinder beside a cellular unit cell is the restriction of that of the whole. -/
theorem barMap_leadingRestrict
    (T : NerveSection (nerveMap (Over.forget ((joinIndex r k).obj (a, v))).op) F)
    {φ : one (r + k) ⟶ (joinIndex r k).obj (a, v)} (hu : IsCellular (leadingUnit φ)) :
    barMap (T.leadingRestrict (leadingUnit φ)) (leadingRest φ) =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (leadingIncl hu).op) ▷ Δ[1] ≫ barMap T φ ≫
        F.map (eqToHom (congrArg op (joinIndex_one (m := r) (n := k)).symm)) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, e⟩ ↦ ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) m) _)
  let ψ : one k ⟶ v := leadingRest φ
  let w := (joinIndex r k).obj (a, v)
  let c := leadingBeside v (leadingUnit φ)
  let G := barCylinder ψ ⋙ (wideSubcategoryInclusion (activeOver _)).op ⋙ c.op
  let G' := (𝟭 (Fin 2)).prod (leadingIncl hu).op ⋙ barCylinder φ ⋙
    (wideSubcategoryInclusion (activeOver w)).op
  let x : ComposableArrows (Fin 2 × (BarIndex ψ)ᵒᵖ) m.unop.len :=
    Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor σ.down
  have hφ : c.obj (Over.mk ψ) = Over.mk φ :=
    Functor.congr_obj (leadingSplitOver_leadingOver a v) (Over.mk φ)
  have hkey : ∀ {A B B' : Over w} (_ : A = Over.mk φ) (_ : B = B') {f : A ⟶ B}
      {f' : Over.mk φ ⟶ B'}, IsActive f.left → IsActive f'.left → HEq f.op f'.op := by
    rintro A B B' rfl rfl f f' hf hf'
    exact heq_of_eq (congrArg Quiver.Hom.op
      (Over.OverMorphism.ext ((eq_endsMap hf).trans (eq_endsMap hf').symm)))
  have hobj : ∀ p, G.obj p = G'.obj p := by
    rintro ⟨i, X⟩
    match i with
    | 0 => rfl
    | 1 => exact congrArg op hφ
  have hactive : ∀ {A B : Over v} (g : A ⟶ B), IsActive g.left → IsActive (c.map g).left :=
    fun g hg ↦ isActive_joinIndex_map (fun _ ↦ ⟨rfl, rfl⟩) hg
  have hG : G = G' := by
    refine CategoryTheory.Functor.hext hobj ?_
    rintro ⟨i, X⟩ ⟨l, Y⟩ ⟨u', g⟩
    match i, l with
    | 0, 0 =>
      obtain rfl : u' = 𝟙 _ := Subsingleton.elim _ _
      refine heq_of_eq (congrArg Quiver.Hom.op (Over.OverMorphism.ext ?_))
      exact (congrArg (fun a ↦ (c.map a).left) (Category.comp_id g.unop.hom.1)).trans
        (Category.comp_id _).symm
    | 0, 1 => exact hkey hφ rfl (hactive _ ((barCylinder ψ).map (u', g)).unop.2)
                ((barCylinder φ).map (u', (leadingIncl hu).op.map g)).unop.2
    | 1, 0 => exact absurd (leOfHom u' : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact hkey hφ hφ (hactive _ ((barCylinder ψ).map (u', g)).unop.2)
                ((barCylinder φ).map (u', (leadingIncl hu).op.map g)).unop.2
  have key : ∀ (y y' : ComposableArrows (Over w)ᵒᵖ m.unop.len), y = y' →
      ∀ {d : (MultiSimplex (r + k))ᵒᵖ} (b : op y.right.unop.left ⟶ d)
        (b' : op y'.right.unop.left ⟶ d), HEq b b' →
      (F.map b).app m (T.app y) = (F.map b').app m (T.app y') := by
    rintro y _ rfl d b b' h
    rw [eq_of_heq h]
  refine key (x ⋙ G) (x ⋙ G') (congrArg (x ⋙ ·) hG) _ _ ?_
  refine op_hom_heq_of_isActive joinIndex_one.symm
    (congrArg (fun A : (Over w)ᵒᵖ ↦ A.unop.left) (hobj x.right))
    (isActive_joinIndex_map (fun _ ↦ ⟨rfl, rfl⟩) fun _ ↦ ⟨rfl, rfl⟩) ?_
  exact isActive_comp (isActive_iso_hom (eqToIso (congrArg op joinIndex_one.symm)).unop)
    fun _ ↦ ⟨rfl, rfl⟩

variable (ha : ∀ i, (a i).len ≤ 1)

include ha

/-- Beside leading indices of length at most one, composites are seen on the other block. -/
theorem isCompositeAlgebra_iff_forall_leadingRestrict (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (T : NerveSection (nerveMap (Over.forget ((joinIndex r k).obj (a, v))).op) F) :
    IsCompositeAlgebra T ↔ ∀ u : one r ⟶ a, IsCompositeAlgebra (T.leadingRestrict u) := by
  let t := F.map (eqToHom (congrArg op (joinIndex_one (m := r) (n := k)).symm))
  have ht : IsIso t := F.map_isIso _
  have main : ∀ (φ : one (r + k) ⟶ (joinIndex r k).obj (a, v))
      (x : (F.obj (op (one (r + k)))) _⦋0⦌), SSet.ι₁ ≫ barMap T φ = SSet.const x →
      (SSet.ι₁ ≫ barMap (T.leadingRestrict (leadingUnit φ)) (leadingRest φ) =
          SSet.const (t.app _ x)) ∧
        (SSet.IsColimitCylinder (barMap (T.leadingRestrict (leadingUnit φ)) (leadingRest φ))
            (t.app _ x) ↔
          SSet.IsColimitCylinder (barMap T φ) x) := by
    intro φ x hx
    have hu := isCellular_of_len_le_one ha (leadingUnit φ)
    have := hF (op (one (r + k)))
    have := hF (op ((joinIndex r k).obj (one r, one k)))
    have hx' : SSet.ι₁ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (leadingIncl hu).op) ▷ Δ[1] ≫
        barMap T φ = SSet.const x := by
      rw [SSet.ι₁_comp_assoc, hx, SSet.comp_const]
    rw [barMap_leadingRestrict T hu]
    refine ⟨?_, ?_⟩
    · exact (congrArg (SSet.ι₁ ≫ ·) (Category.assoc _ _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) hx').trans (SSet.const_comp x t)))
    · rw [← Category.assoc (_ ▷ _)]
      exact (@SSet.isColimitCylinder_comp_isIso_iff _ _ _ _ _ hx' t ht).trans
        (isColimitCylinder_leadingIncl_iff hu hx)
  simp only [isCompositeAlgebra_iff_cylinder]
  refine ⟨fun h u ψ z hz ↦ ?_, fun h φ x hx ↦ (main φ x hx).2.1 (h _ _ _ (main φ x hx).1)⟩
  let e := eqToHom (joinIndex_one (m := r) (n := k)).symm
  let φ : one (r + k) ⟶ (joinIndex r k).obj (a, v) :=
    e ≫ ((leadingOver a v).obj (Over.mk ψ, Over.mk u)).hom
  have hu : leadingUnit φ = u := by
    refine (congrArg (· ≫ _) (((outerProj r k).map_comp _ _).trans (congrArg₂ (· ≫ ·)
      (eqToHom_map _ _) (outerProj_map_leadingOver _)))).trans ?_
    exact comp_eqToHom_conj _ _ _ _ _
  have hψ : leadingRest φ = ψ := by
    refine (congrArg (· ≫ _) (((innerProj r k).map_comp _ _).trans (congrArg₂ (· ≫ ·)
      (eqToHom_map _ _) (innerProj_map_leadingOver _)))).trans ?_
    exact comp_eqToHom_conj _ _ _ _ _
  obtain ⟨x, hx⟩ := exists_ι₁_barMap T φ
  have hm := main φ x hx
  rw [hu, hψ] at hm
  obtain rfl : z = t.app _ x := const_barIndex_injective (hz.symm.trans hm.1)
  exact hm.2.2 (h φ x hx)

end NerveSection

end Canon
