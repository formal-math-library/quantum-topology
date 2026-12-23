import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.EvalTransform
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.TrailingBar

/-!
# Composites beside trailing indices of length zero

When the last indices of a multi-simplex have length zero, a section over the maps into it is
composite exactly when its restriction along adjoining the unit cell in these directions is.

## Main definitions

* `Canon.NerveSection.trailingRestrict`

## Main results

* `Canon.NerveSection.isCompositeAlgebra_trailingRestrict_iff`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {n k r : ℕ}

/-- Joining with the unit cell. -/
abbrev unitJoinOp (k r : ℕ) : (MultiSimplex k)ᵒᵖ ⥤ (MultiSimplex (k + r))ᵒᵖ :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj (op (one r))) ⋙ joinOp k r

/-- Adjoining a unit cell to the maps into the first block. -/
abbrev unitBeside (w : MultiSimplex (k + r)) (u : one r ⟶ (innerProj k r).obj w) :
    Over ((outerProj k r).obj w) ⥤ Over w :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj (Over.mk u)) ⋙ joinOver w

/-- Joins of active maps are active. -/
theorem isActive_joinIndex_map {a a' : MultiSimplex k} {b b' : MultiSimplex r} {f : a ⟶ a'}
    {g : b ⟶ b'} (hf : IsActive f) (hg : IsActive g) :
    IsActive ((joinIndex k r).map (CategoryTheory.Prod.mkHom f g : (a, b) ⟶ (a', b'))) := fun i ↦ by
  induction i using Fin.addCases with
  | left i =>
    refine ⟨Fin.ext ((joinIndex_map_left f g i 0).trans ?_),
      Fin.ext ((joinIndex_map_left f g i _).trans ?_)⟩
    · exact congrArg Fin.val ((congrArg (f i).toOrderHom (Fin.ext rfl)).trans (hf i).1)
    · refine (congrArg Fin.val ((congrArg (f i).toOrderHom (Fin.ext ?_)).trans (hf i).2)).trans ?_
      · exact congrArg SimplexCategory.len (joinIndex_left a b i)
      · exact (congrArg SimplexCategory.len (joinIndex_left a' b' i)).symm
  | right i =>
    refine ⟨Fin.ext ((joinIndex_map_right f g i 0).trans ?_),
      Fin.ext ((joinIndex_map_right f g i _).trans ?_)⟩
    · exact congrArg Fin.val ((congrArg (g i).toOrderHom (Fin.ext rfl)).trans (hg i).1)
    · refine (congrArg Fin.val ((congrArg (g i).toOrderHom (Fin.ext ?_)).trans (hg i).2)).trans ?_
      · exact congrArg SimplexCategory.len (joinIndex_right a b i)
      · exact (congrArg SimplexCategory.len (joinIndex_right a' b' i)).symm

/-- Active maps out of a unit cell, up to a renaming of the cell, are unique. -/
theorem op_hom_heq_of_isActive {c Y Y' : MultiSimplex n} (hc : one n = c) (e : Y = Y')
    {f : c ⟶ Y} {f' : c ⟶ Y'} (hf : IsActive f) (hf' : IsActive f') : HEq f.op f'.op := by
  subst hc e
  rw [eq_endsMap hf, eq_endsMap hf']

end MultiSimplex

open MultiSimplex

namespace NerveSection

variable {k r : ℕ} {F : (MultiSimplex (k + r))ᵒᵖ ⥤ SSet.{u}} {w : MultiSimplex (k + r)}

/-- A section over the maps into a multi-simplex, on the maps into its first block beside a unit
cell. -/
noncomputable def trailingRestrict (T : NerveSection (nerveMap (Over.forget w).op) F)
    (u : one r ⟶ (innerProj k r).obj w) :
    NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op) (unitJoinOp k r ⋙ F) :=
  toComp (G₀ := unitJoinOp k r) (T.pullback (nerveMap (unitBeside w u).op))

variable (hr : ∀ i, (w (Fin.natAdd k i)).len = 0)

include hr

/-- The bar cylinder beside a unit cell is the restriction of that of the whole. -/
theorem barMap_trailingRestrict (T : NerveSection (nerveMap (Over.forget w).op) F)
    (ψ : one (k + r) ⟶ w) :
    barMap (T.trailingRestrict (innerProj k r |>.map ψ))
        ((outerProj k r).map ψ : one k ⟶ (outerProj k r).obj w) =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (trailingIncl hr ψ).op) ▷ Δ[1] ≫ barMap T ψ ≫
        F.map (eqToHom (congrArg op (joinIndex_one (m := k) (n := r)).symm)) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, e⟩ ↦ ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) m) _)
  let φ : one k ⟶ (outerProj k r).obj w := (outerProj k r).map ψ
  let c := unitBeside w ((innerProj k r).map ψ : one r ⟶ (innerProj k r).obj w)
  let G := barCylinder φ ⋙ (wideSubcategoryInclusion (activeOver _)).op ⋙ c.op
  let G' := (𝟭 (Fin 2)).prod (trailingIncl hr ψ).op ⋙ barCylinder ψ ⋙
    (wideSubcategoryInclusion (activeOver w)).op
  let x : ComposableArrows (Fin 2 × (BarIndex φ)ᵒᵖ) m.unop.len :=
    Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor σ.down
  have hψ : c.obj (Over.mk φ) = Over.mk ψ :=
    Functor.congr_obj (splitOver_joinOver w) (Over.mk ψ)
  have hkey : ∀ {A B B' : Over w} (_ : A = Over.mk ψ) (_ : B = B') {f : A ⟶ B}
      {f' : Over.mk ψ ⟶ B'}, IsActive f.left → IsActive f'.left → HEq f.op f'.op := by
    rintro A B B' rfl rfl f f' hf hf'
    exact heq_of_eq (congrArg Quiver.Hom.op
      (Over.OverMorphism.ext ((eq_endsMap hf).trans (eq_endsMap hf').symm)))
  have hobj : ∀ p, G.obj p = G'.obj p := by
    rintro ⟨i, X⟩
    match i with
    | 0 => rfl
    | 1 => exact congrArg op hψ
  have hactive : ∀ {A B : (Over ((outerProj k r).obj w))} (g : A ⟶ B), IsActive g.left →
      IsActive (c.map g).left := fun g hg ↦ isActive_joinIndex_map hg fun _ ↦ ⟨rfl, rfl⟩
  have hG : G = G' := by
    refine CategoryTheory.Functor.hext hobj ?_
    rintro ⟨i, X⟩ ⟨l, Y⟩ ⟨u', g⟩
    match i, l with
    | 0, 0 =>
      obtain rfl : u' = 𝟙 _ := Subsingleton.elim _ _
      refine heq_of_eq (congrArg Quiver.Hom.op (Over.OverMorphism.ext ?_))
      exact (congrArg (fun a ↦ (c.map a).left) (Category.comp_id g.unop.hom.1)).trans
        (Category.comp_id _).symm
    | 0, 1 => exact hkey hψ rfl (hactive _ ((barCylinder φ).map (u', g)).unop.2)
                ((barCylinder ψ).map (u', (trailingIncl hr ψ).op.map g)).unop.2
    | 1, 0 => exact absurd (leOfHom u' : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact hkey hψ hψ (hactive _ ((barCylinder φ).map (u', g)).unop.2)
                ((barCylinder ψ).map (u', (trailingIncl hr ψ).op.map g)).unop.2
  have key : ∀ (y y' : ComposableArrows (Over w)ᵒᵖ m.unop.len), y = y' →
      ∀ {d : (MultiSimplex (k + r))ᵒᵖ} (a : op y.right.unop.left ⟶ d)
        (a' : op y'.right.unop.left ⟶ d), HEq a a' →
      (F.map a).app m (T.app y) = (F.map a').app m (T.app y') := by
    rintro y _ rfl d a a' h
    rw [eq_of_heq h]
  refine key (x ⋙ G) (x ⋙ G') (congrArg (x ⋙ ·) hG) _ _ ?_
  refine op_hom_heq_of_isActive joinIndex_one.symm
    (congrArg (fun A : (Over w)ᵒᵖ ↦ A.unop.left) (hobj x.right))
    (isActive_joinIndex_map (fun _ ↦ ⟨rfl, rfl⟩) fun _ ↦ ⟨rfl, rfl⟩) ?_
  exact isActive_comp (isActive_iso_hom (eqToIso (congrArg op joinIndex_one.symm)).unop)
    fun _ ↦ ⟨rfl, rfl⟩

/-- Beside trailing indices of length zero, composites are seen on the first block. -/
theorem isCompositeAlgebra_trailingRestrict_iff (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (T : NerveSection (nerveMap (Over.forget w).op) F) (u : one r ⟶ (innerProj k r).obj w) :
    IsCompositeAlgebra (T.trailingRestrict u) ↔ IsCompositeAlgebra T := by
  have hu : ∀ v : one r ⟶ (innerProj k r).obj w, u = v := fun v ↦ funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext (by
      have := ((u i).toOrderHom x).isLt
      have := ((v i).toOrderHom x).isLt
      have := hr i
      simp only [innerProj, Functor.pi', Pi.eval] at *
      omega)))
  let t := F.map (eqToHom (congrArg op (joinIndex_one (m := k) (n := r)).symm))
  have ht : IsIso t := F.map_isIso _
  have main : ∀ (ψ : one (k + r) ⟶ w) (x : (F.obj (op (one (k + r)))) _⦋0⦌),
      SSet.ι₁ ≫ barMap T ψ = SSet.const x →
      (SSet.ι₁ ≫ barMap (T.trailingRestrict u) ((outerProj k r).map ψ : one k ⟶ _) =
          SSet.const (t.app _ x)) ∧
        (SSet.IsColimitCylinder (barMap (T.trailingRestrict u)
          ((outerProj k r).map ψ : one k ⟶ _)) (t.app _ x) ↔
          SSet.IsColimitCylinder (barMap T ψ) x) := by
    intro ψ x hx
    obtain rfl := hu ((innerProj k r).map ψ)
    have := hF (op (one (k + r)))
    have := hF (op ((joinIndex k r).obj (one k, one r)))
    have hx' : SSet.ι₁ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (trailingIncl hr ψ).op) ▷ Δ[1] ≫
        barMap T ψ = SSet.const x := by
      rw [SSet.ι₁_comp_assoc, hx, SSet.comp_const]
    rw [barMap_trailingRestrict hr T ψ]
    refine ⟨?_, ?_⟩
    · exact (congrArg (SSet.ι₁ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ t) hx').trans (SSet.const_comp x t)))
    · rw [← Category.assoc (_ ▷ _)]
      exact (@SSet.isColimitCylinder_comp_isIso_iff _ _ _ _ _ hx' t ht).trans
        (isColimitCylinder_trailingIncl_iff hr ψ hx)
  rw [isCompositeAlgebra_iff_cylinder, isCompositeAlgebra_iff_cylinder]
  refine ⟨fun h ψ x hx ↦ (main ψ x hx).2.1 (h _ _ (main ψ x hx).1), fun h φ z hz ↦ ?_⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ : one (k + r) ⟶ w, φ = ((outerProj k r).map ψ : one k ⟶ _) := by
    let e := eqToIso (joinIndex_one (m := k) (n := r)).symm
    refine ⟨e.hom ≫ ((joinOver w).obj (Over.mk φ, Over.mk u)).hom, ?_⟩
    have h₁ : ((outerProj k r).mapIso e ≪≫ joinIndexOuterIso.app (one k, one r)).hom =
        𝟙 (one k) :=
      funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
        Fin.ext (val_hom_apply _ i x)))
    refine Eq.symm ((((outerProj k r).map_comp _ _).trans
      (congrArg (_ ≫ ·) (outerProj_map_joinOver (Over.mk φ) (Over.mk u)))).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) h₁)).trans (Category.id_comp φ)
  obtain ⟨x, hx⟩ := exists_ι₁_barMap T ψ
  obtain rfl : z = t.app _ x := const_barIndex_injective (hz.symm.trans (main ψ x hx).1)
  exact (main ψ x hx).2.2 (h ψ x hx)

end NerveSection

end Canon
