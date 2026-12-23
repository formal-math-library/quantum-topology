import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Homotopy
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.SnakeShapes

/-!
# Homotopies between curves and their naturality

A valid curve gives a map of spaces of composite algebras, and deleting visits which go to the
base point gives a homotopy between two such maps. Both are natural: between a push and a
restriction they become the map and the homotopy of the restricted curves, exactly. So restricting
a homotopy of deletion to a vertex gives the homotopy of deletion there.

## Main definitions and results

* `Canon.Planar.curveMap`, `Canon.Planar.deletesHomotopy`, `Canon.Planar.straightHomotopy`
* `Canon.Planar.homotopyFamily_transport_system`
* `Canon.Planar.deletesHomotopy_natural`, `Canon.Planar.curveMap_natural`
* `Canon.Planar.curveMap_straightArrow`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

/-- Joining a whiskered natural transformation is whiskering the joined one. -/
theorem joinFunctor_eq_comp {D D' E E' : Type} [SmallCategory D] [SmallCategory D']
    [SmallCategory E] [SmallCategory E'] {Φ₀ Φ₁ : D ⥤ E} {Φ₀' Φ₁' : D' ⥤ E'} (H : D' ⥤ D)
    (G : E ⥤ E') (α : Φ₀ ⟶ Φ₁) (α' : Φ₀' ⟶ Φ₁') (e₀ : Φ₀' = H ⋙ Φ₀ ⋙ G)
    (e₁ : Φ₁' = H ⋙ Φ₁ ⋙ G)
    (hα : ∀ z, G.map (α.app (H.obj z)) = eqToHom (Functor.congr_obj e₀ z).symm ≫ α'.app z ≫
      eqToHom (Functor.congr_obj e₁ z)) :
    joinFunctor α' = H.prod (𝟭 (Fin 2)) ⋙ joinFunctor α ⋙ G := by
  subst e₀ e₁
  obtain rfl : α' = Functor.whiskerLeft H (Functor.whiskerRight α G) := by
    refine NatTrans.ext (funext fun z ↦ ?_)
    simpa using (hα z).symm
  refine CategoryTheory.Functor.ext (fun ⟨z, r⟩ ↦ by fin_cases r <;> rfl) ?_
  rintro ⟨z, r⟩ ⟨z', r'⟩ ⟨f, g⟩
  have hg := leOfHom g
  fin_cases r <;> fin_cases r'
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    simp only [Functor.comp_map, Functor.prod_map, Functor.id_map, joinFunctor_map]
    exact ((G.map_comp _ _).trans (congrArg (· ≫ _) (G.map_id _))).symm
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    simp only [Functor.comp_map, Functor.prod_map, Functor.id_map, joinFunctor_map]
    exact (G.map_comp _ _).symm
  · exact absurd (show (1 : ℕ) ≤ 0 from hg) (by omega)
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    simp only [Functor.comp_map, Functor.prod_map, Functor.id_map, joinFunctor_map]
    exact ((G.map_comp _ _).trans (congrArg (· ≫ _) (G.map_id _))).symm

/-- The straight line covers a cell exactly by the cell itself. -/
theorem exists_covers_straightIncl_iff {p p' : SegalGamma} (φ : p ⟶ p') {K K₀ : SimplexCategory}
    (a : K ⟶ ⦋0⦌) (r : K ⟶ K₀) (hr : ∀ u, r.toOrderHom u = 0) (z : Over K) (c : Fin p.card)
    (J : Fin ((Curve.straight φ).lineObj (z.hom ≫ a)).len) (w : Fin p'.card × Fin z.left.len) :
    (∃ i : Fin ((Over.map r).obj z).left.len,
        SegalGamma.Covers ((Curve.straightNat φ a r hr).app z).left i J ∧
          (if h : (i : ℕ) < z.left.len then
            (φ.toFun c).map fun d ↦ (d, (⟨i, h⟩ : Fin z.left.len)) else none) = some w) ↔
      (Curve.straight φ).afterValue (z.hom ≫ a) J c = some w := by
  rw [Curve.straight_afterValue]
  constructor
  · rintro ⟨i, ⟨h₁, h₂⟩, hi⟩
    have e₁ : (((Curve.straightNat φ a r hr).app z).left.toOrderHom i.castSucc : ℕ) =
      (i : ℕ) + 1 := rfl
    have e₂ : (((Curve.straightNat φ a r hr).app z).left.toOrderHom i.succ : ℕ) =
      (i : ℕ) + 1 + 1 := rfl
    have hlt : (i : ℕ) < z.left.len := i.isLt
    rw [dif_pos hlt] at hi
    rw [dif_pos ⟨by omega, by omega⟩, ← hi]
    exact congrArg (fun t ↦ (φ.toFun c).map fun d ↦ (d, t)) (Fin.ext (by simp only; omega))
  · intro h
    split_ifs at h with hJ
    refine ⟨⟨(J : ℕ) - 1, show _ < z.left.len by omega⟩, ⟨?_, ?_⟩, ?_⟩
    · show (J : ℕ) - 1 + 1 ≤ J
      omega
    · show (J : ℕ) < (J : ℕ) - 1 + 1 + 1
      omega
    · rw [dif_pos (show (J : ℕ) - 1 < z.left.len by omega)]
      exact h

variable {S : SymmetricMonoidalQuasicategory.{u}} {m : ℕ} {p p' : SegalGamma}
  {v₀ v v' v'' : MultiSimplex (m + 1)} {q : SimplexCategory}

/-- Values of a family along equal functors of chains. -/
theorem map_app_functor_congr {X : Type} [SmallCategory X]
    {Φ Φ' : X ⥤ (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ} (e : Φ' = Φ)
    (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p)) {d : SimplexCategoryᵒᵖ}
    (σ : ComposableArrows X d.unop.len)
    (w : (SSet.stdSimplex.obj (v (Fin.last m)) ⊗ SSet.stdSimplex.obj q : SSet.{0}).obj d)
    {Y : SegalGamma} (ω : (levelIndex p m).obj (op (Φ'.obj σ.right).unop.left) ⟶ Y) :
    (S.diagram.map ω).app d (s.app ((nerveMap Φ').app d σ, w)) =
      (S.diagram.map (eqToHom (congrArg (fun F : X ⥤
          (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ ↦
          (levelIndex p m).obj (op (F.obj σ.right).unop.left)) e.symm) ≫ ω)).app d
        (s.app ((nerveMap Φ).app d σ, w)) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

section System

variable {p₀ p₁ : SegalGamma} {φ : p₀ ⟶ p} {ψ : p' ⟶ p₁}
  {Φ₀ Φ₁ : (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ ⥤
    (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ}
  {θ₀ : Φ₀ ⋙ (Over.forget _).op ⋙ levelIndex p m ⟶ (Over.forget _).op ⋙ levelIndex p' m}
  {θ₁ : Φ₁ ⋙ (Over.forget _).op ⋙ levelIndex p m ⟶ (Over.forget _).op ⋙ levelIndex p' m}
  {rl : v' (Fin.last m) ⟶ v (Fin.last m)} {α : Φ₀ ⟶ Φ₁}
  {hh : Functor.whiskerRight α ((Over.forget _).op ⋙ levelIndex p m) ≫ θ₁ = θ₀}
  {Φ₀' Φ₁' : (Over ((MultiSimplex.firstIndices m).obj v''))ᵒᵖ ⥤
    (Over ((MultiSimplex.firstIndices m).obj v₀))ᵒᵖ}
  {θ₀' : Φ₀' ⋙ (Over.forget _).op ⋙ levelIndex p₀ m ⟶ (Over.forget _).op ⋙ levelIndex p₁ m}
  {θ₁' : Φ₁' ⋙ (Over.forget _).op ⋙ levelIndex p₀ m ⟶ (Over.forget _).op ⋙ levelIndex p₁ m}
  {α' : Φ₀' ⟶ Φ₁'}
  {hh' : Functor.whiskerRight α' ((Over.forget _).op ⋙ levelIndex p₀ m) ≫ θ₁' = θ₀'}

/-- The homotopy of two systems of lines on a restricted and pushed family, restricted and
pushed, is that of the restricted systems on the family. -/
theorem homotopyFamily_transport_system (h : v'' ⟶ v') (g₀ : v ⟶ v₀)
    (e₀ : Φ₀' = (Over.map ((MultiSimplex.firstIndices m).map h)).op ⋙ Φ₀ ⋙
      (Over.map ((MultiSimplex.firstIndices m).map g₀)).op)
    (e₁ : Φ₁' = (Over.map ((MultiSimplex.firstIndices m).map h)).op ⋙ Φ₁ ⋙
      (Over.map ((MultiSimplex.firstIndices m).map g₀)).op)
    (hα : ∀ z, (Over.map ((MultiSimplex.firstIndices m).map g₀)).op.map
        (α.app ((Over.map ((MultiSimplex.firstIndices m).map h)).op.obj z)) =
      eqToHom (Functor.congr_obj e₀ z).symm ≫ α'.app z ≫ eqToHom (Functor.congr_obj e₁ z))
    (hθ₀ : ∀ z, eqToHom (congrArg (fun F : _ ⥤ (Over ((MultiSimplex.firstIndices m).obj v₀))ᵒᵖ ↦
        (levelIndex p₀ m).obj (op (F.obj z).unop.left)) e₀.symm) ≫ θ₀'.app z =
      levelPush φ _ ≫ θ₀.app ((Over.map ((MultiSimplex.firstIndices m).map h)).op.obj z) ≫
        levelPush ψ _)
    (hθ₁ : ∀ z, eqToHom (congrArg (fun F : _ ⥤ (Over ((MultiSimplex.firstIndices m).obj v₀))ᵒᵖ ↦
        (levelIndex p₀ m).obj (op (F.obj z).unop.left)) e₁.symm) ≫ θ₁'.app z =
      levelPush φ _ ≫ θ₁.app ((Over.map ((MultiSimplex.firstIndices m).map h)).op.obj z) ≫
        levelPush ψ _)
    (c : q ⟶ ⦋1⦌) (s : NerveSection (moritaProjection v₀ q) ((S.gridDiagram m).obj p₀)) :
    (homotopyFamily θ₀ θ₁ rl α hh c (s.transport ((S.gridDiagram m).map φ) g₀ (𝟙 q))).transport
        ((S.gridDiagram m).map ψ) h (𝟙 q) =
      homotopyFamily θ₀' θ₁' (h (Fin.last m) ≫ rl ≫ g₀ (Fin.last m)) α' hh' c s := by
  let hk := (MultiSimplex.firstIndices m).map h
  let gk := (MultiSimplex.firstIndices m).map g₀
  refine NerveSection.ext (funext fun d ↦ funext fun ⟨σ, w, w₀⟩ ↦ ?_)
  symm
  let τ : ComposableArrows ((Over ((MultiSimplex.firstIndices m).obj v''))ᵒᵖ × Fin 2) d.unop.len :=
    (σ : ComposableArrows _ d.unop.len).prod'
      (SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.map c).app d w₀)).monotone.functor
  have e := joinFunctor_eq_comp (Over.map hk).op (Over.map gk).op α α' e₀ e₁ hα
  have hω : eqToHom (congrArg (fun F : _ ⥤ (Over ((MultiSimplex.firstIndices m).obj v₀))ᵒᵖ ↦
        (levelIndex p₀ m).obj (op (F.obj τ.right).unop.left)) e.symm) ≫
        (joinFold α' θ₀' θ₁' hh').app τ.right =
      levelPush φ _ ≫ (joinFold α θ₀ θ₁ hh).app (((Over.map hk).op.prod (𝟭 _)).obj τ.right) ≫
        levelPush ψ _ := by
    generalize τ.right = z
    obtain ⟨z, r⟩ := z
    match r with
    | 0 => exact hθ₀ z
    | 1 => exact hθ₁ z
  let w' : (SSet.stdSimplex.obj (v₀ (Fin.last m)) ⊗ SSet.stdSimplex.obj q : SSet.{0}).obj d :=
    ((SSet.stdSimplex.map (h (Fin.last m) ≫ rl ≫ g₀ (Fin.last m))).app d w, w₀)
  refine (map_app_functor_congr e s τ w' ((joinFold α' θ₀' θ₁' hh').app τ.right)).trans ?_
  refine (congrArg (fun f ↦ (S.diagram.map f).app d _) hω).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) d) _).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) d) _).trans ?_
  refine congrArg ((S.diagram.map _).app d) (congrArg ((S.diagram.map _).app d)
    (congrArg ((S.diagram.map _).app d) ?_))
  refine eq_of_heq (NerveSection.app_heq s (Prod.ext rfl (Prod.ext ?_ ?_)))
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_comp
      (h (Fin.last m)) (rl ≫ g₀ (Fin.last m))) d) w).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_comp
        rl (g₀ (Fin.last m))) d) _)
  · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.stdSimplex.map_id q) d) _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
        (SSet.stdSimplex.map_id q) d) w₀)).symm

end System

section Curves

variable {A : SimplexCategory} {C D : Curve p p' A} (hC : C.IsValid) (hD : D.IsValid)
  (r : v' ⟶ v) (y : Fin m) (a : v' y.castSucc ⟶ A)
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
  (hv : ∀ i : Fin m, (v' i.castSucc).len ≤ 1)

include hC hgood hv in
/-- At binary indices a valid curve carries cells to cells. -/
theorem carriesCells_rideFold :
    CarriesCells (rideFold C ((MultiSimplex.firstIndices m).map r) y a hC) (r (Fin.last m)) S :=
  fun x ↦ (curveVertex C hC r y a hgood hv x).2

/-- The map of spaces of composite algebras of a valid curve. -/
def curveMap : (S.moritaGamma m).obj (p, op v) ⟶ (S.moritaGamma m).obj (p', op v') :=
  systemMap (carriesCells_rideFold hC r y a hgood hv)

/-- On cells it gives the cell of the curve. -/
theorem curveMap_app_zero (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌) :
    (curveMap hC r y a hgood hv).app (op ⦋0⦌) x = curveVertex C hC r y a hgood hv x :=
  rfl

variable (P : Curve.Deletes D C)

/-- The transformation of the systems of lines of a curve and one with visits deleted. -/
def deletesNat : rideOver C ((MultiSimplex.firstIndices m).map r) y a ⟶
    rideOver D ((MultiSimplex.firstIndices m).map r) y a :=
  NatTrans.op (piOverMap (rideNat C ((MultiSimplex.firstIndices m).map r) y a (P.lineNat a)))

include hC hD in
/-- It carries the fold of the smaller curve to that of the curve. -/
theorem whiskerRight_deletesNat :
    Functor.whiskerRight (deletesNat r y a P) ((Over.forget _).op ⋙ levelIndex p m) ≫
        rideFold D ((MultiSimplex.firstIndices m).map r) y a hD =
      rideFold C ((MultiSimplex.firstIndices m).map r) y a hC := by
  let rk := (MultiSimplex.firstIndices m).map r
  let ν : (D.lineFunctor a : Over ((MultiSimplex.firstIndices m).obj v' y) ⥤
      Over ((MultiSimplex.firstIndices m).obj v y)) ⟶ C.lineFunctor a := P.lineNat a
  exact NatTrans.ext (funext fun g ↦ rideNat_fold ν (fun z j c ↦ D.afterValue (z.hom ≫ a) j c)
    (rideFoldMap D rk y a) (fun z c j d t ↦ rideFoldMap_eq_some_iff D rk y a z c j (d, t))
    (fun z c j w ↦ P.exists_covers_incl_iff hC (z.hom ≫ a) c j w) g.unop)

include hC in
/-- It carries every kept cell onto a single cell. -/
theorem keepsCells_deletesNat :
    KeepsCells (rideFold D ((MultiSimplex.firstIndices m).map r) y a hD) (deletesNat r y a P) := by
  let rk := (MultiSimplex.firstIndices m).map r
  let ν : (D.lineFunctor a : Over ((MultiSimplex.firstIndices m).obj v' y) ⥤
      Over ((MultiSimplex.firstIndices m).obj v y)) ⟶ C.lineFunctor a := P.lineNat a
  exact fun g c j hj i ↦ rideNat_single ν (fun z j c ↦ D.afterValue (z.hom ≫ a) j c)
    (rideFoldMap D rk y a) (fun z c j d t ↦ rideFoldMap_eq_some_iff D rk y a z c j (d, t))
    (fun z _ i _ hi ↦ P.incl_succ hC (z.hom ≫ a) i hi) g.unop c j hj i

/-- **Deleting visits which go to the base point gives a homotopy of the maps of the curves.** -/
def deletesHomotopy :
    SSet.Homotopy (curveMap hC r y a hgood hv) (curveMap hD r y a hgood hv) :=
  systemHomotopy (carriesCells_rideFold hC r y a hgood hv)
    (carriesCells_rideFold hD r y a hgood hv) (deletesNat r y a P)
    (whiskerRight_deletesNat hC hD r y a P) (keepsCells_deletesNat hC hD r y a P)

end Curves

namespace Curve.Deletes

variable {p₀ p₁ : SegalGamma} {A B l : SimplexCategory} {φ : p₀ ⟶ p} {ψ : p' ⟶ p₁}
  {C D : Curve p p' A} {C' D' : Curve p₀ p₁ B} {g : B ⟶ A} {P : Deletes D C}
  {P' : Deletes D' C'} {RC : Restricts C' C g φ ψ} {RD : Restricts D' D g φ ψ}

/-- The kept visits of a restricted deletion are at the same positions. -/
theorem pos_restricts (hkeep : ∀ t, RC.under (P'.keep t) = P.keep (RD.under t)) (ξ : l ⟶ B)
    (j : ℕ) : P'.pos ξ j = P.pos (ξ ≫ g) j := by
  unfold pos
  by_cases h : 1 ≤ j ∧ j ≤ D'.card ξ
  · have h' : 1 ≤ j ∧ j ≤ D.card (ξ ≫ g) := by rw [← RD.card_eq]; exact h
    rw [dif_pos h, dif_pos h', ← RC.enum_symm_eq]
    refine congrArg (fun z : C.Point (ξ ≫ g) ↦ ((C.enum (ξ ≫ g)).symm z : ℕ) + 1) ?_
    rw [show (⟨j - 1, by omega⟩ : Fin (D.card (ξ ≫ g))) =
      Fin.cast (RD.card_eq ξ) ⟨j - 1, by omega⟩ from rfl, RD.enum_eq]
    exact Point.ext (hkeep _) rfl
  · have h' : ¬(1 ≤ j ∧ j ≤ D.card (ξ ≫ g)) := by rw [← RD.card_eq]; exact h
    rw [dif_neg h, dif_neg h', RC.card_eq]

end Curve.Deletes

section Naturality

variable {p₀ p₁ : SegalGamma} {A B : SimplexCategory} {φ : p₀ ⟶ p} {ψ : p' ⟶ p₁}
  {C D : Curve p p' A} {C' D' : Curve p₀ p₁ B} {g : B ⟶ A} {P : Curve.Deletes D C}
  {P' : Curve.Deletes D' C'}

theorem unop_left_val_conj {k : MultiSimplex m} {z z' w w' : (Over k)ᵒᵖ} (e : z = z')
    (f : z' ⟶ w) (e' : w = w') (i : Fin m) (u : Fin ((w'.unop.left i).len + 1))
    (u' : Fin ((w.unop.left i).len + 1)) (hu : (u' : ℕ) = u) :
    (((eqToHom e ≫ f ≫ eqToHom e').unop.left i).toOrderHom u : ℕ) =
      (f.unop.left i).toOrderHom u' := by
  subst e e'
  obtain rfl : u' = u := Fin.ext hu
  simp

/-- In every direction, a restricted deletion includes lines as the deletion does. -/
theorem rideNat_restricts_val (RC : Curve.Restricts C' C g φ ψ) (RD : Curve.Restricts D' D g φ ψ)
    (hkeep : ∀ t, RC.under (P'.keep t) = P.keep (RD.under t)) {k'' k' k k₀ : MultiSimplex m}
    (h : k'' ⟶ k') (r : k' ⟶ k) (r' : k'' ⟶ k₀) (y : Fin m) (a : k' y ⟶ A) (a' : k'' y ⟶ B)
    (sq : a' ≫ g = h y ≫ a) (i : Fin m) (z : Over (k'' i))
    (u : Fin (((otherFamily r y (D.lineFunctor a) i).obj ((Over.map (h i)).obj z)).left.len + 1))
    (u' : Fin (((otherFamily r' y (D'.lineFunctor a') i).obj z).left.len + 1))
    (hu : (u' : ℕ) = u) :
    (((rideNat C r y a (P.lineNat a) i).app ((Over.map (h i)).obj z)).left.toOrderHom u : ℕ) =
      ((rideNat C' r' y a' (P'.lineNat a') i).app z).left.toOrderHom u' := by
  rcases eq_or_ne i y with rfl | hi
  · have hlen : (((Over.map (h i)).obj z).hom ≫ a) = (z.hom ≫ a') ≫ g := by
      rw [Category.assoc, sq, ← Category.assoc]
      rfl
    rw [rideNat_val_self C r i a (P.lineNat a) _ u
        ⟨u, lt_of_lt_of_eq u.isLt (congrArg (· + 1) (len_other_self r i _))⟩ rfl,
      rideNat_val_self C' r' i a' (P'.lineNat a') z u'
        ⟨u', lt_of_lt_of_eq u'.isLt (congrArg (· + 1) (len_other_self r' i _))⟩ rfl]
    show P.pos (((Over.map (h i)).obj z).hom ≫ a) u = P'.pos (z.hom ≫ a') u'
    rw [Curve.Deletes.pos_restricts (P := P) hkeep, hlen, hu]
  · rw [rideNat_val_of_ne C r y a _ hi, rideNat_val_of_ne C' r' y a' _ hi, hu]

/-- A restricted deletion gives the restricted transformation. -/
theorem deletesNat_restricts (RC : Curve.Restricts C' C g φ ψ) (RD : Curve.Restricts D' D g φ ψ)
    (hkeep : ∀ t, RC.under (P'.keep t) = P.keep (RD.under t)) (r : v' ⟶ v) (y : Fin m)
    (a : v' y.castSucc ⟶ A) (h : v'' ⟶ v') (a' : v'' y.castSucc ⟶ B) (g₀ : v ⟶ v₀)
    (sq : a' ≫ g = h y.castSucc ≫ a)
    (z : (Over ((MultiSimplex.firstIndices m).obj v''))ᵒᵖ)
    (eC : rideOver C' ((MultiSimplex.firstIndices m).map (h ≫ r ≫ g₀)) y a' =
      (Over.map ((MultiSimplex.firstIndices m).map h)).op ⋙
        rideOver C ((MultiSimplex.firstIndices m).map r) y a ⋙
          (Over.map ((MultiSimplex.firstIndices m).map g₀)).op)
    (eD : rideOver D' ((MultiSimplex.firstIndices m).map (h ≫ r ≫ g₀)) y a' =
      (Over.map ((MultiSimplex.firstIndices m).map h)).op ⋙
        rideOver D ((MultiSimplex.firstIndices m).map r) y a ⋙
          (Over.map ((MultiSimplex.firstIndices m).map g₀)).op) :
    (Over.map ((MultiSimplex.firstIndices m).map g₀)).op.map ((deletesNat r y a P).app
        ((Over.map ((MultiSimplex.firstIndices m).map h)).op.obj z)) =
      eqToHom (Functor.congr_obj eC z).symm ≫ (deletesNat (h ≫ r ≫ g₀) y a' P').app z ≫
        eqToHom (Functor.congr_obj eD z) := by
  refine Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun u ↦ Fin.ext ?_))))
  have hlen := congrArg (fun F : _ ⥤ (Over ((MultiSimplex.firstIndices m).obj v₀))ᵒᵖ ↦
    ((F.obj z).unop.left i).len) eD
  refine (rideNat_restricts_val RC RD hkeep ((MultiSimplex.firstIndices m).map h)
    ((MultiSimplex.firstIndices m).map r) ((MultiSimplex.firstIndices m).map (h ≫ r ≫ g₀)) y a a'
    sq i (Over.mk (z.unop.hom i)) u ⟨u, lt_of_lt_of_eq u.isLt (congrArg (· + 1) hlen).symm⟩
    rfl).trans ?_
  exact (unop_left_val_conj (Functor.congr_obj eC z).symm ((deletesNat (h ≫ r ≫ g₀) y a' P').app z)
    (Functor.congr_obj eD z) i u ⟨u, lt_of_lt_of_eq u.isLt (congrArg (· + 1) hlen).symm⟩ rfl).symm

variable (hC : C.IsValid) (hD : D.IsValid) (hC' : C'.IsValid) (hD' : D'.IsValid)
  (RC : Curve.Restricts C' C g φ ψ) (RD : Curve.Restricts D' D g φ ψ)
  (hkeep : ∀ t, RC.under (P'.keep t) = P.keep (RD.under t))
  (r : v' ⟶ v) (y : Fin m) (a : v' y.castSucc ⟶ A) (h : v'' ⟶ v') (a' : v'' y.castSucc ⟶ B)
  (g₀ : v ⟶ v₀) (sq : a' ≫ g = h y.castSucc ≫ a) (hg₀ : (g₀ y.castSucc).toOrderHom 0 = 0)
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
  (hv : ∀ i : Fin m, (v' i.castSucc).len ≤ 1) (hv'' : ∀ i : Fin m, (v'' i.castSucc).len ≤ 1)

include hkeep sq hg₀ in
/-- **Restrictions and pushes carry the homotopy of a deletion to that of the restricted
deletion.** -/
theorem deletesHomotopy_natural :
    (S.moritaGamma m).map (Prod.mkHom φ g₀.op : (p₀, op v₀) ⟶ (p, op v)) ▷
        SSet.stdSimplex.obj ⦋1⦌ ≫ (deletesHomotopy hC hD r y a hgood hv P).h ≫
          (S.moritaGamma m).map (Prod.mkHom ψ h.op : (p', op v') ⟶ (p₁, op v'')) =
      (deletesHomotopy hC' hD' (h ≫ r ≫ g₀) y a' hgood hv'' P').h := by
  have eC := rideOver_restricts (h := (MultiSimplex.firstIndices m).map h)
    (r := (MultiSimplex.firstIndices m).map r) (g₀ := (MultiSimplex.firstIndices m).map g₀)
    (a := a) (a' := a') RC sq hg₀
  have eD := rideOver_restricts (h := (MultiSimplex.firstIndices m).map h)
    (r := (MultiSimplex.firstIndices m).map r) (g₀ := (MultiSimplex.firstIndices m).map g₀)
    (a := a) (a' := a') RD sq hg₀
  ext d ⟨x, t⟩
  refine Subtype.ext (homotopyFamily_transport_system h g₀ eC eD
    (fun z ↦ deletesNat_restricts RC RD hkeep r y a h a' g₀ sq z eC eD)
    (fun z ↦ ?_) (fun z ↦ ?_) _ x.1)
  · exact rideFold_restricts (h := (MultiSimplex.firstIndices m).map h)
      (r := (MultiSimplex.firstIndices m).map r) (g₀ := (MultiSimplex.firstIndices m).map g₀)
      (a := a) (a' := a') RC sq z.unop
      (congrArg (fun F ↦ (F.obj z).unop.left) eC.symm)
  · exact rideFold_restricts (h := (MultiSimplex.firstIndices m).map h)
      (r := (MultiSimplex.firstIndices m).map r) (g₀ := (MultiSimplex.firstIndices m).map g₀)
      (a := a) (a' := a') RD sq z.unop
      (congrArg (fun F ↦ (F.obj z).unop.left) eD.symm)

include RC sq hg₀ in
/-- Restrictions and pushes carry the map of a curve to that of the restricted curve. -/
theorem curveMap_natural :
    (S.moritaGamma m).map (Prod.mkHom φ g₀.op : (p₀, op v₀) ⟶ (p, op v)) ≫
        curveMap hC r y a hgood hv ≫
          (S.moritaGamma m).map (Prod.mkHom ψ h.op : (p', op v') ⟶ (p₁, op v'')) =
      curveMap hC' (h ≫ r ≫ g₀) y a' hgood hv'' := by
  have eC := rideOver_restricts (h := (MultiSimplex.firstIndices m).map h)
    (r := (MultiSimplex.firstIndices m).map r) (g₀ := (MultiSimplex.firstIndices m).map g₀)
    (a := a) (a' := a') RC sq hg₀
  let θ := rideFold C ((MultiSimplex.firstIndices m).map r) y a hC
  let θ' := rideFold C' ((MultiSimplex.firstIndices m).map (h ≫ r ≫ g₀)) y a' hC'
  have hh : Functor.whiskerRight (𝟙 _) ((Over.forget _).op ⋙ levelIndex p m) ≫ θ = θ := by
    rw [Functor.whiskerRight_id']
    exact Category.id_comp θ
  have hh' : Functor.whiskerRight (𝟙 _) ((Over.forget _).op ⋙ levelIndex p₀ m) ≫ θ' = θ' := by
    rw [Functor.whiskerRight_id']
    exact Category.id_comp θ'
  have hθ := fun z ↦ rideFold_restricts (h := (MultiSimplex.firstIndices m).map h)
    (r := (MultiSimplex.firstIndices m).map r) (g₀ := (MultiSimplex.firstIndices m).map g₀)
    (a := a) (a' := a') RC sq (Opposite.unop z) (congrArg (fun F ↦ (F.obj z).unop.left) eC.symm)
  ext d x
  refine Subtype.ext ?_
  refine Eq.trans ?_ (homotopyFamily_const θ' θ' (h (Fin.last m) ≫ r (Fin.last m) ≫ g₀ (Fin.last m))
    (𝟙 _) hh' x.1).1
  refine Eq.trans ?_ (homotopyFamily_transport_system (α := 𝟙 _) (hh := hh) (hh' := hh') h g₀
    eC eC (fun z ↦ ?_) hθ hθ (SimplexCategory.const d.unop ⦋1⦌ 0) x.1)
  · exact congrArg (fun t ↦ t.transport ((S.gridDiagram m).map ψ) h (𝟙 d.unop))
      (homotopyFamily_const θ θ (r (Fin.last m)) (𝟙 _) hh _).1.symm
  · simp

end Naturality

section Straight

variable (φ : p ⟶ p') (r : v' ⟶ v) (y : Fin m)
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
  (hv : ∀ i : Fin m, (v' i.castSucc).len ≤ 1)

/-- The system of lines of the maps of indices gives the push and restriction of a family. -/
theorem systemFamily_pushFoldNat
    {F : ∀ i, Over ((MultiSimplex.firstIndices m).obj v' i) ⥤
      Over ((MultiSimplex.firstIndices m).obj v i)}
    (hF : F = fun i ↦ Over.map ((MultiSimplex.firstIndices m).map r i))
    (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p)) :
    systemFamily (pushFoldNat ((MultiSimplex.firstIndices m).map r) φ hF) (r (Fin.last m)) s =
      s.transport ((S.gridDiagram m).map φ) r (𝟙 q) := by
  subst hF
  refine NerveSection.ext (funext fun d ↦ funext fun ⟨σ, w, w₀⟩ ↦ ?_)
  refine congrArg₂ (fun f z ↦ (S.diagram.map f).app d z) (Category.id_comp _) ?_
  refine eq_of_heq (NerveSection.app_heq s (Prod.ext rfl (Prod.ext rfl ?_)))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id q) d) w₀).symm

variable (a : v' y.castSucc ⟶ ⦋0⦌) (hr : ∀ u, (r y.castSucc).toOrderHom u = 0)

/-- **The map of the straight curve is homotopic to the push and restriction.** -/
def straightHomotopy :
    SSet.Homotopy (curveMap (Curve.isValid_straight φ) r y a hgood hv)
      ((S.moritaGamma m).map (Prod.mkHom φ r.op : (p, op v) ⟶ (p', op v'))) :=
  let rk := (MultiSimplex.firstIndices m).map r
  let hF : otherFamily rk y (Over.map (rk y)) = fun i ↦ Over.map (rk i) :=
    Function.update_eq_self y _
  let ν : Over.map (rk y) ⟶ ((Curve.straight φ).lineFunctor a :
      Over ((MultiSimplex.firstIndices m).obj v' y) ⥤
        Over ((MultiSimplex.firstIndices m).obj v y)) :=
    Curve.straightNat φ a (rk y) hr
  let val := fun (z : Over ((MultiSimplex.firstIndices m).obj v' y)) (j : ℕ) (c : Fin p.card) ↦
    if h : j < z.left.len then (φ.toFun c).map fun d ↦ (d, (⟨j, h⟩ : Fin z.left.len)) else none
  let H := systemHomotopy (θ₁ := pushFoldNat rk φ hF)
    (carriesCells_rideFold (Curve.isValid_straight φ) r y a hgood hv)
    (fun x ↦ by
      rw [systemFamily_pushFoldNat]
      exact x.2.transport φ r (𝟙 ⦋0⦌))
    (NatTrans.op (piOverMap (rideNat (Curve.straight φ) rk y a ν)))
    (NatTrans.ext (funext fun g ↦ rideNat_fold ν val (pushFold rk φ hF)
      (pushFold_eq_some_iff rk φ hF y) (exists_covers_straightIncl_iff φ a (rk y) hr) g.unop))
    (fun g c j hj i ↦ rideNat_single ν val (pushFold rk φ hF) (pushFold_eq_some_iff rk φ hF y)
      (fun _ _ _ _ _ ↦ rfl) g.unop c j hj i)
  { h := H.h
    h₀ := H.h₀
    h₁ := H.h₁.trans (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext (systemFamily_pushFoldNat φ r hF x.1))
    rel := H.rel }

/-- The map of the straight curve over an arrow is that of the straight curve along the
degeneracy. -/
theorem curveMap_straightArrow (a : v' y.castSucc ⟶ ⦋1⦌) :
    curveMap (Curve.isValid_straightArrow φ) r y a hgood hv =
      curveMap (Curve.isValid_straight φ) r y (a ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) hgood hv := by
  have h := curveMap_natural (Curve.isValid_straight φ) (Curve.isValid_straightArrow φ)
    (Curve.Restricts.straightArrow φ) r y (a ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 v') a (𝟙 v)
    (Category.id_comp _).symm rfl hgood hv hv
  have e : ∀ {w : MultiSimplex (m + 1)} {p₂ : SegalGamma}, (S.moritaGamma m).map
      (Prod.mkHom (𝟙 p₂) (𝟙 w : w ⟶ w).op : (p₂, op w) ⟶ (p₂, op w)) = 𝟙 _ :=
    fun {_} {_} ↦ CategoryTheory.Functor.map_id _ _
  rw [e, e] at h
  simpa using h.symm

end Straight

end Canon.Planar
