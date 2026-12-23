/-
The cell of a closed surface cut along one circle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedInvertible
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceRestriction
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SelectedAdjoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SphereVector

/-!
# A closed surface cut along one circle

A surface of length two whose long face is a closed surface has a circle at its middle vertex,
and the cell of the closed surface is, along one isomorphism of the sides, the cell of the first
half followed by the cell of the second.  A reading of such a pasting in bimodule functors is the
vector of a sphere cut into two discs, so it is not zero when neither half is and the sides are
adjoint at a label with one line of maps.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.exists_surfaceHomAt_triangle`: the triangle between
  given objects.
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_closedHom_triangle`: **a closed surface cut
  along a circle.**
* `FusionFieldTheory.Handles.HomReading.exists_map_pasting`: **its reading.**
* `FusionFieldTheory.Handles.comp_whiskerLeft_iso_ne_zero`,
  `FusionFieldTheory.Handles.comp_whiskerLeft_ne_zero_of_isIso`: **its vector is not zero.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

section Triangle

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y) {N : ℕ}
  {hW : IsMarked (pinnedMark (stepSpace Y))} {a b e o : MarkedBicat hW} {fi : a ⟶ o} {fj : b ⟶ o}
  {fl : e ⟶ o} (D : RectangleData F ⦋N⦌) (i j l : Fin (N + 1)) (hij : i ≤ j) (hjl : j ≤ l)

/-- **The triangle of three vertices between given objects and circles.** -/
theorem exists_surfaceHomAt_triangle (ha : V.circleObj D i = a) (hb : V.circleObj D j = b)
    (he : V.circleObj D l = e) (ho : V.lastObj D = o)
    (hi : fi.edge = (V.circleArr (hW := hW) D i i le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D j j le_rfl).edge)
    (hl : fl.edge = (V.circleArr (hW := hW) D l l le_rfl).edge)
    (hmove : IsIso (V.moveSide (hW := hW) D j l i j hjl hij le_rfl)) :
    ∃ τ : V.sideHomAt D i l (hij.trans hjl) ha he ≫ fl ≅
        V.sideHomAt D i j hij ha hb ≫ V.sideHomAt D j l hjl hb he ≫ fl,
      V.surfaceHomAt D i l (hij.trans hjl) ha he ho hi hl ≫ τ.hom =
        V.surfaceHomAt D i j hij ha hb ho hi hj ≫
          V.sideHomAt D i j hij ha hb ◁ V.surfaceHomAt D j l hjl hb he ho hj hl := by
  subst ha hb he ho
  obtain rfl := MarkedArr.ext' hi
  obtain rfl := MarkedArr.ext' hj
  obtain rfl := MarkedArr.ext' hl
  have hid : ∀ (p q : Fin (N + 1)) (h : p ≤ q),
      V.surfaceHomAt D p q h rfl rfl rfl (fi := V.circleHom D hW p) (fj := V.circleHom D hW q)
        rfl rfl = V.surfaceHom D hW p q h :=
    fun p q h ↦ (Category.id_comp _).trans (Category.comp_id _)
  have := hmove
  refine ⟨V.triangleMove D i j l hij hjl, ?_⟩
  exact ((congrArg (· ≫ _) (hid i l (hij.trans hjl))).trans
    (V.surfaceHom_triangleMove D i j l hij hjl)).trans
      (congrArg₂ (fun f g ↦ f ≫ V.sideHom D hW j i j hij le_rfl ◁ g) (hid i j hij) (hid j l hjl)).symm

/-- **The cell of two vertices of a restricted family, between given objects.** -/
theorem exists_surfaceHomAt_comap {M : ℕ} (φ : ⦋M⦌ ⟶ ⦋N⦌) (p q : Fin (M + 1)) (hpq : p ≤ q)
    (ha' : V.circleObj (D.comap φ) p = a) (hb' : V.circleObj (D.comap φ) q = b)
    (ho' : V.lastObj (D.comap φ) = o)
    (hi' : fi.edge = (V.circleArr (hW := hW) (D.comap φ) p p le_rfl).edge)
    (hj' : fj.edge = (V.circleArr (hW := hW) (D.comap φ) q q le_rfl).edge)
    (ha : V.circleObj D (φ.toOrderHom p) = a) (hb : V.circleObj D (φ.toOrderHom q) = b)
    (ho : V.lastObj D = o)
    (hi : fi.edge = (V.circleArr (hW := hW) D (φ.toOrderHom p) (φ.toOrderHom p) le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D (φ.toOrderHom q) (φ.toOrderHom q) le_rfl).edge) :
    ∃ h : V.sideHomAt (D.comap φ) p q hpq ha' hb' =
        V.sideHomAt D (φ.toOrderHom p) (φ.toOrderHom q) (φ.toOrderHom.monotone hpq) ha hb,
      V.surfaceHomAt (D.comap φ) p q hpq ha' hb' ho' hi' hj' ≫ eqToHom (congrArg (· ≫ fj) h) =
        V.surfaceHomAt D (φ.toOrderHom p) (φ.toOrderHom q) (φ.toOrderHom.monotone hpq)
          ha hb ho hi hj := by
  have hside : V.sideHomAt (D.comap φ) p q hpq ha' hb' =
      V.sideHomAt D (φ.toOrderHom p) (φ.toOrderHom q) (φ.toOrderHom.monotone hpq) ha hb :=
    MarkedArr.ext' (V.edge_sideArr_comap (hW := hW) D φ q p q hpq le_rfl)
  refine ⟨hside, ?_⟩
  subst ha hb ho
  obtain rfl := MarkedArr.ext' hi
  obtain rfl := MarkedArr.ext' hj
  have key := V.surfaceCell_comap (hW := hW) D φ p q hpq
  have he : ∀ {x y : MarkedBicat hW} {f g : x ⟶ y} (h : f = g),
      (eqToHom h : f ⟶ g) = (eqToHom (congrArg MarkedArr.point h) : f.point ⟶ g.point) := by
    rintro x y f g rfl
    rfl
  rw [he]
  change (eqToHom _ ≫ V.surfaceCell (hW := hW) (D.comap φ) p q hpq ≫ eqToHom _) ≫ eqToHom _ =
    eqToHom _ ≫ V.surfaceCell (hW := hW) D _ _ _ ≫ eqToHom _
  have gen : ∀ {C : Type} [Category C] {x a₀ a₁ b₀ b₁ y z : C} {f : a₀ ⟶ b₀} {g : a₁ ⟶ b₁}
      (ex : x = a₀) (ey : b₀ = y) (ez : y = z) (l : a₀ = a₁) (r : b₀ = b₁) (ex' : x = a₁)
      (ey' : b₁ = z), f ≫ eqToHom r = eqToHom l ≫ g →
      (eqToHom ex ≫ f ≫ eqToHom ey) ≫ eqToHom ez = eqToHom ex' ≫ g ≫ eqToHom ey' := by
    intro C _ x a₀ a₁ b₀ b₁ y z f g ex ey ez l r ex' ey' h
    subst ex ey ez l r
    simpa using h
  exact gen _ _ _ _ _ _ _ key

end Triangle

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} {W : SSet.{0}}
  {j : W ⟶ (surfaces Z m z).obj (op ⦋1⦌)} {p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}
  (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)

/-- **A closed surface cut along a circle**: a surface of length two over its long face gives an
object, a circle and two cells that paste to the cell of the closed surface. -/
theorem exists_closedHom_triangle (c : W _⦋0⦌) (φ : ((surfaces Z m z).obj (op ⦋2⦌)) _⦋0⦌)
    (hφ : ((surfaces Z m z).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) φ =
      j.app (op ⦋0⦌) c)
    (hmove : IsIso (V.moveSide (hW := hW) (surfaceData φ) 1 2 0 1 (by decide) (by decide) le_rfl)) :
    let D := surfaceData φ
    ∃ (ha : V.circleObj (hW := hW) D 0 = V.pointObj p) (he : V.circleObj (hW := hW) D 2 = V.pointObj p)
      (ho : V.lastObj (hW := hW) D = V.pointEnd p)
      (hi : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW) D 0 0 le_rfl).edge)
      (hl : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW) D 2 2 le_rfl).edge)
      (τ : V.closedSide (hW := hW) hj c ≫ V.pointCircle p ≅
        V.sideHomAt D 0 1 (by decide) ha rfl ≫ V.sideHomAt D 1 2 (by decide) rfl he ≫
          V.pointCircle p)
      (fb : V.circleObj (hW := hW) D 1 ⟶ V.pointEnd p)
      (hb : fb.edge = (V.circleArr (hW := hW) D 1 1 le_rfl).edge),
      V.closedHom hj c ≫ τ.hom =
        V.surfaceHomAt D 0 1 (by decide) ha rfl ho hi hb ≫
          V.sideHomAt D 0 1 (by decide) ha rfl ◁
            V.surfaceHomAt D 1 2 (by decide) rfl he ho hb hl := by
  intro D
  let δ := SimplexCategory.δ (1 : Fin 3)
  have key : ∀ (D₁ : RectangleData (endsDomain Z m (totalPoint Z m z)) ⦋1⦌) (_ : D₁ = D.comap δ)
      (ha' : V.circleObj D₁ 0 = V.pointObj (hW := hW) p) (hb' : V.circleObj D₁ 1 = V.pointObj p)
      (ho' : V.lastObj D₁ = V.pointEnd p)
      (hi' : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW) D₁ 0 0 le_rfl).edge)
      (hj' : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW) D₁ 1 1 le_rfl).edge),
      ∃ (ha : V.circleObj (hW := hW) D 0 = V.pointObj p)
        (he : V.circleObj (hW := hW) D 2 = V.pointObj p)
        (ho : V.lastObj (hW := hW) D = V.pointEnd p)
        (hi : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW) D 0 0 le_rfl).edge)
        (hl : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW) D 2 2 le_rfl).edge)
        (h : V.sideHomAt D₁ 0 1 (by decide) ha' hb' = V.sideHomAt D 0 2 (by decide) ha he),
        V.surfaceHomAt D₁ 0 1 (by decide) ha' hb' ho' hi' hj' ≫
            eqToHom (congrArg (· ≫ V.pointCircle p) h) =
          V.surfaceHomAt D 0 2 (by decide) ha he ho hi hl := by
    intro D₁ hD₁
    subst hD₁
    intro ha' hb' ho' hi' hj'
    exact ⟨(V.circleObj_comap D δ 0).symm.trans ha', (V.circleObj_comap D δ 1).symm.trans hb',
      (V.lastObj_comap D δ).symm.trans ho', hi'.trans (V.edge_circleArr_comap D δ 0 0 le_rfl),
      hj'.trans (V.edge_circleArr_comap D δ 1 1 le_rfl),
      V.exists_surfaceHomAt_comap D δ 0 1 (by decide) ha' hb' ho' hi' hj' _ _ _ _ _⟩
  obtain ⟨ha, he, ho, hi, hl, h, hh⟩ := key (surfaceData (j.app (op ⦋0⦌) c))
    ((congrArg surfaceData hφ.symm).trans (surfaceData_map δ φ))
    (V.circleObj_congr _ _ (point_vertex hj c 0)) (V.circleObj_congr _ _ (point_vertex hj c 1))
    (V.lastObj_congr _ _) (V.edge_circleArr_congr _ _ (point_vertex hj c 0)).symm
    (V.edge_circleArr_congr _ _ (point_vertex hj c 1)).symm
  let fb : V.circleObj (hW := hW) D 1 ⟶ V.pointEnd p :=
    { edge := (V.circleArr (hW := hW) D 1 1 le_rfl).edge
      start_eq := (V.circleArr (hW := hW) D 1 1 le_rfl).start_eq
      end_eq := (V.circleArr (hW := hW) D 1 1 le_rfl).end_eq.trans
        (congrArg MarkedBicat.mark ho) }
  obtain ⟨τ, hτ⟩ := V.exists_surfaceHomAt_triangle D 0 1 2 (by decide) (by decide) ha rfl he ho hi
    (fj := fb) rfl hl hmove
  refine ⟨ha, he, ho, hi, hl, eqToIso (congrArg (· ≫ V.pointCircle p) h) ≪≫ τ, fb, rfl, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, eqToIso.hom]
  exact (congrArg (· ≫ τ.hom) hh).trans hτ

end FusionFieldTheory.CosliceTwo.SquareValues

namespace FusionFieldTheory.Handles

open TensorCat TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)

namespace HomReading

variable {S T : Type*} [Bicategory S] [Bicategory T] {ι : Type*} {a : ι → S} {c : ι → T}
  (E : HomReading a c) {i j m n : ι} {c₃ : a m ⟶ a n} {r : c m ⟶ c n}
  (u₃ : (E.hom m n).obj c₃ ≅ r)

/-- **A surface cut along a circle is read as the pasting of its halves**, up to an isomorphism
which does not depend on the cells. -/
theorem exists_map_pasting {s : a i ⟶ a m} {p : a i ⟶ a j} {q : a j ⟶ a m}
    (τ : s ≫ c₃ ≅ p ≫ q ≫ c₃) :
    ∃ ψ : (E.hom i j).obj p ≫ (E.hom j m).obj q ≫ r ≅ (E.hom i m).obj s ≫ r,
      ∀ {x : a i ⟶ a n} {b : a j ⟶ a n} (gp : x ⟶ p ≫ b) (g₂ : b ⟶ q ≫ c₃) (v : x ⟶ s ≫ c₃),
        v ≫ τ.hom = gp ≫ p ◁ g₂ →
          (E.hom i n).map v ≫ (E.legIso u₃ s).hom =
            ((E.hom i n).map gp ≫ (E.compIso p b).inv) ≫
              (E.hom i j).obj p ◁ ((E.hom j n).map g₂ ≫ (E.legIso u₃ q).hom) ≫ ψ.hom := by
  refine ⟨(whiskerLeftIso _ (E.legIso u₃ q)).symm ≪≫ E.compIso p (q ≫ c₃) ≪≫
    (E.hom i n).mapIso τ.symm ≪≫ E.legIso u₃ s, fun {x b} gp g₂ v h ↦ ?_⟩
  have hn : (E.hom i n).map (p ◁ g₂) =
      (E.compIso p b).inv ≫ (E.hom i j).obj p ◁ (E.hom j n).map g₂ ≫
        (E.compIso p (q ≫ c₃)).hom := by
    rw [E.compIso_natural_right p g₂, Iso.inv_hom_id_assoc]
  rw [(Iso.eq_comp_inv τ).2 h, Functor.map_comp, Functor.map_comp, hn]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_inv, Functor.mapIso_hom,
    whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]

end HomReading

variable {k : Type} [Field k] {Q : FinBimodCat k (vect k) (vect k)}
  {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)} (adj : Bicategory.Adjunction s t)
  {b : Q ⟶ regular (vect k)} (σ : t ⟶ b) {r : b ⟶ t} (hr : σ ≫ r = 𝟙 t) (hσ : σ ≠ 0)
  (hspan : ∀ x : t ⟶ b, ∃ a : k, x = a • σ) (hline : ∀ x : b ⟶ t, ∃ a : k, x = a • r)

include adj hr hσ hspan hline in
/-- **The vector of a sphere cut along a circle, read, is not zero**: the second half may end in
an identity and the pasting may be followed by any isomorphism. -/
theorem comp_whiskerLeft_iso_ne_zero {δ : 𝟙 (regular (vect k)) ⟶ s ≫ b} (hδ : δ ≠ 0)
    {γ : b ⟶ t ≫ 𝟙 (regular (vect k))} (hγ : γ ≠ 0) {x : regular (vect k) ⟶ regular (vect k)}
    (ψ : s ≫ t ≫ 𝟙 (regular (vect k)) ≅ x) : δ ≫ s ◁ γ ≫ ψ.hom ≠ 0 := by
  intro h
  have hγ' : γ ≫ (ρ_ t).hom ≠ 0 := fun h₀ => hγ (by
    rw [← cancel_mono (ρ_ t).hom, h₀, Limits.zero_comp])
  refine comp_whiskerLeft_ne_zero adj σ hr hσ hspan hline hδ hγ' ?_
  have h' : δ ≫ s ◁ γ = 0 := by
    rw [← cancel_mono ψ.hom, Category.assoc, h, Limits.zero_comp]
  rw [whiskerLeft_comp, ← Category.assoc, h', Limits.zero_comp]

include adj in
omit hr hσ hspan hline in
/-- **The vector of a sphere with an invertible first half is not zero**: over a semisimple
label, whatever its circle, as soon as the second half is not zero and the value of the sphere is
the identity. -/
theorem comp_whiskerLeft_ne_zero_of_isIso [PerfectField k] [IsSemisimple Q.carrier]
    (hst : Nonempty (s ≫ t ≅ 𝟙 (regular (vect k))))
    (δ : 𝟙 (regular (vect k)) ⟶ s ≫ b) [IsIso δ] {γ : b ⟶ t ≫ 𝟙 (regular (vect k))} (hγ : γ ≠ 0)
    {x : regular (vect k) ⟶ regular (vect k)} (ψ : s ≫ t ≫ 𝟙 (regular (vect k)) ≅ x) :
    δ ≫ s ◁ γ ≫ ψ.hom ≠ 0 := by
  have : IsSemisimple (regular (vect k)).carrier :=
    (FinTensorCat.isSeparable_vect (k := k)).2.1.toIsSemisimple
  intro h
  have hγ' : γ ≫ (ρ_ t).hom ≠ 0 := fun h₀ => hγ (by
    rw [← cancel_mono (ρ_ t).hom, h₀, Limits.zero_comp])
  have h₁ : s ◁ γ = 0 := by
    rw [← cancel_epi δ, ← cancel_mono ψ.hom, Category.assoc, h, Limits.comp_zero,
      Limits.zero_comp]
  have h₂ : s ◁ (γ ≫ (ρ_ t).hom) = 0 := by rw [whiskerLeft_comp, h₁, Limits.zero_comp]
  -- a nonzero map into the label has a section up to a scalar
  obtain ⟨g, hg⟩ := Dualizable.exists_bimodule_regular FinTensorCat.isSeparable_vect
    FinTensorCat.isSeparable_vect (γ ≫ (ρ_ t).hom)
  obtain ⟨i⟩ := hst
  have h1 : Module.finrank k (t ⟶ t) = 1 :=
    (finrank_hom_of_adjunction adj t).trans ((FGModuleCat.isoToLinearEquiv
      ((evalUnit (regular (vect k))).mapIso i)).finrank_eq.trans (Module.finrank_self k))
  have hid : 𝟙 t ≠ 0 := fun h0 => hγ' (by
    rw [← Category.comp_id (γ ≫ (ρ_ t).hom), h0, Limits.comp_zero])
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 t) hid).1 h1 (g ≫ γ ≫ (ρ_ t).hom)
  have ha₀ : a ≠ 0 := fun h0 => hγ' (by
    rw [← hg, ← ha, h0, zero_smul, Limits.comp_zero])
  have hmap : (Bicategory.precomp (regular (vect k)) s).map (g ≫ γ ≫ (ρ_ t).hom) =
      (0 : s ≫ t ⟶ s ≫ t) := by
    change s ◁ (g ≫ γ ≫ (ρ_ t).hom) = 0
    rw [whiskerLeft_comp, h₂, Limits.comp_zero]
  rw [← ha, (Bicategory.precomp _ s).map_smul, CategoryTheory.Functor.map_id] at hmap
  have hz : 𝟙 (s ≫ t) = 0 := (smul_eq_zero.1 hmap).resolve_left ha₀
  have : (evalUnit (regular (vect k))).Additive := ⟨rfl⟩
  have : Module.finrank k (t ⟶ t) = 0 := (finrank_hom_of_adjunction adj t).trans
    ((fgModuleCat_isZero_iff_finrank _).1 ((evalUnit (regular (vect k))).map_isZero
      ((Limits.IsZero.iff_id_eq_zero _).2 hz)))
  exact one_ne_zero (h1.symm.trans this)

end FusionFieldTheory.Handles
