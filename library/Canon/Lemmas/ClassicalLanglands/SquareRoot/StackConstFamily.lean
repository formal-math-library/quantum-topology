import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Natural
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst

/-!
# Constant families and normalised determinants

A family over a stack that is isomorphic to the inverse images of one module over the base point
has a constant determinant line bundle. A determinant line bundle times a constant dual line is a
line bundle with the quotient class.

## Main results

* `AlgebraicGeometry.DetCohomology.StackFamily.detClass_eq_constClass`.
* `AlgebraicGeometry.StackModule.class_tensor_const_dual`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- The image of a map, followed by the map of a natural square. -/
private theorem comp_eq_of_natural {C D : Type*} [Category* C] [Category* D] {F : D ⥤ C}
    {A A₁ B₀ B B₁ B₂ : C} {M M' M'' : D} {x : A ⟶ B} {t : B ⟶ B₀} {u : B₀ ⟶ B₁} {v : B₁ ⟶ B₂}
    {e : B ⟶ B₂} {c : A ⟶ A₁} {c' : A₁ ⟶ F.obj M} {y : M ⟶ M'} {y' : M' ⟶ M''}
    {z : F.obj M' ⟶ B₀} {z' : F.obj M'' ⟶ B₁} (h : x ≫ t = c ≫ c' ≫ F.map y ≫ z)
    (hn : F.map y' ≫ z' = z ≫ u) (he : e = t ≫ u ≫ v) :
    x ≫ e = c ≫ c' ≫ F.map (y ≫ y') ≫ z' ≫ v := by
  rw [he, ← Category.assoc, h, F.map_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, ← Category.assoc (F.map y'), hn, Category.assoc]

/-- A map out of an inverse image along a composite, in terms of maps along its two parts, with
the morphisms replaced by equal ones. -/
private theorem Scheme.Modules.map_congr_comp {X Y Z : Scheme.{u}} {p : X ⟶ Y} {q q' : Y ⟶ Z}
    {r r' : X ⟶ Z} {M : Z.Modules} {M' : Y.Modules} {M'' : X.Modules} {b : (pullback q).obj M ⟶ M'}
    {c : (pullback r).obj M ⟶ M''} {m : (pullback p).obj M' ⟶ M''} {e : r = p ≫ q}
    (h : c = (pullbackCongr e).hom.app M ≫ (pullbackComp p q).inv.app M ≫ (pullback p).map b ≫ m)
    (hq : q' = q) (hr : r' = r) (w : p ≫ q' = r') :
    (pullback p).map (((pullbackCongr hq).app M).hom ≫ b) ≫ m =
      (pullbackCompCongrIso w M).hom ≫ ((pullbackCongr hr).app M).hom ≫ c := by
  subst hq hr w h
  have hrfl {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) :
      (pullbackCongr (rfl : f = f)).app M = Iso.refl _ := rfl
  have hrfl' {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) :
      (pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := rfl
  rw [hrfl, hrfl, hrfl', Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.id_comp,
    Category.id_comp, pullbackCompCongrIso, hrfl, Iso.trans_refl, Iso.app_hom, ← Category.assoc,
    Iso.hom_inv_id_app]
  exact (Category.id_comp _).symm

namespace StackModule

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- A line bundle times a constant dual line has the quotient class. -/
theorem class_tensor_const_dual {L : StackModule π} (hL : L.IsLineBundle) {M : B.Modules}
    (hM : IsLocallyFreeOfRank 1 M) :
    (hL.tensor (isLineBundle_const π (isLocallyFreeOfRank_one_dual hM))).class =
      hL.class * (constClass π hM)⁻¹ := by
  rw [← constClass_dual hM]
  exact IsLineBundle.class_eq_mul _ hL (isLineBundle_const π (isLocallyFreeOfRank_one_dual hM))
    (Iso.refl _)

end StackModule

namespace DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))}
  {P : ∀ S : Over (Spec (.of k)), (Total f S).Modules → Prop} (bc : DetBaseChange f P)

/-- Base change of a determinant along a composite, followed by isomorphisms of the modules. -/
private theorem DetBaseChange.map_comp_iso {S S' S'' : Over (Spec (.of k))} (φ : S'' ⟶ S')
    (ψ : S' ⟶ S) (χ : S'' ⟶ S) (h : χ = φ ≫ ψ) {E : (Total f S).Modules} (hE : P S E)
    {E' : (Total f S').Modules} (hE' : P S' E') {E'' : (Total f S'').Modules}
    (e' : (Scheme.Modules.pullback (totalMap f ψ)).obj E ≅ E')
    (e'' : (Scheme.Modules.pullback (totalMap f χ)).obj E ≅ E'')
    (m : (Scheme.Modules.pullback (totalMap f φ)).obj E' ≅ E'')
    (hm : e'' = totalCompIso f φ ψ χ h E ≪≫
      (Scheme.Modules.pullback (totalMap f φ)).mapIso e' ≪≫ m)
    {r' : S'.left ⟶ S.left} {r'' : S''.left ⟶ S.left} (h' : r' = ψ.left) (h'' : r'' = χ.left)
    (w : φ.left ≫ r' = r'')
    {x' : (Scheme.Modules.pullback r').obj (detCohomology f S E) ⟶ detCohomology f S' E'}
    (hx' : x' = ((Scheme.Modules.pullbackCongr h').app _).hom ≫ bc.map ψ hE ≫ detCohomologyMap e')
    {x'' : (Scheme.Modules.pullback r'').obj (detCohomology f S E) ⟶ detCohomology f S'' E''}
    (hx'' : x'' = ((Scheme.Modules.pullbackCongr h'').app _).hom ≫ bc.map χ hE ≫
      detCohomologyMap e'') :
    (Scheme.Modules.pullback φ.left).map x' ≫ bc.map φ hE' ≫ detCohomologyMap m =
      (Scheme.Modules.pullbackCompCongrIso w _).hom ≫ x'' := by
  have he : detCohomologyMap e'' = detCohomologyMap (totalCompIso f φ ψ χ h E) ≫
      detCohomologyMap ((Scheme.Modules.pullback (totalMap f φ)).mapIso e') ≫
        detCohomologyMap m := by
    rw [hm, detCohomologyMap_comp, detCohomologyMap_comp]
  have hc := comp_eq_of_natural (F := Scheme.Modules.pullback φ.left) (bc.map_comp φ ψ χ h hE)
    (bc.natural φ (bc.prop_pullback ψ hE) hE' e') he
  subst hx' hx''
  exact Scheme.Modules.map_congr_comp hc h' h'' w

namespace StackFamily

/-- A map to the point lies over the structure map. -/
theorem hom_eq_left_of_toPoint {S : Over (Spec (.of k))}
    (t : S ⟶ Over.mk (𝟙 (Spec (.of k)))) : S.hom = t.left := by
  simpa using (Over.w t).symm

/-- The value of the constant line bundle at a point as a determinant. -/
def constPointIso {S : Over (Spec (.of k))} (t : S ⟶ Over.mk (𝟙 (Spec (.of k))))
    {E₀ : (Total f (Over.mk (𝟙 (Spec (.of k))))).Modules} (hE₀ : P _ E₀)
    {E : (Total f S).Modules} (e : (Scheme.Modules.pullback (totalMap f t)).obj E₀ ≅ E) :
    (Scheme.Modules.pullback S.hom).obj
        (detCohomology f (Over.mk (𝟙 (Spec (.of k)))) E₀) ≅ detCohomology f S E :=
  (Scheme.Modules.pullbackCongr (hom_eq_left_of_toPoint t)).app _ ≪≫
    @asIso _ _ _ _ (bc.map t hE₀) (bc.isIso_map _ hE₀) ≪≫
      @asIso _ _ _ _ (detCohomologyMap e) (isIso_detCohomologyMap e)

/-- The map of the value of the constant line bundle at a point. -/
theorem constPointIso_hom {S : Over (Spec (.of k))} (t : S ⟶ Over.mk (𝟙 (Spec (.of k))))
    {E₀ : (Total f (Over.mk (𝟙 (Spec (.of k))))).Modules} (hE₀ : P _ E₀)
    {E : (Total f S).Modules} (e : (Scheme.Modules.pullback (totalMap f t)).obj E₀ ≅ E) :
    (constPointIso bc t hE₀ e).hom =
      ((Scheme.Modules.pullbackCongr (hom_eq_left_of_toPoint t)).app _).hom ≫
        bc.map t hE₀ ≫ detCohomologyMap e := by
  rw [constPointIso, Iso.trans_hom, Iso.trans_hom, asIso_hom, asIso_hom]

/-- A family with comparisons to one module over the point, along any maps to the point, has the
class of a constant line bundle. -/
theorem detClass_eq_constClass (F : StackFamily f π P)
    {E₀ : (Total f (Over.mk (𝟙 (Spec (.of k))))).Modules} (hE₀ : P _ E₀)
    (t : ∀ y, π.obj y ⟶ Over.mk (𝟙 (Spec (.of k))))
    (e : ∀ y, (Scheme.Modules.pullback (totalMap f (t y))).obj E₀ ≅ F.obj y)
    (he : ∀ {a b : Y} (g : a ⟶ b) (h : t a = π.map g ≫ t b),
      Scheme.Modules.IsPullbackSquare (totalMap f (π.map g)) (e b).hom (e a).hom
        (totalCompIso f (π.map g) (t b) (t a) h E₀).inv (F.map g).hom) :
    F.detClass bc = StackModule.constClass π (bc.isLocallyFree hE₀) := by
  have := (bc.isLocallyFree hE₀).isVectorBundle.isQuasicoherent
  refine (StackModule.IsLineBundle.class_eq_iff _
    (StackModule.isLineBundle_const π (bc.isLocallyFree hE₀))).2 ⟨(StackModule.isoMk
    (L := StackModule.const π (detCohomology f (Over.mk (𝟙 (Spec (.of k)))) E₀))
    (M := F.detModule bc) (fun y => constPointIso bc (t y) hE₀ (e y)) fun {a b} g => ?_).symm⟩
  have hta : t a = π.map g ≫ t b := Over.mkIdTerminal.hom_ext _ _
  have h : e a = totalCompIso f (π.map g) (t b) (t a) hta E₀ ≪≫
      (Scheme.Modules.pullback (totalMap f (π.map g))).mapIso (e b) ≪≫ F.map g :=
    Iso.ext ((Iso.inv_comp_eq _).1 (he g hta).symm)
  exact comp_eq_comp_of_heq (bc.map_comp_iso (π.map g) (t b) (t a) hta hE₀ (F.prop b) (e b) (e a)
    (F.map g) h (hom_eq_left_of_toPoint (t b)) (hom_eq_left_of_toPoint (t a)) (Over.w (π.map g))
    ((constPointIso_hom bc (t b) hE₀ (e b)).trans
      (eq_of_heq (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)))
    ((constPointIso_hom bc (t a) hE₀ (e a)).trans
      (eq_of_heq (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)))) rfl rfl rfl rfl
    HEq.rfl HEq.rfl (heq_of_eq (StackModule.const_map _ g)) HEq.rfl

end StackFamily

end DetCohomology

end AlgebraicGeometry
