/-
Lifting path classes along a map which is an equivalence of fundamental groupoids over open sets.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Lifted segments

Let `f : X → Y` be continuous and `H` a map of the plane to `Y`. A lifted point at a point `v` of
the plane is a point over a set containing `H v` with a path class in that set to `H v`. Over a
set at which `f` gives an equivalence of fundamental groupoids, two lifted points in a convex set
mapped into it are joined by exactly one path class upstairs lying over the segment.

## Main definitions

* `FactorizationHomology.Bridge.LiftedPoint`, `FactorizationHomology.Bridge.liftSeg`.

## Main results

* `edge_comp`, `edge_mono`, `map_edge` and `edge_eq_of_lift`.
-/

open CategoryTheory Set

noncomputable section

namespace FactorizationHomology.Bridge

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- An inclusion of subsets as a functor of fundamental groupoids. -/
def inclusionFunctor {Z : Type*} [TopologicalSpace Z] {A B : Set Z} (h : A ⊆ B) :
    FundamentalGroupoid A ⥤ FundamentalGroupoid B :=
  FundamentalGroupoid.map ⟨Set.inclusion h, continuous_inclusion h⟩

/-- A subset as a functor of fundamental groupoids into that of the space. -/
def valFunctor {Z : Type*} [TopologicalSpace Z] (A : Set Z) :
    FundamentalGroupoid A ⥤ FundamentalGroupoid Z :=
  FundamentalGroupoid.map ⟨Subtype.val, continuous_subtype_val⟩

/-- The map over a subset. -/
abbrev overFunctor (V : Set Y) : FundamentalGroupoid (f ⁻¹' V) ⥤ FundamentalGroupoid V :=
  FundamentalGroupoid.map (f.restrictPreimage V)

theorem inclusion_inclusion {Z : Type*} [TopologicalSpace Z] {A B C : Set Z} (h : A ⊆ B)
    (h' : B ⊆ C) {x y : FundamentalGroupoid A} (p : x ⟶ y) :
    (inclusionFunctor h').map ((inclusionFunctor h).map p) =
      (inclusionFunctor (h.trans h')).map p := by
  induction p using Quotient.ind
  rfl

theorem val_inclusion {Z : Type*} [TopologicalSpace Z] {A B : Set Z} (h : A ⊆ B)
    {x y : FundamentalGroupoid A} (p : x ⟶ y) :
    (valFunctor B).map ((inclusionFunctor h).map p) = (valFunctor A).map p := by
  induction p using Quotient.ind
  rfl

theorem over_inclusion {V V' : Set Y} (h : V ⊆ V') {x y : FundamentalGroupoid (f ⁻¹' V)}
    (p : x ⟶ y) :
    (overFunctor f V').map ((inclusionFunctor (preimage_mono h)).map p) =
      (inclusionFunctor h).map ((overFunctor f V).map p) := by
  induction p using Quotient.ind
  rfl

theorem map_valFunctor {V : Set Y} {x y : FundamentalGroupoid (f ⁻¹' V)} (p : x ⟶ y) :
    (FundamentalGroupoid.map f).map ((valFunctor (f ⁻¹' V)).map p) =
      (valFunctor V).map ((overFunctor f V).map p) := by
  induction p using Quotient.ind
  rfl

theorem comp_inv_cancel {C : Type*} [Groupoid C] {a a' b b' c c' : C} (p : a ⟶ a') (s : a' ⟶ b')
    (q : b ⟶ b') (t : b' ⟶ c') (r : c' ⟶ c) :
    (p ≫ s ≫ Groupoid.inv q) ≫ q ≫ t ≫ r = p ≫ (s ≫ t) ≫ r := by
  simp

/-- A functor applied to a morphism between equal objects. -/
theorem map_conj {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x x' y y' : C} (e₁ : x' = x)
    (e₂ : y = y') {m : x ⟶ y} {x₀ y₀ : D} (h₁ : F.obj x = x₀) (h₂ : y₀ = F.obj y)
    {n : x₀ ⟶ y₀} (hm : F.map m = eqToHom h₁ ≫ n ≫ eqToHom h₂) :
    F.map (eqToHom e₁ ≫ m ≫ eqToHom e₂) =
      eqToHom ((congrArg F.obj e₁).trans h₁) ≫ n ≫ eqToHom (h₂.trans (congrArg F.obj e₂)) := by
  subst e₁ e₂
  simp [hm]

theorem map_eq_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x y : C} {p : x ⟶ y}
    {e : x = y} (h : p = eqToHom e) : F.map p = eqToHom (congrArg F.obj e) :=
  h ▸ eqToHom_map F e

theorem inv_map_eq_eqToHom {C D : Type*} [Category C] [Groupoid D] (F : C ⥤ D) {x y : C}
    {p : x ⟶ y} {e : x = y} (h : p = eqToHom e) :
    Groupoid.inv (F.map p) = eqToHom (congrArg F.obj e).symm := by
  subst e
  simp [h]

/-- An induced functor commutes with reversal. -/
theorem map_groupoid_inv {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (g : C(A, B))
    {x y : FundamentalGroupoid A} (p : x ⟶ y) :
    (FundamentalGroupoid.map g).map (Groupoid.inv p) =
      Groupoid.inv ((FundamentalGroupoid.map g).map p) := by
  induction p using Quotient.ind
  rfl

/-! ### Path classes in convex sets of the plane -/

theorem simplyConnected_of_convex {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {z : ℝ × ℝ} (hz : z ∈ C) :
    SimplyConnectedSpace C :=
  haveI := hC.contractibleSpace ⟨z, hz⟩
  inferInstance

/-- Two path classes in a convex set with the same ends are equal. -/
theorem convex_hom_eq {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {x y : FundamentalGroupoid C}
    (p q : x ⟶ y) : p = q :=
  haveI := simplyConnected_of_convex hC x.as.2
  @Subsingleton.elim (Path.Homotopic.Quotient x.as y.as) _ p q

/-- The path class in a convex set with given ends. -/
def convexHom {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {v w : ℝ × ℝ} (hv : v ∈ C) (hw : w ∈ C) :
    FundamentalGroupoid.mk (⟨v, hv⟩ : C) ⟶ FundamentalGroupoid.mk ⟨w, hw⟩ :=
  haveI := simplyConnected_of_convex hC hv
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
    (PathConnectedSpace.joined (⟨v, hv⟩ : C) ⟨w, hw⟩).somePath)

variable (H : C(ℝ × ℝ, Y))

/-- The map on a set sent into `V`. -/
def restrictTo {C : Set (ℝ × ℝ)} {V : Set Y} (hCV : MapsTo H C V) : C(C, V) :=
  ⟨hCV.restrict, H.continuous.continuousOn.mapsToRestrict hCV⟩

/-- The image of the segment from `v` to `w`. -/
def segHom {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {V : Set Y} (hCV : MapsTo H C V) {v w : ℝ × ℝ}
    (hv : v ∈ C) (hw : w ∈ C) :
    FundamentalGroupoid.mk (⟨H v, hCV hv⟩ : V) ⟶ FundamentalGroupoid.mk ⟨H w, hCV hw⟩ :=
  (FundamentalGroupoid.map (restrictTo H hCV)).map (convexHom hC hv hw)

theorem segHom_comp {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {V : Set Y} (hCV : MapsTo H C V)
    {u v w : ℝ × ℝ} (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C) :
    segHom H hC hCV hu hv ≫ segHom H hC hCV hv hw = segHom H hC hCV hu hw :=
  ((FundamentalGroupoid.map (restrictTo H hCV)).map_comp _ _).symm.trans
    (congrArg _ (convex_hom_eq hC _ _))

theorem segHom_self {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {V : Set Y} (hCV : MapsTo H C V)
    {v : ℝ × ℝ} (hv : v ∈ C) : segHom H hC hCV hv hv = 𝟙 _ :=
  (congrArg _ (convex_hom_eq hC _ (𝟙 _))).trans
    ((FundamentalGroupoid.map (restrictTo H hCV)).map_id _)

theorem segHom_mono {C C' : Set (ℝ × ℝ)} (hC : Convex ℝ C) (hC' : Convex ℝ C') {V V' : Set Y}
    (hCV : MapsTo H C V) (hCV' : MapsTo H C' V') (hCC' : C ⊆ C') (hV : V ⊆ V') {v w : ℝ × ℝ}
    (hv : v ∈ C) (hw : w ∈ C) :
    (inclusionFunctor hV).map (segHom H hC hCV hv hw) =
      segHom H hC' hCV' (hCC' hv) (hCC' hw) := by
  have e : ∀ {x y : FundamentalGroupoid C} (p : x ⟶ y),
      (inclusionFunctor hV).map ((FundamentalGroupoid.map (restrictTo H hCV)).map p) =
        (FundamentalGroupoid.map (restrictTo H hCV')).map ((inclusionFunctor hCC').map p) :=
    fun p => by induction p using Quotient.ind; rfl
  exact (e _).trans (congrArg _ (convex_hom_eq hC' _ _))

/-- The segment in the plane, seen in the whole target. -/
def planeSeg (v w : ℝ × ℝ) : FundamentalGroupoid.mk (H v) ⟶ FundamentalGroupoid.mk (H w) :=
  (valFunctor (univ : Set Y)).map
    (segHom H convex_univ (mapsTo_univ H univ) (mem_univ v) (mem_univ w))

theorem planeSeg_comp (u v w : ℝ × ℝ) : planeSeg H u v ≫ planeSeg H v w = planeSeg H u w :=
  ((valFunctor (univ : Set Y)).map_comp _ _).symm.trans (congrArg _ (segHom_comp H ..))

theorem val_segHom {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {V : Set Y} (hCV : MapsTo H C V)
    {v w : ℝ × ℝ} (hv : v ∈ C) (hw : w ∈ C) :
    (valFunctor V).map (segHom H hC hCV hv hw) = planeSeg H v w := by
  exact (val_inclusion (subset_univ V) _).symm.trans (congrArg (valFunctor (univ : Set Y)).map
    (segHom_mono H hC convex_univ hCV (mapsTo_univ H univ) (subset_univ C) (subset_univ V) hv hw))

/-! ### Lifted points and segments -/

/-- A point over a set, joined in it to the image of a point of the plane. -/
structure LiftedPoint (v : ℝ × ℝ) where
  /-- The set. -/
  set : Set Y
  /-- It contains the image of the point. -/
  mem : H v ∈ set
  /-- The point upstairs. -/
  point : f ⁻¹' set
  /-- The path class to the image. -/
  link : FundamentalGroupoid.mk (f.restrictPreimage set point) ⟶ FundamentalGroupoid.mk ⟨H v, mem⟩

variable {f H}

/-- The link of a lifted point seen in a larger set. -/
def LiftedPoint.linkIn {v : ℝ × ℝ} (a : LiftedPoint f H v) {V : Set Y} (h : a.set ⊆ V) :
    FundamentalGroupoid.mk (f.restrictPreimage V ⟨a.point.1, h a.point.2⟩) ⟶
      FundamentalGroupoid.mk ⟨H v, h a.mem⟩ :=
  (inclusionFunctor h).map a.link

/-- The lifted point of a point lying over the image. -/
def LiftedPoint.ofEq {v : ℝ × ℝ} (V : Set Y) (hv : H v ∈ V) (x : X) (e : f x = H v) :
    LiftedPoint f H v where
  set := V
  mem := hv
  point := ⟨x, show f x ∈ V from e ▸ hv⟩
  link := eqToHom (congrArg FundamentalGroupoid.mk (Subtype.ext e))

section

variable {V : Set Y} (hV : (overFunctor f V).IsEquivalence) {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
  (hCV : MapsTo H C V) {v w : ℝ × ℝ} (a : LiftedPoint f H v) (b : LiftedPoint f H w)
  (ha : a.set ⊆ V) (hb : b.set ⊆ V) (hv : v ∈ C) (hw : w ∈ C)

/-- The path class upstairs over the segment between two lifted points. -/
def liftSeg : FundamentalGroupoid.mk (⟨a.point.1, ha a.point.2⟩ : f ⁻¹' V) ⟶
    FundamentalGroupoid.mk ⟨b.point.1, hb b.point.2⟩ :=
  have := hV
  (overFunctor f V).preimage
    (a.linkIn ha ≫ segHom H hC hCV hv hw ≫ Groupoid.inv (b.linkIn hb))

theorem over_liftSeg : (overFunctor f V).map (liftSeg hV hC hCV a b ha hb hv hw) =
    a.linkIn ha ≫ segHom H hC hCV hv hw ≫ Groupoid.inv (b.linkIn hb) :=
  have := hV
  (overFunctor f V).map_preimage _

/-- The lifted segment seen upstairs in the whole space. -/
def edge : FundamentalGroupoid.mk a.point.1 ⟶ FundamentalGroupoid.mk b.point.1 :=
  (valFunctor (f ⁻¹' V)).map (liftSeg hV hC hCV a b ha hb hv hw)

/-- The image of a lifted segment. -/
theorem map_edge : (FundamentalGroupoid.map f).map (edge hV hC hCV a b ha hb hv hw) =
    (valFunctor a.set).map a.link ≫ planeSeg H v w ≫
      Groupoid.inv ((valFunctor b.set).map b.link) := by
  exact (map_valFunctor f _).trans ((congrArg (valFunctor V).map
    (over_liftSeg hV hC hCV a b ha hb hv hw)).trans (((valFunctor V).map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (val_inclusion ha a.link) (((valFunctor V).map_comp _ _).trans
        (congrArg₂ (· ≫ ·) (val_segHom H hC hCV hv hw) ((map_groupoid_inv _ _).trans
          (congrArg Groupoid.inv (val_inclusion hb b.link))))))))

theorem edge_comp {u : ℝ × ℝ} (c : LiftedPoint f H u) (hc : c.set ⊆ V) (hu : u ∈ C) :
    edge hV hC hCV a b ha hb hv hw ≫ edge hV hC hCV b c hb hc hw hu =
      edge hV hC hCV a c ha hc hv hu := by
  have := hV
  refine ((valFunctor (f ⁻¹' V)).map_comp _ _).symm.trans (congrArg _ ?_)
  apply (overFunctor f V).map_injective
  exact ((overFunctor f V).map_comp _ _).trans ((congrArg₂ (· ≫ ·) (over_liftSeg ..)
    (over_liftSeg ..)).trans ((comp_inv_cancel _ _ _ _ _).trans
      ((congrArg (fun s => a.linkIn ha ≫ s ≫ Groupoid.inv (c.linkIn hc))
        (segHom_comp H hC hCV hv hw hu)).trans (over_liftSeg ..).symm)))

/-- Lifting does not depend on the set or on the convex set. -/
theorem edge_mono {V' : Set Y} (hV' : (overFunctor f V').IsEquivalence) {C' : Set (ℝ × ℝ)}
    (hC' : Convex ℝ C') (hCV' : MapsTo H C' V') (hCC' : C ⊆ C') (h : V ⊆ V') :
    edge hV' hC' hCV' a b (ha.trans h) (hb.trans h) (hCC' hv) (hCC' hw) =
      edge hV hC hCV a b ha hb hv hw := by
  have := hV'
  have e : (inclusionFunctor (preimage_mono h)).map (liftSeg hV hC hCV a b ha hb hv hw) =
      liftSeg hV' hC' hCV' a b (ha.trans h) (hb.trans h) (hCC' hv) (hCC' hw) := by
    apply (overFunctor f V').map_injective
    exact (over_inclusion f h _).trans ((congrArg (inclusionFunctor h).map
      (over_liftSeg hV hC hCV a b ha hb hv hw)).trans (((inclusionFunctor h).map_comp _ _).trans
        ((congrArg₂ (· ≫ ·) (inclusion_inclusion ha h a.link)
          (((inclusionFunctor h).map_comp _ _).trans
            (congrArg₂ (· ≫ ·) (segHom_mono H hC hC' hCV hCV' hCC' h hv hw)
              ((map_groupoid_inv _ _).trans
                (congrArg Groupoid.inv (inclusion_inclusion hb h b.link)))))).trans
          (over_liftSeg hV' hC' hCV' a b (ha.trans h) (hb.trans h) (hCC' hv) (hCC' hw)).symm)))
  exact (congrArg (valFunctor (f ⁻¹' V')).map e).symm.trans
    (val_inclusion (preimage_mono h) _)

/-- Where the segment has a given lift through two lifted points, the lifted segment is that
lift. -/
theorem edge_eq_of_lift (h : C(ℝ × ℝ, X)) (hh : ∀ z ∈ C, f (h z) = H z)
    (hva : a.point.1 = h v) (hwb : b.point.1 = h w)
    (hla : a.link = eqToHom (congrArg FundamentalGroupoid.mk
      (Subtype.ext ((congrArg f hva).trans (hh v hv)))))
    (hlb : b.link = eqToHom (congrArg FundamentalGroupoid.mk
      (Subtype.ext ((congrArg f hwb).trans (hh w hw))))) :
    edge hV hC hCV a b ha hb hv hw = eqToHom (congrArg FundamentalGroupoid.mk hva) ≫
      planeSeg h v w ≫ eqToHom (congrArg FundamentalGroupoid.mk hwb.symm) := by
  have := hV
  have hCX : MapsTo h C (f ⁻¹' V) := fun z hz => show f (h z) ∈ V from (hh z hz).symm ▸ hCV hz
  have e : liftSeg hV hC hCV a b ha hb hv hw =
      eqToHom (congrArg FundamentalGroupoid.mk (Subtype.ext hva)) ≫
        segHom h hC hCX hv hw ≫
          eqToHom (congrArg FundamentalGroupoid.mk (Subtype.ext hwb.symm)) := by
    apply (overFunctor f V).map_injective
    have hfun : (f.restrictPreimage V).comp (restrictTo h hCX) = restrictTo H hCV :=
      ContinuousMap.ext fun z => Subtype.ext (hh z.1 z.2)
    have hF : FundamentalGroupoid.map (restrictTo h hCX) ⋙ overFunctor f V =
        FundamentalGroupoid.map (restrictTo H hCV) :=
      (FundamentalGroupoid.map_comp _ _).symm.trans (congrArg FundamentalGroupoid.map hfun)
    have h2 : (overFunctor f V).map (segHom h hC hCX hv hw) =
        eqToHom (congrArg FundamentalGroupoid.mk (Subtype.ext (hh v hv))) ≫
          segHom H hC hCV hv hw ≫
            eqToHom (congrArg FundamentalGroupoid.mk (Subtype.ext (hh w hw)).symm) :=
      Functor.congr_hom hF (convexHom hC hv hw)
    refine (over_liftSeg ..).trans
      (Eq.trans ?_ (map_conj (overFunctor f V) _ _ _ _ h2).symm)
    exact congrArg₂ (· ≫ ·) (map_eq_eqToHom _ hla) (congrArg (segHom H hC hCV hv hw ≫ ·)
      (inv_map_eq_eqToHom _ hlb))
  exact (congrArg (valFunctor (f ⁻¹' V)).map e).trans
    (map_conj (valFunctor (f ⁻¹' V)) (congrArg FundamentalGroupoid.mk (Subtype.ext hva))
      (congrArg FundamentalGroupoid.mk (Subtype.ext hwb.symm)) rfl rfl
      ((val_segHom h hC hCX hv hw).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm))

end

end FactorizationHomology.Bridge

end
