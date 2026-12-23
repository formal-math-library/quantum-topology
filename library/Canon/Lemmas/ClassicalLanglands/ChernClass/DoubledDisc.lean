/-
The formal disc with doubled origin, a derivation and a line bundle on it.
-/
import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The formal disc with doubled origin

Two copies of `Spec k⟦t⟧` glued along `Spec k((t))`: the smallest example of a scheme with a line
bundle whose transition function has a logarithmic derivative with a residue.

## Main definitions

* `ClassicalLanglands.DoubledDisc.space`: the scheme over `k`.
* `ClassicalLanglands.DoubledDisc.derivation`: `d/dt` on the whole scheme.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  DerivedGeometry

namespace ClassicalLanglands.DoubledDisc

variable (k : Type u) [Field k]

/-- The inclusion of the punctured disc in the disc. -/
def inclusion : Spec (CommRingCat.of (LaurentSeries k)) ⟶ Spec (CommRingCat.of (PowerSeries k)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) (LaurentSeries k)))

instance : IsOpenImmersion (inclusion k) :=
  IsOpenImmersion.of_isLocalization (PowerSeries.X : PowerSeries k)

/-- The structure map of the disc. -/
def structureMap : Spec (CommRingCat.of (PowerSeries k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (PowerSeries k)))

/-- The disc with doubled origin. -/
def space : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Y := pushout (inclusion k) (inclusion k))
    (pushout.desc (structureMap k) (structureMap k) rfl)

/-- The two charts. -/
def chart : Bool → (Spec (CommRingCat.of (PowerSeries k)) ⟶ (space k).left)
  | false => pushout.inl (inclusion k) (inclusion k)
  | true => pushout.inr (inclusion k) (inclusion k)

instance (b : Bool) : IsOpenImmersion (chart k b) := by
  cases b
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span (inclusion k) (inclusion k))
      WalkingSpan.left))
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span (inclusion k) (inclusion k))
      WalkingSpan.right))

/-- The charts are maps over `k`. -/
theorem chart_hom (b : Bool) : chart k b ≫ (space k).hom = structureMap k := by
  cases b
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

/-- The punctured disc in the space. -/
def punctured : Spec (CommRingCat.of (LaurentSeries k)) ⟶ (space k).left :=
  inclusion k ≫ chart k false

instance : IsOpenImmersion (punctured k) :=
  inferInstanceAs (IsOpenImmersion (inclusion k ≫ chart k false))

/-- Both charts restrict to the same map on the punctured disc. -/
theorem punctured_eq (b : Bool) : inclusion k ≫ chart k b = punctured k := by
  cases b
  · rfl
  · exact pushout.condition.symm

/-- The chart around either origin, as an affine open. -/
def chartOpen (b : Bool) : (space k).left.affineOpens :=
  ⟨(chart k b).opensRange, isAffineOpen_opensRange _⟩

/-- The overlap of the charts, as an affine open. -/
def overlap : (space k).left.affineOpens :=
  ⟨(punctured k).opensRange, isAffineOpen_opensRange _⟩

/-- The overlap lies in both charts. -/
theorem overlap_le (b : Bool) : (overlap k).1 ≤ (chartOpen k b).1 := by
  rintro x ⟨y, rfl⟩
  exact ⟨inclusion k y, by rw [← punctured_eq k b]; rfl⟩

/-- The origins. -/
def origin (b : Bool) : (space k).left :=
  chart k b (IsLocalRing.closedPoint (PowerSeries k))

/-- An origin lies in its chart. -/
theorem origin_mem (b : Bool) : origin k b ∈ (chartOpen k b).1 :=
  ⟨_, rfl⟩

/-- A point of the disc outside the punctured disc is the closed point. -/
theorem eq_closedPoint {x : Spec (CommRingCat.of (PowerSeries k))}
    (hx : x ∉ Set.range (inclusion k)) : x = IsLocalRing.closedPoint (PowerSeries k) := by
  have hr : Set.range (inclusion k) =
      (PrimeSpectrum.basicOpen (PowerSeries.X : PowerSeries k) :
        Set (PrimeSpectrum (PowerSeries k))) :=
    PrimeSpectrum.localization_away_comap_range (LaurentSeries k) (PowerSeries.X : PowerSeries k)
  rw [hr] at hx
  have hX : (PowerSeries.X : PowerSeries k) ∈ x.asIdeal := not_not.1 hx
  refine PrimeSpectrum.ext ?_
  show x.asIdeal = IsLocalRing.maximalIdeal (PowerSeries k)
  refine le_antisymm (IsLocalRing.le_maximalIdeal x.isPrime.ne_top) ?_
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_le, Set.singleton_subset_iff]
  exact hX

/-- The closed point is outside the punctured disc. -/
theorem closedPoint_notMem : IsLocalRing.closedPoint (PowerSeries k) ∉ Set.range (inclusion k) := by
  have hr : Set.range (inclusion k) =
      (PrimeSpectrum.basicOpen (PowerSeries.X : PowerSeries k) :
        Set (PrimeSpectrum (PowerSeries k))) :=
    PrimeSpectrum.localization_away_comap_range (LaurentSeries k) (PowerSeries.X : PowerSeries k)
  rw [hr]
  refine not_not.2 ?_
  show (PowerSeries.X : PowerSeries k) ∈ IsLocalRing.maximalIdeal (PowerSeries k)
  rw [PowerSeries.maximalIdeal_eq_span_X]
  exact Ideal.mem_span_singleton_self _

/-- A point is an origin or in the overlap. -/
theorem eq_origin_or_mem (x : (space k).left) :
    (∃ b, x = origin k b) ∨ x ∈ (overlap k).1 := by
  obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
    (span (inclusion k) (inclusion k)) x
  have hb : ∃ b z, chart k b z = x := by
    rcases i with _ | (_ | _)
    · refine ⟨false, inclusion k y, ?_⟩
      rw [← hy, ← colimit.w (span (inclusion k) (inclusion k)) WalkingSpan.Hom.fst]
      rfl
    · exact ⟨false, y, hy⟩
    · exact ⟨true, y, hy⟩
  obtain ⟨b, z, rfl⟩ := hb
  by_cases hz : z ∈ Set.range (inclusion k)
  · obtain ⟨w, rfl⟩ := hz
    exact Or.inr ⟨w, by rw [← punctured_eq k b]; rfl⟩
  · exact Or.inl ⟨b, by rw [eq_closedPoint k hz]; rfl⟩

/-- Every point of the overlap is the generic point. -/
theorem overlap_le_of_mem {x : (space k).left} (hx : x ∈ (overlap k).1)
    {V : (space k).left.Opens} (hV : x ∈ V) : (overlap k).1 ≤ V := by
  rintro y ⟨z, rfl⟩
  obtain ⟨w, rfl⟩ := hx
  have : Subsingleton (Spec (CommRingCat.of (LaurentSeries k))) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (LaurentSeries k)))
  rwa [Subsingleton.elim z w]

/-- A chart is the smallest neighbourhood of its origin. -/
theorem chartOpen_le {b : Bool} {V : (space k).left.Opens} (hV : origin k b ∈ V) :
    (chartOpen k b).1 ≤ V := by
  rintro y ⟨z, rfl⟩
  exact (IsLocalRing.specializes_closedPoint z).mem_open
    ((chart k b ⁻¹ᵁ V).2) hV

/-- An origin is only in its own chart. -/
theorem origin_notMem {b c : Bool} (hbc : b ≠ c) : origin k b ∉ (chartOpen k c).1 := by
  rintro ⟨z, hz⟩
  have key : ∀ {i j : WalkingSpan} (y : (span (inclusion k) (inclusion k)).obj i)
      (y' : (span (inclusion k) (inclusion k)).obj j),
      colimit.ι (span (inclusion k) (inclusion k)) i y =
        colimit.ι (span (inclusion k) (inclusion k)) j y' →
      ∃ l fi fj, ∃ (w : (span (inclusion k) (inclusion k)).obj l),
        (span (inclusion k) (inclusion k)).map fi w = y ∧
          (span (inclusion k) (inclusion k)).map fj w = y' :=
    fun y y' h => (Scheme.IsLocallyDirected.ι_eq_ι_iff _).1 h
  cases b <;> cases c <;> try exact hbc rfl
  · obtain ⟨l, fi, fj, w, h1, h2⟩ := key (i := WalkingSpan.right) (j := WalkingSpan.left) z
      (IsLocalRing.closedPoint (PowerSeries k)) hz
    rcases fi with _ | _ <;> rcases fj with _ | _
    exact closedPoint_notMem k ⟨w, h2⟩
  · obtain ⟨l, fi, fj, w, h1, h2⟩ := key (i := WalkingSpan.left) (j := WalkingSpan.right) z
      (IsLocalRing.closedPoint (PowerSeries k)) hz
    rcases fi with _ | _ <;> rcases fj with _ | _
    exact closedPoint_notMem k ⟨w, h2⟩

/-- The origins are outside the overlap. -/
theorem origin_notMem_overlap (b : Bool) : origin k b ∉ (overlap k).1 := fun h =>
  origin_notMem k (show b ≠ !b by cases b <;> simp) (overlap_le k (!b) h)

/-- A chart maps the disc into its range. -/
theorem top_le_preimage_chart (b : Bool) :
    (⊤ : (Spec (CommRingCat.of (PowerSeries k))).Opens) ≤ chart k b ⁻¹ᵁ (chartOpen k b).1 :=
  fun x _ => ⟨x, rfl⟩

/-- The punctured disc maps into every open that contains the overlap. -/
theorem top_le_preimage_punctured {V : (space k).left.Opens} (h : (overlap k).1 ≤ V) :
    (⊤ : (Spec (CommRingCat.of (LaurentSeries k))).Opens) ≤ punctured k ⁻¹ᵁ V :=
  fun x _ => h ⟨x, rfl⟩

/-- Everything maps into the whole space. -/
theorem top_le_preimage_top {Y Z : Scheme.{u}} (f : Y ⟶ Z) : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ ⊤ :=
  fun _ _ => trivial

/-- An open immersion identifies the functions on its range with those on its source. -/
theorem isIso_appLE_top {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsOpenImmersion f]
    (e : ⊤ ≤ f ⁻¹ᵁ f.opensRange) : IsIso (f.appLE f.opensRange ⊤ e) := by
  have := Scheme.Hom.isIso_app f f.opensRange le_rfl
  have h : (⊤ : Y.Opens) = f ⁻¹ᵁ f.opensRange := (top_le_iff.1 e).symm
  rw [Scheme.Hom.appLE, show homOfLE e = eqToHom h from Subsingleton.elim _ _]
  infer_instance

/-- A map of rings read through global functions on the spectra. -/
theorem ΓSpec_appLE {R S : CommRingCat.{u}} (g : R ⟶ S) (e) :
    (Scheme.ΓSpecIso R).inv ≫ (Spec.map g).appLE ⊤ ⊤ e ≫ (Scheme.ΓSpecIso S).hom = g := by
  have h : (Spec.map g).appLE ⊤ ⊤ e = (Spec.map g).appTop := by
    rw [Scheme.Hom.appLE, show (homOfLE e).op = 𝟙 _ from rfl]
    exact (congrArg ((Spec.map g).app ⊤ ≫ ·) ((Spec S).presheaf.map_id _)).trans
      (Category.comp_id _)
  rw [h, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Functions on a chart as power series. -/
def chartFun (b : Bool) : Γ((space k).left, (chartOpen k b).1) →+* PowerSeries k :=
  ((chart k b).appLE (chartOpen k b).1 ⊤ (top_le_preimage_chart k b) ≫
    (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).hom).hom

/-- Functions on an open containing the overlap as Laurent series. -/
def expansion (V : (space k).left.Opens) (h : (overlap k).1 ≤ V) :
    Γ((space k).left, V) →+* LaurentSeries k :=
  ((punctured k).appLE V ⊤ (top_le_preimage_punctured k h) ≫
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentSeries k))).hom).hom

/-- Functions on a chart are exactly the power series. -/
theorem chartFun_bijective (b : Bool) : Function.Bijective (chartFun k b) := by
  have : IsIso ((chart k b).appLE (chartOpen k b).1 ⊤ (top_le_preimage_chart k b)) :=
    isIso_appLE_top (chart k b) _
  exact ConcreteCategory.bijective_of_isIso
    ((chart k b).appLE (chartOpen k b).1 ⊤ (top_le_preimage_chart k b) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).hom)

/-- Functions on the overlap are exactly the Laurent series. -/
theorem expansion_overlap_bijective :
    Function.Bijective (expansion k (overlap k).1 le_rfl) := by
  have : IsIso ((punctured k).appLE (overlap k).1 ⊤ (top_le_preimage_punctured k le_rfl)) :=
    isIso_appLE_top (punctured k) _
  exact ConcreteCategory.bijective_of_isIso
    ((punctured k).appLE (overlap k).1 ⊤ (top_le_preimage_punctured k le_rfl) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (LaurentSeries k))).hom)

/-- Expansion commutes with restriction. -/
theorem expansion_map {V V' : (space k).left.Opens} (h : (overlap k).1 ≤ V') (h' : V' ≤ V)
    (s : Γ((space k).left, V)) :
    expansion k V' h ((space k).left.presheaf.map (homOfLE h').op s) =
      expansion k V (h.trans h') s :=
  congrArg (fun m => (Scheme.ΓSpecIso (CommRingCat.of (LaurentSeries k))).hom.hom (m.hom s))
    ((punctured k).map_appLE (top_le_preimage_punctured k h) (homOfLE h').op)

/-- The expansion on a chart is the power series read as a Laurent series. -/
theorem expansion_chartOpen (b : Bool) (s : Γ((space k).left, (chartOpen k b).1)) :
    expansion k (chartOpen k b).1 (overlap_le k b) s =
      algebraMap (PowerSeries k) (LaurentSeries k) (chartFun k b s) := by
  let g := CommRingCat.ofHom (algebraMap (PowerSeries k) (LaurentSeries k))
  let iR := Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))
  let iK := Scheme.ΓSpecIso (CommRingCat.of (LaurentSeries k))
  have h1 : (chart k b).appLE (chartOpen k b).1 ⊤ (top_le_preimage_chart k b) ≫ iR.hom ≫ g =
      ((chart k b).appLE (chartOpen k b).1 ⊤ (top_le_preimage_chart k b) ≫
        (Spec.map g).appLE ⊤ ⊤ (top_le_preimage_top _)) ≫ iK.hom := by
    rw [Category.assoc]
    refine congrArg ((chart k b).appLE _ ⊤ _ ≫ ·) ?_
    exact ((congrArg (iR.hom ≫ ·) (ΓSpec_appLE g (top_le_preimage_top _))).symm.trans
      (Iso.hom_inv_id_assoc iR _))
  refine Eq.trans ?_ (congrArg (fun m => m.hom s) h1).symm
  rw [Scheme.Hom.appLE_comp_appLE]
  show ((punctured k).appLE _ ⊤ _ ≫ iK.hom).hom s = _
  simp only [← punctured_eq k b]
  rfl

/-- A constant power series is the constant Laurent series. -/
theorem algebraMap_algebraMap (r : k) :
    algebraMap (PowerSeries k) (LaurentSeries k) (algebraMap k (PowerSeries k) r) =
      algebraMap k (LaurentSeries k) r := by
  rw [HahnSeries.algebraMap_apply']
  rfl

section Algebra

attribute [local instance] sectionsAlgebra

/-- A constant function on a chart is a constant power series. -/
theorem chartFun_algebraMap (b : Bool) (r : k) :
    chartFun k b (algebraMap k Γ((space k).left, (chartOpen k b).1) r) =
      algebraMap k (PowerSeries k) r := by
  let g := CommRingCat.ofHom (algebraMap k (PowerSeries k))
  have h := congrArg (fun m => m.hom r) (ΓSpec_appLE g (top_le_preimage_top _))
  refine Eq.trans ?_ h
  show (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (space k).hom.appLE ⊤ _ _) ≫
    (chart k b).appLE _ ⊤ (top_le_preimage_chart k b) ≫ (Scheme.ΓSpecIso _).hom).hom r = _
  simp only [Category.assoc, Scheme.Hom.appLE_comp_appLE_assoc, chart_hom]
  rfl

/-- A constant function expands as a constant. -/
theorem expansion_algebraMap (V : (space k).left.Opens) (h : (overlap k).1 ≤ V) (r : k) :
    expansion k V h (algebraMap k Γ((space k).left, V) r) = algebraMap k (LaurentSeries k) r := by
  let g := CommRingCat.ofHom (algebraMap k (LaurentSeries k))
  have e : punctured k ≫ (space k).hom = Spec.map g := by
    refine (Category.assoc _ _ _).trans ((congrArg (inclusion k ≫ ·) (chart_hom k false)).trans ?_)
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    exact CommRingCat.hom_ext (RingHom.ext fun r => algebraMap_algebraMap k r)
  have h' := congrArg (fun m => m.hom r) (ΓSpec_appLE g (top_le_preimage_top _))
  refine Eq.trans ?_ h'
  show (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (space k).hom.appLE ⊤ _ _) ≫
    (punctured k).appLE _ ⊤ (top_le_preimage_punctured k h) ≫ (Scheme.ΓSpecIso _).hom).hom r = _
  simp only [Category.assoc, Scheme.Hom.appLE_comp_appLE_assoc, e]

end Algebra

end ClassicalLanglands.DoubledDisc
