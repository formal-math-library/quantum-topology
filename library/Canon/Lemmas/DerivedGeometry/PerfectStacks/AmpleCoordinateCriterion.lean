import Canon.Lemmas.DerivedGeometry.PerfectStacks.AmpleCoordinates
import Canon.Lemmas.DerivedGeometry.PerfectStacks.UnitPowers

/-!
# Coordinates of sections from their values at the classical points

Let `R : C ⥤ K` be restriction to the classical points and let `E y` evaluate at each of them,
monoidal functors, with scalars the functions at the point.  On a chart with a generator `g` a
section `σ` of a power of `L` over the classical points is a multiple of the power of `g` at the
classical point over the functions of the chart, and then, as values are determined there, at
every classical point of the chart.  These multiples are coordinates of `σ`.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.nonempty_ampleCoordinates_of_values`: the coordinates.
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal
open scoped MonObj

universe v u v₁ u₁ v₂ u₂ r w

namespace DerivedGeometry.PerfectStacks

variable {X : ChartSystem.{r, w}} {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C]
  {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K] (R : C ⥤ K) [R.Monoidal]
  {D : X.classical → Type u₂} [instD : ∀ y, Category.{v₂} (D y)]
  [instM : ∀ y, MonoidalCategory (D y)] (E : ∀ y, K ⥤ D y) [instE : ∀ y, (E y).Monoidal]

omit [Preadditive C] [HasShift C ℤ] [MonoidalPreadditive C] [SymmetricCategory C] in
/-- Acting on the unit gives the section back. -/
private lemma one_mulBy {P : C} [MonObj P] (z : 𝟙_ C ⟶ P) : η[P] ≫ mulBy z = z := by
  rw [mulBy, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonObj.mul_one,
    rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

omit [Preadditive C] [HasShift C ℤ] [MonoidalPreadditive C] [SymmetricCategory C] in
/-- The section of a generator map at the unit. -/
private lemma one_generatorMap {L U : C} [MonObj U] (g : 𝟙_ C ⟶ L ⊗ U) :
    η[U] ≫ generatorMap g = g := by
  rw [generatorMap, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.mul_one]
  rw [← rightUnitor_tensor_hom, rightUnitor_naturality, ← unitors_equal,
    Iso.inv_hom_id_assoc]

/-- Multiples of a map out of the unit are multiples after tensoring. -/
private lemma smul_whiskerLeft {T : Type u₂} [Category.{v₂} T] [MonoidalCategory T] {M N : T}
    (gv : 𝟙_ T ⟶ M) (s : 𝟙_ T ⟶ 𝟙_ T) (h : M ⊗ 𝟙_ T ⟶ N) :
    gv ≫ (ρ_ M).inv ≫ M ◁ s ≫ h = s ≫ gv ≫ (ρ_ M).inv ≫ h := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← unitors_inv_equal,
    ← leftUnitor_inv_naturality_assoc, unitors_inv_equal, ← rightUnitor_inv_naturality_assoc]

variable {S : X.Sheaves C}

/-- **Coordinates from values at the classical points.** -/
theorem nonempty_ampleCoordinates_of_values {L : C}
    (scalar : ∀ y : X.classical, X.ring y.1 ≃* End (𝟙_ (D y)))
    (hunit : ∀ a (y : X.classical), y.1 ∈ X.points a → IsIso ((R ⋙ E y).map η[S.obj a]))
    (hscalar : ∀ a (y : X.classical) (hy : y.1 ∈ X.points a) (t : X.ring (X.pt a)),
      valueAt (R ⋙ E y) (show 𝟙_ C ⟶ S.obj a from S.sectionsEquiv a t) =
        (show 𝟙_ (D y) ⟶ 𝟙_ (D y) from scalar y (X.res a y.1 hy t)) ≫
          valueAt (R ⋙ E y) η[S.obj a])
    (hdet : ∀ a (z y : X.classical) (hz : z.1 ∈ X.points a),
      Function.Bijective (X.res a z.1 hz) → y.1 ∈ X.points a →
        ∀ {P Q : K} (f g : P ⟶ Q), (E z).map f = (E z).map g → (E y).map f = (E y).map g)
    (cover : Finset X.Chart) (hcover : ∀ y ∈ X.fieldPoints, ∃ a ∈ cover, y ∈ X.points a)
    (gen : ∀ a, 𝟙_ C ⟶ L ⊗ S.obj a) (hgen : ∀ a ∈ cover, IsIso (generatorMap (gen a)))
    {J : Type w} (degree : J → ℕ) (hdegree : ∀ j, 0 < degree j)
    (σ : ∀ j, 𝟙_ K ⟶ linePower (R.obj L) (degree j))
    (locus : J → Set X.Point)
    (hlocus : ∀ j y, y ∈ locus j ↔ ∃ hy : y ∈ X.classical, IsIso ((E ⟨y, hy⟩).map (σ j)))
    (hfield : ∀ y ∈ X.fieldPoints, ∃ j, y ∈ locus j)
    (origin : J → CommRingCat.{r}) (resOrigin : ∀ j y, y ∈ locus j → (origin j →+* X.ring y))
    (hcomp : ∀ j a z y (hz : z ∈ X.points a) (hy : y ∈ X.points a) (hzj : z ∈ locus j)
      (hyj : y ∈ locus j) (φ : X.ring z →+* X.ring y),
      φ.comp (X.res a z hz) = X.res a y hy → φ.comp (resOrigin j z hzj) = resOrigin j y hyj)
    (hopen : ∀ j a, ∃ W : TopologicalSpace.Opens (PrimeSpectrum (origin j)),
      ∀ y (hy : y ∈ locus j),
        y ∈ X.points a ↔ Set.range (PrimeSpectrum.comap (resOrigin j y hy)) ⊆ W) :
    Nonempty (AmpleCoordinates S L) := by
  classical
  let G := fun y : X.classical => R ⋙ E y
  let j₀ : ∀ a, L ⟶ L ⊗ S.obj a := fun a => (ρ_ L).inv ≫ L ◁ η[S.obj a]
  have hu : ∀ a (y : X.classical), y.1 ∈ X.points a → IsIso (valueAt (G y) η[S.obj a]) :=
    fun a y hy => by
      have := hunit a y hy
      exact IsIso.comp_isIso
  have hj : ∀ a (y : X.classical), y.1 ∈ X.points a → IsIso ((G y).map (j₀ a)) := fun a y hy => by
    have := hunit a y hy
    simp only [j₀, Functor.map_comp, Functor.Monoidal.map_whiskerLeft]
    infer_instance
  -- the value of the generator
  let gv : ∀ a (y : X.classical), y.1 ∈ X.points a → (𝟙_ (D y) ⟶ (G y).obj L) := fun a y hy =>
    haveI := hj a y hy
    valueAt (G y) (gen a) ≫ inv ((G y).map (j₀ a))
  have hgv : ∀ a ∈ cover, ∀ (y : X.classical) (hy : y.1 ∈ X.points a), IsIso (gv a y hy) := by
    intro a ha y hy
    have := hj a y hy
    have := hu a y hy
    have := hgen a ha
    have h : valueAt (G y) (gen a) =
        valueAt (G y) η[S.obj a] ≫ (G y).map (generatorMap (gen a)) := by
      conv_lhs => rw [← one_generatorMap (gen a)]
      rw [valueAt, valueAt, Functor.map_comp, Category.assoc]
    simp only [gv, h]
    infer_instance
  have hgvj : ∀ a (y : X.classical) (hy : y.1 ∈ X.points a),
      gv a y hy ≫ (G y).map (j₀ a) = valueAt (G y) (gen a) := fun a y hy => by
    simp [gv]
  let Φ := fun (y : X.classical) (M : K) n => linePowerIso (E y) M n
  let σD : ∀ (j : J) (y : X.classical), 𝟙_ (D y) ⟶ linePower ((G y).obj L) (degree j) :=
    fun j y => valueAt (E y) (σ j) ≫ (Φ y (R.obj L) _).hom
  -- the classical point over the functions of a chart
  have hzero : ∀ a, ∃ (y : X.classical) (hy : y.1 ∈ X.points a),
      Function.Bijective (X.res a y.1 hy) := fun a => by
    obtain ⟨y, hy, e, hc, he⟩ := X.exists_point a (X.ring (X.pt a)) (RingHom.id _)
    refine ⟨⟨y, hc⟩, hy, ?_⟩
    have : X.res a y hy = e.symm.toRingHom := RingHom.ext fun t =>
      e.injective ((RingHom.congr_fun he t).trans (e.apply_symm_apply t).symm)
    rw [this]
    exact e.symm.bijective
  choose z hz hzb using hzero
  have hcoeff : ∀ j a, ∃ c : X.ring (X.pt a), a ∈ cover → ∀ (y : X.classical)
      (hy : y.1 ∈ X.points a), σD j y =
        (show 𝟙_ (D y) ⟶ 𝟙_ (D y) from scalar y (X.res a y.1 hy c)) ≫
          unitPower (gv a y hy) (degree j) := by
    intro j a
    by_cases ha : a ∈ cover
    swap
    · exact ⟨1, fun h => absurd h ha⟩
    have := hgv a ha (z a) (hz a)
    obtain ⟨s, hs⟩ := exists_eq_smul (unitPower (gv a (z a) (hz a)) (degree j)) (σD j (z a))
    obtain ⟨c', rfl⟩ := (scalar (z a)).surjective s
    obtain ⟨c, rfl⟩ := (hzb a).2 c'
    refine ⟨c, fun _ y hy => ?_⟩
    let n := degree j
    let uK : 𝟙_ K ⟶ R.obj (S.obj a) := valueAt R η[S.obj a]
    let cK : 𝟙_ K ⟶ R.obj (S.obj a) :=
      valueAt R (show 𝟙_ C ⟶ S.obj a from S.sectionsEquiv a c)
    let f := (λ_ (𝟙_ K)).inv ≫ (uK ⊗ₘ (σ j ≫ linePowerMap (R.map (j₀ a)) n))
    let g := (λ_ (𝟙_ K)).inv ≫ (cK ⊗ₘ unitPower (valueAt R (gen a)) n)
    have hG : ∀ (y : X.classical) {M : C} (x : 𝟙_ C ⟶ M),
        valueAt (E y) (valueAt R x) = valueAt (G y) x := fun y M x => by
      simp [valueAt, G]
    have hf : ∀ (y : X.classical), y.1 ∈ X.points a →
        valueAt (E y) f ≫ Functor.OplaxMonoidal.δ (E y) _ _ ≫
            _ ◁ (Φ y (R.obj (L ⊗ S.obj a)) n).hom =
          (λ_ (𝟙_ (D y))).inv ≫ (valueAt (G y) η[S.obj a] ⊗ₘ
            (σD j y ≫ linePowerMap ((G y).map (j₀ a)) n)) := fun y hy => by
      rw [← Category.assoc, valueAt_tensor, Category.assoc, tensorHom_def, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, ← tensorHom_def, hG]
      congr 2
      simp only [valueAt, Functor.map_comp, Category.assoc, σD, Φ, n]
      rw [map_linePowerMap]
      rfl
    have hg : ∀ (y : X.classical) (hy : y.1 ∈ X.points a),
        valueAt (E y) g ≫ Functor.OplaxMonoidal.δ (E y) _ _ ≫
            _ ◁ (Φ y (R.obj (L ⊗ S.obj a)) n).hom =
          (λ_ (𝟙_ (D y))).inv ≫ (valueAt (G y) η[S.obj a] ⊗ₘ
            (((show 𝟙_ (D y) ⟶ 𝟙_ (D y) from scalar y (X.res a y.1 hy c)) ≫
              unitPower (gv a y hy) n) ≫ linePowerMap ((G y).map (j₀ a)) n)) := fun y hy => by
      rw [← Category.assoc, valueAt_tensor, Category.assoc, tensorHom_def, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, ← tensorHom_def, valueAt_unitPower, hG, hG,
        hscalar a y hy c, Category.assoc, ← unitPower_comp, hgvj a y hy]
      conv_lhs => rw [← Category.id_comp (unitPower (valueAt (G y) (gen a)) n)]
      conv_rhs => rw [← Category.id_comp (valueAt (G y) η[S.obj a])]
      rw [unit_tensor_smul, unit_tensor_smul, Category.id_comp, Category.id_comp]
    have key : (E (z a)).map f = (E (z a)).map g := by
      have h := (hf (z a) (hz a)).trans (Eq.trans (by rw [hs]) (hg (z a) (hz a)).symm)
      rwa [cancel_mono, cancel_epi] at h
    have h := hdet a (z a) y (hz a) (hzb a) hy f g key
    have h' : valueAt (E y) f = valueAt (E y) g := congrArg (ε (E y) ≫ ·) h
    have := hu a y hy
    have := hj a y hy
    refine (cancel_mono (linePowerMap ((G y).map (j₀ a)) n)).1
      (unit_tensor_injective (valueAt (G y) η[S.obj a]) ?_)
    rw [← hf y hy, ← hg y hy, h']
  choose coeff hcoeff using hcoeff
  refine ⟨{
    cover := cover
    exists_mem_cover := hcover
    gen := gen
    isIso_gen := hgen
    Index := J
    locus := locus
    origin := origin
    resOrigin := resOrigin
    locus_subset := fun j y hy => ((hlocus j y).1 hy).1
    degree := degree
    degree_pos := hdegree
    coeff := coeff
    mem_locus_iff := fun j a ha y hyc hy => ?_
    exists_mem_locus := hfield
    coeff_compat := fun j a ha b hb w hwa hwb ra rb hra hrb t ht => ?_
    resOrigin_comp := hcomp
    exists_open_locus := hopen }⟩
  · let y' : X.classical := ⟨y, hyc⟩
    have := hgv a ha y' hy
    rw [hlocus, ← MulEquiv.isUnit_map (scalar y'), isUnit_iff_isIso]
    have e := hcoeff j a ha y' hy
    simp only [σD] at e
    refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨hyc, ?_⟩⟩
    · have : IsIso ((show 𝟙_ (D y') ⟶ 𝟙_ (D y') from scalar y' (X.res a y hy (coeff j a))) ≫
          unitPower (gv a y' hy) (degree j)) := e ▸ inferInstance
      exact IsIso.of_isIso_comp_right _ (unitPower (gv a y' hy) (degree j))
    · have : IsIso (valueAt (E y') (σ j) ≫ (Φ y' (R.obj L) (degree j)).hom) := by
        rw [e]
        infer_instance
      have := IsIso.of_isIso_comp_right (valueAt (E y') (σ j)) (Φ y' (R.obj L) (degree j)).hom
      exact IsIso.of_isIso_comp_left (ε (E y')) _
  · let y := z w
    obtain ⟨hya, hca⟩ := X.res_trans a w y.1 hwa (hz w)
    obtain ⟨hyb, hcb⟩ := X.res_trans b w y.1 hwb (hz w)
    let s : 𝟙_ (D y) ⟶ 𝟙_ (D y) := scalar y (X.res w y.1 (hz w) t)
    have := hj w y (hz w)
    have := hgv a ha y hya
    have hmap : ∀ {W : C} (x : 𝟙_ C ⟶ W), (G y).map ((ρ_ L).inv ≫ L ◁ x) =
        (ρ_ ((G y).obj L)).inv ≫ (G y).obj L ◁ valueAt (G y) x ≫
          Functor.LaxMonoidal.μ (G y) L W := fun {W} x => by
      rw [valueAt, MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.map_comp,
        Functor.LaxMonoidal.μ_natural_right, Functor.LaxMonoidal.right_unitality_inv_assoc]
    -- the transition of the generators
    have hmove : ∀ a' (hya' : y.1 ∈ X.points a') (r' : S.obj a' ⟶ S.obj w),
        η[S.obj a'] ≫ r' = η[S.obj w] → (G y).map (j₀ a') ≫ (G y).map (L ◁ r') =
          (G y).map (j₀ w) := fun a' _ r' hr => by
      rw [← Functor.map_comp]
      simp only [j₀, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hr]
    have hmul : (G y).map (j₀ w) ≫
        (G y).map (L ◁ mulBy (show 𝟙_ C ⟶ S.obj w from S.sectionsEquiv w t)) =
          (ρ_ ((G y).obj L)).inv ≫ (G y).obj L ◁ (s ≫ valueAt (G y) η[S.obj w]) ≫
            Functor.LaxMonoidal.μ (G y) L (S.obj w) := by
      rw [← hscalar w y (hz w) t, ← Functor.map_comp, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, one_mulBy, hmap]
    have hjw : (G y).map (j₀ w) = (ρ_ ((G y).obj L)).inv ≫
        (G y).obj L ◁ valueAt (G y) η[S.obj w] ≫ Functor.LaxMonoidal.μ (G y) L (S.obj w) :=
      hmap _
    have hgv' : gv b y hyb = s ≫ gv a y hya := by
      rw [← cancel_mono ((G y).map (j₀ w))]
      have e := congrArg (valueAt (G y)) ht
      simp only [valueAt, MonoidalCategory.whiskerLeft_comp, Functor.map_comp] at e
      simp only [← Category.assoc] at e
      rw [show ε (G y) ≫ (G y).map (gen b) = _ from (hgvj b y hyb).symm,
        show ε (G y) ≫ (G y).map (gen a) = _ from (hgvj a y hya).symm] at e
      simp only [Category.assoc] at e
      rw [hmove b hyb rb hrb, reassoc_of% (hmove a hya ra hra)] at e
      rw [e, hmul, hjw, MonoidalCategory.whiskerLeft_comp]
      have h := smul_whiskerLeft (gv a y hya) s
        ((G y).obj L ◁ valueAt (G y) η[S.obj w] ≫ Functor.LaxMonoidal.μ (G y) L (S.obj w))
      simp only [Category.assoc, gv] at h ⊢
      exact h
    apply (hzb w).1
    rw [map_mul, map_pow, ← RingHom.comp_apply, ← RingHom.comp_apply (X.res w y.1 (hz w)),
      hca, hcb]
    apply (scalar y).injective
    rw [map_mul, map_pow]
    have e := (hcoeff j a ha y hya).symm.trans (hcoeff j b hb y hyb)
    rw [hgv', show s ≫ gv a y hya = (show End (𝟙_ (D y)) from s) ≫ gv a y hya from rfl,
      unitPower_smul, ← Category.assoc, cancel_mono] at e
    exact e

end DerivedGeometry.PerfectStacks
