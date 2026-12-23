import Canon.Lemmas.DerivedGeometry.PerfectStacks.ChartSystem
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineShift
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Sections of an ample line bundle with affine loci

Let `L` have a generator on each chart of a finite cover, in which finitely or infinitely many
sections of `L` on the classical points are given by functions, with loci that are affine among
the classical points and cover them.  Around a classical point with values in a field some product
of a power of such a section with a function on its locus is given on every chart and has an
affine nonvanishing locus, a basic open of one chart.  `AmpleGeneration` deduces generation.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main definitions and results

* `DerivedGeometry.PerfectStacks.AmpleCoordinates`: the coordinates of ample sections.
* `DerivedGeometry.PerfectStacks.AmpleCoordinates.exists_affine_locus`: the sections.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonObj

universe v u r w

namespace DerivedGeometry.PerfectStacks

variable {X : ChartSystem.{r, w}} {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C]

/-- On a chart inside another there is a restriction of structure sheaves, a map of monoids. -/
lemma ChartSystem.Sheaves.exists_restriction (S : X.Sheaves C) (a b : X.Chart)
    (hb : X.pt b ∈ X.points a) :
    ∃ r : S.obj a ⟶ S.obj b, η[S.obj a] ≫ r = η[S.obj b] ∧ IsMonHom r := by
  have := S.isIso_whiskerRight a b hb
  let r : S.obj a ⟶ S.obj b := (ρ_ _).inv ≫ S.obj a ◁ η[S.obj b] ≫
    inv (η[S.obj a] ▷ S.obj b) ≫ (λ_ _).hom
  have hr : η[S.obj a] ≫ r = η[S.obj b] := by
    simp only [r]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, IsIso.hom_inv_id_assoc,
      leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]
  exact ⟨r, hr, (S.isIdempotent a).isMonHom r hr⟩

/-- Coordinates of sections of `L` on the classical points with affine covering loci. -/
structure AmpleCoordinates (S : X.Sheaves C) (L : C) where
  /-- Finitely many charts on which `L` is trivial. -/
  cover : Finset X.Chart
  exists_mem_cover : ∀ y ∈ X.fieldPoints, ∃ a ∈ cover, y ∈ X.points a
  /-- The generator of `L` on a chart. -/
  gen : ∀ a, 𝟙_ C ⟶ L ⊗ S.obj a
  isIso_gen : ∀ a ∈ cover, IsIso (generatorMap (gen a))
  /-- The indices of the sections. -/
  Index : Type w
  /-- The classical points at which a section is invertible. -/
  locus : Index → Set X.Point
  /-- The functions on a locus. -/
  origin : Index → CommRingCat.{r}
  /-- Restriction of the functions on a locus to its points. -/
  resOrigin : ∀ j y, y ∈ locus j → (origin j →+* X.ring y)
  locus_subset : ∀ j, locus j ⊆ X.classical
  /-- The power of `L` of which an index gives a section. -/
  degree : Index → ℕ
  degree_pos : ∀ j, 0 < degree j
  /-- The coordinate of a section on a chart. -/
  coeff : Index → ∀ a, X.ring (X.pt a)
  mem_locus_iff : ∀ j, ∀ a ∈ cover, ∀ y ∈ X.classical, ∀ hy : y ∈ X.points a,
    y ∈ locus j ↔ IsUnit (X.res a y hy (coeff j a))
  exists_mem_locus : ∀ y ∈ X.fieldPoints, ∃ j, y ∈ locus j
  /-- The coordinates on two charts differ on their intersection by the transition of generators. -/
  coeff_compat : ∀ j, ∀ a ∈ cover, ∀ b ∈ cover, ∀ w (ha : X.pt w ∈ X.points a)
    (hb : X.pt w ∈ X.points b) (ra : S.obj a ⟶ S.obj w) (rb : S.obj b ⟶ S.obj w),
    η[S.obj a] ≫ ra = η[S.obj w] → η[S.obj b] ≫ rb = η[S.obj w] → ∀ t : X.ring (X.pt w),
      gen b ≫ L ◁ rb = gen a ≫ L ◁ (ra ≫ mulBy (show 𝟙_ C ⟶ S.obj w from S.sectionsEquiv w t)) →
      X.res a (X.pt w) ha (coeff j a) = t ^ degree j * X.res b (X.pt w) hb (coeff j b)
  /-- Restriction from a locus is compatible with restriction in a chart. -/
  resOrigin_comp : ∀ j a z y (hz : z ∈ X.points a) (hy : y ∈ X.points a) (hzj : z ∈ locus j)
    (hyj : y ∈ locus j) (φ : X.ring z →+* X.ring y),
    φ.comp (X.res a z hz) = X.res a y hy → φ.comp (resOrigin j z hzj) = resOrigin j y hyj
  /-- A chart meets a locus in an open of the spectrum of the locus. -/
  exists_open_locus : ∀ j a, ∃ W : TopologicalSpace.Opens (PrimeSpectrum (origin j)),
    ∀ y (hy : y ∈ locus j),
      y ∈ X.points a ↔ Set.range (PrimeSpectrum.comap (resOrigin j y hy)) ⊆ W

namespace AmpleCoordinates

omit [HasShift C ℤ] in
/-- A map from a ring to a field lands in a basic open when the element maps to a unit. -/
private lemma range_comap_subset {R K : Type*} [CommRing R] [CommRing K] (φ : R →+* K) (h : R)
    (hu : IsUnit (φ h)) :
    Set.range (PrimeSpectrum.comap φ) ⊆ (PrimeSpectrum.basicOpen h : Set _) := by
  rintro _ ⟨q, rfl⟩ hq
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq hu)

variable {S : X.Sheaves C} {L : C} (A : AmpleCoordinates S L)

/-- The chart `o` is where functions `y a` on the charts of the cover, the coordinates of one
section of a positive power `e` of `L`, are invertible, and it is the basic open of `y a₀`. -/
def IsSectionLocus (o : X.Chart) : Prop :=
  ∃ (e : ℕ) (y : ∀ a, X.ring (X.pt a)) (a₀ : X.Chart), 0 < e ∧ a₀ ∈ A.cover ∧
    (∀ x, x ∈ X.points o ↔ ∃ hx : x ∈ X.points a₀, IsUnit (X.res a₀ x hx (y a₀))) ∧
    (∀ a ∈ A.cover, ∀ x ∈ X.fieldPoints, ∀ hx : x ∈ X.points a,
      x ∈ X.points o ↔ IsUnit (X.res a x hx (y a))) ∧
    ∀ a ∈ A.cover, ∀ b ∈ A.cover, ∀ w (ha : X.pt w ∈ X.points a)
      (hb : X.pt w ∈ X.points b) (ra : S.obj a ⟶ S.obj w) (rb : S.obj b ⟶ S.obj w),
      η[S.obj a] ≫ ra = η[S.obj w] → η[S.obj b] ≫ rb = η[S.obj w] → ∀ t : X.ring (X.pt w),
        A.gen b ≫ L ◁ rb =
          A.gen a ≫ L ◁ (ra ≫ mulBy (show 𝟙_ C ⟶ S.obj w from S.sectionsEquiv w t)) →
        X.res a (X.pt w) ha (y a) = t ^ e * X.res b (X.pt w) hb (y b)

/-- **A section with affine locus around a field point.** -/
theorem exists_affine_locus {p : X.Point} (hp : p ∈ X.fieldPoints) :
    ∃ o, p ∈ X.points o ∧ A.IsSectionLocus o := by
  classical
  obtain ⟨j, hpj⟩ := A.exists_mem_locus p hp
  let d := A.degree j
  obtain ⟨a₀, ha₀, hpa⟩ := A.exists_mem_cover p hp
  have := hp.2.nontrivial
  obtain ⟨W, hW⟩ := A.exists_open_locus j a₀
  let q : PrimeSpectrum (A.origin j) := PrimeSpectrum.comap (A.resOrigin j p hpj)
    ⟨⊥, by
      let := hp.2.toField
      exact Ideal.isPrime_bot⟩
  obtain ⟨_, ⟨h, rfl⟩, hqh, hhW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      ((hW p hpj).1 hpa ⟨_, rfl⟩ : q ∈ W) W.isOpen
  have hph : IsUnit (A.resOrigin j p hpj h) := by
    let := hp.2.toField
    exact isUnit_iff_ne_zero.2 fun h0 => hqh (by
      change A.resOrigin j p hpj h ∈ (⊥ : Ideal _)
      exact h0)
  -- the function `h` on the part of a chart in the locus, with denominators cleared
  have hchart : ∀ a ∈ A.cover, ∃ (m : ℕ) (num : X.ring (X.pt a)),
      ∀ x (hx : x ∈ X.points a) (hxj : x ∈ A.locus j),
        X.res a x hx (A.coeff j a) ^ m * A.resOrigin j x hxj h = X.res a x hx num := by
    intro a ha
    let g := A.coeff j a
    obtain ⟨z, hz, ε, hzc, hε⟩ := X.exists_point a (Localization.Away g) (algebraMap _ _)
    have hzj : z ∈ A.locus j := (A.mem_locus_iff j a ha z hzc hz).2 (by
      have hu : IsUnit (ε (X.res a z hz g)) := by
        rw [show ε (X.res a z hz g) = algebraMap _ _ g from RingHom.congr_fun hε g]
        exact IsLocalization.Away.algebraMap_isUnit g
      simpa using hu.map ε.symm.toRingHom)
    obtain ⟨m, num, hnum⟩ : ∃ (m : ℕ) (num : X.ring (X.pt a)),
        ε (A.resOrigin j z hzj h) * algebraMap _ _ g ^ m = algebraMap _ _ num :=
      IsLocalization.Away.surj g _
    refine ⟨m, num, fun x hx hxj => ?_⟩
    have hux : IsUnit (X.res a x hx g) :=
      (A.mem_locus_iff j a ha x (A.locus_subset j hxj) hx).1 hxj
    let φ : X.ring z →+* X.ring x :=
      (IsLocalization.Away.lift g hux).comp (ε : X.ring z →+* Localization.Away g)
    have hφ : φ.comp (X.res a z hz) = X.res a x hx := by
      rw [RingHom.comp_assoc]
      exact (congrArg _ hε).trans (IsLocalization.Away.lift_comp _ _)
    have key := congrArg (IsLocalization.Away.lift g hux) hnum
    rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at key
    rw [mul_comm, ← key, ← RingHom.congr_fun (A.resOrigin_comp j a z x hz hx hzj hxj φ hφ) h]
    rfl
  choose m num hnum using hchart
  let M := ∑ a ∈ A.cover.attach, m a.1 a.2
  let num' : ∀ a, X.ring (X.pt a) := fun a =>
    if ha : a ∈ A.cover then A.coeff j a ^ (M - m a ha) * num a ha else 0
  have hnum' : ∀ a ∈ A.cover, ∀ x (hx : x ∈ X.points a) (hxj : x ∈ A.locus j),
      X.res a x hx (A.coeff j a) ^ M * A.resOrigin j x hxj h = X.res a x hx (num' a) := by
    intro a ha x hx hxj
    have hm : m a ha ≤ M := Finset.single_le_sum (f := fun a : {a // a ∈ A.cover} => m a.1 a.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨a, ha⟩)
    simp only [num', dif_pos ha, map_mul, map_pow, ← hnum a ha x hx hxj]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  -- on overlaps the numerators agree up to a power of the coordinate
  have hglue : ∀ a b : {a // a ∈ A.cover}, ∀ w (hwa : X.pt w ∈ X.points a.1)
      (hwb : X.pt w ∈ X.points b.1) (s : X.ring (X.pt w)),
      X.res a.1 (X.pt w) hwa (A.coeff j a.1) = s * X.res b.1 (X.pt w) hwb (A.coeff j b.1) →
      ∃ n : ℕ, X.res b.1 (X.pt w) hwb (A.coeff j b.1) ^ n * s ^ (n + 1) *
        (X.res a.1 (X.pt w) hwa (num' a.1) -
          s ^ M * X.res b.1 (X.pt w) hwb (num' b.1)) = 0 := by
    intro a b w hwa hwb s hs
    let G := X.res b.1 (X.pt w) hwb (A.coeff j b.1)
    obtain ⟨z, hz, ε, hzc, hε⟩ := X.exists_point w (Localization.Away (G * s)) (algebraMap _ _)
    obtain ⟨hza, hresa⟩ := X.res_trans a.1 w z hwa hz
    obtain ⟨hzb, hresb⟩ := X.res_trans b.1 w z hwb hz
    have hu : IsUnit (X.res w z hz (G * s)) := by
      have h' : IsUnit (ε (X.res w z hz (G * s))) := by
        rw [show ε (X.res w z hz (G * s)) = algebraMap _ _ (G * s) from RingHom.congr_fun hε _]
        exact IsLocalization.Away.algebraMap_isUnit _
      simpa using h'.map ε.symm.toRingHom
    rw [map_mul, IsUnit.mul_iff] at hu
    have hzbu : IsUnit (X.res b.1 z hzb (A.coeff j b.1)) := by
      rw [← hresb]; exact hu.1
    have hzj : z ∈ A.locus j := (A.mem_locus_iff j b.1 b.2 z hzc hzb).2 hzbu
    have e₁ : X.res w z hz (X.res a.1 (X.pt w) hwa (num' a.1)) =
        X.res w z hz (s ^ M * X.res b.1 (X.pt w) hwb (num' b.1)) := by
      rw [map_mul, map_pow, ← RingHom.comp_apply, ← RingHom.comp_apply (X.res w z hz), hresa,
        hresb, ← hnum' a.1 a.2 z hza hzj, ← hnum' b.1 b.2 z hzb hzj, ← hresa, ← hresb]
      simp only [RingHom.comp_apply, hs, map_mul, mul_pow]
      ring
    have e₂ := congrArg ε (sub_eq_zero.2 e₁)
    rw [← map_sub, map_zero, show ε (X.res w z hz _) = algebraMap _ _ _ from RingHom.congr_fun hε _]
      at e₂
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (G * s))
      (Localization.Away (G * s)) _).1 e₂
    refine ⟨n, ?_⟩
    rw [pow_succ, ← mul_assoc, ← mul_pow, mul_right_comm, hn, zero_mul]
  have hw : ∀ a b : {a // a ∈ A.cover}, ∃ w, X.points w = X.points a.1 ∩ X.points b.1 :=
    fun a b => X.exists_inter _ _
  choose w hw using hw
  have hwa : ∀ a b, X.pt (w a b) ∈ X.points a.1 := fun a b => (hw a b ▸ X.pt_mem (w a b)).1
  have hwb : ∀ a b, X.pt (w a b) ∈ X.points b.1 := fun a b => (hw a b ▸ X.pt_mem (w a b)).2
  have htrans : ∀ a b, ∃ (s : X.ring (X.pt (w a b))) (ra : S.obj a.1 ⟶ S.obj (w a b))
      (rb : S.obj b.1 ⟶ S.obj (w a b)), η ≫ ra = η ∧ η ≫ rb = η ∧
      A.gen b.1 ≫ L ◁ rb =
        A.gen a.1 ≫ L ◁ (ra ≫ mulBy (show 𝟙_ C ⟶ _ from S.sectionsEquiv (w a b) s)) :=
    fun a b => by
      obtain ⟨ra, hra, _⟩ := S.exists_restriction a.1 (w a b) (hwa a b)
      obtain ⟨rb, hrb, _⟩ := S.exists_restriction b.1 (w a b) (hwb a b)
      have := A.isIso_gen a.1 a.2
      obtain ⟨s, hs⟩ := exists_transition (S.isIdempotent a.1) (S.isIdempotent (w a b))
        (A.gen a.1) ra hra (S.isIso_whiskerRight a.1 _ (hwa a b)) (A.gen b.1 ≫ L ◁ rb)
      refine ⟨(S.sectionsEquiv _).symm s, ra, rb, hra, hrb, ?_⟩
      exact hs.trans (congrArg (fun q : 𝟙_ C ⟶ _ => A.gen a.1 ≫ L ◁ (ra ≫ mulBy q))
        ((S.sectionsEquiv (w a b)).apply_symm_apply s).symm)
  choose s ra rb hra hrb hs using htrans
  have hpow : ∀ a b, ∃ n : ℕ, _ := fun a b =>
    hglue a b (w a b) (hwa a b) (hwb a b) (s a b ^ d)
      (A.coeff_compat j a.1 a.2 b.1 b.2 (w a b) (hwa a b) (hwb a b) (ra a b) (rb a b) (hra a b)
        (hrb a b) (s a b) (hs a b))
  choose n hn using hpow
  let N := (∑ a, ∑ b, n a b) + 1
  let y : ∀ a, X.ring (X.pt a) := fun a => A.coeff j a ^ N * num' a
  have hyunit : ∀ a ∈ A.cover, ∀ x ∈ X.fieldPoints, ∀ hx : x ∈ X.points a,
      IsUnit (X.res a x hx (y a)) ↔ ∃ hxj : x ∈ A.locus j, IsUnit (A.resOrigin j x hxj h) := by
    intro a ha x hxf hx
    simp only [y, map_mul, map_pow, IsUnit.mul_iff]
    refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun ⟨hxj, h₂⟩ => ?_⟩
    · have hg := (isUnit_pow_iff (Nat.succ_ne_zero _)).1 h₁
      have hxj := (A.mem_locus_iff j a ha x hxf.1 hx).2 hg
      rw [← hnum' a ha x hx hxj, IsUnit.mul_iff] at h₂
      exact ⟨hxj, h₂.2⟩
    · have hg := (A.mem_locus_iff j a ha x hxf.1 hx).1 hxj
      exact ⟨hg.pow _, by rw [← hnum' a ha x hx hxj]; exact (hg.pow _).mul h₂⟩
  obtain ⟨o, ho⟩ := X.exists_basic a₀ (y a₀)
  refine ⟨o, (ho p).2 ⟨hpa, (hyunit a₀ ha₀ p hp hpa).2 ⟨hpj, hph⟩⟩, d * (N + M), y, a₀,
    Nat.mul_pos (A.degree_pos j) (Nat.add_pos_left (Nat.succ_pos _) _), ha₀, ho,
    fun a ha x hxf hx => ⟨fun hxo => ?_, fun hu => ?_⟩, ?_⟩
  · obtain ⟨hx₀, hu⟩ := (ho x).1 hxo
    exact (hyunit a ha x hxf hx).2 ((hyunit a₀ ha₀ x hxf hx₀).1 hu)
  · obtain ⟨hxj, hxh⟩ := (hyunit a ha x hxf hx).1 hu
    have hx₀ : x ∈ X.points a₀ := (hW x hxj).2 ((range_comap_subset _ h hxh).trans hhW)
    exact (ho x).2 ⟨hx₀, (hyunit a₀ ha₀ x hxf hx₀).2 ⟨hxj, hxh⟩⟩
  intro a ha b hb w' ha' hb' ra' rb' hra' hrb' t ht
  -- compare with the chosen intersection
  let a' : {a // a ∈ A.cover} := ⟨a, ha⟩
  let b' : {a // a ∈ A.cover} := ⟨b, hb⟩
  have hmem : X.pt w' ∈ X.points (w a' b') := by rw [hw a' b']; exact ⟨ha', hb'⟩
  obtain ⟨_, hca⟩ := X.res_trans a (w a' b') (X.pt w') (hwa a' b') hmem
  obtain ⟨_, hcb⟩ := X.res_trans b (w a' b') (X.pt w') (hwb a' b') hmem
  obtain ⟨r, hr, _⟩ := S.exists_restriction (w a' b') w' hmem
  have ht' : t = X.res (w a' b') (X.pt w') hmem (s a' b') := by
    have hra₂ : ra' = ra a' b' ≫ r :=
      restriction_ext (S.isIdempotent a) (S.isIso_whiskerRight a w' ha')
        (hra'.trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) (hra a' b')).trans hr)).symm)
    have hrb₂ : rb' = rb a' b' ≫ r :=
      restriction_ext (S.isIdempotent b) (S.isIso_whiskerRight b w' hb')
        (hrb'.trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) (hrb a' b')).trans hr)).symm)
    apply (S.sectionsEquiv w').injective
    have := A.isIso_gen a ha
    refine transition_unique (S.isIdempotent a) (S.isIdempotent w') (A.gen a) ra' hra'
      (S.isIso_whiskerRight a _ ha') ?_
    rw [← ht, hrb₂, hra₂, MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hs a' b',
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      mulBy_comp, S.sectionsEquiv_comp _ _ hmem r hr]
  have hn' : n a' b' + 1 ≤ N :=
    Nat.succ_le_succ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b')).trans
      (Finset.single_le_sum (f := fun a => ∑ b, n a b) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a')))
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hn'
  have hgj := A.coeff_compat j a ha b hb _ (hwa a' b') (hwb a' b') (ra a' b') (rb a' b')
    (hra a' b') (hrb a' b') (s a' b') (hs a' b')
  have key : X.res a (X.pt (w a' b')) (hwa a' b') (y a) =
      s a' b' ^ (d * (N + M)) * X.res b (X.pt (w a' b')) (hwb a' b') (y b) := by
    simp only [y, map_mul, map_pow, hgj, pow_mul]
    simp only [d, hc]
    have h' := hn a' b'
    linear_combination (X.res b (X.pt (w a' b')) (hwb a' b') (A.coeff j b) ^ (c + 1) *
      (s a' b' ^ A.degree j) ^ c) * h'
  rw [← hca, ← hcb, RingHom.comp_apply, RingHom.comp_apply, key, map_mul, map_pow, ht']

end AmpleCoordinates

end DerivedGeometry.PerfectStacks
