import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteLoci
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Basic opens of an affine open

Let `P` be the points of an affine open of a prestack, corepresented by a point `c` over a
discrete algebra, and `r` an element of that algebra.  The points of `P` where `r` is invertible
form an affine open: the push of `c` along a universal inversion of `r` corepresents it, and
around each field-valued point in it there is a basic open inside it.

## Main results

* `DerivedGeometry.elementOpen`, `DerivedGeometry.exists_isStronglyInitial_elementOpen`.
* `DerivedGeometry.exists_apply_ne_zero_of_mem_elementOpen`: openness at a prime.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace InfinityCat

/-- An edge between vertices of a full simplicial subset lifts to it. -/
def fullSubcomplexEdge {X : SSet.{u}} {P : Set (X _⦋0⦌)}
    {a b : (fullSubcomplex X P : SSet.{u}) _⦋0⦌} (e : SSet.Edge a.1 b.1) : SSet.Edge a b :=
  SSet.Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 a.2)
    ((vertex_mem_fullSubcomplex_iff _).1 b.2)⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)

/-- A strongly initial vertex of a full subset of a full subset is one of the smaller subset. -/
theorem IsStronglyInitial.of_nested {X : SSet.{u}} {P P' : Set (X _⦋0⦌)}
    {U : Set ((fullSubcomplex X P : SSet.{u}) _⦋0⦌)} (hU : ∀ w, w ∈ U ↔ w.1 ∈ P')
    (hP' : P' ⊆ P) {v : (fullSubcomplex (fullSubcomplex X P : SSet.{u}) U : SSet.{u}) _⦋0⦌}
    (hv : IsStronglyInitial v) (h : v.1.1 ∈ (fullSubcomplex X P').obj (op ⦋0⦌)) :
    IsStronglyInitial (X := (fullSubcomplex X P' : SSet.{u})) ⟨v.1.1, h⟩ := by
  intro n σ hσ
  have hle : ∀ y, (σ ≫ (fullSubcomplex X P').ι).app _ y ∈ P' := fun y ↦
    (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ y).2
  let σ₁ := Subcomplex.lift (σ ≫ (fullSubcomplex X P').ι)
    (range_le_fullSubcomplex (P := P) _ fun y ↦ hP' (hle y))
  let σ₂ := Subcomplex.lift σ₁ (range_le_fullSubcomplex (P := U) _ fun y ↦ (hU _).2 (hle y))
  have h0 : (σ.app _ (boundaryVertex n 0)).1 = v.1.1 := congrArg Subtype.val hσ
  obtain ⟨τ, hτ⟩ := hv n σ₂ (Subtype.ext (Subtype.ext h0))
  refine ⟨Subcomplex.lift (τ ≫ (fullSubcomplex _ U).ι ≫ (fullSubcomplex X P).ι)
    (range_le_fullSubcomplex (P := P') _ fun y ↦
      (hU _).1 ((vertex_mem_fullSubcomplex_iff _).1 (τ.app _ y).2)),
    (cancel_mono (fullSubcomplex X P').ι).1 ?_⟩
  rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, hτ, ← Category.assoc,
    Subcomplex.lift_ι, Subcomplex.lift_ι]

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A unit pushed along a map is a unit. -/
private theorem isUnit_of_comp_eq {A B C : CommAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (e : f ≫ g = h) {r : A} (hu : IsUnit (f.hom r)) : IsUnit (h.hom r) := by
  subst e
  exact hu.map g.hom

/-- A basic open that contains the kernel of a map to a field has its element sent to a nonzero
one. -/
private theorem apply_ne_zero_of_mem_basicOpen {A B K : CommAlgCat.{u} k} (f : A ⟶ B) (κ : B ≅ K)
    (q : PrimeSpectrum K) {e : A}
    (h : PrimeSpectrum.comap f.hom.toRingHom (PrimeSpectrum.comap κ.hom.hom.toRingHom q) ∈
      (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A))) : κ.hom.hom (f.hom e) ≠ 0 :=
  fun he ↦ h (show κ.hom.hom (f.hom e) ∈ q.asIdeal from he.symm ▸ q.asIdeal.zero_mem)

/-- An element with unit image avoids the primes pulled back along the map. -/
private theorem not_mem_of_isUnit {A B K : CommAlgCat.{u} k} (f : A ⟶ B) (κ : B ≅ K)
    (Q : PrimeSpectrum B) {e : A} (h : IsUnit (κ.hom.hom (f.hom e))) :
    PrimeSpectrum.comap f.hom.toRingHom Q ∈
      (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) :=
  fun he ↦ Q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ he ((isUnit_hom_iff κ _).1 h))

/-- Equal maps send an element to units together. -/
private theorem isUnit_of_hom_eq {A B : CommAlgCat.{u} k} {f g : A ⟶ B} (e : f = g) {r : A}
    (h : IsUnit (g.hom r)) : IsUnit (f.hom r) :=
  e ▸ h

/-- A fraction has unit image exactly when its numerator has, where the denominator has. -/
private theorem isUnit_apply_iff {L R K : CommAlgCat.{u} k} (φ : L ⟶ K) (ι : R → L) (f : R ⟶ K)
    (hφ : ∀ v, φ.hom (ι v) = f.hom v) {v : L} {e num : R} {m : ℕ} (h : v * ι (e ^ m) = ι num)
    (he : IsUnit (f.hom e)) : IsUnit (φ.hom v) ↔ IsUnit (f.hom num) := by
  rw [← hφ num, ← h, map_mul, hφ, map_pow]
  exact (IsUnit.mul_iff.trans (and_iff_left (he.pow m))).symm

/-- Units of a field are nonzero, and nonzero elements are units. -/
private theorem isUnit_iff_of_isField {K : CommAlgCat.{u} k} (hK : IsField K) {v : K} :
    IsUnit v ↔ v ≠ 0 :=
  letI := hK.toField
  isUnit_iff_ne_zero

/-- Units pass along composites of edges. -/
theorem isUnit_pointMap_of_compStruct {X : SSet.{u + 1}} (q : X ⟶ animatedAlgebras k)
    {a b c : X _⦋0⦌} {e₁ : Edge a b} {e₂ : Edge b c} {e₃ : Edge a c}
    (t : Edge.CompStruct e₁ e₂ e₃) {r : pointRing (animatedAlgebras.piZero k) q a}
    (hu : IsUnit ((pointMap (animatedAlgebras.piZero k) q e₁).hom r)) :
    IsUnit ((pointMap (animatedAlgebras.piZero k) q e₃).hom r) := by
  have h : pointMap (animatedAlgebras.piZero k) q e₁ ≫ pointMap (animatedAlgebras.piZero k) q e₂ =
      pointMap (animatedAlgebras.piZero k) q e₃ :=
    nerve.homEquiv_comp (t.map (q ≫ animatedAlgebras.piZero k))
  with_reducible
    exact @isUnit_of_comp_eq k _ (pointRing (animatedAlgebras.piZero k) q a)
      (pointRing (animatedAlgebras.piZero k) q b) (pointRing (animatedAlgebras.piZero k) q c)
      (pointMap (animatedAlgebras.piZero k) q e₁) (pointMap (animatedAlgebras.piZero k) q e₂)
      (pointMap (animatedAlgebras.piZero k) q e₃) h r hu

variable {W : SSet.{u + 1}} {p : W ⟶ animatedAlgebras k} {P : Set (W _⦋0⦌)}

/-- The points of `P` where an element of the algebra of `c` is invertible. -/
def elementOpen (c : DiscretePoint ((InfinityCat.fullSubcomplex W P).ι ≫ p)) (r : c.R) :
    Set (W _⦋0⦌) :=
  {w | ∃ h : w ∈ (InfinityCat.fullSubcomplex W P).obj (op ⦋0⦌),
    (⟨w, h⟩ : (InfinityCat.fullSubcomplex W P : SSet.{u + 1}) _⦋0⦌) ∈
      unitPoints (animatedAlgebras.piZero k) ((InfinityCat.fullSubcomplex W P).ι ≫ p) c.pt
        (c.ringIso.inv.hom r)}

variable {c : DiscretePoint ((InfinityCat.fullSubcomplex W P).ι ≫ p)} {r : c.R}

/-- A basic open is part of the open. -/
theorem elementOpen_subset : elementOpen c r ⊆ P := fun _ ⟨h, _⟩ ↦
  (vertex_mem_fullSubcomplex_iff _).1 h

/-- A basic open is closed under targets of edges. -/
theorem elementOpen_closed (hc : IsStronglyInitial c.pt) (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P)
    (x y : W _⦋0⦌) (e : Edge x y) : x ∈ elementOpen c r → y ∈ elementOpen c r := by
  rintro ⟨hx, hu⟩
  refine ⟨(vertex_mem_fullSubcomplex_iff _).2
    (hP x y e ((vertex_mem_fullSubcomplex_iff _).1 hx)), fun e' ↦ ?_⟩
  obtain ⟨e₁⟩ := hc.nonempty_edge ⟨x, hx⟩
  obtain ⟨t⟩ := hc.nonempty_compStruct e₁ (fullSubcomplexEdge (b := ⟨y, _⟩) e) e'
  exact isUnit_pointMap_of_compStruct _ t (hu e₁)

/-- A point of `P` over a discrete algebra, as a point of the open. -/
abbrev DiscretePoint.toOpen (y : DiscretePoint p)
    (hy : y.pt ∈ (InfinityCat.fullSubcomplex W P).obj (op ⦋0⦌)) :
    DiscretePoint ((InfinityCat.fullSubcomplex W P).ι ≫ p) :=
  ⟨⟨y.pt, hy⟩, y.R, y.over⟩

/-- Membership in a basic open, read on one edge out of `c`. -/
theorem mem_elementOpen_iff [Quasicategory (InfinityCat.fullSubcomplex W P : SSet.{u + 1})]
    (hc : IsStronglyInitial c.pt) (y : DiscretePoint p)
    (hy : y.pt ∈ (InfinityCat.fullSubcomplex W P).obj (op ⦋0⦌))
    (e : Edge c.pt (y.toOpen hy).pt) :
    y.pt ∈ elementOpen c r ↔ IsUnit ((DiscretePoint.hom e).hom r) :=
  ⟨fun ⟨_, hu⟩ ↦ (DiscretePoint.mem_unitLocus_iff (z := y.toOpen hy) hc e r).1 hu,
    fun h ↦ ⟨hy, (DiscretePoint.mem_unitLocus_iff (z := y.toOpen hy) hc e r).2 h⟩⟩

variable [Algebra ℚ k]

/-- **The basic open is affine**: a push of `c` along a universal inversion corepresents it. -/
theorem exists_isStronglyInitial_elementOpen (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hp : leftFibrations p) (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hc : IsStronglyInitial c.pt)
    {v : DiscretePoint ((InfinityCat.fullSubcomplex W P).ι ≫ p)} (e : Edge c.pt v.pt)
    {φ : c.R ⟶ v.R}
    (he : ((InfinityCat.fullSubcomplex W P).ι ≫ p).app _ e.edge = (discreteEdge φ).edge)
    (hr : InvertsUniversally φ r) :
    ∃ h : v.pt.1 ∈ (InfinityCat.fullSubcomplex W (elementOpen c r)).obj (op ⦋0⦌),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex W (elementOpen c r) : SSet.{u + 1}))
        ⟨v.pt.1, h⟩ := by
  obtain ⟨hy, hi⟩ := DiscretePoint.exists_isStronglyInitial_unitLocus hT
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι P hP) hp) hc e he hr
  refine ⟨(vertex_mem_fullSubcomplex_iff _).2 ⟨v.pt.2, (vertex_mem_fullSubcomplex_iff _).1 hy⟩,
    IsStronglyInitial.of_nested (P' := elementOpen c r)
      (fun w ↦ ⟨fun hw ↦ ⟨w.2, hw⟩, fun ⟨_, hw⟩ ↦ hw⟩) elementOpen_subset hi _⟩

omit [Algebra ℚ k] in
/-- **An open contains basic opens.**  Around a field-valued push of `ω` in an open there is an
element, nonzero there, all of whose inverting pushes are in the open. -/
theorem exists_apply_ne_zero_of_mem_open (hopen : IsZariskiOpen (animatedAlgebras.piZero k) p P)
    {ω z : DiscretePoint p} (ez : Edge ω.pt z.pt) (hz : IsField z.R) (hmem : z.pt ∈ P) :
    ∃ e : ω.R, (DiscretePoint.hom ez).hom e ≠ 0 ∧
      ∀ (y : DiscretePoint p) (ey : Edge ω.pt y.pt),
        IsUnit ((DiscretePoint.hom ey).hom e) → y.pt ∈ P := by
  let := hz.toField
  obtain ⟨O, hO⟩ := hopen ω.pt
  let Qz : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) p z.pt) :=
    PrimeSpectrum.comap z.ringIso.hom.hom.toRingHom ⟨⊥, Ideal.isPrime_bot⟩
  have hzO := (hO z.pt ez).1 hmem ⟨Qz, rfl⟩
  obtain ⟨_, ⟨e₀, rfl⟩, he₀z, he₀O⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hzO O.2
  have hne := apply_ne_zero_of_mem_basicOpen (pointMap (animatedAlgebras.piZero k) p ez)
    z.ringIso ⟨⊥, Ideal.isPrime_bot⟩ he₀z
  refine ⟨ω.ringIso.hom.hom e₀, ?_, fun y ey hu ↦ (hO y.pt ey).2 ?_⟩
  · rw [DiscretePoint.hom_apply_ringIso ez e₀]
    exact hne
  · rintro _ ⟨Q, rfl⟩
    refine he₀O ?_
    rw [DiscretePoint.hom_apply_ringIso ey e₀] at hu
    exact not_mem_of_isUnit (pointMap (animatedAlgebras.piZero k) p ey) y.ringIso Q hu

omit [Algebra ℚ k] in
/-- **A basic open is open.**  If a push of `ω` to a field lies in it, so does every push where
some element outside the kernel becomes invertible. -/
theorem exists_apply_ne_zero_of_mem_elementOpen (hp : leftFibrations p)
    (hopen : IsZariskiOpen (animatedAlgebras.piZero k) p P)
    (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hc : IsStronglyInitial c.pt)
    {ω z : DiscretePoint p} (ez : Edge ω.pt z.pt) (hz : IsField z.R)
    (hmem : z.pt ∈ elementOpen c r) :
    ∃ e : ω.R, (DiscretePoint.hom ez).hom e ≠ 0 ∧
      ∀ (y : DiscretePoint p) (ey : Edge ω.pt y.pt),
        IsUnit ((DiscretePoint.hom ey).hom e) → y.pt ∈ elementOpen c r := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (InfinityCat.leftFibrations_fullSubcomplex_ι P hP) hp)
  obtain ⟨e₁, hne, hin⟩ :=
    exists_apply_ne_zero_of_mem_open hopen ez hz (elementOpen_subset hmem)
  -- the push to the basic open of the element
  let L : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away e₁)
  let θ : ω.R ⟶ L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k ω.R (Localization.Away e₁))
  have hθ : InvertsUniversally θ e₁ := InvertsUniversally.of_isLocalization θ e₁
    ((show θ.hom.toRingHom.toAlgebra = (inferInstance : Algebra ω.R (Localization.Away e₁)) from
      Algebra.algebra_ext _ _ fun _ ↦ rfl) ▸ inferInstance)
  obtain ⟨y₁, hy₁, l₁, -, hl₁⟩ := DiscretePoint.exists_lift hp ω θ
  let Y₁ : DiscretePoint p := ⟨y₁, L, hy₁⟩
  have hl₁' : DiscretePoint.hom (y := Y₁) l₁ = θ := hl₁
  have hu₁ : IsUnit ((DiscretePoint.hom (y := Y₁) l₁).hom e₁) :=
    isUnit_of_hom_eq hl₁' hθ.1
  have hy₁P' : Y₁.pt ∈ P := hin Y₁ l₁ hu₁
  have hy₁P : y₁ ∈ (InfinityCat.fullSubcomplex W P).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 hy₁P'
  obtain ⟨d⟩ := hc.nonempty_edge (Y₁.toOpen hy₁P).pt
  obtain ⟨⟨num, _, m, rfl⟩, hnum⟩ :=
    IsLocalization.surj (Submonoid.powers e₁) (S := Localization.Away e₁)
      ((DiscretePoint.hom (y := Y₁.toOpen hy₁P) d).hom r)
  have hfac : ∀ {y : DiscretePoint p} (ey : Edge ω.pt y.pt),
      IsUnit ((DiscretePoint.hom ey).hom e₁) →
      ∃ φ : L ⟶ y.R, (∀ v, φ.hom (algebraMap ω.R (Localization.Away e₁) v) =
          (DiscretePoint.hom ey).hom v) ∧
        ∃ hy : y.pt ∈ (InfinityCat.fullSubcomplex W P).obj (op ⦋0⦌),
          (y.pt ∈ elementOpen c r ↔
            IsUnit (φ.hom ((DiscretePoint.hom (y := Y₁.toOpen hy₁P) d).hom r))) := by
    intro y ey hu
    obtain ⟨φ, hφ, -⟩ := hθ.2 _ _ hu
    obtain ⟨w, hw, -⟩ := DiscretePoint.exists_factor hp (y := Y₁) l₁ ey (φ := φ)
      ((congrArg (· ≫ φ) hl₁).trans hφ)
    have hy : y.pt ∈ (InfinityCat.fullSubcomplex W P).obj (op ⦋0⦌) :=
      (vertex_mem_fullSubcomplex_iff _).2 (hP _ _ w ((vertex_mem_fullSubcomplex_iff _).1 hy₁P))
    refine ⟨φ, fun v ↦ congrArg (fun F : ω.R ⟶ y.R ↦ F.hom v) hφ, hy, ?_⟩
    let w' : Edge (Y₁.toOpen hy₁P).pt (y.toOpen hy).pt := fullSubcomplexEdge w
    obtain ⟨e'⟩ := hc.nonempty_edge (y.toOpen hy).pt
    obtain ⟨t⟩ := hc.nonempty_compStruct d w' e'
    rw [mem_elementOpen_iff hc y hy e', ← DiscretePoint.hom_comp (y := Y₁.toOpen hy₁P)
      (z := y.toOpen hy) t, DiscretePoint.hom_eq_of_edge (x := Y₁.toOpen hy₁P)
      (y := y.toOpen hy) (e := w') (φ := φ) hw, CommAlgCat.hom_comp, AlgHom.comp_apply]
  have hnum' : ∀ {K : CommAlgCat.{u} k} (φ : L ⟶ K) (f : ω.R ⟶ K),
      (∀ v, φ.hom (algebraMap ω.R (Localization.Away e₁) v) = f.hom v) → IsUnit (f.hom e₁) →
      (IsUnit (φ.hom ((DiscretePoint.hom (y := Y₁.toOpen hy₁P) d).hom r)) ↔
        IsUnit (f.hom num)) := fun φ f hφ he ↦
    isUnit_apply_iff φ (algebraMap ω.R (Localization.Away e₁)) f hφ
      (v := (DiscretePoint.hom (y := Y₁.toOpen hy₁P) d).hom r) (e := e₁) (num := num) (m := m)
      hnum he
  obtain ⟨φz, hφz, -, hzr⟩ := hfac ez ((isUnit_iff_of_isField hz).2 hne)
  refine ⟨e₁ * num, ?_, fun y ey hu ↦ ?_⟩
  · refine (isUnit_iff_of_isField hz).1 ?_
    rw [map_mul, IsUnit.mul_iff]
    exact ⟨(isUnit_iff_of_isField hz).2 hne,
      (hnum' φz _ hφz ((isUnit_iff_of_isField hz).2 hne)).1 (hzr.1 hmem)⟩
  · rw [map_mul, IsUnit.mul_iff] at hu
    obtain ⟨φ, hφ, -, hyr⟩ := hfac ey hu.1
    exact hyr.2 ((hnum' φ _ hφ hu.1).2 hu.2)

end DerivedGeometry
