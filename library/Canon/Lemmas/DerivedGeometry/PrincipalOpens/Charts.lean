import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Basic

/-!
# Charts inside loci that are corepresented on `π₀`

Let `Q i` be parts of a prestack whose points receive ring maps from fixed points `z i`, through
edges from `z i` after edges that are invertible on rings, and let membership in each `Q i` be
near every prime of every point the invertibility of one function.  The classical truncation of
the nonvanishing locus of a section of an invertible sheaf, when affine, is of this kind.  Then
near every prime a point lies in an affine open that is principal both in an affine open of the
prestack and in some `Q i`.

## Main definitions and results

* `DerivedGeometry.IsAffineLociCover`: the hypotheses.
* `DerivedGeometry.IsAffineLociCover.exists_chart`: the charts.
* `DerivedGeometry.IsAffineLociCover.exists_function`: the preimage of a principal part of a
  locus near a prime.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (q : Y ⟶ B) {ι : Type*}

/-- The parts `Q i` cover the points with values in fields, are corepresented on rings by the
points `z i` through `φ`, and are cut out near every prime of every point by one function. -/
structure IsAffineLociCover (Q : ι → Set (Y _⦋0⦌)) (z : ι → Y _⦋0⦌)
    (φ : ∀ i x, x ∈ Q i → (pointRing π q (z i) ⟶ pointRing π q x)) : Prop where
  mem_of_edge : ∀ i {x y : Y _⦋0⦌}, SSet.Edge x y → x ∈ Q i → y ∈ Q i
  mem : ∀ i, z i ∈ Q i
  map_self : ∀ i h, φ i (z i) h = 𝟙 _
  map_natural : ∀ i {x y : Y _⦋0⦌} (e : SSet.Edge x y) (hx : x ∈ Q i) (hy : y ∈ Q i),
    φ i x hx ≫ pointMap π q e = φ i y hy
  exists_edge : ∀ i (x : Y _⦋0⦌) (hx : x ∈ Q i), ∃ (y : Y _⦋0⦌) (e : SSet.Edge x y)
    (f : SSet.Edge (z i) y), IsIso (pointMap π q e) ∧ pointMap π q f = φ i x hx ≫ pointMap π q e
  cover : ∀ x, IsField (pointRing π q x) → ∃ i, x ∈ Q i
  locus : ∀ (x : Y _⦋0⦌) i (p : PrimeSpectrum (pointRing π q x)),
    ∃ a r : pointRing π q x, a ∉ p.asIdeal ∧ ∀ (y : Y _⦋0⦌) (e : SSet.Edge x y),
      IsUnit ((pointMap π q e).hom a) → (y ∈ Q i ↔ IsUnit ((pointMap π q e).hom r))

variable {π q}

/-- At a field seeing only the prime `p`, a function is invertible exactly when it is not in
`p`. -/
theorem isUnit_iff_notMem_of_isField {R S : Type*} [CommRing R] [CommRing S] (hS : IsField S)
    (f : R →+* S) {p : PrimeSpectrum R}
    (hp : Set.range (PrimeSpectrum.comap f) ⊆ {p}) (a : R) : IsUnit (f a) ↔ a ∉ p.asIdeal := by
  let := hS.toField
  have h : (PrimeSpectrum.comap f ⊥).asIdeal = p.asIdeal :=
    congrArg PrimeSpectrum.asIdeal (hp ⟨⊥, rfl⟩)
  rw [isUnit_iff_ne_zero, ← h]
  exact not_congr (by simp [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.asIdeal_bot])

variable [SSet.Quasicategory B] (hπ : HasLocalisations π) (hq : SSet.leftFibrations q)
  {Q : ι → Set (Y _⦋0⦌)} {z : ι → Y _⦋0⦌}
  {φ : ∀ i x, x ∈ Q i → (pointRing π q (z i) ⟶ pointRing π q x)}

include hπ hq in
/-- Near a prime, the points under `y` in a principal part of a locus are those at which one
function is invertible. -/
theorem IsAffineLociCover.exists_function (hQ : IsAffineLociCover π q Q z φ) (y : Y _⦋0⦌) (i : ι)
    (g : pointRing π q (z i)) (p : PrimeSpectrum (pointRing π q y)) :
    ∃ a b : pointRing π q y, a ∉ p.asIdeal ∧ ∀ (y' : Y _⦋0⦌) (e : SSet.Edge y y'),
      (IsUnit ((pointMap π q e).hom a) ∧ ∃ h : y' ∈ Q i, IsUnit ((φ i y' h).hom g)) ↔
        IsUnit ((pointMap π q e).hom b) := by
  obtain ⟨a, r, ha, hr⟩ := hQ.locus y i p
  obtain ⟨y₁, e₁, he₁, hfac⟩ := exists_pointLocalisation hπ hq y (a * r)
  have hu : IsUnit ((pointMap π q e₁).hom (a * r)) := he₁.isUnit
  rw [map_mul, IsUnit.mul_iff] at hu
  have hy₁ : y₁ ∈ Q i := (hr y₁ e₁ hu.1).2 hu.2
  obtain ⟨c, n, hc⟩ := exists_mul_pointMap_pow_eq he₁ ((φ i y₁ hy₁).hom g)
  have hc : (φ i y₁ hy₁).hom g * (pointMap π q e₁).hom (a * r) ^ n =
    (pointMap π q e₁).hom c := hc
  -- the function transported to a point under the localisation
  have key : ∀ (y' : Y _⦋0⦌) (e : SSet.Edge y y') (hy' : y' ∈ Q i),
      IsUnit ((pointMap π q e).hom (a * r)) →
        (φ i y' hy').hom g * (pointMap π q e).hom (a * r) ^ n = (pointMap π q e).hom c := by
    intro y' e hy' har
    obtain ⟨d, hd⟩ := hfac y' e har
    have h := congrArg (pointMap π q d).hom hc
    rw [map_mul, map_pow] at h
    have hd' : ∀ x, (pointMap π q d).hom ((pointMap π q e₁).hom x) = (pointMap π q e).hom x :=
      fun x => congrArg (fun m => m.hom x) hd
    rw [hd', hd'] at h
    rw [← hQ.map_natural i d hy₁ hy']
    exact h
  refine ⟨a, a * r * c, ha, fun y' e => ⟨fun ⟨hea, hy', hg⟩ => ?_, fun h => ?_⟩⟩
  · have har : IsUnit ((pointMap π q e).hom (a * r)) := by
      rw [map_mul]
      exact hea.mul ((hr y' e hea).1 hy')
    rw [map_mul]
    refine har.mul ?_
    rw [← key y' e hy' har]
    exact hg.mul (har.pow n)
  · rw [map_mul, IsUnit.mul_iff] at h
    have har := h.1
    have har' := h.1
    rw [map_mul, IsUnit.mul_iff] at har'
    have hy' : y' ∈ Q i := (hr y' e har'.1).2 har'.2
    refine ⟨har'.1, hy', ?_⟩
    have := h.2
    rw [← key y' e hy' har, IsUnit.mul_iff] at this
    exact this.1

variable (hfield : ∀ (y : Y _⦋0⦌) (p : PrimeSpectrum (pointRing π q y)),
    ∃ (y' : Y _⦋0⦌) (e : SSet.Edge y y'), IsField (pointRing π q y') ∧
      Set.range (PrimeSpectrum.comap (pointMap π q e).hom.toRingHom) ⊆ {p})
  (hcover : HasFiniteAffineOpenCover π q)

include hπ hq hfield hcover in
/-- **Charts in loci.** Near every prime a point lies in an affine part that is cut out of a
locus by one function on its corepresenting point. -/
theorem IsAffineLociCover.exists_chart (hQ : IsAffineLociCover π q Q z φ) (y : Y _⦋0⦌)
    (p : PrimeSpectrum (pointRing π q y)) :
    ∃ (i : ι) (P : Set (Y _⦋0⦌)) (g : pointRing π q (z i)),
      (∀ x x', SSet.Edge x x' → x ∈ P → x' ∈ P) ∧
      (∃ v : (fullSubcomplex Y P : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial v) ∧
      (∀ x, x ∈ P ↔ ∃ h : x ∈ Q i, IsUnit ((φ i x h).hom g)) ∧
      ∃ a : pointRing π q y, a ∉ p.asIdeal ∧
        ∀ (y' : Y _⦋0⦌) (e : SSet.Edge y y'), IsUnit ((pointMap π q e).hom a) → y' ∈ P := by
  -- an affine open and a locus at the field
  obtain ⟨w, ew, hwf, hwp⟩ := hfield y p
  obtain ⟨N, U', hU', hUcov⟩ := hcover
  obtain ⟨m, hwU⟩ := hUcov w hwf
  obtain ⟨hUo, o, ho⟩ := hU' m
  let U := U' m
  have hUc : ∀ x x', SSet.Edge x x' → x ∈ U → x' ∈ U := fun x x' e h => hUo.mem_of_edge e h
  obtain ⟨i, hwQ⟩ := hQ.cover w hwf
  have hoU : o.1 ∈ U := (vertex_mem_fullSubcomplex_iff _).1 o.2
  let ρ : ∀ x ∈ U, pointRing π q o.1 ⟶ pointRing π q x := fun x hx =>
    pointMap π q ((ho.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩).some.map
      (fullSubcomplex Y U).ι)
  have hρedge : ∀ (x : Y _⦋0⦌) (hx : x ∈ U) (e : SSet.Edge o.1 x), pointMap π q e = ρ x hx := by
    intro x hx e
    obtain ⟨e', he'⟩ := exists_edge_fullSubcomplex (x := o)
      (y := ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩) e
    have h := pointMap_comp_of_isStronglyInitial π ((fullSubcomplex Y U).ι ≫ q) ho
      (SSet.Edge.id o) e' (ho.nonempty_edge _).some
    rw [pointMap_edge_id, Category.id_comp] at h
    refine Eq.trans ?_ h
    exact (congrArg (fun d => pointMap π q d) he'.symm).trans (pointMap_map π q _ e').symm
  have hρ : ∀ (x x' : Y _⦋0⦌) (e : SSet.Edge x x') (hx : x ∈ U) (hx' : x' ∈ U),
      ρ x hx ≫ pointMap π q e = ρ x' hx' := by
    intro x x' e hx hx'
    obtain ⟨e', he'⟩ := exists_edge_fullSubcomplex
      (x := (⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩ :
        (fullSubcomplex Y U : SSet.{u + 1}) _⦋0⦌))
      (y := ⟨x', (vertex_mem_fullSubcomplex_iff _).2 hx'⟩) e
    refine (congrArg (fun d => ρ x hx ≫ pointMap π q d) he'.symm).trans ?_
    exact pointMap_comp_of_isStronglyInitial π ((fullSubcomplex Y U).ι ≫ q) ho
      (ho.nonempty_edge _).some e' (ho.nonempty_edge _).some
  -- the prime of `o` under the field, and a function putting it in the locus
  let S := pointRing π q w
  let := hwf.toField
  let pw : PrimeSpectrum S := ⊥
  have hunit : ∀ a : S, a ∉ pw.asIdeal → IsUnit a := fun a ha => isUnit_iff_ne_zero.2 fun h0 =>
    ha (h0 ▸ pw.asIdeal.zero_mem)
  obtain ⟨a₀, r, ha₀, hr⟩ := hQ.locus o.1 i (PrimeSpectrum.comap (ρ w hwU).hom.toRingHom pw)
  let h₁ : pointRing π q o.1 := a₀ * r
  obtain ⟨eo, heo⟩ : ∃ eo : SSet.Edge o.1 w, pointMap π q eo = ρ w hwU := ⟨_, rfl⟩
  have hh₁ : IsUnit ((pointMap π q eo).hom h₁) := by
    have hu : IsUnit ((pointMap π q eo).hom a₀) := by
      rw [heo]
      exact hunit _ ha₀
    rw [map_mul]
    exact hu.mul ((hr w eo hu).1 hwQ)
  obtain ⟨o₁, e₁, he₁, hfac₁⟩ := exists_pointLocalisation hπ hq o.1 h₁
  have hu₁ : IsUnit ((pointMap π q e₁).hom h₁) := he₁.isUnit
  have ho₁Q : o₁ ∈ Q i := by
    rw [map_mul, IsUnit.mul_iff] at hu₁
    exact (hr o₁ e₁ hu₁.1).2 hu₁.2
  -- the open of the affine in the ring of the locus
  obtain ⟨W, hW⟩ := hUo (z i)
  have hWmem : ∀ (x : Y _⦋0⦌) (hx : x ∈ Q i),
      x ∈ U ↔ Set.range (PrimeSpectrum.comap (φ i x hx).hom.toRingHom) ⊆ (W : Set _) := by
    intro x hx
    obtain ⟨x', e, f, he, hf⟩ := hQ.exists_edge i x hx
    have hsurj : Function.Surjective (PrimeSpectrum.comap (pointMap π q e).hom.toRingHom) := by
      intro t
      refine ⟨PrimeSpectrum.comap (inv (pointMap π q e)).hom.toRingHom t, ?_⟩
      rw [← PrimeSpectrum.comap_comp_apply]
      have h := congrArg (fun m => m.hom.toRingHom) (IsIso.hom_inv_id (pointMap π q e))
      exact (congrArg (fun f : _ →+* _ => PrimeSpectrum.comap f t) h).trans rfl
    have hxx' : x ∈ U ↔ x' ∈ U := by
      refine ⟨hUc x x' e, fun h => ?_⟩
      obtain ⟨Wx, hWx⟩ := hUo x
      refine (hWx x (SSet.Edge.id x)).2 ?_
      rintro t -
      exact (hWx x' e).1 h (hsurj t)
    have hrange : Set.range (PrimeSpectrum.comap (φ i x hx ≫ pointMap π q e).hom.toRingHom) =
        Set.range (PrimeSpectrum.comap (φ i x hx).hom.toRingHom) := by
      refine Eq.trans ?_ (hsurj.range_comp (PrimeSpectrum.comap (φ i x hx).hom.toRingHom))
      exact congrArg Set.range (funext fun t => PrimeSpectrum.comap_comp_apply _ _ t)
    rw [hxx', hW x' f, hf]
    exact Iff.of_eq (congrArg (fun V : Set _ => V ⊆ (W : Set _)) hrange)
  obtain ⟨_, ⟨f₁, rfl⟩, hf₁, hf₁W⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      ((hWmem w hwQ).1 hwU ⟨pw, rfl⟩) W.isOpen
  have hf₁w : IsUnit ((φ i w hwQ).hom f₁) := hunit _ hf₁
  have hfU : ∀ (x : Y _⦋0⦌) (hx : x ∈ Q i), IsUnit ((φ i x hx).hom f₁) → x ∈ U :=
    fun x hx hu => (hWmem x hx).2 (((range_comap_subset_basicOpen_iff _ _).2 hu).trans hf₁W)
  -- the function on the affine
  obtain ⟨a₁, n, ha₁⟩ := exists_mul_pointMap_pow_eq he₁ ((φ i o₁ ho₁Q).hom f₁)
  have ha₁ : (φ i o₁ ho₁Q).hom f₁ * (pointMap π q e₁).hom h₁ ^ n = (pointMap π q e₁).hom a₁ := ha₁
  let h : pointRing π q o.1 := h₁ * a₁
  let P : Set (Y _⦋0⦌) := {x | x ∈ U ∧ ∃ e : SSet.Edge o.1 x, IsUnit ((pointMap π q e).hom h)}
  obtain ⟨hPc, hPinit⟩ := exists_isStronglyInitial_principal hπ hq hUc ho h
  have hP : ∀ x (hx : x ∈ U), x ∈ P ↔ IsUnit ((ρ x hx).hom h) := fun x hx =>
    ⟨fun ⟨_, e, he⟩ => hρedge x hx e ▸ he, fun hu => ⟨hx, _, hu⟩⟩
  have hPQ : ∀ x ∈ P, ∃ hx : x ∈ Q i, IsUnit ((φ i x hx).hom f₁) := by
    rintro x ⟨hxU, e, he⟩
    rw [map_mul, IsUnit.mul_iff] at he
    obtain ⟨d, hd⟩ := hfac₁ x e he.1
    have hx : x ∈ Q i := hQ.mem_of_edge i d ho₁Q
    refine ⟨hx, ?_⟩
    have hh := congrArg (pointMap π q d).hom ha₁
    rw [map_mul, map_pow] at hh
    have hd' : ∀ c, (pointMap π q d).hom ((pointMap π q e₁).hom c) = (pointMap π q e).hom c :=
      fun c => congrArg (fun m => m.hom c) hd
    rw [hd', hd'] at hh
    have hu := he.2
    rw [← hh, IsUnit.mul_iff] at hu
    rw [← hQ.map_natural i d ho₁Q hx]
    exact hu.1
  -- the function on the locus
  obtain ⟨z₁, ε, hε, hfacz⟩ := exists_pointLocalisation hπ hq (z i) f₁
  have hz₁Q : z₁ ∈ Q i := hQ.mem_of_edge i ε (hQ.mem i)
  have hφz₁ : φ i z₁ hz₁Q = pointMap π q ε := by
    rw [← hQ.map_natural i ε (hQ.mem i) hz₁Q, hQ.map_self, Category.id_comp]
  have hz₁U : z₁ ∈ U := hfU z₁ hz₁Q (by rw [hφz₁]; exact hε.isUnit)
  obtain ⟨c, N', hc⟩ := exists_mul_pointMap_pow_eq hε ((ρ z₁ hz₁U).hom h)
  have hc : (ρ z₁ hz₁U).hom h * (pointMap π q ε).hom f₁ ^ N' = (pointMap π q ε).hom c := hc
  have key : ∀ (x : Y _⦋0⦌) (hx : x ∈ Q i) (hxU : x ∈ U), IsUnit ((φ i x hx).hom f₁) →
      (ρ x hxU).hom h * (φ i x hx).hom f₁ ^ N' = (φ i x hx).hom c := by
    intro x hx hxU hu
    obtain ⟨x', e, f, he, hf⟩ := hQ.exists_edge i x hx
    obtain ⟨d, hd⟩ := hfacz x' f (by rw [hf]; exact hu.map (pointMap π q e).hom)
    have hh := congrArg (pointMap π q d).hom hc
    rw [map_mul, map_pow] at hh
    have hd' : ∀ c, (pointMap π q d).hom ((pointMap π q ε).hom c) =
        (pointMap π q e).hom ((φ i x hx).hom c) := fun c =>
      congrArg (fun m => m.hom c) (hd.trans hf)
    have hρ' : (pointMap π q d).hom ((ρ z₁ hz₁U).hom h) =
        (pointMap π q e).hom ((ρ x hxU).hom h) :=
      congrArg (fun m => m.hom h) ((hρ z₁ x' d hz₁U (hUc _ _ e hxU)).trans
        (hρ x x' e hxU (hUc _ _ e hxU)).symm)
    rw [hρ', hd', hd', ← map_pow, ← map_mul] at hh
    exact (ConcreteCategory.bijective_of_isIso (pointMap π q e)).1 hh
  have hPiff : ∀ x, x ∈ P ↔ ∃ hx : x ∈ Q i, IsUnit ((φ i x hx).hom (f₁ * c)) := by
    refine fun x => ⟨fun hxP => ?_, fun ⟨hx, hu⟩ => ?_⟩
    · obtain ⟨hx, hu⟩ := hPQ x hxP
      refine ⟨hx, ?_⟩
      rw [map_mul]
      refine hu.mul ?_
      rw [← key x hx hxP.1 hu]
      exact ((hP x hxP.1).1 hxP).mul (hu.pow N')
    · rw [map_mul, IsUnit.mul_iff] at hu
      have hxU : x ∈ U := hfU x hx hu.1
      have := hu.2
      rw [← key x hx hxU hu.1, IsUnit.mul_iff] at this
      exact (hP x hxU).2 this.1
  have hwP : w ∈ P := by
    refine (hP w hwU).2 ?_
    obtain ⟨d, hd⟩ := hfac₁ w eo hh₁
    have hh := congrArg (pointMap π q d).hom ha₁
    rw [map_mul, map_pow] at hh
    have hd' : ∀ c, (pointMap π q d).hom ((pointMap π q e₁).hom c) = (pointMap π q eo).hom c :=
      fun c => congrArg (fun m => m.hom c) hd
    rw [hd', hd'] at hh
    have hφ : (pointMap π q d).hom ((φ i o₁ ho₁Q).hom f₁) = (φ i w hwQ).hom f₁ :=
      congrArg (fun m => m.hom f₁) (hQ.map_natural i d ho₁Q hwQ)
    rw [hφ] at hh
    have hu : IsUnit ((pointMap π q eo).hom h) := by
      rw [map_mul, ← hh]
      exact hh₁.mul (hf₁w.mul (hh₁.pow n))
    rwa [heo] at hu
  -- near the prime the point lies in it
  obtain ⟨Wy, hWy⟩ := hUo y
  have := hwf.nontrivial
  have hpW : p ∈ Wy := by
    have h' := (hWy w ew).1 hwU ⟨pw, rfl⟩
    rwa [show PrimeSpectrum.comap (pointMap π q ew).hom.toRingHom pw = p from hwp ⟨pw, rfl⟩] at h'
  obtain ⟨_, ⟨b, rfl⟩, hb, hbW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpW Wy.isOpen
  have hbU : ∀ (y' : Y _⦋0⦌) (e : SSet.Edge y y'), IsUnit ((pointMap π q e).hom b) → y' ∈ U :=
    fun y' e hu => (hWy y' e).2 (((range_comap_subset_basicOpen_iff _ _).2 hu).trans hbW)
  obtain ⟨y₁, ey, hey, hfacy⟩ := exists_pointLocalisation hπ hq y b
  have hy₁U : y₁ ∈ U := hbU y₁ ey hey.isUnit
  obtain ⟨d₀, M, hd₀⟩ := exists_mul_pointMap_pow_eq hey ((ρ y₁ hy₁U).hom h)
  have hd₀ : (ρ y₁ hy₁U).hom h * (pointMap π q ey).hom b ^ M = (pointMap π q ey).hom d₀ := hd₀
  have keyy : ∀ (y' : Y _⦋0⦌) (e : SSet.Edge y y') (hy' : y' ∈ U),
      IsUnit ((pointMap π q e).hom b) →
        (ρ y' hy').hom h * (pointMap π q e).hom b ^ M = (pointMap π q e).hom d₀ := by
    intro y' e hy' hu
    obtain ⟨d, hd⟩ := hfacy y' e hu
    have hh := congrArg (pointMap π q d).hom hd₀
    rw [map_mul, map_pow] at hh
    have hd' : ∀ c, (pointMap π q d).hom ((pointMap π q ey).hom c) = (pointMap π q e).hom c :=
      fun c => congrArg (fun m => m.hom c) hd
    rw [hd', hd'] at hh
    rw [← hρ y₁ y' d hy₁U hy']
    exact hh
  have hmem : ∀ a, a ∉ p.asIdeal ↔ IsUnit ((pointMap π q ew).hom a) := fun a =>
    (isUnit_iff_notMem_of_isField hwf _ hwp a).symm
  refine ⟨i, P, f₁ * c, hPc, hPinit, hPiff, b * d₀, ?_, fun y' e hu => ?_⟩
  · rw [hmem, map_mul, ← keyy w ew hwU ((hmem b).1 hb)]
    exact ((hmem b).1 hb).mul (((hP w hwU).1 hwP).mul (((hmem b).1 hb).pow M))
  · rw [map_mul, IsUnit.mul_iff] at hu
    have hy' := hbU y' e hu.1
    have := hu.2
    rw [← keyy y' e hy' hu.1, IsUnit.mul_iff] at this
    exact (hP y' hy').2 this.1

end DerivedGeometry

end
