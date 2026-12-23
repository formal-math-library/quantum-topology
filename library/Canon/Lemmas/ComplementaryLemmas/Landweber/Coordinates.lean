/-
Isomorphisms with the additive formal group law over the rational numbers.
-/
import Canon.AlgebraicGeometry.FormalGroup.Coordinate
import Canon.Lemmas.ComplementaryLemmas.Landweber.Logarithm
import Canon.RingTheory.FormalGroup.Groupoid

/-!
# Coordinate changes of formal group laws, and the additive law over the rational numbers

A law that is isomorphic to `F` by a series `f` is the transport of `F` along `f`; hence transport
commutes with base change.  Over a `ℚ`-algebra there is one isomorphism from the additive law to a
given law with a given leading coefficient.
-/

noncomputable section

open CategoryTheory MvPowerSeries FormalGroup

namespace ComplementaryLemmas.Landweber

section Transport

variable {R : Type*} [CommRing R]

/-- Two formal group laws are equal if their power series are. -/
theorem fgl_ext {F G : FGL R}
    (h : F.toFormalGroup.toPowerSeries = G.toFormalGroup.toPowerSeries) : F = G := by
  have h' : F.toFormalGroup = G.toFormalGroup := FormalGroup.ext h
  obtain ⟨F, _⟩ := F
  obtain ⟨G, _⟩ := G
  cases h'
  rfl

/-- Base change along a composite is base change in two steps. -/
theorem baseChange_comp {S S' : Type*} [CommRing S] [CommRing S'] (φ : R →+* S) (ψ : S →+* S')
    (F : FGL R) :
    (FGL.baseChange (ψ.comp φ)).obj F = (FGL.baseChange ψ).obj ((FGL.baseChange φ).obj F) :=
  fgl_ext (congrArg (fun f ↦ f F.toFormalGroup.toPowerSeries) (MvPowerSeries.map_comp φ ψ))

/-- The additive law stays the additive law under base change. -/
theorem baseChange_additive {S : Type*} [CommRing S] (φ : R →+* S) :
    (FGL.baseChange φ).obj ⟨𝔾ₐ⟩ = ⟨𝔾ₐ⟩ :=
  fgl_ext (by
    change MvPowerSeries.map φ (𝔾ₐ : FormalGroup R).toPowerSeries = _
    simp)

/-- A ring map applied to the coefficients of a composite of series. -/
theorem map_subst {S : Type*} [CommRing S] (φ : R →+* S) (p : PowerSeries R) {q : PowerSeries R}
    (hq : q.constantCoeff = 0) :
    PowerSeries.map φ (p.subst q) = (PowerSeries.map φ p).subst (PowerSeries.map φ q) :=
  PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hq) p

/-- Two laws are equal if the series `x` is an isomorphism between them. -/
theorem eq_of_hom_eq_X {F G : FGL R} (e : Iso F.toFormalGroup G.toFormalGroup)
    (he : e.hom = PowerSeries.X) : F = G := by
  have h := e.map_hom
  rw [he, PowerSeries.subst_X
    (PowerSeries.HasSubst.of_constantCoeff_zero F.toFormalGroup.zero_constantCoeff)] at h
  simp_rw [PowerSeries.subst_X (PowerSeries.HasSubst.X _)] at h
  exact fgl_ext (h.trans (congrFun MvPowerSeries.subst_self _))

/-- If the coordinate change `f` is an isomorphism from `F` to `G`, then `G` is the transport of
`F` along `f`. -/
theorem transport_eq_of_iso {F G : FGL R} (e : Iso F.toFormalGroup G.toFormalGroup)
    (hu : IsUnit (PowerSeries.coeff 1 e.hom)) :
    F.transport e.hom e.constantCoeff_hom hu = G := by
  refine eq_of_hom_eq_X
    (Iso.trans (Iso.symm (F.transportIso e.hom e.constantCoeff_hom hu)) e) ?_
  exact PowerSeries.subst_substInvOfIsUnit_right _ e.constantCoeff_hom hu

/-- The transport of a law along a coordinate change commutes with base change. -/
theorem baseChange_transport {S : Type*} [CommRing S] (φ : R →+* S) (F : FGL R)
    (f : PowerSeries R) (hf : f.constantCoeff = 0) (hu : IsUnit (PowerSeries.coeff 1 f))
    (hf' : (PowerSeries.map φ f).constantCoeff = 0)
    (hu' : IsUnit (PowerSeries.coeff 1 (PowerSeries.map φ f))) :
    (FGL.baseChange φ).obj (F.transport f hf hu) =
      ((FGL.baseChange φ).obj F).transport (PowerSeries.map φ f) hf' hu' :=
  (transport_eq_of_iso (F := (FGL.baseChange φ).obj F)
    ((FGL.baseChange φ).map (F.transportIso f hf hu)) hu').symm

/-- A coordinate change that respects two formal group laws is an isomorphism between them. -/
def isoOfSeries {A B : FormalGroup R} (f : PowerSeries R) (hf : f.constantCoeff = 0)
    (hu : IsUnit (PowerSeries.coeff 1 f))
    (h : f.subst A.toPowerSeries =
      B.toPowerSeries.subst fun i ↦ f.subst (X i : MvPowerSeries (Fin 2) R)) : Iso A B where
  hom := f
  inv := f.substInvOfIsUnit hu
  constantCoeff_hom := hf
  constantCoeff_inv := PowerSeries.constantCoeff_substInvOfIsUnit f hu
  inv_subst_hom := PowerSeries.subst_substInvOfIsUnit_left f hf hu
  hom_subst_inv := PowerSeries.subst_substInvOfIsUnit_right f hf hu
  map_hom := h
  map_inv := by
    have hg := PowerSeries.constantCoeff_substInvOfIsUnit f hu
    let b : Fin 2 → MvPowerSeries (Fin 2) R := fun i ↦ (f.substInvOfIsUnit hu).subst (X i)
    have hb0 (i : Fin 2) : constantCoeff (b i) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ hg
    have hb : HasSubst b := hasSubst_of_constantCoeff_zero hb0
    have hfX (i : Fin 2) : f.subst (b i) = X i := by
      rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hg)
        (PowerSeries.HasSubst.X i), PowerSeries.subst_substInvOfIsUnit_right f hf hu,
        PowerSeries.subst_X (PowerSeries.HasSubst.X i)]
    have hf' {a : MvPowerSeries (Fin 2) R} (ha : constantCoeff a = 0) :
        MvPowerSeries.subst b (f.subst a) = f.subst (a.subst b) :=
      subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero ha).const hb f
    have hfs : HasSubst fun i : Fin 2 ↦ f.subst (X i : MvPowerSeries (Fin 2) R) :=
      hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ hf
    have h' := congrArg (MvPowerSeries.subst b) h
    rw [hf' A.zero_constantCoeff, subst_comp_subst_apply hfs hb] at h'
    simp_rw [hf' (constantCoeff_X _), subst_X hb, hfX] at h'
    have hA := constantCoeff_subst_eq_zero hb hb0 A.zero_constantCoeff
    have hA' := PowerSeries.HasSubst.of_constantCoeff_zero hA
    have hB : f.subst (A.toPowerSeries.subst b) = B.toPowerSeries :=
      h'.trans (congrFun subst_self B.toPowerSeries)
    rw [← hB, ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hf)
      hA', PowerSeries.subst_substInvOfIsUnit_left f hf hu, PowerSeries.subst_X hA']

end Transport

section Rational

variable {T : Type*} [CommRing T]

/-- Multiplication by a unit `u` is an automorphism of the additive law. -/
def scaleIso (u : Tˣ) : Iso (𝔾ₐ : FormalGroup T) 𝔾ₐ :=
  have h0 (v : T) : (v • (PowerSeries.X : PowerSeries T)).constantCoeff = 0 := by simp
  have hs {τ : Type} (v : T) (a : MvPowerSeries τ T) (ha : a.constantCoeff = 0) :
      (v • (PowerSeries.X : PowerSeries T)).subst a = v • a := by
    rw [PowerSeries.subst_smul (PowerSeries.HasSubst.of_constantCoeff_zero ha),
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero ha)]
  have hm (v : T) : (v • (PowerSeries.X : PowerSeries T)).subst (𝔾ₐ : FormalGroup T).toPowerSeries =
      (𝔾ₐ : FormalGroup T).toPowerSeries.subst
        fun i ↦ (v • (PowerSeries.X : PowerSeries T)).subst (X i : MvPowerSeries (Fin 2) T) := by
    have hv : HasSubst fun i : Fin 2 ↦ v • (X i : MvPowerSeries (Fin 2) T) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by simp
    simp_rw [hs v _ (𝔾ₐ : FormalGroup T).zero_constantCoeff, fun i ↦ hs v (X i) (constantCoeff_X i)]
    rw [𝔾ₐ_toPowerSeries, subst_add hv, subst_X hv, subst_X hv, smul_add]
  { hom := (u : T) • PowerSeries.X
    inv := (↑u⁻¹ : T) • PowerSeries.X
    constantCoeff_hom := h0 _
    constantCoeff_inv := h0 _
    inv_subst_hom := (hs _ _ (h0 _)).trans (by rw [smul_smul, Units.inv_mul, one_smul])
    hom_subst_inv := (hs _ _ (h0 _)).trans (by rw [smul_smul, Units.mul_inv, one_smul])
    map_hom := hm _
    map_inv := hm _ }

variable [Algebra ℚ T]

/-- Over a `ℚ`-algebra every formal group law is isomorphic to the additive one, by a series with
any given unit as leading coefficient. -/
theorem exists_iso_additive (F : FGL T) (u : Tˣ) :
    ∃ e : Iso (𝔾ₐ : FormalGroup T) F.toFormalGroup, PowerSeries.coeff 1 e.hom = u := by
  obtain ⟨f, hf, hf1, h⟩ := exists_isLogarithm F.toFormalGroup
  have hb : HasSubst fun i ↦ f.subst (X i : MvPowerSeries (Fin 2) T) :=
    hasSubst_of_constantCoeff_zero fun i ↦
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ hf
  let e : Iso F.toFormalGroup 𝔾ₐ := isoOfSeries f hf (hf1 ▸ isUnit_one)
    (by rw [h, 𝔾ₐ_toPowerSeries, subst_add hb, subst_X hb, subst_X hb])
  have he : PowerSeries.coeff 1 e.inv = 1 := by
    have h1 := PowerSeries.coeff_one_subst_eq_mul e.inv e.hom e.constantCoeff_hom
    rwa [e.inv_subst_hom, PowerSeries.coeff_one_X, show PowerSeries.coeff 1 e.hom = 1 from hf1,
      mul_one, eq_comm] at h1
  refine ⟨Iso.trans (scaleIso u) e.symm, ?_⟩
  change PowerSeries.coeff 1 (e.inv.subst ((u : T) • (PowerSeries.X : PowerSeries T))) = u
  rw [PowerSeries.coeff_one_subst_eq_mul _ _ (by simp), he, one_mul]
  simp

/-- Over a `ℚ`-algebra the only additive series with leading coefficient `1` is `x`. -/
theorem eq_X_of_additive {f : PowerSeries T} (h0 : f.constantCoeff = 0)
    (h1 : PowerSeries.coeff 1 f = 1) (h : f.subst (X 0 + X 1 : MvPowerSeries (Fin 2) T) =
      f.subst (X 0 : MvPowerSeries (Fin 2) T) + f.subst (X 1 : MvPowerSeries (Fin 2) T)) :
    f = PowerSeries.X := by
  ext n
  rcases n with _ | _ | n
  · simpa using h0
  · simpa using h1
  · have hn := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 (n + 1))) h
    rw [PowerSeries.coeff_subst_X_zero_add_X_one, map_add, PowerSeries.coeff_subst_single,
      PowerSeries.coeff_subst_single, if_neg fun h ↦ ?_, if_neg fun h ↦ ?_, _root_.add_zero]
      at hn
    · have hu : IsUnit (((1 + (n + 1)).choose 1 : ℕ) : T) := by
        rw [← map_natCast (algebraMap ℚ T)]
        exact (IsUnit.mk0 _ (by rw [Nat.choose_one_right]; positivity)).map (algebraMap ℚ T)
      have hz : PowerSeries.coeff (1 + (n + 1)) f = 0 := by
        refine hu.mul_right_eq_zero.mp ?_
        simpa using hn
      rw [PowerSeries.coeff_X, if_neg (by omega), ← hz]
      congr 2
      omega
    · simpa using DFunLike.congr_fun h 0
    · simpa using DFunLike.congr_fun h 1

/-- Over a `ℚ`-algebra an automorphism of the additive law with leading coefficient `1` is the
identity. -/
theorem hom_eq_X (e : Iso (𝔾ₐ : FormalGroup T) 𝔾ₐ) (h : PowerSeries.coeff 1 e.hom = 1) :
    e.hom = PowerSeries.X := by
  have hs : HasSubst fun i : Fin 2 ↦ e.hom.subst (X i : MvPowerSeries (Fin 2) T) :=
    hasSubst_of_constantCoeff_zero fun i ↦
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ e.constantCoeff_hom
  have hk := e.map_hom
  rw [𝔾ₐ_toPowerSeries, subst_add hs, subst_X hs, subst_X hs] at hk
  exact eq_X_of_additive e.constantCoeff_hom h hk

/-- Over a `ℚ`-algebra an isomorphism from the additive law is determined by its leading
coefficient. -/
theorem hom_eq_of_coeff_one_eq {A A' F F' : FormalGroup T} (hA : A = 𝔾ₐ) (hA' : A' = 𝔾ₐ)
    (hF : F = F') (e : Iso A F) (e' : Iso A' F')
    (h : PowerSeries.coeff 1 e.hom = PowerSeries.coeff 1 e'.hom) : e.hom = e'.hom := by
  subst hA hA' hF
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' e.constantCoeff_hom
  have hs' := PowerSeries.HasSubst.of_constantCoeff_zero' e'.constantCoeff_inv
  have h1 : PowerSeries.coeff 1 (e'.inv.subst e.hom) = 1 := by
    rw [PowerSeries.coeff_one_subst_eq_mul _ _ e.constantCoeff_hom, h,
      ← PowerSeries.coeff_one_subst_eq_mul _ _ e'.constantCoeff_hom, e'.inv_subst_hom,
      PowerSeries.coeff_one_X]
  have hX : e'.inv.subst e.hom = PowerSeries.X := hom_eq_X (Iso.trans e e'.symm) h1
  have h2 := PowerSeries.subst_comp_subst_apply hs' hs e'.hom
  rwa [e'.hom_subst_inv, PowerSeries.subst_X hs, hX, PowerSeries.X_subst] at h2

end Rational

end ComplementaryLemmas.Landweber
