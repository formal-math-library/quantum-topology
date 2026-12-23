import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Rigidity
import Canon.RingTheory.FormalGroup.LubinTate

/-!
# Automorphisms near the identity lift to nilpotent deformations

Let `Γ` be a formal group law of height `n` over a field of characteristic `p`, and `(G, i)` a
deformation of `Γ` to a local ring `B` whose maximal ideal `m` satisfies `m ^ (s + 1) = 0`. An
endomorphism `f` of `Γ` with `f(X) ≡ X` modulo `X ^ (p ^ (n (s + 1)))` lifts to exactly one
endomorphism of `G`, and its linear coefficient is `1`.
-/

noncomputable section

open MvPowerSeries IsLocalRing

namespace ComplementaryLemmas.FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Base change of a homomorphism of formal group laws along a ring homomorphism. -/
def mapHom (φ : R →+* S) {F G : FormalGroup R} (α : F.Hom G) : (F.map φ).Hom (G.map φ) where
  toPowerSeries := PowerSeries.map φ α.toPowerSeries
  constantCoeff_eq_zero := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, α.constantCoeff_eq_zero, map_zero]
  map_add := by
    have hX (i : Fin 2) : constantCoeff
        (α.toPowerSeries.subst (X i : MvPowerSeries (Fin 2) R)) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ α.constantCoeff_eq_zero
    have h := congrArg (MvPowerSeries.map φ) α.map_add
    rw [PowerSeries.map_subst (hasSubst_law F), map_subst (hasSubst_of_constantCoeff_zero hX)] at h
    refine h.trans ?_
    rw [FormalGroup.map_toPowerSeries]
    congr 1
    funext i
    rw [PowerSeries.map_subst (PowerSeries.HasSubst.X i), map_X]

/-- The `n`-series of the base change is the base change of the `n`-series. -/
theorem nSeries_map (F : FormalGroup R) (φ : R →+* S) (n : ℕ) :
    (F.map φ).nSeries n = PowerSeries.map φ (F.nSeries n) := by
  rw [nSeries_eq, nSeries_eq]
  refine (congrArg Subtype.val (a₁ := mapPoint F φ Unit _) ?_).symm
  rw [map_nsmul]
  congr 1
  exact Subtype.ext (PowerSeries.map_X φ)

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

/-- Base change keeps the height. -/
theorem hasHeight_map [CharP R p] [CharP S p] {F : FormalGroup R} (h : F.HasHeight p n)
    (φ : R →+* S) : (F.map φ).HasHeight p n :=
  ⟨fun k hk ↦ by rw [nSeries_map, PowerSeries.coeff_map, h.1 k hk, map_zero], by
    rw [nSeries_map, PowerSeries.coeff_map]
    exact h.2.map φ⟩

/-- An endomorphism of `F` is one of each formal group equal to `F`, with the same series. -/
theorem exists_cast_hom {F G : FormalGroup R} (e : F = G) (α : F.Hom F) :
    ∃ β : G.Hom G, β.toPowerSeries = α.toPowerSeries := e ▸ ⟨α, rfl⟩

/-- The value of `n x + y` depends only on the values of `x` and `y`, for equal formal groups. -/
theorem val_nsmul_add_congr {F G : FormalGroup R} (e : F = G) {σ : Type*} (n : ℕ)
    {x y : F.Point σ} {x' y' : G.Point σ} (hx : x.val = x'.val) (hy : y.val = y'.val) :
    (n • x + y).val = (n • x' + y').val := by
  subst e
  rw [Subtype.ext hx, Subtype.ext hy]

variable {k : Type*} [Field k] [CharP k p] {Γ : FormalGroup.FGL k} {B : Type*} [CommRing B]
  [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]

/-- Let `(G, i)` be a deformation of a law `Γ` of height `n` to a local ring `B` with
`m ^ (s + 1) = 0`. An endomorphism `f` of `Γ` with `f(X) ≡ X` modulo `X ^ (p ^ (n (s + 1)))` lifts
to an endomorphism of `G` with linear coefficient `1`. -/
theorem exists_hom_lift_of_coeff (hΓ : Γ.toFormalGroup.HasHeight p n) {s : ℕ}
    (hs : maximalIdeal B ^ (s + 1) = ⊥) (Y : FormalGroup.Def Γ B)
    (f : Γ.toFormalGroup.Hom Γ.toFormalGroup) (hf : ∀ j < p ^ (n * (s + 1)),
      PowerSeries.coeff j f.toPowerSeries = PowerSeries.coeff j PowerSeries.X) :
    ∃ γ : Y.G.toFormalGroup.Hom Y.G.toFormalGroup,
      PowerSeries.map (residue B) γ.toPowerSeries = PowerSeries.map Y.i f.toPowerSeries ∧
        PowerSeries.coeff 1 γ.toPowerSeries = 1 := by
  obtain ⟨e, u, he, hu⟩ := exists_hom_sub f (FormalGroup.Hom.id Γ.toFormalGroup)
  obtain ⟨h, hh⟩ := exists_eq_pow_nsmul hΓ (s + 1) e fun j hj ↦ by
    have h1 : PowerSeries.X ^ p ^ (n * (s + 1)) ∣ f.toPowerSeries - PowerSeries.X :=
      PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ by rw [map_sub, hf m hm, sub_self]
    exact PowerSeries.X_pow_dvd_iff.1 (hu ▸ h1.mul_right _) j hj
  have e1 : Γ.toFormalGroup.map Y.i = Y.G.toFormalGroup.map (residue B) :=
    congrArg FormalGroup.FGL.toFormalGroup Y.reduction
  obtain ⟨h', hh'⟩ := exists_cast_hom e1 (mapHom Y.i h)
  have hp0 : residue B p = 0 := by
    have : (p : ResidueField B) = 0 := by rw [← map_natCast Y.i, CharP.cast_eq_zero, map_zero]
    rw [map_natCast, this]
  have hker : RingHom.ker (residue B) = maximalIdeal B := ker_residue
  obtain ⟨β, hβ, c, hc⟩ := exists_hom_lift (F := Y.G.toFormalGroup) residue_surjective (s := s + 1)
    hp0 (by rw [hker, pow_succ, hs, Ideal.bot_mul]) h'
  obtain ⟨γ, hγ⟩ := exists_hom_add β (FormalGroup.Hom.id Y.G.toFormalGroup)
  refine ⟨γ, ?_, ?_⟩
  · have h1 : mapPoint Y.G.toFormalGroup (residue B) Unit (pointOfHom γ) =
        p ^ (s + 1) • pointOfHom h' + pointOfHom (FormalGroup.Hom.id _) := by
      rw [hγ, map_add, hβ]
      congr 1
      exact Subtype.ext (PowerSeries.map_X _)
    have h2 : mapPoint Γ.toFormalGroup Y.i Unit (pointOfHom f) =
        p ^ (s + 1) • pointOfHom (mapHom Y.i h) + pointOfHom (FormalGroup.Hom.id _) := by
      rw [he, map_add, hh, map_nsmul]
      congr 1
      exact Subtype.ext (PowerSeries.map_X _)
    exact (congrArg Subtype.val h1).trans ((val_nsmul_add_congr e1.symm _ hh' rfl).trans
      (congrArg Subtype.val h2).symm)
  · have h1 := (coeff_add_of_constantCoeff Y.G.toFormalGroup (constantCoeff_pointOfHom β)
      (constantCoeff_pointOfHom (FormalGroup.Hom.id _))).2
    rw [← hγ] at h1
    refine h1.trans ?_
    have h2 : (p : B) ^ (s + 1) = 0 := by
      have : (p : B) ^ (s + 1) ∈ maximalIdeal B ^ (s + 1) :=
        Ideal.pow_mem_pow (by rw [← hker]; exact hp0) _
      rwa [hs] at this
    have h3 : PowerSeries.coeff 1 (pointOfHom β).val = 0 := hc.trans (by rw [h2, zero_mul])
    rw [h3, _root_.zero_add]
    exact PowerSeries.coeff_one_X

end ComplementaryLemmas.FormalGroup
