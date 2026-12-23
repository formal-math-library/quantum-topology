/-
Irreducible sectors between commutative defects.
-/
import Canon.Lemmas.ConformalNet.TrivialEnds
import Canon.Lemmas.VonNeumann.MinimalProjection
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# Irreducible sectors between commutative defects

Let `D` and `E` be defects between trivial nets whose algebras are commutative. On a sector from `D`
to `E` all intervals then act by commuting operators. So an irreducible sector is a line.

## Main definitions

* `FieldTheoryResults.ConformalNets.DefectSector.ofHom`: an intertwiner as a morphism over the identities of
  both defects.

## Main results

* `ConformalNet.Sector.finrank_space_eq_one`: an irreducible sector is a line.
* `FieldTheoryResults.ConformalNets.DefectSector.finrank_space_eq_one`: the same in the category of sectors.
-/

open CategoryTheory VonNeumannAlgebra

noncomputable section

namespace ConformalNet

/-- The part of a bicoloured interval in the standard one. -/
def BiInterval.cut (I : BiInterval) : BiInterval where
  lo := max I.lo (-1)
  hi := min I.hi 1
  lt := (max_lt I.lo_neg (by norm_num)).trans (lt_min I.hi_pos zero_lt_one)
  white_part := max_lt I.lo_neg (by norm_num)
  black_part := lt_min I.hi_pos zero_lt_one
  positive := I.positive

namespace Sector

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {D E : BicolouredNet Net.trivial Net.trivial}

/-- Every interval around the upper defect point acts as the upper half does. -/
theorem exists_upper_eq (hD : D.IsDefect) (H : Sector D E) {I : BiInterval} (hI : I.IsUpper)
    (x : (D.alg I).Elements) :
    ∃ y, H.upper I hI x = H.upper BiInterval.standard BiInterval.isUpper_standard y := by
  have hK : I.cut.IsUpper := ⟨hI.1, lt_max_of_lt_right (by norm_num), min_lt_of_right_lt
    (by norm_num)⟩
  obtain ⟨z, rfl⟩ := hD.surjective_map_of_trivial (BiInterval.Emb.incl (I := I.cut)
    (le_max_left _ _) (min_le_left _ _)) x
  exact ⟨D.map (BiInterval.Emb.incl (I := I.cut) (J := BiInterval.standard) (le_max_right _ _)
    (min_le_right _ _)) z, (H.upper_incl hK hI _ _ z).trans (H.upper_incl hK _ _ _ z).symm⟩

/-- Every interval around the lower defect point acts as the lower half does. -/
theorem exists_lower_eq (hE : E.IsDefect) (H : Sector D E) {I : BiInterval} (hI : I.IsLower)
    (x : (E.alg I).Elements) :
    ∃ y, H.lower I hI x =
      H.lower BiInterval.standard.reverse BiInterval.isLower_standard_reverse y := by
  have hK : I.cut.IsLower := ⟨hI.1, lt_max_of_lt_right (by norm_num), min_lt_of_right_lt
    (by norm_num)⟩
  obtain ⟨z, rfl⟩ := hE.surjective_map_of_trivial (BiInterval.Emb.incl (I := I.cut)
    (le_max_left _ _) (min_le_left _ _)) x
  exact ⟨E.map (BiInterval.Emb.incl (I := I.cut) (J := BiInterval.standard.reverse)
    (le_max_right _ _) (min_le_right _ _)) z,
    (H.lower_incl hK hI _ _ z).trans (H.lower_incl hK _ _ _ z).symm⟩

/-- The scalars act as multiples of the identity. -/
theorem map_scalar {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : scalarAlgebra.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)) (x : scalarAlgebra.Elements) :
    π x = Exchange.value x • 1 := by
  have hx : x = Exchange.value x • (1 : scalarAlgebra.Elements) :=
    Subtype.ext (ContinuousLinearMap.ext_ring (mul_one (Exchange.value x)).symm)
  exact (congrArg π hx).trans ((map_smul π _ _).trans (congrArg _ (map_one π)))

/-- **An irreducible sector between commutative defects is a line.** -/
theorem finrank_space_eq_one (hD : D.IsDefect) (hE : E.IsDefect)
    (hD' : ∀ I (x y : (D.alg I).Elements), x * y = y * x)
    (hE' : ∀ I (x y : (E.alg I).Elements), x * y = y * x) (H : Sector D E) [Nontrivial H.space]
    (h : ∀ f : Hom H H, f.toCLM * f.toCLM = f.toCLM → f.toCLM = 0 ∨ f.toCLM = 1) :
    Module.finrank ℂ H.space = 1 := by
  let π := H.upper BiInterval.standard BiInterval.isUpper_standard
  let ρ := H.lower BiInterval.standard.reverse BiInterval.isLower_standard_reverse
  let S : Set (H.space →L[ℂ] H.space) := Set.range π ∪ Set.range ρ
  have hS : ∀ g ∈ S, star g ∈ S := by
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact Or.inl ⟨star x, map_star π x⟩
    · exact Or.inr ⟨star x, map_star ρ x⟩
  have hπρ : ∀ x y, π x * ρ y = ρ y * π x := H.upper_lower_comm _ _
    (by norm_num [BiInterval.standard, BiInterval.reverse])
    (by norm_num [BiInterval.standard, BiInterval.reverse])
  let R := ofCommutant S
  have hR : ∀ {z}, z ∈ R ↔ ∀ g ∈ S, g * z = z * g := mem_ofCommutant_of_star_mem hS
  have hSR : ∀ g ∈ S, g ∈ R := fun g hg => hR.2 fun g' hg' => by
    rcases hg with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hg' with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [← map_mul, hD', map_mul]
    · exact (hπρ x y).symm
    · exact hπρ y x
    · rw [← map_mul, hE', map_mul]
  have hmin : ∀ e ∈ R, IsStarProjection e → e = 0 ∨ e = 1 := fun e he hp => by
    have hc : ∀ c : ℂ, e * (c • 1) = (c • 1) * e := fun c => by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    exact h ⟨e, fun J hJ x => (congrArg (e * ·) (map_scalar _ x)).trans ((hc _).trans
        (congrArg (· * e) (map_scalar _ x)).symm),
      fun J hJ x => (congrArg (e * ·) (map_scalar _ x)).trans ((hc _).trans
        (congrArg (· * e) (map_scalar _ x)).symm),
      fun I hI x => by
        obtain ⟨y, hy⟩ := H.exists_upper_eq hD hI x
        rw [hy]
        exact (hR.1 he _ (Or.inl ⟨y, rfl⟩)).symm,
      fun I hI x => by
        obtain ⟨y, hy⟩ := H.exists_lower_eq hE hI x
        rw [hy]
        exact (hR.1 he _ (Or.inr ⟨y, rfl⟩)).symm⟩ hp.isIdempotentElem
  have hsc : ∀ g ∈ R, ∃ c : ℂ, g = c • 1 := fun g hg => by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_minimalProjection R (f := 1) (IsStarProjection.one _)
      (one_mem R) (fun e he hp _ => hmin e he hp) hg
    exact ⟨c, by rwa [one_mul, mul_one] at hc⟩
  obtain ⟨v, hv⟩ : ∃ v : H.space, ‖v‖ = 1 := exists_norm_eq _ zero_le_one
  have hv0 : v ≠ 0 := fun e => by simp [e] at hv
  let e : H.space →L[ℂ] H.space := (ℂ ∙ v).starProjection
  have he : e = 0 ∨ e = 1 := hmin e (hR.2 fun g hg => by
    obtain ⟨c, rfl⟩ := hsc g (hSR g hg)
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]) isStarProjection_starProjection
  have hev : e v = v := Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self v)
  refine (finrank_eq_one_iff_of_nonzero' v hv0).2 fun w => Submodule.mem_span_singleton.1 ?_
  have he1 : e = 1 := he.resolve_left fun e0 => hv0 (by rw [← hev, e0]; rfl)
  exact Submodule.starProjection_eq_self_iff.1 (congrArg (fun T : H.space →L[ℂ] H.space => T w) he1)

end Sector

end ConformalNet

namespace FieldTheoryResults.ConformalNets.DefectSector

open ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : FiniteNet} {D E : Defect A B}

/-- An intertwiner as a morphism over the identities of both defects. -/
def ofHom {H K : DefectSector D E} (f : Sector.Hom H.sector K.sector) :
    (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, K⟩ where
  src := NetIso.id _
  tgt := NetIso.id _
  upper := DefectIsoOver.id _
  lower := DefectIsoOver.id _
  toCLM := f.toCLM
  comm_white := f.comm_white
  comm_black := f.comm_black
  comm_upper := f.comm_upper
  comm_lower := f.comm_lower

/-- A morphism over the identities of both defects is an intertwiner. -/
theorem exists_ofHom_eq {H K : DefectSector D E}
    {f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, K⟩}
    (hu : SectorObj.upperFunctor.map f = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map f = 𝟙 (⟨A, B, E⟩ : DefectObj)) : ∃ g, f = ofHom g := by
  have hs : f.src = NetIso.id A.net := congrArg DefectHom.src hu
  have ht : f.tgt = NetIso.id B.net := congrArg DefectHom.tgt hu
  have hu' : ∀ I x, f.upper.hom I x = x := fun I x =>
    congrArg (fun g : DefectHom ⟨A, B, D⟩ ⟨A, B, D⟩ => g.iso.hom I x) hu
  have hl' : ∀ I x, f.lower.hom I x = x := fun I x =>
    congrArg (fun g : DefectHom ⟨A, B, E⟩ ⟨A, B, E⟩ => g.iso.hom I x) hl
  exact ⟨⟨f.toCLM, fun J h x => (f.comm_white J h x).trans (by rw [hs]; rfl),
    fun J h x => (f.comm_black J h x).trans (by rw [ht]; rfl),
    fun I h x => (f.comm_upper I h x).trans (by rw [hu']),
    fun I h x => (f.comm_lower I h x).trans (by rw [hl'])⟩, SectorHom.ext hs ht hu' hl' rfl⟩

/-- Morphisms over identities with the same map are equal. -/
theorem ofHom_eq {H K : DefectSector D E} {f g : Sector.Hom H.sector K.sector}
    (h : f.toCLM = g.toCLM) : ofHom f = ofHom g :=
  SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) h

/-- **An irreducible sector between commutative defects of trivial nets is a line.** Irreducible ones
have exactly one idempotent endomorphism besides the identity. -/
theorem finrank_space_eq_one (hA : A.net = Net.trivial) (hB : B.net = Net.trivial)
    (hD : ∀ I (x y : (D.net.alg I).Elements), x * y = y * x)
    (hE : ∀ I (x y : (E.net.alg I).Elements), x * y = y * x) (H : DefectSector D E)
    (hH : ∃! e : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, H⟩, e ≠ 𝟙 _ ∧ e ≫ e = e ∧
      SectorObj.upperFunctor.map e = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map e = 𝟙 (⟨A, B, E⟩ : DefectObj)) :
    Module.finrank ℂ H.sector.space = 1 := by
  obtain ⟨_, hA₁, hA₂⟩ := A
  obtain ⟨_, hB₁, hB₂⟩ := B
  obtain rfl : _ = Net.trivial := hA
  obtain rfl : _ = Net.trivial := hB
  obtain ⟨e, ⟨he, -, hu, hl⟩, h⟩ := hH
  obtain ⟨g, rfl⟩ := exists_ofHom_eq hu hl
  let i : Sector.Hom H.sector H.sector :=
    ⟨ContinuousLinearMap.id ℂ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩
  have hn : Nontrivial H.sector.space := not_subsingleton_iff_nontrivial.1 fun _ =>
    he (ofHom_eq (g := i) (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _))
  have h' : ∀ f : Sector.Hom H.sector H.sector, f.toCLM * f.toCLM = f.toCLM → f.toCLM ≠ 1 →
      f.toCLM = g.toCLM := fun f hf h₁ =>
    congrArg SectorHom.toCLM (h (ofHom f) ⟨fun e => h₁ (congrArg SectorHom.toCLM e),
      SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) hf, rfl, rfl⟩)
  have h0 : ∀ T : H.sector.space →L[ℂ] H.sector.space, 0 ∘L T = T ∘L 0 := fun T =>
    (ContinuousLinearMap.zero_comp T).trans (ContinuousLinearMap.comp_zero T).symm
  have hz : g.toCLM = 0 := (h' ⟨0, fun _ _ _ => h0 _, fun _ _ _ => h0 _, fun _ _ _ => h0 _,
    fun _ _ _ => h0 _⟩ (mul_zero _) zero_ne_one).symm
  refine H.sector.finrank_space_eq_one D.isDefect E.isDefect hD hE fun f hf => ?_
  by_cases h₁ : f.toCLM = 1
  · exact Or.inr h₁
  · exact Or.inl ((h' f hf h₁).trans hz)

end FieldTheoryResults.ConformalNets.DefectSector
