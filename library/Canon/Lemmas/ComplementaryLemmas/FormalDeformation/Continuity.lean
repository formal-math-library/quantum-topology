import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Lifting
import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Truncation

/-!
# Automorphisms near the identity act almost trivially on the Lubin–Tate ring

Let `E` be the universal deformation ring of a formal group law `Γ` of height `n` over a perfect
field of characteristic `p`. An automorphism `f` of `Γ` with `f(X) ≡ X` modulo
`X ^ (p ^ (n (s + 1)))` acts trivially on `E / m ^ (s + 1)`, and the isomorphism that lifts it has
linear coefficient `1` modulo `m ^ (s + 1)`.
-/

noncomputable section

universe u v

open MvPowerSeries IsLocalRing FormalGroup CategoryTheory

namespace ComplementaryLemmas.FormalGroup

section Iso

variable {R : Type*} [CommRing R] {F G : FormalGroup R}

/-- A homomorphism of formal group laws with invertible linear coefficient is an isomorphism. -/
def isoOfHom (α : F.Hom G) (h : IsUnit (PowerSeries.coeff 1 α.toPowerSeries)) :
    FormalGroup.Iso F G :=
  have h0 := α.constantCoeff_eq_zero
  have hv0 := PowerSeries.constantCoeff_substInvOfIsUnit α.toPowerSeries h
  { hom := α.toPowerSeries
    inv := α.toPowerSeries.substInvOfIsUnit h
    constantCoeff_hom := h0
    constantCoeff_inv := hv0
    inv_subst_hom := PowerSeries.subst_substInvOfIsUnit_left _ h0 h
    hom_subst_inv := PowerSeries.subst_substInvOfIsUnit_right _ h0 h
    map_hom := α.map_add
    map_inv := by
      set v := α.toPowerSeries.substInvOfIsUnit h
      have hb0 (w : PowerSeries R) (hw : w.constantCoeff = 0) (i : Fin 2) :
          constantCoeff (w.subst (X i : MvPowerSeries (Fin 2) R)) = 0 :=
        PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) w hw
      have hb := hasSubst_of_constantCoeff_zero (hb0 v hv0)
      have h1 := congrArg (MvPowerSeries.subst fun i ↦ v.subst (X i : MvPowerSeries (Fin 2) R))
        α.map_add
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (hb0 _ h0)) hb] at h1
      have h2 : (fun i ↦ MvPowerSeries.subst (fun i ↦ v.subst (X i : MvPowerSeries (Fin 2) R))
          (α.toPowerSeries.subst (X i : MvPowerSeries (Fin 2) R))) = X := by
        funext i
        rw [PowerSeries.subst, subst_comp_subst_apply (PowerSeries.HasSubst.X i).const hb,
          subst_X hb]
        change α.toPowerSeries.subst (v.subst (X i : MvPowerSeries (Fin 2) R)) = X i
        rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hv0)
          (PowerSeries.HasSubst.X i), PowerSeries.subst_substInvOfIsUnit_right _ h0 h,
          PowerSeries.subst_X (PowerSeries.HasSubst.X i)]
      rw [h2, subst_self, id] at h1
      have h3 : constantCoeff (F.toPowerSeries.subst fun i ↦
          v.subst (X i : MvPowerSeries (Fin 2) R)) = 0 :=
        constantCoeff_subst_eq_zero hb (hb0 v hv0) F.zero_constantCoeff
      have hy := PowerSeries.HasSubst.of_constantCoeff_zero h3
      have h4 : MvPowerSeries.subst (fun i ↦ v.subst (X i : MvPowerSeries (Fin 2) R))
          (α.toPowerSeries.subst F.toPowerSeries) = α.toPowerSeries.subst
            (F.toPowerSeries.subst fun i ↦ v.subst (X i : MvPowerSeries (Fin 2) R)) :=
        subst_comp_subst_apply (hasSubst_law F).const hb _
      rw [← h1, h4]
      change v.subst (α.toPowerSeries.subst (F.toPowerSeries.subst fun i ↦
        v.subst (X i : MvPowerSeries (Fin 2) R))) = _
      rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' h0) hy,
        PowerSeries.subst_substInvOfIsUnit_left _ h0 h, PowerSeries.subst_X hy] }

/-- The linear coefficients of an isomorphism and of its inverse are inverse to each other. -/
theorem coeff_one_hom_mul_inv (e : FormalGroup.Iso F G) :
    PowerSeries.coeff 1 e.hom * PowerSeries.coeff 1 e.inv = 1 := by
  obtain ⟨a, ha⟩ := PowerSeries.X_dvd_iff.2 e.constantCoeff_hom
  obtain ⟨b, hb⟩ := PowerSeries.X_dvd_iff.2 e.constantCoeff_inv
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' e.constantCoeff_inv
  have h := e.hom_subst_inv
  rw [ha, PowerSeries.subst_mul hs, PowerSeries.subst_X hs] at h
  have h1 : PowerSeries.X * (b * a.subst e.inv) = PowerSeries.X * 1 := by
    rw [← mul_assoc, ← hb, h, mul_one]
  have h2 := congrArg PowerSeries.constantCoeff (PowerSeries.X_mul_cancel h1)
  have h3 : PowerSeries.constantCoeff (PowerSeries.subst e.inv a) = PowerSeries.constantCoeff a :=
    constantCoeff_subst_of_forall hs.const (fun _ ↦ e.constantCoeff_inv) a
  rw [map_mul, h3, map_one] at h2
  have h4 (r : PowerSeries R) :
      PowerSeries.coeff 1 (PowerSeries.X * r) = PowerSeries.constantCoeff r := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_succ_X_mul 0]
  rw [ha, hb, h4, h4, mul_comm, h2]

end Iso

/-- A homomorphism into `G` is one into each formal group equal to `G`, with the same series. -/
theorem exists_cast_target {R : Type*} [CommRing R] {F G G' : FormalGroup R} (e : G = G')
    (α : F.Hom G) : ∃ β : F.Hom G', β.toPowerSeries = α.toPowerSeries := e ▸ ⟨α, rfl⟩

/-- The homomorphism underlying an isomorphism. -/
def homOfIso {R : Type*} [CommRing R] {F G : FormalGroup R} (e : FormalGroup.Iso F G) : F.Hom G :=
  ⟨e.hom, e.constantCoeff_hom, e.map_hom⟩

section Quotient

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ} {Γ : FGL k}
  {E : Type v} [CommRing E] [IsLocalRing E] [IsAdicComplete (maximalIdeal E) E]

/-- Let `(G, i)` be a universal deformation of `Γ` to `E`, `φ : E → E` a local homomorphism that is
the identity on the residue field, and `g : G → φ_* G` an isomorphism lifting an endomorphism `f` of
`Γ` with `f(X) ≡ X` modulo `X ^ (p ^ (n (s + 1)))`. Then `φ` is the identity modulo `m ^ (s + 1)`,
and `g` has linear coefficient `1` modulo `m ^ (s + 1)`. -/
theorem sub_mem_of_isUniversal (hΓ : Γ.toFormalGroup.HasHeight p n) {X : Def Γ E}
    (hX : X.IsUniversal) (φ : E →+* E) [IsLocalHom φ]
    (hi : (ResidueField.map φ).comp X.i = X.i) (g : X.G ⟶ (X.baseChange φ).G)
    (f : Γ.toFormalGroup.Hom Γ.toFormalGroup)
    (hg : PowerSeries.map (residue E) (FormalGroup.Iso.hom g) = PowerSeries.map X.i f.toPowerSeries)
    (s : ℕ) (hf : ∀ j < p ^ (n * (s + 1)),
      PowerSeries.coeff j f.toPowerSeries = PowerSeries.coeff j PowerSeries.X) :
    (Ideal.Quotient.mk (maximalIdeal E ^ (s + 1))).comp φ =
        Ideal.Quotient.mk (maximalIdeal E ^ (s + 1)) ∧
      PowerSeries.coeff 1 (FormalGroup.Iso.hom g) - 1 ∈ maximalIdeal E ^ (s + 1) := by
  have := isLocalRing_truncation E s
  have hs := maximalIdeal_truncation_pow E s
  have : IsAdicComplete (maximalIdeal (E ⧸ maximalIdeal E ^ (s + 1)))
    (E ⧸ maximalIdeal E ^ (s + 1)) := isAdicComplete_of_pow_eq_bot hs
  set π := Ideal.Quotient.mk (maximalIdeal E ^ (s + 1)) with hπ
  have : IsLocalHom π := .of_surjective π Ideal.Quotient.mk_surjective
  obtain ⟨γ, hγ, hγ1⟩ := exists_hom_lift_of_coeff hΓ hs (X.baseChange π) f hf
  let e : (X.baseChange π).G ⟶ (X.baseChange π).G := isoOfHom γ (by rw [hγ1]; exact isUnit_one)
  let gπ : (X.baseChange π).G ⟶ (X.baseChange (π.comp φ)).G := (FGL.baseChange π).map g
  have hres : PowerSeries.map (residue _) (FormalGroup.Iso.hom gπ) =
      PowerSeries.map (residue _) γ.toPowerSeries := by
    rw [hγ]
    refine PowerSeries.ext fun m ↦ ?_
    have h := congrArg (fun q ↦ ResidueField.map π (PowerSeries.coeff m q)) hg
    simp only [PowerSeries.coeff_map] at h ⊢
    exact h
  have h1 : π.comp φ = π := by
    refine (hX _ (X.baseChange π)).unique ⟨inferInstance, ⟨?_⟩⟩ ⟨inferInstance, ⟨𝟙 _⟩⟩
    refine Def.StarIso.mk (Groupoid.inv gπ ≫ e) ?_ ?_
    · change (ResidueField.map (π.comp φ)).comp X.i = (ResidueField.map π).comp X.i
      rw [ResidueField.map_comp, RingHom.comp_assoc, hi]
    · have hs' := PowerSeries.HasSubst.of_constantCoeff_zero' (FormalGroup.Iso.constantCoeff_inv gπ)
      change PowerSeries.map (residue _) (γ.toPowerSeries.subst (FormalGroup.Iso.inv gπ)) = _
      have h2 (q : PowerSeries (E ⧸ maximalIdeal E ^ (s + 1))) : PowerSeries.map (residue _)
          (q.subst (FormalGroup.Iso.inv gπ)) = (PowerSeries.map (residue _) q).subst
            (PowerSeries.map (residue _) (FormalGroup.Iso.inv gπ)) := PowerSeries.map_subst hs' q
      rw [h2, ← hres, ← h2, FormalGroup.Iso.hom_subst_inv, PowerSeries.map_X]
  refine ⟨h1, ?_⟩
  have e1 : (X.baseChange (π.comp φ)).G.toFormalGroup = (X.baseChange π).G.toFormalGroup :=
    congrArg X.G.toFormalGroup.map h1
  obtain ⟨δ, hδ⟩ := exists_cast_target e1 (homOfIso gπ)
  have hδ' : δ.toPowerSeries = FormalGroup.Iso.hom gπ := hδ
  have : CharP (ResidueField (E ⧸ maximalIdeal E ^ (s + 1))) p :=
    charP_of_injective_ringHom (X.baseChange π).i.injective p
  have hF : ((X.baseChange π).G.toFormalGroup.map (residue _)).HasHeight p n := by
    have e2 : Γ.toFormalGroup.map (X.baseChange π).i =
        (X.baseChange π).G.toFormalGroup.map (residue _) :=
      congrArg FGL.toFormalGroup (X.baseChange π).reduction
    exact e2 ▸ hasHeight_map hΓ (X.baseChange π).i
  have h2 : δ = γ := by
    refine hom_ext_of_map residue_surjective (s := s) ?_ hF ?_
    · rw [ker_residue, hs]
    · rw [hδ', hres]
  have h3 : PowerSeries.coeff 1 (FormalGroup.Iso.hom gπ) = 1 := by
    rw [← hδ', h2, hγ1]
  have h4 : π (PowerSeries.coeff 1 (FormalGroup.Iso.hom g)) = 1 :=
    (PowerSeries.coeff_map π 1 (FormalGroup.Iso.hom g)).symm.trans h3
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ← hπ, h4, sub_self]

end Quotient

section LubinTate

variable {p n : ℕ} [Fact p.Prime] {X : FG.{u} p n}

/-- An automorphism of `(k, Γ)` that is the identity on `k` and agrees with `X` below degree
`p ^ (n (s + 1))` acts trivially on `E / m ^ (s + 1)`, and every isomorphism that lifts it has
linear coefficient `1` modulo `m ^ (s + 1)`. -/
theorem lubinTate_sub_mem {U : ∀ X : FG.{u} p n, UniversalDeformation.{u, u} X.Γ}
    (L : LubinTateFunctor U) (s : ℕ) {α : X ⟶ X} (hσ : FG.Hom.ringHom α = RingHom.id X.k)
    (hα : ∀ j < p ^ (n * (s + 1)), PowerSeries.coeff j (FormalGroup.Iso.hom (FG.Hom.iso α)) =
      PowerSeries.coeff j PowerSeries.X) :
    (∀ a, L.map α a - a ∈ maximalIdeal (U X).E ^ (s + 1)) ∧
      ∀ g : (U X).toDef.G ⟶ (FGL.baseChange (L.map α)).obj (U X).toDef.G,
        PowerSeries.map (residue (U X).E) (FormalGroup.Iso.hom g) =
          PowerSeries.map (U X).toDef.i (FormalGroup.Iso.hom (FG.Hom.iso α)) →
        PowerSeries.coeff 1 (FormalGroup.Iso.hom g) - 1 ∈ maximalIdeal (U X).E ^ (s + 1) := by
  have := L.isLocalHom_map α
  obtain ⟨hi, g, hg⟩ := L.isPushforward_map α
  have e : ((FGL.baseChange (FG.Hom.ringHom α)).obj X.Γ).toFormalGroup = X.Γ.toFormalGroup := by
    rw [hσ]
    refine FormalGroup.ext ?_
    exact RingHom.congr_fun MvPowerSeries.map_id _
  obtain ⟨f, hf⟩ := exists_cast_target e (homOfIso (FG.Hom.iso α))
  have hf' : f.toPowerSeries = FormalGroup.Iso.hom (FG.Hom.iso α) := hf
  have hi' : (ResidueField.map (L.map α)).comp (U X).toDef.i = (U X).toDef.i := by
    refine hi.trans ?_
    rw [hσ, RingHom.comp_id]
  rw [← hf'] at hg hα
  refine ⟨fun a ↦ ?_, fun g' hg' ↦ ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact RingHom.congr_fun (sub_mem_of_isUniversal X.hasHeight (U X).isUniversal (L.map α) hi' g f
      hg s hα).1 a
  · rw [← hf'] at hg'
    exact (sub_mem_of_isUniversal X.hasHeight (U X).isUniversal (L.map α) hi' g' f hg' s hα).2

end LubinTate

end ComplementaryLemmas.FormalGroup
