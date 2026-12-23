/-
Irreducible sectors between diagonal operators.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IrreducibleSectors
import Canon.Models.ConformalNet.SmallDefects
import Canon.Models.FurtherNotions.ConformalNets.ConstantSector

/-!
# Irreducible sectors between diagonal operators

The diagonal operators on the plane are a constant defect between trivial nets. A sector from it to
itself is a space with two commuting projections. It is irreducible exactly when it is a line, on
which one entry of a diagonal operator acts above and one below.

## Main definitions

* `FieldTheoryResults.ConformalNets.DiagonalSectors.line`: the four lines.

## Main results

* `FieldTheoryResults.ConformalNets.DiagonalSectors.exists_line`: an irreducible sector is one of them.
* `FieldTheoryResults.ConformalNets.DiagonalSectors.exists_irreducible`: the same in the category of sectors.
-/

open CategoryTheory ConformalNet ConformalNet.Constant VonNeumannAlgebra FurtherNotions.ConstantSector
open FieldTheoryResults.ConformalNets.DefectSector (ofHom exists_ofHom_eq ofHom_eq)

noncomputable section

namespace FieldTheoryResults.ConformalNets.DiagonalSectors

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The characters of the diagonal operators: the first entry and the second one. -/
def entryHom (b : Bool) : NormalStarAlgHom diagAlgebra.alg scalarAlgebra.alg :=
  bif b then character else character.comp swap

/-- The line on which one entry of a diagonal operator acts above and one below, the first entry
for `true`. -/
def line (b c : Bool) : Sector diag diag :=
  Constant.sector isCommutative_diag isCommutative_diag ℂ
    (scalarAlgebra.alg.toStarSubalgebra.subtype.comp (entryHom b).toStarAlgHom)
    (scalarAlgebra.alg.toStarSubalgebra.subtype.comp (entryHom c).toStarAlgHom)
    (entryHom b).isNormal (entryHom c).isNormal
    fun _ _ => congrArg Subtype.val (scalarAlgebra_mul_comm _ _)

/-- An entry of a diagonal operator. -/
def value (b : Bool) (x : diagAlgebra.Elements) : ℂ := coeff ((entryHom b).toStarAlgHom x)

/-- The value of a multiple of the unit. -/
theorem coeff_smul (c : ℂ) : coeff (c • (1 : scalarAlgebra.Elements)) = c :=
  show c * 1 = c from mul_one c

/-- The entries of a diagonal operator. -/
theorem value_eq {x : diagAlgebra.Elements} {d : Fin 2 → ℂ}
    (h : (x.1 : StandardForm.C2 →L[ℂ] StandardForm.C2) = StandardForm.diagOp d) (b : Bool) :
    value b x = bif b then d 0 else d 1 := by
  cases b
  · refine (coeff_smul _).trans ((entry_eq (d := fun i => d (Equiv.swap (0 : Fin 2) 1 i)) ?_).trans
      (by simp))
    exact (congrArg swapUnitary.conjStarAlgEquiv h).trans (conj_swapUnitary_diagOp d)
  · exact (coeff_smul _).trans (entry_eq h)

/-- A diagonal operator is a combination of the two projections. -/
theorem eq_add (x : diagAlgebra.Elements) :
    x = value true x • firstProjection + value false x • (1 - firstProjection) := by
  obtain ⟨d, hd⟩ := StandardForm.exists_eq_diagOp x.2
  rw [value_eq hd, value_eq hd]
  refine Subtype.ext (hd.trans (ContinuousLinearMap.ext fun v => ?_))
  show _ = (d 0 • StandardForm.diagOp ![1, 0] + d 1 • (1 - StandardForm.diagOp ![1, 0])) v
  ext i
  fin_cases i <;> simp [StandardForm.diagOp_apply]

/-- The action of the diagonal operators above. -/
abbrev above (H : Sector diag diag) : diagAlgebra.Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space) :=
  H.upper BiInterval.standard BiInterval.isUpper_standard

/-- The action of the diagonal operators below. -/
abbrev below (H : Sector diag diag) : diagAlgebra.Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space) :=
  H.lower BiInterval.standard.reverse BiInterval.isLower_standard_reverse

/-- A map that carries the actions of the first projection over is an intertwiner. -/
theorem exists_hom {H L : Sector diag diag} (T : H.space →L[ℂ] L.space)
    (ha : T ∘L above H firstProjection = above L firstProjection ∘L T)
    (hb : T ∘L below H firstProjection = below L firstProjection ∘L T) :
    ∃ f : Sector.Hom H L, f.toCLM = T := by
  have h : ∀ (π : diagAlgebra.Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space))
      (ρ : diagAlgebra.Elements →⋆ₐ[ℂ] (L.space →L[ℂ] L.space)),
      T ∘L π firstProjection = ρ firstProjection ∘L T → ∀ x, T ∘L π x = ρ x ∘L T := by
    intro π ρ hP x
    rw [eq_add x]
    simp only [map_add, map_smul, map_sub, map_one, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hP]
    rfl
  exact exists_hom_eq (M := diagAlgebra) (N := diagAlgebra) (hM := isCommutative_diag)
    (hN := isCommutative_diag) T (h (above H) (above L) ha) (h (below H) (below L) hb)

/-- The entries of the first projection. -/
theorem value_firstProjection (b : Bool) : value b firstProjection = bif b then 1 else 0 :=
  value_eq (d := ![1, 0]) rfl b

/-- A scalar on the line. -/
theorem apply_eq (x : scalarAlgebra.Elements) : (x.1 : ℂ →L[ℂ] ℂ) = coeff x • 1 :=
  ContinuousLinearMap.ext_ring (mul_one (coeff x)).symm

/-- The first projection above. -/
theorem above_line (b c : Bool) : above (line b c) firstProjection = bif b then 1 else 0 := by
  refine (apply_eq ((entryHom b).toStarAlgHom firstProjection)).trans ?_
  rw [show coeff ((entryHom b).toStarAlgHom firstProjection) = bif b then 1 else 0 from
    value_firstProjection b]
  cases b
  · exact zero_smul ℂ _
  · exact one_smul ℂ _

/-- The first projection below. -/
theorem below_line (b c : Bool) : below (line b c) firstProjection = bif c then 1 else 0 := by
  refine (apply_eq ((entryHom c).toStarAlgHom firstProjection)).trans ?_
  rw [show coeff ((entryHom c).toStarAlgHom firstProjection) = bif c then 1 else 0 from
    value_firstProjection c]
  cases c
  · exact zero_smul ℂ _
  · exact one_smul ℂ _

/-- It is a projection. -/
theorem firstProjection_mul : firstProjection * firstProjection = firstProjection :=
  Subtype.ext (ContinuousLinearMap.ext fun (v : StandardForm.C2) => by
    show StandardForm.diagOp ![1, 0] (StandardForm.diagOp ![1, 0] v) = StandardForm.diagOp ![1, 0] v
    ext i
    fin_cases i <;> simp [StandardForm.diagOp_apply])

/-- **An irreducible sector is one of the lines.** -/
theorem exists_line (H : Sector diag diag) [Nontrivial H.space]
    (h : ∀ f : Sector.Hom H H, f.toCLM * f.toCLM = f.toCLM → f.toCLM = 0 ∨ f.toCLM = 1) :
    ∃ (b c : Bool) (f : Sector.Hom H (line b c)) (g : Sector.Hom (line b c) H),
      g.toCLM ∘L f.toCLM = ContinuousLinearMap.id ℂ _ ∧
        f.toCLM ∘L g.toCLM = ContinuousLinearMap.id ℂ _ := by
  have hc : above H firstProjection * below H firstProjection =
      below H firstProjection * above H firstProjection :=
    H.upper_lower_comm _ _ (by norm_num [BiInterval.standard, BiInterval.reverse])
      (by norm_num [BiInterval.standard, BiInterval.reverse]) _ _
  have key : ∀ T : H.space →L[ℂ] H.space, T * T = T →
      T * above H firstProjection = above H firstProjection * T →
      T * below H firstProjection = below H firstProjection * T → T = 0 ∨ T = 1 := by
    intro T hT h₁ h₂
    obtain ⟨f, rfl⟩ := exists_hom T h₁ h₂
    exact h f hT
  have hi : ∀ π : diagAlgebra.Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space),
      π firstProjection * π firstProjection = π firstProjection := fun π =>
    (map_mul π _ _).symm.trans (congrArg π firstProjection_mul)
  obtain ⟨b, hb⟩ : ∃ b : Bool, above H firstProjection = bif b then 1 else 0 :=
    (key _ (hi _) rfl hc).elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  obtain ⟨c, hc'⟩ : ∃ c : Bool, below H firstProjection = bif c then 1 else 0 :=
    (key _ (hi _) hc.symm rfl).elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  obtain ⟨v, hv⟩ : ∃ v : H.space, ‖v‖ = 1 := exists_norm_eq _ zero_le_one
  have hs : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
      [NormedSpace ℂ F] (T : E →L[ℂ] F) (b : Bool),
      T ∘L (bif b then 1 else 0) = (bif b then (1 : F →L[ℂ] F) else 0) ∘L T := by
    intro E F _ _ _ _ T b
    cases b
    · exact (T.comp_zero).trans (ContinuousLinearMap.zero_comp T).symm
    · rfl
  have hvv : inner ℂ v v = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have h₁ : ∀ w, inner ℂ v w • v = w := by
    let T : H.space →L[ℂ] H.space := (innerSL ℂ v).smulRight v
    have hT : T = 0 ∨ T = 1 := key T
      (ContinuousLinearMap.ext fun w => by
        show inner ℂ v (inner ℂ v w • v) • v = inner ℂ v w • v
        rw [inner_smul_right, hvv, mul_one])
      (by rw [hb]; exact hs T b) (by rw [hc']; exact hs T c)
    have hT' : T ≠ 0 := fun e => by
      have := congrArg (fun S : H.space →L[ℂ] H.space => S v) e
      change inner ℂ v v • v = 0 at this
      rw [hvv, one_smul] at this
      rw [this, norm_zero] at hv
      exact zero_ne_one hv
    exact fun w => congrArg (fun S : H.space →L[ℂ] H.space => S w) (hT.resolve_left hT')
  obtain ⟨f, hf⟩ := exists_hom (H := H) (L := line b c) (innerSL ℂ v)
    (by rw [hb, above_line]; exact hs _ b) (by rw [hc', below_line]; exact hs _ c)
  obtain ⟨g, hg⟩ := exists_hom (H := line b c) (L := H) (ContinuousLinearMap.toSpanSingleton ℂ v)
    (by rw [hb, above_line]; exact hs _ b) (by rw [hc', below_line]; exact hs _ c)
  refine ⟨b, c, f, g, ?_, ?_⟩
  · rw [hf, hg]
    exact ContinuousLinearMap.ext h₁
  · rw [hf, hg]
    refine ContinuousLinearMap.ext_ring ?_
    show inner ℂ v ((1 : ℂ) • v) = (1 : ℂ)
    rw [one_smul, hvv]

/-- A nonzero map of lines carries over only the same multiple. -/
theorem eq_of_comp_eq {T : ℂ →L[ℂ] ℂ} (hT : T 1 ≠ 0) {p q : Bool}
    (h : T ∘L (bif p then 1 else 0) = (bif q then 1 else 0) ∘L T) : p = q := by
  have h' := congrArg (fun S : ℂ →L[ℂ] ℂ => S 1) h
  cases p <;> cases q
  · rfl
  · exact absurd ((map_zero T).symm.trans h').symm hT
  · exact absurd h' hT
  · rfl

/-- **Up to isomorphisms over the identities of both defects there are four irreducible sectors.**
Irreducible ones are those with exactly one idempotent endomorphism besides the identity. -/
theorem exists_irreducible {A : FiniteNet} (hA : A.net = Net.trivial) (D : Defect A A)
    (hD : HEq D.net diag) :
    ∃ L : Bool × Bool → DefectSector D D,
      (∀ i j, (∃ f : (⟨A, A, D, D, L i⟩ : SectorObj) ≅ ⟨A, A, D, D, L j⟩,
        SectorObj.upperFunctor.map f.hom = 𝟙 (⟨A, A, D⟩ : DefectObj) ∧
          SectorObj.lowerFunctor.map f.hom = 𝟙 (⟨A, A, D⟩ : DefectObj)) → i = j) ∧
      ∀ H : DefectSector D D,
        (∃! e : (⟨A, A, D, D, H⟩ : SectorObj) ⟶ ⟨A, A, D, D, H⟩, e ≠ 𝟙 _ ∧ e ≫ e = e ∧
          SectorObj.upperFunctor.map e = 𝟙 (⟨A, A, D⟩ : DefectObj) ∧
            SectorObj.lowerFunctor.map e = 𝟙 (⟨A, A, D⟩ : DefectObj)) ↔
          ∃ i, ∃ f : (⟨A, A, D, D, H⟩ : SectorObj) ≅ ⟨A, A, D, D, L i⟩,
            SectorObj.upperFunctor.map f.hom = 𝟙 (⟨A, A, D⟩ : DefectObj) ∧
              SectorObj.lowerFunctor.map f.hom = 𝟙 (⟨A, A, D⟩ : DefectObj) := by
  obtain ⟨_, h₁, h₂⟩ := A
  obtain rfl : _ = Net.trivial := hA
  obtain ⟨N, hN, hs⟩ := D
  obtain rfl : N = diag := eq_of_heq hD
  let D : Defect ⟨Net.trivial, h₁, h₂⟩ ⟨Net.trivial, h₁, h₂⟩ := ⟨diag, hN, hs⟩
  let L : Bool × Bool → DefectSector D D := fun i =>
    ⟨line i.1 i.2, inferInstanceAs (TopologicalSpace.SeparableSpace ℂ)⟩
  have h0 : ∀ H : DefectSector D D, ∃ f : Sector.Hom H.sector H.sector, f.toCLM = 0 := fun H =>
    exists_hom (H := H.sector) (L := H.sector) 0 ((ContinuousLinearMap.zero_comp _).trans
      (ContinuousLinearMap.comp_zero _).symm) ((ContinuousLinearMap.zero_comp _).trans
      (ContinuousLinearMap.comp_zero _).symm)
  refine ⟨L, ?_, fun H => ⟨?_, ?_⟩⟩
  · rintro ⟨b, c⟩ ⟨b', c'⟩ ⟨f, hu, hl⟩
    obtain ⟨g, hg⟩ := exists_ofHom_eq hu hl
    let T : ℂ →L[ℂ] ℂ := g.toCLM
    have hT : T 1 ≠ 0 := fun e => by
      have h := congrArg (fun k : (⟨_, _, D, D, L (b, c)⟩ : SectorObj) ⟶ ⟨_, _, D, D, L (b, c)⟩ =>
        k.toCLM (1 : ℂ)) f.hom_inv_id
      change f.inv.toCLM (f.hom.toCLM (1 : ℂ)) = (1 : ℂ) at h
      rw [hg] at h
      exact zero_ne_one (α := ℂ) ((map_zero f.inv.toCLM).symm.trans ((congrArg _ e.symm).trans h))
    have ha : b = b' := eq_of_comp_eq hT (by
      have := g.comm_upper BiInterval.standard BiInterval.isUpper_standard firstProjection
      rwa [show (L (b, c)).sector.upper BiInterval.standard BiInterval.isUpper_standard
        firstProjection = _ from above_line b c, show (L (b', c')).sector.upper BiInterval.standard
        BiInterval.isUpper_standard firstProjection = _ from above_line b' c'] at this)
    have hb : c = c' := eq_of_comp_eq hT (by
      have := g.comm_lower BiInterval.standard.reverse BiInterval.isLower_standard_reverse
        firstProjection
      rwa [show (L (b, c)).sector.lower _ BiInterval.isLower_standard_reverse firstProjection = _
        from below_line b c, show (L (b', c')).sector.lower _ BiInterval.isLower_standard_reverse
        firstProjection = _ from below_line b' c'] at this)
    rw [ha, hb]
  · rintro ⟨e, ⟨he, hee, hu, hl⟩, h⟩
    obtain ⟨g, rfl⟩ := exists_ofHom_eq hu hl
    have hn : Nontrivial H.sector.space := by
      refine not_subsingleton_iff_nontrivial.1 fun _ => he ?_
      exact SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
        (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)
    have h' : ∀ f : Sector.Hom H.sector H.sector, f.toCLM * f.toCLM = f.toCLM → f.toCLM ≠ 1 →
        f.toCLM = g.toCLM := fun f hf h₁ =>
      congrArg SectorHom.toCLM (h (ofHom f) ⟨fun e => h₁ (congrArg SectorHom.toCLM e),
        SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) hf, rfl, rfl⟩)
    obtain ⟨z, hz⟩ := h0 H
    have hg : g.toCLM = 0 :=
      (h' z (by rw [hz, mul_zero]) (by rw [hz]; exact zero_ne_one)).symm.trans hz
    obtain ⟨b, c, f, f', hf, hf'⟩ := exists_line H.sector fun f hf => by
      by_cases h₁ : f.toCLM = 1
      · exact Or.inr h₁
      · exact Or.inl ((h' f hf h₁).trans hg)
    exact ⟨(b, c), ⟨ofHom (K := L (b, c)) f, ofHom (H := L (b, c)) f',
      SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) hf,
      SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) hf'⟩, rfl, rfl⟩
  · rintro ⟨i, f, hu, hl⟩
    let F : H.sector.space →L[ℂ] ℂ := f.hom.toCLM
    let G : ℂ →L[ℂ] H.sector.space := f.inv.toCLM
    have hGF : ∀ v, G (F v) = v := fun v =>
      congrArg (fun k : (⟨_, _, D, D, H⟩ : SectorObj) ⟶ ⟨_, _, D, D, H⟩ => k.toCLM v) f.hom_inv_id
    have hFG : F (G 1) = 1 := congrArg (fun k : (⟨_, _, D, D, L i⟩ : SectorObj) ⟶
      ⟨_, _, D, D, L i⟩ => k.toCLM (1 : ℂ)) f.inv_hom_id
    have hG : G 1 ≠ 0 := fun e => zero_ne_one (α := ℂ) ((map_zero F).symm.trans (e ▸ hFG))
    have hv : ∀ v, v = F v • G 1 := fun v => by
      rw [← map_smul, smul_eq_mul, mul_one, hGF]
    obtain ⟨z, hz⟩ := h0 H
    have hz₀ : z.toCLM ≠ ContinuousLinearMap.id ℂ _ := fun e => hG <|
      (congrArg (fun S : H.sector.space →L[ℂ] H.sector.space => S (G 1)) (e.symm.trans hz))
    refine ⟨ofHom z, ⟨fun e => hz₀ (congrArg SectorHom.toCLM e), SectorHom.ext rfl rfl
      (fun _ _ => rfl) (fun _ _ => rfl) (show z.toCLM * z.toCLM = z.toCLM by rw [hz, mul_zero]),
      rfl, rfl⟩, fun y ⟨hy, hyy, hu', hl'⟩ => ?_⟩
    obtain ⟨Y, rfl⟩ := exists_ofHom_eq hu' hl'
    let t : ℂ := F (Y.toCLM (G 1))
    have hY : ∀ v, Y.toCLM v = t • v := fun v => by
      rw [hv v, map_smul, hv (Y.toCLM (G 1)), smul_comm]
    have ht : t * t = t := by
      have h := congrArg (fun k : (⟨_, _, D, D, H⟩ : SectorObj) ⟶ ⟨_, _, D, D, H⟩ =>
        k.toCLM (G 1)) hyy
      change Y.toCLM (Y.toCLM (G 1)) = Y.toCLM (G 1) at h
      rw [hY, hY, smul_smul] at h
      exact smul_left_injective ℂ hG h
    refine SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (ContinuousLinearMap.ext fun v => ?_)
    show Y.toCLM v = z.toCLM v
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 ht with h | h
    · rw [hY, h, zero_smul, hz]
      rfl
    · exact absurd (ofHom_eq (g := ⟨ContinuousLinearMap.id ℂ _, fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
        (ContinuousLinearMap.ext fun v => (hY v).trans (by rw [h, one_smul]; rfl))) hy

end FieldTheoryResults.ConformalNets.DiagonalSectors

end
