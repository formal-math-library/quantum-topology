import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Composite
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.ExtendedQuotients

/-!
# Sums of lattices

## Main definitions

* `LanglandsStatement.RelativeDet.sumPairs`: the agreeing pairs of two sums.

## Main results

* `LanglandsStatement.RelativeDet.exists_isImage_fst`, `exists_isImage_snd`
-/

noncomputable section

universe u

namespace LanglandsStatement.RelativeDet

section Pairs

variable {B N₀ N₁ M₀ M₁ : Type u} [CommRing B] [AddCommGroup N₀] [Module B N₀] [AddCommGroup N₁]
  [Module B N₁] [AddCommGroup M₀] [Module B M₀] [AddCommGroup M₁] [Module B M₁]
  {Γ : Submodule B (N₀ × N₁)} {Γ' : Submodule B (M₀ × M₁)}

variable (Γ Γ') in
/-- The agreeing pairs of two sums of modules. -/
def sumPairs : Submodule B ((N₀ × M₀) × (N₁ × M₁)) :=
  Γ.comap ((LinearMap.fst B N₀ M₀).prodMap (.fst B N₁ M₁)) ⊓
    Γ'.comap ((LinearMap.snd B N₀ M₀).prodMap (.snd B N₁ M₁))

theorem sumPairs_fst (h : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h' : ∀ p ∈ Γ', p.1 = 0 → p = 0) (p)
    (hp : p ∈ sumPairs Γ Γ') (e : p.1 = 0) : p = 0 :=
  have h₁ := h _ hp.1 (congrArg Prod.fst e)
  have h₂ := h' _ hp.2 (congrArg Prod.snd e)
  Prod.ext e (Prod.ext (Prod.ext_iff.1 h₁).2 (Prod.ext_iff.1 h₂).2)

theorem sumPairs_snd (h : ∀ p ∈ Γ, p.2 = 0 → p = 0) (h' : ∀ p ∈ Γ', p.2 = 0 → p = 0) (p)
    (hp : p ∈ sumPairs Γ Γ') (e : p.2 = 0) : p = 0 :=
  have h₁ := h _ hp.1 (congrArg Prod.fst e)
  have h₂ := h' _ hp.2 (congrArg Prod.snd e)
  Prod.ext (Prod.ext (Prod.ext_iff.1 h₁).1 (Prod.ext_iff.1 h₂).1) e

theorem map_fst_sumPairs : (sumPairs Γ Γ').map (.fst B (N₀ × M₀) (N₁ × M₁)) =
    (Γ.map (.fst B N₀ N₁)).prod (Γ'.map (.fst B M₀ M₁)) := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨_, hp.1, rfl⟩, _, hp.2, rfl⟩
  · rintro ⟨⟨p, hp, h⟩, q, hq, h'⟩
    exact ⟨((p.1, q.1), (p.2, q.2)), ⟨hp, hq⟩, Prod.ext h h'⟩

theorem map_snd_sumPairs : (sumPairs Γ Γ').map (.snd B (N₀ × M₀) (N₁ × M₁)) =
    (Γ.map (.snd B N₀ N₁)).prod (Γ'.map (.snd B M₀ M₁)) := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨_, hp.1, rfl⟩, _, hp.2, rfl⟩
  · rintro ⟨⟨p, hp, h⟩, q, hq, h'⟩
    exact ⟨((p.1, q.1), (p.2, q.2)), ⟨hp, hq⟩, Prod.ext h h'⟩

theorem graph_id_fst (p : N₀ × N₀) (hp : p ∈ (LinearMap.id : N₀ →ₗ[B] N₀).graph) (e : p.1 = 0) :
    p = 0 :=
  Prod.ext e (hp.trans e)

theorem graph_id_snd (p : N₀ × N₀) (hp : p ∈ (LinearMap.id : N₀ →ₗ[B] N₀).graph) (e : p.2 = 0) :
    p = 0 :=
  Prod.ext (hp.symm.trans e) e

end Pairs

section Sums

variable {R A N₀ N₁ M₀ M₁ : Type u} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup N₀]
  [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] [AddCommGroup M₀] [Module A M₀] [Module R M₀] [IsScalarTower R A M₀]
  [AddCommGroup M₁] [Module A M₁] [Module R M₁] [IsScalarTower R A M₁] {J : Ideal A}
  {Γ : Submodule A (N₀ × N₁)} {Γ' : Submodule A (M₀ × M₁)}

theorem isLattice_prod {S : Submodule A N₀} {S' : Submodule A M₀} (h : IsLattice R J S)
    (h' : IsLattice R J S') : IsLattice R J (S.prod S') := by
  obtain ⟨_, _, m, hm⟩ := h
  obtain ⟨_, _, n, hn⟩ := h'
  let q : N₀ × M₀ →ₗ[A] (N₀ ⧸ S) × (M₀ ⧸ S') := S.mkQ.prodMap S'.mkQ
  have hq : S.prod S' = LinearMap.ker q := by rw [LinearMap.ker_prodMap, S.ker_mkQ, S'.ker_mkQ]
  let e := ((Submodule.quotEquivOfEq _ _ hq).trans
    (q.quotKerEquivOfSurjective (S.mkQ_surjective.prodMap S'.mkQ_surjective))).restrictScalars R
  refine ⟨.equiv e.symm, .of_equiv e.symm, max m n, Submodule.smul_le.2 fun r hr v _ =>
    ⟨hm ?_, hn ?_⟩⟩
  · exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right (le_max_left m n) hr) trivial
  · exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right (le_max_right m n) hr) trivial

/-- The sum of two common lattices. -/
def CommonLattice.sum (L : CommonLattice R J Γ) (L' : CommonLattice R J Γ') :
    CommonLattice R J (sumPairs Γ Γ') :=
  ⟨sumPairs L.pairs L'.pairs,
    inf_le_inf (Submodule.comap_mono L.2.1) (Submodule.comap_mono L'.2.1), by
      rw [map_fst_sumPairs]
      exact isLattice_prod L.2.2.1 L'.2.2.1, by
      rw [map_snd_sumPairs]
      exact isLattice_prod L.2.2.2 L'.2.2.2⟩

/-- A lattice as a common lattice of its module with itself. -/
def diagonalLattice {S : Submodule A N₀} (h : IsLattice R J S) :
    CommonLattice R J (LinearMap.id : N₀ →ₗ[A] N₀).graph :=
  ⟨S.map (LinearMap.id.prod .id), fun _ ⟨_, _, e⟩ => e ▸ rfl, by
    rw [← Submodule.map_comp, LinearMap.fst_prod, Submodule.map_id]
    exact h, by
    rw [← Submodule.map_comp, LinearMap.snd_prod, Submodule.map_id]
    exact h⟩

/-- One summand after the other. -/
theorem isTriple_sum (L : CommonLattice R J Γ) (L' : CommonLattice R J Γ') : IsTriple
    ((sumPairs L.pairs (LinearMap.id : M₀ →ₗ[A] M₀).graph).comap
      (LinearMap.id.prodMap (.fst A _ _)) ⊓
      (sumPairs (LinearMap.id : N₁ →ₗ[A] N₁).graph L'.pairs).comap (.snd A (N₀ × M₀) _))
    (L.sum (diagonalLattice L'.2.2.1)) ((diagonalLattice L.2.2.2).sum L') (L.sum L') := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rintro ⟨a, b⟩ ⟨h, m, ⟨q, hq, hm⟩, e⟩
    have ha : m = a.2 := (Prod.ext_iff.1 e).1
    have hb : m = b.2 := (Prod.ext_iff.1 e).2
    exact ⟨(a, b, (b.1, q.2)), ⟨⟨h, hb.symm.trans ha⟩, rfl,
      ((Prod.ext (hm.trans hb) rfl : q = (b.2, q.2)) ▸ hq)⟩, rfl⟩
  · rintro _ ⟨⟨a, b, c⟩, ⟨⟨h, e⟩, -, h'⟩, rfl⟩
    exact ⟨h, a.2, ⟨_, h', e⟩, Prod.ext rfl e.symm⟩
  · rintro ⟨b, c⟩ ⟨⟨n, ⟨q, hq, hn⟩, e⟩, h⟩
    have hb : n = b.1 := (Prod.ext_iff.1 e).1
    have hc : n = c.1 := (Prod.ext_iff.1 e).2
    exact ⟨((q.1, b.2), b, c), ⟨⟨((Prod.ext rfl (hn.trans hb) : q = (q.1, b.1)) ▸ hq), rfl⟩,
      hc.symm.trans hb, h⟩, rfl⟩
  · rintro _ ⟨⟨a, b, c⟩, ⟨⟨h, -⟩, e, h'⟩, rfl⟩
    exact ⟨⟨b.1, ⟨_, h, rfl⟩, Prod.ext rfl e.symm⟩, h'⟩
  · rintro ⟨a, c⟩ ⟨h, h'⟩
    exact ⟨(a, (c.1, a.2), c), ⟨⟨h, rfl⟩, rfl, h'⟩, rfl⟩
  · rintro _ ⟨⟨a, b, c⟩, ⟨⟨h, e⟩, e', h'⟩, rfl⟩
    have e : b.2 = a.2 := e
    have e' : c.1 = b.1 := e'
    have h : (a.1, b.1) ∈ L.pairs := h
    have h' : (b.2, c.2) ∈ L'.pairs := h'
    exact ⟨show (a.1, c.1) ∈ L.pairs from e' ▸ h, show (a.2, c.2) ∈ L'.pairs from e ▸ h'⟩

end Sums

section Lattices

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [Algebra B A] {N P : Type u} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [Module B N] [IsScalarTower B A N] [IsScalarTower R B N] [AddCommGroup P] [Module B P]
  [Module R P] [IsScalarTower R B P] {J : Ideal A} {JB : Ideal B}
  (hJ : JB ≤ J.comap (algebraMap B A))

include hJ

omit [IsScalarTower R B N] in
theorem isLattice_of_equiv {π : P →ₗ[B] N} {L : Submodule A N} (h : IsLattice R J L)
    {K : Submodule B P} (hK : ∀ v, v ∈ K ↔ π v ∈ L) (e : (P ⧸ K) ≃ₗ[R] N ⧸ L) :
    IsLattice R JB K := by
  obtain ⟨_, _, n, hn⟩ := h
  refine ⟨.equiv e.symm, .of_equiv e.symm, n, Submodule.smul_le.2 fun b hb v _ => (hK _).2 (hn ?_)⟩
  have : algebraMap B A b ∈ J ^ n := Ideal.le_comap_pow _ _ (Ideal.pow_right_mono hJ n hb)
  rw [map_smul, ← algebraMap_smul A b]
  exact Submodule.smul_mem_smul this trivial

variable {N₀ N₁ P₀ P₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [Module B N₀] [IsScalarTower B A N₀] [IsScalarTower R B N₀] [AddCommGroup N₁] [Module A N₁]
  [Module R N₁] [IsScalarTower R A N₁] [Module B N₁] [IsScalarTower B A N₁] [IsScalarTower R B N₁]
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁]
  [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] {Γ : Submodule A (N₀ × N₁)}
  {ΓB : Submodule B (P₀ × P₁)}

/-- A common lattice is the image of its preimage if agreeing pairs lift. -/
theorem exists_isImage_of_lifts {π₀ : P₀ →ₗ[B] N₀} {π₁ : P₁ →ₗ[B] N₁} (s₀ : Function.Surjective π₀)
    (s₁ : Function.Surjective π₁)
    (l₀ : ∀ v, ∀ q ∈ Γ, q.1 = π₀ v → ∃ w, (v, w) ∈ ΓB ∧ π₁ w = q.2)
    (l₁ : ∀ w, ∀ q ∈ Γ, q.2 = π₁ w → ∃ v, (v, w) ∈ ΓB ∧ π₀ v = q.1) (L : CommonLattice R J Γ) :
    ∃ K : CommonLattice R JB ΓB, K.IsImage (π₀.restrictScalars R) (π₁.restrictScalars R) L ∧
      ∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ L.pairs → p ∈ K.pairs := by
  let K : Submodule B (P₀ × P₁) := ΓB ⊓ (L.pairs.restrictScalars B).comap (π₀.prodMap π₁)
  have h₀ (v) : v ∈ K.map (.fst B P₀ P₁) ↔ π₀ v ∈ L.left := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hp.2, rfl⟩
    · rintro ⟨q, hq, hv⟩
      obtain ⟨w, hw, e⟩ := l₀ v q (L.2.1 hq) hv
      exact ⟨(v, w), ⟨hw, show (π₀ v, π₁ w) ∈ L.pairs from e ▸ hv ▸ hq⟩, rfl⟩
  have h₁ (w) : w ∈ K.map (.snd B P₀ P₁) ↔ π₁ w ∈ L.right := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hp.2, rfl⟩
    · rintro ⟨q, hq, hw⟩
      obtain ⟨v, hv, e⟩ := l₁ w q (L.2.1 hq) hw
      exact ⟨(v, w), ⟨hv, show (π₀ v, π₁ w) ∈ L.pairs from e ▸ hw ▸ hq⟩, rfl⟩
  obtain ⟨e₀, he₀⟩ := exists_quotientEquiv (R := R) (π := π₀.restrictScalars R) s₀ h₀
  obtain ⟨e₁, he₁⟩ := exists_quotientEquiv (R := R) (π := π₁.restrictScalars R) s₁ h₁
  exact ⟨⟨K, inf_le_left, isLattice_of_equiv hJ L.2.2.1 h₀ e₀, isLattice_of_equiv hJ L.2.2.2 h₁ e₁⟩,
    ⟨fun p hp => hp.2, isExtendedQuotient_of_quotientEquiv e₀ he₀,
      isExtendedQuotient_of_quotientEquiv e₁ he₁⟩,
    fun p hp h => ⟨hp, h⟩⟩

variable {M : Type u} [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]

/-- A common lattice comes from one of the modules with a common summand. -/
theorem exists_isImage_fst (L : CommonLattice R J Γ) :
    ∃ K : CommonLattice R JB (sumPairs (Γ.restrictScalars B) (LinearMap.id : M →ₗ[B] M).graph),
      K.IsImage (.fst R N₀ M) (.fst R N₁ M) L ∧
        ∀ p ∈ sumPairs (Γ.restrictScalars B) (LinearMap.id : M →ₗ[B] M).graph,
          (p.1.1, p.2.1) ∈ L.pairs → p ∈ K.pairs :=
  exists_isImage_of_lifts hJ (π₀ := .fst B N₀ M) (π₁ := .fst B N₁ M) Prod.fst_surjective
    Prod.fst_surjective (fun v q hq e =>
      ⟨(q.2, v.2), And.intro ((Prod.ext e rfl : q = (v.1, q.2)) ▸ hq) rfl, rfl⟩)
    (fun w q hq e => ⟨(q.1, w.2), And.intro ((Prod.ext rfl e : q = (q.1, w.1)) ▸ hq) rfl, rfl⟩) L

theorem exists_isImage_snd (L : CommonLattice R J Γ) :
    ∃ K : CommonLattice R JB (sumPairs (LinearMap.id : M →ₗ[B] M).graph (Γ.restrictScalars B)),
      K.IsImage (.snd R M N₀) (.snd R M N₁) L ∧
        ∀ p ∈ sumPairs (LinearMap.id : M →ₗ[B] M).graph (Γ.restrictScalars B),
          (p.1.2, p.2.2) ∈ L.pairs → p ∈ K.pairs :=
  exists_isImage_of_lifts hJ (π₀ := .snd B M N₀) (π₁ := .snd B M N₁) Prod.snd_surjective
    Prod.snd_surjective (fun v q hq e =>
      ⟨(v.1, q.2), And.intro rfl ((Prod.ext e rfl : q = (v.2, q.2)) ▸ hq), rfl⟩)
    (fun w q hq e => ⟨(w.1, q.1), And.intro rfl ((Prod.ext rfl e : q = (q.1, w.2)) ▸ hq), rfl⟩) L

end Lattices

end LanglandsStatement.RelativeDet
