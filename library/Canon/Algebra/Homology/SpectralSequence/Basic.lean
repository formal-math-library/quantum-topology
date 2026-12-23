import Canon.Algebra.Module.GradedModule.Filtration.Decreasing
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
import Mathlib.LinearAlgebra.LinearPMap

open CategoryTheory Limits
universe v
noncomputable section

namespace Submodule

variable {R : Type*} [Ring R]

/-- The composite of linear relations `ρ ⊆ M × N` and `σ ⊆ N × P`: the relation in `M × P`
consisting of the pairs `(x, z)` for which some `y` has `(x, y) ∈ ρ` and `(y, z) ∈ σ`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 478.
See more: Miller, Lectures on Algebraic Topology, Definition 64.4.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
def relComp {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (ρ : Submodule R (M × N)) (σ : Submodule R (N × P)) :
    Submodule R (M × P) where
  carrier := {xz | ∃ y, (xz.1, y) ∈ ρ ∧ (y, xz.2) ∈ σ}
  add_mem' := fun ⟨y, hy, hz⟩ ⟨y', hy', hz'⟩ => ⟨y + y', add_mem hy hy', add_mem hz hz'⟩
  zero_mem' := ⟨0, zero_mem _, zero_mem _⟩
  smul_mem' := fun a _ ⟨y, hy, hz⟩ => ⟨a • y, Submodule.smul_mem _ a hy, Submodule.smul_mem _ a hz⟩

end Submodule

namespace CategoryTheory

/-- The shape of the `r`-th page of a homologically graded spectral sequence: bidegree
`(-r, r - 1)`. -/
abbrev HomologicalSpectralSequence.shape (r : ℤ) : ComplexShape (ℤ × ℤ) :=
  ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)

/-- A homologically graded spectral sequence: pages `E^r_{p,q}`, `r ≥ r₀`, with differentials
`d^r : E^r_{p,q} → E^r_{p-r,q+r-1}` and `H(E^r) ≅ E^{r+1}`; morphisms as for `SpectralSequence`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 24.1.1.
See more: May, A primer on spectral sequences, Definition 1.1.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.1.
See more: Rognes, Spectral Sequences, Definitions 1.1.3 and 1.1.9; Miller, Lectures on Algebraic
Topology, Theorem 61.1; Schnell, Algebraic D-modules.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.4.
See more: Rognes, Spectral Sequences, Definitions 1.1.3 and 1.1.9; Miller, Lectures on Algebraic
Topology, Theorem 61.1; Schnell, Algebraic D-modules.
Catalogue: ht-def-homology-spectral-sequence. -/
abbrev HomologicalSpectralSequence (C : Type*) [Category C] [Abelian C] (r₀ : ℤ) :=
  SpectralSequence C HomologicalSpectralSequence.shape r₀

namespace SpectralSequence

variable {C : Type*} [Category C] [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- A spectral sequence collapses at `E^r` if every differential on every page `r' ≥ r` is zero.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 243.
See more: Sharifi, Homological Algebra, Definitions 4.1.10 and 4.1.13; Rognes, Spectral Sequences,
Definition 1.2.1; Löh, Group Cohomology & Bounded Cohomology, Definition 1.10.3.
Catalogue: ht-def-spectral-sequence-collapses. -/
def CollapsesAt (E : SpectralSequence C c r₀) (r : ℤ) : Prop :=
  ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → ∀ i j, (E.page r').d i j = 0

/-- A spectral sequence (of either grading) is first-quadrant if `E^r_{p,q} = 0` whenever `p < 0`
or `q < 0`, on every page.
Original citation: May, Ponto, More Concise Algebraic Topology, pp. 478–479.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 243.
See more: Sharifi, Homological Algebra, Definitions 4.1.10 and 4.1.13; Rognes, Spectral Sequences,
Definition 1.2.1; Löh, Group Cohomology & Bounded Cohomology, Definition 1.10.3.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 479.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-def-first-quadrant-spectral-sequence.
Catalogue: ht-def-first-quadrant-spectral-sequence-2. -/
def IsFirstQuadrant {c : ℤ → ComplexShape (ℤ × ℤ)} (E : SpectralSequence C c r₀) : Prop :=
  ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : ℤ × ℤ), (pq.1 < 0 ∨ pq.2 < 0) → IsZero ((E.page r).X pq)

/-- The edge monomorphism `E^{r+1}_{pq} ↪ E^r_{pq}`, when the differential into `pq` is zero.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 479.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-edge-homomorphisms-and-transgression.
Catalogue: ht-con-edge-homomorphisms-and-transgression-2. -/
def edgeMono (E : SpectralSequence C c r₀) {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    (h : (E.page r).d ((c r).prev pq) pq = 0) : (E.page (r + 1)).X pq ⟶ (E.page r).X pq :=
  (E.iso r (r + 1) pq).inv ≫ ((E.page r).isoHomologyπ _ pq rfl h).inv ≫ (E.page r).iCycles pq

/-- The edge epimorphism `E^r_{pq} ↠ E^{r+1}_{pq}`, when the differential out of `pq` is zero.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 479.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-edge-homomorphisms-and-transgression.
Catalogue: ht-con-edge-homomorphisms-and-transgression-2. -/
def edgeEpi (E : SpectralSequence C c r₀) {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    (h : (E.page r).d pq ((c r).next pq) = 0) : (E.page r).X pq ⟶ (E.page (r + 1)).X pq :=
  (E.page r).pOpcycles pq ≫ ((E.page r).isoHomologyι pq _ rfl h).inv ≫ (E.iso r (r + 1) pq).hom

variable {R : Type*} [Ring R] (E : SpectralSequence (ModuleCat.{v} R) c r₀)

/-- The relation between `E^r_{pq}` and `E^{r'}_{pq}`, `r' = r + 1`: `x` is a cycle of class `y`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 478.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
def nextPageRel (pq : κ) (r r' : ℤ) (hrr' : r + 1 = r' := by lia) (hr : r₀ ≤ r := by lia) :
    Submodule R ((E.page r).X pq × (E.page r').X pq) :=
  LinearMap.range (((E.page r).iCycles pq).hom.prod
    ((E.page r).homologyπ pq ≫ (E.iso r r' pq).hom).hom)

/-- The relation between `E^r_{pq}` and `E^{r + k}_{pq}`: `x` survives to page `r + k` as `y`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 478.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
def pageRel (pq : κ) : (k : ℕ) → (r r' : ℤ) → (h₁ : r₀ ≤ r) → (h₂ : r' = r + k) →
    Submodule R ((E.page r).X pq × (E.page r').X pq)
  | 0, r, r', h₁, h₂ => LinearMap.range (LinearMap.id.prod (E.pageXIsoOfEq pq r r').hom.hom)
  | k + 1, r, r', h₁, h₂ =>
    Submodule.relComp (E.nextPageRel pq r (r + 1))
      (pageRel pq k (r + 1) r' (Int.le_add_one h₁) (by lia))

/-- The cycles `Z^k ⊆ E^{r₀}_{pq}`: the elements surviving to page `r₀ + k`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 478.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
def cyclesSubmodule (pq : κ) (k : ℕ) : Submodule R ((E.page r₀).X pq) :=
  (E.pageRel pq k r₀ (r₀ + k) le_rfl rfl).map (LinearMap.fst R _ _)

/-- The boundaries `B^k ⊆ E^{r₀}_{pq}`: the elements that represent `0` on page `r₀ + k`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 478.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
def boundariesSubmodule (pq : κ) (k : ℕ) : Submodule R ((E.page r₀).X pq) :=
  (E.pageRel pq k r₀ (r₀ + k) le_rfl rfl).comap (LinearMap.inl R _ _)

/-- The infinite cycles `Z^∞ = ⋂_k Z^k`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 478.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
def infCycles (pq : κ) : Submodule R ((E.page r₀).X pq) := ⨅ k, E.cyclesSubmodule pq k
/-- The infinite boundaries `B^∞ = ⋃_k B^k`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 478.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
def supBoundaries (pq : κ) : Submodule R ((E.page r₀).X pq) := ⨆ k, E.boundariesSubmodule pq k
/-- The term `E^∞_{pq} = Z^∞_{pq} / B^∞_{pq}`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 478.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
def eInfty (pq : κ) : ModuleCat.{v} R :=
  ModuleCat.of R (E.infCycles pq ⧸ (E.supBoundaries pq).comap (E.infCycles pq).subtype)

/-- The additive relation induced by `d^r : E^r_a → E^r_b` on `E^{r₀}`: `x ↦ z` when `x` survives
to `y ∈ E^r_a`, `z` survives to `w ∈ E^r_b` and `d^r y = w`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 479.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-edge-homomorphisms-and-transgression.
Catalogue: ht-con-edge-homomorphisms-and-transgression-2. -/
def differentialRel (a b : κ) (r : ℤ) (k : ℕ) (hk : r = r₀ + k) :
    Submodule R ((E.page r₀).X a × (E.page r₀).X b) where
  carrier := {xz | ∃ y w, (xz.1, y) ∈ E.pageRel a k r₀ r le_rfl hk ∧
    (xz.2, w) ∈ E.pageRel b k r₀ r le_rfl hk ∧
    ((E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).d a b).hom y = w}
  add_mem' := fun ⟨y, w, h₁, h₂, h₃⟩ ⟨y', w', h₁', h₂', h₃'⟩ =>
    ⟨y + y', w + w', add_mem h₁ h₁', add_mem h₂ h₂', by rw [map_add, h₃, h₃']⟩
  zero_mem' := ⟨0, 0, zero_mem _, zero_mem _, map_zero _⟩
  smul_mem' := fun s _ ⟨y, w, h₁, h₂, h₃⟩ => ⟨s • y, s • w, Submodule.smul_mem _ s h₁,
    Submodule.smul_mem _ s h₂, by rw [map_smul, h₃]⟩

/-- `Z^k / B^k ≅ E^{r₀+k}`: `x ∈ Z^k` goes to the element of page `r = r₀ + k` it survives to.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 478.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
def cyclesQuotEquiv (pq : κ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k) :
    ((E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _) ⧸
      ((E.pageRel pq k r₀ r le_rfl hk).comap (LinearMap.inl R _ _)).comap
        ((E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _)).subtype) ≃ₗ[R]
      (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X pq :=
  have hzero : ∀ (n : ℕ) (s s' : ℤ) (h₁ : r₀ ≤ s) (h₂ : s' = s + n)
      (y : (E.page s' (h₂ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))).X pq),
      (0, y) ∈ E.pageRel pq n s s' h₁ h₂ → y = 0 := by
    intro n
    induction n with
    | zero =>
      rintro s s' h₁ h₂ y ⟨a, ha⟩
      have e₁ : a = 0 := congrArg _root_.Prod.fst ha
      have e₂ : (E.pageXIsoOfEq pq s s').hom.hom a = y := congrArg _root_.Prod.snd ha
      rw [← e₂, e₁, map_zero]
    | succ n ih =>
      rintro s s' h₁ h₂ y ⟨y₁, ⟨w, hw⟩, hy₁y⟩
      have e₁ : ((E.page s).iCycles pq).hom w = 0 := congrArg _root_.Prod.fst hw
      have e₂ : ((E.page s).homologyπ pq ≫ (E.iso s (s + 1) pq).hom).hom w = y₁ :=
        congrArg _root_.Prod.snd hw
      have hw₀ : w = 0 :=
        (ModuleCat.mono_iff_injective ((E.page s h₁).iCycles pq)).1 inferInstance
          (e₁.trans (map_zero _).symm)
      rw [hw₀, map_zero] at e₂
      subst e₂
      exact ih (s + 1) s' (Int.le_add_one h₁) (by rw [h₂]; push_cast; ring) y hy₁y
  have hsurj : ∀ (n : ℕ) (s s' : ℤ) (h₁ : r₀ ≤ s) (h₂ : s' = s + n)
      (y : (E.page s' (h₂ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))).X pq),
      ∃ x, (x, y) ∈ E.pageRel pq n s s' h₁ h₂ := by
    intro n
    induction n with
    | zero =>
      intro s s' h₁ h₂ y
      refine ⟨(E.pageXIsoOfEq pq s s').inv.hom y, (E.pageXIsoOfEq pq s s').inv.hom y,
        _root_.Prod.ext rfl ?_⟩
      change (E.pageXIsoOfEq pq s s').hom.hom ((E.pageXIsoOfEq pq s s').inv.hom y) = y
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id]
      rfl
    | succ n ih =>
      intro s s' h₁ h₂ y
      obtain ⟨y₁, hy₁⟩ := ih (s + 1) s' (Int.le_add_one h₁) (by rw [h₂]; push_cast; ring) y
      obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective
        ((E.page s).homologyπ pq ≫ (E.iso s (s + 1) pq).hom)).1 inferInstance y₁
      exact ⟨((E.page s).iCycles pq).hom w, y₁, ⟨w, _root_.Prod.ext rfl hw⟩, hy₁⟩
  have hg : ∀ (x : _ × _) (_ : x ∈ E.pageRel pq k r₀ r le_rfl hk) (_ : x.1 = 0), x.2 = 0 :=
    fun x hx h₀ => hzero k r₀ r le_rfl hk x.2 (by
      obtain ⟨x₁, x₂⟩ := x
      subst h₀
      exact hx)
  have hmem : ∀ a : (E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _),
      (a.1, (E.pageRel pq k r₀ r le_rfl hk).toLinearPMapAux hg a) ∈
        E.pageRel pq k r₀ r le_rfl hk := fun a => by
    have := Submodule.mem_graph_toLinearPMap hg a
    rwa [Submodule.toLinearPMap_apply_aux hg] at this
  have huniq : ∀ (a : (E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _)) y,
      (a.1, y) ∈ E.pageRel pq k r₀ r le_rfl hk →
        (E.pageRel pq k r₀ r le_rfl hk).toLinearPMapAux hg a = y := fun a y h =>
    sub_eq_zero.1 (hg _ (sub_mem (hmem a) h) (sub_self _))
  Submodule.quotEquivOfEq _ _ (by
      ext a
      change (a.1, (0 : (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X pq)) ∈
        E.pageRel pq k r₀ r le_rfl hk ↔ (E.pageRel pq k r₀ r le_rfl hk).toLinearPMapAux hg a = 0
      exact ⟨huniq a 0, fun h₀ => h₀ ▸ hmem a⟩) ≪≫ₗ
    ((E.pageRel pq k r₀ r le_rfl hk).toLinearPMapAux hg).quotKerEquivOfSurjective fun y => by
      obtain ⟨x, hx⟩ := hsurj k r₀ r le_rfl hk y
      exact ⟨⟨x, (x, y), hx, rfl⟩, huniq _ y hx⟩

/-- `Z^∞ ⊆ Z^k`, with `Z^k` read on page `r = r₀ + k`. -/
theorem infCycles_le (pq : κ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k) :
    E.infCycles pq ≤ (E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _) := by
  subst hk
  exact iInf_le _ k

/-- `B^k ⊆ B^∞`, with `B^k` read on page `r = r₀ + k`. -/
theorem le_supBoundaries (pq : κ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k) :
    (E.pageRel pq k r₀ r le_rfl hk).comap (LinearMap.inl R _ _) ≤ E.supBoundaries pq := by
  subst hk
  exact le_iSup (fun j => E.boundariesSubmodule pq j) k

/-- `B^∞ ⊆ B^k`, with `B^k` read on page `r = r₀ + k`, when the differentials into `pq` vanish
on every page `≥ r`: such a page adds no boundaries to those of the page before. -/
theorem supBoundaries_le (pq : κ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r').d ((c r').prev pq) pq = 0) :
    E.supBoundaries pq ≤ (E.pageRel pq k r₀ r le_rfl hk).comap (LinearMap.inl R _ _) := by
  have hup : ∀ (n : ℕ) (s s' s'' : ℤ) (h₁ : r₀ ≤ s) (h₂ : s' = s + (n + 1 : ℕ))
      (h₃ : s'' = s + n) x,
      (x, 0) ∈ E.pageRel pq n s s'' h₁ h₃ → (x, 0) ∈ E.pageRel pq (n + 1) s s' h₁ h₂ := by
    intro n
    induction n with
    | zero =>
      rintro s s' s'' h₁ h₂ h₃ x ⟨a, ha⟩
      have e₁ : a = x := congrArg _root_.Prod.fst ha
      have e₂ : (E.pageXIsoOfEq pq s s'').hom.hom a = 0 := congrArg _root_.Prod.snd ha
      have e₃ : a = 0 :=
        (E.pageXIsoOfEq pq s s'').toLinearEquiv.injective (e₂.trans (map_zero _).symm)
      rw [← e₁, e₃]
      exact zero_mem _
    | succ n ih =>
      rintro s s' s'' h₁ h₂ h₃ x ⟨y, hxy, hy⟩
      exact ⟨y, hxy, ih (s + 1) s' s'' (Int.le_add_one h₁) (by rw [h₂]; push_cast; ring)
        (by rw [h₃]; push_cast; ring) y hy⟩
  have hdown : ∀ (n : ℕ) (s s' s'' : ℤ) (h₁ : r₀ ≤ s) (h₂ : s' = s + (n + 1 : ℕ))
      (h₃ : s'' = s + n), r ≤ s'' → ∀ x,
      (x, 0) ∈ E.pageRel pq (n + 1) s s' h₁ h₂ → (x, 0) ∈ E.pageRel pq n s s'' h₁ h₃ := by
    clear hup
    intro n
    induction n with
    | zero =>
      rintro s s' s'' h₁ h₂ h₃ hs x ⟨y, ⟨w, hw⟩, ⟨a, ha⟩⟩
      have e₁ : a = y := congrArg _root_.Prod.fst ha
      have e₂ : (E.pageXIsoOfEq pq (s + 1) s').hom.hom a = 0 := congrArg _root_.Prod.snd ha
      have e₃ : y = 0 := e₁ ▸
        (E.pageXIsoOfEq pq (s + 1) s').toLinearEquiv.injective (e₂.trans (map_zero _).symm)
      have hd := h s h₁ (by lia)
      have f₁ : ((E.page s).iCycles pq).hom w = x := congrArg _root_.Prod.fst hw
      have f₂ : ((E.page s).homologyπ pq ≫ (E.iso s (s + 1) pq).hom).hom w = 0 :=
        (congrArg _root_.Prod.snd hw).trans e₃
      have hinj : Function.Injective
          (((E.page s h₁).isoHomologyπ _ pq rfl hd) ≪≫ (E.iso s (s + 1) pq)).toLinearEquiv :=
        LinearEquiv.injective _
      have f₃ : w = 0 := hinj (by
        simpa only [Iso.toLinearEquiv_apply, Iso.trans_hom,
          HomologicalComplex.isoHomologyπ_hom, ModuleCat.hom_comp, LinearMap.coe_comp,
          Function.comp_apply, map_zero] using f₂)
      rw [← f₁, f₃, map_zero]
      exact zero_mem _
    | succ n ih =>
      rintro s s' s'' h₁ h₂ h₃ hs x ⟨y, hxy, hy⟩
      exact ⟨y, hxy, ih (s + 1) s' s'' (Int.le_add_one h₁) (by rw [h₂]; push_cast; ring)
        (by rw [h₃]; push_cast; ring) hs y hy⟩
  subst hk
  refine iSup_le fun j => ?_
  rcases le_total j k with hjk | hkj
  · exact monotone_nat_of_le_succ (f := fun n => E.boundariesSubmodule pq n)
      (fun n x hx => hup n r₀ _ _ le_rfl rfl rfl x hx) hjk
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
    clear hkj
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      refine le_trans ?_ ih
      exact fun x hx => hdown (k + m) r₀ _ _ le_rfl rfl rfl (by push_cast; omega) x hx

/-- `Z^k ⊆ Z^∞`, with `Z^k` read on page `r = r₀ + k`, when the differentials out of `pq`
vanish on every page `≥ r`: every element of such a page survives to the next. -/
theorem le_infCycles (pq : κ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r').d pq ((c r').next pq) = 0) :
    (E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _) ≤ E.infCycles pq := by
  have hdown : ∀ (n : ℕ) (s s' s'' : ℤ) (h₁ : r₀ ≤ s) (h₂ : s' = s + (n + 1 : ℕ))
      (h₃ : s'' = s + n) x z,
      (x, z) ∈ E.pageRel pq (n + 1) s s' h₁ h₂ → ∃ y, (x, y) ∈ E.pageRel pq n s s'' h₁ h₃ := by
    intro n
    induction n with
    | zero =>
      rintro s s' s'' h₁ h₂ h₃ x z -
      exact ⟨(E.pageXIsoOfEq pq s s'').hom.hom x, x, rfl⟩
    | succ n ih =>
      rintro s s' s'' h₁ h₂ h₃ x z ⟨y₁, hxy₁, hy₁z⟩
      obtain ⟨y, hy⟩ := ih (s + 1) s' s'' (Int.le_add_one h₁) (by rw [h₂]; push_cast; ring)
        (by rw [h₃]; push_cast; ring) y₁ z hy₁z
      exact ⟨y, y₁, hxy₁, hy⟩
  have hup : ∀ (n : ℕ) (s s' s'' : ℤ) (h₁ : r₀ ≤ s) (h₂ : s' = s + (n + 1 : ℕ))
      (h₃ : s'' = s + n), r ≤ s'' → ∀ x y,
      (x, y) ∈ E.pageRel pq n s s'' h₁ h₃ → ∃ z, (x, z) ∈ E.pageRel pq (n + 1) s s' h₁ h₂ := by
    clear hdown
    intro n
    induction n with
    | zero =>
      rintro s s' s'' h₁ h₂ h₃ hs x y -
      have hd := h s h₁ (by lia)
      have hx : ((E.page s h₁).iCycles pq).hom
          (((E.page s h₁).iCyclesIso pq _ rfl hd).inv.hom x) = x := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
          HomologicalComplex.iCyclesIso_inv_hom_id]
        rfl
      exact ⟨_, _, ⟨((E.page s h₁).iCyclesIso pq _ rfl hd).inv.hom x, _root_.Prod.ext hx rfl⟩,
        _, rfl⟩
    | succ n ih =>
      rintro s s' s'' h₁ h₂ h₃ hs x y ⟨y₁, hxy₁, hy₁y⟩
      obtain ⟨z, hz⟩ := ih (s + 1) s' s'' (Int.le_add_one h₁) (by rw [h₂]; push_cast; ring)
        (by rw [h₃]; push_cast; ring) hs y₁ y hy₁y
      exact ⟨z, y₁, hxy₁, hz⟩
  subst hk
  refine le_iInf fun j => ?_
  rcases le_total j k with hjk | hkj
  · refine antitone_nat_of_succ_le (f := fun n => E.cyclesSubmodule pq n) (fun n => ?_) hjk
    rintro x ⟨⟨x', z⟩, hxz, rfl⟩
    obtain ⟨y, hy⟩ := hdown n r₀ _ _ le_rfl rfl rfl x' z hxz
    exact ⟨(x', y), hy, rfl⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
    clear hkj
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      refine ih.trans ?_
      rintro x ⟨⟨x', y⟩, hxy, rfl⟩
      obtain ⟨z, hz⟩ := hup (k + m) r₀ _ _ le_rfl rfl rfl (by push_cast; omega) x' y hxy
      exact ⟨(x', z), hz, rfl⟩

/-- The comparison map `E^∞_{pq} ↪ E^r_{pq}` when the differentials into `pq` vanish on every
page `≥ r = r₀ + k`: `E^∞ = Z^∞/B^k ⊆ Z^k/B^k ≅ E^r` (it is a monomorphism).
At `(p, 0)` of a first-quadrant homological spectral sequence with `r₀ ≤ 2`, taking `r = 2`
(`k = 2 - r₀`) gives the base edge map `e_B : E^∞_{p,0} → E^2_{p,0}`. Here `h` holds, since
for `r' ≥ 2` the differential into `(p, 0)` comes from `(p + r', 1 - r')`, whose second index
is negative. Cohomologically, `r = 2` at `(0, q)` gives the fibre edge
map `E_∞^{0,q} → E_2^{0,q}`; `h` holds since the differential into `(0, q)` comes from
`(-r', q + r' - 1)`, whose first index is negative.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 479.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-edge-homomorphisms-and-transgression.
Catalogue: ht-con-edge-homomorphisms-and-transgression-2.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
def eInftyToPage (pq : κ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r').d ((c r').prev pq) pq = 0) :
    E.eInfty pq ⟶ (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X pq :=
  ModuleCat.ofHom ((E.cyclesQuotEquiv pq k r hk).toLinearMap ∘ₗ
    Submodule.mapQ ((E.supBoundaries pq).comap (E.infCycles pq).subtype)
      (((E.pageRel pq k r₀ r le_rfl hk).comap (LinearMap.inl R _ _)).comap
        ((E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _)).subtype)
      (Submodule.inclusion (E.infCycles_le pq k r hk))
      (fun _ hx => E.supBoundaries_le pq k r hk h hx))

/-- The comparison map `E^r_{pq} ↠ E^∞_{pq}` when the differentials out of `pq` vanish on every
page `≥ r = r₀ + k`: `E^r ≅ Z^k/B^k = Z^∞/B^k ↠ Z^∞/B^∞` (it is an epimorphism).
At `(0, q)` of a first-quadrant homological spectral sequence with `r₀ ≤ 2`, taking `r = 2`
(`k = 2 - r₀`) gives the fibre edge map `e_F : E^2_{0,q} → E^∞_{0,q}`. Here `h` holds, since
the differential out of `(0, q)` on page `r'` goes to `(-r', q + r' - 1)`, whose first index
is negative. Cohomologically, `r = 2` at `(p, 0)` gives the base edge
map `E_2^{p,0} → E_∞^{p,0}`; `h` holds since for `r' ≥ 2` the differential out of `(p, 0)`
goes to `(p + r', 1 - r')`, whose second index is negative.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 479.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-edge-homomorphisms-and-transgression.
Catalogue: ht-con-edge-homomorphisms-and-transgression-2.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
def pageToEInfty (pq : κ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r').d pq ((c r').next pq) = 0) :
    (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X pq ⟶ E.eInfty pq :=
  ModuleCat.ofHom (Submodule.mapQ
      (((E.pageRel pq k r₀ r le_rfl hk).comap (LinearMap.inl R _ _)).comap
        ((E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _)).subtype)
      ((E.supBoundaries pq).comap (E.infCycles pq).subtype)
      (Submodule.inclusion (E.le_infCycles pq k r hk h))
      (fun _ hx => E.le_supBoundaries pq k r hk hx) ∘ₗ
    (E.cyclesQuotEquiv pq k r hk).symm.toLinearMap)

end SpectralSequence

end CategoryTheory

namespace ComplexShape

/-- The embedding `(p, q) ↦ (-p, -q)` of the shape `up' a` into `up' b`, for `a + b = 0`: it
regrades `E_r^{p,q}` as `E^r_{p,q} = E_r^{-p,-q}` and back.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 24.1.2.
See more: May, A primer on spectral sequences, Definition 1.2 and the sentence after it; Löh, Group
Cohomology & Bounded Cohomology, Definition 1.10.7.
Catalogue: ht-def-cohomology-spectral-sequence. -/
def embeddingUp'Neg (a b : ℤ × ℤ) (h : a + b = 0) : (up' a).Embedding (up' b) where
  f := Neg.neg
  injective_f := neg_injective
  rel {i j} hij := by
    change -i + b = -j
    rw [← (show i + a = j from hij), eq_neg_of_add_eq_zero_right h]
    abel

/-- The regrading embedding reflects the relation of the shapes.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 24.1.2.
See more: May, A primer on spectral sequences, Definition 1.2; Löh, Group Cohomology & Bounded
Cohomology, Definition 1.10.7.
Catalogue: ht-def-cohomology-spectral-sequence. -/
instance (a b : ℤ × ℤ) (h : a + b = 0) : (embeddingUp'Neg a b h).IsRelIff where
  rel' i j hij := by
    change i + a = j
    rw [← neg_inj, ← (show -i + b = -j from hij), eq_neg_of_add_eq_zero_right h]
    abel

/-- `(up' b).prev (-j) = -((up' a).prev j)` for `a + b = 0`, and likewise for `next`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 24.1.2.
See more: May, A primer on spectral sequences, Definition 1.2; Löh, Group Cohomology & Bounded
Cohomology, Definition 1.10.7.
Catalogue: ht-def-cohomology-spectral-sequence. -/
theorem embeddingUp'Neg_prev_next (a b : ℤ × ℤ) (h : a + b = 0) (j : ℤ × ℤ) :
    (up' b).prev (-j) = -((up' a).prev j) ∧ (up' b).next (-j) = -((up' a).next j) := by
  rw [prev_eq' (up' a) (show (up' a).Rel (j - a) j from sub_add_cancel j a),
    next_eq' (up' a) (show (up' a).Rel j (j + a) from rfl),
    prev_eq' (up' b) (show (up' b).Rel (-j - b) (-j) from sub_add_cancel (-j) b),
    next_eq' (up' b) (show (up' b).Rel (-j) (-j + b) from rfl),
    eq_neg_of_add_eq_zero_right h]
  constructor <;> abel

end ComplexShape

namespace CategoryTheory

namespace CohomologicalSpectralSequence
variable {C : Type*} [Category C] [Abelian C] {r₀ : ℤ}

/-- The homological regrading `E^r_{p,q} = E_r^{-p,-q}` of a cohomological spectral sequence:
each page is restricted along `(p, q) ↦ (-p, -q)`, with the same differentials (now of
bidegree `(-r, r - 1)`) and the same `H(E_r) ≅ E_{r+1}`. The target is
`HomologicalSpectralSequence C r₀`, written out.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 24.1.2.
See more: May, A primer on spectral sequences, Definition 1.2 and the sentence after it; Löh, Group
Cohomology & Bounded Cohomology, Definition 1.10.7.
Catalogue: ht-def-cohomology-spectral-sequence. -/
def toHomological (E : CohomologicalSpectralSequence C r₀) :
    SpectralSequence C (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) r₀ where
  page r hr := (E.page r hr).restriction
    (ComplexShape.embeddingUp'Neg _ _
      (Prod.ext (neg_add_cancel r) ((sub_add_sub_cancel r 1 r).trans (sub_self r))))
  iso r r' pq hrr' hr :=
    (E.page r hr).restrictionHomologyIso
      (ComplexShape.embeddingUp'Neg _ _
        (Prod.ext (neg_add_cancel r) ((sub_add_sub_cancel r 1 r).trans (sub_self r))))
      _ pq _ rfl rfl rfl rfl rfl
      (ComplexShape.embeddingUp'Neg_prev_next _ _
        (Prod.ext (neg_add_cancel r) ((sub_add_sub_cancel r 1 r).trans (sub_self r))) pq).1
      (ComplexShape.embeddingUp'Neg_prev_next _ _
        (Prod.ext (neg_add_cancel r) ((sub_add_sub_cancel r 1 r).trans (sub_self r))) pq).2 ≪≫
    E.iso r r' (-pq) hrr' hr

end CohomologicalSpectralSequence

namespace HomologicalSpectralSequence
variable {C : Type*} [Category C] [Abelian C] {r₀ : ℤ}

/-- The cohomological regrading `E_r^{p,q} = E^r_{-p,-q}` of a homological spectral sequence,
inverse to `CohomologicalSpectralSequence.toHomological`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 24.1.2.
See more: May, A primer on spectral sequences, Definition 1.2 and the sentence after it; Löh, Group
Cohomology & Bounded Cohomology, Definition 1.10.7.
Catalogue: ht-def-cohomology-spectral-sequence. -/
def toCohomological (E : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) r₀) :
    CohomologicalSpectralSequence C r₀ where
  page r hr := (E.page r hr).restriction
    (ComplexShape.embeddingUp'Neg _ _
      (Prod.ext (add_neg_cancel r) ((sub_add_sub_cancel 1 r 1).trans (sub_self 1))))
  iso r r' pq hrr' hr :=
    (E.page r hr).restrictionHomologyIso
      (ComplexShape.embeddingUp'Neg _ _
        (Prod.ext (add_neg_cancel r) ((sub_add_sub_cancel 1 r 1).trans (sub_self 1))))
      _ pq _ rfl rfl rfl rfl rfl
      (ComplexShape.embeddingUp'Neg_prev_next _ _
        (Prod.ext (add_neg_cancel r) ((sub_add_sub_cancel 1 r 1).trans (sub_self 1))) pq).1
      (ComplexShape.embeddingUp'Neg_prev_next _ _
        (Prod.ext (add_neg_cancel r) ((sub_add_sub_cancel 1 r 1).trans (sub_self 1))) pq).2 ≪≫
    E.iso r r' (-pq) hrr' hr

end HomologicalSpectralSequence
namespace HomologicalSpectralSequence
variable {R : Type*} [Ring R] {r₀ : ℤ} (E : HomologicalSpectralSequence (ModuleCat.{v} R) r₀)

/-- A homology spectral sequence converges to `A`, `E²_{p,q} ⇒ A_{p+q}`: the differentials out
of each `E^r_{p,q}` vanish for large `r`, and `A` has a convergent filtration with
`E^∞_{p,q} ≅ F_p A_{p+q} / F_{p-1} A_{p+q}` (the filtration and isomorphisms are data).
Here `E^∞` is `eInfty`, May–Ponto's `Z^∞/B^∞`, rather than a colimit of the pages; once the
differentials out of `(p, q)` vanish, `eInfty` with the maps `pageToEInfty` is a colimit of the
pages along the edge epimorphisms `edgeEpi`. ⸤Converges⸥ as a proposition is `Nonempty` of this
structure, and the standing assumption `F_{-1} = 0` is not imposed.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.5.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.10.8.
Catalogue: ht-def-spectral-sequence-converges-to-a-graded-module. -/
structure ConvergesTo (A : ℤ → Type*) [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] where
  /-- The differentials out of `E^r_{p,q}` vanish for `r ≥ r₁(p, q)`. -/
  eventually_d_eq_zero : ∀ p q : ℤ, ∃ r₁ : ℤ, ∀ (r : ℤ) (hr : r₀ ≤ r), r₁ ≤ r →
    (E.page r).d (p, q) (p - r, q + r - 1) = 0
  /-- The filtration of the abutment. -/ filtration : GradedModule.Filtration R A
  /-- The filtration is convergent. -/ isConvergent : filtration.IsConvergent
  /-- The identification `E^∞_{p,q} ≅ Gr_p A_{p+q}`. -/
  iso : ∀ p q : ℤ, E.eInfty (p, q) ≃ₗ[R] filtration.associatedGraded (p, q)

/-- The transgression `τ : E^{r₀}_{n,0} ⇢ E^{r₀}_{0,n-1}`, `n = r₀ + k`, as an additive relation:
`d^n` read on representatives, equal to `e_F⁻¹ d^n e_B⁻¹` in the first quadrant.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 479.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-edge-homomorphisms-and-transgression. -/
def transgression (n : ℤ) (k : ℕ) (hn : n = r₀ + k) :
    Submodule R ((E.page r₀).X (n, 0) × (E.page r₀).X (0, n - 1)) :=
  E.differentialRel (n, 0) (0, n - 1) n k hn

end HomologicalSpectralSequence
namespace CohomologicalSpectralSequence
variable {R : Type*} [Ring R] {r₀ : ℤ} (E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀)

/-- A cohomology spectral sequence converges to `A`, `E₂^{p,q} ⇒ A^{p+q}`: (1) the differentials
into each `E_r^{p,q}` vanish for large `r`; (2) `A` has a convergent decreasing filtration with
`E_∞^{p,q} ≅ F^p A^{p+q} / F^{p+1} A^{p+q}` (the filtration and isomorphisms are data).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.21.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.10.8; Stacks Project, Tag 0BK5.
Catalogue: ht-def-spectral-sequence-convergence-cohomology. -/
structure ConvergesTo (A : ℤ → Type*) [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] where
  /-- The differentials into `E_r^{p,q}` vanish for `r ≥ r₁(p, q)`. -/
  eventually_d_eq_zero : ∀ p q : ℤ, ∃ r₁ : ℤ, ∀ (r : ℤ) (hr : r₀ ≤ r), r₁ ≤ r →
    (E.page r).d (p - r, q + r - 1) (p, q) = 0
  /-- The filtration of the abutment. -/ filtration : GradedModule.DecreasingFiltration R A
  /-- The filtration is convergent. -/ isConvergent : filtration.IsConvergent
  /-- The identification `E_∞^{p,q} ≅ Gr^p A^{p+q}`. -/
  iso : ∀ p q : ℤ, E.eInfty (p, q) ≃ₗ[R] filtration.associatedGraded p (p + q)

/-- The transgression `τ : E_{r₀}^{0,n-1} ⇢ E_{r₀}^{n,0}`, `n = r₀ + k`, as an additive relation:
`d_n` read on representatives, equal to `e_B⁻¹ d_n e_F⁻¹` in the first quadrant.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 479.
See more: May, A primer on spectral sequences, §1; Sharifi, Homological Algebra, Definition 4.1.10.
Catalogue: ht-con-edge-homomorphisms-and-transgression-2. -/
def transgression (n : ℤ) (k : ℕ) (hn : n = r₀ + k) :
    Submodule R ((E.page r₀).X (0, n - 1) × (E.page r₀).X (n, 0)) :=
  E.differentialRel (0, n - 1) (n, 0) n k hn

end CohomologicalSpectralSequence
end CategoryTheory
end
