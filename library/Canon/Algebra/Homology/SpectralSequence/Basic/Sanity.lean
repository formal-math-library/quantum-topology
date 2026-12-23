import Canon.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.QuotientRing
import Canon.Algebra.Homology.SpectralSequence.ExactCouple
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Noetherian.Basic

open CategoryTheory Limits

universe v

namespace CategoryTheory.SpectralSequence.Sanity

variable {C : Type*} [Category C] [Abelian C] {R : Type*} [Ring R]
  {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- In a complex of modules, the image of `iCycles` is the kernel of the outgoing differential. -/
theorem mem_range_iCycles_iff {ι : Type*} {c' : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c') (i : ι) (x : K.X i) :
    x ∈ LinearMap.range (K.iCycles i).hom ↔ (K.d i (c'.next i)).hom x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp]
    simp
  · intro hx
    exact ⟨(K.sc i).moduleCatCyclesIso.inv (⟨x, hx⟩ : LinearMap.ker (K.sc i).g.hom),
      (K.sc i).moduleCatCyclesIso_inv_iCycles_apply ⟨x, hx⟩⟩

/-- Unfolding `pageRel` at `k = 0`: the graph of the identification of pages. -/
theorem mem_pageRel_zero (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (r r' : ℤ)
    (h₁ : r₀ ≤ r) (h₂ : r' = r + (0 : ℕ))
    (xz : (E.page r h₁).X pq ×
      (E.page r' (h₂ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))).X pq) :
    xz ∈ E.pageRel pq 0 r r' h₁ h₂ ↔
      (E.pageXIsoOfEq pq r r' (h₂.trans (add_zero r)).symm h₁).hom.hom xz.1 = xz.2 := by
  change xz ∈ LinearMap.range (LinearMap.id.prod (E.pageXIsoOfEq pq r r' _ _).hom.hom) ↔ _
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro h
    exact ⟨xz.1, _root_.Prod.ext rfl h⟩

/-- Unfolding `pageRel` at `k + 1`: one step `nextPageRel`, then `pageRel` at `k`. -/
theorem mem_pageRel_succ (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (r r' : ℤ) (h₁ : r₀ ≤ r) (h₂ : r' = r + (k + 1 : ℕ))
    (xz : (E.page r h₁).X pq ×
      (E.page r' (h₂ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))).X pq) :
    xz ∈ E.pageRel pq (k + 1) r r' h₁ h₂ ↔ ∃ y : (E.page (r + 1) (Int.le_add_one h₁)).X pq,
      (xz.1, y) ∈ E.nextPageRel pq r (r + 1) rfl h₁ ∧
      (y, xz.2) ∈ E.pageRel pq k (r + 1) r' (Int.le_add_one h₁) (by lia) :=
  Iff.rfl

/-- The identification of a page with itself is the identity. -/
theorem pageXIsoOfEq_self_apply (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (r : ℤ)
    (hr : r₀ ≤ r) (x : (E.page r hr).X pq) : (E.pageXIsoOfEq pq r r rfl hr).hom.hom x = x := by
  simp [SpectralSequence.pageXIsoOfEq]

/-- Unfolding `differentialRel`. -/
theorem mem_differentialRel (E : SpectralSequence (ModuleCat.{v} R) c r₀) (a b : κ) (r : ℤ)
    (k : ℕ) (hk : r = r₀ + k) (xz : (E.page r₀ le_rfl).X a × (E.page r₀ le_rfl).X b) :
    xz ∈ E.differentialRel a b r k hk ↔
      ∃ (y : (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X a)
        (w : (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X b),
        (xz.1, y) ∈ E.pageRel a k r₀ r le_rfl hk ∧ (xz.2, w) ∈ E.pageRel b k r₀ r le_rfl hk ∧
        ((E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).d a b).hom y = w :=
  Iff.rfl

/-- `pageRel` at `k = 0` from a page to itself is the diagonal. -/
theorem mem_pageRel_zero_self_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (r : ℤ)
    (h₁ : r₀ ≤ r) (h₂ : r = r + (0 : ℕ)) (x y : (E.page r h₁).X pq) :
    (x, y) ∈ E.pageRel pq 0 r r h₁ h₂ ↔ x = y := by
  constructor
  · rintro ⟨a, ha⟩
    have e₁ : a = x := congrArg _root_.Prod.fst ha
    have e₂ : (E.pageXIsoOfEq pq r r).hom.hom a = y := congrArg _root_.Prod.snd ha
    subst e₁ e₂
    simp only [SpectralSequence.pageXIsoOfEq, eqToIso_refl, Iso.refl_hom, ModuleCat.hom_id,
      LinearMap.id_coe, id_eq]
  · rintro rfl
    exact ⟨x, _root_.Prod.ext rfl (by
      simp only [SpectralSequence.pageXIsoOfEq, eqToIso_refl, Iso.refl_hom, ModuleCat.hom_id]
      rfl)⟩

/-- `pageRel` at its last step: `x` survives `k + 1` pages as `z` iff it survives `k` pages as
some `y` and `y` is a cycle of class `z`. -/
theorem mem_pageRel_add_one_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (r r' r'' : ℤ) (h₁ : r₀ ≤ r)
    (h₂ : r' = r + (k + 1 : ℕ)) (h₃ : r'' = r + k) (x : (E.page r h₁).X pq)
    (z : (E.page r' (h₂ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))).X pq) :
    (x, z) ∈ E.pageRel pq (k + 1) r r' h₁ h₂ ↔
      ∃ y : (E.page r'' (h₃ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))).X pq,
      (x, y) ∈ E.pageRel pq k r r'' h₁ h₃ ∧ (y, z) ∈ E.nextPageRel pq r'' r'
        (by rw [h₂, h₃]; push_cast; ring) (h₃ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _)) := by
  induction k generalizing r r' r'' with
  | zero =>
    obtain rfl : r = r'' := by simpa using h₃.symm
    obtain rfl : r' = r + 1 := by simpa using h₂
    constructor
    · rintro ⟨y, hxy, hyz⟩
      obtain rfl :=
        (mem_pageRel_zero_self_iff E pq (r + 1) (Int.le_add_one h₁) (by simp) y z).1 hyz
      exact ⟨x, (mem_pageRel_zero_self_iff E pq r h₁ (by simp) x x).2 rfl, hxy⟩
    · rintro ⟨y, hxy, hyz⟩
      obtain rfl := (mem_pageRel_zero_self_iff E pq r h₁ (by simp) x y).1 hxy
      exact ⟨z, hyz,
        (mem_pageRel_zero_self_iff E pq (r + 1) (Int.le_add_one h₁) (by simp) z z).2 rfl⟩
  | succ k ih =>
    constructor
    · rintro ⟨y₁, hxy₁, hy₁z⟩
      obtain ⟨y, hy₁y, hyz⟩ :=
        (ih (r + 1) r' r'' (Int.le_add_one h₁) (by rw [h₂]; push_cast; ring)
          (by rw [h₃]; push_cast; ring) y₁ z).1 hy₁z
      exact ⟨y, ⟨y₁, hxy₁, hy₁y⟩, hyz⟩
    · rintro ⟨y, ⟨y₁, hxy₁, hy₁y⟩, hyz⟩
      exact ⟨y₁, hxy₁, (ih (r + 1) r' r'' (Int.le_add_one h₁) (by rw [h₂]; push_cast; ring)
          (by rw [h₃]; push_cast; ring) y₁ z).2
        ⟨y, hy₁y, hyz⟩⟩

/-- `pageRel` is single-valued: only `0` survives as the class of `0`. -/
theorem eq_zero_of_zero_mem_pageRel (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (r r' : ℤ) (h₁ : r₀ ≤ r) (h₂ : r' = r + k)
    (y : (E.page r' (h₂ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))).X pq)
    (hy : (0, y) ∈ E.pageRel pq k r r' h₁ h₂) : y = 0 := by
  induction k generalizing r with
  | zero =>
    obtain ⟨a, ha⟩ := hy
    have e₁ : a = 0 := congrArg _root_.Prod.fst ha
    have e₂ : (E.pageXIsoOfEq pq r r').hom.hom a = y := congrArg _root_.Prod.snd ha
    rw [← e₂, e₁, map_zero]
  | succ k ih =>
    obtain ⟨y₁, ⟨w, hw⟩, hy₁y⟩ := hy
    have e₁ : ((E.page r).iCycles pq).hom w = 0 := congrArg _root_.Prod.fst hw
    have e₂ : ((E.page r).homologyπ pq ≫ (E.iso r (r + 1) pq).hom).hom w = y₁ :=
      congrArg _root_.Prod.snd hw
    have hw₀ : w = 0 :=
      (ModuleCat.mono_iff_injective ((E.page r h₁).iCycles pq)).1 inferInstance
        (e₁.trans (map_zero _).symm)
    rw [hw₀, map_zero] at e₂
    subst e₂
    exact ih (r + 1) (Int.le_add_one h₁) (by rw [h₂]; push_cast; ring) y hy₁y

/-- Every element of page `r + k` is the class of an element of page `r` surviving to it. -/
theorem exists_mem_pageRel_of_snd (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (r r' : ℤ) (h₁ : r₀ ≤ r) (h₂ : r' = r + k)
    (y : (E.page r' (h₂ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))).X pq) :
    ∃ x, (x, y) ∈ E.pageRel pq k r r' h₁ h₂ := by
  induction k generalizing r with
  | zero =>
    refine ⟨(E.pageXIsoOfEq pq r r').inv.hom y, (E.pageXIsoOfEq pq r r').inv.hom y,
      _root_.Prod.ext rfl ?_⟩
    change (E.pageXIsoOfEq pq r r').hom.hom ((E.pageXIsoOfEq pq r r').inv.hom y) = y
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id]
    rfl
  | succ k ih =>
    obtain ⟨y₁, hy₁⟩ := ih (r + 1) (Int.le_add_one h₁) (by rw [h₂]; push_cast; ring) y
    obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective
      ((E.page r).homologyπ pq ≫ (E.iso r (r + 1) pq).hom)).1 inferInstance y₁
    exact ⟨((E.page r).iCycles pq).hom w, y₁, ⟨w, _root_.Prod.ext rfl hw⟩, hy₁⟩

/-- If the differential into `pq` on page `r` is zero, only `0` represents `0` on page `r + 1`. -/
theorem eq_zero_of_mem_nextPageRel (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (h : (E.page r hr).d ((c r).prev pq) pq = 0) (y : (E.page r hr).X pq)
    (hy : (y, 0) ∈ E.nextPageRel pq r r' hrr' hr) : y = 0 := by
  obtain ⟨w, hw⟩ := hy
  have e₁ : ((E.page r).iCycles pq).hom w = y := congrArg _root_.Prod.fst hw
  have e₂ : ((E.page r).homologyπ pq ≫ (E.iso r r' pq).hom).hom w = 0 :=
    congrArg _root_.Prod.snd hw
  have hinj : Function.Injective
      (((E.page r).isoHomologyπ _ pq rfl h) ≪≫ (E.iso r r' pq)).toLinearEquiv :=
    LinearEquiv.injective _
  have e₃ : w = 0 := hinj (by simpa using e₂)
  rw [← e₁, e₃, map_zero]

/-- If the differential out of `pq` on page `r` is zero, every element of page `r` survives. -/
theorem exists_mem_nextPageRel (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (h : (E.page r hr).d pq ((c r).next pq) = 0) (y : (E.page r hr).X pq) :
    ∃ z, (y, z) ∈ E.nextPageRel pq r r' hrr' hr := by
  refine ⟨_, ((E.page r hr).iCyclesIso pq _ rfl h).inv.hom y, _root_.Prod.ext ?_ rfl⟩
  change ((E.page r hr).iCycles pq).hom (((E.page r hr).iCyclesIso pq _ rfl h).inv.hom y) = y
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCyclesIso_inv_hom_id]
  rfl

/-- `Z^{k+1} ⊆ Z^k`, on `pageRel`. -/
theorem map_fst_pageRel_succ_le (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (r r' r'' : ℤ) (h₁ : r₀ ≤ r) (h₂ : r' = r + (k + 1 : ℕ)) (h₃ : r'' = r + k) :
    (E.pageRel pq (k + 1) r r' h₁ h₂).map (LinearMap.fst R _ _) ≤
      (E.pageRel pq k r r'' h₁ h₃).map (LinearMap.fst R _ _) := by
  rintro x ⟨⟨x', z⟩, hxz, rfl⟩
  obtain ⟨y, hxy, -⟩ := (mem_pageRel_add_one_iff E pq k r r' r'' h₁ h₂ h₃ x' z).1 hxz
  exact ⟨(x', y), hxy, rfl⟩

/-- `Z^k ⊆ Z^{k+1}` when the differential out of `pq` on page `r + k` is zero. -/
theorem map_fst_pageRel_le_succ (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (r r' r'' : ℤ) (h₁ : r₀ ≤ r) (h₂ : r' = r + (k + 1 : ℕ)) (h₃ : r'' = r + k)
    (h : (E.page r'' (h₃ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))).d pq
      ((c r'').next pq) = 0) :
    (E.pageRel pq k r r'' h₁ h₃).map (LinearMap.fst R _ _) ≤
      (E.pageRel pq (k + 1) r r' h₁ h₂).map (LinearMap.fst R _ _) := by
  rintro x ⟨⟨x', y⟩, hxy, rfl⟩
  obtain ⟨z, hz⟩ := exists_mem_nextPageRel E pq r'' r' (by rw [h₂, h₃]; push_cast; ring) _ h y
  exact ⟨(x', z), (mem_pageRel_add_one_iff E pq k r r' r'' h₁ h₂ h₃ x' z).2 ⟨y, hxy, hz⟩, rfl⟩

/-- `B^k ⊆ B^{k+1}`, on `pageRel`. -/
theorem comap_inl_pageRel_le_succ (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (r r' r'' : ℤ) (h₁ : r₀ ≤ r) (h₂ : r' = r + (k + 1 : ℕ)) (h₃ : r'' = r + k) :
    (E.pageRel pq k r r'' h₁ h₃).comap (LinearMap.inl R _ _) ≤
      (E.pageRel pq (k + 1) r r' h₁ h₂).comap (LinearMap.inl R _ _) :=
  fun x hx => (mem_pageRel_add_one_iff E pq k r r' r'' h₁ h₂ h₃ x 0).2 ⟨0, hx, zero_mem _⟩

/-- If every differential on page `r` is zero, then `E^{r+1}_{p,q} ≅ E^r_{p,q}`. -/
theorem homological_page_succ_iso_of_d_eq_zero (E : HomologicalSpectralSequence C r₀) (r : ℤ)
    (hr : r₀ ≤ r) (hd : ∀ i j, (E.page r).d i j = 0) (pq : ℤ × ℤ) :
    Nonempty ((E.page (r + 1)).X pq ≅ (E.page r).X pq) :=
  ⟨(E.iso r (r + 1) pq).symm ≪≫ ((E.page r).isoHomologyπ _ pq rfl (hd _ _)).symm ≪≫
    (E.page r).iCyclesIso pq _ rfl (hd _ _)⟩

/-- A nonzero differential `d^r : E^r_{p,q} → E^r_{p',q'}` has `p' = p - r`, `q' = q + r - 1`. -/
theorem homological_bidegree_of_d_ne_zero (E : HomologicalSpectralSequence C r₀) (r : ℤ)
    (hr : r₀ ≤ r) (p q p' q' : ℤ) (hd : (E.page r).d (p, q) (p', q') ≠ 0) :
    p' = p - r ∧ q' = q + r - 1 := by
  by_contra hne
  refine hd ((E.page r).shape _ _ fun hrel => hne ?_)
  obtain ⟨h1, h2⟩ :=
    _root_.Prod.ext_iff.1 (show ((p, q) + (-r, r - 1) : ℤ × ℤ) = (p', q') from hrel)
  change p + -r = p' at h1
  change q + (r - 1) = q' at h2
  exact ⟨by omega, by omega⟩

/-- Degenerate case: `Z^0 = E^{r₀}`. -/
theorem cyclesSubmodule_zero (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) :
    E.cyclesSubmodule pq 0 = ⊤ :=
  eq_top_iff.2 fun x _ =>
    Submodule.mem_map.2 ⟨(x,
      (E.pageXIsoOfEq pq r₀ (r₀ + (0 : ℕ)) (add_zero r₀).symm le_rfl).hom.hom x),
      (mem_pageRel_zero E pq _ _ _ _ _).2 rfl, rfl⟩

/-- Degenerate case: `B^0 = 0`. -/
theorem boundariesSubmodule_zero (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) :
    E.boundariesSubmodule pq 0 = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have h := (mem_pageRel_zero E pq _ _ _ _ _).1 (Submodule.mem_comap.1 hx)
  exact (Submodule.mem_bot R).2 ((E.pageXIsoOfEq pq r₀ (r₀ + (0 : ℕ)) (add_zero r₀).symm
    le_rfl).toLinearEquiv.injective (h.trans (map_zero _).symm))

/-- `Z^1` is the kernel of `d^{r₀}`. -/
theorem mem_cyclesSubmodule_one_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (x : (E.page r₀ le_rfl).X pq) :
    x ∈ E.cyclesSubmodule pq 1 ↔ ((E.page r₀ le_rfl).d pq ((c r₀).next pq)).hom x = 0 := by
  rw [← mem_range_iCycles_iff, cyclesSubmodule, Submodule.mem_map]
  constructor
  · rintro ⟨⟨x', z⟩, hxz, rfl⟩
    obtain ⟨y, hy, -⟩ := (mem_pageRel_succ E pq 0 _ _ _ _ _).1 hxz
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hy
    exact ⟨w, congrArg _root_.Prod.fst hw⟩
  · rintro ⟨w, rfl⟩
    exact ⟨(_, _), (mem_pageRel_succ E pq 0 _ _ _ _ _).2 ⟨_, LinearMap.mem_range.2 ⟨w, rfl⟩,
      (mem_pageRel_zero E pq _ _ _ _ _).2 rfl⟩, rfl⟩

/-- Every element of `Z^∞` is a `d^{r₀}`-cycle. -/
theorem d_eq_zero_of_mem_infCycles (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (x : (E.page r₀ le_rfl).X pq) (hx : x ∈ E.infCycles pq) :
    ((E.page r₀ le_rfl).d pq ((c r₀).next pq)).hom x = 0 :=
  (mem_cyclesSubmodule_one_iff E pq x).1 ((Submodule.mem_iInf _).1 hx 1)

/-- Every `d^{r₀}`-boundary lies in `B^1`. -/
theorem d_mem_boundariesSubmodule_one (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (y : (E.page r₀ le_rfl).X ((c r₀).prev pq)) :
    ((E.page r₀ le_rfl).d ((c r₀).prev pq) pq).hom y ∈ E.boundariesSubmodule pq 1 := by
  have h₁ : ((E.page r₀ le_rfl).iCycles pq).hom (((E.page r₀ le_rfl).toCycles _ pq).hom y) =
      ((E.page r₀ le_rfl).d _ pq).hom y := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i]
  have h₂ : ((E.page r₀ le_rfl).homologyπ pq ≫ (E.iso r₀ (r₀ + 1) pq rfl le_rfl).hom).hom
      (((E.page r₀ le_rfl).toCycles _ pq).hom y) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      HomologicalComplex.toCycles_comp_homologyπ_assoc]
    simp
  rw [boundariesSubmodule, Submodule.mem_comap]
  exact (mem_pageRel_succ E pq 0 _ _ _ _ _).2 ⟨0, LinearMap.mem_range.2
    ⟨((E.page r₀ le_rfl).toCycles _ pq).hom y, _root_.Prod.ext h₁ h₂⟩,
    (mem_pageRel_zero E pq _ _ _ _ _).2 (map_zero _)⟩

/-- If `E ⇒ A` (homologically) and every `E^∞_{p,q}` is zero, then `A = 0`. -/
theorem homological_subsingleton_of_convergesTo
    {E : HomologicalSpectralSequence (ModuleCat.{v} R) r₀}
    {A : ℤ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] (h : E.ConvergesTo A)
    (hE : ∀ pq, Subsingleton (E.eInfty pq)) (n : ℤ) : Subsingleton (A n) := by
  have step : ∀ p, h.filtration.piece p n ≤ h.filtration.piece (p - 1) n := by
    intro p
    have key : ∀ q, h.filtration.piece p (p + q) ≤ h.filtration.piece (p - 1) (p + q) := by
      intro q z hz
      have := hE (p, q)
      have : Subsingleton (h.filtration.associatedGraded (p, q)) :=
        (h.iso p q).symm.injective.subsingleton
      exact (Submodule.Quotient.mk_eq_zero ((h.filtration.piece (p - 1) (p + q)).comap
        (h.filtration.piece p (p + q)).subtype)).1 (Subsingleton.elim
        (α := h.filtration.associatedGraded (p, q)) (Submodule.Quotient.mk ⟨z, hz⟩) 0)
    have h' := key (n - p)
    rwa [show p + (n - p) = n by omega] at h'
  have const : ∀ p, h.filtration.piece p n = h.filtration.piece 0 n := by
    intro p
    induction p with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      exact le_antisymm (by simpa using step (k + 1)) (h.filtration.mono (by omega) n)
    | pred k ih =>
      rw [← ih]
      exact le_antisymm (h.filtration.mono (by omega) n) (step (-k))
  obtain ⟨hsup, hinf⟩ := h.isConvergent n
  have e : (fun p => h.filtration.piece p n) = fun _ => h.filtration.piece 0 n := funext const
  rw [e, iSup_const] at hsup
  rw [e, iInf_const] at hinf
  have htb : (⊤ : Submodule R (A n)) = ⊥ := hsup.symm.trans hinf
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ (⊥ : Submodule R (A n)) := by rw [← htb]; exact Submodule.mem_top
  have hy : y ∈ (⊥ : Submodule R (A n)) := by rw [← htb]; exact Submodule.mem_top
  rw [(Submodule.mem_bot R).1 hx, (Submodule.mem_bot R).1 hy]

/-- If `E ⇒ A` (homologically), each `E^r_{p,q}` surjects onto `E^{r+1}_{p,q}` for large `r`. -/
theorem homological_exists_epi_of_convergesTo
    {E : HomologicalSpectralSequence (ModuleCat.{v} R) r₀} {A : ℤ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] (h : E.ConvergesTo A) (p q : ℤ) :
    ∃ r₁ : ℤ, ∀ (r : ℤ) (hr : r₀ ≤ r), r₁ ≤ r →
      ∃ f : (E.page r).X (p, q) ⟶ (E.page (r + 1)).X (p, q), Epi f := by
  obtain ⟨r₁, hr₁⟩ := h.eventually_d_eq_zero p q
  refine ⟨r₁, fun r hr hle => ⟨E.edgeEpi hr (p, q) ?_, by
    unfold SpectralSequence.edgeEpi; infer_instance⟩⟩
  rw [ComplexShape.next_eq' (ComplexShape.up' ((-r, r - 1) : ℤ × ℤ))
    (show ((p, q) + (-r, r - 1) : ℤ × ℤ) = (p - r, q + r - 1) from
      _root_.Prod.ext (show p + -r = p - r by ring) (show q + (r - 1) = q + r - 1 by ring))]
  exact hr₁ r hr hle

/-- If `E ⇒ A` (cohomologically) and every `E_∞^{p,q}` is zero, then `A = 0`. -/
theorem cohomological_subsingleton_of_convergesTo
    {E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀}
    {A : ℤ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] (h : E.ConvergesTo A)
    (hE : ∀ pq, Subsingleton (E.eInfty pq)) (n : ℤ) : Subsingleton (A n) := by
  have step : ∀ p, h.filtration.piece p n ≤ h.filtration.piece (p + 1) n := by
    intro p
    have key : ∀ q, h.filtration.piece p (p + q) ≤ h.filtration.piece (p + 1) (p + q) := by
      intro q z hz
      have := hE (p, q)
      have : Subsingleton (h.filtration.associatedGraded p (p + q)) :=
        (h.iso p q).symm.injective.subsingleton
      exact (Submodule.Quotient.mk_eq_zero ((h.filtration.piece (p + 1) (p + q)).comap
        (h.filtration.piece p (p + q)).subtype)).1 (Subsingleton.elim
        (α := h.filtration.associatedGraded p (p + q)) (Submodule.Quotient.mk ⟨z, hz⟩) 0)
    have h' := key (n - p)
    rwa [show p + (n - p) = n by omega] at h'
  have const : ∀ p, h.filtration.piece p n = h.filtration.piece 0 n := by
    intro p
    induction p with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      exact le_antisymm (h.filtration.anti (by omega) n) (step k)
    | pred k ih =>
      rw [← ih]
      exact le_antisymm (by simpa using step (-k - 1)) (h.filtration.anti (by omega) n)
  obtain ⟨hsup, hinf⟩ := h.isConvergent n
  have e : (fun p => h.filtration.piece p n) = fun _ => h.filtration.piece 0 n := funext const
  rw [e, iSup_const] at hsup
  rw [e, iInf_const] at hinf
  have htb : (⊤ : Submodule R (A n)) = ⊥ := hsup.symm.trans hinf
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ (⊥ : Submodule R (A n)) := by rw [← htb]; exact Submodule.mem_top
  have hy : y ∈ (⊥ : Submodule R (A n)) := by rw [← htb]; exact Submodule.mem_top
  rw [(Submodule.mem_bot R).1 hx, (Submodule.mem_bot R).1 hy]

/-- If `E ⇒ A` (cohomologically), each `E_{r+1}^{p,q}` injects into `E_r^{p,q}` for large `r`. -/
theorem cohomological_exists_mono_of_convergesTo
    {E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀} {A : ℤ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] (h : E.ConvergesTo A) (p q : ℤ) :
    ∃ r₁ : ℤ, ∀ (r : ℤ) (hr : r₀ ≤ r), r₁ ≤ r →
      ∃ f : (E.page (r + 1)).X (p, q) ⟶ (E.page r).X (p, q), Mono f := by
  obtain ⟨r₁, hr₁⟩ := h.eventually_d_eq_zero p q
  refine ⟨r₁, fun r hr hle => ⟨E.edgeMono hr (p, q) ?_, by
    unfold SpectralSequence.edgeMono; infer_instance⟩⟩
  rw [ComplexShape.prev_eq' (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ))
    (show ((p - r, q + r - 1) + (r, 1 - r) : ℤ × ℤ) = (p, q) from
      _root_.Prod.ext (show p - r + r = p by ring) (show q + r - 1 + (1 - r) = q by ring))]
  exact hr₁ r hr hle

/-- A spectral sequence collapsing at `E^r` collapses at `E^{r+1}`. -/
theorem collapsesAt_add_one (E : SpectralSequence C c r₀) (r : ℤ) (h : E.CollapsesAt r) :
    E.CollapsesAt (r + 1) :=
  fun r' hr' hle => h r' hr' (by omega)

/-- After a collapse at `E^r`, the pages stop changing: `E^{r'+1} ≅ E^{r'}` for `r' ≥ r`. -/
theorem page_succ_iso_of_collapsesAt (E : SpectralSequence C c r₀) (r r' : ℤ) (hr' : r₀ ≤ r')
    (hle : r ≤ r') (h : E.CollapsesAt r) (pq : κ) :
    Nonempty ((E.page (r' + 1)).X pq ≅ (E.page r').X pq) :=
  ⟨(E.iso r' (r' + 1) pq).symm ≪≫ ((E.page r').isoHomologyπ _ pq rfl (h r' hr' hle _ _)).symm ≪≫
    (E.page r').iCyclesIso pq _ rfl (h r' hr' hle _ _)⟩

/-- Homological first quadrant: for `r ≥ 2` every differential into a base term `E^r_{p,0}` is
zero (base terms are never boundaries). -/
theorem homological_d_to_base_eq_zero {E : HomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (h2 : 2 ≤ r) (p : ℤ) (ij : ℤ × ℤ) :
    (E.page r).d ij (p, 0) = 0 := by
  by_cases hij : (ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)).Rel ij (p, 0)
  · refine (hE r hr ij (Or.inr ?_)).eq_of_src _ _
    have h := congrArg _root_.Prod.snd (show ij + (-r, r - 1) = (p, 0) from hij)
    change ij.2 + (r - 1) = 0 at h
    omega
  · exact (E.page r).shape _ _ hij

/-- Cohomological first quadrant: for `r ≥ 2` every differential out of a base term `E_r^{p,0}`
is zero. -/
theorem cohomological_d_from_base_eq_zero {E : CohomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (h2 : 2 ≤ r) (p : ℤ) (ij : ℤ × ℤ) :
    (E.page r).d (p, 0) ij = 0 := by
  by_cases hij : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel (p, 0) ij
  · refine (hE r hr ij (Or.inr ?_)).eq_of_tgt _ _
    have h := congrArg _root_.Prod.snd (show ((p, 0) + (r, 1 - r) : ℤ × ℤ) = ij from hij)
    change 0 + (1 - r) = ij.2 at h
    omega
  · exact (E.page r).shape _ _ hij

/-- The edge monomorphism sends a class `y ∈ E^{r+1}` to a cycle of `E^r` representing `y`. -/
theorem edgeMono_mem_nextPageRel (E : SpectralSequence (ModuleCat.{v} R) c r₀) {r : ℤ}
    (hr : r₀ ≤ r) (pq : κ) (h : (E.page r hr).d ((c r).prev pq) pq = 0)
    (y : (E.page (r + 1) (Int.le_add_one hr)).X pq) :
    ((E.edgeMono hr pq h).hom y, y) ∈ E.nextPageRel pq r (r + 1) rfl hr := by
  refine LinearMap.mem_range.2 ⟨((E.page r hr).isoHomologyπ _ pq rfl h).inv.hom
    ((E.iso r (r + 1) pq rfl hr).inv.hom y), _root_.Prod.ext rfl ?_⟩
  show ((E.iso r (r + 1) pq rfl hr).inv ≫ ((E.page r hr).isoHomologyπ _ pq rfl h).inv ≫
    (E.page r hr).homologyπ pq ≫ (E.iso r (r + 1) pq rfl hr).hom).hom y = y
  simp

/-- The edge epimorphism sends a cycle of `E^r` to the class it represents in `E^{r+1}`. -/
theorem mem_nextPageRel_edgeEpi (E : SpectralSequence (ModuleCat.{v} R) c r₀) {r : ℤ}
    (hr : r₀ ≤ r) (pq : κ) (h : (E.page r hr).d pq ((c r).next pq) = 0)
    (z : (E.page r hr).cycles pq) :
    (((E.page r hr).iCycles pq).hom z, (E.edgeEpi hr pq h).hom (((E.page r hr).iCycles pq).hom z)) ∈
      E.nextPageRel pq r (r + 1) rfl hr := by
  refine LinearMap.mem_range.2 ⟨z, _root_.Prod.ext rfl ?_⟩
  show ((E.page r hr).homologyπ pq ≫ (E.iso r (r + 1) pq rfl hr).hom).hom z =
    ((E.page r hr).iCycles pq ≫ (E.page r hr).pOpcycles pq ≫
      ((E.page r hr).isoHomologyι pq _ rfl h).inv ≫ (E.iso r (r + 1) pq rfl hr).hom).hom z
  rw [← HomologicalComplex.homology_π_ι_assoc]
  simp

/-- On the first page, the homological transgression `E^{r₀}_{r₀,0} ⇢ E^{r₀}_{0,r₀-1}` is the
graph of `d^{r₀}`. -/
theorem mem_homological_transgression_zero_iff
    (E : HomologicalSpectralSequence (ModuleCat.{v} R) r₀) (x : (E.page r₀ le_rfl).X (r₀, 0))
    (z : (E.page r₀ le_rfl).X (0, r₀ - 1)) :
    (x, z) ∈ E.transgression r₀ 0 (add_zero r₀).symm ↔
      ((E.page r₀ le_rfl).d (r₀, 0) (0, r₀ - 1)).hom x = z := by
  rw [HomologicalSpectralSequence.transgression, mem_differentialRel]
  simp only [mem_pageRel_zero, pageXIsoOfEq_self_apply]
  constructor
  · rintro ⟨y, w, rfl, rfl, hd⟩
    exact hd
  · intro hd
    exact ⟨x, z, rfl, rfl, hd⟩

/-- On the first page, the cohomological transgression `E_{r₀}^{0,r₀-1} ⇢ E_{r₀}^{r₀,0}` is the
graph of `d_{r₀}`. -/
theorem mem_cohomological_transgression_zero_iff
    (E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀) (z : (E.page r₀ le_rfl).X (0, r₀ - 1))
    (x : (E.page r₀ le_rfl).X (r₀, 0)) :
    (z, x) ∈ E.transgression r₀ 0 (add_zero r₀).symm ↔
      ((E.page r₀ le_rfl).d (0, r₀ - 1) (r₀, 0)).hom z = x := by
  rw [CohomologicalSpectralSequence.transgression, mem_differentialRel]
  simp only [mem_pageRel_zero, pageXIsoOfEq_self_apply]
  constructor
  · rintro ⟨y, w, rfl, rfl, hd⟩
    exact hd
  · intro hd
    exact ⟨z, x, rfl, rfl, hd⟩

/-- `x ↦ 0` under the relation induced by `d^r : E^r_a → E^r_b`, `r = r₀ + k`, iff `x` survives
to page `r + 1`, when `b` is the target of the differential out of `a`. -/
theorem fst_zero_mem_differentialRel_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (a b : κ) (r : ℤ) (k : ℕ) (hk : r = r₀ + k) (hab : (c r).next a = b)
    (x : (E.page r₀ le_rfl).X a) :
    (x, 0) ∈ E.differentialRel a b r k hk ↔ x ∈ E.cyclesSubmodule a (k + 1) := by
  subst hab
  rw [mem_differentialRel]
  constructor
  · rintro ⟨y, w, hxy, hw, hd⟩
    obtain rfl := eq_zero_of_zero_mem_pageRel E _ k r₀ r le_rfl hk w hw
    obtain ⟨v, hv⟩ := (mem_range_iCycles_iff _ a y).2 hd
    refine ⟨(x, (E.iso r (r₀ + (k + 1 : ℕ)) a (by rw [hk]; push_cast; ring)).hom.hom
      ((E.page r _).homologyπ a |>.hom v)), ?_, rfl⟩
    refine (mem_pageRel_add_one_iff E a k r₀ _ r le_rfl rfl hk x _).2 ⟨y, hxy, ?_⟩
    exact LinearMap.mem_range.2 ⟨v, _root_.Prod.ext hv rfl⟩
  · rintro ⟨⟨x', z⟩, hxz, rfl⟩
    obtain ⟨y, hxy, hyz⟩ := (mem_pageRel_add_one_iff E a k r₀ _ r le_rfl rfl hk x' z).1 hxz
    obtain ⟨v, hv⟩ := LinearMap.mem_range.1 hyz
    refine ⟨y, 0, hxy, zero_mem _, ?_⟩
    exact (mem_range_iCycles_iff _ a y).1 ⟨v, congrArg _root_.Prod.fst hv⟩

/-- The homological transgression `τ : E^{r₀}_{n,0} ⇢ E^{r₀}_{0,n-1}`, `n = r₀ + k`, sends `x` to
`0` exactly when `x` survives to page `n + 1`: `x ∈ Z^{k+1}`. -/
theorem homological_transgression_zero_iff
    (E : HomologicalSpectralSequence (ModuleCat.{v} R) r₀) (n : ℤ) (k : ℕ) (hn : n = r₀ + k)
    (x : (E.page r₀ le_rfl).X (n, 0)) :
    (x, 0) ∈ E.transgression n k hn ↔ x ∈ E.cyclesSubmodule (n, 0) (k + 1) :=
  fst_zero_mem_differentialRel_iff E _ _ n k hn
    (ComplexShape.next_eq' _ (show ((n, 0) + (-n, n - 1) : ℤ × ℤ) = (0, n - 1) by
      ext <;> simp)) x

/-- The cohomological transgression `τ : E_{r₀}^{0,n-1} ⇢ E_{r₀}^{n,0}`, `n = r₀ + k`, sends `z`
to `0` exactly when `z` survives to page `n + 1`: `z ∈ Z^{k+1}`. -/
theorem cohomological_transgression_zero_iff
    (E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀) (n : ℤ) (k : ℕ) (hn : n = r₀ + k)
    (z : (E.page r₀ le_rfl).X (0, n - 1)) :
    (z, 0) ∈ E.transgression n k hn ↔ z ∈ E.cyclesSubmodule (0, n - 1) (k + 1) :=
  fst_zero_mem_differentialRel_iff E _ _ n k hn
    (ComplexShape.next_eq' _ (show ((0, n - 1) + (n, 1 - n) : ℤ × ℤ) = (n, 0) by
      ext <;> simp)) z

/-- Round trip: regrading a cohomological spectral sequence homologically and back gives the
same terms and the same differentials. -/
theorem toCohomological_toHomological (E : CohomologicalSpectralSequence C r₀) (r : ℤ)
    (hr : r₀ ≤ r) (i j : ℤ × ℤ) :
    ((HomologicalSpectralSequence.toCohomological E.toHomological).page r hr).X i =
        (E.page r hr).X i ∧
      HEq (((HomologicalSpectralSequence.toCohomological E.toHomological).page r hr).d i j)
        ((E.page r hr).d i j) := by
  refine ⟨show (E.page r hr).X (-(-i)) = _ by rw [neg_neg], ?_⟩
  show HEq ((E.page r hr).d (-(-i)) (-(-j))) _
  rw [neg_neg, neg_neg]

/-- A nonzero regraded differential `d^r : E^r_{p,q} → E^r_{p',q'}` has bidegree `(-r, r - 1)`. -/
theorem toHomological_bidegree_of_d_ne_zero (E : CohomologicalSpectralSequence C r₀) (r : ℤ)
    (hr : r₀ ≤ r) (p q p' q' : ℤ) (hd : (E.toHomological.page r hr).d (p, q) (p', q') ≠ 0) :
    p' = p - r ∧ q' = q + r - 1 := by
  change (E.page r hr).d (-p, -q) (-p', -q') ≠ 0 at hd
  by_contra hne
  refine hd ((E.page r hr).shape _ _ fun hrel => hne ?_)
  obtain ⟨h1, h2⟩ :=
    _root_.Prod.ext_iff.1 (show ((-p, -q) + (r, 1 - r) : ℤ × ℤ) = (-p', -q') from hrel)
  change -p + r = -p' at h1
  change -q + (1 - r) = -q' at h2
  exact ⟨by omega, by omega⟩

/-- Regraded homologically, a first-quadrant cohomological spectral sequence is third-quadrant:
`E^r_{p,q} = 0` when `p > 0` or `q > 0`. -/
theorem toHomological_isZero_of_isFirstQuadrant {E : CohomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (p q : ℤ) (h : 0 < p ∨ 0 < q) :
    IsZero ((E.toHomological.page r hr).X (p, q)) :=
  hE r hr (-p, -q) (by dsimp only; omega)

/-- `B^k ⊆ B^∞`. -/
theorem boundariesSubmodule_le_supBoundaries (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (pq : κ) (k : ℕ) : E.boundariesSubmodule pq k ≤ E.supBoundaries pq :=
  le_iSup (fun j => E.boundariesSubmodule pq j) k

/-- `B^k ⊆ Z^j` for all `k`, `j`: a boundary survives (as `0`) to every page. -/
theorem boundariesSubmodule_le_cyclesSubmodule (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (pq : κ) (k j : ℕ) : E.boundariesSubmodule pq k ≤ E.cyclesSubmodule pq j := by
  have hB : ∀ n, E.boundariesSubmodule pq n ≤ E.cyclesSubmodule pq n :=
    fun n x hx => ⟨(x, 0), hx, rfl⟩
  have hmono : Monotone fun n => E.boundariesSubmodule pq n := monotone_nat_of_le_succ fun n =>
    comap_inl_pageRel_le_succ E pq n r₀ (r₀ + (n + 1 : ℕ)) (r₀ + n) le_rfl rfl rfl
  have hanti : Antitone fun n => E.cyclesSubmodule pq n := antitone_nat_of_succ_le fun n =>
    map_fst_pageRel_succ_le E pq n r₀ (r₀ + (n + 1 : ℕ)) (r₀ + n) le_rfl rfl rfl
  exact (hmono (le_max_left k j)).trans ((hB _).trans (hanti (le_max_right k j)))

/-- If the differentials out of `pq` vanish from page `r₀ + k` on, `Z^k ⊆ Z^∞`. -/
theorem cyclesSubmodule_le_infCycles (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0) :
    E.cyclesSubmodule pq k ≤ E.infCycles pq := by
  refine le_iInf fun j => ?_
  rcases le_total j k with hjk | hkj
  · exact antitone_nat_of_succ_le (f := fun n => E.cyclesSubmodule pq n)
      (fun n => map_fst_pageRel_succ_le E pq n r₀ _ _ le_rfl rfl rfl) hjk
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
    clear hkj
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      exact ih.trans (map_fst_pageRel_le_succ E pq (k + m) r₀ _ _ le_rfl rfl rfl
        (h _ (by omega) (by push_cast; omega)))

/-- An element of `Z^k` survives to page `r = r₀ + k`. -/
theorem exists_mem_pageRel_of_mem_cyclesSubmodule (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (pq : κ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k) (x : (E.page r₀ le_rfl).X pq)
    (hx : x ∈ E.cyclesSubmodule pq k) : ∃ y, (x, y) ∈ E.pageRel pq k r₀ r le_rfl hk := by
  subst hk
  obtain ⟨⟨a, y⟩, hy, ha⟩ := hx
  change a = x at ha
  subst ha
  exact ⟨y, hy⟩

/-- `Z^k / B^k ≅ E^{r₀+k}` sends the class of `x` to the element that `x` survives to. -/
theorem cyclesQuotEquiv_mk (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (r : ℤ) (hk : r = r₀ + k) (x : (E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _))
    (y : (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X pq)
    (hxy : (x.1, y) ∈ E.pageRel pq k r₀ r le_rfl hk) :
    E.cyclesQuotEquiv pq k r hk (Submodule.Quotient.mk x) = y := by
  have hg : ∀ (z : _ × _) (_ : z ∈ E.pageRel pq k r₀ r le_rfl hk) (_ : z.1 = 0), z.2 = 0 :=
    fun z hz h₀ => eq_zero_of_zero_mem_pageRel E pq k r₀ r le_rfl hk z.2 (by
      obtain ⟨z₁, z₂⟩ := z
      subst h₀
      exact hz)
  have hmem := Submodule.mem_graph_toLinearPMap hg x
  rw [Submodule.toLinearPMap_apply_aux hg] at hmem
  exact sub_eq_zero.1 (hg _ (sub_mem hmem hxy) (sub_self _))

/-- `E^∞ → E^r` sends the class of `x ∈ Z^∞` to the element of page `r` that `x` survives to. -/
theorem eInftyToPage_mk (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ) (r : ℤ)
    (hk : r = r₀ + k)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d ((c r').prev pq) pq = 0)
    (x : E.infCycles pq) (y : (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X pq)
    (hxy : (x.1, y) ∈ E.pageRel pq k r₀ r le_rfl hk) :
    (E.eInftyToPage pq k r hk h).hom (Submodule.Quotient.mk x) = y :=
  cyclesQuotEquiv_mk E pq k r hk _ y hxy

/-- `E^r → E^∞` sends an element of page `r` to the class of any `x ∈ Z^∞` surviving to it. -/
theorem pageToEInfty_apply (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (r : ℤ) (hk : r = r₀ + k)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (x : (E.page r₀ le_rfl).X pq)
    (y : (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X pq)
    (hxy : (x, y) ∈ E.pageRel pq k r₀ r le_rfl hk) (hx : x ∈ E.infCycles pq) :
    (E.pageToEInfty pq k r hk h).hom y = Submodule.Quotient.mk ⟨x, hx⟩ := by
  have hsymm : (E.cyclesQuotEquiv pq k r hk).symm y =
      Submodule.Quotient.mk ⟨x, (x, y), hxy, rfl⟩ := (LinearEquiv.symm_apply_eq _).2
    (cyclesQuotEquiv_mk E pq k r hk ⟨x, (x, y), hxy, rfl⟩ y hxy).symm
  have hZ : (E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _) ≤ E.infCycles pq := by
    subst hk
    exact cyclesSubmodule_le_infCycles E pq k fun r' hr' h' => h r' hr' h'
  have hB : ((E.pageRel pq k r₀ r le_rfl hk).comap (LinearMap.inl R _ _)).comap
      ((E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _)).subtype ≤
      ((E.supBoundaries pq).comap (E.infCycles pq).subtype).comap (Submodule.inclusion hZ) := by
    subst hk
    exact fun z hz => le_iSup (fun j => E.boundariesSubmodule pq j) k hz
  change Submodule.mapQ _ _ (Submodule.inclusion hZ) hB ((E.cyclesQuotEquiv pq k r hk).symm y) = _
  rw [hsymm]
  rfl

/-- `E^∞ → E^r` is a monomorphism. -/
theorem mono_eInftyToPage (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (r : ℤ) (hk : r = r₀ + k)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d ((c r').prev pq) pq = 0) :
    Mono (E.eInftyToPage pq k r hk h) := by
  subst hk
  refine (ModuleCat.mono_iff_injective _).2 fun a b hab => ?_
  induction a using Submodule.Quotient.induction_on with | H x => ?_
  induction b using Submodule.Quotient.induction_on with | H x' => ?_
  obtain ⟨y, hy⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E pq k _ rfl x.1
    ((Submodule.mem_iInf _).1 x.2 k)
  obtain ⟨y', hy'⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E pq k _ rfl x'.1
    ((Submodule.mem_iInf _).1 x'.2 k)
  change (E.eInftyToPage pq k _ rfl h).hom _ = (E.eInftyToPage pq k _ rfl h).hom _ at hab
  rw [eInftyToPage_mk E pq k _ rfl h x y hy, eInftyToPage_mk E pq k _ rfl h x' y' hy'] at hab
  subst hab
  have hsub := sub_mem hy hy'
  rw [Prod.mk_sub_mk, sub_self] at hsub
  exact (Submodule.Quotient.eq _).2 (boundariesSubmodule_le_supBoundaries E pq k hsub)

/-- `E^r → E^∞` is an epimorphism. -/
theorem epi_pageToEInfty (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (r : ℤ) (hk : r = r₀ + k)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0) :
    Epi (E.pageToEInfty pq k r hk h) := by
  subst hk
  refine (ModuleCat.epi_iff_surjective _).2 fun a => ?_
  induction a using Submodule.Quotient.induction_on with | H x => ?_
  obtain ⟨y, hy⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E pq k _ rfl x.1
    ((Submodule.mem_iInf _).1 x.2 k)
  exact ⟨y, pageToEInfty_apply E pq k _ rfl h x.1 y hy x.2⟩

/-- `E^∞ → E^{r+1}` followed by the edge monomorphism `E^{r+1} ↪ E^r` is `E^∞ → E^r`. -/
theorem eInftyToPage_comp_edgeMono (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (r : ℤ) (hk : r = r₀ + k)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d ((c r').prev pq) pq = 0) :
    E.eInftyToPage pq (k + 1) (r + 1) (by rw [hk]; push_cast; ring)
        (fun r' hr' h' => h r' hr' (by omega)) ≫
      E.edgeMono (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k)) pq
        (h r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k)) le_rfl) =
        E.eInftyToPage pq k r hk h := by
  subst hk
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  induction a using Submodule.Quotient.induction_on with | H x => ?_
  obtain ⟨y', hy'⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E pq (k + 1) (r₀ + k + 1)
    (by push_cast; ring) x.1 ((Submodule.mem_iInf _).1 x.2 (k + 1))
  obtain ⟨y, hy, hyy'⟩ := (mem_pageRel_add_one_iff E pq k r₀ (r₀ + k + 1) (r₀ + k) le_rfl
    (by push_cast; ring) rfl x.1 y').1 hy'
  have hd := h (r₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k)) le_rfl
  change (E.edgeMono (le_add_of_nonneg_right (Nat.cast_nonneg k)) pq hd).hom
    ((E.eInftyToPage pq (k + 1) _ _ _).hom _) = _
  rw [eInftyToPage_mk E pq (k + 1) _ _ _ x y' hy', eInftyToPage_mk E pq k _ rfl h x y hy]
  have hsub := sub_mem (edgeMono_mem_nextPageRel E _ pq hd y') hyy'
  rw [Prod.mk_sub_mk, sub_self] at hsub
  exact sub_eq_zero.1 (eq_zero_of_mem_nextPageRel E pq _ _ rfl _ hd _ hsub)

/-- The edge epimorphism `E^r ↠ E^{r+1}` followed by `E^{r+1} → E^∞` is `E^r → E^∞`. -/
theorem edgeEpi_comp_pageToEInfty (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (r : ℤ) (hk : r = r₀ + k)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0) :
    E.edgeEpi (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k)) pq
        (h r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k)) le_rfl) ≫
      E.pageToEInfty pq (k + 1) (r + 1) (by rw [hk]; push_cast; ring)
        (fun r' hr' h' => h r' hr' (by omega)) = E.pageToEInfty pq k r hk h := by
  subst hk
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  have hd := h (r₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k)) le_rfl
  obtain ⟨x, hx⟩ := exists_mem_pageRel_of_snd E pq k r₀ _ le_rfl rfl y
  have hxinf : x ∈ E.infCycles pq :=
    cyclesSubmodule_le_infCycles E pq k (fun r' hr' h' => h r' hr' h') ⟨(x, y), hx, rfl⟩
  obtain ⟨w, rfl⟩ : ∃ w, ((E.page (r₀ + k) _).iCycles pq).hom w = y :=
    ⟨((E.page _ _).iCyclesIso pq _ rfl hd).inv.hom y, by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCyclesIso_inv_hom_id]
      rfl⟩
  have hx' := (mem_pageRel_add_one_iff E pq k r₀ (r₀ + k + 1) (r₀ + k) le_rfl
    (by push_cast; ring) rfl x _).2 ⟨_, hx, mem_nextPageRel_edgeEpi E _ pq hd w⟩
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, pageToEInfty_apply E pq (k + 1) _ _ _ x _ hx' hxinf,
    pageToEInfty_apply E pq k _ rfl h x _ hx hxinf]

/-- The complex with every term `M` and zero differentials. -/
def zeroDiffComplex {ι : Type} (c' : ComplexShape ι) (M : ModuleCat.{0} ℤ) :
    HomologicalComplex (ModuleCat.{0} ℤ) c' where
  X _ := M
  d _ _ := 0

/-- The spectral sequence whose pages are all `M`, with zero differentials. -/
noncomputable def constSS {ι : Type} (c' : ℤ → ComplexShape ι) (s : ℤ) (M : ModuleCat.{0} ℤ) :
    SpectralSequence (ModuleCat.{0} ℤ) c' s where
  page r _ := zeroDiffComplex (c' r) M
  iso r _ pq _ _ := ((zeroDiffComplex (c' r) M).isoHomologyπ _ pq rfl rfl).symm ≪≫
    (zeroDiffComplex (c' r) M).iCyclesIso pq _ rfl rfl

/-- Collapse instance: the constant spectral sequence with zero differentials collapses at its
first page. -/
theorem constSS_collapsesAt {ι : Type} (c' : ℤ → ComplexShape ι) (s : ℤ) (M : ModuleCat.{0} ℤ) :
    (constSS c' s M).CollapsesAt s := fun _ _ _ _ _ => rfl

/-- Non-instance (homological): the constant spectral sequence on `ℤ` is not first-quadrant
(its term at `(-1, 0)` is `ℤ`). -/
theorem constSS_int_not_isFirstQuadrant_homological :
    ¬ (constSS (fun r ↦ ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)) 2
      (ModuleCat.of ℤ ℤ)).IsFirstQuadrant := fun h => by
  have h0 : IsZero (ModuleCat.of ℤ ℤ) := h 2 le_rfl (-1, 0) (Or.inl (by norm_num))
  have := ModuleCat.isZero_iff_subsingleton.1 h0
  exact one_ne_zero (Subsingleton.elim (α := ℤ) 1 0)

/-- Non-instance (cohomological): the constant spectral sequence on `ℤ` is not first-quadrant. -/
theorem constSS_int_not_isFirstQuadrant_cohomological :
    ¬ (constSS (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2
      (ModuleCat.of ℤ ℤ)).IsFirstQuadrant := fun h => by
  have h0 : IsZero (ModuleCat.of ℤ ℤ) := h 2 le_rfl (-1, 0) (Or.inl (by norm_num))
  have := ModuleCat.isZero_iff_subsingleton.1 h0
  exact one_ne_zero (Subsingleton.elim (α := ℤ) 1 0)

/-- Cohomological first quadrant: for `r ≥ 1` every differential into a fibre term `E_r^{0,q}`
is zero. -/
theorem cohomological_d_to_fibre_eq_zero {E : CohomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (h1 : 1 ≤ r) (q : ℤ) (ij : ℤ × ℤ) :
    (E.page r).d ij (0, q) = 0 := by
  by_cases hij : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel ij (0, q)
  · refine (hE r hr ij (Or.inl ?_)).eq_of_src _ _
    have h := congrArg _root_.Prod.fst (show ij + (r, 1 - r) = (0, q) from hij)
    change ij.1 + r = 0 at h
    omega
  · exact (E.page r).shape _ _ hij

/-- Cohomological first quadrant: for `r ≥ 2` the base edge map `E_r^{p,0} ↠ E_{r+1}^{p,0}` is
defined and is an epimorphism. -/
theorem cohomological_base_edge_epi {E : CohomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (h2 : 2 ≤ r) (p : ℤ) :
    Epi (E.edgeEpi hr (p, 0) (cohomological_d_from_base_eq_zero hE r hr h2 p _)) := by
  unfold SpectralSequence.edgeEpi
  infer_instance

/-- Mathlib's `CohomologicalSpectralSequence` is May–Ponto's cohomologically graded spectral
sequence: a nonzero differential `d_r : E_r^{p,q} → E_r^{p',q'}` has `(p', q') = (p + r, q - r + 1)`,
and `H(E_r) ≅ E_{r+1}` at every `(p, q)`.
Catalogue: ht-def-cohomology-spectral-sequence. -/
theorem cohomologicalSpectralSequence_agreement (E : CohomologicalSpectralSequence C r₀) (r : ℤ)
    (hr : r₀ ≤ r) :
    (∀ p q p' q' : ℤ, (E.page r hr).d (p, q) (p', q') ≠ 0 → p' = p + r ∧ q' = q - r + 1) ∧
      ∀ pq : ℤ × ℤ, Nonempty ((E.page r hr).homology pq ≅ (E.page (r + 1)).X pq) := by
  refine ⟨fun p q p' q' hd => ?_, fun pq => ⟨E.iso r (r + 1) pq rfl hr⟩⟩
  by_contra hne
  refine hd ((E.page r hr).shape _ _ fun hrel => hne ?_)
  obtain ⟨h1, h2⟩ :=
    _root_.Prod.ext_iff.1 (show ((p, q) + (r, 1 - r) : ℤ × ℤ) = (p', q') from hrel)
  change p + r = p' at h1
  change q + (1 - r) = q' at h2
  exact ⟨by omega, by omega⟩

/-- Condition (1) of cohomological convergence as the source states it: for each `(p, q)` the
differentials `d_r : E_r^{p-r,q+r-1} → E_r^{p,q}` into `E_r^{p,q}` vanish on EVERY page `r ≥ r₁`.
Catches a `ConvergesTo` whose condition (1) asks for only one vanishing page, or for the outgoing
differentials. Catalogue: ht-def-spectral-sequence-convergence-cohomology. -/
theorem cohomological_d_into_eventually_eq_zero_of_convergesTo
    {E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀} {A : ℤ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] (h : E.ConvergesTo A) (p q : ℤ) :
    ∃ r₁ : ℤ, ∀ (r : ℤ) (hr : r₀ ≤ r), r₁ ≤ r →
      (E.page r).d (p - r, q + r - 1) (p, q) = 0 :=
  h.eventually_d_eq_zero p q

end CategoryTheory.SpectralSequence.Sanity

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.SpectralSequence.Sanity.RP3

variable {R : Type} [CommRing R] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- If the outgoing differentials at `pq` vanish from page `r₁` on, every element of a page
`r ≥ r₁` survives to every later page. -/
theorem exists_mem_pageRel (E : SpectralSequence (ModuleCat.{0} R) c r₀) (pq : κ) (r₁ : ℤ)
    (hout : ∀ (r : ℤ) (hr : r₀ ≤ r), r₁ ≤ r → (E.page r hr).d pq ((c r).next pq) = 0) :
    ∀ (k : ℕ) (r r' : ℤ) (h₁ : r₀ ≤ r) (h₂ : r' = r + k), r₁ ≤ r →
      ∀ x, ∃ y, (x, y) ∈ E.pageRel pq k r r' h₁ h₂ := by
  intro k
  induction k with
  | zero =>
    intro r r' h₁ h₂ _ x
    exact ⟨(E.pageXIsoOfEq pq r r' (h₂.trans (add_zero r)).symm h₁).hom.hom x,
      (mem_pageRel_zero E pq r r' h₁ h₂ (x, _)).2 rfl⟩
  | succ k ih =>
    intro r r' h₁ h₂ hr x
    obtain ⟨z, rfl⟩ := (mem_range_iCycles_iff _ _ x).2 (by rw [hout r h₁ hr]; rfl)
    obtain ⟨y, hy⟩ := ih (r + 1) r' (Int.le_add_one h₁) (by push_cast at h₂; lia) (by lia)
      (((E.page r h₁).homologyπ pq ≫ (E.iso r (r + 1) pq rfl h₁).hom).hom z)
    exact ⟨y, (mem_pageRel_succ E pq k r r' h₁ h₂ _).2 ⟨_, ⟨z, rfl⟩, hy⟩⟩

/-- If the incoming differentials at `pq` vanish from page `r₁` on, no nonzero element of a page
`r ≥ r₁` represents `0` on a later page. -/
theorem eq_zero_of_mem_pageRel (E : SpectralSequence (ModuleCat.{0} R) c r₀) (pq : κ) (r₁ : ℤ)
    (hin : ∀ (r : ℤ) (hr : r₀ ≤ r), r₁ ≤ r → (E.page r hr).d ((c r).prev pq) pq = 0) :
    ∀ (k : ℕ) (r r' : ℤ) (h₁ : r₀ ≤ r) (h₂ : r' = r + k), r₁ ≤ r →
      ∀ x, (x, 0) ∈ E.pageRel pq k r r' h₁ h₂ → x = 0 := by
  intro k
  induction k with
  | zero =>
    intro r r' h₁ h₂ _ x hx
    have h := (mem_pageRel_zero E pq r r' h₁ h₂ (x, 0)).1 hx
    exact (E.pageXIsoOfEq pq r r' _ h₁).toLinearEquiv.injective (h.trans (map_zero _).symm)
  | succ k ih =>
    intro r r' h₁ h₂ hr x hx
    obtain ⟨y, ⟨z, hz⟩, hy⟩ := (mem_pageRel_succ E pq k r r' h₁ h₂ _).1 hx
    have hy0 := ih (r + 1) r' (Int.le_add_one h₁) (by push_cast at h₂; lia) (by lia) y hy
    subst hy0
    have e1 : ((E.page r h₁).iCycles pq).hom z = x := congrArg _root_.Prod.fst hz
    have e2 : ((E.page r h₁).homologyπ pq ≫ (E.iso r (r + 1) pq rfl h₁).hom).hom z = 0 :=
      congrArg _root_.Prod.snd hz
    have e3 : z = 0 := by
      have hinj : Function.Injective
          (((E.page r h₁).isoHomologyπ _ pq rfl (hin r h₁ hr)) ≪≫
            (E.iso r (r + 1) pq rfl h₁)).toLinearEquiv := LinearEquiv.injective _
      exact hinj (by simpa using e2)
    rw [← e1, e3, map_zero]

/-- An element representing `0` on the next page is a boundary. -/
theorem mem_range_d_of_mem_nextPageRel (E : SpectralSequence (ModuleCat.{0} R) c r₀) (pq : κ)
    (r : ℤ) (hr : r₀ ≤ r) (x : (E.page r hr).X pq)
    (hx : (x, 0) ∈ E.nextPageRel pq r (r + 1) rfl hr) :
    x ∈ LinearMap.range ((E.page r hr).d ((c r).prev pq) pq).hom := by
  obtain ⟨z, hz⟩ := hx
  have e1 : ((E.page r hr).iCycles pq).hom z = x := congrArg _root_.Prod.fst hz
  have e2 : ((E.page r hr).homologyπ pq ≫ (E.iso r (r + 1) pq rfl hr).hom).hom z = 0 :=
    congrArg _root_.Prod.snd hz
  have e3 : ((E.page r hr).homologyπ pq).hom z = 0 :=
    (E.iso r (r + 1) pq rfl hr).toLinearEquiv.injective (by simpa using e2)
  have e4 : ((E.page r hr).sc pq).pOpcycles x = 0 := by
    rw [← e1]
    change ((E.page r hr).iCycles pq ≫ (E.page r hr).pOpcycles pq).hom z = 0
    rw [← HomologicalComplex.homology_π_ι, ModuleCat.hom_comp, LinearMap.comp_apply, e3,
      map_zero]
  exact (((E.page r hr).sc pq).moduleCat_pOpcycles_eq_zero_iff x).1 e4

/-- `P ⧸ Q ∩ P ≃ M ⧸ Q` when `P = ⊤`. -/
def topQuotEquiv {M : Type*} [AddCommGroup M] [Module R M] (P Q : Submodule R M) (hP : P = ⊤) :
    (P ⧸ Q.comap P.subtype) ≃ₗ[R] M ⧸ Q :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofTop P hP) (by
    subst hP
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩)

theorem range_mapQ {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : Submodule R M) (q : Submodule R N) (f : M →ₗ[R] N) (h : p ≤ q.comap f) :
    LinearMap.range (p.mapQ q f h) = (LinearMap.range f).map q.mkQ := by
  rw [← LinearMap.range_comp_of_range_eq_top _ (Submodule.range_mkQ p), Submodule.mapQ_mkQ,
    LinearMap.range_comp]

/-- The subgroup `2ℤ ⊆ ℤ`. -/
def two : Submodule ℤ ℤ := LinearMap.range (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ)

/-- The positions `(0,0)` and `(2,1)`, where the `E₂`-term `ℤ` survives to `E∞`. -/
def Surv (pq : ℤ × ℤ) : Prop := pq = (0, 0) ∨ pq = (2, 1)

instance : DecidablePred Surv := fun _ => inferInstanceAs (Decidable (_ ∨ _))

variable (src tgt : ℤ × ℤ)

/-- The entry of page `r` at `pq` is `ℤ ⧸ ideal r pq`: `ℤ` at `(0,0)`, `(2,1)`, at `tgt` on page
`2` and at `src` on page `2`; `ℤ/2` at `tgt` on pages `≥ 3`; `0` elsewhere. -/
def ideal (r : ℤ) (pq : ℤ × ℤ) : Submodule ℤ ℤ :=
  if Surv pq then ⊥ else if pq = tgt then (if r = 2 then ⊥ else two)
  else if pq = src ∧ r = 2 then ⊥ else ⊤

/-- The entry `E^r_{pq}` as a `ℤ`-module. -/
abbrev obj (r : ℤ) (pq : ℤ × ℤ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ ⧸ ideal src tgt r pq)

variable {src tgt}

theorem ideal_src (hsrc : ¬ Surv src) : ideal src tgt 2 src = ⊥ := by
  unfold ideal; split_ifs <;> simp_all

theorem ideal_tgt (htgt : ¬ Surv tgt) (r : ℤ) :
    ideal src tgt r tgt = if r = 2 then ⊥ else two := by
  unfold ideal; simp [htgt]

variable (src tgt)

/-- The differentials: `d² = 2 : E²_{src} → E²_{tgt}`, all other differentials zero. -/
def dMap (hsrc : ¬ Surv src) (r : ℤ) (i j : ℤ × ℤ) : obj src tgt r i ⟶ obj src tgt r j :=
  if h : r = 2 ∧ i = src ∧ j = tgt then
    ModuleCat.ofHom (Submodule.mapQ _ _ (2 • LinearMap.id) (by
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [ideal_src hsrc]; exact bot_le))
  else 0

variable {src tgt}

theorem dMap_eq_zero (hsrc : ¬ Surv src) {r : ℤ} {i j : ℤ × ℤ}
    (h : ¬ (r = 2 ∧ i = src ∧ j = tgt)) : dMap src tgt hsrc r i j = 0 := by
  unfold dMap; exact dif_neg h

variable (c : ℤ → ComplexShape (ℤ × ℤ)) (hrel : (c 2).Rel src tgt) (hne : src ≠ tgt)
  (hsrc : ¬ Surv src)

/-- The `r`-th page. -/
def page (r : ℤ) : HomologicalComplex (ModuleCat.{0} ℤ) (c r) where
  X := obj src tgt r
  d := dMap src tgt hsrc r
  shape i j h := by
    refine dMap_eq_zero hsrc ?_
    rintro ⟨rfl, rfl, rfl⟩
    exact h hrel
  d_comp_d' i j k _ _ := by
    by_cases h₁ : r = 2 ∧ i = src ∧ j = tgt
    · rw [dMap_eq_zero hsrc (j := k) (fun h₂ => hne (h₂.2.1.symm.trans h₁.2.2)), comp_zero]
    · rw [dMap_eq_zero hsrc h₁, zero_comp]

variable {c}

theorem page_d_eq_zero {r : ℤ} {i j : ℤ × ℤ} (h : ¬ (r = 2 ∧ i = src ∧ j = tgt)) :
    (page c hrel hne hsrc r).d i j = 0 :=
  dMap_eq_zero hsrc h

theorem page_d_src_tgt : ((page c hrel hne hsrc 2).d src tgt).hom =
    Submodule.mapQ (ideal src tgt 2 src) (ideal src tgt 2 tgt) (2 • LinearMap.id)
      (by rw [ideal_src hsrc]; exact bot_le) := by
  change (dMap src tgt hsrc 2 src tgt).hom = _
  unfold dMap
  rw [dif_pos ⟨rfl, rfl, rfl⟩]
  rfl

theorem ideal_src_tgt_le (htgt : ¬ Surv tgt) : ideal src tgt 2 tgt ≤ two := by
  rw [ideal_tgt htgt]; exact bot_le

/-- `E²_{tgt} ⧸ d²(E²_{src}) ≅ ℤ ⧸ 2`. -/
def tgtQuotEquiv (htgt : ¬ Surv tgt) :
    ((page c hrel hne hsrc 2).X tgt ⧸
      LinearMap.range ((page c hrel hne hsrc 2).d ((c 2).prev tgt) tgt).hom) ≃ₗ[ℤ] ℤ ⧸ two :=
  Submodule.quotEquivOfEq _ (two.map (ideal src tgt 2 tgt).mkQ) (by
      rw [(c 2).prev_eq' hrel, page_d_src_tgt]
      exact range_mapQ _ _ _ _) ≪≫ₗ
    Submodule.quotientQuotientEquivQuotient _ _ (ideal_src_tgt_le htgt)

/-- `H(E²)_{tgt} = ℤ ⧸ 2 = E³_{tgt}`. -/
def isoTgt (htgt : ¬ Surv tgt) :
    (page c hrel hne hsrc 2).homology tgt ≅ (page c hrel hne hsrc (2 + 1)).X tgt :=
  (page c hrel hne hsrc 2).isoHomologyι tgt _ rfl
      (page_d_eq_zero hrel hne hsrc fun h => hne h.2.1.symm) ≪≫
    ((page c hrel hne hsrc 2).sc tgt).moduleCatOpcyclesIso ≪≫
    LinearEquiv.toModuleIso (tgtQuotEquiv hrel hne hsrc htgt ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (by rw [ideal_tgt htgt]; simp))

theorem isZero_homology_src (htgt : ¬ Surv tgt) :
    IsZero ((page c hrel hne hsrc 2).homology src) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ _ _ _ rfl ((c 2).next_eq' hrel),
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  intro x hx
  change ((page c hrel hne hsrc 2).d src tgt).hom x = 0 at hx
  rw [page_d_src_tgt] at hx
  induction x using Submodule.Quotient.induction_on with
  | H n =>
    change Submodule.Quotient.mk (2 • n) = (0 : ℤ ⧸ ideal src tgt 2 tgt) at hx
    rw [Submodule.Quotient.mk_eq_zero, ideal_tgt htgt, if_pos rfl, Submodule.mem_bot] at hx
    have : n = 0 := by simpa using hx
    subst this
    exact zero_mem _

theorem isZero_obj {r : ℤ} {pq : ℤ × ℤ} (h : ideal src tgt r pq = ⊤) :
    IsZero (obj src tgt r pq) := by
  have : Subsingleton (ℤ ⧸ ideal src tgt r pq) := Submodule.Quotient.subsingleton_iff.2 h
  exact ModuleCat.isZero_of_subsingleton _

/-- Away from `(2, src)` and `(2, tgt)` both differentials vanish, and `H(E^r) = E^r = E^{r+1}`. -/
def isoOther (r r' : ℤ) (pq : ℤ × ℤ) (hrr' : r + 1 = r') (hr : 2 ≤ r)
    (h₁ : ¬ (r = 2 ∧ pq = tgt)) (h₂ : ¬ (r = 2 ∧ pq = src)) :
    (page c hrel hne hsrc r).homology pq ≅ (page c hrel hne hsrc r').X pq :=
  ((page c hrel hne hsrc r).isoHomologyπ _ pq rfl
      (page_d_eq_zero hrel hne hsrc fun h => h₁ ⟨h.1, h.2.2⟩)).symm ≪≫
    (page c hrel hne hsrc r).iCyclesIso pq _ rfl
      (page_d_eq_zero hrel hne hsrc fun h => h₂ ⟨h.1, h.2.1⟩) ≪≫
    eqToIso (congrArg (fun I => ModuleCat.of ℤ (ℤ ⧸ I)) (by
      unfold ideal
      by_cases hs : Surv pq
      · simp [hs]
      by_cases ht : pq = tgt
      · subst ht
        have : r ≠ 2 := fun h => h₁ ⟨h, rfl⟩
        simp [hs, this, show r' ≠ 2 by lia]
      by_cases hp : pq = src
      · subst hp
        have : r ≠ 2 := fun h => h₂ ⟨h, rfl⟩
        simp [hs, ht, this, show r' ≠ 2 by lia]
      simp [hs, ht, hp]))

/-- The identification `H(E^r) ≅ E^{r+1}`. -/
def pageIso (htgt : ¬ Surv tgt) (r r' : ℤ) (pq : ℤ × ℤ) (hrr' : r + 1 = r') (hr : 2 ≤ r) :
    (page c hrel hne hsrc r).homology pq ≅ (page c hrel hne hsrc r').X pq := by
  by_cases h₁ : r = 2 ∧ pq = tgt
  · obtain ⟨rfl, rfl⟩ := h₁
    subst hrr'
    exact isoTgt hrel hne hsrc htgt
  by_cases h₂ : r = 2 ∧ pq = src
  · obtain ⟨rfl, rfl⟩ := h₂
    subst hrr'
    exact (isZero_homology_src hrel hne hsrc htgt).iso (isZero_obj (by
      unfold ideal; simp [hsrc, hne]))
  exact isoOther hrel hne hsrc r r' pq hrr' hr h₁ h₂

/-- The spectral sequence with `E²` given by `page 2`, `d² = 2 : E²_{src} → E²_{tgt}`. -/
abbrev specSeq (htgt : ¬ Surv tgt) : SpectralSequence (ModuleCat.{0} ℤ) c 2 where
  page r _ := page c hrel hne hsrc r
  iso r r' pq hrr' hr := pageIso hrel hne hsrc htgt r r' pq hrr' hr

theorem subsingleton_quot {M : Type*} [AddCommGroup M] [Module ℤ M] [Subsingleton M]
    (p : Submodule ℤ M) : Subsingleton (M ⧸ p) :=
  ⟨fun a b => Submodule.Quotient.induction_on _ a fun x =>
    Submodule.Quotient.induction_on _ b fun y => congrArg _ (Subsingleton.elim x y)⟩

theorem mapQ_two_injective (htgt : ¬ Surv tgt) :
    Function.Injective ((page c hrel hne hsrc 2).d src tgt).hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, page_d_src_tgt] at hx
  induction x using Submodule.Quotient.induction_on with
  | H n =>
    change Submodule.Quotient.mk (2 • n) = (0 : ℤ ⧸ ideal src tgt 2 tgt) at hx
    rw [Submodule.Quotient.mk_eq_zero, ideal_tgt htgt, if_pos rfl, Submodule.mem_bot] at hx
    have : n = 0 := by simpa using hx
    subst this
    exact zero_mem _

variable (htgt : ¬ Surv tgt)

theorem specSeq_d_eq_zero {r : ℤ} (hr : 2 ≤ r) {i j : ℤ × ℤ}
    (h : ¬ (r = 2 ∧ i = src ∧ j = tgt)) : ((specSeq hrel hne hsrc htgt).page r hr).d i j = 0 :=
  page_d_eq_zero hrel hne hsrc h

theorem infCycles_eq_top (pq : ℤ × ℤ) (hpq : pq ≠ src) :
    (specSeq hrel hne hsrc htgt).infCycles pq = ⊤ := by
  refine eq_top_iff.2 fun x _ => Submodule.mem_iInf _ |>.2 fun k => ?_
  obtain ⟨y, hy⟩ := exists_mem_pageRel (specSeq hrel hne hsrc htgt) pq 2
    (fun _ hr _ => specSeq_d_eq_zero hrel hne hsrc htgt hr fun h => hpq h.2.1)
    k 2 (2 + k) le_rfl rfl le_rfl x
  exact Submodule.mem_map.2 ⟨(x, y), hy, rfl⟩

theorem supBoundaries_eq_bot (pq : ℤ × ℤ) (hpq : pq ≠ tgt) :
    (specSeq hrel hne hsrc htgt).supBoundaries pq = ⊥ :=
  iSup_eq_bot.2 fun k => eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2
    (eq_zero_of_mem_pageRel (specSeq hrel hne hsrc htgt) pq 2
      (fun _ hr _ => specSeq_d_eq_zero hrel hne hsrc htgt hr fun h => hpq h.2.2)
      k 2 (2 + k) le_rfl rfl le_rfl x hx)

theorem supBoundaries_tgt :
    (specSeq hrel hne hsrc htgt).supBoundaries tgt = LinearMap.range
      (((specSeq hrel hne hsrc htgt).page 2).d ((c 2).prev tgt) tgt).hom := by
  apply le_antisymm
  · refine iSup_le fun k => ?_
    cases k with
    | zero => rw [boundariesSubmodule_zero]; exact bot_le
    | succ k =>
      intro x hx
      obtain ⟨y, hxy, hy⟩ :=
        (mem_pageRel_succ _ tgt k 2 (2 + ((k + 1 : ℕ) : ℤ)) le_rfl rfl _).1 hx
      have hy0 := eq_zero_of_mem_pageRel (specSeq hrel hne hsrc htgt) tgt 3
        (fun _ hr h3 => specSeq_d_eq_zero hrel hne hsrc htgt hr fun h => by lia)
        k (2 + 1) _ _ (by push_cast; ring) (by norm_num) y hy
      subst hy0
      exact mem_range_d_of_mem_nextPageRel _ tgt 2 le_rfl x hxy
  · rintro _ ⟨y, rfl⟩
    exact le_iSup (fun k => (specSeq hrel hne hsrc htgt).boundariesSubmodule tgt k) 1
      (d_mem_boundariesSubmodule_one _ tgt y)

theorem infCycles_src : (specSeq hrel hne hsrc htgt).infCycles src = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2 ?_
  have h := d_eq_zero_of_mem_infCycles _ src x hx
  rw [(c 2).next_eq' hrel] at h
  exact mapQ_two_injective hrel hne hsrc htgt (h.trans (map_zero _).symm)

/-- `E∞_{tgt} ≅ ℤ ⧸ 2`. -/
def eInftyEquivTgt : (specSeq hrel hne hsrc htgt).eInfty tgt ≃ₗ[ℤ] ℤ ⧸ two :=
  topQuotEquiv _ _ (infCycles_eq_top hrel hne hsrc htgt tgt (Ne.symm hne)) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (supBoundaries_tgt hrel hne hsrc htgt) ≪≫ₗ
    tgtQuotEquiv hrel hne hsrc htgt

/-- The ideal with `E∞_{pq} ≅ ℤ ⧸ eIdeal pq`. -/
def eIdeal (pq : ℤ × ℤ) : Submodule ℤ ℤ := if Surv pq then ⊥ else if pq = tgt then two else ⊤

theorem subsingleton_eInfty (pq : ℤ × ℤ) (hs : ¬ Surv pq) (ht : pq ≠ tgt) :
    Subsingleton ((specSeq hrel hne hsrc htgt).eInfty pq) := by
  by_cases hp : pq = src
  · subst hp
    have : Subsingleton ((specSeq hrel hne hsrc htgt).infCycles pq) := by
      rw [infCycles_src]; infer_instance
    exact subsingleton_quot _
  · have : Subsingleton (ℤ ⧸ ideal src tgt 2 pq) :=
      Submodule.Quotient.subsingleton_iff.2 (by unfold ideal; simp [hs, ht, hp])
    have : Subsingleton ((specSeq hrel hne hsrc htgt).infCycles pq) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim (α := ℤ ⧸ ideal src tgt 2 pq) _ _)⟩
    exact subsingleton_quot _

/-- `E∞_{pq} ≅ ℤ ⧸ eIdeal pq`: `ℤ` at `(0,0)`, `(2,1)`, `ℤ/2` at `tgt`, `0` elsewhere. -/
def eInftyEquiv (pq : ℤ × ℤ) :
    (specSeq hrel hne hsrc htgt).eInfty pq ≃ₗ[ℤ] ℤ ⧸ eIdeal (tgt := tgt) pq := by
  by_cases hs : Surv pq
  · have hp : pq ≠ src := fun h => hsrc (h ▸ hs)
    have ht : pq ≠ tgt := fun h => htgt (h ▸ hs)
    exact topQuotEquiv _ _ (infCycles_eq_top hrel hne hsrc htgt pq hp) ≪≫ₗ
      Submodule.quotEquivOfEqBot _ (supBoundaries_eq_bot hrel hne hsrc htgt pq ht) ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (by unfold ideal eIdeal; simp [hs])
  by_cases ht : pq = tgt
  · subst ht
    exact eInftyEquivTgt hrel hne hsrc htgt ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (by unfold eIdeal; simp [hs])
  · have := subsingleton_eInfty hrel hne hsrc htgt pq hs ht
    have : Subsingleton (ℤ ⧸ eIdeal (tgt := tgt) pq) :=
      Submodule.Quotient.subsingleton_iff.2 (by unfold eIdeal; simp [hs, ht])
    exact LinearEquiv.ofSubsingleton _ _

end CategoryTheory.SpectralSequence.Sanity.RP3

namespace CategoryTheory.SpectralSequence.Sanity.RP3

variable {R : Type} [CommRing R]

/-- If `F_p = ⊤` and `F_{p-1} = ⊥` in degree `n`, then `F_p / F_{p-1} ≅ A_n`. -/
def quotTopBotEquiv {M : Type*} [AddCommGroup M] [Module R M] (P Q : Submodule R M)
    (hP : P = ⊤) (hQ : Q = ⊥) : (P ⧸ Q.comap P.subtype) ≃ₗ[R] M :=
  (topQuotEquiv (R := R) P Q hP).trans (Submodule.quotEquivOfEqBot Q hQ)

theorem subsingleton_quot_of {M : Type*} [AddCommGroup M] [Module R M] (P Q : Submodule R M)
    (h : P = ⊥ ∨ Q = ⊤) : Subsingleton (P ⧸ Q.comap P.subtype) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ => ?_)
  rcases h with h | h
  · have hx : (x : M) = 0 := (Submodule.mem_bot R).1 (h ▸ x.2)
    simp [Submodule.mem_comap, hx]
  · simp [h]

/-- The homological model: `E²_{p,q} = H_p(S²; H_q(S¹))`, with `d² : E²_{2,0} → E²_{0,1}`
multiplication by the Euler number `2` of the circle bundle `ℝP³ = L(2,1) → S²`. -/
abbrev serreH : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2 :=
  specSeq (c := fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) (src := (2, 0)) (tgt := (0, 1))
    (by change ((2, 0) + (-2, 2 - 1) : ℤ × ℤ) = (0, 1); decide) (by decide)
    (by unfold Surv; decide) (by unfold Surv; decide)

/-- `ℤ ⧸ idealH n = H_n(ℝP³)`: `ℤ` for `n = 0, 3`, `ℤ/2` for `n = 1`, `0` otherwise. -/
def idealH (n : ℤ) : Submodule ℤ ℤ := if n = 0 ∨ n = 3 then ⊥ else if n = 1 then two else ⊤

/-- The abutment `H_*(ℝP³; ℤ)`. -/
abbrev homologyRP3 (n : ℤ) : Type := ℤ ⧸ idealH n

/-- The Serre filtration of `H_*(ℝP³)`: `F_p H_n = H_n` if `p ≥ 0` and `p ≥ n - 1`, else `0`. -/
def pieceH (p n : ℤ) : Submodule ℤ (homologyRP3 n) := if 0 ≤ p ∧ n - 1 ≤ p then ⊤ else ⊥

/-- The Serre filtration of `H_*(ℝP³)`. -/
def filtH : GradedModule.Filtration ℤ homologyRP3 where
  piece := pieceH
  mono p q h n := by
    unfold pieceH
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact bot_le | lia

theorem filtH_isConvergent : filtH.IsConvergent := fun n => by
  refine ⟨eq_top_iff.2 (le_iSup_of_le (max 0 n) ?_), eq_bot_iff.2 (iInf_le_of_le (-1) ?_)⟩
  · have := le_max_left 0 n
    have := le_max_right 0 n
    change ⊤ ≤ pieceH _ _
    rw [pieceH, if_pos ⟨by lia, by lia⟩]
  · change pieceH _ _ ≤ ⊥
    rw [pieceH, if_neg (by lia)]

/-- `ℤ ⧸ grIdealH (p, q) ≅ F_p H_{p+q} / F_{p-1} H_{p+q}`. -/
def grIdealH (pq : ℤ × ℤ) : Submodule ℤ ℤ :=
  if (0 ≤ pq.1 ∧ pq.1 + pq.2 - 1 ≤ pq.1) ∧ ¬ (0 ≤ pq.1 - 1 ∧ pq.1 + pq.2 - 1 ≤ pq.1 - 1) then
    idealH (pq.1 + pq.2) else ⊤

def grEquivH (pq : ℤ × ℤ) : filtH.associatedGraded pq ≃ₗ[ℤ] ℤ ⧸ grIdealH pq := by
  by_cases h : (0 ≤ pq.1 ∧ pq.1 + pq.2 - 1 ≤ pq.1) ∧
      ¬ (0 ≤ pq.1 - 1 ∧ pq.1 + pq.2 - 1 ≤ pq.1 - 1)
  · exact quotTopBotEquiv (R := ℤ) (pieceH _ _) (pieceH _ _) (if_pos h.1) (if_neg h.2) ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (by rw [grIdealH, if_pos h])
  · have : Subsingleton (filtH.associatedGraded pq) :=
      subsingleton_quot_of (R := ℤ) (pieceH _ _) (pieceH _ _) (by
        by_cases h₁ : 0 ≤ pq.1 ∧ pq.1 + pq.2 - 1 ≤ pq.1
        · exact Or.inr (if_pos (by tauto))
        · exact Or.inl (if_neg h₁))
    have : Subsingleton (ℤ ⧸ grIdealH pq) :=
      Submodule.Quotient.subsingleton_iff.2 (by rw [grIdealH, if_neg h])
    exact LinearEquiv.ofSubsingleton _ _

theorem eIdeal_eq_grIdealH (pq : ℤ × ℤ) : eIdeal (tgt := (0, 1)) pq = grIdealH pq := by
  obtain ⟨p, q⟩ := pq
  simp only [eIdeal, grIdealH, idealH, Surv, Prod.mk.injEq]
  split_ifs <;> first | rfl | lia

/-- **The homology Serre spectral sequence of `S¹ → ℝP³ → S²` converges to `H_*(ℝP³; ℤ)`.** -/
def serreHConvergesTo : HomologicalSpectralSequence.ConvergesTo serreH homologyRP3 where
  eventually_d_eq_zero p q := ⟨3, fun r hr h3 =>
    specSeq_d_eq_zero _ _ _ _ hr fun h => by lia⟩
  filtration := filtH
  isConvergent := filtH_isConvergent
  iso p q := eInftyEquiv _ _ _ _ (p, q) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (eIdeal_eq_grIdealH (p, q)) ≪≫ₗ (grEquivH (p, q)).symm

/-- Non-degeneracy: `d² : E²_{2,0} → E²_{0,1}` is not zero. -/
theorem serreH_d_ne_zero : (serreH.page 2).d (2, 0) (0, 1) ≠ 0 := by
  intro h
  have h1 : ((serreH.page 2).d (2, 0) (0, 1)).hom (Submodule.Quotient.mk 1) = 0 := by
    rw [h]; rfl
  erw [page_d_src_tgt (c := fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) (src := (2, 0))
    (tgt := (0, 1)) (by change ((2, 0) + (-2, 2 - 1) : ℤ × ℤ) = (0, 1); decide) (by decide)
    (by unfold Surv; decide)] at h1
  change Submodule.Quotient.mk (2 • (1 : ℤ)) = (0 : ℤ ⧸ ideal (2, 0) (0, 1) 2 (0, 1)) at h1
  rw [Submodule.Quotient.mk_eq_zero] at h1
  simp [ideal, Surv] at h1

theorem nonempty_serreHConvergesTo :
    Nonempty (HomologicalSpectralSequence.ConvergesTo serreH homologyRP3) :=
  ⟨serreHConvergesTo⟩

/-- The cohomological model: `E₂^{p,q} = H^p(S²; H^q(S¹))`, with `d₂ : E₂^{0,1} → E₂^{2,0}`
multiplication by the Euler number `2` of the circle bundle `ℝP³ = L(2,1) → S²`. -/
abbrev serreC : CohomologicalSpectralSequence (ModuleCat.{0} ℤ) 2 :=
  specSeq (c := fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) (src := (0, 1)) (tgt := (2, 0))
    (by change ((0, 1) + (2, 1 - 2) : ℤ × ℤ) = (2, 0); decide) (by decide)
    (by unfold Surv; decide) (by unfold Surv; decide)

/-- `ℤ ⧸ idealC n = H^n(ℝP³)`: `ℤ` for `n = 0, 3`, `ℤ/2` for `n = 2`, `0` otherwise. -/
def idealC (n : ℤ) : Submodule ℤ ℤ := if n = 0 ∨ n = 3 then ⊥ else if n = 2 then two else ⊤

/-- The abutment `H^*(ℝP³; ℤ)`. -/
abbrev cohomologyRP3 (n : ℤ) : Type := ℤ ⧸ idealC n

/-- `F^p H^n = H^n` if `p ≤ n` and `p ≤ 2`, else `0`. -/
def pieceC (p n : ℤ) : Submodule ℤ (cohomologyRP3 n) := if p ≤ n ∧ p ≤ 2 then ⊤ else ⊥

/-- The Serre filtration of `H^*(ℝP³)`. -/
def filtC : GradedModule.DecreasingFiltration ℤ cohomologyRP3 where
  piece := pieceC
  anti p q h n := by
    unfold pieceC
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact bot_le | lia

theorem filtC_isConvergent : filtC.IsConvergent := fun n => by
  refine ⟨eq_top_iff.2 (le_iSup_of_le (min n 2) ?_), eq_bot_iff.2 (iInf_le_of_le 3 ?_)⟩
  · have := min_le_left n 2
    have := min_le_right n 2
    change ⊤ ≤ pieceC _ _
    rw [pieceC, if_pos ⟨by lia, by lia⟩]
  · change pieceC _ _ ≤ ⊥
    rw [pieceC, if_neg (by lia)]

/-- `ℤ ⧸ grIdealC (p, q) ≅ F^p H^{p+q} / F^{p+1} H^{p+q}`. -/
def grIdealC (pq : ℤ × ℤ) : Submodule ℤ ℤ :=
  if (pq.1 ≤ pq.1 + pq.2 ∧ pq.1 ≤ 2) ∧ ¬ (pq.1 + 1 ≤ pq.1 + pq.2 ∧ pq.1 + 1 ≤ 2) then
    idealC (pq.1 + pq.2) else ⊤

def grEquivC (p q : ℤ) : filtC.associatedGraded p (p + q) ≃ₗ[ℤ] ℤ ⧸ grIdealC (p, q) := by
  by_cases h : (p ≤ p + q ∧ p ≤ 2) ∧ ¬ (p + 1 ≤ p + q ∧ p + 1 ≤ 2)
  · exact quotTopBotEquiv (R := ℤ) (pieceC _ _) (pieceC _ _) (if_pos h.1) (if_neg h.2) ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (by rw [grIdealC, if_pos h])
  · have : Subsingleton (filtC.associatedGraded p (p + q)) :=
      subsingleton_quot_of (R := ℤ) (pieceC _ _) (pieceC _ _) (by
        by_cases h₁ : p ≤ p + q ∧ p ≤ 2
        · exact Or.inr (if_pos (by tauto))
        · exact Or.inl (if_neg h₁))
    have : Subsingleton (ℤ ⧸ grIdealC (p, q)) :=
      Submodule.Quotient.subsingleton_iff.2 (by rw [grIdealC, if_neg h])
    exact LinearEquiv.ofSubsingleton _ _

theorem eIdeal_eq_grIdealC (pq : ℤ × ℤ) : eIdeal (tgt := (2, 0)) pq = grIdealC pq := by
  obtain ⟨p, q⟩ := pq
  simp only [eIdeal, grIdealC, idealC, Surv, Prod.mk.injEq]
  split_ifs <;> first | rfl | lia

/-- **The cohomology Serre spectral sequence of `S¹ → ℝP³ → S²` converges to
`H^*(ℝP³; ℤ)`.** -/
def serreCConvergesTo : CohomologicalSpectralSequence.ConvergesTo serreC cohomologyRP3 where
  eventually_d_eq_zero p q := ⟨3, fun r hr h3 =>
    specSeq_d_eq_zero _ _ _ _ hr fun h => by lia⟩
  filtration := filtC
  isConvergent := filtC_isConvergent
  iso p q := eInftyEquiv _ _ _ _ (p, q) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (eIdeal_eq_grIdealC (p, q)) ≪≫ₗ (grEquivC p q).symm

/-- Non-degeneracy: `d₂ : E₂^{0,1} → E₂^{2,0}` is not zero. -/
theorem serreC_d_ne_zero : (serreC.page 2).d (0, 1) (2, 0) ≠ 0 := by
  intro h
  have h1 : ((serreC.page 2).d (0, 1) (2, 0)).hom (Submodule.Quotient.mk 1) = 0 := by
    rw [h]; rfl
  erw [page_d_src_tgt (c := fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) (src := (0, 1))
    (tgt := (2, 0)) (by change ((0, 1) + (2, 1 - 2) : ℤ × ℤ) = (2, 0); decide) (by decide)
    (by unfold Surv; decide)] at h1
  change Submodule.Quotient.mk (2 • (1 : ℤ)) = (0 : ℤ ⧸ ideal (0, 1) (2, 0) 2 (2, 0)) at h1
  rw [Submodule.Quotient.mk_eq_zero] at h1
  simp [ideal, Surv] at h1

theorem nonempty_serreCConvergesTo :
    Nonempty (CohomologicalSpectralSequence.ConvergesTo serreC cohomologyRP3) :=
  ⟨serreCConvergesTo⟩

end CategoryTheory.SpectralSequence.Sanity.RP3

namespace CategoryTheory.SpectralSequence.Sanity.RP3

/-- `E^∞` sees the quotient by `B^∞`: for the homology model `E²_{0,1} = ℤ`, `d² = 2` hits it,
and `E^∞_{0,1} ≅ ℤ/2`. -/
theorem serreH_eInfty_zero_one : Nonempty (serreH.eInfty (0, 1) ≃ₗ[ℤ] ℤ ⧸ two) :=
  ⟨eInftyEquivTgt _ _ _ _⟩

/-- Collapse non-instance: the homology model does not collapse at `E²`. -/
theorem serreH_not_collapsesAt_two : ¬ serreH.CollapsesAt 2 :=
  fun h => serreH_d_ne_zero (h 2 le_rfl le_rfl _ _)

/-- Collapse instance: the homology model collapses at `E³`. -/
theorem serreH_collapsesAt_three : serreH.CollapsesAt 3 :=
  fun _ hr h3 _ _ => specSeq_d_eq_zero _ _ _ _ hr fun h => by lia

/-- First-quadrant instance (homological): the homology model. -/
theorem serreH_isFirstQuadrant : serreH.IsFirstQuadrant := fun r _ pq hpq =>
  isZero_obj (src := (2, 0)) (tgt := (0, 1)) (by
    have hs : ¬ Surv pq := by rintro (rfl | rfl) <;> simp at hpq
    have ht : pq ≠ (0, 1) := by rintro rfl; simp at hpq
    have hsrc : ¬ (pq = (2, 0) ∧ r = 2) := by rintro ⟨rfl, -⟩; simp at hpq
    unfold ideal
    rw [if_neg hs, if_neg ht, if_neg hsrc])

/-- First-quadrant instance (cohomological): the cohomology model. -/
theorem serreC_isFirstQuadrant : serreC.IsFirstQuadrant := fun r _ pq hpq =>
  isZero_obj (src := (0, 1)) (tgt := (2, 0)) (by
    have hs : ¬ Surv pq := by rintro (rfl | rfl) <;> simp at hpq
    have ht : pq ≠ (2, 0) := by rintro rfl; simp at hpq
    have hsrc : ¬ (pq = (0, 1) ∧ r = 2) := by rintro ⟨rfl, -⟩; simp at hpq
    unfold ideal
    rw [if_neg hs, if_neg ht, if_neg hsrc])

/-- The cohomology Serre spectral sequence of `S¹ → ℝP³ → S²` (`d₂ = 2 ≠ 0`) converging to
`H^*(ℝP³; ℤ) = ℤ, 0, ℤ/2, ℤ`: `serreCConvergesTo`. Catalogue: ht-def-spectral-sequence-convergence-cohomology. -/
def serreCConv : CohomologicalSpectralSequence.ConvergesTo serreC cohomologyRP3 :=
  serreCConvergesTo

end CategoryTheory.SpectralSequence.Sanity.RP3

namespace CategoryTheory.SpectralSequence.Sanity.RP3

/-- In `ℤ ⧸ ⊥` only `0` is killed by `2`. -/
theorem quot_bot_eq_zero_of_two_smul {I : Submodule ℤ ℤ} (hI : I = ⊥) (z : ℤ ⧸ I)
    (hz : (2 : ℤ) • z = 0) : z = 0 := by
  subst hI
  induction z using Submodule.Quotient.induction_on with
  | H n =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_bot] at hz
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_bot]
    simp only [smul_eq_mul] at hz
    omega

/-- In `ℤ ⧸ ⊥` the class of `1` is not zero. -/
theorem quot_bot_mk_one_ne_zero {I : Submodule ℤ ℤ} (hI : I = ⊥) :
    (Submodule.Quotient.mk 1 : ℤ ⧸ I) ≠ 0 := by
  subst hI
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_bot]
  exact one_ne_zero

/-- The entries at the surviving positions are `ℤ` on every page. -/
theorem ideal_of_surv {src tgt : ℤ × ℤ} (r : ℤ) {pq : ℤ × ℤ} (h : Surv pq) :
    ideal src tgt r pq = ⊥ := by
  unfold ideal; rw [if_pos h]

/-- A homological model with `E²_{-1,0} = ℤ` off the first quadrant:
`d² = 2 : E²_{1,-1} → E²_{-1,0}`, `E²_{p,q} = 0` whenever `p < 0` and `q < 0`. -/
abbrev offAxis : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2 :=
  specSeq (c := fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) (src := (1, -1)) (tgt := (-1, 0))
    (by change ((1, -1) + (-2, 2 - 1) : ℤ × ℤ) = (-1, 0); decide) (by decide)
    (by unfold Surv; decide) (by unfold Surv; decide)

/-- Some homologically graded spectral sequence has a nonzero `d² : E²_{2,0} → E²_{0,1}`, of
bidegree `(-2, 1)`. Catches a `HomologicalSpectralSequence` with the cohomological bidegree
`(r, 1 - r)`, under which that differential vanishes by shape. Witness: `serreH`.
Catalogue: ht-def-homology-spectral-sequence. -/
theorem exists_homological_d_two_ne_zero :
    ∃ E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2, (E.page 2 le_rfl).d (2, 0) (0, 1) ≠ 0 :=
  ⟨serreH, serreH_d_ne_zero⟩

/-- Some homological spectral sequence collapses at `E³` with a nonzero `d²`. Catches a collapse
condition read on the pages `≤ r` instead of `≥ r`. Witness: `serreH`.
Catalogue: ht-def-spectral-sequence-collapses. -/
theorem exists_collapsesAt_three_d_two_ne_zero :
    ∃ E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2,
      E.CollapsesAt 3 ∧ (E.page 2 le_rfl).d (2, 0) (0, 1) ≠ 0 :=
  ⟨serreH, serreH_collapsesAt_three, serreH_d_ne_zero⟩

/-- Some homological spectral sequence vanishes wherever `p < 0` and `q < 0` but is not
first-quadrant (`E²_{-1,0} = ℤ`). Catches a first-quadrant condition with `∧` for `∨`.
Witness: `offAxis`. Catalogue: ht-def-first-quadrant-spectral-sequence. -/
theorem exists_not_isFirstQuadrant_third_quadrant_zero :
    ∃ E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2, ¬ E.IsFirstQuadrant ∧
      ∀ (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ), pq.1 < 0 ∧ pq.2 < 0 → IsZero ((E.page r hr).X pq) := by
  refine ⟨offAxis, fun h => ?_, fun r hr pq hpq => isZero_obj (src := (1, -1)) (tgt := (-1, 0)) ?_⟩
  · have hs : Subsingleton (ℤ ⧸ ideal (1, -1) (-1, 0) 2 (-1, 0)) :=
      ModuleCat.isZero_iff_subsingleton.1 (h 2 le_rfl (-1, 0) (Or.inl (by norm_num)))
    rw [ideal_tgt (by unfold Surv; decide), if_pos rfl] at hs
    exact quot_bot_mk_one_ne_zero rfl (Subsingleton.elim _ _)
  · have hs : ¬ Surv pq := by rintro (rfl | rfl) <;> simp at hpq
    have ht : pq ≠ (-1, 0) := by rintro rfl; simp at hpq
    have hsrc : ¬ (pq = (1, -1) ∧ r = 2) := by rintro ⟨rfl, -⟩; simp at hpq
    unfold ideal
    rw [if_neg hs, if_neg ht, if_neg hsrc]

/-- Some homological spectral sequence has `Z^∞_{2,0} ≠ E²_{2,0}` (there `d²` is injective).
Catches `Z^∞` as the union of the `Z^k` (which contains `Z^0 = E^{r₀}`). Witness: `serreH`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem exists_infCycles_ne_top :
    ∃ E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2, E.infCycles (2, 0) ≠ ⊤ := by
  refine ⟨serreH, fun h => ?_⟩
  let y : (serreH.page 2 le_rfl).X (2, 0) := (Submodule.Quotient.mk 1 : ℤ ⧸ _)
  have hx : y ∈ serreH.infCycles (2, 0) := by rw [h]; exact Submodule.mem_top
  rw [infCycles_src _ _ _ _, Submodule.mem_bot] at hx
  exact quot_bot_mk_one_ne_zero (ideal_src (by unfold Surv; decide)) hx

/-- Some homological spectral sequence has `Z^0_{2,0} = E²_{2,0}` and a nonzero `d²` out of
`(2, 0)`. Catches `Z^k` indexed off by one (`Z^0 = ker d^{r₀}`). Witness: `serreH`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem exists_cyclesSubmodule_zero_eq_top_d_ne_zero :
    ∃ E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2,
      E.cyclesSubmodule (2, 0) 0 = ⊤ ∧ (E.page 2 le_rfl).d (2, 0) (0, 1) ≠ 0 :=
  ⟨serreH, cyclesSubmodule_zero _ _, serreH_d_ne_zero⟩

/-- Some homological spectral sequence has an `E^∞` term with a nonzero element killed by `2`
while its `E^{r₀}` term has no `2`-torsion (`E^∞_{0,1} = ℤ/2`, `E²_{0,1} = ℤ`). Catches `E^∞`
without the quotient by `B^∞` (a submodule of `E^{r₀}`). Witness: `serreH`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem exists_eInfty_two_torsion :
    ∃ E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2, ∃ x : E.eInfty (0, 1), x ≠ 0 ∧
      (2 : ℤ) • x = 0 ∧ ∀ y : (E.page 2 le_rfl).X (0, 1), (2 : ℤ) • y = 0 → y = 0 := by
  have h1 : (Submodule.Quotient.mk 1 : ℤ ⧸ two) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    rintro ⟨a, ha⟩
    change (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) a = 1 at ha
    rw [LinearMap.smul_apply, LinearMap.id_apply, two_smul] at ha
    omega
  have h2 : (2 : ℤ) • (Submodule.Quotient.mk 1 : ℤ ⧸ two) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨1, by simp⟩
  refine ⟨serreH, (eInftyEquivTgt _ _ _ _).symm (Submodule.Quotient.mk 1), ?_, ?_,
    quot_bot_eq_zero_of_two_smul (by rw [ideal_tgt (by unfold Surv; decide), if_pos rfl])⟩
  · exact (LinearEquiv.map_ne_zero_iff _).2 h1
  · rw [← map_smul, h2, map_zero]

/-- Some homological spectral sequence and `x ∈ Z^0` surviving to `y ≠ 0` on a `2`-torsion-free
page have `Z^0/B^0 ≅ E^{r₀}` sending `[x]` to `y`. Catches a `cyclesQuotEquiv` composed with a
sign. Witness: `serreH` at `(0, 0)`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem exists_cyclesQuotEquiv_mk_ne_zero :
    ∃ (R : Type) (_ : CommRing R) (E : HomologicalSpectralSequence (ModuleCat.{0} R) 2)
      (x : (E.pageRel (0, 0) 0 2 2 le_rfl (by simp)).map (LinearMap.fst R _ _))
      (y : (E.page 2 le_rfl).X (0, 0)),
      (x.1, y) ∈ E.pageRel (0, 0) 0 2 2 le_rfl (by simp) ∧
      E.cyclesQuotEquiv (0, 0) 0 2 (by simp) (Submodule.Quotient.mk x) = y ∧ y ≠ 0 ∧
      ∀ z : (E.page 2 le_rfl).X (0, 0), (2 : R) • z = 0 → z = 0 := by
  have hI : ideal (2, 0) (0, 1) 2 (0, 0) = ⊥ := ideal_of_surv 2 (Or.inl rfl)
  let y : (serreH.page 2 le_rfl).X (0, 0) := (Submodule.Quotient.mk 1 : ℤ ⧸ _)
  have hyy : (y, y) ∈ serreH.pageRel (0, 0) 0 2 2 le_rfl (by simp) :=
    (mem_pageRel_zero_self_iff _ _ _ _ _ y y).2 rfl
  exact ⟨ℤ, inferInstance, serreH, ⟨y, (y, y), hyy, rfl⟩, y, hyy,
    cyclesQuotEquiv_mk _ _ _ _ _ _ y hyy,
    quot_bot_mk_one_ne_zero hI, quot_bot_eq_zero_of_two_smul hI⟩

/-- For the zero-differential position `(0, 0)` of a homological spectral sequence, `E^∞ → E²`
sends `[x]` to the element `y ≠ 0` that `x` survives to. Catches an `eInftyToPage` composed with
a sign. Witness: `serreH`. Catalogue: ht-con-edge-homomorphisms-and-transgression. -/
theorem exists_eInftyToPage_mk_ne_zero :
    ∃ (R : Type) (_ : CommRing R) (E : HomologicalSpectralSequence (ModuleCat.{0} R) 2)
      (h : ∀ (r' : ℤ) (hr' : 2 ≤ r'), 2 ≤ r' →
        (E.page r' hr').d ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).prev (0, 0)) (0, 0) = 0)
      (x : E.infCycles (0, 0)) (y : (E.page 2 le_rfl).X (0, 0)),
      (x.1, y) ∈ E.pageRel (0, 0) 0 2 2 le_rfl (by simp) ∧
      (E.eInftyToPage (0, 0) 0 2 (by simp) h).hom (Submodule.Quotient.mk x) = y ∧ y ≠ 0 ∧
      ∀ z : (E.page 2 le_rfl).X (0, 0), (2 : R) • z = 0 → z = 0 := by
  have hI : ideal (2, 0) (0, 1) 2 (0, 0) = ⊥ := ideal_of_surv 2 (Or.inl rfl)
  have h : ∀ (r' : ℤ) (hr' : 2 ≤ r'), 2 ≤ r' → (serreH.page r' hr').d
      ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).prev (0, 0)) (0, 0) = 0 :=
    fun r' hr' _ => specSeq_d_eq_zero _ _ _ _ hr' fun h => absurd h.2.2 (by decide)
  let y : (serreH.page 2 le_rfl).X (0, 0) := (Submodule.Quotient.mk 1 : ℤ ⧸ _)
  have hyy : (y, y) ∈ serreH.pageRel (0, 0) 0 2 2 le_rfl (by simp) :=
    (mem_pageRel_zero_self_iff _ _ _ _ _ y y).2 rfl
  have hx : y ∈ serreH.infCycles (0, 0) := by
    rw [infCycles_eq_top _ _ _ _ _ (by decide)]; exact Submodule.mem_top
  exact ⟨ℤ, inferInstance, serreH, h, ⟨y, hx⟩, y, hyy, eInftyToPage_mk _ _ _ _ _ h ⟨y, hx⟩ y hyy,
    quot_bot_mk_one_ne_zero hI, quot_bot_eq_zero_of_two_smul hI⟩

/-- For the zero-differential position `(0, 0)` of a homological spectral sequence, `E² → E^∞`
sends `y ≠ 0` to the class of the `x` surviving to it, which `E^∞ → E²` sends back to `y`.
Catches a `pageToEInfty` composed with a sign. Witness: `serreH`.
Catalogue: ht-con-edge-homomorphisms-and-transgression. -/
theorem exists_pageToEInfty_apply_ne_zero :
    ∃ (R : Type) (_ : CommRing R) (E : HomologicalSpectralSequence (ModuleCat.{0} R) 2)
      (h : ∀ (r' : ℤ) (hr' : 2 ≤ r'), 2 ≤ r' →
        (E.page r' hr').d (0, 0) ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).next (0, 0)) = 0)
      (h' : ∀ (r' : ℤ) (hr' : 2 ≤ r'), 2 ≤ r' →
        (E.page r' hr').d ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).prev (0, 0)) (0, 0) = 0)
      (x : (E.page 2 le_rfl).X (0, 0)) (y : (E.page 2 le_rfl).X (0, 0))
      (hxy : (x, y) ∈ E.pageRel (0, 0) 0 2 2 le_rfl (by simp)) (hx : x ∈ E.infCycles (0, 0)),
      E.cyclesQuotEquiv (0, 0) 0 2 (by simp) (Submodule.Quotient.mk ⟨x, (x, y), hxy, rfl⟩) = y ∧
      (E.pageToEInfty (0, 0) 0 2 (by simp) h).hom y = Submodule.Quotient.mk ⟨x, hx⟩ ∧
      (E.eInftyToPage (0, 0) 0 2 (by simp) h').hom (Submodule.Quotient.mk ⟨x, hx⟩) = y ∧
      y ≠ 0 ∧ ∀ z : (E.page 2 le_rfl).X (0, 0), (2 : R) • z = 0 → z = 0 := by
  have hI : ideal (2, 0) (0, 1) 2 (0, 0) = ⊥ := ideal_of_surv 2 (Or.inl rfl)
  have h : ∀ (r' : ℤ) (hr' : 2 ≤ r'), 2 ≤ r' → (serreH.page r' hr').d (0, 0)
      ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).next (0, 0)) = 0 :=
    fun r' hr' _ => specSeq_d_eq_zero _ _ _ _ hr' fun h => absurd h.2.1 (by decide)
  have h' : ∀ (r' : ℤ) (hr' : 2 ≤ r'), 2 ≤ r' → (serreH.page r' hr').d
      ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).prev (0, 0)) (0, 0) = 0 :=
    fun r' hr' _ => specSeq_d_eq_zero _ _ _ _ hr' fun h => absurd h.2.2 (by decide)
  let y : (serreH.page 2 le_rfl).X (0, 0) := (Submodule.Quotient.mk 1 : ℤ ⧸ _)
  have hyy : (y, y) ∈ serreH.pageRel (0, 0) 0 2 2 le_rfl (by simp) :=
    (mem_pageRel_zero_self_iff _ _ _ _ _ y y).2 rfl
  have hx : y ∈ serreH.infCycles (0, 0) := by
    rw [infCycles_eq_top _ _ _ _ _ (by decide)]; exact Submodule.mem_top
  exact ⟨ℤ, inferInstance, serreH, h, h', y, y, hyy, hx, cyclesQuotEquiv_mk _ _ _ _ _ _ y hyy,
    pageToEInfty_apply _ _ _ _ _ h y y hyy hx, eInftyToPage_mk _ _ _ _ _ h' ⟨y, hx⟩ y hyy,
    quot_bot_mk_one_ne_zero hI, quot_bot_eq_zero_of_two_smul hI⟩

/-- At the zero-differential position `(0, 0)`, the edge monomorphism `E³ ↪ E²` is
`E³ ≅ H(E²) ≅ Z(E²) ⊆ E²` and sends a nonzero class to a nonzero element. Catches an edge
monomorphism composed with a sign. Witness: `serreH`.
Catalogue: ht-con-edge-homomorphisms-and-transgression. -/
theorem exists_edgeMono_apply_ne_zero :
    ∃ (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2)
      (h : (E.page 2 le_rfl).d ((ComplexShape.up' ((-2, 2 - 1) : ℤ × ℤ)).prev (0, 0)) (0, 0) = 0)
      (y : (E.page (2 + 1)).X (0, 0)),
      (E.edgeMono le_rfl (0, 0) h).hom y =
        ((E.iso 2 (2 + 1) (0, 0)).inv ≫ ((E.page 2 le_rfl).isoHomologyπ _ (0, 0) rfl h).inv ≫
          (E.page 2 le_rfl).iCycles (0, 0)).hom y ∧
      (E.edgeMono le_rfl (0, 0) h).hom y ≠ 0 ∧
      ∀ z : (E.page 2 le_rfl).X (0, 0), (2 : ℤ) • z = 0 → z = 0 := by
  have hI : ideal (2, 0) (0, 1) 2 (0, 0) = ⊥ := ideal_of_surv 2 (Or.inl rfl)
  have h : (serreH.page 2 le_rfl).d ((ComplexShape.up' ((-2, 2 - 1) : ℤ × ℤ)).prev (0, 0))
      (0, 0) = 0 := specSeq_d_eq_zero _ _ _ _ le_rfl fun h => absurd h.2.2 (by decide)
  let y : (serreH.page (2 + 1)).X (0, 0) := (Submodule.Quotient.mk 1 : ℤ ⧸ _)
  have hm : Mono (serreH.edgeMono le_rfl (0, 0) h) := by
    unfold SpectralSequence.edgeMono; infer_instance
  refine ⟨serreH, h, y, rfl, fun h0 => ?_, quot_bot_eq_zero_of_two_smul hI⟩
  have := (ModuleCat.mono_iff_injective _).1 hm (h0.trans (map_zero _).symm)
  exact quot_bot_mk_one_ne_zero (ideal_of_surv (2 + 1) (Or.inl rfl)) this

/-- At the zero-differential position `(0, 0)`, the edge epimorphism `E² ↠ E³` is
`E² ≅ coker ≅ H(E²) ≅ E³` and sends a nonzero element to a nonzero class. Catches an edge
epimorphism composed with a sign. Witness: `serreH`.
Catalogue: ht-con-edge-homomorphisms-and-transgression. -/
theorem exists_edgeEpi_apply_ne_zero :
    ∃ (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2)
      (h : (E.page 2 le_rfl).d (0, 0) ((ComplexShape.up' ((-2, 2 - 1) : ℤ × ℤ)).next (0, 0)) = 0)
      (y : (E.page 2 le_rfl).X (0, 0)),
      (E.edgeEpi le_rfl (0, 0) h).hom y =
        ((E.page 2 le_rfl).pOpcycles (0, 0) ≫
          ((E.page 2 le_rfl).isoHomologyι (0, 0) _ rfl h).inv ≫
            (E.iso 2 (2 + 1) (0, 0)).hom).hom y ∧
      (E.edgeEpi le_rfl (0, 0) h).hom y ≠ 0 ∧
      ∀ z : (E.page (2 + 1)).X (0, 0), (2 : ℤ) • z = 0 → z = 0 := by
  have hI : ideal (2, 0) (0, 1) 2 (0, 0) = ⊥ := ideal_of_surv 2 (Or.inl rfl)
  have h : (serreH.page 2 le_rfl).d (0, 0) ((ComplexShape.up' ((-2, 2 - 1) : ℤ × ℤ)).next (0, 0))
      = 0 := specSeq_d_eq_zero _ _ _ _ le_rfl fun h => absurd h.2.1 (by decide)
  have hin : (serreH.page 2 le_rfl).d ((ComplexShape.up' ((-2, 2 - 1) : ℤ × ℤ)).prev (0, 0))
      (0, 0) = 0 := specSeq_d_eq_zero _ _ _ _ le_rfl fun h => absurd h.2.2 (by decide)
  let y : (serreH.page 2 le_rfl).X (0, 0) := (Submodule.Quotient.mk 1 : ℤ ⧸ _)
  have hiso : IsIso (serreH.edgeEpi le_rfl (0, 0) h) := by
    have := (serreH.page 2 le_rfl).isIso_pOpcycles _ (0, 0) rfl hin
    unfold SpectralSequence.edgeEpi; infer_instance
  refine ⟨serreH, h, y, rfl, fun h0 => ?_,
    quot_bot_eq_zero_of_two_smul (ideal_of_surv (2 + 1) (Or.inl rfl))⟩
  have := (ModuleCat.mono_iff_injective _).1 inferInstance (h0.trans (map_zero _).symm)
  exact quot_bot_mk_one_ne_zero hI this

/-- On the first page, `x ↦ d² x` under the relation induced by `d²`, for `d² x ≠ 0` in a
`2`-torsion-free term. Catches a `differentialRel` reading `d y = -w`. Witness: `serreH`,
`d² : E²_{2,0} → E²_{0,1}` multiplication by `2`.
Catalogue: ht-con-edge-homomorphisms-and-transgression. -/
theorem exists_differentialRel_d_ne_zero :
    ∃ (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2) (x : (E.page 2 le_rfl).X (2, 0))
      (z : (E.page 2 le_rfl).X (0, 1)),
      (x, z) ∈ E.differentialRel (2, 0) (0, 1) 2 0 (by simp) ∧
      ((E.page 2 le_rfl).d (2, 0) (0, 1)).hom x = z ∧ z ≠ 0 ∧
      ∀ w : (E.page 2 le_rfl).X (0, 1), (2 : ℤ) • w = 0 → w = 0 := by
  have hI : ideal (2, 0) (0, 1) 2 (0, 1) = ⊥ := by
    rw [ideal_tgt (by unfold Surv; decide), if_pos rfl]
  let x : (serreH.page 2 le_rfl).X (2, 0) := (Submodule.Quotient.mk 1 : ℤ ⧸ _)
  refine ⟨serreH, x, _, ?_, rfl, fun h0 => ?_, quot_bot_eq_zero_of_two_smul hI⟩
  · rw [mem_differentialRel]
    exact ⟨x, _, (mem_pageRel_zero_self_iff _ _ _ _ _ _ _).2 rfl,
      (mem_pageRel_zero_self_iff _ _ _ _ _ _ _).2 rfl, rfl⟩
  · have := mapQ_two_injective (c := fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ))
      (src := (2, 0)) (tgt := (0, 1)) (by change ((2, 0) + (-2, 2 - 1) : ℤ × ℤ) = (0, 1); decide)
      (by decide) _ (by unfold Surv; decide) (h0.trans (map_zero _).symm)
    exact quot_bot_mk_one_ne_zero (ideal_src (by unfold Surv; decide)) this

/-- The cohomological transgression `E₂^{0,1} ⇢ E₂^{2,0}` relates a nonzero `z` to `d₂ z`.
Catches a cohomological transgression read in the homological direction, from `(n, 0)` to
`(0, n - 1)`, where `d_n` vanishes by shape. Witness: `serreC`.
Catalogue: ht-con-edge-homomorphisms-and-transgression-2. -/
theorem exists_cohomological_transgression_mem_ne_zero :
    ∃ (E : CohomologicalSpectralSequence (ModuleCat.{0} ℤ) 2)
      (z : (E.page 2 le_rfl).X (0, 2 - 1)) (x : (E.page 2 le_rfl).X (2, 0)),
      (z, x) ∈ E.transgression 2 0 (by simp) ∧ z ≠ 0 := by
  let z : (serreC.page 2 le_rfl).X (0, 2 - 1) := (Submodule.Quotient.mk 1 : ℤ ⧸ _)
  exact ⟨serreC, z, _, (mem_cohomological_transgression_zero_iff serreC z _).2 rfl,
    quot_bot_mk_one_ne_zero (ideal_src (by unfold Surv; decide))⟩

/-- A homological spectral sequence over `ℤ` with every `E^∞` term zero converges to no
`A` with `A_n = ℤ`. Catches a homological convergence dropping the Hausdorff condition, under
which the constant filtration `F_p = A` converges.
Catalogue: ht-def-spectral-sequence-converges-to-a-graded-module. -/
theorem homological_isEmpty_convergesTo_int :
    ∀ (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 0),
      (∀ pq, Subsingleton (E.eInfty pq)) → IsEmpty (E.ConvergesTo (fun _ : ℤ => ℤ)) :=
  fun _ hE => ⟨fun h => one_ne_zero
    ((homological_subsingleton_of_convergesTo h hE 0).elim (1 : ℤ) 0)⟩

/-- A cohomological spectral sequence over `ℤ` with every `E_∞` term zero converges to no
`A` with `A^n = ℤ`. Catches a cohomological convergence dropping exhaustiveness, under which
the constant filtration `F^p = 0` converges.
Catalogue: ht-def-spectral-sequence-convergence-cohomology. -/
theorem cohomological_isEmpty_convergesTo_int :
    ∀ (E : CohomologicalSpectralSequence (ModuleCat.{0} ℤ) 0),
      (∀ pq, Subsingleton (E.eInfty pq)) → IsEmpty (E.ConvergesTo (fun _ : ℤ => ℤ)) :=
  fun _ hE => ⟨fun h => one_ne_zero
    ((cohomological_subsingleton_of_convergesTo h hE 0).elim (1 : ℤ) 0)⟩

end CategoryTheory.SpectralSequence.Sanity.RP3

namespace CategoryTheory.SpectralSequence.Sanity.Conv

/-- `F_p` of `⨁_{p'+q=n} M_{p',q}`: the elements supported on `p' ≤ p`. -/
def lowerPiece {R : Type*} [CommRing R] (M : ℤ × ℤ → Type*) [∀ pq, AddCommGroup (M pq)]
    [∀ pq, Module R (M pq)] (p n : ℤ) :
    Submodule R (Π₀ i : {pq : ℤ × ℤ // pq.1 + pq.2 = n}, M i.1) where
  carrier := {f | ∀ i, p < i.1.1 → f i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c f hf i hi := by simp [hf i hi]

/-- `F^p` of `⨁_{p'+q=n} M_{p',q}`: the elements supported on `p' ≥ p`. -/
def upperPiece {R : Type*} [CommRing R] (M : ℤ × ℤ → Type*) [∀ pq, AddCommGroup (M pq)]
    [∀ pq, Module R (M pq)] (p n : ℤ) :
    Submodule R (Π₀ i : {pq : ℤ × ℤ // pq.1 + pq.2 = n}, M i.1) where
  carrier := {f | ∀ i, i.1.1 < p → f i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c f hf i hi := by simp [hf i hi]

/-- The filtration `F_p` is exhaustive and Hausdorff. -/
theorem lowerPiece_convergent {R : Type*} [CommRing R] (M : ℤ × ℤ → Type*)
    [∀ pq, AddCommGroup (M pq)] [∀ pq, Module R (M pq)] (n : ℤ) :
    (⨆ p, lowerPiece (R := R) M p n) = ⊤ ∧ (⨅ p, lowerPiece (R := R) M p n) = ⊥ := by
  classical
  refine ⟨eq_top_iff.2 fun f _ => Submodule.mem_iSup_of_mem (∑ i ∈ f.support, |i.1.1|)
    fun i hi => ?_, eq_bot_iff.2 fun f hf => ?_⟩
  · by_contra hne
    have h₁ := Finset.single_le_sum (f := fun i => |i.1.1|) (fun _ _ => abs_nonneg _)
      (DFinsupp.mem_support_iff.2 hne)
    have h₂ := le_abs_self i.1.1
    omega
  · rw [Submodule.mem_iInf] at hf
    exact (Submodule.mem_bot R).2 (DFinsupp.ext fun i => hf (i.1.1 - 1) i (by omega))

/-- The filtration `F^p` is exhaustive and Hausdorff. -/
theorem upperPiece_convergent {R : Type*} [CommRing R] (M : ℤ × ℤ → Type*)
    [∀ pq, AddCommGroup (M pq)] [∀ pq, Module R (M pq)] (n : ℤ) :
    (⨆ p, upperPiece (R := R) M p n) = ⊤ ∧ (⨅ p, upperPiece (R := R) M p n) = ⊥ := by
  classical
  refine ⟨eq_top_iff.2 fun f _ => Submodule.mem_iSup_of_mem (-∑ i ∈ f.support, |i.1.1|)
    fun i hi => ?_, eq_bot_iff.2 fun f hf => ?_⟩
  · by_contra hne
    have h₁ := Finset.single_le_sum (f := fun i => |i.1.1|) (fun _ _ => abs_nonneg _)
      (DFinsupp.mem_support_iff.2 hne)
    have h₂ := neg_abs_le i.1.1
    omega
  · rw [Submodule.mem_iInf] at hf
    exact (Submodule.mem_bot R).2 (DFinsupp.ext fun i => hf (i.1.1 + 1) i (by omega))

/-- An element of `⨁_{p'+q'=p+q}` indexed by `p' = p` sits at `(p, q)`. -/
theorem eq_of_fst_eq {p q : ℤ} (i : {pq : ℤ × ℤ // pq.1 + pq.2 = p + q}) (h : i.1.1 = p) :
    i = ⟨(p, q), rfl⟩ := by
  obtain ⟨⟨a, b⟩, hab⟩ := i
  simp only at h hab
  subst h
  have : b = q := by omega
  subst this
  rfl

/-- `F_p / F_{p-1} ≅ M_{p,q}` in degree `p + q`. -/
def lowerGradedEquiv {R : Type*} [CommRing R] (M : ℤ × ℤ → Type*) [∀ pq, AddCommGroup (M pq)]
    [∀ pq, Module R (M pq)] (p q : ℤ) :
    M (p, q) ≃ₗ[R] (lowerPiece (R := R) M p (p + q) ⧸
      (lowerPiece (R := R) M (p - 1) (p + q)).comap (lowerPiece (R := R) M p (p + q)).subtype) :=
  let φ : lowerPiece (R := R) M p (p + q) →ₗ[R] M (p, q) :=
    DFinsupp.lapply (⟨(p, q), rfl⟩ : {pq : ℤ × ℤ // pq.1 + pq.2 = p + q}) ∘ₗ Submodule.subtype _
  have hs : Function.Surjective φ := fun y => by
    classical
    refine ⟨⟨DFinsupp.single ⟨(p, q), rfl⟩ y, fun i hi => ?_⟩, by simp [φ]⟩
    rw [DFinsupp.single_eq_of_ne]
    rintro rfl
    exact lt_irrefl _ hi
  have hk : (lowerPiece (R := R) M (p - 1) (p + q)).comap
      (lowerPiece (R := R) M p (p + q)).subtype = LinearMap.ker φ := by
    ext ⟨f, hf⟩
    simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_ker]
    refine ⟨fun h => h _ (by simp), fun h i hi => ?_⟩
    rcases lt_or_eq_of_le (show p ≤ i.1.1 by omega) with hlt | heq
    · exact hf i hlt
    · rw [eq_of_fst_eq i heq.symm]; exact h
  ((Submodule.quotEquivOfEq _ _ hk).trans (φ.quotKerEquivOfSurjective hs)).symm

/-- `F^p / F^{p+1} ≅ M_{p,q}` in degree `p + q`. -/
def upperGradedEquiv {R : Type*} [CommRing R] (M : ℤ × ℤ → Type*) [∀ pq, AddCommGroup (M pq)]
    [∀ pq, Module R (M pq)] (p q : ℤ) :
    M (p, q) ≃ₗ[R] (upperPiece (R := R) M p (p + q) ⧸
      (upperPiece (R := R) M (p + 1) (p + q)).comap (upperPiece (R := R) M p (p + q)).subtype) :=
  let φ : upperPiece (R := R) M p (p + q) →ₗ[R] M (p, q) :=
    DFinsupp.lapply (⟨(p, q), rfl⟩ : {pq : ℤ × ℤ // pq.1 + pq.2 = p + q}) ∘ₗ Submodule.subtype _
  have hs : Function.Surjective φ := fun y => by
    classical
    refine ⟨⟨DFinsupp.single ⟨(p, q), rfl⟩ y, fun i hi => ?_⟩, by simp [φ]⟩
    rw [DFinsupp.single_eq_of_ne]
    rintro rfl
    exact lt_irrefl _ hi
  have hk : (upperPiece (R := R) M (p + 1) (p + q)).comap
      (upperPiece (R := R) M p (p + q)).subtype = LinearMap.ker φ := by
    ext ⟨f, hf⟩
    simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_ker]
    refine ⟨fun h => h _ (by simp), fun h i hi => ?_⟩
    rcases lt_or_eq_of_le (show i.1.1 ≤ p by omega) with hlt | heq
    · exact hf i hlt
    · rw [eq_of_fst_eq i heq]; exact h
  ((Submodule.quotEquivOfEq _ _ hk).trans (φ.quotKerEquivOfSurjective hs)).symm

/-- The projection `x ↦ x_r e_r` of `ℤ^{(ℤ)}`. -/
def proj (r : ℤ) : (ℤ →₀ ℤ) →ₗ[ℤ] (ℤ →₀ ℤ) := Finsupp.lsingle r ∘ₗ Finsupp.lapply r

/-- `E^r_{pq} = ℤ^{(ℤ)} ⧸ cokIdeal r pq`: `ℤ^{(ℤ)} ⧸ ⟨e_s : s < r⟩` at `(0, 0)`,
`ℤ^{(ℤ)} ⧸ ⟨e_t : t ≠ s⟩ ≅ ℤ` at `(s, 1 - s)` for `s ≥ r`, `0` elsewhere. -/
def cokIdeal (r : ℤ) (pq : ℤ × ℤ) : Submodule ℤ (ℤ →₀ ℤ) :=
  if pq = (0, 0) then Finsupp.supported ℤ ℤ (Set.Iio r)
  else if pq.2 = 1 - pq.1 ∧ r ≤ pq.1 then Finsupp.supported ℤ ℤ {pq.1}ᶜ else ⊤

theorem src_ne (r : ℤ) : ((r, 1 - r) : ℤ × ℤ) ≠ (0, 0) := by
  intro h
  simp only [Prod.mk.injEq] at h
  omega

theorem cokIdeal_tgt (r : ℤ) : cokIdeal r (0, 0) = Finsupp.supported ℤ ℤ (Set.Iio r) := by
  unfold cokIdeal; rw [if_pos rfl]

theorem cokIdeal_src (r : ℤ) : cokIdeal r (r, 1 - r) = Finsupp.supported ℤ ℤ {r}ᶜ := by
  unfold cokIdeal; rw [if_neg (src_ne r), if_pos ⟨rfl, le_rfl⟩]

theorem cokIdeal_src_le (r : ℤ) :
    cokIdeal r (r, 1 - r) ≤ (cokIdeal r (0, 0)).comap (proj r) := by
  rw [cokIdeal_src, cokIdeal_tgt]
  intro x hx
  have : x r = 0 := (Finsupp.mem_supported' _ _).1 hx r (by simp)
  simp [proj, this]

/-- The entry `E^r_{pq}`. -/
abbrev objH (r : ℤ) (pq : ℤ × ℤ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ ((ℤ →₀ ℤ) ⧸ cokIdeal r pq)

/-- The differentials: `d^r = proj r : E^r_{r,1-r} → E^r_{0,0}`, all others zero. -/
def dMapH (r : ℤ) (i j : ℤ × ℤ) : objH r i ⟶ objH r j :=
  if h : i = (r, 1 - r) ∧ j = (0, 0) then
    ModuleCat.ofHom (Submodule.mapQ _ _ (proj r) (by
      obtain ⟨rfl, rfl⟩ := h
      exact cokIdeal_src_le r))
  else 0

theorem dMapH_eq_zero {r : ℤ} {i j : ℤ × ℤ} (h : ¬ (i = (r, 1 - r) ∧ j = (0, 0))) :
    dMapH r i j = 0 := by
  unfold dMapH; exact dif_neg h

theorem relH (r : ℤ) : (ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)).Rel (r, 1 - r) (0, 0) := by
  change ((r, 1 - r) + (-r, r - 1) : ℤ × ℤ) = (0, 0)
  ext <;> simp

/-- The `r`-th page. -/
def pageH (r : ℤ) :
    HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)) where
  X := objH r
  d := dMapH r
  shape i j h := by
    refine dMapH_eq_zero ?_
    rintro ⟨rfl, rfl⟩
    exact h (relH r)
  d_comp_d' i j k _ _ := by
    by_cases h₁ : i = (r, 1 - r) ∧ j = (0, 0)
    · rw [dMapH_eq_zero (j := k) (fun h₂ => src_ne r (h₂.1.symm.trans h₁.2)), comp_zero]
    · rw [dMapH_eq_zero h₁, zero_comp]

theorem pageH_d_eq_zero {r : ℤ} {i j : ℤ × ℤ} (h : ¬ (i = (r, 1 - r) ∧ j = (0, 0))) :
    (pageH r).d i j = 0 :=
  dMapH_eq_zero h

theorem pageH_d_src (r : ℤ) : ((pageH r).d (r, 1 - r) (0, 0)).hom =
    Submodule.mapQ _ _ (proj r) (cokIdeal_src_le r) := by
  change (dMapH r (r, 1 - r) (0, 0)).hom = _
  unfold dMapH
  rw [dif_pos ⟨rfl, rfl⟩]
  rfl

theorem sup_range_proj (r : ℤ) : Finsupp.supported ℤ ℤ (Set.Iio r) ⊔ LinearMap.range (proj r) =
    Finsupp.supported ℤ ℤ (Set.Iio (r + 1)) := by
  apply le_antisymm
  · refine sup_le (Finsupp.supported_mono (Set.Iio_subset_Iio (by omega))) ?_
    rintro _ ⟨x, rfl⟩
    rw [Finsupp.mem_supported']
    intro t ht
    simp only [Set.mem_Iio, not_lt] at ht
    simp [proj, show r ≠ t by omega]
  · intro x hx
    rw [Finsupp.mem_supported'] at hx
    rw [show x = (x - proj r x) + proj r x by abel]
    refine Submodule.add_mem_sup ?_ ⟨x, rfl⟩
    rw [Finsupp.mem_supported']
    intro t ht
    simp only [Set.mem_Iio, not_lt] at ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [proj]
    · simp [proj, show r ≠ t by omega, hx t (by simp; omega)]

/-- `E^r_{0,0} ⧸ d^r(E^r_{r,1-r}) ≅ ℤ^{(ℤ)} ⧸ ⟨e_s : s ≤ r⟩`. -/
def tgtQuotEquivH (r : ℤ) :
    ((pageH r).X (0, 0) ⧸ LinearMap.range
      ((pageH r).d ((ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)).prev (0, 0)) (0, 0)).hom) ≃ₗ[ℤ]
      (ℤ →₀ ℤ) ⧸ cokIdeal (r + 1) (0, 0) :=
  Submodule.quotEquivOfEq _ ((LinearMap.range (proj r)).map (cokIdeal r (0, 0)).mkQ) (by
      rw [(ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)).prev_eq' (relH r), pageH_d_src]
      exact RP3.range_mapQ _ _ _ _) ≪≫ₗ
    Submodule.quotientQuotientEquivQuotientSup _ _ ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by rw [cokIdeal_tgt, cokIdeal_tgt, sup_range_proj])

/-- `H(E^r)_{0,0} = E^r_{0,0} ⧸ d^r(E^r_{r,1-r}) ≅ E^{r+1}_{0,0}`. -/
def isoTgtH (r : ℤ) : (pageH r).homology (0, 0) ≅ (pageH (r + 1)).X (0, 0) :=
  (pageH r).isoHomologyι (0, 0) _ rfl (pageH_d_eq_zero fun h => src_ne r h.1.symm) ≪≫
    ((pageH r).sc (0, 0)).moduleCatOpcyclesIso ≪≫ LinearEquiv.toModuleIso (tgtQuotEquivH r)

theorem isZero_homology_srcH (r : ℤ) : IsZero ((pageH r).homology (r, 1 - r)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ _ _ _ rfl
      ((ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)).next_eq' (relH r)),
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  intro x hx
  change ((pageH r).d (r, 1 - r) (0, 0)).hom x = 0 at hx
  rw [pageH_d_src] at hx
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    change (Submodule.Quotient.mk (proj r x) : (ℤ →₀ ℤ) ⧸ cokIdeal r (0, 0)) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero, cokIdeal_tgt, Finsupp.mem_supported'] at hx
    have hr : x r = 0 := by
      have := hx r (by simp)
      simpa [proj] using this
    have : (Submodule.Quotient.mk x : (ℤ →₀ ℤ) ⧸ cokIdeal r (r, 1 - r)) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero, cokIdeal_src, Finsupp.mem_supported']
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at ht
      rw [ht, hr]
    exact ⟨0, (map_zero _).trans this.symm⟩

theorem isZero_objH {r : ℤ} {pq : ℤ × ℤ} (h : cokIdeal r pq = ⊤) : IsZero (objH r pq) := by
  have : Subsingleton ((ℤ →₀ ℤ) ⧸ cokIdeal r pq) := Submodule.Quotient.subsingleton_iff.2 h
  exact ModuleCat.isZero_of_subsingleton _

/-- Away from `(0, 0)` and `(r, 1 - r)` both differentials vanish and `H(E^r) = E^r = E^{r+1}`. -/
def isoOtherH (r : ℤ) (pq : ℤ × ℤ) (h₁ : pq ≠ (0, 0)) (h₂ : pq ≠ (r, 1 - r)) :
    (pageH r).homology pq ≅ (pageH (r + 1)).X pq :=
  ((pageH r).isoHomologyπ _ pq rfl (pageH_d_eq_zero fun h => h₁ h.2)).symm ≪≫
    (pageH r).iCyclesIso pq _ rfl (pageH_d_eq_zero fun h => h₂ h.1) ≪≫
    eqToIso (congrArg (fun I => ModuleCat.of ℤ ((ℤ →₀ ℤ) ⧸ I)) (by
      unfold cokIdeal
      rw [if_neg h₁, if_neg h₁]
      have : (pq.2 = 1 - pq.1 ∧ r ≤ pq.1) ↔ (pq.2 = 1 - pq.1 ∧ r + 1 ≤ pq.1) := by
        refine ⟨fun ⟨ha, hb⟩ => ⟨ha, ?_⟩, fun ⟨ha, hb⟩ => ⟨ha, by omega⟩⟩
        rcases eq_or_lt_of_le hb with hc | hc
        · exact absurd (Prod.ext hc.symm (by change pq.2 = 1 - r; rw [ha, hc])) h₂
        · omega
      simp only [this]))

/-- `H(E^r) ≅ E^{r+1}`. -/
def pageIsoH (r r' : ℤ) (pq : ℤ × ℤ) (hrr' : r + 1 = r') :
    (pageH r).homology pq ≅ (pageH r').X pq := by
  subst hrr'
  by_cases h₁ : pq = (0, 0)
  · subst h₁; exact isoTgtH r
  by_cases h₂ : pq = (r, 1 - r)
  · subst h₂
    exact (isZero_homology_srcH r).iso (isZero_objH (by
      unfold cokIdeal; rw [if_neg (src_ne r), if_neg (by omega)]))
  exact isoOtherH r pq h₁ h₂

/-- The homological spectral sequence with `d^r : E^r_{r,1-r} → E^r_{0,0}` nonzero for all `r`. -/
abbrev specSeqH : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 1 where
  page r _ := pageH r
  iso r r' pq hrr' _ := pageIsoH r r' pq hrr'

/-- `E_r^{pq} = ℤ ⧸ kerIdeal r pq`: `ℤ` at `(0, 0)`, `ℤ/2` at `(s, 1 - s)` for `s ≥ r`,
`0` elsewhere. -/
def kerIdeal (r : ℤ) (pq : ℤ × ℤ) : Submodule ℤ ℤ :=
  if pq = (0, 0) then ⊥ else if pq.2 = 1 - pq.1 ∧ r ≤ pq.1 then RP3.two else ⊤

theorem kerIdeal_src (r : ℤ) : kerIdeal r (0, 0) = ⊥ := by
  unfold kerIdeal; rw [if_pos rfl]

theorem kerIdeal_tgt (r : ℤ) : kerIdeal r (r, 1 - r) = RP3.two := by
  unfold kerIdeal; rw [if_neg (src_ne r), if_pos ⟨rfl, le_rfl⟩]

/-- The entry `E_r^{pq}`. -/
abbrev objC (r : ℤ) (pq : ℤ × ℤ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ ⧸ kerIdeal r pq)

/-- The differentials: `d_r : E_r^{0,0} = ℤ → ℤ/2 = E_r^{r,1-r}`, all others zero. -/
def dMapC (r : ℤ) (i j : ℤ × ℤ) : objC r i ⟶ objC r j :=
  if h : i = (0, 0) ∧ j = (r, 1 - r) then
    ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id (by
      obtain ⟨rfl, rfl⟩ := h
      rw [kerIdeal_src]; exact bot_le))
  else 0

theorem dMapC_eq_zero {r : ℤ} {i j : ℤ × ℤ} (h : ¬ (i = (0, 0) ∧ j = (r, 1 - r))) :
    dMapC r i j = 0 := by
  unfold dMapC; exact dif_neg h

theorem relC (r : ℤ) : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel (0, 0) (r, 1 - r) := by
  change ((0, 0) + (r, 1 - r) : ℤ × ℤ) = (r, 1 - r)
  simp

/-- The `r`-th page. -/
def pageC (r : ℤ) :
    HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) where
  X := objC r
  d := dMapC r
  shape i j h := by
    refine dMapC_eq_zero ?_
    rintro ⟨rfl, rfl⟩
    exact h (relC r)
  d_comp_d' i j k _ _ := by
    by_cases h₁ : i = (0, 0) ∧ j = (r, 1 - r)
    · rw [dMapC_eq_zero (j := k) (fun h₂ => src_ne r (h₁.2.symm.trans h₂.1)), comp_zero]
    · rw [dMapC_eq_zero h₁, zero_comp]

theorem pageC_d_eq_zero {r : ℤ} {i j : ℤ × ℤ} (h : ¬ (i = (0, 0) ∧ j = (r, 1 - r))) :
    (pageC r).d i j = 0 :=
  dMapC_eq_zero h

theorem pageC_d_src (r : ℤ) : ((pageC r).d (0, 0) (r, 1 - r)).hom =
    Submodule.mapQ _ _ LinearMap.id (by rw [kerIdeal_src]; exact bot_le) := by
  change (dMapC r (0, 0) (r, 1 - r)).hom = _
  unfold dMapC
  rw [dif_pos ⟨rfl, rfl⟩]
  rfl

/-- Multiplication by `2` on `E_r^{0,0} = ℤ`. -/
def dbl (r : ℤ) : (ℤ ⧸ kerIdeal r (0, 0)) →ₗ[ℤ] (ℤ ⧸ kerIdeal r (0, 0)) :=
  Submodule.mapQ _ _ (2 • LinearMap.id) (by rw [kerIdeal_src]; exact bot_le)

theorem dbl_injective (r : ℤ) : Function.Injective (dbl r) := by
  intro a b h
  induction a using Submodule.Quotient.induction_on with
  | H m =>
  induction b using Submodule.Quotient.induction_on with
  | H n =>
    change (Submodule.Quotient.mk ((2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) m) : ℤ ⧸ kerIdeal r (0, 0)) =
      Submodule.Quotient.mk ((2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) n) at h
    rw [Submodule.Quotient.eq, kerIdeal_src, Submodule.mem_bot, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply] at h
    rw [Submodule.Quotient.eq, kerIdeal_src, Submodule.mem_bot]
    simp at h
    omega

/-- `ker (d_r : ℤ → ℤ/2) = 2ℤ`. -/
theorem ker_pageC_d (r : ℤ) :
    LinearMap.ker ((pageC r).d (0, 0) (r, 1 - r)).hom = LinearMap.range (dbl r) := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H n =>
    constructor
    · intro hx
      change ((pageC r).d (0, 0) (r, 1 - r)).hom (Submodule.Quotient.mk n) = 0 at hx
      rw [pageC_d_src] at hx
      change (Submodule.Quotient.mk n : ℤ ⧸ kerIdeal r (r, 1 - r)) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero, kerIdeal_tgt] at hx
      obtain ⟨m, hm⟩ := hx
      refine ⟨Submodule.Quotient.mk m, ?_⟩
      change (Submodule.Quotient.mk ((2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) m) : ℤ ⧸ kerIdeal r (0, 0)) =
        Submodule.Quotient.mk n
      rw [hm]
    · rintro ⟨y, hy⟩
      induction y using Submodule.Quotient.induction_on with
      | H m =>
        change (Submodule.Quotient.mk ((2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) m) :
          ℤ ⧸ kerIdeal r (0, 0)) = Submodule.Quotient.mk n at hy
        rw [Submodule.Quotient.eq, kerIdeal_src, Submodule.mem_bot, sub_eq_zero] at hy
        change ((pageC r).d (0, 0) (r, 1 - r)).hom (Submodule.Quotient.mk n) = 0
        rw [pageC_d_src]
        change (Submodule.Quotient.mk n : ℤ ⧸ kerIdeal r (r, 1 - r)) = 0
        rw [Submodule.Quotient.mk_eq_zero, kerIdeal_tgt]
        exact ⟨m, hy⟩

/-- `ker d_r = 2ℤ ≅ ℤ = E_{r+1}^{0,0}`. -/
def kerEquivC (r : ℤ) :
    LinearMap.ker
      ((pageC r).d (0, 0) ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next (0, 0))).hom ≃ₗ[ℤ]
      ℤ ⧸ kerIdeal (r + 1) (0, 0) :=
  LinearEquiv.ofEq _ (LinearMap.range (dbl r)) (by
      rw [(ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next_eq' (relC r)]
      exact ker_pageC_d r) ≪≫ₗ
    (LinearEquiv.ofInjective _ (dbl_injective r)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by rw [kerIdeal_src, kerIdeal_src])

/-- `H(E_r)^{0,0} = ker d_r = 2ℤ ≅ ℤ = E_{r+1}^{0,0}`. -/
def isoSrcC (r : ℤ) : (pageC r).homology (0, 0) ≅ (pageC (r + 1)).X (0, 0) :=
  ((pageC r).isoHomologyπ _ (0, 0) rfl (pageC_d_eq_zero fun h => src_ne r h.2.symm)).symm ≪≫
    ((pageC r).sc (0, 0)).moduleCatCyclesIso ≪≫ LinearEquiv.toModuleIso (kerEquivC r)

theorem isZero_homology_tgtC (r : ℤ) : IsZero ((pageC r).homology (r, 1 - r)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ _ _ _
      ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev_eq' (relC r)) rfl,
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  intro x _
  change x ∈ LinearMap.range ((pageC r).d (0, 0) (r, 1 - r)).hom
  rw [pageC_d_src]
  induction x using Submodule.Quotient.induction_on with
  | H n => exact ⟨Submodule.Quotient.mk n, rfl⟩

theorem isZero_objC {r : ℤ} {pq : ℤ × ℤ} (h : kerIdeal r pq = ⊤) : IsZero (objC r pq) := by
  have : Subsingleton (ℤ ⧸ kerIdeal r pq) := Submodule.Quotient.subsingleton_iff.2 h
  exact ModuleCat.isZero_of_subsingleton _

/-- Away from `(0, 0)` and `(r, 1 - r)` both differentials vanish and `H(E_r) = E_r = E_{r+1}`. -/
def isoOtherC (r : ℤ) (pq : ℤ × ℤ) (h₁ : pq ≠ (0, 0)) (h₂ : pq ≠ (r, 1 - r)) :
    (pageC r).homology pq ≅ (pageC (r + 1)).X pq :=
  ((pageC r).isoHomologyπ _ pq rfl (pageC_d_eq_zero fun h => h₂ h.2)).symm ≪≫
    (pageC r).iCyclesIso pq _ rfl (pageC_d_eq_zero fun h => h₁ h.1) ≪≫
    eqToIso (congrArg (fun I => ModuleCat.of ℤ (ℤ ⧸ I)) (by
      unfold kerIdeal
      rw [if_neg h₁, if_neg h₁]
      have : (pq.2 = 1 - pq.1 ∧ r ≤ pq.1) ↔ (pq.2 = 1 - pq.1 ∧ r + 1 ≤ pq.1) := by
        refine ⟨fun ⟨ha, hb⟩ => ⟨ha, ?_⟩, fun ⟨ha, hb⟩ => ⟨ha, by omega⟩⟩
        rcases eq_or_lt_of_le hb with hc | hc
        · exact absurd (Prod.ext hc.symm (by change pq.2 = 1 - r; rw [ha, hc])) h₂
        · omega
      simp only [this]))

/-- `H(E_r) ≅ E_{r+1}`. -/
def pageIsoC (r r' : ℤ) (pq : ℤ × ℤ) (hrr' : r + 1 = r') :
    (pageC r).homology pq ≅ (pageC r').X pq := by
  subst hrr'
  by_cases h₁ : pq = (0, 0)
  · subst h₁; exact isoSrcC r
  by_cases h₂ : pq = (r, 1 - r)
  · subst h₂
    exact (isZero_homology_tgtC r).iso (isZero_objC (by
      unfold kerIdeal; rw [if_neg (src_ne r), if_neg (by omega)]))
  exact isoOtherC r pq h₁ h₂

/-- The cohomological spectral sequence with `d_r : E_r^{0,0} → E_r^{r,1-r}` nonzero for all `r`. -/
abbrev specSeqC : CohomologicalSpectralSequence (ModuleCat.{0} ℤ) 1 where
  page r _ := pageC r
  iso r r' pq hrr' _ := pageIsoC r r' pq hrr'

/-- Some homological spectral sequence converges (to `⨁_{p+q=n} E^∞_{p,q}`) while the
differentials `d^r : E^r_{r,1-r} → E^r_{0,0}` INTO `E^r_{0,0}` are nonzero on every page.
Catches a homological `ConvergesTo` whose condition (1) asks the incoming differentials to
vanish instead of the outgoing ones.
Catalogue: ht-def-spectral-sequence-converges-to-a-graded-module. -/
theorem exists_homological_convergesTo_d_into_ne_zero :
    ∃ (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 1) (A : ℤ → Type)
      (_ : ∀ n, AddCommGroup (A n)) (_ : ∀ n, Module ℤ (A n)), Nonempty (E.ConvergesTo A) ∧
      ∃ p q : ℤ, ∀ r₁ : ℤ, ∃ (r : ℤ) (hr : 1 ≤ r), r₁ ≤ r ∧
        (E.page r hr).d (p + r, q - r + 1) (p, q) ≠ 0 := by
  refine ⟨specSeqH, fun n => Π₀ i : {pq : ℤ × ℤ // pq.1 + pq.2 = n}, specSeqH.eInfty i.1,
    inferInstance, inferInstance,
    ⟨{ eventually_d_eq_zero := fun p q => ⟨p + 1, fun r _ hr => pageH_d_eq_zero fun h => by
          have := congrArg _root_.Prod.fst h.1
          simp only at this
          omega⟩
       filtration := ⟨lowerPiece (fun pq => specSeqH.eInfty pq),
         fun _ _ h _ f hf i hi => hf i (lt_of_le_of_lt h hi)⟩
       isConvergent := fun n => lowerPiece_convergent (R := ℤ) (fun pq => specSeqH.eInfty pq) n
       iso := lowerGradedEquiv (fun pq => specSeqH.eInfty pq) }⟩, 0, 0, fun r₁ => ?_⟩
  refine ⟨max r₁ 1, le_max_right _ _, le_max_left _ _, ?_⟩
  rw [show ((0 : ℤ) + max r₁ 1, (0 : ℤ) - max r₁ 1 + 1) = (max r₁ 1, 1 - max r₁ 1) by
    ext <;> simp; ring]
  intro h0
  have h := congrArg (fun f => f.hom (Submodule.Quotient.mk (Finsupp.single (max r₁ 1) 1))) h0
  change ((pageH (max r₁ 1)).d _ _).hom _ = 0 at h
  rw [pageH_d_src] at h
  change (Submodule.Quotient.mk (proj (max r₁ 1) (Finsupp.single (max r₁ 1) 1)) :
    (ℤ →₀ ℤ) ⧸ cokIdeal (max r₁ 1) (0, 0)) = 0 at h
  rw [Submodule.Quotient.mk_eq_zero, cokIdeal_tgt, Finsupp.mem_supported'] at h
  simpa [proj] using h (max r₁ 1) (by simp)

/-- Some cohomological spectral sequence converges (to `⨁_{p+q=n} E_∞^{p,q}`) while the
differentials `d_r : E_r^{0,0} → E_r^{r,1-r}` OUT OF `E_r^{0,0}` are nonzero on every page.
Catches a cohomological `ConvergesTo` whose condition (1) asks the outgoing differentials to
vanish instead of the incoming ones.
Catalogue: ht-def-spectral-sequence-convergence-cohomology. -/
theorem exists_cohomological_convergesTo_d_out_ne_zero :
    ∃ (E : CohomologicalSpectralSequence (ModuleCat.{0} ℤ) 1) (A : ℤ → Type)
      (_ : ∀ n, AddCommGroup (A n)) (_ : ∀ n, Module ℤ (A n)), Nonempty (E.ConvergesTo A) ∧
      ∃ p q : ℤ, ∀ r₁ : ℤ, ∃ (r : ℤ) (hr : 1 ≤ r), r₁ ≤ r ∧
        (E.page r hr).d (p, q) (p + r, q - r + 1) ≠ 0 := by
  refine ⟨specSeqC, fun n => Π₀ i : {pq : ℤ × ℤ // pq.1 + pq.2 = n}, specSeqC.eInfty i.1,
    inferInstance, inferInstance,
    ⟨{ eventually_d_eq_zero := fun p q => ⟨p + 1, fun r _ hr => pageC_d_eq_zero fun h => by
          have := congrArg _root_.Prod.fst h.2
          simp only at this
          omega⟩
       filtration := ⟨upperPiece (fun pq => specSeqC.eInfty pq),
         fun _ _ h _ f hf i hi => hf i (lt_of_lt_of_le hi h)⟩
       isConvergent := fun n => upperPiece_convergent (R := ℤ) (fun pq => specSeqC.eInfty pq) n
       iso := upperGradedEquiv (fun pq => specSeqC.eInfty pq) }⟩, 0, 0, fun r₁ => ?_⟩
  refine ⟨max r₁ 1, le_max_right _ _, le_max_left _ _, ?_⟩
  rw [show ((0 : ℤ) + max r₁ 1, (0 : ℤ) - max r₁ 1 + 1) = (max r₁ 1, 1 - max r₁ 1) by
    ext <;> simp; ring]
  intro h0
  have h := congrArg (fun f => f.hom (Submodule.Quotient.mk 1)) h0
  change ((pageC (max r₁ 1)).d _ _).hom _ = 0 at h
  rw [pageC_d_src] at h
  change (Submodule.Quotient.mk 1 : ℤ ⧸ kerIdeal (max r₁ 1) (max r₁ 1, 1 - max r₁ 1)) = 0 at h
  rw [Submodule.Quotient.mk_eq_zero, kerIdeal_tgt] at h
  obtain ⟨a, ha⟩ := h
  change (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) a = 1 at ha
  rw [LinearMap.smul_apply, LinearMap.id_apply, two_smul] at ha
  omega

/-- Condition (1) of convergence: in a convergent homological spectral sequence the differentials
`d^r : E^r_{p,q} → E^r_{p-r,q+r-1}` OUT OF each `E^r_{p,q}` vanish on all pages of large index.
No homological spectral sequence converges while its differentials out of some position are
nonzero on pages of arbitrarily large index; compare
`exists_homological_convergesTo_d_into_ne_zero`, where the differentials into a position are.
Catches a homological `ConvergesTo` that asks only for the filtration and the isomorphisms
`E^∞_{p,q} ≅ Gr_p A_{p+q}`: the homological regrading of `specSeqC` would then converge.
Catalogue: ht-def-spectral-sequence-converges-to-a-graded-module. -/
theorem not_exists_homological_convergesTo_d_out_ne_zero :
    ¬ ∃ (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 1) (A : ℤ → Type)
      (_ : ∀ n, AddCommGroup (A n)) (_ : ∀ n, Module ℤ (A n)), Nonempty (E.ConvergesTo A) ∧
      ∃ p q : ℤ, ∀ r₁ : ℤ, ∃ (r : ℤ) (hr : 1 ≤ r), r₁ ≤ r ∧
        (E.page r hr).d (p, q) (p - r, q + r - 1) ≠ 0 := by
  rintro ⟨E, A, _, _, ⟨h⟩, p, q, hpq⟩
  obtain ⟨r₁, hr₁⟩ := h.eventually_d_eq_zero p q
  obtain ⟨r, hr, hle, hne⟩ := hpq r₁
  exact hne (hr₁ r hr hle)

/-- A spectral sequence that converges to nothing: it has `E^r_{0,0} = ℤ` on every page, reduced
modulo `2` onto `E^r_{-r,r-1} = ℤ/2` by `d^r`.  The sum of its terms `E^∞`, filtered by `p`, has
these terms as graded pieces and a convergent filtration, but the differentials out of `(0, 0)`
never stop.
Catalogue: ht-def-spectral-sequence-converges-to-a-graded-module. -/
theorem exists_homological_eInfty_graded_isEmpty_convergesTo :
    ∃ E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 1,
      (∀ r : ℤ, ∀ hr : 1 ≤ r, (E.page r hr).d (0, 0) (-r, r - 1) ≠ 0) ∧
        (∃ (A : ℤ → Type) (_ : ∀ n, AddCommGroup (A n)) (_ : ∀ n, Module ℤ (A n))
          (F : GradedModule.Filtration ℤ A), F.IsConvergent ∧
            ∀ p q : ℤ, Nonempty (E.eInfty (p, q) ≃ₗ[ℤ] F.associatedGraded (p, q))) ∧
        ∀ (A : ℤ → Type) [∀ n, AddCommGroup (A n)] [∀ n, Module ℤ (A n)],
          IsEmpty (E.ConvergesTo A) := by
  have hd : ∀ r : ℤ, ∀ hr : 1 ≤ r,
      (specSeqC.toHomological.page r hr).d (0, 0) (-r, r - 1) ≠ 0 := by
    intro r hr h0
    change (pageC r).d (-((0 : ℤ), (0 : ℤ))) (-(-r, r - 1)) = 0 at h0
    rw [show (-((0 : ℤ), (0 : ℤ)) : ℤ × ℤ) = (0, 0) by simp,
      show (-(-r, r - 1) : ℤ × ℤ) = (r, 1 - r) by ext <;> simp] at h0
    have h := congrArg (fun f => f.hom (Submodule.Quotient.mk 1)) h0
    change ((pageC r).d _ _).hom _ = 0 at h
    rw [pageC_d_src] at h
    change (Submodule.Quotient.mk 1 : ℤ ⧸ kerIdeal r (r, 1 - r)) = 0 at h
    rw [Submodule.Quotient.mk_eq_zero, kerIdeal_tgt] at h
    obtain ⟨a, ha⟩ := h
    change (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) a = 1 at ha
    rw [LinearMap.smul_apply, LinearMap.id_apply, two_smul] at ha
    omega
  refine ⟨specSeqC.toHomological, hd, ⟨_, inferInstance, inferInstance,
    ⟨lowerPiece (fun pq => specSeqC.toHomological.eInfty pq),
      fun _ _ h _ f hf i hi => hf i (lt_of_le_of_lt h hi)⟩,
    fun n => lowerPiece_convergent (R := ℤ) (fun pq => specSeqC.toHomological.eInfty pq) n,
    fun p q => ⟨lowerGradedEquiv (fun pq => specSeqC.toHomological.eInfty pq) p q⟩⟩,
    fun A _ _ => ⟨fun h => ?_⟩⟩
  obtain ⟨r₁, hr₁⟩ := h.eventually_d_eq_zero 0 0
  have h0 := hr₁ (max r₁ 1) (le_max_right _ _) (le_max_left _ _)
  rw [zero_sub, zero_add] at h0
  exact hd _ (le_max_right _ _) h0

end CategoryTheory.SpectralSequence.Sanity.Conv

end

namespace CategoryTheory.SpectralSequence.Sanity.RP3

open CategoryTheory Limits

/-- The page `2 = 2 + 0`, in the form the comparison maps with `E^∞` take. -/
theorem two_eq_two_add_nat_zero : (2 : ℤ) = 2 + ((0 : ℕ) : ℤ) := by simp

/-- The page `3 = 2 + 1`, in the form the comparison maps with `E^∞` take. -/
theorem three_eq_two_add_nat_one : (3 : ℤ) = 2 + ((1 : ℕ) : ℤ) := by norm_num

/-- On every page of `serreH` the differential into the base term `(2, 0)` is zero. -/
theorem serreH_d_into_two_zero : ∀ (r' : ℤ) (hr' : 2 ≤ r'), 2 ≤ r' →
    (serreH.page r' hr').d ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).prev (2, 0)) (2, 0) = 0 :=
  fun r' hr' _ => specSeq_d_eq_zero _ _ _ _ hr' fun h => absurd h.2.2 (by decide)

/-- Some homological spectral sequence has `E²_{2,0} ≠ 0` and no nonzero differential into
`(2, 0)` on any page, and yet `E^∞_{2,0} = 0`: nothing at `(2, 0)` is a boundary, but `d²` is
injective there, so no nonzero element is an infinite cycle. Catches `Z^∞` as the union of the
`Z^k`, which would make this `E^∞` term all of `E²_{2,0}`. Witness: `serreH`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem exists_subsingleton_eInfty_d_into_eq_zero :
    ∃ E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2,
      (∃ y : (E.page 2 le_rfl).X (2, 0), y ≠ 0) ∧ Subsingleton (E.eInfty (2, 0)) ∧
      ∀ (r' : ℤ) (hr' : 2 ≤ r'),
        (E.page r' hr').d ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).prev (2, 0)) (2, 0) = 0 :=
  ⟨serreH, ⟨(Submodule.Quotient.mk 1 : ℤ ⧸ _),
      quot_bot_mk_one_ne_zero (ideal_src (by unfold Surv; decide))⟩,
    subsingleton_eInfty _ _ _ _ _ (by unfold Surv; decide) (by decide),
    fun r' hr' => serreH_d_into_two_zero r' hr' hr'⟩

/-- From page `3` on, the differential of `serreH` into the base term `(2, 0)` is zero. -/
theorem serreH_d_into_two_zero_of_three : ∀ (r' : ℤ) (hr' : 2 ≤ r'), 3 ≤ r' →
    (serreH.page r' hr').d ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).prev (2, 0)) (2, 0) = 0 :=
  fun r' hr' _ => serreH_d_into_two_zero r' hr' hr'

/-- On every page of `serreH` the differential out of the fibre term `(0, 1)` is zero. -/
theorem serreH_d_out_of_zero_one : ∀ (r' : ℤ) (hr' : 2 ≤ r'), 2 ≤ r' →
    (serreH.page r' hr').d (0, 1) ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).next (0, 1)) = 0 :=
  fun r' hr' _ => specSeq_d_eq_zero _ _ _ _ hr' fun h => absurd h.2.1 (by decide)

/-- From page `3` on, the differential of `serreH` out of the fibre term `(0, 1)` is zero. -/
theorem serreH_d_out_of_zero_one_of_three : ∀ (r' : ℤ) (hr' : 2 ≤ r'), 3 ≤ r' →
    (serreH.page r' hr').d (0, 1) ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).next (0, 1)) = 0 :=
  fun r' hr' _ => serreH_d_out_of_zero_one r' hr' hr'

/-- From page `3` on, the differential of `serreH` into the fibre term `(0, 1)` is zero. -/
theorem serreH_d_into_zero_one_of_three : ∀ (r' : ℤ) (hr' : 2 ≤ r'), 3 ≤ r' →
    (serreH.page r' hr').d ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).prev (0, 1)) (0, 1) = 0 :=
  fun r' hr' h3 => specSeq_d_eq_zero _ _ _ _ hr' fun h => absurd h.1 (by omega)

/-- `d² : E²_{2,0} → E²_{0,1}` of `serreH` does not kill the class of `1`. -/
theorem serreH_d_mk_one_ne_zero :
    ((serreH.page 2).d (2, 0) (0, 1)).hom (Submodule.Quotient.mk 1) ≠ 0 := by
  intro h1
  erw [page_d_src_tgt (c := fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) (src := (2, 0))
    (tgt := (0, 1)) (by change ((2, 0) + (-2, 2 - 1) : ℤ × ℤ) = (0, 1); decide) (by decide)
    (by unfold Surv; decide)] at h1
  change Submodule.Quotient.mk (2 • (1 : ℤ)) = (0 : ℤ ⧸ ideal (2, 0) (0, 1) 2 (0, 1)) at h1
  rw [Submodule.Quotient.mk_eq_zero] at h1
  simp [ideal, Surv] at h1

/-- In the homology model `serreH` (`r₀ = 2`), the comparison maps with `E^∞` at page `2` are
the edge maps of May–Ponto, and they differ from those at page `p + 1` (at `(p, 0)`) or
`q + 2` (at `(0, q)`). At `(2, 0)`, `E^∞ → E²` is `0 → ℤ`, not an epimorphism, while
`E^∞ → E³` is an isomorphism (`E³_{2,0} = 0 = E^∞_{2,0}`). At `(0, 1)`, `E² → E^∞` is
`ℤ → ℤ/2`, not a monomorphism, while `E³ → E^∞` is an isomorphism. So the map at page `p + 1`
or `q + 2` is only the identification of the last page with `E^∞`, not an edge map `E^∞ → E²`
or `E² → E^∞`. Catalogue: ht-con-edge-homomorphisms-and-transgression. -/
theorem serreH_edge_maps_page_two_vs_limit_page :
    ¬ Epi (serreH.eInftyToPage (2, 0) 0 2 two_eq_two_add_nat_zero serreH_d_into_two_zero) ∧
    IsIso (serreH.eInftyToPage (2, 0) 1 3 three_eq_two_add_nat_one
      serreH_d_into_two_zero_of_three) ∧
    ¬ Mono (serreH.pageToEInfty (0, 1) 0 2 two_eq_two_add_nat_zero serreH_d_out_of_zero_one) ∧
    IsIso (serreH.pageToEInfty (0, 1) 1 3 three_eq_two_add_nat_one
      serreH_d_out_of_zero_one_of_three) := by
  have hs20 : Subsingleton (serreH.eInfty (2, 0)) :=
    subsingleton_eInfty _ _ _ _ _ (by unfold Surv; decide) (by decide)
  have hz01 : ∀ x, x ∈ serreH.infCycles (0, 1) := fun x => by
    rw [infCycles_eq_top _ _ _ _ _ (by decide)]; exact Submodule.mem_top
  refine ⟨fun hepi => ?_, ?_, fun hmono => ?_, ?_⟩
  · let y : (serreH.page 2 le_rfl).X (2, 0) := (Submodule.Quotient.mk 1 : ℤ ⧸ _)
    obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective _).1 hepi y
    rw [Subsingleton.elim a 0, map_zero] at ha
    exact quot_bot_mk_one_ne_zero (ideal_src (by unfold Surv; decide)) ha.symm
  · have h1 : IsZero (serreH.eInfty (2, 0)) := ModuleCat.isZero_of_subsingleton _
    have h2 : IsZero ((serreH.page 3 (by norm_num)).X (2, 0)) :=
      isZero_obj (src := (2, 0)) (tgt := (0, 1)) (by
        unfold ideal
        rw [if_neg (by unfold Surv; decide), if_neg (by decide), if_neg (by decide)])
    exact ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩
  · let z : (serreH.page 2 le_rfl).X (0, 1) :=
      ((serreH.page 2).d (2, 0) (0, 1)).hom (Submodule.Quotient.mk 1)
    have hB : z ∈ serreH.supBoundaries (0, 1) := by
      rw [supBoundaries_tgt _ _ _ _, ComplexShape.prev_eq' _
        (show (ComplexShape.up' ((-2, 2 - 1) : ℤ × ℤ)).Rel (2, 0) (0, 1) by
          change ((2, 0) + (-2, 2 - 1) : ℤ × ℤ) = (0, 1); decide)]
      exact ⟨_, rfl⟩
    have hzz : (z, z) ∈ serreH.pageRel (0, 1) 0 2 2 le_rfl two_eq_two_add_nat_zero :=
      (mem_pageRel_zero_self_iff _ _ _ _ _ z z).2 rfl
    have himg := pageToEInfty_apply _ _ _ _ _ serreH_d_out_of_zero_one z z hzz (hz01 z)
    rw [(Submodule.Quotient.mk_eq_zero _).2 (show ⟨z, hz01 z⟩ ∈
      (serreH.supBoundaries (0, 1)).comap (serreH.infCycles (0, 1)).subtype from hB)] at himg
    exact serreH_d_mk_one_ne_zero ((ModuleCat.mono_iff_injective _).1 hmono
      (himg.trans (map_zero _).symm))
  · refine ⟨⟨serreH.eInftyToPage (0, 1) 1 3 three_eq_two_add_nat_one
      serreH_d_into_zero_one_of_three, ?_, ?_⟩⟩
    · refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      obtain ⟨x, hxy⟩ := exists_mem_pageRel_of_snd serreH (0, 1) 1 2 3 le_rfl
        three_eq_two_add_nat_one y
      rw [ModuleCat.hom_comp, LinearMap.comp_apply,
        pageToEInfty_apply _ _ _ _ _ _ x y hxy (hz01 x),
        eInftyToPage_mk _ _ _ _ _ _ ⟨x, hz01 x⟩ y hxy]
      rfl
    · refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
      induction a using Submodule.Quotient.induction_on with | H x => ?_
      obtain ⟨y, hy⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule serreH (0, 1) 1 3
        three_eq_two_add_nat_one x.1 ((Submodule.mem_iInf _).1 x.2 1)
      exact (congrArg (serreH.pageToEInfty (0, 1) 1 3 three_eq_two_add_nat_one
        serreH_d_out_of_zero_one_of_three).hom (eInftyToPage_mk _ _ _ _ _ _ x y hy)).trans
        (pageToEInfty_apply _ _ _ _ _ _ x.1 y hy x.2)

end CategoryTheory.SpectralSequence.Sanity.RP3

namespace CategoryTheory.SpectralSequence.Sanity.Collapse

open CategoryTheory Limits

variable {C : Type*} [Category C] [Abelian C] {R : Type*} [Ring R] {κ : Type*}
  {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- A complex all of whose differentials `d i (next i)` vanish has all differentials zero. -/
theorem d_eq_zero_of_d_next_eq_zero {ι : Type*} {c' : ComplexShape ι}
    (K : HomologicalComplex C c') (h : ∀ i, K.d i (c'.next i) = 0) (i j : ι) : K.d i j = 0 := by
  by_cases hij : c'.Rel i j
  · rw [← c'.next_eq' hij]
    exact h i
  · exact K.shape _ _ hij

/-- `pageRel` is single-valued: an element survives to at most one element of a later page. -/
theorem eq_of_mem_pageRel (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (r r' : ℤ) (h₁ : r₀ ≤ r) (h₂ : r' = r + k) (x : (E.page r h₁).X pq)
    (y y' : (E.page r' (h₂ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))).X pq)
    (hy : (x, y) ∈ E.pageRel pq k r r' h₁ h₂) (hy' : (x, y') ∈ E.pageRel pq k r r' h₁ h₂) :
    y = y' := by
  have hsub := sub_mem hy hy'
  rw [Prod.mk_sub_mk, sub_self] at hsub
  exact sub_eq_zero.1 (eq_zero_of_zero_mem_pageRel E pq k r r' h₁ h₂ _ hsub)

/-- The boundaries `B^k` increase with `k`. -/
theorem boundariesSubmodule_mono (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) :
    Monotone fun n => E.boundariesSubmodule pq n :=
  monotone_nat_of_le_succ fun n =>
    comap_inl_pageRel_le_succ E pq n r₀ (r₀ + (n + 1 : ℕ)) (r₀ + n) le_rfl rfl rfl

/-- `B^{n+1} ⊆ B^n` when the differential into `pq` on page `r₀ + n` is zero. -/
theorem boundariesSubmodule_succ_le (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (n : ℕ) (h : (E.page (r₀ + n) (le_add_of_nonneg_right (Nat.cast_nonneg n))).d
      ((c (r₀ + n)).prev pq) pq = 0) :
    E.boundariesSubmodule pq (n + 1) ≤ E.boundariesSubmodule pq n := by
  intro x hx
  obtain ⟨y, hxy, hy0⟩ := (mem_pageRel_add_one_iff E pq n r₀ (r₀ + (n + 1 : ℕ)) (r₀ + n) le_rfl
    rfl rfl x 0).1 hx
  obtain rfl := eq_zero_of_mem_nextPageRel E pq (r₀ + n) (r₀ + (n + 1 : ℕ)) _ _ h y hy0
  exact hxy

/-- `B^∞ ⊆ B^k` when the differentials into `pq` vanish on every page `≥ r₀ + k`. -/
theorem supBoundaries_le (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d ((c r').prev pq) pq = 0) :
    E.supBoundaries pq ≤ E.boundariesSubmodule pq k := by
  refine iSup_le fun j => ?_
  rcases le_total j k with hjk | hkj
  · exact boundariesSubmodule_mono E pq hjk
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
    clear hkj
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      exact (boundariesSubmodule_succ_le E pq (k + m) (h _ _ (by push_cast; omega))).trans ih

/-- If `Z^k ⊆ Z^{k+1}`, the differential out of `pq` on page `r₀ + k` is zero. -/
theorem d_next_eq_zero_of_cyclesSubmodule_le (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (pq : κ) (k : ℕ) (hZ : E.cyclesSubmodule pq k ≤ E.cyclesSubmodule pq (k + 1)) :
    (E.page (r₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).d pq
      ((c (r₀ + k)).next pq) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  obtain ⟨x, hx⟩ := exists_mem_pageRel_of_snd E pq k r₀ (r₀ + k) le_rfl rfl y
  obtain ⟨⟨x', z⟩, hxz, hx'⟩ := hZ ⟨(x, y), hx, rfl⟩
  change x' = x at hx'
  subst hx'
  obtain ⟨y', hxy', hy'z⟩ := (mem_pageRel_add_one_iff E pq k r₀ (r₀ + (k + 1 : ℕ)) (r₀ + k)
    le_rfl rfl rfl x' z).1 hxz
  obtain rfl := eq_of_mem_pageRel E pq k r₀ (r₀ + k) le_rfl rfl x' y' y hxy' hx
  obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hy'z
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  exact (mem_range_iCycles_iff _ pq y').1 ⟨w, congrArg _root_.Prod.fst hw⟩

/-- When the differentials into and out of `pq` vanish from page `r` on, `E^r → E^∞ → E^r` is
the identity. -/
theorem pageToEInfty_comp_eInftyToPage (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (r : ℤ) (hk : r = r₀ + k)
    (hout : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (hin : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d ((c r').prev pq) pq = 0) :
    E.pageToEInfty pq k r hk hout ≫ E.eInftyToPage pq k r hk hin = 𝟙 _ := by
  subst hk
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  obtain ⟨x, hx⟩ := exists_mem_pageRel_of_snd E pq k r₀ _ le_rfl rfl y
  have hxinf : x ∈ E.infCycles pq :=
    cyclesSubmodule_le_infCycles E pq k (fun r' hr' h' => hout r' hr' h') ⟨(x, y), hx, rfl⟩
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, pageToEInfty_apply E pq k _ rfl hout x y hx hxinf,
    eInftyToPage_mk E pq k _ rfl hin ⟨x, hxinf⟩ y hx]
  rfl

/-- When the differentials into and out of `pq` vanish from page `r` on, `E^∞ → E^r → E^∞` is
the identity. -/
theorem eInftyToPage_comp_pageToEInfty (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (r : ℤ) (hk : r = r₀ + k)
    (hout : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (hin : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d ((c r').prev pq) pq = 0) :
    E.eInftyToPage pq k r hk hin ≫ E.pageToEInfty pq k r hk hout = 𝟙 _ := by
  subst hk
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  induction a using Submodule.Quotient.induction_on with | H x => ?_
  obtain ⟨y, hy⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E pq k _ rfl x.1
    ((Submodule.mem_iInf _).1 x.2 k)
  change (E.pageToEInfty pq k _ rfl hout).hom ((E.eInftyToPage pq k _ rfl hin).hom
    (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x
  rw [eInftyToPage_mk E pq k _ rfl hin x y hy]
  exact pageToEInfty_apply E pq k _ rfl hout x.1 y hy x.2

/-- Collapse at `E^r` from the vanishing of the differentials out of every `pq` on every page
`≥ r`. -/
theorem collapsesAt_of_d_next_eq_zero (E : SpectralSequence (ModuleCat.{v} R) c r₀) (r : ℤ)
    (h : ∀ (pq : κ) (k : ℕ), r ≤ r₀ + k →
      ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0) :
    E.CollapsesAt r := by
  intro r' hr' hle
  refine d_eq_zero_of_d_next_eq_zero _ fun pq => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r' = r₀ + k := ⟨(r' - r₀).toNat, by omega⟩
  subst hk
  exact h pq k hle _ hr' le_rfl

/-- Collapse at `E^r` inside the first page: all differentials vanish from page `r` on if and
only if, at every position and for every `k` with `r₀ + k ≥ r`, the cycles and boundaries of
stage `k` are already the infinite ones, `Z^k = Z^∞` and `B^k = B^∞`; then the subquotient
`Z^k/B^k` of the first page, which is `E^{r₀+k}`, is the subquotient `Z^∞/B^∞`, which is
`E^∞`. -/
theorem collapsesAt_iff_cycles_eq_and_boundaries_eq
    (E : SpectralSequence (ModuleCat.{v} R) c r₀) (r : ℤ) :
    E.CollapsesAt r ↔ ∀ (pq : κ) (k : ℕ), r ≤ r₀ + k →
      E.cyclesSubmodule pq k = E.infCycles pq ∧
        E.boundariesSubmodule pq k = E.supBoundaries pq := by
  constructor
  · intro h pq k hk
    have hout : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' →
        (E.page r' hr').d pq ((c r').next pq) = 0 :=
      fun r' hr' h' => h r' hr' (hk.trans h') _ _
    have hin : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' →
        (E.page r' hr').d ((c r').prev pq) pq = 0 :=
      fun r' hr' h' => h r' hr' (hk.trans h') _ _
    exact ⟨le_antisymm (cyclesSubmodule_le_infCycles E pq k hout) (iInf_le _ k),
      le_antisymm (le_iSup (fun j => E.boundariesSubmodule pq j) k) (supBoundaries_le E pq k hin)⟩
  · intro h r' hr' hle
    refine d_eq_zero_of_d_next_eq_zero _ fun pq => ?_
    obtain ⟨k, hk⟩ : ∃ k : ℕ, r' = r₀ + k := ⟨(r' - r₀).toNat, by omega⟩
    subst hk
    have h₁ := (h pq k hle).1
    have h₂ := (h pq (k + 1) (by push_cast; omega)).1
    exact d_next_eq_zero_of_cyclesSubmodule_le E pq k (h₁.trans h₂.symm).le

/-- A spectral sequence of modules collapses at `E^r` iff on every page `r₀ + k ≥ r` the maps
`E^{r₀+k}_{pq} → E^∞_{pq}` and `E^∞_{pq} → E^{r₀+k}_{pq}` are defined and mutually inverse. -/
theorem collapsesAt_iff_pageToEInfty_eInftyToPage
    (E : SpectralSequence (ModuleCat.{v} R) c r₀) (r : ℤ) :
    E.CollapsesAt r ↔ ∀ (pq : κ) (k : ℕ), r ≤ r₀ + k →
      ∃ (hout : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' →
          (E.page r' hr').d pq ((c r').next pq) = 0)
        (hin : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' →
          (E.page r' hr').d ((c r').prev pq) pq = 0),
        E.pageToEInfty pq k (r₀ + k) rfl hout ≫ E.eInftyToPage pq k (r₀ + k) rfl hin = 𝟙 _ ∧
          E.eInftyToPage pq k (r₀ + k) rfl hin ≫ E.pageToEInfty pq k (r₀ + k) rfl hout =
            𝟙 _ := by
  constructor
  · intro h pq k hk
    have hout : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' →
        (E.page r' hr').d pq ((c r').next pq) = 0 :=
      fun r' hr' h' => h r' hr' (hk.trans h') _ _
    have hin : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' →
        (E.page r' hr').d ((c r').prev pq) pq = 0 :=
      fun r' hr' h' => h r' hr' (hk.trans h') _ _
    exact ⟨hout, hin, pageToEInfty_comp_eInftyToPage E pq k _ rfl hout hin,
      eInftyToPage_comp_pageToEInfty E pq k _ rfl hout hin⟩
  · intro h
    exact collapsesAt_of_d_next_eq_zero E r fun pq k hk => (h pq k hk).1

/-- Collapse at `E^r` in the form `E^{r'} = E^∞` for all `r' ≥ r` (Davis–Kirk): a spectral
sequence of modules over a ring has all its differentials zero from page `r` on if and only if,
at every position and on every page `r₀ + k ≥ r`, the differentials out of the position vanish
from that page on and the comparison map `E^{r₀+k}_{pq} → E^∞_{pq}` is an isomorphism. -/
theorem collapsesAt_iff_isIso_pageToEInfty (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (r : ℤ) :
    E.CollapsesAt r ↔ ∀ (pq : κ) (k : ℕ), r ≤ r₀ + k →
      ∃ hout : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' →
          (E.page r' hr').d pq ((c r').next pq) = 0,
        IsIso (E.pageToEInfty pq k (r₀ + k) rfl hout) := by
  rw [collapsesAt_iff_pageToEInfty_eInftyToPage]
  constructor
  · intro h pq k hk
    obtain ⟨hout, hin, h₁, h₂⟩ := h pq k hk
    exact ⟨hout, ⟨⟨_, h₁, h₂⟩⟩⟩
  · intro h
    rw [← collapsesAt_iff_pageToEInfty_eInftyToPage]
    exact collapsesAt_of_d_next_eq_zero E r fun pq k hk => (h pq k hk).1

/-- After a collapse at `E^r` the two comparison maps between a page `r₀ + k ≥ r` and `E^∞` are
defined and inverse to each other. -/
theorem pageToEInfty_comp_eInftyToPage_of_collapsesAt
    (E : SpectralSequence (ModuleCat.{v} R) c r₀) (r : ℤ) (h : E.CollapsesAt r) (pq : κ) (k : ℕ)
    (hk : r ≤ r₀ + k) :
    ∃ (hout : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' →
        (E.page r' hr').d pq ((c r').next pq) = 0)
      (hin : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' →
        (E.page r' hr').d ((c r').prev pq) pq = 0),
      E.pageToEInfty pq k (r₀ + k) rfl hout ≫ E.eInftyToPage pq k (r₀ + k) rfl hin = 𝟙 _ ∧
        E.eInftyToPage pq k (r₀ + k) rfl hin ≫ E.pageToEInfty pq k (r₀ + k) rfl hout = 𝟙 _ :=
  (collapsesAt_iff_pageToEInfty_eInftyToPage E r).1 h pq k hk

end CategoryTheory.SpectralSequence.Sanity.Collapse

namespace CategoryTheory.SpectralSequence.Sanity.Quot

variable {R : Type} [CommRing R] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- `Z^0/B^0 ≅ E^{r₀}` is the identity on representatives.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem cyclesQuotEquiv_zero_mk (E : SpectralSequence (ModuleCat.{0} R) c r₀) (pq : κ)
    (hk : r₀ = r₀ + (0 : ℕ))
    (x : (E.pageRel pq 0 r₀ r₀ le_rfl hk).map (LinearMap.fst R _ _)) :
    E.cyclesQuotEquiv pq 0 r₀ hk (Submodule.Quotient.mk x) = x.1 :=
  cyclesQuotEquiv_mk E pq 0 r₀ hk x x.1
    ((mem_pageRel_zero_self_iff E pq r₀ le_rfl hk x.1 x.1).2 rfl)

/-- Where no differential enters, `Z^1/B^1 ≅ E^{r₀+1}` is inverse to the edge monomorphism
`E^{r₀+1} ↪ E^{r₀}`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem cyclesQuotEquiv_edgeMono (E : SpectralSequence (ModuleCat.{0} R) c r₀) (pq : κ)
    (hk : r₀ + 1 = r₀ + (1 : ℕ)) (h : (E.page r₀ le_rfl).d ((c r₀).prev pq) pq = 0)
    (y : (E.page (r₀ + 1)).X pq)
    (x : (E.pageRel pq 1 r₀ (r₀ + 1) le_rfl hk).map (LinearMap.fst R _ _))
    (hx : x.1 = (E.edgeMono le_rfl pq h).hom y) :
    E.cyclesQuotEquiv pq 1 (r₀ + 1) hk (Submodule.Quotient.mk x) = y := by
  refine cyclesQuotEquiv_mk E pq 1 (r₀ + 1) hk x y ?_
  rw [hx]
  exact (mem_pageRel_succ E pq 0 r₀ (r₀ + 1) le_rfl hk _).2
    ⟨y, edgeMono_mem_nextPageRel E le_rfl pq h y,
      (mem_pageRel_zero_self_iff E pq (r₀ + 1) (Int.le_add_one le_rfl) (by simp) y y).2 rfl⟩

/-- If `x ∈ Z^k` has class `y` on page `r₀ + k`, then `x ∈ Z^{k+1}` exactly when `y` is a cycle
there: the kernel of `d^{r₀+k}` on `Z^k/B^k` is `Z^{k+1}/B^k`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem mem_cyclesSubmodule_succ_iff (E : SpectralSequence (ModuleCat.{0} R) c r₀) (pq : κ)
    (k : ℕ) (r : ℤ) (hk : r = r₀ + k)
    (x : (E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _)) :
    x.1 ∈ E.cyclesSubmodule pq (k + 1) ↔
      ((E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).d pq ((c r).next pq)).hom
        (E.cyclesQuotEquiv pq k r hk (Submodule.Quotient.mk x)) = 0 := by
  subst hk
  obtain ⟨y, hy⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E pq k _ rfl x.1 x.2
  rw [cyclesQuotEquiv_mk E pq k _ rfl x y hy]
  constructor
  · rintro ⟨⟨x', z⟩, hxz, hx'⟩
    change x' = x.1 at hx'
    subst hx'
    obtain ⟨y', hy', hy'z⟩ := (mem_pageRel_add_one_iff E pq k r₀ (r₀ + (k + 1 : ℕ)) (r₀ + k)
      le_rfl rfl rfl x.1 z).1 hxz
    obtain rfl := Collapse.eq_of_mem_pageRel E pq k r₀ (r₀ + k) le_rfl rfl x.1 y' y hy' hy
    obtain ⟨w, hw⟩ := hy'z
    exact (mem_range_iCycles_iff _ pq y').1 ⟨w, congrArg _root_.Prod.fst hw⟩
  · intro hd
    obtain ⟨w, hw⟩ := (mem_range_iCycles_iff _ pq y).2 hd
    refine ⟨(x.1, _), (mem_pageRel_add_one_iff E pq k r₀ (r₀ + (k + 1 : ℕ)) (r₀ + k)
      le_rfl rfl rfl x.1 _).2 ⟨y, hy, LinearMap.mem_range.2 ⟨w, _root_.Prod.ext hw rfl⟩⟩, rfl⟩

/-- If `x ∈ Z^k` has class `y` on page `r₀ + k`, then `x ∈ B^{k+1}` exactly when `y` is a boundary
there: the image of `d^{r₀+k}` in `Z^k/B^k` is `B^{k+1}/B^k`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem mem_boundariesSubmodule_succ_iff (E : SpectralSequence (ModuleCat.{0} R) c r₀) (pq : κ)
    (k : ℕ) (r : ℤ) (hk : r = r₀ + k)
    (x : (E.pageRel pq k r₀ r le_rfl hk).map (LinearMap.fst R _ _)) :
    x.1 ∈ E.boundariesSubmodule pq (k + 1) ↔
      E.cyclesQuotEquiv pq k r hk (Submodule.Quotient.mk x) ∈ LinearMap.range
        ((E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).d ((c r).prev pq) pq).hom := by
  subst hk
  have hr : r₀ ≤ r₀ + k := le_add_of_nonneg_right (Nat.cast_nonneg k)
  obtain ⟨y, hy⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E pq k _ rfl x.1 x.2
  rw [cyclesQuotEquiv_mk E pq k _ rfl x y hy]
  constructor
  · intro hx
    obtain ⟨y', hy', hy'0⟩ := (mem_pageRel_add_one_iff E pq k r₀ (r₀ + (k + 1 : ℕ)) (r₀ + k)
      le_rfl rfl rfl x.1 0).1 hx
    obtain rfl := Collapse.eq_of_mem_pageRel E pq k r₀ (r₀ + k) le_rfl rfl x.1 y' y hy' hy
    obtain ⟨w, hw⟩ := hy'0
    refine RP3.mem_range_d_of_mem_nextPageRel E pq (r₀ + k) hr y' ⟨w, ?_⟩
    refine _root_.Prod.ext (congrArg _root_.Prod.fst hw :) ?_
    have h0 : ((E.page (r₀ + k) hr).homologyπ pq).hom w = 0 :=
      (E.iso (r₀ + k) (r₀ + (k + 1 : ℕ)) pq (by push_cast; ring) hr).toLinearEquiv.injective
        ((congrArg _root_.Prod.snd hw :).trans (map_zero _).symm)
    change ((E.iso (r₀ + k) (r₀ + k + 1) pq rfl hr).hom).hom
      (((E.page (r₀ + k) hr).homologyπ pq).hom w) = 0
    rw [h0, map_zero]
  · rintro ⟨a, ha⟩
    refine (mem_pageRel_add_one_iff E pq k r₀ (r₀ + (k + 1 : ℕ)) (r₀ + k) le_rfl rfl rfl x.1 0).2
      ⟨y, hy, LinearMap.mem_range.2 ⟨((E.page (r₀ + k) hr).toCycles _ pq).hom a,
        _root_.Prod.ext ?_ ?_⟩⟩
    · change ((E.page (r₀ + k) hr).toCycles _ pq ≫ (E.page (r₀ + k) hr).iCycles pq).hom a = y
      rw [HomologicalComplex.toCycles_i]
      exact ha
    · change ((E.page (r₀ + k) hr).toCycles _ pq ≫ (E.page (r₀ + k) hr).homologyπ pq ≫
        (E.iso (r₀ + k) (r₀ + (k + 1 : ℕ)) pq (by push_cast; ring) hr).hom).hom a = 0
      rw [HomologicalComplex.toCycles_comp_homologyπ_assoc]
      simp

open RP3 in
/-- In some spectral sequence a nonzero `x` on a `2`-torsion-free first page is its own image
under `Z^0/B^0 ≅ E^{r₀}`. Catches a page identification in `pageRel` with a sign.
Witness: `serreH` at `(0, 0)`. Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem exists_cyclesQuotEquiv_zero_ne_zero :
    ∃ (R : Type) (_ : CommRing R) (E : HomologicalSpectralSequence (ModuleCat.{0} R) 2)
      (x : (E.pageRel (0, 0) 0 2 2 le_rfl (by simp)).map (LinearMap.fst R _ _)),
      E.cyclesQuotEquiv (0, 0) 0 2 (by simp) (Submodule.Quotient.mk x) = x.1 ∧ x.1 ≠ 0 ∧
      ∀ z : (E.page 2 le_rfl).X (0, 0), (2 : R) • z = 0 → z = 0 := by
  have hI : ideal (2, 0) (0, 1) 2 (0, 0) = ⊥ := ideal_of_surv 2 (Or.inl rfl)
  let y : (serreH.page 2 le_rfl).X (0, 0) := (Submodule.Quotient.mk 1 : ℤ ⧸ _)
  have hyy : (y, y) ∈ serreH.pageRel (0, 0) 0 2 2 le_rfl (by simp) :=
    (mem_pageRel_zero_self_iff _ _ _ _ _ y y).2 rfl
  exact ⟨ℤ, inferInstance, serreH, ⟨y, (y, y), hyy, rfl⟩, cyclesQuotEquiv_zero_mk _ _ _ _,
    quot_bot_mk_one_ne_zero hI, quot_bot_eq_zero_of_two_smul hI⟩

open RP3 in
/-- In some spectral sequence a nonzero element `y` of a `2`-torsion-free second page, at a
position into which no differential comes, is what the class of its edge-monomorphism image
goes to under `Z^1/B^1 ≅ E^{r₀+1}`. Catches `nextPageRel` with the cycles negated.
Witness: `serreH` at `(0, 0)`. Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem exists_cyclesQuotEquiv_edgeMono_ne_zero :
    ∃ (R : Type) (_ : CommRing R) (E : HomologicalSpectralSequence (ModuleCat.{0} R) 2)
      (h : (E.page 2 le_rfl).d ((ComplexShape.up' ((-2, 2 - 1) : ℤ × ℤ)).prev (0, 0)) (0, 0) = 0)
      (y : (E.page (2 + 1)).X (0, 0))
      (x : (E.pageRel (0, 0) 1 2 (2 + 1) le_rfl (by simp)).map (LinearMap.fst R _ _)),
      x.1 = (E.edgeMono le_rfl (0, 0) h).hom y ∧
      E.cyclesQuotEquiv (0, 0) 1 (2 + 1) (by simp) (Submodule.Quotient.mk x) = y ∧ y ≠ 0 ∧
      ∀ z : (E.page (2 + 1)).X (0, 0), (2 : R) • z = 0 → z = 0 := by
  have hI : ideal (2, 0) (0, 1) (2 + 1) (0, 0) = ⊥ := ideal_of_surv (2 + 1) (Or.inl rfl)
  have h : (serreH.page 2 le_rfl).d ((ComplexShape.up' ((-2, 2 - 1) : ℤ × ℤ)).prev (0, 0))
      (0, 0) = 0 := specSeq_d_eq_zero _ _ _ _ le_rfl fun h => absurd h.2.2 (by decide)
  let y : (serreH.page (2 + 1)).X (0, 0) := (Submodule.Quotient.mk 1 : ℤ ⧸ _)
  have hxy : ((serreH.edgeMono le_rfl (0, 0) h).hom y, y) ∈
      serreH.pageRel (0, 0) 1 2 (2 + 1) le_rfl (by simp) :=
    (mem_pageRel_succ serreH (0, 0) 0 2 (2 + 1) le_rfl (by simp) _).2
      ⟨y, edgeMono_mem_nextPageRel serreH le_rfl (0, 0) h y,
        (mem_pageRel_zero_self_iff serreH (0, 0) (2 + 1) (by norm_num) (by simp) y y).2 rfl⟩
  exact ⟨ℤ, inferInstance, serreH, h, y, ⟨_, (_, y), hxy, rfl⟩, rfl,
    cyclesQuotEquiv_edgeMono serreH (0, 0) _ h y _ rfl,
    quot_bot_mk_one_ne_zero hI, quot_bot_eq_zero_of_two_smul hI⟩

end CategoryTheory.SpectralSequence.Sanity.Quot

noncomputable section

namespace CategoryTheory.SpectralSequence.Sanity.Bockstein

/-- The ideal `I` with `E^r_i = ℤ/I` in the mod `p` Bockstein spectral sequence of
`Σ^n C(ℤ/p^s)`: it is `pℤ` for `i ∈ {n, n + 1}` and `r ≤ s`, and `ℤ` otherwise. -/
def idl (p s : ℕ) (n r i : ℤ) : Submodule ℤ ℤ :=
  if (i = n ∨ i = n + 1) ∧ r ≤ s then Submodule.span ℤ {(p : ℤ)} else ⊤

variable (p s : ℕ) (n : ℤ)

/-- The only nonzero differential, `d^s : E^s_{n+1} → E^s_n`, is the identity of `ℤ/p`. -/
def dMap (r i j : ℤ) :
    ModuleCat.of ℤ (ℤ ⧸ idl p s n r i) ⟶ ModuleCat.of ℤ (ℤ ⧸ idl p s n r j) :=
  if h : r = s ∧ i = n + 1 ∧ j = n then
    ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id (by
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [idl]))
  else 0

theorem dMap_eq_zero {r i j : ℤ} (h : ¬ (r = s ∧ i = n + 1 ∧ j = n)) : dMap p s n r i j = 0 :=
  dif_neg h

/-- The pages of the Bockstein spectral sequence, graded by degree. -/
def page (r : ℤ) : HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) where
  X i := ModuleCat.of ℤ (ℤ ⧸ idl p s n r i)
  d := dMap p s n r
  shape i j h := dMap_eq_zero p s n (by
    rintro ⟨-, rfl, rfl⟩
    exact h rfl)
  d_comp_d' i j k _ _ := by
    by_cases h₁ : r = s ∧ i = n + 1 ∧ j = n
    · rw [dMap_eq_zero p s n (j := k) (fun h₂ => by omega), comp_zero]
    · rw [dMap_eq_zero p s n h₁, zero_comp]

theorem isZero_page {r i : ℤ} (h : ¬ ((i = n ∨ i = n + 1) ∧ r ≤ s)) :
    IsZero ((page p s n r).X i) := by
  have hs : Subsingleton (ℤ ⧸ idl p s n r i) := Submodule.Quotient.subsingleton_iff.2 (if_neg h)
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (ℤ ⧸ idl p s n r i))

theorem isZero_homology {i : ℤ} (hi : i = n ∨ i = n + 1) :
    IsZero ((page p s n s).homology i) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (i + 1) i (i - 1) (ChainComplex.prev ℤ i)
      ((ComplexShape.down ℤ).next_eq' (show i - 1 + 1 = i by ring)),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (dMap p s n s i (i - 1)).hom x = 0 at hx
  change ∃ y, (dMap p s n s (i + 1) i).hom y = x
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    rcases hi with rfl | rfl
    · refine ⟨Submodule.Quotient.mk m, ?_⟩
      rw [dMap, dif_pos ⟨rfl, rfl, rfl⟩]
      rfl
    · rw [dMap, dif_pos ⟨rfl, rfl, by ring⟩] at hx
      change Submodule.Quotient.mk m = (0 : ℤ ⧸ idl p s n s (n + 1 - 1)) at hx
      rw [Submodule.Quotient.mk_eq_zero, idl, if_pos ⟨Or.inl (by ring), le_rfl⟩] at hx
      refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Submodule.Quotient.mk_eq_zero, idl,
        if_pos ⟨Or.inr rfl, le_rfl⟩]
      exact hx

/-- `H(E^r) ≅ E^{r+1}`. -/
def pageIso (r r' i : ℤ) (hrr' : r + 1 = r') :
    (page p s n r).homology i ≅ (page p s n r').X i := by
  by_cases h : r = s ∧ (i = n ∨ i = n + 1)
  · exact (h.1 ▸ isZero_homology p s n h.2).iso (isZero_page p s n fun h' => by omega)
  · exact ((page p s n r).isoHomologyπ _ i rfl (dMap_eq_zero p s n fun h' => by omega)).symm ≪≫
      (page p s n r).iCyclesIso i _ rfl (dMap_eq_zero p s n fun h' => by omega) ≪≫
      eqToIso (congrArg (fun I => ModuleCat.of ℤ (ℤ ⧸ I)) (show idl p s n r i = idl p s n r' i by
        unfold idl
        split_ifs <;> first | rfl | omega))

/-- The mod `p` Bockstein spectral sequence of `Σ^n C(ℤ/p^s)`, `C(ℤ/p^s) = (ℤ →p^s ℤ)`, by its
pages and differentials as the source gives them. -/
abbrev specSeq : SpectralSequence (ModuleCat.{0} ℤ) (fun _ => ComplexShape.down ℤ) 1 where
  page r _ := page p s n r
  iso r r' i hrr' _ := pageIso p s n r r' i hrr'

/-- `Z^k/B^k ≅ E^{k+1}` is `ℤ/p` in degrees `n` and `n + 1` while `k < s`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem nonempty_cyclesQuot_equiv_zmod (k : ℕ) (hk : k < s) (i : ℤ) (hi : i = n ∨ i = n + 1) :
    Nonempty ((((specSeq p s n).pageRel i k 1 (1 + k) le_rfl rfl).map (LinearMap.fst ℤ _ _) ⧸
      (((specSeq p s n).pageRel i k 1 (1 + k) le_rfl rfl).comap (LinearMap.inl ℤ _ _)).comap
        (((specSeq p s n).pageRel i k 1 (1 + k) le_rfl rfl).map (LinearMap.fst ℤ _ _)).subtype)
      ≃ₗ[ℤ] ZMod p) :=
  ⟨(specSeq p s n).cyclesQuotEquiv i k (1 + k) rfl ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (show idl p s n (1 + k) i = Submodule.span ℤ {(p : ℤ)} from
      if_pos ⟨hi, by omega⟩) ≪≫ₗ
    (Int.quotientSpanNatEquivZMod p).toAddEquiv.toIntLinearEquiv⟩

/-- For `p ≥ 2` the term `E^k` is not zero in degree `n` while `k ≤ s`. -/
theorem not_isZero_page (hp : 2 ≤ p) (r : ℤ) (hr : r ≤ s) :
    ¬ IsZero ((page p s n r).X n) := fun h => by
  have hs : Subsingleton (ℤ ⧸ idl p s n r n) := ModuleCat.isZero_iff_subsingleton.1 h
  have h1 : (1 : ℤ) ∈ idl p s n r n :=
    (Submodule.Quotient.mk_eq_zero _).1 (Subsingleton.elim _ _)
  rw [idl, if_pos ⟨Or.inl rfl, hr⟩, Submodule.mem_span_singleton] at h1
  obtain ⟨a, ha⟩ := h1
  have hle := Int.le_of_dvd one_pos ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  omega

/-- `E^{s+1} = 0` and hence `E^∞ = Z^∞/B^∞ = 0`, through `Z^s/B^s ≅ E^{s+1}`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem subsingleton_eInfty (i : ℤ) : Subsingleton ((specSeq p s n).eInfty i) := by
  have h0 : Subsingleton (ℤ ⧸ idl p s n (1 + s) i) :=
    Submodule.Quotient.subsingleton_iff.2 (if_neg fun h => by omega)
  have hq : ∀ z : ((specSeq p s n).pageRel i s 1 (1 + s) le_rfl rfl).map (LinearMap.fst ℤ _ _),
      z.1 ∈ (specSeq p s n).boundariesSubmodule i s := fun z =>
    (Submodule.Quotient.mk_eq_zero (((specSeq p s n).boundariesSubmodule i s).comap
      (Submodule.map (LinearMap.fst ℤ _ _)
        ((specSeq p s n).pageRel i s 1 (1 + s) le_rfl rfl)).subtype) (x := z)).1 (((specSeq p s n).cyclesQuotEquiv i s (1 + s) rfl).injective
      (h0.elim ((specSeq p s n).cyclesQuotEquiv i s (1 + s) rfl (Submodule.Quotient.mk z))
        ((specSeq p s n).cyclesQuotEquiv i s (1 + s) rfl 0)))
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun z _ => ?_)
  exact le_iSup (fun j => (specSeq p s n).boundariesSubmodule i j) s
    (hq ⟨z.1, (Submodule.mem_iInf _).1 z.2 s⟩)

/-- A Bockstein spectral sequence without `p`-torsion, all differentials zero, has
`E^∞ = E^1`, in each degree the reduction mod `p` of the homology.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem nonempty_eInfty_iso_of_d_eq_zero (M : ModuleCat.{0} ℤ) (i : ℤ) :
    Nonempty ((constSS (fun _ => ComplexShape.down ℤ) 1 M).eInfty i ≅ M) := by
  obtain ⟨hout, hiso⟩ := (Collapse.collapsesAt_iff_isIso_pageToEInfty
    (constSS (fun _ => ComplexShape.down ℤ) 1 M) 1).1 (constSS_collapsesAt _ _ M) i 0 (by simp)
  exact ⟨(asIso ((constSS (fun _ => ComplexShape.down ℤ) 1 M).pageToEInfty i 0
    (1 + (0 : ℕ)) rfl hout)).symm⟩

end CategoryTheory.SpectralSequence.Sanity.Bockstein

end

noncomputable section

namespace CategoryTheory.SpectralSequence.Sanity.Couple

open LinearMap

variable {R : Type} [CommRing R] (C : ExactCouple.{0, 0} R)

/-- The inclusion `D^{(n+1)} = iⁿ(D) ⊆ D` of the iterated derived couple. -/
def toD : (n : ℕ) → (C.iterDerived n).D →ₗ[R] C.D
  | 0 => LinearMap.id
  | n + 1 => toD n ∘ₗ (LinearMap.range (C.iterDerived n).i.hom).subtype

/-- The inclusion `iⁿ(D) ⊆ D` is injective. -/
theorem toD_injective : ∀ n, Function.Injective (toD C n)
  | 0 => fun _ _ h => h
  | n + 1 => (toD_injective n).comp Subtype.val_injective

/-- The inclusion `iⁿ(D) ⊆ D` commutes with `i`. -/
theorem toD_i : ∀ (n : ℕ) (d : (C.iterDerived n).D),
    toD C n ((C.iterDerived n).i.hom d) = C.i.hom (toD C n d)
  | 0, _ => rfl
  | n + 1, d => toD_i n d.1

/-- The image of `D^{(n+1)}` in `D` is the image of `iⁿ`. -/
theorem range_toD : ∀ n, LinearMap.range (toD C n) = LinearMap.range (C.i.hom ^ n)
  | 0 => rfl
  | n + 1 => by
    ext x
    constructor
    · rintro ⟨⟨_, d, rfl⟩, rfl⟩
      obtain ⟨a, ha⟩ : toD C n d ∈ LinearMap.range (C.i.hom ^ n) :=
        range_toD n ▸ LinearMap.mem_range_self _ d
      refine ⟨a, ?_⟩
      rw [pow_succ', Module.End.mul_apply, ha]
      exact (toD_i C n d).symm
    · rintro ⟨a, rfl⟩
      obtain ⟨d, hd⟩ : (C.i.hom ^ n) a ∈ LinearMap.range (toD C n) :=
        (range_toD n).symm ▸ LinearMap.mem_range_self _ a
      refine ⟨(⟨_, LinearMap.mem_range_self _ d⟩ : LinearMap.range (C.iterDerived n).i.hom), ?_⟩
      change toD C n ((C.iterDerived n).i.hom d) = _
      rw [toD_i, hd, pow_succ', Module.End.mul_apply]

/-- Reading `k` along an equality of indices. -/
theorem toD_k_eqToHom {n n' : ℕ} (h : n = n') (v : (C.iterDerived n).E) :
    toD C n' ((C.iterDerived n').k.hom
        ((eqToHom (congrArg (fun n => (C.iterDerived n).E) h)).hom v)) =
      toD C n ((C.iterDerived n).k.hom v) := by
  subst h
  rfl

/-- Homology through Mathlib's concrete homology, evaluated on the class of a cycle. -/
theorem homologyπ_comp_apply (S : ShortComplex (ModuleCat.{0} R)) {H : ModuleCat.{0} R}
    (f : S.moduleCatLeftHomologyData.H ⟶ H) (v : S.moduleCatLeftHomologyData.K) :
    (S.homologyπ ≫ S.moduleCatHomologyIso.hom ≫ f).hom (S.moduleCatCyclesIso.inv.hom v) =
      f.hom (S.moduleCatLeftHomologyData.π.hom v) := by
  rw [ShortComplex.π_moduleCatCyclesIso_hom_assoc, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    Iso.inv_hom_id_assoc]
  rfl

/-- The class of a cycle on page `r` is what `nextPageRel` relates it to. -/
theorem nextPageRel_class (r r' : ℤ) (hrr' : r + 1 = r') (hr : 1 ≤ r)
    (z : LinearMap.ker (C.iterDerived (r - 1).toNat).shortComplex.g.hom) :
    ((z.1, (eqToHom (congrArg (fun n => (C.iterDerived n).E)
        (show (r - 1).toNat + 1 = (r' - 1).toNat by omega))).hom
      ((Submodule.Quotient.mk z : (C.iterDerived (r - 1).toNat).derivedE))) :
      (C.spectralSequence.page r hr).X () ×
        (C.spectralSequence.page r' (hrr' ▸ Int.le_add_one hr)).X ()) ∈
        C.spectralSequence.nextPageRel () r r' hrr' hr := by
  set K := (C.iterDerived (r - 1).toNat).pageComplex
  refine ⟨(K.sc ()).moduleCatCyclesIso.inv.hom z, _root_.Prod.ext ?_ ?_⟩
  · exact (K.sc ()).moduleCatCyclesIso_inv_iCycles_apply z
  · exact homologyπ_comp_apply (K.sc ()) _ z

/-- A cycle and its class on the next page have the same image `k` in `D`. -/
theorem toD_k_of_mem_nextPageRel (r r' : ℤ) (hrr' : r + 1 = r') (hr : 1 ≤ r)
    (y : (C.spectralSequence.page r hr).X ())
    (z : (C.spectralSequence.page r' (hrr' ▸ Int.le_add_one hr)).X ())
    (h : (y, z) ∈ C.spectralSequence.nextPageRel () r r' hrr' hr) :
    toD C (r' - 1).toNat ((C.iterDerived (r' - 1).toNat).k.hom z) =
      toD C (r - 1).toNat ((C.iterDerived (r - 1).toNat).k.hom y) := by
  set K := (C.iterDerived (r - 1).toNat).pageComplex
  obtain ⟨w, hw⟩ := h
  have e₁ : (K.sc ()).iCycles.hom w = y := congrArg _root_.Prod.fst hw
  have e₂ : ((K.sc ()).homologyπ ≫ (K.sc ()).moduleCatHomologyIso.hom ≫ eqToHom
      (congrArg (fun n => (C.iterDerived n).E)
        (show (r - 1).toNat + 1 = (r' - 1).toNat by omega))).hom w = z :=
    congrArg _root_.Prod.snd hw
  obtain ⟨v, rfl⟩ : ∃ v, (K.sc ()).moduleCatCyclesIso.inv.hom v = w :=
    ⟨(K.sc ()).moduleCatCyclesIso.hom.hom w,
      (K.sc ()).moduleCatCyclesIso.toLinearEquiv.symm_apply_apply w⟩
  rw [← e₁, ← e₂, (K.sc ()).moduleCatCyclesIso_inv_iCycles_apply]
  rw [homologyπ_comp_apply (K.sc ()) _ v]
  exact toD_k_eqToHom C (show (r - 1).toNat + 1 = (r' - 1).toNat by omega) _

/-- An element surviving to a later page keeps its image `k` in `D`. -/
theorem toD_k_of_mem_pageRel (k : ℕ) : ∀ (r r' : ℤ) (h₁ : 1 ≤ r) (h₂ : r' = r + k)
    (x : (C.spectralSequence.page r h₁).X ())
    (y : (C.spectralSequence.page r'
      (h₂ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))).X ()),
    (x, y) ∈ C.spectralSequence.pageRel () k r r' h₁ h₂ →
      toD C (r' - 1).toNat ((C.iterDerived (r' - 1).toNat).k.hom y) =
        toD C (r - 1).toNat ((C.iterDerived (r - 1).toNat).k.hom x) := by
  induction k with
  | zero =>
    intro r r' h₁ h₂ x y h
    obtain rfl : r' = r := by simpa using h₂
    rw [(mem_pageRel_zero_self_iff _ _ _ _ _ x y).1 h]
  | succ k ih =>
    rintro r r' h₁ h₂ x y ⟨z, hxz, hzy⟩
    rw [ih (r + 1) r' (by omega) (by omega) z y hzy]
    exact toD_k_of_mem_nextPageRel C r (r + 1) rfl h₁ x z hxz

/-- If `d ∈ iᵏ(D)` is `iᵏ a`, then `j a` survives to `jᵏ d`. -/
theorem j_mem_pageRel : ∀ (k : ℕ) (r : ℤ) (hk : r = 1 + k)
    (d : (C.iterDerived (r - 1).toNat).D) (a : C.D), toD C (r - 1).toNat d = (C.i.hom ^ k) a →
    ((C.j.hom a, (C.iterDerived (r - 1).toNat).j.hom d) :
      (C.spectralSequence.page 1 le_rfl).X () ×
        (C.spectralSequence.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X ()) ∈
        C.spectralSequence.pageRel () k 1 r le_rfl hk := by
  intro k
  induction k with
  | zero =>
    intro r hk d a h
    obtain rfl : r = 1 := by simpa using hk
    obtain rfl : d = a := h
    exact (mem_pageRel_zero_self_iff _ _ _ _ _ _ _).2 rfl
  | succ k ih =>
    intro r hk d a h
    refine (mem_pageRel_add_one_iff C.spectralSequence () k 1 r (1 + k) le_rfl hk rfl _ _).2 ?_
    set m := (1 + (k : ℤ) - 1).toNat
    have hm : m + 1 = (r - 1).toNat := by omega
    have hmk : m = k := by omega
    obtain ⟨d', hd'⟩ : (C.i.hom ^ k) a ∈ LinearMap.range (toD C m) := by
      rw [range_toD, hmk]; exact LinearMap.mem_range_self _ a
    let D := C.iterDerived m
    refine ⟨D.j.hom d', ih (1 + k) rfl d' a hd', ?_⟩
    have hz : D.j.hom d' ∈ LinearMap.ker D.shortComplex.g.hom := LinearMap.mem_ker.2
      ((congrArg D.j.hom (D.exact_jk.apply_apply_eq_zero d')).trans (map_zero _))
    convert nextPageRel_class C (1 + k) r (by omega) (by omega) ⟨_, hz⟩ using 1
    have key : ∀ (n : ℕ) (hn : m + 1 = n) (d : (C.iterDerived n).D),
        toD C n d = (C.i.hom ^ (k + 1)) a → (C.iterDerived n).j.hom d =
          (eqToHom (congrArg (fun n => (C.iterDerived n).E) hn)).hom
            (Submodule.Quotient.mk ⟨_, hz⟩ : D.derivedE) := by
      rintro _ rfl e he
      obtain rfl : e = (⟨_, LinearMap.mem_range_self _ d'⟩ : LinearMap.range D.i.hom) := by
        refine toD_injective C (m + 1) (he.trans ?_)
        change _ = toD C m (D.i.hom d')
        rw [toD_i, hd', pow_succ', Module.End.mul_apply]
      change D.derivedJ _ = _
      rw [ExactCouple.derivedJ, LinearMap.comp_apply]
      erw [LinearMap.quotKerEquivRange_symm_apply_image]
      rfl
    exact congrArg (Prod.mk (D.j.hom d')) (key _ hm d h)

/-- Formula (24.7.1), on representatives: under `Z^k/B^k ≅ E^{k+1}` the class of `j a` goes to
`jᵏ (iᵏ a)`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem cyclesQuotEquiv_j (k : ℕ) (r : ℤ) (hk : r = 1 + k) (a : C.D)
    (d : (C.iterDerived (r - 1).toNat).D) (hd : toD C (r - 1).toNat d = (C.i.hom ^ k) a) :
    C.spectralSequence.cyclesQuotEquiv () k r hk (Submodule.Quotient.mk
        ⟨C.j.hom a, (C.j.hom a, _), j_mem_pageRel C k r hk d a hd, rfl⟩) =
      (C.iterDerived (r - 1).toNat).j.hom d :=
  cyclesQuotEquiv_mk _ _ _ _ _ _ _ (j_mem_pageRel C k r hk d a hd)

/-- The differential of page `r` is `jʳ ∘ kʳ`. -/
theorem page_d_apply (r : ℤ) (hr : 1 ≤ r) (i i' : Unit)
    (y : (C.spectralSequence.page r hr).X i) :
    ((C.spectralSequence.page r hr).d i i').hom y =
      (C.iterDerived (r - 1).toNat).j.hom ((C.iterDerived (r - 1).toNat).k.hom y) :=
  rfl

/-- In the spectral sequence of an exact couple `Z^k = k⁻¹(im iᵏ)`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem cyclesSubmodule_eq (k : ℕ) :
    C.spectralSequence.cyclesSubmodule () k =
      (LinearMap.range (C.i.hom ^ k)).comap C.k.hom := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine le_antisymm (fun x _ => ⟨_, rfl⟩) fun x _ => ⟨(x, _), ⟨x, rfl⟩, rfl⟩
  | succ k ih =>
    ext x
    constructor
    · intro hx
      have hx' : x ∈ C.spectralSequence.cyclesSubmodule () k :=
        map_fst_pageRel_succ_le C.spectralSequence () k 1 _ _ le_rfl rfl rfl hx
      obtain ⟨y, hy⟩ :=
        exists_mem_pageRel_of_mem_cyclesSubmodule C.spectralSequence () k _ rfl x hx'
      have h := (Quot.mem_cyclesSubmodule_succ_iff C.spectralSequence () k _ rfl
        ⟨x, hx'⟩).1 hx
      rw [cyclesQuotEquiv_mk _ _ _ _ _ _ y hy, page_d_apply] at h
      obtain ⟨w, hw⟩ := ((C.iterDerived (1 + (k : ℤ) - 1).toNat).exact_ij _).1 h
      obtain ⟨a, ha⟩ : toD C _ w ∈ LinearMap.range (C.i.hom ^ k) :=
        ((range_toD C (1 + (k : ℤ) - 1).toNat).trans
          (congrArg (fun n => LinearMap.range (C.i.hom ^ n)) (by omega))).le
          (LinearMap.mem_range_self _ w)
      refine ⟨a, ?_⟩
      rw [pow_succ', Module.End.mul_apply, ha, ← toD_i, hw]
      exact toD_k_of_mem_pageRel C k 1 _ le_rfl rfl x y hy
    · rintro ⟨a, ha⟩
      have hx' : x ∈ C.spectralSequence.cyclesSubmodule () k := by
        rw [ih]
        refine ⟨C.i.hom a, ?_⟩
        rw [← ha, pow_succ, Module.End.mul_apply]
      obtain ⟨y, hy⟩ :=
        exists_mem_pageRel_of_mem_cyclesSubmodule C.spectralSequence () k _ rfl x hx'
      refine (Quot.mem_cyclesSubmodule_succ_iff C.spectralSequence () k _ rfl ⟨x, hx'⟩).2 ?_
      rw [cyclesQuotEquiv_mk _ _ _ _ _ _ y hy, page_d_apply]
      obtain ⟨w, hw⟩ : (C.i.hom ^ k) a ∈
          LinearMap.range (toD C (1 + (k : ℤ) - 1).toNat) := by
        rw [range_toD, show (1 + (k : ℤ) - 1).toNat = k by omega]
        exact LinearMap.mem_range_self _ a
      refine ((C.iterDerived _).exact_ij _).2 ⟨w, toD_injective C _ ?_⟩
      rw [toD_i, hw, toD_k_of_mem_pageRel C k 1 _ le_rfl rfl x y hy, ← Module.End.mul_apply,
        ← pow_succ', ha]
      rfl

/-- In the spectral sequence of an exact couple `B^k = j(ker iᵏ)`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem boundariesSubmodule_eq (k : ℕ) :
    C.spectralSequence.boundariesSubmodule () k =
      (LinearMap.ker (C.i.hom ^ k)).map C.j.hom := by
  induction k with
  | zero =>
    ext x
    constructor
    · intro hx
      obtain rfl : x = 0 := (mem_pageRel_zero_self_iff C.spectralSequence () 1 le_rfl
        (by simp) x 0).1 hx
      exact zero_mem _
    · rintro ⟨a, ha, rfl⟩
      obtain rfl : a = 0 := ha
      rw [map_zero]
      exact zero_mem _
  | succ k ih =>
    set m := (1 + (k : ℤ) - 1).toNat with hm_def
    have hmk : m = k := by omega
    ext x
    constructor
    · intro hx
      have hx' : x ∈ C.spectralSequence.cyclesSubmodule () k :=
        map_fst_pageRel_succ_le C.spectralSequence () k 1 _ _ le_rfl rfl rfl
          (boundariesSubmodule_le_cyclesSubmodule C.spectralSequence () (k + 1) (k + 1) hx)
      obtain ⟨y, hy⟩ :=
        exists_mem_pageRel_of_mem_cyclesSubmodule C.spectralSequence () k _ rfl x hx'
      obtain ⟨e, he⟩ :=
        (Quot.mem_boundariesSubmodule_succ_iff C.spectralSequence () k _ rfl ⟨x, hx'⟩).1 hx
      rw [cyclesQuotEquiv_mk _ _ _ _ _ _ y hy] at he
      obtain ⟨a, ha⟩ : toD C m ((C.iterDerived m).k.hom e) ∈
          LinearMap.range (C.i.hom ^ k) :=
        ((range_toD C m).trans (congrArg (fun n => LinearMap.range (C.i.hom ^ n)) hmk)).le
          (LinearMap.mem_range_self _ _)
      have hja := j_mem_pageRel C k (1 + k) rfl _ a ha.symm
      let u : (C.spectralSequence.page 1 le_rfl).X () := C.j.hom a
      have hxa : x - u ∈ C.spectralSequence.boundariesSubmodule () k := by
        have h := sub_mem hy hja
        let v : (C.spectralSequence.page (1 + k)).X () :=
          (C.iterDerived m).j.hom ((C.iterDerived m).k.hom e)
        have hv : y - v = 0 := sub_eq_zero.2 he.symm
        change (x - u, y - v) ∈ _ at h
        rw [hv] at h
        exact h
      rw [ih] at hxa
      obtain ⟨b, hb, hbx⟩ := hxa
      refine ⟨b + a, LinearMap.mem_ker.2 ?_, ?_⟩
      · rw [pow_succ', Module.End.mul_apply, map_add, LinearMap.mem_ker.1 hb, zero_add, ha,
          ← toD_i, (C.iterDerived m).exact_ki.apply_apply_eq_zero e, map_zero]
      · rw [map_add, hbx]
        exact sub_add_cancel x _
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨d, hd⟩ : (C.i.hom ^ k) a ∈ LinearMap.range (toD C m) := by
        rw [range_toD, hmk]; exact LinearMap.mem_range_self _ a
      obtain ⟨e, he⟩ := ((C.iterDerived m).exact_ki d).1 (toD_injective C m (by
        rw [toD_i, hd, map_zero, ← Module.End.mul_apply, ← pow_succ']
        exact LinearMap.mem_ker.1 ha))
      have hja := j_mem_pageRel C k (1 + k) rfl d a hd
      refine (Quot.mem_boundariesSubmodule_succ_iff C.spectralSequence () k _ rfl
        ⟨C.j.hom a, (C.j.hom a, _), hja, rfl⟩).2 ⟨e, ?_⟩
      rw [cyclesQuotEquiv_mk _ _ _ _ _ _ _ hja]
      exact congrArg (C.iterDerived m).j.hom he

/-- Formula (24.7.2): `Z^∞ = k⁻¹D^∞` and `B^∞ = jD⁰`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem infCycles_eq_supBoundaries_eq :
    C.spectralSequence.infCycles () = C.dInfty.comap C.k.hom ∧
      C.spectralSequence.supBoundaries () = C.dZero.map C.j.hom := by
  constructor
  · refine le_antisymm ?_ (le_iInf fun k => ?_)
    · rw [ExactCouple.dInfty, Submodule.comap_iInf]
      exact le_iInf fun r => (iInf_le _ (r + 1)).trans (cyclesSubmodule_eq C (r + 1)).le
    · rw [cyclesSubmodule_eq]
      refine Submodule.comap_mono ((iInf_le _ k).trans ?_)
      rw [pow_succ, Module.End.mul_eq_comp]
      exact LinearMap.range_comp_le_range _ _
  · refine le_antisymm (iSup_le fun k => ?_) ?_
    · rw [boundariesSubmodule_eq]
      refine Submodule.map_mono (le_trans ?_ (le_iSup _ k))
      rw [pow_succ', Module.End.mul_eq_comp]
      exact LinearMap.ker_le_ker_comp _ _
    · rw [ExactCouple.dZero, Submodule.map_iSup]
      exact iSup_le fun r => ((boundariesSubmodule_eq C (r + 1)).ge).trans
        (le_iSup (fun j => C.spectralSequence.boundariesSubmodule () j) (r + 1))

/-- With `D` Noetherian, `E^∞ ≅ D/(iD + D⁰)` by `j`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem nonempty_eInfty_equiv_quot [IsNoetherian R C.D] :
    Nonempty ((C.D ⧸ (LinearMap.range C.i.hom ⊔ C.dZero)) ≃ₗ[R]
      C.spectralSequence.eInfty ()) := by
  obtain ⟨hZ, hB⟩ := infCycles_eq_supBoundaries_eq C
  have hj : ∀ a, C.j.hom a ∈ C.spectralSequence.infCycles () := fun a => by
    rw [hZ]
    change C.k.hom (C.j.hom a) ∈ C.dInfty
    rw [C.exact_jk.apply_apply_eq_zero a]
    exact zero_mem _
  have hdis : ∀ d ∈ C.dInfty, C.i.hom d = 0 → d = 0 := by
    intro d hd h0
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian R C.D)
      ⟨fun r => LinearMap.ker (C.i.hom ^ r), monotone_nat_of_le_succ fun r => by
        rw [pow_succ', Module.End.mul_eq_comp]
        exact LinearMap.ker_le_ker_comp _ _⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_iInf _).1 hd N
    have h2 : a ∈ LinearMap.ker (C.i.hom ^ (N + 2)) := LinearMap.mem_ker.2 (by
      rw [pow_succ', Module.End.mul_apply, ha, h0])
    have h3 : a ∈ LinearMap.ker (C.i.hom ^ (N + 1)) :=
      ((hN (N + 1) (by omega)).symm.trans (hN (N + 2) (by omega))).ge h2
    rw [← ha, LinearMap.mem_ker.1 h3]
  let f := ((C.spectralSequence.supBoundaries ()).comap
      (C.spectralSequence.infCycles ()).subtype).mkQ ∘ₗ C.j.hom.codRestrict _ hj
  refine ⟨Submodule.quotEquivOfEq _ (LinearMap.ker f) ?_ ≪≫ₗ
    f.quotKerEquivOfSurjective ?_⟩
  · ext a
    rw [LinearMap.mem_ker]
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm
    change _ ↔ C.j.hom a ∈ C.spectralSequence.supBoundaries ()
    rw [hB]
    constructor
    · intro ha
      obtain ⟨_, ⟨u, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 ha
      exact ⟨v, hv, by rw [map_add, C.exact_ij.apply_apply_eq_zero u, zero_add]⟩
    · rintro ⟨v, hv, hva⟩
      obtain ⟨u, hu⟩ := (C.exact_ij (a - v)).1 (by rw [map_sub, hva, sub_self])
      exact Submodule.mem_sup.2 ⟨_, ⟨u, rfl⟩, v, hv, by rw [hu, sub_add_cancel]⟩
  · intro q
    induction q using Submodule.Quotient.induction_on with | H x => ?_
    have hx : C.k.hom x.1 ∈ C.dInfty := hZ.le x.2
    obtain ⟨a, ha⟩ :=
      (C.exact_jk x.1).1 (hdis _ hx (C.exact_ki.apply_apply_eq_zero x.1))
    exact ⟨a, congrArg Submodule.Quotient.mk (Subtype.ext ha)⟩

/-- The entry's value: for an exact couple with `i = p` (a Bockstein couple: for a torsion-free
complex `C` of abelian groups, `D = H_*(C)`) and `D` finitely generated, `E^∞` is `D/(T + pD)`,
the reduction mod `p` of `D/T`, where `T` is the torsion of `D`.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem nonempty_bockstein_eInfty_equiv [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R C.D] (p : R) (hp : Prime p) (hi : ∀ x : C.D, C.i.hom x = p • x) :
    Nonempty ((C.D ⧸ (Submodule.torsion R C.D ⊔ LinearMap.range C.i.hom)) ≃ₗ[R]
      C.spectralSequence.eInfty ()) := by
  obtain ⟨e⟩ := nonempty_eInfty_equiv_quot C
  refine ⟨Submodule.quotEquivOfEq _ _ ?_ ≪≫ₗ e⟩
  have hpow : ∀ (n : ℕ) (x : C.D), (C.i.hom ^ n) x = p ^ n • x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ', Module.End.mul_apply, ih, hi, smul_smul, pow_succ']
  refine le_antisymm (sup_le ?_ le_sup_left) (sup_le le_sup_right ?_)
  · intro x hx
    obtain ⟨⟨m, hm⟩, hmx⟩ := (Submodule.mem_torsion_iff x).1 hx
    obtain ⟨a, m', hm', rfl⟩ :=
      WfDvdMonoid.max_power_factor (nonZeroDivisors.ne_zero hm) hp.irreducible
    have hnat : (p ^ a * m') • x = 0 := hmx
    obtain ⟨u, v, huv⟩ : IsCoprime p m' := hp.coprime_iff_not_dvd.2 hm'
    refine Submodule.mem_sup.2 ⟨C.i.hom (u • x), LinearMap.mem_range_self _ _,
      (v * m') • x, ?_, ?_⟩
    · refine Submodule.mem_iSup_of_mem a (LinearMap.mem_ker.2 ?_)
      rw [hpow, smul_smul, show p ^ (a + 1) * (v * m') = (v * p) * (p ^ a * m') by ring,
        mul_smul, hnat, smul_zero]
    · rw [hi, smul_smul, ← add_smul, mul_comm p u, huv, one_smul]
  · refine le_trans (iSup_le fun r x hx => ?_) le_sup_left
    rw [LinearMap.mem_ker, hpow] at hx
    exact (Submodule.mem_torsion_iff x).2
      ⟨⟨p ^ (r + 1), mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hp.ne_zero)⟩, hx⟩

/-- The Bockstein spectral sequence of `ℤ` concentrated in one degree (`D = ℤ`, `i = p`,
`E = ℤ/p`) has `E^∞ ≅ ℤ/p`, so `E^∞` is not zero there.
Catalogue: ht-con-e-infinity-term-of-a-spectral-sequence. -/
theorem exists_bockstein_eInfty_nontrivial :
    ∃ C : ExactCouple.{0, 0} ℤ, ∀ x : C.D, C.i.hom x = (3 : ℤ) • x ∧
      Nontrivial (C.spectralSequence.eInfty ()) := by
  let C : ExactCouple.{0, 0} ℤ :=
    { D := ModuleCat.of ℤ ℤ
      E := ModuleCat.of ℤ (ZMod 3)
      i := ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ 3)
      j := ModuleCat.ofHom (Int.castAddHom (ZMod 3)).toIntLinearMap
      k := 0
      exact_ij := fun y => by
        change ((y : ZMod 3) = 0) ↔ _
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
      exact_jk := fun y => by
        refine ⟨fun _ => ?_, fun _ => rfl⟩
        change ∃ a : ℤ, (a : ZMod 3) = y
        exact ZMod.intCast_surjective (n := 3) y
      exact_ki := fun y => by
        constructor
        · intro h
          exact ⟨0, ((mul_eq_zero.1 (show (3 : ℤ) * y = 0 from h)).resolve_left (by norm_num)).symm⟩
        · rintro ⟨_, rfl⟩
          exact map_zero _ }
  have : Module.Finite ℤ C.D := inferInstanceAs (Module.Finite ℤ ℤ)
  obtain ⟨e⟩ := nonempty_bockstein_eInfty_equiv C (3 : ℤ) Int.prime_three (fun _ => rfl)
  refine ⟨C, fun x => ⟨rfl, ?_⟩⟩
  refine @Function.Injective.nontrivial _ _ ?_ _ e.injective
  refine ⟨Submodule.Quotient.mk (1 : ℤ), 0, fun h => ?_⟩
  obtain ⟨t, ht, _, ⟨u, rfl⟩, htu⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
  obtain ⟨⟨m, hm⟩, hmt⟩ := (Submodule.mem_torsion_iff t).1 ht
  obtain rfl : t = 0 :=
    (mul_eq_zero.1 (show m * t = 0 from hmt)).resolve_left (nonZeroDivisors.ne_zero hm)
  have h1 : (0 : ℤ) + 3 * u = 1 := htu
  omega

end CategoryTheory.SpectralSequence.Sanity.Couple

end
