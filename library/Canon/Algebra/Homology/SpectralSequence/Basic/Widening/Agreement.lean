import Canon.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Functor.OfSequence

open CategoryTheory Limits

universe v

noncomputable section

namespace CategoryTheory.SpectralSequence.Agreement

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

/-- A complex all of whose differentials `d i (next i)` vanish has all differentials zero. -/
theorem d_eq_zero_of_d_next_eq_zero {ι : Type*} {c' : ComplexShape ι}
    (K : HomologicalComplex C c') (h : ∀ i, K.d i (c'.next i) = 0) (i j : ι) : K.d i j = 0 := by
  by_cases hij : c'.Rel i j
  · rw [← c'.next_eq' hij]
    exact h i
  · exact K.shape _ _ hij

/-- The identification of a page with itself is the identity. -/
theorem pageXIsoOfEq_self_apply (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (r : ℤ)
    (hr : r₀ ≤ r) (x : (E.page r hr).X pq) : (E.pageXIsoOfEq pq r r rfl hr).hom.hom x = x := by
  simp [SpectralSequence.pageXIsoOfEq]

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

/-- `pageRel` is single-valued at `0`: only `0` survives as the class of `0`. -/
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

/-- `pageRel` is single-valued: an element survives to at most one element of a later page. -/
theorem eq_of_mem_pageRel (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (r r' : ℤ) (h₁ : r₀ ≤ r) (h₂ : r' = r + k) (x : (E.page r h₁).X pq)
    (y y' : (E.page r' (h₂ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))).X pq)
    (hy : (x, y) ∈ E.pageRel pq k r r' h₁ h₂) (hy' : (x, y') ∈ E.pageRel pq k r r' h₁ h₂) :
    y = y' := by
  have hsub := sub_mem hy hy'
  rw [Prod.mk_sub_mk, sub_self] at hsub
  exact sub_eq_zero.1 (eq_zero_of_zero_mem_pageRel E pq k r r' h₁ h₂ _ hsub)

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

/-- The edge epimorphism sends a cycle of `E^r` to the class it represents in `E^{r+1}`. -/
theorem mem_nextPageRel_edgeEpi (E : SpectralSequence (ModuleCat.{v} R) c r₀) {r : ℤ}
    (hr : r₀ ≤ r) (pq : κ) (h : (E.page r hr).d pq ((c r).next pq) = 0)
    (z : (E.page r hr).cycles pq) :
    (((E.page r hr).iCycles pq).hom z,
      (E.edgeEpi hr pq h).hom (((E.page r hr).iCycles pq).hom z)) ∈
      E.nextPageRel pq r (r + 1) rfl hr := by
  refine LinearMap.mem_range.2 ⟨z, _root_.Prod.ext rfl ?_⟩
  show ((E.page r hr).homologyπ pq ≫ (E.iso r (r + 1) pq rfl hr).hom).hom z =
    ((E.page r hr).iCycles pq ≫ (E.page r hr).pOpcycles pq ≫
      ((E.page r hr).isoHomologyι pq _ rfl h).inv ≫ (E.iso r (r + 1) pq rfl hr).hom).hom z
  rw [← HomologicalComplex.homology_π_ι_assoc]
  simp

/-- The edge epimorphism, read on any name `r'` of page `r + 1`, sends an element of page `r` to
the class it represents. -/
theorem mem_nextPageRel_edgeEpi_apply (E : SpectralSequence (ModuleCat.{v} R) c r₀) {r : ℤ}
    (hr : r₀ ≤ r) (pq : κ) (h : (E.page r hr).d pq ((c r).next pq) = 0) (r' : ℤ)
    (hrr' : r + 1 = r') (y : (E.page r hr).X pq) :
    (y, (E.pageXIsoOfEq pq (r + 1) r' hrr' (by omega)).hom.hom ((E.edgeEpi hr pq h).hom y)) ∈
      E.nextPageRel pq r r' hrr' hr := by
  subst hrr'
  obtain ⟨w, rfl⟩ : ∃ w, ((E.page r hr).iCycles pq).hom w = y :=
    ⟨((E.page r hr).iCyclesIso pq _ rfl h).inv.hom y, by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCyclesIso_inv_hom_id]
      rfl⟩
  rw [pageXIsoOfEq_self_apply]
  exact mem_nextPageRel_edgeEpi E hr pq h w

/-- `x ∈ Z^k` iff `x` survives to page `r = r₀ + k`, for any name `r` of that page. -/
theorem mem_cyclesSubmodule_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (r : ℤ) (hk : r = r₀ + k) (x : (E.page r₀ le_rfl).X pq) :
    x ∈ E.cyclesSubmodule pq k ↔ ∃ y, (x, y) ∈ E.pageRel pq k r₀ r le_rfl hk := by
  subst hk
  constructor
  · rintro ⟨⟨a, y⟩, hy, ha⟩
    change a = x at ha
    subst ha
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨(x, y), hy, rfl⟩

/-- `x ∈ B^k` iff `x` represents `0` on page `r = r₀ + k`, for any name `r` of that page. -/
theorem mem_boundariesSubmodule_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (r : ℤ) (hk : r = r₀ + k) (x : (E.page r₀ le_rfl).X pq) :
    x ∈ E.boundariesSubmodule pq k ↔ (x, 0) ∈ E.pageRel pq k r₀ r le_rfl hk := by
  subst hk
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

/-- An element of `Z^k` survives to page `r = r₀ + k`. -/
theorem exists_mem_pageRel_of_mem_cyclesSubmodule (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (pq : κ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k) (x : (E.page r₀ le_rfl).X pq)
    (hx : x ∈ E.cyclesSubmodule pq k) : ∃ y, (x, y) ∈ E.pageRel pq k r₀ r le_rfl hk :=
  (mem_cyclesSubmodule_iff E pq k r hk x).1 hx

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

/-- Davis–Kirk's collapse at `E^r`, with the usual `=` read as the canonical
identification: on every page `r₀ + k ≥ r`, the subquotient `Z^k/B^k` of the first page that is
`E^{r₀+k}` is the subquotient `Z^∞/B^∞` that is `E^∞`, that is `Z^k = Z^∞` and `B^k = B^∞`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 243.
See more: Rognes, Spectral Sequences, Definition 1.2.1; Beaudry–Campbell, A guide for computing stable
homotopy groups, arXiv:1801.07530; Löh, Group Cohomology & Bounded Cohomology, Definition 1.10.3. -/
def PrintedCollapsesAt (E : SpectralSequence (ModuleCat.{v} R) c r₀) (r : ℤ) : Prop :=
  ∀ (pq : κ) (k : ℕ), r ≤ r₀ + k →
    E.cyclesSubmodule pq k = E.infCycles pq ∧ E.boundariesSubmodule pq k = E.supBoundaries pq

/-- A spectral sequence of modules collapses at `E^r` (all differentials on pages `≥ r` vanish)
iff for every `pq` and every `k` with `r ≤ r₀ + k`, `Z^k = Z^∞` and `B^k = B^∞`: the module's
collapse is Davis–Kirk's, with `E^r = E^∞` read as the canonical identification. -/
theorem collapsesAt_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀) (r : ℤ) :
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

/-- The module's collapse is Davis–Kirk's collapse, read as in `PrintedCollapsesAt`. -/
theorem collapsesAt_iff_printedCollapsesAt (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (r : ℤ) : E.CollapsesAt r ↔ PrintedCollapsesAt E r :=
  collapsesAt_iff E r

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

/-- A spectral sequence of modules collapses at `E^r` iff on every page `r₀ + k ≥ r` the map
`E^{r₀+k}_{pq} → E^∞_{pq}` is defined and is an isomorphism. -/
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

/-- Page `r₀ + k + n` is a page of the spectral sequence. -/
theorem le_page (r₀ : ℤ) (k n : ℕ) : r₀ ≤ r₀ + k + n := by omega

/-- Vanishing of the differentials out of `pq` from page `r₀ + k` on gives it from page
`r₀ + k + n` on. -/
theorem d_next_eq_zero_shift (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (n : ℕ) :
    ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k + n ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0 :=
  fun s hs h' => h s hs (by omega)

/-- The pages `E^{r₀+k+n}_{pq}`, `n ≥ 0`, joined by the edge epimorphisms `E^r ↠ E^{r+1}`, when
the differentials out of `pq` vanish on every page `≥ r₀ + k`. -/
def edgeEpiDiagram (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0) :
    ℕ ⥤ ModuleCat.{v} R :=
  Functor.ofSequence (X := fun n : ℕ => (E.page (r₀ + k + n) (le_page r₀ k n)).X pq) fun n =>
    E.edgeEpi (r := r₀ + k + n) (le_page r₀ k n) pq
      (d_next_eq_zero_shift E pq k h n _ _ le_rfl) ≫
      (E.pageXIsoOfEq pq (r₀ + k + n + 1) (r₀ + k + (n + 1 : ℕ)) (by push_cast; ring)
        (by omega)).hom

/-- The edge epimorphism `E^r ↠ E^{r+1}` followed by `E^{r+1} → E^∞` is `E^r → E^∞`, with
page `r + 1` under any name `r'`. -/
theorem edgeEpi_comp_pageToEInfty_succ (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (r r' : ℤ) (hk : r = r₀ + k) (hk' : r' = r₀ + (k + 1 : ℕ)) (hrr' : r + 1 = r')
    (h : ∀ (s : ℤ) (hs : r₀ ≤ s), r ≤ s → (E.page s hs).d pq ((c s).next pq) = 0)
    (h' : ∀ (s : ℤ) (hs : r₀ ≤ s), r' ≤ s → (E.page s hs).d pq ((c s).next pq) = 0) :
    E.edgeEpi (r := r) (by omega) pq (h r (by omega) le_rfl) ≫
      (E.pageXIsoOfEq pq (r + 1) r' hrr' (by omega)).hom ≫ E.pageToEInfty pq (k + 1) r' hk' h' =
      E.pageToEInfty pq k r hk h := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  obtain ⟨x, hx⟩ := exists_mem_pageRel_of_snd E pq k r₀ r le_rfl hk y
  have hxinf : x ∈ E.infCycles pq := by
    subst hk
    exact cyclesSubmodule_le_infCycles E pq k (fun s hs h'' => h s hs h'') ⟨(x, y), hx, rfl⟩
  have hx' := (mem_pageRel_add_one_iff E pq k r₀ r' r le_rfl hk' hk x _).2
    ⟨y, hx, mem_nextPageRel_edgeEpi_apply E (r := r) (by omega) pq (h r _ le_rfl) r' hrr' y⟩
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [pageToEInfty_apply E pq (k + 1) r' hk' h' x _ hx' hxinf,
    pageToEInfty_apply E pq k r hk h x y hx hxinf]

/-- The maps `E^{r₀+k+n}_{pq} → E^∞_{pq}`, as a cocone on the pages joined by the edge
epimorphisms. -/
def pageToEInftyCocone (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0) :
    Cocone (edgeEpiDiagram E pq k h) where
  pt := E.eInfty pq
  ι := NatTrans.ofSequence
    (fun n => E.pageToEInfty pq (k + n) (r₀ + k + n) (by push_cast; ring)
      (d_next_eq_zero_shift E pq k h n))
    (fun n => by
      simp only [edgeEpiDiagram, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (Category.assoc _ _ _).trans ((edgeEpi_comp_pageToEInfty_succ E pq (k + n)
        (r₀ + k + n) (r₀ + k + (n + 1 : ℕ)) (by push_cast; ring) (by push_cast; ring)
        (by push_cast; ring) (d_next_eq_zero_shift E pq k h n)
        (d_next_eq_zero_shift E pq k h (n + 1))).trans (Category.comp_id _).symm))

/-- The maps of `pageToEInftyCocone` are the maps `pageToEInfty`. -/
theorem pageToEInftyCocone_ι_app (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (n : ℕ) :
    (pageToEInftyCocone E pq k h).ι.app n = E.pageToEInfty pq (k + n) (r₀ + k + n)
      (by push_cast; ring) (d_next_eq_zero_shift E pq k h n) :=
  rfl

/-- In a cocone on the pages, an element `x` of the first page surviving to `y₀ ∈ E^{r₀+k}` and
to `y ∈ E^{r₀+k+n}` has `y₀` and `y` sent to the same element. -/
theorem cocone_ι_app_zero_eq (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (s : Cocone (edgeEpiDiagram E pq k h)) (x : (E.page r₀ le_rfl).X pq)
    (y₀ : (E.page (r₀ + k + (0 : ℕ)) (le_page r₀ k 0)).X pq)
    (h₀ : (x, y₀) ∈ E.pageRel pq (k + 0) r₀ (r₀ + k + (0 : ℕ)) le_rfl (by push_cast; ring))
    (n : ℕ) (y : (E.page (r₀ + k + n) (le_page r₀ k n)).X pq)
    (hy : (x, y) ∈ E.pageRel pq (k + n) r₀ (r₀ + k + n) le_rfl (by push_cast; ring)) :
    (s.ι.app 0).hom y₀ = (s.ι.app n).hom y := by
  induction n with
  | zero =>
    rw [eq_of_mem_pageRel E pq (k + 0) r₀ _ le_rfl _ x y₀ y h₀ hy]
  | succ n ih =>
    obtain ⟨y', hy', -⟩ := (mem_pageRel_add_one_iff E pq (k + n) r₀ (r₀ + k + (n + 1 : ℕ))
      (r₀ + k + n) le_rfl (by push_cast; ring) (by push_cast; ring) x y).1 hy
    have hz := (mem_pageRel_add_one_iff E pq (k + n) r₀ (r₀ + k + (n + 1 : ℕ))
      (r₀ + k + n) le_rfl (by push_cast; ring) (by push_cast; ring) x _).2
      ⟨y', hy', mem_nextPageRel_edgeEpi_apply E (r := r₀ + k + n) (le_page r₀ k n) pq
        (d_next_eq_zero_shift E pq k h n _ _ le_rfl) (r₀ + k + (n + 1 : ℕ))
        (by push_cast; ring) y'⟩
    rw [eq_of_mem_pageRel E pq (k + n + 1) r₀ _ le_rfl _ x y _ hy hz, ih y' hy',
      ← s.w (homOfLE (Nat.le_add_right n 1))]
    simp only [edgeEpiDiagram, Functor.ofSequence_map_homOfLE_succ]
    rfl

/-- The map `E^{r₀+k}_{pq} → E^∞_{pq}` is surjective. -/
theorem pageToEInftyCocone_ι_app_zero_surjective (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0) :
    Function.Surjective ((pageToEInftyCocone E pq k h).ι.app 0).hom := by
  intro a
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective ((E.supBoundaries pq).comap (E.infCycles pq).subtype) a
  obtain ⟨y, hy⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E pq (k + 0) (r₀ + k + (0 : ℕ))
    (by push_cast; ring) x.1 ((Submodule.mem_iInf _).1 x.2 (k + 0))
  exact ⟨y, pageToEInfty_apply E pq (k + 0) (r₀ + k + (0 : ℕ)) (by push_cast; ring)
    (d_next_eq_zero_shift E pq k h 0) x.1 y hy x.2⟩

/-- An element of `E^{r₀+k}_{pq}` sent to `0` in `E^∞_{pq}` is sent to `0` by any cocone on the
pages. -/
theorem ker_le_ker_cocone_ι_app_zero (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (s : Cocone (edgeEpiDiagram E pq k h)) :
    LinearMap.ker ((pageToEInftyCocone E pq k h).ι.app 0).hom ≤
      LinearMap.ker (s.ι.app 0).hom := by
  intro y hy
  rw [LinearMap.mem_ker] at hy ⊢
  obtain ⟨x, hx⟩ := exists_mem_pageRel_of_snd E pq (k + 0) r₀ (r₀ + k + (0 : ℕ)) le_rfl
    (by push_cast; ring) y
  have hxinf : x ∈ E.infCycles pq :=
    cyclesSubmodule_le_infCycles E pq (k + 0) (fun s hs h' => h s hs (by omega))
      ((mem_cyclesSubmodule_iff E pq (k + 0) (r₀ + k + (0 : ℕ)) (by push_cast; ring) x).2
        ⟨y, hx⟩)
  have e := pageToEInfty_apply E pq (k + 0) (r₀ + k + (0 : ℕ)) (by push_cast; ring)
    (d_next_eq_zero_shift E pq k h 0) x y hx hxinf
  have hy' : (Submodule.Quotient.mk ⟨x, hxinf⟩ :
      E.infCycles pq ⧸ (E.supBoundaries pq).comap (E.infCycles pq).subtype) = 0 := by
    rw [← e]
    exact hy
  have hB' := (Submodule.Quotient.mk_eq_zero
    ((E.supBoundaries pq).comap (E.infCycles pq).subtype)).1 hy'
  have hB : x ∈ E.supBoundaries pq := hB'
  obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed _
    (boundariesSubmodule_mono E pq).directed_le).1 hB
  have hj' := boundariesSubmodule_mono E pq (Nat.le_add_left j k) hj
  rw [mem_boundariesSubmodule_iff E pq (k + j) (r₀ + k + j) (by push_cast; ring)] at hj'
  rw [cocone_ι_app_zero_eq E pq k h s x y hx j 0 hj']
  exact (s.ι.app j).hom.map_zero

/-- The map out of `E^∞_{pq}` to the vertex of a cocone on the pages. -/
def coconeDesc (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (s : Cocone (edgeEpiDiagram E pq k h)) : (pageToEInftyCocone E pq k h).pt ⟶ s.pt :=
  ModuleCat.ofHom (((LinearMap.ker ((pageToEInftyCocone E pq k h).ι.app 0).hom).liftQ
      (s.ι.app 0).hom (ker_le_ker_cocone_ι_app_zero E pq k h s)) ∘ₗ
    (LinearMap.quotKerEquivOfSurjective _
      (pageToEInftyCocone_ι_app_zero_surjective E pq k h)).symm.toLinearMap)

/-- `coconeDesc` sends the image of `y₀ ∈ E^{r₀+k}_{pq}` in `E^∞_{pq}` to the image of `y₀`. -/
theorem coconeDesc_apply (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (s : Cocone (edgeEpiDiagram E pq k h))
    (y₀ : (E.page (r₀ + k + (0 : ℕ)) (le_page r₀ k 0)).X pq) :
    (coconeDesc E pq k h s).hom (((pageToEInftyCocone E pq k h).ι.app 0).hom y₀) =
      (s.ι.app 0).hom y₀ := by
  have e : (LinearMap.quotKerEquivOfSurjective _
      (pageToEInftyCocone_ι_app_zero_surjective E pq k h)).symm
      (((pageToEInftyCocone E pq k h).ι.app 0).hom y₀) = Submodule.Quotient.mk y₀ :=
    (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _
      (pageToEInftyCocone_ι_app_zero_surjective E pq k h) y₀).symm
  change ((LinearMap.ker ((pageToEInftyCocone E pq k h).ι.app 0).hom).liftQ (s.ι.app 0).hom
    (ker_le_ker_cocone_ι_app_zero E pq k h s)) ((LinearMap.quotKerEquivOfSurjective _
      (pageToEInftyCocone_ι_app_zero_surjective E pq k h)).symm
      (((pageToEInftyCocone E pq k h).ι.app 0).hom y₀)) = _
  rw [e]
  rfl

/-- `coconeDesc` commutes with the maps from the pages. -/
theorem coconeDesc_fac (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (s : Cocone (edgeEpiDiagram E pq k h)) (n : ℕ) :
    (pageToEInftyCocone E pq k h).ι.app n ≫ coconeDesc E pq k h s = s.ι.app n := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  obtain ⟨x, hx⟩ := exists_mem_pageRel_of_snd E pq (k + n) r₀ (r₀ + k + n) le_rfl
    (by push_cast; ring) y
  have hxinf : x ∈ E.infCycles pq :=
    cyclesSubmodule_le_infCycles E pq (k + n) (fun s hs h' => h s hs (by omega))
      ((mem_cyclesSubmodule_iff E pq (k + n) (r₀ + k + n) (by push_cast; ring) x).2 ⟨y, hx⟩)
  obtain ⟨y₀, hy₀⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E pq (k + 0)
    (r₀ + k + (0 : ℕ)) (by push_cast; ring) x ((Submodule.mem_iInf _).1 hxinf (k + 0))
  have e₁ : ((pageToEInftyCocone E pq k h).ι.app n).hom y =
      ((pageToEInftyCocone E pq k h).ι.app 0).hom y₀ :=
    (pageToEInfty_apply E pq (k + n) (r₀ + k + n) (by push_cast; ring)
      (d_next_eq_zero_shift E pq k h n) x y hx hxinf).trans
      (pageToEInfty_apply E pq (k + 0) (r₀ + k + (0 : ℕ)) (by push_cast; ring)
        (d_next_eq_zero_shift E pq k h 0) x y₀ hy₀ hxinf).symm
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, e₁, coconeDesc_apply,
    cocone_ι_app_zero_eq E pq k h s x y₀ hy₀ n y hx]

/-- When the differentials out of `pq` vanish on every page `≥ r₀ + k`, `E^∞_{pq}` with the maps
`pageToEInfty` is a colimit of the pages `E^r_{pq}`, `r ≥ r₀ + k`, along the edge
epimorphisms `edgeEpi`. -/
def isColimitPageToEInftyCocone (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0) :
    IsColimit (pageToEInftyCocone E pq k h) where
  desc := coconeDesc E pq k h
  fac := coconeDesc_fac E pq k h
  uniq s m hm := by
    have : Epi ((pageToEInftyCocone E pq k h).ι.app 0) :=
      (ModuleCat.epi_iff_surjective _).2 (pageToEInftyCocone_ι_app_zero_surjective E pq k h)
    exact (cancel_epi ((pageToEInftyCocone E pq k h).ι.app 0)).1
      ((hm 0).trans (coconeDesc_fac E pq k h s 0).symm)

/-- Davis–Kirk's `E^∞_{pq}`: the colimit of the pages `E^r_{pq}`, `r → ∞`, along the surjections
`E^r ↠ E^{r+1}` that exist once the differentials out of `pq` vanish (here from page `r₀ + k`
on).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.5.
See more: Stacks Project, Tag 011M. -/
def printedEInfty (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0) :
    ModuleCat.{v} R :=
  colimit (edgeEpiDiagram E pq k h)

/-- The module's `E^∞_{pq}` is Davis–Kirk's colimit of the pages. -/
def eInftyIsoPrintedEInfty (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0) :
    E.eInfty pq ≅ printedEInfty E pq k h :=
  (isColimitPageToEInftyCocone E pq k h).coconePointUniqueUpToIso (colimit.isColimit _)

/-- Under `eInftyIsoPrintedEInfty`, the map `pageToEInfty` from page `r₀ + k + n` is the
colimit's map from that page. -/
theorem pageToEInfty_comp_eInftyIsoPrintedEInfty_hom
    (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r₀ + k ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (n : ℕ) :
    E.pageToEInfty pq (k + n) (r₀ + k + n) (by push_cast; ring)
        (fun s hs h' => h s hs (by omega)) ≫ (eInftyIsoPrintedEInfty E pq k h).hom =
      colimit.ι (edgeEpiDiagram E pq k h) n :=
  (isColimitPageToEInftyCocone E pq k h).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit _) n

/-- The vanishing of the differentials out of `(p, q)` from page `r₁` on, as the field
`eventually_d_eq_zero` of `ConvergesTo` words it, gives the vanishing from any page
`r₀ + k ≥ r₁` on in the form that `pageToEInfty` asks. -/
theorem homological_d_next_eq_zero (E : HomologicalSpectralSequence (ModuleCat.{v} R) r₀)
    (p q r₁ : ℤ)
    (hr₁ : ∀ (r : ℤ) (hr : r₀ ≤ r), r₁ ≤ r → (E.page r hr).d (p, q) (p - r, q + r - 1) = 0)
    (k : ℕ) (hk : r₁ ≤ r₀ + k) (r' : ℤ) (hr' : r₀ ≤ r') (hle : r₀ + k ≤ r') :
    (E.page r' hr').d (p, q) ((ComplexShape.up' ((-r', r' - 1) : ℤ × ℤ)).next (p, q)) = 0 := by
  rw [ComplexShape.next_eq' _ (show ((p, q) + (-r', r' - 1) : ℤ × ℤ) = (p - r', q + r' - 1) from
    _root_.Prod.ext (show p + -r' = p - r' by ring) (show q + (r' - 1) = q + r' - 1 by ring))]
  exact hr₁ r' hr' (hk.trans hle)

/-- Under `eventually_d_eq_zero` at `(p, q)` from page `r₁` on, `E^∞_{p,q}` with the maps
`pageToEInfty` is the colimit of the pages `E^r_{p,q}`, `r ≥ r₀ + k ≥ r₁`, along the edge
epimorphisms `edgeEpi`: Davis–Kirk's `E^∞ = colim_r E^r`. -/
def isColimitOfEventuallyDEqZero (E : HomologicalSpectralSequence (ModuleCat.{v} R) r₀)
    (p q r₁ : ℤ)
    (hr₁ : ∀ (r : ℤ) (hr : r₀ ≤ r), r₁ ≤ r → (E.page r hr).d (p, q) (p - r, q + r - 1) = 0)
    (k : ℕ) (hk : r₁ ≤ r₀ + k) :
    IsColimit (pageToEInftyCocone E (p, q) k (homological_d_next_eq_zero E p q r₁ hr₁ k hk)) :=
  isColimitPageToEInftyCocone E (p, q) k _

/-- If `E ⇒ A`, then for each `(p, q)` there is `r₁` (the one of `eventually_d_eq_zero`) such
that from every page `r₀ + k ≥ r₁` on, `E^∞_{p,q}` with the maps `pageToEInfty` is the colimit
of the pages along the edge epimorphisms. -/
theorem exists_isColimit_of_convergesTo {A : ℤ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] {E : HomologicalSpectralSequence (ModuleCat.{v} R) r₀}
    (hE : E.ConvergesTo A) (p q : ℤ) :
    ∃ (r₁ : ℤ) (hr₁ : ∀ (r : ℤ) (hr : r₀ ≤ r), r₁ ≤ r →
        (E.page r hr).d (p, q) (p - r, q + r - 1) = 0),
      ∀ (k : ℕ) (hk : r₁ ≤ r₀ + k), Nonempty (IsColimit
        (pageToEInftyCocone E (p, q) k (homological_d_next_eq_zero E p q r₁ hr₁ k hk))) := by
  obtain ⟨r₁, hr₁⟩ := hE.eventually_d_eq_zero p q
  exact ⟨r₁, hr₁, fun k hk => ⟨isColimitOfEventuallyDEqZero E p q r₁ hr₁ k hk⟩⟩

/-- `relComp ρ σ` relates `x` to `z` when some `y` has `(x, y) ∈ ρ` and `(y, z) ∈ σ`: the
relation `ρ` is applied first. Mac Lane writes the same composite in functional order, `σ ρ`. -/
theorem mem_relComp_iff {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (ρ : Submodule R (M × N))
    (σ : Submodule R (N × P)) (x : M) (z : P) :
    (x, z) ∈ Submodule.relComp ρ σ ↔ ∃ y, (x, y) ∈ ρ ∧ (y, z) ∈ σ :=
  Iff.rfl

/-- On graphs of linear maps, `relComp` is the graph of the composite `g ∘ f`: first `f`, then
`g`. -/
theorem relComp_graph {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Submodule.relComp (LinearMap.graph f) (LinearMap.graph g) = LinearMap.graph (g ∘ₗ f) := by
  ext ⟨x, z⟩
  rw [mem_relComp_iff, LinearMap.mem_graph_iff]
  constructor
  · rintro ⟨y, hy, hz⟩
    rw [LinearMap.mem_graph_iff] at hy hz
    change y = f x at hy
    change z = g y at hz
    rw [hz, hy]
    rfl
  · intro h
    exact ⟨f x, (LinearMap.mem_graph_iff f (x, f x)).2 rfl,
      (LinearMap.mem_graph_iff g (f x, z)).2 h⟩

/-- `pageRel` over `k + 1` pages is the composite of `pageRel` over `k` pages, then one step
`nextPageRel`: the survival relation is built page by page, the last step applied last. -/
theorem pageRel_succ_eq_relComp (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) (k : ℕ)
    (r r' r'' : ℤ) (h₁ : r₀ ≤ r) (h₂ : r' = r + (k + 1 : ℕ)) (h₃ : r'' = r + k) :
    E.pageRel pq (k + 1) r r' h₁ h₂ = Submodule.relComp (E.pageRel pq k r r'' h₁ h₃)
      (E.nextPageRel pq r'' r' (by rw [h₂, h₃]; push_cast; ring)
        (h₃ ▸ le_add_of_le_of_nonneg h₁ (Nat.cast_nonneg _))) := by
  ext ⟨x, z⟩
  exact mem_pageRel_add_one_iff E pq k r r' r'' h₁ h₂ h₃ x z

/-- `Z^0 = E^{r₀}`: every element survives to its own page. -/
theorem cyclesSubmodule_zero (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) :
    E.cyclesSubmodule pq 0 = ⊤ :=
  eq_top_iff.2 fun x _ => (mem_cyclesSubmodule_iff E pq 0 r₀ (by simp) x).2
    ⟨x, (mem_pageRel_zero_self_iff E pq r₀ le_rfl (by simp) x x).2 rfl⟩

/-- `B^0 = 0`: only `0` represents `0` on the first page. -/
theorem boundariesSubmodule_zero (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) :
    E.boundariesSubmodule pq 0 = ⊥ :=
  eq_bot_iff.2 fun x hx => (Submodule.mem_bot R).2
    ((mem_pageRel_zero_self_iff E pq r₀ le_rfl (by simp) x 0).1
      ((mem_boundariesSubmodule_iff E pq 0 r₀ (by simp) x).1 hx))

/-- The cycles `Z^k` decrease with `k`. -/
theorem cyclesSubmodule_antitone (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) :
    Antitone fun n => E.cyclesSubmodule pq n :=
  antitone_nat_of_succ_le fun n => map_fst_pageRel_succ_le E pq n r₀ _ _ le_rfl rfl rfl

/-- `B^k ⊆ Z^j` for all `k` and `j`. -/
theorem boundariesSubmodule_le_cyclesSubmodule (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (pq : κ) (k j : ℕ) : E.boundariesSubmodule pq k ≤ E.cyclesSubmodule pq j := by
  have hB : ∀ n, E.boundariesSubmodule pq n ≤ E.cyclesSubmodule pq n :=
    fun n x hx => ⟨(x, 0), hx, rfl⟩
  exact (boundariesSubmodule_mono E pq (le_max_left k j)).trans
    ((hB _).trans (cyclesSubmodule_antitone E pq (le_max_right k j)))

/-- An element `y` of page `r` survives one more page iff `d^r y = 0`. -/
theorem exists_mem_nextPageRel_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r) (y : (E.page r hr).X pq) :
    (∃ z, (y, z) ∈ E.nextPageRel pq r r' hrr' hr) ↔
      ((E.page r hr).d pq ((c r).next pq)).hom y = 0 := by
  rw [← mem_range_iCycles_iff]
  constructor
  · rintro ⟨z, w, hw⟩
    exact ⟨w, congrArg _root_.Prod.fst hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, w, _root_.Prod.ext hw rfl⟩

/-- An element `y` of page `r` represents `0` on page `r + 1` iff it lies in the image of the
differential `d^r` into `pq`. -/
theorem mem_nextPageRel_zero_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r) (y : (E.page r hr).X pq) :
    (y, 0) ∈ E.nextPageRel pq r r' hrr' hr ↔
      y ∈ LinearMap.range ((E.page r hr).d ((c r).prev pq) pq).hom := by
  subst hrr'
  constructor
  · rintro ⟨w, hw⟩
    have e₁ : ((E.page r hr).iCycles pq).hom w = y := congrArg _root_.Prod.fst hw
    have e₂ : ((E.page r hr).homologyπ pq ≫ (E.iso r (r + 1) pq rfl hr).hom).hom w = 0 :=
      congrArg _root_.Prod.snd hw
    have e₃ : ((E.page r hr).homologyπ pq).hom w = 0 := by
      refine (ModuleCat.mono_iff_injective (E.iso r (r + 1) pq rfl hr).hom).1 inferInstance ?_
      rw [map_zero]
      exact e₂
    have e₄ : ((E.page r hr).pOpcycles pq).hom y = 0 := by
      rw [← e₁, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ← HomologicalComplex.homology_π_ι, ModuleCat.hom_comp, LinearMap.comp_apply, e₃,
        map_zero]
    exact ((E.page r hr).sc pq).moduleCat_pOpcycles_eq_zero_iff y |>.1 e₄
  · rintro ⟨u, rfl⟩
    have h₁ : ((E.page r hr).iCycles pq).hom (((E.page r hr).toCycles _ pq).hom u) =
        ((E.page r hr).d _ pq).hom u := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i]
    have h₂ : ((E.page r hr).homologyπ pq ≫ (E.iso r (r + 1) pq rfl hr).hom).hom
        (((E.page r hr).toCycles _ pq).hom u) = 0 := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        HomologicalComplex.toCycles_comp_homologyπ_assoc]
      simp
    exact ⟨((E.page r hr).toCycles _ pq).hom u, _root_.Prod.ext h₁ h₂⟩

/-- `x ∈ Z^{k+1}` iff `x` survives to some `y` on page `r₀ + k` with `d^{r₀+k} y = 0`. -/
theorem mem_cyclesSubmodule_succ_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (x : (E.page r₀ le_rfl).X pq) :
    x ∈ E.cyclesSubmodule pq (k + 1) ↔
      ∃ y : (E.page (r₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).X pq,
        (x, y) ∈ E.pageRel pq k r₀ (r₀ + k) le_rfl rfl ∧
        ((E.page (r₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).d pq
          ((c (r₀ + k)).next pq)).hom y = 0 := by
  rw [mem_cyclesSubmodule_iff E pq (k + 1) (r₀ + (k + 1 : ℕ)) rfl]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, hxy, hyz⟩ :=
      (mem_pageRel_add_one_iff E pq k r₀ _ (r₀ + k) le_rfl rfl rfl x z).1 hz
    exact ⟨y, hxy, (exists_mem_nextPageRel_iff E pq _ _ _ _ y).1 ⟨z, hyz⟩⟩
  · rintro ⟨y, hxy, hy⟩
    obtain ⟨z, hz⟩ :=
      (exists_mem_nextPageRel_iff E pq (r₀ + k) (r₀ + (k + 1 : ℕ)) (by push_cast; ring) _ y).2 hy
    exact ⟨z, (mem_pageRel_add_one_iff E pq k r₀ _ (r₀ + k) le_rfl rfl rfl x z).2 ⟨y, hxy, hz⟩⟩

/-- `x ∈ B^{k+1}` iff `x` survives to some `y` on page `r₀ + k` in the image of `d^{r₀+k}`. -/
theorem mem_boundariesSubmodule_succ_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (pq : κ) (k : ℕ) (x : (E.page r₀ le_rfl).X pq) :
    x ∈ E.boundariesSubmodule pq (k + 1) ↔
      ∃ y : (E.page (r₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).X pq,
        (x, y) ∈ E.pageRel pq k r₀ (r₀ + k) le_rfl rfl ∧
        y ∈ LinearMap.range ((E.page (r₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).d
          ((c (r₀ + k)).prev pq) pq).hom := by
  rw [mem_boundariesSubmodule_iff E pq (k + 1) (r₀ + (k + 1 : ℕ)) rfl,
    mem_pageRel_add_one_iff E pq k r₀ _ (r₀ + k) le_rfl rfl rfl x 0]
  constructor
  · rintro ⟨y, hxy, hy⟩
    exact ⟨y, hxy, (mem_nextPageRel_zero_iff E pq _ _ _ _ y).1 hy⟩
  · rintro ⟨y, hxy, hy⟩
    exact ⟨y, hxy, (mem_nextPageRel_zero_iff E pq _ _ _ _ y).2 hy⟩

/-- Under `Z^k/B^k ≅ E^{r₀+k}`, the class of `x ∈ Z^k` is killed by `d^{r₀+k}` iff
`x ∈ Z^{k+1}`: the kernel of `d^{r₀+k}` is `Z^{k+1}/B^k` (the printed case is `r₀ = 1`,
`k = r - 1`). -/
theorem cyclesQuotEquiv_mk_mem_ker_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (k : ℕ) (x : (E.pageRel pq k r₀ (r₀ + k) le_rfl rfl).map (LinearMap.fst R _ _)) :
    ((E.page (r₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).d pq
        ((c (r₀ + k)).next pq)).hom
      (E.cyclesQuotEquiv pq k (r₀ + k) rfl (Submodule.Quotient.mk x)) = 0 ↔
      x.1 ∈ E.cyclesSubmodule pq (k + 1) := by
  obtain ⟨y, hy⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E pq k _ rfl x.1 x.2
  rw [cyclesQuotEquiv_mk E pq k _ rfl x y hy, mem_cyclesSubmodule_succ_iff]
  constructor
  · intro h
    exact ⟨y, hy, h⟩
  · rintro ⟨y', hy', h⟩
    rwa [eq_of_mem_pageRel E pq k r₀ _ le_rfl rfl x.1 y y' hy hy']

/-- Under `Z^k/B^k ≅ E^{r₀+k}`, the class of `x ∈ Z^k` is in the image of `d^{r₀+k}` iff
`x ∈ B^{k+1}`: the image of `d^{r₀+k}` is `B^{k+1}/B^k`. -/
theorem cyclesQuotEquiv_mk_mem_range_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (pq : κ) (k : ℕ) (x : (E.pageRel pq k r₀ (r₀ + k) le_rfl rfl).map (LinearMap.fst R _ _)) :
    E.cyclesQuotEquiv pq k (r₀ + k) rfl (Submodule.Quotient.mk x) ∈
        LinearMap.range ((E.page (r₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).d
          ((c (r₀ + k)).prev pq) pq).hom ↔
      x.1 ∈ E.boundariesSubmodule pq (k + 1) := by
  obtain ⟨y, hy⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E pq k _ rfl x.1 x.2
  rw [cyclesQuotEquiv_mk E pq k _ rfl x y hy, mem_boundariesSubmodule_succ_iff]
  constructor
  · intro h
    exact ⟨y, hy, h⟩
  · rintro ⟨y', hy', h⟩
    rwa [eq_of_mem_pageRel E pq k r₀ _ le_rfl rfl x.1 y y' hy hy']

/-- `x ∈ B^∞` iff `x ∈ B^k` for some `k`; `B^∞` lives in the first page `E^{r₀}`. -/
theorem mem_supBoundaries_iff (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (x : (E.page r₀ le_rfl).X pq) :
    x ∈ E.supBoundaries pq ↔ ∃ k, x ∈ E.boundariesSubmodule pq k :=
  Submodule.mem_iSup_of_directed _ (boundariesSubmodule_mono E pq).directed_le

/-- `B^∞ ⊆ Z^∞`. -/
theorem supBoundaries_le_infCycles (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) :
    E.supBoundaries pq ≤ E.infCycles pq :=
  iSup_le fun k => le_iInf fun j => boundariesSubmodule_le_cyclesSubmodule E pq k j

/-- The submodule by which `eInfty` divides `Z^∞` is `B^∞` itself, so `eInfty` is the literal
`Z^∞/B^∞` formed inside `E^{r₀}`. -/
theorem map_comap_supBoundaries (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ) :
    ((E.supBoundaries pq).comap (E.infCycles pq).subtype).map (E.infCycles pq).subtype =
      E.supBoundaries pq := by
  rw [Submodule.map_comap_subtype, inf_eq_right.2 (supBoundaries_le_infCycles E pq)]

/-- The one-step edge map `E^{r+1} → E^r` is a monomorphism. -/
theorem mono_edgeMono (E : SpectralSequence C c r₀) {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    (h : (E.page r hr).d ((c r).prev pq) pq = 0) : Mono (E.edgeMono hr pq h) := by
  unfold SpectralSequence.edgeMono
  infer_instance

/-- The one-step edge map `E^r → E^{r+1}` is an epimorphism. -/
theorem epi_edgeEpi (E : SpectralSequence C c r₀) {r : ℤ} (hr : r₀ ≤ r) (pq : κ)
    (h : (E.page r hr).d pq ((c r).next pq) = 0) : Epi (E.edgeEpi hr pq h) := by
  unfold SpectralSequence.edgeEpi
  infer_instance

/-- Homological first quadrant: for `r ≥ 1` every differential out of a fibre term `E^r_{0,q}`
is zero, so the edge epimorphism at `(0, q)` is defined. -/
theorem homological_d_from_fibre_eq_zero {E : HomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (h1 : 1 ≤ r) (q : ℤ) (ij : ℤ × ℤ) :
    (E.page r).d (0, q) ij = 0 := by
  by_cases hij : (ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)).Rel (0, q) ij
  · refine (hE r hr ij (Or.inl ?_)).eq_of_tgt _ _
    have h := congrArg _root_.Prod.fst (show ((0, q) + (-r, r - 1) : ℤ × ℤ) = ij from hij)
    change 0 + -r = ij.1 at h
    omega
  · exact (E.page r).shape _ _ hij

/-- Homological first quadrant: for `r ≥ 1` the fibre edge map `E^r_{0,q} ↠ E^{r+1}_{0,q}` is
defined and is an epimorphism. -/
theorem homological_fibre_edge_epi {E : HomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (h1 : 1 ≤ r) (q : ℤ) :
    Epi (E.edgeEpi hr (0, q) (homological_d_from_fibre_eq_zero hE r hr h1 q _)) :=
  epi_edgeEpi E hr (0, q) _

/-- Homological first quadrant: for `r ≥ 2` every differential into a base term `E^r_{p,0}` is
zero, so the edge monomorphism at `(p, 0)` is defined. -/
theorem homological_d_to_base_eq_zero {E : HomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (h2 : 2 ≤ r) (p : ℤ) (ij : ℤ × ℤ) :
    (E.page r).d ij (p, 0) = 0 := by
  by_cases hij : (ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)).Rel ij (p, 0)
  · refine (hE r hr ij (Or.inr ?_)).eq_of_src _ _
    have h := congrArg _root_.Prod.snd (show ij + (-r, r - 1) = (p, 0) from hij)
    change ij.2 + (r - 1) = 0 at h
    omega
  · exact (E.page r).shape _ _ hij

/-- Homological first quadrant: on a page `r ≥ p + 1` every differential out of the base term
`E^r_{p,0}` is zero (its target has negative first index). -/
theorem homological_d_from_base_eq_zero {E : HomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (p : ℤ) (hp : p + 1 ≤ r) (ij : ℤ × ℤ) :
    (E.page r).d (p, 0) ij = 0 := by
  by_cases hij : (ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)).Rel (p, 0) ij
  · refine (hE r hr ij (Or.inl ?_)).eq_of_tgt _ _
    have h := congrArg _root_.Prod.fst (show ((p, 0) + (-r, r - 1) : ℤ × ℤ) = ij from hij)
    change p + -r = ij.1 at h
    omega
  · exact (E.page r).shape _ _ hij

/-- Homological first quadrant: on every page `r = r₀ + k` with `r ≥ p + 1` and `r ≥ 2`,
`E^∞_{p,0} ≅ E^r_{p,0}`, the isomorphism being `eInftyToPage` with inverse `pageToEInfty`; with
`r₀ ≤ p + 1` and `p ≥ 1` this is the printed `E^∞_{p,0} = E^{p+1}_{p,0}`. -/
def homologicalBaseEInftyIso {E : HomologicalSpectralSequence (ModuleCat.{v} R) r₀}
    (hE : E.IsFirstQuadrant) (p : ℤ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k) (hp : p + 1 ≤ r)
    (h2 : 2 ≤ r) :
    E.eInfty (p, 0) ≅ (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X (p, 0) where
  hom := E.eInftyToPage (p, 0) k r hk fun r' hr' h' =>
    homological_d_to_base_eq_zero hE r' hr' (by omega) p _
  inv := E.pageToEInfty (p, 0) k r hk fun r' hr' h' =>
    homological_d_from_base_eq_zero hE r' hr' p (by omega) _
  hom_inv_id := eInftyToPage_comp_pageToEInfty E (p, 0) k r hk _ _
  inv_hom_id := pageToEInfty_comp_eInftyToPage E (p, 0) k r hk _ _

/-- If the differentials into `pq` vanish on every page, only `0` ever becomes a boundary:
`B^k = 0` for every `k`. -/
theorem boundariesSubmodule_eq_bot (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), (E.page r' hr').d ((c r').prev pq) pq = 0) (k : ℕ) :
    E.boundariesSubmodule pq k = ⊥ :=
  eq_bot_iff.2 ((le_iSup (fun j => E.boundariesSubmodule pq j) k).trans
    ((supBoundaries_le E pq 0 fun r' hr' _ => h r' hr').trans
      (boundariesSubmodule_zero E pq).le))

/-- If the differentials out of `pq` vanish on every page, every element of `E^{r₀}` survives to
every page: `Z^k = E^{r₀}` for every `k`. -/
theorem cyclesSubmodule_eq_top (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), (E.page r' hr').d pq ((c r').next pq) = 0) (k : ℕ) :
    E.cyclesSubmodule pq k = ⊤ :=
  eq_top_iff.2 ((cyclesSubmodule_zero E pq).ge.trans
    ((cyclesSubmodule_le_infCycles E pq 0 fun r' hr' _ => h r' hr').trans
      (iInf_le (fun j => E.cyclesSubmodule pq j) k)))

/-- Where no differential enters `pq`, survival is injective: two elements of `E^{r₀}` that
survive to the same element of page `r₀ + k` are equal. So there `pageRel` is the converse of the
graph of a monomorphism `E^{r₀+k} ↪ E^{r₀}` (the iterated edge monomorphism). -/
theorem eq_of_mem_pageRel_of_d_prev_eq_zero (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (pq : κ) (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), (E.page r' hr').d ((c r').prev pq) pq = 0)
    (k : ℕ) (x x' : (E.page r₀ le_rfl).X pq)
    (y : (E.page (r₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).X pq)
    (hx : (x, y) ∈ E.pageRel pq k r₀ (r₀ + k) le_rfl rfl)
    (hx' : (x', y) ∈ E.pageRel pq k r₀ (r₀ + k) le_rfl rfl) : x = x' := by
  have hsub := sub_mem hx hx'
  rw [Prod.mk_sub_mk, sub_self] at hsub
  have hB : x - x' ∈ E.boundariesSubmodule pq k :=
    (mem_boundariesSubmodule_iff E pq k (r₀ + k) rfl _).2 hsub
  rw [boundariesSubmodule_eq_bot E pq h k, Submodule.mem_bot] at hB
  exact sub_eq_zero.1 hB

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

/-- Cohomological first quadrant: for `r ≥ 2` every differential out of a base term
`E_r^{p,0}` is zero. -/
theorem cohomological_d_from_base_eq_zero {E : CohomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (h2 : 2 ≤ r) (p : ℤ) (ij : ℤ × ℤ) :
    (E.page r).d (p, 0) ij = 0 := by
  by_cases hij : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel (p, 0) ij
  · refine (hE r hr ij (Or.inr ?_)).eq_of_tgt _ _
    have h := congrArg _root_.Prod.snd (show ((p, 0) + (r, 1 - r) : ℤ × ℤ) = ij from hij)
    change 0 + (1 - r) = ij.2 at h
    omega
  · exact (E.page r).shape _ _ hij

/-- The cohomological transgression in the printed setting (first quadrant, pages from
`r₀ ≥ 2`): at the base `(n, 0)` every element of `E_{r₀}^{n,0}` survives to every page
(`e_B : E_{r₀}^{n,0} ↠ E_n^{n,0}` is defined everywhere), and at the fibre `(0, n - 1)` survival
is injective (`e_F : E_n^{0,n-1} ↪ E_{r₀}^{0,n-1}` is a monomorphism). So `transgression n k`,
which relates `z` to `x` when `z` survives to `y`, `x` survives to `w` and `d_n y = w`, is
`e_B⁻¹ d_n e_F⁻¹`, as printed. -/
theorem cohomological_transgression_edges
    {E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀} (hE : E.IsFirstQuadrant)
    (h2 : 2 ≤ r₀) (n : ℤ) (k : ℕ) :
    E.cyclesSubmodule (n, 0) k = ⊤ ∧ E.boundariesSubmodule (0, n - 1) k = ⊥ :=
  ⟨cyclesSubmodule_eq_top E (n, 0)
      (fun r' hr' => cohomological_d_from_base_eq_zero hE r' hr' (by omega) n _) k,
    boundariesSubmodule_eq_bot E (0, n - 1)
      (fun r' hr' => cohomological_d_to_fibre_eq_zero hE r' hr' (by omega) (n - 1) _) k⟩

/-- The homological transgression in the first quadrant, pages from `r₀ ≥ 2`: at the base
`(n, 0)` survival is injective (`e_B : E^n_{n,0} ↪ E^{r₀}_{n,0}` is a monomorphism) and at the
fibre `(0, n - 1)` every element survives to every page (`e_F : E^{r₀}_{0,n-1} ↠ E^n_{0,n-1}`
is defined everywhere). So `transgression n k` is `e_F⁻¹ d^n e_B⁻¹`. -/
theorem homological_transgression_edges
    {E : HomologicalSpectralSequence (ModuleCat.{v} R) r₀} (hE : E.IsFirstQuadrant)
    (h2 : 2 ≤ r₀) (n : ℤ) (k : ℕ) :
    E.boundariesSubmodule (n, 0) k = ⊥ ∧ E.cyclesSubmodule (0, n - 1) k = ⊤ :=
  ⟨boundariesSubmodule_eq_bot E (n, 0)
      (fun r' hr' => homological_d_to_base_eq_zero hE r' hr' (by omega) n _) k,
    cyclesSubmodule_eq_top E (0, n - 1)
      (fun r' hr' => homological_d_from_fibre_eq_zero hE r' hr' (by omega) (n - 1) _) k⟩

/-- Homological first quadrant: on a page `r ≥ q + 2` every differential into the fibre term
`E^r_{0,q}` is zero (its source has negative second index). -/
theorem homological_d_to_fibre_eq_zero {E : HomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (q : ℤ) (hq : q + 2 ≤ r) (ij : ℤ × ℤ) :
    (E.page r).d ij (0, q) = 0 := by
  by_cases hij : (ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)).Rel ij (0, q)
  · refine (hE r hr ij (Or.inr ?_)).eq_of_src _ _
    have h := congrArg _root_.Prod.snd (show ij + (-r, r - 1) = (0, q) from hij)
    change ij.2 + (r - 1) = q at h
    omega
  · exact (E.page r).shape _ _ hij

/-- Homological first quadrant: on every page `r = r₀ + k` with `r ≥ q + 2` and `r ≥ 1`,
`E^∞_{0,q} ≅ E^r_{0,q}` (`pageToEInfty` with inverse `eInftyToPage`): the printed
`E^{q+2}_{0,q} = E^∞_{0,q}` at the end of the fibre edge map. -/
def homologicalFibreEInftyIso {E : HomologicalSpectralSequence (ModuleCat.{v} R) r₀}
    (hE : E.IsFirstQuadrant) (q : ℤ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k) (hq : q + 2 ≤ r)
    (h1 : 1 ≤ r) :
    E.eInfty (0, q) ≅ (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X (0, q) where
  hom := E.eInftyToPage (0, q) k r hk fun r' hr' h' =>
    homological_d_to_fibre_eq_zero hE r' hr' q (by omega) _
  inv := E.pageToEInfty (0, q) k r hk fun r' hr' h' =>
    homological_d_from_fibre_eq_zero hE r' hr' (by omega) q _
  hom_inv_id := eInftyToPage_comp_pageToEInfty E (0, q) k r hk _ _
  inv_hom_id := pageToEInfty_comp_eInftyToPage E (0, q) k r hk _ _

/-- Cohomological first quadrant: on a page `r ≥ p + 1` every differential into the base term
`E_r^{p,0}` is zero (its source has negative first index). -/
theorem cohomological_d_to_base_eq_zero {E : CohomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (p : ℤ) (hp : p + 1 ≤ r) (ij : ℤ × ℤ) :
    (E.page r).d ij (p, 0) = 0 := by
  by_cases hij : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel ij (p, 0)
  · refine (hE r hr ij (Or.inl ?_)).eq_of_src _ _
    have h := congrArg _root_.Prod.fst (show ij + (r, 1 - r) = (p, 0) from hij)
    change ij.1 + r = p at h
    omega
  · exact (E.page r).shape _ _ hij

/-- Cohomological first quadrant: on a page `r ≥ q + 2` every differential out of the fibre
term `E_r^{0,q}` is zero (its target has negative second index). -/
theorem cohomological_d_from_fibre_eq_zero {E : CohomologicalSpectralSequence C r₀}
    (hE : E.IsFirstQuadrant) (r : ℤ) (hr : r₀ ≤ r) (q : ℤ) (hq : q + 2 ≤ r) (ij : ℤ × ℤ) :
    (E.page r).d (0, q) ij = 0 := by
  by_cases hij : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel (0, q) ij
  · refine (hE r hr ij (Or.inr ?_)).eq_of_tgt _ _
    have h := congrArg _root_.Prod.snd (show ((0, q) + (r, 1 - r) : ℤ × ℤ) = ij from hij)
    change q + (1 - r) = ij.2 at h
    omega
  · exact (E.page r).shape _ _ hij

/-- Cohomological first quadrant: on every page `r = r₀ + k` with `r ≥ p + 1` and `r ≥ 2`,
`E_∞^{p,0} ≅ E_r^{p,0}`: the printed `E_{p+1}^{p,0} = E_∞^{p,0}` at the end of the base edge
map `e_B : E_2^{p,0} ↠ E_{p+1}^{p,0}`. -/
def cohomologicalBaseEInftyIso {E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀}
    (hE : E.IsFirstQuadrant) (p : ℤ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k) (hp : p + 1 ≤ r)
    (h2 : 2 ≤ r) :
    E.eInfty (p, 0) ≅ (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X (p, 0) where
  hom := E.eInftyToPage (p, 0) k r hk fun r' hr' h' =>
    cohomological_d_to_base_eq_zero hE r' hr' p (by omega) _
  inv := E.pageToEInfty (p, 0) k r hk fun r' hr' h' =>
    cohomological_d_from_base_eq_zero hE r' hr' (by omega) p _
  hom_inv_id := eInftyToPage_comp_pageToEInfty E (p, 0) k r hk _ _
  inv_hom_id := pageToEInfty_comp_eInftyToPage E (p, 0) k r hk _ _

/-- Cohomological first quadrant: on every page `r = r₀ + k` with `r ≥ q + 2` and `r ≥ 1`,
`E_∞^{0,q} ≅ E_r^{0,q}`: the printed `E_∞^{0,q} = E_{q+2}^{0,q}` at the start of the fibre edge
map `e_F : E_{q+2}^{0,q} ↪ E_2^{0,q}`. -/
def cohomologicalFibreEInftyIso {E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀}
    (hE : E.IsFirstQuadrant) (q : ℤ) (k : ℕ) (r : ℤ) (hk : r = r₀ + k) (hq : q + 2 ≤ r)
    (h1 : 1 ≤ r) :
    E.eInfty (0, q) ≅ (E.page r (hk ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))).X (0, q) where
  hom := E.eInftyToPage (0, q) k r hk fun r' hr' h' =>
    cohomological_d_to_fibre_eq_zero hE r' hr' (by omega) q _
  inv := E.pageToEInfty (0, q) k r hk fun r' hr' h' =>
    cohomological_d_from_fibre_eq_zero hE r' hr' q (by omega) _
  hom_inv_id := eInftyToPage_comp_pageToEInfty E (0, q) k r hk _ _
  inv_hom_id := pageToEInfty_comp_eInftyToPage E (0, q) k r hk _ _

/-- The iterated edge monomorphism `E^{r+n}_{pq} ↪ E^r_{pq}`, when the differentials into `pq`
vanish on every page `≥ r`: the composite of the one-step maps `edgeMono` from page `r + n`
down to page `r`. With `pq = (p, 0)`, `r = 2` and `n = p - 1` in a first-quadrant homological
spectral sequence it is the printed `e_B : E^{p+1}_{p,0} → E^2_{p,0}` (up to `E^∞ = E^{p+1}`). -/
def iterEdgeMono (E : SpectralSequence C c r₀) (pq : κ) (r : ℤ) (hr : r₀ ≤ r)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d ((c r').prev pq) pq = 0) :
    (n : ℕ) → (E.page (r + n) (by omega)).X pq ⟶ (E.page r hr).X pq
  | 0 => (E.pageXIsoOfEq pq (r + (0 : ℕ)) r (by simp) (by omega)).hom
  | n + 1 =>
    (E.pageXIsoOfEq pq (r + (n + 1 : ℕ)) (r + n + 1) (by push_cast; ring) (by omega)).hom ≫
      E.edgeMono (r := r + n) (by omega) pq (h _ _ (by omega)) ≫ iterEdgeMono E pq r hr h n

/-- The iterated edge epimorphism `E^r_{pq} ↠ E^{r+n}_{pq}`, when the differentials out of `pq`
vanish on every page `≥ r`: the composite of the one-step maps `edgeEpi` from page `r` up to
page `r + n`. With `pq = (0, q)`, `r = 2` and `n = q` in a first-quadrant homological spectral
sequence it is the printed `e_F : E^2_{0,q} → E^{q+2}_{0,q}` (up to `E^{q+2} = E^∞`). -/
def iterEdgeEpi (E : SpectralSequence C c r₀) (pq : κ) (r : ℤ) (hr : r₀ ≤ r)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0) :
    (n : ℕ) → (E.page r hr).X pq ⟶ (E.page (r + n) (by omega)).X pq
  | 0 => (E.pageXIsoOfEq pq r (r + (0 : ℕ)) (by simp) hr).hom
  | n + 1 =>
    iterEdgeEpi E pq r hr h n ≫ E.edgeEpi (r := r + n) (by omega) pq (h _ _ (by omega)) ≫
      (E.pageXIsoOfEq pq (r + n + 1) (r + (n + 1 : ℕ)) (by push_cast; ring) (by omega)).hom

/-- The edge monomorphism, read on any name `r'` of page `r + 1`, sends `z` to a cycle of page
`r` of class `z`. -/
theorem edgeMono_mem_nextPageRel_apply (E : SpectralSequence (ModuleCat.{v} R) c r₀) {r : ℤ}
    (hr : r₀ ≤ r) (pq : κ) (h : (E.page r hr).d ((c r).prev pq) pq = 0) (r' : ℤ)
    (hrr' : r + 1 = r') (z : (E.page r' (hrr' ▸ Int.le_add_one hr)).X pq) :
    ((E.edgeMono hr pq h).hom ((E.pageXIsoOfEq pq r' (r + 1) hrr'.symm (by omega)).hom z), z) ∈
      E.nextPageRel pq r r' hrr' hr := by
  subst hrr'
  rw [pageXIsoOfEq_self_apply]
  refine LinearMap.mem_range.2 ⟨((E.page r hr).isoHomologyπ _ pq rfl h).inv.hom
    ((E.iso r (r + 1) pq rfl hr).inv.hom z), _root_.Prod.ext rfl ?_⟩
  show ((E.iso r (r + 1) pq rfl hr).inv ≫ ((E.page r hr).isoHomologyπ _ pq rfl h).inv ≫
    (E.page r hr).homologyπ pq ≫ (E.iso r (r + 1) pq rfl hr).hom).hom z = z
  simp

/-- The iterated edge monomorphism sends `y ∈ E^{r+n}` to an element of `E^r` that survives to
page `r + n` as `y`: it is the inverse of the survival relation `pageRel`. -/
theorem iterEdgeMono_mem_pageRel (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (r : ℤ) (hr : r₀ ≤ r)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d ((c r').prev pq) pq = 0)
    (n : ℕ) (y : (E.page (r + n) (le_add_of_le_of_nonneg hr (Nat.cast_nonneg n))).X pq) :
    ((iterEdgeMono E pq r hr h n).hom y, y) ∈ E.pageRel pq n r (r + n) hr rfl := by
  induction n with
  | zero =>
    refine ⟨(E.pageXIsoOfEq pq (r + (0 : ℕ)) r (by simp) (by omega)).hom.hom y,
      _root_.Prod.ext rfl ?_⟩
    change (E.pageXIsoOfEq pq r (r + (0 : ℕ)) (by simp) hr).hom.hom
      ((E.pageXIsoOfEq pq (r + (0 : ℕ)) r (by simp) (by omega)).hom.hom y) = y
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp]
    simp [SpectralSequence.pageXIsoOfEq]
  | succ n ih =>
    refine (mem_pageRel_add_one_iff E pq n r (r + (n + 1 : ℕ)) (r + n) hr rfl rfl _ y).2
      ⟨_, ih _, ?_⟩
    exact edgeMono_mem_nextPageRel_apply E (by omega) pq (h _ _ (by omega)) _
      (by push_cast; ring) y

/-- The iterated edge epimorphism sends `x ∈ E^r` to the element of page `r + n` that `x`
survives to: it is the survival relation `pageRel`, read as a map. -/
theorem mem_pageRel_iterEdgeEpi (E : SpectralSequence (ModuleCat.{v} R) c r₀) (pq : κ)
    (r : ℤ) (hr : r₀ ≤ r)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (n : ℕ) (x : (E.page r hr).X pq) :
    (x, (iterEdgeEpi E pq r hr h n).hom x) ∈ E.pageRel pq n r (r + n) hr rfl := by
  induction n with
  | zero => exact ⟨x, rfl⟩
  | succ n ih =>
    refine (mem_pageRel_add_one_iff E pq n r (r + (n + 1 : ℕ)) (r + n) hr rfl rfl x _).2
      ⟨_, ih, ?_⟩
    exact mem_nextPageRel_edgeEpi_apply E (by omega) pq (h _ _ (by omega)) _
      (by push_cast; ring) _

/-- The iterated edge monomorphism is a monomorphism. -/
theorem mono_iterEdgeMono (E : SpectralSequence C c r₀) (pq : κ) (r : ℤ) (hr : r₀ ≤ r)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d ((c r').prev pq) pq = 0)
    (n : ℕ) : Mono (iterEdgeMono E pq r hr h n) := by
  induction n with
  | zero =>
    rw [iterEdgeMono]
    infer_instance
  | succ n ih =>
    have := mono_edgeMono E (r := r + n) (by omega) pq (h _ _ (by omega))
    rw [iterEdgeMono]
    infer_instance

/-- The iterated edge epimorphism is an epimorphism. -/
theorem epi_iterEdgeEpi (E : SpectralSequence C c r₀) (pq : κ) (r : ℤ) (hr : r₀ ≤ r)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (n : ℕ) : Epi (iterEdgeEpi E pq r hr h n) := by
  induction n with
  | zero =>
    rw [iterEdgeEpi]
    infer_instance
  | succ n ih =>
    have := epi_edgeEpi E (r := r + n) (by omega) pq (h _ _ (by omega))
    rw [iterEdgeEpi]
    infer_instance

/-- Where no differential enters `pq` on any page, survival from the first page to page
`r₀ + n` is exactly the converse of the graph of the iterated edge monomorphism. -/
theorem mem_pageRel_iff_eq_iterEdgeMono (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (pq : κ) (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), (E.page r' hr').d ((c r').prev pq) pq = 0)
    (n : ℕ) (x : (E.page r₀ le_rfl).X pq)
    (y : (E.page (r₀ + n) (le_add_of_nonneg_right (Nat.cast_nonneg n))).X pq) :
    (x, y) ∈ E.pageRel pq n r₀ (r₀ + n) le_rfl rfl ↔
      x = (iterEdgeMono E pq r₀ le_rfl (fun r' hr' _ => h r' hr') n).hom y := by
  constructor
  · intro hx
    exact eq_of_mem_pageRel_of_d_prev_eq_zero E pq h n x _ y hx
      (iterEdgeMono_mem_pageRel E pq r₀ le_rfl (fun r' hr' _ => h r' hr') n y)
  · rintro rfl
    exact iterEdgeMono_mem_pageRel E pq r₀ le_rfl (fun r' hr' _ => h r' hr') n y

/-- Where the differentials out of `pq` vanish from page `r` on, survival from page `r` to page
`r + n` is exactly the graph of the iterated edge epimorphism. -/
theorem mem_pageRel_iff_eq_iterEdgeEpi (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (pq : κ) (r : ℤ) (hr : r₀ ≤ r)
    (h : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), r ≤ r' → (E.page r' hr').d pq ((c r').next pq) = 0)
    (n : ℕ) (x : (E.page r hr).X pq)
    (y : (E.page (r + n) (le_add_of_le_of_nonneg hr (Nat.cast_nonneg n))).X pq) :
    (x, y) ∈ E.pageRel pq n r (r + n) hr rfl ↔ y = (iterEdgeEpi E pq r hr h n).hom x := by
  constructor
  · intro hy
    exact eq_of_mem_pageRel E pq n r (r + n) hr rfl x y _ hy
      (mem_pageRel_iterEdgeEpi E pq r hr h n x)
  · rintro rfl
    exact mem_pageRel_iterEdgeEpi E pq r hr h n x

/-- Homological first quadrant, pages from `r₀ ≤ 2`: the base edge map
`e_B : E^{2+n}_{p,0} ↪ E^2_{p,0}` (printed with `n = p - 1`), the iterated edge monomorphism,
defined because no differential enters a base term on a page `≥ 2`. -/
def homologicalBaseEdge {E : HomologicalSpectralSequence C r₀} (hE : E.IsFirstQuadrant)
    (h2 : r₀ ≤ 2) (p : ℤ) (n : ℕ) :
    (E.page (2 + n) (by omega)).X (p, 0) ⟶ (E.page 2 h2).X (p, 0) :=
  iterEdgeMono E (p, 0) 2 h2 (fun r' hr' h' => homological_d_to_base_eq_zero hE r' hr' h' p _) n

/-- Homological first quadrant, pages from `r₀ ≤ 2`: the fibre edge map
`e_F : E^2_{0,q} ↠ E^{2+n}_{0,q}` (printed with `n = q`), the iterated edge epimorphism,
defined because no differential leaves a fibre term on a page `≥ 1`. -/
def homologicalFibreEdge {E : HomologicalSpectralSequence C r₀} (hE : E.IsFirstQuadrant)
    (h2 : r₀ ≤ 2) (q : ℤ) (n : ℕ) :
    (E.page 2 h2).X (0, q) ⟶ (E.page (2 + n) (by omega)).X (0, q) :=
  iterEdgeEpi E (0, q) 2 h2
    (fun r' hr' h' => homological_d_from_fibre_eq_zero hE r' hr' (by omega) q _) n

/-- Cohomological first quadrant, pages from `r₀ ≤ 2`: the base edge map
`e_B : E_2^{p,0} ↠ E_{2+n}^{p,0}` (printed with `n = p - 1`), the iterated edge epimorphism. -/
def cohomologicalBaseEdge {E : CohomologicalSpectralSequence C r₀} (hE : E.IsFirstQuadrant)
    (h2 : r₀ ≤ 2) (p : ℤ) (n : ℕ) :
    (E.page 2 h2).X (p, 0) ⟶ (E.page (2 + n) (by omega)).X (p, 0) :=
  iterEdgeEpi E (p, 0) 2 h2 (fun r' hr' h' => cohomological_d_from_base_eq_zero hE r' hr' h' p _) n

/-- Cohomological first quadrant, pages from `r₀ ≤ 2`: the fibre edge map
`e_F : E_{2+n}^{0,q} ↪ E_2^{0,q}` (printed with `n = q`), the iterated edge monomorphism. -/
def cohomologicalFibreEdge {E : CohomologicalSpectralSequence C r₀} (hE : E.IsFirstQuadrant)
    (h2 : r₀ ≤ 2) (q : ℤ) (n : ℕ) :
    (E.page (2 + n) (by omega)).X (0, q) ⟶ (E.page 2 h2).X (0, q) :=
  iterEdgeMono E (0, q) 2 h2
    (fun r' hr' h' => cohomological_d_to_fibre_eq_zero hE r' hr' (by omega) q _) n

/-- Where no differential enters `a` and none leaves `b` on any page, the relation induced by
`d^{r₀+k} : E^{r₀+k}_a → E^{r₀+k}_b` relates `x` to `z` iff `x = e y` and `d y = e' z` for some
`y`, with `e` the iterated edge monomorphism at `a` and `e'` the iterated edge epimorphism at `b`:
it is `e'⁻¹ d e⁻¹`. -/
theorem mem_differentialRel_iff_iterEdge (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (a b : κ) (ha : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), (E.page r' hr').d ((c r').prev a) a = 0)
    (hb : ∀ (r' : ℤ) (hr' : r₀ ≤ r'), (E.page r' hr').d b ((c r').next b) = 0) (k : ℕ)
    (x : (E.page r₀ le_rfl).X a) (z : (E.page r₀ le_rfl).X b) :
    (x, z) ∈ E.differentialRel a b (r₀ + k) k rfl ↔
      ∃ y : (E.page (r₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).X a,
        x = (iterEdgeMono E a r₀ le_rfl (fun r' hr' _ => ha r' hr') k).hom y ∧
        ((E.page (r₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).d a b).hom y =
          (iterEdgeEpi E b r₀ le_rfl (fun r' hr' _ => hb r' hr') k).hom z := by
  constructor
  · rintro ⟨y, w, hy, hw, hd⟩
    refine ⟨y, (mem_pageRel_iff_eq_iterEdgeMono E a ha k x y).1 hy, ?_⟩
    rw [hd]
    exact (mem_pageRel_iff_eq_iterEdgeEpi E b r₀ le_rfl (fun r' hr' _ => hb r' hr') k z w).1 hw
  · rintro ⟨y, hx, hd⟩
    exact ⟨y, _, (mem_pageRel_iff_eq_iterEdgeMono E a ha k x y).2 hx,
      (mem_pageRel_iff_eq_iterEdgeEpi E b r₀ le_rfl (fun r' hr' _ => hb r' hr') k z _).2 rfl, hd⟩

/-- The printed transgression `τ = e_B⁻¹ d_n e_F⁻¹` (May–Ponto, p. 479), for a first-quadrant
cohomological spectral sequence with pages from `r₀ = 2`: `transgression n k`, `n = 2 + k`,
relates `z ∈ E_2^{0,n-1}` to `x ∈ E_2^{n,0}` iff `z = e_F y` and `d_n y = e_B x` for some
`y ∈ E_n^{0,n-1}`, with `e_F` the iterated edge monomorphism and `e_B` the iterated edge
epimorphism. -/
theorem mem_cohomological_transgression_iff
    {E : CohomologicalSpectralSequence (ModuleCat.{v} R) 2} (hE : E.IsFirstQuadrant) (k : ℕ)
    (z : (E.page 2 le_rfl).X (0, 2 + k - 1)) (x : (E.page 2 le_rfl).X (2 + k, 0)) :
    (z, x) ∈ E.transgression (2 + k) k rfl ↔
      ∃ y : (E.page (2 + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).X (0, 2 + k - 1),
        z = (cohomologicalFibreEdge hE le_rfl (2 + k - 1) k).hom y ∧
        ((E.page (2 + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).d
          (0, 2 + k - 1) (2 + k, 0)).hom y = (cohomologicalBaseEdge hE le_rfl (2 + k) k).hom x :=
  mem_differentialRel_iff_iterEdge E (0, 2 + k - 1) (2 + k, 0)
    (fun r' hr' => cohomological_d_to_fibre_eq_zero hE r' hr' (by omega) _ _)
    (fun r' hr' => cohomological_d_from_base_eq_zero hE r' hr' hr' _ _) k z x

end CategoryTheory.SpectralSequence.Agreement
