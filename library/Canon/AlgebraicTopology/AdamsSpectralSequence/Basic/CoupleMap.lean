import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic

/-!
# Maps of exact couples

A map of exact couples may lower or raise the second degree. It acts on every page of the spectral
sequence and on the limit page.
-/

universe w

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas

/-- A *map of exact couples* `X → Y` of degree `d`: homomorphisms `D^{s,n}(X) → D^{s,n+d}(Y)` and
`E^{s,n}(X) → E^{s,n+d}(Y)` that commute with `i`, `j` and `k`. The target degree is a variable `m`
with `n + d = m`. For a map of spectra `X → Σᵈ' Y` the map `k` commutes up to the sign `(-1)^d'`;
over a mod `2` Adams resolution the sign plays no part, since there every `E^{s,n}` with `s ≥ 0` is
annihilated by `2`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §12.1, p. 503, prose.
Catalogue: ht-not-labeling-convention-i-x-and-x-bar-for-classes-in-e-infinity. -/
structure CoupleMap (X Y : ExactCouple.{w}) (d : ℤ) where
  /-- The map on `D`. -/
  D (s n m : ℤ) (hm : n + d = m) : X.D s n ⟶ Y.D s m
  /-- The map on `E`. -/
  E (s n m : ℤ) (hm : n + d = m) : X.E s n ⟶ Y.E s m
  i_comp (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁) (n m : ℤ) (hm : n + d = m) :
    X.i s₀ s₁ h n ≫ D s₀ n m hm = D s₁ n m hm ≫ Y.i s₀ s₁ h m
  j_comp (s n m : ℤ) (hm : n + d = m) : X.j s n ≫ E s n m hm = D s n m hm ≫ Y.j s m
  k_comp (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁) (n₀ n₁ : ℤ) (hn : n₀ + 1 = n₁) (m₀ m₁ : ℤ)
    (hm : m₀ + 1 = m₁) (h₀ : n₀ + d = m₀) (h₁ : n₁ + d = m₁) :
    X.k s₀ s₁ h n₀ n₁ hn ≫ D s₁ n₁ m₁ h₁ = E s₀ n₀ m₀ h₀ ≫ Y.k s₀ s₁ h m₀ m₁ hm

namespace CoupleMap

variable {X Y : ExactCouple.{w}} {d : ℤ} (f : CoupleMap X Y d)

/-- A map of exact couples carries the image of `iᵃ` into the image of `iᵃ`. -/
theorem D_mem_imageIter (a : ℕ) : ∀ (s n m : ℤ) (hm : n + d = m) (x : X.D s n),
    x ∈ X.imageIter a s n → (f.D s n m hm).hom x ∈ Y.imageIter a s m := by
  induction a with
  | zero => exact fun _ _ _ _ _ _ => AddSubgroup.mem_top _
  | succ a ih =>
    rintro s n m hm _ ⟨y, hy, rfl⟩
    exact ⟨(f.D (s + 1) n m hm).hom y, ih _ _ _ hm y hy,
      (ConcreteCategory.congr_hom (f.i_comp s (s + 1) rfl n m hm) y).symm⟩

/-- A map of exact couples carries the kernel of `iᵃ` into the kernel of `iᵃ`. -/
theorem D_mem_kernelIter (a : ℕ) : ∀ (s n m : ℤ) (hm : n + d = m) (x : X.D s n),
    x ∈ X.kernelIter a s n → (f.D s n m hm).hom x ∈ Y.kernelIter a s m := by
  induction a with
  | zero =>
    intro s n m hm x hx
    obtain rfl : x = 0 := hx
    exact (congrArg (· ∈ Y.kernelIter 0 s m) (map_zero _)).mpr (zero_mem _)
  | succ a ih =>
    intro s n m hm x hx
    change (Y.i (s - 1) s (by omega) m).hom ((f.D s n m hm).hom x) ∈ Y.kernelIter a (s - 1) m
    have e : (Y.i (s - 1) s (by omega) m).hom ((f.D s n m hm).hom x) =
        (f.D (s - 1) n m hm).hom ((X.i (s - 1) s (by omega) n).hom x) :=
      (ConcreteCategory.congr_hom (f.i_comp (s - 1) s (by omega) n m hm) x).symm
    rw [e]
    exact ih _ _ _ hm _ hx

/-- A map of exact couples carries `k⁻¹(im iᵃ) ⊆ E` into `k⁻¹(im iᵃ)`. -/
theorem E_mem_cycles (a : ℕ) (s n m : ℤ) (hm : n + d = m) (x : X.E s n)
    (hx : x ∈ (X.imageIter a (s + 1) (n + 1)).comap (X.k s (s + 1) rfl n (n + 1) rfl).hom) :
    (f.E s n m hm).hom x ∈
      (Y.imageIter a (s + 1) (m + 1)).comap (Y.k s (s + 1) rfl m (m + 1) rfl).hom := by
  have e : (Y.k s (s + 1) rfl m (m + 1) rfl).hom ((f.E s n m hm).hom x) =
      (f.D (s + 1) (n + 1) (m + 1) (by omega)).hom ((X.k s (s + 1) rfl n (n + 1) rfl).hom x) :=
    (ConcreteCategory.congr_hom
      (f.k_comp s (s + 1) rfl n (n + 1) rfl m (m + 1) rfl hm (by omega)) x).symm
  exact AddSubgroup.mem_comap.2 (e ▸ f.D_mem_imageIter a _ _ _ _ _ hx)

/-- A map of exact couples carries `j(ker iᵃ) ⊆ E` into `j(ker iᵃ)`. -/
theorem E_mem_boundaries (a : ℕ) (s n m : ℤ) (hm : n + d = m) (x : X.E s n)
    (hx : x ∈ (X.kernelIter a s n).map (X.j s n).hom) :
    (f.E s n m hm).hom x ∈ (Y.kernelIter a s m).map (Y.j s m).hom := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨(f.D s n m hm).hom y, f.D_mem_kernelIter a _ _ _ hm y hy,
    (ConcreteCategory.congr_hom (f.j_comp s n m hm) y).symm⟩

/-- The map `E_r^{s,n}(X) → E_r^{s,n+d}(Y)` of pages induced by a map of exact couples. -/
def page (r : ℕ+) (s n m : ℤ) (hm : n + d = m) : X.page r s n →+ Y.page r s m :=
  QuotientAddGroup.map _ _
    (((f.E s n m hm).hom.comp (AddSubgroup.subtype _)).codRestrict
      ((Y.imageIter r.natPred (s + 1) (m + 1)).comap (Y.k s (s + 1) rfl m (m + 1) rfl).hom)
      fun x => f.E_mem_cycles _ s n m hm _ x.2)
    fun _ hx => AddSubgroup.mem_comap.2 (AddSubgroup.mem_addSubgroupOf.2
      (f.E_mem_boundaries _ s n m hm _ (AddSubgroup.mem_addSubgroupOf.1 hx)))

/-- The map `E_∞^{s,n}(X) → E_∞^{s,n+d}(Y)` induced by a map of exact couples. -/
def pageInfty (s n m : ℤ) (hm : n + d = m) : X.pageInfty s n →+ Y.pageInfty s m :=
  QuotientAddGroup.map _ _
    (((f.E s n m hm).hom.comp (AddSubgroup.subtype _)).codRestrict
      (⨅ a, (Y.imageIter a (s + 1) (m + 1)).comap (Y.k s (s + 1) rfl m (m + 1) rfl).hom)
      fun x => AddSubgroup.mem_iInf.2 fun a =>
        f.E_mem_cycles a s n m hm _ (AddSubgroup.mem_iInf.1 x.2 a))
    fun x hx => AddSubgroup.mem_addSubgroupOf.2 <| by
      have h := AddSubgroup.mem_addSubgroupOf.1 hx
      have hle : (⨆ a, (X.kernelIter a s n).map (X.j s n).hom) ≤
          (⨆ a, (Y.kernelIter a s m).map (Y.j s m).hom).comap (f.E s n m hm).hom :=
        iSup_le fun a y hy => AddSubgroup.mem_comap.2
          (AddSubgroup.mem_iSup_of_mem a (f.E_mem_boundaries a s n m hm y hy))
      exact hle h

end CoupleMap

end ComplementaryLemmas
