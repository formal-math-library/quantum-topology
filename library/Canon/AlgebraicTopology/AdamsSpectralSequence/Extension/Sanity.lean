import Canon.AlgebraicTopology.AdamsSpectralSequence.Extension
import Canon.AlgebraicTopology.AdamsSpectralSequence.Sphere

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace CategoryTheory.ExactCouple

variable (X : ExactCouple.{w})

/-- `iᵐ⁺¹ = i ∘ iᵐ`, peeling off the top map.
Catalogue: ht-not-x-and-x-notation-for-detected-homotopy-classes. -/
theorem iIter_succ_top_ext (m : ℕ) : ∀ (a b c : ℤ) (h : a + (m + 1 : ℕ) = b), X.iIter (m + 1) a b c h =
    X.i (b - 1) b (by omega) c ≫ X.iIter m a (b - 1) c (by omega) := by
  induction m with
  | zero =>
    intro a b c _
    have key : ∀ (s₀ s₁ s₀' s₁' : ℤ) (h₀ : s₀ + 1 = s₁) (h₀' : s₀' + 1 = s₁') (e₀ : s₀ = s₀')
        (e₁ : s₁' = s₁), eqToHom (congrArg (X.D · c) e₁) ≫ X.i s₀ s₁ h₀ c =
          X.i s₀' s₁' h₀' c ≫ eqToHom (congrArg (X.D · c) e₀.symm) := by
      rintro s₀ s₁ _ _ h₀ h₀' rfl rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact key _ _ _ _ _ _ (by omega) (by omega)
  | succ m ih =>
    intro a b c _
    rw [iIter, ih (a + 1) b c (by omega), Category.assoc]
    rfl

/-- The kernel of `iᵐ : D^{b,c} → D^{a,c}` lies in `kernelIter m b c`.
Catalogue: ht-not-x-and-x-notation-for-detected-homotopy-classes. -/
theorem ker_iIter_le (m : ℕ) : ∀ (a b c : ℤ) (h : a + m = b),
    (X.iIter m a b c h).hom.ker ≤ X.kernelIter m b c := by
  induction m with
  | zero =>
    intro a b c h y hy
    have hy0 : (X.iIter 0 a b c h ≫ eqToHom (congrArg (X.D · c) (by omega : a = b))).hom y = 0 := by
      rw [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, hy, map_zero]
    simp only [iIter, eqToHom_trans, eqToHom_refl, AddCommGrpCat.hom_id,
      AddMonoidHom.id_apply] at hy0
    rw [hy0]
    exact zero_mem _
  | succ m ih =>
    intro a b c _ y hy
    rw [AddMonoidHom.mem_ker, iIter_succ_top_ext] at hy
    exact ih a (b - 1) c (by omega) hy

/-- `Z_1 = E_2`: no condition on the `E_2`-page.
Catalogue: ht-not-adams-boundary-and-cycle-subgroups-and-differentials-as-maps. -/
theorem cyclesE2_one (s n : ℤ) : X.cyclesE2 1 s n = ⊤ :=
  eq_top_iff.2 fun x _ => by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective
      ((X.boundariesE1 (2 : ℕ+).natPred s n).addSubgroupOf (X.cyclesE1 (2 : ℕ+).natPred s n)) x
    exact ⟨z, AddSubgroup.mem_addSubgroupOf.2 z.2, rfl⟩

/-- `B_1 = 0`: no boundaries on the `E_2`-page.
Catalogue: ht-not-adams-boundary-and-cycle-subgroups-and-differentials-as-maps. -/
theorem boundariesE2_one (s n : ℤ) : X.boundariesE2 1 s n = ⊥ :=
  eq_bot_iff.2 fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hx
    exact (AddSubgroup.mem_bot).2 ((QuotientAddGroup.eq_zero_iff z).2 hz)

/-- `B_m ⊆ Z_{m'}` for all `m, m'` (so `B_∞ ⊆ Z_∞`): boundaries are permanent cycles.
Catalogue: ht-not-adams-boundary-and-cycle-subgroups-and-differentials-as-maps. -/
theorem boundariesE2_le_cyclesE2 (m m' : ℕ) (s n : ℤ) :
    X.boundariesE2 m s n ≤ X.cyclesE2 m' s n := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' := AddSubgroup.mem_addSubgroupOf.1 hz
  rw [boundariesE1, AddSubgroup.mem_map] at hz'
  obtain ⟨y, -, hy⟩ := hz'
  refine ⟨z, AddSubgroup.mem_addSubgroupOf.2 ?_, rfl⟩
  rw [cyclesE1, AddSubgroup.mem_comap, ← hy]
  change (X.j s n ≫ X.k s (s + 1) rfl n (n + 1) rfl).hom y ∈ _
  rw [X.j_k]
  exact zero_mem _

/-- `B_m ⊆ B_∞` and `Z_∞ ⊆ Z_m`: `B_∞` is the union, `Z_∞` the intersection.
Catalogue: ht-not-adams-boundary-and-cycle-subgroups-and-differentials-as-maps. -/
theorem boundariesE2_le_infty_and_cyclesE2Infty_le (m : ℕ) (s n : ℤ) :
    X.boundariesE2 m s n ≤ X.boundariesE2Infty s n ∧ X.cyclesE2Infty s n ≤ X.cyclesE2 m s n :=
  ⟨le_iSup (fun m => X.boundariesE2 m s n) m, iInf_le (fun m => X.cyclesE2 m s n) m⟩

/-- For `z ∈ Z_r` (Massey), `d_r[z] ∈ E_2/B_{r-1}` is the image of the `E_r`-differential `d_r[z]`.
Catalogue: ht-not-adams-boundary-and-cycle-subgroups-and-differentials-as-maps. -/
theorem differentialE2_mk (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (s n : ℤ)
    (z : X.cyclesE1 (2 : ℕ+).natPred s n) (hz : (z : X.E s n) ∈ X.cyclesE1 r.natPred s n) :
    X.differentialE2 r hr s n
        (⟨_, ⟨z, AddSubgroup.mem_addSubgroupOf.2 hz, rfl⟩⟩ : X.cyclesE2 r.natPred s n) =
      X.toE2Quotient r hr (s + r) (n + 1) ((X.d r s n).hom (QuotientAddGroup.mk'
        ((X.boundariesE1 r.natPred s n).addSubgroupOf (X.cyclesE1 r.natPred s n)) ⟨z, hz⟩)) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _
    (⟨z, AddSubgroup.mem_addSubgroupOf.2 hz⟩ :
      (X.cyclesE1 r.natPred s n).addSubgroupOf (X.cyclesE1 (2 : ℕ+).natPred s n))

/-- Example 4.18: `d_3` from filtration `s + 1` is a crossing of a `d_4` from filtration `s` on the
`E_{N+1}`-page exactly for `N + 1 ∈ {3, 4}`.
Catalogue: ht-def-crossing-of-a-classical-adams-differential-on-the-en-1-page. -/
theorem crossingIndices_example_4_18 (N : ℕ) : crossingIndices N 4 1 3 ↔ N = 2 ∨ N = 3 := by
  unfold crossingIndices; omega

/-- A crossing of `d_r` is an Adams differential `d_{r'}` with `2 ≤ r' < r`.
Catalogue: ht-def-crossing-of-a-classical-adams-differential-on-the-en-1-page. -/
theorem crossingIndices_length {N r a r' : ℕ} (h : crossingIndices N r a r') : 2 ≤ r' ∧ r' < r := by
  unfold crossingIndices at h; omega

/-- Example 4.18 through the predicate: given `d_4(x) = y` and an essential `d_3(x') = y'` from
filtration `s + 1`, `d_3(x') = y'` is a crossing of `d_4(x) = y` on the `E_{N+1}`-page exactly for
`N + 1 ∈ {3, 4}`.
Catalogue: ht-def-crossing-of-a-classical-adams-differential-on-the-en-1-page. -/
theorem isCrossingE2_example_4_18 {s n : ℤ} (x : X.page 2 s n)
    (y : X.page 2 (s + (4 : ℕ+)) (n + 1)) (x' : X.page 2 (s + (1 : ℕ)) n)
    (y' : X.page 2 (s + (1 : ℕ) + (3 : ℕ+)) (n + 1)) (hd : X.IsDifferentialE2 4 (by decide) x y)
    (he : X.IsEssentialDifferentialE2 3 (by decide) x' y') (N : ℕ) :
    X.IsCrossingE2 N (r := 4) (by decide) x y (a := 1) (r' := 3) x' y' ↔ N = 2 ∨ N = 3 := by
  have h4 : ((4 : ℕ+) : ℕ) = 4 := rfl
  have h3 : ((3 : ℕ+) : ℕ) = 3 := rfl
  constructor
  · rintro ⟨-, hidx, -⟩
    unfold crossingIndices at hidx
    rw [h4, h3] at hidx
    omega
  · intro hN
    refine ⟨hd, ?_, by decide, he⟩
    unfold crossingIndices
    rw [h4, h3]
    omega

/-- No crossing on the `E_2`-page: `IsCrossingE2 1` never holds.
Catalogue: ht-def-crossing-of-a-classical-adams-differential-on-the-en-1-page. -/
theorem not_isCrossingE2_one {r : ℕ+} (hr : 2 ≤ (r : ℕ)) {s n : ℤ}
    (x : X.page 2 s n) (y : X.page 2 (s + r) (n + 1)) {a : ℕ} {r' : ℕ+}
    (x' : X.page 2 (s + a) n) (y' : X.page 2 (s + a + r') (n + 1)) :
    ¬ X.IsCrossingE2 1 hr x y x' y' := by
  rintro ⟨-, hidx, -⟩
  unfold crossingIndices at hidx
  omega

/-- A crossing is essential, so a differential with target `0` is never a crossing.
Catalogue: ht-def-crossing-of-a-classical-adams-differential-on-the-en-1-page. -/
theorem not_isCrossingE2_zero (N : ℕ) {r : ℕ+} (hr : 2 ≤ (r : ℕ)) {s n : ℤ}
    (x : X.page 2 s n) (y : X.page 2 (s + r) (n + 1)) {a : ℕ} {r' : ℕ+}
    (x' : X.page 2 (s + a) n) :
    ¬ X.IsCrossingE2 N hr x y x' (0 : X.page 2 (s + a + r') (n + 1)) := by
  rintro ⟨-, -, -, -, hy⟩
  exact hy (zero_mem _)

/-- The zero class is detected by no element of `E_∞`.
Catalogue: ht-not-x-and-x-notation-for-detected-homotopy-classes. -/
theorem zero_notMem_detectedSet (s : ℕ) {n : ℤ} (x : X.pageInfty s n) :
    (0 : X.D 0 n) ∉ X.detectedSet s x := by
  rintro ⟨hx, β, hβ, h, rfl⟩
  refine hx ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ?_))
  exact AddSubgroup.mem_iSup_of_mem s
    (AddSubgroup.mem_map_of_mem _ (X.ker_iIter_le s 0 s n (zero_add _) hβ))

/-- `{0} = ∅`: detecting classes are nonzero.
Catalogue: ht-not-x-and-x-notation-for-detected-homotopy-classes. -/
theorem detectedSet_zero (s : ℕ) (n : ℤ) : X.detectedSet s (0 : X.pageInfty s n) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ h => h.1 rfl

/-- `{x} = {α | Detects α s x}`: `detectedSet` agrees with `Sphere`'s `ExactCouple.Detects`.
Catalogue: ht-not-x-and-x-notation-for-detected-homotopy-classes. -/
theorem detectedSet_eq_setOf_detects (s : ℕ) {n : ℤ} (x : X.pageInfty s n) :
    X.detectedSet s x = {α | X.Detects α s x} := by
  ext α
  constructor
  · rintro ⟨hx, β, hβ, h, hβx⟩
    exact ⟨hx, β, hβ, hβx⟩
  · rintro ⟨hx, β, hβ, hβx⟩
    exact ⟨hx, β, hβ, _, hβx⟩

/-- `iˢ β ∈ {[j β]}` for `β ∈ D^{s,n}` with `[j β] ≠ 0` in `E_∞^{s,n}`.
Catalogue: ht-not-x-and-x-notation-for-detected-homotopy-classes. -/
theorem iIter_mem_detectedSet (s : ℕ) {n : ℤ} (β : X.D s n) (hβ : X.toPageInfty s n β ≠ 0) :
    (X.iIter s 0 s n (zero_add _)).hom β ∈ X.detectedSet s (X.toPageInfty s n β) := by
  rw [detectedSet_eq_setOf_detects]
  exact ⟨hβ, β, rfl, rfl⟩

end CategoryTheory.ExactCouple

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
  (H : C)

/-- A map trivial on `H`-homology stays so after precomposition.
Catalogue: ht-def-adams-filtration-2. -/
theorem trivialOnHomology_comp {A B D : C} (g : A ⟶ B) {h : B ⟶ D} (hh : TrivialOnHomology H h) :
    TrivialOnHomology H (g ≫ h) := fun n x => by
  rw [MonoidalCategory.whiskerLeft_comp, Functor.map_comp, ← Category.assoc, hh]

/-- `AF(f) ≥ j` is preserved by postcomposition.
Catalogue: ht-def-adams-filtration-2. -/
theorem hasAdamsFiltrationGE_comp_right {j : ℕ} {A B : C} {g : A ⟶ B}
    (hg : HasAdamsFiltrationGE H j g) :
    ∀ {D : C} (f : B ⟶ D), HasAdamsFiltrationGE H j (g ≫ f) := by
  induction hg with
  | zero g => exact fun _ => .zero _
  | comp g h hg hh _ =>
    intro D f
    rw [Category.assoc]
    exact .comp g (h ≫ f) hg fun n x => by
      rw [MonoidalCategory.whiskerLeft_comp, Functor.map_comp, ← Category.assoc, hh,
        Limits.zero_comp]

/-- `AF(g ∘ f) ≥ AF(f) + AF(g)` at the level of the witnesses.
Catalogue: ht-def-adams-filtration-2. -/
theorem hasAdamsFiltrationGE_comp {a b : ℕ} {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : HasAdamsFiltrationGE H a f) (hg : HasAdamsFiltrationGE H b g) :
    HasAdamsFiltrationGE H (a + b) (f ≫ g) := by
  induction hg with
  | zero g => exact hasAdamsFiltrationGE_comp_right H hf g
  | comp g h _ hh ih =>
    rw [← Category.assoc]
    exact .comp _ h (ih hf) hh

/-- `AF(f) ≥ 1` iff `f` induces zero on `H`-homology.
Catalogue: ht-def-adams-filtration-2. -/
theorem one_le_adamsFiltration_iff {A B : C} (f : A ⟶ B) :
    1 ≤ adamsFiltration H f ↔ TrivialOnHomology H f := by
  constructor
  · intro h
    by_contra hf
    have : adamsFiltration H f ≤ 0 := iSup₂_le fun k hk => by
      cases hk with
      | zero => simp
      | comp g h' _ hh => exact absurd (trivialOnHomology_comp H g hh) hf
    exact absurd (h.trans this) (by simp)
  · intro hf
    have := HasAdamsFiltrationGE.comp (𝟙 A) f (.zero _) hf
    rw [Category.id_comp] at this
    exact le_iSup₂_of_le (f := fun (k : ℕ) (_ : HasAdamsFiltrationGE H k f) => (k : ℕ∞)) 1 this
      (by simp)

/-- `AF(0) = ∞`.
Catalogue: ht-def-adams-filtration-2. -/
theorem adamsFiltration_zero [MonoidalPreadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    (A B : C) : adamsFiltration H (0 : A ⟶ B) = ⊤ := by
  have hnull : TrivialOnHomology H (0 : B ⟶ B) := fun n g => by simp
  have hk : ∀ k, HasAdamsFiltrationGE H k (0 : A ⟶ B) := by
    intro k
    induction k with
    | zero => exact .zero _
    | succ k ih =>
      have := HasAdamsFiltrationGE.comp _ _ ih hnull
      rwa [Limits.comp_zero] at this
  rw [ENat.eq_top_iff_forall_ge]
  intro m
  exact le_iSup₂_of_le (f := fun (k : ℕ) (_ : HasAdamsFiltrationGE H k (0 : A ⟶ B)) => (k : ℕ∞))
    m (hk m) le_rfl

/-- `F^s π_k X = π_k X` for `s ≤ 0` in the `f`-ESS: every class has Adams filtration `≥ 0`.
Catalogue: ht-def-f-extension-spectral-sequence-f-ess. -/
theorem extensionComplex_filtA_of_nonpos {X Y : C} (f : X ⟶ Y) (k s : ℤ) (hs : s ≤ 0) :
    (extensionComplex H f k).filtA s = ⊤ := by
  refine eq_top_iff.2 fun α _ => AddSubgroup.subset_closure ?_
  change ((s.toNat : ℕ) : ℕ∞) ≤ adamsFiltration H α
  rw [Int.toNat_eq_zero.2 hs, Nat.cast_zero]
  exact zero_le

end CategoryTheory

namespace FilteredTwoTermComplex

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (P : FilteredTwoTermComplex A B)

/-- `Z_{-1}^{f,s} = gr^s A` (`E_∞^s(X)`): `d` preserves filtration.
Catalogue: ht-not-z-n-f-x-and-b-n-f-y-subgroups-of-the-f-ess. -/
theorem extCycles_neg_one (s : ℤ) : P.extCycles (-1) s = ⊤ :=
  eq_top_iff.2 fun x _ => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    refine ⟨a, AddSubgroup.mem_addSubgroupOf.2 ?_, rfl⟩
    rw [AddSubgroup.mem_comap, show s + -1 + 1 = s by ring]
    exact P.map_le s ⟨a, a.2, rfl⟩

/-- `B_{-1}^{f,s} = 0`: `d(F^{s+1} A) ⊆ F^{s+1} B` vanishes in `gr^s B`.
Catalogue: ht-not-z-n-f-x-and-b-n-f-y-subgroups-of-the-f-ess. -/
theorem extBoundaries_neg_one (s : ℤ) : P.extBoundaries (-1) s = ⊥ :=
  eq_bot_iff.2 fun x hx => by
    obtain ⟨b, hb, rfl⟩ := hx
    rw [SetLike.mem_coe, AddSubgroup.mem_addSubgroupOf] at hb
    obtain ⟨a, ha, hab⟩ := hb
    rw [AddSubgroup.mem_bot, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, ← hab]
    rw [show s - -1 = s + 1 by ring] at ha
    exact P.map_le (s + 1) ⟨a, ha, rfl⟩

/-- `d_n^f[a] = [d a]` for `a ∈ F^s A` with `d a ∈ F^{s+n} B`.
Catalogue: ht-def-f-extension-spectral-sequence-f-ess. -/
theorem extDifferential_mk (n s : ℤ) (a : P.filtA s) (hd : P.d a ∈ P.filtB (s + n))
    (hx : (QuotientAddGroup.mk a : gr P.filtA s) ∈ P.extCycles (n - 1) s) :
    P.extDifferential n s ⟨_, hx⟩ =
      QuotientAddGroup.mk (QuotientAddGroup.mk ⟨P.d a, hd⟩ : gr P.filtB (s + n)) := by
  have hK : a ∈ P.extCyclesPre (n - 1) s := AddSubgroup.mem_addSubgroupOf.2 (by
    rw [AddSubgroup.mem_comap, show s + (n - 1) + 1 = s + n by ring]; exact hd)
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ (⟨a, hK⟩ : P.extCyclesPre (n - 1) s)

/-- `a ∈ F^s A` with `d a ∈ F^{s+n} B` gives the `f`-extension `d_n^f[a] = [d a]`.
Catalogue: ht-def-f-extension-essential-and-inessential. -/
theorem isExtension_mk (n : ℤ) (hn : 0 ≤ n) {s : ℤ} (a : P.filtA s) (hd : P.d a ∈ P.filtB (s + n)) :
    P.IsExtension n (QuotientAddGroup.mk a : gr P.filtA s)
      (QuotientAddGroup.mk (⟨P.d a, hd⟩ : P.filtB (s + n)) : gr P.filtB (s + n)) :=
  have hx : (QuotientAddGroup.mk a : gr P.filtA s) ∈ P.extCycles (n - 1) s :=
    ⟨a, AddSubgroup.mem_addSubgroupOf.2 (by
      rw [AddSubgroup.mem_comap, show s + (n - 1) + 1 = s + n by ring]; exact hd), rfl⟩
  ⟨hn, hx, P.extDifferential_mk n s a hd hx⟩

/-- An essential `f`-extension has nonzero target.
Catalogue: ht-def-f-extension-essential-and-inessential. -/
theorem IsEssentialExtension.ne_zero {n s : ℤ} {x : gr P.filtA s} {y : gr P.filtB (s + n)}
    (h : P.IsEssentialExtension n x y) : y ≠ 0 := fun hy => h.2 (hy ▸ zero_mem _)

/-- An `f`-extension `d_0^f` has no crossing: crossings hit filtration `≥ s + 1`.
Catalogue: ht-def-crossing-of-an-f-extension-no-crossing. -/
theorem crossingFiltrations_zero (s : ℤ) : P.crossingFiltrations s 0 = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, _, _, _, ha, hp, hext⟩ => by
    have := hext.1.1; omega

/-- Every `d_0^f(x) = y` has no crossing.
Catalogue: ht-def-crossing-of-an-f-extension-no-crossing. -/
theorem hasNoCrossing_of_zero {s : ℤ} {x : gr P.filtA s} {y : gr P.filtB (s + 0)}
    (h : P.IsExtension 0 x y) : P.HasNoCrossing 0 x y :=
  ⟨h, fun q hq => by rw [P.crossingFiltrations_zero] at hq; exact hq.elim⟩

/-- The target `y ≠ 0` of an `f`-extension from `gr^s A` to `gr^{s+m} B` is the class of
some `d a`, `a ∈ F^s A`.
Catalogue: ht-def-f-extension-essential-and-inessential. -/
theorem exists_map_notMem_of_isExtension {m s : ℤ} {x : gr P.filtA s} {y : gr P.filtB (s + m)}
    (h : P.IsExtension m x y) (hy : y ≠ 0) :
    ∃ a ∈ P.filtA s, P.d a ∈ P.filtB (s + m) ∧ P.d a ∉ P.filtB (s + m + 1) := by
  obtain ⟨-, hx, he⟩ := h
  obtain ⟨a, ha, hax⟩ := id hx
  subst hax
  have hd : P.d a ∈ P.filtB (s + m) := by
    have := AddSubgroup.mem_addSubgroupOf.1 ha
    rwa [AddSubgroup.mem_comap, show s + (m - 1) + 1 = s + m by ring] at this
  have he' := (P.extDifferential_mk m s a hd hx).symm.trans he
  rw [QuotientAddGroup.eq] at he'
  obtain ⟨b, ⟨c, hc, hcb⟩, hb⟩ := he'
  have hcb' : P.d c = (b : B) := hcb
  rw [show s + m - (m - 1) = s + 1 by ring] at hc
  rw [eq_neg_add_iff_add_eq] at hb
  refine ⟨a + c, add_mem a.2 (P.antitone_filtA (by omega) hc), ?_, fun h0 => hy ?_⟩
  · rw [map_add, hcb']
    exact add_mem hd b.2
  · rw [← hb, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    rw [map_add, hcb'] at h0
    exact h0

/-- A filtration `p ≤ s + n` is hit by a crossing iff `F^{s+1} A` has an element whose image under
`d` has filtration exactly `p`.
Catalogue: ht-def-crossing-of-an-f-extension-no-crossing. -/
theorem mem_crossingFiltrations_iff {s n p : ℤ} : p ∈ P.crossingFiltrations s n ↔
    p ≤ s + n ∧ ∃ a ∈ P.filtA (s + 1), P.d a ∈ P.filtB p ∧ P.d a ∉ P.filtB (p + 1) := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, m, x, y, ha, rfl, he⟩
    obtain ⟨α, hα, h⟩ := P.exists_map_notMem_of_isExtension he.1
      (IsEssentialExtension.ne_zero P he)
    exact ⟨α, P.antitone_filtA (by omega) hα, h⟩
  · rintro ⟨α, hα, h⟩
    have hsp : s < p := by
      by_contra hs
      exact h.2 (P.map_le (p + 1) ⟨α, P.antitone_filtA (by omega) hα, rfl⟩)
    -- the shortest extension from a filtration `> s` to `p` is essential
    have hex : ∃ m : ℕ, ∃ a ∈ P.filtA (p - m), P.d a ∈ P.filtB p ∧ P.d a ∉ P.filtB (p + 1) :=
      ⟨(p - (s + 1)).toNat, α, P.antitone_filtA (by omega) hα, h⟩
    classical
    obtain ⟨β, hβ, hd, hd'⟩ := Nat.find_spec hex
    have hle := Nat.find_min' hex (m := (p - (s + 1)).toNat)
      ⟨α, P.antitone_filtA (by omega) hα, h⟩
    have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
    generalize Nat.find hex = m at hβ hle hmin
    have e : s + (p - m - s) + m = p := by ring
    refine ⟨p - m - s, m, _, _, by omega, e, P.isExtension_mk m (by omega)
      ⟨β, P.antitone_filtA (by omega) hβ⟩ (P.antitone_filtB e.le hd), ?_⟩
    rintro ⟨b, ⟨γ, hγ, hγb⟩, hb⟩
    have hγb' : P.d γ = (b : B) := hγb
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hb
    have hb' : -P.d γ + P.d β ∈ P.filtB (p + 1) := by
      rw [hγb']
      exact P.antitone_filtB (by omega) hb
    have hγ' : P.d γ ∉ P.filtB (p + 1) := fun h1 => hd' (by simpa using add_mem h1 hb')
    have hm : m ≠ 0 := by
      rintro rfl
      exact hγ' (P.map_le _ ⟨γ, P.antitone_filtA (by simp) hγ, rfl⟩)
    exact hmin (m - 1) (by omega) ⟨γ, P.antitone_filtA (by omega) hγ,
      hγb' ▸ P.antitone_filtB e.ge b.2, hγ'⟩

/-- An inessential `f`-extension `d_m^f(x'') = y''` with `y'' ≠ 0` in `gr B` gives no further
filtration: an essential one from a higher filtration hits `y''`.
Catalogue: ht-def-crossing-of-an-f-extension-no-crossing. -/
theorem mem_crossingFiltrations_of_isExtension {s n a m : ℤ} {x'' : gr P.filtA (s + a)}
    {y'' : gr P.filtB (s + a + m)} (h : P.IsExtension m x'' y'') (hy : y'' ≠ 0) (ha : 0 < a)
    (hn : a + m ≤ n) : s + a + m ∈ P.crossingFiltrations s n := by
  obtain ⟨α, hα, h'⟩ := P.exists_map_notMem_of_isExtension h hy
  exact P.mem_crossingFiltrations_iff.2 ⟨by omega, α, P.antitone_filtA (by omega) hα, h'⟩

/-- The `2`-adic filtration `F^s ℤ = 2^{max(s,0)} ℤ`.
Catalogue: ht-def-f-extension-spectral-sequence-f-ess. -/
def twoAdicFiltration (s : ℤ) : AddSubgroup ℤ := AddSubgroup.zmultiples ((2 : ℤ) ^ s.toNat)

/-- `2 : ℤ → ℤ` with the `2`-adic filtrations (`π_0` of `2 : S → S`, `p = 2`).
Inhabitant of `FilteredTwoTermComplex`.
Catalogue: ht-def-f-extension-spectral-sequence-f-ess. -/
def timesTwo : FilteredTwoTermComplex ℤ ℤ where
  d := AddMonoidHom.mulLeft 2
  filtA := twoAdicFiltration
  filtB := twoAdicFiltration
  antitone_filtA a b h x hx := by
    simp only [twoAdicFiltration, Int.mem_zmultiples_iff] at hx ⊢
    exact (pow_dvd_pow 2 (Int.toNat_le_toNat h)).trans hx
  antitone_filtB a b h x hx := by
    simp only [twoAdicFiltration, Int.mem_zmultiples_iff] at hx ⊢
    exact (pow_dvd_pow 2 (Int.toNat_le_toNat h)).trans hx
  map_le s := by
    rintro _ ⟨a, ha, rfl⟩
    simp only [twoAdicFiltration, SetLike.mem_coe, Int.mem_zmultiples_iff,
      AddMonoidHom.coe_mulLeft] at ha ⊢
    exact Dvd.dvd.mul_left ha 2

/-- `a ∈ F^s ℤ` from `2^k ∣ a`, `k = max(s, 0)`.
Catalogue: ht-def-f-extension-spectral-sequence-f-ess. -/
theorem twoAdic_mem (k : ℕ) {s : ℤ} (hk : s.toNat = k) {a : ℤ} (h : (2 : ℤ) ^ k ∣ a) :
    a ∈ twoAdicFiltration s := by
  rw [twoAdicFiltration, Int.mem_zmultiples_iff, hk]; exact h

/-- On `2 : ℤ → ℤ`, `d_1^f[1] = [2]` (from `gr^0` to `gr^1`) is an essential `f`-extension.
Catalogue: ht-def-f-extension-essential-and-inessential. -/
theorem timesTwo_isEssentialExtension :
    timesTwo.IsEssentialExtension 1
      (QuotientAddGroup.mk (⟨1, twoAdic_mem 0 rfl (by norm_num)⟩ : timesTwo.filtA 0))
      (QuotientAddGroup.mk (⟨2, twoAdic_mem 1 rfl (by norm_num)⟩ : timesTwo.filtB (0 + 1))) := by
  refine ⟨timesTwo.isExtension_mk 1 (by norm_num) ⟨1, _⟩
    (twoAdic_mem 1 rfl (a := 2) (by norm_num)), ?_⟩
  rintro ⟨b, hb, hbe⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_addSubgroupOf] at hb
  obtain ⟨c, hc, hcb⟩ := hb
  have hc' := Int.mem_zmultiples_iff.1 hc
  have hcb' : 2 * c = (b : ℤ) := hcb
  rw [show ((0 : ℤ) + 1 - (1 - 1)).toNat = 1 from rfl, pow_one] at hc'
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hbe
  have hbe' := Int.mem_zmultiples_iff.1 hbe
  rw [show ((0 : ℤ) + 1 + 1).toNat = 2 from rfl] at hbe'
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg] at hbe'
  norm_num at hbe'
  omega

/-- On `2 : ℤ → ℤ`, `d_1^f[2] = [4] ≠ 0` is a crossing of any `d_2^f` from filtration `0`, hitting
filtration `2`.
Catalogue: ht-def-crossing-of-an-f-extension-no-crossing. -/
theorem timesTwo_two_mem_crossingFiltrations : (2 : ℤ) ∈ timesTwo.crossingFiltrations 0 2 := by
  refine timesTwo.mem_crossingFiltrations_iff.2 ⟨by norm_num, 2,
    twoAdic_mem 1 rfl (by norm_num), twoAdic_mem 2 rfl (a := 4) (by norm_num), ?_⟩
  change ¬ (4 : ℤ) ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ ((2 : ℤ) + 1).toNat)
  rw [show ((2 : ℤ) + 1).toNat = 3 from rfl, Int.mem_zmultiples_iff]
  norm_num

/-- On `2 : ℤ → ℤ`, the essential `f`-extension `d_1^f[1] = [2]` has no crossing.
Catalogue: ht-def-crossing-of-an-f-extension-no-crossing. -/
theorem timesTwo_hasNoCrossing :
    timesTwo.HasNoCrossing 1
      (QuotientAddGroup.mk (⟨1, twoAdic_mem 0 rfl (by norm_num)⟩ : timesTwo.filtA 0))
      (QuotientAddGroup.mk (⟨2, twoAdic_mem 1 rfl (by norm_num)⟩ : timesTwo.filtB (0 + 1))) := by
  refine ⟨timesTwo_isEssentialExtension.1, fun q hq => ?_⟩
  obtain ⟨hq, a, ha, -, ha'⟩ := timesTwo.mem_crossingFiltrations_iff.1 hq
  by_contra h
  obtain rfl : q = 1 := by omega
  refine ha' ?_
  have h2 := Int.mem_zmultiples_iff.1 ha
  exact twoAdic_mem 2 rfl (mul_dvd_mul_left 2 h2)

end FilteredTwoTermComplex
