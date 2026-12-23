import Canon.AlgebraicTopology.AdamsSpectralSequence.Extension.Sanity
import Canon.AlgebraicTopology.Spectrum.Synthetic.Detection.Sanity
import Canon.AlgebraicTopology.Spectrum.Synthetic.ExtensionSpectralSequence
import Canon.Lemmas.ComplementaryLemmas.SyntheticDetection.Cofibre

universe v w u

open CategoryTheory MonoidalCategory Limits Pretriangulated

noncomputable section

namespace RefinedNotions

open FilteredTwoTermComplex

/-- The extension `d_n^f[a] = [b]` holds iff `f` takes some `a' ≡ a` modulo `F^{s+1}` to a class
that is `≡ b` modulo `F^{s+n+1}`. -/
theorem isExtension_mk_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (P : FilteredTwoTermComplex A B) {n s : ℤ} (hn : 0 ≤ n) (a : P.filtA s) (b : P.filtB (s + n)) :
    P.IsExtension n (QuotientAddGroup.mk a : gr P.filtA s)
        (QuotientAddGroup.mk b : gr P.filtB (s + n)) ↔
      ∃ a' ∈ P.filtA s, a' - a ∈ P.filtA (s + 1) ∧ P.d a' - b ∈ P.filtB (s + n + 1) := by
  constructor
  · rintro ⟨-, hx, he⟩
    obtain ⟨a₀, ha₀, hax⟩ := id hx
    have hd : P.d a₀ ∈ P.filtB (s + n) := by
      have := AddSubgroup.mem_addSubgroupOf.1 ha₀
      rwa [AddSubgroup.mem_comap, show s + (n - 1) + 1 = s + n by ring] at this
    have he' := (P.extDifferential_mk n s a₀ hd ⟨a₀, ha₀, rfl⟩).symm.trans
      ((congrArg (P.extDifferential n s) (Subtype.ext hax)).trans he)
    obtain ⟨c, ⟨a₁, ha₁, hac⟩, hcb⟩ := QuotientAddGroup.eq.1 he'
    rw [show s + n - (n - 1) = s + 1 by ring] at ha₁
    have hac' : P.d a₁ = c := hac
    have h₁ : -(a₀ : A) + a ∈ P.filtA (s + 1) :=
      AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 hax)
    have h₂ : -(c : B) + (-P.d a₀ + b) ∈ P.filtB (s + n + 1) :=
      AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 hcb)
    refine ⟨a₀ + a₁, add_mem a₀.2 (P.antitone_filtA (by omega) ha₁), ?_, ?_⟩
    · convert sub_mem ha₁ h₁ using 1
      abel
    · convert neg_mem h₂ using 1
      rw [map_add, hac']
      abel
  · rintro ⟨a', ha', h, h'⟩
    have hd : P.d a' ∈ P.filtB (s + n) := by
      have := add_mem (P.antitone_filtB (by omega) h' : _ ∈ P.filtB (s + n)) b.2
      rwa [sub_add_cancel] at this
    have e₁ : (QuotientAddGroup.mk (⟨a', ha'⟩ : P.filtA s) : gr P.filtA s) =
        QuotientAddGroup.mk a :=
      QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 h)
    have e₂ : (QuotientAddGroup.mk (⟨P.d a', hd⟩ : P.filtB (s + n)) : gr P.filtB (s + n)) =
        QuotientAddGroup.mk b :=
      QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 h')
    exact e₁ ▸ e₂ ▸ P.isExtension_mk n hn ⟨a', ha'⟩ hd

end RefinedNotions

namespace SSet.SyntheticSpectra

variable {Sp : SSet.{u}} [Preadditive (hoFunctor.obj Sp)] [HasZeroObject (hoFunctor.obj Sp)]
  [HasShift (hoFunctor.obj Sp) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj Sp) n).Additive]
  [Pretriangulated (hoFunctor.obj Sp)] [MonoidalCategory (hoFunctor.obj Sp)]
  [SymmetricCategory (hoFunctor.obj Sp)] [MonoidalPreadditive (hoFunctor.obj Sp)]
  [(curriedTensor (hoFunctor.obj Sp)).CommShift₂Int]
  [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ]
  {H : hoFunctor.obj Sp} (S : SyntheticSpectra.{w} Sp H)

/-- `id_A` is trivial on `νH_{*,*}` iff `νH_{k,w}A = 0` in every bigrading `(k, w)`.
Catalogue: ht-con-the-f-extension-spectral-sequence-for-hf2-synthetic-spectra. -/
theorem trivialOnSyntheticHomology_id_iff (A : hoFunctor.obj S.carrier) :
    S.TrivialOnSyntheticHomology (𝟙 A) ↔
      ∀ (k w : ℤ) (g : S.nu.bigradedSphere k w ⟶ S.nu.obj H ⊗ A), g = 0 := by
  simp only [TrivialOnSyntheticHomology, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- A map followed by a map trivial on `νH_{*,*}` has synthetic Adams filtration `≥ 1`.
Catalogue: ht-con-the-f-extension-spectral-sequence-for-hf2-synthetic-spectra. -/
theorem hasSyntheticAdamsFiltrationGE_one_comp {A Z B : hoFunctor.obj S.carrier} (α : A ⟶ Z)
    {h : Z ⟶ B} (hh : S.TrivialOnSyntheticHomology h) :
    S.HasSyntheticAdamsFiltrationGE 1 (α ≫ h) :=
  .comp α h (.zero α) hh

/-- `F^s π_{k,w} X` is all of `π_{k,w} X` for `s ≤ 0`.
Catalogue: ht-con-the-f-extension-spectral-sequence-for-hf2-synthetic-spectra. -/
theorem syntheticAdamsFiltrationSubgroup_of_nonpos (X : hoFunctor.obj S.carrier) (k w s : ℤ)
    (hs : s ≤ 0) : S.syntheticAdamsFiltrationSubgroup X k w s = ⊤ :=
  eq_top_iff.2 fun α _ => AddSubgroup.subset_closure ⟨0, by omega, .zero α⟩

/-- `d_0^f[α] = [α ≫ f]`: the first differential of the synthetic `f`-ESS is `π_{k,w} f` on
associated gradeds.
Catalogue: ht-con-the-f-extension-spectral-sequence-for-hf2-synthetic-spectra. -/
theorem syntheticExtensionComplex_isExtension_zero {X Y : hoFunctor.obj S.carrier} (f : X ⟶ Y)
    (k w s : ℤ) (α : (S.syntheticExtensionComplex f k w).filtA s)
    (hf : (α : S.nu.bigradedSphere k w ⟶ X) ≫ f ∈
      (S.syntheticExtensionComplex f k w).filtB (s + 0)) :
    (S.syntheticExtensionComplex f k w).IsExtension 0
      (QuotientAddGroup.mk α :
        FilteredTwoTermComplex.gr (S.syntheticExtensionComplex f k w).filtA s)
      (QuotientAddGroup.mk (⟨(α : S.nu.bigradedSphere k w ⟶ X) ≫ f, hf⟩ :
        (S.syntheticExtensionComplex f k w).filtB (s + 0))) := by
  have hK : α ∈ (S.syntheticExtensionComplex f k w).extCyclesPre (0 - 1) s :=
    AddSubgroup.mem_addSubgroupOf.2 (by
      rw [AddSubgroup.mem_comap, show s + (0 - 1) + 1 = s + 0 by ring]; exact hf)
  exact ⟨le_rfl, ⟨α, hK, rfl⟩, AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _
    (⟨α, hK⟩ : (S.syntheticExtensionComplex f k w).extCyclesPre (0 - 1) s)⟩

/-- Example 5.8(2): `d^{f̂₂}_2(h₀h₄²) = λ h₀p` for `f̂ = [h₂] : S^{3,4} → S^{0,0}`, `h₀h₄²` in
`(3, 33, 33)`, `h₀p` in `(5, 38, 38)`, `k = 1`, satisfies the gradings.
Catalogue: ht-not-grading-constraints-for-a-displayed-synthetic-extension-equa. -/
theorem syntheticExtensionGrading_example_5_8_two :
    SyntheticExtensionGrading 3 4 2 1 3 33 33 5 38 38 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- Example 5.8(1): `d^{f,E₂}_1(h₅) = h₂h₅` (`k = 0`), `h₅` in `(1, 32, 32)`, `h₂h₅` in
`(2, 36, 36)`, for `f̂` of tridegree shift `(3, 4)` (LWX Example 5.8(1)).
Catalogue: ht-not-grading-constraints-for-a-displayed-synthetic-extension-equa. -/
theorem syntheticExtensionGrading_example_5_8_one :
    SyntheticExtensionGrading 3 4 1 0 1 32 32 2 36 36 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- `λ` lowers the weight: `y` in weight `w₁ + w - k = 36` does not fit `λ^1 y` of Example 5.8(2).
Catalogue: ht-not-grading-constraints-for-a-displayed-synthetic-extension-equa. -/
theorem not_syntheticExtensionGrading_weight_raised :
    ¬ SyntheticExtensionGrading 3 4 2 1 3 33 33 5 38 36 :=
  fun h => by have := h.weight; norm_num at this

/-- `id` is a mod-`λ^k` reduction of `id`.
Catalogue: ht-not-the-mod-r-1-reduction-map-f-r-1-and-its-extension-spectral-s. -/
theorem isModLambdaPowReduction_id (k : ℕ) (A : hoFunctor.obj S.carrier) :
    S.IsModLambdaPowReduction k (𝟙 A) (𝟙 _) :=
  ⟨𝟙 _, (MonoidalCategory.whiskerLeft_id _ _).symm, rfl, rfl⟩

/-- A mod-`λ^k` reduction `φ` of `g` commutes with the reductions `A → A/λ^k`, `B → B/λ^k`.
Catalogue: ht-not-the-mod-r-1-reduction-map-f-r-1-and-its-extension-spectral-s. -/
theorem IsModLambdaPowReduction.comm_mor₂ {k : ℕ} {A B : hoFunctor.obj S.carrier} {g : A ⟶ B}
    {φ : S.modLambdaPow k A ⟶ S.modLambdaPow k B} (h : S.IsModLambdaPowReduction k g φ) :
    (S.modLambdaPowTriangle k A).mor₂ ≫ φ = g ≫ (S.modLambdaPowTriangle k B).mor₂ := by
  obtain ⟨u, -, h₂, h₃⟩ := h
  rw [← h₂, ← h₃]
  exact u.comm₂

/-- Mod-`λ^k` reductions compose: `φ ≫ φ'` reduces `g ≫ g'`.
Catalogue: ht-not-the-mod-r-1-reduction-map-f-r-1-and-its-extension-spectral-s. -/
theorem isModLambdaPowReduction_comp {k : ℕ} {A B D : hoFunctor.obj S.carrier} {g : A ⟶ B}
    {g' : B ⟶ D} {φ : S.modLambdaPow k A ⟶ S.modLambdaPow k B}
    {φ' : S.modLambdaPow k B ⟶ S.modLambdaPow k D} (h : S.IsModLambdaPowReduction k g φ)
    (h' : S.IsModLambdaPowReduction k g' φ') : S.IsModLambdaPowReduction k (g ≫ g') (φ ≫ φ') := by
  obtain ⟨u, h₁, h₂, h₃⟩ := h
  obtain ⟨u', h₁', h₂', h₃'⟩ := h'
  exact ⟨u ≫ u', by rw [comp_hom₁, h₁, h₁', MonoidalCategory.whiskerLeft_comp]; rfl,
    by rw [comp_hom₂, h₂, h₂']; rfl, by rw [comp_hom₃, h₃, h₃']⟩

/-- A class `α ∈ F^s` with `φ ∘ α ∈ F^{s+n}` gives `d^φ_n[α] = [φ ∘ α]` (`n ≥ 0`).
Catalogue: ht-def-f-er-extension. -/
theorem syntheticExtensionComplex_isExtension {A B : hoFunctor.obj S.carrier} (φ : A ⟶ B)
    (k w s n : ℤ) (hn : 0 ≤ n) (α : (S.syntheticExtensionComplex φ k w).filtA s)
    (hα : (α : S.nu.bigradedSphere k w ⟶ A) ≫ φ ∈
      (S.syntheticExtensionComplex φ k w).filtB (s + n)) :
    (S.syntheticExtensionComplex φ k w).IsExtension n
      (QuotientAddGroup.mk α :
        FilteredTwoTermComplex.gr (S.syntheticExtensionComplex φ k w).filtA s)
      (QuotientAddGroup.mk (⟨(α : S.nu.bigradedSphere k w ⟶ A) ≫ φ, hα⟩ :
        (S.syntheticExtensionComplex φ k w).filtB (s + n))) := by
  have hK : α ∈ (S.syntheticExtensionComplex φ k w).extCyclesPre (n - 1) s :=
    AddSubgroup.mem_addSubgroupOf.2 (by
      rw [AddSubgroup.mem_comap, show s + (n - 1) + 1 = s + n by ring]; exact hα)
  exact ⟨hn, ⟨α, hK, rfl⟩, AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _
    (⟨α, hK⟩ : (S.syntheticExtensionComplex φ k w).extCyclesPre (n - 1) s)⟩

open ComplementaryLemmas

/-- `λᵏ` on `A` is `λᵏ` on `𝟙`, smashed with `A`. -/
theorem _root_.ComplementaryLemmas.exists_lambdaPowBigraded_eq (k : ℕ) :
    ∃ ℓ : (S.nu.obj ((𝟙_ _)⟦-(k : ℤ)⟧))⟦(k : ℤ)⟧ ⟶ 𝟙_ _, ∀ X, S.lambdaPowBigraded k X =
      ℓ ▷ X ≫ (λ_ X).hom := by
  induction k with
  | zero => exact ⟨_, fun X => Category.comp_id _⟩
  | succ k ih =>
    obtain ⟨ℓ, hℓ⟩ := ih
    refine ⟨_, fun X => (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)).trans (lambda_step _ (S.lambda ≫
      S.nu.map ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by norm_num)).hom.app _) ≫
        inv (Functor.LaxMonoidal.ε S.nu)) ℓ (S.lambdaPowSourceIso k X) (S.lambdaPow k X) (hℓ X))⟩
    exact whiskerRight_comp_three _ _ _ _

/-- The objects `A/λᵏ` and `𝟙/λᵏ ⊗ A` are isomorphic, and `𝟙/λᵏ ⊗ g` is a reduction of `g`. -/
theorem _root_.ComplementaryLemmas.exists_modLambdaPow_iso (k : ℕ) :
    ∃ a : ∀ A, S.modLambdaPow k (𝟙_ _) ⊗ A ≅ S.modLambdaPow k A, ∀ {A B} (g : A ⟶ B),
      S.IsModLambdaPowReduction k g
        ((a A).inv ≫ S.modLambdaPow k (𝟙_ _) ◁ g ≫ (a B).hom) := by
  obtain ⟨ℓ, hℓ⟩ := exists_lambdaPowBigraded_eq S k
  have hT : ∀ A, S.modLambdaPowTriangle k A ∈ distTriang _ := fun A =>
    (distinguished_cocone_triangle (S.lambdaPowBigraded k A)).choose_spec.choose_spec.choose_spec
  obtain ⟨a, ha⟩ := exists_cofibre_iso ℓ (fun A => S.modLambdaPow k A)
    (fun A => (S.modLambdaPowTriangle k A).mor₂) (fun A => (S.modLambdaPowTriangle k A).mor₃)
    (fun A => hℓ A ▸ hT A)
  refine ⟨a, fun {A B} g => ?_⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := ha g
  exact ⟨{ hom₁ := u.hom₁, hom₂ := u.hom₂, hom₃ := u.hom₃,
           comm₁ := (congrArg (· ≫ _) (hℓ A)).trans (u.comm₁.trans (congrArg (_ ≫ ·) (hℓ B).symm)),
           comm₂ := u.comm₂, comm₃ := u.comm₃ }, h₁, h₂, h₃⟩

/-- `f̂_{r-1}` commutes with the reductions `νX → νX/λ^{r-1}` and `Σ^{0,-e}νY → Σ^{0,-e}νY/λ^{r-1}`.
Catalogue: ht-not-the-mod-r-1-reduction-map-f-r-1-and-its-extension-spectral-s. -/
theorem _root_.ComplementaryLemmas.reduction_pageMap {A B : hoFunctor.obj S.carrier} {e : ℕ}
    (g : A ⟶ S.lambdaPowSource e B) (r : WithTop ℤ) :
    (λ_ A).inv ≫ toPageUnit S r ▷ A ≫ pageMap S g r =
      (g ≫ (S.lambdaPowSourceIso e B).hom) ≫ (λ_ _).inv ≫ toPageUnit S r ▷ _ :=
  reduction_naturality _ _

omit [SymmetricCategory (hoFunctor.obj Sp)] [MonoidalPreadditive (hoFunctor.obj Sp)]
  [(curriedTensor (hoFunctor.obj Sp)).CommShift₂Int]
  [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ] in
/-- If `[𝕊, H]` has one element, as in the zero category `h(Δ⁰)`, there is no Adams resolution over
`H` (`unitH ≠ 0`), hence no `(f, E_r)`-extension.
Catalogue: ht-def-f-er-extension. -/
theorem isEmpty_adamsResolution_of_subsingleton {p : ℕ} [Fact p.Prime] (X : hoFunctor.obj Sp)
    [Subsingleton (𝟙_ (hoFunctor.obj Sp) ⟶ H)] : IsEmpty (AdamsResolution p H X) :=
  ⟨fun R => R.unitH_ne_zero (Subsingleton.elim _ _)⟩

variable {X Y : hoFunctor.obj Sp} {f : X ⟶ Y} {RX : AdamsResolution 2 H X}
  {RY : AdamsResolution 2 H Y}
  {g : S.nu.obj X ⟶ S.lambdaPowSource (adamsIndicator H f) (S.nu.obj Y)} {r : WithTop ℤ} {n : ℕ}
  {s t : ℤ}
  (x : (RX.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).truncCyclesE2
    (r + (-1 : ℤ)) 1 s (s - t))
  (y : (RY.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).truncCyclesE2
    (r + ((adamsIndicator H f : ℤ) - n - 1 : ℤ)) (1 + n - adamsIndicator H f) (s + n) (s - t))

/-- The target of an `(f, E_r)`-extension is a value of `f̂_{r-1}`: the class that `λ^{n-e(f)}y`
detects is `f̂_{r-1} ∘ α'` modulo `F^{s+n+1}`, where `α'` is the class that `x` detects, modulo
`F^{s+1}`.
Catalogue: ht-def-f-er-extension. -/
theorem isFErExtension_iff : S.IsFErExtension RX RY g r n x y ↔
    S.IsSyntheticLift f g ∧ adamsIndicator H f ≤ n ∧
      ((n + 2 - adamsIndicator H f : ℤ) : WithTop ℤ) ≤ r ∧
      ∃ (α : S.nu.bigradedSphere (t - s) t ⟶ pageUnit S r ⊗ S.nu.obj X)
        (β : S.nu.bigradedSphere (t - s) t ⟶ pageUnit S r ⊗ _ ⊗ S.nu.obj Y),
        α ∈ S.syntheticAdamsFiltrationSubgroup _ _ _ s ∧
        β ∈ S.syntheticAdamsFiltrationSubgroup _ _ _ (s + n) ∧
        IsDetectedByLambdaPow S RX r (W := 𝟭 _) (fun A => 𝟙 A) 0 (by ring) (by push_cast; ring)
          x.1 α ∧
        IsDetectedByLambdaPow S RY r (W := tensorLeft _) (S.lambdaPowBigraded (adamsIndicator H f))
          n (by ring) (by ring) y.1 β ∧
        ∃ α' ∈ S.syntheticAdamsFiltrationSubgroup _ _ _ s,
          α' - α ∈ S.syntheticAdamsFiltrationSubgroup _ _ _ (s + 1) ∧
          α' ≫ pageMap S g r - β ∈ S.syntheticAdamsFiltrationSubgroup _ _ _ (s + n + 1) := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨α, β, hα, hβ, h⟩
    exact ⟨α, β, α.2, β.2, hα, hβ, (RefinedNotions.isExtension_mk_iff _ (by positivity) α β).1 h⟩
  · rintro ⟨α, β, hα, hβ, hx, hy, h⟩
    exact ⟨⟨α, hα⟩, ⟨β, hβ⟩, hx, hy,
      (RefinedNotions.isExtension_mk_iff _ (by positivity) ⟨α, hα⟩ ⟨β, hβ⟩).2 h⟩

/-- No `(f, E_r)`-extension is shorter than `e(f)`: `d^{f,E_r}_n` with `n < e(f)` never holds.
Catalogue: ht-def-f-er-extension. -/
theorem not_isFErExtension_of_lt (hn : n < adamsIndicator H f) :
    ¬ S.IsFErExtension RX RY g r n x y :=
  fun h => by have := h.2.1; omega

/-- `d^{f,E_r}_n(x) = 0` is never essential.
Catalogue: ht-def-f-er-extension. -/
theorem not_isEssentialFErExtension_zero : ¬ S.IsEssentialFErExtension RX RY g r n x 0 :=
  fun h => h.2 h.1

/-- `d^{f,E_r}_n(x) = y` when a class `α` is detected by `x` and `f̂_{r-1} ∘ α` by `λ^{n-e(f)}y`.
Catalogue: ht-def-f-er-extension. -/
theorem _root_.ComplementaryLemmas.isFErExtension_of_isDetectedByLambdaPow (hg : S.IsSyntheticLift f g)
    (he : adamsIndicator H f ≤ n) (hr : ((n + 2 - adamsIndicator H f : ℤ) : WithTop ℤ) ≤ r)
    (α : (S.syntheticExtensionComplex (pageMap S g r) (t - s) t).filtA s)
    (hα : α.1 ≫ pageMap S g r ∈
      (S.syntheticExtensionComplex (pageMap S g r) (t - s) t).filtB (s + n))
    (hx : IsDetectedByLambdaPow S RX r (W := 𝟭 _) (fun A => 𝟙 A) (k := t - s) (w := t) 0 (by ring)
      (by push_cast; ring) x.1 α.1)
    (hy : IsDetectedByLambdaPow S RY r (W := tensorLeft _)
      (S.lambdaPowBigraded (adamsIndicator H f)) (k := t - s) (w := t) n (by ring) (by ring) y.1
      (α.1 ≫ pageMap S g r)) : S.IsFErExtension RX RY g r n x y :=
  ⟨hg, he, hr, α, ⟨_, hα⟩, hx, hy,
    S.syntheticExtensionComplex_isExtension _ _ _ _ _ (Int.natCast_nonneg n) α hα⟩

/-- The map `f̂ = 0` has no essential `(f, E_r)`-extension.
Catalogue: ht-def-f-er-extension. -/
theorem not_isEssentialFErExtension_of_eq_zero (hg : g = 0) :
    ¬ S.IsEssentialFErExtension RX RY g r n x y := by
  rintro ⟨⟨hl, he, hr, α, -, hα, -⟩, h⟩
  have hs : 0 ≤ s := by
    obtain ⟨_, _, _, _, _, _, hβ, _⟩ := hα
    exact hβ.nonneg
  have h0 : α.1 ≫ pageMap S g r = 0 := by
    rw [pageMap, hg, zero_comp, MonoidalPreadditive.whiskerLeft_zero, comp_zero]
  have hd := isDetectedByLambdaPow_zero S RY r (W := tensorLeft _)
    (S.lambdaPowBigraded (adamsIndicator H f)) (k := t - s) (w := t) (s := s + n) (m := s - t) n
    (by ring) (by ring) (by omega)
  exact h (isFErExtension_of_isDetectedByLambdaPow S x 0 hl he hr α (h0 ▸ zero_mem _) hα
    (h0.symm ▸ hd))

/-- Example 5.8(1), hypothesis form: for `f = ν : S³ → S⁰` with `e(ν) = 1`, Adams
resolutions of `S³`, `S⁰` and a synthetic map `ν̂` of `ν`, if `h₅` detects a class `α ∈ F^1` of
`π_{34,35}(νS³/λ)` and the Ext product `h₂h₅` detects `ν̂ ∘ α ∈ F^2`, then `d^{ν,E₂}_1(h₅) = h₂h₅`,
for `h₅ ∈ E₂^{1,35}(S³)` (`Ext^{1,32}` shifted by `3`) and `h₂h₅ ∈ E₂^{2,36}(S⁰)`.
Catalogue: ht-def-f-er-extension. -/
theorem isFErExtension_example_5_8_one
    {ν : (𝟙_ (hoFunctor.obj Sp))⟦(3 : ℤ)⟧ ⟶ 𝟙_ (hoFunctor.obj Sp)} (hν : adamsIndicator H ν = 1)
    {RX : AdamsResolution 2 H ((𝟙_ (hoFunctor.obj Sp))⟦(3 : ℤ)⟧)}
    {RY : AdamsResolution 2 H (𝟙_ (hoFunctor.obj Sp))}
    {g : S.nu.obj _ ⟶ S.lambdaPowSource (adamsIndicator H ν) (S.nu.obj _)}
    (hg : S.IsSyntheticLift ν g)
    (h₅ : (RX.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).truncCyclesE2
      (((2 : ℤ) : WithTop ℤ) + (-1 : ℤ)) 1 1 (1 - 35))
    (h₂h₅ : (RY.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).truncCyclesE2
      (((2 : ℤ) : WithTop ℤ) + ((adamsIndicator H ν : ℤ) - (1 : ℕ) - 1 : ℤ))
      (1 + (1 : ℕ) - adamsIndicator H ν) (1 + (1 : ℕ)) (1 - 35))
    (α : (S.syntheticExtensionComplex (pageMap S g (2 : ℤ)) (35 - 1) 35).filtA 1)
    (hα : α.1 ≫ pageMap S g (2 : ℤ) ∈
      (S.syntheticExtensionComplex (pageMap S g (2 : ℤ)) (35 - 1) 35).filtB (1 + (1 : ℕ)))
    (hx : IsDetectedByLambdaPow S RX (2 : ℤ) (W := 𝟭 _) (fun A => 𝟙 A) (k := 35 - 1) (w := 35) 0
      (by norm_num) (by norm_num) h₅.1 α.1)
    (hy : IsDetectedByLambdaPow S RY (2 : ℤ) (W := tensorLeft _)
      (S.lambdaPowBigraded (adamsIndicator H ν)) (k := 35 - 1) (w := 35) 1 (by norm_num)
      (by norm_num) h₂h₅.1 (α.1 ≫ pageMap S g (2 : ℤ))) :
    S.IsFErExtension RX RY g (2 : ℤ) 1 h₅ h₂h₅ :=
  isFErExtension_of_isDetectedByLambdaPow S h₅ h₂h₅ hg hν.le
    (by rw [hν]; exact WithTop.coe_le_coe.2 (by norm_num)) α hα hx hy

/-- In the range `e(f) ≤ n ≤ r - 2 + e(f)`, `d^{f,E_r}_n(0) = 0`.
Catalogue: ht-def-f-er-extension. -/
theorem isFErExtension_zero (hg : S.IsSyntheticLift f g) (he : adamsIndicator H f ≤ n)
    (hr : ((n + 2 - adamsIndicator H f : ℤ) : WithTop ℤ) ≤ r) (hs : 0 ≤ s) :
    S.IsFErExtension RX RY g r n (s := s) (t := t) 0 0 := by
  refine isFErExtension_of_isDetectedByLambdaPow S 0 0 hg he hr 0 ?_
    (isDetectedByLambdaPow_zero S RX r _ _ _ _ hs) ?_
  · exact (zero_comp (C := hoFunctor.obj S.carrier)) ▸ zero_mem _
  · have := isDetectedByLambdaPow_zero S RY r (W := tensorLeft _)
      (S.lambdaPowBigraded (adamsIndicator H f)) (k := t - s) (w := t) (s := s + n) (m := s - t) n
      (by ring) (by ring) (by omega)
    exact (zero_comp (C := hoFunctor.obj S.carrier)).symm ▸ this

omit [SymmetricCategory (hoFunctor.obj Sp)] [MonoidalPreadditive (hoFunctor.obj Sp)]
  [(curriedTensor (hoFunctor.obj Sp)).CommShift₂Int]
  [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ] in
/-- The Hurewicz image of `a ∈ π_tX` lies in `Z_N/B_M` for all `N, M > 0`.
Catalogue: ht-def-f-er-extension. -/
theorem _root_.ComplementaryLemmas.hurewiczE2_mem {m : ℤ} (h : t + m = 0) (a : (𝟙_ _)⟦t⟧ ⟶ X)
    {N : WithTop ℤ} {M : ℤ} (hN : 0 < N) (hM : 0 < M) :
    (QuotientAddGroup.mk' _ ⟨hurewiczE1 RX h a, hurewiczE1_mem RX h a _⟩ :
      (RX.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).page 2 0 m) ∈
    (RX.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).truncCyclesE2 N M 0 m := by
  have key : ∀ l : ℕ, (QuotientAddGroup.mk' _ ⟨hurewiczE1 RX h a, hurewiczE1_mem RX h a _⟩ :
      (RX.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).page 2 0 m) ∈
    (RX.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).cyclesE2 l 0 m := fun l =>
    ⟨_, AddSubgroup.mem_addSubgroupOf.2 (hurewiczE1_mem RX h a l), rfl⟩
  rw [ExactCouple.truncCyclesE2, if_pos ⟨hN, hM⟩]
  induction N using WithTop.recTopCoe with
  | top => exact AddSubgroup.mem_iInf.2 key
  | coe N => exact key _

/-- For `f` of Adams filtration `0` and `a ∈ π_tX`, `d^{f,E_r}_0` takes the Hurewicz image of `a` to
that of `f ∘ a`.
Catalogue: ht-def-f-er-extension. -/
theorem _root_.ComplementaryLemmas.isFErExtension_hurewicz (hf : adamsIndicator H f = 0)
    (hg : S.IsSyntheticLift f g) (hr : ((2 : ℤ) : WithTop ℤ) ≤ r) (a : (𝟙_ _)⟦t⟧ ⟶ X)
    (x : (RX.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).truncCyclesE2
      (r + (-1 : ℤ)) 1 0 (0 - t))
    (y : (RY.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).truncCyclesE2
      (r + ((adamsIndicator H f : ℤ) - (0 : ℕ) - 1 : ℤ)) (1 + (0 : ℕ) - adamsIndicator H f)
      (0 + (0 : ℕ)) (0 - t))
    (hx : x.1 = QuotientAddGroup.mk' _ ⟨hurewiczE1 RX (by ring) a, hurewiczE1_mem RX _ a _⟩)
    (hy : y.1 = QuotientAddGroup.mk' _
      ⟨hurewiczE1 RY (by ring) (a ≫ f), hurewiczE1_mem RY _ (a ≫ f) _⟩) :
    S.IsFErExtension RX RY g r 0 x y := by
  have key : ∀ (e : ℕ) (_ : e = 0) (g : S.nu.obj X ⟶ S.lambdaPowSource e (S.nu.obj Y))
      (_ : S.nu.map f = g ≫ S.lambdaPow e (S.nu.obj Y)), IsDetectedByLambdaPow S RY r
        (W := tensorLeft _) (S.lambdaPowBigraded e) (k := t - 0) (w := t) (s := 0) (m := 0 - t) 0
        (by ring) (by push_cast; ring) (QuotientAddGroup.mk' _
          ⟨hurewiczE1 RY (by ring) (a ≫ f), hurewiczE1_mem RY _ (a ≫ f) _⟩)
        (nuClass S r (by ring) a ≫ pageMap S g r) := by
    rintro _ rfl g hg
    exact isDetectedByLambdaPow_nuClass_comp S RY r _ _ _ a f g hg
  refine isFErExtension_of_isDetectedByLambdaPow S x y hg hf.le ?_
    ⟨nuClass S r (by ring) a, ?_⟩ ?_ ?_ ?_
  · rw [hf]
    exact hr
  · exact (S.syntheticAdamsFiltrationSubgroup_of_nonpos _ _ _ 0 le_rfl).ge (AddSubgroup.mem_top _)
  · exact (S.syntheticAdamsFiltrationSubgroup_of_nonpos _ _ _ (0 + (0 : ℕ)) le_rfl).ge
      (AddSubgroup.mem_top _)
  · rw [hx]
    exact isDetectedByLambdaPow_nuClass S RX r _ _ _ a
  · rw [hy]
    exact key _ hf g hg

variable (a b m : ℕ)
  (x' : (RX.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).truncCyclesE2
    (r + (-a : ℤ) + (-1 : ℤ)) 1 (s + a) (s + a - (t + a)))
  (y' : (RY.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).truncCyclesE2
    (r + (-a : ℤ) + ((adamsIndicator H f : ℤ) - m - 1 : ℤ)) (1 + m - adamsIndicator H f)
    (s + a + m) (s + a - (t + a)))

/-- A crossing target `y'` must survive past `B_{1+n-b-e}`: if `y' ∈ B_{1+n-b-e}` there is no
crossing through `y'`.
Catalogue: ht-def-crossing-of-an-f-er-extension. -/
theorem not_isFErCrossing_of_mem_boundaries
    (hy : y'.1 ∈ (RY.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).boundariesE2
      (1 + n - b - adamsIndicator H f) (s + a + m) (s + a - (t + a))) :
    ¬ S.IsFErCrossing RX RY g r n x y a b m x' y' :=
  fun h => h.2.2.2.2.2 hy

/-- `(f, E_2)`-extensions have no crossings (`0 < a ≤ r - 2` is empty for `r ≤ 2`).
Catalogue: ht-def-crossing-of-an-f-er-extension. -/
theorem not_isFErCrossing_of_le_two (hr : r ≤ ((2 : ℤ) : WithTop ℤ)) :
    ¬ S.IsFErCrossing RX RY g r n x y a b m x' y' :=
  fun h => by have h1 := h.2.1; have h2 := WithTop.coe_le_coe.1 (h.2.2.1.trans hr); omega

/-- A crossing forces `r ≥ 3`.
Catalogue: ht-def-crossing-of-an-f-er-extension. -/
theorem IsFErCrossing.three_le (h : S.IsFErCrossing RX RY g r n x y a b m x' y') :
    ((3 : ℤ) : WithTop ℤ) ≤ r :=
  le_trans (WithTop.coe_le_coe.2 (by have := h.2.1; omega)) h.2.2.1

/-- `b` beyond `n - a - e(f)` gives no crossing.
Catalogue: ht-def-crossing-of-an-f-er-extension. -/
theorem not_isFErCrossing_of_lt (hb : n < a + b + adamsIndicator H f) :
    ¬ S.IsFErCrossing RX RY g r n x y a b m x' y' := fun h => by
  have h₁ := h.2.2.2.1
  have h₂ := h.2.2.2.2.1.1.2.1
  omega

/-- No crossing has target `y' = 0`: the page-`(r - a)` extension `d(x') = 0` is not essential.
Catalogue: ht-def-crossing-of-an-f-er-extension. -/
theorem not_isFErCrossing_zero : ¬ S.IsFErCrossing RX RY g r n x y a b m x' 0 :=
  fun h => S.not_isEssentialFErExtension_zero x' h.2.2.2.2.1

/-- The map `f̂ = 0` has no crossings: the extension on the page `r - a` is one of the same `f̂`.
Catalogue: ht-def-crossing-of-an-f-er-extension. -/
theorem not_isFErCrossing_of_eq_zero (hg : g = 0) :
    ¬ S.IsFErCrossing RX RY g r n x y a b m x' y' := fun h =>
  S.not_isEssentialFErExtension_of_eq_zero x' y' hg h.2.2.2.2.1

/-- A crossing is a crossing *of an `(f, E_r)`-extension*, and its own extension is essential.
Catalogue: ht-def-crossing-of-an-f-er-extension. -/
theorem IsFErCrossing.isFErExtension_and_essential
    (h : S.IsFErCrossing RX RY g r n x y a b m x' y') : S.IsFErExtension RX RY g r n x y ∧
      S.IsEssentialFErExtension RX RY g (r + (-a : ℤ)) m x' y' :=
  ⟨h.1, h.2.2.2.2.1⟩

variable {A B : hoFunctor.obj S.carrier}

/-- Every class is `λ^0`-divisible (`λ^0 = id`).
Catalogue: ht-def-maximal-alpha-extension-chua. -/
theorem isLambdaPowDivisible_zero_index {P : hoFunctor.obj S.carrier} (z : P ⟶ B) :
    S.IsLambdaPowDivisible 0 z :=
  ⟨z, (Category.comp_id z).symm⟩

/-- Remark 6.10, first half: if some lift `[x']` has `α[x'] = 0`, then `0` is a maximal
`α`-extension of `x'` (`0` is the most `λ`-divisible class).
Catalogue: ht-def-maximal-alpha-extension-chua. -/
theorem isMaximalExtension_zero {A₁ : hoFunctor.obj S.carrier} (α : A ⟶ B) (ρ : A ⟶ A₁)
    {k w : ℤ} (x' : S.nu.bigradedSphere k w ⟶ A₁) (l : S.nu.bigradedSphere k w ⟶ A)
    (hl : l ≫ ρ = x') (hα : l ≫ α = 0) : S.IsMaximalExtension α ρ x' 0 :=
  ⟨l, hl, hα, fun _ _ _ _ => ⟨0, Limits.zero_comp.symm⟩⟩

/-- Remark 6.10, second half: if some lift has `α[x'] = 0`, a class not divisible by `λ^j`, for
any `j`, is not a maximal `α`-extension of `x'`, since `0` is divisible by every `λ^j`. The class
of Remark 6.10 in `π_{14,18}` is `[λh₀d₀]` (Example 5.8(4)), which is divisible by `λ` once and
not by `λ²`: the source's case is the instance `j = 2`.
Catalogue: ht-def-maximal-alpha-extension-chua. -/
theorem not_isMaximalExtension_of_not_divisible {A₁ : hoFunctor.obj S.carrier} (α : A ⟶ B)
    (ρ : A ⟶ A₁) {k w : ℤ} (x' : S.nu.bigradedSphere k w ⟶ A₁) (l : S.nu.bigradedSphere k w ⟶ A)
    (hl : l ≫ ρ = x') (hα : l ≫ α = 0) (z : S.nu.bigradedSphere k w ⟶ B) {j : ℕ}
    (hz : ¬ S.IsLambdaPowDivisible j z) : ¬ S.IsMaximalExtension α ρ x' z :=
  fun ⟨_, _, _, hmax⟩ => hz (hmax l hl j (by rw [hα]; exact ⟨0, Limits.zero_comp.symm⟩))

end SSet.SyntheticSpectra
