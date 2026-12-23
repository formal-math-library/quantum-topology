import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization
import Canon.Lemmas.ClassicalLanglands.SixOperations.SplitSections
import Canon.Lemmas.RingTheory.TorsionCocycle
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Modules with quasi-coherent direct image along an immersion have split sections

Let `j : Z ⟶ Y` be an immersion into a locally Noetherian scheme and `M` a module on `Z` over any
sheaf of rings whose direct image is quasi-coherent over `O_Y`. On an affine open `U` of `Z` inside
the preimage of an affine `V`, sections over the traces of basic opens of `V` are fractions with
numerators killed locally by powers of the ideal of `U`, so cocycles of `M` are coboundaries: there
is no need for `j` to be a closed immersion, nor for its image to be closed in an affine open.

## Main results

* `AlgebraicGeometry.Scheme.Hom.app_surjective_of_le_coborderRange`
* `ClassicalLanglands.hasSplitSections_of_isQuasicoherent_pushforward`
-/

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {Z Y : Scheme.{u}} (j : Z ⟶ Y) [IsImmersion j]

/-- Functions on the trace of an affine open in which an immersion is closed extend. -/
theorem Hom.app_surjective_of_le_coborderRange {O : Y.Opens} (hO : IsAffineOpen O)
    (hle : O ≤ j.coborderRange) : Function.Surjective (j.app O) := by
  obtain ⟨O', rfl⟩ : ∃ O', j.coborderRange.ι ''ᵁ O' = O :=
    ⟨j.coborderRange.ι ⁻¹ᵁ O, by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.2 hle]⟩
  have hO' : IsAffineOpen O' :=
    (j.coborderRange.ι.isAffineOpen_iff_of_isOpenImmersion).1 hO
  have h : Function.Surjective ⇑(j.app (j.coborderRange.ι ''ᵁ O') ≫
      Z.presheaf.map (eqToHom <| j.liftCoborder_preimage O').op) := by
    rw [← liftCoborder_app]
    exact j.liftCoborder.app_surjective O' hO'
  exact Function.Surjective.of_comp_left
    (g := j.app (j.coborderRange.ι ''ᵁ O')) h
    (ConcreteCategory.bijective_of_isIso (Z.presheaf.map (eqToHom <| j.liftCoborder_preimage O').op)).1

variable {j}

omit [IsImmersion j] in
/-- A function restricting to zero on `D(f)` is killed by a power of `f`. -/
theorem exists_pow_mul_eq_zero_of_res_eq_zero {U : Z.Opens} (hU : IsAffineOpen U) (f x : Γ(Z, U))
    {O : Z.Opens} (hO : O = Z.basicOpen f) (h : O ≤ U)
    (hx : Z.presheaf.map (homOfLE h).op x = 0) : ∃ n : ℕ, f ^ n * x = 0 := by
  subst hO
  have := hU.isLocalization_basicOpen f
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers f) Γ(Z, Z.basicOpen f) x).1 hx
  exact ⟨n, hn⟩

/-- Near the trace, functions on `U` come from functions on `V` after clearing denominators. -/
theorem exists_appLE_eq_mul_pow {U : Z.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) (hUV : U ≤ j ⁻¹ᵁ V) (g : Γ(Y, V)) (hg : Y.basicOpen g ≤ j.coborderRange)
    (hgU : j ⁻¹ᵁ Y.basicOpen g ≤ U) (b : Γ(Z, U)) :
    ∃ (c : ℕ) (a : Γ(Y, V)), j.appLE V U hUV a = b * j.appLE V U hUV g ^ c := by
  obtain ⟨a', ha'⟩ := j.app_surjective_of_le_coborderRange (hV.basicOpen g) hg
    (Z.presheaf.map (homOfLE hgU).op b)
  have := hV.isLocalization_basicOpen g
  obtain ⟨⟨a, _, c, rfl⟩, hc⟩ := IsLocalization.surj (Submonoid.powers g) a'
  replace hc : a' * Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op g ^ c =
      Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op a := by
    rw [← map_pow]
    exact hc
  have hres : ∀ x : Γ(Y, V), Z.presheaf.map (homOfLE hgU).op (j.appLE V U hUV x) =
      j.app (Y.basicOpen g) (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op x) := fun x ↦ by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, j.appLE_map,
      j.app_eq_appLE, j.map_appLE]
  obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_eq_zero hU (j.appLE V U hUV g)
    (j.appLE V U hUV a - b * j.appLE V U hUV g ^ c)
    (by rw [Scheme.basicOpen_appLE, inf_eq_right.2 hgU]) hgU (by
      rw [map_sub, map_mul, map_pow, hres, hres, ← ha', ← map_pow, ← map_mul, hc, sub_self])
  refine ⟨c + n, a * g ^ n, ?_⟩
  rw [map_mul, map_pow, pow_add, ← sub_eq_zero, ← hn]
  ring

end AlgebraicGeometry.Scheme

namespace ClassicalLanglands

variable {Z Y : Scheme.{u}} {R' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}} (j : Z ⟶ Y)
  [IsImmersion j] [IsLocallyNoetherian Y]
  (θ : Y.ringCatSheaf ⟶ ((Opens.map j.base).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Z)).obj R')
  (M : SheafOfModules.{u} R')

/-- The direct image of a module over `R'` as a module over the structure sheaf. -/
abbrev imageModules : Y.Modules :=
  (SheafOfModules.pushforward.{u} θ).obj M

variable [hM : (imageModules j θ M).IsQuasicoherent]

include hM in
/-- **Cocycles on traces are coboundaries.** -/
theorem exists_res_sub_res_eq_of_cocycle {U : Z.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) (hUV : U ≤ j ⁻¹ᵁ V) {κ : Type u} [Finite κ] (g : κ → Γ(Y, V))
    (hg : ∀ k, Y.basicOpen (g k) ≤ j.coborderRange) (hgU : ∀ k, j ⁻¹ᵁ Y.basicOpen (g k) ≤ U)
    (hcov : U ≤ ⨆ k, j ⁻¹ᵁ Y.basicOpen (g k))
    (d : ∀ k l, Γ(imageModules j θ M, Y.basicOpen (g k) ⊓ Y.basicOpen (g l)))
    (hd : ∀ k l p (O : Y.Opens) (hkl : O ≤ Y.basicOpen (g k) ⊓ Y.basicOpen (g l))
      (hlp : O ≤ Y.basicOpen (g l) ⊓ Y.basicOpen (g p))
      (hkp : O ≤ Y.basicOpen (g k) ⊓ Y.basicOpen (g p)),
      (imageModules j θ M).res hkl (d k l) + (imageModules j θ M).res hlp (d l p) =
        (imageModules j θ M).res hkp (d k p)) :
    ∃ x : ∀ k, Γ(imageModules j θ M, Y.basicOpen (g k)), ∀ k l,
      (imageModules j θ M).res inf_le_left (x k) - (imageModules j θ M).res inf_le_right (x l) =
        d k l := by
  classical
  let N := imageModules j θ M
  have hloc := Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := N) hV
  have := Fintype.ofFinite κ
  -- `ρ` restricts functions from `V`
  let ρ : ∀ {O : Y.Opens}, O ≤ V → Γ(Y, V) →+* Γ(Y, O) := fun h ↦
    (Y.presheaf.map (homOfLE h).op).hom
  have hρ : ∀ {O O' : Y.Opens} (h : O ≤ V) (h' : O' ≤ O) (x : Γ(Y, V)),
      Y.presheaf.map (homOfLE h').op (ρ h x) = ρ (h'.trans h) x := fun h h' x ↦ by
    simp only [ρ, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have hunit : ∀ (f : Γ(Y, V)) {O : Y.Opens} (h : O ≤ V), O ≤ Y.basicOpen f → IsUnit (ρ h f) := by
    intro f O h h'
    rw [← hρ (Y.basicOpen_le f) h']
    exact (Y.toRingedSpace.isUnit_res_basicOpen f).map _
  have hresρ : ∀ {O O' : Y.Opens} (h : O ≤ V) (h' : O' ≤ O) (f : Γ(Y, V)) (y : Γ(N, O)),
      N.res h' (ρ h f • y) = ρ (h'.trans h) f • N.res h' y := fun h h' f y ↦ by
    rw [Scheme.Modules.res_smul, hρ h h']
  have hadd : ∀ {O O' : Y.Opens} (h : O' ≤ O) (y y' : Γ(N, O)),
      N.res h (y + y') = N.res h y + N.res h y' := fun h y y' ↦ map_add _ _ _
  have hsub : ∀ {O O' : Y.Opens} (h : O' ≤ O) (y y' : Γ(N, O)),
      N.res h (y - y') = N.res h y - N.res h y' := fun h y y' ↦ map_sub _ _ _
  -- numerators for the cocycle
  have hle : ∀ k, Y.basicOpen (g k) ≤ V := fun k ↦ Y.basicOpen_le _
  have hlift : ∀ q : κ × κ, ∃ (n : ℕ) (t : Γ(N, V)),
      N.res (inf_le_left.trans (hle q.1)) t =
        ρ (inf_le_left.trans (hle q.1)) (g q.1 * g q.2) ^ n • d q.1 q.2 := fun q ↦ by
    have e := (Y.basicOpen_mul (g q.1) (g q.2)).le
    have e' := (Y.basicOpen_mul (g q.1) (g q.2)).ge
    obtain ⟨n, t, ht⟩ := hloc.exists_lift (g q.1 * g q.2) (N.res e (d q.1 q.2))
    refine ⟨n, t, ?_⟩
    rw [← Scheme.Modules.res_res (M := N) (Y.basicOpen_le (g q.1 * g q.2)) e' t, ht,
      ← map_pow, hresρ, Scheme.Modules.res_res, Scheme.Modules.res_self, map_pow]
  choose n t ht using hlift
  let e := Finset.univ.sup n
  obtain ⟨m, hm⟩ : ∃ m : κ → κ → Γ(N, V), ∀ k l (O : Y.Opens)
      (hO : O ≤ Y.basicOpen (g k) ⊓ Y.basicOpen (g l)) (hOV : O ≤ V),
      N.res hOV (m k l) = ρ hOV (g k * g l) ^ e • N.res hO (d k l) := by
    refine ⟨fun k l ↦ (g k * g l) ^ (e - n (k, l)) • t (k, l), fun k l O hO hOV ↦ ?_⟩
    have h1 := congrArg (N.res hO) (ht (k, l))
    rw [Scheme.Modules.res_res, ← map_pow, hresρ, map_pow] at h1
    rw [Scheme.Modules.res_smul, map_pow]
    refine (congrArg _ h1).trans ?_
    rw [← mul_smul, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup (f := n) (Finset.mem_univ (k, l)))]
  -- the cocycle identity holds after multiplying by a power of the product
  have hX : ∀ q : κ × κ × κ, ∃ N' : ℕ, (g q.1 * g q.2.1 * g q.2.2) ^ N' •
      (g q.2.2 ^ e • m q.1 q.2.1 + g q.1 ^ e • m q.2.1 q.2.2 - g q.2.1 ^ e • m q.1 q.2.2) = 0 := by
    rintro ⟨k, l, p⟩
    dsimp only
    refine hloc.exists_torsion _ _ ?_
    have hO : Y.basicOpen (g k * g l * g p) ≤
        Y.basicOpen (g k) ⊓ Y.basicOpen (g l) ⊓ Y.basicOpen (g p) := by
      rw [Y.basicOpen_mul, Y.basicOpen_mul]
    have hkl := hO.trans inf_le_left
    have hlp : Y.basicOpen (g k * g l * g p) ≤ Y.basicOpen (g l) ⊓ Y.basicOpen (g p) :=
      le_inf (hkl.trans inf_le_right) (hO.trans inf_le_right)
    have hkp : Y.basicOpen (g k * g l * g p) ≤ Y.basicOpen (g k) ⊓ Y.basicOpen (g p) :=
      le_inf (hkl.trans inf_le_left) (hO.trans inf_le_right)
    rw [hsub, hadd, Scheme.Modules.res_smul, Scheme.Modules.res_smul, Scheme.Modules.res_smul,
      hm k l _ hkl, hm l p _ hlp, hm k p _ hkp, ← hd k l p _ hkl hlp hkp]
    simp only [map_pow, map_mul, ρ]
    module
  choose N₀ hN₀ using hX
  let N₁ := Finset.univ.sup N₀
  -- torsion along the ideal of `U`
  have htor : ∀ a ∈ RingHom.ker (j.appLE V U hUV).hom, ∀ k l, ∃ n : ℕ,
      (g k * g l * a) ^ n • (g k * g l) ^ N₁ • m k l = 0 := by
    intro a ha k l
    refine hloc.exists_torsion _ _ ?_
    refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf R').obj M)
      (fun i : Empty ↦ i.elim) (j ⁻¹ᵁ Y.basicOpen (g k * g l * a)) (fun i ↦ i.elim) (fun z hz ↦ ?_)
      _ _ fun i ↦ i.elim
    rw [Y.basicOpen_mul, Y.basicOpen_mul] at hz
    have hzU : z ∈ U ⊓ j ⁻¹ᵁ Y.basicOpen a := ⟨hgU k hz.1.1, hz.2⟩
    rw [← Scheme.basicOpen_appLE j U V hUV, show j.appLE V U hUV a = 0 from ha,
      Scheme.basicOpen_zero] at hzU
    exact hzU.elim
  have hcov' : Ideal.span (Set.range fun k ↦ (j.appLE V U hUV).hom (g k)) = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro z hz
    obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (hcov hz)
    refine Opens.mem_iSup.2 ⟨⟨_, k, rfl⟩, ?_⟩
    change z ∈ Z.basicOpen (j.appLE V U hUV (g k))
    rw [Scheme.basicOpen_appLE]
    exact ⟨hz, hk⟩
  have := IsLocallyNoetherian.component_noetherian (X := Y) ⟨V, hV⟩
  obtain ⟨E, x, hx⟩ := RingHom.isFractionCoboundary_of_forall_exists_pow_smul_eq_zero
    (j.appLE V U hUV).hom (g := g) (M := Γ(N, V)) hcov'
    (fun b k ↦ Scheme.exists_appLE_eq_mul_pow hU hV hUV (g k) (hg k) (hgU k) b)
    (Ideal.fg_of_isNoetherianRing _) (e := e + N₁) (m := fun k l ↦ (g k * g l) ^ N₁ • m k l) htor
    (fun k l p ↦ by
      have h := congrArg ((g k * g l * g p) ^ (N₁ - N₀ (k, l, p)) • ·) (hN₀ (k, l, p))
      simp only [smul_smul, smul_zero, ← pow_add] at h
      rw [Nat.sub_add_cancel (Finset.le_sup (f := N₀) (Finset.mem_univ (k, l, p)))] at h
      linear_combination (norm := module) h)
  choose u hu using fun k ↦ ((hunit (g k) (hle k) le_rfl).pow (e + N₁ + E)).exists_left_inv
  refine ⟨fun k ↦ u k • N.res (hle k) (x k), fun k l ↦ ?_⟩
  let D := Y.basicOpen (g k) ⊓ Y.basicOpen (g l)
  have hDV : D ≤ V := inf_le_left.trans (hle k)
  refine ((((hunit (g k) hDV inf_le_left).pow (e + N₁ + E)).mul
    ((hunit (g l) hDV inf_le_right).pow (e + N₁ + E))).smul_left_cancel).1 ?_
  have h := congrArg (N.res hDV) (hx k l)
  simp only [Scheme.Modules.res_smul, hsub] at h
  rw [hm k l D le_rfl hDV, Scheme.Modules.res_self] at h
  have hk := congrArg (Y.presheaf.map (homOfLE (inf_le_left : D ≤ Y.basicOpen (g k))).op) (hu k)
  have hl := congrArg (Y.presheaf.map (homOfLE (inf_le_right : D ≤ Y.basicOpen (g l))).op) (hu l)
  rw [map_mul, map_pow, map_one, hρ] at hk hl
  rw [Scheme.Modules.res_smul, Scheme.Modules.res_smul, Scheme.Modules.res_res,
    Scheme.Modules.res_res, smul_sub, smul_smul, smul_smul, mul_comm (ρ hDV (g k) ^ _) (ρ hDV _ ^ _),
    mul_assoc, mul_comm (ρ hDV (g k) ^ _) _, hk, mul_one, mul_comm (ρ hDV (g l) ^ _) (ρ hDV _ ^ _),
    mul_assoc, mul_comm (ρ hDV (g l) ^ _) _, hl, mul_one]
  simp only [map_pow, map_mul] at h
  linear_combination (norm := module) -h

include hM in
/-- **Splitting.** A module with quasi-coherent direct image along an immersion has split sections
on the affine opens inside preimages of affine opens. -/
theorem hasSplitSections_of_isQuasicoherent_pushforward : HasSplitSections j M := by
  intro U hU V hV hUV a b hab s
  let F : TopCat.Sheaf AddCommGrpCat.{u} Z.toTopCat := (SheafOfModules.toSheaf R').obj M
  obtain ⟨O, hO, hOU⟩ := j.isEmbedding.isInducing.isOpen_iff.1 U.isOpen
  have hex : ∀ z : U, ∃ f : Γ(Y, V), Y.basicOpen f ≤ j.coborderRange ⊓ ⟨O, hO⟩ ∧
      j z.1 ∈ Y.basicOpen f := fun z ↦
    hV.exists_basicOpen_le (V := j.coborderRange ⊓ ⟨O, hO⟩)
      ⟨j z.1, subset_coborder (Set.mem_range_self z.1), (Set.ext_iff.1 hOU z.1).2 z.2⟩ (hUV z.2)
  choose f hf hzf using hex
  obtain ⟨T, hT⟩ := hU.isCompact.elim_finite_subcover
    (fun z : U ↦ ((j ⁻¹ᵁ Y.basicOpen (f z) : Z.Opens) : Set Z)) (fun z ↦ Opens.isOpen _)
    (fun z hz ↦ Set.mem_iUnion.2 ⟨⟨z, hz⟩, hzf ⟨z, hz⟩⟩)
  have hfU : ∀ k : T, j ⁻¹ᵁ Y.basicOpen (f k.1) ≤ U := fun k z hz ↦
    (Set.ext_iff.1 hOU z).1 (hf k.1 hz).2
  have hfW : ∀ k : T, Y.basicOpen (f k.1) ≤ j.coborderRange := fun k ↦ (hf k.1).trans inf_le_left
  -- traces of basic opens of `V` cut out `D a` and `D b` on each member of the cover
  choose ca α hα using fun k : T ↦
    Scheme.exists_appLE_eq_mul_pow hU hV hUV (f k.1) (hfW k) (hfU k) a
  choose cb β hβ using fun k : T ↦
    Scheme.exists_appLE_eq_mul_pow hU hV hUV (f k.1) (hfW k) (hfU k) b
  let g : T ⊕ T → Γ(Y, V) := Sum.elim (fun k ↦ f k.1 * α k) fun k ↦ f k.1 * β k
  have htrace : ∀ (k : T) (c : ℕ) (x : Γ(Z, U)) (y : Γ(Y, V)),
      j.appLE V U hUV y = x * j.appLE V U hUV (f k.1) ^ c →
      j ⁻¹ᵁ Y.basicOpen (f k.1 * y) = j ⁻¹ᵁ Y.basicOpen (f k.1) ⊓ Z.basicOpen x := by
    intro k c x y h
    have h1 : j ⁻¹ᵁ Y.basicOpen (f k.1 * y) =
        Z.basicOpen (j.appLE V U hUV (f k.1 * y)) := by
      rw [Scheme.basicOpen_appLE, inf_eq_right.2]
      rw [Y.basicOpen_mul]
      exact (j.preimage_mono inf_le_left).trans (hfU k)
    rw [h1, map_mul, h, ← mul_assoc, mul_comm _ x, mul_assoc, ← pow_succ', Z.basicOpen_mul,
      Z.basicOpen_pow _ (Nat.succ_pos c), Scheme.basicOpen_appLE, inf_eq_right.2 (hfU k), inf_comm]
  have hga : ∀ k, j ⁻¹ᵁ Y.basicOpen (g (.inl k)) ≤ Z.basicOpen a := fun k ↦
    (htrace k _ a _ (hα k)).trans_le inf_le_right
  have hgb : ∀ k, j ⁻¹ᵁ Y.basicOpen (g (.inr k)) ≤ Z.basicOpen b := fun k ↦
    (htrace k _ b _ (hβ k)).trans_le inf_le_right
  have hfg : ∀ q, ∃ k : T, Y.basicOpen (g q) ≤ Y.basicOpen (f k.1) := by
    rintro (k | k) <;> exact ⟨k, (Y.basicOpen_mul _ _).trans_le inf_le_left⟩
  have hcovT : ∀ z ∈ U, ∃ k : T, z ∈ j ⁻¹ᵁ Y.basicOpen (f k.1) := fun z hz ↦ by
    obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.1 (hT hz)
    exact ⟨⟨k, hk⟩, hzk⟩
  have hcova : Z.basicOpen a ≤ ⨆ k, j ⁻¹ᵁ Y.basicOpen (g (.inl k)) := fun z hz ↦ by
    obtain ⟨k, hk⟩ := hcovT z (Z.basicOpen_le a hz)
    exact Opens.mem_iSup.2 ⟨k, (htrace k _ a _ (hα k)).ge ⟨hk, hz⟩⟩
  have hcovb : Z.basicOpen b ≤ ⨆ k, j ⁻¹ᵁ Y.basicOpen (g (.inr k)) := fun z hz ↦ by
    obtain ⟨k, hk⟩ := hcovT z (Z.basicOpen_le b hz)
    exact Opens.mem_iSup.2 ⟨k, (htrace k _ b _ (hβ k)).ge ⟨hk, hz⟩⟩
  have hcov : U ≤ ⨆ q, j ⁻¹ᵁ Y.basicOpen (g q) := by
    have hab' : U ≤ Z.basicOpen a ⊔ Z.basicOpen b := by
      obtain ⟨p, q, hpq⟩ := hab
      calc U = Z.basicOpen (p * a + q * b) := by
            rw [hpq, Z.basicOpen_of_isUnit isUnit_one]
        _ ≤ _ := (Z.basicOpen_add_le _ _).trans <| sup_le_sup
            ((Z.basicOpen_mul p a).trans_le inf_le_right)
            ((Z.basicOpen_mul q b).trans_le inf_le_right)
    exact hab'.trans (sup_le (hcova.trans (iSup_le fun k ↦ le_iSup_of_le (Sum.inl k) le_rfl))
      (hcovb.trans (iSup_le fun k ↦ le_iSup_of_le (Sum.inr k) le_rfl)))
  -- the cocycle: `s` between the two sides, zero on each
  let d : ∀ p q, F.obj.obj (op (j ⁻¹ᵁ (Y.basicOpen (g p) ⊓ Y.basicOpen (g q)))) := fun p q ↦
    match p, q with
    | .inl k, .inr l => sheafRes F (le_inf ((j.preimage_mono inf_le_left).trans (hga k))
        ((j.preimage_mono inf_le_right).trans (hgb l))) s
    | .inr k, .inl l => -sheafRes F (le_inf ((j.preimage_mono inf_le_right).trans (hga l))
        ((j.preimage_mono inf_le_left).trans (hgb k))) s
    | .inl _, .inl _ => 0
    | .inr _, .inr _ => 0
  obtain ⟨x, hx⟩ := exists_res_sub_res_eq_of_cocycle j θ M hU hV hUV g
    (fun q ↦ (hfg q).elim fun k hk ↦ hk.trans (hfW k))
    (fun q ↦ (hfg q).elim fun k hk ↦ (j.preimage_mono hk).trans (hfU k)) hcov d
    (fun p q r O hpq hqr hpr ↦ by
      change sheafRes F (j.preimage_mono hpq) (d p q) + sheafRes F (j.preimage_mono hqr) (d q r) =
        sheafRes F (j.preimage_mono hpr) (d p r)
      rcases p with p | p <;> rcases q with q | q <;> rcases r with r | r <;>
        simp [d, sheafRes, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp])
  have hx' : ∀ p q, sheafRes F (j.preimage_mono inf_le_left) (x p) -
      sheafRes F (j.preimage_mono inf_le_right) (x q) = d p q := hx
  -- glue on each side
  have hagree : ∀ (h : T → T ⊕ T), (∀ k l, d (h k) (h l) = 0) → ∀ k l : T,
      sheafRes F (inf_le_left : j ⁻¹ᵁ Y.basicOpen (g (h k)) ⊓ j ⁻¹ᵁ Y.basicOpen (g (h l)) ≤ _)
        (x (h k)) =
      sheafRes F inf_le_right (x (h l)) := fun h h0 k l ↦ sub_eq_zero.1 ((hx' (h k) (h l)).trans
        (h0 k l))
  obtain ⟨xa, hxa, -⟩ := F.existsUnique_gluing' (fun k : T ↦ j ⁻¹ᵁ Y.basicOpen (g (.inl k)))
    (Z.basicOpen a) (fun k ↦ homOfLE (hga k)) hcova (fun k ↦ x (.inl k))
    (hagree Sum.inl fun _ _ ↦ rfl)
  obtain ⟨xb, hxb, -⟩ := F.existsUnique_gluing' (fun k : T ↦ j ⁻¹ᵁ Y.basicOpen (g (.inr k)))
    (Z.basicOpen b) (fun k ↦ homOfLE (hgb k)) hcovb (fun k ↦ x (.inr k))
    (hagree Sum.inr fun _ _ ↦ rfl)
  refine ⟨xa, xb, TopCat.Sheaf.eq_of_locally_eq' F
    (fun q : T × T ↦ j ⁻¹ᵁ (Y.basicOpen (g (.inl q.1)) ⊓ Y.basicOpen (g (.inr q.2)))) _
    (fun q ↦ homOfLE (le_inf ((j.preimage_mono inf_le_left).trans (hga q.1))
      ((j.preimage_mono inf_le_right).trans (hgb q.2)))) (fun z hz ↦ ?_) _ _ fun q ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (hcova hz.1)
    obtain ⟨l, hl⟩ := Opens.mem_iSup.1 (hcovb hz.2)
    exact Opens.mem_iSup.2 ⟨⟨k, l⟩, hk, hl⟩
  · refine Eq.trans ?_ (hx' (.inl q.1) (.inr q.2))
    change sheafRes F _ (_ - _) = _
    rw [show x (.inl q.1) = sheafRes F (hga q.1) xa from (hxa q.1).symm,
      show x (.inr q.2) = sheafRes F (hgb q.2) xb from (hxb q.2).symm]
    exact (map_sub (F.obj.map _).hom _ _).trans
      (congrArg₂ (· - ·) ((sheafRes_sheafRes F _ _ xa).trans (sheafRes_sheafRes F _ _ xa).symm)
        ((sheafRes_sheafRes F _ _ xb).trans (sheafRes_sheafRes F _ _ xb).symm))

end ClassicalLanglands
