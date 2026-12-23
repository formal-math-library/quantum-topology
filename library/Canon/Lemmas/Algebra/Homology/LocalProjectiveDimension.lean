import Canon.Lemmas.Algebra.Homology.TwoSidedFractions
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Projective dimension on a cover by rings of fractions

Let elements of a commutative ring `C` generate the unit ideal, and let `C` map to a ring `D`, not
to its centre in general.  Let there be two-sided rings of fractions of `D` with powers of these
elements as denominators.  If they are noetherian, so is `D`, and then a finite module over `D` has
projective dimension at most `d` if its modules of fractions do.

Extensions over `D` are not modules over `C`.  First the projective dimension is finite, as a module
is built from modules over the rings of fractions and modules that are torsion for more and more of
the elements.  Then maps to `D`, which `C` acts on from the right, extend if they do locally.

## Main results

* `RingHom.IsFractionsAt.isNoetherianRing`: noetherian rings.
* `RingHom.IsFractionsAt.hasProjectiveDimensionLT`: **the projective dimension.**
-/

open CategoryTheory Abelian Limits

universe u

noncomputable section

/-- Extensions by an object vanish if those by the target, the kernel and the cokernel of a map out
of it do. -/
private theorem subsingleton_ext_of_kernel_cokernel {A : Type*} [Category* A] [Abelian A]
    [HasExt.{u} A] (M : A) {L L' : A} (u : L ⟶ L') {n : ℕ}
    (h₁ : Subsingleton (Ext M (kernel u) (n + 1))) (h₂ : Subsingleton (Ext M L' (n + 1)))
    (h₃ : Subsingleton (Ext M (cokernel u) n)) : Subsingleton (Ext M L (n + 1)) := by
  have hS : (ShortComplex.mk (kernel.ι u) (Abelian.factorThruImage u)
      (by rw [← cancel_mono (Abelian.image.ι u)]; simp)).ShortExact :=
    { exact := by
        refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
          (fun f hf => kernel.lift u f ?_) (fun f hf => by simp) fun f hf m hm => ?_)
        · rw [← Abelian.image.fac u, reassoc_of% hf, zero_comp]
        · rw [← cancel_mono (kernel.ι u), hm, kernel.lift_ι] }
  have hT : (ShortComplex.mk (Abelian.image.ι u) (cokernel.π u) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_kernel (cokernel.π u) }
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₁ _ hT
    (z.comp (Ext.mk₀ (Abelian.factorThruImage u)) (add_zero _)) (h₂.elim _ _) rfl
  obtain ⟨v, rfl⟩ := Ext.covariant_sequence_exact₂ _ hS z (by
    rw [← hw, h₃.elim w 0, Ext.zero_comp])
  rw [h₁.elim v 0, Ext.zero_comp]

namespace RingHom.IsFractionsAt

variable {C D : Type u} [CommRing C] [Ring D] {φ : C →+* D} {s : Set C} {E : C → Type u}
  [∀ g, Ring (E g)] {ε : ∀ g, D →+* E g} (hs : Ideal.span s = ⊤)
  (hε : ∀ g ∈ s, (ε g).IsFractionsAt (φ g))

include hs hε

/-- **A ring is noetherian if its rings of fractions on a finite cover are.** -/
theorem isNoetherianRing (hs' : s.Finite) (hE : ∀ g ∈ s, IsNoetherianRing (E g)) :
    IsNoetherianRing D := by
  refine (isNoetherianRing_iff_ideal_fg D).2 fun N => ?_
  have hN (g : C) (hg : g ∈ s) : ∃ t : Finset D, (t : Set D) ⊆ N ∧
      ∀ x ∈ N, ε g x ∈ Submodule.span (E g) (ε g '' t) := by
    have := hE g hg
    obtain ⟨t, ht, h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (ε g '' N)).1
      (IsNoetherian.noetherian (Submodule.span (E g) (ε g '' N)))
    classical
    obtain ⟨t, ht', rfl⟩ := Finset.subset_set_image_iff.1 ht
    refine ⟨t, ht', fun x hx => ?_⟩
    rw [← Finset.coe_image, ← h]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  choose! t ht hN using hN
  let T : Set D := ⋃ g ∈ s, t g
  have hT : T.Finite := hs'.biUnion fun g _ => (t g).finite_toSet
  suffices h : N = Submodule.span D T from h ▸ Submodule.fg_span hT
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 (Set.iUnion₂_subset ht))
  let : Module C D := Module.compHom D φ
  let N' : Submodule C D :=
    { Submodule.span D T with
      smul_mem' := fun c x hx => (Submodule.span D T).smul_mem (φ c) hx }
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem N' s hs x fun ⟨g, hg⟩ => ?_
  have key (y : E g) (hy : y ∈ Submodule.span (E g) (ε g '' t g)) :
      ∃ n, ∃ z ∈ Submodule.span D T, ε g (φ g ^ n) * y = ε g z := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨0, z, Submodule.subset_span (Set.mem_biUnion hg hz), by simp⟩
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add y y' _ _ h h' =>
      obtain ⟨n, z, hz, h⟩ := h
      obtain ⟨n', z', hz', h'⟩ := h'
      refine ⟨n' + n, φ g ^ n' * z + φ g ^ n * z', add_mem (Submodule.smul_mem _ _ hz)
        (Submodule.smul_mem _ _ hz'), ?_⟩
      rw [mul_add, map_add, map_mul, map_mul, ← h, ← h', ← mul_assoc, ← mul_assoc, ← map_mul,
        ← map_mul, ← pow_add, ← pow_add, add_comm n']
    | smul a y _ h =>
      obtain ⟨n, z, hz, h⟩ := h
      obtain ⟨b, hb⟩ : ∃ b, b * ε g (φ g ^ n) = a := by
        obtain ⟨v, hv⟩ := (hε g hg).isUnit.pow n
        exact ⟨a * ↑v⁻¹, by rw [map_pow, ← hv, mul_assoc, Units.inv_mul, mul_one]⟩
      obtain ⟨n', c, hc⟩ := (hε g hg).left b
      refine ⟨n', c * z, Submodule.smul_mem _ _ hz, ?_⟩
      rw [smul_eq_mul, ← hb, mul_assoc, h, ← mul_assoc, hc, map_mul]
  obtain ⟨n, z, hz, h⟩ := key _ (hN g hg x hx)
  obtain ⟨n', h'⟩ := (hε g hg).left_zero (φ g ^ n * x - z) (by rw [map_sub, map_mul, h, sub_self])
  refine ⟨n' + n, ?_⟩
  have e : φ (g ^ (n' + n)) * x = φ g ^ n' * z := by
    rw [map_pow, pow_add, mul_assoc, ← sub_eq_zero, ← mul_sub, h']
  exact (congrArg (· ∈ Submodule.span D T) e).mpr (Submodule.smul_mem _ _ hz)

/-- Functionals on a finite module extend to a free module if they do so locally. -/
private theorem exists_functional {K : Type*} [AddCommGroup K] [Module D K] [Module.Finite D K]
    {m : ℕ} (ι : K →ₗ[D] Fin m → D) (θ : K →ₗ[D] D)
    (h : ∀ g ∈ s, ∃ y : Fin m → E g, ∀ x, ∑ j, ε g (ι x j) * y j = ε g (θ x)) :
    ∃ y : Fin m → D, ∀ x, ∑ j, ι x j * y j = θ x := by
  let I : Ideal C :=
    { carrier := {c | ∃ y : Fin m → D, ∀ x, ∑ j, ι x j * y j = θ x * φ c}
      add_mem' := by
        rintro c c' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', fun x => ?_⟩
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy, hy', map_add]
      zero_mem' := ⟨0, fun x => by simp⟩
      smul_mem' := by
        rintro c c' ⟨y, hy⟩
        refine ⟨fun j => y j * φ c, fun x => ?_⟩
        simp only [← mul_assoc, ← Finset.sum_mul, hy, smul_eq_mul, mul_comm c, map_mul] }
  suffices h1 : (1 : C) ∈ I by
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, fun x => (hy x).trans (by simp)⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem I s hs 1 fun ⟨g, hg⟩ => ?_
  obtain ⟨y, hy⟩ := h g hg
  choose n z hz using fun j => (hε g hg).right (y j)
  let N := ∑ j, n j
  let w (j) := z j * φ g ^ (N - n j)
  have hw (j) : y j * ε g (φ g ^ N) = ε g (w j) := by
    rw [map_mul, ← hz, mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_cancel'
      (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))]
  -- the difference is killed by a power of `g`
  let δ : K →ₗ[D] D :=
    { toFun x := ∑ j, ι x j * w j - θ x * φ g ^ N
      map_add' x x' := by simp [add_mul, Finset.sum_add_distrib]; abel
      map_smul' a x := by simp [mul_sub, Finset.mul_sum, mul_assoc] }
  have hδ (x) : ε g (δ x) = 0 := by
    change ε g (∑ j, ι x j * w j - θ x * φ g ^ N) = 0
    simp only [map_sub, map_sum, map_mul, sub_eq_zero, ← hy, Finset.sum_mul, mul_assoc, ← hw]
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := D) (M := K)
  choose l hl using fun x => (hε g hg).right_zero (δ x) (hδ x)
  have hL (x) : δ x * φ g ^ (∑ x ∈ t, l x) = 0 := by
    have hx : x ∈ Submodule.span D (t : Set K) := ht ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rw [← Nat.add_sub_cancel' (Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) hx),
        pow_add, ← mul_assoc, hl, zero_mul]
    | zero => rw [map_zero, zero_mul]
    | add x x' _ _ h h' => rw [map_add, add_mul, h, h', add_zero]
    | smul a x _ h => rw [map_smul, smul_eq_mul, mul_assoc, h, mul_zero]
  refine ⟨N + ∑ x ∈ t, l x, fun j => w j * φ g ^ (∑ x ∈ t, l x), fun x => ?_⟩
  have h1 : (∑ j, ι x j * w j - θ x * φ g ^ N) * φ g ^ (∑ x ∈ t, l x) = 0 := hL x
  rw [sub_mul, sub_eq_zero, Finset.sum_mul] at h1
  simp only [← mul_assoc, h1, smul_eq_mul, mul_one, pow_add]
  rw [map_mul, map_pow, map_pow, mul_assoc]

variable {M : ModuleCat.{u} D}

/-- The finite projective kernel of a map of a free module onto a module is a summand if the module
has no extensions by the rings of fractions. -/
private theorem exists_retraction {m : ℕ} (f : (Fin m → D) →ₗ[D] M) (hf : Function.Surjective f)
    [Module.Finite D (LinearMap.ker f)] [Module.Projective D (LinearMap.ker f)]
    (h : ∀ g ∈ s, Subsingleton (Ext.{u} M ((ModuleCat.restrictScalars (ε g)).obj
      (ModuleCat.of (E g) (E g))) 1)) :
    ∃ r : (Fin m → D) →ₗ[D] LinearMap.ker f, r ∘ₗ (LinearMap.ker f).subtype = .id := by
  have key (θ : LinearMap.ker f →ₗ[D] D) :
      ∃ y : Fin m → D, ∀ x : LinearMap.ker f, ∑ j, x.1 j * y j = θ x := by
    refine exists_functional hs hε (LinearMap.ker f).subtype θ fun g hg => ?_
    let N := (ModuleCat.restrictScalars (ε g)).obj (ModuleCat.of (E g) (E g))
    let κ : ModuleCat.of D (LinearMap.ker f) ⟶ N := ModuleCat.ofHom (Y := N)
      { toFun x := ε g (θ x)
        map_add' x x' := (congrArg (ε g) (map_add θ x x')).trans (map_add _ _ _)
        map_smul' a x := (congrArg (ε g) (map_smul θ a x)).trans (map_mul _ _ _) }
    obtain ⟨ψ, hψ⟩ := Ext.contravariant_sequence_exact₁ (LinearMap.shortExact_shortComplexKer hf) N
      (Ext.mk₀ κ) (zero_add 1) ((h g hg).elim _ _)
    obtain ⟨ψ, rfl⟩ := Ext.homEquiv₀.symm.surjective ψ
    have hψ : ModuleCat.ofHom (LinearMap.ker f).subtype ≫ ψ = κ :=
      Ext.homEquiv₀.symm.injective (by simpa using hψ)
    refine ⟨fun j => (ψ.hom (Pi.single j 1) : N), fun x => ?_⟩
    have h1 : ψ.hom x.1 = ∑ j, x.1 j • ψ.hom (Pi.single j 1) := by
      simp only [← map_smul, ← map_sum]
      congr 1
      ext j
      simp [Pi.single_apply]
    exact h1.symm.trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hψ) x)
  obtain ⟨r, p, q, -, -, hpq⟩ := Module.Finite.exists_comp_eq_id_of_projective D (LinearMap.ker f)
  choose y hy using fun l => key (LinearMap.proj l ∘ₗ q)
  refine ⟨p ∘ₗ LinearMap.pi fun l =>
    { toFun v := ∑ j, v j * y l j
      map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
      map_smul' a v := by simp [Finset.mul_sum, mul_assoc] }, LinearMap.ext fun x => ?_⟩
  exact (congrArg p (funext fun l => hy l x)).trans (LinearMap.congr_fun hpq x)

/-- A finite module of finite projective dimension has dimension at most `d` if it has no extensions
of higher degrees by modules over the rings of fractions. -/
private theorem hasProjectiveDimensionLT_of_finite [IsNoetherianRing D] (n : ℕ) {d : ℕ}
    [Module.Finite D M] [hn : HasProjectiveDimensionLT M (n + 1)]
    (hM : ∀ g ∈ s, ∀ (N : ModuleCat.{u} (E g)) (j : ℕ), d < j →
      Subsingleton (Ext.{u} M ((ModuleCat.restrictScalars (ε g)).obj N) j)) :
    HasProjectiveDimensionLT M (d + 1) := by
  induction n generalizing M d with
  | zero => exact hasProjectiveDimensionLT_of_ge M 1 _ (by omega)
  | succ n ih =>
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' D M
    have hS := LinearMap.shortExact_shortComplexKer hf
    have hP : Projective f.shortComplexKer.X₂ := (IsProjective.iff_projective _).1 inferInstance
    have hK : HasProjectiveDimensionLT (ModuleCat.of D (LinearMap.ker f)) (n + 1) :=
      (hS.hasProjectiveDimensionLT_X₃_iff n hP).1 hn
    have hKM (e : ℕ) (he : d ≤ e + 1) (g : C) (hg : g ∈ s) (N : ModuleCat.{u} (E g)) (j : ℕ)
        (hj : e < j) : Subsingleton (Ext.{u} (ModuleCat.of D (LinearMap.ker f))
          ((ModuleCat.restrictScalars (ε g)).obj N) j) := by
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine subsingleton_of_forall_eq 0 fun z => ?_
      obtain ⟨w, rfl⟩ := Ext.contravariant_sequence_exact₁ hS _ z (add_comm 1 (j + 1))
        ((hM g hg N _ (by omega)).elim _ _)
      rw [w.eq_zero_of_projective, Ext.comp_zero]
    cases d with
    | zero =>
      have h2 : Module.Projective D (LinearMap.ker f) := (IsProjective.iff_projective _).2
        (projective_iff_hasProjectiveDimensionLT_one.2 (ih (hKM 0 (by omega))))
      obtain ⟨r, hr⟩ := exists_retraction hs hε f hf fun g hg => hM g hg _ 1 one_pos
      obtain ⟨-, l, hl⟩ := (f.exact_subtype_ker_map.split_tfae'.out 0 1 rfl rfl).2 ⟨hf, r, hr⟩
      have : Module.Projective D M := Module.Projective.of_split l f hl
      exact projective_iff_hasProjectiveDimensionLT_one.1 ((IsProjective.iff_projective _).1 this)
    | succ d => exact (hS.hasProjectiveDimensionLT_X₃_iff d hP).2 (ih (hKM d le_rfl))

variable (hs' : s.Finite) (hL : ∀ g ∈ s, ∀ L : ModuleCat.{u} D, ∃ (N : ModuleCat.{u} (E g))
  (v : L →ₛₗ[ε g] N), v.IsFractionsAt (φ g))

include hs' hL

/-- A module has finite projective dimension if it has no extensions of high degrees by modules over
the rings of fractions. -/
private theorem exists_hasProjectiveDimensionLT {d : ℕ} (hM : ∀ g ∈ s, ∀ (N : ModuleCat.{u} (E g))
    (j : ℕ), d < j → Subsingleton (Ext.{u} M ((ModuleCat.restrictScalars (ε g)).obj N) j)) :
    ∃ n, HasProjectiveDimensionLT M n := by
  classical
  suffices key : ∀ T : Finset C, (T : Set C) ⊆ s → ∀ L : ModuleCat.{u} D,
      (∀ g ∈ s, g ∉ T → ∀ x : L, ∃ n : ℕ, φ g ^ n • x = 0) → ∀ j, d + T.card < j →
        Subsingleton (Ext.{u} M L j) from
    ⟨_, hasProjectiveDimensionLT_of_enoughInjectives M _ fun L => key hs'.toFinset (by simp) L
      (fun g hg hg' => absurd (hs'.mem_toFinset.2 hg) hg') _ (Nat.lt_succ_self _)⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ L h j _
    have hL : Subsingleton L := by
      refine subsingleton_of_forall_eq 0 fun x => ?_
      let : Module C L := Module.compHom L φ
      refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (⊥ : Submodule C L) s hs x fun g => ?_
      obtain ⟨n, hn⟩ := h g.1 g.2 (by simp) x
      exact ⟨n, (congrArg (· • x) (map_pow φ g.1 n)).trans hn⟩
    refine subsingleton_of_forall_eq 0 fun z => ?_
    rw [← Ext.comp_mk₀_id z, (ModuleCat.isZero_of_subsingleton L).eq_of_src (𝟙 L) 0, Ext.mk₀_zero,
      Ext.comp_zero]
  | insert a T ha ih =>
    intro hT L h j hj
    obtain ⟨hTa, hT⟩ := Set.insert_subset_iff.1 ((Finset.coe_insert a T).symm.le.trans hT)
    rw [Finset.card_insert_of_notMem ha] at hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨N, v, hv⟩ := hL a hTa L
    let u := ModuleCat.semilinearMapAddEquiv (ε a) L N v
    refine subsingleton_ext_of_kernel_cokernel M u
      (ih hT _ (fun g hg hgT x => ?_) _ (by omega)) (hM a hTa N _ (by omega))
      (ih hT _ (fun g hg hgT q => ?_) _ (by omega))
    · have hι : Function.Injective (kernel.ι u).hom :=
        (ModuleCat.mono_iff_injective _).1 inferInstance
      obtain ⟨n, hn⟩ : ∃ n : ℕ, φ g ^ n • (kernel.ι u).hom x = 0 := by
        by_cases hga : g = a
        · subst hga
          exact hv.zero _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
            (kernel.condition u)) x)
        · exact h g hg (by simp [hga, hgT]) _
      exact ⟨n, hι (by rw [map_smul, hn, map_zero])⟩
    · obtain ⟨y, rfl⟩ :=
        (ModuleCat.epi_iff_surjective (cokernel.π u)).1 inferInstance q
      obtain ⟨n, x, hx⟩ := hv.surj y
      have hx : φ a ^ n • y = u.hom x := hx
      have h0 : (cokernel.π u).hom (u.hom x) = 0 :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cokernel.condition u)) x
      by_cases hga : g = a
      · subst hga
        exact ⟨n, by rw [← map_smul, hx, h0]⟩
      · obtain ⟨m, hm⟩ := h g hg (by simp [hga, hgT]) x
        have h1 : φ a ^ n • φ g ^ m • y = 0 := by
          rw [← mul_smul, ← map_pow, ← map_pow, ← map_mul, mul_comm, map_mul, map_pow, map_pow,
            mul_smul, hx, ← map_smul, hm, map_zero]
        have hN (y : N) (hy : ε a (φ a ^ n) • y = 0) : y = 0 := by
          rw [map_pow] at hy
          exact ((hε a hTa).isUnit.pow n).smul_eq_zero.1 hy
        have h2 : φ g ^ m • y = 0 := hN _ h1
        exact ⟨m, by rw [← map_smul, h2, map_zero]⟩

/-- **Projective dimension is local** for finite modules over a ring that need not be commutative:
it is at most `d` if this holds for the modules of fractions on a finite cover, over noetherian
rings. -/
theorem hasProjectiveDimensionLT (hE : ∀ g ∈ s, IsNoetherianRing (E g)) [Module.Finite D M] {d : ℕ}
    (hM : ∀ g ∈ s, ∃ (M' : ModuleCat.{u} (E g)) (v : M →ₛₗ[ε g] M'), v.IsFractionsAt (φ g) ∧
      HasProjectiveDimensionLT M' (d + 1)) : HasProjectiveDimensionLT M (d + 1) := by
  have := isNoetherianRing hs hε hs' hE
  have hM' (g : C) (hg : g ∈ s) (N : ModuleCat.{u} (E g)) (j : ℕ) (hj : d < j) :
      Subsingleton (Ext.{u} M ((ModuleCat.restrictScalars (ε g)).obj N) j) := by
    obtain ⟨M', v, hv, hM⟩ := hM g hg
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact subsingleton_ext_restrictScalars (hε g hg) (hL g hg) hv j N
      (HasProjectiveDimensionLT.subsingleton M' (d + 1) _ (by omega) N)
  obtain ⟨n, hn⟩ := exists_hasProjectiveDimensionLT hs hε hs' hL hM'
  exact hasProjectiveDimensionLT_of_finite hs hε n
    (hn := hasProjectiveDimensionLT_of_ge M n _ (by omega)) hM'

end RingHom.IsFractionsAt

end
