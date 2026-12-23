/-
The balance of a resolved right ideal against the syzygies of a module.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.Resolved
import Canon.GradedModule.Basic
import Canon.Lemmas.GradedModule.Restriction
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Ideal.Maps

/-!
# Balancing a resolved ideal against projective covers

For a set `K` of columns and a module `M` the columns of `M` obtained from `K` form an additive
group.  If `K` is resolved and `M 0, M 1, ...` are the syzygies of projective covers, a column of
`M (p + 1)` that comes from `K` in the cover comes from `K` in the syzygy, as soon as the summands
of step `p` of the resolution kill `M 0`.  The proof is an induction on `p`: preimages under the
matrix of a step differ from the wanted ones by cycles, and on a projective module these come from
the kernel of the matrix, to which the statement applies one syzygy lower.

## Main results

* `FloerLinks.Webster.OneRed.IsResolved.mem_columnSmul_of_syzygy`
* `FloerLinks.Webster.OneRed.mem_ker_smul_top_of_isResolved`
-/

noncomputable section

namespace FloerLinks.Webster.OneRed

open Matrix CategoryTheory

universe u v w

variable {k : Type u} {T : Type v} [CommRing k] [Ring T] [Algebra k T] {σ : Type w}
  {e : σ → T} {deg : ℤ → Submodule k T}

/-- The columns of elements of a module obtained from columns in `K`. -/
def columnSmul {ι : Type} (K : Set (ι → T)) (M : Type*) [AddCommGroup M] [Module T M] :
    AddSubgroup (ι → M) :=
  AddSubgroup.closure {f | ∃ v ∈ K, ∃ x : M, f = fun a => v a • x}

/-- A column in the image of a surjection comes from one of the source. -/
theorem exists_map_of_mem_columnSmul {ι : Type} {K : Set (ι → T)} {M N : Type*} [AddCommGroup M]
    [Module T M] [AddCommGroup N] [Module T N] (π : M →ₗ[T] N) (hπ : Function.Surjective π)
    {f : ι → N} (hf : f ∈ columnSmul K N) : ∃ g ∈ columnSmul K M, ∀ a, π (g a) = f a := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨v, hv, x, rfl⟩ := hf
    obtain ⟨y, rfl⟩ := hπ x
    exact ⟨fun a => v a • y, AddSubgroup.subset_closure ⟨v, hv, y, rfl⟩, fun a => map_smul π _ y⟩
  | zero => exact ⟨0, zero_mem _, fun a => map_zero π⟩
  | add f g _ _ hf hg =>
    obtain ⟨⟨f', hf', e₁⟩, ⟨g', hg', e₂⟩⟩ := And.intro hf hg
    exact ⟨f' + g', add_mem hf' hg', fun a => by simp [e₁, e₂]⟩
  | neg f _ hf =>
    obtain ⟨f', hf', e₁⟩ := hf
    exact ⟨-f', neg_mem hf', fun a => by simp [e₁]⟩

/-- Columns in an image are values of the matrix on cut columns of module elements. -/
theorem exists_smul_of_mem_columnSmul {ι κ : Type} [Fintype κ] {t : κ → σ}
    (d : Matrix ι κ T) {M : Type*} [AddCommGroup M] [Module T M] {f : ι → M}
    (hf : f ∈ columnSmul ((d *ᵥ ·) '' cutColumns e t) M) :
    ∃ y : κ → M, ∀ a, ∑ b, d a b • y b = f a := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨_, ⟨w, -, rfl⟩, x, rfl⟩ := hf
    refine ⟨fun b => w b • x, fun a => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]
  | zero => exact ⟨0, fun a => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := And.intro hf hg
    exact ⟨y + z, fun a => by simp [Finset.sum_add_distrib, hy, hz]⟩
  | neg f _ hf =>
    obtain ⟨y, hy⟩ := hf
    exact ⟨-y, fun a => by simp [hy]⟩

/-- A value of the matrix on cut columns of a module lies in the image columns. -/
theorem sum_smul_mem_columnSmul {ι κ : Type} [Fintype κ] {t : κ → σ}
    (he : ∀ s, e s * e s = e s) {d : Matrix ι κ T} (hd : ∀ a b, d a b * e (t b) = d a b)
    {M : Type*} [AddCommGroup M] [Module T M] (y : κ → M) :
    (fun a => ∑ b, d a b • y b) ∈ columnSmul ((d *ᵥ ·) '' cutColumns e t) M := by
  classical
  rw [show (fun a => ∑ b, d a b • y b) = ∑ b, fun a => d a b • y b from
    funext fun a => by rw [Finset.sum_apply]]
  exact sum_mem fun b _ => AddSubgroup.subset_closure
    ⟨fun a => d a b, ⟨_, single_mem_cutColumns he b, mulVec_single_idem hd b⟩, y b, rfl⟩

/-- On a projective module the cut cycles of a matrix come from the columns it kills. -/
theorem mem_columnSmul_cycles {ι κ : Type} [Fintype κ] {t : κ → σ} (d : Matrix ι κ T)
    {P : Type*} [AddCommGroup P] [Module T P] [Module.Projective T P] {z : κ → P}
    (hz : ∀ b, e (t b) • z b = z b) (h0 : ∀ a, ∑ b, d a b • z b = 0) :
    z ∈ columnSmul {v | v ∈ cutColumns e t ∧ d *ᵥ v = 0} P := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def.1 (inferInstance : Module.Projective T P)
  let S : Finset P := Finset.univ.biUnion fun b => (s (z b)).support
  rw [show z = ∑ m ∈ S, fun b => s (z b) m • m from funext fun b => by
    rw [Finset.sum_apply]
    refine (hs (z b)).symm.trans ?_
    rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_of_support_subset _
      (fun m hm => Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, hm⟩) _ fun m _ => zero_smul T m]
  refine sum_mem fun m _ => AddSubgroup.subset_closure
    ⟨fun b => s (z b) m, ⟨fun b => ?_, funext fun a => ?_⟩, m, rfl⟩
  · rw [← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, hz]
  · simpa [Matrix.mulVec, dotProduct, map_sum] using congrArg (fun x => s x m) (h0 a)

variable [GradedRing deg]

/-- Components of a homogeneous multiple. -/
theorem component_smul_eq (M : GradedModuleCatB deg) {i j l : ℤ} {r : T} (hr : r ∈ deg i)
    (h : l = i + j) (y : M) :
    GradedModule.component M.isInternal l (r • y) =
      r • GradedModule.component M.isInternal j y := by
  obtain ⟨s, hs⟩ := GradedModule.exists_sum_component M.isInternal y
  conv_lhs => rw [← hs]
  conv_rhs => rw [← hs]
  simp only [Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hn := GradedModule.component_mem M.isInternal n y
  rcases eq_or_ne n j with rfl | hne
  · rw [h, GradedModule.component_of_mem _ hn, GradedModule.component_of_mem _ (M.smul_mem hr hn)]
  · rw [GradedModule.component_of_mem_ne _ hn hne, smul_zero,
      GradedModule.component_of_mem_ne _ (M.smul_mem hr hn) (by omega)]

/-- **The balance.** Let `K` be resolved and let the syzygies of `M 0` have projective covers.
If the summands of step `p` kill `M 0` in the degree, a column of the syzygy `M (p + 1)` that
lies in the columns of `K` in the cover lies in those of the syzygy. -/
theorem IsResolved.mem_columnSmul_of_syzygy (he : ∀ s, e s * e s = e s) (he0 : ∀ s, e s ∈ deg 0)
    {M P : ℕ → GradedModuleCatB deg} (ι : ∀ p, M (p + 1) ⟶ P p) (π : ∀ p, P p ⟶ M p)
    (hinj : ∀ p, Function.Injective (ι p).1) (hsurj : ∀ p, Function.Surjective (π p).1)
    (hzero : ∀ p y, (π p).1 ((ι p).1 y) = 0)
    (hex : ∀ p x, (π p).1 x = 0 → ∃ y, (ι p).1 y = x) (hproj : ∀ p, Module.Projective T (P p))
    {δ : ℤ} (p : ℕ) : ∀ {n : ℕ} {S : ℕ → σ → ℤ → Prop} {α : Type} {c : α → ℤ} {K : Set (α → T)},
      IsResolved e deg n S c K →
      (∀ s a, S p s a → ∀ x : M 0, e s • x = x → x ∈ (M 0).deg (δ - a) → x = 0) →
      ∀ {x : α → M (p + 1)}, (∀ a, x a ∈ (M (p + 1)).deg (δ - c a)) →
        (fun a => (ι p).1 (x a)) ∈ columnSmul K (P p) → x ∈ columnSmul K (M (p + 1)) := by
  induction p with
  | zero => ?_
  | succ p ih => ?_
  all_goals
    intro n S α c K hK hS x hdeg hx
    rcases n with - | n
    · obtain rfl : K = {0} := hK
      have h0 : ∀ a, (ι _).1 (x a) = 0 := fun a => by
        suffices H : ∀ f ∈ columnSmul ({0} : Set (α → T)) (P _), f = 0 from congrFun (H _ hx) a
        intro f hf
        induction hf using AddSubgroup.closure_induction with
        | mem f hf => obtain ⟨_, rfl, y, rfl⟩ := hf; funext b; exact zero_smul T y
        | zero => rfl
        | add f g _ _ hf hg => simp [hf, hg]
        | neg f _ hf => simp [hf]
      rw [show x = 0 from funext fun a => hinj _ ((h0 a).trans (map_zero _).symm)]
      exact zero_mem _
    obtain ⟨κ, _, t, c', d, hS0, hd, hdt, rfl, hker⟩ := hK
    obtain ⟨y, hy⟩ := exists_smul_of_mem_columnSmul d hx
    let y' : κ → P _ := fun b => e (t b) • GradedModule.component (P _).isInternal (δ - c' b) (y b)
    have hcut : ∀ b, e (t b) • y' b = y' b := fun b => by simp only [y', ← mul_smul, he]
    have hy'deg : ∀ b, y' b ∈ (P _).deg (δ - c' b) := fun b => by
      simpa using (P _).smul_mem (he0 (t b))
        (GradedModule.component_mem (P _).isInternal (δ - c' b) (y b))
    have hy' : ∀ a, ∑ b, d a b • y' b = (ι _).1 (x a) := fun a => by
      rw [← GradedModule.component_of_mem (P _).isInternal ((ι _).2 _ _ (hdeg a)), ← hy a, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [component_smul_eq _ (hd a b) (show δ - c a = (c' b - c a) + (δ - c' b) by ring)]
      simp only [y', ← mul_smul, hdt]
    -- in both steps it suffices that the preimages come from the syzygy up to cycles
    suffices H : ∃ z : κ → M _, ∀ a, ∑ b, d a b • z b = x a by
      obtain ⟨z, hzx⟩ := H
      exact (funext hzx) ▸ sum_smul_mem_columnSmul he hdt z
  · have h0 : ∀ b, (π 0).1 (y' b) = 0 := fun b =>
      hS _ _ (hS0 b) _ (by rw [← map_smul, hcut]) ((π 0).2 _ _ (hy'deg b))
    choose z hz using fun b => hex 0 _ (h0 b)
    exact ⟨z, fun a => hinj 0 (by simp only [map_sum, map_smul, hz, hy'])⟩
  · let q : κ → M (p + 1) := fun b => (π (p + 1)).1 (y' b)
    have hq : ∀ a, ∑ b, d a b • q b = 0 := fun a => by
      simp only [q, ← map_smul, ← map_sum, hy', hzero]
    have := hproj p
    have hmem := ih hker hS (x := q) (fun b => (π (p + 1)).2 _ _ (hy'deg b))
      (mem_columnSmul_cycles (t := t) d (fun b => by simp only [q, ← map_smul, hcut])
        fun a => by simp only [← map_smul, ← map_sum, hq, map_zero])
    obtain ⟨g, hg, hgq⟩ := exists_map_of_mem_columnSmul _ (hsurj (p + 1)) hmem
    have hgd : ∀ a, ∑ b, d a b • g b = 0 := by
      clear hgq
      induction hg using AddSubgroup.closure_induction with
      | mem f hf =>
        obtain ⟨v, ⟨-, hv⟩, m, rfl⟩ := hf
        intro a
        simp only [← mul_smul, ← Finset.sum_smul]
        rw [show ∑ b, d a b * v b = 0 from congrFun hv a, zero_smul]
      | zero => simp
      | add f g _ _ hf hg => intro a; simp [Finset.sum_add_distrib, hf, hg]
      | neg f _ hf => intro a; simp [hf]
    choose z hz using fun b => hex (p + 1) (y' b - g b) (by rw [map_sub, hgq, sub_self])
    exact ⟨z, fun a => hinj _ (by
        simp only [map_sum, map_smul, hz, smul_sub, Finset.sum_sub_distrib, hy', hgd, sub_zero])⟩

/-- **The balance over a quotient.** Let idempotents `e (z j)` sum to one under `φ` and let their
cuts of the kernel be resolved, the summands of step `p` killing `M 0` in the degree. Then an
element of a syzygy `M (p + 1)` that lies in `ker φ • P p` lies in `ker φ • M (p + 1)`. -/
theorem mem_ker_smul_top_of_isResolved {A : Type*} [Ring A] (φ : T →+* A)
    (he : ∀ s, e s * e s = e s) (he0 : ∀ s, e s ∈ deg 0) {J : Type*} [Fintype J] {z : J → σ}
    (hone : φ (∑ j, e (z j)) = 1) {n : J → ℕ} {S : J → ℕ → σ → ℤ → Prop}
    (hK : ∀ j, IsResolved e deg (n j) (S j) (fun _ : Unit => 0)
      (asColumn {r | e (z j) * r = r ∧ φ r = 0}))
    {M P : ℕ → GradedModuleCatB deg} (ι : ∀ p, M (p + 1) ⟶ P p) (π : ∀ p, P p ⟶ M p)
    (hinj : ∀ p, Function.Injective (ι p).1) (hsurj : ∀ p, Function.Surjective (π p).1)
    (hzero : ∀ p y, (π p).1 ((ι p).1 y) = 0)
    (hex : ∀ p x, (π p).1 x = 0 → ∃ y, (ι p).1 y = x) (hproj : ∀ p, Module.Projective T (P p))
    {δ : ℤ} {p : ℕ}
    (hkill : ∀ j s a, S j p s a → ∀ x : M 0, e s • x = x → x ∈ (M 0).deg (δ - a) → x = 0)
    {x : M (p + 1)} (hdeg : x ∈ (M (p + 1)).deg δ)
    (hx : (ι p).1 x ∈ RingHom.ker φ • (⊤ : Submodule T (P p))) :
    x ∈ RingHom.ker φ • (⊤ : Submodule T (M (p + 1))) := by
  let K : J → Set (Unit → T) := fun j => asColumn {r | e (z j) * r = r ∧ φ r = 0}
  have h1 : ∀ j, e (z j) • x ∈ RingHom.ker φ • (⊤ : Submodule T (M (p + 1))) := fun j => by
    have hmem : (fun _ : Unit => (ι p).1 (e (z j) • x)) ∈ columnSmul (K j) (P p) := by
      rw [map_smul]
      refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) fun y y' hy hy' => ?_
      · exact AddSubgroup.subset_closure ⟨fun _ => e (z j) * r,
          ⟨by rw [← mul_assoc, he], by rw [map_mul, RingHom.mem_ker.1 hr, mul_zero]⟩, y,
          funext fun _ => (mul_smul _ _ _).symm⟩
      · rw [show (fun _ : Unit => e (z j) • (y + y')) =
          (fun _ => e (z j) • y) + fun _ => e (z j) • y' from funext fun _ => smul_add _ _ _]
        exact add_mem hy hy'
    have h := (hK j).mem_columnSmul_of_syzygy he he0 ι π hinj hsurj hzero hex hproj p (hkill j)
      (x := fun _ => e (z j) • x) (fun _ => by
        have := (M (p + 1)).smul_mem (he0 (z j)) hdeg
        rwa [zero_add, ← sub_zero δ] at this) hmem
    suffices H : ∀ f ∈ columnSmul (K j) (M (p + 1)),
        f () ∈ RingHom.ker φ • (⊤ : Submodule T (M (p + 1))) from H _ h
    intro f hf
    induction hf using AddSubgroup.closure_induction with
    | mem f hf =>
      obtain ⟨v, hv, y, rfl⟩ := hf
      exact Submodule.smul_mem_smul (RingHom.mem_ker.2 hv.2) Submodule.mem_top
    | zero => exact zero_mem _
    | add f g _ _ hf hg => exact add_mem hf hg
    | neg f _ hf => exact neg_mem hf
  have h : (1 - ∑ j, e (z j)) ∈ RingHom.ker φ :=
    RingHom.mem_ker.2 (by rw [map_sub, map_one, hone, sub_self])
  have := add_mem (Submodule.smul_mem_smul h (Submodule.mem_top (x := x)))
    (sum_mem fun j (_ : j ∈ Finset.univ) => h1 j)
  rwa [← Finset.sum_smul, ← add_smul, sub_add_cancel, one_smul] at this

end FloerLinks.Webster.OneRed

end
