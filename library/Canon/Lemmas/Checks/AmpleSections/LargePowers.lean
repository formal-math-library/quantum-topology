/-
The sections of the large powers of an ample line bundle.
-/
import Canon.Lemmas.Checks.AmpleSections.Extension
import Canon.StatementNotions.AmpleLineBundle
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# The sections of the large powers of an ample line bundle

The sections of every large power of an ample line bundle have no common zero: near each point, a
section over an affine open set on which a section `s` of some power has no zero extends after
multiplication by powers of `s`.

## Main results

* `Checks.AmpleSections.eventually_forall_exists_mem`: there is no common zero.
-/

universe u

open CategoryTheory Opposite TopologicalSpace Filter AlgebraicGeometry Scheme.Modules
open StatementNotions

namespace Checks.AmpleSections

variable {X : Scheme.{u}} {L M N : X.Modules}

/-- Where `s` has no zero, the product of a section with powers of `s` has the zeros of the
section. -/
theorem mem_nonvanishingLocus_of_res_eq (hN : N.IsInvertible) {s : Γ(N, ⊤)} {K k : ℕ}
    {U : X.Opens} {e : Γ(M, U)}
    {t : Γ(tensorObj (tensorObj M (tensorPower N K)) (tensorPower N k), ⊤)}
    (ht : (tensorObj (tensorObj M (tensorPower N K)) (tensorPower N k)).res le_top t =
      tmul (tmul e (powSection (N.res le_top s) K)) (powSection (N.res le_top s) k))
    {V : X.Opens} (hVU : V ≤ U) {a : Γ(M, V)} (ha : IsGenerator M a) {h : Γ(X, V)}
    (he : M.res hVU e = h • a) {x : X} (hxV : x ∈ V) (hxs : x ∈ nonvanishingLocus N s) :
    x ∈ nonvanishingLocus _ t ↔ x ∈ X.basicOpen h := by
  obtain ⟨W, -, hxW, hWV, g, hg⟩ := exists_isAffineOpen_isGenerator hN hxV
  obtain ⟨f, hf⟩ := (hg _ le_rfl).2 (N.res le_top s)
  replace hf : N.res le_top s = f • g := hf.symm.trans (by rw [res_self])
  have hfx : IsUnit (X.presheaf.germ W x hxW f) :=
    (X.mem_basicOpen f x hxW).1 ((mem_nonvanishingLocus_iff hg hf hxW).1 hxs)
  have hres : (tensorObj (tensorObj M (tensorPower N K)) (tensorPower N k)).res le_top t =
      (X.presheaf.map (homOfLE hWV).op h * f ^ K * f ^ k) •
        tmul (tmul (M.res hWV a) (powSection g K)) (powSection g k) := by
    rw [← res_res le_top (hWV.trans hVU), ht, res_tmul_powSection, res_tmul_powSection, res_res,
      ← res_res hVU hWV, he, res_smul, hf, powSection_smul, powSection_smul, tmul_smul_right,
      tmul_smul_right, smul_tmul_left, smul_tmul_left, smul_tmul_left, smul_smul, smul_smul]
    congr 1
    ring
  rw [mem_nonvanishingLocus_iff (((ha.res hWV).tmul (hg.powSection K)).tmul (hg.powSection k)) hres
    hxW, X.mem_basicOpen _ x hxW, map_mul, map_mul, map_pow, map_pow, IsUnit.mul_iff,
    IsUnit.mul_iff, and_iff_left (hfx.pow k), and_iff_left (hfx.pow K), X.mem_basicOpen h x hxV,
    X.presheaf.germ_res_apply]

/-- On an affine open set a line bundle has a section without zero at a given point. -/
theorem exists_isGenerator_res {U : X.Opens} (hU : IsAffineOpen U) (hM : M.IsInvertible) {x : X}
    (hx : x ∈ U) :
    ∃ (e : Γ(M, U)) (V : X.Opens) (h : V ≤ U), x ∈ V ∧ IsGenerator M (M.res h e) := by
  have := hM.isQuasicoherent
  obtain ⟨W, hxW, a, ha⟩ := hM.exists_isGenerator x
  obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
  obtain ⟨n, t, ht⟩ := (isLocalizingOn_of_isAffineOpen (M := M) hU).exists_lift f (M.res hf a)
  refine ⟨t, X.basicOpen f, X.basicOpen_le f, hxf, ?_⟩
  rw [ht]
  exact (ha.res hf).smul ((X.toRingedSpace.isUnit_res_basicOpen f).pow n)

/-! ### Degrees -/

/-- The line bundle that contains the extended sections is a power of the given one. -/
theorem nonempty_iso_tensorPower (hL : L.IsInvertible) (r m K k : ℕ) :
    Nonempty (tensorObj (tensorObj (tensorPower L r) (tensorPower (tensorPower L m) K))
      (tensorPower (tensorPower L m) k) ≅ tensorPower L (r + m * (K + k))) := by
  obtain ⟨h₁, e₁⟩ := exists_mk_tensorPower_eq hL r
  obtain ⟨h₂, e₂⟩ := exists_mk_tensorPower_eq hL m
  obtain ⟨h₃, e₃⟩ := exists_mk_tensorPower_eq h₂ K
  obtain ⟨h₄, e₄⟩ := exists_mk_tensorPower_eq h₂ k
  obtain ⟨h₅, e₅⟩ := exists_mk_tensorPower_eq hL (r + m * (K + k))
  refine (Scheme.LineClass.mk_eq_mk_iff (hL := (h₁.tensorObj h₃).tensorObj h₄) (hM := h₅)).1 ?_
  rw [← Scheme.LineClass.mk_mul_mk (h₁.tensorObj h₃) h₄, ← Scheme.LineClass.mk_mul_mk h₁ h₃, e₁,
    e₃, e₄, e₅, e₂, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_add, add_assoc]

/-- Sections of two powers have a product, whose zeros are those of the factors. -/
theorem exists_nonvanishingLocus_eq_inf (hL : L.IsInvertible) {m n l : ℕ} (hl : m + n = l)
    (s : Γ(tensorPower L m, ⊤)) (t : Γ(tensorPower L n, ⊤)) :
    ∃ u : Γ(tensorPower L l, ⊤),
      nonvanishingLocus _ u = nonvanishingLocus _ s ⊓ nonvanishingLocus _ t := by
  subst hl
  obtain ⟨h₁, e₁⟩ := exists_mk_tensorPower_eq hL m
  obtain ⟨h₂, e₂⟩ := exists_mk_tensorPower_eq hL n
  obtain ⟨h₃, e₃⟩ := exists_mk_tensorPower_eq hL (m + n)
  obtain ⟨φ⟩ := Scheme.LineClass.mk_eq_mk_iff.1
    (show Scheme.LineClass.mk _ (h₁.tensorObj h₂) = Scheme.LineClass.mk _ h₃ by
      rw [← Scheme.LineClass.mk_mul_mk h₁ h₂, e₁, e₂, e₃, pow_add])
  exact ⟨φ.hom.app ⊤ (tmul s t), by rw [nonvanishingLocus_map_iso, nonvanishingLocus_tmul h₁ h₂]⟩

/-- A section of a power has powers, which have a value where the section has one. -/
theorem exists_le_nonvanishingLocus (hL : L.IsInvertible) {m : ℕ} (s : Γ(tensorPower L m, ⊤))
    (n : ℕ) : ∃ u : Γ(tensorPower L (m * n), ⊤),
      nonvanishingLocus _ s ≤ nonvanishingLocus _ u ∧
        (0 < n → nonvanishingLocus _ u = nonvanishingLocus _ s) := by
  obtain ⟨φ⟩ := nonempty_tensorPower_tensorPower hL m n
  refine ⟨φ.hom.app ⊤ (powSection s n), ?_⟩
  rw [nonvanishingLocus_map_iso]
  cases n with
  | zero =>
    refine ⟨le_top.trans (Eq.ge ?_), fun h => (lt_irrefl 0 h).elim⟩
    exact (nonvanishingLocus_structureModule (1 : Γ(X, ⊤))).trans (X.basicOpen_of_isUnit isUnit_one)
  | succ n =>
    rw [nonvanishingLocus_powSection (isInvertible_tensorPower hL m)]
    exact ⟨le_rfl, fun _ => rfl⟩

/-! ### No common zero -/

/-- Every ample line bundle has a power such that each point lies in an affine open set on which a
section of this power has no zero. -/
theorem exists_forall_isAffineOpen (hL : IsAmple L) : ∃ m > 0, ∀ x : X,
    ∃ s : Γ(tensorPower L m, ⊤), x ∈ nonvanishingLocus _ s ∧
      IsAffineOpen (nonvanishingLocus _ s) := by
  obtain ⟨hinv, hX, h⟩ := hL
  let P (S : Set X) : Prop := ∃ m > 0, ∀ x ∈ S, ∃ s : Γ(tensorPower L m, ⊤),
    x ∈ nonvanishingLocus _ s ∧ IsAffineOpen (nonvanishingLocus _ s)
  have key : P Set.univ := by
    refine isCompact_univ.induction_on (p := P) ⟨1, one_pos, fun x hx => hx.elim⟩
      (fun S T hST ⟨m, hm, h⟩ => ⟨m, hm, fun x hx => h x (hST hx)⟩) ?_ fun x _ => ?_
    · rintro S T ⟨m, hm, hS⟩ ⟨n, hn, hT⟩
      refine ⟨m * n, Nat.mul_pos hm hn, fun x hx => hx.elim (fun hx => ?_) fun hx => ?_⟩
      · obtain ⟨s, hxs, hs⟩ := hS x hx
        obtain ⟨u, -, hu⟩ := exists_le_nonvanishingLocus hinv s n
        exact ⟨u, by rwa [hu hn], by rwa [hu hn]⟩
      · obtain ⟨s, hxs, hs⟩ := hT x hx
        obtain ⟨u, -, hu⟩ := exists_le_nonvanishingLocus hinv s m
        rw [mul_comm]
        exact ⟨u, by rwa [hu hm], by rwa [hu hm]⟩
    · obtain ⟨n, s, hn, hxs, hs⟩ := h x
      exact ⟨nonvanishingLocus _ s, mem_nhdsWithin_of_mem_nhds ((Opens.isOpen _).mem_nhds hxs), n,
        hn, fun y hy => ⟨s, hy, hs⟩⟩
  obtain ⟨m, hm, h⟩ := key
  exact ⟨m, hm, fun x => h x trivial⟩

/-- Around each point, the powers of high enough degree in a fixed class modulo `m` have sections
without zero. -/
theorem exists_nhds_eventually_mem [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsInvertible)
    {m : ℕ} {s : Γ(tensorPower L m, ⊤)} (hs : IsAffineOpen (nonvanishingLocus _ s)) {x : X}
    (hx : x ∈ nonvanishingLocus _ s) (r : ℕ) : ∃ S ∈ nhds x, ∀ᶠ k in atTop, ∀ y ∈ S,
      ∃ t : Γ(tensorPower L (r + m * k), ⊤), y ∈ nonvanishingLocus _ t := by
  have hr := isInvertible_tensorPower hL r
  have hm := isInvertible_tensorPower hL m
  obtain ⟨e, V, hV, hxV, he⟩ := exists_isGenerator_res hs hr hx
  obtain ⟨K, hK⟩ := (eventually_exists_res_eq hr hm s e).exists
  obtain ⟨k, t, ht⟩ := hK.exists
  obtain ⟨φ⟩ := nonempty_iso_tensorPower hL r m K k
  have hxt : x ∈ nonvanishingLocus _ t :=
    (mem_nonvanishingLocus_of_res_eq hm ht hV he (one_smul _ _).symm hxV hx).2
      (by rwa [X.basicOpen_of_isUnit isUnit_one])
  refine ⟨nonvanishingLocus _ t ⊓ nonvanishingLocus _ s,
    (nonvanishingLocus _ t ⊓ nonvanishingLocus _ s).2.mem_nhds ⟨hxt, hx⟩, ?_⟩
  filter_upwards [eventually_ge_atTop (K + k)] with l hl y hy
  obtain ⟨u, hu, -⟩ := exists_le_nonvanishingLocus hL s (l - (K + k))
  obtain ⟨v, hv⟩ := exists_nonvanishingLocus_eq_inf hL (l := r + m * l)
    (by rw [add_assoc, ← mul_add, Nat.add_sub_cancel' hl]) (φ.hom.app ⊤ t) u
  rw [nonvanishingLocus_map_iso] at hv
  exact ⟨v, hv.ge ⟨hy.1, hu hy.2⟩⟩

/-- **The sections of every large power of an ample line bundle have no common zero.** -/
theorem eventually_forall_exists_mem [QuasiSeparatedSpace X] (hL : IsAmple L) :
    ∀ᶠ n in atTop, ∀ x : X, ∃ t : Γ(tensorPower L n, ⊤), x ∈ nonvanishingLocus _ t := by
  obtain ⟨m, hm, hcov⟩ := exists_forall_isAffineOpen hL
  obtain ⟨hinv, hX, -⟩ := hL
  have key (r : ℕ) : ∀ᶠ k in atTop, ∀ x ∈ (Set.univ : Set X),
      ∃ t : Γ(tensorPower L (r + m * k), ⊤), x ∈ nonvanishingLocus _ t := by
    refine isCompact_univ.induction_on (p := fun S => ∀ᶠ k in atTop, ∀ x ∈ S,
      ∃ t : Γ(tensorPower L (r + m * k), ⊤), x ∈ nonvanishingLocus _ t)
      (.of_forall fun k x hx => hx.elim) (fun S T hST h => h.mono fun k hk x hx => hk x (hST hx))
      (fun S T hS hT => (hS.and hT).mono fun k hk x hx => hx.elim (hk.1 x) (hk.2 x)) fun x _ => ?_
    obtain ⟨s, hxs, hs⟩ := hcov x
    obtain ⟨S, hS, h⟩ := exists_nhds_eventually_mem hinv hs hxs r
    exact ⟨S, mem_nhdsWithin_of_mem_nhds hS, h⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun r : Fin m => key r)
  filter_upwards [eventually_ge_atTop (N * m)] with n hn x
  have := hN (n / m) ((Nat.le_div_iff_mul_le hm).2 hn) ⟨n % m, Nat.mod_lt n hm⟩ x trivial
  rwa [Nat.mod_add_div] at this

end Checks.AmpleSections
