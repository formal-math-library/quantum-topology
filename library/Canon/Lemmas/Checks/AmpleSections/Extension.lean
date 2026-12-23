/-
Sections of line bundles off the zeros of a section, extended after multiplication by a power.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs
import Canon.Lemmas.StatementNotions.AmpleLineBundle.NonvanishingLocus

/-!
# Sections defined off the zeros of a section of a line bundle

Let `s` be a section of a line bundle `N` on a quasi-compact and quasi-separated scheme. A section
of a line bundle over the open set where `s` has no zero extends to the whole scheme after
multiplication by a large power of `s`, and a section that vanishes on this open set is killed by a
large power.

## Main results

* `Checks.AmpleSections.eventually_tmul_powSection_eq_zero`: powers that kill a section.
* `Checks.AmpleSections.eventually_exists_res_eq`: powers that extend a section.
-/

universe u

open CategoryTheory Opposite TopologicalSpace Filter AlgebraicGeometry Scheme.Modules
open StatementNotions

namespace Checks.AmpleSections

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Inside every open neighbourhood of a point there is an affine one on which a line bundle has a
generator. -/
theorem exists_isAffineOpen_isGenerator (hN : N.IsInvertible) {W : X.Opens} {x : X} (hx : x ∈ W) :
    ∃ A : X.Opens, IsAffineOpen A ∧ x ∈ A ∧ A ≤ W ∧ ∃ e : Γ(N, A), IsGenerator N e := by
  obtain ⟨U, hxU, e, he⟩ := hN.exists_isGenerator x
  obtain ⟨A, hA, hxA, hle⟩ :=
    Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens (show x ∈ W ⊓ U from ⟨hx, hxU⟩)
  exact ⟨A, hA, hxA, hle.trans inf_le_left, _, he.res (hle.trans inf_le_right)⟩

/-- Where a section is `f` times a generator, the points without zero are those of `D(f)`. -/
theorem basicOpen_eq_inf {A : X.Opens} {e : Γ(N, A)} (he : IsGenerator N e) {s : Γ(N, ⊤)}
    {f : Γ(X, A)} (hs : N.res le_top s = f • e) :
    X.basicOpen f = A ⊓ nonvanishingLocus N s := by
  ext x
  exact ⟨fun hx => ⟨X.basicOpen_le f hx,
    (mem_nonvanishingLocus_iff he hs (X.basicOpen_le f hx)).2 hx⟩,
    fun hx => (mem_nonvanishingLocus_iff he hs hx.1).1 hx.2⟩

/-- The product of the zero section with a section is zero. -/
theorem zero_tmul {U : X.Opens} (n : Γ(N, U)) : tmul (0 : Γ(M, U)) n = 0 := by
  have h := smul_tmul_left (0 : Γ(X, U)) (0 : Γ(M, U)) n
  rwa [zero_smul, zero_smul] at h

/-- The product with a difference of sections. -/
theorem sub_tmul {U : X.Opens} (m m' : Γ(M, U)) (n : Γ(N, U)) :
    tmul (m - m') n = tmul m n - tmul m' n :=
  eq_sub_of_add_eq (by rw [← add_tmul_left, sub_add_cancel])

/-- Products of a section with powers of another restrict. -/
theorem res_tmul_powSection {U V : X.Opens} (h : V ≤ U) (m : Γ(M, U)) (n : Γ(N, U)) (r : ℕ) :
    (tensorObj M (tensorPower N r)).res h (tmul m (powSection n r)) =
      tmul (M.res h m) (powSection (N.res h n) r) :=
  (res_tmul h m _).trans (congrArg (tmul (M.res h m)) (res_powSection h r))

/-- **A section over a quasi-compact open set that vanishes where `s` has no zero is killed by all
large powers of `s`.** -/
theorem eventually_tmul_powSection_eq_zero [M.IsQuasicoherent] (hN : N.IsInvertible)
    (s : Γ(N, ⊤)) {W : X.Opens} (hW : IsCompact (W : Set X)) {d : Γ(M, W)}
    (hd : M.res (inf_le_left : W ⊓ nonvanishingLocus N s ≤ W) d = 0) :
    ∀ᶠ k in atTop, tmul d (powSection (N.res (le_top : W ≤ ⊤) s) k) = 0 := by
  let P (S : Set X) : Prop := ∀ᶠ k in atTop, ∀ x ∈ S, ∃ (A : X.Opens) (h : A ≤ W), x ∈ A ∧
    (tensorObj M (tensorPower N k)).res h
      (tmul d (powSection (N.res (le_top : W ≤ ⊤) s) k)) = 0
  have key : P W := by
    refine hW.induction_on (p := P) (.of_forall fun k x hx => hx.elim)
      (fun S T hST h => h.mono fun k hk x hx => hk x (hST hx))
      (fun S T hS hT => (hS.and hT).mono fun k hk x hx => hx.elim (hk.1 x) (hk.2 x))
      fun x hx => ?_
    obtain ⟨A, hA, hxA, hAW, e, he⟩ := exists_isAffineOpen_isGenerator hN hx
    obtain ⟨f, hf⟩ := (he _ le_rfl).2 (N.res le_top s)
    replace hf : N.res le_top s = f • e := hf.symm.trans (by rw [res_self])
    have hle : X.basicOpen f ≤ W ⊓ nonvanishingLocus N s :=
      (basicOpen_eq_inf he hf).le.trans (inf_le_inf_right _ hAW)
    obtain ⟨n, hn⟩ := (isLocalizingOn_of_isAffineOpen (M := M) hA).exists_torsion f (M.res hAW d)
      (by rw [res_res, ← res_res inf_le_left hle, hd]; exact map_zero _)
    refine ⟨A, mem_nhdsWithin_of_mem_nhds (A.2.mem_nhds hxA), ?_⟩
    filter_upwards [eventually_ge_atTop n] with k hk y hy
    refine ⟨A, hAW, hy, ?_⟩
    rw [res_tmul_powSection, res_res, hf, powSection_smul, tmul_smul_right, ← smul_tmul_left,
      ← Nat.sub_add_cancel hk, pow_add, mul_smul, hn, smul_zero, zero_tmul]
  refine key.mono fun k hk => ?_
  refine TopCat.Presheaf.IsSheaf.section_ext (tensorObj M (tensorPower N k)).isSheaf
    fun x hx => ?_
  obtain ⟨A, hA, hxA, h⟩ := hk x hx
  exact ⟨A, hA, hxA, h.trans (map_zero _).symm⟩

/-- Around every point a section over the points where `s` has no zero, times any large power of
`s`, extends to an affine open set. -/
theorem exists_local_extension (hM : M.IsInvertible) (hN : N.IsInvertible) (s : Γ(N, ⊤))
    (e : Γ(M, nonvanishingLocus N s)) (x : X) :
    ∃ A : X.Opens, IsAffineOpen A ∧ x ∈ A ∧ ∀ᶠ K in atTop,
      ∃ t : Γ(tensorObj M (tensorPower N K), A),
        (tensorObj M (tensorPower N K)).res (inf_le_left : A ⊓ nonvanishingLocus N s ≤ A) t =
          tmul (M.res inf_le_right e) (powSection (N.res le_top s) K) := by
  have := hM.isQuasicoherent
  obtain ⟨A, hA, hxA, -, g, hg⟩ := exists_isAffineOpen_isGenerator hN (W := ⊤) (x := x) trivial
  obtain ⟨f, hf⟩ := (hg _ le_rfl).2 (N.res le_top s)
  replace hf : N.res le_top s = f • g := hf.symm.trans (by rw [res_self])
  have hD := basicOpen_eq_inf hg hf
  obtain ⟨n, t, ht⟩ := (isLocalizingOn_of_isAffineOpen (M := M) hA).exists_lift f
    (M.res (hD.le.trans inf_le_right) e)
  refine ⟨A, hA, hxA, ?_⟩
  filter_upwards [eventually_ge_atTop n] with K hK
  refine ⟨tmul (f ^ (K - n) • t) (powSection g K), res_injective_of_le hD.le hD.ge ?_⟩
  have hs : N.res (le_top : X.basicOpen f ≤ ⊤) s =
      X.presheaf.map (homOfLE (X.basicOpen_le f)).op f • N.res (X.basicOpen_le f) g := by
    rw [← res_smul, ← hf, res_res]
  rw [res_res, res_tmul_powSection, res_tmul_powSection, res_res, res_res, hs, powSection_smul,
    res_smul, ht, smul_smul, map_pow, ← pow_add, Nat.sub_add_cancel hK, tmul_smul_right,
    smul_tmul_left]

/-- **A section of a line bundle over the points where `s` has no zero extends to the whole scheme
after multiplication by large powers of `s`.** -/
theorem eventually_exists_res_eq [CompactSpace X] [QuasiSeparatedSpace X] (hM : M.IsInvertible)
    (hN : N.IsInvertible) (s : Γ(N, ⊤)) (e : Γ(M, nonvanishingLocus N s)) :
    ∀ᶠ K in atTop, ∀ᶠ k in atTop,
      ∃ t : Γ(tensorObj (tensorObj M (tensorPower N K)) (tensorPower N k), ⊤),
        (tensorObj (tensorObj M (tensorPower N K)) (tensorPower N k)).res le_top t =
          tmul (tmul e (powSection (N.res le_top s) K)) (powSection (N.res le_top s) k) := by
  choose A hA hxA hσ using exists_local_extension hM hN s e
  obtain ⟨c, hc⟩ := CompactSpace.elim_nhds_subcover (fun x => (A x : Set X))
    fun x => (A x).2.mem_nhds (hxA x)
  have hcov (x : X) : ∃ i : c, x ∈ A i.1 := by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (hc.ge (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  filter_upwards [eventually_all.2 fun i : c => hσ i.1] with K hK
  choose σ hσ using hK
  have hP := hM.tensorObj (isInvertible_tensorPower hN K)
  have := hP.isQuasicoherent
  have hres (i : c) {V : X.Opens} (h : V ≤ A i.1) (h' : V ≤ nonvanishingLocus N s) :
      (tensorObj M (tensorPower N K)).res h (σ i) =
        tmul (M.res h' e) (powSection (N.res le_top s) K) := by
    rw [← res_res inf_le_left (le_inf h h'), hσ, res_tmul_powSection, res_res, res_res]
  have hd (p : c × c) := eventually_tmul_powSection_eq_zero hN s
    (W := A p.1.1 ⊓ A p.2.1) (QuasiSeparatedSpace.inter_isCompact (A p.1.1 : Set X) (A p.2.1)
      (A p.1.1).2 (hA p.1.1).isCompact (A p.2.1).2 (hA p.2.1).isCompact)
    (d := (tensorObj M (tensorPower N K)).res inf_le_left (σ p.1) -
      (tensorObj M (tensorPower N K)).res inf_le_right (σ p.2)) (by
    refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    refine (res_res _ _ _).trans (Eq.trans ?_ (res_res _ _ _).symm)
    rw [hres _ _ inf_le_right, hres _ _ inf_le_right])
  filter_upwards [eventually_all.2 hd] with k hk
  let E := tensorObj (tensorObj M (tensorPower N K)) (tensorPower N k)
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, E.isSheaf⟩ (fun i : c => A i.1) ⊤
    (fun _ => homOfLE le_top) (fun x _ => Opens.mem_iSup.2 (hcov x))
    (fun i => tmul (σ i) (powSection (N.res le_top s) k)) (fun i j => by
      refine (res_tmul_powSection _ _ _ _).trans (Eq.trans ?_ (res_tmul_powSection _ _ _ _).symm)
      rw [res_res, res_res]
      exact sub_eq_zero.1 ((sub_tmul _ _ _).symm.trans (hk (i, j))))
  replace ht (i : c) : E.res le_top t = tmul (σ i) (powSection (N.res le_top s) k) := ht i
  refine ⟨t, TopCat.Presheaf.IsSheaf.section_ext E.isSheaf fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hcov x
  refine ⟨A i.1 ⊓ nonvanishingLocus N s, inf_le_right, ⟨hi, hx⟩, (res_res _ _ _).trans ?_⟩
  rw [← res_res le_top inf_le_left, ht, res_tmul_powSection, hres i _ inf_le_right]
  refine Eq.trans ?_ (res_tmul_powSection _ _ _ _).symm
  rw [res_tmul_powSection, res_res, res_res]

end Checks.AmpleSections
