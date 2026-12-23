/-
Hochschild homology does not change under quasi-isomorphisms of A∞ categories.
-/
import Canon.Lemmas.ChainFactorization.HochschildInvariance.LocalMaps
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Mathlib.LinearAlgebra.TensorAlgebra.Grading

/-!
# Invariance of Hochschild homology

Over a field, an A∞ functor that is bijective on objects and an isomorphism on the cohomology of the
morphism complexes induces a quasi-isomorphism of Hochschild complexes.  So the Hochschild homology
of an A∞ category is that of every differential graded category quasi-isomorphic to it.

* `ChainFactorization.hochschildChainMap`: the chain map that an A∞ functor induces.
* `ChainFactorization.quasiIso_hochschildChainMap`: it is a quasi-isomorphism.
* `ChainFactorization.nonempty_iso_hochschildHomology`: the same for chains of functors.

The proof filters Hochschild chains by length.  Up to shorter chains the boundary is the
differential of the morphisms and the chain map is the linear part of the functor, which has a
homotopy inverse.
-/

universe w u u'

open CategoryTheory GradedLinearQuiver Quiver TensorAlgebra

namespace ChainFactorization

noncomputable section

/-- **Relative cycles are relative boundaries** for a homotopy equivalence `f`, all equations up to
submodules. -/
theorem relative_boundary {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {S : Submodule K M} {T : Submodule K N} {d u : M →ₗ[K] M}
    {d' v : N →ₗ[K] N} {f : M →ₗ[K] N} {g : N →ₗ[K] M} (hf : ∀ x, f (d x) = d' (f x))
    (hg : ∀ y, g (d' y) = d (g y)) (hu : ∀ x, d (u x) + u (d x) = g (f x) - x)
    (hv : ∀ y, d' (v y) + v (d' y) = f (g y) - y) (hfS : ∀ x ∈ S, f x ∈ T) (hgT : ∀ y ∈ T, g y ∈ S)
    (huS : ∀ x ∈ S, u x ∈ S) (hvT : ∀ y ∈ T, v y ∈ T) {a : M} {b c : N} {x : M} (ha : d a ∈ S)
    (hb : d' b - f a ∈ T) (hc : c = b - f (g b - u a)) (hx : x = g b - u a + g c) :
    d x - a ∈ S ∧ f x - b - d' (v c) ∈ T := by
  have h₁ : d (g b - u a) - a ∈ S := by
    have h : d (g b - u a) - a = g (d' b - f a) + u (d a) := by
      rw [map_sub, map_sub, hg, eq_sub_of_add_eq (hu a)]
      abel
    rw [h]
    exact add_mem (hgT _ hb) (huS _ ha)
  have h₂ : d' c ∈ T := by
    have h : d' c = d' b - f a - f (d (g b - u a) - a) := by
      rw [hc, map_sub, ← hf, map_sub f (d _)]
      abel
    rw [h]
    exact sub_mem hb (hfS _ h₁)
  refine ⟨?_, ?_⟩
  · rw [hx, map_add, ← hg, add_sub_right_comm]
    exact add_mem h₁ (hgT _ h₂)
  · have h : f x - b - d' (v c) = v (d' c) := by
      rw [hx, map_add, eq_sub_of_add_eq (hv c), hc]
      abel
    rw [h]
    exact hvT _ h₂

section Length

variable {K : Type w} [CommRing K] {Q : GradedLinearQuiver.{w, u} K}

/-- Hochschild chains that are combinations of short words are combinations of short paths. -/
theorem hochschildChains_inf_shortWords_le (m : ℤ) (n : ℕ) :
    hochschildChains Q m ⊓ shortWords K (Arrows Q) n ≤ Submodule.span K {w | ∃ (X : Q.Obj)
      (t : Path X X), t.length ≠ 0 ∧ (t.length : ℤ) - 1 - pathDeg t = m ∧ t.length < n ∧
        w = pathWord t} := by
  classical
  let ℳ (k : ℕ) : Submodule K (TensorAlgebra K (Arrows Q)) :=
    LinearMap.range (ι K : Arrows Q →ₗ[K] TensorAlgebra K (Arrows Q)) ^ k
  let E : TensorAlgebra K (Arrows Q) →ₗ[K] TensorAlgebra K (Arrows Q) :=
    ∑ k ∈ Finset.range n, GradedAlgebra.proj ℳ k
  have hE {k : ℕ} {x : TensorAlgebra K (Arrows Q)} (hx : x ∈ ℳ k) :
      E x = if k < n then x else 0 := by
    have h (j : ℕ) : GradedAlgebra.proj ℳ j x = if k = j then x else 0 := by
      rw [GradedAlgebra.proj_apply]
      split_ifs with h
      · subst h
        exact DirectSum.decompose_of_mem_same ℳ hx
      · exact DirectSum.decompose_of_mem_ne ℳ hx h
    simp only [E, LinearMap.sum_apply, h, Finset.sum_ite_eq, Finset.mem_range]
  have hℳ (l : ℕ) : shortWords K (Arrows Q) l ≤ ⨆ (k : ℕ) (_ : k < l), ℳ k := by
    induction l with
    | zero => exact bot_le
    | succ l ih =>
      refine shortWords_le ?_ fun x hx v => ?_
      · exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem l.succ_pos
          (by rw [show ℳ 0 = 1 from pow_zero _]; exact Submodule.one_le.1 le_rfl))
      · refine (iSup₂_le fun k hk y hy => ?_ : ⨆ (k : ℕ) (_ : k < l), ℳ k ≤
          (⨆ (k : ℕ) (_ : k < l + 1), ℳ k).comap (LinearMap.mulRight K (ι K v))) (ih hx)
        exact Submodule.mem_iSup_of_mem (k + 1) (Submodule.mem_iSup_of_mem (Nat.succ_lt_succ hk)
          (by
            rw [show ℳ (k + 1) = ℳ k * _ from pow_succ _ k]
            exact Submodule.mul_mem_mul hy ⟨v, rfl⟩))
  have h₁ : shortWords K (Arrows Q) n ≤ LinearMap.eqLocus E LinearMap.id :=
    (hℳ n).trans (iSup₂_le fun k hk y hy => (hE hy).trans (if_pos hk))
  rintro x ⟨hx, hx'⟩
  rw [← show E x = x from h₁ hx']
  refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : hochschildChains Q m ≤ _) hx)
  rintro _ ⟨X, t, ht, hm, rfl⟩
  have htm {Y : Q.Obj} (t : Path X Y) : pathWord t ∈ ℳ t.length := by
    induction t with
    | nil => exact Submodule.one_le.1 (pow_zero _).ge
    | cons t e ih =>
      rw [Path.length_cons, show ℳ (t.length + 1) = ℳ t.length * _ from pow_succ _ _]
      exact Submodule.mul_mem_mul ih ⟨_, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, hE (htm t)]
  split_ifs with h
  · exact Submodule.subset_span ⟨X, t, ht, hm, h, rfl⟩
  · exact zero_mem _

end Length

section Maps

variable {K : Type w} [CommRing K] {Q : GradedLinearQuiver.{w, u} K}
  {R : GradedLinearQuiver.{w, u'} K} {A : AInfinityCategory Q} {B : AInfinityCategory R}
  (F : AInfinityFunctor A B) {m : ℤ} {n : ℕ} {x : TensorAlgebra K (Arrows Q)}

/-- On short Hochschild chains, the boundary applies the differential of the morphisms, up to
shorter ones. -/
theorem boundaryMap_sub_mem (hx : x ∈ hochschildChains Q m)
    (hx' : x ∈ shortWords K (Arrows Q) (n + 1)) :
    boundaryMap A x - wordD A x ∈ shortWords K (Arrows Q) n := by
  refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : _ ≤
    (shortWords K (Arrows Q) n).comap (boundaryMap A - wordD A))
      (hochschildChains_inf_shortWords_le m (n + 1) ⟨hx, hx'⟩))
  rintro _ ⟨X, t, ht, -, hn, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, boundaryMap_pathWord A t ht]
  exact shortWords_mono (Nat.lt_succ_iff.1 hn) (boundary_sub_mem t ht)

/-- On short Hochschild chains, the map of an A∞ functor applies its linear part, up to shorter
ones. -/
theorem loopMap_sub_mem (hx : x ∈ hochschildChains Q m)
    (hx' : x ∈ shortWords K (Arrows Q) (n + 1)) :
    loopMap F x - lettersMap (arrowMap F) x ∈ shortWords K (Arrows R) n := by
  refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : _ ≤
    (shortWords K (Arrows R) n).comap (loopMap F - (lettersMap (arrowMap F)).toLinearMap))
      (hochschildChains_inf_shortWords_le m (n + 1) ⟨hx, hx'⟩))
  rintro _ ⟨X, t, ht, -, hn, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, loopMap_pathWord F t ht]
  exact shortWords_mono (Nat.lt_succ_iff.1 hn) (loopImage_sub_mem F t ht)

/-- **The map of an A∞ functor is a chain map** on Hochschild chains. -/
theorem boundaryMap_loopMap (hx : x ∈ hochschildChains Q m) :
    boundaryMap B (loopMap F x) = loopMap F (boundaryMap A x) := by
  refine (Submodule.span_le.2 ?_ : hochschildChains Q m ≤
    LinearMap.eqLocus (boundaryMap B ∘ₗ loopMap F) (loopMap F ∘ₗ boundaryMap A)) hx
  rintro _ ⟨X, t, ht, -, rfl⟩
  show boundaryMap B (loopMap F (pathWord t)) = loopMap F (boundaryMap A (pathWord t))
  rw [loopMap_pathWord F t ht, boundaryMap_pathWord A t ht, boundaryMap_loopImage]

end Maps

section Signs

variable {K : Type w} [CommRing K] {Q : GradedLinearQuiver.{w, u} K}
  {R : GradedLinearQuiver.{w, u'} K}

theorem arrowSign_of_mem {X Y : Q.Obj} {n : ℤ} {x : Arrows Q} (hx : x ∈ arrowsDeg Q X Y n) :
    arrowSign Q x = ((n - 1).negOnePow : ℤ) • x := by
  obtain ⟨x, hx, rfl⟩ := hx
  exact arrowSign_incl (⟨n, x, hx⟩ : X ⟶ Y)

theorem arrowSign_comp {a : Arrows Q →ₗ[K] Arrows R} {τ : Q.Obj → R.Obj} {j : ℤ}
    (ha : RespectsEnds a τ j) : arrowSign R ∘ₗ a = (j.negOnePow : ℤ) • (a ∘ₗ arrowSign Q) := by
  refine arrows_ext fun X Y e => ?_
  have h := arrowsIncl_mem e
  rw [LinearMap.comp_apply, arrowSign_of_mem (ha _ _ _ _ h), LinearMap.smul_apply,
    LinearMap.comp_apply, arrowSign_of_mem h, map_zsmul, smul_smul, ← Units.val_mul,
    ← Int.negOnePow_add, show e.1 + j - 1 = j + (e.1 - 1) by ring]

theorem respectsEnds_arrowSign : RespectsEnds (arrowSign Q) id 0 := fun X Y n x hx => by
  rw [arrowSign_of_mem hx, add_zero]
  exact zsmul_mem hx _

theorem arrowSign_comp_arrowSign : arrowSign Q ∘ₗ arrowSign Q = LinearMap.id := by
  refine arrows_ext fun X Y e => ?_
  have h := arrowsIncl_mem e
  rw [LinearMap.comp_apply, arrowSign_of_mem h, map_zsmul, arrowSign_of_mem h, smul_smul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, LinearMap.id_apply]

/-- A homotopy of local maps gives one of tensors of arrows. -/
theorem wordD_homotopy {A : AInfinityCategory Q} {φ h : Arrows Q →ₗ[K] Arrows Q}
    (hφ : RespectsEnds φ id 0) (hh : RespectsEnds h id (-1))
    (hφd : ∀ x, φ (arrowD A x) = arrowD A (φ x))
    (hdh : ∀ x, arrowD A (h x) + h (arrowD A x) = φ x - x) (x : TensorAlgebra K (Arrows Q)) :
    wordD A (letterMap (arrowSign Q) φ h x) + letterMap (arrowSign Q) φ h (wordD A x) =
      lettersMap φ x - x := by
  refine letterMap_homotopy arrowSign_comp_arrowSign ?_ ?_ ?_ (LinearMap.ext hφd)
    (LinearMap.ext hdh) x
  · rw [arrowSign_comp (respectsEnds_arrowD A)]
    simp
  · rw [arrowSign_comp hh]
    simp
  · rw [arrowSign_comp hφ]
    simp

theorem lettersMap_wordD {A : AInfinityCategory Q} {B : AInfinityCategory R}
    {a : Arrows Q →ₗ[K] Arrows R} {τ : Q.Obj → R.Obj} (ha : RespectsEnds a τ 0)
    (had : ∀ x, a (arrowD A x) = arrowD B (a x)) (x : TensorAlgebra K (Arrows Q)) :
    lettersMap a (wordD A x) = wordD B (lettersMap a x) := by
  refine lettersMap_letterMap (c := a) (c' := a) (h' := arrowD B) ?_ rfl (LinearMap.ext had) x
  rw [arrowSign_comp ha]
  simp

end Signs

section Main

variable {K : Type w} [Field K] {Q : GradedLinearQuiver.{w, u} K}
  {R : GradedLinearQuiver.{w, u'} K} {A : AInfinityCategory Q} {B : AInfinityCategory R}
  {F : AInfinityFunctor A B}

/-- Every relative cycle of the map of an A∞ functor is a relative boundary. -/
theorem exists_boundaryMap_eq (hobj : Function.Bijective F.obj)
    (hF : F.IsCohomologicallyFullyFaithful) (n : ℕ) :
    ∀ (m : ℤ) {a : TensorAlgebra K (Arrows Q)}, a ∈ hochschildChains Q m →
      a ∈ shortWords K (Arrows Q) n → boundaryMap A a = 0 →
        ∀ {b : TensorAlgebra K (Arrows R)}, b ∈ hochschildChains R (m + 1) →
          b ∈ shortWords K (Arrows R) n → boundaryMap B b = loopMap F a →
            ∃ x ∈ hochschildChains Q (m + 1), ∃ y ∈ hochschildChains R (m + 1 + 1),
              boundaryMap A x = a ∧ boundaryMap B y = loopMap F x - b := by
  obtain ⟨τ, g, h, k, hg, hh, hk, hτ, hτ', hgd, hdh, hdk⟩ := exists_homotopyInverse F hobj hF
  let f := arrowMap F
  have hf : RespectsEnds f F.obj 0 := respectsEnds_arrowMap F
  have hgf : RespectsEnds (g ∘ₗ f) id 0 := fun X Y n x hx => by
    have := hg _ _ _ _ (hf _ _ _ _ hx)
    rwa [hτ, hτ, add_zero] at this
  have hfg : RespectsEnds (f ∘ₗ g) id 0 := fun X Y n x hx => by
    have := hf _ _ _ _ (hg _ _ _ _ hx)
    rwa [hτ', hτ', add_zero] at this
  have hfd (x : Arrows Q) : f (arrowD A x) = arrowD B (f x) := (arrowD_arrowMap F x).symm
  have H := wordD_homotopy hgf hh (fun x => by rw [LinearMap.comp_apply, hfd, hgd]; rfl) hdh
  have H' := wordD_homotopy hfg hk (fun x => by rw [LinearMap.comp_apply, hgd, hfd]; rfl) hdk
  have hD := lettersMap_wordD hf hfd
  have hD' := lettersMap_wordD hg hgd
  induction n with
  | zero =>
    rintro m a - (rfl : a = 0) - b - (rfl : b = 0) -
    exact ⟨0, zero_mem _, 0, zero_mem _, map_zero _, by simp⟩
  | succ n ih =>
    intro m a ha han hda b hb hbn hdb
    have e₁ : wordD A a ∈ shortWords K (Arrows Q) n := by
      have h₁ := boundaryMap_sub_mem (A := A) ha han
      rwa [hda, zero_sub, neg_mem_iff] at h₁
    have e₂ : wordD B b - lettersMap f a ∈ shortWords K (Arrows R) n := by
      have h₁ := sub_mem (loopMap_sub_mem F ha han) (boundaryMap_sub_mem (A := B) hb hbn)
      rwa [hdb, sub_sub_sub_cancel_left] at h₁
    let f' := (lettersMap f).toLinearMap
    let g' := (lettersMap g).toLinearMap
    let c := b - f' (g' b - letterMap (arrowSign Q) (g ∘ₗ f) h a)
    let x := g' b - letterMap (arrowSign Q) (g ∘ₗ f) h a + g' c
    let y := letterMap (arrowSign R) (f ∘ₗ g) k c
    obtain ⟨h₁, h₂⟩ : wordD A x - a ∈ shortWords K (Arrows Q) n ∧
        f' x - b - wordD B y ∈ shortWords K (Arrows R) n :=
      relative_boundary (f := f') (g := g') hD hD'
        (fun x => (H x).trans (congrArg (· - x) (lettersMap_lettersMap f g x).symm))
        (fun x => (H' x).trans (congrArg (· - x) (lettersMap_lettersMap g f x).symm))
        (fun _ => lettersMap_mem f) (fun _ => lettersMap_mem g) (fun _ => letterMap_mem _ _ _)
        (fun _ => letterMap_mem _ _ _) e₁ e₂ rfl rfl
    have hx₀ : g' b - letterMap (arrowSign Q) (g ∘ₗ f) h a ∈ hochschildChains Q (m + 1) := by
      have h₁ := letterMap_mem_hochschildChains respectsEnds_arrowSign hgf hh ha
      rw [sub_neg_eq_add] at h₁
      exact sub_mem (lettersMap_mem_hochschildChains hg hb) h₁
    have hc : c ∈ hochschildChains R (m + 1) :=
      sub_mem hb (lettersMap_mem_hochschildChains hf hx₀)
    have hx : x ∈ hochschildChains Q (m + 1) :=
      add_mem hx₀ (lettersMap_mem_hochschildChains hg hc)
    have hy : y ∈ hochschildChains R (m + 1 + 1) := by
      have h₁ := letterMap_mem_hochschildChains respectsEnds_arrowSign hfg hk hc
      rwa [sub_neg_eq_add] at h₁
    have hx₀n : g' b - letterMap (arrowSign Q) (g ∘ₗ f) h a ∈ shortWords K (Arrows Q) (n + 1) :=
      sub_mem (lettersMap_mem g hbn) (letterMap_mem _ _ _ han)
    have hcn : c ∈ shortWords K (Arrows R) (n + 1) := sub_mem hbn (lettersMap_mem f hx₀n)
    have hxn : x ∈ shortWords K (Arrows Q) (n + 1) := add_mem hx₀n (lettersMap_mem g hcn)
    have hyn : y ∈ shortWords K (Arrows R) (n + 1) := letterMap_mem _ _ _ hcn
    clear_value x y
    have e₃ : a - boundaryMap A x ∈ shortWords K (Arrows Q) n := by
      have h := neg_mem (add_mem (boundaryMap_sub_mem (A := A) hx hxn) h₁)
      rwa [sub_add_sub_cancel, neg_sub] at h
    have e₄ : boundaryMap A (a - boundaryMap A x) = 0 := by
      rw [map_sub, hda, boundaryMap_boundaryMap A x hx, sub_zero]
    have e₅ : b - loopMap F x + boundaryMap B y ∈ shortWords K (Arrows R) n := by
      have h := sub_mem (boundaryMap_sub_mem (A := B) hy hyn)
        (add_mem (loopMap_sub_mem F hx hxn) h₂)
      have h' : b - loopMap F x + boundaryMap B y = boundaryMap B y - wordD B y -
          (loopMap F x - lettersMap f x + (f' x - b - wordD B y)) := by
        show _ = _ - (_ - f' x + _)
        abel
      rwa [h']
    have e₆ : boundaryMap B (b - loopMap F x + boundaryMap B y) =
        loopMap F (a - boundaryMap A x) := by
      rw [map_add, map_sub, hdb, boundaryMap_boundaryMap B y hy, add_zero, map_sub,
        boundaryMap_loopMap F hx]
    obtain ⟨x', hx', y', hy', hdx', hdy'⟩ := ih m (sub_mem ha (boundaryMap_mem A m x hx)) e₃ e₄
      (add_mem (sub_mem hb (loopMap_mem F hx)) (boundaryMap_mem B _ y hy)) e₅ e₆
    refine ⟨x + x', add_mem hx hx', y + y', add_mem hy hy', ?_, ?_⟩
    · rw [map_add, hdx', add_sub_cancel]
    · rw [map_add, hdy', map_add]
      abel

end Main

section Complex

variable {K : Type w} [CommRing K] {Q R : GradedLinearQuiver.{w, u} K} {A : AInfinityCategory Q}
  {B : AInfinityCategory R}

theorem exists_mem_shortWords {m : ℤ} {x : TensorAlgebra K (Arrows Q)}
    (hx : x ∈ hochschildChains Q m) : ∃ n, x ∈ shortWords K (Arrows Q) n := by
  refine (Submodule.mem_iSup_of_directed _ shortWords_mono.directed_le).1
    ((Submodule.span_le.2 ?_ : hochschildChains Q m ≤ ⨆ n, shortWords K (Arrows Q) n) hx)
  rintro _ ⟨X, t, -, -, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (pathWord_mem_shortWords t (Nat.lt_succ_self _))

theorem hochschildChainComplex_d (m : ℤ) : (hochschildChainComplex A).d (m + 1) m =
    ModuleCat.ofHom ((boundaryMap A).restrict (boundaryMap_mem A m)) :=
  ChainComplex.of_d (fun m => ModuleCat.of K (hochschildChains Q m))
    (fun m => ModuleCat.ofHom ((boundaryMap A).restrict (boundaryMap_mem A m))) m

/-- The chain map of Hochschild complexes that an A∞ functor induces. -/
def hochschildChainMap (F : AInfinityFunctor A B) :
    hochschildChainComplex A ⟶ hochschildChainComplex B :=
  ChainComplex.ofHom
    (fun m => ModuleCat.ofHom ((loopMap F).restrict fun _ hx => loopMap_mem (m := m) F hx))
    fun m => by
      rw [hochschildChainComplex_d, hochschildChainComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (boundaryMap_loopMap F x.2))

end Complex

section QuasiIso

variable {K : Type w} [Field K] {Q R : GradedLinearQuiver.{w, u} K} {A : AInfinityCategory Q}
  {B : AInfinityCategory R} {F : AInfinityFunctor A B}

/-- **The chain map of an A∞ functor** that is bijective on objects and an isomorphism on the
cohomology of the morphism complexes is a quasi-isomorphism. -/
theorem quasiIso_hochschildChainMap (hobj : Function.Bijective F.obj)
    (hF : F.IsCohomologicallyFullyFaithful) : QuasiIso (hochschildChainMap F) := by
  refine (quasiIso_iff _).2 fun j => ?_
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (sub_add_cancel j 1).symm⟩
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (m + 1 + 1) (m + 1) m
    (ChainComplex.prev _ _) ((ChainComplex.next _ _).trans (add_sub_cancel_right m 1)),
    hochschildChainComplex_d, hochschildChainComplex_d, hochschildChainComplex_d,
    hochschildChainComplex_d]
  refine ⟨fun z hz => ?_, fun x w hx hw => ?_⟩
  · obtain ⟨n, hn⟩ := exists_mem_shortWords z.2
    obtain ⟨x, hx, y, hy, hdx, hdy⟩ := exists_boundaryMap_eq hobj hF n m (zero_mem _) (zero_mem _)
      (map_zero _) z.2 hn ((congrArg Subtype.val hz).trans (map_zero _).symm)
    refine ⟨⟨x, hx⟩, ⟨-y, neg_mem hy⟩, Subtype.ext hdx, Subtype.ext ?_⟩
    show z.1 = loopMap F x + boundaryMap B (-y)
    rw [map_neg, hdy]
    abel
  · obtain ⟨n, hn⟩ := exists_mem_shortWords x.2
    obtain ⟨n', hn'⟩ := exists_mem_shortWords w.2
    obtain ⟨y, hy, -, -, hdy, -⟩ := exists_boundaryMap_eq hobj hF (max n n') (m + 1) x.2
      (shortWords_mono (le_max_left n n') hn) (congrArg Subtype.val hx) w.2
      (shortWords_mono (le_max_right n n') hn') (congrArg Subtype.val hw).symm
    exact ⟨⟨y, hy⟩, Subtype.ext hdy.symm⟩

/-- **Invariance of Hochschild homology.** Over a field, A∞ categories that are joined by a chain of
A∞ functors, each bijective on objects and an isomorphism on the cohomology of the morphism
complexes, have isomorphic Hochschild homology. -/
theorem nonempty_iso_hochschildHomology
    (h : Relation.EqvGen (fun C D : Σ Q : GradedLinearQuiver.{w, u} K, AInfinityCategory Q =>
      ∃ F : AInfinityFunctor C.2 D.2, Function.Bijective F.obj ∧ F.IsCohomologicallyFullyFaithful)
        ⟨Q, A⟩ ⟨R, B⟩) (n : ℤ) :
    Nonempty ((hochschildChainComplex A).homology n ≅ (hochschildChainComplex B).homology n) := by
  suffices h' : ∀ C D : Σ Q : GradedLinearQuiver.{w, u} K, AInfinityCategory Q,
      Relation.EqvGen _ C D → Nonempty ((hochschildChainComplex C.2).homology n ≅
        (hochschildChainComplex D.2).homology n) from h' _ _ h
  intro C D h
  induction h with
  | rel C D h =>
    obtain ⟨F, hobj, hF⟩ := h
    have := quasiIso_hochschildChainMap hobj hF
    exact ⟨isoOfQuasiIsoAt (hochschildChainMap F) n⟩
  | refl C => exact ⟨Iso.refl _⟩
  | symm C D _ ih => exact ih.map Iso.symm
  | trans C D E _ _ ih ih' => exact ih.elim fun e => ih'.map e.trans

end QuasiIso

end

end ChainFactorization
