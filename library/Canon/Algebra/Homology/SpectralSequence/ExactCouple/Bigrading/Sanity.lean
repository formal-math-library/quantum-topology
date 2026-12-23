/-
Tests for bigradings of exact couples.
-/
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Bigrading
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Defs.Sanity
import Canon.Algebra.Homology.SpectralSequence.Filtered
import Canon.Lemmas.DirectSum.IsInternalPair
import Mathlib.LinearAlgebra.Prod

/-!
# Tests for `ExactCouple.Bigrading` and `ExactCouple.StandardBigrading`

* in a bigraded couple `D` and `E` are the sums of their independent summands, and `j ∘ k` is
  homogeneous of bidegree `deg j + deg k`;
* with the standard bigrading `i`, `j`, `k` and `j ∘ k` move the bidegree `(p, q)` to
  `(p + 1, q - 1)`, `(p, q)`, `(p - 1, q)` and `(p - 1, q)`;
* example: the two-step couple `D = E = ℤ × ℤ`, `i (u, v) = (0, u)`, `j (u, v) = (u, 0)`,
  `k (s, t) = (0, t)`, standardly bigraded with `D_{0,0}`, `D_{1,-1}`, `E_{0,0}`, `E_{2,-1}` of
  rank one;
* non-example: the Bockstein couple `D = ℤ`, `E = ℤ/2`, `i = 2` has no standard bigrading;
* the summands determine the bidegrees of `i` or of `k`, so a standardly bigraded couple with
  `E ≠ 0` is not bigraded by the same summands with the negated triple `(-1, 1)`, `(0, 0)`,
  `(1, 0)`;
* in every standard bigrading of the two-step couple the second differential has bidegree
  `(-2, 1)`;
* the derived couples of a standardly bigraded couple are bigraded with `j` of bidegree
  `(-(r - 1), r - 1)`, and in the derived couple of the two-step couple `j²` moves `D²_{1,-1}`
  into `E²_{0,0}`;
* the source's example: the couple of a filtered chain complex is standardly bigraded by
  `D_{p,q} = H_{p+q}(F_pA)`, `E_{p,q} = H_{p+q}(F_pA/F_{p-1}A)`, and not by these summands with
  the negated triple.
-/

namespace ExactCoupleBigradingSanity

open CategoryTheory ExactCoupleSanity

universe u v

section General

variable {R : Type u} [Ring R] {C : ExactCouple.{u, v} R}

/-- In a bigraded exact couple the modules `D` and `E` are the sums of their summands, and the
summands are independent. -/
theorem iSup_grade_eq_top {a b c : ℤ × ℤ} (B : C.Bigrading a b c) :
    (⨆ x, B.gradeD x = ⊤ ∧ iSupIndep B.gradeD) ∧ (⨆ x, B.gradeE x = ⊤ ∧ iSupIndep B.gradeE) :=
  ⟨⟨B.isInternal_D.submodule_iSup_eq_top, B.isInternal_D.submodule_iSupIndep⟩,
    ⟨B.isInternal_E.submodule_iSup_eq_top, B.isInternal_E.submodule_iSupIndep⟩⟩

/-- The composite `j ∘ k : E → E` of a bigraded exact couple is homogeneous of bidegree
`deg j + deg k`. -/
theorem map_comp_le {a b c : ℤ × ℤ} (B : C.Bigrading a b c) (x : ℤ × ℤ) :
    (B.gradeE x).map (C.k ≫ C.j).hom ≤ B.gradeE (x + (b + c)) := by
  rintro _ ⟨e, he, rfl⟩
  rw [add_comm b c, ← add_assoc]
  exact B.map_j _ (Submodule.mem_map_of_mem (B.map_k x (Submodule.mem_map_of_mem he)))

/-- With the standard bigrading, `i` sends `D_{p,q}` into `D_{p+1,q-1}`, `j` sends `D_{p,q}` into
`E_{p,q}`, `k` sends `E_{p,q}` into `D_{p-1,q}`, and `j ∘ k` sends `E_{p,q}` into `E_{p-1,q}`. -/
theorem standardBigrading_map_le (B : C.StandardBigrading) (p q : ℤ) :
    (B.gradeD (p, q)).map C.i.hom ≤ B.gradeD (p + 1, q - 1) ∧
      (B.gradeD (p, q)).map C.j.hom ≤ B.gradeE (p, q) ∧
      (B.gradeE (p, q)).map C.k.hom ≤ B.gradeD (p - 1, q) ∧
      (B.gradeE (p, q)).map (C.k ≫ C.j).hom ≤ B.gradeE (p - 1, q) := by
  have e1 : ((p, q) : ℤ × ℤ) + (1, -1) = (p + 1, q - 1) := by ext <;> simp [sub_eq_add_neg]
  have e2 : ((p, q) : ℤ × ℤ) + (0, 0) = (p, q) := by ext <;> simp
  have e3 : ((p, q) : ℤ × ℤ) + (-1, 0) = (p - 1, q) := by ext <;> simp [sub_eq_add_neg]
  have e4 : ((p, q) : ℤ × ℤ) + ((0, 0) + (-1, 0)) = (p - 1, q) := by
    ext <;> simp [sub_eq_add_neg]
  have h1 := B.map_i (p, q)
  have h2 := B.map_j (p, q)
  have h3 := B.map_k (p, q)
  have h4 := map_comp_le B (p, q)
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  exact ⟨h1, h2, h3, h4⟩

end General

/-- The two-step couple over `ℤ`: `D = E = ℤ × ℤ` with `i (u, v) = (0, u)`, `j (u, v) = (u, 0)` and
`k (s, t) = (0, t)`. Here `i ≠ 0`, the first differential `j ∘ k` is zero and the second one is
not. -/
def twoStep : ExactCouple.{0, 0} ℤ where
  D := ModuleCat.of ℤ (ℤ × ℤ)
  E := ModuleCat.of ℤ (ℤ × ℤ)
  i := ModuleCat.ofHom ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ))
  j := ModuleCat.ofHom ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ))
  k := ModuleCat.ofHom ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ))
  exact_ij := by
    rintro ⟨u, v⟩
    change (u, (0 : ℤ)) = 0 ↔ ∃ x : ℤ × ℤ, ((0 : ℤ), x.1) = (u, v)
    rw [Prod.mk_eq_zero]
    exact ⟨fun h => ⟨(v, 0), by rw [h.1]⟩, fun ⟨x, h⟩ => ⟨(congrArg Prod.fst h).symm, rfl⟩⟩
  exact_jk := by
    rintro ⟨s, t⟩
    change ((0 : ℤ), t) = 0 ↔ ∃ x : ℤ × ℤ, (x.1, (0 : ℤ)) = (s, t)
    rw [Prod.mk_eq_zero]
    exact ⟨fun h => ⟨(s, 0), by rw [h.2]⟩, fun ⟨x, h⟩ => ⟨rfl, (congrArg Prod.snd h).symm⟩⟩
  exact_ki := by
    rintro ⟨u, v⟩
    change ((0 : ℤ), u) = 0 ↔ ∃ e : ℤ × ℤ, ((0 : ℤ), e.2) = (u, v)
    rw [Prod.mk_eq_zero]
    exact ⟨fun h => ⟨(0, v), by rw [h.2]⟩, fun ⟨e, h⟩ => ⟨rfl, (congrArg Prod.fst h).symm⟩⟩

/-- The standard bigrading of the two-step couple: `D_{0,0} = ℤ × 0`, `D_{1,-1} = 0 × ℤ`,
`E_{0,0} = ℤ × 0`, `E_{2,-1} = 0 × ℤ`, all other summands zero. -/
def twoStepBigrading : twoStep.StandardBigrading where
  gradeD x := if x = (0, 0) then LinearMap.range (LinearMap.inl ℤ ℤ ℤ) else
    if x = (1, -1) then LinearMap.range (LinearMap.inr ℤ ℤ ℤ) else ⊥
  gradeE x := if x = (0, 0) then LinearMap.range (LinearMap.inl ℤ ℤ ℤ) else
    if x = (2, -1) then LinearMap.range (LinearMap.inr ℤ ℤ ℤ) else ⊥
  isInternal_D :=
    DirectSum.isInternal_ite_of_isCompl (by decide) LinearMap.isCompl_range_inl_inr
  isInternal_E :=
    DirectSum.isInternal_ite_of_isCompl (by decide) LinearMap.isCompl_range_inl_inr
  map_i x := by
    rintro _ ⟨d, hd, rfl⟩
    by_cases h0 : x = (0, 0)
    · subst h0
      rw [if_neg (by decide), if_pos (by decide)]
      exact ⟨d.1, rfl⟩
    · rw [if_neg h0] at hd
      by_cases h1 : x = (1, -1)
      · subst h1
        rw [if_pos rfl] at hd
        obtain ⟨v, rfl⟩ := hd
        exact (congrArg (· ∈ _) (show twoStep.i.hom (LinearMap.inr ℤ ℤ ℤ v) = 0 from rfl)).mpr
          (zero_mem _)
      · rw [if_neg h1] at hd
        rw [(Submodule.mem_bot ℤ).1 (SetLike.mem_coe.1 hd), map_zero]
        exact zero_mem _
  map_j x := by
    rintro _ ⟨d, hd, rfl⟩
    by_cases h0 : x = (0, 0)
    · subst h0
      rw [if_pos (by decide)]
      exact ⟨d.1, rfl⟩
    · rw [if_neg h0] at hd
      by_cases h1 : x = (1, -1)
      · subst h1
        rw [if_pos rfl] at hd
        obtain ⟨v, rfl⟩ := hd
        exact (congrArg (· ∈ _) (show twoStep.j.hom (LinearMap.inr ℤ ℤ ℤ v) = 0 from rfl)).mpr
          (zero_mem _)
      · rw [if_neg h1] at hd
        rw [(Submodule.mem_bot ℤ).1 (SetLike.mem_coe.1 hd), map_zero]
        exact zero_mem _
  map_k x := by
    rintro _ ⟨e, he, rfl⟩
    by_cases h0 : x = (0, 0)
    · subst h0
      rw [if_pos rfl] at he
      obtain ⟨u, rfl⟩ := he
      exact (congrArg (· ∈ _) (show twoStep.k.hom (LinearMap.inl ℤ ℤ ℤ u) = 0 from rfl)).mpr
        (zero_mem _)
    · rw [if_neg h0] at he
      by_cases h1 : x = (2, -1)
      · subst h1
        rw [if_neg (by decide), if_pos (by decide)]
        exact ⟨e.2, rfl⟩
      · rw [if_neg h1] at he
        rw [(Submodule.mem_bot ℤ).1 (SetLike.mem_coe.1 he), map_zero]
        exact zero_mem _

/-- The two-step couple has a standard bigrading. -/
theorem nonempty_standardBigrading_twoStep : Nonempty twoStep.StandardBigrading :=
  ⟨twoStepBigrading⟩

/-- The summands of the standard bigrading of the two-step couple: `D_{1,-1} = 0 × ℤ` and
`E_{2,-1} = 0 × ℤ`, while `D_{2,-1} = 0`. -/
theorem twoStepBigrading_grade :
    twoStepBigrading.gradeD (1, -1) = LinearMap.range (LinearMap.inr ℤ ℤ ℤ) ∧
      twoStepBigrading.gradeE (2, -1) = LinearMap.range (LinearMap.inr ℤ ℤ ℤ) ∧
      twoStepBigrading.gradeD (2, -1) = ⊥ :=
  ⟨rfl, rfl, rfl⟩

/-- The source's non-example: the Bockstein couple `D = ℤ`, `E = ℤ/2` is not bigraded in the
standard way. A summand `D_x ≠ 0` would contain some `m ≠ 0`, and then `i m = 2m` would lie both in
`D_x` and in `D_{x + (1,-1)}`. -/
theorem isEmpty_standardBigrading_bockstein : IsEmpty bockstein.StandardBigrading := by
  refine ⟨fun B => ?_⟩
  have hne : ∃ x, B.gradeD x ≠ ⊥ := by
    by_contra h
    have h' : ∀ x, B.gradeD x = ⊥ := fun x => by_contra fun hx => h ⟨x, hx⟩
    have htop := B.isInternal_D.submodule_iSup_eq_top
    rw [iSup_eq_bot.2 h'] at htop
    have h1 : (show bockstein.D from (1 : ℤ)) ∈ (⊥ : Submodule ℤ bockstein.D) :=
      htop ▸ Submodule.mem_top
    have h2 : (1 : ℤ) = 0 := (Submodule.mem_bot ℤ).1 h1
    omega
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hx
  have h1 : bockstein.i.hom m ∈ B.gradeD (x + (1, -1)) := B.map_i x (Submodule.mem_map_of_mem hm)
  have h2 : bockstein.i.hom m ∈ B.gradeD x := by
    have : bockstein.i.hom m = m + m := by
      show (2 : ℤ) * (show ℤ from m) = _
      exact two_mul _
    rw [this]
    exact add_mem hm hm
  have hdis : Disjoint (B.gradeD x) (B.gradeD (x + (1, -1))) :=
    B.isInternal_D.submodule_iSupIndep.pairwiseDisjoint (by
      intro h
      have := congrArg Prod.fst h
      simp at this)
  have h0 : bockstein.i.hom m = 0 := Submodule.disjoint_def.1 hdis _ h2 h1
  have h0' : (2 : ℤ) * (show ℤ from m) = 0 := h0
  exact hm0 (by
    have : (show ℤ from m) = 0 := by omega
    exact this)

/-! ### The summands determine the bidegrees -/

section Degrees

variable {R : Type u} [Ring R] {C : ExactCouple.{u, v} R}

/-- The summands determine the bidegrees. If a couple with `E ≠ 0` is bigraded with bidegrees
`a`, `b`, `c` and, by the same summands of `D` and of `E`, with bidegrees `a'`, `b'`, `c'`, then
`a' = a` or `c' = c`: otherwise `i` and `k` would send every summand into two different summands
of `D`, so both would vanish, and exactness would give `D = 0` and then `E = 0`. -/
theorem deg_i_eq_or_deg_k_eq [Nontrivial C.E] {a b c a' b' c' : ℤ × ℤ} (B : C.Bigrading a b c)
    (B' : C.Bigrading a' b' c') (hD : B'.gradeD = B.gradeD) (hE : B'.gradeE = B.gradeE) :
    a' = a ∨ c' = c := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨ha, hc⟩ := hne
  have hdis : ∀ {x y : ℤ × ℤ}, x ≠ y → ∀ d ∈ B.gradeD x, d ∈ B.gradeD y → d = 0 :=
    fun hxy d h1 h2 => Submodule.disjoint_def.1
      (B.isInternal_D.submodule_iSupIndep.pairwiseDisjoint hxy) d h1 h2
  have hi : ∀ d, C.i.hom d = 0 := by
    intro d
    have hd : d ∈ ⨆ x, B.gradeD x := by
      rw [B.isInternal_D.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun d => C.i.hom d = 0) hd (fun x d hd => ?_)
      (map_zero _) fun d d' h1 h2 => by rw [map_add, h1, h2, add_zero]
    have h1 := B.map_i x (Submodule.mem_map_of_mem hd)
    have h2 := B'.map_i x (Submodule.mem_map_of_mem (hD ▸ hd))
    rw [hD] at h2
    exact hdis (fun e => ha (add_left_cancel e).symm) _ h1 h2
  have hk : ∀ e, C.k.hom e = 0 := by
    intro e
    have he : e ∈ ⨆ x, B.gradeE x := by
      rw [B.isInternal_E.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun e => C.k.hom e = 0) he (fun x e he => ?_)
      (map_zero _) fun e e' h1 h2 => by rw [map_add, h1, h2, add_zero]
    have h1 := B.map_k x (Submodule.mem_map_of_mem he)
    have h2 := B'.map_k x (Submodule.mem_map_of_mem (hE ▸ he))
    rw [hD] at h2
    exact hdis (fun e => hc (add_left_cancel e).symm) _ h1 h2
  obtain ⟨e, he⟩ := exists_ne (0 : C.E)
  obtain ⟨d, rfl⟩ := (C.exact_jk e).1 (hk e)
  obtain ⟨e', rfl⟩ := (C.exact_ki d).1 (hi d)
  exact he (by rw [hk e', map_zero])

/-- The standard triple is not interchangeable with its negative: a standardly bigraded couple
with `E ≠ 0` is not bigraded, by the same summands, with `i`, `j`, `k` of bidegrees `(-1, 1)`,
`(0, 0)`, `(1, 0)`. -/
theorem not_exists_bigrading_neg_of_standardBigrading [Nontrivial C.E] (B : C.StandardBigrading) :
    ¬ ∃ B' : C.Bigrading (-1, 1) (0, 0) (1, 0), B'.gradeD = B.gradeD ∧ B'.gradeE = B.gradeE := by
  rintro ⟨B', hD, hE⟩
  rcases deg_i_eq_or_deg_k_eq B B' hD hE with h | h
  · exact absurd (congrArg Prod.fst h) (by decide)
  · exact absurd (congrArg Prod.fst h) (by decide)

end Degrees

/-! ### The bidegree of the second differential of the two-step couple -/

/-- The second differential of the two-step couple has bidegree `(-2, 1)` for every standard
bigrading: `(0, 1) ∈ E` survives to `E²`, where the differential sends its class to the class of
`(1, 0) = j (1, 0)`, because `k (0, 1) = (0, 1) = i (1, 0)`. So if `(1, 0)` lies in `D_x` and
`(0, 1)` in `E_y`, then `y = x + (2, -1)`. -/
theorem twoStep_bidegree_second_differential (B : twoStep.StandardBigrading) (x y : ℤ × ℤ)
    (hx : (show twoStep.D from ((1, 0) : ℤ × ℤ)) ∈ B.gradeD x)
    (hy : (show twoStep.E from ((0, 1) : ℤ × ℤ)) ∈ B.gradeE y) : y = x + (2, -1) := by
  have h1 : (show twoStep.D from ((0, 1) : ℤ × ℤ)) ∈ B.gradeD (x + (1, -1)) :=
    B.map_i x ⟨_, hx, rfl⟩
  have h2 : (show twoStep.D from ((0, 1) : ℤ × ℤ)) ∈ B.gradeD (y + (-1, 0)) :=
    B.map_k y ⟨_, hy, rfl⟩
  by_contra hne
  have hdis : Disjoint (B.gradeD (x + (1, -1))) (B.gradeD (y + (-1, 0))) :=
    B.isInternal_D.submodule_iSupIndep.pairwiseDisjoint (fun h => hne (by
      have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      simp only [Prod.fst_add, Prod.snd_add] at e1 e2
      exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)))
  have h0 : ((0, 1) : ℤ × ℤ) = 0 := Submodule.disjoint_def.1 hdis _ h1 h2
  have h3 : (1 : ℤ) = 0 := congrArg Prod.snd h0
  omega

/-! ### Derived couples -/

section Derived

variable {R : Type u} [Ring R] {C : ExactCouple.{u, v} R}

/-- The derived couples of a standardly bigraded couple are bigraded with the bidegrees of the
source: in the `n`-fold derived couple, which gives the page `r = n + 1`, the maps `i`, `j`, `k`
have bidegrees `(1, -1)`, `(-(r - 1), r - 1)`, `(-1, 0)`. -/
theorem nonempty_bigrading_iterDerived (B : C.StandardBigrading) (n : ℕ) :
    Nonempty ((C.iterDerived n).Bigrading (1, -1) (-(n : ℤ), (n : ℤ)) (-1, 0)) :=
  ⟨B.iter n⟩

/-- In the derived couple of the two-step couple, bigraded by the summands inherited from
`twoStepBigrading`, the map `j²` has bidegree `(-1, 1)` and not `(0, 0)`: the element
`i (1, 0) = (0, 1)` of `D²_{1,-1}` is sent into `E²_{0,0}` and not into `E²_{1,-1}`; its image is
the class of `j (1, 0) = (1, 0)`, which is not zero. -/
theorem twoStep_derived_j :
    ∃ d ∈ twoStepBigrading.derived.gradeD (1, -1),
      twoStep.derived.j.hom d ∈ twoStepBigrading.derived.gradeE (0, 0) ∧
        twoStep.derived.j.hom d ∉ twoStepBigrading.derived.gradeE (1, -1) := by
  let x₀ : twoStep.D := ((1, 0) : ℤ × ℤ)
  have hd : (⟨twoStep.i.hom x₀, LinearMap.mem_range_self _ x₀⟩ : LinearMap.range twoStep.i.hom) ∈
      twoStepBigrading.derived.gradeD (1, -1) :=
    show twoStep.i.hom x₀ ∈ twoStepBigrading.gradeD (1, -1) from ⟨1, rfl⟩
  refine ⟨_, hd, ?_, ?_⟩
  · have h := twoStepBigrading.derived.map_j (1, -1) (Submodule.mem_map_of_mem hd)
    rwa [show ((1, -1) : ℤ × ℤ) + ((0, 0) - (1, -1)) = (0, 0) from rfl] at h
  · rintro ⟨z, hz, hzd⟩
    have hz0 : z = 0 := Subtype.ext ((Submodule.mem_bot ℤ).1 (show z.1 ∈
      (⊥ : Submodule ℤ twoStep.E) from hz))
    have hJ : twoStep.derived.j.hom ⟨twoStep.i.hom x₀, LinearMap.mem_range_self _ x₀⟩ =
        twoStep.cyclesJ x₀ := by
      show twoStep.derivedJ ⟨twoStep.i.hom x₀, _⟩ = _
      rw [ExactCouple.derivedJ, LinearMap.comp_apply]
      erw [LinearMap.quotKerEquivRange_symm_apply_image]
      rfl
    have h0 : twoStep.cyclesJ x₀ = 0 := by
      rw [← hJ, ← hzd, hz0]
      exact LinearMap.map_zero _
    obtain ⟨e, he⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
    have h1 : twoStep.j.hom (twoStep.k.hom e) = twoStep.j.hom x₀ := congrArg Subtype.val he
    have h2 : (0 : ℤ) = 1 := congrArg Prod.fst h1
    omega

end Derived

/-! ### The exact couple of a filtered chain complex -/

section Filtered

variable {R : Type u} [Ring R] {A : ChainComplex (ModuleCat.{u} R) ℤ} (F : A.Filtration)

/-- The source's example: the exact couple of a filtered chain complex `A`, in which
`D = ⨁ H_n(F_pA)` and `E = ⨁ H_n(F_pA/F_{p-1}A)`, is standardly bigraded by
`D_{p,q} = H_{p+q}(F_pA)` and `E_{p,q} = H_{p+q}(F_pA/F_{p-1}A)`. -/
theorem exists_standardBigrading_filtered :
    ∃ B : F.exactCouple.StandardBigrading, ∀ p q : ℤ,
      B.gradeD (p, q) = LinearMap.range (DirectSum.lof R (ℤ × ℤ)
        (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p, p + q)) ∧
      B.gradeE (p, q) = LinearMap.range (DirectSum.lof R (ℤ × ℤ)
        (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, p + q)) :=
  ⟨F.standardBigrading, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The example fixes the homological convention against its negative. When some
`H_n(F_pA/F_{p-1}A)` is not zero, the summands `D_{p,q} = H_{p+q}(F_pA)` and
`E_{p,q} = H_{p+q}(F_pA/F_{p-1}A)` do not bigrade the couple of the filtered complex with `i`,
`j`, `k` of bidegrees `(-1, 1)`, `(0, 0)`, `(1, 0)`: the inclusions `F_{p-1}A ⊆ F_pA` raise the
filtration degree and the connecting map lowers it. -/
theorem not_exists_bigrading_neg_filtered (p₀ n₀ : ℤ) [Nontrivial ((F.gr p₀).homology n₀)] :
    ¬ ∃ B : F.exactCouple.Bigrading (-1, 1) (0, 0) (1, 0), ∀ p q : ℤ,
      B.gradeD (p, q) = LinearMap.range (DirectSum.lof R (ℤ × ℤ)
        (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p, p + q)) ∧
      B.gradeE (p, q) = LinearMap.range (DirectSum.lof R (ℤ × ℤ)
        (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, p + q)) := by
  rintro ⟨B, hB⟩
  have : Nontrivial F.exactCouple.E := (DirectSum.of_injective
    (β := fun z : ℤ × ℤ => (((F.gr z.1).homology z.2 : ModuleCat.{u} R) : Type u))
    (p₀, n₀)).nontrivial
  exact not_exists_bigrading_neg_of_standardBigrading F.standardBigrading
    ⟨B, funext fun x => (hB x.1 x.2).1, funext fun x => (hB x.1 x.2).2⟩

end Filtered

end ExactCoupleBigradingSanity
