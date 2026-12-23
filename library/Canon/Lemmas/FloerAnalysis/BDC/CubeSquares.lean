/-
The squares of a cube of complexes over the states of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.ALG.SignedCount
import Canon.Lemmas.FloerAnalysis.BDC.Abstract
import Canon.Lemmas.FloerAnalysis.BDC.EdgeRank
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Axioms
import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# The squares of a cube

Let a differential on generators with positions at the states of a diagram not lower positions.
The maps between the homologies of adjacent states commute around the squares, and the complex of
a square is an iterated cone: that of a chain map between the cones of two opposite edges.  So
its homology and those of the states give the common kernel of two merges and the sum of the
images of two splits.  At a square of states with one, two, two and one circles a composite that
is not zero would identify the homologies of the first and last state, and then a signed count
that vanishes at the middle states could not vanish on the square.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Section 6.

## Main definitions

* `FloerAnalysis.CubeSquares.cubeMap`: the maps along the edges.

## Main results

* `FloerAnalysis.CubeSquares.cubeMap_comm`: the squares commute.
* `FloerAnalysis.CubeSquares.cubeMap_surjective`, `FloerAnalysis.CubeSquares.cubeMap_injective`:
  merges and splits, from the dimensions.
* `FloerAnalysis.CubeSquares.finrank_ker_inf_cubeMap`,
  `FloerAnalysis.CubeSquares.finrank_range_sup_cubeMap`: two merges and two splits.
* `FloerAnalysis.CubeSquares.cubeMap_comp_eq_zero`: interlacing splits of one circle.
-/

namespace FloerAnalysis.CubeSquares

open HeegaardFloer Module

/-! ### The iterated cone -/

section Cone

variable {S A B T : Type*} [AddCommGroup S] [Module (ZMod 2) S] [AddCommGroup A]
  [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup T] [Module (ZMod 2) T]
  {δS : S →ₗ[ZMod 2] S} {δA : A →ₗ[ZMod 2] A} {δB : B →ₗ[ZMod 2] B} {δT : T →ₗ[ZMod 2] T}
  {fa : S →ₗ[ZMod 2] A} {fb : S →ₗ[ZMod 2] B} {ga : A →ₗ[ZMod 2] T} {gb : B →ₗ[ZMod 2] T}
  {h : S →ₗ[ZMod 2] T}

/-- The map from the cone of one edge of a square to that of the opposite one. -/
def squareMap (fb : S →ₗ[ZMod 2] B) (ga : A →ₗ[ZMod 2] T) (h : S →ₗ[ZMod 2] T) :
    A × S →ₗ[ZMod 2] T × B :=
  (ga.coprod h).prod (fb ∘ₗ LinearMap.snd (ZMod 2) A S)

/-- It is a chain map when the square commutes up to the homotopy `h`. -/
theorem squareMap_comm (hfb : fb ∘ₗ δS = δB ∘ₗ fb) (hga : ga ∘ₗ δA = δT ∘ₗ ga)
    (hh : δT ∘ₗ h + h ∘ₗ δS = ga ∘ₗ fa + gb ∘ₗ fb) :
    squareMap fb ga h ∘ₗ cone δA δS fa = cone δT δB gb ∘ₗ squareMap fb ga h := by
  refine LinearMap.ext fun p => Prod.ext ?_ (LinearMap.congr_fun hfb p.2)
  have h1 := LinearMap.congr_fun hga p.1
  have h2 := LinearMap.congr_fun hh p.2
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at h1 h2
  change ga (δA p.1 + fa p.2) + h (δS p.2) = δT (ga p.1 + h p.2) + gb (fb p.2)
  rw [map_add, map_add, h1, add_assoc, add_assoc]
  refine congrArg _ (sub_eq_zero.1 ?_)
  rw [ZModModule.sub_eq_add,
    show ∀ x y z w : T, x + y + (z + w) = z + y + (x + w) from fun x y z w => by abel, h2,
    ZModModule.add_self]

/-- A map of a subspace: what it keeps and what it kills. -/
theorem finrank_map_add_finrank_inf_ker {U W : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) U] (f : U →ₗ[ZMod 2] W)
    (P : Submodule (ZMod 2) U) :
    finrank (ZMod 2) (P.map f) + finrank (ZMod 2) ↥(P ⊓ LinearMap.ker f) =
      finrank (ZMod 2) P := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ P.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq P, Submodule.map_comap_subtype] at h1
  exact h1

variable [Module.Finite (ZMod 2) S] [Module.Finite (ZMod 2) A] [Module.Finite (ZMod 2) B]
  [Module.Finite (ZMod 2) T]

/-- **Two merges**: the homology of the iterated cone and twice the common kernel are found from
the dimensions of the four corners. -/
theorem finrank_square_of_surjective (hfa : fa ∘ₗ δS = δA ∘ₗ fa) (hfb : fb ∘ₗ δS = δB ∘ₗ fb)
    (hga : ga ∘ₗ δA = δT ∘ₗ ga) (hgb : gb ∘ₗ δB = δT ∘ₗ gb)
    (hh : δT ∘ₗ h + h ∘ₗ δS = ga ∘ₗ fa + gb ∘ₗ fb)
    (sa : Function.Surjective (homologyMap fa hfa))
    (sb : Function.Surjective (homologyMap gb hgb)) :
    finrank (ZMod 2) (differentialHomology
        (cone (cone δT δB gb) (cone δA δS fa) (squareMap fb ga h))) +
      finrank (ZMod 2) (differentialHomology δS) + finrank (ZMod 2) (differentialHomology δT) =
    finrank (ZMod 2) (differentialHomology δA) + finrank (ZMod 2) (differentialHomology δB) +
      2 * finrank (ZMod 2)
        ↥(LinearMap.ker (homologyMap fa hfa) ⊓ LinearMap.ker (homologyMap fb hfb)) := by
  have := finite_differentialHomology δS
  have := finite_differentialHomology δA
  have := finite_differentialHomology δB
  have := finite_differentialHomology δT
  have := finite_differentialHomology (cone δA δS fa)
  have := finite_differentialHomology (cone δT δB gb)
  have key := finrank_homology_cone_add (squareMap fb ga h) (squareMap_comm hfb hga hh)
  have ea := finrank_homology_cone_add fa hfa
  have eb := finrank_homology_cone_add gb hgb
  rw [LinearMap.range_eq_top.2 sa, finrank_top] at ea
  rw [LinearMap.range_eq_top.2 sb, finrank_top] at eb
  -- a cone of a map onto has the homology of the kernel
  have inj : Function.Injective (homologyMap (δU := cone δT δB gb) (δV := δB)
      (LinearMap.snd (ZMod 2) T B) (snd_comp_comm gb)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.exact_iff.1 (exact_inl_snd gb hgb),
      LinearMap.range_eq_bot, ← LinearMap.ker_eq_top,
      LinearMap.exact_iff.1 (exact_map_inl gb hgb), LinearMap.range_eq_top]
    exact sb
  have comm : homologyMap (LinearMap.snd (ZMod 2) T B) (snd_comp_comm gb) ∘ₗ
        homologyMap (squareMap fb ga h) (squareMap_comm hfb hga hh) =
      homologyMap fb hfb ∘ₗ homologyMap (LinearMap.snd (ZMod 2) A S) (snd_comp_comm fa) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨c, rfl⟩ := homologyMk_surjective _ x
    rfl
  have hr : finrank (ZMod 2)
        (LinearMap.range (homologyMap (squareMap fb ga h) (squareMap_comm hfb hga hh))) =
      finrank (ZMod 2) ((LinearMap.ker (homologyMap fa hfa)).map (homologyMap fb hfb)) := by
    rw [(Submodule.equivMapOfInjective _ inj _).finrank_eq, ← LinearMap.range_comp, comm,
      LinearMap.range_comp, ← LinearMap.exact_iff.1 (exact_snd_map fa hfa)]
  have e1 := finrank_map_add_finrank_inf_ker (homologyMap fb hfb)
    (LinearMap.ker (homologyMap fa hfa))
  have e2 := (homologyMap fa hfa).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 sa, finrank_top] at e2
  omega

/-- **Two splits**: the homology of the iterated cone and the sum of the images are found from
the dimensions of the four corners. -/
theorem finrank_square_of_injective (hfa : fa ∘ₗ δS = δA ∘ₗ fa) (hfb : fb ∘ₗ δS = δB ∘ₗ fb)
    (hga : ga ∘ₗ δA = δT ∘ₗ ga) (hgb : gb ∘ₗ δB = δT ∘ₗ gb)
    (hh : δT ∘ₗ h + h ∘ₗ δS = ga ∘ₗ fa + gb ∘ₗ fb)
    (ia : Function.Injective (homologyMap fa hfa))
    (ib : Function.Injective (homologyMap gb hgb)) :
    finrank (ZMod 2) (differentialHomology
        (cone (cone δT δB gb) (cone δA δS fa) (squareMap fb ga h))) +
      2 * finrank (ZMod 2)
        ↥(LinearMap.range (homologyMap ga hga) ⊔ LinearMap.range (homologyMap gb hgb)) +
      finrank (ZMod 2) (differentialHomology δS) =
    finrank (ZMod 2) (differentialHomology δA) + finrank (ZMod 2) (differentialHomology δB) +
      finrank (ZMod 2) (differentialHomology δT) := by
  have := finite_differentialHomology δS
  have := finite_differentialHomology δA
  have := finite_differentialHomology δB
  have := finite_differentialHomology δT
  have := finite_differentialHomology (cone δA δS fa)
  have := finite_differentialHomology (cone δT δB gb)
  have key := finrank_homology_cone_add (squareMap fb ga h) (squareMap_comm hfb hga hh)
  have ea := finrank_homology_cone_add fa hfa
  have eb := finrank_homology_cone_add gb hgb
  rw [LinearMap.finrank_range_of_inj ia] at ea
  rw [LinearMap.finrank_range_of_inj ib] at eb
  -- a cone of a map one to one has the homology of the cokernel
  have onto : Function.Surjective (homologyMap (δU := δA) (δV := cone δA δS fa)
      (LinearMap.inl (ZMod 2) A S) (inl_comp_comm fa)) := by
    rw [← LinearMap.range_eq_top, ← LinearMap.exact_iff.1 (exact_inl_snd fa hfa),
      LinearMap.ker_eq_top, ← LinearMap.range_eq_bot,
      ← LinearMap.exact_iff.1 (exact_snd_map fa hfa), LinearMap.ker_eq_bot]
    exact ia
  have comm : homologyMap (squareMap fb ga h) (squareMap_comm hfb hga hh) ∘ₗ
        homologyMap (LinearMap.inl (ZMod 2) A S) (inl_comp_comm fa) =
      homologyMap (LinearMap.inl (ZMod 2) T B) (inl_comp_comm gb) ∘ₗ homologyMap ga hga := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨c, rfl⟩ := homologyMk_surjective _ x
    refine congrArg (homologyMk _) (Subtype.ext (Prod.ext ?_ (map_zero fb)))
    change ga c + h 0 = ga c
    rw [map_zero, add_zero]
  have hker := LinearMap.exact_iff.1 (exact_map_inl gb hgb)
  have hr : finrank (ZMod 2)
        (LinearMap.range (homologyMap (squareMap fb ga h) (squareMap_comm hfb hga hh))) =
      finrank (ZMod 2) ((LinearMap.range (homologyMap ga hga) ⊔
        LinearMap.range (homologyMap gb hgb)).map
          (homologyMap (δV := cone δT δB gb) (LinearMap.inl (ZMod 2) T B) (inl_comp_comm gb))) := by
    rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 onto), comm,
      LinearMap.range_comp, Submodule.map_sup,
      LinearMap.le_ker_iff_map.1 hker.ge, sup_bot_eq]
  have e1 := finrank_map_add_finrank_inf_ker
    (homologyMap (δV := cone δT δB gb) (LinearMap.inl (ZMod 2) T B) (inl_comp_comm gb))
    (LinearMap.range (homologyMap ga hga) ⊔ LinearMap.range (homologyMap gb hgb))
  rw [hker, inf_eq_right.2 le_sup_right, LinearMap.finrank_range_of_inj ib] at e1
  omega

end Cone

/-! ### Signed counts -/

/-- A complex with homology of one dimension has an odd signed count. -/
theorem sum_sign_ne_zero {X : Type*} [Fintype X] {δ : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
    {ε : X → ℤˣ} (hd : δ ∘ₗ δ = 0) (hε : ∀ x y, δ (Finsupp.single x 1) y ≠ 0 → ε y ≠ ε x)
    (h1 : finrank (ZMod 2) (differentialHomology δ) = 1) : ∑ x, (ε x : ℤ) ≠ 0 := by
  obtain ⟨a, b, hab, hsum⟩ := exists_rank_split hd hε
  omega

/-- A chain map that keeps signs and is one to one and onto on homology keeps the signed count. -/
theorem sum_sign_eq_of_bijective {Y Z : Type*} [Fintype Y] [Fintype Z]
    {δY : (Y →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)} {δZ : (Z →₀ ZMod 2) →ₗ[ZMod 2] (Z →₀ ZMod 2)}
    {εY : Y → ℤˣ} {εZ : Z → ℤˣ} (hY : δY ∘ₗ δY = 0) (hZ : δZ ∘ₗ δZ = 0)
    (sY : ∀ x y, δY (Finsupp.single x 1) y ≠ 0 → εY y ≠ εY x)
    (sZ : ∀ x y, δZ (Finsupp.single x 1) y ≠ 0 → εZ y ≠ εZ x)
    {f : (Z →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)} (hf : f ∘ₗ δZ = δY ∘ₗ f)
    (sf : ∀ x y, f (Finsupp.single x 1) y ≠ 0 → εY y = εZ x)
    (hb : Function.Bijective (homologyMap f hf)) :
    ∑ y, (εY y : ℤ) = ∑ z, (εZ z : ℤ) := by
  classical
  let e : (Y ⊕ Z →₀ ZMod 2) ≃ₗ[ZMod 2] (Y →₀ ZMod 2) × (Z →₀ ZMod 2) :=
    Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)
  let δ : (Y ⊕ Z →₀ ZMod 2) →ₗ[ZMod 2] (Y ⊕ Z →₀ ZMod 2) :=
    e.symm.toLinearMap ∘ₗ cone δY δZ f ∘ₗ e.toLinearMap
  have hδ : δ ∘ₗ δ = 0 := LinearMap.ext fun v => by
    have := LinearMap.congr_fun (cone_comp_self hY hZ hf) (e v)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
    simp [δ, this]
  have hcomm : e.toLinearMap ∘ₗ δ = cone δY δZ f ∘ₗ e.toLinearMap :=
    LinearMap.ext fun v => by simp [δ]
  have key := finrank_homology_cone_add f hf
  have := finite_differentialHomology δY
  rw [LinearMap.range_eq_top.2 hb.2, finrank_top,
    (LinearEquiv.ofBijective _ hb).finrank_eq] at key
  have el : ∀ y : Y, e (Finsupp.single (Sum.inl y) 1) = (Finsupp.single y 1, 0) := fun y =>
    Prod.ext (Finsupp.ext fun w => by simp [e, Finsupp.single_apply])
      (Finsupp.ext fun w => by simp [e])
  have er : ∀ z : Z, e (Finsupp.single (Sum.inr z) 1) = (0, Finsupp.single z 1) := fun z =>
    Prod.ext (Finsupp.ext fun w => by simp [e])
      (Finsupp.ext fun w => by simp [e, Finsupp.single_apply])
  obtain ⟨a, b, hab, hsum⟩ := exists_rank_split
    (s := Sum.elim εY fun z => -εZ z) hδ fun p q hpq => by
      rcases p with x | x <;> rcases q with y | y <;>
        simp only [δ, LinearMap.comp_apply, LinearEquiv.coe_coe, el, er, cone_apply, map_zero,
          add_zero, zero_add] at hpq <;>
        simp [e] at hpq <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · exact sY x y hpq
      · rw [sf x y hpq]
        exact fun h => units_ne_neg_self (εZ x) h
      · exact fun h => sZ x y hpq (neg_inj.1 h)
  rw [(homologyEquivOfEquiv e hcomm).finrank_eq] at hab
  rw [Fintype.sum_sum_type] at hsum
  simp only [Sum.elim_inl, Sum.elim_inr, Units.val_neg, Finset.sum_neg_distrib] at hsum
  omega

/-! ### Four positions -/

open CubeComplex

section Positions

variable {X P : Type*} [PartialOrder P]

/-- Four positions that fill the interval between the lowest and the highest. -/
structure IsSquare (s a b t : P) : Prop where
  /-- The first edge. -/
  left₁ : s < a
  /-- The edge after it. -/
  right₁ : a < t
  /-- The second edge. -/
  left₂ : s < b
  /-- The edge after it. -/
  right₂ : b < t
  /-- The middle positions are not in order. -/
  not_le₁ : ¬ a ≤ b
  /-- The middle positions are not in order. -/
  not_le₂ : ¬ b ≤ a
  /-- Nothing else lies between. -/
  eq_of_mem : ∀ p, s ≤ p → p ≤ t → p = s ∨ p = a ∨ p = b ∨ p = t

variable {pos : X → P} {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)} {s a b t : P}
  (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y) (hd : d ∘ₗ d = 0)
  (hsq : IsSquare s a b t)
include hsq

/-- An element of the interval is the sum of its parts at the four positions. -/
theorem eq_sum_of_square {v : X →₀ ZMod 2} (hv : ∀ x, pos x ∉ Set.Icc s t → v x = 0) :
    v = extend pos {s} (restrict pos {s} v) + extend pos {a} (restrict pos {a} v) +
      extend pos {b} (restrict pos {b} v) + extend pos {t} (restrict pos {t} v) := by
  have hin : ∀ (p : P) x, pos x = p → extend pos {p} (restrict pos {p} v) x = v x :=
    fun p x hx => extend_apply_of_mem (C := {p}) (restrict pos {p} v) (x := x) hx
  have hout : ∀ (p : P) x, pos x ≠ p → extend pos {p} (restrict pos {p} v) x = 0 :=
    fun p x hx => extend_apply_of_notMem _ hx
  have n1 : s ≠ a := hsq.left₁.ne
  have n2 : s ≠ b := hsq.left₂.ne
  have n3 : s ≠ t := (hsq.left₁.trans hsq.right₁).ne
  have n4 : a ≠ b := fun e => hsq.not_le₁ e.le
  have n5 : a ≠ t := hsq.right₁.ne
  have n6 : b ≠ t := hsq.right₂.ne
  refine Finsupp.ext fun x => ?_
  simp only [Finsupp.add_apply]
  by_cases hx : pos x ∈ Set.Icc s t
  · rcases hsq.eq_of_mem _ hx.1 hx.2 with e | e | e | e
    · simp [hin _ x e, hout a x (by rw [e]; exact n1), hout b x (by rw [e]; exact n2),
        hout t x (by rw [e]; exact n3)]
    · simp [hin _ x e, hout s x (by rw [e]; exact n1.symm), hout b x (by rw [e]; exact n4),
        hout t x (by rw [e]; exact n5)]
    · simp [hin _ x e, hout s x (by rw [e]; exact n2.symm), hout a x (by rw [e]; exact n4.symm),
        hout t x (by rw [e]; exact n6)]
    · simp [hin _ x e, hout s x (by rw [e]; exact n3.symm), hout a x (by rw [e]; exact n5.symm),
        hout b x (by rw [e]; exact n6.symm)]
  · rw [hv x hx, hout s x fun e => hx ⟨e.ge, e.le.trans (hsq.left₁.trans hsq.right₁).le⟩,
      hout a x fun e => hx ⟨hsq.left₁.le.trans e.ge, e.le.trans hsq.right₁.le⟩,
      hout b x fun e => hx ⟨hsq.left₂.le.trans e.ge, e.le.trans hsq.right₂.le⟩,
      hout t x fun e => hx ⟨(hsq.left₁.trans hsq.right₁).le.trans e.ge, e.le⟩]
    simp

/-- A sum over the generators of a square splits at the four positions. -/
theorem finsum_preimage_square [Finite X] (f : X → ℤ) :
    ∑ᶠ x ∈ pos ⁻¹' Set.Icc s t, f x =
      ∑ᶠ x ∈ pos ⁻¹' {s}, f x + ∑ᶠ x ∈ pos ⁻¹' {t}, f x +
        (∑ᶠ x ∈ pos ⁻¹' {a}, f x + ∑ᶠ x ∈ pos ⁻¹' {b}, f x) := by
  have hset : pos ⁻¹' Set.Icc s t =
      (pos ⁻¹' {s} ∪ pos ⁻¹' {t}) ∪ (pos ⁻¹' {a} ∪ pos ⁻¹' {b}) := by
    have h1 := hsq.left₁.le
    have h2 := hsq.left₂.le
    have h3 := hsq.right₁.le
    have h4 := hsq.right₂.le
    have h5 := h1.trans h3
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc]
    refine ⟨fun h => ?_, ?_⟩
    · have := hsq.eq_of_mem _ h.1 h.2
      tauto
    · rintro ((e | e) | (e | e)) <;> rw [e] <;> constructor <;> first | exact le_rfl | assumption
  have hdis : ∀ {p q : P}, p ≠ q → Disjoint (pos ⁻¹' {p}) (pos ⁻¹' {q}) := fun h =>
    (Set.disjoint_singleton.2 h).preimage pos
  have hout : Disjoint (pos ⁻¹' {s} ∪ pos ⁻¹' {t}) (pos ⁻¹' {a} ∪ pos ⁻¹' {b}) :=
    Disjoint.union_left
      (Disjoint.union_right (hdis hsq.left₁.ne) (hdis hsq.left₂.ne))
      (Disjoint.union_right (hdis hsq.right₁.ne') (hdis hsq.right₂.ne'))
  rw [hset, finsum_mem_union hout (Set.toFinite _) (Set.toFinite _),
    finsum_mem_union (hdis (hsq.left₁.trans hsq.right₁).ne) (Set.toFinite _) (Set.toFinite _),
    finsum_mem_union (hdis fun e => hsq.not_le₁ e.le) (Set.toFinite _) (Set.toFinite _)]

include hmono

omit hsq in
/-- An element at a position that is not below the receiving one sends nothing there. -/
theorem apply_extend_eq_zero {p : P} {y : X} (hp : ¬ p ≤ pos y)
    (u : {x // pos x ∈ ({p} : Set P)} →₀ ZMod 2) : d (extend pos {p} u) y = 0 :=
  apply_eq_zero hmono fun x hx => extend_apply_of_notMem u fun e => hp <| by
    rwa [show pos x = p from e] at hx

include hd

/-- **The square commutes up to the component from the bottom to the top.** -/
theorem square_homotopy :
    part pos d {t} ∘ₗ component pos d {s} {t} + component pos d {s} {t} ∘ₗ part pos d {s} =
      component pos d {a} {t} ∘ₗ component pos d {s} {a} +
        component pos d {b} {t} ∘ₗ component pos d {s} {b} := by
  refine LinearMap.ext fun u => Finsupp.ext fun z => ?_
  set v := d (extend pos {s} u)
  have hz : pos z.1 = t := z.2
  have hv : ∀ x, pos x ≤ t → pos x ∉ Set.Icc s t → v x = 0 := fun x hx hxI =>
    apply_extend_eq_zero hmono (fun h => hxI ⟨h, hx⟩) u
  have h0 : d v z.1 = 0 := DFunLike.congr_fun (LinearMap.congr_fun hd (extend pos {s} u)) z.1
  rw [apply_congr hmono (v' := extend pos (Set.Icc s t) (restrict pos (Set.Icc s t) v))
      fun x hx => ?_,
    eq_sum_of_square hsq (v := extend pos (Set.Icc s t) (restrict pos (Set.Icc s t) v))
      fun x hx => extend_apply_of_notMem _ hx] at h0
  swap
  · by_cases hxI : pos x ∈ Set.Icc s t
    · exact (extend_apply_of_mem (C := Set.Icc s t) (restrict pos (Set.Icc s t) v) hxI).symm
    · rw [hv x (hz ▸ hx) hxI, extend_apply_of_notMem _ hxI]
  have hr : ∀ p ∈ Set.Icc s t,
      restrict pos {p} (extend pos (Set.Icc s t) (restrict pos (Set.Icc s t) v)) =
        restrict pos {p} v := fun p hp => Finsupp.ext fun x =>
      extend_apply_of_mem (C := Set.Icc s t) (restrict pos (Set.Icc s t) v)
        (show pos x.1 ∈ Set.Icc s t by rw [show pos x.1 = p from x.2]; exact hp)
  rw [hr s ⟨le_rfl, (hsq.left₁.trans hsq.right₁).le⟩, hr a ⟨hsq.left₁.le, hsq.right₁.le⟩,
    hr b ⟨hsq.left₂.le, hsq.right₂.le⟩, hr t ⟨(hsq.left₁.trans hsq.right₁).le, le_rfl⟩] at h0
  simp only [map_add, Finsupp.add_apply] at h0
  change d (extend pos {t} (restrict pos {t} v)) z.1 +
      d (extend pos {s} (restrict pos {s} v)) z.1 =
    d (extend pos {a} (restrict pos {a} v)) z.1 + d (extend pos {b} (restrict pos {b} v)) z.1
  rw [← sub_eq_zero, ZModModule.sub_eq_add]
  linear_combination h0

omit hd

/-- **The complex of a square is an iterated cone.** -/
theorem nonempty_homology_square_equiv_cone :
    Nonempty (differentialHomology (part pos d (Set.Icc s t)) ≃ₗ[ZMod 2]
      differentialHomology (cone (cone (part pos d {t}) (part pos d {b}) (component pos d {b} {t}))
        (cone (part pos d {a}) (part pos d {s}) (component pos d {s} {a}))
        (squareMap (component pos d {s} {b}) (component pos d {a} {t})
          (component pos d {s} {t})))) := by
  have hI : ∀ p ∈ ({s, a, b, t} : Set P), p ∈ Set.Icc s t := by
    rintro p (rfl | rfl | rfl | rfl)
    exacts [⟨le_rfl, (hsq.left₁.trans hsq.right₁).le⟩, ⟨hsq.left₁.le, hsq.right₁.le⟩,
      ⟨hsq.left₂.le, hsq.right₂.le⟩, ⟨(hsq.left₁.trans hsq.right₁).le, le_rfl⟩]
  let toC := extend pos (Set.Icc s t)
  let Φ : ({x // pos x ∈ Set.Icc s t} →₀ ZMod 2) →ₗ[ZMod 2]
      (({x // pos x ∈ ({t} : Set P)} →₀ ZMod 2) × ({x // pos x ∈ ({b} : Set P)} →₀ ZMod 2)) ×
      (({x // pos x ∈ ({a} : Set P)} →₀ ZMod 2) × ({x // pos x ∈ ({s} : Set P)} →₀ ZMod 2)) :=
    ((restrict pos {t}).prod (restrict pos {b})).prod ((restrict pos {a}).prod (restrict pos {s}))
      ∘ₗ toC
  have hin : ∀ (p : P) (hp : p ∈ ({s, a, b, t} : Set P)) (u : {x // pos x ∈ Set.Icc s t} →₀ ZMod 2)
      (x : {x // pos x ∈ ({p} : Set P)}), restrict pos {p} (toC u) x =
        u ⟨x.1, (show pos x.1 = p from x.2).symm ▸ hI p hp⟩ :=
    fun p hp u x => extend_apply_of_mem u _
  have hinj : Function.Injective Φ := fun u u' e => by
    have e1 := congrArg (fun w => w.1.1) e
    have e2 := congrArg (fun w => w.1.2) e
    have e3 := congrArg (fun w => w.2.1) e
    have e4 := congrArg (fun w => w.2.2) e
    refine Finsupp.ext fun x => ?_
    rcases hsq.eq_of_mem _ x.2.1 x.2.2 with h | h | h | h
    · exact ((hin s (by simp) u ⟨x.1, h⟩).symm.trans
        (DFunLike.congr_fun e4 ⟨x.1, h⟩)).trans (hin s (by simp) u' ⟨x.1, h⟩)
    · exact ((hin a (by simp) u ⟨x.1, h⟩).symm.trans
        (DFunLike.congr_fun e3 ⟨x.1, h⟩)).trans (hin a (by simp) u' ⟨x.1, h⟩)
    · exact ((hin b (by simp) u ⟨x.1, h⟩).symm.trans
        (DFunLike.congr_fun e2 ⟨x.1, h⟩)).trans (hin b (by simp) u' ⟨x.1, h⟩)
    · exact ((hin t (by simp) u ⟨x.1, h⟩).symm.trans
        (DFunLike.congr_fun e1 ⟨x.1, h⟩)).trans (hin t (by simp) u' ⟨x.1, h⟩)
  have hsurj : Function.Surjective Φ := fun w => by
    refine ⟨restrict pos (Set.Icc s t) (extend pos {t} w.1.1 + extend pos {b} w.1.2 +
      extend pos {a} w.2.1 + extend pos {s} w.2.2), ?_⟩
    have he : toC (restrict pos (Set.Icc s t) (extend pos {t} w.1.1 + extend pos {b} w.1.2 +
        extend pos {a} w.2.1 + extend pos {s} w.2.2)) = extend pos {t} w.1.1 + extend pos {b} w.1.2
          + extend pos {a} w.2.1 + extend pos {s} w.2.2 := extend_restrict fun x hx => by
      have h0 : ∀ q ∈ ({s, a, b, t} : Set P), ∀ u, extend pos {q} u x = 0 := fun q hq u =>
        extend_apply_of_notMem u fun e => hx ((show pos x = q from e).symm ▸ hI q hq)
      simp only [Finsupp.add_apply]
      rw [h0 t (by simp), h0 b (by simp), h0 a (by simp), h0 s (by simp)]
      simp
    have hz : ∀ {p q : P}, p ≠ q → ∀ u, restrict pos {p} (extend pos {q} u) = 0 :=
      fun hpq u => Finsupp.ext fun x =>
        extend_apply_of_notMem u fun e => hpq (x.2.symm.trans e)
    have nab : a ≠ b := fun e => hsq.not_le₁ e.le
    have nst := (hsq.left₁.trans hsq.right₁).ne
    change ((restrict pos {t} (toC _), restrict pos {b} (toC _)),
      (restrict pos {a} (toC _), restrict pos {s} (toC _))) = w
    rw [he]
    simp only [map_add, restrict_extend, hz hsq.left₁.ne, hz hsq.left₁.ne', hz hsq.left₂.ne,
      hz hsq.left₂.ne', hz hsq.right₁.ne, hz hsq.right₁.ne', hz hsq.right₂.ne, hz hsq.right₂.ne',
      hz nab, hz nab.symm, hz nst, hz nst.symm, add_zero, zero_add]
  refine ⟨homologyEquivOfEquiv (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩)
    (LinearMap.ext fun u => ?_)⟩
  -- each receiving position sees the positions below it
  have row : ∀ p ∈ ({s, a, b, t} : Set P), ∀ z : {x // pos x ∈ ({p} : Set P)},
      restrict pos {p} (toC (part pos d (Set.Icc s t) u)) z =
        d (extend pos {s} (restrict pos {s} (toC u))) z.1 +
          d (extend pos {a} (restrict pos {a} (toC u))) z.1 +
          d (extend pos {b} (restrict pos {b} (toC u))) z.1 +
          d (extend pos {t} (restrict pos {t} (toC u))) z.1 := fun p hp z => by
    refine (hin p hp _ z).trans ?_
    change d (toC u) z.1 = _
    conv_lhs => rw [eq_sum_of_square hsq (v := toC u) fun x hx => extend_apply_of_notMem u hx]
    simp only [map_add, Finsupp.add_apply]
  have off : ∀ {p q : P} (z : {x // pos x ∈ ({p} : Set P)}), ¬ q ≤ p →
      ∀ w, d (extend pos {q} w) z.1 = 0 := fun z hqp w =>
    apply_extend_eq_zero hmono (fun h => hqp (le_of_le_of_eq h z.2)) w
  refine Prod.ext (Prod.ext (Finsupp.ext fun z => ?_) (Finsupp.ext fun z => ?_))
    (Prod.ext (Finsupp.ext fun z => ?_) (Finsupp.ext fun z => ?_))
  · refine (row t (by simp) z).trans ?_
    change _ = d (extend pos {t} (restrict pos {t} (toC u))) z.1 +
      d (extend pos {b} (restrict pos {b} (toC u))) z.1 +
      (d (extend pos {a} (restrict pos {a} (toC u))) z.1 +
        d (extend pos {s} (restrict pos {s} (toC u))) z.1)
    abel
  · refine (row b (by simp) z).trans ?_
    rw [off z hsq.not_le₁, off z hsq.right₂.not_ge]
    change _ = d (extend pos {b} (restrict pos {b} (toC u))) z.1 +
      d (extend pos {s} (restrict pos {s} (toC u))) z.1
    abel
  · refine (row a (by simp) z).trans ?_
    rw [off z hsq.not_le₂, off z hsq.right₁.not_ge]
    change _ = d (extend pos {a} (restrict pos {a} (toC u))) z.1 +
      d (extend pos {s} (restrict pos {s} (toC u))) z.1
    abel
  · refine (row s (by simp) z).trans ?_
    rw [off z hsq.left₁.not_ge, off z hsq.left₂.not_ge,
      off z (hsq.left₁.trans hsq.right₁).not_ge]
    change _ = d (extend pos {s} (restrict pos {s} (toC u))) z.1
    abel

end Positions

/-! ### The cube over the states -/

open Diagram Diagram.PD
open Rigidity (circles Interlace)

variable {E : PD} {X : Type} {pos : X → E.State} {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y) (hd : d ∘ₗ d = 0)

/-- The map between the homologies of two states: that of the component of the differential when
the height rises by one. -/
noncomputable def cubeMap (s t : E.State) :
    differentialHomology (part pos d {s}) →ₗ[ZMod 2] differentialHomology (part pos d {t}) :=
  if hst : KhovanovPage.height E t = KhovanovPage.height E s + 1 then
    CubePage.edgeMap hmono KhovanovPage.height_strictMono hst hd else 0

/-- The height along an edge. -/
theorem height_toggle {s : E.State} {c : E.Crossing} (hc : s c = false) :
    KhovanovPage.height E (toggle s c) = KhovanovPage.height E s + 1 := by
  rw [toggle_of_false hc]
  exact KhovanovPage.height_update hc

/-- On an edge it is the edge map. -/
theorem cubeMap_eq {s t : E.State} (hst : KhovanovPage.height E t = KhovanovPage.height E s + 1) :
    cubeMap hmono hd s t = CubePage.edgeMap hmono KhovanovPage.height_strictMono hst hd :=
  dif_pos hst

/-- An edge goes up. -/
theorem lt_toggle {s : E.State} {c : E.Crossing} (hc : s c = false) : s < toggle s c := by
  rw [toggle_of_false hc]
  refine lt_of_le_of_ne (fun k => ?_) fun e => ?_
  · rcases eq_or_ne k c with rfl | hk
    · rw [Function.update_self]
      exact Bool.le_true _
    · rw [Function.update_of_ne hk]
  · have := congrFun e c
    rw [Function.update_self, hc] at this
    exact Bool.false_ne_true this

/-- The states of a square. -/
theorem isSquare_toggle {s : E.State} {a b : E.Crossing} (ha : s a = false) (hb : s b = false)
    (hab : a ≠ b) :
    IsSquare s (toggle s a) (toggle s b) (toggle (toggle s a) b) := by
  have hab' : toggle s a b = false := (toggle_of_ne s hab.symm).trans hb
  have hba' : toggle s b a = false := (toggle_of_ne s hab).trans ha
  refine ⟨lt_toggle ha, lt_toggle hab', lt_toggle hb, ?_, fun h => ?_, fun h => ?_,
    fun p h1 h2 => ?_⟩
  · rw [toggle_comm]
    exact lt_toggle hba'
  · have := h a
    rw [toggle_self, ha, hba'] at this
    exact Bool.false_ne_true (le_antisymm (Bool.false_le _) this)
  · have := h b
    rw [toggle_self, hb, hab'] at this
    exact Bool.false_ne_true (le_antisymm (Bool.false_le _) this)
  · have hoff : ∀ k, k ≠ a → k ≠ b → p k = s k := fun k hka hkb => le_antisymm
      (by simpa [toggle_of_ne _ hkb, toggle_of_ne _ hka] using h2 k) (h1 k)
    rcases hpa : p a with _ | _ <;> rcases hpb : p b with _ | _
    on_goal 1 => refine Or.inl (funext fun k => ?_)
    on_goal 2 => refine Or.inr (Or.inr (Or.inl (funext fun k => ?_)))
    on_goal 3 => refine Or.inr (Or.inl (funext fun k => ?_))
    on_goal 4 => refine Or.inr (Or.inr (Or.inr (funext fun k => ?_)))
    all_goals
      rcases eq_or_ne k a with rfl | hka
      · simp [hpa, toggle_self, toggle_of_ne _ hab, ha]
      rcases eq_or_ne k b with rfl | hkb
      · simp [hpb, toggle_self, toggle_of_ne _ hab.symm, hb]
      simp [toggle_of_ne _ hka, toggle_of_ne _ hkb, hoff k hka hkb]

include hmono hd in
/-- A component between the ends of an edge is a chain map. -/
theorem component_toggle_comm {s t : E.State}
    (hst : KhovanovPage.height E t = KhovanovPage.height E s + 1) :
    component pos d {s} {t} ∘ₗ part pos d {s} = part pos d {t} ∘ₗ component pos d {s} {t} :=
  connecting_comm hmono hd (CubePage.disjoint_pair hst)
    (CubePage.ordConnected_pair KhovanovPage.height_strictMono hst)

/-- **The squares commute.** -/
theorem cubeMap_comm (s : E.State) (a b : E.Crossing) (ha : s a = false) (hb : s b = false)
    (hab : a ≠ b) :
    cubeMap hmono hd (toggle s a) (toggle (toggle s a) b) ∘ₗ cubeMap hmono hd s (toggle s a) =
      cubeMap hmono hd (toggle s b) (toggle (toggle s a) b) ∘ₗ
        cubeMap hmono hd s (toggle s b) := by
  have e1 := height_toggle (E := E) ha
  have e2 := height_toggle (E := E) hb
  have e3 := height_toggle (E := E) ((toggle_of_ne s hab.symm).trans hb : toggle s a b = false)
  have e4 : KhovanovPage.height E (toggle (toggle s a) b) =
      KhovanovPage.height E (toggle s b) + 1 := by omega
  rw [cubeMap_eq hmono hd e1, cubeMap_eq hmono hd e2, cubeMap_eq hmono hd e3,
    cubeMap_eq hmono hd e4]
  simp only [CubePage.edgeMap, ← homologyMap_comp]
  refine homologyMap_eq_of_homotopic _ _ (component pos d {s} {toggle (toggle s a) b}) ?_
  rw [square_homotopy hmono hd (isSquare_toggle ha hb hab)]
  exact LinearMap.ext fun v => by
    rw [LinearMap.add_apply, LinearMap.sub_apply, ZModModule.sub_eq_add]

variable [Finite X]

/-- A merge is onto, from the dimensions. -/
theorem cubeMap_surjective {s : E.State} {c : E.Crossing} (hc : s c = false)
    (hm : ¬ E.IsSelfMeet s c)
    (hv : ∀ u, finrank (ZMod 2) (differentialHomology (part pos d {u})) = 2 ^ (circles u - 1))
    (he : finrank (ZMod 2) (differentialHomology (part pos d ({s} ∪ {toggle s c}))) =
      2 ^ (min (circles s) (circles (toggle s c)) - 1)) :
    Function.Surjective (cubeMap hmono hd s (toggle s c)) := by
  rw [cubeMap_eq hmono hd (height_toggle hc)]
  refine CubePage.edgeMap_surjective_of_finrank hmono _ hd _ ?_
  have h1 : circles (toggle s c) + 1 = circles s := by
    rcases card_circle_toggle s c with h | h
    exacts [absurd h.1 hm, h.2]
  have h2 : 1 ≤ circles (toggle s c) := Fintype.card_pos_iff.2 ⟨E.dartCircle _ (c, 0)⟩
  rw [he, hv, hv, min_eq_right (by omega : circles (toggle s c) ≤ circles s),
    show circles s - 1 = circles (toggle s c) - 1 + 1 by omega, pow_succ]
  omega

/-- A split is one to one, from the dimensions. -/
theorem cubeMap_injective {s : E.State} {c : E.Crossing} (hc : s c = false)
    (hm : E.IsSelfMeet s c)
    (hv : ∀ u, finrank (ZMod 2) (differentialHomology (part pos d {u})) = 2 ^ (circles u - 1))
    (he : finrank (ZMod 2) (differentialHomology (part pos d ({s} ∪ {toggle s c}))) =
      2 ^ (min (circles s) (circles (toggle s c)) - 1)) :
    Function.Injective (cubeMap hmono hd s (toggle s c)) := by
  rw [cubeMap_eq hmono hd (height_toggle hc)]
  refine CubePage.edgeMap_injective_of_finrank hmono _ hd _ ?_
  have h1 : circles (toggle s c) = circles s + 1 := by
    rcases card_circle_toggle s c with h | h
    exacts [h.2, absurd hm h.1]
  have h2 : 1 ≤ circles s := Fintype.card_pos_iff.2 ⟨E.dartCircle _ (c, 0)⟩
  rw [he, hv, hv, min_eq_left (by omega : circles s ≤ circles (toggle s c)),
    show circles (toggle s c) - 1 = circles s - 1 + 1 by omega, pow_succ]
  omega

/-- **Two merges that stay merges**: their common kernel, from the homology of the square. -/
theorem finrank_ker_inf_cubeMap {s : E.State} {a b : E.Crossing} (ha : s a = false)
    (hb : s b = false) (hab : a ≠ b) (ma : ¬ E.IsSelfMeet s a) (mb : ¬ E.IsSelfMeet s b)
    (mab : ¬ E.IsSelfMeet (toggle s a) b)
    (hv : ∀ u, finrank (ZMod 2) (differentialHomology (part pos d {u})) = 2 ^ (circles u - 1))
    (he : ∀ u c, u c = false →
      finrank (ZMod 2) (differentialHomology (part pos d ({u} ∪ {toggle u c}))) =
        2 ^ (min (circles u) (circles (toggle u c)) - 1))
    (hsq : finrank (ZMod 2)
        (differentialHomology (part pos d (Set.Icc s (toggle (toggle s a) b)))) =
      2 ^ (circles s - 3)) :
    finrank (ZMod 2) ↥(LinearMap.ker (cubeMap hmono hd s (toggle s a)) ⊓
      LinearMap.ker (cubeMap hmono hd s (toggle s b))) = 2 ^ (circles s - 3) := by
  have hab' : toggle s a b = false := (toggle_of_ne s hab.symm).trans hb
  have hba' : toggle s b a = false := (toggle_of_ne s hab).trans ha
  have mba : ¬ E.IsSelfMeet (toggle s b) a := fun h => by
    have := (isSelfMeet_square s b a).1 (iff_of_false mab mb)
    exact ma (this.1 h)
  have sa := cubeMap_surjective hmono hd ha ma hv (he s a ha)
  have sb := cubeMap_surjective hmono hd hba' mba hv (he _ a hba')
  have e1 := height_toggle (E := E) ha
  have e2 := height_toggle (E := E) hb
  have e3 := height_toggle (E := E) hab'
  have e4 := height_toggle (E := E) hba'
  rw [toggle_comm s b a] at e4 sb
  rw [cubeMap_eq hmono hd e1] at sa
  rw [cubeMap_eq hmono hd e4] at sb
  obtain ⟨Φ⟩ := nonempty_homology_square_equiv_cone hmono (isSquare_toggle ha hb hab)
  have key := finrank_square_of_surjective
    (component_toggle_comm hmono hd e1) (component_toggle_comm hmono hd e2)
    (component_toggle_comm hmono hd e3) (component_toggle_comm hmono hd e4)
    (square_homotopy hmono hd (isSquare_toggle ha hb hab)) sa sb
  rw [← Φ.finrank_eq, hsq, hv, hv, hv, hv] at key
  rw [cubeMap_eq hmono hd e1, cubeMap_eq hmono hd e2]
  have c1 := card_circle_toggle s a
  have c2 := card_circle_toggle s b
  have c3 := card_circle_toggle (toggle s a) b
  obtain ⟨-, c1⟩ := c1.resolve_left fun h => ma h.1
  obtain ⟨-, c2⟩ := c2.resolve_left fun h => mb h.1
  obtain ⟨-, c3⟩ := c3.resolve_left fun h => mab h.1
  have h2 : 1 ≤ circles (toggle (toggle s a) b) :=
    Fintype.card_pos_iff.2 ⟨E.dartCircle _ (a, 0)⟩
  unfold circles at key h2 ⊢
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card (E.Circle (toggle (toggle s a) b)) = m + 1 :=
    ⟨_, (Nat.sub_add_cancel h2).symm⟩
  rw [show Fintype.card (E.Circle s) - 1 = m + 2 by omega,
    show Fintype.card (E.Circle (toggle s a)) - 1 = m + 1 by omega,
    show Fintype.card (E.Circle (toggle s b)) - 1 = m + 1 by omega,
    show Fintype.card (E.Circle (toggle (toggle s a) b)) - 1 = m by omega,
    show Fintype.card (E.Circle s) - 3 = m by omega, pow_succ, pow_succ] at key
  rw [show Fintype.card (E.Circle s) - 3 = m by omega]
  change finrank (ZMod 2) ↥(LinearMap.ker (homologyMap _ _) ⊓ LinearMap.ker (homologyMap _ _)) = _
  omega

/-- **Two splits that stay splits**: the sum of their images, from the homology of the square. -/
theorem finrank_range_sup_cubeMap {s : E.State} {a b : E.Crossing} (ha : s a = false)
    (hb : s b = false) (hab : a ≠ b) (ma : E.IsSelfMeet s a) (mb : E.IsSelfMeet s b)
    (mab : E.IsSelfMeet (toggle s a) b)
    (hv : ∀ u, finrank (ZMod 2) (differentialHomology (part pos d {u})) = 2 ^ (circles u - 1))
    (he : ∀ u c, u c = false →
      finrank (ZMod 2) (differentialHomology (part pos d ({u} ∪ {toggle u c}))) =
        2 ^ (min (circles u) (circles (toggle u c)) - 1))
    (hsq : finrank (ZMod 2)
        (differentialHomology (part pos d (Set.Icc s (toggle (toggle s a) b)))) =
      2 ^ (circles s - 1)) :
    finrank (ZMod 2)
      ↥(LinearMap.range (cubeMap hmono hd (toggle s a) (toggle (toggle s a) b)) ⊔
        LinearMap.range (cubeMap hmono hd (toggle s b) (toggle (toggle s a) b))) =
      3 * 2 ^ (circles s - 1) := by
  have hab' : toggle s a b = false := (toggle_of_ne s hab.symm).trans hb
  have hba' : toggle s b a = false := (toggle_of_ne s hab).trans ha
  have mba : E.IsSelfMeet (toggle s b) a :=
    ((isSelfMeet_square s b a).1 (iff_of_true mab mb)).2 ma
  have ia := cubeMap_injective hmono hd ha ma hv (he s a ha)
  have ib := cubeMap_injective hmono hd hba' mba hv (he _ a hba')
  have e1 := height_toggle (E := E) ha
  have e2 := height_toggle (E := E) hb
  have e3 := height_toggle (E := E) hab'
  have e4 := height_toggle (E := E) hba'
  rw [toggle_comm s b a] at e4 ib
  rw [cubeMap_eq hmono hd e1] at ia
  rw [cubeMap_eq hmono hd e4] at ib
  obtain ⟨Φ⟩ := nonempty_homology_square_equiv_cone hmono (isSquare_toggle ha hb hab)
  have key := finrank_square_of_injective
    (component_toggle_comm hmono hd e1) (component_toggle_comm hmono hd e2)
    (component_toggle_comm hmono hd e3) (component_toggle_comm hmono hd e4)
    (square_homotopy hmono hd (isSquare_toggle ha hb hab)) ia ib
  rw [← Φ.finrank_eq, hsq, hv, hv, hv, hv] at key
  rw [cubeMap_eq hmono hd e3, cubeMap_eq hmono hd e4]
  obtain ⟨-, c1⟩ := (card_circle_toggle s a).resolve_right fun h => h.1 ma
  obtain ⟨-, c2⟩ := (card_circle_toggle s b).resolve_right fun h => h.1 mb
  obtain ⟨-, c3⟩ := (card_circle_toggle (toggle s a) b).resolve_right fun h => h.1 mab
  have h2 : 1 ≤ circles s := Fintype.card_pos_iff.2 ⟨E.dartCircle _ (a, 0)⟩
  unfold circles at key h2 ⊢
  rw [show Fintype.card (E.Circle (toggle s a)) - 1 = Fintype.card (E.Circle s) - 1 + 1 by omega,
    show Fintype.card (E.Circle (toggle s b)) - 1 = Fintype.card (E.Circle s) - 1 + 1 by omega,
    show Fintype.card (E.Circle (toggle (toggle s a) b)) - 1 =
      Fintype.card (E.Circle s) - 1 + 1 + 1 by omega, pow_succ, pow_succ] at key
  change finrank (ZMod 2)
    ↥(LinearMap.range (homologyMap _ _) ⊔ LinearMap.range (homologyMap _ _)) = _
  omega

/-- **Interlacing splits of one circle compose to zero**, when a sign that the differential
changes counts zero on the two middle states and on the square. -/
theorem cubeMap_comp_eq_zero {s : E.State} {a b : E.Crossing} (ha : s a = false)
    (hb : s b = false) (hs : circles s = 1) (hab : Interlace s a b)
    (hv : ∀ u, finrank (ZMod 2) (differentialHomology (part pos d {u})) = 2 ^ (circles u - 1))
    (ε : X → ℤˣ)
    (hε : ∀ x y, pos x ∈ Set.Icc s (toggle (toggle s a) b) →
      pos y ∈ Set.Icc s (toggle (toggle s a) b) → d (Finsupp.single x 1) y ≠ 0 → ε y ≠ ε x)
    (hεa : ∑ᶠ x ∈ pos ⁻¹' {toggle s a}, (ε x : ℤ) = 0)
    (hεb : ∑ᶠ x ∈ pos ⁻¹' {toggle s b}, (ε x : ℤ) = 0)
    (hεsq : ∑ᶠ x ∈ pos ⁻¹' Set.Icc s (toggle (toggle s a) b), (ε x : ℤ) = 0) :
    cubeMap hmono hd (toggle s a) (toggle (toggle s a) b) ∘ₗ cubeMap hmono hd s (toggle s a) =
      0 := by
  classical
  have := Fintype.ofFinite X
  have hab' : toggle s a b = false := (toggle_of_ne s hab.1.symm).trans hb
  have hsa : E.IsSelfMeet s a := Fintype.card_le_one_iff.1 hs.le _ _
  obtain ⟨-, c1⟩ := (card_circle_toggle s a).resolve_right fun h => h.1 hsa
  obtain ⟨-, c3⟩ := (card_circle_toggle (toggle s a) b).resolve_left fun h => hab.2 h.1
  set t := toggle (toggle s a) b
  have sq : IsSquare s (toggle s a) (toggle s b) t := isSquare_toggle ha hb hab.1
  have hmem : ∀ p, p = s ∨ p = toggle s a ∨ p = toggle s b ∨ p = t → p ∈ Set.Icc s t := by
    rintro p (rfl | rfl | rfl | rfl)
    exacts [⟨le_rfl, (sq.left₁.trans sq.right₁).le⟩, ⟨sq.left₁.le, sq.right₁.le⟩,
      ⟨sq.left₂.le, sq.right₂.le⟩, ⟨(sq.left₁.trans sq.right₁).le, le_rfl⟩]
  have dd : ∀ u : E.State, part pos d {u} ∘ₗ part pos d {u} = 0 := fun u => by
    have : ({u} : Set E.State).OrdConnected := Set.ordConnected_singleton
    exact LinearMap.ext (part_part hmono hd)
  have e1 := height_toggle (E := E) ha
  have e3 := height_toggle (E := E) hab'
  by_contra hne
  rw [cubeMap_eq hmono hd e1, cubeMap_eq hmono hd e3, CubePage.edgeMap, CubePage.edgeMap,
    ← homologyMap_comp] at hne
  -- so the composite identifies the homologies of the two ends
  have d1 : ∀ u, u = s ∨ u = t → finrank (ZMod 2) (differentialHomology (part pos d {u})) = 1 := by
    have hs' : Fintype.card (E.Circle s) = 1 := hs
    have ht : circles t = 1 := (show Fintype.card (E.Circle t) = 1 by omega)
    rintro u (rfl | rfl) <;> rw [hv]
    · rw [hs]; rfl
    · rw [ht]; rfl
  have := finite_differentialHomology (part pos d {s})
  have := finite_differentialHomology (part pos d {t})
  obtain ⟨f, hf⟩ : ∃ f : differentialHomology (part pos d {s}) →ₗ[ZMod 2]
      differentialHomology (part pos d {t}), f = homologyMap
        (component pos d {toggle s a} {t} ∘ₗ component pos d {s} {toggle s a})
        (comp_comm (component_toggle_comm hmono hd e1) (component_toggle_comm hmono hd e3)) :=
    ⟨_, rfl⟩
  have hbij : Function.Bijective f := by
    have hr : 1 ≤ finrank (ZMod 2) (LinearMap.range f) :=
      Submodule.one_le_finrank_iff.2 fun e => hne (hf ▸ LinearMap.range_eq_bot.1 e)
    have r := f.finrank_range_add_finrank_ker
    rw [d1 s (Or.inl rfl)] at r
    refine ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega)),
      LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq ?_)⟩
    rw [d1 t (Or.inr rfl)]
    omega
  rw [hf] at hbij
  have hflip : ∀ {p q}, p ∈ Set.Icc s t → q ∈ Set.Icc s t →
      ∀ (x : {x // pos x ∈ ({p} : Set E.State)}) (y : {x // pos x ∈ ({q} : Set E.State)}),
      component pos d {p} {q} (Finsupp.single x 1) y ≠ 0 → ε y.1 ≠ ε x.1 := fun hp hq x y h =>
    hε _ _ (by rw [show pos x.1 = _ from x.2]; exact hp)
      (by rw [show pos y.1 = _ from y.2]; exact hq) (by rwa [BDC.component_single_apply] at h)
  have hA := hmem _ (Or.inr (Or.inl rfl))
  have hS := hmem _ (Or.inl rfl)
  have hT := hmem _ (Or.inr (Or.inr (Or.inr rfl)))
  have heq := sum_sign_eq_of_bijective (εY := fun y => ε y.1) (εZ := fun z => ε z.1)
    (dd t) (dd s) (hflip hT hT) (hflip hS hS) _ (fun x z h => by
      obtain ⟨y, h1, h2⟩ := Counts.exists_of_comp_entry_ne_zero h
      rcases Int.units_eq_one_or (ε x.1) with e | e <;>
        rcases Int.units_eq_one_or (ε y.1) with e' | e' <;>
        rcases Int.units_eq_one_or (ε z.1) with e'' | e'' <;>
        have := hflip hS hA x y h1 <;> have := hflip hA hT y z h2 <;> simp_all) hbij
  have hodd := sum_sign_ne_zero (ε := fun z => ε z.1) (dd s) (hflip hS hS) (d1 s (Or.inl rfl))
  have hsub : ∀ u : E.State, ∑ x : {x // pos x ∈ ({u} : Set E.State)}, (ε x.1 : ℤ) =
      ∑ᶠ x ∈ pos ⁻¹' {u}, (ε x : ℤ) := fun u => by
    refine (finsum_eq_sum_of_fintype _).symm.trans ?_
    exact finsum_set_coe_eq_finsum_mem (f := fun x => (ε x : ℤ)) (pos ⁻¹' {u})
  rw [hsub, hsub] at heq
  rw [hsub] at hodd
  rw [finsum_preimage_square sq fun x => (ε x : ℤ), hεa, hεb, heq] at hεsq
  omega

end FloerAnalysis.CubeSquares
