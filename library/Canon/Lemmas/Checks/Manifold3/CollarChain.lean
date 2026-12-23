/-
Chains in the collar of a surface, relative to the complement of the surface.
-/
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique

/-!
# Chains in a collar

Let the 2-cycles of a space `S` be homologous to the multiples of one cycle `g`.  Then the 3-chains
of `S × ℝ` with boundary off `S × {0}` are, up to boundaries and chains off `S × {0}`, the multiples
of the prism over `g`, and the cap product of this prism with the cocycle that counts the passages
through `S × {0}` is homologous to a parallel copy of `g`.

## Main results

* `Checks.SurfaceDuality.exists_homologousRel_prism`: the multiples of the prism.
* `Checks.SurfaceDuality.exists_boundary_eq_capChain_prism`: the cap product of the prism.
-/

open AlgebraicTopology Set Topology
open scoped unitInterval

noncomputable section

namespace Checks.SurfaceDuality

variable {S : Type} [TopologicalSpace S]

/-- The inclusion of the space in the product with the line at one height. -/
def level (S : Type) [TopologicalSpace S] (r : ℝ) : C(S, S × ℝ) := ⟨fun s => (s, r), by fun_prop⟩

/-- The cylinder between the heights `-1` and `1`. -/
def slab (S : Type) [TopologicalSpace S] : C(I × S, S × ℝ) :=
  ⟨fun p => (p.2, 2 * p.1 - 1), by fun_prop⟩

/-- The boundary of the prism over a cycle consists of its copies at the heights `1` and `-1`. -/
theorem boundary_prism {g : singularChain S 2} (hg : singularChainBoundary S 2 g = 0) :
    singularChainBoundary (S × ℝ) 3 (prismOperator (slab S) 2 g) =
      singularChainPush 2 (level S 1) g - singularChainPush 2 (level S (-1)) g := by
  have h := singularChainBoundary_prismOperator_succ (slab S) 1 g
  have h1 : homotopySlice (slab S) 1 = level S 1 := by
    ext s
    · rfl
    · show 2 * ((1 : I) : ℝ) - 1 = 1
      norm_num
  have h0 : homotopySlice (slab S) 0 = level S (-1) := by
    ext s
    · rfl
    · show 2 * ((0 : I) : ℝ) - 1 = -1
      norm_num
  rw [hg, map_zero, sub_zero, h1, h0] at h
  exact h

/-- Let every 2-cycle of `S` be homologous to a multiple of `g`.  A 3-chain of `S × ℝ` with boundary
off `S × {0}` is, up to a boundary and a chain off `S × {0}`, a multiple of the prism over `g`. -/
theorem exists_homologousRel_prism {g : singularChain S 2}
    (hg : singularChainBoundary S 2 g = 0)
    (hgen : ∀ z : singularChain S 2, singularChainBoundary S 2 z = 0 →
      ∃ (m : ℤ) (d : singularChain S 3), singularChainBoundary S 3 d = z - m • g)
    {b : singularChain (S × ℝ) 3}
    (hb : singularChainBoundary (S × ℝ) 3 b ∈ singularChainsIn (S × ℝ) (univ ×ˢ {0})ᶜ 2) :
    ∃ m : ℤ, HomologousRel (univ ×ˢ {0})ᶜ (m • prismOperator (slab S) 2 g) b := by
  set P : Set (S × ℝ) := {p | 0 < p.2} with hP
  set N : Set (S × ℝ) := {p | p.2 < 0} with hN
  have hPo : IsOpen P := isOpen_lt continuous_const continuous_snd
  have hNo : IsOpen N := isOpen_lt continuous_snd continuous_const
  have hPN : Disjoint P N := disjoint_left.2 fun p (h : 0 < p.2) (h' : p.2 < 0) => lt_asymm h h'
  have hPK : P ⊆ (univ ×ˢ {0})ᶜ := fun p (h : 0 < p.2) hp => h.ne' hp.2
  have hNK : N ⊆ (univ ×ˢ {0})ᶜ := fun p (h : p.2 < 0) hp => h.ne hp.2
  have hK : (univ ×ˢ {0})ᶜ ⊆ P ∪ N := fun p hp => by
    rcases lt_trichotomy p.2 0 with h | h | h
    exacts [Or.inr h, absurd ⟨mem_univ _, h⟩ hp, Or.inl h]
  obtain ⟨e, he, e', he', hee⟩ := exists_add_of_mem_singularChainsIn_union_of_disjoint hPo hNo hPN
    (singularChainsIn_mono hK 2 hb)
  -- the part of the boundary above is a cycle
  have he0 : singularChainBoundary (S × ℝ) 2 e = 0 := by
    have h := singularChainBoundary_singularChainBoundary 1 b
    change singularChainBoundary (S × ℝ) 2 (singularChainBoundary (S × ℝ) 3 b) = 0 at h
    rw [hee, map_add] at h
    refine eq_zero_of_mem_singularChainsIn_of_disjoint hPN
      (singularChainBoundary_mem_singularChainsIn he) ?_
    rw [eq_neg_of_add_eq_zero_left h]
    exact neg_mem (singularChainBoundary_mem_singularChainsIn he')
  let q : C(S × ℝ, S) := ContinuousMap.fst
  obtain ⟨m, d, hd⟩ := hgen (singularChainPush 2 q e) (by
    rw [singularChainBoundary_singularChainPush, he0, map_zero])
  -- it is pushed to the height one
  let H : C(I × (S × ℝ), S × ℝ) := ⟨fun p => (p.2.1, (1 - p.1) * p.2.2 + p.1), by fun_prop⟩
  have hH := singularChainBoundary_prismOperator_succ H 1 e
  rw [he0, map_zero, sub_zero,
    show homotopySlice H 1 = (level S 1).comp q by
      ext p
      · rfl
      · show (1 - ((1 : I) : ℝ)) * p.2 + ((1 : I) : ℝ) = 1
        simp,
    show homotopySlice H 0 = ContinuousMap.id _ by
      ext p
      · rfl
      · show (1 - ((0 : I) : ℝ)) * p.2 + ((0 : I) : ℝ) = p.2
        simp] at hH
  rw [singularChainPush_comp, show singularChainPush 2 (ContinuousMap.id (S × ℝ)) e = e from
    Finsupp.mapDomain_id] at hH
  let h : singularChain (S × ℝ) 3 := singularChainPush 3 (level S 1) d - prismOperator H 2 e
  have hhP : h ∈ singularChainsIn (S × ℝ) P 3 := by
    refine sub_mem (singularChainPush_mem_singularChainsIn_of_forall 3 _ (fun s => ?_) d)
      (prismOperator_mem_singularChainsIn H 2 (fun p hp t => ?_) he)
    · exact zero_lt_one (α := ℝ)
    · show 0 < (1 - (t : ℝ)) * p.2 + t
      have hp' : 0 < p.2 := hp
      nlinarith [t.2.1, t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) hp'.le]
  have hh : singularChainBoundary (S × ℝ) 3 h =
      e - m • singularChainPush 2 (level S 1) g := by
    have h1 := singularChainBoundary_singularChainPush 3 (level S 1) d
    rw [hd] at h1
    rw [map_sub, h1, hH]
    simp only [Nat.reduceSub, map_sub, map_zsmul]
    abel
  -- the rest has its boundary below and is pushed down
  let G : C(I × (S × ℝ), S × ℝ) :=
    ⟨fun p => (p.2.1, (1 - p.1) * p.2.2 - p.1 * (|p.2.2| + 1)), by fun_prop⟩
  let b' : singularChain (S × ℝ) 3 := b - m • prismOperator (slab S) 2 g - h
  have hb' : singularChainBoundary (S × ℝ) 3 b' ∈ singularChainsIn (S × ℝ) N 2 := by
    have h1 : singularChainBoundary (S × ℝ) 3 b' =
        e' + m • singularChainPush 2 (level S (-1)) g := by
      rw [map_sub, map_sub, map_zsmul, boundary_prism hg, hh, hee, smul_sub]
      abel
    rw [h1]
    refine add_mem he' (Submodule.smul_mem _ _
      (singularChainPush_mem_singularChainsIn_of_forall 2 _ (fun s => ?_) g))
    exact neg_one_lt_zero (R := ℝ)
  obtain ⟨r, hr, -, hrN⟩ := exists_singularChainBoundary_prismOperator G 3 b'
  have hrN' := hrN N N (fun p hp t => by
    show (1 - (t : ℝ)) * p.2 - t * (|p.2| + 1) < 0
    have hp' : p.2 < 0 := hp
    rw [abs_of_neg hp']
    nlinarith [t.2.1, t.2.2]) hb'
  have h3 : HomologousRel (univ ×ˢ {0})ᶜ b' 0 := by
    refine ⟨prismOperator G 3 b', r - singularChainPush 3 (homotopySlice G 1) b',
      singularChainsIn_mono hNK 3 (sub_mem hrN' ?_), ?_⟩
    · refine singularChainPush_mem_singularChainsIn_of_forall 3 _ (fun p => ?_) b'
      show (1 - ((1 : I) : ℝ)) * p.2 - ((1 : I) : ℝ) * (|p.2| + 1) < 0
      simp only [Icc.coe_one, sub_self, zero_mul, one_mul, zero_sub, neg_lt_zero]
      positivity
    · rw [hr, show homotopySlice G 0 = ContinuousMap.id _ by
        ext p
        · rfl
        · show (1 - ((0 : I) : ℝ)) * p.2 - ((0 : I) : ℝ) * (|p.2| + 1) = p.2
          simp, show singularChainPush 3 (ContinuousMap.id (S × ℝ)) b' = b' from
        Finsupp.mapDomain_id]
      abel
  refine ⟨m, .of_sub ?_⟩
  have h4 := h3.add (HomologousRel.of_mem (singularChainsIn_mono hPK 3 hhP))
  rwa [sub_add_cancel, add_zero] at h4

/-- The cochain that is `1` above the height zero and `0` elsewhere. -/
def side (S : Type) [TopologicalSpace S] : singularCochain (S × ℝ) ℤ 0 := fun v =>
  open Classical in if 0 < (SingularSimplex.toMap v (stdSimplex.vertex 0)).2 then 1 else 0

/-- The cap product of the prism over a cycle with the coboundary of the side above is homologous to
the copy of the cycle at the height one. -/
theorem exists_boundary_eq_capChain_prism {g : singularChain S 2}
    (hg : singularChainBoundary S 2 g = 0) :
    ∃ a : singularChain (S × ℝ) 3, singularChainBoundary (S × ℝ) 3 a =
      capChain 2 1 3 (singularCoboundary ℤ (S × ℝ) ℤ 0 (side S)) (prismOperator (slab S) 2 g) -
        singularChainPush 2 (level S 1) g := by
  have h := singularChainBoundary_capChain 2 0 3 rfl (side S) (prismOperator (slab S) 2 g)
  have h1 : capChain 2 0 2 (side S) (singularChainPush 2 (level S 1) g) =
      singularChainPush 2 (level S 1) g := by
    rw [capChain_singularChainPush]
    refine congrArg _ ((congrArg (fun φ => capChain 2 0 2 φ g) (funext fun v => ?_)).trans
      (capChain_const_one 2 g))
    exact if_pos (zero_lt_one (α := ℝ))
  have h0 : capChain 2 0 2 (side S) (singularChainPush 2 (level S (-1)) g) = 0 := by
    rw [capChain_singularChainPush]
    refine (congrArg _ ((congrArg (fun φ => capChain 2 0 2 φ g) (funext fun v => ?_)).trans
      (capChain_zero_left 2 0 2 g))).trans (map_zero _)
    exact if_neg (not_lt.2 (neg_one_lt_zero (R := ℝ)).le)
  rw [boundary_prism hg] at h
  refine ⟨-capChain 3 0 3 (side S) (prismOperator (slab S) 2 g), ?_⟩
  rw [map_neg]
  refine (congrArg Neg.neg h).trans ?_
  rw [map_sub]
  rw [show capChain 2 0 (3 - 1) (side S) (singularChainPush 2 (level S 1) g) = _ from h1,
    show capChain 2 0 (3 - 1) (side S) (singularChainPush 2 (level S (-1)) g) = _ from h0]
  norm_num
  abel

end Checks.SurfaceDuality
