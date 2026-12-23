import Canon.AlgebraicTopology.Operad.Basic
import Canon.Topology.ConfigurationSpace.Maps
import Canon.Topology.SequentialColimit.Lemmas
import Mathlib.Data.Finsupp.Defs

universe u v

open Function

namespace Operad

/-- A *little `n`-cube*: a linear embedding `f = f₁ × ⋯ × fₙ` of `Jⁿ` in `Jⁿ` with parallel axes,
where `Iⁿ = [0, 1]ⁿ` is the unit cube and `Jⁿ = (0, 1)ⁿ` its interior;
`fᵢ(t) = (yᵢ - xᵢ)t + xᵢ`, `0 ≤ xᵢ < yᵢ ≤ 1`,
recorded by `x = lo`, `y = hi`. The dictionary to May's maps is `toFun`: the cube `c` stands
for `toFun c`, `t ↦ (hi - lo) * t + lo`, restricted to `Jⁿ`. This restriction sends `Jⁿ` into
`Jⁿ` (`LittleCube.toFun_mapsTo_openCube`), `c ↦ toFun c` on `Jⁿ` is injective
(`LittleCube.injective_restrict_toFun`), and its range is exactly the parallel-axes linear
embeddings of `Jⁿ` in `Jⁿ` (`LittleCube.range_restrict_toFun`). The topology is a separate
instance, induced from the corners `(lo, hi)`; its agreement with the printed function-space
topology is not proved here.
See more: May, The Geometry of Iterated Loop Spaces, Definition 4.1, part 1.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
@[ext] structure LittleCube (n : ℕ) where
  /-- The corners `x = f(0)`, `y = f(1)`. -/
  (lo hi : Fin n → ℝ)
  /-- `0 ≤ xᵢ`. -/
  zero_le_lo : ∀ i, 0 ≤ lo i
  /-- `xᵢ < yᵢ`. -/
  lo_lt_hi : ∀ i, lo i < hi i
  /-- `yᵢ ≤ 1`. -/
  hi_le_one : ∀ i, hi i ≤ 1

/-- Little cubes topologised by their corners, as a subspace of `ℝⁿ × ℝⁿ`.
See more: May, The Geometry of Iterated Loop Spaces, Definition 4.1, part 1.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
instance (n : ℕ) : TopologicalSpace (LittleCube n) := .induced (fun c ↦ (c.lo, c.hi)) inferInstance

namespace LittleCube
variable {n : ℕ}

/-- The map of a little cube with corners `x = lo` and `y = hi`, `f(t)ᵢ = (yᵢ - xᵢ)tᵢ + xᵢ`.
On the open unit cube `J̇ⁿ` it is the linear embedding of `J̇ⁿ` in the closed cube `Jⁿ` with axes
parallel to the coordinate axes that the little cube stands for, and its image there is the open
box `∏ᵢ (xᵢ, yᵢ)`; the same formula is used at the other points.

See more: may-geometry-iterated-loop-spaces p.21
Convention: the map is defined on all of `ℝⁿ` by the same affine formula, a default outside the source's domain `J̇ⁿ`; the source's little cube is its restriction to `J̇ⁿ`, whose values lie in `Jⁿ` and fill the open box `∏ᵢ (xᵢ, yᵢ)`. -/
def toFun (c : LittleCube n) (t : Fin n → ℝ) : Fin n → ℝ := fun i ↦ (c.hi i - c.lo i) * t i + c.lo i

/-- The image `f(J̇ⁿ) = ∏ᵢ (xᵢ, yᵢ)` of the open unit cube.
See more: May, The Geometry of Iterated Loop Spaces, Definition 4.1, part 1.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
def openBox (c : LittleCube n) : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Set.Ioo (c.lo i) (c.hi i)

/-- The identity little cube `1ₙ`, with corners `0` and `1`: May's `1 ∈ 𝒞ₙ(1)`, the identity
embedding: `(unit : LittleCube n).toFun = id` (`LittleCube.toFun_unit`).
See more: May, The Geometry of Iterated Loop Spaces, Definition 4.1, part 1.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
def unit : LittleCube n := ⟨0, 1, fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, fun _ ↦ le_rfl⟩

/-- The composite little cube `c ∘ d`, `c` after `d`: its map is `c.toFun ∘ d.toFun`
(`LittleCube.toFun_comp`), the composite in May's `γ(c; d₁, …, dₖ) = c ∘ (d₁ + ⋯ + dₖ)`; it
renders clause (a) of the definition.
See more: May, The Geometry of Iterated Loop Spaces, Definition 4.1, part 1.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
def comp (c d : LittleCube n) : LittleCube n where
  lo i := (c.hi i - c.lo i) * d.lo i + c.lo i
  hi i := (c.hi i - c.lo i) * d.hi i + c.lo i
  zero_le_lo i := add_nonneg (mul_nonneg (sub_nonneg.2 (c.lo_lt_hi i).le) (d.zero_le_lo i))
    (c.zero_le_lo i)
  lo_lt_hi i := by nlinarith [mul_lt_mul_of_pos_left (d.lo_lt_hi i) (sub_pos.2 (c.lo_lt_hi i))]
  hi_le_one i := by
    nlinarith [c.hi_le_one i,
      mul_nonneg (sub_nonneg.2 (c.lo_lt_hi i).le) (sub_nonneg.2 (d.hi_le_one i))]

/-- May's `c × 1`: the little `(n + 1)`-cube with the identity interval as last factor.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
def stabilize (c : LittleCube n) : LittleCube (n + 1) where
  lo := Fin.snoc c.lo 0
  hi := Fin.snoc c.hi 1
  zero_le_lo i := by
    cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, le_refl,
      c.zero_le_lo]
  lo_lt_hi i := by
    cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, zero_lt_one,
      c.lo_lt_hi]
  hi_le_one i := by
    cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, le_refl,
      c.hi_le_one]

end LittleCube

/-- The *little `n`-cubes operad* `𝒞ₙ`: `𝒞ₙ(j)` is the `j`-tuples `⟨c₁, …, cⱼ⟩` of little `n`-cubes
with pairwise disjoint images of the open cube (a subspace of `(ℝ²ⁿ)ʲ`); `σ` permutes the cubes,
`γ(c; d₁, …, dₖ) = ⟨c₁ ∘ d₁₁, …, cₖ ∘ dₖⱼₖ⟩`, `1 = ⟨1ₙ⟩`. `𝒞₀(j)` is a point for `j ≤ 1`, empty
else.
Unlike Lurie's embeddings of `(−1, 1)ⁿ` in itself, the cube here is `(0, 1)ⁿ`; under the
renormalisation `t ↦ 2t − 1` a box `(lo, hi)` stands for Lurie's embedding `x ↦ a x + b` with
`aᵢ = hiᵢ − loᵢ`, `bᵢ = hiᵢ + loᵢ − 1`.
That this dictionary identifies the two operads is not proved here.
See more: Lurie, Higher Algebra, Definition 5.1.0.1.
See more: May, The Geometry of Iterated Loop Spaces, Definition 4.1.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §8, p. 26, prose.
Catalogue: ht-con-little-n-cubes-operad. -/
def littleCubes (n : ℕ) : Operad.{0} where
  ops j := {c : Fin j → LittleCube n // Pairwise fun r s ↦ Disjoint (c r).openBox (c s).openBox}
  uniqueZero := { default := ⟨Fin.elim0, fun r ↦ r.elim0⟩,
                  uniq := fun _ ↦ Subtype.ext (funext fun r ↦ r.elim0) }
  one := ⟨fun _ ↦ LittleCube.unit, fun r s h ↦ (h (Subsingleton.elim r s)).elim⟩
  relabel e c := ⟨c.1 ∘ e.symm, c.2.comp_of_injective e.symm.injective⟩
  comp js c d := ⟨fun m ↦ match finSigmaFinEquiv.symm m with
      | ⟨i, l⟩ => (c.1 i).comp ((d i).1 l), by
    have sub : ∀ a b : LittleCube n, (a.comp b).openBox ⊆ a.openBox := fun a b x hx ↦
      Set.mem_univ_pi.2 fun k ↦ by
        have := Set.mem_univ_pi.1 hx k; simp only [LittleCube.comp, Set.mem_Ioo] at this ⊢
        have hw := sub_pos.2 (a.lo_lt_hi k)
        constructor <;> nlinarith [mul_nonneg hw.le (b.zero_le_lo k),
          mul_le_mul_of_nonneg_left (b.hi_le_one k) hw.le]
    have back : ∀ a b : LittleCube n, (a.comp b).openBox ⊆
        (fun x k ↦ (x k - a.lo k) / (a.hi k - a.lo k)) ⁻¹' b.openBox := fun a b x hx ↦
      Set.mem_univ_pi.2 fun k ↦ by
        have := Set.mem_univ_pi.1 hx k; simp only [LittleCube.comp, Set.mem_Ioo] at this ⊢
        have hw := sub_pos.2 (a.lo_lt_hi k)
        rw [lt_div_iff₀ hw, div_lt_iff₀ hw]; constructor <;> linarith
    have key : Pairwise fun p q : (Σ i, Fin (js i)) ↦
        Disjoint ((c.1 p.1).comp ((d p.1).1 p.2)).openBox
          ((c.1 q.1).comp ((d q.1).1 q.2)).openBox := by
      rintro ⟨i, l⟩ ⟨i', l'⟩ h
      by_cases hi : i = i'
      · subst hi
        exact (((d i).2 fun e ↦ h (Sigma.ext rfl (heq_of_eq e))).preimage _).mono (back _ _)
          (back _ _)
      · exact (c.2 hi).mono (sub _ _) (sub _ _)
    exact key.comp_of_injective finSigmaFinEquiv.symm.injective⟩
  continuous_relabel e :=
    ((continuous_pi fun r ↦ continuous_apply (e.symm r)).comp continuous_subtype_val).subtype_mk _
  continuous_comp js := by
    have h0 : Continuous fun c : LittleCube n ↦ (c.lo, c.hi) := continuous_induced_dom
    have hlo : Continuous fun c : LittleCube n ↦ c.lo := continuous_fst.comp h0
    have hhi : Continuous fun c : LittleCube n ↦ c.hi := continuous_snd.comp h0
    have hcomp : Continuous fun p : LittleCube n × LittleCube n ↦ p.1.comp p.2 :=
      continuous_induced_rng.2 <|
        .prodMk (continuous_pi fun i ↦ by simp only [LittleCube.comp]; fun_prop)
        (continuous_pi fun i ↦ by simp only [LittleCube.comp]; fun_prop)
    refine (continuous_pi fun m ↦ hcomp.comp (.prodMk ?_ ?_)).subtype_mk _
    · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_apply _).comp (continuous_subtype_val.comp
        ((continuous_apply _).comp continuous_snd))
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp c := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext l
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.uniqueSigma_symm_apply,
      Equiv.symm_apply_apply]
    ext k <;> simp only [LittleCube.comp, LittleCube.unit, Pi.one_apply, Pi.zero_apply, sub_zero,
      one_mul, add_zero]
  comp_one c := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext i
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaUnique_symm_apply,
      Equiv.symm_apply_apply]
    ext k <;> simp only [LittleCube.comp, LittleCube.unit, Pi.zero_apply, mul_zero, zero_add,
      Pi.one_apply, mul_one, sub_add_cancel]
  comp_assoc js ls c d e := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, y⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain ⟨⟨l, r⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply, Equiv.sigmaAssoc, Equiv.coe_fn_symm_mk]
    repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrRight_apply] |
      rw [Equiv.sigmaCongrLeft_apply])
    ext k <;> simp only [LittleCube.comp] <;> ring
  comp_relabel_left e js c d := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrLeft_apply])
  comp_relabel_right js js' τ c d := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    have key : ∀ (Y : Σ i, Fin (js' i)) (X : Σ i, Fin (js i)) i' l', Y = ⟨i', τ i' l'⟩ →
        X = ⟨i', l'⟩ → (c.1 Y.1).comp ((d Y.1).1 ((τ Y.1).symm Y.2)) =
          (c.1 X.1).comp ((d X.1).1 X.2) := by
      rintro _ _ i' l' rfl rfl; simp only [Equiv.symm_apply_apply]
    simp only [Function.comp_apply, Equiv.trans_apply]
    exact key _ _ i l (by simp only [Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply])
      (by simp only [Equiv.symm_apply_apply])

/-- May's `uₙ : 𝒞ₙ → 𝒞ₙ₊₁`, `uₙ⟨c₁, …, cⱼ⟩ = ⟨c₁ × 1, …, cⱼ × 1⟩`, a morphism of operads.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
def littleCubesStabilize (n : ℕ) : (littleCubes n).Hom (littleCubes (n + 1)) where
  app j := ⟨fun c ↦ Subtype.mk (p := fun c : Fin j → LittleCube (n + 1) ↦
      Pairwise fun r s ↦ Disjoint (c r).openBox (c s).openBox) (fun r ↦ (c.1 r).stabilize) <| by
    intro r s h
    have sub : ∀ a : LittleCube n, a.stabilize.openBox ⊆ Fin.init ⁻¹' a.openBox := fun a x hx ↦
      Set.mem_univ_pi.2 fun k ↦ by
        simpa only [Fin.init, Set.mem_Ioo, LittleCube.stabilize, Fin.snoc_castSucc] using
          Set.mem_univ_pi.1 hx k.castSucc
    exact ((c.2 h).preimage Fin.init).mono (sub _) (sub _), by
    have hstab : Continuous (LittleCube.stabilize : LittleCube n → LittleCube (n + 1)) := by
      have h0 : Continuous fun c : LittleCube n ↦ (c.lo, c.hi) := continuous_induced_dom
      refine continuous_induced_rng.2
        (.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_))
      · cases i using Fin.lastCases
        · simp only [LittleCube.stabilize, Fin.snoc_last]; exact continuous_const
        · simp only [LittleCube.stabilize, Fin.snoc_castSucc]
          exact (continuous_apply _).comp (continuous_fst.comp h0)
      · cases i using Fin.lastCases
        · simp only [LittleCube.stabilize, Fin.snoc_last]; exact continuous_const
        · simp only [LittleCube.stabilize, Fin.snoc_castSucc]
          exact (continuous_apply _).comp (continuous_snd.comp h0)
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun r ↦ hstab.comp ((continuous_apply r).comp continuous_subtype_val)⟩
  map_one := by
    have hunit : (LittleCube.unit : LittleCube n).stabilize = LittleCube.unit := by
      ext i <;> cases i using Fin.lastCases <;>
        simp only [LittleCube.stabilize, LittleCube.unit, Fin.snoc_last, Fin.snoc_castSucc,
          Pi.zero_apply, Pi.one_apply]
    exact Subtype.ext (funext fun _ ↦ hunit)
  map_relabel _ _ := rfl
  map_comp js c d := by
    have hcomp : ∀ a b : LittleCube n, (a.comp b).stabilize = a.stabilize.comp b.stabilize := by
      intro a b
      ext i <;> cases i using Fin.lastCases <;>
        simp only [LittleCube.stabilize, LittleCube.comp, Fin.snoc_last, Fin.snoc_castSucc,
          sub_zero, mul_zero, mul_one, add_zero]
    exact Subtype.ext (funext fun _ ↦ hcomp _ _)

/-- A *little cube in `J^∞`*, `J^∞ = [0, 1]^ℕ`: corners `0 ≤ xᵢ < yᵢ ≤ 1` with `(xᵢ, yᵢ) = (0, 1)`
for almost all `i`, i.e. `c × 1 × 1 × ⋯` for a little `n`-cube `c`; the cubes of `𝒞_∞`.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
@[ext] structure LittleCubeInfty where
  /-- The corners `x`, `y`. -/
  (lo hi : ℕ → ℝ)
  /-- `0 ≤ xᵢ`. -/
  zero_le_lo : ∀ i, 0 ≤ lo i
  /-- `xᵢ < yᵢ`. -/
  lo_lt_hi : ∀ i, lo i < hi i
  /-- `yᵢ ≤ 1`. -/
  hi_le_one : ∀ i, hi i ≤ 1
  /-- `(xᵢ, yᵢ) = (0, 1)` for almost all `i`. -/
  exists_eq : ∃ N, ∀ i, N ≤ i → lo i = 0 ∧ hi i = 1

namespace LittleCubeInfty

/-- The open box `∏ᵢ (xᵢ, yᵢ)`.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
def openBox (c : LittleCubeInfty) : Set (ℕ → ℝ) := Set.univ.pi fun i ↦ Set.Ioo (c.lo i) (c.hi i)

/-- The identity cube `1_∞`.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
def unit : LittleCubeInfty :=
  ⟨0, 1, fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, fun _ ↦ le_rfl, ⟨0, fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩

/-- The composite cube `c ∘ d`.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
def comp (c d : LittleCubeInfty) : LittleCubeInfty where
  lo i := (c.hi i - c.lo i) * d.lo i + c.lo i
  hi i := (c.hi i - c.lo i) * d.hi i + c.lo i
  zero_le_lo i := add_nonneg (mul_nonneg (sub_nonneg.2 (c.lo_lt_hi i).le) (d.zero_le_lo i))
    (c.zero_le_lo i)
  lo_lt_hi i := by nlinarith [mul_lt_mul_of_pos_left (d.lo_lt_hi i) (sub_pos.2 (c.lo_lt_hi i))]
  hi_le_one i := by
    nlinarith [c.hi_le_one i,
      mul_nonneg (sub_nonneg.2 (c.lo_lt_hi i).le) (sub_nonneg.2 (d.hi_le_one i))]
  exists_eq := by
    obtain ⟨M, hM⟩ := c.exists_eq
    obtain ⟨N, hN⟩ := d.exists_eq
    refine ⟨max M N, fun i hi ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hM i (le_of_max_le_left hi)
    obtain ⟨h3, h4⟩ := hN i (le_of_max_le_right hi)
    rw [h1, h2, h3, h4]; norm_num

/-- The little `N`-cube of the first `N` coordinates.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
def restrict (c : LittleCubeInfty) (N : ℕ) : LittleCube N :=
  ⟨fun i ↦ c.lo i, fun i ↦ c.hi i, fun i ↦ c.zero_le_lo i, fun i ↦ c.lo_lt_hi i,
    fun i ↦ c.hi_le_one i⟩

end LittleCubeInfty

namespace LittleCube
variable {n : ℕ}

/-- `c ↦ c × 1 × 1 × ⋯`, a little `n`-cube as a little cube in `J^∞`.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
def toInfty (c : LittleCube n) : LittleCubeInfty where
  lo i := if h : i < n then c.lo ⟨i, h⟩ else 0
  hi i := if h : i < n then c.hi ⟨i, h⟩ else 1
  zero_le_lo i := by split_ifs; exacts [c.zero_le_lo _, le_rfl]
  lo_lt_hi i := by split_ifs; exacts [c.lo_lt_hi _, zero_lt_one]
  hi_le_one i := by split_ifs; exacts [c.hi_le_one _, le_rfl]
  exists_eq := ⟨n, fun i hi ↦ by simp only [dif_neg (not_lt.2 hi), and_self]⟩

end LittleCube

/-- The space `𝒞_∞(j)` of `j`-tuples of little cubes in `J^∞` with pairwise disjoint interiors.
Its topology is the colimit topology of the `𝒞ₙ(j)`.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
def LittleCubesInftyOps (j : ℕ) : Type :=
  {c : Fin j → LittleCubeInfty // Pairwise fun r s ↦ Disjoint (c r).openBox (c s).openBox}

/-- The inclusion `ιₙ : 𝒞ₙ(j) → 𝒞_∞(j)`.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
def LittleCubesInftyOps.incl (n j : ℕ) (c : (littleCubes n).ops j) : LittleCubesInftyOps j :=
  ⟨fun r ↦ (c.1 r).toInfty, fun _ _ h ↦ by
    have mem : ∀ (a : LittleCube n) (x : ℕ → ℝ), x ∈ a.toInfty.openBox →
        (fun i : Fin n ↦ x i) ∈ a.openBox := fun a x hx ↦ Set.mem_univ_pi.2 fun i ↦ by
      simpa only [LittleCube.toInfty, dif_pos i.isLt, Fin.eta] using Set.mem_univ_pi.1 hx i
    exact Set.disjoint_left.2 fun x hxa hxb ↦
      Set.disjoint_left.1 (c.2 h) (mem _ x hxa) (mem _ x hxb)⟩

/-- The union topology on `𝒞_∞(j) = ⋃ₙ 𝒞ₙ(j)`: the final topology of the `ιₙ`.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
instance (j : ℕ) : TopologicalSpace (LittleCubesInftyOps j) :=
  ⨆ n, .coinduced (LittleCubesInftyOps.incl n j) inferInstance

/-- The *colimit operad* `𝒞_∞ = colim 𝒞ₙ`: `𝒞_∞(j)` the `j`-tuples of little cubes in `J^∞` with
pairwise disjoint interiors, with the union topology of the `𝒞ₙ(j)`; `σ`, `γ`, `1` as for `𝒞ₙ`.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
def littleCubesInfty : Operad.{0} where
  ops := LittleCubesInftyOps
  uniqueZero := { default := ⟨Fin.elim0, fun r ↦ r.elim0⟩,
                  uniq := fun _ ↦ Subtype.ext (funext fun r ↦ r.elim0) }
  one := ⟨fun _ ↦ LittleCubeInfty.unit, fun r s h ↦ (h (Subsingleton.elim r s)).elim⟩
  relabel e c := ⟨c.1 ∘ e.symm, c.2.comp_of_injective e.symm.injective⟩
  comp js c d := ⟨fun m ↦ match finSigmaFinEquiv.symm m with
      | ⟨i, l⟩ => (c.1 i).comp ((d i).1 l), by
    have sub : ∀ a b : LittleCubeInfty, (a.comp b).openBox ⊆ a.openBox := fun a b x hx ↦
      Set.mem_univ_pi.2 fun k ↦ by
        have := Set.mem_univ_pi.1 hx k
        simp only [LittleCubeInfty.comp, Set.mem_Ioo] at this ⊢
        have hw := sub_pos.2 (a.lo_lt_hi k)
        constructor <;> nlinarith [mul_nonneg hw.le (b.zero_le_lo k),
          mul_le_mul_of_nonneg_left (b.hi_le_one k) hw.le]
    have back : ∀ a b : LittleCubeInfty, (a.comp b).openBox ⊆
        (fun x k ↦ (x k - a.lo k) / (a.hi k - a.lo k)) ⁻¹' b.openBox := fun a b x hx ↦
      Set.mem_univ_pi.2 fun k ↦ by
        have := Set.mem_univ_pi.1 hx k
        simp only [LittleCubeInfty.comp, Set.mem_Ioo] at this ⊢
        have hw := sub_pos.2 (a.lo_lt_hi k)
        rw [lt_div_iff₀ hw, div_lt_iff₀ hw]; constructor <;> linarith
    have key : Pairwise fun p q : (Σ i, Fin (js i)) ↦
        Disjoint ((c.1 p.1).comp ((d p.1).1 p.2)).openBox
          ((c.1 q.1).comp ((d q.1).1 q.2)).openBox := by
      rintro ⟨i, l⟩ ⟨i', l'⟩ h
      by_cases hi : i = i'
      · subst hi
        exact (((d i).2 fun e ↦ h (Sigma.ext rfl (heq_of_eq e))).preimage _).mono (back _ _)
          (back _ _)
      · exact (c.2 hi).mono (sub _ _) (sub _ _)
    exact key.comp_of_injective finSigmaFinEquiv.symm.injective⟩
  continuous_relabel {m n'} e := continuous_iSup_dom.2 fun n ↦ continuous_coinduced_dom.2 <| by
    have h : Continuous (LittleCubesInftyOps.incl n n') :=
      continuous_iSup_rng (i := n) continuous_coinduced_rng
    exact h.comp ((littleCubes n).continuous_relabel e)
  continuous_comp {k} js := by
    have hlc : ∀ n j, LocallyCompactSpace ((littleCubes n).ops j) := fun n j ↦ by
      have hc : Continuous fun c : LittleCube n ↦ (c.lo, c.hi) := continuous_induced_dom
      have : LocallyCompactSpace (LittleCube n) := by
        refine (Topology.IsInducing.induced fun c : LittleCube n ↦
          (c.lo, c.hi)).locallyCompactSpace
          ⟨{p | ∀ i, p.1 i < p.2 i}, {p | ∀ i, 0 ≤ p.1 i ∧ p.2 i ≤ 1}, ?_, ?_, ?_⟩
        · simp only [Set.ofPred_forall]
          exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) (by fun_prop)
        · simp only [Set.ofPred_forall, Set.ofPred_and]
          exact isClosed_iInter fun i ↦ (isClosed_le (by fun_prop) (by fun_prop)).inter
            (isClosed_le (by fun_prop) (by fun_prop))
        · ext p; constructor
          · rintro ⟨c, rfl⟩; exact ⟨c.lo_lt_hi, fun i ↦ ⟨c.zero_le_lo i, c.hi_le_one i⟩⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨p.1, p.2, fun i ↦ (h2 i).1, h1, fun i ↦ (h2 i).2⟩, rfl⟩
      have hopen : ∀ r (x : Fin n → ℝ), IsOpen {c : Fin j → LittleCube n | x ∈ (c r).openBox} :=
        fun r x ↦ by
          simp only [LittleCube.openBox, Set.mem_univ_pi, Set.mem_Ioo, Set.ofPred_forall,
            Set.ofPred_and]
          exact isOpen_iInter_of_finite fun i ↦
            (isOpen_lt ((continuous_apply i).comp ((continuous_fst.comp hc).comp
              (continuous_apply r))) continuous_const).inter
            (isOpen_lt continuous_const ((continuous_apply i).comp ((continuous_snd.comp hc).comp
              (continuous_apply r))))
      have hcl : {c : Fin j → LittleCube n | Pairwise fun r s ↦
          Disjoint (c r).openBox (c s).openBox}ᶜ =
          ⋃ r, ⋃ s, ⋃ (_ : r ≠ s), ⋃ x, {c | x ∈ (c r).openBox} ∩ {c | x ∈ (c s).openBox} := by
        ext c
        simp only [Pairwise, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
          Set.not_disjoint_iff, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      have hC : IsClosed {c : Fin j → LittleCube n | Pairwise fun r s ↦
          Disjoint (c r).openBox (c s).openBox} := by
        rw [← isOpen_compl_iff, hcl]
        exact isOpen_iUnion fun r ↦ isOpen_iUnion fun s ↦ isOpen_iUnion fun _ ↦
          isOpen_iUnion fun x ↦ (hopen r x).inter (hopen s x)
      exact hC.locallyCompactSpace
    have hinj : ∀ n, Injective (LittleCube.toInfty : LittleCube n → LittleCubeInfty) := by
      intro n c d h
      ext i
      · simpa only [LittleCube.toInfty, dif_pos i.isLt, Fin.eta] using
          congrFun (congrArg LittleCubeInfty.lo h) i
      · simpa only [LittleCube.toInfty, dif_pos i.isLt, Fin.eta] using
          congrFun (congrArg LittleCubeInfty.hi h) i
    have hstab : ∀ n (c : LittleCube n), c.stabilize.toInfty = c.toInfty := by
      intro n c
      ext i <;> simp only [LittleCube.toInfty, LittleCube.stabilize] <;>
        split_ifs with h1 h2 h2 <;>
        first | omega | simp only [Fin.snoc, h2, dite_true, dite_false, cast_eq, Fin.castLT_mk]
    have hres : ∀ (c : LittleCubeInfty) (N : ℕ), (∀ i, N ≤ i → c.lo i = 0 ∧ c.hi i = 1) →
        (c.restrict N).toInfty = c := by
      intro c N h
      ext i <;> simp only [LittleCube.toInfty, LittleCubeInfty.restrict] <;> split_ifs with hi
      exacts [rfl, (h i (not_lt.1 hi)).1.symm, rfl, (h i (not_lt.1 hi)).2.symm]
    have hdisj : ∀ n (a b : LittleCube n), Disjoint a.toInfty.openBox b.toInfty.openBox →
        Disjoint a.openBox b.openBox := by
      intro n a b h
      have mem : ∀ (c : LittleCube n) (x : Fin n → ℝ), x ∈ c.openBox →
          (fun i ↦ if h : i < n then x ⟨i, h⟩ else 1 / 2) ∈ c.toInfty.openBox := fun c x hx ↦
        Set.mem_univ_pi.2 fun i ↦ by
          simp only [LittleCube.toInfty]; split_ifs with hi
          · exact Set.mem_univ_pi.1 hx ⟨i, hi⟩
          · norm_num
      exact Set.disjoint_left.2 fun x hxa hxb ↦ Set.disjoint_left.1 h (mem a x hxa) (mem b x hxb)
    have hcomp : ∀ n (c d : LittleCube n), (c.comp d).toInfty = c.toInfty.comp d.toInfty := by
      intro n c d
      ext i <;> simp only [LittleCube.toInfty, LittleCube.comp, LittleCubeInfty.comp] <;>
        split_ifs <;> ring
    have hseq : ∀ j, Topology.IsSeqUnion (fun n ↦ (littleCubes n).ops j)
        fun n ↦ LittleCubesInftyOps.incl n j := fun j ↦ by
      refine ⟨fun n c d h ↦ Subtype.ext (funext fun r ↦
        hinj n (congrFun (congrArg Subtype.val h) r)), fun n ↦ ⟨(littleCubesStabilize n).app j,
        ((littleCubesStabilize n).app j).continuous,
        funext fun c ↦ Subtype.ext (funext fun r ↦ hstab n (c.1 r))⟩, fun c ↦ ?_,
        fun U ↦ isOpen_iSup_iff.trans (forall_congr' fun _ ↦ isOpen_coinduced)⟩
      choose N hN using fun r ↦ (c.1 r).exists_eq
      have hM : ∀ r i, Finset.univ.sup N ≤ i → (c.1 r).lo i = 0 ∧ (c.1 r).hi i = 1 :=
        fun r i hi ↦ hN r i ((Finset.le_sup (Finset.mem_univ r)).trans hi)
      refine ⟨Finset.univ.sup N, ⟨fun r ↦ (c.1 r).restrict _, fun r s hrs ↦ ?_⟩,
        Subtype.ext (funext fun r ↦ hres (c.1 r) _ (hM r))⟩
      refine hdisj _ _ _ ?_
      rw [hres (c.1 r) _ (hM r), hres (c.1 s) _ (hM s)]
      exact c.2 hrs
    refine ((hseq k).prod (Topology.IsSeqUnion.pi fun i ↦
      hseq (js i))).continuous_iff.2 fun n ↦ ?_
    convert ((hseq _).continuous n).comp ((littleCubes n).continuous_comp js) using 1
    exact funext fun _ ↦ Subtype.ext (funext fun _ ↦ (hcomp n _ _).symm)
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp c := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext l
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.uniqueSigma_symm_apply,
      Equiv.symm_apply_apply]
    ext k <;> simp only [LittleCubeInfty.comp, LittleCubeInfty.unit, Pi.one_apply,
      Pi.zero_apply, sub_zero, one_mul, add_zero]
  comp_one c := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext i
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaUnique_symm_apply,
      Equiv.symm_apply_apply]
    ext k <;> simp only [LittleCubeInfty.comp, LittleCubeInfty.unit, Pi.zero_apply, mul_zero,
      zero_add, Pi.one_apply, mul_one, sub_add_cancel]
  comp_assoc js ls c d e := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, y⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain ⟨⟨l, r⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply, Equiv.sigmaAssoc, Equiv.coe_fn_symm_mk]
    repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrRight_apply] |
      rw [Equiv.sigmaCongrLeft_apply])
    ext k <;> simp only [LittleCubeInfty.comp] <;> ring
  comp_relabel_left e js c d := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrLeft_apply])
  comp_relabel_right js js' τ c d := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    have key : ∀ (Y : Σ i, Fin (js' i)) (X : Σ i, Fin (js i)) i' l', Y = ⟨i', τ i' l'⟩ →
        X = ⟨i', l'⟩ → (c.1 Y.1).comp ((d Y.1).1 ((τ Y.1).symm Y.2)) =
          (c.1 X.1).comp ((d X.1).1 X.2) := by
      rintro _ _ i' l' rfl rfl; simp only [Equiv.symm_apply_apply]
    simp only [Function.comp_apply, Equiv.trans_apply]
    exact key _ _ i l (by simp only [Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply])
      (by simp only [Equiv.symm_apply_apply])

/-- The operad map `ιₙ : 𝒞ₙ → 𝒞_∞`.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
def littleCubesInftyIncl (n : ℕ) : (littleCubes n).Hom littleCubesInfty where
  app j := ⟨LittleCubesInftyOps.incl n j, continuous_iSup_rng (i := n) continuous_coinduced_rng⟩
  map_one := by
    have hunit : (LittleCube.unit : LittleCube n).toInfty = LittleCubeInfty.unit := by
      ext i <;> simp only [LittleCube.toInfty, LittleCube.unit, LittleCubeInfty.unit,
        Pi.zero_apply, Pi.one_apply, dite_eq_ite, ite_self]
    exact Subtype.ext (funext fun _ ↦ hunit)
  map_relabel _ _ := rfl
  map_comp js c d := by
    have hcomp : ∀ a b : LittleCube n, (a.comp b).toInfty = a.toInfty.comp b.toInfty := by
      intro a b
      ext i <;> simp only [LittleCube.toInfty, LittleCube.comp, LittleCubeInfty.comp] <;>
        split_ifs <;> ring
    exact Subtype.ext (funext fun _ ↦ hcomp _ _)

/-- The *colimit operad* `𝒞_∞ = colim 𝒞ₙ` along the `uₙ`, with the union topology: an operad with
operad maps `ιₙ : 𝒞ₙ → 𝒞_∞`, `ιₙ₊₁ ∘ uₙ = ιₙ`, each `ιₙ,ⱼ` injective, jointly surjective, `𝒞_∞(j)`
carrying the final topology; this determines `𝒞_∞` up to isomorphism, and `littleCubesColimit`
constructs it.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
structure LittleCubesColimit where
  /-- The operad `𝒞_∞`. -/
  op : Operad.{0}
  /-- The operad maps `ιₙ : 𝒞ₙ → 𝒞_∞`. -/
  ι : ∀ n, (littleCubes n).Hom op
  /-- `ιₙ₊₁ ∘ uₙ = ιₙ`. -/
  ι_stabilize : ∀ n j (c : (littleCubes n).ops j),
    (ι (n + 1)).app j ((littleCubesStabilize n).app j c) = (ι n).app j c
  /-- Each `ιₙ,ⱼ` is injective. -/
  injective_ι : ∀ n j, Injective ((ι n).app j)
  /-- The `ιₙ,ⱼ` are jointly surjective. -/
  exists_ι : ∀ j (x : op.ops j), ∃ n c, (ι n).app j c = x
  /-- `𝒞_∞(j)` carries the final topology of the `ιₙ,ⱼ`. -/
  isOpen_iff : ∀ j (U : Set (op.ops j)), IsOpen U ↔ ∀ n, IsOpen ((ι n).app j ⁻¹' U)

/-- May's `𝒞_∞ = colim 𝒞ₙ`, realised as `littleCubesInfty` with the inclusions `ιₙ`.
See more: May, The Geometry of Iterated Loop Spaces, §4, unnumbered, following Definition 4.1.
Catalogue: ht-con-e-operad-2. -/
def littleCubesColimit : LittleCubesColimit where
  op := littleCubesInfty
  ι := littleCubesInftyIncl
  ι_stabilize n _ c := by
    have hstab : ∀ a : LittleCube n, a.stabilize.toInfty = a.toInfty := by
      intro a
      ext i <;> simp only [LittleCube.toInfty, LittleCube.stabilize] <;>
        split_ifs with h1 h2 h2 <;>
        first | omega | simp only [Fin.snoc, h2, dite_true, dite_false, cast_eq, Fin.castLT_mk]
    exact Subtype.ext (funext fun r ↦ hstab (c.1 r))
  injective_ι n j c d h := by
    have hinj : Injective (LittleCube.toInfty : LittleCube n → LittleCubeInfty) := by
      intro a b h
      ext i
      · simpa only [LittleCube.toInfty, dif_pos i.isLt, Fin.eta] using
          congrFun (congrArg LittleCubeInfty.lo h) i
      · simpa only [LittleCube.toInfty, dif_pos i.isLt, Fin.eta] using
          congrFun (congrArg LittleCubeInfty.hi h) i
    exact Subtype.ext (funext fun r ↦ hinj (congrFun (congrArg Subtype.val h) r))
  exists_ι j c := by
    have hres : ∀ (c : LittleCubeInfty) (N : ℕ), (∀ i, N ≤ i → c.lo i = 0 ∧ c.hi i = 1) →
        (c.restrict N).toInfty = c := by
      intro c N h
      ext i <;> simp only [LittleCube.toInfty, LittleCubeInfty.restrict] <;> split_ifs with hi
      exacts [rfl, (h i (not_lt.1 hi)).1.symm, rfl, (h i (not_lt.1 hi)).2.symm]
    have hdisj : ∀ n (a b : LittleCube n), Disjoint a.toInfty.openBox b.toInfty.openBox →
        Disjoint a.openBox b.openBox := by
      intro n a b h
      have mem : ∀ (c : LittleCube n) (x : Fin n → ℝ), x ∈ c.openBox →
          (fun i ↦ if h : i < n then x ⟨i, h⟩ else 1 / 2) ∈ c.toInfty.openBox := fun c x hx ↦
        Set.mem_univ_pi.2 fun i ↦ by
          simp only [LittleCube.toInfty]; split_ifs with hi
          · exact Set.mem_univ_pi.1 hx ⟨i, hi⟩
          · norm_num
      exact Set.disjoint_left.2 fun x hxa hxb ↦ Set.disjoint_left.1 h (mem a x hxa) (mem b x hxb)
    choose N hN using fun r ↦ (c.1 r).exists_eq
    have hM : ∀ r i, Finset.univ.sup N ≤ i → (c.1 r).lo i = 0 ∧ (c.1 r).hi i = 1 :=
      fun r i hi ↦ hN r i ((Finset.le_sup (Finset.mem_univ r)).trans hi)
    refine ⟨Finset.univ.sup N, ⟨fun r ↦ (c.1 r).restrict _, fun r s hrs ↦ ?_⟩,
      Subtype.ext (funext fun r ↦ hres (c.1 r) _ (hM r))⟩
    refine hdisj _ _ _ ?_
    rw [hres (c.1 r) _ (hM r), hres (c.1 s) _ (hM s)]
    exact c.2 hrs
  isOpen_iff _ _ := isOpen_iSup_iff.trans (forall_congr' fun _ ↦ isOpen_coinduced)

end Operad

/-- The set underlying the *unordered configuration space* `B(M; I) = F(M; I)/Σ_I`; the space
is this set with the quotient topology, the instance
`UnorderedConfigurationSpace.instTopologicalSpace`. Its points are the configurations
`F(M; I) = TopCat.configurationSpace I M` of injections `I → M` up to the permutations of `I`. May's `F(M; j)` is `TopCat.configurationSpace (Fin j) M`.

See more: standard textbooks
Convention: this is the carrier of the orbit space; its topology is the quotient topology, the instance `UnorderedConfigurationSpace.instTopologicalSpace` defined with it.
See more: May, The Geometry of Iterated Loop Spaces, Definition 4.3, final sentence.
Catalogue: ht-def-unordered-configuration-space. -/
def UnorderedConfigurationSpace (I : Type u) (M : Type v) [TopologicalSpace M] :
    Type (max u v) :=
  Quot fun f g : TopCat.configurationSpace I M ↦ ∃ σ : Equiv.Perm I, g.1 = f.1 ∘ σ

/-- The quotient topology on `B(M; I)`, which makes it the orbit space.

See more: standard textbooks
See more: May, The Geometry of Iterated Loop Spaces, Definition 4.3, final sentence.
Catalogue: ht-def-unordered-configuration-space. -/
instance UnorderedConfigurationSpace.instTopologicalSpace (I : Type u) (M : Type v)
    [TopologicalSpace M] : TopologicalSpace (UnorderedConfigurationSpace I M) :=
  instTopologicalSpaceQuot

/-- The standard inclusion `ℝⁿ → ℝ^∞ = ℕ →₀ ℝ`.
See more: May, The Geometry of Iterated Loop Spaces, p. 23, prose, preceding Corollary 4.6.
Catalogue: ht-con-configuration-space-of-infinite-dimensional-euclidean-space. -/
noncomputable def euclideanToInfty (n : ℕ) (v : Fin n → ℝ) : ℕ →₀ ℝ :=
  Finsupp.embDomain Fin.valEmbedding (Finsupp.equivFunOnFinite.symm v)

/-- The configuration space `F(ℝ^∞; I)` of injections `I → ℕ →₀ ℝ`, for finite `I` (May's `j`
points); every such configuration lies in some `ℝⁿ`, so the carrier is `⋃ₙ F(ℝⁿ; I)`.
See more: May, The Geometry of Iterated Loop Spaces, p. 23, prose, preceding Corollary 4.6.
Catalogue: ht-con-configuration-space-of-infinite-dimensional-euclidean-space. -/
def ConfigurationSpaceInfty (I : Type u) [Finite I] : Type u := {f : I → ℕ →₀ ℝ // Injective f}

/-- The inclusion `F(ℝⁿ; I) → F(ℝ^∞; I)`.
See more: May, The Geometry of Iterated Loop Spaces, p. 23, prose, preceding Corollary 4.6.
Catalogue: ht-con-configuration-space-of-infinite-dimensional-euclidean-space. -/
noncomputable def ConfigurationSpaceInfty.ofEuclidean {I : Type u} [Finite I] (n : ℕ)
    (c : TopCat.configurationSpace I (Fin n → ℝ)) : ConfigurationSpaceInfty I :=
  ⟨euclideanToInfty n ∘ c.1, ((Finsupp.embDomain_injective _).comp
    Finsupp.equivFunOnFinite.symm.injective).comp c.2⟩

/-- `F(ℝ^∞; I) = colim F(ℝⁿ; I)` for finite `I`: the final topology of the inclusions
`F(ℝⁿ; I) → F(ℝ^∞; I)`.
See more: May, The Geometry of Iterated Loop Spaces, p. 23, prose, preceding Corollary 4.6.
Catalogue: ht-con-configuration-space-of-infinite-dimensional-euclidean-space. -/
noncomputable instance (I : Type u) [Finite I] : TopologicalSpace (ConfigurationSpaceInfty I) :=
  ⨆ n, .coinduced (ConfigurationSpaceInfty.ofEuclidean (I := I) n) inferInstance
