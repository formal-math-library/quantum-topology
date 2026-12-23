/-
Double cosets of an Iwahori subgroup and a maximal parahoric subgroup.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Alcove
import Mathlib.GroupTheory.DoubleCoset

/-!
# Cells of the affine Grassmannian

An abstract loop group with translations, root subgroups, an Iwahori subgroup `I` and a maximal
parahoric subgroup `K`.  Every element lies in some cell `I t^x K`, hence in some `K t^x K` with
`x` dominant.  A wall of the alcove carries the cell of `x` into the cells of `x` and of its
reflection, and every translation is a product of wall reflections and of elements that normalise
`I`; this is the mechanism by which every cell is contained in a closed union of finitely many
cells in one class modulo coroots.

## Main results

* `RootPairing.Base.IwahoriDatum.wall_mul_mem_cell`: a wall moves a cell into two cells.
* `RootPairing.Base.IwahoriDatum.exists_finset_superset`: every cell lies in a union of finitely
  many cells of one class with a property preserved by walls and normalisers.
* `RootPairing.Base.IwahoriDatum.exists_cell`: every element lies in a cell.
* `RootPairing.Base.IwahoriDatum.exists_isDominant_doubleCoset`: Cartan decomposition, existence.
-/

open Multiplicative (ofAdd)

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

/-- The subgroup of differences of coweights in one class modulo coroots. -/
def corootLattice (_b : P.Base) : Submodule ℤ N := Submodule.span ℤ (Set.range P.coroot)

/-- The data of translations, root subgroups, an Iwahori subgroup and a maximal parahoric subgroup
that the decomposition into cells uses. -/
structure IwahoriDatum (b : P.Base) (G : Type*) [Group G] where
  /-- The translations. -/
  tpow : Multiplicative N →* G
  /-- The maximal parahoric subgroup. -/
  K : Subgroup G
  /-- The Iwahori subgroup. -/
  I : Subgroup G
  /-- The part of the torus in the Iwahori subgroup. -/
  T₀ : Subgroup G
  /-- The filtration of the root subgroups. -/
  U : ι → ℤ → Subgroup G
  /-- A representative of the reflection in a root. -/
  rep : ι → G
  I_le_K : I ≤ K
  T₀_le_I : T₀ ≤ I
  U_le_I : ∀ i n, (0 < n ∨ n = 0 ∧ b.IsPos i) → U i n ≤ I
  I_le_closure : I ≤ Subgroup.closure
    ((T₀ : Set G) ∪ {g | ∃ i n, (0 < n ∨ n = 0 ∧ b.IsPos i) ∧ g ∈ U i n})
  rep_mem_K : ∀ i, rep i ∈ K
  rep_tpow : ∀ i x, rep i * tpow (ofAdd x) = tpow (ofAdd (P.coreflection i x)) * rep i
  tpow_U : ∀ x i n, ∀ u ∈ U i n,
    tpow (ofAdd x) * u * (tpow (ofAdd x))⁻¹ ∈ U i (n + P.root' i x)
  rep_U : ∀ j i n, ∀ u ∈ U i n, rep j * u * (rep j)⁻¹ ∈ U (P.reflectionPerm j i) n
  tpow_T₀ : ∀ x, ∀ u ∈ T₀, tpow (ofAdd x) * u * (tpow (ofAdd x))⁻¹ ∈ T₀
  rep_T₀ : ∀ j, ∀ u ∈ T₀, rep j * u * (rep j)⁻¹ ∈ T₀
  /-- The rank-one decomposition of `I` at each wall of the alcove. -/
  wall : ∀ s : G,
    ((∃ j ∈ b.support, s = (rep j)⁻¹) ∨
      ∃ θ, b.IsMaximalRoot θ ∧ s = (tpow (ofAdd (-P.coroot θ)) * rep θ)⁻¹) →
    ∃ J V W : Subgroup G, V ≤ I ∧ (∀ j ∈ J, s * j * s⁻¹ ∈ I) ∧
      (∀ g ∈ I, ∃ j ∈ J, ∃ v ∈ V, g = j * v) ∧
      (∀ v ∈ V, s * v * s⁻¹ ∈ I ∨ ∃ i ∈ I, ∃ w ∈ W, s * v = i * w) ∧
      ∀ x, (∀ v ∈ V, (tpow (ofAdd x))⁻¹ * v * tpow (ofAdd x) ∈ K) ∨
        ∀ w ∈ W, (tpow (ofAdd x))⁻¹ * w * tpow (ofAdd x) ∈ K
  closure_eq_top : Subgroup.closure ((K : Set G) ∪ Set.range tpow) = ⊤
  K_le_closure : (K : Set G) ⊆ Submonoid.closure
    ((I : Set G) ∪ {s | ∃ j ∈ b.support, s = (rep j)⁻¹})

namespace IwahoriDatum

variable {b : P.Base} {G : Type*} [Group G] (D : IwahoriDatum b G)

/-- The cell `I t^x K`. -/
def cell (x : N) : Set G := DoubleCoset.doubleCoset (D.tpow (ofAdd x)) D.I D.K

/-- The reflections in the walls of the alcove. -/
def walls : Set G :=
  {s | (∃ j ∈ b.support, s = (D.rep j)⁻¹) ∨
    ∃ θ, b.IsMaximalRoot θ ∧ s = (D.tpow (ofAdd (-P.coroot θ)) * D.rep θ)⁻¹}

/-- The element `g` moves the cosets `t^x K` by `e`, which preserves differences modulo coroots. -/
def MovesBy (g : G) (e : N → N) : Prop :=
  (∀ x, (D.tpow (ofAdd (e x)))⁻¹ * g * D.tpow (ofAdd x) ∈ D.K) ∧
    ∀ x y, e x - e y - (x - y) ∈ b.corootLattice

/-- The elements that normalise `I` and move translations. -/
def normalisers : Set G := {g | (∀ h ∈ D.I, g * h * g⁻¹ ∈ D.I) ∧ ∃ e, D.MovesBy g e}

/-- A translation moves the cosets by addition. -/
theorem movesBy_tpow (x : N) : D.MovesBy (D.tpow (ofAdd x)) (x + ·) :=
  ⟨fun y => by
    rw [mul_assoc, ← map_mul, ← ofAdd_add, inv_mul_cancel]
    exact one_mem _, fun y z => by simp⟩

/-- A reflection representative moves the cosets by the reflection. -/
theorem movesBy_rep (i : ι) : D.MovesBy (D.rep i) (P.coreflection i) :=
  ⟨fun x => by
    rw [mul_assoc, D.rep_tpow, ← mul_assoc, inv_mul_cancel, one_mul]
    exact D.rep_mem_K i, fun x y => by
    rw [coreflection_apply, coreflection_apply,
      show x - P.root' i x • P.coroot i - (y - P.root' i y • P.coroot i) - (x - y) =
        (P.root' i y - P.root' i x) • P.coroot i by module]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩

/-- Movements compose. -/
theorem MovesBy.mul {g h : G} {e f : N → N} (hg : D.MovesBy g e) (hh : D.MovesBy h f) :
    D.MovesBy (g * h) (e ∘ f) := by
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · have := mul_mem (hg.1 (f x)) (hh.1 x)
    simpa [mul_assoc] using this
  · simpa using add_mem (hg.2 (f x) (f y)) (hh.2 x y)

/-- The inverse of a representative moves the cosets by the reflection. -/
theorem movesBy_rep_inv (i : ι) : D.MovesBy (D.rep i)⁻¹ (P.coreflection i) := by
  refine ⟨fun x => ?_, (D.movesBy_rep i).2⟩
  have := D.rep_tpow i (P.coreflection i x)
  rw [coreflection_same] at this
  rw [show (D.rep i)⁻¹ = D.tpow (ofAdd (P.coreflection i x)) * (D.rep i)⁻¹ *
      (D.tpow (ofAdd x))⁻¹ by
    rw [eq_comm, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← mul_assoc, this]; group]
  simpa [mul_assoc] using D.rep_mem_K i

/-- The wall reflections move translations. -/
theorem exists_movesBy_of_mem_walls {s : G} (hs : s ∈ D.walls) : ∃ e, D.MovesBy s e := by
  rcases hs with ⟨j, -, rfl⟩ | ⟨θ, -, rfl⟩
  · exact ⟨_, D.movesBy_rep_inv j⟩
  · rw [mul_inv_rev, ← map_inv, ← ofAdd_neg]
    exact ⟨_, (D.movesBy_rep_inv θ).mul D (D.movesBy_tpow _)⟩

/-- A wall carries a cell into itself and the cell of the reflected translation. -/
theorem wall_mul_mem_cell {s : G} (hs : s ∈ D.walls) {e : N → N} (he : D.MovesBy s e) {x : N}
    {g : G} (hg : g ∈ D.cell x) : s * g ∈ D.cell (e x) ∨ s * g ∈ D.cell x := by
  obtain ⟨J, V, W, -, hJ, hI, hV, hvw⟩ := D.wall s hs
  obtain ⟨a, ha, c, hc, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hg
  obtain ⟨j, hj, v, hv, rfl⟩ := hI a ha
  set t := D.tpow (ofAdd x)
  set t' := D.tpow (ofAdd (e x))
  have hmove : t'⁻¹ * s * t ∈ D.K := he.1 x
  rcases hV v hv with hv' | ⟨i, hi, w, hw, hiw⟩
  · refine Or.inl (DoubleCoset.mem_doubleCoset.2
      ⟨s * j * s⁻¹ * (s * v * s⁻¹), mul_mem (hJ j hj) hv', t'⁻¹ * s * t * c,
        mul_mem hmove hc, ?_⟩)
    simp [t, t', mul_assoc]
  · rcases hvw x with h | h
    · refine Or.inl (DoubleCoset.mem_doubleCoset.2
        ⟨s * j * s⁻¹, hJ j hj, t'⁻¹ * s * t * (t⁻¹ * v * t) * c,
          mul_mem (mul_mem hmove (h v hv)) hc, ?_⟩)
      simp [t, t', mul_assoc]
    · refine Or.inr (DoubleCoset.mem_doubleCoset.2
        ⟨s * j * s⁻¹ * i, mul_mem (hJ j hj) hi, t⁻¹ * w * t * c, mul_mem (h w hw) hc, ?_⟩)
      calc s * (j * v * t * c) = s * j * s⁻¹ * (s * v) * t * c := by simp [mul_assoc]
        _ = _ := by rw [hiw]; simp [t, mul_assoc]

/-- A normaliser carries a cell to a cell. -/
theorem normaliser_mul_mem_cell {g : G} (hg : ∀ h ∈ D.I, g * h * g⁻¹ ∈ D.I) {e : N → N}
    (he : D.MovesBy g e) {x : N} {h : G} (hh : h ∈ D.cell x) : g * h ∈ D.cell (e x) := by
  obtain ⟨a, ha, c, hc, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hh
  refine DoubleCoset.mem_doubleCoset.2 ⟨g * a * g⁻¹, hg a ha,
    (D.tpow (ofAdd (e x)))⁻¹ * g * D.tpow (ofAdd x) * c, mul_mem (he.1 x) hc, ?_⟩
  group

variable [Finite ι] [P.IsReduced]

/-- Every translation is a product of wall reflections and normalisers. -/
theorem tpow_mem_closure (x : N) :
    D.tpow (ofAdd x) ∈ Submonoid.closure (D.walls ∪ D.normalisers) := by
  classical
  have := Fintype.ofFinite ι
  set r : N := ∑ᶠ k ∈ {k | b.IsPos k}, P.coroot k with hr
  set H : ℤ := 1 + ∑ i, |P.root' i r| with hH
  have hlt : ∀ i, |P.root' i r| < H := fun i => by
    have := Finset.single_le_sum (f := fun i => |P.root' i r|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    omega
  have hH0 : 0 < H := by
    have : 0 ≤ ∑ i, |P.root' i r| := Finset.sum_nonneg fun i _ => abs_nonneg _
    omega
  have hpos : ∀ i, b.IsPos i → 0 < P.root' i r := by
    intro i hi
    have hdom : b.IsDominantCoweight r := fun j hj => by
      rw [hr, b.root'_finsum_coroot_isPos hj]; norm_num
    refine lt_of_le_of_ne (b.root'_nonneg_of_isPos hdom hi) fun he => P.ne_zero i ?_
    exact b.eq_zero_of_pairing_eq_zero (b.root_mem_rootCone hi)
      (fun j hj => by rw [hr, b.root'_finsum_coroot_isPos hj]; norm_num) he.symm
  have hne : ∀ i, P.root' i r ≠ 0 := by
    intro i
    let := P.indexNeg
    rcases IsPos.or_neg b i with hi | hi
    · exact (hpos i hi).ne'
    · have := hpos _ hi
      rw [root', indexNeg_neg, root_reflectionPerm, reflection_apply_self, map_neg,
        LinearMap.neg_apply] at this
      change 0 < -P.root' i r at this
      omega
  -- positivity of an affine root in terms of its value at `r`
  have iffPos : ∀ i n, (0 < n ∨ n = 0 ∧ b.IsPos i) ↔ 0 < H * n + P.root' i r := by
    intro i n
    have hi := abs_lt.1 (hlt i)
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · nlinarith
      · simpa using hpos i h
    · intro h
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · nlinarith
      · refine Or.inr ⟨rfl, ?_⟩
        let := P.indexNeg
        rcases IsPos.or_neg b i with hp | hp
        · exact hp
        · have := hpos _ hp
          rw [root', indexNeg_neg, root_reflectionPerm, reflection_apply_self, map_neg,
            LinearMap.neg_apply] at this
          change 0 < -P.root' i r at this
          omega
      · exact Or.inl hn
  let Linked : G → N → Prop := fun g z => ∃ (σ : ι → ι) (c : ι → ℤ),
    (∀ u ∈ D.T₀, g * u * g⁻¹ ∈ D.T₀) ∧
    (∀ i n, ∀ u ∈ D.U i n, g * u * g⁻¹ ∈ D.U (σ i) (n + c i)) ∧
    ∀ i, P.root' i z = H * c i + P.root' (σ i) r
  have key : ∀ z, b.IsAlcovePoint H z → ∀ g e, D.MovesBy g e → Linked g z →
      g ∈ Submonoid.closure (D.walls ∪ D.normalisers) := by
    intro z hz
    refine b.alcove_induction (r := r) (H := H)
      (p := fun z => ∀ g e, D.MovesBy g e → Linked g z →
        g ∈ Submonoid.closure (D.walls ∪ D.normalisers))
      (fun i hi => ⟨hpos i hi, (abs_lt.1 (hlt i)).2⟩) ?_ ?_ ?_ hz
    · rintro w hw g e hge ⟨σ, c, hT, hU, hwc⟩
      refine Submonoid.subset_closure (Or.inr ⟨fun h hh => ?_, e, hge⟩)
      have hle : Subgroup.closure ((D.T₀ : Set G) ∪
          {g | ∃ i n, (0 < n ∨ n = 0 ∧ b.IsPos i) ∧ g ∈ D.U i n}) ≤
          D.I.comap (MulAut.conj g).toMonoidHom := by
        rw [Subgroup.closure_le]
        rintro u (hu | ⟨i, n, hin, hu⟩)
        · exact D.T₀_le_I (hT u hu)
        · refine D.U_le_I _ _ ((iffPos _ _).2 ?_) (hU i n u hu)
          have heq : H * (n + c i) + P.root' (σ i) r = H * n + P.root' i w := by
            rw [hwc]; ring
          rw [heq]
          rcases hin with hn | ⟨rfl, hi⟩
          · have hbound : -H < P.root' i w := by
              let := P.indexNeg
              rcases IsPos.or_neg b i with hp | hp
              · linarith [(hw i hp).1, (hw i hp).2]
              · have h2 := (hw _ hp).2
                rw [root', indexNeg_neg, root_reflectionPerm, reflection_apply_self, map_neg,
                  LinearMap.neg_apply] at h2
                change -P.root' i w < H at h2
                omega
            nlinarith
          · simpa using (hw i hi).1
      exact hle (D.I_le_closure hh)
    · rintro w - j hj - ih g e hge ⟨σ, c, hT, hU, hwc⟩
      have h1 := ih (g * D.rep j) _ (hge.mul D (D.movesBy_rep j))
        ⟨fun i => σ (P.reflectionPerm j i), fun i => c (P.reflectionPerm j i), fun u hu => by
          simpa [mul_assoc] using hT _ (D.rep_T₀ j u hu),
        fun i n u hu => by simpa [mul_assoc] using hU _ _ _ (D.rep_U j i n u hu),
        fun i => by
          rw [← hwc, ← coreflection_apply]
          exact (LinearMap.congr_fun (P.flip.coroot'_reflectionPerm (i := j) (j := i)) w).symm⟩
      have : g = g * D.rep j * (D.rep j)⁻¹ := by group
      rw [this]
      exact mul_mem h1 (Submonoid.subset_closure (Or.inl (Or.inl ⟨j, hj, rfl⟩)))
    · rintro w - θ hθ - ih g e hge ⟨σ, c, hT, hU, hwc⟩
      set s := D.tpow (ofAdd (-P.coroot θ)) * D.rep θ with hs
      have h1 := ih (g * s) _ (hge.mul D ((D.movesBy_tpow _).mul D (D.movesBy_rep θ)))
        ⟨fun i => σ (P.reflectionPerm θ i),
          fun i => c (P.reflectionPerm θ i) + P.root' (P.reflectionPerm θ i) (-P.coroot θ),
        fun u hu => by
          have := hT _ (D.tpow_T₀ (-P.coroot θ) _ (D.rep_T₀ θ u hu))
          rwa [show g * s * u * (g * s)⁻¹ = g * (D.tpow (ofAdd (-P.coroot θ)) *
            (D.rep θ * u * (D.rep θ)⁻¹) * (D.tpow (ofAdd (-P.coroot θ)))⁻¹) * g⁻¹ by
              simp only [hs, mul_assoc, mul_inv_rev]],
        fun i n u hu => by
          have := hU _ _ _ (D.tpow_U (-P.coroot θ) _ _ _ (D.rep_U θ i n u hu))
          rw [show n + (c (P.reflectionPerm θ i) + P.root' (P.reflectionPerm θ i) (-P.coroot θ)) =
            n + P.root' (P.reflectionPerm θ i) (-P.coroot θ) + c (P.reflectionPerm θ i) by ring]
          rwa [show g * s * u * (g * s)⁻¹ = g * (D.tpow (ofAdd (-P.coroot θ)) *
            (D.rep θ * u * (D.rep θ)⁻¹) * (D.tpow (ofAdd (-P.coroot θ)))⁻¹) * g⁻¹ by
              simp only [hs, mul_assoc, mul_inv_rev]],
        fun i => by
          have e1 := LinearMap.congr_fun (P.flip.coroot'_reflectionPerm (i := θ) (j := i)) w
          change P.root' (P.reflectionPerm θ i) w = P.root' i (P.coreflection θ w) at e1
          rw [hwc, coreflection_apply, map_sub, map_smul, root'_coroot_eq_pairing, smul_eq_mul]
            at e1
          have e2 : P.root' (P.reflectionPerm θ i) (-P.coroot θ) = P.pairing i θ := by
            have := LinearMap.congr_fun (P.flip.coroot'_reflectionPerm (i := θ) (j := i))
              (-P.coroot θ)
            change P.root' (P.reflectionPerm θ i) (-P.coroot θ) =
              P.root' i (P.coreflection θ (-P.coroot θ)) at this
            simpa using this
          change _ = H * (c (P.reflectionPerm θ i) +
            P.root' (P.reflectionPerm θ i) (-P.coroot θ)) + P.root' (σ (P.reflectionPerm θ i)) r
          rw [e2, map_sub, map_smul, root'_coroot_eq_pairing, smul_eq_mul]
          linear_combination -e1⟩
      have : g = g * s * s⁻¹ := by group
      rw [this]
      exact mul_mem h1 (Submonoid.subset_closure (Or.inl (Or.inr ⟨θ, hθ, rfl⟩)))
  refine key (H • x + r) ?_ _ _ (D.movesBy_tpow x)
    ⟨id, fun i => P.root' i x, D.tpow_T₀ x, fun i n => D.tpow_U x i n, fun i => by
      simp [mul_comm]⟩
  intro i n he
  rw [map_add, map_smul, smul_eq_mul, ← add_assoc, ← mul_add] at he
  have := abs_lt.1 (hlt i)
  rcases lt_trichotomy (n + P.root' i x) 0 with h | h | h
  · nlinarith
  · rw [h, mul_zero, zero_add] at he; exact hne i he
  · nlinarith

/-- Every element lies in a cell. -/
theorem exists_cell (g : G) : ∃ x, g ∈ D.cell x := by
  -- the elements whose left multiplication preserves the union of the cells
  let S : Submonoid G :=
    { carrier := {g | ∀ x, ∀ h ∈ D.cell x, ∃ y, g * h ∈ D.cell y}
      one_mem' := fun x h hh => ⟨x, by rwa [one_mul]⟩
      mul_mem' := fun {g g'} hg hg' x h hh => by
        obtain ⟨y, hy⟩ := hg' x h hh
        obtain ⟨z, hz⟩ := hg y _ hy
        exact ⟨z, by rwa [mul_assoc]⟩ }
  have hwall : D.walls ∪ D.normalisers ⊆ S := by
    rintro s (hs | ⟨hn, e, he⟩) x h hh
    · obtain ⟨e, he⟩ := D.exists_movesBy_of_mem_walls hs
      rcases D.wall_mul_mem_cell hs he hh with h1 | h1 <;> exact ⟨_, h1⟩
    · exact ⟨_, D.normaliser_mul_mem_cell hn he hh⟩
  have hI : (D.I : Set G) ⊆ S := by
    intro a ha x h hh
    obtain ⟨a', ha', c, hc, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hh
    exact ⟨x, DoubleCoset.mem_doubleCoset.2 ⟨a * a', mul_mem ha ha', c, hc, by group⟩⟩
  have hK : (D.K : Set G) ⊆ S := fun a ha =>
    (Submonoid.closure_le (S := S)).2 (Set.union_subset hI
      (fun s hs => hwall (Or.inl (Or.inl hs)))) (D.K_le_closure ha)
  have hS : ∀ g, g ∈ S := by
    intro g
    have hg : g ∈ Subgroup.closure ((D.K : Set G) ∪ Set.range D.tpow) := by
      rw [D.closure_eq_top]; trivial
    induction hg using Subgroup.closure_induction'' with
    | mem g h =>
      rcases h with h | ⟨x, rfl⟩
      · exact hK h
      · exact Submonoid.closure_le.2 hwall (D.tpow_mem_closure x.toAdd)
    | inv_mem g h =>
      rcases h with h | ⟨x, rfl⟩
      · exact hK (inv_mem h)
      · rw [← map_inv]; exact Submonoid.closure_le.2 hwall (D.tpow_mem_closure x⁻¹.toAdd)
    | one => exact one_mem _
    | mul g g' _ _ hg hg' => exact mul_mem hg hg'
  obtain ⟨y, hy⟩ := hS g 0 1 (DoubleCoset.mem_doubleCoset.2
    ⟨1, one_mem _, 1, one_mem _, by simp⟩)
  exact ⟨y, by rwa [mul_one] at hy⟩

/-- Existence in the Cartan decomposition: every element lies in `K t^x K` with `x` dominant. -/
theorem exists_isDominant_doubleCoset (g : G) :
    ∃ x, b.IsDominantCoweight x ∧
      g ∈ DoubleCoset.doubleCoset (D.tpow (ofAdd x)) D.K D.K := by
  obtain ⟨y, hy⟩ := D.exists_cell g
  obtain ⟨a, ha, c, hc, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hy
  obtain ⟨w, hw, hdom⟩ := b.exists_isDominantCoweight_apply y
  have hrep : ∃ n ∈ D.K, n * D.tpow (ofAdd y) = D.tpow (ofAdd (w y)) * n := by
    clear hdom hy
    induction hw using Subgroup.closure_induction'' generalizing y with
    | mem w h => obtain ⟨j, -, rfl⟩ := h; exact ⟨_, D.rep_mem_K j, D.rep_tpow j y⟩
    | inv_mem w h =>
      obtain ⟨j, -, rfl⟩ := h
      exact ⟨_, D.rep_mem_K j, by rw [coreflection_inv]; exact D.rep_tpow j y⟩
    | one => exact ⟨1, one_mem _, by simp⟩
    | mul u v _ _ hu hv =>
      obtain ⟨n, hn, hny⟩ := hv y
      obtain ⟨m, hm, hmy⟩ := hu (v y)
      exact ⟨m * n, mul_mem hm hn, by
        rw [mul_assoc, hny, ← mul_assoc, hmy, mul_assoc]; rfl⟩
  obtain ⟨n, hn, hny⟩ := hrep
  refine ⟨w y, hdom, DoubleCoset.mem_doubleCoset.2
    ⟨a * n⁻¹, mul_mem (D.I_le_K ha) (inv_mem hn), n * c, mul_mem hn hc, ?_⟩⟩
  calc a * D.tpow (ofAdd y) * c = a * n⁻¹ * (n * D.tpow (ofAdd y)) * c := by group
    _ = _ := by rw [hny]; group

/-- Let `p` be a property of finite sets of coweights (thought of as closedness of the union of
their cells) that holds for a point and is preserved by normalisers and by saturation under a
wall.  Then every coweight lies in such a set inside its class modulo coroots, if translations
separate cosets. -/
theorem exists_finset_superset [DecidableEq N] {p : Finset N → Prop} (h0 : p {0})
    (hinj : ∀ y z, (D.tpow (ofAdd y))⁻¹ * D.tpow (ofAdd z) ∈ D.K → y = z)
    (hnorm : ∀ g ∈ D.normalisers, ∀ e, D.MovesBy g e → ∀ F, p F → p (F.image e))
    (hwall : ∀ s ∈ D.walls, ∀ e, D.MovesBy s e → ∀ F, p F → p (F ∪ F.image e)) (x : N) :
    ∃ F, p F ∧ x ∈ F ∧ ∀ y ∈ F, y - x ∈ b.corootLattice := by
  have uniq : ∀ {g e e'}, D.MovesBy g e → D.MovesBy g e' → e = e' := fun he he' => by
    funext y
    refine hinj _ _ ?_
    have := mul_mem (he.1 y) (inv_mem (he'.1 y))
    simpa [mul_assoc] using this
  let Good : G → Prop := fun g => ∃ e, D.MovesBy g e ∧ ∀ F, p F →
    (∀ y ∈ F, ∀ y' ∈ F, y - y' ∈ b.corootLattice) →
    ∃ F', p F' ∧ F.image e ⊆ F' ∧ ∀ y ∈ F', ∀ y' ∈ F', y - y' ∈ b.corootLattice
  have good : Good (D.tpow (ofAdd x)) := by
    have hmem := D.tpow_mem_closure x
    generalize D.tpow (ofAdd x) = g at hmem ⊢
    induction hmem using Submonoid.closure_induction with
    | mem g hg =>
      rcases hg with hg | hg
      · obtain ⟨e, he⟩ := D.exists_movesBy_of_mem_walls hg
        refine ⟨e, he, fun F hF hcl => ⟨F ∪ F.image e, hwall g hg e he F hF,
          Finset.subset_union_right, ?_⟩⟩
        have hshift : ∀ y ∈ F, e y - y ∈ b.corootLattice := by
          intro y _
          rcases hg with ⟨j, -, rfl⟩ | ⟨θ, -, rfl⟩
          · rw [uniq he (D.movesBy_rep_inv j), coreflection_apply, sub_sub_cancel_left]
            exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
          · rw [mul_inv_rev, ← map_inv, ← ofAdd_neg] at he
            rw [uniq he ((D.movesBy_rep_inv θ).mul D (D.movesBy_tpow _)), Function.comp_apply,
              coreflection_apply, show ∀ a : ℤ, -(-P.coroot θ) + y - a • P.coroot θ - y =
                (1 - a) • P.coroot θ from fun a => by module]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨θ, rfl⟩)
        intro y hy y' hy'
        simp only [Finset.mem_union, Finset.mem_image] at hy hy'
        have aux : ∀ z, (z ∈ F ∨ ∃ a ∈ F, e a = z) → ∃ a ∈ F, z - a ∈ b.corootLattice := by
          rintro z (hz | ⟨a, ha, rfl⟩)
          · exact ⟨z, hz, by simp⟩
          · exact ⟨a, ha, hshift a ha⟩
        obtain ⟨a, ha, hya⟩ := aux y hy
        obtain ⟨a', ha', hya'⟩ := aux y' hy'
        convert add_mem (sub_mem hya hya') (hcl a ha a' ha') using 1
        abel
      · obtain ⟨hn, e, he⟩ := hg
        refine ⟨e, he, fun F hF hcl => ⟨F.image e, hnorm g ⟨hn, e, he⟩ e he F hF, subset_rfl, ?_⟩⟩
        intro y hy y' hy'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hy'
        simpa using add_mem (he.2 a a') (hcl a ha a' ha')
    | one =>
      exact ⟨id, ⟨fun y => by simp, fun y z => by simp⟩, fun F hF hcl =>
        ⟨F, hF, by simp, hcl⟩⟩
    | mul g g' _ _ hg hg' =>
      obtain ⟨e, he, hg⟩ := hg
      obtain ⟨e', he', hg'⟩ := hg'
      refine ⟨e ∘ e', he.mul D he', fun F hF hcl => ?_⟩
      obtain ⟨F₁, hF₁, hsub₁, hcl₁⟩ := hg' F hF hcl
      obtain ⟨F₂, hF₂, hsub₂, hcl₂⟩ := hg F₁ hF₁ hcl₁
      refine ⟨F₂, hF₂, ?_, hcl₂⟩
      rw [← Finset.image_image]
      exact (Finset.image_subset_image hsub₁).trans hsub₂
  obtain ⟨e, he, hg⟩ := good
  obtain ⟨F, hF, hsub, hcl⟩ := hg {0} h0 (by simp)
  have hx : x ∈ F := hsub (by simp [uniq he (D.movesBy_tpow x)])
  exact ⟨F, hF, hx, fun y hy => hcl y hy x hx⟩

end IwahoriDatum

end RootPairing.Base
