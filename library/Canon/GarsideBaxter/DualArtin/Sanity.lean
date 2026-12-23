import Canon.GarsideBaxter.CoxeterInterval.Sanity
import Canon.GarsideBaxter.DualArtin
import Canon.Lemmas.GarsideBaxter.DualArtin.ToDual
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Tests for dual Artin groups

The generators map to their reflections in `W` and each has degree one, so none is torsion. Below
the identity the group is trivial and below a reflection it is infinite cyclic. In the infinite
dihedral group the dual Artin group of a Coxeter element is free on the two simple generators,
as the Artin group is.

The labels of the edges of the Hasse diagram of `[1, w]` are exactly its reflections, and two
paths in it with the same ends give the same element; conversely, a labelling whose loops are all
trivial extends to the group. Below a Coxeter element every simple
reflection is a label, the shortest factorisations have one letter for each simple reflection
and form one Hurwitz orbit, and the natural map from the Artin group is a surjective
homomorphism.
-/

namespace GarsideBaxter.DualArtinSanity

open DihedralGroup CoxeterIntervalSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A map of the generators that respects the relations gives a homomorphism. -/
theorem exists_hom {w : W} {G : Type*} [Group G] (f : IntervalReflection cs w → G)
    (hf : ∀ l l' : List (IntervalReflection cs w),
      intervalWordProd cs l = intervalWordProd cs l' →
      intervalWordProd cs l ∈ reflectionInterval cs w →
      reflectionLength cs (intervalWordProd cs l) = l.length → l'.length = l.length →
      (l.map f).prod = (l'.map f).prod) :
    ∃ φ : DualArtinGroup cs w →* G, ∀ r, φ (DualArtinGroup.of cs w r) = f r := by
  refine ⟨PresentedGroup.toGroup (f := f) ?_, fun r => PresentedGroup.toGroup.of _⟩
  rintro x ⟨l, l', h₁, h₂, h₃, h₄, rfl⟩
  rw [map_mul, map_inv, map_list_prod, map_list_prod, List.map_map, List.map_map, mul_inv_eq_one]
  simpa [Function.comp_def] using hf l l' h₁ h₂ h₃ h₄

/-- The generators generate. -/
theorem closure_range_of (w : W) :
    Subgroup.closure (Set.range (DualArtinGroup.of cs w)) = ⊤ :=
  PresentedGroup.closure_range_of _

/-- Two homomorphisms that agree on the generators are equal. -/
theorem hom_eq {w : W} {G : Type*} [Group G] {φ ψ : DualArtinGroup cs w →* G}
    (h : ∀ r, φ (DualArtinGroup.of cs w r) = ψ (DualArtinGroup.of cs w r)) : φ = ψ :=
  PresentedGroup.ext h

/-- Sending each generator to its reflection defines a homomorphism to `W`. -/
theorem exists_hom_to_coxeterGroup (w : W) :
    ∃ φ : DualArtinGroup cs w →* W, ∀ r, φ (DualArtinGroup.of cs w r) = r.1 :=
  exists_hom cs Subtype.val fun _ _ h _ _ _ => h

/-- Each generator has degree one. -/
theorem exists_degree (w : W) :
    ∃ φ : DualArtinGroup cs w →* Multiplicative ℤ,
      ∀ r, φ (DualArtinGroup.of cs w r) = Multiplicative.ofAdd 1 :=
  exists_hom cs (fun _ => Multiplicative.ofAdd 1) fun l l' _ _ _ h => by simp [h]

/-- No power of a generator other than the zeroth is trivial, whereas its reflection is an
involution. -/
theorem of_zpow_ne_one (w : W) (r : IntervalReflection cs w) {n : ℤ} (hn : n ≠ 0) :
    DualArtinGroup.of cs w r ^ n ≠ 1 := by
  obtain ⟨φ, hφ⟩ := exists_degree cs w
  intro h
  have := congrArg φ h
  rw [map_zpow, hφ, map_one φ, ← ofAdd_zsmul] at this
  simp at this
  exact hn this

/-- Different reflections give different generators. -/
theorem of_injective (w : W) : Function.Injective (DualArtinGroup.of cs w) := fun r r' h => by
  obtain ⟨φ, hφ⟩ := exists_hom_to_coxeterGroup cs w
  have := congrArg φ h
  rw [hφ, hφ] at this
  exact Subtype.ext this

/-- Below the identity there are no generators and the group is trivial. -/
theorem subsingleton_one : Subsingleton (DualArtinGroup cs 1) := by
  have : IsEmpty (IntervalReflection cs 1) := ⟨fun ⟨t, ht, hmem⟩ => by
    have := CoxeterIntervalSanity.reflectionLength_of_isReflection cs ht
    rw [(mem_interval_one cs t).1 hmem, reflectionLength_one] at this
    simp at this⟩
  refine ⟨fun a b => ?_⟩
  have : (MonoidHom.id (DualArtinGroup cs 1)) = 1 := hom_eq cs isEmptyElim
  exact (DFunLike.congr_fun this a).trans (DFunLike.congr_fun this b).symm

/-- Below a reflection the group is infinite cyclic. -/
theorem equiv_int_of_isReflection {t : W} (ht : cs.IsReflection t) :
    ∃ φ : DualArtinGroup cs t ≃* Multiplicative ℤ,
      ∀ r, φ (DualArtinGroup.of cs t r) = Multiplicative.ofAdd 1 := by
  obtain ⟨φ, hφ⟩ := exists_degree cs t
  let g : IntervalReflection cs t := ⟨t, ht, self_mem_reflectionInterval cs t⟩
  have hg : ∀ r : IntervalReflection cs t, r = g := fun r => by
    rcases (mem_interval_reflection cs ht r.1).1 r.2.2 with h | h
    · exact absurd (CoxeterIntervalSanity.reflectionLength_of_isReflection cs r.2.1) (by simp [h])
    · exact Subtype.ext h
  refine ⟨MonoidHom.toMulEquiv φ (zpowersHom _ (DualArtinGroup.of cs t g)) (hom_eq cs fun r => ?_)
    (MonoidHom.ext_mint ?_), hφ⟩
  · rw [MonoidHom.comp_apply, hφ, hg r]
    simp [zpowersHom_apply]
  · simp [zpowersHom_apply, hφ]

/-- The reflections below `w` satisfy the dual braid relation `[a] [b] = [a b a] [a]` whenever
`a b` is an element of length two of the interval. -/
theorem of_mul_conj (w : W) (a b c : IntervalReflection cs w) (hc : c.1 = a.1 * b.1 * a.1)
    (hab : a.1 * b.1 ∈ reflectionInterval cs w)
    (hlen : reflectionLength cs (a.1 * b.1) = 2) :
    DualArtinGroup.of cs w a * DualArtinGroup.of cs w b =
      DualArtinGroup.of cs w c * DualArtinGroup.of cs w a := by
  have hv : intervalWordProd cs [a, b] = a.1 * b.1 := by simp [intervalWordProd]
  have hv' : intervalWordProd cs [c, a] = a.1 * b.1 := by
    simp [intervalWordProd, hc, mul_assoc, a.2.1.mul_self]
  have := DualArtinGroup.prod_of_eq cs (l := [a, b]) (l' := [c, a]) (hv.trans hv'.symm)
    (hv ▸ hab) (by rw [hv, hlen]; rfl) rfl
  simpa using this

/-- Below the square of a Coxeter element of the infinite dihedral group also two factorisations
whose reflections have indices of different parity are identified, which moving one reflection
past the other never does. -/
theorem of_mul_of_parity (g : ZMod 0 → IntervalReflection infiniteDihedral (r (2 : ZMod 0)))
    (hg : ∀ i, (g i).1 = sr i) :
    DualArtinGroup.of infiniteDihedral _ (g 0) * DualArtinGroup.of infiniteDihedral _ (g 2) =
      DualArtinGroup.of infiniteDihedral _ (g 1) * DualArtinGroup.of infiniteDihedral _ (g 3) := by
  have hv : ∀ i j : ZMod 0, j - i = 2 → intervalWordProd infiniteDihedral [g i, g j] = r 2 :=
    fun i j h => by simp [intervalWordProd, hg, h]
  have := DualArtinGroup.prod_of_eq infiniteDihedral (l := [g 0, g 2]) (l' := [g 1, g 3])
    ((hv 0 2 (by decide)).trans (hv 1 3 (by decide)).symm)
    (by rw [hv 0 2 (by decide)]; exact self_mem_reflectionInterval _ _)
    (by rw [hv 0 2 (by decide), reflectionLength_r (by decide)]; rfl) rfl
  simpa using this

/-- The generators that the last test takes exist: every reflection lies below `r 2`. -/
theorem exists_gen_of_parity :
    ∃ g : ZMod 0 → IntervalReflection infiniteDihedral (r (2 : ZMod 0)), ∀ i, (g i).1 = sr i :=
  ⟨fun i => ⟨sr i, (CoxeterIntervalSanity.isReflection_iff _).2 ⟨i, rfl⟩, by
    rw [mem_reflectionInterval, inv_sr, sr_mul_r, reflectionLength_sr, reflectionLength_sr,
      reflectionLength_r (by decide)]⟩, fun _ => rfl⟩

/-- For a bond of four the two pairs of commuting reflections give the same element below the
square of a Coxeter element, although moving one reflection past the other never leads from one
pair to the other. -/
theorem of_mul_eq_bond_four (i j : B) (hm : M i j = 4) {w : W}
    (hw : w = cs.simple i * cs.simple j * (cs.simple i * cs.simple j))
    (hlen : reflectionLength cs w = 2) (a b c d : IntervalReflection cs w)
    (ha : a.1 = cs.simple i) (hb : b.1 = cs.simple j * cs.simple i * cs.simple j)
    (hc : c.1 = cs.simple j) (hd : d.1 = cs.simple i * cs.simple j * cs.simple i) :
    DualArtinGroup.of cs w a * DualArtinGroup.of cs w b =
      DualArtinGroup.of cs w c * DualArtinGroup.of cs w d := by
  have h4 := cs.simple_mul_simple_pow i j
  rw [hm, show 4 = 2 + 2 from rfl, pow_add, pow_two] at h4
  have hflip := eq_inv_of_mul_eq_one_left h4
  simp only [mul_inv_rev, cs.inv_simple] at hflip
  have hab : a.1 * b.1 = w := by rw [ha, hb, hw]; simp [mul_assoc]
  have hcd : c.1 * d.1 = w := by rw [hc, hd, hw, hflip]; simp [mul_assoc]
  have hv : intervalWordProd cs [a, b] = w := by simpa [intervalWordProd] using hab
  have hv' : intervalWordProd cs [c, d] = w := by simpa [intervalWordProd] using hcd
  have := DualArtinGroup.prod_of_eq cs (l := [a, b]) (l' := [c, d]) (hv.trans hv'.symm)
    (by rw [hv]; exact self_mem_reflectionInterval cs w) (by rw [hv, hlen]; rfl) rfl
  simpa using this

/-- For a bond of three the generators of two simple reflections satisfy the braid relation of
length three in the dual Artin group of their product, as in the Artin group. -/
theorem braid_three (i j : B) (hm : M i j = 3)
    (a b : IntervalReflection cs (cs.simple i * cs.simple j))
    (ha : a.1 = cs.simple i) (hb : b.1 = cs.simple j)
    (hlen : reflectionLength cs (cs.simple i * cs.simple j) = 2) :
    DualArtinGroup.of cs _ a * DualArtinGroup.of cs _ b * DualArtinGroup.of cs _ a =
      DualArtinGroup.of cs _ b * DualArtinGroup.of cs _ a * DualArtinGroup.of cs _ b := by
  have hs : ∀ k, cs.simple k * cs.simple k = 1 := cs.simple_mul_simple_self
  have h3 := cs.simple_mul_simple_pow i j
  rw [hm, pow_succ, pow_two] at h3
  have hc : cs.IsReflection (cs.simple i * cs.simple j * cs.simple i) := by
    simpa using (cs.isReflection_simple j).conj (cs.simple i)
  have hcmem : cs.simple i * cs.simple j * cs.simple i ∈
      reflectionInterval cs (cs.simple i * cs.simple j) := by
    have e : (cs.simple i * cs.simple j * cs.simple i)⁻¹ * (cs.simple i * cs.simple j) =
        cs.simple i := by simp [mul_assoc]
    rw [mem_reflectionInterval, e, hlen,
      CoxeterIntervalSanity.reflectionLength_of_isReflection cs hc,
      CoxeterIntervalSanity.reflectionLength_of_isReflection cs (cs.isReflection_simple i)]
  let c : IntervalReflection cs (cs.simple i * cs.simple j) := ⟨_, hc, hcmem⟩
  have hflip : cs.simple j = cs.simple i * cs.simple j * cs.simple i *
      (cs.simple i * (cs.simple i * cs.simple j * cs.simple i)) := by
    have := eq_inv_of_mul_eq_one_left h3
    simp only [mul_inv_rev, cs.inv_simple] at this
    calc cs.simple j = cs.simple j * cs.simple i * cs.simple i := by rw [mul_assoc, hs, mul_one]
      _ = cs.simple i * cs.simple j * (cs.simple i * cs.simple j) * cs.simple i := by rw [this]
      _ = _ := by simp [mul_assoc]
  have h₁ := of_mul_conj cs _ a b c (by rw [ha, hb])
    (by rw [ha, hb]; exact self_mem_reflectionInterval cs _) (by rw [ha, hb, hlen])
  have hca : c.1 * a.1 = cs.simple i * cs.simple j := by simp [c, ha, mul_assoc, hs]
  have h₂ := of_mul_conj cs _ c a b (by rw [hb, mul_assoc, ha]; exact hflip)
    (by rw [hca]; exact self_mem_reflectionInterval cs _) (by rw [hca, hlen])
  rw [h₁, h₂, mul_assoc, ← h₁, ← mul_assoc]

/-- The reflection `sr i` of the infinite dihedral group, as a generator below `r 1`. -/
def reflectionGen (i : ZMod 0) : IntervalReflection infiniteDihedral (r 1) :=
  ⟨sr i, (CoxeterIntervalSanity.isReflection_iff _).2 ⟨i, rfl⟩,
    (mem_interval_infiniteDihedral _).2 (Or.inr (Or.inr ⟨i, rfl⟩))⟩

theorem exists_eq_reflectionGen (g : IntervalReflection infiniteDihedral (r 1)) :
    ∃ i, g = reflectionGen i :=
  let ⟨i, hi⟩ := (CoxeterIntervalSanity.isReflection_iff _).1 g.2.1
  ⟨i, Subtype.ext hi⟩

/-- Neighbouring reflections multiply to the Coxeter element, so their products are one element
of the dual Artin group. -/
theorem of_mul_of_succ (i j : ZMod 0) :
    DualArtinGroup.of infiniteDihedral _ (reflectionGen i) *
        DualArtinGroup.of infiniteDihedral _ (reflectionGen (i + 1)) =
      DualArtinGroup.of infiniteDihedral _ (reflectionGen j) *
        DualArtinGroup.of infiniteDihedral _ (reflectionGen (j + 1)) := by
  have h : ∀ k : ZMod 0, intervalWordProd infiniteDihedral
      [reflectionGen k, reflectionGen (k + 1)] = r 1 := fun k => by
    simp [intervalWordProd, reflectionGen]
  have := DualArtinGroup.prod_of_eq infiniteDihedral
    (l := [reflectionGen i, reflectionGen (i + 1)]) (l' := [reflectionGen j, reflectionGen (j + 1)])
    ((h i).trans (h j).symm) (by rw [h]; exact self_mem_reflectionInterval _ _)
    (by rw [h, reflectionLength_r (by decide)]; rfl) rfl
  simpa using this

/-- The two simple generators do not commute. -/
theorem of_simple_not_commute :
    DualArtinGroup.of infiniteDihedral _ (reflectionGen 0) *
        DualArtinGroup.of infiniteDihedral _ (reflectionGen 1) ≠
      DualArtinGroup.of infiniteDihedral _ (reflectionGen 1) *
        DualArtinGroup.of infiniteDihedral _ (reflectionGen 0) := by
  obtain ⟨φ, hφ⟩ := exists_hom_to_coxeterGroup infiniteDihedral (r (1 : ZMod 0))
  intro h
  have := congrArg φ h
  simp [hφ, reflectionGen] at this

/-- The index of a reflection of the infinite dihedral group. -/
def index (g : IntervalReflection infiniteDihedral (r (1 : ZMod 0))) : ZMod 0 :=
  match g.1 with
  | .r _ => 0
  | .sr i => i

/-- For the two free generators `x`, `y` the element `x y`, the image of the Coxeter element. -/
def delta : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1

/-- The image of the reflection `sr i` in the free group: the conjugate of `x` or of `y` by a
power of `x y`. -/
def freeImage (i : ZMod 0) : FreeGroup (Fin 2) :=
  if Even (toInt i) then delta ^ (-(toInt i / 2)) * FreeGroup.of 0 * delta ^ (toInt i / 2)
  else delta ^ (-(toInt i / 2)) * FreeGroup.of 1 * delta ^ (toInt i / 2)

theorem freeImage_mul_succ (i : ZMod 0) : freeImage i * freeImage (i + 1) = delta := by
  have hi : toInt (i + 1) = toInt i + 1 := rfl
  have hxy : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 = delta := rfl
  have hyx : FreeGroup.of (1 : Fin 2) * delta⁻¹ * FreeGroup.of 0 = 1 := by
    rw [delta]
    group
  rcases Int.even_or_odd' (toInt i) with ⟨k, hk | hk⟩
  · rw [freeImage, freeImage, hi, hk, if_pos (even_two_mul k),
      if_neg (by simp), show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
    generalize FreeGroup.of (0 : Fin 2) = x, FreeGroup.of (1 : Fin 2) = y at hxy
    rw [show delta ^ (-k) * x * delta ^ k * (delta ^ (-k) * y * delta ^ k) =
      delta ^ (-k) * (x * y) * delta ^ k by group, hxy]
    group
  · rw [freeImage, freeImage, hi, hk, if_neg (by simp),
      if_pos ⟨k + 1, by ring⟩, show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    generalize FreeGroup.of (0 : Fin 2) = x, FreeGroup.of (1 : Fin 2) = y at hyx
    rw [show delta ^ (-k) * y * delta ^ k * (delta ^ (-(k + 1)) * x * delta ^ (k + 1)) =
      delta ^ (-k) * (y * delta⁻¹ * x) * delta ^ (k + 1) by group, hyx]
    group

/-- In the infinite dihedral group the dual Artin group of a Coxeter element is free on the
generators of the two simple reflections. -/
theorem freeGroup_equiv :
    ∃ φ : FreeGroup (Fin 2) ≃* DualArtinGroup infiniteDihedral (r (1 : ZMod 0)),
      ∀ j : Fin 2, φ (FreeGroup.of j) =
        DualArtinGroup.of infiniteDihedral _ (reflectionGen ((j : ℕ) : ZMod 0)) := by
  obtain ⟨ψ, hψ⟩ := exists_hom infiniteDihedral (w := r (1 : ZMod 0))
    (fun g => freeImage (index g)) (by
    intro l l' hprod hmem hlen hlen'
    rcases (mem_interval_infiniteDihedral _).1 hmem with h | h | ⟨i, h⟩
    · rw [h, reflectionLength_one] at hlen
      rw [List.eq_nil_of_length_eq_zero hlen.symm,
        List.eq_nil_of_length_eq_zero (hlen'.trans hlen.symm)]
    · have h2 : l.length = 2 := by rw [← hlen, h, reflectionLength_r (by decide)]
      have key : ∀ m : List (IntervalReflection infiniteDihedral (r (1 : ZMod 0))),
          m.length = 2 → intervalWordProd infiniteDihedral m = r 1 →
            (m.map fun g => freeImage (index g)).prod = delta := by
        intro m hm hm'
        obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hm
        obtain ⟨p, rfl⟩ := exists_eq_reflectionGen a
        obtain ⟨q, rfl⟩ := exists_eq_reflectionGen b
        have : q - p = 1 := by simpa [intervalWordProd, reflectionGen] using hm'
        obtain rfl : q = p + 1 := (sub_eq_iff_eq_add.1 this).trans (add_comm 1 p)
        simpa [index, reflectionGen] using freeImage_mul_succ p
      rw [key l h2 h, key l' (hlen'.trans h2) (hprod.symm.trans h)]
    · have h1 : l.length = 1 := by rw [← hlen, h, reflectionLength_sr]
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (hlen'.trans h1)
      have : a = b := Subtype.ext (by simpa [intervalWordProd] using hprod)
      rw [this])
  let θ : FreeGroup (Fin 2) →* DualArtinGroup infiniteDihedral (r (1 : ZMod 0)) :=
    FreeGroup.lift fun j => DualArtinGroup.of infiniteDihedral _ (reflectionGen ((j : ℕ) : ZMod 0))
  have hψ' : ∀ i, ψ (DualArtinGroup.of infiniteDihedral _ (reflectionGen i)) = freeImage i :=
    fun i => hψ (reflectionGen i)
  have hθ : ∀ j, θ (FreeGroup.of j) =
      DualArtinGroup.of infiniteDihedral _ (reflectionGen ((j : ℕ) : ZMod 0)) :=
    fun j => FreeGroup.lift_apply_of
  have hstep : ∀ i, θ (freeImage i) * θ (freeImage (i + 1)) = θ delta := fun i => by
    rw [← map_mul, freeImage_mul_succ]
  have hzero : θ (freeImage 0) = DualArtinGroup.of infiniteDihedral _ (reflectionGen 0) := by
    simp [freeImage, hθ]
  have hdelta : θ delta = DualArtinGroup.of infiniteDihedral _ (reflectionGen 0) *
      DualArtinGroup.of infiniteDihedral _ (reflectionGen (0 + 1)) := by
    simp [delta, hθ]
  have hind : ∀ i, θ (freeImage i) = DualArtinGroup.of infiniteDihedral _ (reflectionGen i) := by
    intro i
    induction i using Int.induction_on with
    | zero => exact hzero
    | succ k ih =>
      have h := (hstep (k : ℤ)).trans (hdelta.trans (of_mul_of_succ 0 (k : ℤ)))
      rw [ih] at h
      exact mul_left_cancel h
    | pred k ih =>
      have key : ∀ z : ZMod 0, θ (freeImage (z - 1)) * θ (freeImage z) =
          DualArtinGroup.of infiniteDihedral _ (reflectionGen (z - 1)) *
            DualArtinGroup.of infiniteDihedral _ (reflectionGen z) := fun z => by
        simpa using (hstep (z - 1)).trans (hdelta.trans (of_mul_of_succ 0 (z - 1)))
      have h := key (-(k : ℤ) : ℤ)
      rw [ih] at h
      exact mul_right_cancel h
  refine ⟨MonoidHom.toMulEquiv θ ψ (FreeGroup.ext_hom _ _ fun j => ?_)
    (hom_eq _ fun g => ?_), hθ⟩
  · rw [MonoidHom.comp_apply, hθ, hψ']
    fin_cases j <;> simp [freeImage, toInt_one]
  · obtain ⟨i, rfl⟩ := exists_eq_reflectionGen g
    rw [MonoidHom.comp_apply, hψ', hind]
    rfl

/-- The labels of the edges of the Hasse diagram of `[1, w]` are the reflections of the
interval. -/
theorem isLabel_iff (w r : W) :
    (∃ u ∈ reflectionInterval cs w, u * r ∈ reflectionInterval cs w ∧ cs.IsReflection r ∧
        reflectionLength cs (u * r) = reflectionLength cs u + 1) ↔
      ∃ g : IntervalReflection cs w, g.1 = r := by
  refine Iff.trans ⟨fun ⟨u, _, hur, hr, hlen⟩ => ⟨hr, ?_⟩, fun ⟨hr, hmem⟩ =>
      ⟨1, one_mem_reflectionInterval cs w, by rwa [one_mul], hr, ?_⟩⟩
    (show cs.IsReflection r ∧ r ∈ reflectionInterval cs w ↔ _ from
      ⟨fun h => ⟨⟨r, h⟩, rfl⟩, fun ⟨g, hg⟩ => hg ▸ g.2⟩)
  · refine mem_reflectionInterval_of_mul cs (a := u) (c := 1) (by rwa [mul_one]) ?_
    rw [mul_one, hlen,
      CoxeterIntervalSanity.reflectionLength_of_isReflection cs hr,
      reflectionLength_one]
  · rw [one_mul, CoxeterIntervalSanity.reflectionLength_of_isReflection cs hr, reflectionLength_one]

/-- Two paths with the same ends in the Hasse diagram of `[1, w]` give one element of the dual
Artin group, wherever they begin. -/
theorem prod_eq_of_paths (w u : W) (p p' : List (IntervalReflection cs w))
    (h : intervalWordProd cs p = intervalWordProd cs p')
    (hend : u * intervalWordProd cs p ∈ reflectionInterval cs w)
    (hp : reflectionLength cs (u * intervalWordProd cs p) = reflectionLength cs u + p.length)
    (hp' : p'.length = p.length) :
    (p.map (DualArtinGroup.of cs w)).prod = (p'.map (DualArtinGroup.of cs w)).prod := by
  have hle : reflectionLength cs (intervalWordProd cs p) ≤ p.length :=
    (reflectionLength_prod_le cs fun t ht => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 ht
      exact r.2.1).trans_eq (List.length_map _)
  have hge := reflectionLength_mul_le cs u (intervalWordProd cs p)
  refine DualArtinGroup.prod_of_eq cs h ?_ (by omega) hp'
  refine mem_reflectionInterval_of_mul cs (a := u) (c := 1) (by rwa [mul_one]) ?_
  rw [mul_one, reflectionLength_one]
  omega

/-- Every loop of the Hasse diagram is trivial in the group: the labels have a potential. -/
theorem exists_potential (w : W) :
    ∃ P : W → DualArtinGroup cs w, P 1 = 1 ∧ ∀ u (r : IntervalReflection cs w),
      u * r.1 ∈ reflectionInterval cs w →
      reflectionLength cs (u * r.1) = reflectionLength cs u + 1 →
        P (u * r.1) = P u * DualArtinGroup.of cs w r := by
  classical
  let Q : W → List (IntervalReflection cs w) → Prop := fun u l =>
    intervalWordProd cs l = u ∧ l.length = reflectionLength cs u
  have hQ : ∀ u ∈ reflectionInterval cs w, ∃ l, Q u l := by
    intro u hu
    obtain ⟨L, hL, hLr, rfl⟩ := exists_minimal_reflection_word cs u
    have hin : ∀ t ∈ L, t ∈ reflectionInterval cs w := fun t ht => by
      obtain ⟨p, q, rfl⟩ := List.append_of_mem ht
      rw [List.prod_append, List.prod_cons, ← mul_assoc] at hu
      refine mem_reflectionInterval_of_mul cs hu ?_
      have h₁ := reflectionLength_prod_le cs (l := p) fun r hr => hLr r (by simp [hr])
      have h₂ := reflectionLength_prod_le cs (l := q) fun r hr => hLr r (by simp [hr])
      have h₃ := CoxeterIntervalSanity.reflectionLength_of_isReflection cs (hLr t (by simp))
      rw [List.prod_append, List.prod_cons, ← mul_assoc] at hL
      rw [← hL]
      simp
      omega
    exact ⟨L.pmap Subtype.mk fun t ht => ⟨hLr t ht, hin t ht⟩,
      by simp [intervalWordProd, List.map_pmap, List.pmap_eq_map], by simp [hL]⟩
  let P : W → DualArtinGroup cs w := fun u =>
    if h : ∃ l, Q u l then (h.choose.map (DualArtinGroup.of cs w)).prod else 1
  have hP : ∀ u ∈ reflectionInterval cs w, ∀ l, Q u l →
      P u = (l.map (DualArtinGroup.of cs w)).prod := by
    intro u hu l hl
    have h : ∃ l, Q u l := ⟨l, hl⟩
    simp only [P, dif_pos h]
    exact DualArtinGroup.prod_of_eq cs (h.choose_spec.1.trans hl.1.symm)
      (by rw [h.choose_spec.1]; exact hu) (by rw [h.choose_spec.1]; exact h.choose_spec.2.symm)
      (hl.2.trans h.choose_spec.2.symm)
  refine ⟨P, hP 1 (one_mem_reflectionInterval cs w) [] ⟨rfl, by simp⟩, fun u r hur hlen => ?_⟩
  have hu : u ∈ reflectionInterval cs w := by
    refine mem_reflectionInterval_of_mul cs (a := 1) (c := r.1) (by simpa using hur) ?_
    rw [one_mul, reflectionLength_one, hlen,
      CoxeterIntervalSanity.reflectionLength_of_isReflection cs r.2.1, zero_add]
  obtain ⟨l, hl⟩ := hQ u hu
  rw [hP u hu l hl, hP (u * r.1) hur (l ++ [r]) ⟨by simp [intervalWordProd, ← hl.1], by
    simp [hlen, hl.2]⟩]
  simp

/-- Conversely a labelling under which every loop of the Hasse diagram is trivial, that is one
with a potential, extends to the group. -/
theorem exists_hom_of_potential (w : W) {G : Type*} [Group G] (f : IntervalReflection cs w → G)
    (P : W → G) (h1 : P 1 = 1)
    (hP : ∀ u (r : IntervalReflection cs w), u * r.1 ∈ reflectionInterval cs w →
      reflectionLength cs (u * r.1) = reflectionLength cs u + 1 → P (u * r.1) = P u * f r) :
    ∃ φ : DualArtinGroup cs w →* G, ∀ r, φ (DualArtinGroup.of cs w r) = f r := by
  suffices key : ∀ l : List (IntervalReflection cs w),
      intervalWordProd cs l ∈ reflectionInterval cs w →
      reflectionLength cs (intervalWordProd cs l) = l.length →
        (l.map f).prod = P (intervalWordProd cs l) by
    refine exists_hom cs f fun l l' h hmem hlen hlen' => ?_
    rw [key l hmem hlen, key l' (h ▸ hmem) (h ▸ hlen.trans hlen'.symm), h]
  intro l
  induction l using List.reverseRecOn with
  | nil => simp [intervalWordProd, h1]
  | append_singleton l r ih =>
    intro hmem hlen
    have e : intervalWordProd cs (l ++ [r]) = intervalWordProd cs l * r.1 := by
      simp [intervalWordProd]
    rw [e] at hmem hlen ⊢
    simp only [List.length_append, List.length_singleton] at hlen
    have h₁ : reflectionLength cs (intervalWordProd cs l) ≤ l.length :=
      (reflectionLength_prod_le cs fun t ht => by
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 ht
        exact r.2.1).trans_eq (List.length_map _)
    have h₂ := reflectionLength_mul_le cs (intervalWordProd cs l) r.1
    have hr := CoxeterIntervalSanity.reflectionLength_of_isReflection cs r.2.1
    have hl : reflectionLength cs (intervalWordProd cs l) = l.length := by omega
    rw [hP _ r hmem (by omega), List.map_append, List.prod_append, ih ?_ hl]
    · simp
    · refine mem_reflectionInterval_of_mul cs (a := 1) (c := r.1) (by simpa using hmem) ?_
      rw [one_mul, reflectionLength_one, hlen, hl, hr, zero_add]

/-- Below a Coxeter element every simple reflection is among the generators. -/
theorem simple_mem_interval [Finite B] {w : W} (hw : IsCoxeterElement cs w) (i : B) :
    cs.simple i ∈ reflectionInterval cs w := by
  obtain ⟨l, hl, hmem, hprod⟩ := hw
  exact DualArtinGroup.simple_mem_reflectionInterval hl hprod (hmem i)

/-- A shortest reflection factorisation of a Coxeter element has as many letters as there are
simple reflections, Hurwitz moves lead from it to the simple reflections in their order, and its
letters are generators whose product in the dual Artin group is that of the simple reflections:
the image of the Coxeter element. -/
theorem factorisations_coxeterElement [Fintype B] {l : List B} (hl : l.Nodup)
    (hmem : ∀ i, i ∈ l) {L : List W} (hL : ∀ t ∈ L, cs.IsReflection t)
    (hp : L.prod = cs.wordProd l) (hlen : L.length = reflectionLength cs (cs.wordProd l)) :
    L.length = Fintype.card B ∧ Braid.HurwitzReach L (l.map cs.simple) ∧
      ∃ m : List (IntervalReflection cs (cs.wordProd l)), m.map Subtype.val = L ∧
        (m.map (DualArtinGroup.of cs (cs.wordProd l))).prod =
          (l.map fun i => DualArtinGroup.of cs (cs.wordProd l) ⟨cs.simple i,
            cs.isReflection_simple i, simple_mem_interval cs ⟨l, hl, hmem, rfl⟩ i⟩).prod := by
  refine ⟨hlen.trans (CoxeterIntervalSanity.reflectionLength_coxeterElement cs ⟨l, hl, hmem, rfl⟩),
    hurwitzReach_map_simple cs hl hL hp (hlen.trans (reflectionLength_wordProd cs hl)), ?_⟩
  have hin : ∀ t ∈ L, t ∈ reflectionInterval cs (cs.wordProd l) := fun t ht => by
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ht
    rw [List.prod_append, List.prod_cons, ← mul_assoc] at hp
    refine mem_reflectionInterval_of_mul cs (a := p.prod) (c := q.prod)
      (hp ▸ self_mem_reflectionInterval cs _) ?_
    have h₁ := reflectionLength_prod_le cs (l := p) fun r hr => hL r (by simp [hr])
    have h₂ := reflectionLength_prod_le cs (l := q) fun r hr => hL r (by simp [hr])
    have h₃ := CoxeterIntervalSanity.reflectionLength_of_isReflection cs (hL t (by simp))
    rw [hp, ← hlen]
    simp
    omega
  let g : B → IntervalReflection cs (cs.wordProd l) := fun i => ⟨cs.simple i,
    cs.isReflection_simple i, simple_mem_interval cs ⟨l, hl, hmem, rfl⟩ i⟩
  let m : List (IntervalReflection cs (cs.wordProd l)) :=
    L.pmap Subtype.mk fun t ht => ⟨hL t ht, hin t ht⟩
  have hm : m.map Subtype.val = L := by simp [m, List.map_pmap, List.pmap_eq_map]
  have hv : intervalWordProd cs m = cs.wordProd l := by rw [intervalWordProd, hm, hp]
  have hv' : intervalWordProd cs (l.map g) = cs.wordProd l := by
    simp [intervalWordProd, g, CoxeterSystem.wordProd, List.map_map, Function.comp_def]
  refine ⟨m, hm, ?_⟩
  rw [DualArtinGroup.prod_of_eq cs (l' := l.map g) (hv.trans hv'.symm)
    (by rw [hv]; exact self_mem_reflectionInterval cs _)
    (by rw [hv, ← hlen, ← List.length_map Subtype.val (as := m), hm])
    (by rw [List.length_map, ← List.length_map Subtype.val (as := m), hm, hlen,
      reflectionLength_wordProd cs hl]), List.map_map]
  rfl

/-- Below a Coxeter element the generators of the simple reflections satisfy every braid relation
of the Coxeter matrix, so that there is a natural map from the Artin group, and it is
surjective. -/
theorem braidRelations_natural_map [Finite B] {w : W} (hw : IsCoxeterElement cs w) :
    (M.BraidRelationsHold fun i => DualArtinGroup.of cs w
        ⟨cs.simple i, cs.isReflection_simple i, simple_mem_interval cs hw i⟩) ∧
      ∃ φ : M.BraidGroup →* DualArtinGroup cs w,
        (∀ i, φ (M.braidGenerator i) = DualArtinGroup.of cs w
          ⟨cs.simple i, cs.isReflection_simple i, simple_mem_interval cs hw i⟩) ∧
        Function.Surjective φ := by
  obtain ⟨l, hl, hmem, hprod⟩ := id hw
  obtain ⟨φ, hφ, hsurj⟩ := DualArtinGroup.exists_braidGroupHom_surjective hl hprod hmem
  refine ⟨fun i j => ?_, φ, hφ, hsurj⟩
  have hgen : ((CoxeterSystem.braidWord M i j).map M.braidGenerator).prod =
      ((CoxeterSystem.braidWord M j i).map M.braidGenerator).prod := by
    have := PresentedGroup.one_of_mem (rels := M.braidRelationsSet) ⟨(i, j), rfl⟩
    simp only [Function.uncurry, CoxeterMatrix.braidRelation, map_mul, map_inv, map_list_prod,
      List.map_map, mul_inv_eq_one] at this
    exact this
  have := congrArg φ hgen
  simpa only [map_list_prod, List.map_map, Function.comp_def, hφ] using this

/-- Below an element `w` of length two with `χ w = -1` for a sign `χ`, pairs of reflections with
different numbers of signs `-1` stay different, also when they have the same product outside the
interval. -/
theorem of_mul_ne_of_sign {w : W} (hw : reflectionLength cs w = 2) (χ : W →* ℤˣ)
    (hχw : χ w = -1) (a b c d : IntervalReflection cs w) (ha : χ a.1 = -1) (hb : χ b.1 = -1)
    (hc : χ c.1 = 1) :
    DualArtinGroup.of cs w a * DualArtinGroup.of cs w b ≠
      DualArtinGroup.of cs w c * DualArtinGroup.of cs w d := by
  let v : IntervalReflection cs w → Multiplicative ℤ := fun x =>
    Multiplicative.ofAdd (if χ x.1 = -1 then 1 else 0)
  obtain ⟨φ, hφ⟩ := exists_hom cs v (w := w) fun l l' hp hm hl hl' => by
    have hm' := (mem_reflectionInterval cs).1 hm
    rw [hl, hw] at hm'
    match l, l', hl' with
    | [], [], _ => rfl
    | [x], [y], _ => rw [Subtype.ext (by simpa [intervalWordProd] using hp : x.1 = y.1)]
    | [x, y], [x', y'], _ =>
      have key : ∀ p q : IntervalReflection cs w, p.1 * q.1 = w →
          v p * v q = Multiplicative.ofAdd 1 := by
        intro p q e
        have e' : χ p.1 * χ q.1 = -1 := by rw [← map_mul, e, hχw]
        rcases Int.units_eq_one_or (χ p.1) with hu | hu <;> rw [hu] at e' <;> simp_all [v]
      have he : x.1 * y.1 = w := by
        have := eq_one_of_reflectionLength_eq_zero cs
          (u := (intervalWordProd cs [x, y])⁻¹ * w) (by simp at hm'; omega)
        simpa [intervalWordProd] using inv_mul_eq_one.1 this
      have he' : x'.1 * y'.1 = w := Eq.trans (by simpa [intervalWordProd] using hp.symm) he
      simpa using (key x y he).trans (key x' y' he').symm
    | x :: y :: z :: l, _, _ =>
      simp at hm'
      omega
  intro h
  have := congrArg φ h
  simp only [map_mul, hφ, v, ha, hb, hc, if_true, ← ofAdd_add] at this
  have := Multiplicative.ofAdd.injective this
  split_ifs at this with h1 <;> first | omega | exact absurd h1 (by decide)

/-- The Coxeter matrix of the dihedral group of order eight. -/
def bondFour : CoxeterMatrix (Fin 2) where
  M := !![1, 4; 4, 1]
  isSymm := by decide
  diagonal := by decide
  off_diagonal i i' h := by fin_cases i <;> fin_cases i' <;> simp_all

/-- Reflections that commute in the Coxeter group, with product outside the interval, need not
commute in the dual Artin group: for a bond of four `s` and `t s t` commute, their generators
below `s t` do not. -/
theorem of_not_commute_bondFour
    (a b : IntervalReflection bondFour.toCoxeterSystem
      (bondFour.simple 0 * bondFour.simple 1))
    (ha : a.1 = bondFour.simple 0)
    (hb : b.1 = bondFour.simple 1 * bondFour.simple 0 * bondFour.simple 1) :
    DualArtinGroup.of bondFour.toCoxeterSystem _ a * DualArtinGroup.of _ _ b ≠
      DualArtinGroup.of bondFour.toCoxeterSystem _ b * DualArtinGroup.of _ _ a := by
  let cs := bondFour.toCoxeterSystem
  let w := bondFour.simple 0 * bondFour.simple 1
  have hl : bondFour.IsLiftable fun i : Fin 2 => sr ((i : ℕ) : ZMod 4) := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  let ψ : bondFour.Group →* DihedralGroup 4 := cs.lift ⟨_, hl⟩
  have hψ : ∀ j, ψ (cs.simple j) = sr ((j : ℕ) : ZMod 4) := cs.lift_apply_simple hl
  have hw : ψ w = r 1 := by
    show ψ (cs.simple 0 * cs.simple 1) = r 1
    rw [map_mul, hψ, hψ]
    decide
  have hrefl : ∀ p : IntervalReflection cs w, ∃ i, ψ p.1 = sr i := fun p => by
    obtain ⟨u, j, hu⟩ := p.2.1
    rw [hu, map_mul, map_mul, map_inv, hψ]
    rcases ψ u with i | i <;> simp
  let g : ZMod 4 → Equiv.Perm (Fin 3) := ![Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
    Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2]
  let idx : DihedralGroup 4 → ZMod 4 := fun x => match x with
    | .r _ => 0
    | .sr i => i
  have key : ∀ p q : IntervalReflection cs w, p.1 * q.1 = w →
      g (idx (ψ p.1)) * g (idx (ψ q.1)) = Equiv.swap 0 1 := fun p q e => by
    obtain ⟨i, hi⟩ := hrefl p
    obtain ⟨j, hj⟩ := hrefl q
    have e' := congrArg ψ e
    rw [map_mul, hi, hj, hw] at e'
    simp only [hi, hj, idx, g]
    revert e'
    clear hi hj
    revert i j
    decide
  have hlen : reflectionLength cs w ≤ 2 := by
    have := reflectionLength_prod_le cs (l := [cs.simple 0, cs.simple 1])
      (by simp [cs.isReflection_simple])
    simpa [w, cs] using this
  obtain ⟨φ, hφ⟩ := exists_hom cs (w := w) (fun p => g (idx (ψ p.1))) fun l l' hp hm hk hl' => by
    have hm' := (mem_reflectionInterval cs).1 hm
    rw [hk] at hm'
    match l, l', hl' with
    | [], [], _ => rfl
    | [x], [y], _ => rw [Subtype.ext (by simpa [intervalWordProd] using hp : x.1 = y.1)]
    | [x, y], [x', y'], _ =>
      have he : x.1 * y.1 = w := by
        have := eq_one_of_reflectionLength_eq_zero cs
          (u := (intervalWordProd cs [x, y])⁻¹ * w) (by simp at hm'; omega)
        simpa [intervalWordProd] using inv_mul_eq_one.1 this
      have he' : x'.1 * y'.1 = w := Eq.trans (by simpa [intervalWordProd] using hp.symm) he
      simpa using (key x y he).trans (key x' y' he').symm
    | x :: y :: z :: l, _, _ =>
      simp at hm'
      omega
  intro h
  have := congrArg φ h
  rw [map_mul, map_mul, hφ, hφ, ha, hb] at this
  simp only [map_mul, show ψ (bondFour.simple 0) = sr ((0 : ℕ) : ZMod 4) from hψ 0,
    show ψ (bondFour.simple 1) = sr ((1 : ℕ) : ZMod 4) from hψ 1, sr_mul_sr, r_mul_sr, idx, g]
    at this
  revert this
  decide

/-- The two generators that the last test takes exist. -/
theorem exists_gen_bondFour :
    ∃ a b : IntervalReflection bondFour.toCoxeterSystem (bondFour.simple 0 * bondFour.simple 1),
    a.1 = bondFour.simple 0 ∧ b.1 = bondFour.simple 1 * bondFour.simple 0 * bondFour.simple 1 := by
  let cs := bondFour.toCoxeterSystem
  have hw : reflectionLength cs (cs.simple 0 * cs.simple 1) = 2 := by
    have h := reflectionLength_coxeterElement cs
      (w := cs.wordProd [0, 1]) ⟨[0, 1], by decide, by decide, rfl⟩
    simpa [CoxeterSystem.wordProd] using h
  have ha : cs.simple 0 ∈ reflectionInterval cs (cs.simple 0 * cs.simple 1) := by
    rw [mem_reflectionInterval, hw, cs.inv_simple, cs.simple_mul_simple_cancel_left,
      CoxeterIntervalSanity.reflectionLength_of_isReflection cs (cs.isReflection_simple 0),
      CoxeterIntervalSanity.reflectionLength_of_isReflection cs (cs.isReflection_simple 1)]
  have hb' : cs.IsReflection (cs.simple 1 * cs.simple 0 * cs.simple 1) := by
    simpa using (cs.isReflection_simple 0).conj (cs.simple 1)
  have h4 := cs.simple_mul_simple_pow 0 1
  have he : (cs.simple 1 * cs.simple 0 * cs.simple 1)⁻¹ * (cs.simple 0 * cs.simple 1) =
      cs.simple 0 * cs.simple 1 * cs.simple 0 := by
    rw [show bondFour 0 1 = 2 + 2 from rfl, pow_add, pow_two] at h4
    have := eq_inv_of_mul_eq_one_left h4
    simp only [mul_inv_rev, cs.inv_simple, mul_assoc] at this ⊢
    calc _ = cs.simple 1 * (cs.simple 0 * (cs.simple 1 * (cs.simple 0 * cs.simple 1))) := by
          simp
      _ = _ := by
        have h2 := congrArg (fun x => x * cs.simple 1) this
        simp [mul_assoc] at h2
        exact h2.symm
  have hc : cs.IsReflection (cs.simple 0 * cs.simple 1 * cs.simple 0) := by
    simpa using (cs.isReflection_simple 1).conj (cs.simple 0)
  refine ⟨⟨cs.simple 0, cs.isReflection_simple 0, ha⟩, ⟨_, hb', ?_⟩, rfl, rfl⟩
  have : cs.simple 1 * cs.simple 0 * cs.simple 1 ∈
      reflectionInterval cs (cs.simple 0 * cs.simple 1) := by
    rw [mem_reflectionInterval, hw, he,
      CoxeterIntervalSanity.reflectionLength_of_isReflection cs hb',
      CoxeterIntervalSanity.reflectionLength_of_isReflection cs hc]
  exact this

end GarsideBaxter.DualArtinSanity
