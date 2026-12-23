import Canon.Lemmas.ComplementaryLemmas.LoopColimit.Levels

/-!
# Loops commute with the union

For a symmetric spectrum `T` of weak Hausdorff k-spaces whose structure maps are inclusions, the
levels `Eₙ` form a spectrum: `Eₙ → ΩEₙ₊₁`, `[γ] ↦ (s ↦ [γ(s, –)])`, is a homeomorphism for the
k-topology of the loop space, since a compact family of loops in a union is one in a stage.

## Main definitions

* `ComplementaryLemmas.LoopColimit.slice`: the loop `γ(s, –)` of a loop `γ` of one dimension more.
* `ComplementaryLemmas.LoopColimit.loopEquiv`: the bijection `Eₙ ≃ ΩEₙ₊₁`.
-/

open Topology OnePoint Set KTop

universe u

noncomputable section

namespace ComplementaryLemmas.LoopColimit

/-- The homeomorphism `S¹⁺ᵐ ≃ Sᵐ⁺¹` that keeps the order of the coordinates. -/
def castSphere (m : ℕ) : sphere (1 + m) ≃ₜ sphere (m + 1) :=
  (Homeomorph.piCongrLeft (Y := fun _ : Fin (m + 1) => ℝ)
    (finCongr (Nat.add_comm 1 m))).onePointCongr

/-- Juxtaposition of a point of the circle, as first coordinate, and a point of `Sᵐ`. -/
def consPt (m : ℕ) : C(sphere 1 × sphere m, sphere (m + 1)) :=
  (castSphere m : C(sphere (1 + m), sphere (m + 1))).comp (sphereSmash 1 m)

/-- Juxtaposition of a first coordinate and `∞`. -/
theorem consPt_infty_right (m : ℕ) (s : sphere 1) : consPt m (s, ∞) = ∞ := by
  cases s <;> rfl

/-- Juxtaposition of a first coordinate and a vector. -/
theorem consPt_coe (m : ℕ) (s : Fin 1 → ℝ) (w : Fin m → ℝ) :
    consPt m ((s : sphere 1), (w : sphere m)) =
      ((Fin.cons (s 0) w : Fin (m + 1) → ℝ) : sphere (m + 1)) := by
  refine congrArg OnePoint.some (funext fun i => ?_)
  change Fin.append s w (Fin.cast (Nat.add_comm m 1) i) = _
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Fin.append_left s w 0
  · rw [Fin.cons_succ, show Fin.cast (Nat.add_comm m 1) i.succ = Fin.natAdd 1 i from
      Fin.ext (Nat.add_comm _ _), Fin.append_right]

/-- Every point of `Sᵐ⁺¹` is a juxtaposition. -/
theorem surjective_consPt (m : ℕ) : Function.Surjective (consPt m) :=
  (castSphere m).surjective.comp (surjective_sphereSmash 1 m)

/-- A coordinate in front and a coordinate behind can be added in either order. -/
theorem consPt_sphereSmash (m : ℕ) (s t : sphere 1) (p : sphere m) :
    consPt (m + 1) (s, sphereSmash m 1 (p, t)) = sphereSmash (m + 1) 1 (consPt m (s, p), t) := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s =>
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p =>
      induction t using OnePoint.rec with
      | infty =>
        rw [sphereSmash_infty_right, sphereSmash_infty_right]
        rfl
      | coe t =>
        have h := consPt_coe (m + 1) s (Fin.append p t : Fin (m + 1) → ℝ)
        refine h.trans ?_
        rw [consPt_coe]
        refine congrArg OnePoint.some (funext fun i => ?_)
        change (Fin.cons (s 0) (Fin.append p t : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ) i =
          (Fin.append (Fin.cons (s 0) p : Fin (m + 1) → ℝ) t : Fin (m + 1 + 1) → ℝ) i
        refine Fin.addCases (m := m + 1) (n := 1) (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]
          refine Fin.cases rfl (fun i => ?_) i
          rw [Fin.cons_succ]
          exact (Fin.cons_succ (α := fun _ => ℝ) _ _ _).trans (Fin.append_left p t i)
        · rw [Fin.append_right, show (Fin.natAdd (m + 1) i : Fin (m + 1 + 1)) =
            (Fin.natAdd m i).succ from Fin.ext (Nat.add_right_comm m 1 i)]
          exact (Fin.cons_succ (α := fun _ => ℝ) _ _ _).trans (Fin.append_right p t i)

variable {T : SymmetricSpectrum.{u}} {n m k : ℕ}

/-- The loop `γ(s, –)` of a loop `γ` of one dimension more. -/
def slice (γ : Loops T (m + 1) k) (s : sphere 1) : Loops T m k :=
  ⟨γ.1.comp ⟨fun p => consPt m (s, p), (consPt m).continuous.comp
    (continuous_const.prodMk continuous_id)⟩, (congrArg γ.1 (consPt_infty_right m s)).trans γ.2⟩

/-- The values of the slice `γ(s, –)`. -/
theorem slice_apply (γ : Loops T (m + 1) k) (s : sphere 1) (p : sphere m) :
    (slice γ s).1 p = γ.1 (consPt m (s, p)) := rfl

/-- The slices of a continuous family of loops form a continuous family. -/
theorem continuous_slice {L : Type*} [TopologicalSpace L] {g : L → Loops T (m + 1) k}
    (hg : Continuous g) : Continuous fun q : L × sphere 1 => slice (g q.1) q.2 :=
  continuous_loops_iff.2 ((continuous_loops_iff.1 hg).comp
    ((continuous_fst.comp continuous_fst).prodMk ((consPt m).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

/-- The slice at `∞` is constant. -/
theorem slice_infty (γ : Loops T (m + 1) k) : slice γ ∞ = ⟨ContinuousMap.const _ (T.base k), rfl⟩ :=
  Subtype.ext (ContinuousMap.ext fun _ => γ.2)

/-- Slices of the suspension are suspensions of slices. -/
theorem slice_suspend (γ : Loops T (m + 1) k) (s : sphere 1) :
    slice (suspend γ) s = suspend (slice γ s) := by
  refine Subtype.ext (ContinuousMap.ext fun r => ?_)
  obtain ⟨⟨p, t⟩, rfl⟩ := surjective_sphereSmash m 1 r
  rw [suspend_sphereSmash, slice_apply, slice_apply, consPt_sphereSmash, suspend_sphereSmash]

/-- Loops with the same slices agree. -/
theorem slice_injective {γ δ : Loops T (m + 1) k} (h : ∀ s, slice γ s = slice δ s) : γ = δ := by
  refine Subtype.ext (ContinuousMap.ext fun r => ?_)
  obtain ⟨⟨s, p⟩, rfl⟩ := surjective_consPt m r
  rw [← slice_apply, ← slice_apply, h]

/-- The base point of the level `Eₙ`. -/
def levelBase (T : SymmetricSpectrum.{u}) (n : ℕ) : Level T n :=
  incl n 0 n rfl ⟨ContinuousMap.const _ (T.base n), rfl⟩

/-- The suspension of the constant loop is constant. -/
theorem suspend_const : suspend (⟨ContinuousMap.const _ (T.base k), rfl⟩ : Loops T m k) =
    ⟨ContinuousMap.const _ (T.base (k + 1)), rfl⟩ :=
  (eq_suspend fun _ => (T.σ_base k _).symm).symm

/-- Constant loops go to the base point. -/
theorem incl_const (h : n + m = k) :
    incl n m k h ⟨ContinuousMap.const _ (T.base k), rfl⟩ = levelBase T n := by
  induction m generalizing k with
  | zero =>
    subst h
    rfl
  | succ m ih =>
    obtain rfl : k = n + m + 1 := by omega
    rw [← suspend_const, incl_suspend rfl, ih]

/-- The loops in `Eₙ₊₁`. -/
abbrev LevelLoops (T : SymmetricSpectrum.{u}) (n : ℕ) : Type u :=
  ContinuousMap.BasedMap (∞ : sphere 1) (levelBase T (n + 1))

/-- The loop `s ↦ [γ(s, –)]` in `Eₙ₊₁`. -/
def loopOf (h : n + 1 + m = k) (γ : Loops T (m + 1) k) : LevelLoops T n :=
  ⟨⟨fun s => incl (n + 1) m k h (slice γ s), continuous_comp_of_compact (kContinuous_incl h)
    ((continuous_slice (L := PUnit.{1}) (g := fun _ => γ) continuous_const).comp
      (continuous_const.prodMk continuous_id : Continuous fun s => (PUnit.unit.{1}, s)))⟩,
    (congrArg _ (slice_infty γ)).trans (incl_const h)⟩

/-- The values of the loop `s ↦ [γ(s, –)]`. -/
theorem loopOf_apply (h : n + 1 + m = k) (γ : Loops T (m + 1) k) (s : sphere 1) :
    (loopOf h γ).1 s = incl (n + 1) m k h (slice γ s) := rfl

/-- The loop of a suspension. -/
theorem loopOf_suspend (h : n + 1 + m = k) (γ : Loops T (m + 1) k) :
    loopOf (n := n) (m := m + 1) (k := k + 1) (by omega) (suspend γ) = loopOf h γ := by
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  rw [loopOf_apply, loopOf_apply, slice_suspend, incl_suspend h]

/-- The loops `s ↦ [γ(s, –)]` depend continuously on `γ` in compact Hausdorff families. -/
theorem kContinuous_loopOf (h : n + 1 + m = k) :
    KContinuous.{u} (loopOf h : Loops T (m + 1) k → LevelLoops T n) := fun L f => by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  exact kContinuous_incl h (i := CompHaus.of (L × sphere 1))
    ⟨fun q => slice (f q.1) q.2, continuous_slice f.continuous⟩

variable (T n) in
/-- The map `Eₙ → ΩEₙ₊₁`, `[γ] ↦ (s ↦ [γ(s, –)])`. -/
def loopMap : C(Level T n, LevelLoops T n) :=
  (existsUnique_desc (n := n) (fun m k h γ => loopOf (by omega) (suspend γ))
    (fun m k h => (kContinuous_loopOf (T := T) (n := n) (m := m) (k := k + 1) (by omega)).comp
      kContinuous_suspend) fun m k h γ => loopOf_suspend (by omega) (suspend γ)).choose

/-- The map `Eₙ → ΩEₙ₊₁` splits off the first loop coordinate. -/
theorem loopMap_incl (h : n + (m + 1) = k) (γ : Loops T (m + 1) k) :
    loopMap T n (incl n (m + 1) k h γ) = loopOf (by omega) γ :=
  ((existsUnique_desc (n := n) (fun m k h γ => loopOf (by omega) (suspend γ))
    (fun m k h => (kContinuous_loopOf (T := T) (n := n) (m := m) (k := k + 1) (by omega)).comp
      kContinuous_suspend)
    fun m k h γ => loopOf_suspend (by omega) (suspend γ)).choose_spec.1 (m + 1) k h γ).trans
      (loopOf_suspend (by omega) γ)

section Inclusion

variable (hT : IsInclusion T)

include hT

/-- The map `Eₙ → ΩEₙ₊₁` is injective. -/
theorem loopMap_injective (n : ℕ) : Function.Injective (loopMap T n) := fun x y h => by
  have hu := isSeqUnion_level hT n
  obtain ⟨a, γ, rfl⟩ := hu.exists_eq x
  obtain ⟨b, δ, rfl⟩ := hu.exists_eq y
  obtain ⟨γ', hγ⟩ := hu.range_mono ((Nat.le_max_left a b).trans (Nat.le_succ _)) ⟨γ, rfl⟩
  obtain ⟨δ', hδ⟩ := hu.range_mono ((Nat.le_max_right a b).trans (Nat.le_succ _)) ⟨δ, rfl⟩
  change incl n _ _ rfl (fromK γ') = incl n _ _ rfl (fromK γ) at hγ
  change incl n _ _ rfl (fromK δ') = incl n _ _ rfl (fromK δ) at hδ
  rw [← hγ, ← hδ, loopMap_incl, loopMap_incl] at h
  have h' : fromK γ' = fromK δ' := slice_injective fun s =>
    incl_injective hT (by omega) (congrArg (fun φ : LevelLoops T n => φ.1 s) h)
  rw [← hγ, ← hδ, h']

/-- A continuous family of loops in `Eₙ₊₁` over a compact Hausdorff space comes from a continuous
family of points of `Eₙ`. -/
theorem exists_loopMap_eq {L : Type u} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    {g : L → LevelLoops T n} (hg : Continuous g) :
    ∃ f : L → Level T n, Continuous f ∧ ∀ l, loopMap T n (f l) = g l := by
  obtain ⟨m, h⟩ := exists_lift hT (L := L × sphere 1) (g := fun q => (g q.1).1 q.2)
    ((continuous_subtype_val.comp (hg.comp continuous_fst)).eval continuous_snd)
  obtain ⟨G, hG, hGg⟩ := h m le_rfl
  have hGc : Continuous fun q : L × (sphere 1 × sphere m) => (G (q.1, q.2.1)).1 q.2.2 :=
    (continuous_loops_iff.1 hG).comp ((continuous_fst.prodMk (continuous_fst.comp
      continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
  -- the loop at `∞` is constant
  have hG0 : ∀ l p, (G (l, ∞)).1 p = T.base (n + 1 + m) := fun l p => by
    have : G (l, ∞) = ⟨ContinuousMap.const _ (T.base (n + 1 + m)), rfl⟩ :=
      incl_injective hT (n := n + 1) rfl
        ((hGg (l, ∞)).trans ((g l).2.trans (incl_const (n := n + 1) rfl).symm))
    rw [this]
    rfl
  -- the family of loops of one dimension more
  have hq : IsQuotientMap (Prod.map id (consPt m) :
      L × (sphere 1 × sphere m) → L × sphere (m + 1)) :=
    (Continuous.isClosedMap (continuous_id.prodMap (consPt m).continuous)).isQuotientMap
      (continuous_id.prodMap (consPt m).continuous)
      (Function.surjective_id.prodMap (surjective_consPt m))
  have hfib : ∀ l (a b : sphere 1 × sphere m), consPt m a = consPt m b →
      (G (l, a.1)).1 a.2 = (G (l, b.1)).1 b.2 := by
    have hval : ∀ l (a : sphere 1 × sphere m), consPt m a = ∞ →
        (G (l, a.1)).1 a.2 = T.base (n + 1 + m) := by
      rintro l ⟨s, p⟩ ha
      induction s using OnePoint.rec with
      | infty => exact hG0 l p
      | coe s =>
        induction p using OnePoint.rec with
        | infty => exact (G _).2
        | coe p => exact absurd ((consPt_coe m s p).symm.trans ha) (coe_ne_infty _)
    rintro l ⟨s, p⟩ ⟨s', p'⟩ hab
    by_cases ha : consPt m (s, p) = ∞
    · rw [hval l _ ha, hval l _ (hab.symm.trans ha)]
    · induction s using OnePoint.rec with
      | infty => exact absurd rfl ha
      | coe s =>
        induction p using OnePoint.rec with
        | infty => exact absurd (consPt_infty_right m _) ha
        | coe p =>
          induction s' using OnePoint.rec with
          | infty => exact absurd hab ha
          | coe s' =>
            induction p' using OnePoint.rec with
            | infty => exact absurd (hab.trans (consPt_infty_right m _)) ha
            | coe p' =>
              rw [consPt_coe, consPt_coe] at hab
              have h' := coe_injective hab
              have hs : s = s' := funext fun i => by
                rw [Subsingleton.elim i 0]
                exact congrFun h' 0
              have hp : p = p' := funext fun i => congrFun h' i.succ
              rw [hs, hp]
  let H : L × sphere (m + 1) → T.X (n + 1 + m) := fun q =>
    (G (q.1, (Function.surjInv (surjective_consPt m) q.2).1)).1
      (Function.surjInv (surjective_consPt m) q.2).2
  have hH : ∀ l a, H (l, consPt m a) = (G (l, a.1)).1 a.2 := fun l a =>
    hfib l _ a (Function.surjInv_eq (surjective_consPt m) _)
  have hHc : Continuous H := hq.continuous_iff.2 (hGc.congr fun q => (hH q.1 q.2).symm)
  let f : L → Loops T (m + 1) (n + 1 + m) := fun l => ⟨⟨fun p => H (l, p), hHc.comp
    (continuous_const.prodMk continuous_id)⟩, (hH l (∞, ∞)).trans (G _).2⟩
  have hf : Continuous f := continuous_loops_iff.2 hHc
  refine ⟨fun l => incl n (m + 1) (n + 1 + m) (by omega) (f l),
    kContinuous_incl (by omega) (i := CompHaus.of L) ⟨f, hf⟩, fun l => ?_⟩
  rw [loopMap_incl]
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  rw [loopOf_apply]
  refine Eq.trans (congrArg _ (Subtype.ext (ContinuousMap.ext fun p => ?_))) (hGg (l, s))
  exact hH l (s, p)

/-- **The levels form a spectrum**: the bijection `Eₙ ≃ ΩEₙ₊₁`. -/
def loopEquiv (n : ℕ) : Level T n ≃ LevelLoops T n :=
  Equiv.ofBijective (loopMap T n) ⟨loopMap_injective hT n, fun φ => by
    obtain ⟨f, -, hf⟩ := exists_loopMap_eq hT (L := PUnit.{u + 1}) (g := fun _ => φ)
      continuous_const
    exact ⟨f PUnit.unit, hf PUnit.unit⟩⟩

/-- The bijection `Eₙ ≃ ΩEₙ₊₁` is continuous. -/
theorem continuous_loopEquiv (n : ℕ) : Continuous (loopEquiv hT n) :=
  (loopMap T n).continuous

/-- The inverse `ΩEₙ₊₁ → Eₙ` is continuous on compact Hausdorff families, so `Eₙ` is homeomorphic
to the loop space with its k-topology. -/
theorem kContinuous_loopEquiv_symm (n : ℕ) : KContinuous.{u} (loopEquiv hT n).symm := fun L g => by
  obtain ⟨f, hf, h⟩ := exists_loopMap_eq hT g.continuous
  exact hf.congr fun l => ((loopEquiv hT n).symm_apply_eq.2 (h l).symm).symm

end Inclusion

end ComplementaryLemmas.LoopColimit
