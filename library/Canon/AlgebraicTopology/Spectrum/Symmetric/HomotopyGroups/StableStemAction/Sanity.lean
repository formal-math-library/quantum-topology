import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups.StableStemAction
import Mathlib.Algebra.Category.Grp.FilteredColimits

open CategoryTheory Limits OnePoint SymmetricSpectrum MonoidalCategory

universe u

namespace SymmetricSpectrum.HomotopyGroups.Sanity

/-- Sign: for `f` at the odd level `n = 3` of `π̂_0 X` and `g ∈ πˢ_1`, `[f]·[g] = -[f·g]`
(`(-1)^{nl} = -1`, while `(-1)^{kl} = 1`). -/
theorem dot_sign_odd (X : SymmetricSpectrum.{u}) (A : X.StableStemAction)
    (p : GenLoop (Fin ((0 : ℤ).toNat + 1 + 2)) (X.X ((-(0 : ℤ)).toNat + 1 + 2)) (X.base _))
    (q : GenLoop (Fin ((1 : ℤ).toNat + 0 + 2)) (sphere ((-(1 : ℤ)).toNat + 0 + 2)) ∞)
    (r : GenLoop (Fin ((0 : ℤ).toNat + 1 + 2 + ((1 : ℤ).toNat + 0 + 2)))
      (X.X ((-(0 : ℤ)).toNat + 1 + 2 + ((-(1 : ℤ)).toNat + 0 + 2))) (X.base _))
    (hr : ∀ t, r t = iterStructureMap X.base X.σ _ _ (p fun i => t (Fin.castAdd _ i))
      (q fun i => t (Fin.natAdd _ i))) :
    A.dot 0 1 (colimit.ι (X.naiveLevels 0) 1 (Additive.ofMul ⟦p⟧))
        (colimit.ι (stableStemLevels 1) 0 (Additive.ofMul ⟦q⟧)) =
      -X.naiveClass (0 + 1) (d := (0 : ℤ).toNat + 1 + 2 + ((1 : ℤ).toNat + 0 + 2))
        (e := (-(0 : ℤ)).toNat + 1 + 2 + ((-(1 : ℤ)).toNat + 0 + 2)) (by omega) (by omega) ⟦r⟧ := by
  rw [A.dot_class 0 1 1 0 p q r hr]
  norm_num

/-- Sign: for `g ∈ πˢ_0` there is no sign, even when `f` and `g` sit at odd levels `n = m = 3`:
`[f]·[g] = [f·g]`. -/
theorem dot_sign_stem_zero (X : SymmetricSpectrum.{u}) (A : X.StableStemAction)
    (p : GenLoop (Fin ((-1 : ℤ).toNat + 0 + 2)) (X.X ((-(-1 : ℤ)).toNat + 0 + 2)) (X.base _))
    (q : GenLoop (Fin ((0 : ℤ).toNat + 1 + 2)) (sphere ((-(0 : ℤ)).toNat + 1 + 2)) ∞)
    (r : GenLoop (Fin ((-1 : ℤ).toNat + 0 + 2 + ((0 : ℤ).toNat + 1 + 2)))
      (X.X ((-(-1 : ℤ)).toNat + 0 + 2 + ((-(0 : ℤ)).toNat + 1 + 2))) (X.base _))
    (hr : ∀ t, r t = iterStructureMap X.base X.σ _ _ (p fun i => t (Fin.castAdd _ i))
      (q fun i => t (Fin.natAdd _ i))) :
    A.dot (-1) 0 (colimit.ι (X.naiveLevels (-1)) 0 (Additive.ofMul ⟦p⟧))
        (colimit.ι (stableStemLevels 0) 1 (Additive.ofMul ⟦q⟧)) =
      X.naiveClass (-1 + 0) (d := (-1 : ℤ).toNat + 0 + 2 + ((0 : ℤ).toNat + 1 + 2))
        (e := (-(-1 : ℤ)).toNat + 0 + 2 + ((-(0 : ℤ)).toNat + 1 + 2)) (by omega) (by omega)
        ⟦r⟧ := by
  rw [A.dot_class (-1) 0 0 1 p q r hr]
  norm_num

/-- The identity class of `π₂(S²)`, stage `0` of `πˢ_0`: the cube `(t₁, t₂) ↦ (c t₁, c t₂)`, i.e.
`Sᵐ` for `m = 2` read through `S¹ ∧ S¹ ≅ S²` (`sphereSmash 1 1`). -/
noncomputable def idCube :
    GenLoop (Fin ((0 : ℤ).toNat + 0 + 2)) (sphere ((-(0 : ℤ)).toNat + 0 + 2)) ∞ :=
  ⟨⟨fun t => sphereSmash 1 1 (circleCoord.1 (t 0), circleCoord.1 (t 1)),
    (sphereSmash 1 1).continuous.comp ((circleCoord.1.continuous.comp (continuous_apply 0)).prodMk
      (circleCoord.1.continuous.comp (continuous_apply 1)))⟩, fun t ⟨i, hi⟩ => by
    show sphereSmash 1 1 _ = ∞
    have hc : circleCoord.1 (t i) = ∞ := by
      rcases hi with h | h <;> simp only [h, circleCoord.2.1, circleCoord.2.2]
    fin_cases i
    · exact congrArg (fun a => sphereSmash 1 1 (a, circleCoord.1 (t 1))) hc
    · show sphereSmash 1 1 (circleCoord.1 (t 0), circleCoord.1 (t 1)) = ∞
      rw [show circleCoord.1 (t 1) = ∞ from hc]
      cases circleCoord.1 (t 0) <;> rfl⟩

/-- Helper for `dot_idCube`: `σ²(x, a ∧ b) = σ(σ(x, a), b)` through `S¹ ∧ S¹ ≅ S²`. -/
theorem iterStructureMap_sphereSmash (X : SymmetricSpectrum.{u}) {n : ℕ} (x : X.X n)
    (a b : sphere 1) :
    iterStructureMap X.base X.σ n (1 + 1) x (sphereSmash 1 1 (a, b)) =
      X.σ (n + 1) (X.σ n x a) b := by
  induction a using OnePoint.rec with
  | infty => show _ = X.σ (n + 1) (X.σ n x ∞) b; rw [X.σ_infty, X.σ_base]; rfl
  | coe a => induction b using OnePoint.rec with
    | infty => rw [X.σ_infty]; rfl
    | coe b =>
      show X.σ (n + 1) (X.σ n x _) _ = _
      congr 3 <;> funext i <;> fin_cases i <;> rfl

/-- Degenerate case (unit law): the identity class `[id_{S²}] ∈ πˢ_0` acts as the identity,
`x · [idCube] = x` in `π̂_{k+0} X = π̂_k X`. -/
theorem dot_idCube (X : SymmetricSpectrum.{u}) (A : X.StableStemAction) (k : ℤ)
    (x : X.naiveHomotopyGroup k) :
    A.dot k 0 x (colimit.ι (stableStemLevels 0) 0 (Additive.ofMul ⟦idCube⟧)) =
      (eqToHom (congrArg X.naiveHomotopyGroup (add_zero k).symm)).hom x := by
  have hk : ∀ (k' : ℤ) (h : k = k') {d e : ℕ} hd he hd' he'
      (y : HomotopyGroup (Fin d) (X.X e) (X.base e)),
      X.naiveClass k' hd' he' y = (eqToHom (congrArg X.naiveHomotopyGroup h)).hom
        (X.naiveClass k hd he y) := by
    rintro _ rfl; intros; rfl
  have hι : ∀ {F : ℕ ⥤ AddCommGrpCat.{u}} (m j' : ℕ) (hm : m = j') (a : F.obj m)
      (b : F.obj j'), HEq a b → colimit.ι F m a = colimit.ι F j' b := by
    rintro F m _ rfl a b h; cases h; rfl
  have hcls : ∀ (j' : ℕ) (y : HomotopyGroup (Fin (k.toNat + j' + 2))
      (X.X ((-k).toNat + j' + 2)) (X.base _)) hd he,
      X.naiveClass k hd he y = colimit.ι (X.naiveLevels k) j' (Additive.ofMul y) :=
    fun j' y hd he => hι _ _ (by omega) _ _ (cast_heq _ y)
  suffices h : AddCommGrpCat.ofHom ((A.dot k 0).flip
      (colimit.ι (stableStemLevels 0) 0 (Additive.ofMul ⟦idCube⟧))) =
      eqToHom (congrArg X.naiveHomotopyGroup (add_zero k).symm) from
    ConcreteCategory.congr_hom h x
  refine colimit.hom_ext fun j => AddCommGrpCat.ext fun y => ?_
  induction y using Quotient.ind with | _ p => ?_
  let r : GenLoop (Fin (k.toNat + j + 2 + ((0 : ℤ).toNat + 0 + 2)))
      (X.X ((-k).toNat + j + 2 + ((-(0 : ℤ)).toNat + 0 + 2))) (X.base _) :=
    stabilizationLoop X.base X.σ X.kcont_σ X.σ_base X.σ_infty
      (stabilizationLoop X.base X.σ X.kcont_σ X.σ_base X.σ_infty p)
  have hr : ∀ t, r t = iterStructureMap X.base X.σ _ _ (p fun i => t (Fin.castAdd _ i))
      (idCube fun i => t (Fin.natAdd _ i)) := fun t =>
    (iterStructureMap_sphereSmash X _ _ _).symm
  show A.dot k 0 (colimit.ι (X.naiveLevels k) j (Additive.ofMul ⟦p⟧)) _ = _
  rw [A.dot_class k 0 j 0 p idCube r hr]
  simp only [Int.natAbs_zero, mul_zero, pow_zero, one_smul]
  refine (hk _ (add_zero k).symm (by omega) (by omega) _ _ _).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm
  refine congrArg _ ((hcls (j + 2) ⟦r⟧ (by omega) (by omega)).trans ?_)
  refine Eq.trans ?_
    ((colimit.w_apply (X.naiveLevels k) (homOfLE (Nat.le_succ (j + 1))) _).trans
      (colimit.w_apply (X.naiveLevels k) (homOfLE (Nat.le_succ j)) _))
  refine congrArg _ ?_
  simp only [naiveLevels, naiveLevelsOf, Functor.ofSequence_map_homOfLE_succ]
  rfl

/-- Sign at a negative stem: for `f` at the odd level `n = 3` of `π̂_0 X` and `g ∈ πˢ_{-1}`,
`[f]·[g] = -[f·g]` (`(-1)^{nl} = (-1)^{-3} = -1`). Edge row: πˢ_{-1} = 0 (Schwede, Example 1.8),
so both sides vanish; the row checks only how the written exponent n·|l| reads at l < 0. -/
theorem dot_sign_neg_stem (X : SymmetricSpectrum.{u}) (A : X.StableStemAction)
    (p : GenLoop (Fin ((0 : ℤ).toNat + 1 + 2)) (X.X ((-(0 : ℤ)).toNat + 1 + 2)) (X.base _))
    (q : GenLoop (Fin ((-1 : ℤ).toNat + 0 + 2)) (sphere ((-(-1 : ℤ)).toNat + 0 + 2)) ∞)
    (r : GenLoop (Fin ((0 : ℤ).toNat + 1 + 2 + ((-1 : ℤ).toNat + 0 + 2)))
      (X.X ((-(0 : ℤ)).toNat + 1 + 2 + ((-(-1 : ℤ)).toNat + 0 + 2))) (X.base _))
    (hr : ∀ t, r t = iterStructureMap X.base X.σ _ _ (p fun i => t (Fin.castAdd _ i))
      (q fun i => t (Fin.natAdd _ i))) :
    A.dot 0 (-1) (colimit.ι (X.naiveLevels 0) 1 (Additive.ofMul ⟦p⟧))
        (colimit.ι (stableStemLevels (-1)) 0 (Additive.ofMul ⟦q⟧)) =
      -X.naiveClass (0 + -1) (d := (0 : ℤ).toNat + 1 + 2 + ((-1 : ℤ).toNat + 0 + 2))
        (e := (-(0 : ℤ)).toNat + 1 + 2 + ((-(-1 : ℤ)).toNat + 0 + 2)) (by omega) (by omega)
        ⟦r⟧ := by
  rw [A.dot_class 0 (-1) 1 0 p q r hr]
  norm_num

/-- `σᵐ(*, a) = *`. -/
theorem iterStructureMap_base (X : SymmetricSpectrum.{u}) (n : ℕ) :
    ∀ (m : ℕ) (a : sphere m), iterStructureMap X.base X.σ n m (X.base n) a = X.base (n + m)
  | 0, a => by induction a using OnePoint.rec <;> rfl
  | m + 1, a => by
    induction a using OnePoint.rec with
    | infty => rfl
    | coe v =>
      show X.σ (n + m) (iterStructureMap X.base X.σ n m (X.base n) _) _ = _
      rw [SymmetricSpectrum.HomotopyGroups.Sanity.iterStructureMap_base X n m]
      exact X.σ_base _ _

/-- `σᵐ(x, ∞) = *`. -/
theorem iterStructureMap_infty (X : SymmetricSpectrum.{u}) (n m : ℕ) (x : X.X n) :
    iterStructureMap X.base X.σ n m x ∞ = X.base (n + m) := by
  cases m <;> rfl

/-- `σᵐ⁺¹(x, a ∧ b) = σ(σᵐ(x, a), b)` through `Sᵐ ∧ S¹ ≅ Sᵐ⁺¹`. -/
theorem iterStructureMap_sphereSmash_succ (X : SymmetricSpectrum.{u}) (n m : ℕ) (x : X.X n)
    (a : sphere m) (b : sphere 1) :
    iterStructureMap X.base X.σ n (m + 1) x (sphereSmash m 1 (a, b)) =
      X.σ (n + m) (iterStructureMap X.base X.σ n m x a) b := by
  induction a using OnePoint.rec with
  | infty =>
    show X.base (n + m + 1) = _
    rw [SymmetricSpectrum.HomotopyGroups.Sanity.iterStructureMap_infty, X.σ_base]
  | coe a => induction b using OnePoint.rec with
    | infty => rw [X.σ_infty]; rfl
    | coe b =>
      show X.σ (n + m) (iterStructureMap X.base X.σ n m x _) _ = _
      congr 3
      · funext i; exact Fin.append_left a b i
      · funext i; fin_cases i; exact Fin.append_right a b 0

/-- `Sᵐ × S¹ → Sᵐ⁺¹` is onto. -/
theorem sphereSmash_surjective (m : ℕ) : Function.Surjective (sphereSmash m 1) := by
  intro v
  induction v using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe v =>
    refine ⟨((Fin.init v : Fin m → ℝ), ((fun _ => v (Fin.last m) : Fin 1 → ℝ))), ?_⟩
    show ((Fin.append (Fin.init v) (fun _ => v (Fin.last m)) : Fin (m + 1) → ℝ) :
      sphere (m + 1)) = _
    rw [Fin.append_right_eq_snoc]
    exact congrArg _ (Fin.snoc_init_self v)

/-- `σᵐ` is k-continuous: on a compact Hausdorff `K`, `k ↦ σᵐ(f k, g k)` is continuous
for continuous `f`, `g` (induction on `m`, through the quotient map onto `K` from the compact
space of triples `(k, a, b)` with `a ∧ b = g k`). -/
theorem continuous_iterStructureMap (X : SymmetricSpectrum.{u}) (n : ℕ) :
    ∀ (m : ℕ) {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (f : K → X.X n) (_ : Continuous f) (g : K → sphere m) (_ : Continuous g),
      Continuous fun k => iterStructureMap X.base X.σ n m (f k) (g k)
  | 0, K, _, _, _, f, hf, g, hg => by
    rw [continuous_iff_continuousAt]
    intro k
    induction hk : g k using OnePoint.rec with
    | infty =>
      have hU : IsOpen ({∞} : Set (sphere 0)) := by
        rw [OnePoint.isOpen_iff_of_mem (Set.mem_singleton _)]
        constructor
        · exact Set.subsingleton_of_subsingleton.isClosed
        · exact Set.subsingleton_of_subsingleton.isCompact
      refine (continuousAt_const (y := X.base (n + 0))).congr ?_
      filter_upwards [hg.continuousAt.preimage_mem_nhds (hU.mem_nhds hk)] with k' hk'
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hk'
      show X.base n = (g k').elim (X.base n) fun _ => f k'
      rw [hk']; rfl
    | coe v =>
      refine hf.continuousAt.congr ?_
      filter_upwards [hg.continuousAt.preimage_mem_nhds
        (OnePoint.isOpen_range_coe.mem_nhds ⟨v, hk.symm⟩)] with k' hk'
      obtain ⟨w, hw⟩ := hk'
      show f k' = (g k').elim (X.base n) fun _ => f k'
      rw [← hw]; rfl
  | m + 1, K, _, _, _, f, hf, g, hg => by
    let K' := {x : K × sphere m × sphere 1 // sphereSmash m 1 (x.2.1, x.2.2) = g x.1}
    have hK' : IsClosed {x : K × sphere m × sphere 1 | sphereSmash m 1 (x.2.1, x.2.2) = g x.1} :=
      isClosed_eq ((sphereSmash m 1).continuous.comp continuous_snd) (hg.comp continuous_fst)
    have : CompactSpace K' := isCompact_iff_compactSpace.1 hK'.isCompact
    have hπ : Topology.IsQuotientMap (fun x : K' => x.1.1) :=
      .of_surjective_continuous (fun k => by
        obtain ⟨⟨a, b⟩, h⟩ := SymmetricSpectrum.HomotopyGroups.Sanity.sphereSmash_surjective m (g k)
        exact ⟨⟨(k, a, b), h⟩, rfl⟩) (continuous_fst.comp continuous_subtype_val)
    refine hπ.continuous_iff.2 ?_
    have hrw : ((fun k => iterStructureMap X.base X.σ n (m + 1) (f k) (g k)) ∘
        fun x : K' => x.1.1) = fun x =>
          X.σ (n + m) (iterStructureMap X.base X.σ n m (f x.1.1) x.1.2.1) x.1.2.2 := by
      funext x
      simp only [Function.comp]
      rw [← x.2, SymmetricSpectrum.HomotopyGroups.Sanity.iterStructureMap_sphereSmash_succ]
    rw [hrw]
    have h1 : Continuous fun x : K' => iterStructureMap X.base X.σ n m (f x.1.1) x.1.2.1 :=
      SymmetricSpectrum.HomotopyGroups.Sanity.continuous_iterStructureMap X n m _
        (hf.comp (continuous_fst.comp continuous_subtype_val)) _
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    exact X.kcont_σ (n + m) (i := CompHaus.of K')
      ⟨_, h1.prodMk (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))⟩

/-- For based cubes `p` into `Xₙ` and `q` into `Sᵐ`, the cube
`t ↦ σᵐ(p(first block of t), q(last block of t))` is a based cube into `Xₙ₊ₘ`. -/
theorem exists_iterStructureMap_cube (X : SymmetricSpectrum.{u}) {a b n m : ℕ}
    (p : GenLoop (Fin a) (X.X n) (X.base n)) (q : GenLoop (Fin b) (sphere m) ∞) :
    ∃ r : GenLoop (Fin (a + b)) (X.X (n + m)) (X.base (n + m)),
      ∀ t, r t = iterStructureMap X.base X.σ n m (p fun i => t (Fin.castAdd _ i))
        (q fun i => t (Fin.natAdd _ i)) := by
  refine ⟨⟨⟨fun t => iterStructureMap X.base X.σ n m (p fun i => t (Fin.castAdd _ i))
    (q fun i => t (Fin.natAdd _ i)), ?_⟩, ?_⟩, fun _ => rfl⟩
  · have hc := SymmetricSpectrum.HomotopyGroups.Sanity.continuous_iterStructureMap X n m
      (K := ULift.{u} (Fin (a + b) → unitInterval))
      (fun t => p fun i => t.down (Fin.castAdd _ i))
      (p.1.continuous.comp (continuous_pi fun i =>
        (continuous_apply (Fin.castAdd _ i)).comp continuous_uliftDown))
      (fun t => q fun i => t.down (Fin.natAdd _ i))
      (q.1.continuous.comp (continuous_pi fun i =>
        (continuous_apply (Fin.natAdd _ i)).comp continuous_uliftDown))
    exact hc.comp continuous_uliftUp
  · rintro t ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i =>
      have h : (p fun i => t (Fin.castAdd b i)) = X.base n := p.2 _ ⟨i, hi⟩
      show iterStructureMap X.base X.σ n m (p fun i => t (Fin.castAdd b i)) _ = _
      rw [h, SymmetricSpectrum.HomotopyGroups.Sanity.iterStructureMap_base]
    | right i =>
      have h : (q fun i => t (Fin.natAdd a i)) = ∞ := q.2 _ ⟨i, hi⟩
      show iterStructureMap X.base X.σ n m _ (q fun i => t (Fin.natAdd a i)) = _
      rw [h, SymmetricSpectrum.HomotopyGroups.Sanity.iterStructureMap_infty]

/-- Helper (sign dictionary): `(-1)^(n·|l|) = (-1)^{nl}`, the right side a power of `-1 ∈ ℤˣ`
with integer exponent. -/
theorem neg_one_pow_mul_natAbs (n : ℕ) (l : ℤ) :
    (-1 : ℤ) ^ (n * l.natAbs) = (((-1 : ℤˣ) ^ ((n : ℤ) * l) : ℤˣ) : ℤ) := by
  obtain ⟨N, rfl | rfl⟩ := Int.eq_nat_or_neg l
  · rw [Int.natAbs_natCast, ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
  · rw [Int.natAbs_neg, Int.natAbs_natCast, mul_neg, zpow_neg, ← Nat.cast_mul, zpow_natCast,
      ← inv_pow, inv_neg_one, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- The law applies to every pair of representatives: for all cubes `p`, `q` at the canonical
levels a cube `r = f·g` obeying the hypothesis of `dot_class` exists (`σᵐ` is k-continuous), and
`dot` takes the value of (1.12) on `[p]`, `[q]`. -/
theorem dot_class_total (X : SymmetricSpectrum.{u}) (A : X.StableStemAction) (k l : ℤ)
    (j j' : ℕ) (p : GenLoop (Fin (k.toNat + j + 2)) (X.X ((-k).toNat + j + 2)) (X.base _))
    (q : GenLoop (Fin (l.toNat + j' + 2)) (sphere ((-l).toNat + j' + 2)) ∞) :
    ∃ r : GenLoop (Fin (k.toNat + j + 2 + (l.toNat + j' + 2)))
      (X.X ((-k).toNat + j + 2 + ((-l).toNat + j' + 2))) (X.base _),
      (∀ t, r t = iterStructureMap X.base X.σ _ _ (p fun i => t (Fin.castAdd _ i))
        (q fun i => t (Fin.natAdd _ i))) ∧
      A.dot k l (colimit.ι (X.naiveLevels k) j (Additive.ofMul ⟦p⟧))
          (colimit.ι (stableStemLevels l) j' (Additive.ofMul ⟦q⟧)) =
        (-1 : ℤ) ^ (((-k).toNat + j + 2) * l.natAbs) • X.naiveClass (k + l)
          (d := k.toNat + j + 2 + (l.toNat + j' + 2))
          (e := (-k).toNat + j + 2 + ((-l).toNat + j' + 2)) (by omega) (by omega) ⟦r⟧ := by
  obtain ⟨r, hr⟩ := SymmetricSpectrum.HomotopyGroups.Sanity.exists_iterStructureMap_cube X p q
  exact ⟨r, hr, A.dot_class k l j j' p q r hr⟩

/-- Uniqueness: a symmetric spectrum carries at most one `StableStemAction` (the law fixes `dot`
on the classes of all representatives, and these generate both colimits). -/
theorem stableStemAction_subsingleton (X : SymmetricSpectrum.{u}) :
    Subsingleton X.StableStemAction := by
  refine ⟨fun ⟨dA, hA⟩ ⟨dB, hB⟩ => ?_⟩
  suffices h : dA = dB by subst h; rfl
  funext k l
  refine congrArg AddCommGrpCat.Hom.hom (?_ : AddCommGrpCat.ofHom (dA k l) =
    AddCommGrpCat.ofHom (dB k l))
  refine colimit.hom_ext fun j => AddCommGrpCat.ext fun y => ?_
  induction y using Quotient.ind with | _ p => ?_
  show dA k l (colimit.ι (X.naiveLevels k) j (Additive.ofMul ⟦p⟧)) =
    dB k l (colimit.ι (X.naiveLevels k) j (Additive.ofMul ⟦p⟧))
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨j', z, rfl⟩ := Concrete.colimit_exists_rep (stableStemLevels l) z
  induction z using Quotient.ind with | _ q => ?_
  obtain ⟨r, hr⟩ := SymmetricSpectrum.HomotopyGroups.Sanity.exists_iterStructureMap_cube X p q
  show dA k l _ (colimit.ι (stableStemLevels l) j' (Additive.ofMul ⟦q⟧)) =
    dB k l _ (colimit.ι (stableStemLevels l) j' (Additive.ofMul ⟦q⟧))
  rw [hA k l j j' p q r hr, hB k l j j' p q r hr]

/-- The law with the print's sign: `[f]·[g] = (-1)^{nl}[f·g]`, `(-1)^{nl}` a power of
`-1 ∈ ℤˣ` with the integer exponent `n·l` (`l` of either sign). -/
theorem dot_class_sign (X : SymmetricSpectrum.{u}) (A : X.StableStemAction) (k l : ℤ)
    (j j' : ℕ) (p : GenLoop (Fin (k.toNat + j + 2)) (X.X ((-k).toNat + j + 2)) (X.base _))
    (q : GenLoop (Fin (l.toNat + j' + 2)) (sphere ((-l).toNat + j' + 2)) ∞)
    (r : GenLoop (Fin (k.toNat + j + 2 + (l.toNat + j' + 2)))
      (X.X ((-k).toNat + j + 2 + ((-l).toNat + j' + 2))) (X.base _))
    (hr : ∀ t, r t = iterStructureMap X.base X.σ _ _ (p fun i => t (Fin.castAdd _ i))
      (q fun i => t (Fin.natAdd _ i))) :
    A.dot k l (colimit.ι (X.naiveLevels k) j (Additive.ofMul ⟦p⟧))
        (colimit.ι (stableStemLevels l) j' (Additive.ofMul ⟦q⟧)) =
      (-1 : ℤˣ) ^ ((((-k).toNat + j + 2 : ℕ) : ℤ) * l) • X.naiveClass (k + l)
        (d := k.toNat + j + 2 + (l.toNat + j' + 2))
        (e := (-k).toNat + j + 2 + ((-l).toNat + j' + 2)) (by omega) (by omega) ⟦r⟧ := by
  rw [A.dot_class k l j j' p q r hr, Units.smul_def,
    ← SymmetricSpectrum.HomotopyGroups.Sanity.neg_one_pow_mul_natAbs]

end SymmetricSpectrum.HomotopyGroups.Sanity
