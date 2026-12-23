import Canon.Lemmas.Spectrum.SphereJoin
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# Stable `C₂`-maps between representation spheres

A homogeneous element of `π_★^{C₂}(S⁰)` is represented by a based `C₂`-map
`f : S^{p+qσ} → S^{m+nσ}`; smash products with identities and `C₂`-homotopies do not change it. To
keep the coordinates of the suspensions in order, `f` is extended to a self-map of the sphere of
`ℝ^∞ ⊕ σ^∞` by the identity of all further coordinates (`SignSphere.extend`). All suspensions of `f`
have the same extension, and composition of stable maps is composition of the extensions.

## Main definitions

* `ComplementaryLemmas.C2SphereMap`: based `C₂`-maps `S^{p+qσ} → S^{m+nσ}`.
* `ComplementaryLemmas.C2Stem`: the monoid of the homogeneous elements of `π_★^{C₂}(S⁰)`.
* `ComplementaryLemmas.C2SphereMap.eulerClass`: the Euler class `a_σ`.
-/

open OnePoint Topology unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- The sphere `S^{p+qσ}` of the representation `p + qσ` of `C₂`: the one-point compactification of
`ℝ^p ⊕ ℝ^q`, with the action `SignSphere.flip`. -/
abbrev SignSphere (p q : ℕ) : Type := OnePoint ((Fin p → ℝ) × (Fin q → ℝ))

/-- The sphere of the infinite sequences of trivial and of sign coordinates, on which the extensions
of maps `S^{p+qσ} → S^{m+nσ}` act. Its topology is not used. -/
abbrev SignSphere.Total : Type := OnePoint ((ℕ → ℝ) × (ℕ → ℝ))

namespace SignSphere

variable {p q m n k l : ℕ}

/-- The action of the non-trivial element of `C₂` on `S^{p+qσ}`: `(x, y) ↦ (x, -y)`. -/
def flip : SignSphere p q → SignSphere p q :=
  OnePoint.map fun v => (v.1, -v.2)

/-- The map `f : S^{p+qσ} → S^{m+nσ}` is based and `C₂`-equivariant. -/
def IsEquivariant (f : C(SignSphere p q, SignSphere m n)) : Prop :=
  f ∞ = ∞ ∧ ∀ z, f (flip z) = flip (f z)

/-- The sequence `x` with its first `p` entries replaced by the `m` entries of `a`. -/
def splice (p : ℕ) (a : Fin m → ℝ) (x : ℕ → ℝ) : ℕ → ℝ := fun i =>
  if h : i < m then a ⟨i, h⟩ else x (i - m + p)

/-- The smash product of `f : S^{p+qσ} → S^{m+nσ}` with the identity in all the further
coordinates. -/
def extend (f : SignSphere p q → SignSphere m n) : Function.End Total := fun z =>
  z.elim ∞ fun v => (f ((v.1 ∘ Fin.val, v.2 ∘ Fin.val) : (Fin p → ℝ) × (Fin q → ℝ))).elim ∞
    fun w => ((splice p w.1 v.1, splice q w.2 v.2) : (ℕ → ℝ) × (ℕ → ℝ))

/-- The smash product of `f : S^{p+qσ} → S^{m+nσ}` with the identity of `S^{r+sσ}`. -/
def suspend (r s : ℕ) (f : SignSphere p q → SignSphere m n) :
    SignSphere (p + r) (q + s) → SignSphere (m + r) (n + s) := fun z =>
  z.elim ∞ fun v => (f ((fun i => v.1 (i.castAdd r), fun i => v.2 (i.castAdd s)) :
    (Fin p → ℝ) × (Fin q → ℝ))).elim ∞ fun w => ((Fin.append w.1 fun i => v.1 (i.natAdd p),
      Fin.append w.2 fun i => v.2 (i.natAdd q)) : (Fin (m + r) → ℝ) × (Fin (n + s) → ℝ))

/-- The first entries of `splice p a x` are those of `a`. -/
theorem splice_val (a : Fin m → ℝ) (x : ℕ → ℝ) : splice p a x ∘ Fin.val = a :=
  funext fun i => dif_pos i.2

/-- Replacing the new entries again replaces the old ones. -/
theorem splice_splice (a : Fin m → ℝ) (b : Fin k → ℝ) (x : ℕ → ℝ) :
    splice m b (splice p a x) = splice p b x := by
  funext i
  simp only [splice]
  split_ifs with h h' <;> first | rfl | omega | (congr 1; omega)

/-- Replacing further entries by themselves changes nothing. -/
theorem splice_append (r : ℕ) (a : Fin m → ℝ) (x : ℕ → ℝ) :
    splice (p + r) (Fin.append a fun i : Fin r => x (p + i)) x = splice p a x := by
  funext i
  simp only [splice]
  split_ifs with h h' h'
  · exact Fin.append_left a _ ⟨i, h'⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h')
    exact (Fin.append_right a _ (⟨j, by omega⟩ : Fin r)).trans (congrArg x (by simp only; omega))
  · omega
  · exact congrArg x (by omega)

/-- A map and its suspensions have the same extension. -/
theorem extend_suspend (r s : ℕ) (f : SignSphere p q → SignSphere m n) :
    extend (suspend r s f) = extend f := by
  funext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe v =>
    simp only [extend, suspend, OnePoint.elim_some]
    change ((f ((v.1 ∘ Fin.val, v.2 ∘ Fin.val) : (Fin p → ℝ) × (Fin q → ℝ))).elim ∞ _).elim ∞ _ = _
    generalize f ((v.1 ∘ Fin.val, v.2 ∘ Fin.val) : (Fin p → ℝ) × (Fin q → ℝ)) = w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe w => exact congrArg OnePoint.some (Prod.ext (splice_append r w.1 v.1)
        (splice_append s w.2 v.2))

/-- The extension of a composite is the composite of the extensions. -/
theorem extend_comp {f : SignSphere p q → SignSphere m n} {g : SignSphere m n → SignSphere k l}
    (hg : g ∞ = ∞) : extend (g ∘ f) = extend g * extend f := by
  funext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change (g (f ((v.1 ∘ Fin.val, v.2 ∘ Fin.val) : (Fin p → ℝ) × (Fin q → ℝ)))).elim ∞ _ =
      extend g ((f ((v.1 ∘ Fin.val, v.2 ∘ Fin.val) : (Fin p → ℝ) × (Fin q → ℝ))).elim ∞ _)
    generalize f ((v.1 ∘ Fin.val, v.2 ∘ Fin.val) : (Fin p → ℝ) × (Fin q → ℝ)) = w
    induction w using OnePoint.rec with
    | infty => rw [hg]; rfl
    | coe w =>
      change _ = (g ((splice p w.1 v.1 ∘ Fin.val, splice q w.2 v.2 ∘ Fin.val) :
        (Fin m → ℝ) × (Fin n → ℝ))).elim ∞ _
      rw [splice_val, splice_val]
      generalize g w = u
      induction u using OnePoint.rec with
      | infty => rfl
      | coe u => exact congrArg OnePoint.some (Prod.ext (splice_splice _ _ _).symm
          (splice_splice _ _ _).symm)

/-- Based maps between the same spheres are determined by their extensions. -/
theorem extend_injective {f g : SignSphere p q → SignSphere m n} (hf : f ∞ = ∞) (hg : g ∞ = ∞)
    (h : extend f = extend g) : f = g := by
  have key (a : SignSphere m n) (x y : ℕ → ℝ) (b : SignSphere m n)
      (h : a.elim ∞ (fun w => ((splice p w.1 x, splice q w.2 y) : (ℕ → ℝ) × (ℕ → ℝ))) =
        (b.elim ∞ fun w => ((splice p w.1 x, splice q w.2 y) : (ℕ → ℝ) × (ℕ → ℝ)) : Total)) :
      a = b := by
    induction a using OnePoint.rec <;> induction b using OnePoint.rec
    · rfl
    · cases h
    · cases h
    · rename_i a b
      have h' := OnePoint.coe_injective h
      exact congrArg OnePoint.some (Prod.ext
        ((splice_val _ _).symm.trans ((congrArg (fun u => u.1 ∘ Fin.val) h').trans
          (splice_val _ _)))
        ((splice_val _ _).symm.trans ((congrArg (fun u => u.2 ∘ Fin.val) h').trans
          (splice_val _ _))))
  funext z
  induction z using OnePoint.rec with
  | infty => rw [hf, hg]
  | coe v =>
    have e := congrFun h (((fun i => if h : i < p then v.1 ⟨i, h⟩ else 0),
      (fun i => if h : i < q then v.2 ⟨i, h⟩ else 0)) : (ℕ → ℝ) × (ℕ → ℝ))
    have hv : (((fun i => if h : i < p then v.1 ⟨i, h⟩ else 0) ∘ Fin.val : Fin p → ℝ),
        ((fun i => if h : i < q then v.2 ⟨i, h⟩ else 0) ∘ Fin.val : Fin q → ℝ)) = v :=
      Prod.ext (funext fun i => dif_pos i.2) (funext fun i => dif_pos i.2)
    simp only [extend, OnePoint.elim_some, hv] at e
    exact key _ _ _ _ e

/-- The suspensions of a continuous family of based maps form a continuous family. -/
theorem continuous_suspend {K : Type*} [TopologicalSpace K] (r s : ℕ)
    {f : K → SignSphere p q → SignSphere m n}
    (hf : Continuous fun z : K × SignSphere p q => f z.1 z.2) (h : ∀ t, f t ∞ = ∞) :
    Continuous fun z : K × SignSphere (p + r) (q + s) => suspend r s (f z.1) z.2 := by
  let e (p q : ℕ) : ((Fin p → ℝ) × (Fin q → ℝ)) × ((Fin r → ℝ) × (Fin s → ℝ)) ≃ₜ
      (Fin (p + r) → ℝ) × (Fin (q + s) → ℝ) :=
    (Homeomorph.prodProdProdComm _ _ _ _).trans
      ((Fin.appendHomeomorph p r).prodCongr (Fin.appendHomeomorph q s))
  refine ((isProperMap_id.prodMap (join (e p q)).continuous.isProperMap).isClosedMap.isQuotientMap
    (continuous_id.prodMap (join (e p q)).continuous)
    (Function.surjective_id.prodMap (join_surjective (e p q)))).continuous_iff.2 ?_
  refine ((join (e m n)).continuous.comp ((hf.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))).congr ?_
  rintro ⟨t, a, b⟩
  simp only [Function.comp_apply, Prod.map_apply, id_eq]
  induction a using OnePoint.rec with
  | infty => rw [h]; rfl
  | coe a =>
    induction b using OnePoint.rec with
    | infty => simp [suspend]
    | coe b =>
      have ha : ((fun i => (e p q (a, b)).1 (i.castAdd r),
          fun i => (e p q (a, b)).2 (i.castAdd s)) : (Fin p → ℝ) × (Fin q → ℝ)) = a :=
        Prod.ext (funext fun i => Fin.append_left a.1 b.1 i)
          (funext fun i => Fin.append_left a.2 b.2 i)
      have hb₁ : (fun i => (e p q (a, b)).1 (i.natAdd p)) = b.1 :=
        funext fun i => Fin.append_right a.1 b.1 i
      have hb₂ : (fun i => (e p q (a, b)).2 (i.natAdd q)) = b.2 :=
        funext fun i => Fin.append_right a.2 b.2 i
      simp only [join_coe, suspend, OnePoint.elim_some, ha, hb₁, hb₂]
      generalize f t a = w
      induction w using OnePoint.rec <;> rfl

/-- Composites of based `C₂`-maps are based `C₂`-maps. -/
theorem IsEquivariant.comp {f : C(SignSphere p q, SignSphere m n)}
    {g : C(SignSphere m n, SignSphere k l)} (hg : IsEquivariant g) (hf : IsEquivariant f) :
    IsEquivariant (g.comp f) :=
  ⟨(congrArg g hf.1).trans hg.1, fun z => (congrArg g (hf.2 z)).trans (hg.2 _)⟩

/-- Suspensions of `C₂`-maps are `C₂`-maps. -/
theorem suspend_flip (r s : ℕ) {f : SignSphere p q → SignSphere m n}
    (hf : ∀ z, f (flip z) = flip (f z)) (z : SignSphere (p + r) (q + s)) :
    suspend r s f (flip z) = flip (suspend r s f z) := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe v =>
    have h := hf ((fun i => v.1 (i.castAdd r), fun i => v.2 (i.castAdd s)) :
      (Fin p → ℝ) × (Fin q → ℝ))
    change (f (flip ((fun i => v.1 (i.castAdd r), fun i => v.2 (i.castAdd s)) :
      (Fin p → ℝ) × (Fin q → ℝ)))).elim ∞ _ = flip ((f ((fun i => v.1 (i.castAdd r),
        fun i => v.2 (i.castAdd s)) : (Fin p → ℝ) × (Fin q → ℝ))).elim ∞ _)
    rw [h]
    generalize f ((fun i => v.1 (i.castAdd r), fun i => v.2 (i.castAdd s)) :
      (Fin p → ℝ) × (Fin q → ℝ)) = w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe w =>
      refine congrArg OnePoint.some (Prod.ext rfl (funext fun i => ?_))
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- The stable map that `f : S^{p+qσ} → S^{m+nσ}` defines: its degree `(p - m) + (q - n)σ`, as an
element of `RO(C₂) = ℤ ⊕ ℤσ` written multiplicatively, and its extension. -/
def stabilize (f : SignSphere p q → SignSphere m n) :
    Multiplicative (ℤ × ℤ) × Function.End Total :=
  (.ofAdd ((p : ℤ) - m, (q : ℤ) - n), extend f)

/-- The stable map of a composite is the product of the stable maps. -/
theorem stabilize_comp {f : SignSphere p q → SignSphere m n} {g : SignSphere m n → SignSphere k l}
    (hg : g ∞ = ∞) : stabilize (g ∘ f) = stabilize g * stabilize f := by
  refine Prod.ext (congrArg Multiplicative.ofAdd (Prod.ext ?_ ?_)) (extend_comp hg)
  exacts [(sub_add_sub_cancel' (m : ℤ) k p).symm, (sub_add_sub_cancel' (n : ℤ) l q).symm]

/-- A homotopy through based `C₂`-maps can be suspended. -/
theorem exists_suspend {f g : C(SignSphere p q, SignSphere m n)}
    (h : f.HomotopicWith g IsEquivariant) (r s : ℕ) {p' q' m' n' : ℕ} (hp : p + r = p')
    (hq : q + s = q') (hm : m + r = m') (hn : n + s = n') :
    ∃ f' g' : C(SignSphere p' q', SignSphere m' n'),
      stabilize f' = stabilize f ∧ stabilize g' = stabilize g ∧
      f'.HomotopicWith g' IsEquivariant := by
  subst hp hq hm hn
  have key (f : SignSphere p q → SignSphere m n) : stabilize (suspend r s f) = stabilize f :=
    Prod.ext (congrArg Multiplicative.ofAdd (Prod.ext (by simp) (by simp))) (extend_suspend r s f)
  obtain ⟨F⟩ := h
  let F' : C(I × SignSphere (p + r) (q + s), SignSphere (m + r) (n + s)) :=
    ⟨_, continuous_suspend r s (f := fun t z => F (t, z)) F.continuous fun t => (F.prop t).1⟩
  refine ⟨F'.curry 0, F'.curry 1, ?_, ?_, ⟨{
    toContinuousMap := F'
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
    prop' := fun t => ⟨rfl, suspend_flip r s (F.prop t).2⟩ }⟩⟩
  · exact (key _).trans (congrArg stabilize (funext F.apply_zero))
  · exact (key _).trans (congrArg stabilize (funext F.apply_one))

/-- The ends of a homotopy through based `C₂`-maps are based `C₂`-maps. -/
theorem isEquivariant_left {f g : C(SignSphere p q, SignSphere m n)}
    (h : f.HomotopicWith g IsEquivariant) : IsEquivariant f := by
  obtain ⟨F⟩ := h
  exact (ContinuousMap.ext F.apply_zero : F.toHomotopy.curry 0 = f) ▸ F.prop 0

/-- Homotopies through based `C₂`-maps can be composed. -/
theorem homotopicWith_comp {f f' : C(SignSphere p q, SignSphere m n)}
    {g g' : C(SignSphere m n, SignSphere k l)} (hg : g.HomotopicWith g' IsEquivariant)
    (hf : f.HomotopicWith f' IsEquivariant) :
    (g.comp f).HomotopicWith (g'.comp f') IsEquivariant := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact ⟨{ toHomotopy := G.toHomotopy.comp F.toHomotopy
           prop' := fun t => (G.prop t).comp (F.prop t) }⟩

/-- Two homotopies can be composed after suspending them. -/
theorem exists_comp {p' q' m' n' : ℕ} {f g : C(SignSphere p q, SignSphere m n)}
    {f' g' : C(SignSphere p' q', SignSphere m' n')} (h : f.HomotopicWith g IsEquivariant)
    (h' : f'.HomotopicWith g' IsEquivariant) :
    ∃ F G : C(SignSphere (p' + p) (q' + q), SignSphere (m + m') (n + n')),
      stabilize F = stabilize f * stabilize f' ∧ stabilize G = stabilize g * stabilize g' ∧
      F.HomotopicWith G IsEquivariant := by
  obtain ⟨F, G, hF, hG, H⟩ := exists_suspend h m' n' (Nat.add_comm _ _) (Nat.add_comm _ _) rfl rfl
  obtain ⟨F', G', hF', hG', H'⟩ := exists_suspend h' p q rfl rfl rfl rfl
  exact ⟨F.comp F', G.comp G', (stabilize_comp (isEquivariant_left H).1).trans (congrArg₂ _ hF hF'),
    (stabilize_comp (isEquivariant_left H.symm).1).trans (congrArg₂ _ hG hG'),
    homotopicWith_comp H H'⟩

end SignSphere

open SignSphere

/-- A based `C₂`-map `S^{p+qσ} → S^{m+nσ}` of representation spheres. It represents an element of
degree `(p - m) + (q - n)σ` of the `RO(C₂)`-graded stable homotopy groups of spheres `π_★^{C₂}(S⁰)`,
the class `C2SphereMap.toStem`; every homogeneous element has such representatives. -/
structure C2SphereMap where
  /-- The number of trivial coordinates of the source. -/
  p : ℕ
  /-- The number of sign coordinates of the source. -/
  q : ℕ
  /-- The number of trivial coordinates of the target. -/
  m : ℕ
  /-- The number of sign coordinates of the target. -/
  n : ℕ
  /-- The map `S^{p+qσ} → S^{m+nσ}`. -/
  map : C(SignSphere p q, SignSphere m n)
  isEquivariant : IsEquivariant map

/-- The monoid of the stable maps of based `C₂`-maps `S^{p+qσ} → S^{m+nσ}`, under composition. -/
def C2StableMap : Submonoid (Multiplicative (ℤ × ℤ) × Function.End SignSphere.Total) where
  carrier := Set.range fun f : C2SphereMap => stabilize f.map
  one_mem' := by
    refine ⟨⟨0, 0, 0, 0, .id _, rfl, fun _ => rfl⟩, Prod.ext rfl (funext fun z => ?_)⟩
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    obtain ⟨h, _, hh, _, H⟩ := exists_comp (.refl _ f.isEquivariant) (.refl _ g.isEquivariant)
    exact ⟨⟨_, _, _, _, h, isEquivariant_left H⟩, hh⟩

/-- Stable homotopy: two stable maps are identified if some based `C₂`-maps between the same spheres
that define them are homotopic through based `C₂`-maps. -/
def C2StableMap.homotopic : Con C2StableMap where
  r x y := ∃ (p q m n : ℕ) (f g : C(SignSphere p q, SignSphere m n)),
    f.HomotopicWith g IsEquivariant ∧ stabilize f = x.1 ∧ stabilize g = y.1
  iseqv := by
    refine ⟨fun ⟨_, f, hf⟩ => ⟨_, _, _, _, f.map, f.map, .refl _ f.isEquivariant, hf, hf⟩,
      fun ⟨_, _, _, _, f, g, h, hf, hg⟩ => ⟨_, _, _, _, g, f, h.symm, hg, hf⟩, ?_⟩
    rintro x y z ⟨p, q, m, n, f, g, h, hf, hg⟩ ⟨p', q', m', n', f', g', h', hf', hg'⟩
    have e := congrArg (fun u => Multiplicative.toAdd u.1) (hg.trans hf'.symm)
    have e₁ : (p : ℤ) - m = p' - m' := congrArg Prod.fst e
    have e₂ : (q : ℤ) - n = q' - n' := congrArg Prod.snd e
    obtain ⟨F, G, hF, hG, H⟩ := exists_suspend h p' q' rfl rfl rfl rfl
    obtain ⟨F', G', hF', hG', H'⟩ := exists_suspend h' p q (Nat.add_comm _ _) (Nat.add_comm _ _)
      (show m' + p = m + p' by omega) (show n' + q = n + q' by omega)
    have hGF : G = F' := DFunLike.coe_injective (extend_injective (isEquivariant_left H.symm).1
      (isEquivariant_left H').1 (congrArg Prod.snd
        ((hG.trans hg).trans (hF'.trans hf').symm)))
    exact ⟨_, _, _, _, F, G', H.trans (hGF ▸ H'), hF.trans hf, hG'.trans hg'⟩
  mul' := by
    rintro w x y z ⟨_, _, _, _, f, g, h, hf, hg⟩ ⟨_, _, _, _, f', g', h', hf', hg'⟩
    obtain ⟨F, G, hF, hG, H⟩ := exists_comp h h'
    exact ⟨_, _, _, _, F, G, H, hF.trans (congrArg₂ _ hf hf'), hG.trans (congrArg₂ _ hg hg')⟩

/-- The monoid of the homogeneous elements of `π_★^{C₂}(S⁰)`: stable maps up to stable homotopy.
The product `γ * β` is the composite, `β` first.
Convention: when maps are suspended to be composed, coordinates of one kind are matched in order. -/
abbrev C2Stem : Type := C2StableMap.homotopic.Quotient

/-- The class of a based `C₂`-map `S^{p+qσ} → S^{m+nσ}` in `π_★^{C₂}(S⁰)`. -/
def C2SphereMap.toStem (f : C2SphereMap) : C2Stem :=
  ((⟨_, f, rfl⟩ : C2StableMap) : C2Stem)

/-- The Euler class `a_σ ∈ π_{-σ}^{C₂}(S⁰)`: the inclusion `S⁰ → S^σ` of the fixed points. -/
def C2SphereMap.eulerClass : C2SphereMap where
  p := 0
  q := 0
  m := 0
  n := 1
  map := ⟨OnePoint.map fun _ => 0, OnePoint.continuous_map continuous_const (by simp)⟩
  isEquivariant := ⟨rfl, fun z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (Prod.ext rfl (by simp))⟩

end ComplementaryLemmas
