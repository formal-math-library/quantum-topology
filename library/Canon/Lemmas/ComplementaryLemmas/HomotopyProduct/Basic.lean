import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Coalgebra
import Canon.Lemmas.ComplementaryLemmas.HomotopyProduct.Transport
import Canon.Lemmas.HomotopyGroup.LoopCurry

/-!
# Products of homotopy classes with a module over an `E∞`-ring

Let `M` be a module over the ring space `A` of an `E∞`-ring.  A sphere of `M` represents the
product of a sphere `α` of `A` and a sphere `γ` of `M` (`ComplementaryLemmas.IsHomotopyProduct`) if it is
homotopic to `(t, s) ↦ α(t)·γ(s)` in a suitable way.  Every pair of spheres has a product
(`ComplementaryLemmas.exists_isHomotopyProduct`), and it has only one up to homotopy
(`ComplementaryLemmas.IsHomotopyProduct.homotopic`).

The map `(t, s) ↦ α(t)·γ(s)` is not constant on the boundary of the cube: where `t` lies on the
boundary it is `0·γ(s)`.  The module law for `0` makes this sphere null-homotopic, and the null
homotopy is added as a collar.  The choice of the null homotopy does not matter, since moving a
sphere of a loop space along a loop does not change its class.
-/

open scoped Topology unitInterval Topology.Homotopy
open DeltaGeneratedQuillen GenLoop

noncomputable section

namespace ComplementaryLemmas.HomotopyProduct

universe u v

section Squares

variable {T : Type v} [TopologicalSpace T] {Y : Type u} [TopologicalSpace Y] {y : Y}

/-- A family of squares that take the value `y` on the boundary, as a family of loops in the loop
space of `Y`. -/
def squareLoops (k : C(T × (Fin 2 → I), Y))
    (hk : ∀ t, ∀ s ∈ Cube.boundary (Fin 2), k (t, s) = y) :
    C(T, Path (Path.refl y) (Path.refl y)) where
  toFun t :=
    { toFun := fun a =>
        { toFun := fun b => k (t, ![a, b])
          continuous_toFun := by fun_prop
          source' := hk _ _ ⟨1, .inl rfl⟩
          target' := hk _ _ ⟨1, .inr rfl⟩ }
      continuous_toFun := Path.continuous_uncurry_iff.1 (by
        change Continuous fun p : I × I => k (t, ![p.1, p.2])
        fun_prop)
      source' := Path.ext (funext fun b => hk _ _ ⟨0, .inl rfl⟩)
      target' := Path.ext (funext fun b => hk _ _ ⟨0, .inr rfl⟩) }
  continuous_toFun := Path.continuous_uncurry_iff.1 (Path.continuous_uncurry_iff.1 (by
    change Continuous fun p : (T × I) × I => k (p.1.1, ![p.1.2, p.2])
    fun_prop))

/-- A loop in the loop space of `Y` takes the value `y` on the boundary of the square. -/
theorem apply_boundary (z : Path (Path.refl y) (Path.refl y)) {s : Fin 2 → I}
    (hs : s ∈ Cube.boundary (Fin 2)) : z (s 0) (s 1) = y := by
  obtain ⟨i, hi⟩ := hs
  fin_cases i
  · rcases hi with hi | hi <;> rw [show s 0 = _ from hi]
    exacts [congrFun (congrArg _ z.source) _, congrFun (congrArg _ z.target) _]
  · rcases hi with hi | hi <;> rw [show s 1 = _ from hi]
    exacts [(z (s 0)).source, (z (s 0)).target]

/-- Two more coordinates, one at a time or together. -/
theorem append_pair {m : ℕ} (t : Fin m → I) (a b : I) : Fin.append t ![a, b] =
    (Fin.snoc (α := fun _ => I) (Fin.snoc (α := fun _ => I) t a : Fin (m + 1) → I) b :
      Fin (m + 2) → I) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact Fin.append_right t ![a, b] 1
  | cast i =>
    rw [Fin.snoc_castSucc]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact Fin.append_right t ![a, b] 0
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact Fin.append_left t ![a, b] i

/-- Two spheres are homotopic once there is a homotopy between them that is constant where the last
two coordinates lie on the boundary, and does not depend on the others where these do. -/
theorem homotopic_of_family {n : ℕ} {γ₀ γ₁ : Ω^ (Fin (n + 3)) Y y}
    (K : C(I × (Fin (n + 1 + 2) → I), Y)) (h₀ : ∀ v, K (0, v) = γ₀ v) (h₁ : ∀ v, K (1, v) = γ₁ v)
    (hs : ∀ τ t, ∀ s ∈ Cube.boundary (Fin 2), K (τ, Fin.append t s) = y)
    (ht : ∀ τ s, ∀ t ∈ Cube.boundary (Fin (n + 1)), ∀ t' ∈ Cube.boundary (Fin (n + 1)),
      K (τ, Fin.append t s) = K (τ, Fin.append t' s)) : Homotopic γ₀ γ₁ := by
  let H := squareLoops (K.comp ⟨fun p : (I × (Fin (n + 1) → I)) × (Fin 2 → I) =>
    (p.1.1, Fin.append p.1.2 p.2), (continuous_fst.comp continuous_fst).prodMk
      ((Fin.continuous_append _ _).comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd))⟩) fun p s hs' => hs p.1 p.2 s hs'
  have hH (τ : I) (γ : Ω^ (Fin (n + 3)) Y y) (h : ∀ v, K (τ, v) = γ v) (t : Fin (n + 1) → I) :
      H (τ, t) = toLoops (toLoops γ) t :=
    Path.ext (funext fun a => Path.ext (funext fun b =>
      (h _).trans (congrArg γ (append_pair t a b))))
  have h0 : (0 : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) := ⟨0, .inl rfl⟩
  let L : Path (Path.refl (Path.refl y)) (Path.refl (Path.refl y)) :=
    { toFun := fun τ => H (τ, 0)
      continuous_toFun := by fun_prop
      source' := (hH 0 γ₀ h₀ 0).trans ((toLoops (toLoops γ₀)).2 0 h0)
      target' := (hH 1 γ₁ h₁ 0).trans ((toLoops (toLoops γ₁)).2 0 h0) }
  have h : AlongPath L (toLoops (toLoops γ₀)) (toLoops (toLoops γ₁)) :=
    ⟨H, hH 0 γ₀ h₀, hH 1 γ₁ h₁, fun τ t h =>
      Path.ext (funext fun a => Path.ext (funext fun b => ht τ _ t h 0 h0))⟩
  have h' : Homotopic (toLoops (toLoops γ₁)) (toLoops (toLoops γ₀)) :=
    Quotient.exact ((transport_eq_self L _).symm.trans (transport_eq_of_alongPath h))
  have h'' := ofLoops_homotopic (ofLoops_homotopic h')
  rw [ofLoops_toLoops, ofLoops_toLoops, ofLoops_toLoops, ofLoops_toLoops] at h''
  exact h''.symm

end Squares

variable {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P} (M : A.RingSpaceHomotopyModule)
  {n : ℕ} (α : Ω^ (Fin (n + 1)) A.carrier A.zero) (γ : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2))

variable {M α γ} in
/-- Two spheres that represent the same product are homotopic. -/
theorem _root_.ComplementaryLemmas.IsHomotopyProduct.homotopic
    {γ₀ γ₁ : Ω^ (Fin (n + 3)) (M.seq.space 2) (M.seq.base 2)}
    (h₀ : IsHomotopyProduct M α γ γ₀) (h₁ : IsHomotopyProduct M α γ γ₁) : Homotopic γ₀ γ₁ := by
  obtain ⟨K₀⟩ := h₀
  obtain ⟨K₁⟩ := h₁
  let K := K₀.symm.trans K₁
  have hl (t : Fin (n + 1) → I) (s : Fin 2 → I) : (fun i => Fin.append t s (i.castAdd 2)) = t :=
    funext fun i => Fin.append_left t s i
  have hr (t : Fin (n + 1) → I) (s : Fin 2 → I) :
      (fun i => Fin.append t s (i.natAdd (n + 1))) = s :=
    funext fun i => Fin.append_right t s i
  refine homotopic_of_family K.toContinuousMap K.apply_zero K.apply_one
    (fun τ t s h => (K.prop τ).1 _ ((hr t s).symm ▸ h))
    fun τ s t h t' h' => (K.prop τ).2 _ _ ((hl t s).symm ▸ h) ((hl t' s).symm ▸ h')
      fun i => (congrFun (hr t s) i).trans (congrFun (hr t' s) i).symm

variable {M γ} in
/-- The sphere `0·γ` is null-homotopic. -/
theorem homotopic_zero_act {δ : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2)}
    (h : ∀ s, δ s = M.act 2 (A.zero, γ s)) : Homotopic δ GenLoop.const := by
  obtain ⟨K⟩ := M.act_zero 2
  let L : Path (M.seq.base 2) (M.seq.base 2) :=
    { toFun := fun τ => K (τ, M.seq.base 2)
      continuous_toFun := by fun_prop
      source' := (K.apply_zero _).trans (M.act_base 2 _)
      target' := K.apply_one _ }
  have hL : AlongPath L δ GenLoop.const :=
    ⟨K.toContinuousMap.comp ((ContinuousMap.id I).prodMap γ.1),
      fun s => (K.apply_zero _).trans (h s).symm, fun s => K.apply_one _,
      fun t s hs => congrArg (fun x => K (t, x)) (γ.2 s hs)⟩
  exact Quotient.exact ((transport_eq_of_alongPath hL).symm.trans
    (transportMulEquiv L 1).map_one)

/-- The products of the points of `A` with a sphere of `M`, as a map from `A` to the loops in the
loop space of `M₂`. -/
def actLoops : C(A.carrier, Path (Path.refl (M.seq.base 2)) (Path.refl (M.seq.base 2))) :=
  squareLoops ⟨fun p => M.act 2 (p.1, γ p.2), by fun_prop⟩ fun a s hs =>
    (congrArg (fun x => M.act 2 (a, x)) (γ.2 s hs)).trans (M.act_base 2 a)

/-- The product of a sphere with zero is joined to the constant loop. -/
theorem joined_actLoops_zero :
    Joined (Path.refl (Path.refl (M.seq.base 2))) (actLoops M γ A.zero) := by
  let δ : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2) :=
    ⟨⟨fun s => M.act 2 (A.zero, γ s), by fun_prop⟩, fun s hs =>
      (congrArg (fun x => M.act 2 (A.zero, x)) (γ.2 s hs)).trans (M.act_base 2 _)⟩
  obtain ⟨K⟩ := (homotopic_zero_act (γ := γ) (δ := δ) fun _ => rfl).symm
  let Q := squareLoops (y := M.seq.base 2) K.toContinuousMap fun τ s hs => K.eq_fst τ hs
  exact ⟨{
    toFun := Q
    continuous_toFun := Q.continuous
    source' := Path.ext (funext fun a => Path.ext (funext fun b => K.apply_zero _))
    target' := Path.ext (funext fun a => Path.ext (funext fun b => K.apply_one _)) }⟩

/-- The sphere `(t, s) ↦ α(t)·γ(s)`, moved to the base point along a path, is a product. -/
theorem isHomotopyProduct_transport
    (q : Path (Path.refl (Path.refl (M.seq.base 2))) (actLoops M γ A.zero)) :
    IsHomotopyProduct M α γ
      (ofLoops (ofLoops (transportLoop q (loopMap (actLoops M γ) rfl (n + 1) α)))) := by
  obtain ⟨H, h0, h1, hb⟩ := alongPath_transportLoop q (loopMap (actLoops M γ) rfl (n + 1) α)
  refine ⟨⟨⟨⟨fun r =>
    H (σ r.1, fun i => r.2 (i.castAdd 2)) (r.2 (Fin.natAdd (n + 1) 0)) (r.2 (Fin.natAdd (n + 1) 1)),
      by fun_prop⟩, fun v => ?_, fun v => ?_⟩, fun τ => ⟨fun v hv => ?_, fun v w hv hw h => ?_⟩⟩⟩
  · change H (σ 0, _) _ _ = M.act 2 (_, _)
    rw [unitInterval.symm_zero, h1]
    exact congrArg (fun s => M.act 2 (α fun i => v (i.castAdd 2), γ s))
      (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  · change H (σ 1, _) _ _ = _
    rw [unitInterval.symm_one, h0]
    rfl
  · exact apply_boundary _ hv
  · change H (σ τ, _) (v _) (v _) = H (σ τ, _) (w _) (w _)
    rw [hb _ _ hv, hb _ _ hw, h 0, h 1]

/-- Every pair of spheres has a product. -/
theorem _root_.ComplementaryLemmas.exists_isHomotopyProduct : ∃ γ', IsHomotopyProduct M α γ γ' :=
  ⟨_, isHomotopyProduct_transport M α γ (joined_actLoops_zero M γ).somePath⟩

end ComplementaryLemmas.HomotopyProduct
