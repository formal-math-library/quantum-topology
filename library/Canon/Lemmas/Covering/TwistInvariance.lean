/-
Crossing cocycles inside an open set, and the invariance of the crossing numbers of two arcs.
-/
import Canon.Lemmas.Covering.Separation
import Canon.Lemmas.FundamentalGroup.VanKampenCollar

/-!
# Invariance of the crossing numbers of two consecutive arcs

This file contains the formal part of the invariance of the twist number of a curve on a
surface at a curve of a pants decomposition.  In the universal cover `p : E → X` of the
surface, a lift `K` of the curve goes from a line `L₁` over a pants curve to a line `L₀` over
the next one and then to a line `L₂`; the twist at `L₀` is read off the two arcs of `K` as the
sum of the numbers of times they cross a seam of the pair of pants before `L₀` and a seam of
the pair of pants after it, and these numbers are the values of two crossing cocycles.

* `VanKampen.IsCocycleOn.eq_of_forall_eq`: two cocycles on the paths inside a set which agree on
  the paths inside each of two open sets that cover it are equal on all paths inside the set;
  so two crossing cocycles of the same two-sided set agree where both are defined.
* `Separation.exists_crossing_cocycle_on`: the crossing cocycle of a two-sided closed set on
  the paths inside an open set `Y`, when only the part of the closed set in `Y` is two-sided.
* `Separation.crossing_cocycle_eq_of_forall_mem`: two crossing cocycles take the same values
  on the paths inside a set in which their two-sided sets and the signs of their side
  functions agree.
* `Separation.cocycle_map_eq_one_of_homotopic_refl`: a cocycle inside `Y` is trivial on the
  images of the loops of `E` over `Y` when these are null-homotopic over `Y`.
* `Separation.homotopic_refl_of_subset_union`: for a covering map from a simply connected
  space, the loops over an open pair of pants with the collars of its three curves are
  null-homotopic over it, as soon as the collars carry no loop which dies in the surface.
* `Separation.cocycle_mul_cocycle_eq_of_paths`,
  `Separation.segOn_mul_segOn_eq_of_isPathConnected`: for two cocycles `Θ₁` inside `Y₁` and `Θ₂`
  inside `Y₂` which are trivial on the loops of `E` over `Y₁` and `Y₂`, trivial on the paths
  inside `L₁` and `L₂`, and equal on the paths inside `L₀`, the product of the value of `Θ₁` on
  an arc from `L₁` to `L₀` over `Y₁` and of the value of `Θ₂` on a following arc from `L₀` to
  `L₂` over `Y₂` does not depend on the arcs.  The proof closes two pairs of arcs by paths
  inside the three sets, which only have to be path-connected.
-/

open Set Topology unitInterval VanKampen

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]

/-- **Uniqueness of a cocycle inside a set covered by two open sets.**  Two cocycles on the
paths inside a set `V` which take the same values on the paths of `V` inside an open set `A`
and on the paths of `V` inside an open set `B`, where `A` and `B` cover `V`, take the same
value on every path inside `V`. -/
theorem IsCocycleOn.eq_of_forall_eq {V A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hV : V ⊆ A ∪ B) {Θ Θ' : ∀ a b : X, Path a b → H} (h : IsCocycleOn V Θ)
    (h' : IsCocycleOn V Θ')
    (hAB : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ V) →
      ((∀ t, p t ∈ A) ∨ ∀ t, p t ∈ B) → Θ _ _ p = Θ' _ _ p)
    {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ V) : Θ _ _ p = Θ' _ _ p := by
  have hι : Continuous (Subtype.val : ↥V → X) := continuous_subtype_val
  -- the two cocycles on the subspace `V`
  have key : ∀ {Φ : ∀ a b : X, Path a b → H}, IsCocycleOn V Φ →
      (∀ {a b c : ↥V} (q : Path a b) (r : Path b c),
        Φ _ _ ((q.trans r).map hι) = Φ _ _ (q.map hι) * Φ _ _ (r.map hι)) ∧
      ∀ {a b : ↥V} (q r : Path a b), q.Homotopic r → Φ _ _ (q.map hι) = Φ _ _ (r.map hι) := by
    intro Φ hΦ
    refine ⟨fun q r => ?_, fun q r hqr => ?_⟩
    · rw [Path.map_trans]
      exact hΦ.1 _ _ (fun t => (q t).2) fun t => (r t).2
    · exact hΦ.2 _ _ (fun t => (q t).2) (fun t => (r t).2)
        (Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl) hqr)
  have huniv : (Subtype.val : ↥V → X) ⁻¹' A ∪ Subtype.val ⁻¹' B = univ :=
    eq_univ_of_forall fun y => hV y.2
  have := extension_unique (Φ := fun a b (q : Path a b) => Θ' _ _ (q.map hι))
    (Ψ := fun a b (q : Path a b) => Θ _ _ (q.map hι)) (hA.preimage hι) (hB.preimage hι) huniv
    (key h).1 (key h).2 (key h').1 (key h').2
    (fun q hq => hAB _ (fun t => (q t).2) (hq.imp (fun hq t => hq t) fun hq t => hq t))
    (p.subtypeMk hp)
  rw [congr_of_forall_eq Θ p ((p.subtypeMk hp).map hι) fun t => rfl,
    congr_of_forall_eq Θ' p ((p.subtypeMk hp).map hι) fun t => rfl]
  exact this

end VanKampen

namespace Separation

variable {X : Type*} [TopologicalSpace X]

/-- **The crossing cocycle of a two-sided closed set, inside an open set.**  Let `Y` be an open
subset of a space, `L` a closed set, `N` an open set which contains the part of `L` in `Y`, and
`c` a function which is continuous on the part of `N` in `Y` and vanishes there exactly on `L`.
Then there is a cocycle with values in the integers on the paths inside `Y` which is trivial on
the paths of `Y` off `L` and whose value on a path of `Y` inside `N` from `a` to `b` is the
difference of the values at `b` and at `a` of the function which is `0` where `c` is negative
and `1` elsewhere. -/
theorem exists_crossing_cocycle_on {Y L N : Set X} (hY : IsOpen Y) (hL : IsClosed L)
    (hN : IsOpen N) (hLN : L ∩ Y ⊆ N) {c : X → ℝ} (hc : ContinuousOn c (N ∩ Y))
    (hcL : ∀ x ∈ N ∩ Y, c x = 0 ↔ x ∈ L) :
    ∃ Θ : ∀ a b : X, Path a b → Multiplicative ℤ, IsCocycleOn Y Θ ∧
      (∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y) → (∀ t, p t ∉ L) → Θ _ _ p = 1) ∧
      ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y) → (∀ t, p t ∈ N) → Θ _ _ p =
        Multiplicative.ofAdd ((if c b < 0 then 0 else 1) - if c a < 0 then 0 else 1 : ℤ) := by
  classical
  let s : X → Multiplicative ℤ := fun x => Multiplicative.ofAdd (if c x < 0 then 0 else 1 : ℤ)
  have hΨN : IsCocycleOn (N ∩ Y) fun a b (_ : Path a b) => (s a)⁻¹ * s b :=
    ⟨fun _ _ _ _ => by group, fun _ _ _ _ _ => rfl⟩
  have hΨV : IsCocycleOn (Y ∩ Lᶜ) fun a b (_ : Path a b) => (1 : Multiplicative ℤ) :=
    ⟨fun _ _ _ _ => (mul_one 1).symm, fun _ _ _ _ _ => rfl⟩
  obtain ⟨Θ, hΘ, hΘN, hΘV⟩ := exists_isCocycleOn_union_of_eq (hN.inter hY)
    (hY.inter hL.isOpen_compl) hΨN hΨV fun {a b} p hpN hpL => by
      have : s a = s b := by
        simp only [s, neg_iff_neg_of_path hc hcL p hpN fun t => (hpL t).2]
      rw [this, inv_mul_cancel]
  have hunion : N ∩ Y ∪ Y ∩ Lᶜ = Y := by
    ext x
    constructor
    · rintro (h | h)
      · exact h.2
      · exact h.1
    · intro hx
      by_cases hxL : x ∈ L
      · exact Or.inl ⟨hLN ⟨hxL, hx⟩, hx⟩
      · exact Or.inr ⟨hx, hxL⟩
  rw [hunion] at hΘ
  refine ⟨Θ, hΘ, fun p hpY hpL => hΘV p fun t => ⟨hpY t, hpL t⟩, fun p hpY hpN => ?_⟩
  rw [hΘN p fun t => ⟨hpN t, hpY t⟩, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]

/-- **Two crossing cocycles agree where their two-sided sets agree.**  Let `Θ₁` be a crossing
cocycle of the closed set `L₁` inside `Y₁`, with side function `c₁` on `N₁`, and `Θ₂` a
crossing cocycle of `L₂` inside `Y₂`, with side function `c₂` on `N₂`.  Let `V` be a subset of
`Y₁ ∩ Y₂` in which `L₁` and `L₂` have the same points, and `A` an open subset of `N₁ ∩ N₂`
which contains these points and on whose part in `V` the functions `c₁` and `c₂` are negative
at the same points.  Then `Θ₁` and `Θ₂` take the same value on every path inside `V`. -/
theorem crossing_cocycle_eq_of_forall_mem {V Y₁ Y₂ L₁ L₂ N₁ N₂ A : Set X} (hVY₁ : V ⊆ Y₁)
    (hVY₂ : V ⊆ Y₂) (hL₁ : IsClosed L₁) (hL : L₁ ∩ V = L₂ ∩ V) (hA : IsOpen A)
    (hAN₁ : A ⊆ N₁) (hAN₂ : A ⊆ N₂) (hLA : L₁ ∩ V ⊆ A) {c₁ c₂ : X → ℝ}
    (hc : ∀ y ∈ A ∩ V, c₁ y < 0 ↔ c₂ y < 0) {Θ₁ Θ₂ : ∀ a b : X, Path a b → Multiplicative ℤ}
    (h₁ : IsCocycleOn Y₁ Θ₁) (h₂ : IsCocycleOn Y₂ Θ₂)
    (h₁L : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y₁) → (∀ t, p t ∉ L₁) → Θ₁ _ _ p = 1)
    (h₂L : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y₂) → (∀ t, p t ∉ L₂) → Θ₂ _ _ p = 1)
    (h₁N : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y₁) → (∀ t, p t ∈ N₁) → Θ₁ _ _ p =
      Multiplicative.ofAdd ((if c₁ b < 0 then 0 else 1) - if c₁ a < 0 then 0 else 1 : ℤ))
    (h₂N : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y₂) → (∀ t, p t ∈ N₂) → Θ₂ _ _ p =
      Multiplicative.ofAdd ((if c₂ b < 0 then 0 else 1) - if c₂ a < 0 then 0 else 1 : ℤ))
    {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ V) : Θ₁ _ _ p = Θ₂ _ _ p := by
  refine IsCocycleOn.eq_of_forall_eq hA hL₁.isOpen_compl (fun y hy => ?_) (h₁.mono hVY₁)
    (h₂.mono hVY₂) (fun {a b} q hqV hq => ?_) p hp
  · by_cases hyL : y ∈ L₁
    · exact Or.inl (hLA ⟨hyL, hy⟩)
    · exact Or.inr hyL
  · rcases hq with hq | hq
    · have ha : a ∈ A ∩ V := ⟨by simpa using hq 0, by simpa using hqV 0⟩
      have hb : b ∈ A ∩ V := ⟨by simpa using hq 1, by simpa using hqV 1⟩
      rw [h₁N q (fun t => hVY₁ (hqV t)) fun t => hAN₁ (hq t),
        h₂N q (fun t => hVY₂ (hqV t)) fun t => hAN₂ (hq t)]
      simp only [hc a ha, hc b hb]
    · have hq₂ : ∀ t, q t ∉ L₂ := fun t h =>
        hq t (by
          have : q t ∈ L₁ ∩ V := hL ▸ ⟨h, hqV t⟩
          exact this.1)
      rw [h₁L q (fun t => hVY₁ (hqV t)) hq, h₂L q (fun t => hVY₂ (hqV t)) hq₂]

end Separation

namespace Separation

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {G : Type*}
  [CommGroup G]

/-- **Two arcs through three path-connected sets.**  Let `p : E → X` be continuous, `Θ₁` a
cocycle on the paths inside `Y₁` and `Θ₂` a cocycle on the paths inside `Y₂`, with values in
a commutative group, both trivial on the images of the loops of `E` over `Y₁` and over `Y₂`.
Let `L₁`, `L₀`, `L₂` be path-connected subsets of `E` over `Y₁`, over `Y₁ ∩ Y₂` and over `Y₂`
such that `Θ₁` is trivial on the images of the paths inside `L₁`, `Θ₂` is trivial on the images
of the paths inside `L₂`, and the two cocycles agree on the images of the paths inside `L₀`.
Then for a path over `Y₁` from `L₁` to `L₀` followed by a path over `Y₂` to `L₂`, the product
of the value of `Θ₁` on the first and of `Θ₂` on the second does not depend on the two
paths. -/
theorem cocycle_mul_cocycle_eq_of_paths (hp : Continuous p) {Y₁ Y₂ : Set X}
    {Θ₁ Θ₂ : ∀ a b : X, Path a b → G} (h₁ : IsCocycleOn Y₁ Θ₁) (h₂ : IsCocycleOn Y₂ Θ₂)
    (hloop₁ : ∀ {x : E} (ω : Path x x), (∀ t, p (ω t) ∈ Y₁) → Θ₁ _ _ (ω.map hp) = 1)
    (hloop₂ : ∀ {x : E} (ω : Path x x), (∀ t, p (ω t) ∈ Y₂) → Θ₂ _ _ (ω.map hp) = 1)
    {L₁ L₀ L₂ : Set E} (hL₁ : IsPathConnected L₁) (hL₀ : IsPathConnected L₀)
    (hL₂ : IsPathConnected L₂) (hLY₁ : MapsTo p L₁ Y₁) (hLY₀ : MapsTo p L₀ (Y₁ ∩ Y₂))
    (hLY₂ : MapsTo p L₂ Y₂)
    (h1 : ∀ {a b : E} (q : Path a b), (∀ t, q t ∈ L₁) → Θ₁ _ _ (q.map hp) = 1)
    (h2 : ∀ {a b : E} (q : Path a b), (∀ t, q t ∈ L₂) → Θ₂ _ _ (q.map hp) = 1)
    (h0 : ∀ {a b : E} (q : Path a b), (∀ t, q t ∈ L₀) →
      Θ₁ _ _ (q.map hp) = Θ₂ _ _ (q.map hp))
    {a x b a' x' b' : E} (ha : a ∈ L₁) (hx : x ∈ L₀) (hb : b ∈ L₂) (ha' : a' ∈ L₁)
    (hx' : x' ∈ L₀) (hb' : b' ∈ L₂) (κ₁ : Path a x) (κ₂ : Path x b) (κ₁' : Path a' x')
    (κ₂' : Path x' b') (hκ₁ : ∀ t, p (κ₁ t) ∈ Y₁) (hκ₂ : ∀ t, p (κ₂ t) ∈ Y₂)
    (hκ₁' : ∀ t, p (κ₁' t) ∈ Y₁) (hκ₂' : ∀ t, p (κ₂' t) ∈ Y₂) :
    Θ₁ _ _ (κ₁.map hp) * Θ₂ _ _ (κ₂.map hp) = Θ₁ _ _ (κ₁'.map hp) * Θ₂ _ _ (κ₂'.map hp) := by
  -- the two cocycles upstairs
  have T₁ : ∀ {a b c : E} (q : Path a b) (r : Path b c), (∀ t, p (q t) ∈ Y₁) →
      (∀ t, p (r t) ∈ Y₁) →
      Θ₁ _ _ ((q.trans r).map hp) = Θ₁ _ _ (q.map hp) * Θ₁ _ _ (r.map hp) :=
    fun q r hq hr => (h₁.comap hp).1 q r hq hr
  have T₂ : ∀ {a b c : E} (q : Path a b) (r : Path b c), (∀ t, p (q t) ∈ Y₂) →
      (∀ t, p (r t) ∈ Y₂) →
      Θ₂ _ _ ((q.trans r).map hp) = Θ₂ _ _ (q.map hp) * Θ₂ _ _ (r.map hp) :=
    fun q r hq hr => (h₂.comap hp).1 q r hq hr
  have S₁ : ∀ {a b : E} (q : Path a b), (∀ t, p (q t) ∈ Y₁) →
      Θ₁ _ _ (q.symm.map hp) = (Θ₁ _ _ (q.map hp))⁻¹ :=
    fun q hq => IsCocycleOn.symm (h₁.comap hp) q hq
  have S₂ : ∀ {a b : E} (q : Path a b), (∀ t, p (q t) ∈ Y₂) →
      Θ₂ _ _ (q.symm.map hp) = (Θ₂ _ _ (q.map hp))⁻¹ :=
    fun q hq => IsCocycleOn.symm (h₂.comap hp) q hq
  -- the closing paths inside the three sets
  have hα := hL₁.joinedIn a' ha' a ha
  have hβ := hL₀.joinedIn x hx x' hx'
  have hμ := hL₂.joinedIn b hb b' hb'
  have hαY : ∀ t, p (hα.somePath t) ∈ Y₁ := fun t => hLY₁ (hα.somePath_mem t)
  have hβY₁ : ∀ t, p (hβ.somePath t) ∈ Y₁ := fun t => (hLY₀ (hβ.somePath_mem t)).1
  have hβY₂ : ∀ t, p (hβ.somePath t) ∈ Y₂ := fun t => (hLY₀ (hβ.somePath_mem t)).2
  have hμY : ∀ t, p (hμ.somePath t) ∈ Y₂ := fun t => hLY₂ (hμ.somePath_mem t)
  -- the loop over `Y₁`
  have e1 : Θ₁ _ _ (κ₁.map hp) * Θ₁ _ _ (hβ.somePath.map hp) = Θ₁ _ _ (κ₁'.map hp) := by
    have hl := hloop₁ (hα.somePath.trans (κ₁.trans (hβ.somePath.trans κ₁'.symm)))
      (Path.trans_mem (s := p ⁻¹' Y₁) hαY (Path.trans_mem (s := p ⁻¹' Y₁) hκ₁
        (Path.trans_mem (s := p ⁻¹' Y₁) hβY₁ (Path.symm_mem (s := p ⁻¹' Y₁) hκ₁'))))
    rw [T₁ _ _ hαY (Path.trans_mem (s := p ⁻¹' Y₁) hκ₁
        (Path.trans_mem (s := p ⁻¹' Y₁) hβY₁ (Path.symm_mem (s := p ⁻¹' Y₁) hκ₁'))),
      T₁ _ _ hκ₁ (Path.trans_mem (s := p ⁻¹' Y₁) hβY₁ (Path.symm_mem (s := p ⁻¹' Y₁) hκ₁')),
      T₁ _ _ hβY₁ (Path.symm_mem (s := p ⁻¹' Y₁) hκ₁'), S₁ κ₁' hκ₁',
      h1 _ hα.somePath_mem, one_mul, ← mul_assoc] at hl
    exact mul_inv_eq_one.1 hl
  -- the loop over `Y₂`
  have e2 : Θ₂ _ _ (κ₂.map hp) = Θ₂ _ _ (hβ.somePath.map hp) * Θ₂ _ _ (κ₂'.map hp) := by
    have hl := hloop₂ (κ₂.trans (hμ.somePath.trans (κ₂'.symm.trans hβ.somePath.symm)))
      (Path.trans_mem (s := p ⁻¹' Y₂) hκ₂ (Path.trans_mem (s := p ⁻¹' Y₂) hμY
        (Path.trans_mem (s := p ⁻¹' Y₂) (Path.symm_mem (s := p ⁻¹' Y₂) hκ₂')
          (Path.symm_mem (s := p ⁻¹' Y₂) hβY₂))))
    rw [T₂ _ _ hκ₂ (Path.trans_mem (s := p ⁻¹' Y₂) hμY
        (Path.trans_mem (s := p ⁻¹' Y₂) (Path.symm_mem (s := p ⁻¹' Y₂) hκ₂')
          (Path.symm_mem (s := p ⁻¹' Y₂) hβY₂))),
      T₂ _ _ hμY (Path.trans_mem (s := p ⁻¹' Y₂) (Path.symm_mem (s := p ⁻¹' Y₂) hκ₂')
        (Path.symm_mem (s := p ⁻¹' Y₂) hβY₂)),
      T₂ _ _ (Path.symm_mem (s := p ⁻¹' Y₂) hκ₂') (Path.symm_mem (s := p ⁻¹' Y₂) hβY₂),
      S₂ κ₂' hκ₂', S₂ _ hβY₂, h2 _ hμ.somePath_mem, one_mul, ← mul_inv_rev] at hl
    exact mul_inv_eq_one.1 hl
  rw [e2, ← e1, h0 _ hβ.somePath_mem, mul_assoc]

/-- Let `p : E → X` be continuous and `Y` a subset of `X` such that every loop of the preimage
of `Y` is null-homotopic in the preimage.  Then a cocycle on the paths inside `Y` is trivial on
the image of every loop of `E` over `Y`. -/
theorem cocycle_map_eq_one_of_homotopic_refl {H : Type*} [Group H] (hp : Continuous p)
    {Y : Set X} {Θ : ∀ a b : X, Path a b → H} (h : IsCocycleOn Y Θ)
    (hnull : ∀ (x : ↥(p ⁻¹' Y)) (γ : Path x x), γ.Homotopic (Path.refl x)) {x : E}
    (ω : Path x x) (hω : ∀ t, p (ω t) ∈ Y) : Θ _ _ (ω.map hp) = 1 := by
  have hx : x ∈ p ⁻¹' Y := by simpa using hω 0
  have h1 := (h.comap hp).2 ω (Path.refl x) hω (fun _ => hx)
    (Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
      (hnull ⟨x, hx⟩ (ω.subtypeMk hω)))
  exact h1.trans ((h.comap hp).refl hx)

/-- **Invariance of the crossing numbers of two consecutive arcs.**  Let `p : E → X` be
continuous, `Y₁` and `Y₂` subsets of `X` over which every loop of `E` is null-homotopic, `Θ₁` a
cocycle on the paths inside `Y₁` and `Θ₂` a cocycle on the paths inside `Y₂`, with values in a
commutative group.  Let `L₁`, `L₀`, `L₂` be path-connected subsets of `E` over `Y₁`, over
`Y₁ ∩ Y₂` and over `Y₂` such that `Θ₁` is trivial on the images of the paths inside `L₁`, `Θ₂`
is trivial on the images of the paths inside `L₂`, and the two cocycles agree on the images of
the paths inside `L₀`.  Let `K` and `K'` be two curves in `E` which go from `L₁` to `L₀` over
`Y₁` and then from `L₀` to `L₂` over `Y₂`.  Then the product of the value of `Θ₁` on the first
arc and of the value of `Θ₂` on the second arc is the same for the images of `K` and of `K'`.

For the lines of the universal cover of a surface over three pants curves and the crossing
cocycles of two seams, this is the invariance of the twist number of a curve at a pants curve
under homotopy. -/
theorem segOn_mul_segOn_eq_of_isPathConnected (hp : Continuous p) {Y₁ Y₂ : Set X}
    {Θ₁ Θ₂ : ∀ a b : X, Path a b → G} (h₁ : IsCocycleOn Y₁ Θ₁) (h₂ : IsCocycleOn Y₂ Θ₂)
    (hnull₁ : ∀ (x : ↥(p ⁻¹' Y₁)) (γ : Path x x), γ.Homotopic (Path.refl x))
    (hnull₂ : ∀ (x : ↥(p ⁻¹' Y₂)) (γ : Path x x), γ.Homotopic (Path.refl x))
    {L₁ L₀ L₂ : Set E} (hL₁ : IsPathConnected L₁) (hL₀ : IsPathConnected L₀)
    (hL₂ : IsPathConnected L₂) (hLY₁ : MapsTo p L₁ Y₁) (hLY₀ : MapsTo p L₀ (Y₁ ∩ Y₂))
    (hLY₂ : MapsTo p L₂ Y₂)
    (h1 : ∀ {a b : E} (q : Path a b), (∀ t, q t ∈ L₁) → Θ₁ _ _ (q.map hp) = 1)
    (h2 : ∀ {a b : E} (q : Path a b), (∀ t, q t ∈ L₂) → Θ₂ _ _ (q.map hp) = 1)
    (h0 : ∀ {a b : E} (q : Path a b), (∀ t, q t ∈ L₀) →
      Θ₁ _ _ (q.map hp) = Θ₂ _ _ (q.map hp))
    {K K' : ℝ → E} {t₁ t₀ t₂ t₁' t₀' t₂' : ℝ} (hK₁ : ContinuousOn K (uIcc t₁ t₀))
    (hK₂ : ContinuousOn K (uIcc t₀ t₂)) (hK₁' : ContinuousOn K' (uIcc t₁' t₀'))
    (hK₂' : ContinuousOn K' (uIcc t₀' t₂')) (hKY₁ : ∀ t ∈ uIcc t₁ t₀, p (K t) ∈ Y₁)
    (hKY₂ : ∀ t ∈ uIcc t₀ t₂, p (K t) ∈ Y₂) (hKY₁' : ∀ t ∈ uIcc t₁' t₀', p (K' t) ∈ Y₁)
    (hKY₂' : ∀ t ∈ uIcc t₀' t₂', p (K' t) ∈ Y₂) (ha : K t₁ ∈ L₁) (hx : K t₀ ∈ L₀)
    (hb : K t₂ ∈ L₂) (ha' : K' t₁' ∈ L₁) (hx' : K' t₀' ∈ L₀) (hb' : K' t₂' ∈ L₂) :
    segOn Θ₁ (fun t => p (K t)) t₁ t₀ * segOn Θ₂ (fun t => p (K t)) t₀ t₂ =
      segOn Θ₁ (fun t => p (K' t)) t₁' t₀' * segOn Θ₂ (fun t => p (K' t)) t₀' t₂' := by
  have key : ∀ (Θ : ∀ a b : X, Path a b → G) (F : ℝ → E) (a b : ℝ)
      (h : ContinuousOn F (uIcc a b)), segOn Θ (fun t => p (F t)) a b =
        Θ _ _ ((FundamentalGroup.segPath F a b h).map hp) := by
    intro Θ F a b h
    have hc : ContinuousOn (fun t => p (F t)) (uIcc a b) := hp.comp_continuousOn h
    rw [segOn_eq Θ hc]
    exact congr_of_forall_eq Θ _ _ fun t => rfl
  rw [key Θ₁ K t₁ t₀ hK₁, key Θ₂ K t₀ t₂ hK₂, key Θ₁ K' t₁' t₀' hK₁',
    key Θ₂ K' t₀' t₂' hK₂']
  exact cocycle_mul_cocycle_eq_of_paths hp h₁ h₂
    (fun ω hω => cocycle_map_eq_one_of_homotopic_refl hp h₁ hnull₁ ω hω)
    (fun ω hω => cocycle_map_eq_one_of_homotopic_refl hp h₂ hnull₂ ω hω) hL₁ hL₀ hL₂ hLY₁
    hLY₀ hLY₂ h1 h2 h0 ha hx hb ha' hx' hb' _ _ _ _
    (fun t => hKY₁ _ (FundamentalGroup.add_mul_sub_mem_uIcc t₁ t₀ t))
    (fun t => hKY₂ _ (FundamentalGroup.add_mul_sub_mem_uIcc t₀ t₂ t))
    (fun t => hKY₁' _ (FundamentalGroup.add_mul_sub_mem_uIcc t₁' t₀' t))
    (fun t => hKY₂' _ (FundamentalGroup.add_mul_sub_mem_uIcc t₀' t₂' t))

section Covering

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- **Loops over a piece with its collars.**  Let `p` be a covering map from a simply
connected, locally path-connected space, `Z` a subset of the base and `W` an open
neighbourhood of `Z` such that every loop of `W` which is null-homotopic in the base is
null-homotopic in `W`.  Let `Y` be an open set which is the union of a set `Y₀`, whose closure
adds to it only points of `Z`, and of a part of `W` which no path inside `W` leaves.  Then
every loop of the preimage of `Y` is null-homotopic in the preimage of `Y`.  For the curves
`Z` of a pants decomposition with their collars `W`, this applies to an open pair of pants
`Y₀` together with the collars of its three curves. -/
theorem homotopic_refl_of_subset_union [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (cov : IsCoveringMap p) {Z W Y₀ Y : Set B} (hW : IsOpen W) (hZW : Z ⊆ W)
    (hinj : ∀ (w : W) (q : Path w w),
      (q.map continuous_subtype_val).Homotopic (Path.refl (w : B)) → q.Homotopic (Path.refl w))
    (hY : IsOpen Y) (hY₀ : Y₀ ⊆ Y) (hYW : Y ⊆ Y₀ ∪ W) (hcl : closure Y₀ ⊆ Y₀ ∪ Z)
    (hWY : ∀ {a b : B} (q : Path a b), (∀ t, q t ∈ W) → a ∈ Y → b ∈ Y)
    (x : ↥(p ⁻¹' Y)) (γ : Path x x) : γ.Homotopic (Path.refl x) := by
  have hYo : IsOpen (p ⁻¹' Y) := hY.preimage cov.continuous
  set T : Set E := pathComponentIn (p ⁻¹' Y) x with hT
  have hTY : T ⊆ p ⁻¹' Y := pathComponentIn_subset
  -- a path over `W` which starts over `Y` stays over `Y`
  have hstay : ∀ {a b : E} (r : Path a b), (∀ t, r t ∈ p ⁻¹' W) → a ∈ p ⁻¹' Y →
      ∀ t, r t ∈ p ⁻¹' Y := by
    intro a b r hr ha t
    have h := hWY (((r.subpath 0 t).map cov.continuous).cast (by simp) rfl)
      (fun s => hr _) ha
    exact h
  have hsc : SimplyConnectedSpace ↥T := by
    refine simplyConnectedSpace_of_union
      (B := p ⁻¹' W ∪ (closure (T ∩ p ⁻¹' Y₀))ᶜ) (hYo.pathComponentIn x)
      ((hW.preimage cov.continuous).union isClosed_closure.isOpen_compl)
      (eq_univ_of_forall fun y => ?_) (isPathConnected_pathComponentIn x.2) fun a q hq => ?_
    · -- a point of the closure of the part of `T` over `Y₀` lies in `T` or over `Z`
      by_cases hyc : y ∈ closure (T ∩ p ⁻¹' Y₀)
      · have hpy : p y ∈ closure Y₀ :=
          map_mem_closure cov.continuous hyc fun z hz => hz.2
        rcases hcl hpy with hy0 | hyZ
        · have hyY : y ∈ p ⁻¹' Y := hY₀ hy0
          obtain ⟨z, hz, hzT⟩ := mem_closure_iff_nhds.1 hyc _
            ((hYo.pathComponentIn y).mem_nhds (mem_pathComponentIn_self hyY))
          exact Or.inl (JoinedIn.trans hzT.1 (JoinedIn.symm hz))
        · exact Or.inr (Or.inl (hZW hyZ))
      · exact Or.inr (Or.inr hyc)
    · -- a loop of `T` inside the second set lies over `W`, in one strip
      have hqW : ∀ t, (q t : E) ∈ p ⁻¹' W := fun t => by
        rcases hq t with h | h
        · exact h
        · rcases hYW (hTY (q t).2) with h0 | hw
          · exact absurd (subset_closure (show (q t : E) ∈ T ∩ p ⁻¹' Y₀ from ⟨(q t).2, h0⟩)) h
          · exact hw
      obtain ⟨F⟩ := homotopic_refl_of_isCoveringMap cov hinj _
        ((q.map continuous_subtype_val).subtypeMk hqW)
      have hmem : ∀ y, (F y : E) ∈ T := fun y => by
        have hr : ∀ t, (((F.eval y.1).subpath 0 y.2).map continuous_subtype_val) t ∈
            p ⁻¹' W := fun t => (((F.eval y.1).subpath 0 y.2) t).2
        have h0 : (a : E) ∈ p ⁻¹' Y := hTY a.2
        have hj : JoinedIn (p ⁻¹' Y) (a : E) (F y) :=
          ⟨(((F.eval y.1).subpath 0 y.2).map continuous_subtype_val).cast
            (by rw [Path.source]) rfl, fun t => hstay _ hr (by simpa using h0) t⟩
        exact JoinedIn.trans a.2 hj
      refine ⟨⟨⟨⟨fun y => ⟨F y, hmem y⟩,
        (continuous_subtype_val.comp F.continuous).subtype_mk _⟩,
        fun t => Subtype.ext ?_, fun t => Subtype.ext ?_⟩, fun s t ht => Subtype.ext ?_⟩⟩
      · exact congrArg (fun y : ↥(p ⁻¹' W) => (y : E)) (F.map_zero_left t)
      · exact congrArg (fun y : ↥(p ⁻¹' W) => (y : E)) (F.map_one_left t)
      · exact congrArg (fun y : ↥(p ⁻¹' W) => (y : E)) (F.prop' s t ht)
  -- the loop lies in the path component of its base point
  have hγT : ∀ t, (γ t : E) ∈ T := fun t =>
    ⟨((γ.subpath 0 t).map continuous_subtype_val).cast (by simp) rfl,
      fun s => ((γ.subpath 0 t) s).2⟩
  have hg : Continuous fun e : T => (⟨e, hTY e.2⟩ : ↥(p ⁻¹' Y)) :=
    continuous_subtype_val.subtype_mk _
  exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
    ((SimplyConnectedSpace.paths_homotopic ((γ.map continuous_subtype_val).subtypeMk hγT)
      (Path.refl _)).map ⟨_, hg⟩)

end Covering

end Separation
