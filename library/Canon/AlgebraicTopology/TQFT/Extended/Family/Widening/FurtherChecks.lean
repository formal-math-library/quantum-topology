import Canon.AlgebraicTopology.TQFT.Extended.Family

universe u

namespace TopCat.Correspondence

variable {X Y W : TopCat.{u}}

/-- An equivalence `Z ≃ Z₁` of correspondences `X → Y` induces a continuous map from the apex of
`Z' ∘ Z` to the apex of `Z' ∘ Z₁` whose legs to `X × W` are homotopic to those of `Z' ∘ Z`.
It sends `(z, γ, z')` to `(e z, h_z ⬝ γ, z')`, with `h_z` the `Y`-track of the leg homotopy.
This is the forward half only of the statement that `comp` respects `HomotopyEquiv` in its first
argument.
Catalogue: qt-def-category-of-spans-correspondences. -/
theorem exists_comp_map_left {Z Z₁ : Correspondence X Y} (Z' : Correspondence Y W)
    (e : Z.HomotopyEquiv Z₁) :
    ∃ Φ : C((Z.comp Z').apex, (Z₁.comp Z').apex),
      ((Z₁.comp Z').toProd.comp Φ).Homotopic (Z.comp Z').toProd := by
  obtain ⟨H⟩ := e.homotopic_toProd
  let f := e.toHomotopyEquiv.toFun
  let P := (Z.comp Z').apex
  let a : P → Y := fun t => (Z₁.toProd (f t.1.1)).2
  let b : P → Y := fun t => (Z.toProd t.1.1).2
  let c : P → Y := fun t => (Z'.toProd t.1.2.2).1
  let p : ∀ t : P, Path (a t) (b t) := fun t =>
    ⟨⟨fun s => (H (s, t.1.1)).2, by fun_prop⟩, by simp [a, f], by simp [b]⟩
  let q : ∀ t : P, Path (b t) (c t) := fun t => ⟨t.1.2.1, t.2.1, t.2.2⟩
  have hp : Continuous ↿p := by
    change Continuous fun x : Z.homotopyFiberProduct Z' × unitInterval => (H (x.2, x.1.1.1)).2
    fun_prop
  have hq : Continuous ↿q := by
    change Continuous fun x : Z.homotopyFiberProduct Z' × unitInterval => x.1.1.2.1 x.2
    fun_prop
  have hpq := Path.trans_continuous_family p hp q hq
  let γ : P → C(unitInterval, Y) := fun t => ((p t).trans (q t)).toContinuousMap
  have hγ : Continuous γ := ContinuousMap.continuous_of_continuous_uncurry _ hpq
  refine ⟨⟨fun t => ⟨(f t.1.1, γ t, t.1.2.2), ((p t).trans (q t)).source,
    ((p t).trans (q t)).target⟩, ?_⟩, ⟨⟨⟨fun x => ((H (x.1, x.2.1.1)).1,
      (Z'.toProd x.2.1.2.2).2), by fun_prop⟩, ?_, ?_⟩⟩⟩
  · exact Continuous.subtype_mk ((f.continuous.comp (by fun_prop)).prodMk
      (hγ.prodMk (by fun_prop))) _
  · intro t
    simp [f]
    try rfl
  · intro t
    simp
    try rfl

/-- An equivalence `Z' ≃ Z'₁` of correspondences `Y → W` induces a continuous map from the apex
of `Z' ∘ Z` to the apex of `Z'₁ ∘ Z` whose legs to `X × W` are homotopic to those of `Z' ∘ Z`.
It sends `(z, γ, z')` to `(z, γ ⬝ h̄_z', e z')`, with `h̄_z'` the reversed `Y`-track of the leg
homotopy. This is the forward half only of the statement that `comp` respects `HomotopyEquiv`
in its second argument.
Catalogue: qt-def-category-of-spans-correspondences. -/
theorem exists_comp_map_right (Z : Correspondence X Y) {Z' Z'₁ : Correspondence Y W}
    (e : Z'.HomotopyEquiv Z'₁) :
    ∃ Φ : C((Z.comp Z').apex, (Z.comp Z'₁).apex),
      ((Z.comp Z'₁).toProd.comp Φ).Homotopic (Z.comp Z').toProd := by
  obtain ⟨H⟩ := e.homotopic_toProd
  let f := e.toHomotopyEquiv.toFun
  let P := (Z.comp Z').apex
  let a : P → Y := fun t => (Z.toProd t.1.1).2
  let b : P → Y := fun t => (Z'.toProd t.1.2.2).1
  let c : P → Y := fun t => (Z'₁.toProd (f t.1.2.2)).1
  let q : ∀ t : P, Path (a t) (b t) := fun t => ⟨t.1.2.1, t.2.1, t.2.2⟩
  let p : ∀ t : P, Path (b t) (c t) := fun t =>
    ⟨⟨fun s => (H (unitInterval.symm s, t.1.2.2)).1, by fun_prop⟩, by simp [b],
      by simp [c, f]⟩
  have hq : Continuous ↿q := by
    change Continuous fun x : Z.homotopyFiberProduct Z' × unitInterval => x.1.1.2.1 x.2
    fun_prop
  have hp : Continuous ↿p := by
    change Continuous fun x : Z.homotopyFiberProduct Z' × unitInterval =>
      (H (unitInterval.symm x.2, x.1.1.2.2)).1
    fun_prop
  have hqp := Path.trans_continuous_family q hq p hp
  let γ : P → C(unitInterval, Y) := fun t => ((q t).trans (p t)).toContinuousMap
  have hγ : Continuous γ := ContinuousMap.continuous_of_continuous_uncurry _ hqp
  refine ⟨⟨fun t => ⟨(t.1.1, γ t, f t.1.2.2), ((q t).trans (p t)).source,
    ((q t).trans (p t)).target⟩, ?_⟩, ⟨⟨⟨fun x => ((Z.toProd x.2.1.1).1,
      (H (x.1, x.2.1.2.2)).2), by fun_prop⟩, ?_, ?_⟩⟩⟩
  · exact Continuous.subtype_mk ((by fun_prop : Continuous fun t : P => t.1.1).prodMk
      (hγ.prodMk (f.continuous.comp (by fun_prop)))) _
  · intro t
    simp [f]
    try rfl
  · intro t
    simp
    try rfl

end TopCat.Correspondence
