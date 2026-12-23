import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert

/-!
# The relative position does not depend on the trivialisations

The relative position of an isomorphism `β` over the punctured disc is the double coset of every
loop `g` with `β φ₂ = g φ₁` for some trivialisations `φ₁`, `φ₂` over the disc
(`ComplementaryLemmas.relativePosition_of_smul`), and its value at a point of the base is the double coset
of the image of `g` (`ComplementaryLemmas.relativePositionAt_of_smul`).
-/

universe u

open AlgebraicGeometry HopfAlgebra DiscTorsor

namespace ComplementaryLemmas

section Induced

variable {G G' K K' P Q : Type*} [Group G] [Group G'] [Group K] [Group K'] [Torsor G P]
  [Torsor K Q] {f : G →* G'} {f' : K →* K'}

/-- The point of the induced torsor given by `g • p` is the one given by `p`, moved by the image
of `g`. -/
theorem inducedOf_smul (g : G) (p : P) :
    (Induced.of (g • p) : Induced f P) = f g • (Induced.of p : Induced f P) := by
  refine Induced.ext (funext fun q => ?_)
  have h : q /ₛ p = (q /ₛ (g • p)) * g :=
    smul_right_cancel p (by rw [sdiv_smul, mul_smul, sdiv_smul])
  change (f (q /ₛ (g • p)))⁻¹ = f g * (f (q /ₛ p))⁻¹
  rw [h, map_mul, mul_inv_rev, mul_inv_cancel_left]

/-- An equivariant map of torsors induces the map of induced torsors that carries the point given by
`p` to the point given by the image of `p`. -/
theorem inducedMap_of (ι : G →* K) (ι' : G' →* K') (m : P → Q)
    (hm : ∀ (g : G) (p : P), m (g • p) = ι g • m p) (hι : ∀ g, ι' (f g) = f' (ι g)) (p : P) :
    Induced.map (f' := f') ι' m (Induced.of p : Induced f P) = Induced.of (m p) := by
  obtain ⟨g, hg⟩ : ∃ g : G, g • p = Classical.arbitrary P := ⟨_, sdiv_smul _ p⟩
  refine Induced.ext (funext fun q => ?_)
  change ι' (f (Classical.arbitrary P /ₛ p))⁻¹ * (f' (q /ₛ m (Classical.arbitrary P)))⁻¹ =
    (f' (q /ₛ m p))⁻¹
  have h : q /ₛ m p = (q /ₛ m (g • p)) * ι g :=
    smul_right_cancel (m p) (by rw [sdiv_smul, mul_smul, ← hm, sdiv_smul])
  rw [← hg, smul_sdiv, map_inv, hι, h, map_mul, mul_inv_rev]

end Induced

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {E₁ E₂ : DiscTorsor.{u} k H R}
  {β : E₂.GenTriv →[LoopGroup k H R] E₁.GenTriv} {φ₁ : E₁.Triv} {φ₂ : E₂.Triv}
  {g : LoopGroup k H R}

/-- The relative position is the double coset of every loop that carries the restriction of a
trivialisation of the one torsor to the image of a trivialisation of the other. -/
theorem relativePosition_of_smul (h : β (E₂.restrict φ₂) = g • E₁.restrict φ₁) :
    relativePosition β = DoubleCoset.mk _ _ g := by
  obtain ⟨a, ha⟩ : ∃ a, a • φ₂ = Classical.arbitrary E₂.Triv := ⟨_, sdiv_smul _ φ₂⟩
  obtain ⟨b, hb⟩ : ∃ b, b • Classical.arbitrary E₁.Triv = φ₁ := ⟨_, sdiv_smul φ₁ _⟩
  refine Eq.symm ((DoubleCoset.eq _ _ _ _).2
    ⟨_, MonoidHom.mem_range.2 ⟨a, rfl⟩, _, MonoidHom.mem_range.2 ⟨b, rfl⟩, ?_⟩)
  refine smul_right_cancel (E₁.restrict (Classical.arbitrary E₁.Triv)) ?_
  rw [sdiv_smul, ← ha, E₂.restrict_smul, map_smul, h, ← hb, E₁.restrict_smul, smul_smul, smul_smul]

/-- The relation `β φ₂ = g φ₁` is kept by base change. -/
theorem baseChangeHom_of_smul {R' : Type u} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R')
    (h : β (E₂.restrict φ₂) = g • E₁.restrict φ₁) :
    baseChangeHom φ β ((E₂.baseChange φ).restrict (Induced.of φ₂)) =
      LoopGroup.map k H φ g • (E₁.baseChange φ).restrict (Induced.of φ₁) := by
  have hsq (c : ArcGroup k H R) : ArcGroup.toLoopGroup k H R' (ArcGroup.map k H φ c) =
      LoopGroup.map k H φ (ArcGroup.toLoopGroup k H R c) := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => HahnSeries.ext ?_))
    funext n
    refine (PowerSeries.coeff_coe (PowerSeries.map φ.toRingHom (c.val.ofConv x)) n).trans
      (Eq.trans ?_ (congrArg φ (PowerSeries.coeff_coe (c.val.ofConv x) n)).symm)
    split_ifs
    · exact (map_zero φ).symm
    · exact PowerSeries.coeff_map φ.toRingHom _ _
  have h₁ := inducedMap_of (f := ArcGroup.map k H φ) (f' := LoopGroup.map k H φ)
    (ArcGroup.toLoopGroup k H R) (ArcGroup.toLoopGroup k H R') E₁.restrict E₁.restrict_smul hsq φ₁
  have h₂ := inducedMap_of (f := ArcGroup.map k H φ) (f' := LoopGroup.map k H φ)
    (ArcGroup.toLoopGroup k H R) (ArcGroup.toLoopGroup k H R') E₂.restrict E₂.restrict_smul hsq φ₂
  have h₃ := inducedMap_of (f := LoopGroup.map k H φ) (f' := LoopGroup.map k H φ)
    (MonoidHom.id _) (MonoidHom.id _) β (map_smul β) (fun _ => rfl) (E₂.restrict φ₂)
  refine (congrArg (baseChangeHom φ β) h₂).trans (h₃.trans ?_)
  rw [h, inducedOf_smul]
  exact congrArg (LoopGroup.map k H φ g • ·) h₁.symm

/-- The relative position at a point of the base is the double coset of the image of every loop `g`
with `β φ₂ = g φ₁`. -/
theorem relativePositionAt_of_smul (h : β (E₂.restrict φ₂) = g • E₁.restrict φ₁)
    (x : PrimeSpectrum R) :
    relativePositionAt β x = DoubleCoset.mk _ _
      (LoopGroup.map k H (IsScalarTower.toAlgHom k x.asIdeal.ResidueField
        (AlgebraicClosure x.asIdeal.ResidueField))
        (LoopGroup.map k H (IsScalarTower.toAlgHom k R x.asIdeal.ResidueField) g)) :=
  relativePosition_of_smul (baseChangeHom_of_smul _ (baseChangeHom_of_smul _ h))

end ComplementaryLemmas
