/-
Equivalent 2-bordisms give equivalent bordisms with corners.
-/
import Canon.Bordism.TwoClass
import Canon.Bordism.Unoriented.TwoClass
import Canon.Bridge.Proofs.Bord2.Geometry.DomainMap
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedSquare

/-!
# Equivalent 2-bordisms and their squares

A diffeomorphism of 2-bordisms which is the identity outside a box becomes, after normalisation,
the identity near the four edges of the unit square, so it restricts to a diffeomorphism of the
squares which carries collars to collars.  Hence the classes of the squares depend only on the
2-cell.

## Main results

* `Bridge.Bord2.equiv_square`, `Bridge.Bord2.equiv_orientedSquare`.

## Main definitions

* `Bridge.Bord2.squareClass x`, `Bridge.Bord2.orientedSquareClass x`: the class of a 2-cell.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold

variable {ε : Type} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M N : MooreBordism X Y}

/-- The points within `m` of the edges of the unit square or outside it. -/
def nearEdges (m : ℝ) : Set SurfaceAmbient :=
  {q | q.1 < m ∨ 1 - m < q.1 ∨ q.2.1 < m ∨ 1 - m < q.2.1}

/-- Equivalent 2-bordisms have normalisations which are diffeomorphic relative to a neighbourhood
of the edges of the square and of its outside. -/
theorem exists_isDiffeomorphicRel_normaliseSurface {S S' : Canon.TwoBordism M N}
    (h : S.IsEquivalent S') : ∃ m > 0, IsDiffeomorphicRel (nearEdges m)
      (normaliseSurface S).toSubmanifold (normaliseSurface S').toSubmanifold := by
  obtain ⟨R₀, f, g, hf, hg, hgf, hfg, hfF, hgF⟩ := h
  obtain ⟨R₁, hR₁⟩ := exists_isBoxed S
  obtain ⟨R₂, hR₂⟩ := exists_isBoxed S'
  set R := max R₀ (max R₁ R₂)
  have hS : IsBoxed S R := hR₁.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hS' : IsBoxed S' R := hR₂.mono ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨E, hE⟩ := exists_isNormaliser (R + 1)
  set e := hE.squareMap BordismAmbient
  have hout : ∀ q ∈ nearEdges (min (Real.sigmoid (-R)) (1 - Real.sigmoid R)),
      e.symm q ∈ Canon.TwoBordism.exterior R₀ := by
    intro q hq
    refine Canon.TwoBordism.exterior_anti (R' := R) (le_max_left _ _) ?_
    have hR : (1 : ℝ) ≤ R := hS.one_le
    have hlo : ∀ {τ}, τ < min (Real.sigmoid (-R)) (1 - Real.sigmoid R) →
        R < |hE.homeo.symm τ| := fun hτ => by
      have := (hE.symm_lt_iff (s := -R) ⟨by linarith, by linarith⟩).2
        (hτ.trans_le (min_le_left _ _))
      exact lt_abs.2 (Or.inr (by linarith))
    have hhi : ∀ {τ}, 1 - min (Real.sigmoid (-R)) (1 - Real.sigmoid R) < τ →
        R < |hE.homeo.symm τ| := fun hτ => by
      refine lt_abs.2 (Or.inl ((hE.lt_symm_iff (s := R) ⟨by linarith, by linarith⟩).2 ?_))
      linarith [min_le_right (Real.sigmoid (-R)) (1 - Real.sigmoid R)]
    rcases hq with hq | hq | hq | hq
    · exact Or.inl (hlo hq)
    · exact Or.inl (hhi hq)
    · exact Or.inr (hlo hq)
    · exact Or.inr (hhi hq)
  refine ⟨_, lt_min (Real.sigmoid_pos (-R)) (sub_pos.2 (Real.sigmoid_lt_one R)),
    e ∘ f ∘ e.symm, e ∘ g ∘ e.symm, ?_⟩
  rw [normaliseSurface_eq hS hE le_rfl, normaliseSurface_eq hS' hE le_rfl]
  refine ⟨hf.conj e _ _, hg.conj e _ _, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [IsNormaliser.surface, mem_transport] at hq
    simp [e, hgf hq]
  · intro q hq
    rw [IsNormaliser.surface, mem_transport] at hq
    simp [e, hfg hq]
  · rintro q ⟨hq, hqF⟩
    rw [IsNormaliser.surface, mem_transport] at hq
    simp [e, hfF ⟨hq, hout q hqF⟩]
  · rintro q ⟨hq, hqF⟩
    rw [IsNormaliser.surface, mem_transport] at hq
    simp [e, hgF ⟨hq, hout q hqF⟩]

/-- Maps of normalised surfaces which fix the points near the edges map squares into squares. -/
theorem mapsTo_squareSet {S S' : Canon.TwoBordism M N} {m : ℝ} (hm : 0 < m)
    {f g : SurfaceAmbient → SurfaceAmbient}
    (hf : MapsTo f (normaliseSurface S).toSubmanifold.carrier
      (normaliseSurface S').toSubmanifold.carrier)
    (hgf : LeftInvOn g f (normaliseSurface S).toSubmanifold.carrier)
    (hgF : EqOn g id ((normaliseSurface S').toSubmanifold.carrier ∩ nearEdges m))
    (k : Square S) : f (squareVal k) ∈ range (squareVal (S := S')) := by
  obtain ⟨hk, hk'⟩ := squareVal_mem k
  suffices h : f (squareVal k) ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ) from
    ⟨⟨_, hf hk, h⟩, rfl⟩
  by_cases hF : f (squareVal k) ∈ nearEdges m
  · have h := hgF ⟨hf hk, hF⟩
    rw [hgf hk, id_eq] at h
    rw [← h]
    exact hk'
  · simp only [nearEdges, mem_ofPred_eq, not_or, not_lt] at hF
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, trivial⟩

/-- Near the bottom a collar profile is small. -/
theorem IsCollarProfile.exists_lt {c : ℝ} {σ : ℝ → ℝ} (hσ : IsCollarProfile c σ) {m : ℝ}
    (hm : 0 < m) :
    ∃ η > 0, ∀ r, 0 ≤ r → r < η → σ r = BordismB.collarProfile r ∧ σ r < m := by
  obtain ⟨η, hη, h⟩ := hσ.exists_eq
  refine ⟨min η m, lt_min hη hm, fun r hr hr' => ?_⟩
  have he := h r hr (hr'.trans_le (min_le_left _ _))
  refine ⟨he, ?_⟩
  rw [he]
  exact lt_of_le_of_lt (div_le_self hr (by linarith)) (hr'.trans_le (min_le_right _ _))

/-- The diffeomorphism of squares given by maps of normalised surfaces which fix the points near
the edges carries collars to collars. -/
theorem exists_squareDiffeomorph {S S' : Canon.TwoBordism M N} {m : ℝ} (hm : 0 < m)
    {f g : SurfaceAmbient → SurfaceAmbient}
    (hf : IsSignedMap f (normaliseSurface S).toSubmanifold (normaliseSurface S').toSubmanifold)
    (hg : IsSignedMap g (normaliseSurface S').toSubmanifold (normaliseSurface S).toSubmanifold)
    (hgf : LeftInvOn g f (normaliseSurface S).toSubmanifold.carrier)
    (hfg : LeftInvOn f g (normaliseSurface S').toSubmanifold.carrier)
    (hfF : EqOn f id ((normaliseSurface S).toSubmanifold.carrier ∩ nearEdges m))
    (hgF : EqOn g id ((normaliseSurface S').toSubmanifold.carrier ∩ nearEdges m)) :
    ∃ ψ : Square S ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ Square S',
      (∀ k, squareVal (ψ k) = f (squareVal k)) ∧ ∃ η : ℝ, 0 < η ∧
        (∀ p, p.1.1 0 < η → ψ (squareSourceCollar S p) = squareSourceCollar S' p) ∧
        (∀ p, p.1.1 0 < η → ψ (squareTargetCollar S p) = squareTargetCollar S' p) ∧
        (∀ p, p.1.1 0 < η → ψ (squareInCollar S p) = squareInCollar S' p) ∧
        ∀ p, p.1.1 0 < η → ψ (squareOutCollar S p) = squareOutCollar S' p := by
  refine ⟨domainDiffeomorph isSmoothDomain_squareVal (fun k => (squareVal_mem k).1)
    isSmoothDomain_squareVal (fun k => (squareVal_mem k).1) hf.2.1 hg.2.1
    (mapsTo_squareSet hm hf.1 hgf hgF) (mapsTo_squareSet hm hg.1 hfg hfF) hgf hfg,
    fun k => domainDiffeomorph_apply _ _ _ _ _ _ _ _ _ _ k, ?_⟩
  obtain ⟨η₁, hη₁, h₁⟩ := (isCollarProfile_square S).exists_lt hm
  obtain ⟨η₂, hη₂, h₂⟩ := (isCollarProfile_square S').exists_lt hm
  have hσ : ∀ r : EuclideanHalfSpace 1, r.1 0 < min η₁ η₂ →
      squareProfile S (halfLineCoord r) = squareProfile S' (halfLineCoord r) ∧
        squareProfile S (halfLineCoord r) < m := fun r hr => by
    have a₁ := h₁ _ (halfLineCoord_nonneg r) (hr.trans_le (min_le_left _ _))
    have a₂ := h₂ _ (halfLineCoord_nonneg r) (hr.trans_le (min_le_right _ _))
    exact ⟨a₁.1.trans a₂.1.symm, a₁.2⟩
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩ <;>
    refine isSmoothDomain_squareVal.injective
      ((domainDiffeomorph_apply _ _ _ _ _ _ _ _ _ _ _).trans ?_)
  · refine (hfF (x := squareVal (squareSourceCollar S p)) ⟨(squareVal_mem _).1, Or.inl (hσ p.1 hp).2⟩).trans ?_
    show (squareProfile S _, slabVal p.2) = (squareProfile S' _, slabVal p.2)
    rw [(hσ p.1 hp).1]
  · refine (hfF (x := squareVal (squareTargetCollar S p)) ⟨(squareVal_mem _).1, Or.inr (Or.inl ?_)⟩).trans ?_
    · show 1 - m < 1 - squareProfile S (halfLineCoord p.1)
      linarith [(hσ p.1 hp).2]
    show (1 - squareProfile S _, slabVal p.2) = (1 - squareProfile S' _, slabVal p.2)
    rw [(hσ p.1 hp).1]
  · refine (hfF (x := squareVal (squareInCollar S p)) ⟨(squareVal_mem _).1, Or.inr (Or.inr (Or.inl (hσ p.1 hp).2))⟩).trans ?_
    show swapLine BordismAmbient (squareProfile S _, sideVal X p.2) =
      swapLine BordismAmbient (squareProfile S' _, sideVal X p.2)
    rw [(hσ p.1 hp).1]
  · refine (hfF (x := squareVal (squareOutCollar S p)) ⟨(squareVal_mem _).1, Or.inr (Or.inr (Or.inr ?_))⟩).trans ?_
    · show 1 - m < 1 - squareProfile S (halfLineCoord p.1)
      linarith [(hσ p.1 hp).2]
    show swapLine BordismAmbient
        (reflectLine (ℝ × BordismAmbient) (squareProfile S _, sideVal Y p.2)) =
      swapLine BordismAmbient
        (reflectLine (ℝ × BordismAmbient) (squareProfile S' _, sideVal Y p.2))
    rw [(hσ p.1 hp).1]

/-- Equivalent 2-bordisms have equivalent squares. -/
theorem equiv_square {S S' : Canon.TwoBordism M N} (h : S.IsEquivalent S') :
    (square S).Equiv (square S') := by
  obtain ⟨m, hm, f, g, hf, hg, hgf, hfg, hfF, hgF⟩ :=
    exists_isDiffeomorphicRel_normaliseSurface h
  obtain ⟨ψ, -, hψ⟩ := exists_squareDiffeomorph hm hf hg hgf hfg hfF hgF
  exact ⟨ψ, hψ⟩

/-- Equivalent 2-bordisms of signed points have equivalent oriented squares. -/
theorem equiv_orientedSquare {X Y : BordismPoints ℤˣ} {M N : MooreBordism X Y}
    {S S' : Canon.TwoBordism M N} (h : S.IsEquivalent S') :
    (orientedSquare S).Equiv (orientedSquare S') := by
  obtain ⟨m, hm, f, g, hf, hg, hgf, hfg, hfF, hgF⟩ :=
    exists_isDiffeomorphicRel_normaliseSurface h
  obtain ⟨ψ, hψ', hψ⟩ := exists_squareDiffeomorph hm hf hg hgf hfg hfF hgF
  exact ⟨ψ, preserves_comap_domainMap contMDiff_squarePoint bijective_mfderiv_squarePoint
    contMDiff_squarePoint bijective_mfderiv_squarePoint ψ.contMDiff hf hψ', hψ⟩

/-- The class of bordisms with corners of a 2-cell. -/
def squareClass (x : TwoCell M N) : Unoriented.BordismB.TwoBordism.Class (slab M) (slab N) :=
  Quotient.liftOn x (fun S => Unoriented.BordismB.TwoBordism.Class.mk (square S))
    fun _ _ h => Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.2 (equiv_square h)

/-- The class of a 2-cell is that of the square of a representative. -/
theorem squareClass_mk (S : Canon.TwoBordism M N) :
    squareClass (TwoCell.mk S) = Unoriented.BordismB.TwoBordism.Class.mk (square S) :=
  rfl

/-- The class of oriented bordisms with corners of a 2-cell. -/
def orientedSquareClass {X Y : BordismPoints ℤˣ} {M N : MooreBordism X Y} (x : TwoCell M N) :
    BordismB.TwoBordism.Class (orientedSlab M) (orientedSlab N) :=
  Quotient.liftOn x (fun S => BordismB.TwoBordism.Class.mk (orientedSquare S))
    fun _ _ h => BordismB.TwoBordism.Class.mk_eq_mk_iff.2 (equiv_orientedSquare h)

/-- The oriented class of a 2-cell is that of the square of a representative. -/
theorem orientedSquareClass_mk {X Y : BordismPoints ℤˣ} {M N : MooreBordism X Y}
    (S : Canon.TwoBordism M N) :
    orientedSquareClass (TwoCell.mk S) = BordismB.TwoBordism.Class.mk (orientedSquare S) :=
  rfl

end Bridge.Bord2
