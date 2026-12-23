import Canon.GroupTheory.ConjInvariantHom
import Canon.Lemmas.FurtherTheory.CassonCore.SeparatingAnnuli
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.TorusCore
import Canon.Lemmas.FiniteTypeFoundations.Torelli.SeparatingTwist
import Canon.Lemmas.ModularGroup.Presentation
import Canon.Lemmas.Surface.CoreCocycleBasis
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.FurtherTheorems.SecondaryClass
import Canon.Surface.MeyerCocycle.Sanity
import Canon.Surface.SeparatingTwist.Sanity
import Canon.Surface.SymplecticBasis.Sanity

/-!
# Tests of the secondary class

* The pairing of a crossed homomorphism with itself: the cocycle identity, a value, and the change
  when the crossed homomorphism is changed by a coboundary.  Functions with the same coboundary
  agree on products of commutators.
* Clearing the denominators of a function on a subgroup: existence, uniqueness, and a value.
* The cocycles of a class differ by coboundaries.
* Secondary functions and classes of a closed surface: they are additive and invariant on the
  Johnson kernel and vanish on the third term of the lower central series of the Torelli group.
  The sphere, the torus and surfaces that are not compact have no secondary class.
* The torus: a secondary function of the class zero given by Rademacher's function, which has the
  values of every other one at the linear automorphisms.
-/

noncomputable section

namespace FurtherTheorems.SecondaryClassSanity

open scoped Manifold ContDiff MatrixGroups commutatorElement
open CategoryTheory AlgebraicTopology FiniteTypeFoundations SecondaryClass

section Pairing

variable {G : Type} [Group G] {A : Rep ℚ G} {B : LinearMap.BilinForm ℚ A}
  (k : groupCohomology.cocycles₁ A)

/-- **The cocycle identity**: for an invariant form the pairing is a two-cocycle. -/
theorem crossedPairing_cocycle (hB : ∀ φ u v, B (A.ρ φ u) (A.ρ φ v) = B u v) (φ ψ χ : G) :
    crossedPairing B k φ ψ + crossedPairing B k (φ * ψ) χ =
      crossedPairing B k ψ χ + crossedPairing B k φ (ψ * χ) := by
  have hk := (groupCohomology.mem_cocycles₁_iff _).1 k.2
  have h1 : k (φ * ψ)⁻¹ = A.ρ ψ⁻¹ (k φ⁻¹) + k ψ⁻¹ := by
    rw [mul_inv_rev]
    exact hk ψ⁻¹ φ⁻¹
  have h2 : k (ψ * χ) = A.ρ ψ (k χ) + k ψ := hk ψ χ
  have h3 : B (A.ρ ψ⁻¹ (k φ⁻¹)) (k χ) = B (k φ⁻¹) (A.ρ ψ (k χ)) := by
    rw [← hB ψ (A.ρ ψ⁻¹ (k φ⁻¹)) (k χ), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  simp only [crossedPairing, h1, h2, map_add, LinearMap.add_apply, h3]
  ring

/-- **The choice in the class of `k` is harmless**: if `k` is changed by the coboundary of a vector,
the pairing changes by the coboundary of a function that is zero where `k` is zero and the action is
trivial. -/
theorem crossedPairing_change (hB : ∀ φ u v, B (A.ρ φ u) (A.ρ φ v) = B u v)
    {k' : groupCohomology.cocycles₁ A} {u : A} (hk' : ∀ φ, k' φ = k φ + (A.ρ φ u - u)) :
    ∃ F : G → ℚ, (∀ φ ψ, F φ + F ψ - F (φ * ψ) =
        crossedPairing B k' φ ψ - crossedPairing B k φ ψ) ∧
      ∀ φ, k φ = 0 → A.ρ φ = 1 → F φ = 0 := by
  have hk := (groupCohomology.mem_cocycles₁_iff _).1 k.2
  have hinv : ∀ φ v w, B (A.ρ φ⁻¹ v) w = B v (A.ρ φ w) := fun φ v w => by
    rw [← hB φ (A.ρ φ⁻¹ v) w, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  refine ⟨fun φ => B u u - B u (A.ρ φ u) - B (k φ⁻¹) u - B u (k φ), fun φ ψ => ?_, fun φ h h1 => ?_⟩
  · have h1 : k (φ * ψ)⁻¹ = A.ρ ψ⁻¹ (k φ⁻¹) + k ψ⁻¹ := by
      rw [mul_inv_rev]
      exact hk ψ⁻¹ φ⁻¹
    have h2 : k (φ * ψ) = A.ρ φ (k ψ) + k φ := hk φ ψ
    simp only [crossedPairing, hk', h1, h2, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, hinv, map_mul, Module.End.mul_apply]
    ring
  · have e := groupCohomology.cocycles₁_map_inv k φ
    rw [h1, Module.End.one_apply, h, neg_zero] at e
    simp [h, h1, e]

/-- **A value**: for the inclusion of the lattice `ℤ²` in `ℚ²` and the determinant the pairing of
the two unit vectors is `-1`. -/
theorem crossedPairing_lattice :
    ∃ k : groupCohomology.cocycles₁ (Rep.trivial ℚ (Multiplicative (ℤ × ℤ)) (ℚ × ℚ)),
      (∀ x : ℤ × ℤ, k (Multiplicative.ofAdd x) = ((x.1 : ℚ), (x.2 : ℚ))) ∧
      ∀ B : LinearMap.BilinForm ℚ (ℚ × ℚ), (∀ u v, B u v = u.1 * v.2 - u.2 * v.1) →
        crossedPairing (A := Rep.trivial ℚ (Multiplicative (ℤ × ℤ)) (ℚ × ℚ)) B k
          (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) = -1 := by
  refine ⟨⟨fun x => (((Multiplicative.toAdd x).1 : ℚ), ((Multiplicative.toAdd x).2 : ℚ)),
    (groupCohomology.mem_cocycles₁_iff _).2 fun x y => ?_⟩, fun x => rfl, fun B hB => ?_⟩
  · simp [add_comm]
  · refine (hB _ _).trans ?_
    change ((-1 : ℤ) : ℚ) * ((1 : ℤ) : ℚ) - ((-0 : ℤ) : ℚ) * ((0 : ℤ) : ℚ) = -1
    norm_num

/-- **The cocycles of a class** differ by the coboundaries of functions. -/
theorem isCocycleOf_iff {e : groupCohomology (Rep.trivial ℚ G ℚ) 2} {c c' : G → G → ℚ}
    (h : IsCocycleOf e c) : IsCocycleOf e c' ↔
      ∃ F : G → ℚ, ∀ φ ψ, F φ + F ψ - F (φ * ψ) = c' φ ψ - c φ ψ := by
  obtain ⟨z, hz, rfl⟩ := h
  constructor
  · rintro ⟨z', hz', h⟩
    obtain ⟨F, hF⟩ := (groupCohomology.H2π_eq_iff z' z).1 h
    refine ⟨F, fun φ ψ => ?_⟩
    rw [← hz, ← hz']
    refine Eq.trans ?_ (congrFun hF (φ, ψ))
    change _ = F ψ - F (φ * ψ) + F φ
    ring
  · rintro ⟨F, hF⟩
    let b : groupCohomology.coboundaries₂ (Rep.trivial ℚ G ℚ) :=
      ⟨groupCohomology.d₁₂ (Rep.trivial ℚ G ℚ) F, F, rfl⟩
    refine ⟨z + groupCohomology.coboundariesToCocycles₂ _ b, fun φ ψ => ?_,
      (groupCohomology.H2π_eq_iff _ _).2 ?_⟩
    · change z (φ, ψ) + (F ψ - F (φ * ψ) + F φ) = _
      linarith [hF φ ψ, hz φ ψ]
    · convert b.2 using 1
      exact add_sub_cancel_left _ _

/-- **The choice of a function with a given coboundary is harmless** on products of commutators: two
such functions agree there. -/
theorem apply_eq_of_mem_commutator {D D' : G → ℚ}
    (h : ∀ φ ψ, D φ + D ψ - D (φ * ψ) = D' φ + D' ψ - D' (φ * ψ)) {a : G}
    (ha : a ∈ commutator G) : D a = D' a := by
  let F : G →* Multiplicative ℚ := MonoidHom.mk' (fun φ => Multiplicative.ofAdd (D φ - D' φ))
    fun φ ψ => congrArg Multiplicative.ofAdd (by
      change _ = D φ - D' φ + (D ψ - D' ψ)
      linarith [h φ ψ])
  exact sub_eq_zero.1 (congrArg Multiplicative.toAdd
    (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker F ha)))

end Pairing

section Multiple

variable {G : Type*} [Group G] {N : Subgroup G} {D : G → ℚ} {d d' : N →* Multiplicative ℤ}

/-- The trivial homomorphism comes from the functions that vanish on the subgroup and from no other
ones. -/
theorem isIntegralMultipleOn_one_iff :
    IsIntegralMultipleOn D (1 : N →* Multiplicative ℤ) ↔ ∀ a : N, D a = 0 := by
  constructor
  · rintro ⟨n, -, h⟩ a
    simpa using h a
  · exact fun h => ⟨1, ⟨fun a => ⟨0, by simp [h a]⟩, fun _ _ => one_le⟩, fun a => by simp [h a]⟩

/-- **No constant is left free**: the function determines the homomorphism. -/
theorem isIntegralMultipleOn_unique (h : IsIntegralMultipleOn D d)
    (h' : IsIntegralMultipleOn D d') : d = d' := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨n', hn', h'⟩ := h'
  obtain rfl := hn.unique hn'
  exact MonoidHom.ext fun a => Multiplicative.toAdd.injective
    ((Int.cast_inj (α := ℚ)).1 ((h a).trans (h' a).symm))

/-- **Integral functions are kept**: a homomorphism to the integers comes from itself. -/
theorem isIntegralMultipleOn_self (h : ∀ a : N, D a = (Multiplicative.toAdd (d a) : ℤ)) :
    IsIntegralMultipleOn D d :=
  ⟨1, ⟨fun a => ⟨_, by simpa using (h a).symm⟩, fun _ _ => one_le⟩, fun a => by simp [h]⟩

/-- **Existence**: if the function is additive on the subgroup and some multiple has integral values
there, it gives a homomorphism to the integers. -/
theorem exists_isIntegralMultipleOn (hD : ∀ a b : N, D ↑(a * b) = D a + D b) {m : ℕ+}
    (h : ∀ a : N, ∃ z : ℤ, (z : ℚ) = m * D a) :
    ∃ d : N →* Multiplicative ℤ, IsIntegralMultipleOn D d := by
  classical
  have hex : ∃ n : ℕ+, ∀ a : N, ∃ z : ℤ, (z : ℚ) = n * D a := ⟨m, h⟩
  choose z hz using PNat.find_spec hex
  refine ⟨MonoidHom.mk' (fun a => Multiplicative.ofAdd (z a)) fun a b =>
    congrArg Multiplicative.ofAdd ((Int.cast_inj (α := ℚ)).1 ?_), PNat.find hex,
    ⟨PNat.find_spec hex, fun n hn => PNat.find_min' hex hn⟩, hz⟩
  refine (hz _).trans ?_
  rw [hD, mul_add, ← hz, ← hz, ← Int.cast_add]
  rfl

/-- **A value**: half the identity of the integers gives the identity. -/
theorem isIntegralMultipleOn_half :
    IsIntegralMultipleOn (N := (⊤ : Subgroup (Multiplicative ℤ)))
      (fun x => ((Multiplicative.toAdd x : ℤ) : ℚ) / 2) (Subgroup.subtype ⊤) := by
  have h2 : ∀ x : ℤ, (x : ℚ) = ((2 : ℕ+) : ℕ) * (x / 2) := fun x => by
    rw [PNat.val_ofNat, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  refine ⟨2, ⟨fun a => ⟨_, h2 _⟩, fun n hn => ?_⟩, fun a => h2 _⟩
  obtain ⟨z, hz⟩ := hn ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩
  have h : z * 2 = n := by
    rw [← Int.cast_inj (α := ℚ), Int.cast_mul, hz]
    simp
  have := n.pos
  exact (PNat.coe_le_coe _ _).1 (by rw [PNat.val_ofNat]; omega)

end Multiple

section Closed

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}
  {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}

omit [T2Space S] in
/-- **The link with the contraction cocycle**: Morita's product `k(φ⁻¹) · k(ψ)` is the pairing for
the form `(u, v) ↦ ω(C u, C v)`, `C` the contraction. -/
theorem contractionCocycle_eq_crossedPairing
    (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
    (k : groupCohomology.cocycles₁ (rationalTripleModule o)) (φ ψ : Surface.Mod o (∅ : Set S)) :
    contractionCocycle o Q k (φ, ψ) = crossedPairing ((Q.baseChange ℚ).comp
      (exteriorPower.tripleContraction (Q.baseChange ℚ))
      (exteriorPower.tripleContraction (Q.baseChange ℚ))) k φ ψ :=
  rfl

omit [T2Space S] in
/-- The signature is zero when one of the two classes lies in the Torelli group. -/
theorem signature_eq_zero {a : Surface.Mod o (∅ : Set S)} (ha : a ∈ Surface.torelliGroup o)
    (φ : Surface.Mod o (∅ : Set S)) :
    Surface.HomeoMod.homologySignature o b
        (Surface.Mod.toHomeoMod o ∅ a, Surface.Mod.toHomeoMod o ∅ φ) = 0 ∧
      Surface.HomeoMod.homologySignature o b
        (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ a) = 0 := by
  have h := (Surface.SymplecticBasisSanity.mem_torelliGroup_iff_homologyAction_eq_one o a).1 ha
  refine ⟨Surface.MeyerCocycleSanity.meyerCocycle_eq_zero_of_homologyAction_eq_one o b h _, ?_⟩
  have e : Surface.realHomologyMatrix o b (Surface.Mod.toHomeoMod o ∅ a) = 1 :=
    Units.ext (by simp [Surface.realHomologyMatrix, h])
  rw [Surface.HomeoMod.homologySignature]
  split
  · exact (congrArg (Matrix.meyerSignature _)
      (Subtype.ext (by simp [e]) : _ = (1 : Matrix.symplecticGroup (Fin g) ℝ))).trans
        (Matrix.MeyerSignatureSanity.meyerSignature_one_right _)
  · rfl

variable {e : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) 2}
  {D : Surface.Mod o (∅ : Set S) → ℚ}

omit [T2Space S] in
/-- The signature is the same in each symplectic basis. -/
theorem signatureCocycle_eq
    {b' : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hb : Surface.IsSymplecticBasis o b) (hb' : Surface.IsSymplecticBasis o b') :
    signatureCocycle o b = signatureCocycle o b' :=
  funext fun _ => funext fun _ => congrArg (fun n : ℤ => -3 * (n : ℚ))
    (Surface.homologySignature_eq_of_isSymplecticBasis hb hb' _)

/-- **The symplectic basis does not matter**: a secondary function has the coboundary asked for in
each of them. -/
theorem isSecondaryFunction_iff (hS : Surface.IsOfType S g 0 0)
    (hb : Surface.IsSymplecticBasis o b) : IsSecondaryFunction o e D ↔
      ∃ (k : groupCohomology.cocycles₁ (rationalTripleModule o))
        (B : LinearMap.BilinForm ℚ (rationalTripleModule o)),
      (∀ a ∈ Surface.separatingTwistSubgroup o, k a = 0) ∧
      (∀ φ u v, B ((rationalTripleModule o).ρ φ u) ((rationalTripleModule o).ρ φ v) = B u v) ∧
      IsCocycleOf e (crossedPairing B k) ∧ IsCocycleOf e (signatureCocycle o b) ∧
      ∀ φ ψ, D φ + D ψ - D (φ * ψ) = crossedPairing B k φ ψ - signatureCocycle o b φ ψ := by
  constructor
  · rintro ⟨g', b', k, B, -, hb', h⟩
    have e := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis b)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at e
    obtain rfl : g' = g := by omega
    rw [signatureCocycle_eq hb' hb] at h
    exact ⟨k, B, h⟩
  · rintro ⟨k, B, h⟩
    exact ⟨g, b, k, B, hS, hb, h⟩

/-- **On the Johnson kernel a secondary function is additive**, also with a factor outside the
kernel, on either side. -/
theorem IsSecondaryFunction.apply_mul (h : IsSecondaryFunction o e D)
    {a : Surface.Mod o (∅ : Set S)} (ha : a ∈ Surface.separatingTwistSubgroup o)
    (φ : Surface.Mod o (∅ : Set S)) : D (a * φ) = D a + D φ ∧ D (φ * a) = D φ + D a := by
  obtain ⟨g, b, k, B, hS, -, hk, -, -, -, hD⟩ := h
  have := hS.compactSpace
  have := hS.connectedSpace
  obtain ⟨s1, s2⟩ := signature_eq_zero (b := b) (separatingTwistSubgroup_le_torelliGroup o ha) φ
  have e1 : crossedPairing B k a φ = 0 := by
    rw [crossedPairing, hk _ (inv_mem ha)]
    exact LinearMap.map_zero₂ B _
  have e2 : crossedPairing B k φ a = 0 := by
    rw [crossedPairing, hk _ ha]
    exact map_zero (B _)
  have h1 := hD a φ
  have h2 := hD φ a
  rw [e1, signatureCocycle, s1, Int.cast_zero, mul_zero, sub_zero] at h1
  rw [e2, signatureCocycle, s2, Int.cast_zero, mul_zero, sub_zero] at h2
  exact ⟨by linarith, by linarith⟩

/-- **A secondary function is invariant under conjugation** on the Johnson kernel. -/
theorem IsSecondaryFunction.apply_conj (h : IsSecondaryFunction o e D)
    {a : Surface.Mod o (∅ : Set S)} (ha : a ∈ Surface.separatingTwistSubgroup o)
    (φ : Surface.Mod o (∅ : Set S)) : D (φ * a * φ⁻¹) = D a := by
  have hN := Surface.SeparatingTwistSanity.separatingTwistSubgroup_normal (o := o)
  have h1 := (IsSecondaryFunction.apply_mul h (hN.conj_mem a ha φ) φ).1
  rw [inv_mul_cancel_right, (IsSecondaryFunction.apply_mul h ha φ).2] at h1
  linarith

/-- **A secondary function vanishes on the third term** of the lower central series of the Torelli
group. -/
theorem IsSecondaryFunction.apply_eq_zero (h : IsSecondaryFunction o e D)
    {χ : Surface.Mod o (∅ : Set S)} (hχ : χ ∈ (Surface.torelliGroup o).lowerCentralSeries 2) :
    D χ = 0 := by
  obtain ⟨g, b, k, B, -, -, -, -, -, -, hD⟩ := h
  have hact : ∀ {a : Surface.Mod o (∅ : Set S)}, a ∈ Surface.torelliGroup o →
      (rationalTripleModule o).ρ a = 1 := fun {a} ha => by
    change exteriorPower.map 3 _ = _
    simp [(Surface.SymplecticBasisSanity.mem_torelliGroup_iff_homologyAction_eq_one o a).1 ha,
      Module.End.one_eq_id]
  have hk : ∀ {a}, a ∈ Surface.torelliGroup o → ∀ φ, k (a * φ) = k φ + k a := fun {a} ha φ => by
    have := (groupCohomology.mem_cocycles₁_iff _).1 k.2 a φ
    rwa [hact ha] at this
  have h1 : k 1 = 0 := groupCohomology.cocycles₁_map_one k
  have hmul : ∀ {a c : Surface.Mod o (∅ : Set S)}, a ∈ Surface.torelliGroup o →
      c ∈ Surface.torelliGroup o → D (a * c) = D a + D c + B (k a) (k c) := fun {a c} ha hc => by
    have e := groupCohomology.cocycles₁_map_inv k a
    rw [hact ha, Module.End.one_apply] at e
    have := hD a c
    rw [crossedPairing, signatureCocycle, e, (signature_eq_zero ha c).1, map_neg,
      LinearMap.neg_apply] at this
    simp only [Int.cast_zero, mul_zero, sub_zero] at this
    linarith
  have hD1 : D 1 = 0 := by
    have := hmul (one_mem _) (one_mem (Surface.torelliGroup o))
    rw [h1, map_zero, mul_one] at this
    linarith
  let W : Subgroup (Surface.Mod o (∅ : Set S)) :=
    { carrier := {a | a ∈ Surface.torelliGroup o ∧ k a = 0}
      one_mem' := ⟨one_mem _, h1⟩
      mul_mem' := fun {a c} ha hc => ⟨mul_mem ha.1 hc.1, by rw [hk ha.1, ha.2, hc.2, add_zero]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have := hk ha.1 a⁻¹
        rw [mul_inv_cancel, h1, ha.2, add_zero] at this
        exact this.symm⟩ }
  let V : Subgroup (Surface.Mod o (∅ : Set S)) :=
    { carrier := {a | a ∈ W ∧ D a = 0}
      one_mem' := ⟨one_mem _, hD1⟩
      mul_mem' := fun {a c} ha hc => ⟨mul_mem ha.1 hc.1, by
        rw [hmul ha.1.1 hc.1.1, ha.2, hc.2, ha.1.2, map_zero, LinearMap.zero_apply]
        simp⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have := hmul ha.1.1 (inv_mem ha.1.1)
        rw [mul_inv_cancel, hD1, ha.2, ha.1.2, map_zero, LinearMap.zero_apply] at this
        linarith⟩ }
  have key : ∀ {a c : Surface.Mod o (∅ : Set S)}, a ∈ Surface.torelliGroup o →
      c ∈ Surface.torelliGroup o → ⁅a, c⁆ ∈ W := fun {a c} ha hc => by
    have hm : ⁅a, c⁆ ∈ Surface.torelliGroup o := by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem ha hc) (inv_mem ha)) (inv_mem hc)
    refine ⟨hm, ?_⟩
    have e : ⁅a, c⁆ * (c * a) = a * c := by rw [commutatorElement_def]; group
    have h2 := hk hm (c * a)
    rw [e, hk ha, hk hc, add_comm (k c)] at h2
    exact left_eq_add.1 h2
  have hW : (Surface.torelliGroup o).lowerCentralSeries 1 ≤ W := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
    exact Subgroup.commutator_le.2 fun a ha c hc => key ha hc
  have hV : (Surface.torelliGroup o).lowerCentralSeries 2 ≤ V := by
    rw [Subgroup.lowerCentralSeries_succ]
    refine Subgroup.commutator_le.2 fun a ha c hc => ?_
    obtain ⟨ha, ha0⟩ := hW ha
    have hm := key ha hc
    refine ⟨hm, ?_⟩
    have e : ⁅a, c⁆ * (c * a) = a * c := by rw [commutatorElement_def]; group
    have h2 := hmul hm.1 (mul_mem hc ha)
    rw [e, hmul ha hc, hmul hc ha, hm.2, ha0] at h2
    simp only [map_zero, LinearMap.zero_apply, add_zero] at h2
    linarith
  exact (hV hχ).2

variable {d : Surface.separatingTwistSubgroup o →* Multiplicative ℤ}

/-- **Invariance**: a secondary class lies in `H¹(𝒦; ℤ)` invariant under the mapping class group. -/
theorem IsSecondaryClass.mem_conjInvariantHoms (h : IsSecondaryClass o d) :
    d ∈ (Surface.separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ) := by
  obtain ⟨_, D, -, hD, n, -, h⟩ := h
  intro φ a c hc
  refine Multiplicative.toAdd.injective ((Int.cast_inj (α := ℚ)).1 ?_)
  rw [h, h, hc, IsSecondaryFunction.apply_conj hD a.2]

/-- **A secondary class vanishes on the third term** of the lower central series of the Torelli
group. -/
theorem IsSecondaryClass.apply_eq_one (h : IsSecondaryClass o d)
    {a : Surface.separatingTwistSubgroup o}
    (ha : (a : Surface.Mod o (∅ : Set S)) ∈ (Surface.torelliGroup o).lowerCentralSeries 2) :
    d a = 1 := by
  obtain ⟨_, D, -, hD, n, -, h⟩ := h
  refine Multiplicative.toAdd.injective ((Int.cast_inj (α := ℚ)).1 ?_)
  rw [h, IsSecondaryFunction.apply_eq_zero hD ha]
  simp

/-- **Off the closed surfaces of genus at least two there is none**: the sphere, the torus and the
surfaces that are not compact have no secondary class. -/
theorem not_isSecondaryClass (hS : ∀ g, 2 ≤ g → ¬ Surface.IsOfType S g 0 0) :
    ¬ IsSecondaryClass o d := by
  rintro ⟨-, -, ⟨g, -, -, -, hg, h, -⟩, -⟩
  exact hS g hg h

end Closed

section Torus

open Manifold Manifold.FlatTorus Surface.FlatTorusExample FiniteTypeFoundations.TorusSignature

/-- The mapping class of the linear automorphism of the flat torus with a given matrix. -/
def matrixClass : SL(2, ℤ) →* TorusMod where
  toFun A := QuotientGroup.mk ⟨(matrixDiffeo A).toHomeomorph,
    ⟨⟨(matrixDiffeo A).contMDiff, (matrixDiffeo A).symm.contMDiff, preserves_matrixDiffeo A⟩,
      (member _ (preserves_matrixDiffeo A)).2.2.1⟩, Set.image_empty _⟩
  map_one' := congrArg QuotientGroup.mk (Subtype.ext (Homeomorph.ext fun q => matrixMap_one q))
  map_mul' A B := congrArg QuotientGroup.mk (Subtype.ext (Homeomorph.ext fun q =>
    matrixMap_mul A.1 B.1 q))

/-- Its action on the homology is the matrix. -/
theorem circleHom_matrixClass (A : SL(2, ℤ)) : circleHom (matrixClass A) = A := by
  refine Subtype.ext ?_
  show circleMatrix _ = _
  rw [circleMatrix]
  have h := toMatrix_circleBasis_matrixContinuousMap A.1
  refine (congrArg (fun M => Matrix.submatrix M
    (finSumFinEquiv (m := 1) (n := 1)).symm (finSumFinEquiv (m := 1) (n := 1)).symm) h).trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sumMatrix, finSumFinEquiv, Fin.addCases, Matrix.fromBlocks, Matrix.intCast_apply]

/-- An additive function on `SL(2, ℤ)` is zero, as elements of finite order generate the group. -/
theorem eq_zero_of_additive {f : SL(2, ℤ) → ℚ} (hf : ∀ A B, f (A * B) = f A + f B)
    (A : SL(2, ℤ)) : f A = 0 := by
  let F : SL(2, ℤ) →* Multiplicative ℚ := MonoidHom.mk' (fun A => Multiplicative.ofAdd (f A))
    fun A B => congrArg Multiplicative.ofAdd (hf A B)
  have htors : ∀ {B : SL(2, ℤ)} {n : ℕ}, n ≠ 0 → B ^ n = 1 → F B = 1 := fun {B n} hn hB => by
    have h := congrArg Multiplicative.toAdd
      ((map_pow F B n).symm.trans ((congrArg F hB).trans (map_one F)))
    rw [toAdd_pow] at h
    exact Multiplicative.toAdd.injective ((smul_eq_zero.1 h).resolve_left hn)
  have hS : F ModularGroup.S = 1 := htors (n := 4) (by norm_num) (by decide)
  have hST := htors (n := 6) (B := ModularGroup.S * ModularGroup.T) (by norm_num) (by decide)
  rw [map_mul, hS, one_mul] at hST
  exact congrArg Multiplicative.toAdd
    (DFunLike.congr_fun (ModularGroup.monoidHom_ext (g := 1) hS hST) A)

/-- The flat torus is a closed surface of genus one. -/
theorem isOfType_flatTorus : Surface.IsOfType (FlatTorus 2) 1 0 0 :=
  Surface.isOfType_torus.of_homeomorph toCircles.symm

/-- **An example**: on the torus minus Rademacher's function of the matrix on the homology, with a
correction by signs, is a secondary function of the class zero. -/
theorem isSecondaryFunction_torusCore :
    IsSecondaryFunction (FlatTorus.orientation 2) 0 torusCore := by
  have h0 : IsCocycleOf (G := TorusMod) 0 (crossedPairing
      (A := rationalTripleModule (FlatTorus.orientation 2)) 0 0) := ⟨0, fun _ _ => rfl, map_zero _⟩
  have hD : ∀ φ ψ : TorusMod, torusCore φ + torusCore ψ - torusCore (φ * ψ) =
      crossedPairing (A := rationalTripleModule (FlatTorus.orientation 2)) 0 0 φ ψ -
        signatureCocycle (FlatTorus.orientation 2) circleBasis φ ψ := fun φ ψ => by
    rw [torusCore_coboundary, crossedPairing, signatureCocycle]
    simp
  refine ⟨1, circleBasis, 0, 0, isOfType_flatTorus,
    Surface.SymplecticBasisSanity.isSymplecticBasis_circleBasis, fun _ _ => rfl,
    fun _ _ _ => rfl, h0, (isCocycleOf_iff h0).2 ⟨fun φ => -torusCore φ, fun φ ψ => ?_⟩, hD⟩
  linarith [hD φ ψ]

/-- **The values on the torus**: every secondary function has those of the example at the classes of
the linear automorphisms. -/
theorem IsSecondaryFunction.apply_matrixClass
    {e : groupCohomology (Rep.trivial ℚ TorusMod ℚ) 2} {D : TorusMod → ℚ}
    (h : IsSecondaryFunction (FlatTorus.orientation 2) e D) (A : SL(2, ℤ)) :
    D (matrixClass A) = core A := by
  obtain ⟨g, b, k, B, -, hb, -, -, -, -, hD⟩ := h
  obtain rfl : g = 1 := by
    have := (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis circleBasis)
    simp at this
    omega
  let c := circleBasis.baseChange ℚ
  have := Module.Finite.of_basis c
  have := Module.Free.of_basis c
  have hsub : Subsingleton (rationalTripleModule (FlatTorus.orientation 2)) :=
    Module.finrank_zero_iff.1 ((exteriorPower.finrank_eq ℚ 3).trans (by
      rw [Module.finrank_eq_card_basis c]
      simp))
  have h0 : ∀ φ ψ, crossedPairing B k φ ψ = 0 := fun φ ψ => by
    rw [crossedPairing, Subsingleton.elim (k ψ) 0]
    exact map_zero (B _)
  refine sub_eq_zero.1 (eq_zero_of_additive (f := fun A => D (matrixClass A) - core A)
    (fun A C => ?_) A)
  have h1 := hD (matrixClass A) (matrixClass C)
  have h3 := torusCore_coboundary (matrixClass A) (matrixClass C)
  rw [h0, signatureCocycle, Surface.homologySignature_eq_of_isSymplecticBasis hb
    Surface.SymplecticBasisSanity.isSymplecticBasis_circleBasis, zero_sub, neg_mul, neg_neg,
    ← h3] at h1
  simp only [torusCore, ← map_mul, circleHom_matrixClass] at h1 ⊢
  linarith

/-- Every secondary function of the torus is `2` at the twist and `-3` at the quarter turn. -/
theorem IsSecondaryFunction.apply_twist {e : groupCohomology (Rep.trivial ℚ TorusMod ℚ) 2}
    {D : TorusMod → ℚ} (h : IsSecondaryFunction (FlatTorus.orientation 2) e D) :
    D (matrixClass ModularGroup.T) = 2 ∧ D (matrixClass ModularGroup.S) = -3 := by
  rw [IsSecondaryFunction.apply_matrixClass h, IsSecondaryFunction.apply_matrixClass h, core_T]
  exact ⟨rfl, by norm_num [core, Matrix.SpecialLinearGroup.rademacherPhi, ModularGroup.coe_S,
    dedekindSum, Int.sign_eq_one_of_pos (two_pos : (0 : ℤ) < 2)]⟩

end Torus

end FurtherTheorems.SecondaryClassSanity

end
