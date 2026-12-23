/-
The centre of the mapping class group of a closed surface and its hyperelliptic involutions.
-/
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Bridge.Proofs.Surface.ModelOther
import Canon.Lemmas.Surface.DiscType
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Hyperelliptic
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.Central
import Canon.Surface.Hyperelliptic

/-!
# The centre of the mapping class group of a closed surface

In genus zero and from genus three on the centre is trivial.  In genus one and two it has two
elements, and the other one is the class of every hyperelliptic involution.  The other part of the library
has the ingredients: a central class keeps every character of the fundamental group, at most one
non-trivial class does so, and none from genus three on.  Genus one is added here: there the
fundamental group is abelian, and a hyperelliptic involution inverts it.

## Main results

* `Canon.QuantumRep.center_eq_zpowers_of_genus`: the centre in genus one and two, in the terms
  of the other part of the library.
* `Surface.isHyperellipticInvolution_iff_other`: hyperelliptic involutions in the two parts of the library.
* `Surface.ClosedOriented.center_mod`: the centre of `Surface.Mod` in every genus.
* `Surface.ClosedOriented.existsUnique_isHyperellipticInvolution`: there is exactly one
  hyperelliptic involution in genus one and two.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Canon.QuantumRep

open CharacterVariety.CharacterRigidity

variable {T : ClosedOrientedManifold 2} [ConnectedSpace T.carrier]

/-- In genus one a hyperelliptic class fixes every character and is not trivial: on the abelian
fundamental group it is the inversion. -/
theorem isCharacterFixing_and_ne_one_of_genus_one
    (hg : IsSurfaceOfType 1 0 T.carrier)
    {ι : MappingClassGroup T.orientation (∅ : Set T.carrier)}
    (hι : MappingClassGroup.IsHyperellipticInvolution 1 ι) :
    IsCharacterFixing ι ∧ ι ≠ 1 := by
  obtain ⟨φ, hφ, rfl⟩ := hι
  obtain ⟨x⟩ : Nonempty T.carrier := ConnectedSpace.toNonempty
  obtain ⟨θ, hθ⟩ := exists_isLoopInducedBy φ x
  obtain ⟨e₁⟩ := nonempty_mulEquiv_surfaceGroup hg x
  obtain ⟨e₂⟩ := CharacterVariety.nonempty_mulEquiv_orientableWord_one
  let e : FundamentalGroup T.carrier x ≃* Multiplicative (ℤ × ℤ) := e₁.trans e₂
  have hneg : ∀ a, θ a = a⁻¹ := fun a => by
    obtain ⟨F, hF⟩ : ∃ F : Abelianization (FundamentalGroup T.carrier x) →*
        Multiplicative (ℤ × ℤ), ∀ b, F (Abelianization.of b) = e b :=
      ⟨Abelianization.lift e.toMonoidHom, fun b => Abelianization.lift_apply_of _ b⟩
    refine e.injective ?_
    rw [← hF, abelianization_of_apply_eq_inv hφ hθ, map_inv, hF, map_inv]
  refine ⟨isCharacterFixing_of_isLoopInducedBy hθ fun σ a => ?_, fun hone => ?_⟩
  · rw [hneg, map_inv]
    exact CharacterVariety.CharacterRigidity.sTr_inv _
  obtain ⟨v, hv⟩ := ((isLoopInducedBy_id (x := x)).of_homotopic (f := markedMap φ) (by
    rw [show ContinuousMap.id T.carrier = markedMap (1 : markedDiffeomorphismGroup
      T.orientation (∅ : Set T.carrier)) from rfl]
    exact homotopic_of_mk_eq (by rw [hone, map_one]))).exists_conj hθ
  have h := congrArg e (hv (e.symm (Multiplicative.ofAdd (1, 0))))
  rw [hneg] at h
  simp only [MonoidHom.id_apply, map_mul, map_inv, MulEquiv.apply_symm_apply,
    mul_inv_cancel_comm] at h
  have h' : -(1 : ℤ) = 1 := congrArg (fun z => (Multiplicative.toAdd z).1) h
  omega

/-- In genus one and two there is a hyperelliptic class, and every one has order two and
generates the centre of the mapping class group. -/
theorem center_eq_zpowers_of_genus {g : ℕ} (hg : IsSurfaceOfType g 0 T.carrier)
    (h : g = 1 ∨ g = 2) :
    (∃ ι : MappingClassGroup T.orientation (∅ : Set T.carrier),
      MappingClassGroup.IsHyperellipticInvolution g ι) ∧
    ∀ ι : MappingClassGroup T.orientation (∅ : Set T.carrier),
      MappingClassGroup.IsHyperellipticInvolution g ι →
        orderOf ι = 2 ∧
          Subgroup.center (MappingClassGroup T.orientation (∅ : Set T.carrier)) =
            Subgroup.zpowers ι := by
  have hall : ∀ ι : MappingClassGroup T.orientation (∅ : Set T.carrier),
      MappingClassGroup.IsHyperellipticInvolution g ι → IsCharacterFixing ι ∧ ι ≠ 1 := by
    rcases h with rfl | rfl
    · exact fun ι hι => isCharacterFixing_and_ne_one_of_genus_one hg hι
    · exact (exists_and_forall_isHyperellipticInvolution_two T hg).2
  refine ⟨StandardSurface.exists_isHyperellipticInvolution T hg, fun ι hι => ?_⟩
  obtain ⟨hfix, hne⟩ := hall ι hι
  exact _root_.QuantumRep.AsymptoticFaithfulness.orderOf_and_center_eq_zpowers T (by omega) hg hι
    hfix hne

end Canon.QuantumRep

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- Hyperelliptic involutions of a closed oriented surface are those of a diffeomorphic surface
of the other part of the library. -/
theorem isHyperellipticInvolution_iff_other (Sg : ClosedOriented S g)
    {T : Canon.ClosedOrientedManifold 2} (Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier)
    (hΦ : Sg.orientation.Preserves (Manifold.Orientation.ofOther T.orientation) Φ)
    (ι : Mod Sg.orientation (∅ : Set S)) :
    IsHyperellipticInvolution Sg ι ↔
      Canon.MappingClassGroup.IsHyperellipticInvolution g
        (modEquivOtherOfDiffeomorph Φ hΦ ι) := by
  have hT : Canon.IsSurfaceOfType g 0 T.carrier :=
    (Sg.isOfType.of_homeomorph Φ.toHomeomorph).isSurfaceOfType_other
  let oT := Manifold.Orientation.ofOther T.orientation
  let D : diffeoGroup Sg.orientation (∅ : Set S) ≃*
      Canon.markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier) :=
    (diffeoGroupCongr Φ hΦ).trans (diffeoGroupEquivOther oT ∅)
  have hDapp : ∀ (τ : diffeoGroup Sg.orientation (∅ : Set S)) (y : T.carrier),
      (D τ : T.carrier ≃ₜ T.carrier) y = Φ ((τ : S ≃ₜ S) (Φ.symm y)) := fun _ _ => rfl
  have key : ∀ τ : diffeoGroup Sg.orientation (∅ : Set S),
      IsHyperellipticDiffeo Sg τ ↔ Canon.IsHyperellipticDiffeomorphism g (D τ) := fun τ => by
    have hfix : Function.fixedPoints (D τ : T.carrier ≃ₜ T.carrier) =
        Φ '' Function.fixedPoints (τ : S ≃ₜ S) := by
      ext y
      refine ⟨fun hy => ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩, ?_⟩
      · show (τ : S ≃ₜ S) (Φ.symm y) = Φ.symm y
        exact ((Φ.symm_apply_apply _).symm.trans (congrArg Φ.symm (hDapp τ y).symm)).trans
          (congrArg Φ.symm hy)
      · rintro ⟨x, hx, rfl⟩
        show (D τ : T.carrier ≃ₜ T.carrier) (Φ x) = Φ x
        rw [hDapp, Φ.symm_apply_apply]
        exact congrArg Φ hx
    have hinv : (∀ x, (τ : S ≃ₜ S) ((τ : S ≃ₜ S) x) = x) ↔ τ * τ = 1 :=
      ⟨fun h => Subtype.ext (Homeomorph.ext h),
        fun h x => congrArg (fun f : diffeoGroup Sg.orientation (∅ : Set S) =>
          (f : S ≃ₜ S) x) h⟩
    rw [IsHyperellipticDiffeo, Canon.IsHyperellipticDiffeomorphism, hfix,
      Set.ncard_image_of_injective _ (EquivLike.injective Φ), ← map_mul,
      EmbeddingLike.map_eq_one_iff, hinv]
    exact ⟨fun h => ⟨hT, h⟩, fun h => h.2⟩
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨D τ, (key τ).1 hτ, rfl⟩
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨τ, rfl⟩ := D.surjective φ
    exact ⟨τ, (key τ).2 hφ, (modEquivOtherOfDiffeomorph Φ hΦ).injective h⟩

/-- The centre of the mapping class group of a closed oriented surface: trivial in genus zero
and from genus three on; in genus one and two generated by any hyperelliptic involution, which
exists and has order two. -/
theorem ClosedOriented.center_mod (Sg : ClosedOriented S g) :
    (g = 0 ∨ 3 ≤ g → Subgroup.center (Mod Sg.orientation (∅ : Set S)) = ⊥) ∧
    (g = 1 ∨ g = 2 →
      (∃ ι : Mod Sg.orientation (∅ : Set S), IsHyperellipticInvolution Sg ι) ∧
      ∀ ι : Mod Sg.orientation (∅ : Set S), IsHyperellipticInvolution Sg ι →
        orderOf ι = 2 ∧
          Subgroup.center (Mod Sg.orientation (∅ : Set S)) = Subgroup.zpowers ι) := by
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  obtain ⟨T, Φ, hΦ⟩ :=
    Sg.orientation.exists_closedOrientedManifold_other finrank_euclideanSpace_fin
  have hty : IsOfType T.carrier g 0 0 := Sg.isOfType.of_homeomorph Φ.toHomeomorph
  have := hty.connectedSpace
  have hT := hty.isSurfaceOfType_other
  let M := modEquivOtherOfDiffeomorph Φ hΦ
  have hcentre : ∀ c : Mod Sg.orientation (∅ : Set S),
      c ∈ Subgroup.center (Mod Sg.orientation (∅ : Set S)) ↔
        M c ∈ Subgroup.center (Canon.MappingClassGroup T.orientation (∅ : Set T.carrier)) :=
    fun c => by
      simp only [Subgroup.mem_center_iff, M.surjective.forall, ← map_mul, M.injective.eq_iff]
  refine ⟨fun h => (Subgroup.eq_bot_iff_forall _).2 fun c hc => ?_, fun h => ?_⟩
  · rw [hcentre, QuantumRep.AsymptoticFaithfulness.center_eq_bot_of_genus T hT h,
      Subgroup.mem_bot] at hc
    exact M.map_eq_one_iff.1 hc
  obtain ⟨⟨κ, hκ⟩, hall⟩ := Canon.QuantumRep.center_eq_zpowers_of_genus hT h
  refine ⟨⟨M.symm κ, (isHyperellipticInvolution_iff_other Sg Φ hΦ _).2 ?_⟩, fun ι hι => ?_⟩
  · change Canon.MappingClassGroup.IsHyperellipticInvolution g (M (M.symm κ))
    rwa [M.apply_symm_apply]
  obtain ⟨hord, hgen⟩ := hall (M ι) ((isHyperellipticInvolution_iff_other Sg Φ hΦ ι).1 hι)
  refine ⟨(M.orderOf_eq ι).symm.trans hord, Subgroup.ext fun c => ?_⟩
  rw [hcentre, hgen, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
  simp only [← map_zpow, M.injective.eq_iff]

/-- In genus one and two there is **exactly one hyperelliptic involution**. -/
theorem ClosedOriented.existsUnique_isHyperellipticInvolution (Sg : ClosedOriented S g)
    (hg : g = 1 ∨ g = 2) :
    ∃! ι : Mod Sg.orientation (∅ : Set S), IsHyperellipticInvolution Sg ι := by
  obtain ⟨⟨ι, hι⟩, h⟩ := Sg.center_mod.2 hg
  refine ⟨ι, hι, fun κ hκ => ?_⟩
  have hι2 : ι ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 (h ι hι).1.dvd
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1
    ((h ι hι).2 ▸ (h κ hκ).2 ▸ Subgroup.mem_zpowers κ)
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact absurd (h _ hκ).1 (by simp [zpow_mul, hι2])
  · simp [zpow_add, zpow_mul, hι2]

end Surface
