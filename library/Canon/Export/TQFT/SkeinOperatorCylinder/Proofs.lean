import Canon.Export.TQFT.SkeinOperatorCylinder.Statements
import Canon.Lemmas.WRT.SkeinOperatorFamily

/-!
# The representation of the skein algebra and the operators of link cylinders: proof
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace Export

open WRT

-- The further imports offer second instances for the smooth line; keep those of the statement.
attribute [local instance 10000] ContMDiffAdd.toIsManifold chartedSpaceSelf

/-- Two multilinear maps that agree on all families from spanning sets are equal. -/
theorem multilinearMap_eq_of_span_eq_top {ι R : Type*} [Finite ι] [CommSemiring R] {M : ι → Type*}
    {N : Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N]
    {f f' : MultilinearMap R M N} {S : ∀ i, Set (M i)} (hS : ∀ i, Submodule.span R (S i) = ⊤)
    (h : ∀ v, (∀ i, v i ∈ S i) → f v = f' v) : f = f' := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ (t : Finset ι) (v : ∀ i, M i), (∀ i ∉ t, v i ∈ S i) → f v = f' v := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun v hv => h v fun i => hv i (Finset.notMem_empty i)
    | insert j t _ ih =>
      intro v hv
      suffices heq : f.toLinearMap v j = f'.toLinearMap v j by
        simpa using LinearMap.congr_fun heq (v j)
      refine LinearMap.ext_on (hS j) fun x hx => ih _ fun i hi => ?_
      rcases eq_or_ne i j with rfl | hij
      · simpa using hx
      · simpa [hij] using hv i (by simp [hij, hi])
  exact MultilinearMap.ext fun v => key Finset.univ v fun i hi => absurd (Finset.mem_univ i) hi

/-- **The skein action agrees with link cylinders.**  Exactly one algebra homomorphism, the
representation of the skein algebra, sends the class of a framed link to the tensor product of the
operators of its parts; the class of a framed link acts as the cylinder that contains it, and is
the only linear map that does.

Route: the tensor product of the representations of the pieces
(`WRT.HeegaardSplitting.exists_algHom_skeinOperator_family`), the defining values of the collar
action on links off the collar, and the spanning of each space by such links.  Departure: the older
theorem `isTQFTOperator_bhmvRepresentation` is not used, as its argument holds for every ring
and unit on the notions of the statement. -/
theorem isTQFTOperator_bhmvRepresentation_proved
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
    (oF : Manifold.Orientation (𝓡 2) F) {R : Type*} [CommRing R] (A : Rˣ)
    {m : ℕ} (U : Fin m → TopologicalSpace.Opens F)
    (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ)
    (hU : ∀ x : F, ∃! i, x ∈ U i) (hoU : ∀ i, (oU i).Preserves oF Subtype.val)
    (s : ∀ i, HeegaardSplitting (oU i) (g i)) :
    (∃! ρ : Skein.SkeinModule (Skein.thickenedOrientation oF) R A →ₐ[R]
        Module.End R (surfaceStateSpace s R A),
      ∀ L, IsCylinderOperator oF s L
        (ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A L))) ∧
    ∀ ρ : Skein.SkeinModule (Skein.thickenedOrientation oF) R A →ₐ[R]
        Module.End R (surfaceStateSpace s R A),
      (∀ L, IsCylinderOperator oF s L
        (ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A L))) →
      ∀ (L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
        (T : Module.End R (surfaceStateSpace s R A)),
        IsCylinderGluingOperator oF s L T ↔
          T = ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A L) := by
  obtain ⟨ρ₀, hρ₀⟩ := HeegaardSplitting.exists_algHom_skeinOperator_family hU hoU s R A
  refine ⟨⟨ρ₀, fun L => ⟨hU, hoU, L.clopenPart hU, fun _ => rfl, hρ₀ L⟩,
    fun ρ hρ => AlgHom.toLinearMap_injective (Skein.SkeinModule.hom_ext _ R A fun L => ?_)⟩, ?_⟩
  · obtain ⟨-, -, Li, hLi, h⟩ := hρ L
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, h, hρ₀ L]
    exact congrArg _ (funext fun i => by
      rw [show Li i = L.clopenPart hU i from SetLike.coe_injective (hLi i)])
  intro ρ hρ L T
  obtain ⟨-, -, Li, hLi, hL⟩ := hρ L
  have hval : ∀ K W : ∀ i, Skein.FramedLink (𝓡 3) (s i).lower,
      (∀ i, Disjoint (range (s i).collar) (K i : Set (s i).lower)) →
      (∀ i, (W i : Set (s i).lower) =
        (s i).collar '' (Li i : Set (U i × ℝ)) ∪ (K i : Set (s i).lower)) →
      ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A L)
          (PiTensorProduct.tprod R fun i => BHMVSpace.ofLink (s i) R A (K i)) =
        PiTensorProduct.tprod R fun i => BHMVSpace.ofLink (s i) R A (W i) := by
    intro K W hK hW
    rw [hL, PiTensorProduct.map_tprod]
    exact congrArg _ (funext fun i => ((s i).skeinOperator_mk R A _ _).trans (congrArg _
      ((s i).isCollarAction_collarAction R A (Li i) (K i) (W i) (hK i) (hW i))))
  refine ⟨?_, fun e => e ▸ ⟨hU, hoU, Li, hLi, hval⟩⟩
  rintro ⟨-, -, Li', hLi', hT⟩
  rw [show Li' = Li from funext fun i => SetLike.coe_injective ((hLi' i).trans (hLi i).symm)] at hT
  refine PiTensorProduct.ext (multilinearMap_eq_of_span_eq_top
    (S := fun i => BHMVSpace.ofLink (s i) R A '' {K | Disjoint (range (s i).collar)
      (K : Set (s i).lower)}) (fun i => ?_) fun v hv => ?_)
  · have := (s i).compactSpace
    refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel (s i) R A) w
    have hu : u ∈ (Submodule.span R (BHMVSpace.ofLink (s i) R A '' {K | Disjoint
        (range (s i).collar) (K : Set (s i).lower)})).comap (BHMVSpace.mk (s i) R A) := by
      refine (eq_top_iff.1 (Skein.SkeinModule.span_range_mk (s i).lowerOrientation R A)).trans
        (Submodule.span_le.2 ?_) Submodule.mem_top
      rintro _ ⟨K, rfl⟩
      obtain ⟨K', hiso, hoff⟩ := (s i).isSplittingCollar.exists_isotopic_disjoint_collar
        (s i).preserves_lower (s i).coe_collar K
      rw [Skein.SkeinModule.mk_eq_of_isotopic _ R A hiso]
      exact Submodule.subset_span ⟨K', hoff, rfl⟩
    exact hu
  · choose K hoff hK using hv
    obtain rfl : (fun i => BHMVSpace.ofLink (s i) R A (K i)) = v := funext hK
    choose W hW using fun i => by
      have := (s i).compactSpace
      exact (s i).isSplittingCollar.exists_coe_eq_collar_union (s i).preserves_lower
        (s i).coe_collar (Li i) (hoff i)
    simp only [LinearMap.compMultilinearMap_apply]
    rw [hT K W hoff hW, hval K W hoff hW]

end Export

end
