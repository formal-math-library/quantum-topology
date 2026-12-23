/-
The character variety and its components under an isomorphism of groups.
-/
import Canon.AlgebraicSet.Zariski
import Canon.CharacterVariety.Abelian
import Canon.Lemmas.AlgebraicSet.Basic

/-!
# The abelian component and a second one, transported along an isomorphism of groups

An isomorphism of groups gives a homeomorphism of the sets of characters that carries abelian
characters to abelian characters, so it preserves the property that the irreducible components
are the abelian characters and one further set.

## Main statements

* `CharacterVariety.nonempty_algEquiv_characterCoordinateRing`: the coordinate rings.
* `CharacterVariety.exists_irreducibleComponents_eq_pair_of_mulEquiv`
-/

open Topology

namespace CharacterVariety

variable {G H : Type*} [Group G] [Group H]

/-- A character composed with a homomorphism is a character. -/
theorem comp_mem_characterSet (f : G →* H) {χ : H → ℂ} (hχ : χ ∈ characterSet H) :
    χ ∘ f ∈ characterSet G := by
  obtain ⟨ρ, rfl⟩ := hχ
  exact ⟨ρ.comp f, rfl⟩

/-- Composing characters with a homomorphism pulls regular functions back to regular functions. -/
theorem comp_mem_characterCoordinateRing (f : G →* H) {a : characterSet G → ℂ}
    (ha : a ∈ characterCoordinateRing G) :
    (fun χ : characterSet H => a ⟨χ.1 ∘ f, comp_mem_characterSet f χ.2⟩) ∈
      characterCoordinateRing H := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨f g, rfl⟩
  | algebraMap c => exact (characterCoordinateRing H).algebraMap_mem c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The homomorphism of coordinate rings given by composing characters with a homomorphism. -/
def coordinateRingMap (f : G →* H) : characterCoordinateRing G →ₐ[ℂ] characterCoordinateRing H where
  toFun a := ⟨_, comp_mem_characterCoordinateRing f a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The character varieties of isomorphic groups have isomorphic coordinate rings. -/
theorem nonempty_algEquiv_characterCoordinateRing (e : G ≃* H) :
    Nonempty (characterCoordinateRing G ≃ₐ[ℂ] characterCoordinateRing H) :=
  ⟨AlgEquiv.ofAlgHom (coordinateRingMap e.toMonoidHom) (coordinateRingMap e.symm.toMonoidHom)
    (AlgHom.ext fun a => Subtype.ext (funext fun χ => congrArg a.1 (Subtype.ext (funext fun h =>
      congrArg χ.1 (e.apply_symm_apply h)))))
    (AlgHom.ext fun a => Subtype.ext (funext fun χ => congrArg a.1 (Subtype.ext (funext fun h =>
      congrArg χ.1 (e.symm_apply_apply h)))))⟩

/-- Composing characters with a homomorphism is continuous in the Zariski topologies. -/
theorem continuous_comp_characterSet (f : G →* H) :
    @Continuous _ _ (AlgebraicSet.zariskiTopology (characterCoordinateRing H))
      (AlgebraicSet.zariskiTopology (characterCoordinateRing G))
      (fun χ : characterSet H => (⟨χ.1 ∘ f, comp_mem_characterSet f χ.2⟩ : characterSet G)) := by
  let _ := AlgebraicSet.zariskiTopology (characterCoordinateRing G)
  let _ := AlgebraicSet.zariskiTopology (characterCoordinateRing H)
  refine continuous_iff_isClosed.2 fun Z hZ => ?_
  obtain ⟨S, rfl⟩ := (AlgebraicSet.isClosed_iff _ Z).1 hZ
  refine (AlgebraicSet.isClosed_iff _ _).2
    ⟨(fun a => ⟨_, comp_mem_characterCoordinateRing f a.2⟩) '' S, ?_⟩
  ext χ
  simp only [Set.mem_preimage, AlgebraicSet.mem_zeroLocus, Set.forall_mem_image]

/-- An abelian character composed with an isomorphism is abelian, and conversely. -/
theorem comp_mem_abelianCharacters_iff (e : G ≃* H) (χ : characterSet H) :
    (⟨χ.1 ∘ e.toMonoidHom, comp_mem_characterSet e.toMonoidHom χ.2⟩ : characterSet G) ∈
        abelianCharacters G ↔ χ ∈ abelianCharacters H := by
  constructor
  · rintro ⟨ρ, hρ, hc⟩
    refine ⟨ρ.comp e.symm.toMonoidHom, fun g h => hρ _ _, funext fun g => ?_⟩
    exact (congrFun hc (e.symm g)).trans (congrArg χ.1 (e.apply_symm_apply g))
  · rintro ⟨ρ, hρ, hc⟩
    exact ⟨ρ.comp e.toMonoidHom, fun g h => hρ _ _, funext fun g => congrFun hc (e g)⟩

/-- **Isomorphic groups.** The property that the irreducible components of the character variety
are the abelian characters and one further set passes along an isomorphism of groups. -/
theorem exists_irreducibleComponents_eq_pair_of_mulEquiv (e : G ≃* H)
    (h : ∃ C : Set (characterSet G), C ≠ abelianCharacters G ∧
      AlgebraicSet.irreducibleComponents (characterCoordinateRing G) = {abelianCharacters G, C}) :
    ∃ C : Set (characterSet H), C ≠ abelianCharacters H ∧
      AlgebraicSet.irreducibleComponents (characterCoordinateRing H) =
        {abelianCharacters H, C} := by
  obtain ⟨C, hne, hC⟩ := h
  let _ := AlgebraicSet.zariskiTopology (characterCoordinateRing G)
  let _ := AlgebraicSet.zariskiTopology (characterCoordinateRing H)
  let Φ : characterSet H ≃ₜ characterSet G :=
    { toFun := fun χ => ⟨χ.1 ∘ e.toMonoidHom, comp_mem_characterSet _ χ.2⟩
      invFun := fun χ => ⟨χ.1 ∘ e.symm.toMonoidHom, comp_mem_characterSet _ χ.2⟩
      left_inv := fun χ => Subtype.ext (funext fun g => congrArg χ.1 (e.apply_symm_apply g))
      right_inv := fun χ => Subtype.ext (funext fun g => congrArg χ.1 (e.symm_apply_apply g))
      continuous_toFun := continuous_comp_characterSet _
      continuous_invFun := continuous_comp_characterSet _ }
  have hab : Φ ⁻¹' abelianCharacters G = abelianCharacters H :=
    Set.ext fun χ => comp_mem_abelianCharacters_iff e χ
  refine ⟨Φ ⁻¹' C, fun heq => hne (Φ.surjective.preimage_injective (heq.trans hab.symm)), ?_⟩
  have himage : irreducibleComponents (characterSet H) =
      (fun D => Φ ⁻¹' D) '' irreducibleComponents (characterSet G) := by
    ext D
    constructor
    · intro hD
      refine ⟨Φ.symm ⁻¹' D, ?_, ?_⟩
      · exact preimage_mem_irreducibleComponents hD Φ.symm.isOpenEmbedding
          (by
            obtain ⟨χ, hχ⟩ := hD.1.1
            exact ⟨χ, hχ, Φ χ, Φ.symm_apply_apply χ⟩)
      · ext χ
        simp
    · rintro ⟨D', hD', rfl⟩
      exact preimage_mem_irreducibleComponents hD' Φ.isOpenEmbedding
        (by
          obtain ⟨χ, hχ⟩ := hD'.1.1
          exact ⟨χ, hχ, Φ.symm χ, Φ.apply_symm_apply χ⟩)
  change irreducibleComponents (characterSet H) = _
  change irreducibleComponents (characterSet G) = _ at hC
  rw [himage, hC, Set.image_pair, hab]

end CharacterVariety
