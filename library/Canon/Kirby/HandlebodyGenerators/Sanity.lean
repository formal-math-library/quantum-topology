/-
Tests for the Hopf algebra generators among Kirby tangles.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.StructureMaps
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.Kirby.HandlebodyGenerators
import Canon.Kirby.HandlebodySignature
import Canon.Lemmas.CategoryTheory.BPHopf.Universal
import Canon.Lemmas.Kirby.FullTwistSignature
import Canon.Lemmas.Kirby.HandleColouringValues
import Canon.Lemmas.Kirby.Handlebody.HandleAxioms
import Canon.Lemmas.Kirby.Handlebody.HandleRibbon
import Canon.Lemmas.Kirby.Handlebody.HandleIntegrals
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Tests for the Hopf algebra generators among Kirby tangles

Linking colourings in a group `G` read the pair of ends of the object `1` as a pair `(h, k)` of
group elements.  The eight generators act on such pairs by the formulas of the braided Hopf algebra
of the double of `G`: the product multiplies the second entries, the coproduct factors the first,
and the ribbon morphism multiplies the second entry by the first.  Permutations of three points
show that the product and the coproduct are not commutative and that the antipode and the ribbon
morphism have the stated signs.  The ribbon morphism is not the full twist of the band of the pair:
the twist keeps every pair with trivial second entry, while the ribbon morphism moves the unit.

As classes of tangles, hence up to 2-deformation, the generators satisfy the Hopf, integral and
ribbon relations of the source: no variant with an additional free handle does.  So the braided
functor from the free category on a BP Hopf algebra with these values on the structure morphisms
exists.  The curl of the ribbon morphism has framing plus one: closed up by the unit and the
integral form it is the handlebody of signature one.
-/

namespace Kirby.HandlebodyGeneratorsTests

open CategoryTheory MonoidalCategory KirbyDiagram HandlebodyCat

variable {G : Type*} [Group G]

/-- The product multiplies the second entries of matching pairs. -/
theorem mulHandle_pairs (s t u : G × G) :
    pairColours mulHandle [s, t] [u] ↔
      s.1 = t.2 * t.1 * t.2⁻¹ ∧ u.1 = t.1 ∧ u.2 = s.2 * t.2 :=
  HandlebodyCat.mulHandle_pairs s t u

/-- The unit gives every first entry and the second entry one. -/
theorem unitHandle_pairs (u : G × G) : pairColours unitHandle [] [u] ↔ u.2 = 1 :=
  HandlebodyCat.unitHandle_pairs u

/-- The counit asks for the first entry one and forgets the second. -/
theorem counitHandle_pairs (s : G × G) : pairColours counitHandle [s] [] ↔ s.1 = 1 :=
  HandlebodyCat.counitHandle_pairs s

/-- The coproduct factors the first entry, the two factors in order, and keeps the second on the
right. -/
theorem comulHandle_pairs (s u v : G × G) :
    pairColours comulHandle [s] [u, v] ↔
      v.2 = s.2 ∧ u.2 = s.2 * (v.1 * s.2 * v.1⁻¹ * s.2⁻¹) ∧
        u.1 = (v.1 * s.2 * v.1⁻¹ * s.2⁻¹)⁻¹ * (s.1 * v.1⁻¹) *
          (v.1 * s.2 * v.1⁻¹ * s.2⁻¹) :=
  HandlebodyCat.comulHandle_pairs s u v

/-- The antipode inverts the first entry, conjugated by the second, and the second up to the
first. -/
theorem antipodeHandle_pairs (s u : G × G) :
    pairColours antipodeHandle [s] [u] ↔
      u.1 = s.2 * s.1⁻¹ * s.2⁻¹ ∧ u.2 = s.2 * s.1 * s.2⁻¹ * s.1⁻¹ * s.2⁻¹ :=
  HandlebodyCat.antipodeHandle_pairs s u

/-- The ribbon morphism multiplies the second entry by the first. -/
theorem ribbonHandle_pairs (s u : G × G) :
    pairColours ribbonHandle [s] [u] ↔ u.1 = s.1 ∧ u.2 = s.2 * s.1 :=
  HandlebodyCat.ribbonHandle_pairs s u

/-- The integral form asks for the second entry one and forgets the first. -/
theorem integralHandle_pairs (s : G × G) : pairColours integralHandle [s] [] ↔ s.2 = 1 :=
  HandlebodyCat.integralHandle_pairs s

/-- The integral element gives the first entry one and every second entry. -/
theorem cointegralHandle_pairs (u : G × G) :
    pairColours cointegralHandle [] [u] ↔ u.1 = 1 :=
  HandlebodyCat.cointegralHandle_pairs u

/-- The object `1` has genus one and two copies of it have genus two. -/
theorem one_genus : one.genus = 1 ∧ (one ⊗ one).genus = 2 :=
  ⟨rfl, rfl⟩

/-- The product of two transpositions is taken in their order. -/
theorem mulHandle_order :
    pairColours mulHandle
        [(1, Equiv.swap (0 : Fin 3) 1), (1, Equiv.swap (1 : Fin 3) 2)]
        [(1, Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)] ∧
      ¬ pairColours mulHandle
        [(1, Equiv.swap (0 : Fin 3) 1), (1, Equiv.swap (1 : Fin 3) 2)]
        [(1, Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)] := by
  simp only [mulHandle_pairs]
  decide

/-- The unit takes every charge. -/
theorem unitHandle_charge :
    pairColours unitHandle [] [(Equiv.swap (0 : Fin 3) 1, 1)] :=
  (unitHandle_pairs _).2 rfl

/-- The counit forgets the level shift. -/
theorem counitHandle_shift :
    pairColours counitHandle [(1, Equiv.swap (0 : Fin 3) 1)] [] :=
  (counitHandle_pairs _).2 rfl

/-- The coproduct factors a charge in the order of the pairs. -/
theorem comulHandle_order :
    pairColours comulHandle [(Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2, 1)]
      [(Equiv.swap (0 : Fin 3) 1, 1), (Equiv.swap (1 : Fin 3) 2, 1)] := by
  rw [comulHandle_pairs]
  decide

/-- The antipode inverts a charge of order three without shifting levels. -/
theorem antipodeHandle_sign :
    pairColours antipodeHandle [(Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2, 1)]
      [(Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1, 1)] := by
  rw [antipodeHandle_pairs]
  decide

/-- The ribbon morphism shifts levels by the charge, not by its inverse. -/
theorem ribbonHandle_sign :
    pairColours ribbonHandle [(Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2, 1)]
      [(Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2,
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)] := by
  rw [ribbonHandle_pairs]
  decide

/-- The integral form forgets the charge. -/
theorem integralHandle_charge :
    pairColours integralHandle [(Equiv.swap (0 : Fin 3) 1, 1)] [] :=
  (integralHandle_pairs _).2 rfl

/-- The integral element takes every level shift. -/
theorem cointegralHandle_shift :
    pairColours cointegralHandle [] [(1, Equiv.swap (0 : Fin 3) 1)] :=
  (cointegralHandle_pairs _).2 rfl

/-- The full twist of the band of the pair keeps the pairs with trivial second entry. -/
theorem fullTwist_pairs (a : G) (u : G × G) :
    pairColours (ofDiagram (g := 1) (h := 1) (bundleKink true 2)) [(a, 1)] [u] ↔ u = (a, 1) := by
  refine (pairColours_ofDiagram (g := 1) (h := 1) _ _ _).trans ?_
  constructor
  · rintro ⟨A, B, hA, hB, hk⟩
    obtain ⟨-, rfl⟩ := (colours_bundleKink _ _ _ _).1 hk
    obtain ⟨y, rfl⟩ := spans_single.1 hA
    obtain ⟨z, eB⟩ := spans_single.1 hB
    refine List.singleton_injective (spans_injective hB (spans_single.2 ⟨y, ?_⟩))
    simp [shift, bar]
  · rintro rfl
    exact ⟨_, _, spans_single.2 ⟨1, rfl⟩, spans_single.2 ⟨1, rfl⟩,
      (colours_bundleKink _ _ _ _).2 ⟨rfl, by simp [shift, bar]⟩⟩

/-- The ribbon morphism is not the full twist of the band of the pair. -/
theorem ribbonHandle_ne_fullTwist :
    ribbonHandle ≠ ofDiagram (g := 1) (h := 1) (bundleKink true 2) := fun h => by
  have h' := ribbonHandle_sign
  rw [h, fullTwist_pairs] at h'
  exact absurd h' (by decide)

/-- The ribbon morphism moves the unit: it makes the charge the second entry. -/
theorem ribbonHandle_unit : unitHandle ≫ ribbonHandle ≠ unitHandle := fun h => by
  obtain ⟨A, B, hA, hB, hc⟩ := ribbonHandle_sign
  obtain ⟨A', B', hA', hB', hu⟩ :=
    (unitHandle_pairs (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2, (1 : Equiv.Perm (Fin 3)))).2 rfl
  have hs : pairColours (unitHandle ≫ ribbonHandle) []
      [(Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2,
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)] := by
    obtain ⟨Z, h₀, W, h₁, h₂⟩ := hu
    obtain ⟨p, -, hW, hB''⟩ := (colours_idDiagram 1 _ _).1 h₂
    obtain rfl := spans_injective hB' hB''
    exact ⟨A', B, hA', hB, A, ⟨Z, h₀, W, h₁, (colours_idDiagram 1 _ _).2 ⟨_, rfl, hW, hA⟩⟩, hc⟩
  rw [h, unitHandle_pairs] at hs
  exact absurd hs (by decide)

/-- Associativity of the product and the two unit laws. -/
theorem mulHandle_monoid :
    mulHandle ▷ one ≫ mulHandle = (α_ one one one).hom ≫ one ◁ mulHandle ≫ mulHandle ∧
      unitHandle ▷ one ≫ mulHandle = (λ_ one).hom ∧
      one ◁ unitHandle ≫ mulHandle = (ρ_ one).hom :=
  ⟨mulHandle_assoc, unitHandle_mul, mul_unitHandle⟩

/-- Coassociativity of the coproduct and the two counit laws. -/
theorem comulHandle_comonoid :
    comulHandle ≫ one ◁ comulHandle = comulHandle ≫ comulHandle ▷ one ≫ (α_ one one one).hom ∧
      comulHandle ≫ counitHandle ▷ one = (λ_ one).inv ∧
      comulHandle ≫ one ◁ counitHandle = (ρ_ one).inv :=
  ⟨comulHandle_assoc, comulHandle_counit_left, comulHandle_counit_right⟩

/-- The bialgebra relations. -/
theorem handle_bialgebra :
    mulHandle ≫ comulHandle =
        (comulHandle ⊗ₘ comulHandle) ≫ tensorμ one one one one ≫ (mulHandle ⊗ₘ mulHandle) ∧
      unitHandle ≫ comulHandle = (λ_ (𝟙_ HandlebodyCat)).inv ≫ (unitHandle ⊗ₘ unitHandle) ∧
      mulHandle ≫ counitHandle =
        (counitHandle ⊗ₘ counitHandle) ≫ (λ_ (𝟙_ HandlebodyCat)).hom ∧
      unitHandle ≫ counitHandle = 𝟙 (𝟙_ HandlebodyCat) :=
  ⟨mulHandle_comul, unitHandle_comul, mulHandle_counit, unitHandle_counit⟩

/-- The two antipode relations. -/
theorem antipodeHandle_axioms :
    comulHandle ≫ antipodeHandle ▷ one ≫ mulHandle = counitHandle ≫ unitHandle ∧
      comulHandle ≫ one ◁ antipodeHandle ≫ mulHandle = counitHandle ≫ unitHandle :=
  ⟨antipodeHandle_left, antipodeHandle_right⟩

/-- The integral form is a two-sided integral, and is fixed by the antipode. -/
theorem integralHandle_axioms :
    comulHandle ≫ one ◁ integralHandle ≫ (ρ_ one).hom = integralHandle ≫ unitHandle ∧
      comulHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom = integralHandle ≫ unitHandle ∧
      antipodeHandle ≫ integralHandle = integralHandle :=
  ⟨comulHandle_integral, comulHandle_integral_left, antipodeHandle_integral⟩

/-- The integral element is two-sided, fixed by the antipode, and has integral one. -/
theorem cointegralHandle_axioms :
    (ρ_ one).inv ≫ one ◁ cointegralHandle ≫ mulHandle = counitHandle ≫ cointegralHandle ∧
      (λ_ one).inv ≫ cointegralHandle ▷ one ≫ mulHandle = counitHandle ≫ cointegralHandle ∧
      cointegralHandle ≫ antipodeHandle = cointegralHandle ∧
      cointegralHandle ≫ integralHandle = 𝟙 (𝟙_ HandlebodyCat) :=
  ⟨mul_cointegralHandle, cointegralHandle_mul, cointegralHandle_antipode,
    cointegralHandle_integral⟩

/-- The ribbon morphism is invertible, keeps the counit, is linear over the product and commutes
with the antipode. -/
theorem ribbonHandle_axioms :
    IsIso ribbonHandle ∧ ribbonHandle ≫ counitHandle = counitHandle ∧
      ribbonHandle ▷ one ≫ mulHandle = mulHandle ≫ ribbonHandle ∧
      ribbonHandle ≫ antipodeHandle = antipodeHandle ≫ ribbonHandle := by
  rw [ribbonHandle_eq]
  exact ⟨⟨ribbonHandleSigned false, ribbonHandleSigned_comp true, ribbonHandleSigned_comp false⟩,
    ribbonHandleSigned_counit true, ribbonHandleSigned_mul true, ribbonHandle_antipode⟩

/-- The ribbon element is central. -/
theorem ribbonHandle_central :
    (λ_ one).inv ≫ (unitHandle ≫ ribbonHandle) ▷ one ≫ mulHandle =
      (ρ_ one).inv ≫ one ◁ (unitHandle ≫ ribbonHandle) ≫ mulHandle := by
  rw [ribbonHandle_eq]
  exact ribbon_central

/-- The antipode is an isomorphism. -/
theorem antipodeHandle_isIso : IsIso antipodeHandle :=
  ⟨antipodeInvHandle, antipodeHandle_comp_inv⟩

/-- The eight morphisms are the structure maps of a Bobtcheva–Piergallini Hopf algebra on the
object `1`, with the copairing that the ribbon morphism and the coproduct determine. -/
theorem exists_bpHopf :
    ∃ H : BPHopfObj one, H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle
      antipodeHandle ribbonHandle integralHandle cointegralHandle :=
  ⟨{
    hopf := handleHopf
    antipodeInv := antipodeInvHandle
    antipode_antipodeInv := antipodeHandle_comp_inv.1
    antipodeInv_antipode := antipodeHandle_comp_inv.2
    integral := integralHandle
    cointegral := cointegralHandle
    ribbon := ⟨ribbonHandleSigned true, ribbonHandleSigned false, ribbonHandleSigned_comp true,
      ribbonHandleSigned_comp false⟩
    copairing := copairingHandle
    comul_integral := comulHandle_integral
    cointegral_mul := HandlebodyCat.cointegralHandle_mul
    cointegral_integral := cointegralHandle_integral
    cointegral_antipode := cointegralHandle_antipode
    antipode_integral := antipodeHandle_integral
    ribbon_antipode := ribbonHandle_antipode
    ribbon_counit := ribbonHandleSigned_counit true
    ribbon_mul := ribbonHandleSigned_mul true
    copairing_eq := rfl
    copairing_comul := copairingHandle_comul
    ribbonInv_comul := ribbonInv_comul
    braiding_eq := braidingComposite_eq },
    ⟨rfl, rfl, rfl, rfl, rfl, ribbonHandle_eq.symm, rfl, rfl⟩⟩

/-- There is a braided monoidal functor `Φ` from the free category on a BP Hopf algebra that
carries the generating algebra to the object `1` with these eight morphisms as structure
morphisms. -/
theorem exists_phi :
    ∃ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) (_ : Φ.Braided) (H : BPHopfObj one),
      H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle antipodeHandle ribbonHandle
        integralHandle cointegralHandle ∧
        BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H := by
  obtain ⟨H, h⟩ := exists_bpHopf
  obtain ⟨Φ, i, hΦ⟩ := FreeBPHopfCat.exists_isMappedTo H
  exact ⟨Φ, i, H, h, hΦ⟩

open KirbyTangleCat ActionAlgebra in
attribute [local instance] strandPairing in
/-- The curl is positive: the unit, the ribbon morphism and the integral form compose to a
2-handlebody of signature one, an unknot of framing plus one. -/
theorem ribbonHandle_framing :
    signature (unitHandle ≫ ribbonHandle ≫ integralHandle) = 1 := by
  obtain ⟨_, _, e, -⟩ := represents_unitHandle.comp
    ((represents_ribbonHandleSigned true).comp represents_integralHandle)
  rw [ribbonHandle_eq]
  have h1 : tangle (unitHandle ≫ ribbonHandleSigned true ≫ integralHandle) =
      cupOne ≫ bundleTwist true strand ▷ strand ≫ capOne := by
    rw [e, integralT, ← Category.assoc (ribbonTangle true) proj, ribbonTangle_comp_proj,
      ribbonTangle]
    simp only [Category.assoc]
    rw [← Category.assoc cupOne proj, cupOne_comp_proj]
    simp only [eqToHom_refl]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (by simp))
  have h2 := signature_ofTangle
    (W := unitHandle ≫ ribbonHandleSigned true ≫ integralHandle)
    (D := (nestedCup 1).comp
      (((bundleKink true 1).tensor (KirbyDiagram.id 1)).comp (nestedCap 1))) ?_
  · exact h2.trans (signature_closed_bundleKink true 0)
  rw [h1, homMk_comp, homMk_comp, nestedCup_one, nestedCap_one]
  rfl

end Kirby.HandlebodyGeneratorsTests
