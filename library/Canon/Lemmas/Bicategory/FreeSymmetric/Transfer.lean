/-
Admissibility of congruences on paragraphs passes to intersections and to coarser congruences.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Admissible

universe u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

namespace SymmetricMonoidalComputad

variable {G : SymmetricMonoidalComputad.{u}} {r : ParRel G}

/-- Two paragraphs with the same class under a congruence are related. -/
theorem Hom₂.exact (hc : IsCongruence r) {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
    {p q : Paragraph G.gen₂ f g} (h : (Quot.mk _ p : Hom₂ r f g) = Quot.mk _ q) : r p q :=
  (Equivalence.eqvGen_iff (@hc.1 a b f g)).1 (Quot.eqvGen_exact h)

variable {ι : Sort*} {ρ : ι → ParRel G} {R : ParRel G}

/-- If `R` contains the intersection of the congruences `ρ i`, two paragraphs with the same
class under every `ρ i` have the same class under `R`. -/
theorem Hom₂.sound_of_forall (hc : ∀ i, IsCongruence (ρ i))
    (hle : ∀ ⦃a b : FreeMonoidalCategory G.gen₀⦄ ⦃f g : BinarySentence G.gen₁ a b⦄ (p q : Paragraph G.gen₂ f g),
      (∀ i, ρ i p q) → R p q) {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
    {p q : Paragraph G.gen₂ f g}
    (h : ∀ i, (Quot.mk _ p : Hom₂ (ρ i) f g) = Quot.mk _ q) :
    (Quot.mk _ p : Hom₂ R f g) = Quot.mk _ q :=
  Quot.sound (hle p q fun i => Hom₂.exact (hc i) (h i))

variable (hle : ∀ ⦃a b : FreeMonoidalCategory G.gen₀⦄ ⦃f g : BinarySentence G.gen₁ a b⦄ (p q : Paragraph G.gen₂ f g),
  (∀ i, ρ i p q) → R p q)
include hle

theorem Laws₁.of_forall (H : ∀ i, Laws₁ (ρ i)) (hR : IsCongruence R) : Laws₁ R := by
  have hc := fun i => (H i).fst
  refine ⟨hR, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ _ _ _ ⟨p⟩
    exact ⟨Hom₂.sound_of_forall hc hle fun i => ((H i).snd.1.1 (Quot.mk _ p)).1,
      Hom₂.sound_of_forall hc hle fun i => ((H i).snd.1.1 (Quot.mk _ p)).2⟩
  · rintro _ _ _ _ _ _ ⟨p⟩ ⟨q⟩ ⟨s⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).snd.1.2.1 (Quot.mk _ p) (Quot.mk _ q) (Quot.mk _ s)
  · exact fun _ _ _ _ f g k => ⟨Hom₂.sound_of_forall hc hle fun i => ((H i).snd.1.2.2.1 f g k).1,
      Hom₂.sound_of_forall hc hle fun i => ((H i).snd.1.2.2.1 f g k).2⟩
  · exact fun _ _ f => ⟨⟨Hom₂.sound_of_forall hc hle fun i => ((H i).snd.1.2.2.2.1 f).1.1,
      Hom₂.sound_of_forall hc hle fun i => ((H i).snd.1.2.2.2.1 f).1.2⟩,
      Hom₂.sound_of_forall hc hle fun i => ((H i).snd.1.2.2.2.1 f).2.1,
      Hom₂.sound_of_forall hc hle fun i => ((H i).snd.1.2.2.2.1 f).2.2⟩
  · exact fun _ _ _ f g => ⟨Hom₂.sound_of_forall hc hle fun i => ((H i).snd.1.2.2.2.2.1 f g).1,
      Hom₂.sound_of_forall hc hle fun i => ((H i).snd.1.2.2.2.2.1 f g).2⟩
  · rintro _ _ _ f _ _ _ ⟨p⟩ ⟨q⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).snd.1.2.2.2.2.2.1 f (Quot.mk _ p) (Quot.mk _ q)
  · rintro _ _ _ _ _ _ ⟨p⟩ ⟨q⟩ k
    exact Hom₂.sound_of_forall hc hle fun i => (H i).snd.1.2.2.2.2.2.2.1 (Quot.mk _ p) (Quot.mk _ q) k
  · rintro _ _ _ _ ⟨p⟩
    exact ⟨Hom₂.sound_of_forall hc hle fun i => ((H i).snd.1.2.2.2.2.2.2.2.1 (Quot.mk _ p)).1,
      Hom₂.sound_of_forall hc hle fun i => ((H i).snd.1.2.2.2.2.2.2.2.1 (Quot.mk _ p)).2⟩
  · rintro _ _ _ _ f g _ _ ⟨p⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).snd.1.2.2.2.2.2.2.2.2.1 f g (Quot.mk _ p)
  · rintro _ _ _ _ _ _ ⟨p⟩ g k
    exact Hom₂.sound_of_forall hc hle fun i => (H i).snd.1.2.2.2.2.2.2.2.2.2.1 (Quot.mk _ p) g k
  · rintro _ _ _ _ f _ _ ⟨p⟩ k
    exact Hom₂.sound_of_forall hc hle fun i => (H i).snd.1.2.2.2.2.2.2.2.2.2.2.1 f (Quot.mk _ p) k
  · rintro _ _ _ _ _ _ _ ⟨p⟩ ⟨q⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).snd.1.2.2.2.2.2.2.2.2.2.2.2.1 (Quot.mk _ p) (Quot.mk _ q)
  · exact fun _ _ _ _ _ f g k l => Hom₂.sound_of_forall hc hle fun i => (H i).snd.1.2.2.2.2.2.2.2.2.2.2.2.2.1 f g k l
  · exact fun _ _ _ f g => Hom₂.sound_of_forall hc hle fun i => (H i).snd.1.2.2.2.2.2.2.2.2.2.2.2.2.2 f g
  · exact fun _ _ _ _ x => ⟨Hom₂.sound_of_forall hc hle fun i => ((H i).snd.2.1 x).1,
      Hom₂.sound_of_forall hc hle fun i => ((H i).snd.2.1 x).2⟩
  · rintro _ _ _ _ _ _ _ ⟨p⟩ ⟨q⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).snd.2.2 (Quot.mk _ p) (Quot.mk _ q)

variable {H₁ : ∀ i, Laws₁ (ρ i)} {hR₁ : Laws₁ R}

theorem Laws₂.of_forall (H : ∀ i, Laws₂ (H₁ i)) : Laws₂ hR₁ := by
  have hc := fun i => (H₁ i).fst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ f => Hom₂.sound_of_forall hc hle fun i => (H i).1 f
  · rintro _ _ _ _ _ ⟨⟨p₁⟩, ⟨p₂⟩⟩ ⟨⟨q₁⟩, ⟨q₂⟩⟩
    exact Hom₂.sound_of_forall hc hle fun i =>
      (H i).2.1 (Quot.mk _ p₁, Quot.mk _ p₂) (Quot.mk _ q₁, Quot.mk _ q₂)
  · rintro _ _ _ f _ _ ⟨⟨p₁⟩, ⟨p₂⟩⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).2.2.1 f (Quot.mk _ p₁, Quot.mk _ p₂)
  · rintro _ _ _ _ _ ⟨⟨p₁⟩, ⟨p₂⟩⟩ k
    exact Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.1 (Quot.mk _ p₁, Quot.mk _ p₂) k
  · exact fun _ _ _ _ f g k => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.2.1 f g k
  · exact fun _ _ f => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.2.2.1 f
  · exact fun _ _ f => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.2.2.2 f

variable {H₂ : ∀ i, Laws₂ (H₁ i)} {hR₂ : Laws₂ hR₁}

theorem Laws₃.of_forall (H : ∀ i, Laws₃ (H₂ i)) : Laws₃ hR₂ := by
  have hc := fun i => (H₁ i).fst
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ _ _ _ ⟨⟨⟨p₁⟩, ⟨p₂⟩⟩, ⟨p₃⟩⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).1.1.1 ((Quot.mk _ p₁, Quot.mk _ p₂), Quot.mk _ p₃)
  · exact fun a => Hom₂.sound_of_forall hc hle fun i => (H i).1.1.2.1 a
  · exact fun _ _ _ f g => Hom₂.sound_of_forall hc hle fun i => (H i).1.1.2.2 f g
  · rintro _ _ _ _ ⟨⟨⟨p₁⟩, ⟨p₂⟩⟩, ⟨p₃⟩⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).1.2.1.1 ((Quot.mk _ p₁, Quot.mk _ p₂), Quot.mk _ p₃)
  · exact fun a => Hom₂.sound_of_forall hc hle fun i => (H i).1.2.1.2.1 a
  · exact fun _ _ _ f g => Hom₂.sound_of_forall hc hle fun i => (H i).1.2.1.2.2 f g
  · exact fun _ _ f => Hom₂.sound_of_forall hc hle fun i => (H i).1.2.2.1 f
  · exact fun _ _ f => Hom₂.sound_of_forall hc hle fun i => (H i).1.2.2.2.1 f
  · exact fun a => Iso.ext (Hom₂.sound_of_forall hc hle fun i =>
      congrArg Iso.hom ((H i).1.2.2.2.2 a))
  · rintro _ _ _ _ ⟨p⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).2.1.1.1 (Quot.mk _ p)
  · exact fun a => Hom₂.sound_of_forall hc hle fun i => (H i).2.1.1.2.1 a
  · exact fun _ _ _ f g => Hom₂.sound_of_forall hc hle fun i => (H i).2.1.1.2.2 f g
  · rintro _ _ _ _ ⟨p⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).2.1.2.1.1 (Quot.mk _ p)
  · exact fun a => Hom₂.sound_of_forall hc hle fun i => (H i).2.1.2.1.2.1 a
  · exact fun _ _ _ f g => Hom₂.sound_of_forall hc hle fun i => (H i).2.1.2.1.2.2 f g
  · exact fun _ _ f => Hom₂.sound_of_forall hc hle fun i => (H i).2.1.2.2.1 f
  · exact fun _ _ f => Hom₂.sound_of_forall hc hle fun i => (H i).2.1.2.2.2.1 f
  · exact fun a => Iso.ext (Hom₂.sound_of_forall hc hle fun i =>
      congrArg Iso.hom ((H i).2.1.2.2.2.2 a))
  · rintro _ _ _ _ ⟨p⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).2.2.1.1.1 (Quot.mk _ p)
  · exact fun a => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.1.1.2.1 a
  · exact fun _ _ _ f g => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.1.1.2.2 f g
  · rintro _ _ _ _ ⟨p⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).2.2.1.2.1.1 (Quot.mk _ p)
  · exact fun a => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.1.2.1.2.1 a
  · exact fun _ _ _ f g => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.1.2.1.2.2 f g
  · exact fun _ _ f => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.1.2.2.1 f
  · exact fun _ _ f => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.1.2.2.2.1 f
  · exact fun a => Iso.ext (Hom₂.sound_of_forall hc hle fun i =>
      congrArg Iso.hom ((H i).2.2.1.2.2.2.2 a))
  · rintro _ _ _ _ ⟨⟨p₁⟩, ⟨p₂⟩⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.1.1.1 (Quot.mk _ p₁, Quot.mk _ p₂)
  · exact fun a => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.1.1.2.1 a
  · exact fun _ _ _ f g => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.1.1.2.2 f g
  · rintro _ _ _ _ ⟨⟨p₁⟩, ⟨p₂⟩⟩
    exact Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.1.2.1.1 (Quot.mk _ p₁, Quot.mk _ p₂)
  · exact fun a => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.1.2.1.2.1 a
  · exact fun _ _ _ f g => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.1.2.1.2.2 f g
  · exact fun _ _ f => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.1.2.2.1 f
  · exact fun _ _ f => Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.1.2.2.2.1 f
  · exact fun a => Iso.ext (Hom₂.sound_of_forall hc hle fun i =>
      congrArg Iso.hom ((H i).2.2.2.1.2.2.2.2 a))
  · intro (a : FreeMonoidalCategory G.gen₀)
    exact Iso.ext (Hom₂.sound_of_forall hc hle fun i => congrArg Iso.hom ((H i).2.2.2.2 a))

variable {H₃ : ∀ i, Laws₃ (H₂ i)} {hR₃ : Laws₃ hR₂}

attribute [local implicit_reducible] Carrier in
theorem Laws₄.of_forall (H : ∀ i, Laws₄ (H₃ i)) : Laws₄ hR₃ := by
  have hc := fun i => (H₁ i).fst
  refine ⟨⟨⟨_, fun f g h k => ?_⟩, rfl⟩,
    ⟨TwoUnitors.ofInverse (fun a b => Iso.symm (symIso hR₁ (.leftUnitor₂ a b)))
      (fun f g => ?_) (middleApp hR₃) (fun f g => ?_) (rightApp hR₃) (fun f g => ?_), rfl, rfl, rfl⟩,
    ⟨⟨_, fun f g h => ?_, _, fun f g h => ?_⟩, rfl, rfl⟩, ⟨_, fun f g => ?_⟩, rfl⟩
  all_goals
    change (Quot.mk _ _ : Hom₂ R _ _) = Quot.mk _ _
    dsimp only [tensorAssociator_tensor_obj, tensorAssociator_tensor_map, tensorAssociator_assocApp,
      tensorAssociator_assocInvApp, tensorUnit_unit, tensorUnit_lApp, tensorUnit_rApp,
      braiding_bApp, braiding_bInvApp]
  exacts [Hom₂.sound_of_forall hc hle fun i => (pentagonator (H i)).naturality f g h k,
    Hom₂.sound_of_forall hc hle fun i => (twoUnitors (H i)).left_naturality f g,
    Hom₂.sound_of_forall hc hle fun i => (twoUnitors (H i)).middle_naturality f g,
    Hom₂.sound_of_forall hc hle fun i => (twoUnitors (H i)).right_naturality f g,
    Hom₂.sound_of_forall hc hle fun i => (hexagonators (H i)).hexR_naturality f g h,
    Hom₂.sound_of_forall hc hle fun i => (hexagonators (H i)).hexS_naturality f g h,
    Hom₂.sound_of_forall hc hle fun i => (syllepsis (H i)).naturality f g]

variable {H₄ : ∀ i, Laws₄ (H₃ i)} {hR₄ : Laws₄ hR₃}

attribute [local implicit_reducible] Carrier in
theorem Laws₅.of_forall (H : ∀ i, Laws₅ (H₄ i)) : Laws₅ hR₄ := by
  have hc := fun i => (H₁ i).fst
  refine ⟨fun a b c d e => ?_, fun a c d => ?_, fun a b d => ?_, fun a b c d => ?_,
    fun a b c d => ?_, fun a b c d => ?_, fun a b c => ?_, fun a b c => ?_, fun a b c => ?_,
    fun a b => ?_⟩
  all_goals
    change (Quot.mk _ _ : Hom₂ R _ _) = Quot.mk _ _
    dsimp only [tensorAssociator_tensor_obj, tensorAssociator_tensor_map, tensorAssociator_assocApp,
      tensorAssociator_assocInvApp, tensorUnit_unit, tensorUnit_lApp, tensorUnit_rApp,
      braiding_bApp, braiding_bInvApp]
  exacts [Hom₂.sound_of_forall hc hle fun i => (H i).1 a b c d e,
    Hom₂.sound_of_forall hc hle fun i => (H i).2.1 a c d,
    Hom₂.sound_of_forall hc hle fun i => (H i).2.2.1 a b d,
    Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.1 a b c d,
    Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.2.1 a b c d,
    Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.2.2.1 a b c d,
    Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.2.2.2.1 a b c,
    Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.2.2.2.2.1 a b c,
    Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.2.2.2.2.2.1 a b c,
    Hom₂.sound_of_forall hc hle fun i => (H i).2.2.2.2.2.2.2.2.2 a b]

/-- **Transfer of admissibility.** If every `ρ i` is admissible, then so is every congruence `R`
that contains their intersection. -/
theorem IsAdmissible.of_forall (H : ∀ i, IsAdmissible (ρ i)) (hR : IsCongruence R) :
    IsAdmissible R :=
  ⟨Laws₁.of_forall hle (fun i => (H i).fst) hR,
    Laws₂.of_forall hle fun i => (H i).snd.fst,
    Laws₃.of_forall hle fun i => (H i).snd.snd.fst,
    Laws₄.of_forall hle fun i => (H i).snd.snd.snd.fst,
    Laws₅.of_forall hle fun i => (H i).snd.snd.snd.snd⟩

end SymmetricMonoidalComputad

end CategoryTheory.Bicategory
