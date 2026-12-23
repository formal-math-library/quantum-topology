/-
The coherence isomorphisms of Mathlib's `⊗≫` between marked 1-morphisms are canonical.
-/
import Canon.Lemmas.Bicategory.Companions.Basic

/-!
# Canonical coherence isomorphisms

The composition `η ⊗≫ θ` inserts associators and unitors between `η` and `θ`, through the class
`CategoryTheory.BicategoricalCoherence`.  Between marked 1-morphisms the inserted isomorphism is
canonical, so `η ⊗≫ θ` is canonical when `η` and `θ` are.
-/

universe t s w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Companions

variable {B : Type u} [Bicategory.{w, v} B] (K : Companions.{t, s} B) {a b c d : B}

/-- The coherence isomorphism between marked 1-morphisms is canonical. -/
class IsCanonicalCoherence (f g : a ⟶ b) [K.Marked f] [K.Marked g]
    [i : BicategoricalCoherence f g] : Prop where
  out : K.IsCanonical i.iso.hom

/-- A composite `η ⊗≫ θ` of canonical 2-morphisms is canonical. -/
instance isCanonical_bicategoricalComp {f g h i : a ⟶ b} [K.Marked f] [K.Marked g] [K.Marked h]
    [K.Marked i] [BicategoricalCoherence g h] [hc : K.IsCanonicalCoherence g h] (η : f ⟶ g)
    (θ : h ⟶ i) [K.IsCanonical η] [K.IsCanonical θ] : K.IsCanonical (η ⊗≫ θ) := by
  have := hc.out
  exact isCanonical_comp K η (_ ≫ θ)

/-- A composite `e ≪⊗≫ e'` of canonical isomorphisms is canonical. -/
instance isCanonical_bicategoricalIsoComp {f g h i : a ⟶ b} [K.Marked f] [K.Marked g]
    [K.Marked h] [K.Marked i] [BicategoricalCoherence g h] [hc : K.IsCanonicalCoherence g h]
    (e : f ≅ g) (e' : h ≅ i) [K.IsCanonical e.hom] [K.IsCanonical e'.hom] :
    K.IsCanonical (e ≪⊗≫ e').hom := by
  have := hc.out
  exact isCanonical_trans K e (_ ≪≫ e')

/-- The identity coherence is canonical. -/
instance isCanonicalCoherence_refl (f : a ⟶ b) [K.Marked f] :
    @IsCanonicalCoherence B _ K a b f f _ _ (BicategoricalCoherence.refl f) :=
  ⟨isCanonical_refl K f⟩

/-- A coherence under a whiskering on the left is canonical. -/
instance isCanonicalCoherence_whiskerLeft (f : a ⟶ b) [K.Marked f] (g h : b ⟶ c) [K.Marked g]
    [K.Marked h] [i : BicategoricalCoherence g h] [hc : K.IsCanonicalCoherence g h] :
    @IsCanonicalCoherence B _ K a c (f ≫ g) (f ≫ h) _ _
      (BicategoricalCoherence.whiskerLeft f g h) :=
  ⟨have := hc.out; isCanonical_whiskerLeftIso K f i.iso⟩

/-- A coherence under a whiskering on the right is canonical. -/
instance isCanonicalCoherence_whiskerRight (f g : a ⟶ b) (h : b ⟶ c) [K.Marked f] [K.Marked g]
    [K.Marked h] [i : BicategoricalCoherence f g] [hc : K.IsCanonicalCoherence f g] :
    @IsCanonicalCoherence B _ K a c (f ≫ h) (g ≫ h) _ _
      (BicategoricalCoherence.whiskerRight f g h) :=
  ⟨have := hc.out; isCanonical_whiskerRightIso K i.iso h⟩

/-- The insertion of an identity on the right is canonical. -/
instance isCanonicalCoherence_tensorRight (f : a ⟶ b) (g : b ⟶ b) [K.Marked f] [K.Marked g]
    [i : BicategoricalCoherence (𝟙 b) g] [hc : K.IsCanonicalCoherence (𝟙 b) g] :
    @IsCanonicalCoherence B _ K a b f (f ≫ g) _ _
      (BicategoricalCoherence.tensorRight f g) :=
  ⟨have := hc.out; isCanonical_trans K _ (whiskerLeftIso f i.iso)⟩

/-- The deletion of an identity on the right is canonical. -/
instance isCanonicalCoherence_tensorRight' (f : a ⟶ b) (g : b ⟶ b) [K.Marked f] [K.Marked g]
    [i : BicategoricalCoherence g (𝟙 b)] [hc : K.IsCanonicalCoherence g (𝟙 b)] :
    @IsCanonicalCoherence B _ K a b (f ≫ g) f _ _
      (BicategoricalCoherence.tensorRight' f g) :=
  ⟨have := hc.out; isCanonical_trans K (whiskerLeftIso f i.iso) _⟩

/-- The deletion of an identity on the left is canonical. -/
instance isCanonicalCoherence_left (f g : a ⟶ b) [K.Marked f] [K.Marked g]
    [i : BicategoricalCoherence f g] [hc : K.IsCanonicalCoherence f g] :
    @IsCanonicalCoherence B _ K a b (𝟙 a ≫ f) g _ _ (BicategoricalCoherence.left f g) :=
  ⟨have := hc.out; isCanonical_trans K (λ_ f) i.iso⟩

/-- The insertion of an identity on the left is canonical. -/
instance isCanonicalCoherence_left' (f g : a ⟶ b) [K.Marked f] [K.Marked g]
    [i : BicategoricalCoherence f g] [hc : K.IsCanonicalCoherence f g] :
    @IsCanonicalCoherence B _ K a b f (𝟙 a ≫ g) _ _ (BicategoricalCoherence.left' f g) :=
  ⟨have := hc.out; isCanonical_trans K i.iso (λ_ g).symm⟩

/-- The deletion of an identity after a 1-morphism is canonical. -/
instance isCanonicalCoherence_right (f g : a ⟶ b) [K.Marked f] [K.Marked g]
    [i : BicategoricalCoherence f g] [hc : K.IsCanonicalCoherence f g] :
    @IsCanonicalCoherence B _ K a b (f ≫ 𝟙 b) g _ _ (BicategoricalCoherence.right f g) :=
  ⟨have := hc.out; isCanonical_trans K (ρ_ f) i.iso⟩

/-- The insertion of an identity after a 1-morphism is canonical. -/
instance isCanonicalCoherence_right' (f g : a ⟶ b) [K.Marked f] [K.Marked g]
    [i : BicategoricalCoherence f g] [hc : K.IsCanonicalCoherence f g] :
    @IsCanonicalCoherence B _ K a b f (g ≫ 𝟙 b) _ _ (BicategoricalCoherence.right' f g) :=
  ⟨have := hc.out; isCanonical_trans K i.iso (ρ_ g).symm⟩

/-- A rebracketing to the right is canonical. -/
instance isCanonicalCoherence_assoc (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : a ⟶ d)
    [K.Marked f] [K.Marked g] [K.Marked h] [K.Marked k]
    [i : BicategoricalCoherence (f ≫ g ≫ h) k]
    [hc : K.IsCanonicalCoherence (f ≫ g ≫ h) k] :
    @IsCanonicalCoherence B _ K a d ((f ≫ g) ≫ h) k _ _
      (BicategoricalCoherence.assoc f g h k) :=
  ⟨have := hc.out; isCanonical_trans K (α_ f g h) i.iso⟩

/-- A rebracketing from the right is canonical. -/
instance isCanonicalCoherence_assoc' (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : a ⟶ d)
    [K.Marked f] [K.Marked g] [K.Marked h] [K.Marked k]
    [i : BicategoricalCoherence k (f ≫ g ≫ h)]
    [hc : K.IsCanonicalCoherence k (f ≫ g ≫ h)] :
    @IsCanonicalCoherence B _ K a d k ((f ≫ g) ≫ h) _ _
      (BicategoricalCoherence.assoc' f g h k) :=
  ⟨have := hc.out; isCanonical_trans K i.iso (α_ f g h).symm⟩

end CategoryTheory.Bicategory.Companions
