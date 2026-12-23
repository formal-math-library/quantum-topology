/-
Degrees and the coherence isomorphisms of Mathlib's `⊗≫`.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Degree

/-!
# Degrees of composites up to coherence

The composition `η ⊗≫ θ` inserts associators and unitors between `η` and `θ`, through the class
`CategoryTheory.BicategoricalCoherence`. Between marked 1-cells the inserted isomorphism has degree
one, so the degree of `η ⊗≫ θ` is the product of the degrees of `η` and `θ`.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas.UnitCoherence

variable {M : Type u} [Bicategory.{w, v} M] (I : M) {a b c d : M} [Pointed I a] [Pointed I b]
  [Pointed I c] [Pointed I d]

/-- The coherence isomorphism between two marked 1-cells has degree one. -/
class CoherenceDegree (f g : a ⟶ b) [Marked I f] [Marked I g] [i : BicategoricalCoherence f g] :
    Prop where
  out : deg I i.iso.hom = 1

variable {I} in
/-- The degree of a composite up to coherence. -/
@[simp] theorem deg_bicategoricalComp {f g h i : a ⟶ b} [Marked I f] [Marked I g] [Marked I h]
    [Marked I i] [BicategoricalCoherence g h] [hc : CoherenceDegree I g h] (η : f ⟶ g)
    (θ : h ⟶ i) : deg I (η ⊗≫ θ) = deg I η * deg I θ := by
  unfold bicategoricalComp
  rw [deg_comp, deg_comp, hc.out, one_mul]

variable {I} in
/-- The degree of a composite of isomorphisms up to coherence. -/
@[simp] theorem deg_bicategoricalIsoComp {f g h i : a ⟶ b} [Marked I f] [Marked I g]
    [Marked I h] [Marked I i] [BicategoricalCoherence g h] [hc : CoherenceDegree I g h]
    (e : f ≅ g) (e' : h ≅ i) : deg I (e ≪⊗≫ e').hom = deg I e.hom * deg I e'.hom := by
  unfold bicategoricalIsoComp
  rw [Iso.trans_hom, Iso.trans_hom, deg_comp, deg_comp, hc.out, one_mul]

instance (f : a ⟶ b) [Marked I f] :
    @CoherenceDegree M _ I a b _ _ f f _ _ (BicategoricalCoherence.refl f) :=
  ⟨deg_id I f⟩

instance (f : a ⟶ b) [Marked I f] (g h : b ⟶ c) [Marked I g] [Marked I h]
    [i : BicategoricalCoherence g h] [hc : CoherenceDegree I g h] :
    @CoherenceDegree M _ I a c _ _ (f ≫ g) (f ≫ h) _ _
      (BicategoricalCoherence.whiskerLeft f g h) :=
  ⟨(deg_whiskerLeft f i.iso.hom).trans hc.out⟩

instance (f g : a ⟶ b) (h : b ⟶ c) [Marked I f] [Marked I g] [Marked I h]
    [i : BicategoricalCoherence f g] [hc : CoherenceDegree I f g] :
    @CoherenceDegree M _ I a c _ _ (f ≫ h) (g ≫ h) _ _
      (BicategoricalCoherence.whiskerRight f g h) :=
  ⟨(deg_whiskerRight i.iso.hom h).trans hc.out⟩

instance (f : a ⟶ b) (g : b ⟶ b) [Marked I f] [Marked I g]
    [i : BicategoricalCoherence (𝟙 b) g] [hc : CoherenceDegree I (𝟙 b) g] :
    @CoherenceDegree M _ I a b _ _ f (f ≫ g) _ _ (BicategoricalCoherence.tensorRight f g) :=
  ⟨(deg_comp (ρ_ f).inv (f ◁ i.iso.hom)).trans (by
    rw [deg_whiskerLeft, hc.out, deg_rightUnitor_inv, mul_one])⟩

instance (f : a ⟶ b) (g : b ⟶ b) [Marked I f] [Marked I g]
    [i : BicategoricalCoherence g (𝟙 b)] [hc : CoherenceDegree I g (𝟙 b)] :
    @CoherenceDegree M _ I a b _ _ (f ≫ g) f _ _ (BicategoricalCoherence.tensorRight' f g) :=
  ⟨(deg_comp (f ◁ i.iso.hom) (ρ_ f).hom).trans (by
    rw [deg_whiskerLeft, hc.out, deg_rightUnitor_hom, mul_one])⟩

instance (f g : a ⟶ b) [Marked I f] [Marked I g] [i : BicategoricalCoherence f g]
    [hc : CoherenceDegree I f g] :
    @CoherenceDegree M _ I a b _ _ (𝟙 a ≫ f) g _ _ (BicategoricalCoherence.left f g) :=
  ⟨(deg_comp (λ_ f).hom i.iso.hom).trans (by rw [hc.out, deg_leftUnitor_hom, mul_one])⟩

instance (f g : a ⟶ b) [Marked I f] [Marked I g] [i : BicategoricalCoherence f g]
    [hc : CoherenceDegree I f g] :
    @CoherenceDegree M _ I a b _ _ f (𝟙 a ≫ g) _ _ (BicategoricalCoherence.left' f g) :=
  ⟨(deg_comp i.iso.hom (λ_ g).inv).trans (by rw [hc.out, deg_leftUnitor_inv, mul_one])⟩

instance (f g : a ⟶ b) [Marked I f] [Marked I g] [i : BicategoricalCoherence f g]
    [hc : CoherenceDegree I f g] :
    @CoherenceDegree M _ I a b _ _ (f ≫ 𝟙 b) g _ _ (BicategoricalCoherence.right f g) :=
  ⟨(deg_comp (ρ_ f).hom i.iso.hom).trans (by rw [hc.out, deg_rightUnitor_hom, mul_one])⟩

instance (f g : a ⟶ b) [Marked I f] [Marked I g] [i : BicategoricalCoherence f g]
    [hc : CoherenceDegree I f g] :
    @CoherenceDegree M _ I a b _ _ f (g ≫ 𝟙 b) _ _ (BicategoricalCoherence.right' f g) :=
  ⟨(deg_comp i.iso.hom (ρ_ g).inv).trans (by rw [hc.out, deg_rightUnitor_inv, mul_one])⟩

instance (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : a ⟶ d) [Marked I f] [Marked I g]
    [Marked I h] [Marked I k] [i : BicategoricalCoherence (f ≫ g ≫ h) k]
    [hc : CoherenceDegree I (f ≫ g ≫ h) k] :
    @CoherenceDegree M _ I a d _ _ ((f ≫ g) ≫ h) k _ _
      (BicategoricalCoherence.assoc f g h k) :=
  ⟨(deg_comp (α_ f g h).hom i.iso.hom).trans (by rw [hc.out, deg_associator_hom, mul_one])⟩

instance (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : a ⟶ d) [Marked I f] [Marked I g]
    [Marked I h] [Marked I k] [i : BicategoricalCoherence k (f ≫ g ≫ h)]
    [hc : CoherenceDegree I k (f ≫ g ≫ h)] :
    @CoherenceDegree M _ I a d _ _ k ((f ≫ g) ≫ h) _ _
      (BicategoricalCoherence.assoc' f g h k) :=
  ⟨(deg_comp i.iso.hom (α_ f g h).inv).trans (by rw [hc.out, deg_associator_inv, mul_one])⟩

end ComplementaryLemmas.UnitCoherence
