/-
Structural 2-cells over structural 2-cells along a homomorphism.
-/
import Canon.Lemmas.Bicategory.OverCell
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Coherence over coherence

Structural isomorphisms built in the same way from associators and unitors lie over one another
(`Pseudofunctor.CoherenceOver`), so composites up to coherence lie over composites up to
coherence (`Pseudofunctor.OverCell.bicategoricalComp`,
`Pseudofunctor.OverCell.bicategoricalIsoComp`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : A ⥤ᵖ D}

/-- The chosen structural isomorphism of `A` lies over that of `D`, with the first square given
and the second determined by it. -/
class CoherenceOver {z w : D} {X Y : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {u u' : z ⟶ w}
    {p p' : X ⟶ Y} (cD : BicategoricalCoherence u u') (cA : BicategoricalCoherence p p')
    (n : u ≫ e' ≅ e ≫ F.map p) (n' : outParam (u' ≫ e' ≅ e ≫ F.map p')) : Prop where
  /-- The relation of the two isomorphisms. -/
  over : F.OverCell n n' cD.iso.hom cA.iso.hom

namespace CoherenceOver

variable {z w x y : D} {X Y Z W : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {e'' : x ⟶ F.obj Z}
  {e₃ : y ⟶ F.obj W} {u u' : z ⟶ w} {p p' : X ⟶ Y} {v v' : w ⟶ x} {q q' : Y ⟶ Z}

instance refl (n : u ≫ e' ≅ e ≫ F.map p) :
    CoherenceOver (BicategoricalCoherence.refl u) (BicategoricalCoherence.refl p) n n :=
  ⟨OverCell.refl n⟩

instance whiskerLeft (n : u ≫ e' ≅ e ≫ F.map p) (m : v ≫ e'' ≅ e' ≫ F.map q)
    (m' : v' ≫ e'' ≅ e' ≫ F.map q') [cD : BicategoricalCoherence v v']
    [cA : BicategoricalCoherence q q'] [h : CoherenceOver cD cA m m'] :
    CoherenceOver (BicategoricalCoherence.whiskerLeft u v v')
      (BicategoricalCoherence.whiskerLeft p q q') (F.compOver n m) (F.compOver n m') :=
  ⟨h.over.whiskerLeft n⟩

instance whiskerRight (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p')
    (m : v ≫ e'' ≅ e' ≫ F.map q) [cD : BicategoricalCoherence u u']
    [cA : BicategoricalCoherence p p'] [h : CoherenceOver cD cA n n'] :
    CoherenceOver (BicategoricalCoherence.whiskerRight u u' v)
      (BicategoricalCoherence.whiskerRight p p' q) (F.compOver n m) (F.compOver n' m) :=
  ⟨h.over.whiskerRight m⟩

instance tensorRight {v : w ⟶ w} {q : Y ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p)
    (m : v ≫ e' ≅ e' ≫ F.map q) [cD : BicategoricalCoherence (𝟙 w) v]
    [cA : BicategoricalCoherence (𝟙 Y) q] [h : CoherenceOver cD cA (F.idOver e') m] :
    CoherenceOver (BicategoricalCoherence.tensorRight u v)
      (BicategoricalCoherence.tensorRight p q) n (F.compOver n m) :=
  ⟨(OverCell.rightUnitor_inv n).comp (h.over.whiskerLeft n)⟩

instance tensorRight' {v : w ⟶ w} {q : Y ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p)
    (m : v ≫ e' ≅ e' ≫ F.map q) [cD : BicategoricalCoherence v (𝟙 w)]
    [cA : BicategoricalCoherence q (𝟙 Y)] [h : CoherenceOver cD cA m (F.idOver e')] :
    CoherenceOver (BicategoricalCoherence.tensorRight' u v)
      (BicategoricalCoherence.tensorRight' p q) (F.compOver n m) n :=
  ⟨(h.over.whiskerLeft n).comp (OverCell.rightUnitor_hom n)⟩

instance left (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p')
    [cD : BicategoricalCoherence u u'] [cA : BicategoricalCoherence p p']
    [h : CoherenceOver cD cA n n'] :
    CoherenceOver (BicategoricalCoherence.left u u') (BicategoricalCoherence.left p p')
      (F.compOver (F.idOver e) n) n' :=
  ⟨(OverCell.leftUnitor_hom n).comp h.over⟩

instance left' (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p')
    [cD : BicategoricalCoherence u u'] [cA : BicategoricalCoherence p p']
    [h : CoherenceOver cD cA n n'] :
    CoherenceOver (BicategoricalCoherence.left' u u') (BicategoricalCoherence.left' p p')
      n (F.compOver (F.idOver e) n') :=
  ⟨h.over.comp (OverCell.leftUnitor_inv n')⟩

instance right (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p')
    [cD : BicategoricalCoherence u u'] [cA : BicategoricalCoherence p p']
    [h : CoherenceOver cD cA n n'] :
    CoherenceOver (BicategoricalCoherence.right u u') (BicategoricalCoherence.right p p')
      (F.compOver n (F.idOver e')) n' :=
  ⟨(OverCell.rightUnitor_hom n).comp h.over⟩

instance right' (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p')
    [cD : BicategoricalCoherence u u'] [cA : BicategoricalCoherence p p']
    [h : CoherenceOver cD cA n n'] :
    CoherenceOver (BicategoricalCoherence.right' u u') (BicategoricalCoherence.right' p p')
      n (F.compOver n' (F.idOver e')) :=
  ⟨h.over.comp (OverCell.rightUnitor_inv n')⟩

instance assoc {r : x ⟶ y} {o : Z ⟶ W} {i : z ⟶ y} {i' : X ⟶ W}
    (n : u ≫ e' ≅ e ≫ F.map p) (m : v ≫ e'' ≅ e' ≫ F.map q) (l : r ≫ e₃ ≅ e'' ≫ F.map o)
    (k : i ≫ e₃ ≅ e ≫ F.map i') [cD : BicategoricalCoherence (u ≫ v ≫ r) i]
    [cA : BicategoricalCoherence (p ≫ q ≫ o) i']
    [h : CoherenceOver cD cA (F.compOver n (F.compOver m l)) k] :
    CoherenceOver (BicategoricalCoherence.assoc u v r i) (BicategoricalCoherence.assoc p q o i')
      (F.compOver (F.compOver n m) l) k :=
  ⟨(OverCell.associator_hom n m l).comp h.over⟩

instance assoc' {r : x ⟶ y} {o : Z ⟶ W} {i : z ⟶ y} {i' : X ⟶ W}
    (n : u ≫ e' ≅ e ≫ F.map p) (m : v ≫ e'' ≅ e' ≫ F.map q) (l : r ≫ e₃ ≅ e'' ≫ F.map o)
    (k : i ≫ e₃ ≅ e ≫ F.map i') [cD : BicategoricalCoherence i (u ≫ v ≫ r)]
    [cA : BicategoricalCoherence i' (p ≫ q ≫ o)]
    [h : CoherenceOver cD cA k (F.compOver n (F.compOver m l))] :
    CoherenceOver (BicategoricalCoherence.assoc' u v r i)
      (BicategoricalCoherence.assoc' p q o i') k (F.compOver (F.compOver n m) l) :=
  ⟨h.over.comp (OverCell.associator_inv n m l)⟩

end CoherenceOver

namespace OverCell

variable {z w : D} {X Y : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}
  {u₁ u₂ u₃ u₄ : z ⟶ w} {p₁ p₂ p₃ p₄ : X ⟶ Y} {n₁ : u₁ ≫ e' ≅ e ≫ F.map p₁}
  {n₂ : u₂ ≫ e' ≅ e ≫ F.map p₂} {n₃ : u₃ ≫ e' ≅ e ≫ F.map p₃}
  {n₄ : u₄ ≫ e' ≅ e ≫ F.map p₄} [cD : BicategoricalCoherence u₂ u₃]
  [cA : BicategoricalCoherence p₂ p₃]

/-- Composites up to coherence lie over composites up to coherence. -/
theorem bicategoricalComp {t : u₁ ⟶ u₂} {t' : u₃ ⟶ u₄} {s : p₁ ⟶ p₂} {s' : p₃ ⟶ p₄}
    (h : F.OverCell n₁ n₂ t s) [hc : CoherenceOver cD cA n₂ n₃]
    (h' : F.OverCell n₃ n₄ t' s') :
    F.OverCell n₁ n₄ (t ⊗≫ t') (s ⊗≫ s') :=
  h.comp (hc.over.comp h')

/-- Composites of invertible cells up to coherence lie over composites up to coherence. -/
theorem bicategoricalIsoComp {t : u₁ ≅ u₂} {t' : u₃ ≅ u₄} {s : p₁ ≅ p₂} {s' : p₃ ≅ p₄}
    (h : F.OverCell n₁ n₂ t.hom s.hom) [hc : CoherenceOver cD cA n₂ n₃]
    (h' : F.OverCell n₃ n₄ t'.hom s'.hom) :
    F.OverCell n₁ n₄ (t ≪⊗≫ t').hom (s ≪⊗≫ s').hom :=
  h.comp (hc.over.comp h')

end OverCell

end CategoryTheory.Pseudofunctor
