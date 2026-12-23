import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.Naturality
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.Interchange

open CategoryTheory

universe u

noncomputable section

namespace CategoryTheory.FinGroupoid

section

attribute [local instance] homCategory

/-- Associator
and unitors are the classes of the graphs of the comparison functors of iterated homotopy fibre
products; the associator satisfies the pentagon identity (§3.4). A scoped instance.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf pp. 15–16;
Remark 3.9, pdf p. 16; §3.4, pdf p. 14.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
@[instance_reducible]
scoped instance bicategory : Bicategory FinGroupoid.{u} where
  Hom Y Z := Y.Hom Z
  id Y := Hom.id Y
  comp X W := X.comp W
  homCategory Y Z := homCategory Y Z
  whiskerLeft X _ _ η := Hom2Class.whiskerLeft X η
  whiskerRight η W := Hom2Class.whiskerRight W η
  associator X W W' :=
    @asIso _ _ _ _ (Quot.mk _ (Hom2.associator X W W')) (isIso_associator X W W')
  leftUnitor X := @asIso _ _ _ _ (Quot.mk _ (Hom2.leftUnitor X)) (isIso_leftUnitor X)
  rightUnitor X := @asIso _ _ _ _ (Quot.mk _ (Hom2.rightUnitor X)) (isIso_rightUnitor X)
  whiskerLeft_id X W := Hom2Class.whiskerLeft_id X W
  whiskerLeft_comp X _ _ _ η θ := Hom2Class.whiskerLeft_comp X η θ
  id_whiskerLeft {Y Z X X'} η := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (@asIso (Y.Hom Z) _ _ _ (Quot.mk _ (Hom2.leftUnitor X'))
      (isIso_leftUnitor X'))).2 (Hom2Class.id_whiskerLeft η)
  comp_whiskerLeft {Y Z V U} X W {H H'} η := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (@asIso (Y.Hom U) _ _ _ (Quot.mk _ (Hom2.associator X W H'))
      (isIso_associator X W H'))).2 (Hom2Class.comp_whiskerLeft X W η)
  id_whiskerRight X W := Hom2Class.id_whiskerRight X W
  comp_whiskerRight η θ W := Hom2Class.comp_whiskerRight η θ W
  whiskerRight_id {Y Z F G} η := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (@asIso (Y.Hom Z) _ _ _ (Quot.mk _ (Hom2.rightUnitor G))
      (isIso_rightUnitor G))).2 (Hom2Class.whiskerRight_id η)
  whiskerRight_comp {Y Z V U F F'} η W W' :=
    ((Iso.inv_comp_eq (@asIso (Y.Hom U) _ _ _ (Quot.mk _ (Hom2.associator F W W'))
      (isIso_associator F W W'))).2 (Hom2Class.whiskerRight_comp η W W').symm).symm
  whisker_assoc {Y Z V U} W {G G'} η W' := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (@asIso (Y.Hom U) _ _ _ (Quot.mk _ (Hom2.associator W G' W'))
      (isIso_associator W G' W'))).2 (Hom2Class.whisker_assoc W η W')
  whisker_exchange η θ := (Hom2Class.whisker_exchange η θ).symm
  pentagon X W W' W'' := Hom2Class.pentagon X W W' W''
  triangle X W := Hom2Class.triangle X W

end

end CategoryTheory.FinGroupoid
