import Canon.CategoryTheory.Monoidal.Braided.BrTens

universe w v u u₁ v₁

namespace CategoryTheory.BrTensDiagram3

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Functor.LaxMonoidal Functor.OplaxMonoidal Pr

variable {k : Type w} [CommRing k] {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {C D : Pr.{w, v, u} k} [MonoidalCategory C] [IsTensorCategory k C] [MonoidalCategory D]
  [IsTensorCategory k D] {M : Pr.{w, v, u} k} [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- The route of BJS diagram (3), `η_{a, F b ⊙ m}` then `η_{b, m ⊙ G a}` (bimodule associators
and the structure maps of `F`, `G` written out), for a centered structure `s` over monoidal
functors `F`, `G` and maps `f : a ⊗ b ⟶ b ⊗ a`, `g : b ⊗ a ⟶ a ⊗ b` that `F`, resp. `G`, send
to the braiding of the centre: it equals `η_{a ⊗ b, m}` followed by `m ⊴ G(f ≫ g)`. No braiding
of `X` is used.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9.
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem centeredStructure_route_of_maps {F : X ⥤ Center C} [F.Monoidal] {G : X ⥤ Center D}
    [G.Monoidal] (s : CenteredStructure F G M) {a b : X} (m : M) (f : a ⊗ b ⟶ b ⊗ a)
    (g : b ⊗ a ⟶ a ⊗ b) (hf : F.map f = δ F a b ≫ (β_ (F.obj a) (F.obj b)).hom ≫ μ F b a)
    (hg : G.map g = δ G b a ≫ (β_ (G.obj b) (G.obj a)).hom ≫ μ G a b) :
    (δ F a b).f ⊵ₗ m ≫ (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫ (s.η a ((F.obj b).1 ⊙ₗ m)).hom ≫
      (BimoduleAction.middleAssoc (F.obj b).1 m (G.obj a).1).hom ≫
      (s.η b (m ⊙ᵣ (G.obj a).1)).hom ≫ (αᵣ m (G.obj a).1 (G.obj b).1).inv ≫ m ⊴ᵣ (μ G a b).f =
    (s.η (a ⊗ b) m).hom ≫ m ⊴ᵣ (G.map (f ≫ g)).f := by
  have hF : (δ F a b).f ⊵ₗ m ≫ ((F.obj a).2.β (F.obj b).1).hom ⊵ₗ m ≫ (μ F b a).f ⊵ₗ m =
      (F.map f).f ⊵ₗ m := by
    rw [hf, Center.comp_f, Center.comp_f, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.comp_actionHomLeft]
    rfl
  have hG : m ⊴ᵣ (δ G b a).f ≫ m ⊴ᵣ ((G.obj b).2.β (G.obj a).1).hom ≫ m ⊴ᵣ (μ G a b).f =
      m ⊴ᵣ (G.map g).f := by
    rw [hg, Center.comp_f, Center.comp_f, MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_comp]
    rfl
  have hμδF : (μ F b a).f ⊵ₗ m ≫ (δ F b a).f ⊵ₗ m = 𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, ← Center.comp_f, Functor.Monoidal.μ_δ,
      Center.id_f, MonoidalLeftAction.id_actionHomLeft]
  have hμδG : m ⊴ᵣ (μ G b a).f ≫ m ⊴ᵣ (δ G b a).f = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, ← Center.comp_f, Functor.Monoidal.μ_δ,
      Center.id_f, MonoidalRightAction.actionHomRight_id]
  have hS : (αₗ (F.obj b).1 (F.obj a).1 m).hom ≫ (F.obj b).1 ⊴ₗ (s.η a m).hom ≫
      (BimoduleAction.middleAssoc (F.obj b).1 m (G.obj a).1).inv ≫
      (s.η b m).hom ⊵ᵣ (G.obj a).1 ≫ (αᵣ m (G.obj b).1 (G.obj a).1).inv =
      (μ F b a).f ⊵ₗ m ≫ (s.η (b ⊗ a) m).hom ≫ m ⊴ᵣ (δ G b a).f := by
    rw [s.tensor b a m]
    simp only [Category.assoc, reassoc_of% hμδF]
    repeat erw [Category.assoc]
    erw [hμδG, Category.comp_id]
    rfl
  have hF' : ∀ {Z : M} (h : (F.obj (b ⊗ a)).1 ⊙ₗ m ⟶ Z),
      (δ F a b).f ⊵ₗ m ≫ ((F.obj a).2.β (F.obj b).1).hom ⊵ₗ m ≫ (μ F b a).f ⊵ₗ m ≫ h =
        (F.map f).f ⊵ₗ m ≫ h := by
    intro Z h
    rw [← hF]
    repeat erw [Category.assoc]
  have hN := s.naturality_left f m
  rw [s.action_left, s.action_right]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [Iso.hom_inv_id_assoc]
  rw [reassoc_of% hS]
  erw [Category.assoc, Category.assoc]
  erw [hF', hG]
  rw [Functor.map_comp, Center.comp_f, MonoidalRightAction.actionHomRight_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hN).trans (Category.assoc _ _ _))

/-- Under the hypotheses of `centeredStructure_route_of_maps`, the printed diagram (3) commutes
at `(a, b, m)`, that is the route equals `η_{a ⊗ b, m}`, exactly when `m ⊴ G(f ≫ g)` is the
identity. This criterion is not stated in the source.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9.
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem centeredStructure_route_eq_iff {F : X ⥤ Center C} [F.Monoidal] {G : X ⥤ Center D}
    [G.Monoidal] (s : CenteredStructure F G M) {a b : X} (m : M) (f : a ⊗ b ⟶ b ⊗ a)
    (g : b ⊗ a ⟶ a ⊗ b) (hf : F.map f = δ F a b ≫ (β_ (F.obj a) (F.obj b)).hom ≫ μ F b a)
    (hg : G.map g = δ G b a ≫ (β_ (G.obj b) (G.obj a)).hom ≫ μ G a b) :
    ((δ F a b).f ⊵ₗ m ≫ (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫ (s.η a ((F.obj b).1 ⊙ₗ m)).hom ≫
      (BimoduleAction.middleAssoc (F.obj b).1 m (G.obj a).1).hom ≫
      (s.η b (m ⊙ᵣ (G.obj a).1)).hom ≫ (αᵣ m (G.obj a).1 (G.obj b).1).inv ≫ m ⊴ᵣ (μ G a b).f =
    (s.η (a ⊗ b) m).hom) ↔ m ⊴ᵣ (G.map (f ≫ g)).f = 𝟙 _ := by
  rw [centeredStructure_route_of_maps s m f g hf hg]
  constructor
  · intro h
    rw [← cancel_epi (s.η (a ⊗ b) m).hom, h, Category.comp_id]
  · intro h
    rw [h, Category.comp_id]

section Printed

variable {A B : Pr.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A] [IsTensorCategory k A]
  [MonoidalCategory B] [BraidedCategory B] [IsTensorCategory k B]

/-- The printed case of diagram (3): for `A`-`B`-central structures `σC` on `C` and `σD` on `D`
and an `A`-`B`-centered structure `s` on `M`, the route `η_{a, b ⊗ m}` then `η_{b, m ⊗ a}` is
`η_{a ⊗ b, m}` followed by `m ⊴ G(β_{a,b} ≫ β_{b,a})`, the double braiding of `a` and `b` in
`A × Bᵇᵒᵖ` (the braiding of `A`, the reversed braiding of `B`). This differs from the printed
diagram (3), which has the two routes agree; they agree where the double braiding acts on `m`
as the identity (see `tensor_printed_iff`).
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem tensor_printed (σC : CentralStructure A B C)
    (σD : CentralStructure A B D) (s : CenteredStructure σC.functor σD.functor M) (a b : A × B)
    (m : M) :
    (δ σC.functor a b).f ⊵ₗ m ≫ (αₗ (σC.functor.obj a).1 (σC.functor.obj b).1 m).hom ≫
      (s.η a ((σC.functor.obj b).1 ⊙ₗ m)).hom ≫
      (BimoduleAction.middleAssoc (σC.functor.obj b).1 m (σD.functor.obj a).1).hom ≫
      (s.η b (m ⊙ᵣ (σD.functor.obj a).1)).hom ≫
      (αᵣ m (σD.functor.obj a).1 (σD.functor.obj b).1).inv ≫ m ⊴ᵣ (μ σD.functor a b).f =
    (s.η (a ⊗ b) m).hom ≫ m ⊴ᵣ (σD.functor.map
      ((Prod.mk (β_ a.1 b.1).hom (β_ b.2 a.2).inv : a ⊗ b ⟶ b ⊗ a) ≫
        (Prod.mk (β_ b.1 a.1).hom (β_ a.2 b.2).inv : b ⊗ a ⟶ a ⊗ b))).f :=
  centeredStructure_route_of_maps s m _ _ (σC.map_braiding a b) (σD.map_braiding b a)

/-- The printed case of diagram (3) as a criterion: for `A`-`B`-central structures `σC`, `σD`
and an `A`-`B`-centered structure `s` on `M`, the printed diagram (3) commutes at `(a, b, m)`
exactly when `m ⊴ G(β_{a,b} ≫ β_{b,a})` is the identity, `β` the braiding of `A × Bᵇᵒᵖ`.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9
(the criterion is ours).
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem tensor_printed_iff (σC : CentralStructure A B C) (σD : CentralStructure A B D)
    (s : CenteredStructure σC.functor σD.functor M) (a b : A × B) (m : M) :
    ((δ σC.functor a b).f ⊵ₗ m ≫ (αₗ (σC.functor.obj a).1 (σC.functor.obj b).1 m).hom ≫
      (s.η a ((σC.functor.obj b).1 ⊙ₗ m)).hom ≫
      (BimoduleAction.middleAssoc (σC.functor.obj b).1 m (σD.functor.obj a).1).hom ≫
      (s.η b (m ⊙ᵣ (σD.functor.obj a).1)).hom ≫
      (αᵣ m (σD.functor.obj a).1 (σD.functor.obj b).1).inv ≫ m ⊴ᵣ (μ σD.functor a b).f =
    (s.η (a ⊗ b) m).hom) ↔ m ⊴ᵣ (σD.functor.map
      ((Prod.mk (β_ a.1 b.1).hom (β_ b.2 a.2).inv : a ⊗ b ⟶ b ⊗ a) ≫
        (Prod.mk (β_ b.1 a.1).hom (β_ a.2 b.2).inv : b ⊗ a ⟶ a ⊗ b))).f = 𝟙 _ :=
  centeredStructure_route_eq_iff s m _ _ (σC.map_braiding a b) (σD.map_braiding b a)

/-- Where the braidings of `A` and of `B` are symmetric (`β_{y,x} ∘ β_{x,y} = 𝟙`), the printed
diagram (3) commutes for every `A`-`B`-centered structure: the route `η_{a, b ⊗ m}` then
`η_{b, m ⊗ a}` is `η_{a ⊗ b, m}`. So the print and the tensor law of `CenteredStructure` can
part only where `A` or `B` is not symmetric.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9
(the symmetric case is ours).
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem tensor_printed_of_symmetric (hA : ∀ x y : A, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 _)
    (hB : ∀ x y : B, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 _) (σC : CentralStructure A B C)
    (σD : CentralStructure A B D) (s : CenteredStructure σC.functor σD.functor M) (a b : A × B)
    (m : M) :
    (δ σC.functor a b).f ⊵ₗ m ≫ (αₗ (σC.functor.obj a).1 (σC.functor.obj b).1 m).hom ≫
      (s.η a ((σC.functor.obj b).1 ⊙ₗ m)).hom ≫
      (BimoduleAction.middleAssoc (σC.functor.obj b).1 m (σD.functor.obj a).1).hom ≫
      (s.η b (m ⊙ᵣ (σD.functor.obj a).1)).hom ≫
      (αᵣ m (σD.functor.obj a).1 (σD.functor.obj b).1).inv ≫ m ⊴ᵣ (μ σD.functor a b).f =
    (s.η (a ⊗ b) m).hom := by
  rw [tensor_printed_iff]
  have e : ((Prod.mk (β_ a.1 b.1).hom (β_ b.2 a.2).inv : a ⊗ b ⟶ b ⊗ a) ≫
      (Prod.mk (β_ b.1 a.1).hom (β_ a.2 b.2).inv : b ⊗ a ⟶ a ⊗ b)) = 𝟙 (a ⊗ b) := by
    refine Prod.ext ?_ ?_
    · exact hA a.1 b.1
    · change (β_ b.2 a.2).inv ≫ (β_ a.2 b.2).inv = 𝟙 _
      rw [Iso.inv_ext (hB a.2 b.2), Iso.inv_hom_id]
  rw [e, Functor.map_id, Center.id_f, MonoidalRightAction.actionHomRight_id]

end Printed

end CategoryTheory.BrTensDiagram3
