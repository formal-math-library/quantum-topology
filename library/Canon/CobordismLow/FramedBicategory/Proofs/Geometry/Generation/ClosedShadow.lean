import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetUnder
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetExamples
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Induction
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Standard

/-!
# Generation for closed framed bordisms

Read between the empty signed points, the oriented class is a functor from the framed
endomorphisms of the empty object to the oriented endomorphisms of the unit. It sends gluing to
the tensor product, a class over a vertical composite is cut at a middle level, and a class over
a tensor product comes from the two factors. So the hypotheses of generation reduce to the
standard circles and the cells over single operations.

## Main definitions

* `CobordismLow.endsFunctor`: reading endomorphisms at equal objects.
* `CobordismLow.closedOriented`: the oriented endomorphism of the unit under a closed bordism.

## Main results

* `CobordismLow.generationData_of_atoms`: the data of generation from standard circles and atoms.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SymmetricMonoidalBicategory SymmetricMonoidalBicategoryData
open scoped MonObj ComonObj

noncomputable section

namespace CobordismLow

/-- Endomorphisms of an object read as those of an equal object. -/
def endsFunctor {B : Type*} [Bicategory B] {a b : B} (h : a = b) : (a ⟶ a) ⥤ (b ⟶ b) := by
  subst h
  exact 𝟭 _

/-- The oriented endomorphisms of the unit. -/
private abbrev End₁ := ((unit : BordismPoints ℤˣ) ⟶ unit)

section Transport

variable {X : FramedPoints} {P : BordismPoints ℤˣ} (h : X.orientedPoints = P)

/-- The oriented endomorphism of `P` under a framed endomorphism of `X`. -/
abbrev orientedEnds : FramedBordism X X ⥤ (P ⟶ P) :=
  orientedFunctor X X ⋙ endsFunctor h

/-- It sends the identity to the identity. -/
theorem orientedEnds_obj_id : (orientedEnds h).obj (.id X) = 𝟙 P := by
  subst h
  exact FramedBordism.oriented_id X

/-- It sends gluing to composition. -/
theorem orientedEnds_obj_comp (M N : FramedBordism X X) :
    (orientedEnds h).obj (M.comp N) = (orientedEnds h).obj M ≫ (orientedEnds h).obj N := by
  subst h
  exact M.oriented_comp N

/-- The class read between equal objects lies under the framed class. -/
theorem underlies_orientedEnds_map {M N : FramedBordism X X} (x : M ⟶ N) :
    FramedTwoCell.Underlies x ((orientedEnds h).map x) := by
  subst h
  exact .oriented x

/-- A class over a vertical composite is cut at the middle level. -/
theorem exists_cut_orientedEnds (hX : X.carrier = ∅) {M N : FramedBordism X X} (x : M ⟶ N)
    {Q : P ⟶ P} (f : (orientedEnds h).obj M ⟶ Q) (g : Q ⟶ (orientedEnds h).obj N)
    (hx : (orientedEnds h).map x = f ≫ g) :
    ∃ (R : FramedBordism X X) (a : M ⟶ R) (b : R ⟶ N) (e : (orientedEnds h).obj R = Q),
      x = a ≫ b ∧ (orientedEnds h).map a = f ≫ eqToHom e.symm ∧
        (orientedEnds h).map b = eqToHom e ≫ g := by
  subst h
  exact FramedTwoCell.exists_eq_vcomp hX hX x f g hx

/-- A property of juxtapositions of cells which have it passes from the classes over the factors
of a horizontal composite to the classes over it. -/
theorem of_factor_orientedEnds (hX : X.carrier = ∅)
    (G : ∀ {M N : FramedBordism X X}, (M ⟶ N) → Prop)
    (hhcomp : ∀ {M M' N N' : FramedBordism X X} (x : M ⟶ M') (y : N ⟶ N'), G x → G y →
      G ((FramedTwoCell.whiskerRight x N).vcomp (FramedTwoCell.whiskerLeft M' y) :
        M.comp N ⟶ M'.comp N'))
    {M M' N N' : FramedBordism X X} (x : M.comp N ⟶ M'.comp N')
    (f : (orientedEnds h).obj M ⟶ (orientedEnds h).obj M')
    (g : (orientedEnds h).obj N ⟶ (orientedEnds h).obj N')
    (hx : (orientedEnds h).map x = eqToHom (orientedEnds_obj_comp h M N) ≫
      (Bicategory.whiskerRight f _ ≫ Bicategory.whiskerLeft _ g) ≫
        eqToHom (orientedEnds_obj_comp h M' N').symm)
    (h₁ : ∀ x₁ : M ⟶ M', (orientedEnds h).map x₁ = f → G x₁)
    (h₂ : ∀ x₂ : N ⟶ N', (orientedEnds h).map x₂ = g → G x₂) : G x := by
  subst h
  obtain ⟨a, b, ha, hb, rfl⟩ :=
    FramedTwoCell.exists_eq_whiskerRight_vcomp_whiskerLeft hX x f g (by
      refine hx.trans ?_
      congr 2
      refine (TwoCell.hcomp_comp f (𝟙 _) (𝟙 _) g).symm.trans ?_
      rw [Category.comp_id, Category.id_comp]
      rfl)
  exact hhcomp a b (h₁ a ha) (h₂ b hb)

/-- A bordism over a power of a circle is isomorphic over an identity to standard circles, when
each bordism over the circle is so to one of them. -/
theorem exists_standard_orientedEnds (hX : X.carrier = ∅) {A : P ⟶ P} {ι : Type*}
    (c : ι → FramedBordism X X)
    (hcurve : ∀ N : FramedBordism X X, (orientedEnds h).obj N = A →
      ∃ (k : ι) (e : N ≅ c k) (he : (orientedEnds h).obj N = (orientedEnds h).obj (c k)),
        (orientedEnds h).map e.hom = eqToHom he)
    {m : ℕ} (R : FramedBordism X X) (hR : (orientedEnds h).obj R = Canon.tensorPow A m) :
    ∃ (l : List ι) (e : R ≅ composeList c l)
      (he : (orientedEnds h).obj R = (orientedEnds h).obj (composeList c l)),
      l.length = m ∧ (orientedEnds h).map e.hom = eqToHom he := by
  subst h
  exact FramedBordism.exists_iso_composeList hX c hcurve R hR

end Transport

/-- The oriented endomorphism of the unit under a closed framed bordism. -/
abbrev closedOriented : FramedBordism FramedPoints.empty FramedPoints.empty ⥤ End₁ :=
  orientedEnds (P := (unit : BordismPoints ℤˣ)) FramedPoints.orientedPoints_empty

/-- The oriented endomorphism under a glued bordism is the tensor product. -/
theorem closedOriented_obj_comp (M N : FramedBordism FramedPoints.empty FramedPoints.empty) :
    closedOriented.obj (M.comp N) = closedOriented.obj M ⊗ closedOriented.obj N :=
  orientedEnds_obj_comp _ M N

/-- Standard circles and the cells over single operations give the data of generation for a
property of closed framed cells kept by composition and juxtaposition. -/
theorem generationData_of_atoms {ι : Type*}
    {c : ι → FramedBordism FramedPoints.empty FramedPoints.empty} {A : End₁} [MonObj A]
    [ComonObj A]
    (G : ∀ {P Q : FramedBordism FramedPoints.empty FramedPoints.empty}, (P ⟶ Q) → Prop)
    (hA : ∀ x, closedOriented.obj (c x) = A)
    (hcurve : ∀ N, closedOriented.obj N = A →
      ∃ (k : ι) (e : N ≅ c k) (he : closedOriented.obj N = closedOriented.obj (c k)),
        closedOriented.map e.hom = eqToHom he)
    (hvcomp : ∀ {P Q R : FramedBordism FramedPoints.empty FramedPoints.empty} (x : P ⟶ Q)
      (y : Q ⟶ R), G x → G y → G (x ≫ y))
    (hhcomp : ∀ {P P' Q Q' : FramedBordism FramedPoints.empty FramedPoints.empty} (x : P ⟶ P')
      (y : Q ⟶ Q'), G x → G y →
        G ((FramedTwoCell.whiskerRight x Q).vcomp (FramedTwoCell.whiskerLeft P' y) :
          P.comp Q ⟶ P'.comp Q'))
    (empty : ∀ θ : FramedBordism.id FramedPoints.empty ⟶ FramedBordism.id FramedPoints.empty,
      closedOriented.map θ = 𝟙 _ → G θ)
    (tube : ∀ x y (θ : c x ⟶ c y),
      closedOriented.map θ = eqToHom ((hA x).trans (hA y).symm) → G θ)
    (birth : ∀ x (θ : FramedBordism.id FramedPoints.empty ⟶ c x), closedOriented.map θ =
      eqToHom (orientedEnds_obj_id _) ≫ η[A] ≫ eqToHom (hA x).symm → G θ)
    (death : ∀ x (θ : c x ⟶ FramedBordism.id FramedPoints.empty), closedOriented.map θ =
      eqToHom (hA x) ≫ ε[A] ≫ eqToHom (orientedEnds_obj_id _).symm → G θ)
    (product : ∀ x y z (θ : (c x).comp (c y) ⟶ c z), closedOriented.map θ =
      eqToHom (show _ = A ⊗ A by rw [closedOriented_obj_comp, hA, hA]) ≫ μ[A] ≫
        eqToHom (hA z).symm → G θ)
    (coproduct : ∀ x y z (θ : c x ⟶ (c y).comp (c z)), closedOriented.map θ =
      eqToHom (hA x) ≫ Δ[A] ≫
        eqToHom (show A ⊗ A = _ by rw [closedOriented_obj_comp, hA, hA]) → G θ)
    (exchange : ∀ x y z u (θ : (c x).comp (c y) ⟶ (c z).comp (c u)), closedOriented.map θ =
      eqToHom (show _ = A ⊗ A by rw [closedOriented_obj_comp, hA, hA]) ≫ (β_ A A).hom ≫
        eqToHom (show A ⊗ A = _ by rw [closedOriented_obj_comp, hA, hA]) → G θ) :
    GenerationData closedOriented c A G where
  obj_id := orientedEnds_obj_id _
  obj_comp := closedOriented_obj_comp
  obj_circle := hA
  comp := hvcomp
  cut θ f g h := by
    obtain ⟨R, a, b, e, h₁, h₂, h₃⟩ := exists_cut_orientedEnds _ rfl θ f g h
    exact ⟨R, a, b, e, h₁, h₂, h₃⟩
  standard R hR := exists_standard_orientedEnds _ rfl c hcurve R hR
  factor θ f g h h₁ h₂ := of_factor_orientedEnds _ rfl G hhcomp θ f g h h₁ h₂
  empty := empty
  tube := tube
  birth := birth
  death := death
  product := product
  coproduct := coproduct
  exchange := exchange

end CobordismLow
