/-
Models of refinements of the modular presentation with equivalent balanced pseudomonoids.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.RibbonTransport

/-!
# Models with equivalent balanced pseudomonoids have equivalent evaluations

* `Classification.AdjointsCompare.change`, `Classification.AdjointsCompare.unique`: change of
  the adjoints by isomorphisms, and the cells which squares along an equivalence compare with
  given ones are unique.
* `Classification.areEquivalentObjects_of_cellsCompare`: models of a refinement of the modular
  presentation whose pseudomonoids are compared along an equivalence have equivalent evaluations
  as soon as the adjoints to which the first transports are isomorphic to those of the second.
-/

universe w v t u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace Classification

open Canon.Bridge BordismPresentation.Universal Canon.SymmetricMonoidalPresentation.Free

attribute [local instance] symMon

section Change

variable {N : SymMonBicat.{w, v, t}}

/-- A square changed at one side along an isomorphism commutes with it. -/
theorem squareComm_whiskerLeftIso {a b a' b' : N.carrier} {g : a ⟶ a'} {x : a ⟶ b}
    {x' x'' : a' ⟶ b'} {v : b ⟶ b'} (s : g ≫ x'' ≅ x ≫ v) (δ : x' ≅ x'') :
    SquareComm (whiskerLeftIso g δ ≪≫ s) s (𝟙 x) δ.hom := by
  simp [SquareComm]

variable {D D' : ModularObjectData N} {g : D.obj ⟶ D'.obj}
  {comul : D'.obj ⟶ N.monoidal.tensorObj D'.obj D'.obj}
  {counit : D'.obj ⟶ N.monoidal.tensorUnit.unit}
  {eta : 𝟙 (N.monoidal.tensorObj D'.obj D'.obj) ⟶ D'.mul ≫ comul}
  {epsilon : comul ≫ D'.mul ⟶ 𝟙 D'.obj}
  {etaDagger : D'.mul ≫ comul ⟶ 𝟙 (N.monoidal.tensorObj D'.obj D'.obj)}
  {epsilonDagger : 𝟙 D'.obj ⟶ comul ≫ D'.mul}
  {nu : 𝟙 N.monoidal.tensorUnit.unit ⟶ D'.unit ≫ counit}
  {mu : counit ≫ D'.unit ⟶ 𝟙 D'.obj}
  {nuDagger : D'.unit ≫ counit ⟶ 𝟙 N.monoidal.tensorUnit.unit}
  {muDagger : 𝟙 D'.obj ⟶ counit ≫ D'.unit}
  {sm : N.monoidal.tensorHom g g ≫ D'.mul ≅ D.mul ≫ g}
  {sd : g ≫ comul ≅ D.comul ≫ N.monoidal.tensorHom g g}
  {se : 𝟙 N.monoidal.tensorUnit.unit ≫ D'.unit ≅ D.unit ≫ g}
  {sc : g ≫ counit ≅ D.counit ≫ 𝟙 N.monoidal.tensorUnit.unit}

/-- Squares which compare the adjunctions stay such under isomorphisms of the adjoints which
carry the units and counits to each other. -/
theorem AdjointsCompare.change
    (h : AdjointsCompare D { D' with
      comul := comul, counit := counit, eta := eta, epsilon := epsilon,
      etaDagger := etaDagger, epsilonDagger := epsilonDagger, nu := nu, mu := mu,
      nuDagger := nuDagger, muDagger := muDagger } g sm sd se sc)
    (δ : D'.comul ≅ comul) (γ : D'.counit ≅ counit)
    (he : D'.eta ≫ D'.mul ◁ δ.hom = eta ∧ δ.hom ▷ D'.mul ≫ epsilon = D'.epsilon ∧
      D'.epsilonDagger ≫ δ.hom ▷ D'.mul = epsilonDagger ∧
      D'.mul ◁ δ.hom ≫ etaDagger = D'.etaDagger)
    (hn : D'.nu ≫ D'.unit ◁ γ.hom = nu ∧ γ.hom ▷ D'.unit ≫ mu = D'.mu ∧
      D'.muDagger ≫ γ.hom ▷ D'.unit = muDagger ∧
      D'.unit ◁ γ.hom ≫ nuDagger = D'.nuDagger) :
    AdjointsCompare D D' g sm (whiskerLeftIso g δ ≪≫ sd) se (whiskerLeftIso g γ ≪≫ sc) := by
  have hδ := squareComm_whiskerLeftIso sd δ
  have hγ := squareComm_whiskerLeftIso sc γ
  have hδ' : SquareComm sd (whiskerLeftIso g δ ≪≫ sd) (𝟙 D.comul) δ.inv :=
    SquareComm.inv (Iso.refl _) δ hδ
  have hγ' : SquareComm sc (whiskerLeftIso g γ ≪≫ sc) (𝟙 D.counit) γ.inv :=
    SquareComm.inv (Iso.refl _) γ hγ
  obtain ⟨e₁, e₂, e₃, e₄⟩ := he
  obtain ⟨n₁, n₂, n₃, n₄⟩ := hn
  subst e₁ e₃ n₁ n₃
  constructor
  · simpa using h.eta.comp (hδ'.whiskerLeft sm)
  · simpa [e₂] using (hδ.whiskerRight sm).comp h.epsilon
  · simpa [e₄] using (hδ.whiskerLeft sm).comp h.etaDagger
  · simpa using h.epsilonDagger.comp (hδ'.whiskerRight sm)
  · simpa using h.nu.comp (hγ'.whiskerLeft se)
  · simpa [n₂] using (hγ.whiskerRight se).comp h.mu
  · simpa [n₄] using (hγ.whiskerLeft se).comp h.nuDagger
  · simpa using h.muDagger.comp (hγ'.whiskerRight se)

/-- Squares along an equivalence determine the cells which they compare with given ones. -/
theorem AdjointsCompare.unique (hg : Nonempty (Σ g' : D'.obj ⟶ D.obj, Canon.WeakInverse g g'))
    {eta' : 𝟙 (N.monoidal.tensorObj D'.obj D'.obj) ⟶ D'.mul ≫ comul}
    {epsilon' : comul ≫ D'.mul ⟶ 𝟙 D'.obj}
    {etaDagger' : D'.mul ≫ comul ⟶ 𝟙 (N.monoidal.tensorObj D'.obj D'.obj)}
    {epsilonDagger' : 𝟙 D'.obj ⟶ comul ≫ D'.mul}
    {nu' : 𝟙 N.monoidal.tensorUnit.unit ⟶ D'.unit ≫ counit}
    {mu' : counit ≫ D'.unit ⟶ 𝟙 D'.obj}
    {nuDagger' : D'.unit ≫ counit ⟶ 𝟙 N.monoidal.tensorUnit.unit}
    {muDagger' : 𝟙 D'.obj ⟶ counit ≫ D'.unit}
    (h : AdjointsCompare D { D' with
      comul := comul, counit := counit, eta := eta, epsilon := epsilon,
      etaDagger := etaDagger, epsilonDagger := epsilonDagger, nu := nu, mu := mu,
      nuDagger := nuDagger, muDagger := muDagger } g sm sd se sc)
    (h' : AdjointsCompare D { D' with
      comul := comul, counit := counit, eta := eta', epsilon := epsilon',
      etaDagger := etaDagger', epsilonDagger := epsilonDagger', nu := nu', mu := mu',
      nuDagger := nuDagger', muDagger := muDagger' } g sm sd se sc) :
    eta = eta' ∧ epsilon = epsilon' ∧ etaDagger = etaDagger' ∧ epsilonDagger = epsilonDagger' ∧
      nu = nu' ∧ mu = mu' ∧ nuDagger = nuDagger' ∧ muDagger = muDagger' := by
  obtain ⟨g', i⟩ := hg.some
  have hu : Nonempty (Σ f' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit,
      Canon.WeakInverse (𝟙 N.monoidal.tensorUnit.unit) f') := ⟨⟨_, Canon.WeakInverse.id _⟩⟩
  have hgg : Nonempty (Σ f', Canon.WeakInverse (N.monoidal.tensorHom g g) f') :=
    ⟨⟨_, i.tensor i⟩⟩
  exact ⟨eq_of_whiskerLeft_comp_eq hgg h.eta h'.eta,
    eq_of_whiskerLeft_comp_eq hg h.epsilon h'.epsilon,
    eq_of_whiskerLeft_comp_eq hgg h.etaDagger h'.etaDagger,
    eq_of_whiskerLeft_comp_eq hg h.epsilonDagger h'.epsilonDagger,
    eq_of_whiskerLeft_comp_eq hu h.nu h'.nu, eq_of_whiskerLeft_comp_eq hg h.mu h'.mu,
    eq_of_whiskerLeft_comp_eq hu h.nuDagger h'.nuDagger,
    eq_of_whiskerLeft_comp_eq hg h.muDagger h'.muDagger⟩

end Change

section Models

variable {N : SymMonBicat.{w, v, t}} {S : ParagraphRelation.{u}}

/-- A model of a refinement of the modular presentation is determined by its data. -/
theorem eq_of_refinedData_eq (hS : RefinesModular S) {φ φ' : (refinedPresentation S).Model N}
    (h : refinedData hS φ = refinedData hS φ') : φ = φ' := by
  obtain ⟨o, m, k, r⟩ := φ
  obtain ⟨o', m', k', r'⟩ := φ'
  obtain rfl : o = o' := funext fun _ => congrArg ModularObjectData.obj h
  obtain rfl : @m = @m' := by
    funext a b f
    cases f <;> apply eq_of_heq
    · exact congr_arg_heq ModularObjectData.mul h
    · exact congr_arg_heq ModularObjectData.comul h
    · exact congr_arg_heq ModularObjectData.unit h
    · exact congr_arg_heq ModularObjectData.counit h
  obtain rfl : @k = @k' := by
    funext a b f g x
    cases x <;> apply eq_of_heq
    · exact congr_arg_heq (fun D => D.assoc.hom) h
    · exact congr_arg_heq (fun D => D.assoc.inv) h
    · exact congr_arg_heq (fun D => D.leftUnit.hom) h
    · exact congr_arg_heq (fun D => D.leftUnit.inv) h
    · exact congr_arg_heq (fun D => D.rightUnit.hom) h
    · exact congr_arg_heq (fun D => D.rightUnit.inv) h
    · exact congr_arg_heq (fun D => D.braid.hom) h
    · exact congr_arg_heq (fun D => D.braid.inv) h
    · exact congr_arg_heq (fun D => D.twist.hom) h
    · exact congr_arg_heq (fun D => D.twist.inv) h
    · exact congr_arg_heq ModularObjectData.eta h
    · exact congr_arg_heq ModularObjectData.epsilon h
    · exact congr_arg_heq ModularObjectData.etaDagger h
    · exact congr_arg_heq ModularObjectData.epsilonDagger h
    · exact congr_arg_heq ModularObjectData.nu h
    · exact congr_arg_heq ModularObjectData.mu h
    · exact congr_arg_heq ModularObjectData.nuDagger h
    · exact congr_arg_heq ModularObjectData.muDagger h
  rfl

/-- A model determines the model of the computad which it matches. -/
theorem eq_of_matches {φ : (refinedPresentation S).Model N}
    {R : ∀ {a b : Canon.SymmetricMonoidalComputad.Word (ribbonFree.{u} S).Obj}
      {f g : Canon.SymmetricMonoidalComputad.Sentence (ribbonFree.{u} S).Hom a b},
      (ribbonFree.{u} S).toSymmetricMonoidalComputad.Paragraph f g →
        (ribbonFree.{u} S).toSymmetricMonoidalComputad.Paragraph f g → Prop}
    {J J' : (withRelations (ribbonFree.{u} S) R).Model N.carrier}
    (hJ : Matches id (translatedHom (refinedPresentation.{u} S))
      (translatedCell (refinedPresentation.{u} S)) φ J)
    (hJ' : Matches id (translatedHom (refinedPresentation.{u} S))
      (translatedCell (refinedPresentation.{u} S)) φ J') : J = J' := by
  obtain ⟨⟨o, jh, jk⟩, jr⟩ := J
  obtain ⟨⟨o', jh', jk'⟩, jr'⟩ := J'
  obtain rfl : o = φ.obj := funext fun x => (hJ.obj x).symm
  obtain rfl : o' = φ.obj := funext fun x => (hJ'.obj x).symm
  obtain rfl : @jh = @jh' := by
    funext x y f
    cases f with
    | mk f => exact eq_of_heq ((hJ.hom f).symm.trans (hJ'.hom f))
  obtain rfl : @jk = @jk' := by
    funext x y f g η
    cases η with
    | mk η => exact eq_of_heq ((hJ.hom₂ η).symm.trans (hJ'.hom₂ η))
  rfl

/-- Models whose balanced pseudomonoids are compared along an equivalence have equivalent
evaluations, as soon as adjoints to which the first transports are isomorphic to those of the
second, compatibly with the units and counits. -/
theorem areEquivalentObjects_of_cellsCompare (hS : RefinesModular S)
    {φ φ' : (refinedPresentation S).Model N}
    {R : ∀ {a b : Canon.SymmetricMonoidalComputad.Word (ribbonFree.{u} S).Obj}
      {f g : Canon.SymmetricMonoidalComputad.Sentence (ribbonFree.{u} S).Hom a b},
      (ribbonFree.{u} S).toSymmetricMonoidalComputad.Paragraph f g →
        (ribbonFree.{u} S).toSymmetricMonoidalComputad.Paragraph f g → Prop}
    (hR : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
      {f f' : BinarySentence (refinedPresentation.{u} S).gen₁ a b}
      (p q : Paragraph (refinedPresentation.{u} S).gen₂ f f'),
      (refinedPresentation.{u} S).rel p q → R (ribbonParagraph p) (ribbonParagraph q))
    {J J' : (withRelations (ribbonFree.{u} S) R).Model N.carrier}
    (hJ : Matches id (translatedHom (refinedPresentation.{u} S))
      (translatedCell (refinedPresentation.{u} S)) φ J)
    (hJ' : Matches id (translatedHom (refinedPresentation.{u} S))
      (translatedCell (refinedPresentation.{u} S)) φ' J')
    {D D' : ModularObjectData N} (hD : refinedData hS φ = D)
    (hD' : refinedData hS φ' = D') {g : D.obj ⟶ D'.obj}
    (hg : Nonempty (Σ g' : D'.obj ⟶ D.obj, Canon.WeakInverse g g'))
    {sm : N.monoidal.tensorHom g g ≫ D'.mul ≅ D.mul ≫ g}
    {se : 𝟙 N.monoidal.tensorUnit.unit ≫ D'.unit ≅ D.unit ≫ g}
    (hC : CellsCompare N g sm se D.assoc D.leftUnit D.rightUnit D.braid D.twist
      D'.assoc D'.leftUnit D'.rightUnit D'.braid D'.twist)
    (hiso : ∀ (comul : D'.obj ⟶ N.monoidal.tensorObj D'.obj D'.obj)
      (counit : D'.obj ⟶ N.monoidal.tensorUnit.unit) (eta epsilon etaDagger epsilonDagger
        nu mu nuDagger muDagger sd sc) (φ₁ : (refinedPresentation S).Model N),
      refinedData hS φ₁ = { D' with
        comul := comul, counit := counit, eta := eta, epsilon := epsilon,
        etaDagger := etaDagger, epsilonDagger := epsilonDagger, nu := nu, mu := mu,
        nuDagger := nuDagger, muDagger := muDagger } →
      AdjointsCompare D { D' with
        comul := comul, counit := counit, eta := eta, epsilon := epsilon,
        etaDagger := etaDagger, epsilonDagger := epsilonDagger, nu := nu, mu := mu,
        nuDagger := nuDagger, muDagger := muDagger } g sm sd se sc →
      ∃ (δ : D'.comul ≅ comul) (γ : D'.counit ≅ counit),
        (D'.eta ≫ D'.mul ◁ δ.hom = eta ∧ δ.hom ▷ D'.mul ≫ epsilon = D'.epsilon ∧
          D'.epsilonDagger ≫ δ.hom ▷ D'.mul = epsilonDagger ∧
          D'.mul ◁ δ.hom ≫ etaDagger = D'.etaDagger) ∧
        D'.nu ≫ D'.unit ◁ γ.hom = nu ∧ γ.hom ▷ D'.unit ≫ mu = D'.mu ∧
          D'.muDagger ≫ γ.hom ▷ D'.unit = muDagger ∧
          D'.unit ◁ γ.hom ≫ nuDagger = D'.nuDagger) :
    Canon.AreEquivalentObjects (evalHomomorphism J) (evalHomomorphism J') := by
  obtain ⟨gi, wi⟩ := hg.some
  -- some adjoints on the other side
  let sd₁ : g ≫ gi ≫ D.comul ≫ N.monoidal.tensorHom g g ≅
      D.comul ≫ N.monoidal.tensorHom g g :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso wi.unit.symm _ ≪≫ λ_ _
  let sc₁ : g ≫ gi ≫ D.counit ≫ 𝟙 N.monoidal.tensorUnit.unit ≅
      D.counit ≫ 𝟙 N.monoidal.tensorUnit.unit :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso wi.unit.symm _ ≪≫ λ_ _
  obtain ⟨φ₁, J₁, -, -, η, ε, η', ε', ν, μ, ν', μ', hφ₁, hA₁⟩ :=
    exists_transport hS φ hR J hJ D hD g hg D'.mul _ D'.unit _ D'.assoc D'.leftUnit D'.rightUnit
      D'.braid D'.twist sm sd₁ se sc₁ hC
  obtain ⟨δ, γ, he, hn⟩ := hiso _ _ η ε η' ε' ν μ ν' μ' sd₁ sc₁ φ₁ hφ₁ hA₁
  obtain ⟨φ₂, J₂, hM₂, hE₂, η₂, ε₂, η₂', ε₂', ν₂, μ₂, ν₂', μ₂', hφ₂, hA₂⟩ :=
    exists_transport hS φ hR J hJ D hD g hg D'.mul D'.comul D'.unit D'.counit D'.assoc D'.leftUnit
      D'.rightUnit D'.braid D'.twist sm (whiskerLeftIso g δ ≪≫ sd₁) se
      (whiskerLeftIso g γ ≪≫ sc₁) hC
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    AdjointsCompare.unique (D' := D') hg hA₂ (hA₁.change δ γ he hn)
  obtain rfl : φ₂ = φ' := eq_of_refinedData_eq hS (hφ₂.trans hD'.symm)
  exact eq_of_matches hM₂ hJ' ▸ hE₂

end Models

end Classification

end BordismPresentation
