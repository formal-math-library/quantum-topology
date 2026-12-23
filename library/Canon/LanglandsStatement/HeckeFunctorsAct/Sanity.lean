import Canon.InfinityCat.AssociatedSquare.Sanity
import Canon.LanglandsStatement.HeckeFunctorsAct
import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.LanglandsTheory.Hecke.SquaresAgree
import Canon.Lemmas.LanglandsSpectral.HK.CommutingSquares
import Canon.Lemmas.SatakeTheory.TransportComparison

/-!
# Tests of the comparisons of composites of transports

A composite transport is a transport along the composite edge to the composite functor, and a
comparison composes componentwise with the one transport to the other.  For a coCartesian
fibration every square of edges has, for every choice of functors and transports along its sides,
a canonical equivalence, unique up to homotopy; for a category of elements it says that the two
composite maps of values are equal.  In the nerve of a group the canonical equivalence from the
constant transport to the one twisted by a generator is not the identity, though the identity is
an equivalence of the same composites.  In the fork, two objects over the start of a chain of
three, a transport to a composite of associated functors need not be a composite transport, and
an equivalence of composites that differs at the two objects is canonical for no transports.
-/

namespace SatakeTheory.HeckeFunctorsActSanity

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

universe u

variable {X S K : SSet.{u}} {p : X ⟶ S} {s t t' v : S _⦋0⦌}

/-- The edge of a cylinder at a vertex. -/
abbrev comp (h : K ⊗ Δ[1] ⟶ X) (k : K _⦋0⦌) : X _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)

/-- The faces of the triangle of a prism at a vertex are the components of its sides. -/
theorem face_component (ρ : K ⊗ Δ[2] ⟶ X) (k : K _⦋0⦌) (i : Fin 3) :
    X.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ ρ)) =
      comp (K ◁ stdSimplex.δ i ≫ ρ) k := by
  rw [comp, reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]

/-- The sides of a constant prism of the base. -/
theorem face_base (x : S _⦋2⦌) (i : Fin 3) :
    K ◁ SSet.stdSimplex.δ i ≫ snd K Δ[2] ≫ SSet.yonedaEquiv.symm x =
      snd K Δ[1] ≫ SSet.yonedaEquiv.symm (S.δ i x) := by
  rw [whiskerLeft_snd_assoc]
  refine congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective ?_)
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The end of the first side of a prism is the start of the second. -/
theorem ι₁_δ_two (ρ : K ⊗ Δ[2] ⟶ X) :
    ι₁ ≫ K ◁ stdSimplex.δ 2 ≫ ρ = ι₀ ≫ K ◁ stdSimplex.δ 0 ≫ ρ := by
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ ρ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  ext d y
  exact SSet.stdSimplex.ext _ _ fun l => rfl

/-- The start of the long side of a prism is the start of the first. -/
theorem ι₀_δ_one (ρ : K ⊗ Δ[2] ⟶ X) :
    ι₀ ≫ K ◁ stdSimplex.δ 1 ≫ ρ = ι₀ ≫ K ◁ stdSimplex.δ 2 ≫ ρ := by
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ ρ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  ext d y
  exact SSet.stdSimplex.ext _ _ fun l => rfl

/-- The end of the long side of a prism is the end of the second. -/
theorem ι₁_δ_one (ρ : K ⊗ Δ[2] ⟶ X) :
    ι₁ ≫ K ◁ stdSimplex.δ 1 ≫ ρ = ι₁ ≫ K ◁ stdSimplex.δ 0 ≫ ρ := by
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ ρ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  ext d y
  exact SSet.stdSimplex.ext _ _ fun l => rfl

/-- A comparison, composed at a vertex with the first transport, gives the second. -/
theorem component_comparison {e : Edge s v} {c c' : K ⊗ Δ[1] ⟶ X}
    {θ : K ⊗ Δ[1] ⟶ (fibre p v : SSet.{u})} (hθ : IsTransportComparison p e c c' θ)
    (k : K _⦋0⦌) : ∃ x : X _⦋2⦌, X.δ 2 x = comp c k ∧ X.δ 0 x = comp (θ ≫ (fibre p v).ι) k ∧
      X.δ 1 x = comp c' k := by
  obtain ⟨ρ, -, h₂, h₀, h₁⟩ := hθ
  exact ⟨_, by rw [face_component, h₂], by rw [face_component, h₀], by rw [face_component, h₁]⟩

/-- A composite transport is a transport along the composite edge from the inclusion to the
composite functor, which is therefore associated to that edge. -/
theorem isAssociatedFunctor_of_composite [Quasicategory S] [InnerFibration p] {f : Edge s t}
    {g : Edge t v}
    {e : Edge s v} {σ : Edge.CompStruct f g e} {P : (fibre p s : SSet.{u}) ⟶ fibre p t}
    {Q : (fibre p t : SSet.{u}) ⟶ fibre p v} {c : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hc : IsCompositeTransport p σ P Q c) :
    IsCoCartesianTransformation p e.edge c ∧ ι₀ ≫ c = (fibre p s).ι ∧
      ι₁ ≫ c = (P ≫ Q) ≫ (fibre p v).ι ∧ IsAssociatedFunctor p e (P ≫ Q) := by
  obtain ⟨τ, h, k, hh, hh₀, -, hk, -, hk₁, hτp, h₂, h₀, h₁⟩ := hc
  have hc : IsCoCartesianTransformation p e.edge c := by
    refine ⟨?_, fun x => ?_⟩
    · rw [← h₁, Category.assoc, hτp, face_base, σ.d₁]
    · have hlong := IsCoCartesianEdge.long_of_triangle (p := p) inferInstance
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ τ))
        (by rw [face_component, h₂]; exact hh.2 x)
        (by rw [face_component, h₀, comp, lift_whiskerRight_assoc, const_comp]; exact hk.2 _)
      rwa [face_component, h₁] at hlong
  have e₀ : ι₀ ≫ c = (fibre p s).ι := by rw [← h₁, ι₀_δ_one, h₂, hh₀]
  have e₁ : ι₁ ≫ c = (P ≫ Q) ≫ (fibre p v).ι := by
    rw [← h₁, ι₁_δ_one, h₀, ι₁_comp_assoc, hk₁, Category.assoc]
  exact ⟨hc, e₀, e₁, c, hc, e₀, e₁⟩

/-- The steps of a composite transport are coCartesian: the two functors are the associated ones. -/
theorem isAssociatedFunctor_steps {f : Edge s t} {g : Edge t v} {e : Edge s v}
    {σ : Edge.CompStruct f g e} {P : (fibre p s : SSet.{u}) ⟶ fibre p t}
    {Q : (fibre p t : SSet.{u}) ⟶ fibre p v} {c : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hc : IsCompositeTransport p σ P Q c) :
    IsAssociatedFunctor p f P ∧ IsAssociatedFunctor p g Q :=
  let ⟨_, h, k, hh, hh₀, hh₁, hk, hk₀, hk₁, _⟩ := hc
  ⟨⟨h, hh, hh₀, hh₁⟩, k, hk, hk₀, hk₁⟩

section Square

variable {f : Edge s t} {g : Edge t v} {f' : Edge s t'} {g' : Edge t' v} {e : Edge s v}
  {σ : Edge.CompStruct f g e} {σ' : Edge.CompStruct f' g' e}

/-- A canonical equivalence joins the composites of whichever functors its transports go to. -/
theorem canonicalEquivalence_ends [Quasicategory S] [InnerFibration p]
    (η : CanonicalEquivalence p σ σ')
    {P : (fibre p s : SSet.{u}) ⟶ fibre p t} {Q : (fibre p t : SSet.{u}) ⟶ fibre p v}
    {P' : (fibre p s : SSet.{u}) ⟶ fibre p t'} {Q' : (fibre p t' : SSet.{u}) ⟶ fibre p v}
    (hc : IsCompositeTransport p σ P Q η.transport)
    (hc' : IsCompositeTransport p σ' P' Q' η.transport') :
    ι₀ ≫ η.hom = P ≫ Q ∧ ι₁ ≫ η.hom = P' ≫ Q' := by
  rw [η.ι₀_hom, η.ι₁_hom]
  exact ⟨(cancel_mono (fibre p v).ι).1
      ((isAssociatedFunctor_of_composite η.isComposite).2.2.1.symm.trans
        (isAssociatedFunctor_of_composite hc).2.2.1),
    (cancel_mono (fibre p v).ι).1
      ((isAssociatedFunctor_of_composite η.isComposite').2.2.1.symm.trans
        (isAssociatedFunctor_of_composite hc').2.2.1)⟩

/-- **Existence for every choice**: for a coCartesian fibration any functors associated to the
sides of a square, over any triangles, are those of a canonical equivalence. -/
theorem exists_canonicalEquivalence [Quasicategory S] (hp : IsCoCartesianFibration p)
    (σ : Edge.CompStruct f g e) (σ' : Edge.CompStruct f' g' e)
    {P : (fibre p s : SSet.{u}) ⟶ fibre p t} {Q : (fibre p t : SSet.{u}) ⟶ fibre p v}
    {P' : (fibre p s : SSet.{u}) ⟶ fibre p t'} {Q' : (fibre p t' : SSet.{u}) ⟶ fibre p v}
    (hP : IsAssociatedFunctor p f P) (hQ : IsAssociatedFunctor p g Q)
    (hP' : IsAssociatedFunctor p f' P') (hQ' : IsAssociatedFunctor p g' Q') :
    ∃ η : CanonicalEquivalence p σ σ',
      η.first = P ∧ η.second = Q ∧ η.first' = P' ∧ η.second' = Q' := by
  have := hp.1
  obtain ⟨c, hc⟩ := LanglandsTheory.exists_isCompositeTransport σ hP hQ
  obtain ⟨c', hc'⟩ := LanglandsTheory.exists_isCompositeTransport σ' hP' hQ'
  obtain ⟨η, -, -, h⟩ := LanglandsTheory.exists_canonicalEquivalence hp hc hc'
  exact ⟨η, h⟩

/-- A square with a canonical equivalence commutes: the composites of any functors associated to
its sides are naturally equivalent over the base. -/
theorem associatedFunctorsCommute_of_canonical [Quasicategory S] (hp : IsCoCartesianFibration p)
    (η : CanonicalEquivalence p σ σ') : AssociatedFunctorsCommute p f g f' g' := by
  have := hp.1
  obtain ⟨hP₀, hQ₀⟩ := isAssociatedFunctor_steps η.isComposite
  obtain ⟨hP₁, hQ₁⟩ := isAssociatedFunctor_steps η.isComposite'
  refine ⟨⟨_, _, _, _, hP₀, hQ₀, hP₁, hQ₁⟩, fun P Q P' Q' hP hQ hP' hQ' => ?_⟩
  obtain ⟨ζ, rfl, rfl, rfl, rfl⟩ := exists_canonicalEquivalence hp σ σ' hP hQ hP' hQ'
  simp only [← Category.assoc]
  exact LanglandsSpectral.areNaturallyEquivalentOver_ι_of_areNaturallyEquivalent
    ⟨ζ.hom, ζ.ι₀_hom, ζ.ι₁_hom, ζ.isInvertible⟩

/-- For a coCartesian fibration the ends and invertibility follow from the comparison: every
comparison of composite transports is a canonical equivalence. -/
theorem exists_canonicalEquivalence_of_comparison [Quasicategory S]
    (hp : IsCoCartesianFibration p)
    {P : (fibre p s : SSet.{u}) ⟶ fibre p t} {Q : (fibre p t : SSet.{u}) ⟶ fibre p v}
    {P' : (fibre p s : SSet.{u}) ⟶ fibre p t'} {Q' : (fibre p t' : SSet.{u}) ⟶ fibre p v}
    {c c' : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X}
    {θ : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ (fibre p v : SSet.{u})}
    (hc : IsCompositeTransport p σ P Q c) (hc' : IsCompositeTransport p σ' P' Q' c')
    (hθ : IsTransportComparison p e c c' θ) :
    ∃ η : CanonicalEquivalence p σ σ', η.hom = θ := by
  obtain ⟨ρ, hρp, h₂, h₀, h₁⟩ := hθ
  have := hp.1
  obtain ⟨hcc, -, c₁, -⟩ := isAssociatedFunctor_of_composite hc
  obtain ⟨hcc', -, c₁', -⟩ := isAssociatedFunctor_of_composite hc'
  refine ⟨⟨P, Q, P', Q', c, c', θ, hc, hc', ?_, ?_, fun x => ?_, ρ, hρp, h₂, h₀, h₁⟩, rfl⟩
  · rw [← cancel_mono (fibre p v).ι, Category.assoc, ← h₀, ← ι₁_δ_two, h₂, c₁]
  · rw [← cancel_mono (fibre p v).ι, Category.assoc, ← h₀, ← ι₁_δ_one, h₁, c₁']
  · refine Straightening.isInvertibleEdge_fibre hp _ ?_
    have h := IsCoCartesianEdge.second_of_triangle hp.1
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ ρ))
      (by rw [face_component, h₂]; exact hcc.2 x) (by rw [face_component, h₁]; exact hcc'.2 x)
    rw [face_component, h₀, comp, ← Category.assoc, SSet.yonedaEquiv_comp] at h
    exact h

end Square

/-- **Two transports along one edge compare**: for a coCartesian fibration two coCartesian
transformations over one edge with a common start have a comparison, and it is invertible. -/
theorem exists_comparison [Quasicategory S] (hp : IsCoCartesianFibration p) {e : Edge s v}
    {c c' : K ⊗ Δ[1] ⟶ X} (hc : IsCoCartesianTransformation p e.edge c)
    (hc' : IsCoCartesianTransformation p e.edge c') (h₀ : ι₀ ≫ c = ι₀ ≫ c')
    {F F' : K ⟶ (fibre p v : SSet.{u})} (hF : ι₁ ≫ c = F ≫ (fibre p v).ι)
    (hF' : ι₁ ≫ c' = F' ≫ (fibre p v).ι) :
    ∃ θ, ι₀ ≫ θ = F ∧ ι₁ ≫ θ = F' ∧ IsInvertibleTransformation θ ∧
      IsTransportComparison p e c c' θ :=
  LanglandsTheory.exists_transportComparison hp hc hc' h₀ hF hF'

/-- A homotopy of two comparisons to the second transport: a prism in the fibre with them as first
and long sides, whose last side stays at the end of that transport. -/
def IsHomotopyUnder (c' : K ⊗ Δ[1] ⟶ X) (θ θ' : K ⊗ Δ[1] ⟶ (fibre p v : SSet.{u}))
    (r : K ⊗ Δ[2] ⟶ (fibre p v : SSet.{u})) : Prop :=
  _ ◁ stdSimplex.δ 2 ≫ r = θ ∧ _ ◁ stdSimplex.δ 1 ≫ r = θ' ∧
    (_ ◁ stdSimplex.δ 0 ≫ r) ≫ (fibre p v).ι = fst _ Δ[1] ≫ ι₁ ≫ c'

/-- Any two comparisons from a composite transport to a transport are homotopic. -/
theorem comparison_unique [Quasicategory S] (hp : InnerFibration p) {f : Edge s t} {g : Edge t v}
    {e : Edge s v} {σ : Edge.CompStruct f g e} {P : (fibre p s : SSet.{u}) ⟶ fibre p t}
    {Q : (fibre p t : SSet.{u}) ⟶ fibre p v} {c c' : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X}
    {θ θ' : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ (fibre p v : SSet.{u})}
    (hc : IsCompositeTransport p σ P Q c) (hθ : IsTransportComparison p e c c' θ)
    (hθ' : IsTransportComparison p e c c' θ') : ∃ r, IsHomotopyUnder c' θ θ' r :=
  have := hp
  hθ.exists_homotopy hp (isAssociatedFunctor_of_composite hc).1.2 hθ'

/-- **Uniqueness**: canonical equivalences of a square with the same transports are homotopic. -/
theorem canonicalEquivalence_unique [Quasicategory S] (hp : InnerFibration p) {f : Edge s t}
    {g : Edge t v} {f' : Edge s t'} {g' : Edge t' v} {e : Edge s v}
    {σ : Edge.CompStruct f g e} {σ' : Edge.CompStruct f' g' e}
    (η ζ : CanonicalEquivalence p σ σ') (h : η.transport = ζ.transport)
    (h' : η.transport' = ζ.transport') :
    ∃ r, IsHomotopyUnder η.transport' η.hom ζ.hom r :=
  comparison_unique hp η.isComposite η.isComparison (h ▸ h' ▸ ζ.isComparison)

section Elements

universe w
variable {B : Type u} [Category.{w} B] (F : B ⥤ Type u)

/-- For a category of elements a canonical equivalence makes the composite maps of values
equal. -/
theorem map_eq_of_canonical {a b b' c : B} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'} {g' : b' ⟶ c}
    {e : Edge (X := nerve B) (nerveEquiv.symm a) (nerveEquiv.symm c)}
    {σ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) e}
    {σ' : Edge.CompStruct (nerve.edgeMk f') (nerve.edgeMk g') e}
    (η : CanonicalEquivalence (nerveMap (CategoryOfElements.π F)) σ σ')
    (x : F.obj a) : F.map g (F.map f x) = F.map g' (F.map f' x) :=
  (AssociatedSquareSanity.associatedFunctorsCommute_elements_iff F f g f' g').1
    (associatedFunctorsCommute_of_canonical (isCoCartesianFibration_nerveMap_π F) η) x

/-- A commutative square of the base has a canonical equivalence. -/
theorem exists_canonicalEquivalence_of_comm {a b b' c : B} (f : a ⟶ b) (g : b ⟶ c) (f' : a ⟶ b')
    (g' : b' ⟶ c) (h : f ≫ g = f' ≫ g') :
    ∃ (e : Edge _ _) (σ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) e)
      (σ' : Edge.CompStruct (nerve.edgeMk f') (nerve.edgeMk g') e),
      Nonempty (CanonicalEquivalence (nerveMap (CategoryOfElements.π F)) σ σ') :=
  by
  have hp := isCoCartesianFibration_nerveMap_π F
  obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  obtain ⟨σ'⟩ := (nerve.nonempty_compStruct_iff f' g' (f ≫ g)).2 h.symm
  obtain ⟨P, hP⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk f)
  obtain ⟨Q, hQ⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk g)
  obtain ⟨P', hP'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk f')
  obtain ⟨Q', hQ'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk g')
  obtain ⟨η, -⟩ := exists_canonicalEquivalence hp σ σ' hP hQ hP' hQ'
  exact ⟨_, σ, σ', ⟨η⟩⟩

/-- The square with twice the same pair of sides has a canonical equivalence. -/
theorem exists_canonicalEquivalence_self {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ∃ (e : Edge _ _) (σ σ' : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) e),
      Nonempty (CanonicalEquivalence (nerveMap (CategoryOfElements.π F)) σ σ') :=
  exists_canonicalEquivalence_of_comm F f g f g rfl

end Elements

/-- Negation then identity and identity then identity on booleans have no canonical
equivalence. -/
theorem not_canonicalEquivalence_not
    (e : Edge (X := nerve (Type)) (nerveEquiv.symm Bool) (nerveEquiv.symm Bool))
    (σ : Edge.CompStruct (nerve.edgeMk (↾not : Bool ⟶ Bool)) (nerve.edgeMk (𝟙 Bool)) e)
    (σ' : Edge.CompStruct (nerve.edgeMk (𝟙 Bool)) (nerve.edgeMk (𝟙 Bool)) e) :
    IsEmpty (CanonicalEquivalence (nerveMap (CategoryOfElements.π uliftFunctor.{1, 0})) σ σ') :=
  ⟨fun η => AssociatedSquareSanity.not_associatedFunctorsCommute_not
    (associatedFunctorsCommute_of_canonical (isCoCartesianFibration_nerveMap_π _) η)⟩

/-- The start of the interval, as a map. -/
def firstVertex : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2) :=
  SSet.yonedaEquiv.symm (nerveEquiv.symm (0 : Fin 2))

/-- Where an edge has no associated functor no square on it has a canonical equivalence. -/
theorem not_canonicalEquivalence_firstVertex
    (e : Edge (X := nerve (Fin 2)) (nerveEquiv.symm 0) (nerveEquiv.symm 1))
    (σ σ' : Edge.CompStruct (nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
      (nerve.edgeMk (𝟙 (1 : Fin 2))) e) :
    IsEmpty (CanonicalEquivalence firstVertex σ σ') := by
  refine ⟨fun η => ?_⟩
  let P := η.first
  let x : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hx : x ∈ (fibre firstVertex (nerveEquiv.symm (0 : Fin 2))).obj (op ⦋0⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, rfl⟩
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (P.app _ ⟨x, hx⟩).2
  exact absurd (show (1 : Fin 2) = 0 from
    congrArg (fun z : ComposableArrows (Fin 2) 0 => z.obj 0) hφ) (by decide)

section Steps

/-- Four objects over a chain of three, the last two over the last. -/
def lastPair : Fin 4 →o Fin 3 where
  toFun i := ⟨min i.val 2, by omega⟩
  monotone' i j (h : i.val ≤ j.val) := show min i.val 2 ≤ min j.val 2 by omega

/-- Their nerves. -/
abbrev overChain : nerve (Fin 4) ⟶ nerve (Fin 3) := nerveMap lastPair.monotone.functor

/-- The step from `i` to `j` of the chain. -/
abbrev chainEdge (i j : Fin 3) (h : i ≤ j) :
    Edge (X := nerve (Fin 3)) (nerveEquiv.symm i) (nerveEquiv.symm j) :=
  nerve.edgeMk (homOfLE h)

/-- A map to a fibre that is constant at one of its objects. -/
def constIn {i j : Fin 3} (a : Fin 4) (ha : lastPair a = j) :
    (fibre overChain (nerveEquiv.symm i) : SSet.{0}) ⟶ fibre overChain (nerveEquiv.symm j) :=
  Subcomplex.lift (SSet.const (nerveEquiv.symm a))
    (range_le_fibre _ _ _ (by subst ha; rfl))

/-- A composite transport needs coCartesian steps: the step from `1` to `3` is not one, as it does
not lie below `2`. -/
theorem not_compositeTransport_nonCoCartesian
    (σ : Edge.CompStruct (chainEdge 0 1 (by decide)) (chainEdge 1 2 (by decide))
      (chainEdge 0 2 (by decide))) :
    ¬ ∃ c, IsCompositeTransport overChain σ (constIn 1 rfl) (constIn 3 rfl) c := by
  rintro ⟨c, -, -, k, -, -, -, ⟨-, hk⟩, hk₀, hk₁, -⟩
  let x : (fibre overChain (nerveEquiv.symm (1 : Fin 3)) : SSet.{0}) _⦋0⦌ :=
    ⟨nerveEquiv.symm (1 : Fin 4), (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, rfl⟩⟩
  have h₀ : (comp k x).obj 0 = (1 : Fin 4) := by
    have e : (nerve (Fin 4)).δ 1 (comp k x) = (ι₀ ≫ k).app _ x := δ_one_component k x
    rw [hk₀] at e
    exact congrArg (fun z : ComposableArrows (Fin 4) 0 => z.obj 0) e
  have h₁ : (comp k x).obj 1 = (3 : Fin 4) := by
    have e : (nerve (Fin 4)).δ 0 (comp k x) = (ι₁ ≫ k).app _ x := δ_zero_component k x
    rw [hk₁] at e
    exact congrArg (fun z : ComposableArrows (Fin 4) 0 => z.obj 0) e
  have he : comp k x = ComposableArrows.mk₁ (homOfLE (by decide : (1 : Fin 4) ≤ 3)) :=
    ComposableArrows.ext₁ h₀ h₁ (Subsingleton.elim _ _)
  have hk' := hk x
  rw [show SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ k) = _ from he] at hk'
  obtain ⟨h, -⟩ := ((isCoCartesianEdge_nerveMap_mk₁_iff _ _).1 hk'
    (homOfLE (by decide : (1 : Fin 4) ≤ 2)) (𝟙 _) (Subsingleton.elim _ _)).exists
  exact absurd (leOfHom h) (by decide)

/-- Maps over the first object are constant at it. -/
theorem eq_const_zero {K : SSet.{0}} (f : K ⟶ nerve (Fin 4))
    (hf : f ≫ overChain = SSet.const (nerveEquiv.symm (0 : Fin 3))) :
    f = SSet.const (nerveEquiv.symm (0 : Fin 4)) := by
  ext d z i
  have hz := ConcreteCategory.congr_hom (NatTrans.congr_app hf d) z
  have h : (((f ≫ overChain).app d z : ComposableArrows (Fin 3) _).obj i) = 0 :=
    congrArg (fun w : ComposableArrows (Fin 3) _ => w.obj i) hz
  have h' : min ((f.app d z).obj i).val 2 = 0 := congrArg Fin.val h
  change ((f.app d z).obj i).val = 0
  omega

/-- Maps over the middle object are constant at it. -/
theorem eq_const_one {K : SSet.{0}} (f : K ⟶ nerve (Fin 4))
    (hf : f ≫ overChain = SSet.const (nerveEquiv.symm (1 : Fin 3))) :
    f = SSet.const (nerveEquiv.symm (1 : Fin 4)) := by
  ext d z i
  have hz := ConcreteCategory.congr_hom (NatTrans.congr_app hf d) z
  have h : (((f ≫ overChain).app d z : ComposableArrows (Fin 3) _).obj i) = 1 :=
    congrArg (fun w : ComposableArrows (Fin 3) _ => w.obj i) hz
  have h' : min ((f.app d z).obj i).val 2 = 1 := congrArg Fin.val h
  change ((f.app d z).obj i).val = 1
  omega

/-- The simplex `0 ⟶ 1 ⟶ 2`. -/
def chainPath : (nerve (Fin 4)) _⦋2⦌ :=
  ComposableArrows.mk₂ (homOfLE (by decide : (0 : Fin 4) ≤ 1))
    (homOfLE (by decide : (1 : Fin 4) ≤ 2))

/-- The steps `0 ⟶ 1 ⟶ 2` are coCartesian and compose to a transport. -/
theorem exists_compositeTransport_chain
    (σ : Edge.CompStruct (chainEdge 0 1 (by decide)) (chainEdge 1 2 (by decide))
      (chainEdge 0 2 (by decide))) :
    ∃ c, IsCompositeTransport overChain σ (constIn 1 rfl) (constIn 2 rfl) c := by
  let K : SSet.{0} := fibre overChain (nerveEquiv.symm (0 : Fin 3))
  let L : SSet.{0} := fibre overChain (nerveEquiv.symm (1 : Fin 3))
  let τ : K ⊗ Δ[2] ⟶ nerve (Fin 4) := snd _ _ ≫ SSet.yonedaEquiv.symm chainPath
  let a := ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 4) ≤ 1))
  let b := ComposableArrows.mk₁ (homOfLE (by decide : (1 : Fin 4) ≤ 2))
  have base : ∀ {M : SSet.{0}} {n : ℕ} (y : (nerve (Fin 4)) _⦋n⦌),
      (snd M Δ[n] ≫ SSet.yonedaEquiv.symm y) ≫ overChain =
        snd M Δ[n] ≫ SSet.yonedaEquiv.symm (overChain.app _ y) := fun y => by
    rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
  have face : ∀ i : Fin 3, K ◁ SSet.stdSimplex.δ i ≫ τ =
      snd K Δ[1] ≫ SSet.yonedaEquiv.symm ((nerve (Fin 4)).δ i chainPath) := fun i => by
    rw [whiskerLeft_snd_assoc]
    refine congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨_, τ, snd K Δ[1] ≫ SSet.yonedaEquiv.symm a, snd L Δ[1] ≫ SSet.yonedaEquiv.symm b,
    ⟨?_, fun x => ?_⟩, ?_, ?_, ⟨?_, fun x => ?_⟩, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact (base a).trans (congrArg (fun y => snd K Δ[1] ≫ SSet.yonedaEquiv.symm y)
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  · rw [lift_snd_assoc, Category.id_comp]
    refine Eq.mpr (congrArg (IsCoCartesianEdge overChain) (Equiv.apply_symm_apply _ _)) ?_
    refine (isCoCartesianEdge_nerveMap_mk₁_iff _ _).2 fun z g w _ => ?_
    have h1 : (1 : Fin 3).val ≤ min z.val 2 := leOfHom w
    have h2 : (1 : Fin 4) ≤ z := show (1 : ℕ) ≤ z.val by simp at h1; omega
    exact ⟨homOfLE h2, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  · refine Eq.trans ?_ (eq_const_zero _ (fibre_ι_comp _ _)).symm
    rw [ι₀_snd_assoc, const_comp]
    exact congrArg SSet.const ((yonedaEquiv_symm_app_zero _).trans (ComposableArrows.ext₀ rfl))
  · refine Eq.trans ?_ (Subcomplex.lift_ι _ _).symm
    rw [ι₁_snd_assoc, const_comp]
    exact congrArg SSet.const ((yonedaEquiv_symm_app_one _).trans (ComposableArrows.ext₀ rfl))
  · exact (base b).trans (congrArg (fun y => snd L Δ[1] ≫ SSet.yonedaEquiv.symm y)
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))
  · rw [lift_snd_assoc, Category.id_comp]
    refine Eq.mpr (congrArg (IsCoCartesianEdge overChain) (Equiv.apply_symm_apply _ _)) ?_
    refine (isCoCartesianEdge_nerveMap_mk₁_iff _ _).2 fun z g w _ => ?_
    have h1 : (2 : Fin 3).val ≤ min z.val 2 := leOfHom w
    have h2 : (2 : Fin 4) ≤ z := show (2 : ℕ) ≤ z.val by simp at h1; omega
    exact ⟨homOfLE h2, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  · refine Eq.trans ?_ (eq_const_one _ (fibre_ι_comp _ _)).symm
    rw [ι₀_snd_assoc, const_comp]
    exact congrArg SSet.const ((yonedaEquiv_symm_app_zero _).trans (ComposableArrows.ext₀ rfl))
  · refine Eq.trans ?_ (Subcomplex.lift_ι _ _).symm
    rw [ι₁_snd_assoc, const_comp]
    exact congrArg SSet.const ((yonedaEquiv_symm_app_one _).trans (ComposableArrows.ext₀ rfl))
  · exact (base chainPath).trans (congrArg (fun y => snd K Δ[2] ≫ SSet.yonedaEquiv.symm y)
      (CategoryTheory.Functor.ext (fun i => by
        have hs : ∀ i : Fin 3, (overChain.app _ chainPath).obj i = σ.simplex.obj i := fun i => by
          fin_cases i
          · exact (congrArg (fun z : ComposableArrows (Fin 3) 1 => z.obj 0) σ.d₂).symm
          · exact (congrArg (fun z : ComposableArrows (Fin 3) 1 => z.obj 1) σ.d₂).symm
          · exact (congrArg (fun z : ComposableArrows (Fin 3) 1 => z.obj 1) σ.d₀).symm
        exact hs i) fun _ _ _ => Subsingleton.elim _ _))
  · rw [face]
    exact congrArg (fun y => snd K Δ[1] ≫ SSet.yonedaEquiv.symm y)
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  · rw [face, whiskerRight_snd_assoc]
    exact congrArg (fun y => snd K Δ[1] ≫ SSet.yonedaEquiv.symm y)
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

end Steps

section Step

/-- The step of the interval. -/
abbrev stepEdge : Edge (X := nerve (Fin 2)) (nerveEquiv.symm 0) (nerveEquiv.symm 1) :=
  nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1))

/-- The step as a transport of the point. -/
abbrev stepTransport : (Δ[0] : SSet.{0}) ⊗ Δ[1] ⟶ nerve (Fin 2) :=
  snd _ _ ≫ SSet.yonedaEquiv.symm stepEdge.edge

/-- The constant transformation at the end of the step, in its fibre. -/
def stay : (Δ[0] : SSet.{0}) ⊗ Δ[1] ⟶
    (fibre (𝟙 (nerve (Fin 2))) (nerveEquiv.symm 1) : SSet.{0}) :=
  Subcomplex.lift (SSet.const (nerveEquiv.symm 1))
    (range_le_fibre _ _ _ (Category.comp_id _))

/-- Over an edge that is no identity, a comparison lies over the constant edge at its end: the
step is carried to itself by staying there. -/
theorem comparison_step :
    IsTransportComparison (𝟙 (nerve (Fin 2))) stepEdge stepTransport stepTransport stay := by
  refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm ((nerve (Fin 2)).σ 1 stepEdge.edge),
    Category.comp_id _, ?_, ?_, ?_⟩
  · rw [face_base]
    exact congrArg (fun y => snd _ Δ[1] ≫ SSet.yonedaEquiv.symm y)
      (δ_comp_σ_succ_apply (S := nerve (Fin 2)) (1 : Fin 2) stepEdge.edge)
  · rw [face_base, stay, Subcomplex.lift_ι]
    refine (congrArg (fun y => snd _ Δ[1] ≫ SSet.yonedaEquiv.symm y)
      ((δ_comp_σ_of_le_apply (S := nerve (Fin 2)) (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by simp)
        stepEdge.edge).trans (congrArg _ stepEdge.tgt_eq))).trans ?_
    rw [show SSet.yonedaEquiv.symm ((nerve (Fin 2)).σ 0 (nerveEquiv.symm (1 : Fin 2))) =
      (SSet.const (nerveEquiv.symm 1) : Δ[1] ⟶ nerve (Fin 2)) from
        (Equiv.symm_apply_eq _).2 (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ =>
          (nerve (Fin 2)).map φ.op (nerveEquiv.symm 1)) (Subsingleton.elim _ _))]
    exact SSet.comp_const _ _
  · rw [face_base]
    exact congrArg (fun y => snd _ Δ[1] ≫ SSet.yonedaEquiv.symm y)
      (δ_comp_σ_self_apply (S := nerve (Fin 2)) (1 : Fin 2) stepEdge.edge)

end Step

section Point

variable {C : Type u} [Category.{u} C]

/-- The nerve of a category over the point. -/
abbrev toPoint : nerve C ⟶ (Δ[0] : SSet.{u}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

/-- The only vertex of the point. -/
abbrev point : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- A morphism as a transport of the point, into the fibre, which is everything. -/
def arrowIn {x y : C} (f : x ⟶ y) :
    (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ (fibre (toPoint (C := C)) point : SSet.{u}) :=
  Subcomplex.lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (range_le_fibre _ _ _ (by simp [toPoint, point]))

/-- A morphism as a transport of the point. -/
abbrev arrow {x y : C} (f : x ⟶ y) : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ nerve C :=
  snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge

/-- Over the point, the comparisons of morphisms are the morphisms between the ends that compose
with the first to the second. -/
theorem comparison_arrow_iff {x y z : C} (a : x ⟶ y) (m : y ⟶ z) (b : x ⟶ z) :
    IsTransportComparison (toPoint (C := C)) (Edge.id point) (arrow a) (arrow b) (arrowIn m) ↔
      a ≫ m = b := by
  constructor
  · intro h
    obtain ⟨x, h₂, h₀, h₁⟩ := component_comparison h (stdSimplex.obj₀Equiv.symm 0)
    rw [arrowIn, Subcomplex.lift_ι] at h₀
    simp only [comp, arrow, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply] at h₂ h₀ h₁
    exact (nerve.nonempty_compStruct_iff a m b).1 ⟨Edge.CompStruct.mk x h₂ h₀ h₁⟩
  · intro h
    obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff a m b).2 h
    refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm σ.simplex, ?_, ?_, ?_, ?_⟩
    · exact Limits.IsTerminal.hom_ext stdSimplex.isTerminalObj₀ _ _
    · rw [face_base, σ.d₂]
    · rw [face_base, σ.d₀, arrowIn, Subcomplex.lift_ι]
    · rw [face_base, σ.d₁]

/-- Composition with a morphism is the comparison to the composite. -/
theorem comparison_arrow_comp {x y z : C} (a : x ⟶ y) (m : y ⟶ z) :
    IsTransportComparison (toPoint (C := C)) (Edge.id point) (arrow a) (arrow (a ≫ m))
      (arrowIn m) :=
  (comparison_arrow_iff a m _).2 rfl

end Point

/-- The generator of the monoid, as a morphism. -/
def generator : SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ) :=
  Multiplicative.ofAdd 1

/-- In a monoid the identity does not compare the transport `1` with the transport by a
generator, though both have the same ends. -/
theorem not_comparison_id :
    ¬ IsTransportComparison (toPoint (C := SingleObj (Multiplicative ℕ))) (Edge.id point)
      (arrow (𝟙 (SingleObj.star (Multiplicative ℕ))))
      (arrow generator)
      (arrowIn (𝟙 (SingleObj.star (Multiplicative ℕ)))) := fun h => by
  have h' := ((comparison_arrow_iff _ _ _).1 h).symm.trans (Category.comp_id _)
  exact Nat.one_ne_zero (congrArg Multiplicative.toAdd h')

section Twist

/-- The integers as a category with one object. -/
abbrev OneObject : Type := SingleObj (Multiplicative ℤ)

/-- Its nerve over the nerve of one object. -/
abbrev overOne : nerve OneObject ⟶ nerve (Fin 1) :=
  nerveMap ((Functor.const OneObject).obj (0 : Fin 1))

/-- The identity edge of the one object. -/
abbrev oneEdge : Edge (X := nerve (Fin 1)) (nerveEquiv.symm 0) (nerveEquiv.symm 0) :=
  nerve.edgeMk (𝟙 (0 : Fin 1))

/-- The only fibre, which is everything. -/
abbrev whole : SSet.{0} := fibre overOne (nerveEquiv.symm (0 : Fin 1))

/-- Simplices of the nerve of one object are equal. -/
theorem simplex_eq_of_one {n : SimplexCategoryᵒᵖ} (a b : (nerve (Fin 1)).obj n) : a = b :=
  CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _

/-- Maps to the nerve of one object are equal. -/
theorem eq_of_one {K : SSet.{0}} (a b : K ⟶ nerve (Fin 1)) : a = b :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => simplex_eq_of_one _ _)

/-- Every edge over the one object is coCartesian, every morphism being invertible. -/
theorem isCoCartesianEdge_overOne (x : (nerve OneObject) _⦋1⦌) :
    IsCoCartesianEdge overOne x := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  exact (isCoCartesianEdge_nerveMap_mk₁_iff _ _).2 fun z g w _ =>
    ⟨inv f ≫ g, ⟨Subsingleton.elim _ _, IsIso.hom_inv_id_assoc f g⟩,
      fun h ⟨_, hh⟩ => by rw [← hh, IsIso.inv_hom_id_assoc]⟩

/-- It is a coCartesian fibration. -/
theorem isCoCartesianFibration_overOne : IsCoCartesianFibration overOne :=
  ⟨innerFibration_nerveMap _, fun x _ _ => ⟨(nerve OneObject).σ 0 x,
    δ_comp_σ_succ_apply (S := nerve OneObject) 0 x, simplex_eq_of_one _ _,
    isCoCartesianEdge_overOne _⟩⟩

/-- Multiplication by the generator, a transformation of the identity as the group is abelian. -/
def generatorTwist : 𝟭 OneObject ⟶ 𝟭 OneObject where
  app _ := Multiplicative.ofAdd (1 : ℤ)
  naturality _ _ f := mul_comm (Multiplicative.ofAdd (1 : ℤ)) f

/-- The transport twisted by the generator. -/
abbrev twisted : whole ⊗ Δ[1] ⟶ nerve OneObject :=
  (fibre overOne (nerveEquiv.symm (0 : Fin 1))).ι ▷ Δ[1] ≫ InfinityCat.nerveHomotopy generatorTwist

/-- The constant transport. -/
abbrev untwisted : whole ⊗ Δ[1] ⟶ nerve OneObject :=
  fst _ _ ≫ (fibre overOne (nerveEquiv.symm (0 : Fin 1))).ι

/-- A transformation of the inclusion to itself is a composite transport to the identities. -/
theorem compositeTransport_overOne (σ : Edge.CompStruct oneEdge oneEdge oneEdge)
    (h : whole ⊗ Δ[1] ⟶ nerve OneObject)
    (h₀ : ι₀ ≫ h = (fibre overOne (nerveEquiv.symm (0 : Fin 1))).ι)
    (h₁ : ι₁ ≫ h = (fibre overOne (nerveEquiv.symm (0 : Fin 1))).ι) :
    IsCompositeTransport overOne σ (𝟙 whole) (𝟙 whole) h := by
  have side : ∀ i : Fin 3, whole ◁ stdSimplex.δ i ≫ whole ◁ stdSimplex.σ 1 ≫ h =
      whole ◁ (stdSimplex.δ i ≫ stdSimplex.σ 1) ≫ h := fun i => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine ⟨whole ◁ stdSimplex.σ 1 ≫ h, h, untwisted,
    ⟨eq_of_one _ _, fun _ => isCoCartesianEdge_overOne _⟩, h₀,
    h₁.trans (Category.id_comp _).symm, ⟨eq_of_one _ _, fun _ => isCoCartesianEdge_overOne _⟩,
    ι₀_fst_assoc _ _, (ι₁_fst_assoc _ _).trans (Category.id_comp _).symm, eq_of_one _ _, ?_, ?_, ?_⟩
  · rw [side, show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{0}) from
      CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · rw [side, show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ 1 =
        (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) : (Δ[1] : SSet.{0}) ⟶ Δ[1]) from
      CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl,
      MonoidalCategory.whiskerLeft_comp, whiskerLeft_δ_eq_fst_ι 0 1 (by decide)]
    simp only [Category.assoc, whiskerLeft_fst_assoc, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
    exact congrArg (fst _ _ ≫ ·) h₁
  · rw [side, show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{0}) from
      CosimplicialObject.δ_comp_σ_self' stdSimplex rfl, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]

/-- The twisted transport goes from the inclusion to itself. -/
theorem twisted_ends :
    ι₀ ≫ twisted = (fibre overOne (nerveEquiv.symm (0 : Fin 1))).ι ∧
      ι₁ ≫ twisted = (fibre overOne (nerveEquiv.symm (0 : Fin 1))).ι := by
  constructor
  · rw [ι₀_comp_assoc, ι₀_nerveHomotopy]
    exact Category.comp_id _
  · rw [ι₁_comp_assoc, ι₁_nerveHomotopy]
    exact Category.comp_id _

/-- Over the square of identities the constant and the twisted transport have a canonical
equivalence. -/
theorem exists_canonicalEquivalence_twist (σ : Edge.CompStruct oneEdge oneEdge oneEdge) :
    ∃ η : CanonicalEquivalence overOne σ σ,
      η.transport = untwisted ∧ η.transport' = twisted :=
  let ⟨η, h, h', _⟩ := LanglandsTheory.exists_canonicalEquivalence isCoCartesianFibration_overOne
    (compositeTransport_overOne σ _ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _))
    (compositeTransport_overOne σ _ twisted_ends.1 twisted_ends.2)
  ⟨η, h, h'⟩

/-- The object of the fibre. -/
def onlyObject : whole _⦋0⦌ :=
  (Subcomplex.lift (SSet.const (nerveEquiv.symm (SingleObj.star (Multiplicative ℤ))))
    (range_le_fibre _ _ _ (eq_of_one _ _)) : (Δ[0] : SSet.{0}) ⟶ whole).app _
      (stdSimplex.obj₀Equiv.symm 0)

/-- At the object the comparison from the constant to the twisted transport is the generator. -/
theorem component_twist {θ : whole ⊗ Δ[1] ⟶ whole}
    (hθ : IsTransportComparison overOne oneEdge untwisted twisted θ) :
    comp (θ ≫ (fibre overOne (nerveEquiv.symm (0 : Fin 1))).ι) onlyObject =
      ComposableArrows.mk₁ (generatorTwist.app (SingleObj.star _)) := by
  obtain ⟨x, h₂, h₀, h₁⟩ := component_comparison hθ onlyObject
  have hc : comp untwisted onlyObject =
      ComposableArrows.mk₁ (𝟙 (SingleObj.star (Multiplicative ℤ))) := by
    refine (component_fst_comp _ _).trans ?_
    exact nerve.σ₀_mk₀_eq _
  have ht : comp twisted onlyObject =
      ComposableArrows.mk₁ (generatorTwist.app (SingleObj.star _)) := by
    refine Eq.trans ?_ (component_nerveHomotopy generatorTwist _)
    rw [comp, lift_whiskerRight_assoc, const_comp]
    rfl
  rw [hc] at h₂
  rw [ht] at h₁
  obtain ⟨a, b, m, hm⟩ :=
    ComposableArrows.mk₁_surjective (comp (θ ≫ (fibre overOne _).ι) onlyObject)
  rw [hm] at h₀ ⊢
  obtain rfl : a = SingleObj.star _ := Subsingleton.elim _ _
  obtain rfl : b = SingleObj.star _ := Subsingleton.elim _ _
  have e := (nerve.nonempty_compStruct_iff (𝟙 _) m (generatorTwist.app _)).1
    ⟨Edge.CompStruct.mk x h₂ h₀ h₁⟩
  rw [Category.id_comp] at e
  rw [e]
  rfl

/-- **Not any equivalence**: the identity is an equivalence of the composites, but it is not the
canonical one from the constant transport to the twisted one. -/
theorem not_canonicalEquivalence_id (σ : Edge.CompStruct oneEdge oneEdge oneEdge) :
    ¬ ∃ η : CanonicalEquivalence overOne σ σ,
      η.transport = untwisted ∧ η.transport' = twisted ∧ η.hom = fst whole Δ[1] := by
  rintro ⟨η, e₁, e₂, e₃⟩
  have h := η.isComparison
  rw [e₁, e₂, e₃] at h
  have e := (component_twist h).symm.trans ((component_fst_comp _ _).trans (nerve.σ₀_mk₀_eq _))
  have g := congrArg (fun z : ComposableArrows OneObject 1 => z.map' 0 1) e
  exact Int.one_ne_zero (congrArg Multiplicative.toAdd g)

/-- The functors of a canonical equivalence are associated to the sides of the square. -/
theorem canonicalEquivalence_associated (σ : Edge.CompStruct oneEdge oneEdge oneEdge)
    (η : CanonicalEquivalence overOne σ σ) :
    IsAssociatedFunctor overOne oneEdge η.first ∧ IsAssociatedFunctor overOne oneEdge η.first' :=
  ⟨(isAssociatedFunctor_steps η.isComposite).1, (isAssociatedFunctor_steps η.isComposite').1⟩

end Twist

section Fork

/-- The objects of the fork: two over the first, one over the middle and one over the last
object of the chain of three. -/
structure Fork : Type where
  /-- The object as a number. -/
  idx : Fin 4

/-- A morphism of the fork climbs the chain, or stays; it carries an integer, which is zero
unless it ends at the last object. -/
instance : Category.{0} Fork where
  Hom x y := {g : Multiplicative ℤ //
    (x.idx = y.idx ∨ x.idx.val - 1 < y.idx.val - 1) ∧ (y.idx.val < 3 → g = 1)}
  id _ := ⟨1, Or.inl rfl, fun _ => rfl⟩
  comp {x y z} f g := ⟨g.val * f.val, by
    have := f.prop.1; have := g.prop.1; omega, fun h => by
    rw [g.prop.2 h, f.prop.2 (by have := g.prop.1; omega), one_mul]⟩
  id_comp f := Subtype.ext (mul_one f.val)
  comp_id f := Subtype.ext (one_mul f.val)
  assoc f g h := Subtype.ext (mul_assoc h.val g.val f.val).symm

/-- The integer of a morphism of the fork. -/
def Fork.int {x y : Fork} (f : x ⟶ y) : Multiplicative ℤ := f.val

/-- The projection of the fork to the chain. -/
def Fork.toChain : Fork ⥤ Fin 3 where
  obj x := ⟨x.idx.val - 1, by have := x.idx.isLt; omega⟩
  map {x y} f := homOfLE (show x.idx.val - 1 ≤ y.idx.val - 1 by have := f.prop.1; omega)

/-- Its nerve over the chain. -/
abbrev overFork : nerve Fork ⟶ nerve (Fin 3) := nerveMap Fork.toChain

/-- Every edge of the fork is coCartesian. -/
theorem isCoCartesianEdge_overFork (x : (nerve Fork) _⦋1⦌) : IsCoCartesianEdge overFork x := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  refine (isCoCartesianEdge_nerveMap_mk₁_iff _ _).2 fun z g w _ => ?_
  have hw : b.idx.val - 1 ≤ z.idx.val - 1 := leOfHom w
  have hf := f.prop.1
  have hg := g.prop.1
  refine ⟨⟨g.val * f.val⁻¹, by omega, fun h => by
      rw [g.prop.2 h, f.prop.2 (by omega), inv_one, one_mul]⟩,
    ⟨Subsingleton.elim _ _, Subtype.ext (inv_mul_cancel_right g.val f.val)⟩, fun k hk => ?_⟩
  exact Subtype.ext (eq_mul_inv_of_mul_eq (congrArg Subtype.val hk.2))

/-- It is a coCartesian fibration over the chain. -/
theorem isCoCartesianFibration_overFork : IsCoCartesianFibration overFork := by
  refine ⟨innerFibration_nerveMap _, fun x f hf => ?_⟩
  have h₀ : (f.obj 0).val = (x.obj 0).idx.val - 1 :=
    congrArg (fun z : ComposableArrows (Fin 3) 0 => (z.obj 0).val) hf
  have hle : (f.obj 0).val ≤ (f.obj 1).val :=
    leOfHom (f.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  let a := (x.obj 0).idx
  let b : Fin 4 := if (f.obj 1).val = a.val - 1 then a else ⟨(f.obj 1).val + 1, by omega⟩
  have hb : b.val - 1 = (f.obj 1).val ∧ (a = b ∨ a.val - 1 < b.val - 1) := by
    by_cases h : (f.obj 1).val = a.val - 1
    · simp [b, h]
    · simp only [b, if_neg h]
      refine ⟨by simp, Or.inr ?_⟩
      show a.val - 1 < (f.obj 1).val + 1 - 1
      have : (f.obj 0).val = a.val - 1 := h₀
      omega
  let u : x.obj 0 ⟶ (⟨b⟩ : Fork) := ⟨1, hb.2, fun _ => rfl⟩
  refine ⟨ComposableArrows.mk₁ u, ComposableArrows.ext₀ rfl, ?_, isCoCartesianEdge_overFork _⟩
  exact ComposableArrows.ext₁ (Fin.ext h₀.symm) (Fin.ext hb.1) (Subsingleton.elim _ _)

/-- The integer of an edge of the fork. -/
def value (x : (nerve Fork) _⦋1⦌) : Multiplicative ℤ := (x.map' 0 1).val

/-- Along a triangle the integers add. -/
theorem value_triangle (x : (nerve Fork) _⦋2⦌) :
    value ((nerve Fork).δ 1 x) = value ((nerve Fork).δ 0 x) * value ((nerve Fork).δ 2 x) :=
  congrArg Subtype.val (x.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2)))

/-- The fibre of the fork over an object of the chain. -/
abbrev forkFibre (i : Fin 3) : SSet.{0} := fibre overFork (nerveEquiv.symm i)

/-- The objects of a simplex of a fibre lie over its object. -/
theorem forkFibre_obj (i : Fin 3) {n : SimplexCategoryᵒᵖ} (z : (forkFibre i).obj n)
    (j : Fin (n.unop.len + 1)) : (z.1.obj j).idx.val - 1 = i.val := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (fibre_ι_comp overFork (nerveEquiv.symm i)) n) z
  exact congrArg (fun w : ComposableArrows (Fin 3) _ => (w.obj j).val) h

/-- A simplex of a fibre stays at one object. -/
theorem forkFibre_const (i : Fin 3) {n : SimplexCategoryᵒᵖ} (z : (forkFibre i).obj n)
    (j : Fin (n.unop.len + 1)) : (z.1.obj j).idx = (z.1.obj 0).idx := by
  have := forkFibre_obj i z j
  have := forkFibre_obj i z 0
  have := (z.1.map (homOfLE (Fin.zero_le j))).prop.1
  omega

/-- The object at which a simplex of a fibre stays. -/
def head {i : Fin 3} {n : SimplexCategoryᵒᵖ} (z : (forkFibre i).obj n) : Fin 4 := (z.1.obj 0).idx

/-- A label of simplices that no operator changes makes a family of simplices into a map. -/
def ofLabels {K X : SSet.{0}} {L : Type} {m : ℕ} (label : ∀ n, K.obj n → L)
    (h : ∀ {n k : SimplexCategoryᵒᵖ} (φ : n ⟶ k) (z : K.obj n), label k (K.map φ z) = label n z)
    (e : L → ((Δ[m] : SSet.{0}) ⟶ X)) : K ⊗ Δ[m] ⟶ X where
  app n := ↾ fun (z : K.obj n × (Δ[m] : SSet.{0}).obj n) => (e (label n z.1)).app n z.2
  naturality n k φ := ConcreteCategory.hom_ext _ _
    fun (z : K.obj n × (Δ[m] : SSet.{0}).obj n) => by
      change (e (label k (K.map φ z.1))).app k ((Δ[m] : SSet.{0}).map φ z.2) =
        X.map φ ((e (label n z.1)).app n z.2)
      rw [h φ z.1]
      exact ConcreteCategory.congr_hom ((e (label n z.1)).naturality φ) z.2

/-- Operators do not move the object at which a simplex stays. -/
theorem head_map {i : Fin 3} {n k : SimplexCategoryᵒᵖ} (φ : n ⟶ k) (z : (forkFibre i).obj n) :
    head ((forkFibre i).map φ z) = head z :=
  forkFibre_const i z (φ.unop.toOrderHom 0)

/-- A family of simplices indexed by the objects, as a map out of a fibre times a simplex. -/
def ofVertices (i : Fin 3) {m : ℕ} (e : Fin 4 → (nerve Fork) _⦋m⦌) :
    forkFibre i ⊗ Δ[m] ⟶ nerve Fork :=
  ofLabels (fun _ => head) head_map fun x => SSet.yonedaEquiv.symm (e x)

/-- The value of such a family at a vertex. -/
theorem comp_ofVertices (i : Fin 3) (e : Fin 4 → (nerve Fork) _⦋1⦌)
    (x : (forkFibre i) _⦋0⦌) : comp (ofVertices i e) x = e (x.1.obj 0).idx := by
  change (SSet.yonedaEquiv.symm (e (head ((SSet.const x :
    (Δ[1] : SSet.{0}) ⟶ forkFibre i).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 _)))))).app _
    (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = _
  rw [show head ((SSet.const x : (Δ[1] : SSet.{0}) ⟶ forkFibre i).app _
    (SSet.stdSimplex.objEquiv.symm (𝟙 _))) = head x from head_map _ x]
  exact Equiv.apply_symm_apply SSet.yonedaEquiv (e (head x))

/-- The constant map from a fibre to the fibre at a given object. -/
def sendTo {i j : Fin 3} (x : Fork) (hx : Fork.toChain.obj x = j) : forkFibre i ⟶ forkFibre j :=
  Subcomplex.lift (SSet.const (nerveEquiv.symm x)) (range_le_fibre _ _ _ (by subst hx; rfl))

/-- The first functor of the fork, to the middle object. -/
abbrev toMiddle : forkFibre 0 ⟶ forkFibre 1 := sendTo ⟨2⟩ rfl

/-- The second functor of the fork, to the last object. -/
abbrev toLast : forkFibre 1 ⟶ forkFibre 2 := sendTo ⟨3⟩ rfl

/-- The step to the middle. -/
def upEdge (x : Fin 4) : (nerve Fork) _⦋1⦌ :=
  if h : x.val - 1 = 0 then
    ComposableArrows.mk₁ (X₀ := (⟨x⟩ : Fork)) (X₁ := ⟨2⟩)
      ⟨1, Or.inr (show x.val - 1 < (2 : Fin 4).val - 1 by simp [h]), fun _ => rfl⟩
  else ComposableArrows.mk₁ (𝟙 ⟨x⟩)

/-- The step to the last object that carries a given integer. -/
def lastEdge (g : Fin 4 → ℤ) (x : Fin 4) : (nerve Fork) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := (⟨x⟩ : Fork)) (X₁ := ⟨3⟩)
    ⟨Multiplicative.ofAdd (g x), (show x = 3 ∨ x.val - 1 < (3 : Fin 4).val - 1 by omega),
      fun h => absurd h (by decide)⟩

/-- The loop at the last object that carries a given integer. -/
def loopEdge (g : Fin 4 → ℤ) (x : Fin 4) : (nerve Fork) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := (⟨3⟩ : Fork)) (X₁ := ⟨3⟩)
    ⟨Multiplicative.ofAdd (g x), Or.inl rfl, fun h => absurd h (by decide)⟩

/-- The integer zero at the one object over the first and one at the other. -/
def unlike (x : Fin 4) : ℤ := if x = 1 then 1 else 0

/-- The transport twisted unlike at the two objects over the first. -/
abbrev splitTransport : forkFibre 0 ⊗ Δ[1] ⟶ nerve Fork := ofVertices 0 (lastEdge unlike)

/-- An object of the fork as a vertex of its fibre. -/
def forkVertex {i : Fin 3} (x : Fork) (hx : Fork.toChain.obj x = i) : (forkFibre i) _⦋0⦌ :=
  (Subcomplex.lift (SSet.const (nerveEquiv.symm x)) (range_le_fibre _ _ _ (by subst hx; rfl)) :
    (Δ[0] : SSet.{0}) ⟶ forkFibre i).app _ (stdSimplex.obj₀Equiv.symm 0)

/-- Maps into the fork that agree on objects and carry no integers agree. -/
theorem fork_ext {K : SSet.{0}} (F G : K ⟶ nerve Fork)
    (h : ∀ n z j, (F.app n z).obj j = (G.app n z).obj j)
    (hF : ∀ n z i j (m : i ⟶ j), Fork.int ((F.app n z).map m) = Fork.int ((G.app n z).map m)) :
    F = G :=
  NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z =>
    CategoryTheory.Functor.ext (h n z) fun i j m => by
      have : ∀ {x y : Fork} (e : x = y), Fork.int (eqToHom e) = 1 := fun e => by subst e; rfl
      refine Subtype.ext ?_
      change _ = Fork.int (eqToHom _) * Fork.int ((G.app n z).map m) * Fork.int (eqToHom _)
      rw [this, this, one_mul, mul_one]
      exact hF n z i j m)

/-- A morphism from an object to itself inside a fibre carries nothing below the last. -/
theorem forkFibre_map {i : Fin 3} (hi : i.val < 2) {n : SimplexCategoryᵒᵖ}
    (z : (forkFibre i).obj n) {a b : Fin (n.unop.len + 1)} (m : a ⟶ b) :
    Fork.int (z.1.map m) = 1 :=
  (z.1.map m).prop.2 (by have := forkFibre_obj i z b; omega)

/-- Nothing is carried along a constant edge at an end. -/
theorem int_end (x : ComposableArrows Fork 1) (i : Fin 2) (m : i ⟶ i) :
    Fork.int (x.map m) = 1 := by
  rw [Subsingleton.elim m (𝟙 i), CategoryTheory.Functor.map_id]
  rfl

/-- The first end of a family of edges carries nothing. -/
theorem int_ι₀ (i : Fin 3) (e : Fin 4 → (nerve Fork) _⦋1⦌) (n : SimplexCategoryᵒᵖ)
    (z : (forkFibre i).obj n) {a b : Fin (n.unop.len + 1)} (m : a ⟶ b) :
    Fork.int (((ι₀ ≫ ofVertices i e).app n z).map m) = 1 :=
  int_end (e (head z)) 0 _

/-- The last end of a family of edges carries nothing. -/
theorem int_ι₁ (i : Fin 3) (e : Fin 4 → (nerve Fork) _⦋1⦌) (n : SimplexCategoryᵒᵖ)
    (z : (forkFibre i).obj n) {a b : Fin (n.unop.len + 1)} (m : a ⟶ b) :
    Fork.int (((ι₁ ≫ ofVertices i e).app n z).map m) = 1 :=
  int_end (e (head z)) 1 _

/-- Both functors are associated, and the split transport is a transport along the long edge from
the inclusion to the composite functor. -/
theorem isTransport_split :
    IsAssociatedFunctor overFork (chainEdge 0 1 (by decide)) toMiddle ∧
      IsAssociatedFunctor overFork (chainEdge 1 2 (by decide)) toLast ∧
      IsCoCartesianTransformation overFork (chainEdge 0 2 (by decide)).edge splitTransport ∧
      ι₀ ≫ splitTransport = (fibre overFork (nerveEquiv.symm (0 : Fin 3))).ι ∧
      ι₁ ≫ splitTransport =
        (toMiddle ≫ toLast) ≫ (fibre overFork (nerveEquiv.symm (2 : Fin 3))).ι := by
  have over : ∀ {i j : Fin 3} (hij : i ≤ j) (e : Fin 4 → (nerve Fork) _⦋1⦌),
      (∀ x : Fin 4, x.val - 1 = i.val →
        ((e x).obj 0).idx.val - 1 = i.val ∧ ((e x).obj 1).idx.val - 1 = j.val) →
      ofVertices i e ≫ overFork = snd _ _ ≫ SSet.yonedaEquiv.symm (chainEdge i j hij).edge := by
    intro i j hij e he
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z =>
      CategoryTheory.Functor.ext (fun l => Fin.ext ?_) fun _ _ _ => Subsingleton.elim _ _)
    obtain ⟨h₀, h₁⟩ := he _ (forkFibre_obj i z.1 0)
    change ((e (z.1.1.obj 0).idx).obj (SSet.stdSimplex.objEquiv z.2 l)).idx.val - 1 =
      ((chainEdge i j hij).edge.obj (SSet.stdSimplex.objEquiv z.2 l)).val
    generalize SSet.stdSimplex.objEquiv z.2 l = d
    fin_cases d
    · exact h₀
    · exact h₁
  have up : ∀ x : Fin 4, x.val - 1 = 0 → (upEdge x).obj 0 = ⟨x⟩ ∧ (upEdge x).obj 1 = ⟨2⟩ :=
    fun x hx => ⟨(congrArg (fun z : ComposableArrows Fork 1 => z.obj 0) (dif_pos hx)).trans rfl,
      (congrArg (fun z : ComposableArrows Fork 1 => z.obj 1) (dif_pos hx)).trans rfl⟩
  refine ⟨⟨ofVertices 0 upEdge, ⟨over _ _ fun x hx => ?_, fun _ => isCoCartesianEdge_overFork _⟩,
      ?_, ?_⟩,
    ⟨ofVertices 1 (lastEdge 0), ⟨over _ _ fun x hx => ⟨hx, rfl⟩,
      fun _ => isCoCartesianEdge_overFork _⟩, ?_, ?_⟩,
    ⟨over _ _ fun x hx => ⟨hx, rfl⟩, fun _ => isCoCartesianEdge_overFork _⟩, ?_, ?_⟩
  · rw [(up x hx).1, (up x hx).2]
    exact ⟨hx, rfl⟩
  all_goals refine fork_ext _ _ (fun n z j => ?_) fun n z i j m => ?_
  · exact ((up _ (forkFibre_obj 0 z 0)).1).trans (congrArg Fork.mk (forkFibre_const 0 z j).symm)
  · exact Eq.trans (int_ι₀ _ _ n z m)
      (forkFibre_map (by decide) z m).symm
  · exact (up _ (forkFibre_obj 0 z 0)).2
  · exact int_ι₁ _ _ n z m
  · exact congrArg Fork.mk (forkFibre_const 1 z j).symm
  · exact Eq.trans (int_ι₀ _ _ n z m)
      (forkFibre_map (by decide) z m).symm
  · rfl
  · exact int_ι₁ _ _ n z m
  · exact congrArg Fork.mk (forkFibre_const 0 z j).symm
  · exact Eq.trans (int_ι₀ _ _ n z m)
      (forkFibre_map (by decide) z m).symm
  · rfl
  · exact int_ι₁ _ _ n z m

/-- The integers of a composite transport agree at the two objects over the first. -/
theorem value_composite (σ : Edge.CompStruct (chainEdge 0 1 (by decide))
    (chainEdge 1 2 (by decide)) (chainEdge 0 2 (by decide)))
    {P : forkFibre 0 ⟶ forkFibre 1} {Q : forkFibre 1 ⟶ forkFibre 2}
    {c : forkFibre 0 ⊗ Δ[1] ⟶ nerve Fork} (hc : IsCompositeTransport overFork σ P Q c)
    (x y : (forkFibre 0) _⦋0⦌) : value (comp c x) = value (comp c y) := by
  obtain ⟨τ, h, k, -, -, hh₁, -, -, -, -, h₂, h₀, h₁⟩ := hc
  have hv : ∀ x, value (comp c x) = value (comp k (P.app _ x)) := fun x => by
    have e : value (comp h x) = 1 := by
      refine ((comp h x).map' 0 1).prop.2 ?_
      have e₁ : (nerve Fork).δ 0 (comp h x) = (ι₁ ≫ h).app _ x := δ_zero_component h x
      rw [hh₁] at e₁
      have o : ((comp h x).obj 1).idx = ((P.app _ x).1.obj 0).idx :=
        congrArg (fun z : ComposableArrows Fork 0 => (z.obj 0).idx) e₁
      have hP : ((P.app _ x).1.obj 0).idx.val - 1 = 1 := forkFibre_obj 1 (P.app _ x) 0
      change ((comp h x).obj 1).idx.val < 3
      rw [o]
      omega
    have t := value_triangle (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ τ))
    rw [face_component, face_component, face_component, h₁, h₂, h₀, e, mul_one, comp, comp,
      lift_whiskerRight_assoc, const_comp] at t
    exact t
  rw [hv, hv]
  refine congrArg (fun w => value (comp k w)) (Subtype.ext (ComposableArrows.ext₀ ?_))
  have := forkFibre_obj 1 (P.app _ x) 0
  have := forkFibre_obj 1 (P.app _ y) 0
  exact congrArg Fork.mk (Fin.ext (by
    change ((P.app _ x).1.obj 0).idx.val = ((P.app _ y).1.obj 0).idx.val
    omega))

/-- **A transport to a composite functor need not be composite**: both functors are associated
and the transport twisted unlike at the two objects goes along the long edge to their composite,
but it is no composite transport. -/
theorem not_compositeTransport_split (σ : Edge.CompStruct (chainEdge 0 1 (by decide))
    (chainEdge 1 2 (by decide)) (chainEdge 0 2 (by decide))) :
    (IsAssociatedFunctor overFork (chainEdge 0 1 (by decide)) toMiddle ∧
      IsAssociatedFunctor overFork (chainEdge 1 2 (by decide)) toLast ∧
      IsCoCartesianTransformation overFork (chainEdge 0 2 (by decide)).edge splitTransport ∧
      ι₀ ≫ splitTransport = (fibre overFork (nerveEquiv.symm (0 : Fin 3))).ι ∧
      ι₁ ≫ splitTransport =
        (toMiddle ≫ toLast) ≫ (fibre overFork (nerveEquiv.symm (2 : Fin 3))).ι) ∧
      ¬ IsCompositeTransport overFork σ toMiddle toLast splitTransport :=
  ⟨isTransport_split, fun hc => by
    have e := value_composite σ hc (forkVertex ⟨0⟩ rfl) (forkVertex ⟨1⟩ rfl)
    rw [comp_ofVertices, comp_ofVertices] at e
    exact zero_ne_one ((Multiplicative.ofAdd (α := ℤ)).injective e)⟩

/-- **Not any equivalence of the composites**: whatever the transports, a canonical equivalence
of the square of the fork carries one integer at both objects. -/
theorem value_canonicalEquivalence (σ : Edge.CompStruct (chainEdge 0 1 (by decide))
    (chainEdge 1 2 (by decide)) (chainEdge 0 2 (by decide)))
    (η : CanonicalEquivalence overFork σ σ) (x y : (forkFibre 0) _⦋0⦌) :
    value (comp (η.hom ≫ (fibre overFork _).ι) x) =
      value (comp (η.hom ≫ (fibre overFork _).ι) y) := by
  have hv : ∀ x, value (comp η.transport' x) =
      value (comp (η.hom ≫ (fibre overFork _).ι) x) * value (comp η.transport x) := fun x => by
    obtain ⟨z, h₂, h₀, h₁⟩ := component_comparison η.isComparison x
    rw [← h₁, ← h₀, ← h₂]
    exact value_triangle z
  have h := (hv x).symm.trans ((value_composite σ η.isComposite' x y).trans (hv y))
  rw [value_composite σ η.isComposite x y] at h
  exact mul_right_cancel h

/-- The equivalence of the composites that differs at the two objects. -/
def unlikeEquivalence : forkFibre 0 ⊗ Δ[1] ⟶ forkFibre 2 :=
  Subcomplex.lift (ofVertices 0 (loopEdge unlike)) (range_le_fibre _ _ _ (by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z =>
      CategoryTheory.Functor.ext (fun l => ?_) fun _ _ _ => Subsingleton.elim _ _)
    change Fork.toChain.obj ((loopEdge unlike (z.1.1.obj 0).idx).obj
      (SSet.stdSimplex.objEquiv z.2 l)) = (2 : Fin 3)
    generalize SSet.stdSimplex.objEquiv z.2 l = d
    fin_cases d <;> rfl))

/-- It is an equivalence from the composite of the functors to itself. -/
theorem unlikeEquivalence_ends :
    ι₀ ≫ unlikeEquivalence = toMiddle ≫ toLast ∧ ι₁ ≫ unlikeEquivalence = toMiddle ≫ toLast ∧
      IsInvertibleTransformation unlikeEquivalence := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [← cancel_mono (fibre overFork (nerveEquiv.symm (2 : Fin 3))).ι, Category.assoc,
      unlikeEquivalence, Subcomplex.lift_ι]
    exact fork_ext _ _ (fun _ _ _ => rfl)
      fun n z i j m => int_ι₀ _ _ n z m
  · rw [← cancel_mono (fibre overFork (nerveEquiv.symm (2 : Fin 3))).ι, Category.assoc,
      unlikeEquivalence, Subcomplex.lift_ι]
    exact fork_ext _ _ (fun _ _ _ => rfl)
      fun n z i j m => int_ι₁ _ _ n z m
  · let u : (⟨3⟩ : Fork) ⟶ ⟨3⟩ :=
      ⟨Multiplicative.ofAdd (unlike (x.1.obj 0).idx), Or.inl rfl, fun h => absurd h (by decide)⟩
    have e : comp (unlikeEquivalence ≫ (fibre overFork (nerveEquiv.symm (2 : Fin 3))).ι) x =
        (nerve.edgeMk u).edge := by
      rw [unlikeEquivalence, Subcomplex.lift_ι, comp_ofVertices]
      rfl
    refine Straightening.isInvertibleEdge_fibre isCoCartesianFibration_overFork _ ?_
    have h := isCoCartesianEdge_overFork (nerve.edgeMk u).edge
    rw [← e, comp, ← Category.assoc, SSet.yonedaEquiv_comp] at h
    exact h

/-- An equivalence from the composite to itself that is no canonical equivalence of the square. -/
theorem not_canonicalEquivalence_unlike (σ : Edge.CompStruct (chainEdge 0 1 (by decide))
    (chainEdge 1 2 (by decide)) (chainEdge 0 2 (by decide))) :
    (ι₀ ≫ unlikeEquivalence = toMiddle ≫ toLast ∧ ι₁ ≫ unlikeEquivalence = toMiddle ≫ toLast ∧
      IsInvertibleTransformation unlikeEquivalence) ∧
      ¬ ∃ η : CanonicalEquivalence overFork σ σ, η.hom = unlikeEquivalence :=
  ⟨unlikeEquivalence_ends, fun ⟨η, hη⟩ => by
    have e := value_canonicalEquivalence σ η (forkVertex ⟨0⟩ rfl) (forkVertex ⟨1⟩ rfl)
    rw [hη, unlikeEquivalence, Subcomplex.lift_ι, comp_ofVertices, comp_ofVertices] at e
    exact zero_ne_one ((Multiplicative.ofAdd (α := ℤ)).injective e)⟩

end Fork

end SatakeTheory.HeckeFunctorsActSanity
