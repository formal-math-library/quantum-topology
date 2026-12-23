import Canon.DerivedGeometry.IndCoherentPushforward
import Canon.DerivedGeometry.PointPrestack.Sanity
import Canon.DerivedGeometry.PrestackFibreProduct.Sanity
import Canon.InfinityCat.Adjunction.Sanity
import Canon.InfinityCat.FilteredExtension.Sanity
import Canon.InfinityCat.TStructure.Sanity
import Canon.Lemmas.DerivedGeometry.IndCoherent.AffineExtension
import Canon.Lemmas.DerivedGeometry.IndCoherent.AffineSpaces
import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohPushforward
import Canon.Lemmas.DerivedGeometry.IndCoherent.SmoothAffine
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.ChainOrthogonal
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.ExtensionSquareCorners
import Canon.Lemmas.InfinityCat.ExtensionSquareTwoCells
import Canon.Lemmas.InfinityCat.FullyFaithfulWhisker
import Canon.Lemmas.InfinityCat.IteratedExchange
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.PrLLimits.ColimitClause
import Canon.Lemmas.InfinityCat.RightOrthogonalEquivalence
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.EtaleSpec
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TupleColimits

/-!
# Tests of the pushforward of ind-coherent sheaves

The conditions over quasi-coherent sheaves are tested first.  For quasi-coherent sheaves themselves
they single out the right adjoint of pullback when it is continuous, which is then left t-exact:
along an isomorphism it is pullback along the inverse.  They hold for identities and composites, are
invariant under equivalence, and determine the functor where the one to quasi-coherent sheaves is
fully faithful.

On coherent sheaves the pushforward of ind-coherent sheaves is that of quasi-coherent sheaves.

The isomorphism of a square goes between the two composites of the pushforwards along its maps,
which are continuous, and it is invertible.  Where composition with the functor to quasi-coherent
sheaves is bijective on the transformations in question, there is exactly one, up to homotopy, and
the functors, adjoints and identifications fixed for it do not matter for the invertibility of its
exchange map.  Other functors with identifications of their own are related to the given ones by
exactly one equivalence, which takes the isomorphism to theirs.  On the square of identities of the
point it is the identity.

Ind-coherent sheaves are defined up to equivalence, by the universal property of the Ind-completion.
On smooth affine schemes over a field the quasi-coherent sheaves have it, and the functor to them is
an equivalence.  So every map has a pushforward, the right adjoint of pullback, and a fibre product
has exactly one isomorphism up to homotopy, for instance the product of two affine spaces.

On the spectrum of the rationals constant functors are no pushforwards along the identity, and
neither are functors that send the structure sheaf to zero, are not continuous or not left t-exact.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : Prestack k} {IX IY : SSet.{u + 1}}

/-- The pushforward along `f` for any Ind-completions `jX` and `jY` of the coherent sheaves, with
their functors `ΨX` and `ΨY` to quasi-coherent sheaves. -/
def IsIndCoherentPushforward.OfModels (f : X ⟶ Y) (jX : coherentSheaves X ⟶ IX)
    (ΨX : IX ⟶ (QCoh X : SSet.{u + 1})) (jY : coherentSheaves Y ⟶ IY)
    (ΨY : IY ⟶ (QCoh Y : SSet.{u + 1})) (F : IX ⟶ IY) : Prop :=
  IsIndExtension jX ΨX ∧ IsIndExtension jY ΨY ∧ IsPushforwardOver f ΨX ΨY F

/-- The pushforward where quasi-coherent sheaves are the ind-coherent ones. -/
abbrev IsIndCoherentPushforward.OfQCoh (f : X ⟶ Y)
    (F : (QCoh X : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})) : Prop :=
  OfModels f (coherentSheavesIncl X) (𝟙 _) (coherentSheavesIncl Y) (𝟙 _) F

end DerivedGeometry.Prestack

namespace DerivedGeometry.IndCoherentPushforwardSanity

open Prestack SheafSuspensions

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y Z : Prestack k} {IX IY IZ : SSet.{u + 1}}

/-- The quasicategory of quasi-coherent sheaves on `X`. -/
abbrev qcohCat (X : Prestack k) : SSet.QCat.{u + 1} :=
  ⟨(QCoh X : SSet.{u + 1}), quasicategory_qcoh X⟩

/-- Ind-coherent sheaves form a quasicategory. -/
theorem quasicategory_indCoherentSheaves (X : Prestack k) :
    SSet.Quasicategory (indCoherentSheaves X : SSet.{u + 1}) :=
  Prestack.quasicategory_indCoherentSheaves X

/-- The quasicategory of ind-coherent sheaves on `X`. -/
abbrev indCohCat (X : Prestack k) : SSet.QCat.{u + 1} :=
  ⟨(indCoherentSheaves X : SSet.{u + 1}), quasicategory_indCoherentSheaves X⟩

/-- Pullback along the identity is the identity. -/
theorem qcohPullback_id (X : Prestack k) : qcohPullback (𝟙 X) = 𝟙 (qcohCat X) :=
  ObjectProperty.hom_ext _ (underlyingPullback_refl X)

/-- Pullbacks compose. -/
theorem qcohPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    qcohPullback g ≫ qcohPullback f = qcohPullback (f ≫ g) :=
  ObjectProperty.hom_ext _ (underlyingPullback_trans f g)

/-- The identity functor lies over the pushforward along the identity. -/
theorem isPushforwardOver_id (Ψ : IX ⟶ (QCoh X : SSet.{u + 1})) :
    IsPushforwardOver (𝟙 X) Ψ Ψ (𝟙 IX) := by
  refine ⟨𝟙 _, ⟨?_⟩, ⟨fun K hK p c hc => ⟨c, rfl, rfl, hc⟩, fun x hx => hx⟩, ?_⟩
  · rw [qcohPullback_id]
    exact AdjunctionSanity.refl _
  · exact EquivalenceSanity.areNaturallyEquivalent_refl _

/-- The functor `F` lies over each right adjoint of pullback. -/
theorem areNaturallyEquivalent_comp {f : X ⟶ Y} {ΨX : IX ⟶ (QCoh X : SSet.{u + 1})}
    {ΨY : IY ⟶ (QCoh Y : SSet.{u + 1})} {F : IX ⟶ IY} (h : IsPushforwardOver f ΨX ΨY F)
    {G : qcohCat X ⟶ qcohCat Y} (adj : InfinityCat.Adjunction (qcohPullback f) G) :
    AreNaturallyEquivalent (ΨX ≫ G.hom) (F ≫ ΨY) := by
  obtain ⟨G', ⟨adj'⟩, -, e⟩ := h
  have := quasicategory_qcoh Y
  exact ((adj.areNaturallyEquivalent_right adj' (areNaturallyEquivalent_refl _)).comp_left
    ΨX).trans e

/-- Pushforwards compose. -/
theorem isPushforwardOver_comp {f : X ⟶ Y} {g : Y ⟶ Z} {ΨX : IX ⟶ (QCoh X : SSet.{u + 1})}
    {ΨY : IY ⟶ (QCoh Y : SSet.{u + 1})} {ΨZ : IZ ⟶ (QCoh Z : SSet.{u + 1})} {F : IX ⟶ IY}
    {G : IY ⟶ IZ} (hF : IsPushforwardOver f ΨX ΨY F) (hG : IsPushforwardOver g ΨY ΨZ G) :
    IsPushforwardOver (f ≫ g) ΨX ΨZ (F ≫ G) := by
  obtain ⟨fq, ⟨adjf⟩, ⟨cF, tF⟩, eF⟩ := hF
  obtain ⟨gq, ⟨adjg⟩, ⟨cG, tG⟩, eG⟩ := hG
  have := quasicategory_qcoh Z
  refine ⟨fq ≫ gq, ?_, ⟨PresentableObj.preservesSmallColimits_comp cF cG,
    fun x hx => tG _ (tF x hx)⟩, ?_⟩
  · rw [← qcohPullback_comp]
    exact AdjunctionSanity.nonempty_adjunction_comp adjg adjf
  · have h := eF.comp_right gq.hom
    have h' := eG.comp_left F
    simp only [Category.assoc] at h h' ⊢
    exact h.trans h'

/-- The condition depends on the functors to quasi-coherent sheaves up to equivalence. -/
theorem isPushforwardOver_congr {f : X ⟶ Y} {ΨX ΨX' : IX ⟶ (QCoh X : SSet.{u + 1})}
    {ΨY ΨY' : IY ⟶ (QCoh Y : SSet.{u + 1})} {F : IX ⟶ IY} (hX : AreNaturallyEquivalent ΨX ΨX')
    (hY : AreNaturallyEquivalent ΨY ΨY') (h : IsPushforwardOver f ΨX ΨY F) :
    IsPushforwardOver f ΨX' ΨY' F := by
  have := quasicategory_qcoh X
  have := quasicategory_qcoh Y
  obtain ⟨G, adj, ⟨c, t⟩, e⟩ := h
  refine ⟨G, adj, ⟨c, ?_⟩, ((hX.symm.comp_right G.hom).trans e).trans (hY.comp_left F)⟩
  have key : ∀ {Z : Prestack k} {I : SSet.{u + 1}} {Ψ Ψ' : I ⟶ (QCoh Z : SSet.{u + 1})},
      AreNaturallyEquivalent Ψ Ψ' →
        {x | Ψ.app _ x ∈ connectiveSheaves Z} = {x | Ψ'.app _ x ∈ connectiveSheaves Z} := by
    intro Z I Ψ Ψ' h
    have := quasicategory_qcoh Z
    exact Set.ext fun x => ⟨mem_connectiveSheaves_of_iso
        (nonempty_hoObj_iso_of_areNaturallyEquivalent h x).some.symm,
      mem_connectiveSheaves_of_iso (nonempty_hoObj_iso_of_areNaturallyEquivalent h x).some⟩
  rwa [← key hX, ← key hY]

attribute [local instance] quasicategory_qcoh in
/-- **Uniqueness** on sheaves with values among objects on which the functor to quasi-coherent
sheaves is fully faithful, such as the bounded below ones. -/
theorem areNaturallyEquivalent_of_isFullyFaithful [IY.Quasicategory] {f : X ⟶ Y}
    {ΨX : IX ⟶ (QCoh X : SSet.{u + 1})} {ΨY : IY ⟶ (QCoh Y : SSet.{u + 1})} {F F' : IX ⟶ IY}
    (hF : IsPushforwardOver f ΨX ΨY F) (hF' : IsPushforwardOver f ΨX ΨY F') {S : Set (IY _⦋0⦌)}
    (hΨ : SSet.Quasicategory.IsFullyFaithful ((InfinityCat.fullSubcomplex IY S).ι ≫ ΨY))
    {C : SSet.{u + 1}} (j : C ⟶ IX) (hS : ∀ a, F.app _ (j.app _ a) ∈ S)
    (hS' : ∀ a, F'.app _ (j.app _ a) ∈ S) : AreNaturallyEquivalent (j ≫ F) (j ≫ F') := by
  obtain ⟨G, ⟨adj⟩, -, e⟩ := hF
  have h := (e.symm.trans (areNaturallyEquivalent_comp hF' adj)).comp_left j
  rw [← Category.assoc, ← Category.assoc] at h
  exact areNaturallyEquivalent_of_comp_isFullyFaithful hΨ hS hS' h

/-- On quasi-coherent sheaves themselves the pushforward is the right adjoint of pullback. -/
theorem nonempty_adjunction {f : X ⟶ Y} {F : qcohCat X ⟶ qcohCat Y}
    (h : IsPushforwardOver f (𝟙 _) (𝟙 _) F.hom) :
    Nonempty (InfinityCat.Adjunction (qcohPullback f) F) := by
  obtain ⟨G, ⟨adj⟩, -, e⟩ := h
  exact nonempty_adjunction_of_areNaturallyEquivalent_right adj (by simpa using e)

/-- **On quasi-coherent sheaves themselves** the condition says that the functor is the right
adjoint of pullback and continuous: it is then left t-exact. -/
theorem isPushforwardOver_id_iff {f : X ⟶ Y} {F : qcohCat X ⟶ qcohCat Y} :
    IsPushforwardOver f (𝟙 _) (𝟙 _) F.hom ↔
      Nonempty (InfinityCat.Adjunction (qcohPullback f) F) ∧
        SSet.PreservesSmallColimits.{u} F.hom :=
  ⟨fun h => ⟨nonempty_adjunction h, h.choose_spec.2.1.1⟩, fun ⟨⟨adj⟩, hF⟩ => ⟨F, ⟨adj⟩,
    ⟨hF, fun _ hx => pushforward_mem_rightOrthogonal adj hx⟩,
    EquivalenceSanity.areNaturallyEquivalent_refl _⟩⟩

/-- **Equivalences**: where ind-coherent sheaves are equivalent to quasi-coherent ones each
continuous right adjoint of pullback gives a pushforward. -/
theorem exists_isPushforwardOver_of_isEquivalence {f : X ⟶ Y} {G : qcohCat X ⟶ qcohCat Y}
    (adj : InfinityCat.Adjunction (qcohPullback f) G) (hG : SSet.PreservesSmallColimits.{u} G.hom)
    {ΨX : IX ⟶ (QCoh X : SSet.{u + 1})} {ΨY : IY ⟶ (QCoh Y : SSet.{u + 1})}
    (hX : IsEquivalence ΨX) (hY : IsEquivalence ΨY) : ∃ F, IsPushforwardOver f ΨX ΨY F := by
  obtain ⟨_, _, -⟩ := id hX
  obtain ⟨_, _, K, h₁, h₂⟩ := id hY
  have hK : IsEquivalence K := ⟨inferInstance, inferInstance, ΨY, h₂.symm, h₁.symm⟩
  have hK' (y) : Nonempty (hoObj (ΨY.app _ (K.app _ y)) ≅ hoObj y) :=
    nonempty_hoObj_iso_of_areNaturallyEquivalent h₂ y
  refine ⟨ΨX ≫ G.hom ≫ K, G, ⟨adj⟩, ⟨PresentableObj.preservesSmallColimits_comp
    hX.preservesSmallColimits (PresentableObj.preservesSmallColimits_comp hG
      hK.preservesSmallColimits), fun x hx => ?_⟩, ?_⟩
  · refine (hK.mem_rightOrthogonal_iff (P := connectiveSheaves Y) (fun y => ?_) (fun i h => ?_) _).2
      (pushforward_mem_rightOrthogonal adj ((hX.mem_rightOrthogonal_iff (fun x => Iff.rfl)
        (fun i => mem_connectiveSheaves_of_iso i.some.symm) x).2 hx))
    · exact ⟨mem_connectiveSheaves_of_iso (hK' y).some.symm,
        mem_connectiveSheaves_of_iso (hK' y).some⟩
    · exact mem_connectiveSheaves_of_iso ((hoFunctor.map ΨY).toFunctor.mapIso i.some.symm) h
  · have h := h₂.comp_left (ΨX ≫ G.hom)
    simp only [Category.assoc, Category.comp_id] at h ⊢
    exact h.symm

/-- Pullbacks along inverse maps are inverse. -/
def pullbackIso (e : X ≅ Y) : qcohCat Y ≅ qcohCat X where
  hom := qcohPullback e.hom
  inv := qcohPullback e.inv
  hom_inv_id := (qcohPullback_comp e.inv e.hom).trans
    ((congrArg (fun f : Y ⟶ Y => qcohPullback f) e.inv_hom_id).trans (qcohPullback_id Y))
  inv_hom_id := (qcohPullback_comp e.hom e.inv).trans
    ((congrArg (fun f : X ⟶ X => qcohPullback f) e.hom_inv_id).trans (qcohPullback_id X))

/-- **Isomorphisms**: the pushforward along an isomorphism is pullback along its inverse. -/
theorem isPushforwardOver_iso (e : X ≅ Y) :
    IsPushforwardOver e.hom (𝟙 _) (𝟙 _) (qcohPullback e.inv).hom :=
  isPushforwardOver_id_iff.2 ⟨⟨Adjunction.ofIso _ _
    (congrArg (fun φ : qcohCat Y ⟶ qcohCat Y => φ.hom) (pullbackIso e).hom_inv_id)
    (congrArg (fun φ : qcohCat X ⟶ qcohCat X => φ.hom) (pullbackIso e).inv_hom_id)⟩,
    FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback _⟩

/-- **Values**: as functors from the point, a sheaf `M` on `X` is sent to a sheaf `N` on `Y` exactly
when `N` is the pushforward of `M`. -/
theorem isPushforwardOver_const_iff {f : X ⟶ Y} {G : qcohCat X ⟶ qcohCat Y}
    (adj : InfinityCat.Adjunction (qcohPullback f) G) (M : (QCoh X : SSet.{u + 1}) _⦋0⦌)
    (N : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    IsPushforwardOver f (SSet.const M : (Δ[0] : SSet.{u + 1}) ⟶ _) (SSet.const N) (𝟙 _) ↔
      Nonempty (hoObj (G.hom.app _ M) ≅ hoObj N) := by
  have := quasicategory_qcoh Y
  refine ⟨fun h => ?_, fun ⟨i⟩ => ⟨G, ⟨adj⟩, ⟨PresentableObj.preservesSmallColimits_id _,
    fun x _ => mem_rightOrthogonal_stdSimplex _ x⟩, ?_⟩⟩
  · have h' := nonempty_hoObj_iso_of_areNaturallyEquivalent (areNaturallyEquivalent_comp h adj)
      (stdSimplex.obj₀Equiv.symm 0)
    rwa [const_comp, Category.id_comp, InitialVertex.const_app_zero,
      InitialVertex.const_app_zero] at h'
  · obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    rw [const_comp, Category.id_comp]
    exact FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge he

section Notions

variable {jX : coherentSheaves X ⟶ (indCoherentSheaves X : SSet.{u + 1})}
  {jY : coherentSheaves Y ⟶ (indCoherentSheaves Y : SSet.{u + 1})}

/-- A prestack with a map from coherent to ind-coherent sheaves is a scheme almost of finite
type. -/
theorem isSchemeAlmostFiniteType_of_incl
    (j : coherentSheaves X ⟶ (indCoherentSheaves X : SSet.{u + 1})) :
    IsSchemeAlmostFiniteType X := by
  by_contra h
  have hX : indCoherentSheaves X = ⊥ := if_neg h
  exact hX.le _ (j.app _ (GroundSpectrum.zeroCoherent X)).2

/-- The pushforward is that for ind-coherent sheaves as Ind-completions, with some functors `Ψ`. -/
theorem isIndCoherentPushforward_iff_exists_ofModels {f : X ⟶ Y}
    {F : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})} :
    IsIndCoherentPushforward f jX jY F ↔
      ∃ ΨX ΨY, IsIndCoherentPushforward.OfModels f jX ΨX jY ΨY F :=
  Iff.rfl

/-- The identity functor is the pushforward along the identity. -/
theorem isIndCoherentPushforward_id
    {Ψ : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (QCoh X : SSet.{u + 1})}
    (h : IsIndExtension jX Ψ) : IsIndCoherentPushforward (𝟙 X) jX jX (𝟙 _) :=
  ⟨Ψ, Ψ, h, h, isPushforwardOver_id Ψ⟩

/-- Pushforwards compose, the extension of the inclusion to ind-coherent sheaves on `Y` being
unique. -/
theorem isIndCoherentPushforward_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    {jZ : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1})}
    {F : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})}
    {G : (indCoherentSheaves Y : SSet.{u + 1}) ⟶ (indCoherentSheaves Z : SSet.{u + 1})}
    (hU : ∀ Ψ Ψ', IsIndExtension jY Ψ → IsIndExtension jY Ψ' → AreNaturallyEquivalent Ψ Ψ')
    (hF : IsIndCoherentPushforward f jX jY F) (hG : IsIndCoherentPushforward g jY jZ G) :
    IsIndCoherentPushforward (f ≫ g) jX jZ (F ≫ G) := by
  have := quasicategory_qcoh Z
  obtain ⟨ΨX, ΨY, hΨX, hΨY, hF⟩ := hF
  obtain ⟨ΨY', ΨZ, hΨY', hΨZ, hG⟩ := hG
  exact ⟨ΨX, ΨZ, hΨX, hΨZ, isPushforwardOver_comp hF
    (isPushforwardOver_congr (hU _ _ hΨY' hΨY) (areNaturallyEquivalent_refl _) hG)⟩

/-- **Coherent sheaves**: the functor `Ψ` sends the pushforward of a coherent sheaf, as ind-coherent
sheaf, to its pushforward as quasi-coherent sheaf. -/
theorem exists_nonempty_iso_of_coherent
    {F : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})}
    {f : X ⟶ Y} (h : IsIndCoherentPushforward f jX jY F) {G : qcohCat X ⟶ qcohCat Y}
    (adj : InfinityCat.Adjunction (qcohPullback f) G) :
    ∃ ΨY, IsIndExtension jY ΨY ∧ ∀ M : (coherentSheaves X) _⦋0⦌,
      Nonempty (hoObj (G.hom.app _ M.1) ≅ hoObj (ΨY.app _ (F.app _ (jX.app _ M)))) := by
  have := quasicategory_qcoh X
  have := quasicategory_qcoh Y
  obtain ⟨ΨX, ΨY, hΨX, hΨY, hF⟩ := h
  refine ⟨ΨY, hΨY, fun M => ?_⟩
  have h₁ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    ((hΨX.2.2.symm.comp_right G.hom)) M
  have h₂ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    ((areNaturallyEquivalent_comp hF adj).comp_left jX) M
  exact ⟨h₁.some ≪≫ h₂.some⟩

/-- The isomorphism goes from `q_*` followed by `f_*` to `p_*` followed by `g_*`. -/
theorem isPushforwardTransformation_ends {g : Z ⟶ Y} {f : X ⟶ Y} {jZ jP Fq Ff Fp Fg α}
    (h : IsPushforwardTransformation g f jX jY jZ jP Fq Ff Fp Fg α) :
    ι₀ ≫ α = Fq ≫ Ff ∧ ι₁ ≫ α = Fp ≫ Fg := by
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, h⟩, -⟩ := h
  exact h.2.2.2.2.1

end Notions

section Identifications

open Bicategory

variable {B : Type*} [Bicategory B] {P X Y P₀ X₀ Y₀ : B} {q q' : P ⟶ X} {f f' : X ⟶ Y}
  {jP : P ⟶ P₀} {jX : X ⟶ X₀} {jY : Y ⟶ Y₀} {q₁ : P₀ ⟶ X₀} {f₁ : X₀ ⟶ Y₀}

/-- Between two functors that are identified with the same one there is exactly one isomorphism
compatible with the identifications. -/
theorem existsUnique_iso (hj : ∀ a b : P ⟶ X, Function.Bijective fun m : a ⟶ b => m ▷ jX)
    (θ : jP ≫ q₁ ≅ q ≫ jX) (θ' : jP ≫ q₁ ≅ q' ≫ jX) :
    ∃! u : q ≅ q', θ.hom ≫ u.hom ▷ jX = θ'.hom := by
  obtain ⟨u, hu⟩ := (hj q q').2 (θ.inv ≫ θ'.hom)
  obtain ⟨v, hv⟩ := (hj q' q).2 (θ'.inv ≫ θ.hom)
  dsimp only at hu hv
  refine ⟨⟨u, v, (hj _ _).1 (by simp [hu, hv]), (hj _ _).1 (by simp [hu, hv])⟩, by simp [hu],
    fun w hw => Iso.ext ((hj _ _).1 ?_)⟩
  dsimp only
  rw [hu, ← hw, Iso.inv_hom_id_assoc]

/-- Isomorphisms compatible with the identifications of two functors are so for the composite. -/
theorem pasted_comp_whiskerRight {θ : jP ≫ q₁ ⟶ q ≫ jX} {ψ : jX ≫ f₁ ⟶ f ≫ jY} {u : q ⟶ q'}
    {v : f ⟶ f'} :
    pasted θ ψ ≫ (u ▷ f ≫ q' ◁ v) ▷ jY = pasted (θ ≫ u ▷ jX) (ψ ≫ v ▷ jY) := by
  simp only [pasted, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Bicategory.associator_inv_naturality_left_assoc, Bicategory.whisker_exchange_assoc,
    Bicategory.associator_naturality_left_assoc, Bicategory.associator_inv_naturality_middle]

/-- Such isomorphisms take transformations over `β` to each other. -/
theorem comp_eq_of_pasted {Z Z₀ : B} {p p' : P ⟶ Z} {g g' : Z ⟶ Y} {jZ : Z ⟶ Z₀} {p₁ : P₀ ⟶ Z₀}
    {g₁ : Z₀ ⟶ Y₀} {θq : jP ≫ q₁ ≅ q ≫ jX} {θf : jX ≫ f₁ ≅ f ≫ jY} {θp : jP ≫ p₁ ≅ p ≫ jZ}
    {θg : jZ ≫ g₁ ≅ g ≫ jY} {uq : q ⟶ q'} {uf : f ⟶ f'} {up : p ⟶ p'} {ug : g ⟶ g'}
    {β : q₁ ≫ f₁ ⟶ p₁ ≫ g₁} {μ : q ≫ f ⟶ p ≫ g} {ν : q' ≫ f' ⟶ p' ≫ g'}
    (h : pasted θq.hom θf.hom ≫ μ ▷ jY = jP ◁ β ≫ pasted θp.hom θg.hom)
    (h' : pasted (θq.hom ≫ uq ▷ jX) (θf.hom ≫ uf ▷ jY) ≫ ν ▷ jY =
      jP ◁ β ≫ pasted (θp.hom ≫ up ▷ jZ) (θg.hom ≫ ug ▷ jY))
    (hj : Function.Injective fun m : q ≫ f ⟶ p' ≫ g' => m ▷ jY) :
    μ ≫ up ▷ g ≫ p' ◁ ug = (uq ▷ f ≫ q' ◁ uf) ≫ ν := by
  refine hj ((cancel_epi (pasted θq.hom θf.hom)).1 ?_)
  calc
    _ = (pasted θq.hom θf.hom ≫ μ ▷ jY) ≫ (up ▷ g ≫ p' ◁ ug) ▷ jY := by simp
    _ = jP ◁ β ≫ pasted θp.hom θg.hom ≫ (up ▷ g ≫ p' ◁ ug) ▷ jY := by rw [h, Category.assoc]
    _ = (pasted θq.hom θf.hom ≫ (uq ▷ f ≫ q' ◁ uf) ▷ jY) ≫ ν ▷ jY := by
      rw [pasted_comp_whiskerRight, pasted_comp_whiskerRight, h']
    _ = _ := by simp

end Identifications

section Transformation

attribute [local instance] TwoCells.homCategoryQCat

open Bicategory

/-- **Base change map**: each transformation of the composite functors around a square gives rise to
one for their right adjoints. -/
theorem exists_isExchangeMap {P : Prestack k} {Fq : indCohCat P ⟶ indCohCat X}
    {Ff : indCohCat X ⟶ indCohCat Y} {Fp : indCohCat P ⟶ indCohCat Z}
    {Fg : indCohCat Z ⟶ indCohCat Y} {α : (indCohCat P).obj ⊗ Δ[1] ⟶ (indCohCat Y).obj} {Gp Gf}
    (Ap : InfinityCat.Adjunction Fp Gp) (Af : InfinityCat.Adjunction Ff Gf)
    (h₀ : ι₀ ≫ α = (Fq ≫ Ff).hom) (h₁ : ι₁ ≫ α = (Fp ≫ Fg).hom) :
    ∃ δ, IsExchangeMap Ap Af Fq Fg α δ :=
  let ⟨δ, _, _, h, _⟩ := Adjunction.exists_isExchangeMap Ap Af Fq Fg α h₀ h₁
  ⟨δ, h⟩

variable {Y' : Prestack k} {g : Y' ⟶ Y} {f : X ⟶ Y} {jX : coherentSheaves X ⟶ (indCohCat X).obj}
  {jY : coherentSheaves Y ⟶ (indCohCat Y).obj} {jY' : coherentSheaves Y' ⟶ (indCohCat Y').obj}
  {jP : coherentSheaves (Prestack.fibreProduct g f) ⟶ (indCohCat (Prestack.fibreProduct g f)).obj}
  {Fq : indCohCat (Prestack.fibreProduct g f) ⟶ indCohCat X} {Ff : indCohCat X ⟶ indCohCat Y}
  {Fp : indCohCat (Prestack.fibreProduct g f) ⟶ indCohCat Y'} {Fg : indCohCat Y' ⟶ indCohCat Y}
  {α α' : (indCohCat (Prestack.fibreProduct g f)).obj ⊗ Δ[1] ⟶ (indCohCat Y).obj}

/-- A functor to quasi-coherent sheaves, as map of quasicategories. -/
abbrev toQCoh {Z : Prestack k}
    (Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})) :
    indCohCat Z ⟶ qcohCat Z :=
  ObjectProperty.homMk Ψ

/-- **The choices are harmless** for base change: let `α'` lie over the isomorphism of
quasi-coherent sheaves through any functors `Ψ`, right adjoints of pullback and identifications of
the four functors.  Its exchange map is invertible exactly when that of `α` is.  The functors `Ψ`
are unique up to equivalence and fully faithful on the transformations in question, as on
schemes. -/
theorem isExchangeEquivalence_iff_of_choices
    (h : IsPushforwardTransformation g f jX jY jY' jP Fq.hom Ff.hom Fp.hom Fg.hom α) {ΨX ΨY ΨY' ΨP}
    (hX : ∀ Ψ, IsIndExtension jX Ψ → AreNaturallyEquivalent ΨX Ψ)
    (hY : ∀ Ψ, IsIndExtension jY Ψ → AreNaturallyEquivalent ΨY Ψ)
    (hY' : ∀ Ψ, IsIndExtension jY' Ψ → AreNaturallyEquivalent ΨY' Ψ)
    (hP : ∀ Ψ, IsIndExtension jP Ψ → AreNaturallyEquivalent ΨP Ψ) {q' f' p' g'}
    {aq : InfinityCat.Adjunction (qcohPullback (fibreProduct.snd g f)) q'}
    {af : InfinityCat.Adjunction (qcohPullback f) f'}
    {ap : InfinityCat.Adjunction (qcohPullback (fibreProduct.fst g f)) p'}
    {ag : InfinityCat.Adjunction (qcohPullback g) g'} {γ β θq θf θp θg}
    (hγ : IsExchangeMap af ap (qcohPullback g) (qcohPullback (fibreProduct.snd g f))
      (fibreProduct.pullbackTransformation g f) γ) (hβ : IsExchangeMap aq ag f' p' γ β)
    (h' : IsExtensionOfSquare ΨP ΨX ΨY' ΨY Fq.hom Ff.hom Fp.hom Fg.hom q'.hom f'.hom p'.hom g'.hom
      θq θf θp θg α' β)
    (bq : Function.Bijective fun m : Fq ⟶ Fq => whiskerRight m (toQCoh ΨX))
    (bf : Function.Bijective fun m : Ff ⟶ Ff => whiskerRight m (toQCoh ΨY))
    (bp : Function.Bijective fun m : Fp ⟶ Fp => whiskerRight m (toQCoh ΨY'))
    (bg : Function.Bijective fun m : Fg ⟶ Fg => whiskerRight m (toQCoh ΨY))
    (bT : Function.Injective fun m : Fq ≫ Ff ⟶ Fp ≫ Fg => whiskerRight m (toQCoh ΨY)) {Gp Gf}
    (Ap : InfinityCat.Adjunction Fp Gp) (Af : InfinityCat.Adjunction Ff Gf) :
    IsExchangeEquivalence Ap Af Fq Fg α ↔ IsExchangeEquivalence Ap Af Fq Fg α' := by
  obtain ⟨-, -, ⟨pick, eX, eY, eY', eP, _, _, _, _, _, _, _, _, _, _, hγ', hβ', hE⟩, -⟩ := h
  obtain ⟨_, _, _, _, e⟩ := exists_twoCell_comp_eq_of_isExtensionOfSquare (q := Fq) (f := Ff)
    (p := Fp) (g := Fg) (jP := toQCoh ΨP) (jX := toQCoh ΨX) (jZ := toQCoh ΨY') (jY := toQCoh ΨY)
    (jP' := toQCoh (pick eP).1) (jX' := toQCoh (pick eX).1) (jZ' := toQCoh (pick eY').1)
    (jY' := toQCoh (pick eY).1) (hP _ (pick eP).2) (hX _ (pick eX).2) (hY' _ (pick eY').2)
    (hY _ (pick eY).2) hγ hβ hγ' hβ' h' hE bq bf bp bg bT
  exact (isExchangeEquivalence_iff_of_comp_eq e Ap Af).symm

variable (k) in
/-- The functors `Ψ` are unique up to equivalence, as on schemes. -/
def HasUniqueExtensions : Prop :=
  ∀ ⦃Z : Prestack k⦄ ⦃j : coherentSheaves Z ⟶ (indCohCat Z).obj⦄ ⦃Ψ Ψ'⦄,
    IsIndExtension j Ψ → IsIndExtension j Ψ' → AreNaturallyEquivalent Ψ Ψ'

/-- Transformations from `F` to `F'` are determined, up to homotopy, by those of functors to
quasi-coherent sheaves: composition with `Ψ` is bijective. -/
def IsDetected {K : SSet.QCat.{u + 1}} (j : coherentSheaves X ⟶ (indCohCat X).obj)
    (F F' : K ⟶ indCohCat X) : Prop :=
  ∀ Ψ, IsIndExtension j Ψ → Function.Bijective fun m : F ⟶ F' => whiskerRight m (toQCoh Ψ)

variable (g f) in
/-- Around the fibre product of `g` and `f`: maps from the coherent to the ind-coherent sheaves, and
functors between the latter. -/
structure IndCohSquare where
  /-- The map on `X`. -/
  jX : coherentSheaves X ⟶ (indCohCat X).obj
  /-- The map on `Y`. -/
  jY : coherentSheaves Y ⟶ (indCohCat Y).obj
  /-- The map on `Y'`. -/
  jY' : coherentSheaves Y' ⟶ (indCohCat Y').obj
  /-- The map on the fibre product. -/
  jP : coherentSheaves (Prestack.fibreProduct g f) ⟶ (indCohCat (Prestack.fibreProduct g f)).obj
  /-- The functor along the projection to `X`. -/
  Fq : indCohCat (Prestack.fibreProduct g f) ⟶ indCohCat X
  /-- The functor along `f`. -/
  Ff : indCohCat X ⟶ indCohCat Y
  /-- The functor along the projection to `Y'`. -/
  Fp : indCohCat (Prestack.fibreProduct g f) ⟶ indCohCat Y'
  /-- The functor along `g`. -/
  Fg : indCohCat Y' ⟶ indCohCat Y

variable (g f) in
/-- Around the fibre product of `g` and `f`: functors from the ind-coherent to the quasi-coherent
sheaves, and pushforwards of the latter. -/
structure QCohSquare where
  /-- The functor `Ψ` on the fibre product. -/
  ΨP : indCohCat (Prestack.fibreProduct g f) ⟶ qcohCat (Prestack.fibreProduct g f)
  /-- The functor `Ψ` on `X`. -/
  ΨX : indCohCat X ⟶ qcohCat X
  /-- The functor `Ψ` on `Y'`. -/
  ΨY' : indCohCat Y' ⟶ qcohCat Y'
  /-- The functor `Ψ` on `Y`. -/
  ΨY : indCohCat Y ⟶ qcohCat Y
  /-- The pushforward along the projection to `X`. -/
  Gq : QCohPushforward (fibreProduct.snd g f)
  /-- The pushforward along `f`. -/
  Gf : QCohPushforward f
  /-- The pushforward along the projection to `Y'`. -/
  Gp : QCohPushforward (fibreProduct.fst g f)
  /-- The pushforward along `g`. -/
  Gg : QCohPushforward g

/-- The transformations of the composite pushforwards of quasi-coherent sheaves. -/
abbrev QCohSquare.Transformation (Q : QCohSquare g f) : Type (u + 1) :=
  Q.Gq.1 ≫ Q.Gf.1 ⟶ Q.Gp.1 ≫ Q.Gg.1

/-- The isomorphism of the pushforwards of quasi-coherent sheaves that comes from the one of
pullbacks. -/
def QCohSquare.IsIsomorphism (Q : QCohSquare g f) (β : Q.Transformation) : Prop :=
  ∃ γ b h₀ h₁, IsExchangeMap Q.Gf.2 Q.Gp.2 (qcohPullback g) (qcohPullback (fibreProduct.snd g f))
    (fibreProduct.pullbackTransformation g f) γ ∧ IsExchangeMap Q.Gq.2 Q.Gg.2 Q.Gf.1 Q.Gp.1 γ b ∧
      TwoCells.twoCell b h₀ h₁ = β

namespace IndCohSquare

variable {S : IndCohSquare g f}

variable (S) in
/-- The functors are the pushforwards of ind-coherent sheaves. -/
def ArePushforwards : Prop :=
  IsIndCoherentPushforward (fibreProduct.snd g f) S.jP S.jX S.Fq.hom ∧
    IsIndCoherentPushforward f S.jX S.jY S.Ff.hom ∧
      IsIndCoherentPushforward (fibreProduct.fst g f) S.jP S.jY' S.Fp.hom ∧
        IsIndCoherentPushforward g S.jY' S.jY S.Fg.hom

variable (S) in
/-- The transformation `α` is the isomorphism of functors around the square. -/
def IsIsomorphism (α : (indCohCat (Prestack.fibreProduct g f)).obj ⊗ Δ[1] ⟶ (indCohCat Y).obj) :
    Prop :=
  IsPushforwardTransformation g f S.jX S.jY S.jY' S.jP S.Fq.hom S.Ff.hom S.Fp.hom S.Fg.hom α

/-- The isomorphism goes from one composite to the other. -/
theorem ends (h : S.IsIsomorphism α) :
    ι₀ ≫ α = S.Fq.hom ≫ S.Ff.hom ∧ ι₁ ≫ α = S.Fp.hom ≫ S.Fg.hom :=
  isPushforwardTransformation_ends h

variable (S) in
/-- The isomorphisms of functors around the square, up to homotopy. -/
def isomorphisms : Set (S.Fq ≫ S.Ff ⟶ S.Fp ≫ S.Fg) :=
  {μ | ∃ α h₀ h₁, TwoCells.twoCell α h₀ h₁ = μ ∧ S.IsIsomorphism α}

/-- Up to homotopy they are invertible. -/
theorem isIso_of_mem_isomorphisms {μ} (h : μ ∈ S.isomorphisms) : IsIso μ := by
  obtain ⟨α, h₀, h₁, rfl, h⟩ := h
  exact TwoCells.isIso_twoCell α h₀ h₁ h.2.1

/-- **The four functors around the square are continuous.** -/
theorem preservesSmallColimits_of_nonempty (h : S.isomorphisms.Nonempty) :
    (SSet.PreservesSmallColimits.{u} S.Fq.hom ∧ SSet.PreservesSmallColimits.{u} S.Ff.hom) ∧
      SSet.PreservesSmallColimits.{u} S.Fp.hom ∧ SSet.PreservesSmallColimits.{u} S.Fg.hom := by
  obtain ⟨_, _, _, _, _, ⟨⟨_, _, _, _, _, _, hq, _⟩, ⟨_, _, _, _, _, _, hf, _⟩,
    ⟨_, _, _, _, _, _, hp, _⟩, ⟨_, _, _, _, _, _, hg, _⟩⟩, -⟩ := h
  exact ⟨⟨hq.1, hf.1⟩, hp.1, hg.1⟩

variable (S) in
/-- The composites of the square. -/
def composites : Set (indCohCat (Prestack.fibreProduct g f) ⟶ indCohCat Y) :=
  {S.Fq ≫ S.Ff, S.Fp ≫ S.Fg}

variable (S) in
/-- Through the functors `Ψ`, the four functors lie over the pushforwards of quasi-coherent
sheaves. -/
def ArePushforwardsOver
    (ΨP : (indCohCat (Prestack.fibreProduct g f)).obj ⟶ (qcohCat (Prestack.fibreProduct g f)).obj)
    (ΨX : (indCohCat X).obj ⟶ (qcohCat X).obj) (ΨY' : (indCohCat Y').obj ⟶ (qcohCat Y').obj)
    (ΨY : (indCohCat Y).obj ⟶ (qcohCat Y).obj) : Prop :=
  IsPushforwardOver (fibreProduct.snd g f) ΨP ΨX S.Fq.hom ∧ IsPushforwardOver f ΨX ΨY S.Ff.hom ∧
    IsPushforwardOver (fibreProduct.fst g f) ΨP ΨY' S.Fp.hom ∧ IsPushforwardOver g ΨY' ΨY S.Fg.hom

/-- **Existence** for functors that lie over the pushforwards of quasi-coherent sheaves through the
functors `Ψ` which Lean chooses. -/
theorem nonempty_isomorphisms_of_choose (eX : ∃ Ψ, IsIndExtension S.jX Ψ)
    (eY : ∃ Ψ, IsIndExtension S.jY Ψ) (eY' : ∃ Ψ, IsIndExtension S.jY' Ψ)
    (eP : ∃ Ψ, IsIndExtension S.jP Ψ)
    (hT : ∀ F ∈ S.composites, ∀ F' ∈ S.composites, IsDetected S.jY F F')
    (h : S.ArePushforwardsOver eP.choose eX.choose eY'.choose eY.choose) :
    S.isomorphisms.Nonempty := by
  obtain ⟨hq, hf, hp, hg⟩ := h
  have aq : Nonempty (QCohPushforward (fibreProduct.snd g f)) := ⟨⟨_, hq.choose_spec.1.some⟩⟩
  have af : Nonempty (QCohPushforward f) := ⟨⟨_, hf.choose_spec.1.some⟩⟩
  have ap : Nonempty (QCohPushforward (fibreProduct.fst g f)) := ⟨⟨_, hp.choose_spec.1.some⟩⟩
  have ag : Nonempty (QCohPushforward g) := ⟨⟨_, hg.choose_spec.1.some⟩⟩
  have θq := nonempty_subtype.2 (areNaturallyEquivalent_comp hq aq.some.2)
  have θf := nonempty_subtype.2 (areNaturallyEquivalent_comp hf af.some.2)
  have θp := nonempty_subtype.2 (areNaturallyEquivalent_comp hp ap.some.2)
  have θg := nonempty_subtype.2 (areNaturallyEquivalent_comp hg ag.some.2)
  obtain ⟨γ, γ₀, γ₁, hγ, -⟩ := Adjunction.exists_isExchangeMap af.some.2 ap.some.2
    (qcohPullback g) (qcohPullback (fibreProduct.snd g f))
    (fibreProduct.pullbackTransformation g f)
    (PrestackFibreProductSanity.ι₀_pullbackTransformation g f)
    (PrestackFibreProductSanity.ι₁_pullbackTransformation g f)
  obtain ⟨β, β₀, β₁, hβ, -⟩ := Adjunction.exists_isExchangeMap aq.some.2 ag.some.2 af.some.1
    ap.some.1 γ γ₀ γ₁
  obtain ⟨α, hα, hE⟩ := exists_isExtensionOfSquare (jA := toQCoh eP.choose)
    (jB := toQCoh eX.choose) (jC := toQCoh eY'.choose) (jD := toQCoh eY.choose) _
    (fun F hF F' hF' => hT F hF F' hF' _ eY.choose_spec) (.inl rfl) (.inr rfl)
    θq.some.2.1 θq.some.2.2.1 θq.some.2.2.2 θf.some.2.1 θf.some.2.2.1 θf.some.2.2.2
    θp.some.2.1 θp.some.2.2.1 θp.some.2.2.2 θg.some.2.1 θg.some.2.2.1 θg.some.2.2.2
    β₀ β₁ (Adjunction.isInvertibleTransformation_iteratedExchange hγ hβ
      (PrestackFibreProductSanity.isInvertibleTransformation_pullbackTransformation g f))
  exact ⟨_, α, hE.2.2.2.2.1.1, hE.2.2.2.2.1.2, rfl, ⟨⟨_, _, eP.choose_spec, eX.choose_spec, hq⟩,
    ⟨_, _, eX.choose_spec, eY.choose_spec, hf⟩, ⟨_, _, eP.choose_spec, eY'.choose_spec, hp⟩,
    ⟨_, _, eY'.choose_spec, eY.choose_spec, hg⟩⟩, hα, ⟨Classical.choice, nonempty_subtype.2 eX,
    nonempty_subtype.2 eY, nonempty_subtype.2 eY', nonempty_subtype.2 eP, aq, af, ap, ag, θq, θf,
    θp, θg, γ, β, hγ, hβ, hE⟩, fun _ _ _ Ap Af =>
      exists_isExchangeMap Ap Af hE.2.2.2.2.1.1 hE.2.2.2.2.1.2⟩

/-- **Existence**: the pushforwards of ind-coherent sheaves around a fibre product have such an
isomorphism when the functors `Ψ` are unique up to equivalence and the one on `Y` detects the
transformations in question, as on schemes. -/
theorem nonempty_isomorphisms (h : S.ArePushforwards) (hU : HasUniqueExtensions k)
    (hT : ∀ F ∈ S.composites, ∀ F' ∈ S.composites, IsDetected S.jY F F') :
    S.isomorphisms.Nonempty := by
  obtain ⟨⟨ΨP, ΨX, hP, hX, hq'⟩, ⟨ΨX', ΨY, hX', hY, hf'⟩, ⟨ΨP', ΨY', hP', hY', hp'⟩,
    ⟨ΨY'', ΨY₁, hY'', hY₁, hg'⟩⟩ := h
  have eX : ∃ Ψ, IsIndExtension S.jX Ψ := ⟨_, hX⟩
  have eY : ∃ Ψ, IsIndExtension S.jY Ψ := ⟨_, hY⟩
  have eY' : ∃ Ψ, IsIndExtension S.jY' Ψ := ⟨_, hY'⟩
  have eP : ∃ Ψ, IsIndExtension S.jP Ψ := ⟨_, hP⟩
  exact nonempty_isomorphisms_of_choose eX eY eY' eP hT
    ⟨isPushforwardOver_congr (hU hP eP.choose_spec) (hU hX eX.choose_spec) hq',
      isPushforwardOver_congr (hU hX' eX.choose_spec) (hU hY eY.choose_spec) hf',
      isPushforwardOver_congr (hU hP' eP.choose_spec) (hU hY' eY'.choose_spec) hp',
      isPushforwardOver_congr (hU hY'' eY'.choose_spec) (hU hY₁ eY.choose_spec) hg'⟩

variable (S) in
/-- The transformation `α` lies over the isomorphism of the pushforwards of quasi-coherent sheaves,
through any functors `Ψ`, right adjoints of pullback and identifications of the four functors. -/
def LiesOver (α : (indCohCat (Prestack.fibreProduct g f)).obj ⊗ Δ[1] ⟶ (indCohCat Y).obj) : Prop :=
  ∃ ΨP ΨX ΨY' ΨY, (IsIndExtension S.jP ΨP ∧ IsIndExtension S.jX ΨX ∧ IsIndExtension S.jY' ΨY' ∧
    IsIndExtension S.jY ΨY) ∧ ∃ (q' f' p' g' : _)
      (aq : InfinityCat.Adjunction (qcohPullback (fibreProduct.snd g f)) q')
      (af : InfinityCat.Adjunction (qcohPullback f) f')
      (ap : InfinityCat.Adjunction (qcohPullback (fibreProduct.fst g f)) p')
      (ag : InfinityCat.Adjunction (qcohPullback g) g') (γ β θq θf θp θg : _),
      IsExchangeMap af ap (qcohPullback g) (qcohPullback (fibreProduct.snd g f))
          (fibreProduct.pullbackTransformation g f) γ ∧ IsExchangeMap aq ag f' p' γ β ∧
        IsExtensionOfSquare ΨP ΨX ΨY' ΨY S.Fq.hom S.Ff.hom S.Fp.hom S.Fg.hom q'.hom f'.hom p'.hom
          g'.hom θq θf θp θg α β

variable (S) in
/-- The functors `Ψ` detect the transformations that compare two choices. -/
def AreDetected : Prop :=
  (IsDetected S.jX S.Fq S.Fq ∧ IsDetected S.jY S.Ff S.Ff ∧ IsDetected S.jY' S.Fp S.Fp ∧
    IsDetected S.jY S.Fg S.Fg) ∧ IsDetected S.jY (S.Fq ≫ S.Ff) (S.Fp ≫ S.Fg)

/-- **The choices are harmless** for base change: let `α'` lie over the isomorphism of
quasi-coherent sheaves through any choices.  Its exchange map is invertible exactly when that of `α`
is.  The functors `Ψ` are unique up to equivalence and detect the transformations in question, as on
schemes. -/
theorem isExchangeEquivalence_iff (h : S.IsIsomorphism α) (h' : S.LiesOver α')
    (hU : HasUniqueExtensions k) (hS : S.AreDetected) {Gp Gf}
    (Ap : InfinityCat.Adjunction S.Fp Gp) (Af : InfinityCat.Adjunction S.Ff Gf) :
    IsExchangeEquivalence Ap Af S.Fq S.Fg α ↔ IsExchangeEquivalence Ap Af S.Fq S.Fg α' := by
  obtain ⟨⟨bq, bf, bp, bg⟩, bT⟩ := hS
  obtain ⟨ΨP, ΨX, ΨY', ΨY, ⟨hP, hX, hY', hY⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hγ, hβ,
    h'⟩ := h'
  exact isExchangeEquivalence_iff_of_choices h (fun _ => hU hX) (fun _ => hU hY) (fun _ => hU hY')
    (fun _ => hU hP) hγ hβ h' (bq _ hX) (bf _ hY) (bp _ hY') (bg _ hY) (bT _ hY).1 Ap Af

/-- The isomorphism lies over that of quasi-coherent sheaves. -/
theorem liesOver (h : S.IsIsomorphism α) : S.LiesOver α := by
  obtain ⟨-, -, ⟨pick, eX, eY, eY', eP, aq, af, ap, ag, _, _, _, _, γ, β, h⟩, -⟩ := h
  exact ⟨_, _, _, _, ⟨(pick eP).2, (pick eX).2, (pick eY').2, (pick eY).2⟩, _, _, _, _, (pick aq).2,
    (pick af).2, (pick ap).2, (pick ag).2, γ, β, _, _, _, _, h⟩

variable (S) in
/-- The transformations `μ` and `ν` differ by automorphisms of the four functors. -/
def AreConjugate (μ ν : S.Fq ≫ S.Ff ⟶ S.Fp ≫ S.Fg) : Prop :=
  ∃ (uq : S.Fq ≅ S.Fq) (uf : S.Ff ≅ S.Ff) (up : S.Fp ≅ S.Fp) (ug : S.Fg ≅ S.Fg),
    μ ≫ whiskerRight up.hom S.Fg ≫ whiskerLeft S.Fp ug.hom =
      whiskerRight uq.hom S.Ff ≫ whiskerLeft S.Fq uf.hom ≫ ν

/-- **Uniqueness**: any two isomorphisms of functors around the square differ by automorphisms of
the four functors. -/
theorem areConjugate (hU : HasUniqueExtensions k) (hS : S.AreDetected) {μ ν}
    (hμ : μ ∈ S.isomorphisms) (hν : ν ∈ S.isomorphisms) : S.AreConjugate μ ν := by
  obtain ⟨α, _, _, rfl, h⟩ := hμ
  obtain ⟨α', _, _, rfl, h'⟩ := hν
  obtain ⟨⟨bq, bf, bp, bg⟩, bT⟩ := hS
  obtain ⟨ΨP, ΨX, ΨY', ΨY, ⟨hP, hX, hY', hY⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hγ, hβ,
    h⟩ := liesOver h
  obtain ⟨ΨP₁, ΨX₁, ΨY₁', ΨY₁, ⟨hP₁, hX₁, hY₁', hY₁⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hγ',
    hβ', h'⟩ := liesOver h'
  exact exists_twoCell_comp_eq_of_isExtensionOfSquare (q := S.Fq) (f := S.Ff)
    (p := S.Fp) (g := S.Fg) (jP := toQCoh ΨP) (jX := toQCoh ΨX) (jZ := toQCoh ΨY')
    (jY := toQCoh ΨY) (jP' := toQCoh ΨP₁) (jX' := toQCoh ΨX₁) (jZ' := toQCoh ΨY₁')
    (jY' := toQCoh ΨY₁) (hU hP hP₁) (hU hX hX₁) (hU hY' hY₁') (hU hY hY₁) hγ hβ hγ' hβ' h h'
    (bq _ hX) (bf _ hY) (bp _ hY') (bg _ hY) (bT _ hY).1

/-- **The choices are harmless** for base change: of two transformations over the isomorphism of
quasi-coherent sheaves, through any choices, both have an invertible exchange map or neither. -/
theorem isExchangeEquivalence_iff_of_liesOver (h : S.LiesOver α) (h' : S.LiesOver α')
    (hU : HasUniqueExtensions k) (hS : S.AreDetected) {Gp Gf}
    (Ap : InfinityCat.Adjunction S.Fp Gp) (Af : InfinityCat.Adjunction S.Ff Gf) :
    IsExchangeEquivalence Ap Af S.Fq S.Fg α ↔ IsExchangeEquivalence Ap Af S.Fq S.Fg α' := by
  obtain ⟨⟨bq, bf, bp, bg⟩, bT⟩ := hS
  obtain ⟨ΨP, ΨX, ΨY', ΨY, ⟨hP, hX, hY', hY⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hγ, hβ,
    h⟩ := h
  obtain ⟨ΨP₁, ΨX₁, ΨY₁', ΨY₁, ⟨hP₁, hX₁, hY₁', hY₁⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hγ',
    hβ', h'⟩ := h'
  obtain ⟨_, _, _, _, e⟩ := exists_twoCell_comp_eq_of_isExtensionOfSquare (q := S.Fq) (f := S.Ff)
    (p := S.Fp) (g := S.Fg) (jP := toQCoh ΨP) (jX := toQCoh ΨX) (jZ := toQCoh ΨY')
    (jY := toQCoh ΨY) (jP' := toQCoh ΨP₁) (jX' := toQCoh ΨX₁) (jZ' := toQCoh ΨY₁')
    (jY' := toQCoh ΨY₁) (hU hP hP₁) (hU hX hX₁) (hU hY' hY₁') (hU hY hY₁) hγ hβ hγ' hβ' h h'
    (bq _ hX) (bf _ hY) (bp _ hY') (bg _ hY) (bT _ hY).1
  exact isExchangeEquivalence_iff_of_comp_eq e Ap Af

/-- Identifications of the functors of ind-coherent sheaves with those of quasi-coherent sheaves. -/
structure Identification (S : IndCohSquare g f) (Q : QCohSquare g f) where
  /-- The one along the projection to `X`. -/
  q : Q.ΨP ≫ Q.Gq.1 ≅ S.Fq ≫ Q.ΨX
  /-- The one along `f`. -/
  f : Q.ΨX ≫ Q.Gf.1 ≅ S.Ff ≫ Q.ΨY
  /-- The one along the projection to `Y'`. -/
  p : Q.ΨP ≫ Q.Gp.1 ≅ S.Fp ≫ Q.ΨY'
  /-- The one along `g`. -/
  g : Q.ΨY' ≫ Q.Gg.1 ≅ S.Fg ≫ Q.ΨY

/-- The transformations of the composite functors. -/
abbrev Transformation (S : IndCohSquare g f) : Type (u + 1) :=
  S.Fq ≫ S.Ff ⟶ S.Fp ≫ S.Fg

/-- Through the identifications the functors `Ψ` take `μ` to `β`. -/
def Identification.Takes {S : IndCohSquare g f} {Q : QCohSquare g f} (θ : S.Identification Q)
    (μ : S.Transformation) (β : Q.Transformation) : Prop :=
  pasted θ.q.hom θ.f.hom ≫ whiskerRight μ Q.ΨY = whiskerLeft Q.ΨP β ≫ pasted θ.p.hom θ.g.hom

/-- Isomorphisms from the functors of one square to those of another. -/
@[ext]
structure Equivalence (S S' : IndCohSquare g f) where
  /-- The one along the projection to `X`. -/
  q : S.Fq ≅ S'.Fq
  /-- The one along `f`. -/
  f : S.Ff ≅ S'.Ff
  /-- The one along the projection to `Y'`. -/
  p : S.Fp ≅ S'.Fp
  /-- The one along `g`. -/
  g : S.Fg ≅ S'.Fg

variable {S S' : IndCohSquare g f} {Q : QCohSquare g f}

/-- The isomorphisms are compatible with the identifications. -/
def Equivalence.IsCompatible (e : S.Equivalence S') (θ : S.Identification Q)
    (θ' : S'.Identification Q) : Prop :=
  θ.q.hom ≫ whiskerRight e.q.hom Q.ΨX = θ'.q.hom ∧ θ.f.hom ≫ whiskerRight e.f.hom Q.ΨY = θ'.f.hom ∧
    θ.p.hom ≫ whiskerRight e.p.hom Q.ΨY' = θ'.p.hom ∧
      θ.g.hom ≫ whiskerRight e.g.hom Q.ΨY = θ'.g.hom

/-- The isomorphisms take `μ` to `ν`. -/
def Equivalence.Takes (e : S.Equivalence S') (μ : S.Transformation) (ν : S'.Transformation) :
    Prop :=
  μ ≫ whiskerRight e.p.hom S.Fg ≫ whiskerLeft S'.Fp e.g.hom =
    (whiskerRight e.q.hom S.Ff ≫ whiskerLeft S'.Fq e.f.hom) ≫ ν

/-- Isomorphisms compatible with the identifications take transformations over `β` to each other. -/
theorem Equivalence.IsCompatible.takes {e : S.Equivalence S'} {θ : S.Identification Q}
    {θ' : S'.Identification Q} (he : e.IsCompatible θ θ')
    (hY : Function.Injective fun m : S.Fq ≫ S.Ff ⟶ S'.Fp ≫ S'.Fg => whiskerRight m Q.ΨY) {μ ν β}
    (hμ : θ.Takes μ β) (hν : θ'.Takes ν β) : e.Takes μ ν := by
  obtain ⟨hq, hf, hp, hg⟩ := he
  refine comp_eq_of_pasted hμ ?_ hY
  rw [hq, hf, hp, hg]
  exact hν

/-- There is exactly one compatible family of isomorphisms. -/
theorem existsUnique_isCompatible (θ : S.Identification Q) (θ' : S'.Identification Q)
    (hX : ∀ {K : SSet.QCat.{u + 1}} (F F' : K ⟶ indCohCat X),
      Function.Bijective fun m : F ⟶ F' => whiskerRight m Q.ΨX)
    (hY : ∀ {K : SSet.QCat.{u + 1}} (F F' : K ⟶ indCohCat Y),
      Function.Bijective fun m : F ⟶ F' => whiskerRight m Q.ΨY)
    (hY' : ∀ {K : SSet.QCat.{u + 1}} (F F' : K ⟶ indCohCat Y'),
      Function.Bijective fun m : F ⟶ F' => whiskerRight m Q.ΨY') :
    ∃! e : S.Equivalence S', e.IsCompatible θ θ' := by
  obtain ⟨eq, hq, uq⟩ := existsUnique_iso hX θ.q θ'.q
  obtain ⟨ef, hf, uf⟩ := existsUnique_iso hY θ.f θ'.f
  obtain ⟨ep, hp, up⟩ := existsUnique_iso hY' θ.p θ'.p
  obtain ⟨eg, hg, ug⟩ := existsUnique_iso hY θ.g θ'.g
  exact ⟨⟨eq, ef, ep, eg⟩, ⟨hq, hf, hp, hg⟩, fun e ⟨h₁, h₂, h₃, h₄⟩ =>
    Equivalence.ext (uq _ h₁) (uf _ h₂) (up _ h₃) (ug _ h₄)⟩

/-- The functors `Ψ` extend the inclusions of the coherent sheaves. -/
def AreExtensions (S : IndCohSquare g f) (Q : QCohSquare g f) : Prop :=
  (IsIndExtension S.jP Q.ΨP.hom ∧ IsIndExtension S.jX Q.ΨX.hom) ∧
    IsIndExtension S.jY' Q.ΨY'.hom ∧ IsIndExtension S.jY Q.ΨY.hom

/-- An isomorphism of functors around the square lies over that of quasi-coherent sheaves, through
functors `Ψ` and identifications. -/
theorem exists_takes {μ : S.Transformation} (hμ : μ ∈ S.isomorphisms) : ∃ (Q : QCohSquare g f)
    (θ : S.Identification Q) (β : Q.Transformation), S.AreExtensions Q ∧ Q.IsIsomorphism β ∧
      θ.Takes μ β := by
  obtain ⟨α, α₀, α₁, rfl, -, -, ⟨pick, eX, eY, eY', eP, aq, af, ap, ag, θq, θf, θp, θg, γ, β, hγ,
    hβ, h⟩, -⟩ := hμ
  have := (qcohCat X).property
  have := (qcohCat Y).property
  have := (qcohCat Y').property
  let Q : QCohSquare g f := ⟨toQCoh (pick eP).1, toQCoh (pick eX).1, toQCoh (pick eY').1,
    toQCoh (pick eY).1, pick aq, pick af, pick ap, pick ag⟩
  have iq := TwoCells.isIso_twoCell (f := Q.ΨP ≫ Q.Gq.1) (g := S.Fq ≫ Q.ΨX) _ h.1.1 h.1.2.1 h.1.2.2
  have i_f := TwoCells.isIso_twoCell (f := Q.ΨX ≫ Q.Gf.1) (g := S.Ff ≫ Q.ΨY) _ h.2.1.1 h.2.1.2.1
    h.2.1.2.2
  have ip := TwoCells.isIso_twoCell (f := Q.ΨP ≫ Q.Gp.1) (g := S.Fp ≫ Q.ΨY') _ h.2.2.1.1
    h.2.2.1.2.1 h.2.2.1.2.2
  have ig := TwoCells.isIso_twoCell (f := Q.ΨY' ≫ Q.Gg.1) (g := S.Fg ≫ Q.ΨY) _ h.2.2.2.1.1
    h.2.2.2.1.2.1 h.2.2.2.1.2.2
  exact ⟨Q, ⟨@asIso _ _ _ _ _ iq, @asIso _ _ _ _ _ i_f, @asIso _ _ _ _ _ ip,
    @asIso _ _ _ _ _ ig⟩, TwoCells.twoCell (f := Q.Gq.1 ≫ Q.Gf.1) (g := Q.Gp.1 ≫ Q.Gg.1) β
      h.2.2.2.2.2.1.1 h.2.2.2.2.2.1.2, ⟨⟨(pick eP).2, (pick eX).2⟩, (pick eY').2, (pick eY).2⟩,
    ⟨γ, β, _, _, hγ, hβ, rfl⟩,
    h.pasted_comp (jA := Q.ΨP) (jB := Q.ΨX) (jC := Q.ΨY') (jD := Q.ΨY) (a := S.Fq) (b := S.Ff)
      (c := S.Fp) (d := S.Fg) (a' := Q.Gq.1) (b' := Q.Gf.1) (c' := Q.Gp.1) (d' := Q.Gg.1) h.1.1
      h.1.2.1 h.2.1.1 h.2.1.2.1 h.2.2.1.1 h.2.2.1.2.1 h.2.2.2.1.1 h.2.2.2.1.2.1 α₀ α₁
      h.2.2.2.2.2.1.1 h.2.2.2.2.2.1.2⟩

end IndCohSquare

/-- **Existence**: the pushforwards of ind-coherent sheaves around a fibre product have such an
isomorphism when the functors `Ψ` are unique up to equivalence and composition with the one on `Y`
is bijective on the transformations in question, as on schemes. -/
theorem exists_isPushforwardTransformation
    (hU : ∀ {Z : Prestack k} {j : coherentSheaves Z ⟶ (indCohCat Z).obj} {Ψ Ψ'},
      IsIndExtension j Ψ → IsIndExtension j Ψ' → AreNaturallyEquivalent Ψ Ψ')
    (T : Set (indCohCat (Prestack.fibreProduct g f) ⟶ indCohCat Y))
    (hT : ∀ Ψ, IsIndExtension jY Ψ →
      ∀ F ∈ T, ∀ F' ∈ T, Function.Bijective fun m : F ⟶ F' => whiskerRight m (toQCoh Ψ))
    (h₁ : Fq ≫ Ff ∈ T) (h₂ : Fp ≫ Fg ∈ T)
    (hq : IsIndCoherentPushforward (fibreProduct.snd g f) jP jX Fq.hom)
    (hf : IsIndCoherentPushforward f jX jY Ff.hom)
    (hp : IsIndCoherentPushforward (fibreProduct.fst g f) jP jY' Fp.hom)
    (hg : IsIndCoherentPushforward g jY' jY Fg.hom) :
    ∃ α, IsPushforwardTransformation g f jX jY jY' jP Fq.hom Ff.hom Fp.hom Fg.hom α := by
  let S : IndCohSquare g f := ⟨jX, jY, jY', jP, Fq, Ff, Fp, Fg⟩
  have hS : ∀ F ∈ S.composites, F ∈ T := by rintro _ (rfl | rfl) <;> assumption
  obtain ⟨_, α, _, _, _, h⟩ := IndCohSquare.nonempty_isomorphisms (S := S) ⟨hq, hf, hp, hg⟩
    (fun _ _ _ _ => hU) fun F hF F' hF' Ψ hΨ => hT Ψ hΨ F (hS F hF) F' (hS F' hF')
  exact ⟨α, h⟩

/-- Over the point the transformation of a fibre product is constant. -/
theorem pullbackTransformation_point {X U : Prestack k} (f : X ⟶ point k) (g : U ⟶ point k) :
    fibreProduct.pullbackTransformation f g =
      fst _ _ ≫ underlyingPullback (fibreProduct.fst f g ≫ f) :=
  pullbackHomotopy_const _ _ ((Category.comp_id _).symm.trans
    ((fibreProduct.homotopy_proj f g).trans (congrArg (fst _ _ ≫ ·)
      ((Over.w (fibreProduct.fst f g ≫ f).hom).symm.trans (Category.comp_id _)))))

/-- **The square of identities of the point**: if there is such an isomorphism at all, then the
identity is one, and by uniqueness no other. -/
theorem isPushforwardTransformation_point
    {j : coherentSheaves (point k) ⟶ (indCohCat (point k)).obj}
    {jP : coherentSheaves (Prestack.fibreProduct (𝟙 (point k)) (𝟙 (point k))) ⟶ (indCohCat _).obj}
    {F : indCohCat (Prestack.fibreProduct (𝟙 (point k)) (𝟙 (point k))) ⟶ indCohCat (point k)}
    {G : indCohCat (point k) ⟶ indCohCat (point k)} {α}
    (h : IsPushforwardTransformation (𝟙 _) (𝟙 _) j j j jP F.hom G.hom F.hom G.hom α) :
    IsPushforwardTransformation (𝟙 _) (𝟙 _) j j j jP F.hom G.hom F.hom G.hom
      (fst _ _ ≫ (F ≫ G).hom) := by
  obtain ⟨hF, -, ⟨pick, eX, eY, eY', eP, aq, af, ap, ag, θq, θf, θp, θg, γ, β, hγ, hβ, -⟩, -⟩ := h
  have := fun Z : Prestack k => quasicategory_indCoherentSheaves Z
  refine ⟨hF, (AdjunctionSanity.isInvertibleTransformation_fst _).image (F ≫ G).hom, ⟨pick, eX, eY,
    eY', eP, aq, af, ap, ag, θq, θf, θp, θg, γ, β, hγ, hβ, ?_⟩, fun _ _ _ Ap Af =>
      exists_isExchangeMap Ap Af rfl rfl⟩
  rw [pullbackTransformation_point, ← underlyingPullback_trans] at hγ
  revert aq θq γ β
  rw [PointPrestackSanity.map_unique (fibreProduct.snd (𝟙 (point k)) (𝟙 _)) (fibreProduct.fst _ _)]
  intro aq θq γ β hγ hβ
  exact isExtensionOfSquare_fst (jA := toQCoh (pick eP).1) (jB := toQCoh (pick eX).1)
    (jD := toQCoh (pick eY).1) (pick θq).2.1 (pick θq).2.2.1 (pick θq).2.2.2 (pick θf).2.1
    (pick θf).2.2.1 (pick θf).2.2.2 (Adjunction.twoCell_iteratedExchange_fst hγ hβ)

/-- **Uniqueness around the square of identities of the point**, with equal functors along equal
maps: the isomorphism is the identity, as the functor to quasi-coherent sheaves is faithful on such
transformations. -/
theorem twoCell_eq_id_of_isPushforwardTransformation
    {j : coherentSheaves (point k) ⟶ (indCohCat (point k)).obj}
    {jP : coherentSheaves (Prestack.fibreProduct (𝟙 (point k)) (𝟙 (point k))) ⟶ (indCohCat _).obj}
    {F : indCohCat (Prestack.fibreProduct (𝟙 (point k)) (𝟙 (point k))) ⟶ indCohCat (point k)}
    {G : indCohCat (point k) ⟶ indCohCat (point k)} {α}
    (hT : ∀ Ψ, IsIndExtension j Ψ →
      Function.Injective fun m : F ≫ G ⟶ F ≫ G => whiskerRight m (toQCoh Ψ))
    (h : IsPushforwardTransformation (𝟙 _) (𝟙 _) j j j jP F.hom G.hom F.hom G.hom α) :
    TwoCells.twoCell (f := F ≫ G) (g := F ≫ G) α (isPushforwardTransformation_ends h).1
      (isPushforwardTransformation_ends h).2 = 𝟙 (F ≫ G) := by
  obtain ⟨-, -, ⟨pick, eX, eY, eY', eP, aq, af, ap, ag, θq, θf, θp, θg, γ, β, hγ, hβ, hE⟩, -⟩ := h
  have := fun Z : Prestack k => quasicategory_indCoherentSheaves Z
  have hγ' := hγ
  rw [pullbackTransformation_point, ← underlyingPullback_trans] at hγ'
  have hI : IsExtensionOfSquare (pick eP).1 (pick eX).1 (pick eY').1 (pick eY).1 F.hom G.hom F.hom
      G.hom (pick aq).1.hom (pick af).1.hom (pick ap).1.hom (pick ag).1.hom (pick θq).1 (pick θf).1
      (pick θp).1 (pick θg).1 (fst _ _ ≫ (F ≫ G).hom) β := by
    clear hE hγ
    revert aq θq γ β
    rw [PointPrestackSanity.map_unique (fibreProduct.snd (𝟙 (point k)) (𝟙 _))
      (fibreProduct.fst _ _)]
    intro aq θq γ β hβ hγ
    exact isExtensionOfSquare_fst (jA := toQCoh (pick eP).1) (jB := toQCoh (pick eX).1)
      (jD := toQCoh (pick eY).1) (pick θq).2.1 (pick θq).2.2.1 (pick θq).2.2.2 (pick θf).2.1
      (pick θf).2.2.1 (pick θf).2.2.2 (Adjunction.twoCell_iteratedExchange_fst hγ hβ)
  exact (twoCell_eq_of_isExtensionOfSquare (jP := toQCoh (pick eP).1) (jX := toQCoh (pick eX).1)
    (jZ := toQCoh (pick eY').1) (jY := toQCoh (pick eY).1) hγ hβ hγ hβ hE hI
    (hT _ (pick eY).2)).trans (TwoCells.twoCell_fst (F ≫ G) rfl rfl)

/-- The product of the point with itself. -/
abbrev pointProduct (k : Type u) [CommRing k] [Algebra ℚ k] : Prestack k :=
  Prestack.fibreProduct (𝟙 (point k)) (𝟙 (point k))

/-- The square of identities of the point, with equal functors along equal maps. -/
def pointSquare (j : coherentSheaves (point k) ⟶ (indCohCat (point k)).obj)
    (jP : coherentSheaves (Prestack.fibreProduct (𝟙 (point k)) (𝟙 (point k))) ⟶
      (indCohCat (Prestack.fibreProduct (𝟙 (point k)) (𝟙 (point k)))).obj)
    (F : indCohCat (Prestack.fibreProduct (𝟙 (point k)) (𝟙 (point k))) ⟶ indCohCat (point k))
    (G : indCohCat (point k) ⟶ indCohCat (point k)) :
    IndCohSquare (𝟙 (point k)) (𝟙 (point k)) :=
  ⟨j, j, j, jP, F, G, F, G⟩

/-- **The square of identities of the point**: if there is such an isomorphism at all, then the
identity is one. -/
theorem id_mem_isomorphisms_pointSquare {j jP F G}
    (h : (pointSquare (k := k) j jP F G).isomorphisms.Nonempty) :
    𝟙 (F ≫ G) ∈ (pointSquare j jP F G).isomorphisms := by
  obtain ⟨_, α, _, _, _, h⟩ := h
  exact ⟨fst _ _ ≫ (F ≫ G).hom, rfl, rfl, TwoCells.twoCell_fst (F ≫ G) rfl rfl,
    isPushforwardTransformation_point h⟩

end Transformation

section Smooth

attribute [local instance] TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [Algebra ℚ k] {X Y Y' : Prestack k}

/-- The prestack `X` is the spectrum of a smooth algebra. -/
def IsSmoothAffine (X : Prestack k) : Prop :=
  ∃ (A : CommAlgCat.{u} k) (x : X.points _⦋0⦌), Algebra.Smooth k A ∧ IsStronglyInitial x ∧
    X.proj.app _ x = discreteVertex A

omit [Algebra ℚ k] in
theorem isSmoothAffine_spec {A : CommAlgCat.{u} k} (hA : Algebra.Smooth k A) :
    IsSmoothAffine (Spec (discreteVertex A)) :=
  ⟨A, Spec.identityPoint _, hA, AffineOpenPoints.isStronglyInitial_identityPoint _,
    Spec.proj_identityPoint _⟩

theorem IsSmoothAffine.isPerfectStack (hX : IsSmoothAffine X) : IsPerfectStack X :=
  let ⟨_, _, _, hx, _⟩ := hX
  FurtherNotions.isPerfectStack_of_isStronglyInitial hx

/-- On a smooth affine scheme the ind-coherent sheaves are the quasi-coherent ones. -/
theorem IsSmoothAffine.isIndExtension (hX : IsSmoothAffine X) :
    IsIndExtension (coherentSheavesIncl X) (𝟙 _) :=
  let ⟨_, _, hA, hx, h⟩ := hX
  ⟨isIndCompletion_coherentSheavesIncl_of_smooth hx hA h,
    FilteredExtensionSanity.preservesFilteredColimits_id _,
    EquivalenceSanity.areNaturallyEquivalent_refl _⟩

/-- Such a scheme has ind-coherent sheaves if it is a scheme almost of finite type. -/
theorem IsSmoothAffine.exists_isIndExtension (hX : IsSmoothAffine X)
    (hX' : X.IsSchemeAlmostFiniteType) :
    ∃ j : coherentSheaves X ⟶ (indCohCat X).obj, ∃ Ψ, IsIndExtension j Ψ :=
  let ⟨_, _, _, hx, _⟩ := hX
  let ⟨j, Ψ, h, _⟩ := exists_isIndExtension_isEquivalence hX' hx hX.isIndExtension.1
  ⟨j, Ψ, h⟩

/-- **On a smooth affine scheme `Ψ` is an equivalence** from the ind-coherent to the quasi-coherent
sheaves. -/
theorem IsSmoothAffine.isEquivalence (hX : IsSmoothAffine X)
    {j : coherentSheaves X ⟶ (indCohCat X).obj} {Ψ} (h : IsIndExtension j Ψ) : IsEquivalence Ψ :=
  let ⟨_, _, _, hx, _⟩ := hX
  h.isEquivalence (isSchemeAlmostFiniteType_of_incl j) hx hX.isIndExtension.1

theorem IsSmoothAffine.ofQCoh (hX : IsSmoothAffine X) (hY : IsSmoothAffine Y) {f : X ⟶ Y}
    {F : qcohCat X ⟶ qcohCat Y} (adj : InfinityCat.Adjunction (qcohPullback f) F) :
    IsIndCoherentPushforward.OfQCoh f F.hom :=
  ⟨hX.isIndExtension, hY.isIndExtension, isPushforwardOver_id_iff.2 ⟨⟨adj⟩,
    hX.isPerfectStack.preservesSmallColimits_pushforward hY.isPerfectStack adj⟩⟩

/-- Every map of smooth affine schemes has a pushforward of ind-coherent sheaves. -/
theorem IsSmoothAffine.exists_isPushforwardOver (hX : IsSmoothAffine X) (hY : IsSmoothAffine Y)
    (f : X ⟶ Y) {jX : coherentSheaves X ⟶ (indCohCat X).obj}
    {jY : coherentSheaves Y ⟶ (indCohCat Y).obj} {ΨX ΨY} (h : IsIndExtension jX ΨX)
    (h' : IsIndExtension jY ΨY) : ∃ F : indCohCat X ⟶ indCohCat Y,
      IsPushforwardOver f ΨX ΨY F.hom :=
  let ⟨_, ⟨adj⟩⟩ := hX.isPerfectStack.exists_pushforward hY.isPerfectStack f
  let ⟨F, hF⟩ := exists_isPushforwardOver_of_isEquivalence adj
    (hX.isPerfectStack.preservesSmallColimits_pushforward hY.isPerfectStack adj)
    (hX.isEquivalence h) (hY.isEquivalence h')
  ⟨ObjectProperty.homMk F, hF⟩

/-- **Uniqueness** on smooth affine schemes: over given functors `Ψ` any two pushforwards along `f`
are equivalent. -/
theorem IsSmoothAffine.areNaturallyEquivalent (hY : IsSmoothAffine Y) {f : X ⟶ Y}
    {jY : coherentSheaves Y ⟶ (indCohCat Y).obj} {ΨX ΨY} {F F' : indCohCat X ⟶ indCohCat Y}
    (h : IsIndExtension jY ΨY) (hF : IsPushforwardOver f ΨX ΨY F.hom)
    (hF' : IsPushforwardOver f ΨX ΨY F'.hom) : AreNaturallyEquivalent F.hom F'.hom := by
  have := quasicategory_indCoherentSheaves Y
  have := quasicategory_qcoh Y
  exact areNaturallyEquivalent_of_isFullyFaithful hF hF' (S := Set.univ)
    ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).2
      (isFullyFaithful_comp_of_quasicategory (isFullyFaithful_fullSubcomplex_ι _)
        (hY.isEquivalence h).isFullyFaithful_mapSpace)) (𝟙 _) (fun _ => trivial) fun _ => trivial

/-- Transformations of functors to the ind-coherent sheaves on a smooth affine scheme are determined
by those of functors to quasi-coherent sheaves. -/
theorem IsSmoothAffine.isDetected (hX : IsSmoothAffine X) {K : SSet.QCat.{u + 1}}
    {j : coherentSheaves X ⟶ (indCohCat X).obj} {F F' : K ⟶ indCohCat X} : IsDetected j F F' := by
  intro Ψ hΨ
  have := quasicategory_indCoherentSheaves X
  have := quasicategory_qcoh X
  exact TwoCells.bijective_whiskerRight_of_isFullyFaithful (S := Set.univ)
    ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).2
      (isFullyFaithful_comp_of_quasicategory (isFullyFaithful_fullSubcomplex_ι _)
        (hX.isEquivalence hΨ).isFullyFaithful_mapSpace))
    (fun _ => trivial) (fun _ => trivial)

/-- **Smooth affine schemes**: around each fibre product of them that is smooth and affine there are
pushforwards of ind-coherent sheaves, and such an isomorphism. -/
theorem IsSmoothAffine.exists_indCohSquare {g : Y' ⟶ Y} {f : X ⟶ Y} (hX : IsSmoothAffine X)
    (hY : IsSmoothAffine Y) (hY' : IsSmoothAffine Y')
    (hP : IsSmoothAffine (Prestack.fibreProduct g f))
    (hX' : X.IsSchemeAlmostFiniteType) (hY₁ : Y.IsSchemeAlmostFiniteType)
    (hY₂ : Y'.IsSchemeAlmostFiniteType)
    (hP' : (Prestack.fibreProduct g f).IsSchemeAlmostFiniteType) :
    ∃ S : IndCohSquare g f, S.isomorphisms.Nonempty := by
  obtain ⟨jX, eX⟩ := hX.exists_isIndExtension hX'
  obtain ⟨jY, eY⟩ := hY.exists_isIndExtension hY₁
  obtain ⟨jY', eY'⟩ := hY'.exists_isIndExtension hY₂
  obtain ⟨jP, eP⟩ := hP.exists_isIndExtension hP'
  obtain ⟨Fq, hq⟩ := hP.exists_isPushforwardOver hX (fibreProduct.snd g f) eP.choose_spec
    eX.choose_spec
  obtain ⟨Ff, hf⟩ := hX.exists_isPushforwardOver hY f eX.choose_spec eY.choose_spec
  obtain ⟨Fp, hp⟩ := hP.exists_isPushforwardOver hY' (fibreProduct.fst g f) eP.choose_spec
    eY'.choose_spec
  obtain ⟨Fg, hg⟩ := hY'.exists_isPushforwardOver hY g eY'.choose_spec eY.choose_spec
  exact ⟨⟨jX, jY, jY', jP, Fq, Ff, Fp, Fg⟩, IndCohSquare.nonempty_isomorphisms_of_choose eX eY eY'
    eP (fun _ _ _ _ => hY.isDetected) ⟨hq, hf, hp, hg⟩⟩

/-- **A unique equivalence to other functors**, on smooth affine schemes.  An isomorphism `μ` of
functors around the square lies over the isomorphism `β` of the pushforwards of quasi-coherent
sheaves, through identifications `θ`.  Let other functors, as the source's, carry identifications
`θ'`.  Exactly one equivalence to them is compatible with `θ` and `θ'`, and it takes `μ` to the
transformation `ν` over `β`. -/
theorem IsSmoothAffine.exists_existsUnique_equivalence {g : Y' ⟶ Y} {f : X ⟶ Y}
    (hX : IsSmoothAffine X) (hY : IsSmoothAffine Y) (hY' : IsSmoothAffine Y')
    {S : IndCohSquare g f} {μ : S.Transformation} (hμ : μ ∈ S.isomorphisms) :
    ∃ (Q : QCohSquare g f) (θ : S.Identification Q) (β : Q.Transformation),
      S.AreExtensions Q ∧ Q.IsIsomorphism β ∧ θ.Takes μ β ∧
        ∀ (S' : IndCohSquare g f) (θ' : S'.Identification Q) (ν : S'.Transformation),
          θ'.Takes ν β → ∃! e : S.Equivalence S', e.IsCompatible θ θ' ∧ e.Takes μ ν := by
  obtain ⟨Q, θ, β, hQ, hβ, h⟩ := IndCohSquare.exists_takes hμ
  refine ⟨Q, θ, β, hQ, hβ, h, fun S' θ' ν hν => ?_⟩
  obtain ⟨e, he, hu⟩ := IndCohSquare.existsUnique_isCompatible θ θ'
    (fun _ _ => hX.isDetected _ hQ.1.2) (fun _ _ => hY.isDetected _ hQ.2.2)
    fun _ _ => hY'.isDetected _ hQ.2.1
  exact ⟨e, ⟨he, he.takes (hY.isDetected _ hQ.2.2).1 h hν⟩, fun e' he' => hu e' he'.1⟩

omit [Algebra ℚ k] in
/-- The point is smooth and affine. -/
theorem isSmoothAffine_point : IsSmoothAffine (point k) :=
  ⟨CommAlgCat.of k k, _, inferInstanceAs (Algebra.Smooth k k),
    isStronglyInitial_ofAlgebraFunctor_ground k, rfl⟩

/-- The point is a scheme almost of finite type. -/
theorem isSchemeAlmostFiniteType_point : (point k).IsSchemeAlmostFiniteType :=
  isSchemeAlmostFiniteType_of_isStronglyInitial (isStronglyInitial_ofAlgebraFunctor_ground k) rfl
    (FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_spec_etale k)

open TensorProduct in
/-- Products of smooth affine schemes are smooth and affine. -/
theorem IsSmoothAffine.prod (hX : IsSmoothAffine X) (hY : IsSmoothAffine Y) :
    IsSmoothAffine (Prestack.fibreProduct (toPoint X) (toPoint Y)) :=
  let ⟨A, _, _, hx, hxA⟩ := hX
  let ⟨B, _, _, hy, hyB⟩ := hY
  let ⟨z, hz, hzD⟩ := exists_isStronglyInitial_fibreProduct_toPoint inferInstance hx hxA hy hyB
  ⟨_, z, Algebra.Smooth.comp k A (A ⊗[k] B), hz, hzD⟩

/-- **Around the square of identities of the point** the only isomorphism is the identity. -/
theorem eq_id_of_isPushforwardTransformation
    {j : coherentSheaves (point k) ⟶ (indCohCat (point k)).obj}
    {jP : coherentSheaves (pointProduct k) ⟶ (indCohCat (pointProduct k)).obj}
    {F : indCohCat (pointProduct k) ⟶ indCohCat (point k)}
    {G : indCohCat (point k) ⟶ indCohCat (point k)} {α}
    (h : IsPushforwardTransformation (𝟙 _) (𝟙 _) j j j jP F.hom G.hom F.hom G.hom α) :
    TwoCells.twoCell (f := F ≫ G) (g := F ≫ G) α (isPushforwardTransformation_ends h).1
      (isPushforwardTransformation_ends h).2 = 𝟙 (F ≫ G) :=
  twoCell_eq_id_of_isPushforwardTransformation
    (fun Ψ hΨ => (isSmoothAffine_point.isDetected Ψ hΨ).1) h

open TensorProduct in
/-- **The square of identities of the point** has pushforwards of ind-coherent sheaves, and the only
isomorphism is the identity. -/
theorem exists_isomorphisms_pointSquare :
    ∃ j jP F G, (pointSquare (k := k) j jP F G).isomorphisms = {𝟙 (F ≫ G)} := by
  have hid : toPoint (point k) = 𝟙 (point k) := PointPrestackSanity.map_unique _ _
  have hY := isSmoothAffine_point (k := k)
  have hP := hid ▸ hY.prod hY
  have sP : (Prestack.fibreProduct (𝟙 (point k)) (𝟙 (point k))).IsSchemeAlmostFiniteType := by
    obtain ⟨_, hz, hA⟩ := exists_isStronglyInitial_fibreProduct_toPoint (X := point k)
      (U := point k) (A := CommAlgCat.of k k) (C := CommAlgCat.of k k)
      (inferInstanceAs (Module.Flat k k)) (isStronglyInitial_ofAlgebraFunctor_ground k) rfl
      (isStronglyInitial_ofAlgebraFunctor_ground k) rfl
    exact hid ▸ isSchemeAlmostFiniteType_of_isStronglyInitial hz hA
      (FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_spec_etale (k ⊗[k] k))
  obtain ⟨j, e⟩ := hY.exists_isIndExtension isSchemeAlmostFiniteType_point
  obtain ⟨jP, eP⟩ := hP.exists_isIndExtension sP
  obtain ⟨F, hF⟩ := hP.exists_isPushforwardOver hY (fibreProduct.fst _ _) eP.choose_spec
    e.choose_spec
  obtain ⟨G, hG⟩ := hY.exists_isPushforwardOver hY (𝟙 _) e.choose_spec e.choose_spec
  have hq := PointPrestackSanity.map_unique (fibreProduct.snd (𝟙 (point k)) (𝟙 (point k)))
    (fibreProduct.fst _ _) ▸ hF
  have hS : (pointSquare j jP F G).isomorphisms.Nonempty :=
    IndCohSquare.nonempty_isomorphisms_of_choose (S := pointSquare j jP F G) e e e eP
      (fun _ _ _ _ => hY.isDetected) ⟨hq, hG, hF, hG⟩
  refine ⟨j, jP, F, G, Set.eq_singleton_iff_unique_mem.2
    ⟨id_mem_isomorphisms_pointSquare hS, ?_⟩⟩
  rintro _ ⟨α, _, _, rfl, h⟩
  exact eq_id_of_isPushforwardTransformation h

/-- The affine space of dimension `n`. -/
abbrev affineSpace (k : Type u) [CommRing k] (n : ℕ) : Prestack k :=
  Spec (discreteVertex (CommAlgCat.of k (MvPolynomial (Fin n) k)))

omit [Algebra ℚ k] in
/-- Affine spaces are smooth and affine. -/
theorem isSmoothAffine_affineSpace (n : ℕ) : IsSmoothAffine (affineSpace k n) :=
  isSmoothAffine_spec (A := CommAlgCat.of k (MvPolynomial (Fin n) k)) ⟨inferInstance, inferInstance⟩

/-- Affine spaces are schemes almost of finite type. -/
theorem isSchemeAlmostFiniteType_affineSpace (n : ℕ) :
    (affineSpace k n).IsSchemeAlmostFiniteType :=
  isSchemeAlmostFiniteType_of_isStronglyInitial (AffineOpenPoints.isStronglyInitial_identityPoint _)
    (Spec.proj_identityPoint _) (Koszul.isLocallyAlmostOfFiniteType_spec_mvPolynomial k n)

/-- **Maps of affine spaces** have a pushforward of ind-coherent sheaves. -/
theorem exists_isIndCoherentPushforward_affineSpace {m n : ℕ}
    (f : affineSpace k m ⟶ affineSpace k n) : ∃ jX jY F, IsIndCoherentPushforward f jX jY F :=
  have h := isSmoothAffine_affineSpace (k := k)
  let ⟨jX, _, hX⟩ := (h m).exists_isIndExtension (isSchemeAlmostFiniteType_affineSpace m)
  let ⟨jY, _, hY⟩ := (h n).exists_isIndExtension (isSchemeAlmostFiniteType_affineSpace n)
  let ⟨F, hF⟩ := (h m).exists_isPushforwardOver (h n) f hX hY
  ⟨jX, jY, F.hom, _, _, hX, hY, hF⟩

/-- **Affine spaces**: the product of two affine spaces has pushforwards of ind-coherent sheaves,
and such an isomorphism. -/
theorem exists_indCohSquare_affineSpace (m n : ℕ) :
    ∃ S : IndCohSquare (toPoint (affineSpace k m)) (toPoint (affineSpace k n)),
      S.isomorphisms.Nonempty :=
  (isSmoothAffine_affineSpace n).exists_indCohSquare isSmoothAffine_point
    (isSmoothAffine_affineSpace m)
    ((isSmoothAffine_affineSpace m).prod (isSmoothAffine_affineSpace n))
    (isSchemeAlmostFiniteType_affineSpace n) isSchemeAlmostFiniteType_point
    (isSchemeAlmostFiniteType_affineSpace m) (isSchemeAlmostFiniteType_affineSpace_prod m n)

variable {A B : CommAlgCat.{u} k} (hA : Algebra.Smooth k A) (hB : Algebra.Smooth k B)

include hA hB in
/-- **Smooth affine schemes**: the pushforward of ind-coherent sheaves is that of quasi-coherent
sheaves, the right adjoint of pullback. -/
theorem ofQCoh_spec_iff {f : Spec (discreteVertex A) ⟶ Spec (discreteVertex B)}
    {F : qcohCat (Spec (discreteVertex A)) ⟶ qcohCat (Spec (discreteVertex B))} :
    IsIndCoherentPushforward.OfQCoh f F.hom ↔
      Nonempty (InfinityCat.Adjunction (qcohPullback f) F) :=
  ⟨fun h => nonempty_adjunction h.2.2, fun ⟨adj⟩ =>
    (isSmoothAffine_spec hA).ofQCoh (isSmoothAffine_spec hB) adj⟩

include hA hB in
/-- Every map between smooth affine schemes has a pushforward. -/
theorem exists_ofQCoh_spec (f : Spec (discreteVertex A) ⟶ Spec (discreteVertex B)) :
    ∃ F, IsIndCoherentPushforward.OfQCoh f F :=
  let ⟨F, ⟨adj⟩⟩ := (isSmoothAffine_spec hA).isPerfectStack.exists_pushforward
    (isSmoothAffine_spec hB).isPerfectStack f
  ⟨F.hom, (isSmoothAffine_spec hA).ofQCoh (isSmoothAffine_spec hB) adj⟩

end Smooth

/-- The spectrum of the rationals. -/
abbrev ratSpec : Prestack ℚ := Spec ((toAnimated ℚ).app _ (algebraVertex (groundSemifree ℚ)))

/-- The structure sheaf of a point is not sent to the zero sheaf along the identity. -/
theorem not_isPushforwardOver_zero :
    ¬ IsPushforwardOver (𝟙 ratSpec) (SSet.const (structureSheaf ratSpec) : (Δ[0] : SSet.{1}) ⟶ _)
      (SSet.const (zeroSheaf ratSpec)) (𝟙 _) := fun h => by
  obtain ⟨i⟩ := (isPushforwardOver_const_iff (G := 𝟙 _)
    (by rw [qcohPullback_id]; exact AdjunctionSanity.refl _) _ _).1 h
  exact (GroundSpectrum.isEmpty_retract_structureSheaf_zeroSheaf ℚ).false (Retract.ofIso i)

/-- A functor that does not preserve the initial object lies over no pushforward. -/
theorem not_isPushforwardOver_vertex_one (M : (QCoh ratSpec : SSet.{1}) _⦋0⦌) :
    ¬ IsPushforwardOver (𝟙 ratSpec) (SSet.const M : (Δ[0] : SSet.{1}) ⟶ _)
      (SSet.const M : (Δ[1] : SSet.{1}) ⟶ _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
  fun ⟨_, _, h, _⟩ => FoundationsSanity.not_preservesSmallColimits_vertex_one h.1

/-- A functor that is not left t-exact lies over no pushforward: where all abelian groups are
connective, zero is not coconnective, being a suspension of `ℤ`. -/
theorem not_isPushforwardOver_abelian :
    ¬ IsPushforwardOver (𝟙 ratSpec) (SSet.const (structureSheaf ratSpec) : (Δ[0] : SSet.{1}) ⟶ _)
      (SSet.const (structureSheaf ratSpec) : nerve NerveSquare.AbCat ⟶ _)
      (SSet.const (nerveEquiv.symm NerveSquare.zeroObj)) := fun ⟨_, _, h, _⟩ => by
  have h₀ := (congrArg (· ∈ rightOrthogonal _ _) (SSet.const_app_vertex _ _)).mp
    (h.2 _ (mem_rightOrthogonal_stdSimplex _ (stdSimplex.obj₀Equiv.symm 0)))
  exact TStructureSanity.zero_notMem_rightOrthogonal fun x _ => h₀ x
    ((congrArg (· ∈ connectiveSheaves ratSpec) (SSet.const_app_vertex _ x)).mpr
      fun y a n hn => homologyVanishes_structureSheaf_of_neg _ y hn a)

/-- On the spectrum of the rationals the ind-coherent sheaves are the quasi-coherent ones. -/
theorem isIndExtension_point : IsIndExtension (coherentSheavesIncl ratSpec) (𝟙 _) :=
  ⟨GroundSpectrum.isIndCompletion_coherentSheavesIncl ℚ,
    FilteredExtensionSanity.preservesFilteredColimits_id _,
    EquivalenceSanity.areNaturallyEquivalent_refl _⟩

/-- The zero functor does not extend the inclusion of the coherent sheaves. -/
theorem not_isIndExtension_zero :
    ¬ IsIndExtension (coherentSheavesIncl ratSpec) (SSet.const (zeroSheaf ratSpec)) := fun h => by
  have := quasicategory_qcoh ratSpec
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h.2.2
    ⟨structureSheaf ratSpec,
      (vertex_mem_fullSubcomplex_iff _).2 (GroundSpectrum.structureSheaf_mem_coherentObjects ℚ)⟩
  exact (GroundSpectrum.isEmpty_retract_structureSheaf_zeroSheaf ℚ).false (Retract.ofIso i.symm)

/-- The coherent sheaves do not generate the product of the quasi-coherent ones with an interval. -/
theorem not_isIndExtension_interval :
    ¬ IsIndExtension (lift (coherentSheavesIncl ratSpec)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : _ ⟶ (Δ[1] : SSet.{1}))) (fst _ _) := fun h => by
  have := quasicategory_qcoh ratSpec
  have := ChainColimit.quasicategory_stdSimplex.{1} 1
  obtain ⟨-, -, -, -, -, hgen⟩ := h.1
  have key := hgen (fun x => stdSimplex.obj₀Equiv x.2 ≤ 0) (fun a => le_of_eq ?_)
    (fun K hK p c _ hc hp => ?_) (zeroSheaf ratSpec, stdSimplex.obj₀Equiv.symm 1)
  · exact absurd ((Equiv.apply_symm_apply stdSimplex.obj₀Equiv.{1} (1 : Fin 2)).symm.trans_le key)
      (by decide)
  · exact Equiv.apply_symm_apply _ _
  · obtain ⟨c', h₁, -, h₃⟩ := SatakeTheory.preservesSmallColimits_snd.{0} K hK p c hc
    exact (congrArg (fun x => stdSimplex.obj₀Equiv x ≤ 0) h₁).mp
      (((ChainColimit.isColimitCocone_iff_isLUB _ c').1 h₃).2 (by rintro _ ⟨k, rfl⟩; exact hp k))

/-- The pushforwards of ind-coherent sheaves along `f` lie over those of quasi-coherent sheaves. -/
def PushforwardsLieOver (f : X ⟶ Y) : Prop :=
  ∀ jX jY F, IsIndCoherentPushforward f jX jY F → ∃ ΨX ΨY, IsPushforwardOver f ΨX ΨY F

/-- A pushforward of ind-coherent sheaves lies over one of quasi-coherent sheaves, and the three
functors above lie over none. -/
theorem not_isPushforwardOver_and_exists (M : (QCoh ratSpec : SSet.{1}) _⦋0⦌) :
    ¬ IsPushforwardOver (𝟙 ratSpec) (SSet.const (structureSheaf ratSpec) : (Δ[0] : SSet.{1}) ⟶ _)
        (SSet.const (zeroSheaf ratSpec)) (𝟙 _) ∧
      ¬ IsPushforwardOver (𝟙 ratSpec) (SSet.const M : (Δ[0] : SSet.{1}) ⟶ _)
        (SSet.const M : (Δ[1] : SSet.{1}) ⟶ _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ∧
      ¬ IsPushforwardOver (𝟙 ratSpec)
        (SSet.const (structureSheaf ratSpec) : (Δ[0] : SSet.{1}) ⟶ _)
        (SSet.const (structureSheaf ratSpec) : nerve NerveSquare.AbCat ⟶ _)
        (SSet.const (nerveEquiv.symm NerveSquare.zeroObj)) ∧
      PushforwardsLieOver (𝟙 ratSpec) :=
  ⟨not_isPushforwardOver_zero, not_isPushforwardOver_vertex_one M, not_isPushforwardOver_abelian,
    fun _ _ _ ⟨ΨX, ΨY, _, _, h⟩ => ⟨ΨX, ΨY, h⟩⟩

/-- Ind-coherent sheaves have a pushforward only through an ind-extension `Ψ` of the inclusion of
the coherent sheaves, and the two functors above are none. -/
theorem not_isIndExtension_and_exists :
    ¬ IsIndExtension (coherentSheavesIncl ratSpec) (SSet.const (zeroSheaf ratSpec)) ∧
      ¬ IsIndExtension (lift (coherentSheavesIncl ratSpec)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : _ ⟶ (Δ[1] : SSet.{1}))) (fst _ _) ∧
      ∀ jX jY F, IsIndCoherentPushforward (𝟙 ratSpec) jX jY F →
        (∃ Ψ, IsIndExtension jX Ψ) ∧ ∃ Ψ, IsIndExtension jY Ψ :=
  ⟨not_isIndExtension_zero, not_isIndExtension_interval,
    fun _ _ _ ⟨ΨX, ΨY, hX, hY, _⟩ => ⟨⟨ΨX, hX⟩, ΨY, hY⟩⟩

/-- No constant functor is the pushforward along the identity of the spectrum of the rationals: it
would send the structure sheaf and the zero sheaf to isomorphic sheaves. -/
theorem not_isIndCoherentPushforward_const
    {jX jY : coherentSheaves ratSpec ⟶ (indCoherentSheaves ratSpec : SSet.{1})}
    (z : (indCoherentSheaves ratSpec : SSet.{1}) _⦋0⦌) :
    ¬ IsIndCoherentPushforward (𝟙 ratSpec) jX jY (SSet.const z) := fun h => by
  obtain ⟨Ψ, -, hΨ⟩ := exists_nonempty_iso_of_coherent h (G := 𝟙 _)
    (by rw [qcohPullback_id]; exact AdjunctionSanity.refl _)
  obtain ⟨i⟩ := hΨ ⟨structureSheaf ratSpec,
    (vertex_mem_fullSubcomplex_iff _).2 (GroundSpectrum.structureSheaf_mem_coherentObjects ℚ)⟩
  obtain ⟨i'⟩ := hΨ (GroundSpectrum.zeroCoherent ratSpec)
  rw [SSet.const_app_vertex] at i i'
  exact (GroundSpectrum.isEmpty_retract_structureSheaf_zeroSheaf ℚ).false
    (Retract.ofIso (i ≪≫ i'.symm))

/-- The product of the spectrum of the rationals with itself over itself. -/
abbrev ratProduct : Prestack ℚ := Prestack.fibreProduct (𝟙 ratSpec) (𝟙 ratSpec)

/-- So no transformation is accepted around the square of identities when the functor along the
identity in it is constant. -/
theorem not_isPushforwardTransformation_const
    {jX jY jY' : coherentSheaves ratSpec ⟶ (indCoherentSheaves ratSpec : SSet.{1})}
    {jP : coherentSheaves ratProduct ⟶ (indCoherentSheaves ratProduct : SSet.{1})}
    {Fq Fp : (indCoherentSheaves ratProduct : SSet.{1}) ⟶ (indCoherentSheaves ratSpec : SSet.{1})}
    {Fg} (z : (indCoherentSheaves ratSpec : SSet.{1}) _⦋0⦌)
    (α : (indCoherentSheaves ratProduct : SSet.{1}) ⊗ Δ[1] ⟶ _) :
    ¬ IsPushforwardTransformation (𝟙 ratSpec) (𝟙 ratSpec) jX jY jY' jP Fq (SSet.const z) Fp Fg α :=
  fun h => not_isIndCoherentPushforward_const z h.1.2.1

/-- There is no isomorphism around such a square. -/
theorem isomorphisms_eq_empty_of_const (S : IndCohSquare (𝟙 ratSpec) (𝟙 ratSpec)) {z}
    (h : S.Ff.hom = SSet.const z) : S.isomorphisms = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, hα⟩ =>
    not_isIndCoherentPushforward_const z (h ▸ hα.1.2.1)

end DerivedGeometry.IndCoherentPushforwardSanity

end
