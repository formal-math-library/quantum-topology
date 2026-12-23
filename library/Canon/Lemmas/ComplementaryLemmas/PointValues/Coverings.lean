import Canon.Lemmas.ComplementaryLemmas.PointValues.FrameChanges
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.MainEquivalence.Covectors.FormBaseChange

/-!
# Nilpotent covectors after a covering of the base

A bundle on a curve over an algebra `A` need not have a frame on the disc at a point, but it has one
over a faithfully flat algebra over `A`. A covector is nilpotent at the point if it is there, in one
frame.

## Main results

* `ComplementaryLemmas.exists_hom_discFrame`: frames after a covering.
* `ComplementaryLemmas.isNilpotentAt_of_faithfullyFlat`: nilpotency may be tested after a covering.
* `ComplementaryLemmas.isNilpotentAt_iff`: it may be tested in one frame.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LaurentSeries Opposite SatakeTheory.MainEquivalence TensorProduct
open DerivedGeometry.ClassicalPrestack (Covector)
open SatakeTheory.CoarseFunctor (existsUnique_isMap_bunStack isMap_of_comp)
open scoped LaurentSeries PowerSeries

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {E E' E₁ : BunPoint X (hopfGroup k H)}

/-- The image of a frame under a map of bundles. -/
theorem exists_discFrame_of_hom (r : DiscFrame ht E) (u : E ⟶ E') :
    ∃ r' : DiscFrame ht E', r'.hom ≫ u.torsor.hom = discOverMap u.map ≫ r.hom := by
  have h : (discOverMap u.map ≫ r.hom) ≫ E.torsor.proj =
      discMapOver ht E'.algebra ≫ X ◁ (algSpec (.of k)).map u.map.op := by
    rw [Category.assoc, r.hom_proj]
    exact discOverMap_discMapOver ht u.map
  exact ⟨⟨u.torsor.isPullback.lift _ _ h, u.torsor.isPullback.lift_snd _ _ _⟩,
    u.torsor.isPullback.lift_fst _ _ _⟩

/-- **Every bundle has a frame on the disc after a covering of its base.** -/
theorem exists_hom_discFrame [Algebra.Smooth k H] (ht : IsUniformizerAt x t)
    (E : BunPoint X (hopfGroup k H)) : ∃ (E₁ : BunPoint X (hopfGroup k H)) (u : E ⟶ E₁),
      u.map.hom.toRingHom.FaithfullyFlat ∧ Nonempty (DiscFrame ht E₁) := by
  let c (A : CommAlgCat.{u} k) := discCentre k A ≫ discMapOver ht A
  have hc {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
      c B ≫ X ◁ (algSpec (.of k)).map φ.op = algHomEquivSpec φ.hom ≫ c A := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (discOverMap_discMapOver ht φ).symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (discCentre_naturality φ)).trans
      (Category.assoc _ _ _))
  -- the functions on the bundle at the centre of the disc
  obtain ⟨B, _, _, _, _, ρ, hρ, e, he⟩ :=
    SchemeTorsor.exists_isModel (H := H) (S := E.algebra) (E.torsor.pullback (c E.algebra))
  let φ : E.algebra ⟶ .of k B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k E.algebra B)
  let u : E ⟶ ⟨.of k B, E.torsor.pullback (X ◁ (algSpec (.of k)).map φ.op)⟩ :=
    { map := φ, torsor := .ofPullback _ _ }
  have hs : (e.inv ≫ E.torsor.pullbackFst (c E.algebra)) ≫ E.torsor.proj =
      c (.of k B) ≫ X ◁ (algSpec (.of k)).map φ.op :=
    (Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) (E.torsor.pullbackFst_proj _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c E.algebra) he.inv_proj).trans
        (hc φ).symm)))
  obtain ⟨s, hs, -⟩ := SchemeTorsor.exists_disc_point _ (discMapOver ht B)
    (u.torsor.isPullback.lift_snd _ _ hs)
  refine ⟨_, u, ?_, ⟨⟨s, hs⟩⟩⟩
  exact RingHom.faithfullyFlat_algebraMap_iff.2 he.isTorsor.faithfullyFlat

/-- Two maps of bundles, one of them over a covering of the base, have a common continuation. -/
theorem exists_comp_eq (u : E ⟶ E₁) (hu : u.map.hom.toRingHom.FaithfullyFlat) (v : E ⟶ E') :
    ∃ (F : BunPoint X (hopfGroup k H)) (a : E' ⟶ F) (b : E₁ ⟶ F),
      u ≫ b = v ≫ a ∧ Function.Injective a.map.hom := by
  let := u.map.hom.toRingHom.toAlgebra
  let := v.map.hom.toRingHom.toAlgebra
  have : Module.FaithfullyFlat E.algebra E₁.algebra := hu
  have : IsScalarTower k E.algebra E₁.algebra := .of_algebraMap_eq fun c =>
    (u.map.hom.commutes c).symm
  have : IsScalarTower k E.algebra E'.algebra := .of_algebraMap_eq fun c =>
    (v.map.hom.commutes c).symm
  let i : E₁.algebra →ₐ[k] E₁.algebra ⊗[E.algebra] E'.algebra :=
    Algebra.TensorProduct.includeLeft
  let j : E'.algebra →ₐ[k] E₁.algebra ⊗[E.algebra] E'.algebra :=
    Algebra.TensorProduct.includeRight.restrictScalars k
  let a : E' ⟶ ⟨.of k (E₁.algebra ⊗[E.algebra] E'.algebra),
      E'.torsor.pullback (X ◁ (algSpec (.of k)).map (CommAlgCat.ofHom j).op)⟩ :=
    { map := CommAlgCat.ofHom j, torsor := .ofPullback _ _ }
  have hij : v.map ≫ CommAlgCat.ofHom j = u.map ≫ CommAlgCat.ofHom i :=
    CommAlgCat.hom_ext (AlgHom.ext fun z =>
      (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := E₁.algebra) (B := E'.algebra) z).symm)
  obtain ⟨b, -, hb⟩ :=
    (bunStack X (hopfGroup k H)).exists_factor u (v ≫ a) (CommAlgCat.ofHom i) hij
  exact ⟨_, a, b, hb, Module.FaithfullyFlat.tensorProduct_mk_injective _⟩

/-- Nilpotent coadjoint vectors stay nilpotent over larger algebras. -/
theorem isNilpotentCoadjoint_rTensor [Algebra.FiniteType k H] {A B : Type*} [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
    {s : A ⊗[k] Module.Dual k (PointDerivation k H)}
    (h : IsNilpotentCoadjoint s) : IsNilpotentCoadjoint (φ.toLinearMap.rTensor _ s) :=
  fun n hn f hf hinv => by
    rw [lift_eq_of_forall φ (L := coadjointValue s)
      (fun v => by rw [coadjointValue_rTensor_eq_comp]; rfl), h n hn f hf hinv, map_zero]

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H]

/-- The value of the image of a covector is the image of its value. -/
theorem coadjointValue_of_isMap {u : E ⟶ E'} {r : DiscFrame ht E} {r' : DiscFrame ht E'}
    (h : r'.hom ≫ u.torsor.hom = discOverMap u.map ≫ r.hom)
    {ξ : Covector (X := bunStack X (hopfGroup k H)) E}
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) E'} (hξ : ξ.IsMap u ξ')
    {s : E.algebra ⊗[k] Module.Dual k (PointDerivation k H)} (hs : ∀ v, coadjointValue s v =
      loopForm r ξ (pole (tangentBaseChange (Algebra.ofId k E.algebra) (toTangent v)))) (v) :
    coadjointValue (u.map.hom.toLinearMap.rTensor _ s) v =
      loopForm r' ξ' (pole (tangentBaseChange (Algebra.ofId k E'.algebra) (toTangent v))) := by
  have h₀ : u.map.hom.comp (Algebra.ofId k E.algebra) = Algebra.ofId k E'.algebra :=
    Subsingleton.elim _ _
  rw [coadjointValue_rTensor_eq_comp, ← h₀, ← tangentBaseChange_comp, ← tangentBaseChange_pole]
  exact (congrArg u.map.hom (hs v)).trans (loopForm_of_isMap_of_frame h hξ _).symm

variable [CharZero k] [Algebra.Smooth k H] {μ : H →ₗ[k] k}
  (hμ : RightComodule.IsNormalizedIntegral μ) {ξ : Covector (X := bunStack X (hopfGroup k H)) E}

include hμ

/-- **A covector is nilpotent if it is after a covering of the base, in one frame.** -/
theorem isNilpotentAt_of_faithfullyFlat {u : E ⟶ E₁} (hu : u.map.hom.toRingHom.FaithfullyFlat)
    {ξ₁ : Covector (X := bunStack X (hopfGroup k H)) E₁} (h₁ : ξ.IsMap u ξ₁) {r₁ : DiscFrame ht E₁}
    {s₁ : E₁.algebra ⊗[k] Module.Dual k (PointDerivation k H)} (hs₁ : ∀ v, coadjointValue s₁ v =
      loopForm r₁ ξ₁ (pole (tangentBaseChange (Algebra.ofId k E₁.algebra) (toTangent v))))
    (h : IsNilpotentCoadjoint s₁) : IsNilpotentAt ht ξ := by
  intro E' v ξ' hv r s hs
  obtain ⟨F, a, b, hab, ha⟩ := exists_comp_eq u hu v
  obtain ⟨ζ, hζ, -⟩ := existsUnique_isMap_bunStack hμ ξ' a
  obtain ⟨r₂, hr₂⟩ := exists_discFrame_of_hom r a
  obtain ⟨r₃, hr₃⟩ := exists_discFrame_of_hom r₁ b
  exact .of_injective ha (isNilpotentCoadjoint_of_frame
    (coadjointValue_of_isMap hr₃ (isMap_of_comp hμ h₁ hab (hv.comp hζ)) hs₁)
    (coadjointValue_of_isMap hr₂ hζ hs) (isNilpotentCoadjoint_rTensor b.map.hom h))

/-- **A covector of a bundle with a frame is nilpotent** if its value in the frame is. -/
theorem isNilpotentAt_iff (r : DiscFrame ht E)
    {s : E.algebra ⊗[k] Module.Dual k (PointDerivation k H)} (hs : ∀ v, coadjointValue s v =
      loopForm r ξ (pole (tangentBaseChange (Algebra.ofId k E.algebra) (toTangent v)))) :
    IsNilpotentAt ht ξ ↔ IsNilpotentCoadjoint s :=
  ⟨fun h => h (𝟙 E) ξ ξ.isMap_id r s hs, isNilpotentAt_of_faithfullyFlat hμ (u := 𝟙 E)
    (.of_bijective Function.bijective_id) ξ.isMap_id hs⟩

end ComplementaryLemmas
