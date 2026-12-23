import Canon.AlgebraicTopology.Spectrum.Symmetric.Sequence
import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Yoneda

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.SymmetricSpectrum

/-- The evaluation functor `Evₙ : Sp^Σ → S∗`, `X ↦ Xₙ` pointed at its basepoint, `f ↦ fₙ`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.2.5 (evaluation functor Ev_n on SpΣ).
Catalogue: ht-def-evaluation-functor-2. -/
def ev (n : ℕ) : SymmetricSpectrum.{u} ⥤ PointedSSet.{u} where
  obj X := Under.mk (X.base n)
  map f := Under.homMk (f.app n) (f.base n)
  map_id _ := Under.UnderMorphism.ext rfl
  map_comp _ _ := Under.UnderMorphism.ext rfl

/-- The forgetful functor `Sp^Σ → S∗^Σ`, `n ↦ Xₙ` (pointed), `e : m ≃ n` acting as `e ∈ Σₘ`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.2.5 (functor S⊗(−)).
Catalogue: ht-def-free-s-module-functor. -/
def toSymmetricSequence : SymmetricSpectrum.{u} ⥤ SymmetricSequence PointedSSet.{u} where
  obj X :=
    { obj a := Under.mk (X.base a.len)
      map {a b} e := Under.homMk ((X.act a.len (Equiv.trans (e : Fin a.len ≃ Fin b.len)
          (finCongr (Fin.equiv_iff_eq.mp ⟨e⟩ : a.len = b.len).symm))).hom ≫
            eqToHom (congrArg X.X (Fin.equiv_iff_eq.mp ⟨e⟩ : a.len = b.len))) (by
        obtain ⟨a⟩ := a
        obtain ⟨b⟩ := b
        obtain rfl : a = b := Fin.equiv_iff_eq.mp ⟨e⟩
        simpa only [Under.mk_hom, eqToHom_refl, Category.comp_id] using X.act_base a _)
      map_id a := by
        refine Under.UnderMorphism.ext ?_
        simp only [Under.homMk_right, Under.id_right, eqToHom_refl, Category.comp_id,
          finCongr_refl, Equiv.trans_refl]
        exact congrArg Iso.hom (map_one (X.act a.len))
      map_comp {a b c} e f := by
        obtain ⟨a⟩ := a
        obtain ⟨b⟩ := b
        obtain ⟨c⟩ := c
        obtain rfl : a = b := Fin.equiv_iff_eq.mp ⟨e⟩
        obtain rfl : a = c := Fin.equiv_iff_eq.mp ⟨f⟩
        refine Under.UnderMorphism.ext ?_
        simp only [Under.homMk_right, Under.comp_right, eqToHom_refl, Category.comp_id,
          finCongr_refl, Equiv.trans_refl]
        exact congrArg Iso.hom
          (map_mul (X.act a) (show Equiv.Perm (Fin a) from f) (show Equiv.Perm (Fin a) from e)) }
  map {X Y} g :=
    { app a := Under.homMk (g.app a.len) (g.base a.len)
      naturality {a b} e := by
        obtain ⟨a⟩ := a
        obtain ⟨b⟩ := b
        obtain rfl : a = b := Fin.equiv_iff_eq.mp ⟨e⟩
        refine Under.UnderMorphism.ext ?_
        simp only [Under.homMk_right, Under.comp_right, eqToHom_refl, Category.comp_id,
          finCongr_refl, Equiv.trans_refl]
        exact g.act a e }
  map_id _ := NatTrans.ext (funext fun _ => Under.UnderMorphism.ext rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => Under.UnderMorphism.ext rfl)

/-- The free `S`-module functor `S ⊗ (−) : S∗^Σ → Sp^Σ`, left adjoint to `toSymmetricSequence`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.2.5 (functor S⊗(−)).
Catalogue: ht-def-free-s-module-functor. -/
noncomputable def freeSModule [toSymmetricSequence.{u}.IsRightAdjoint] :
    SymmetricSequence PointedSSet.{u} ⥤ SymmetricSpectrum.{u} :=
  toSymmetricSequence.leftAdjoint

/-- The free functor `Fₙ = S ⊗ Gₙ : S∗ → Sp^Σ`, `K ↦` the free `S`-module on `Gₙ K`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.2.5 (free functor F_n); amplified in
the paragraph following it.
Catalogue: ht-def-free-symmetric-spectrum-functor. -/
noncomputable def free (n : ℕ) [toSymmetricSequence.{u}.IsRightAdjoint] :
    PointedSSet.{u} ⥤ SymmetricSpectrum.{u} :=
  SymmetricSequence.free PointedSSet.{u} n ⋙ freeSModule

/-- The sphere symmetric sequence `S = (S⁰, S¹, …)`, the underlying sequence of `sphereSpectrum`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §2.2, unnumbered, p. 14, prose (construction
preceding Proposition 2.2.1).
Catalogue: ht-con-the-sphere-symmetric-sequence-is-a-monoid-under-smash-produc. -/
noncomputable def sphereSequence : SymmetricSequence PointedSSet.{u} :=
  toSymmetricSequence.obj sphereSpectrum

/-- The `Σₚ × Σ_q`-equivariant concatenations `m_{p,q} : Sᵖ ∧ S^q → S^{p+q}`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §2.2, unnumbered, p. 14, prose (construction
preceding Proposition 2.2.1).
Catalogue: ht-con-the-sphere-symmetric-sequence-is-a-monoid-under-smash-produc. -/
noncomputable def sphereMulExternal :
    SymmetricSequence.externalSmash.obj (sphereSequence.{u}, sphereSequence.{u}) ⟶
      tensor PermutationCategory ⋙ sphereSequence.{u} where
  app P := Under.homMk (pushout.desc (sphereLevelμ P.1.len P.2.len _ rfl)
      (sphereSpectrum.{u}.base (P.1.len + P.2.len)) (by
        apply coprod.hom_ext
        · have h := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_base_right P.1.len P.2.len _ rfl
          exact (coprod.inl_desc_assoc _ _ _).trans ((lift_whiskerLeft_assoc _ _ _ _).symm.trans
            ((whisker_eq _ h).trans ((comp_toUnit_assoc _ _).trans (comp_toUnit_assoc _ _).symm)))
        · have h := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_base_left P.1.len P.2.len _ rfl
          exact (coprod.inr_desc_assoc _ _ _).trans ((lift_whiskerRight_assoc _ _ _ _).symm.trans
            ((whisker_eq _ h).trans ((comp_toUnit_assoc _ _).trans (comp_toUnit_assoc _ _).symm)))))
      (pushout.inr_desc _ _ _)
  naturality := by
    rintro ⟨⟨p⟩, ⟨q⟩⟩ ⟨⟨p'⟩, ⟨q'⟩⟩ ⟨e, f⟩
    obtain rfl : p = p' := Fin.equiv_iff_eq.mp ⟨e⟩
    obtain rfl : q = q' := Fin.equiv_iff_eq.mp ⟨f⟩
    have key : ((sphereSequence.{u}.map e).right ⊗ₘ (sphereSequence.{u}.map f).right) ≫
        sphereLevelμ p q (p + q) rfl = sphereLevelμ p q (p + q) rfl ≫
          (sphereSequence.{u}.map
            (e ⊗ₘ f : (⟨p + q⟩ : PermutationCategory) ⟶ ⟨p + q⟩)).right := by
      simp only [sphereSequence, toSymmetricSequence, Under.homMk_right, eqToHom_refl,
        Category.comp_id, finCongr_refl, Equiv.trans_refl]
      exact SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_equivariant p q _ rfl e f
    refine Under.UnderMorphism.ext (pushout.hom_ext ?_
      ((Under.w (f := (SymmetricSequence.externalSmash.obj (sphereSequence.{u},
        sphereSequence.{u})).obj (⟨p⟩, ⟨q⟩)) _).trans (Under.w (f :=
          (SymmetricSequence.externalSmash.obj (sphereSequence.{u}, sphereSequence.{u})).obj
            (⟨p⟩, ⟨q⟩)) _).symm))
    exact (pushout.inl_desc_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((whisker_eq _ (pushout.inl_desc _ _ _)).trans
        (key.trans (pushout.inl_desc_assoc _ _ _ _).symm)))

/-- The multiplication `m : S ⊗ S → S` of the sphere monoid, induced by the `m_{p,q}`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §2.2, unnumbered, p. 14, prose (construction
preceding Proposition 2.2.1).
Catalogue: ht-con-the-sphere-symmetric-sequence-is-a-monoid-under-smash-produc. -/
noncomputable def sphereMul :
    SymmetricSequence.dayConvolution.obj (sphereSequence.{u}, sphereSequence.{u}) ⟶
      sphereSequence.{u} :=
  Functor.descOfIsLeftKanExtension _ ((tensor _).lanUnit.app
    (SymmetricSequence.externalSmash.obj (sphereSequence, sphereSequence))) _ sphereMulExternal

/-- The unit `G₀(S⁰) → S` of the sphere monoid, the adjoint of the identity `S⁰ → Ev₀ S = S⁰`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §2.2, unnumbered, p. 14, prose (construction
preceding Proposition 2.2.1).
Catalogue: ht-con-the-sphere-symmetric-sequence-is-a-monoid-under-smash-produc. -/
noncomputable def sphereUnit :
    (SymmetricSequence.free PointedSSet.{u} 0).obj
      ((SymmetricSequence.eval PointedSSet.{u} 0).obj sphereSequence) ⟶ sphereSequence.{u} :=
  ((evaluationAdjunctionRight PointedSSet.{u} (⟨0⟩ : PermutationCategory)).homEquiv _ _).symm
    (𝟙 _)

/-- The bimorphism `f ∘ b = {f_{p+q} ∘ b_{p,q}} : (X, Y) → Z'` for `b : (X, Y) → Z`, `f : Z → Z'`.
See more: Schwede, Symmetric spectra, §5.1(A), eq. (5.2).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.2.3.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
def Bimorphism.comp {X Y Z Z' : SymmetricSpectrum.{u}} (b : Bimorphism X Y Z) (f : Z ⟶ Z') :
    Bimorphism X Y Z' where
  b p q k h := b.b p q k h ≫ f.app k
  base_left p q k h := by simpa only [Category.assoc, f.base] using b.base_left p q k h =≫ f.app k
  base_right p q k h := by
    simpa only [Category.assoc, f.base] using b.base_right p q k h =≫ f.app k
  equivariant p q k h γ τ := by
    simpa only [Category.assoc, f.act] using b.equivariant p q k h γ τ =≫ f.app k
  σ_right p q := by
    simpa only [comp_whiskerRight, Category.assoc, ← f.σ] using b.σ_right p q =≫ f.app _
  σ_left p q := by
    simpa only [comp_whiskerRight, Category.assoc, ← f.σ, f.act] using b.σ_left p q =≫ f.app _

/-- The functor `Bimor((X, Y), −) : Sp^Σ → Set`, `Z ↦ {bimorphisms (X, Y) → Z}`, acting on
`f : Z → Z'` by `b ↦ f ∘ b = {f_{p+q} ∘ b_{p,q}}` (`Bimorphism.comp`).
Regime: the source has symmetric spectra of pointed spaces or of simplicial sets; here symmetric
spectra of simplicial sets only. Not claimed: the context of spaces.
See more: Schwede, Symmetric spectra, §5.1(A), eq. (5.2).
See more: Schwede, Symmetric spectra, §5.1(A), p. 81, prose (the definition of a bimorphism, above
diagram (5.1)).
See more: Schwede, Symmetric spectra, §5.1(B), p. 82, prose (representability of Bimor((X, Y), −)).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.2.3.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
def bimorphisms (X Y : SymmetricSpectrum.{u}) : SymmetricSpectrum.{u} ⥤ Type u where
  obj Z := Bimorphism X Y Z
  map f := TypeCat.ofHom fun b => b.comp f
  map_id _ := ConcreteCategory.hom_ext _ _ fun b => by
    cases b
    simp only [TypeCat.ofHom_apply, types_id_apply, Bimorphism.comp]
    congr 1
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun b => by
    cases b
    simp only [TypeCat.ofHom_apply, types_comp_apply, Bimorphism.comp]
    congr 1

/-- The smash product `X ∧ Y`: a chosen corepresenting object of `Bimor((X, Y), −)`, available
only under the instance hypothesis `(bimorphisms X Y).IsCorepresentable`. The universal bimorphism
`i` is `smashBimorphism X Y`, and (5.2) is the bijection `f ↦ (smashBimorphism X Y).comp f`,
`Sp^Σ(X ∧ Y, Z) ≅ Bimor((X, Y), Z)`. Symmetric spectra of simplicial sets only.
Not claimed: that the instance holds for all `X`, `Y`; the levelwise coequalizer of construction
(C); the context of spaces.
See more: Schwede, Symmetric spectra, §5.1(A), eq. (5.2).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.2.3.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
noncomputable def smash (X Y : SymmetricSpectrum.{u}) [(bimorphisms X Y).IsCorepresentable] :
    SymmetricSpectrum.{u} :=
  (bimorphisms X Y).coreprX

/-- The universal bimorphism `i : (X, Y) → X ∧ Y`: the universal element of the chosen
corepresentation `smash X Y` of `Bimor((X, Y), −)`, so that `f ↦ i.comp f` is the bijection (5.2).
Only under the instance hypothesis `(bimorphisms X Y).IsCorepresentable`; symmetric spectra of
simplicial sets only. The pair (smash X Y, smashBimorphism X Y) is a chosen corepresentation, not
the coequalizer construction (C).
Not claimed: that the instance holds for all `X`, `Y`; the levelwise coequalizer of construction
(C); the context of spaces.
See more: Schwede, Symmetric spectra, §5.1(A), eq. (5.2).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.2.3.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
noncomputable def smashBimorphism (X Y : SymmetricSpectrum.{u})
    [(bimorphisms X Y).IsCorepresentable] : (bimorphisms X Y).obj (smash X Y) :=
  (bimorphisms X Y).coreprx

end SSet.SymmetricSpectrum
