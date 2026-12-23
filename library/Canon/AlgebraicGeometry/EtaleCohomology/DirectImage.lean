import Canon.AlgebraicGeometry.EtaleCohomology.StrictlyLocal
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import Mathlib.CategoryTheory.Sites.ConstantSheaf

universe u v' u'

open CategoryTheory Limits Opposite TopologicalSpace

set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

variable {X Y Z U : Scheme.{u}} (A : Type u') [Category.{v'} A]

/-- Base change `U ↦ U ×_X Y` of étale `X`-schemes along `π : Y ⟶ X`.
Original citation: Milne, Lectures on Étale Cohomology, p. 58.
See more: Stacks Project, Tag 03PW.
Catalogue: nt-def-direct-image-pushforward-presheaf. -/
noncomputable abbrev Hom.etaleBaseChange (π : Y ⟶ X) : X.Etale ⥤ Y.Etale :=
  MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ π

/-- An étale `j : U ⟶ X` sends an étale `U`-scheme `W` to the étale `X`-scheme `W → U → X`.
Original citation: Milne, Lectures on Étale Cohomology, p. 62.
See more: Stacks Project, Tags 03S3 and 0F4K; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Proposition 5.4.
Catalogue: nt-def-extension-by-zero. -/
abbrev Hom.etaleCompose (j : U ⟶ X) [Etale j] : U.Etale ⥤ X.Etale :=
  MorphismProperty.Over.map ⊤ (inferInstance : AlgebraicGeometry.Etale j)

/-- The *direct image* `π_* P` of a presheaf on `Y_et`: `(π_* P)(U) = P(U ×_X Y)`.
Original citation: Milne, Lectures on Étale Cohomology, p. 58.
See more: Stacks Project, Tag 03PW.
Catalogue: nt-def-direct-image-pushforward-presheaf. -/
noncomputable def Hom.etaleDirectImage (π : Y ⟶ X) : (Y.Etaleᵒᵖ ⥤ A) ⥤ (X.Etaleᵒᵖ ⥤ A) :=
  (Functor.whiskeringLeft _ _ A).obj π.etaleBaseChange.op

/-- The *inverse image presheaf* `P'` on `Y_et` of a presheaf `P` on `X_et`: `P'(V)` is the
colimit of `P(U)` over the squares `V → U` over `π`, the left Kan extension along base change.
Original citation: Milne, Lectures on Étale Cohomology, p. 60.
See more: Stacks Project, Tags 03Q0 and 04I3.
Catalogue: nt-con-inverse-image-presheaf. -/
noncomputable def Hom.etaleInverseImagePresheaf (π : Y ⟶ X)
    [∀ P : X.Etaleᵒᵖ ⥤ A, π.etaleBaseChange.op.HasLeftKanExtension P] :
    (X.Etaleᵒᵖ ⥤ A) ⥤ (Y.Etaleᵒᵖ ⥤ A) :=
  π.etaleBaseChange.op.lan

/-- The *inverse image sheaf* `π^* F = a(F')`, the sheafification of the inverse image presheaf.
Original citation: Milne, Lectures on Étale Cohomology, p. 60.
See more: Stacks Project, Tags 03Q0 and 04I3.
Catalogue: nt-con-inverse-image-pullback-sheaf. -/
noncomputable def Hom.etaleInverseImage (π : Y ⟶ X) [HasWeakSheafify (smallEtaleTopology Y) A]
    [∀ P : X.Etaleᵒᵖ ⥤ A, π.etaleBaseChange.op.HasLeftKanExtension P] :
    Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology Y) A :=
  sheafToPresheaf _ A ⋙ π.etaleInverseImagePresheaf A ⋙ presheafToSheaf _ A

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map `(π_* P)_x̄ → P_ȳ` for a geometric point `ȳ` of `Y` and `x̄ = π(ȳ)`: the germ
of `s ∈ P(U ×_X Y)` at the neighbourhood `(U, ū)` of `x̄` goes to its germ at `(U ×_X Y, (ū, ȳ))`.
Original citation: Milne, Lectures on Étale Cohomology, p. 58.
See more: Stacks Project, Tag 03PW; Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group.
Catalogue: nt-con-canonical-map-from-a-stalk-of-a-direct-image-to-a-stalk-of-t. -/
noncomputable def Hom.directImageStalkMap [HasColimitsOfSize.{u, u} A] (π : Y ⟶ X)
    (y : Y.GeometricPoint) (P : Y.Etaleᵒᵖ ⥤ A) :
    (pointSmallEtale (y.map π).hom).presheafFiber.obj ((π.etaleDirectImage A).obj P) ⟶
      (pointSmallEtale y.hom).presheafFiber.obj P :=
  GrothendieckTopology.Point.presheafFiberDesc _
    (fun U u ↦ (pointSmallEtale y.hom).toPresheafFiber (π.etaleBaseChange.obj U)
      (Over.homMk (pullback.lift u.left y.hom (Over.w u)) (pullback.lift_snd _ _ _)) P)
    (fun U V f u ↦ by
      refine ((pointSmallEtale y.hom).toPresheafFiber_w (π.etaleBaseChange.map f) _ P).trans ?_
      congr 1
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · simp only [Over.homMk_left, pullback.lift_fst]
        change (pullback.lift u.left y.hom (Over.w u) ≫ (π.etaleBaseChange.map f).left) ≫
          pullback.fst V.hom π = u.left ≫ f.left
        simp only [Over.mk_left, Functor.id_obj, Etale.forget_obj_left, Etale.forget_obj_hom,
          MorphismProperty.Over.pullback_map_left, Functor.const_obj_obj, Category.assoc,
          limit.lift_π, PullbackCone.mk_π_app, limit.lift_π_assoc, cospan_left]
      · simp only [Over.homMk_left, pullback.lift_snd]
        change (pullback.lift u.left y.hom (Over.w u) ≫ (π.etaleBaseChange.map f).left) ≫
          pullback.snd V.hom π = y.hom
        simp only [Over.mk_left, Etale.forget_obj_left, Etale.forget_obj_hom,
          MorphismProperty.Over.pullback_map_left, Functor.id_obj, Functor.const_obj_obj,
          Category.assoc, limit.lift_π, PullbackCone.mk_π_app])

/-- The presheaf `P_!` on `X_et` for an étale `j : U ⟶ X` and a presheaf `P` on `U_et`:
`P_!(V) = ⊕_{α : V → U, jα = φ} P(V)`, which for an open immersion is `P(V)` if `V` maps into `U`
and `0` otherwise; the left Kan extension along `j_et`.
Original citation: Milne, Lectures on Étale Cohomology, p. 62.
See more: Stacks Project, Tags 03S3 and 0F4K; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Proposition 5.4.
Original citation: Milne, Lectures on Étale Cohomology, Remark 8.16.
See more: Stacks Project, Tags 03S3 and 0F4K; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Proposition 5.4.
Catalogue: nt-con-extension-by-zero. -/
noncomputable def Hom.etaleExtensionByZeroPresheaf (j : U ⟶ X) [Etale j]
    [∀ P : U.Etaleᵒᵖ ⥤ A, j.etaleCompose.op.HasLeftKanExtension P] :
    (U.Etaleᵒᵖ ⥤ A) ⥤ (X.Etaleᵒᵖ ⥤ A) :=
  j.etaleCompose.op.lan

/-- *Extension by zero* `j_! F = a(F_!)` along an étale map (in particular an open immersion)
`j : U ⟶ X`; it is left adjoint to `j^*`.
Original citation: Milne, Lectures on Étale Cohomology, p. 62.
See more: Stacks Project, Tags 03S3 and 0F4K; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Proposition 5.4.
Original citation: Milne, Lectures on Étale Cohomology, Remark 8.16.
See more: Stacks Project, Tags 03S3 and 0F4K; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Proposition 5.4.
Catalogue: nt-def-extension-by-zero, nt-con-extension-by-zero. -/
noncomputable def Hom.etaleExtensionByZero (j : U ⟶ X) [Etale j]
    [HasWeakSheafify (smallEtaleTopology X) A]
    [∀ P : U.Etaleᵒᵖ ⥤ A, j.etaleCompose.op.HasLeftKanExtension P] :
    Sheaf (smallEtaleTopology U) A ⥤ Sheaf (smallEtaleTopology X) A :=
  sheafToPresheaf _ A ⋙ j.etaleExtensionByZeroPresheaf A ⋙ presheafToSheaf _ A

/-- The *sections supported in the closed set `Z`*: `F_Z = Ker(F → j_* j^* F)` with
`j : X ∖ Z ↪ X`, i.e. `F_Z(V) = Ker(F(V) → F(φ⁻¹(X ∖ Z)))`.
Original citation: Milne, Lectures on Étale Cohomology, §16.
See more: Stacks Project, Tag 09XP, before Lemma 79.1.
Catalogue: nt-def-sections-of-a-sheaf-supported-in-a-closed-subscheme. -/
noncomputable def etaleSectionsWithSupport [HasZeroMorphisms A]
    [HasLimitsOfShape WalkingParallelPair A] (Z : Closeds X) :
    (X.Etaleᵒᵖ ⥤ A) ⥤ (X.Etaleᵒᵖ ⥤ A) :=
  kernel ((MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ (Scheme.Opens.ι Z.compl)
    inferInstance trivial).op.whiskerLeft A).unit

/-- The *exceptional inverse image* `i^! F = i^*(F_Z)` along a closed immersion `i : Z ⟶ X`.
Original citation: Milne, Lectures on Étale Cohomology, §16.
See more: Stacks Project, Tag 09XP, before Lemma 79.1.
Catalogue: nt-def-exceptional-inverse-image-functor. -/
noncomputable def Hom.etaleExceptionalInverseImage (i : Z ⟶ X) [IsClosedImmersion i]
    [HasZeroMorphisms A] [HasLimitsOfShape WalkingParallelPair A]
    [HasWeakSheafify (smallEtaleTopology Z) A]
    [∀ P : X.Etaleᵒᵖ ⥤ A, i.etaleBaseChange.op.HasLeftKanExtension P] :
    Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology Z) A :=
  sheafToPresheaf _ A ⋙
    X.etaleSectionsWithSupport A ⟨Set.range i.base, i.isClosedEmbedding.isClosed_range⟩ ⋙
      i.etaleInverseImagePresheaf A ⋙ presheafToSheaf _ A

/-- The category `Tr(X, U, Z)` of *gluing triples* `(F₁, F₂, ρ : F₁ → i^* j_* F₂)` for
`X = j(U) ⊔ i(Z)`; a morphism is `(τ₁, τ₂)` with `ρ' ∘ τ₁ = (i^* j_* τ₂) ∘ ρ`.
Original citation: Milne, Lectures on Étale Cohomology, p. 63.
See more: Stacks Project, chapter brauer; Mustaţă, Zeta functions in algebraic geometry.
Catalogue: nt-def-gluing-data-for-a-sheaf-on-a-closed-open-decomposition. -/
abbrev EtaleGluingTriple (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j] [IsClosedImmersion i]
    (_h : IsCompl (Set.range j.base) (Set.range i.base))
    [HasWeakSheafify (smallEtaleTopology Z) A]
    [∀ P : X.Etaleᵒᵖ ⥤ A, i.etaleBaseChange.op.HasLeftKanExtension P] :=
  Comma (𝟭 (Sheaf (smallEtaleTopology Z) A))
    (sheafToPresheaf (smallEtaleTopology U) A ⋙ j.etaleDirectImage A ⋙
      i.etaleInverseImagePresheaf A ⋙ presheafToSheaf _ A)

/-- A sheaf on a curve is *constructible* if it is locally constant (constant on the members of
an étale covering) on a nonempty open `V` and its stalks at all geometric points are finite.
Original citation: Milne, Lectures on Étale Cohomology, §14.
See more: Stacks Project, Tag 03RW.
Catalogue: nt-def-constructible-sheaf-3. -/
def IsConstructibleEtale (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) : Prop :=
  (∃ V : X.Opens, (V : Set X).Nonempty ∧ ∃ R ∈ smallEtaleTopology V (Etale.mk (𝟙 _)),
    ∀ ⦃W : V.toScheme.Etale⦄ (f : W ⟶ Etale.mk (𝟙 _)), R f → ∃ M : AddCommGrpCat.{u},
      Nonempty ((W.hom ≫ V.ι).etaleCompose.op ⋙ F.obj ≅
        ((constantSheaf (smallEtaleTopology W.left) AddCommGrpCat.{u}).obj M).obj)) ∧
  ∀ x : X.GeometricPoint,
    Finite (((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).obj F)

end AlgebraicGeometry.Scheme

namespace CategoryTheory

/-- A *sheaf of `ℤ_ℓ`-modules* `(M_n, f_n)` in a preadditive category: `ℓ^n M_n = 0` and
`f_n : M_{n+1} → M_n` is a cokernel of `ℓ^n`, so `M_{n+1}/ℓ^n M_{n+1} ≅ M_n`.
The natural number `ℓ` is arbitrary and not assumed prime; composite `ℓ` is admitted. At `ℓ = 1`
`torsion` forces every `M_n` to be zero. At `ℓ = 0`, `M_0` is zero and for `n ≥ 1` each `f_n` is
mono and epi (an isomorphism when `C` is abelian), so the system is otherwise unconstrained.
Original citation: Milne, Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tag 03UM; Kindler and Rülling, Introductory course on ℓ-adic sheaves,
arXiv:1409.6899, Definition 8.1.
Catalogue: nt-def-flat-sheaf-of-modules. -/
structure AdicSystem (C : Type*) [Category C] [Preadditive C] (ℓ : ℕ) where
  /-- The sheaf `M_n`. -/
  obj : ℕ → C
  /-- The transition map `f_n : M_{n+1} → M_n`. -/
  transition (n : ℕ) : obj (n + 1) ⟶ obj n
  /-- `ℓ^n` kills `M_n`. -/
  torsion (n : ℕ) : (ℓ ^ n : ℤ) • 𝟙 (obj n) = 0
  /-- `f_n` kills `ℓ^n M_{n+1}`. -/
  transition_w (n : ℕ) : ((ℓ ^ n : ℤ) • 𝟙 (obj (n + 1))) ≫ transition n = 0
  /-- The kernel of `f_n` is `ℓ^n M_{n+1}`. -/
  exact (n : ℕ) : (ShortComplex.mk _ _ (transition_w n)).Exact
  /-- `f_n` is an epimorphism. -/
  epi (n : ℕ) : Epi (transition n)

/-- A sheaf of `ℤ_ℓ`-modules is *flat* if `0 → M_s → M_{n+s} → M_n → 0` is exact for all `n, s`,
i.e. `M_{n+s} -ℓ^s→ M_{n+s} -ℓ^n→ M_{n+s}` is exact.
Original citation: Milne, Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tag 03UM; Kindler and Rülling, Introductory course on ℓ-adic sheaves,
arXiv:1409.6899, Definition 8.1.
Catalogue: nt-def-flat-sheaf-of-modules. -/
def AdicSystem.IsFlat {C : Type*} [Category C] [Preadditive C] {ℓ : ℕ} (M : AdicSystem C ℓ) :
    Prop :=
  ∀ n s : ℕ, ∃ w : ((ℓ ^ s : ℤ) • 𝟙 (M.obj (n + s))) ≫ ((ℓ ^ n : ℤ) • 𝟙 (M.obj (n + s))) = 0,
    (ShortComplex.mk _ _ w).Exact

end CategoryTheory
