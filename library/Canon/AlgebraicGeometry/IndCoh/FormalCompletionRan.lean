import Canon.AlgebraicGeometry.IndCoh.Basic
import Canon.AlgebraicGeometry.IndScheme.FormalCompletion
import Canon.AlgebraicGeometry.RanSpace.Basic
import Canon.AlgebraicGeometry.IndCoh.FormalCompletionRan.FlatVectorBundle
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Topology.VectorBundle.Basic

universe w' u' v u

open CategoryTheory Limits Opposite MonoidalCategory Simplicial

noncomputable section

namespace AlgebraicGeometry

/-- The disc `D_R = D ×̂ Spec R = Spec R[[t]]`, the family of discs over `Spec R`; `D = D_k`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
§0.3.4, prose.
Catalogue: rt-def-formal-disc-punctured-formal-disc. -/
noncomputable def formalDiscFamily (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (.of (PowerSeries R))

/-- The punctured disc `D*_R = D* ×̂ Spec R = Spec R((t))`; `D* = D*_k`, Frenkel's `D° = D*_ℂ`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
§0.3.4, prose.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.6, unnumbered, prose.
Catalogue: rt-def-formal-disc-punctured-formal-disc, rt-def-formal-punctured-disc. -/
noncomputable def puncturedFormalDiscFamily (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (.of (LaurentSeries R))

/-- The base change `Y∧ := S∧ ×_S Y` of the formal completion `S∧` of `S` along a Zariski-closed
`S' ⊆ S` (the colimit of the thickenings of `S'`) to a prestack `π : Y → S`.
See more: GLC II (Kac–Moody localization and the FLE), §A.4.13, p. 244.
Catalogue: rt-def-formal-completion-4. -/
noncomputable def Scheme.formalCompletionBaseChange {S : Scheme.{u}}
    (S' : TopologicalSpace.Closeds S) {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (π : Y ⟶ Scheme.affinePoints.obj S) :
    AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  Limits.pullback (Scheme.IdealSheafData.vanishingIdeal S').formalCompletionι π

/-- The cotangent stack `T*(Y) = Tot(Ω(Y))` of `Y = Spec A`, over `Y`: an `S = Spec R → Y` goes to
the sections `R ⊗_A Ω_{A/k}` of `Ω(Y)` pulled back to `S`; over `y ∈ Y(K)` these are `T*_y(Y)`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §E.6.2, unnumbered.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.1.
Catalogue: rt-con-cotangent-stack. -/
noncomputable def cotangentStack (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    CommAlgCat.{u} A ⥤ Type u :=
  forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ (AlgCat.{u} A) (ModuleCat.{u} A) ⋙
    tensorRight (ModuleCat.of A Ω[A⁄k]) ⋙ forget (ModuleCat.{u} A)

/-- `T*(Y'')|_Y` for `Y = Spec A` over `Y'' = Spec A''` (an algebra map `A'' → A`): an
`S = Spec R → Y` goes to `R ⊗_{A''} Ω_{A''/k}`, the sections of `Ω(Y'')` pulled back to `S`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §E.6.2, unnumbered.
Catalogue: rt-con-cotangent-stack. -/
noncomputable def cotangentStackRestrict (k A'' A : Type u) [CommRing k] [CommRing A'']
    [CommRing A] [Algebra k A''] [Algebra A'' A] : CommAlgCat.{u} A ⥤ Type u :=
  forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ (AlgCat.{u} A) (ModuleCat.{u} A) ⋙
    ModuleCat.restrictScalars (algebraMap A'' A) ⋙ tensorRight (ModuleCat.of A'' Ω[A''⁄k]) ⋙
      forget (ModuleCat.{u} A'')

/-- The projection `dj* : T*(Y'')|_Y → T*(Y)`, over each `R`, of a map `j : Y = Spec A → Y''`,
`Y'' = Spec A''` (for `j` a closed embedding, `A'' → A` surjective):
`R ⊗_{A''} Ω_{A''/k} → R ⊗_A Ω_{A/k}`, `r ⊗ ω ↦ r ⊗ j^*ω`, `j^*` Mathlib's
`KaehlerDifferential.map`; its source and target are `(cotangentStackRestrict k A'' A).obj R` and
`(cotangentStack k A).obj R`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §E.6.2, unnumbered.
Catalogue: rt-con-cotangent-stack. -/
noncomputable def cotangentStackProj (k A'' A : Type u) [CommRing k] [CommRing A'']
    [CommRing A] [Algebra k A''] [Algebra k A] [Algebra A'' A] [IsScalarTower k A'' A]
    (R : CommAlgCat.{u} A) :
    TensorProduct A'' ((ModuleCat.restrictScalars (algebraMap A'' A)).obj (ModuleCat.of A R))
      Ω[A''⁄k] →+ TensorProduct A R Ω[A⁄k] :=
  TensorProduct.liftAddHom (R := A'')
    (M := (ModuleCat.restrictScalars (algebraMap A'' A)).obj (ModuleCat.of A R))
    (N := Ω[A''⁄k]) (P := TensorProduct A R Ω[A⁄k])
    { toFun := fun r => ((TensorProduct.mk A R Ω[A⁄k] (show R from r)).toAddMonoidHom).comp
        (KaehlerDifferential.map k k A'' A).toAddMonoidHom
      map_zero' := by ext; exact TensorProduct.zero_tmul _ _
      map_add' := fun _ _ => by ext; exact TensorProduct.add_tmul _ _ _ }
    fun a r ω => by
      change ((algebraMap A'' A a) • (show R from r)) ⊗ₜ[A] KaehlerDifferential.map k k A'' A ω =
        (show R from r) ⊗ₜ[A] KaehlerDifferential.map k k A'' A (a • ω)
      rw [LinearMap.map_smul, ← algebraMap_smul A a, TensorProduct.smul_tmul]

/-- The Čech diagram `σ ↦ F(U_σ)`, `U_σ = ⋂_{i∈σ} U_i ⊆ Y`, of an assignment `F` on
prestacks with restrictions, along the restrictions `F(U_σ) → F(U_τ)` for `σ ⊆ τ`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §A.2.5, unnumbered.
Catalogue: rt-con-extension-y-indcoh-ind-schemes-finite-ind-affine-open-cover. -/
noncomputable def indCohStarCechDiagram (F : (AffineScheme.{u}ᵒᵖ ⥤ Type u)ᵒᵖ ⥤ SSet.{u})
    {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} {n : ℕ} (U : Fin n → Subfunctor Y) :
    {σ : Finset (Fin n) // σ.Nonempty} ⥤ SSet.{u} where
  obj σ := F.obj (op (⨅ i ∈ σ.1, U i).toFunctor)
  map {σ τ} h := F.map (Subfunctor.homOfLe (biInf_mono fun i hi => leOfHom h hi)).op
  map_id σ := by rw [← F.map_id]; rfl
  map_comp f g := by rw [← F.map_comp, ← op_comp]; rfl

namespace FGAlgCat

variable {k : Type u} [CommRing k]

/-- `Spec B_i → Spec A` is a finite étale covering family (jointly surjective).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.9.1–2.9.3, unnumbered.
Catalogue: rt-con-category-nearstk-laft-localization-functor-l-laft. -/
noncomputable def IsEtaleCover {A : FGAlgCat.{u} k} {ι : Type u} {B : ι → FGAlgCat.{u} k}
    (g : ∀ i, A ⟶ B i) : Prop :=
  Finite ι ∧ (∀ i, RingHom.Etale ((ObjectProperty.ι _).map (g i)).hom.toRingHom) ∧
    ∀ q : PrimeSpectrum A.1, ∃ i,
      q ∈ Set.range (PrimeSpectrum.comap ((ObjectProperty.ι _).map (g i)).hom.toRingHom)

/-- `NearStk^laft`: a prestack on affine schemes of finite type over `k` is a near-stack if it is
an étale sheaf.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.9.1–2.9.3, unnumbered.
Catalogue: rt-con-category-nearstk-laft-localization-functor-l-laft. -/
noncomputable def IsNearStack (P : (FGAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u) : Prop :=
  ∀ ⦃A : FGAlgCat.{u} k⦄ ⦃ι : Type u⦄ ⦃B : ι → FGAlgCat.{u} k⦄ (g : ∀ i, A ⟶ B i),
    IsEtaleCover g → Presieve.IsSheafFor P (Presieve.ofArrows (fun i => op (B i)) fun i => (g i).op)

/-- The localization functor `L^laft` on laft prestacks (functors on finitely generated
`k`-algebras), landing in near-stacks: the unit `P → L P` is initial among maps from `P` to
near-stacks.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.9.1–2.9.3, unnumbered.
Catalogue: rt-con-category-nearstk-laft-localization-functor-l-laft. -/
structure NearStackLocalization (k : Type u) [CommRing k] where
  /-- `L^laft`. -/
  L : ((FGAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u) ⥤ ((FGAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u)
  /-- The unit `P → L P`. -/
  unit : 𝟭 _ ⟶ L
  /-- `L P` is a near-stack. -/
  isNearStack (P : (FGAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u) : IsNearStack (L.obj P)
  /-- Maps `L P → Q` to a near-stack `Q` are the maps `P → Q`, through the unit. -/
  bijective {P Q : (FGAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} :
    IsNearStack Q → Function.Bijective fun f : L.obj P ⟶ Q => unit.app P ≫ f

end FGAlgCat

/-- `V` is formally smooth: `V(R) → V(R/I)` is surjective for every square-zero `I`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.10.7, unnumbered.
Catalogue: rt-con-closed-embedding-x-v-formally-smooth-formal-algebraic-space. -/
noncomputable def IsFormallySmoothPrestack (V : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∀ (R : CommRingCat.{u}) (I : Ideal R), I ^ 2 = ⊥ →
    Function.Surjective
      (V.map (AffineScheme.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)).op).op)

/-- A closed embedding `X ↪ V` into a formally smooth formal algebraic space with `X_red = V_red`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.10.7, unnumbered.
Catalogue: rt-con-closed-embedding-x-v-formally-smooth-formal-algebraic-space. -/
structure FormallySmoothEnvelope (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) where
  /-- The formally smooth formal algebraic space `V`. -/
  V : AffineScheme.{u}ᵒᵖ ⥤ Type u
  /-- The embedding `X ↪ V`. -/
  i : X ⟶ V
  /-- `X ↪ V` is a closed embedding. -/
  isClosedEmbedding : AffineScheme.IsClosedEmbedding i
  /-- `V` is an ind-algebraic space. -/
  isIndAlgebraicSpace : IsIndAlgebraicSpace V
  /-- `V` is formally smooth. -/
  formallySmooth : IsFormallySmoothPrestack V
  /-- `X_red = V_red`: `X(T) → V(T)` is bijective for every reduced affine `T`. -/
  bijective_red (T : AffineScheme.{u}) : IsReduced T.obj → Function.Bijective (i.app (op T))

namespace SheafCategories

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  {S : SheafCategories.{w'} C V μ} (ss : S.SingularSupport)

/-- `Sing(Y) := Sing(Y')/G` for `Y = Y'/G`, the orbits of `G` on the points of `Sing(Y')`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §21.2.3.
Catalogue: rt-def-sing-indcoh-n-via-descent-rigidified-stack. -/
noncomputable abbrev SingularSupport.singQuotient (G : Type*) [Group G] (Y' : Cᵒᵖ)
    [MulAction G (ss.sing Y')] : Type _ :=
  MulAction.orbitRel.Quotient G (ss.sing Y')

/-- `IndCoh_N(Y)` for `N ⊆ Sing(Y')/G`: the `F` whose `!`-pullback along `π` has singular support
in `N'`, the preimage of `N` in `Sing(Y')`. Here `π : Y ⟶ Y'` is any arrow of `Cᵒᵖ`, `G` any
group and its action on `Sing(Y')` any instance: nothing makes `π` smooth, gives `Y = Y'/G` or
ties the action to `π`. The intended input is the smooth projection `Y' → Y = Y'/G`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §21.2.3.
Catalogue: rt-def-sing-indcoh-n-via-descent-rigidified-stack. -/
noncomputable def SingularSupport.indCohWithSupportDescent (G : Type*) [Group G] {Y Y' : Cᵒᵖ}
    [MulAction G (ss.sing Y')] (π : Y ⟶ Y') (N : Set (ss.singQuotient G Y')) :
    (S.indCoh Y).carrier.Subcomplex :=
  (S.indCoh Y).carrier.fullSubcomplex fun F =>
    ss.singSupp ((S.shriek π).app _ F) ⊆ Quotient.mk'' ⁻¹' N

end SheafCategories

/-- The fibre `QCoh(Z)_x := QCoh(Z_x)`, `Z_x = Z ×_R S`, of the lax factorization category of
`π : Z → R` at `x ∈ R(S)` (`Z = L∇(Y)`, `R = Ran`).
See more: GLC II (Kac–Moody localization and the FLE), §4.3.5, continued.
Catalogue: rt-def-lax-factorization-category-qcoh. -/
noncomputable def AffineQCoh.fibre {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w'} V μ)
    {Z R : AffineScheme.{u}ᵒᵖ ⥤ Type u} (π : Z ⟶ R) {S : AffineScheme.{u}} (x : R.obj (op S)) :
    SSet.{u + 1} :=
  Q.qcoh (Limits.pullback π (yonedaEquiv.symm x))

namespace Prestack

open AffineScheme

variable {X B : Scheme.{u}} {p : X ⟶ B} {S : AffineOver B}

/-- `Graph_x ⊆ S ×_B X`, the closure of the union of the graphs of the points of `x`.
See more: GLC II (Kac–Moody localization and the FLE), B.3.7, p. 260.
Catalogue: rt-con-punctured-disc. -/
noncomputable def ranGraphSet (x : (ranPoints p).obj (op S)) :
    TopologicalSpace.Closeds (Limits.pullback S.hom p : Scheme.{u}) :=
  ⟨closure (⋃ a ∈ x.1, Set.range (ranGraph a)), isClosed_closure⟩

/-- The affine disc `D_x = Spec Γ(D̂_x, O)`, `D̂_x` the completion of `S ×_B X` along
`Graph_x`.
See more: GLC II (Kac–Moody localization and the FLE), B.3.7, p. 260.
Catalogue: rt-con-punctured-disc. -/
noncomputable abbrev ranDisc (x : (ranPoints p).obj (op S)) : Scheme.{u} :=
  (Scheme.IdealSheafData.vanishingIdeal (ranGraphSet x)).formalCompletionHull

/-- `Graph_x ⊆ D_x`, the zero locus of the kernel of `Γ(D̂_x, O) → Γ(Graph_x, O)`.
See more: GLC II (Kac–Moody localization and the FLE), B.3.7, p. 260.
Catalogue: rt-con-punctured-disc. -/
noncomputable def ranDiscGraph (x : (ranPoints p).obj (op S)) : Set (ranDisc x) :=
  (ranDisc x).zeroLocus (U := ⊤) ((Scheme.ΓSpecIso _).inv.hom '' SetLike.coe (RingHom.ker
    (Scheme.IdealSheafData.regularFunctionsπ _ (op ⟨_, rfl⟩)).hom))

/-- The punctured affine disc `D_x^× := D_x − Graph_x` at `x ∈ Ran X(S)`.
See more: GLC II (Kac–Moody localization and the FLE), B.3.7, p. 260.
Catalogue: rt-con-punctured-disc. -/
noncomputable def ranPuncturedDisc (x : (ranPoints p).obj (op S)) : (ranDisc x).Opens :=
  ⟨(ranDiscGraph x)ᶜ, ((ranDisc x).zeroLocus_isClosed _).isOpen_compl⟩

/-- `Ran X_{x_A} ⊆ Ran X`, the `x` containing the marked points `x_A : A → X(B)`.
See more: Gaitsgory, The contractibility of the space of rational maps, §2.5.4, unnumbered.
Catalogue: rt-con-space-zran-x-marked-points. -/
noncomputable def ranMarked (p : X ⟶ B) {A : Type} (xA : A → {a : B ⟶ X // a ≫ p = 𝟙 B}) :
    Subfunctor (ranPoints p) where
  obj S := {x | ∀ α, (⟨S.unop.hom ≫ (xA α).1, by rw [Category.assoc, (xA α).2, Category.comp_id]⟩ :
    (pointsOver p).obj S) ∈ x.1}
  map {S S'} g x hx α := ⟨_, hx α, Subtype.ext (by
    change forgetToScheme.map g.unop.left ≫ S.unop.hom ≫ _ = _
    rw [← Category.assoc, CostructuredArrow.w])⟩

/-- `ZRan X_A := Z ×_{Ran X} Ran X_{x_A}` for `π : Z → Ran X` (`colim_{fSet_A} Z_A`).
See more: Gaitsgory, The contractibility of the space of rational maps, §2.5.4, unnumbered.
Catalogue: rt-con-space-zran-x-marked-points. -/
noncomputable def markedBaseChange (p : X ⟶ B) {A : Type} (xA : A → {a : B ⟶ X // a ≫ p = 𝟙 B})
    {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (π : Z ⟶ ranPoints p) : (AffineOver B)ᵒᵖ ⥤ Type u :=
  Limits.pullback π (ranMarked p xA).ι

/-- The relative Ran space `S^⊆ → S` of `s : S → Ran`: the `(g : T → S, x)` with `g^* s ⊆ x`.
See more: GLC II (Kac–Moody localization and the FLE), §H.7.1-H.7.2.
Catalogue: rt-con-s-relative-monoidal-categories-localizations-affine-scheme-m. -/
noncomputable def ranSubsetRel (p : X ⟶ B) (s : (ran p).obj (op S)) :
    Subfunctor (yoneda.obj S ⊗ ran p) where
  obj T := {q | ((ran p).map q.1.op s).1 ⊆ q.2.1}
  map {T T'} g q hq := by
    change ((ran p).map (g.unop ≫ q.1).op s).1 ⊆ ((ran p).map g q.2).1
    rw [op_comp, Functor.map_comp_apply]
    exact Set.image_mono hq

end Prestack

end AlgebraicGeometry
