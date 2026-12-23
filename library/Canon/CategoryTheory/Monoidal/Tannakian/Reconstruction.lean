import Canon.CategoryTheory.Monoidal.Tannakian
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Circle
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.ContinuousMap.Algebra

universe w v u

open CategoryTheory MonoidalCategory Limits TensorProduct

namespace ModuleCat

variable {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] (f : R₁ →+* R₂)
  (g : R₂ →+* R₃)

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The comparison `extendScalars (g ∘ f) ≅ extendScalars f ⋙ extendScalars g` is monoidal. This
is plumbing for `CategoryTheory.FiberFunctorOver.tannakaGroupFunctor` (it makes the comparison
`baseChangeAlongCompIso` a monoidal isomorphism); Mathlib has no such instance.
See more: AGKRRV, Automorphic functions as the trace of Frobenius (restricted variation), §2.5.6,
unnumbered (p. 40).
Catalogue: rt-con-tannakian-reconstruction-pro-algebraic-group-h-h. -/
instance : NatTrans.IsMonoidal (extendScalarsComp f g).hom where
  unit := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact extendScalarsComp_hom_app_one_tmul f g (𝟙_ (ModuleCat R₁)) (1 : R₁)
  tensor M N := by
    rw [← cancel_epi (δ (extendScalars (g.comp f)) M N), Functor.Monoidal.δ_μ_assoc]
    apply ((extendRestrictScalarsAdj (g.comp f)).homEquiv _ _).injective
    apply MonoidalCategory.tensor_ext
    intro m n
    have hδ := extendScalars_δ_tmul (g.comp f) M N m n
    have hM := extendScalarsComp_hom_app_one_tmul f g M m
    have hN := extendScalarsComp_hom_app_one_tmul f g N n
    have hMN := extendScalarsComp_hom_app_one_tmul f g (M ⊗ N) (m ⊗ₜ[R₁] n)
    erw [extendRestrictScalarsAdj_homEquiv_apply, extendRestrictScalarsAdj_homEquiv_apply]
    refine hMN.trans (Eq.symm ((congrArg (fun y => (μ (extendScalars f ⋙ extendScalars g) M N).hom
      (((extendScalarsComp f g).hom.app M ⊗ₘ (extendScalarsComp f g).hom.app N).hom y))
        hδ).trans ?_))
    erw [MonoidalCategory.tensorHom_tmul, hM, hN]
    have h2 : ∀ z, (μ (extendScalars f ⋙ extendScalars g) M N).hom
        ((δ (extendScalars f ⋙ extendScalars g) M N).hom z) = z := fun z =>
      congrArg (fun h => ModuleCat.Hom.hom h z)
        (Functor.Monoidal.δ_μ (extendScalars f ⋙ extendScalars g) M N)
    refine (congrArg (μ (extendScalars f ⋙ extendScalars g) M N).hom ?_).trans (h2 _)
    rw [Functor.OplaxMonoidal.comp_δ, ModuleCat.hom_comp]
    rfl

end ModuleCat

namespace CategoryTheory

/-- Condition (**) on a `k`-linear abelian category `C`: there is a `k`-linear, exact and faithful
covariant functor `F : C ⥤ Vect_k` which moreover preserves small colimits (here exactness is
expressed as preservation of finite limits together with preservation of colimits). `Vect_k` is
`ModuleCat.{v} k`, taken in the Hom universe `v` of `C`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.3 (p. 114).
Catalogue: rt-def-condition-category-exact-faithful-fiber-functor-vect. -/
def HasExactFaithfulFunctorToVect (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] : Prop :=
  ∃ F : C ⥤ ModuleCat.{v} k, F.Linear k ∧ F.Faithful ∧ PreservesFiniteLimits F ∧
    PreservesColimits F

namespace FiberFunctorOver

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] (ω : FiberFunctorOver k k C)

/-- The base change `ω_g = R ⊗_k ω(-) : C ⥤ ModuleCat R` of a neutral fibre functor `ω` along a
ring map `g : k →+* R`, with its monoidal structure (composite of `ω`, the inclusion of
finite-dimensional spaces and extension of scalars along `g`).
See more: AGKRRV, Automorphic functions as the trace of Frobenius (restricted variation), §2.5.6,
unnumbered (p. 40).
Catalogue: rt-con-tannakian-reconstruction-pro-algebraic-group-h-h. -/
noncomputable def baseChangeAlong {R : Type w} [CommRing R] (g : k →+* R) :
    LaxMonoidalFunctor C (ModuleCat.{w} R) :=
  letI := ω.braided
  LaxMonoidalFunctor.of (ω.toFunctor ⋙ (ModuleCat.isFG.{w} k).ι ⋙ ModuleCat.extendScalars g)

/-- The base change `ω_R = R ⊗_k ω(-) : C ⥤ ModuleCat R` of a neutral fibre functor `ω` to a
commutative `k`-algebra `R`, with its monoidal structure (composite of `ω`, the inclusion of
finite-dimensional spaces and extension of scalars).
See more: AGKRRV, Automorphic functions as the trace of Frobenius (restricted variation), §2.5.6,
unnumbered (p. 40).
Catalogue: rt-con-tannakian-reconstruction-pro-algebraic-group-h-h. -/
noncomputable abbrev baseChange (R : Type w) [CommRing R] [Algebra k R] :
    LaxMonoidalFunctor C (ModuleCat.{w} R) :=
  ω.baseChangeAlong (algebraMap k R)

/-- The Tannaka group of a neutral fibre functor `ω`, on `R`-points: the group
`Aut^⊗(ω)(R)` of monoidal natural automorphisms of `ω_R = R ⊗_k ω(-)`. This is the functor of
points of the pro-algebraic group `H` that Tannaka duality attaches to `(H^♥, oblv_H)`.
See more: AGKRRV, Automorphic functions as the trace of Frobenius (restricted variation), §2.5.6,
unnumbered (p. 40).
Catalogue: rt-con-tannakian-reconstruction-pro-algebraic-group-h-h. -/
abbrev TannakaGroup (R : Type w) [CommRing R] [Algebra k R] : Type _ :=
  Aut (ω.baseChange R)

set_option backward.isDefEq.respectTransparency false in
/-- Post-composition with the extension of scalars along `φ : R →+* S`, on lax monoidal functors
with values in `R`-modules.
See more: AGKRRV, Automorphic functions as the trace of Frobenius (restricted variation), §2.5.6,
unnumbered (p. 40).
Catalogue: rt-con-tannakian-reconstruction-pro-algebraic-group-h-h. -/
noncomputable def postcompExtendScalars {R S : Type w} [CommRing R] [CommRing S] (φ : R →+* S) :
    LaxMonoidalFunctor C (ModuleCat.{w} R) ⥤ LaxMonoidalFunctor C (ModuleCat.{w} S) where
  obj F := LaxMonoidalFunctor.of (F.toFunctor ⋙ ModuleCat.extendScalars φ)
  map {F G} τ :=
    LaxMonoidalFunctor.homMk (Functor.whiskerRight τ.hom (ModuleCat.extendScalars φ))
  map_id F := by ext X : 3; exact (ModuleCat.extendScalars φ).map_id _
  map_comp τ τ' := by ext X : 3; exact (ModuleCat.extendScalars φ).map_comp _ _

variable {ω} in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison `ω_{g'} ≅ S ⊗_R ω_g` for `g' = φ ∘ g`, a monoidal isomorphism built from
`ModuleCat.extendScalarsComp`.
See more: AGKRRV, Automorphic functions as the trace of Frobenius (restricted variation), §2.5.6,
unnumbered (p. 40).
Catalogue: rt-con-tannakian-reconstruction-pro-algebraic-group-h-h. -/
noncomputable def baseChangeAlongCompIso {R S : Type w} [CommRing R] [CommRing S] (g : k →+* R)
    (φ : R →+* S) (g' : k →+* S) (h : φ.comp g = g') :
    (postcompExtendScalars φ).obj (ω.baseChangeAlong g) ≅ ω.baseChangeAlong g' :=
  letI := ω.braided
  let e : ((ω.baseChangeAlong g).toFunctor ⋙ ModuleCat.extendScalars φ) ≅
      (ω.baseChangeAlong (φ.comp g)).toFunctor :=
    Functor.associator ω.toFunctor ((ModuleCat.isFG.{w} k).ι ⋙ ModuleCat.extendScalars g)
      (ModuleCat.extendScalars φ) ≪≫ Functor.isoWhiskerLeft ω.toFunctor
      (Functor.associator (ModuleCat.isFG.{w} k).ι (ModuleCat.extendScalars g)
        (ModuleCat.extendScalars φ) ≪≫ Functor.isoWhiskerLeft (ModuleCat.isFG.{w} k).ι
          (ModuleCat.extendScalarsComp g φ).symm)
  haveI : NatTrans.IsMonoidal e.hom := by
    have : NatTrans.IsMonoidal (ModuleCat.extendScalarsComp g φ).symm.hom :=
      inferInstanceAs (NatTrans.IsMonoidal (ModuleCat.extendScalarsComp g φ).inv)
    simp only [e, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  LaxMonoidalFunctor.isoMk (G := ω.baseChangeAlong (φ.comp g)) e ≪≫
    eqToIso (show ω.baseChangeAlong (φ.comp g) = ω.baseChangeAlong g' by rw [h])

/-- The transition map `Aut^⊗(ω_g) → Aut^⊗(ω_{g'})` for `g' = φ ∘ g`: extend scalars along `φ`
and conjugate by the comparison isomorphism.
See more: AGKRRV, Automorphic functions as the trace of Frobenius (restricted variation), §2.5.6,
unnumbered (p. 40).
Catalogue: rt-con-tannakian-reconstruction-pro-algebraic-group-h-h. -/
noncomputable def baseChangeAlongAutMap {R S : Type w} [CommRing R] [CommRing S] (g : k →+* R)
    (φ : R →+* S) (g' : k →+* S) (h : φ.comp g = g') :
    Aut (ω.baseChangeAlong g) →* Aut (ω.baseChangeAlong g') :=
  (baseChangeAlongCompIso g φ g' h).conjAut.toMonoidHom.comp
    ((postcompExtendScalars φ).mapAut _)

set_option backward.isDefEq.respectTransparency false in
/-- The reconstructed pro-algebraic group as a group functor on commutative `k`-algebras:
`R ↦ Aut^⊗(ω_R) = TannakaGroup ω R`, an algebra map `f : R → S` acting by extension of scalars
along `f`.
See more: AGKRRV, Automorphic functions as the trace of Frobenius (restricted variation), §2.5.6,
unnumbered (p. 40).
Catalogue: rt-con-tannakian-reconstruction-pro-algebraic-group-h-h. -/
noncomputable def tannakaGroupFunctor : CommAlgCat.{w} k ⥤ GrpCat where
  obj R := GrpCat.of (Aut (ω.baseChange R))
  map {R S} f := GrpCat.ofHom (ω.baseChangeAlongAutMap (algebraMap k R) (f.hom : R →+* S)
    (algebraMap k S) f.hom.comp_algebraMap)
  map_id R := by
    have hcomp : ∀ {R S : Type w} [CommRing R] [CommRing S] (g : k →+* R) (φ : R →+* S)
        (α : Aut (ω.baseChangeAlong g)) (X : C),
        (ω.baseChangeAlongAutMap g φ (φ.comp g) rfl α).hom.hom.app X =
          (ModuleCat.extendScalarsComp g φ).hom.app _ ≫
            (ModuleCat.extendScalars φ).map (α.hom.hom.app X) ≫
              (ModuleCat.extendScalarsComp g φ).inv.app _ := by
      intros; rfl
    ext α : 2
    apply Iso.ext; apply LaxMonoidalFunctor.hom_ext; ext X : 2
    have hc := NatTrans.congr_app (ModuleCat.extendScalars_comp_id (algebraMap k R))
      ((ModuleCat.isFG.{w} k).ι.obj (ω.toFunctor.obj X))
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      NatTrans.id_app] at hc
    erw [Category.comp_id] at hc
    have hci : (ModuleCat.extendScalarsComp (algebraMap k R) (RingHom.id R)).inv.app
        ((ModuleCat.isFG.{w} k).ι.obj (ω.toFunctor.obj X)) =
        (ModuleCat.extendScalarsId R).hom.app _ := by
      rw [← cancel_epi ((ModuleCat.extendScalarsComp (algebraMap k R) (RingHom.id R)).hom.app
        ((ModuleCat.isFG.{w} k).ι.obj (ω.toFunctor.obj X))), Iso.hom_inv_id_app]
      exact hc.symm
    refine (hcomp (algebraMap k R) (RingHom.id R) α X).trans ?_
    have hn := (ModuleCat.extendScalarsId R).hom.naturality (α.hom.hom.app X)
    rw [hci]
    erw [hn, reassoc_of% hc]
    rfl
  map_comp {R S T} f g := by
    have hcomp : ∀ {R S : Type w} [CommRing R] [CommRing S] (g : k →+* R) (φ : R →+* S)
        (α : Aut (ω.baseChangeAlong g)) (X : C),
        (ω.baseChangeAlongAutMap g φ (φ.comp g) rfl α).hom.hom.app X =
          (ModuleCat.extendScalarsComp g φ).hom.app _ ≫
            (ModuleCat.extendScalars φ).map (α.hom.hom.app X) ≫
              (ModuleCat.extendScalarsComp g φ).inv.app _ := by
      intros; rfl
    have key : ∀ {R S T : Type w} [CommRing R] [CommRing S] [CommRing T] (gR : k →+* R)
        (φ : R →+* S) (ψ : S →+* T) (α : Aut (ω.baseChangeAlong gR)),
        ω.baseChangeAlongAutMap (φ.comp gR) ψ (ψ.comp (φ.comp gR)) rfl
          (ω.baseChangeAlongAutMap gR φ (φ.comp gR) rfl α) =
          ω.baseChangeAlongAutMap gR (ψ.comp φ) ((ψ.comp φ).comp gR) rfl α := by
      intro R S T _ _ _ gR φ ψ α
      apply Iso.ext; apply LaxMonoidalFunctor.hom_ext; ext X : 2
      rw [hcomp, hcomp, hcomp]
      let M := (ModuleCat.isFG.{w} k).ι.obj (ω.toFunctor.obj X)
      generalize (α.hom.hom.app X : (ModuleCat.extendScalars gR).obj M ⟶ _) = a
      have ha := NatTrans.congr_app (ModuleCat.extendScalars_assoc gR φ ψ) M
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_inv_app] at ha
      erw [Category.comp_id] at ha
      have hn := (ModuleCat.extendScalarsComp φ ψ).hom.naturality a
      have hI : (ModuleCat.extendScalarsComp (φ.comp gR) ψ).app M ≪≫
          (ModuleCat.extendScalars ψ).mapIso ((ModuleCat.extendScalarsComp gR φ).app M) =
          (ModuleCat.extendScalarsComp gR (ψ.comp φ)).app M ≪≫
            (ModuleCat.extendScalarsComp φ ψ).app _ := Iso.ext ha
      have h1 := congrArg (fun e : _ ≅ _ => e.hom ≫ (ModuleCat.extendScalars ψ).map
        ((ModuleCat.extendScalars φ).map a) ≫ e.inv) hI
      simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
        Iso.app_hom, Iso.app_inv, Category.assoc] at h1
      simp only [Functor.map_comp, Category.assoc]
      refine h1.trans ?_
      erw [← reassoc_of% hn]
      erw [Iso.hom_inv_id_app_assoc]
    have key2 : ∀ {R S T : Type w} [CommRing R] [CommRing S] [CommRing T] (gR : k →+* R)
        (gS : k →+* S) (gT : k →+* T) (φ : R →+* S) (ψ : S →+* T) (h₁ : φ.comp gR = gS)
        (h₂ : ψ.comp gS = gT) (h₃ : (ψ.comp φ).comp gR = gT) (α : Aut (ω.baseChangeAlong gR)),
        ω.baseChangeAlongAutMap gR (ψ.comp φ) gT h₃ α =
          ω.baseChangeAlongAutMap gS ψ gT h₂ (ω.baseChangeAlongAutMap gR φ gS h₁ α) := by
      intro R S T _ _ _ gR gS gT φ ψ h₁ h₂ h₃ α
      subst h₁ h₂
      exact (key gR φ ψ α).symm
    ext α : 2
    exact key2 (algebraMap k R) (algebraMap k S) (algebraMap k T) (f.hom : R →+* S)
      (g.hom : S →+* T) f.hom.comp_algebraMap g.hom.comp_algebraMap (f ≫ g).hom.comp_algebraMap α

end FiberFunctorOver

end CategoryTheory

namespace LanglandsDual

variable {E : Type u} [CommRing E]

/-- An algebraic action `act_alg` of a topological group `Γ` (the Galois group `Γ_k`) on a group
functor `N : CommAlgCat E ⥤ GrpCat` (the functor of points of `Ĝ^T`): a homomorphism into the
natural automorphisms of `N` factoring through a finite continuous quotient of `Γ`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
structure AlgebraicAction (Γ : Type u) [Group Γ] [TopologicalSpace Γ]
    (N : CommAlgCat.{u} E ⥤ GrpCat.{u}) where
  /-- The action `γ ↦ act_alg(γ)`. -/
  toMonoidHom : Γ →* Aut N
  /-- The action factors through a finite quotient of `Γ`. -/
  finiteIndex_ker : toMonoidHom.ker.FiniteIndex
  /-- The action is continuous: its kernel is open. -/
  isOpen_ker : IsOpen (toMonoidHom.ker : Set Γ)

/-- A group functor `N` on commutative `E`-algebras preserves finite products: for a finite type
`ι` the map `N(R^ι) → N(R)^ι`, and for two algebras the map `N(R × S) → N(R) × N(S)`, both induced
by the projections, are bijective. (Binary products and the empty product `R^∅ = 0` generate all
finite products, so this is preservation of finite products.) The functor of points of a group
scheme, e.g. `Ĝ^T`, has this property.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
structure IsProductPreserving (N : CommAlgCat.{u} E ⥤ GrpCat.{u}) : Prop where
  bijective_pi (ι : Type u) [Fintype ι] (R : Type u) [CommRing R] [Algebra E R] :
    Function.Bijective fun n : N.obj (.of E (ι → R)) =>
      fun i => (N.map (CommAlgCat.ofHom (Pi.evalAlgHom E (fun _ => R) i))).hom n
  bijective_prod (R S : Type u) [CommRing R] [Algebra E R] [CommRing S] [Algebra E S] :
    Function.Bijective fun n : N.obj (.of E (R × S)) =>
      ((N.map (CommAlgCat.ofHom (AlgHom.fst E R S))).hom n,
        (N.map (CommAlgCat.ofHom (AlgHom.snd E R S))).hom n)

/-- `N(g ∘ f) = N(g) ∘ N(f)` on elements, for algebra maps.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem map_ofHom_comp_apply {N : CommAlgCat.{u} E ⥤ GrpCat.{u}} {A B C : Type u} [CommRing A]
    [Algebra E A] [CommRing B] [Algebra E B] [CommRing C] [Algebra E C] (f : A →ₐ[E] B)
    (g : B →ₐ[E] C) (x : N.obj (.of E A)) :
    (N.map (CommAlgCat.ofHom (g.comp f))).hom x =
      (N.map (CommAlgCat.ofHom g)).hom ((N.map (CommAlgCat.ofHom f)).hom x) := by
  rw [show CommAlgCat.ofHom (g.comp f) = CommAlgCat.ofHom f ≫ CommAlgCat.ofHom g from rfl,
    N.map_comp]
  rfl

namespace ProConstant

variable {R : Type*} [CommRing R]

/-- An idempotent lying in every prime ideal is zero.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem isIdempotentElem_eq_zero {e : R} (he : IsIdempotentElem e)
    (h : ∀ p : PrimeSpectrum R, e ∈ p.asIdeal) : e = 0 := by
  obtain ⟨n, hn⟩ := nilpotent_iff_mem_prime.2 fun J hJ => h ⟨J, hJ⟩
  cases n with
  | zero => rw [← mul_one e, ← pow_zero e, hn, mul_zero]
  | succ n => rwa [he.pow_succ_eq] at hn

/-- For idempotents `e, f`: if `D(f) ⊆ D(e)` then `e f = f`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem isIdempotentElem_mul_eq_right {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (h : ∀ p : PrimeSpectrum R, f ∉ p.asIdeal → e ∉ p.asIdeal) :
    e * f = f := by
  have h0 : f * (1 - e) = 0 := by
    refine isIdempotentElem_eq_zero (hf.mul he.one_sub) fun p => ?_
    by_cases hfp : f ∈ p.asIdeal
    · exact p.asIdeal.mul_mem_right _ hfp
    · refine p.asIdeal.mul_mem_left _ ?_
      have : e * (1 - e) ∈ p.asIdeal := by
        rw [mul_sub, mul_one, he.eq, sub_self]
        exact zero_mem _
      exact (p.isPrime.mem_or_mem this).resolve_left (h p hfp)
  linear_combination -h0

/-- Idempotents with the same basic open set are equal.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem isIdempotentElem_eq_of_forall_notMem {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (h : ∀ p : PrimeSpectrum R, e ∉ p.asIdeal ↔ f ∉ p.asIdeal) :
    e = f :=
  calc e = f * e := (isIdempotentElem_mul_eq_right hf he fun p hp => (h p).1 hp).symm
    _ = e * f := mul_comm _ _
    _ = f := isIdempotentElem_mul_eq_right he hf fun p hp => (h p).2 hp

variable {Q : Type*} [TopologicalSpace Q] [DiscreteTopology Q]

/-- The fibre `d⁻¹(q)` of a locally constant `d : Spec R → Q` is `D(e)` for an idempotent `e`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem exists_isIdempotentElem_fiber (d : C(PrimeSpectrum R, Q)) (q : Q) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ p : PrimeSpectrum R, e ∉ p.asIdeal ↔ d p = q := by
  obtain ⟨e, he, hU⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    ((isClopen_discrete {q}).preimage d.continuous)
  refine ⟨e, he, fun p => ?_⟩
  have := congrArg (p ∈ ·) hU
  simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
    PrimeSpectrum.mem_basicOpen, eq_iff_iff] at this
  exact this.symm

/-- The idempotent `e_q ∈ R` cutting out the clopen fibre `d⁻¹(q) = D(e_q)` of a locally constant
map `d : Spec R → Q`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
noncomputable def fiberIdempotent (d : C(PrimeSpectrum R, Q)) (q : Q) : R :=
  (exists_isIdempotentElem_fiber d q).choose

/-- `e_q` is idempotent.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem isIdempotentElem_fiberIdempotent (d : C(PrimeSpectrum R, Q)) (q : Q) :
    IsIdempotentElem (fiberIdempotent d q) :=
  (exists_isIdempotentElem_fiber d q).choose_spec.1

/-- `D(e_q) = d⁻¹(q)`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem fiberIdempotent_notMem_iff (d : C(PrimeSpectrum R, Q)) (q : Q) (p : PrimeSpectrum R) :
    fiberIdempotent d q ∉ p.asIdeal ↔ d p = q :=
  (exists_isIdempotentElem_fiber d q).choose_spec.2 p

/-- The idempotents of distinct fibres are orthogonal.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem fiberIdempotent_mul_of_ne (d : C(PrimeSpectrum R, Q)) {q q' : Q} (h : q ≠ q') :
    fiberIdempotent d q * fiberIdempotent d q' = 0 :=
  isIdempotentElem_eq_zero
    ((isIdempotentElem_fiberIdempotent d q).mul (isIdempotentElem_fiberIdempotent d q'))
    fun p => by
      by_contra hp
      exact h (((fiberIdempotent_notMem_iff d q p).1
        fun h' => hp (p.asIdeal.mul_mem_right _ h')).symm.trans
          ((fiberIdempotent_notMem_iff d q' p).1 fun h' => hp (p.asIdeal.mul_mem_left _ h')))

/-- The fibre idempotents sum to `1`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem sum_fiberIdempotent [Fintype Q] (d : C(PrimeSpectrum R, Q)) :
    ∑ q, fiberIdempotent d q = 1 := by
  classical
  have hs : ∀ q, (∑ q', fiberIdempotent d q') * fiberIdempotent d q = fiberIdempotent d q :=
    fun q => by
      rw [Finset.sum_mul, Finset.sum_eq_single q
        (fun q' _ h => fiberIdempotent_mul_of_ne d h) (by simp),
        (isIdempotentElem_fiberIdempotent d q).eq]
  have hsi : IsIdempotentElem (∑ q, fiberIdempotent d q) := by
    show _ * _ = _
    conv_lhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => hs q
  have h0 := isIdempotentElem_eq_zero hsi.one_sub fun p => by
    have hq := (fiberIdempotent_notMem_iff d (d p) p).2 rfl
    have : (1 - ∑ q, fiberIdempotent d q) * fiberIdempotent d (d p) ∈ p.asIdeal := by
      rw [sub_mul, one_mul, hs, sub_self]
      exact zero_mem _
    exact (p.isPrime.mem_or_mem this).resolve_right hq
  exact (sub_eq_zero.1 h0).symm

/-- The fibre idempotents of `d ∘ Spec f` are the images of those of `d`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem fiberIdempotent_comp_comap {S : Type*} [CommRing S] (f : R →+* S)
    (d : C(PrimeSpectrum R, Q)) (q : Q) :
    fiberIdempotent (d.comp ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩) q =
      f (fiberIdempotent d q) :=
  isIdempotentElem_eq_of_forall_notMem (isIdempotentElem_fiberIdempotent _ q)
    ((isIdempotentElem_fiberIdempotent d q).map f) fun p =>
      (fiberIdempotent_notMem_iff _ q p).trans
        (fiberIdempotent_notMem_iff d q (PrimeSpectrum.comap f p)).symm

/-- For `d'' = d · d'` pointwise, `e''_{q''} e_q e'_{q'}` is `e_q e'_{q'}` if `q'' = q q'` and
`0` otherwise.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem fiberIdempotent_mul_mul [Mul Q] [DecidableEq Q] {d d' d'' : C(PrimeSpectrum R, Q)}
    (hd : ∀ p, d'' p = d p * d' p) (q q' q'' : Q) :
    fiberIdempotent d'' q'' * (fiberIdempotent d q * fiberIdempotent d' q') =
      if q'' = q * q' then fiberIdempotent d q * fiberIdempotent d' q' else 0 := by
  have he := isIdempotentElem_fiberIdempotent d q
  have he' := isIdempotentElem_fiberIdempotent d' q'
  have he'' := isIdempotentElem_fiberIdempotent d'' q''
  split_ifs with h
  · refine isIdempotentElem_mul_eq_right he'' (he.mul he') fun p hp => ?_
    rw [fiberIdempotent_notMem_iff, hd, h,
      (fiberIdempotent_notMem_iff d q p).1 fun h' => hp (p.asIdeal.mul_mem_right _ h'),
      (fiberIdempotent_notMem_iff d' q' p).1 fun h' => hp (p.asIdeal.mul_mem_left _ h')]
  · refine isIdempotentElem_eq_zero (he''.mul (he.mul he')) fun p => ?_
    by_contra hp
    apply h
    have h1 := (fiberIdempotent_notMem_iff d'' q'' p).1
      fun h' => hp (p.asIdeal.mul_mem_right _ h')
    have h2 := (fiberIdempotent_notMem_iff d q p).1
      fun h' => hp (p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_right _ h'))
    have h3 := (fiberIdempotent_notMem_iff d' q' p).1
      fun h' => hp (p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_left _ h'))
    rw [← h1, hd, h2, h3]

variable (E : Type*) [CommRing E] [Algebra E R]

/-- The algebra map `R^Q → R`, `y ↦ Σ_q e_q y_q`, gluing along the clopen fibres of a locally
constant `d : Spec R → Q` (under `R ≅ Π_q R e_q` it is the diagonal of the components `y_q e_q`).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
noncomputable def fiberSum [Fintype Q] (d : C(PrimeSpectrum R, Q)) : (Q → R) →ₐ[E] R where
  toFun y := ∑ q, fiberIdempotent d q * y q
  map_one' := by simp only [Pi.one_apply, mul_one, sum_fiberIdempotent]
  map_mul' y z := by
    classical
    simp only [Pi.mul_apply]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single q (fun q' _ h => by
        rw [mul_mul_mul_comm, fiberIdempotent_mul_of_ne d h.symm, zero_mul]) (by simp),
      mul_mul_mul_comm, (isIdempotentElem_fiberIdempotent d q).eq]
  map_zero' := by simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  map_add' y z := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  commutes' r := by
    simp only [Pi.algebraMap_apply]
    rw [← Finset.sum_mul, sum_fiberIdempotent, one_mul]

/-- If `d` is constant with value `q₀`, gluing is evaluation at `q₀`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem fiberSum_eq_evalAlgHom [Fintype Q] {d : C(PrimeSpectrum R, Q)} {q₀ : Q}
    (hd : ∀ p, d p = q₀) : fiberSum E d = Pi.evalAlgHom E (fun _ => R) q₀ := by
  classical
  have h1 : fiberIdempotent d q₀ = 1 := by
    have := isIdempotentElem_mul_eq_right (isIdempotentElem_fiberIdempotent d q₀)
      IsIdempotentElem.one fun p _ => (fiberIdempotent_notMem_iff d q₀ p).2 (hd p)
    rwa [mul_one] at this
  have h0 : ∀ q, q ≠ q₀ → fiberIdempotent d q = 0 := fun q hq =>
    isIdempotentElem_eq_zero (isIdempotentElem_fiberIdempotent d q) fun p => by
      by_contra h
      exact hq (((fiberIdempotent_notMem_iff d q p).1 h).symm.trans (hd p))
  refine AlgHom.ext fun y => ?_
  show ∑ q, fiberIdempotent d q * y q = y q₀
  rw [Finset.sum_eq_single q₀ (fun q _ hq => by rw [h0 q hq, zero_mul]) (by simp), h1, one_mul]

/-- Gluing commutes with algebra maps `f : R → S` (along `d ∘ Spec f`).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem comp_fiberSum [Fintype Q] {S : Type*} [CommRing S] [Algebra E S] (f : R →ₐ[E] S)
    (d : C(PrimeSpectrum R, Q)) :
    f.comp (fiberSum E d) = (fiberSum E (d.comp ⟨PrimeSpectrum.comap (f : R →+* S),
      PrimeSpectrum.continuous_comap _⟩)).comp (f.compLeft Q) :=
  AlgHom.ext fun y => by
    show f (∑ q, fiberIdempotent d q * y q) = ∑ q, fiberIdempotent _ q * f (y q)
    simp only [map_sum, map_mul, fiberIdempotent_comp_comap, AlgHom.coe_toRingHom]

/-- For `d'' = d · d'` pointwise: `Σ_q e_q Σ_{q'} e'_{q'} y_{q q'} = Σ_{q''} e''_{q''} y_{q''}`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem sum_fiberIdempotent_mul [Group Q] [Fintype Q] {d d' d'' : C(PrimeSpectrum R, Q)}
    (hd : ∀ p, d'' p = d p * d' p) (y : Q → R) :
    ∑ q, fiberIdempotent d q * ∑ q', fiberIdempotent d' q' * y (q * q') =
      ∑ q'', fiberIdempotent d'' q'' * y q'' := by
  classical
  have key : ∀ q q', (∑ q'', fiberIdempotent d'' q'' * y q'') *
      (fiberIdempotent d q * fiberIdempotent d' q') =
        fiberIdempotent d q * (fiberIdempotent d' q' * y (q * q')) := by
    intro q q'
    rw [Finset.sum_mul]
    simp_rw [mul_right_comm _ (y _), fiberIdempotent_mul_mul hd, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  calc ∑ q, fiberIdempotent d q * ∑ q', fiberIdempotent d' q' * y (q * q')
      = ∑ q, ∑ q', (∑ q'', fiberIdempotent d'' q'' * y q'') *
          (fiberIdempotent d q * fiberIdempotent d' q') := by
        simp_rw [key, Finset.mul_sum]
    _ = (∑ q'', fiberIdempotent d'' q'' * y q'') *
          ((∑ q, fiberIdempotent d q) * ∑ q', fiberIdempotent d' q') := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
    _ = _ := by rw [sum_fiberIdempotent, sum_fiberIdempotent, mul_one, mul_one]

end ProConstant

namespace IsProductPreserving

variable {N : CommAlgCat.{u} E ⥤ GrpCat.{u}} (hN : IsProductPreserving N)

/-- The isomorphism `N(R^ι) ≃* N(R)^ι` of a product-preserving group functor.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
noncomputable def piEquiv (ι : Type u) [Fintype ι] (R : Type u) [CommRing R] [Algebra E R] :
    N.obj (.of E (ι → R)) ≃* (ι → N.obj (.of E R)) :=
  MulEquiv.ofBijective
    (MonoidHom.pi fun i => (N.map (CommAlgCat.ofHom (Pi.evalAlgHom E (fun _ => R) i))).hom)
    (hN.bijective_pi ι R)

/-- Gluing points of `N` along an algebra map `m : R^ι → R`: `x ↦ N(m)(x)`, with
`x ∈ N(R)^ι = N(R^ι)`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
noncomputable def piecewise {ι : Type u} [Fintype ι] {R : Type u} [CommRing R] [Algebra E R]
    (m : (ι → R) →ₐ[E] R) : (ι → N.obj (.of E R)) →* N.obj (.of E R) :=
  (N.map (CommAlgCat.ofHom m)).hom.comp (hN.piEquiv ι R).symm.toMonoidHom

variable {ι : Type u} [Fintype ι] {R : Type u} [CommRing R] [Algebra E R]

/-- Gluing along the `i`-th projection picks the `i`-th point.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem piecewise_evalAlgHom (i : ι) (x : ι → N.obj (.of E R)) :
    hN.piecewise (Pi.evalAlgHom E (fun _ => R) i) x = x i :=
  congrFun ((hN.piEquiv ι R).apply_symm_apply x) i

/-- Gluing glued points: `m ∘ (g_i)_i` glues at once.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem piecewise_piecewise {κ : Type u} [Fintype κ] (m : (ι → R) →ₐ[E] R)
    (g : ι → (κ → R) →ₐ[E] R) (x : κ → N.obj (.of E R)) :
    hN.piecewise m (fun i => hN.piecewise (g i) x) = hN.piecewise (m.comp (AlgHom.pi g)) x := by
  have h : (hN.piEquiv ι R).symm (fun i => hN.piecewise (g i) x) =
      (N.map (CommAlgCat.ofHom (AlgHom.pi g))).hom ((hN.piEquiv κ R).symm x) := by
    rw [MulEquiv.symm_apply_eq]
    funext i
    show (N.map (CommAlgCat.ofHom (g i))).hom _ = _
    rw [show g i = (Pi.evalAlgHom E (fun _ => R) i).comp (AlgHom.pi g) from
      AlgHom.ext fun _ => rfl, map_ofHom_comp_apply]
    rfl
  show (N.map (CommAlgCat.ofHom m)).hom ((hN.piEquiv ι R).symm _) =
    (N.map (CommAlgCat.ofHom (m.comp (AlgHom.pi g)))).hom ((hN.piEquiv κ R).symm x)
  rw [h, map_ofHom_comp_apply]

/-- Gluing commutes with natural endomorphisms of `N`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem app_piecewise (τ : N ⟶ N) (m : (ι → R) →ₐ[E] R) (x : ι → N.obj (.of E R)) :
    (τ.app (.of E R)).hom (hN.piecewise m x) =
      hN.piecewise m (fun i => (τ.app (.of E R)).hom (x i)) := by
  have h : (τ.app (.of E (ι → R))).hom ((hN.piEquiv ι R).symm x) =
      (hN.piEquiv ι R).symm (fun i => (τ.app (.of E R)).hom (x i)) := by
    rw [MulEquiv.eq_symm_apply]
    funext i
    have := congrArg (fun φ => GrpCat.Hom.hom φ ((hN.piEquiv ι R).symm x))
      (τ.naturality (CommAlgCat.ofHom (Pi.evalAlgHom E (fun _ => R) i)))
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply] at this
    exact this.symm.trans (congrArg (τ.app (.of E R)).hom
      (congrFun ((hN.piEquiv ι R).apply_symm_apply x) i))
  show (τ.app (.of E R)).hom ((N.map (CommAlgCat.ofHom m)).hom ((hN.piEquiv ι R).symm x)) =
    (N.map (CommAlgCat.ofHom m)).hom ((hN.piEquiv ι R).symm _)
  rw [← h]
  have := congrArg (fun φ => GrpCat.Hom.hom φ ((hN.piEquiv ι R).symm x))
    (τ.naturality (CommAlgCat.ofHom m))
  simp only [GrpCat.hom_comp, MonoidHom.comp_apply] at this
  exact this

/-- Gluing is natural in the algebra: for `f : R → S` with `f ∘ m = m' ∘ f^ι`,
`N(f)(glue_m x) = glue_{m'}(N(f) ∘ x)`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem map_piecewise {S : Type u} [CommRing S] [Algebra E S] (f : R →ₐ[E] S)
    (m : (ι → R) →ₐ[E] R) (m' : (ι → S) →ₐ[E] S) (h : f.comp m = m'.comp (f.compLeft ι))
    (x : ι → N.obj (.of E R)) :
    (N.map (CommAlgCat.ofHom f)).hom (hN.piecewise m x) =
      hN.piecewise m' (fun i => (N.map (CommAlgCat.ofHom f)).hom (x i)) := by
  have h' : (N.map (CommAlgCat.ofHom (f.compLeft ι))).hom ((hN.piEquiv ι R).symm x) =
      (hN.piEquiv ι S).symm (fun i => (N.map (CommAlgCat.ofHom f)).hom (x i)) := by
    rw [MulEquiv.eq_symm_apply]
    funext i
    show (N.map (CommAlgCat.ofHom (Pi.evalAlgHom E (fun _ => S) i))).hom _ = _
    rw [← map_ofHom_comp_apply, show (Pi.evalAlgHom E (fun _ => S) i).comp (f.compLeft ι) =
      f.comp (Pi.evalAlgHom E (fun _ => R) i) from AlgHom.ext fun _ => rfl,
      map_ofHom_comp_apply]
    exact congrArg (N.map (CommAlgCat.ofHom f)).hom
      (congrFun ((hN.piEquiv ι R).apply_symm_apply x) i)
  show (N.map (CommAlgCat.ofHom f)).hom
      ((N.map (CommAlgCat.ofHom m)).hom ((hN.piEquiv ι R).symm x)) =
    (N.map (CommAlgCat.ofHom m')).hom ((hN.piEquiv ι S).symm _)
  rw [← h', ← map_ofHom_comp_apply, ← map_ofHom_comp_apply, h]

end IsProductPreserving

namespace AlgebraicAction

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {N : CommAlgCat.{u} E ⥤ GrpCat.{u}}

/-- The action `Γ → Aut(N(R))` on the `R`-points of `N`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
def toMulAut (a : AlgebraicAction Γ N) (R : CommAlgCat.{u} E) : Γ →* MulAut (N.obj R) where
  toFun γ := ((a.toMonoidHom γ).app R).groupIsoToMulEquiv
  map_one' := by ext x; rw [map_one]; rfl
  map_mul' γ δ := by ext x; rw [map_mul]; rfl

/-- The finite quotient `Γ / ker act_alg` through which the action factors.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
abbrev FiniteQuotient (a : AlgebraicAction Γ N) : Type u :=
  Γ ⧸ a.toMonoidHom.ker

/-- `Γ / ker act_alg` is discrete, the kernel being open.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
instance [IsTopologicalGroup Γ] (a : AlgebraicAction Γ N) : DiscreteTopology a.FiniteQuotient :=
  QuotientGroup.discreteTopology a.isOpen_ker

/-- `Γ / ker act_alg` is finite.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
noncomputable instance (a : AlgebraicAction Γ N) : Fintype a.FiniteQuotient :=
  haveI := a.finiteIndex_ker
  Fintype.ofFinite _

/-- The action of the finite quotient, `Γ / ker act_alg →* Aut N`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
def quotientHom (a : AlgebraicAction Γ N) : a.FiniteQuotient →* Aut N :=
  QuotientGroup.lift _ a.toMonoidHom le_rfl

/-- A point `c : Spec R → Γ` of the pro-constant group, reduced modulo `ker act_alg`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
def reduce (a : AlgebraicAction Γ N) {R : Type u} [CommRing R] (c : C(PrimeSpectrum R, Γ)) :
    C(PrimeSpectrum R, a.FiniteQuotient) :=
  ⟨fun p => QuotientGroup.mk (c p), QuotientGroup.continuous_mk.comp c.continuous⟩

variable [IsTopologicalGroup Γ] (a : AlgebraicAction Γ N) (hN : IsProductPreserving N)

/-- The action of an `R`-point `c ∈ C(Spec R, Γ)` of the pro-constant group on `N(R)`: on the
clopen piece of `Spec R` where `c ≡ γ mod ker`, it is `act_alg(γ)`. As a formula,
`n ↦ N(Σ_q e_q y_q)((act_alg(q) n)_q)` with `e_q` the idempotents of the pieces.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
noncomputable def proConstSMul (R : Type u) [CommRing R] [Algebra E R]
    (c : C(PrimeSpectrum R, Γ)) : N.obj (.of E R) →* N.obj (.of E R) :=
  (hN.piecewise (ProConstant.fiberSum E (a.reduce c))).comp
    (MonoidHom.pi fun q => ((a.quotientHom q).hom.app (.of E R)).hom)

variable {R : Type u} [CommRing R] [Algebra E R]

omit [IsTopologicalGroup Γ] in
/-- `act(q q') = act(q) ∘ act(q')` on points.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem quotientHom_mul_apply (q q' : a.FiniteQuotient) (n : N.obj (.of E R)) :
    ((a.quotientHom (q * q')).hom.app (.of E R)).hom n =
      ((a.quotientHom q).hom.app (.of E R)).hom (((a.quotientHom q').hom.app (.of E R)).hom n) := by
  rw [map_mul]
  rfl

/-- The piecewise action is multiplicative in `c`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem proConstSMul_mul (c c' : C(PrimeSpectrum R, Γ)) (n : N.obj (.of E R)) :
    a.proConstSMul hN R (c * c') n = a.proConstSMul hN R c (a.proConstSMul hN R c' n) := by
  have hR : a.proConstSMul hN R c (a.proConstSMul hN R c' n) =
      hN.piecewise (ProConstant.fiberSum E (a.reduce c)) (fun q =>
        hN.piecewise (ProConstant.fiberSum E (a.reduce c')) (fun q' =>
          hN.piecewise (Pi.evalAlgHom E (fun _ => R) (q * q'))
            (fun q'' => ((a.quotientHom q'').hom.app (.of E R)).hom n))) := by
    show hN.piecewise _ (fun q => ((a.quotientHom q).hom.app _).hom (hN.piecewise _ _)) = _
    congr 1
    funext q
    rw [hN.app_piecewise]
    congr 1
    funext q'
    rw [hN.piecewise_evalAlgHom, quotientHom_mul_apply]
    rfl
  rw [hR]
  simp_rw [hN.piecewise_piecewise]
  show hN.piecewise (ProConstant.fiberSum E (a.reduce (c * c'))) _ = _
  rw [show ProConstant.fiberSum E (a.reduce (c * c')) =
      (ProConstant.fiberSum E (a.reduce c)).comp (AlgHom.pi fun q =>
        (ProConstant.fiberSum E (a.reduce c')).comp
          (AlgHom.pi fun q' => Pi.evalAlgHom E (fun _ => R) (q * q'))) from
    AlgHom.ext fun y => (ProConstant.sum_fiberIdempotent_mul (d := a.reduce c)
      (d' := a.reduce c') (d'' := a.reduce (c * c')) (fun _ => rfl) y).symm]
  rfl

/-- The constant point `1` acts trivially.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem proConstSMul_one (n : N.obj (.of E R)) : a.proConstSMul hN R 1 n = n := by
  show hN.piecewise (ProConstant.fiberSum E (a.reduce 1)) _ = n
  rw [ProConstant.fiberSum_eq_evalAlgHom E (q₀ := 1) (fun _ => rfl), hN.piecewise_evalAlgHom]
  show ((a.quotientHom 1).hom.app _).hom n = n
  rw [map_one]
  rfl

/-- The piecewise action is natural in the algebra.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
theorem map_proConstSMul {S : Type u} [CommRing S] [Algebra E S] (f : R →ₐ[E] S)
    (c : C(PrimeSpectrum R, Γ)) (n : N.obj (.of E R)) :
    (N.map (CommAlgCat.ofHom f)).hom (a.proConstSMul hN R c n) =
      a.proConstSMul hN S (c.comp ⟨PrimeSpectrum.comap (f : R →+* S),
        PrimeSpectrum.continuous_comap _⟩) ((N.map (CommAlgCat.ofHom f)).hom n) := by
  show (N.map (CommAlgCat.ofHom f)).hom (hN.piecewise (ProConstant.fiberSum E (a.reduce c)) _) =
    hN.piecewise (ProConstant.fiberSum E ((a.reduce c).comp ⟨PrimeSpectrum.comap (f : R →+* S),
      PrimeSpectrum.continuous_comap _⟩)) _
  rw [hN.map_piecewise f _ _ (ProConstant.comp_fiberSum E f (a.reduce c))]
  congr 1
  funext q
  have := congrArg (fun φ => GrpCat.Hom.hom φ n)
    ((a.quotientHom q).hom.naturality (CommAlgCat.ofHom f))
  simp only [GrpCat.hom_comp, MonoidHom.comp_apply] at this
  exact this.symm

variable (R) in
/-- The action `C(Spec R, Γ) →* Aut(N(R))` of the `R`-points of the pro-constant group `Γ` on
`N(R)`, piecewise through `Γ / ker act_alg`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
noncomputable def toMulAutProConst : C(PrimeSpectrum R, Γ) →* MulAut (N.obj (.of E R)) where
  toFun c :=
    { toFun := a.proConstSMul hN R c
      invFun := a.proConstSMul hN R c⁻¹
      left_inv n := by rw [← proConstSMul_mul, inv_mul_cancel, proConstSMul_one]
      right_inv n := by rw [← proConstSMul_mul, mul_inv_cancel, proConstSMul_one]
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext (a.proConstSMul_one hN)
  map_mul' c c' := MulEquiv.ext (a.proConstSMul_mul hN c c')

/-- The pro-algebraic group `ᴸG^T := Ĝ^T ⋊_{act_alg} Γ`, as a group functor: for `Γ` profinite and
`N = Ĝ^T` preserving finite products, on a commutative `E`-algebra `R` it is
`N(R) ⋊ C(Spec R, Γ)`, where `C(Spec R, Γ)` are the `R`-points of the pro-constant group scheme
`Γ = lim_V Γ/V`, acting on `N(R)` by `act_alg` piecewise on `Spec R`; so `γ n γ⁻¹ = act_alg(γ)(n)`
for constant `γ`. These are the `R`-points of `lim_V (Ĝ^T ⋊ Γ/V)`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §5.5,
unnumbered (p. 78).
Catalogue: rt-def-pro-algebraic-group-l-g-t. -/
noncomputable def lGroup [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] :
    CommAlgCat.{u} E ⥤ GrpCat.{u} where
  obj R := GrpCat.of (N.obj R ⋊[a.toMulAutProConst hN R] C(PrimeSpectrum R, Γ))
  map {R S} f := GrpCat.ofHom (SemidirectProduct.map (N.map f).hom
    (ContinuousMap.compMonoidHom'
      ⟨PrimeSpectrum.comap (f.hom : R →+* S), PrimeSpectrum.continuous_comap _⟩)
    fun c => by
      ext n
      exact a.map_proConstSMul hN f.hom c n)
  map_id R := by
    apply GrpCat.ext
    intro x
    refine SemidirectProduct.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (N.map_id R) x.left
    · ext p
      rfl
  map_comp f g := by
    apply GrpCat.ext
    intro x
    refine SemidirectProduct.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (N.map_comp f g) x.left
    · ext p
      rfl

end AlgebraicAction

end LanglandsDual

namespace HopfAlgebra

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H]

/-- A Hodge representation of weight `w` of a pro-algebraic group `𝔊 = Spec H` with `U(1)`-action
(comorphisms `act t`): a representation `p : 𝔊 → GL(V)` (an `H`-comodule structure `δ` on the
finite-dimensional space `V`) with a decomposition `V = ⊕_{p+q=w} V^{p,q}`, such that `U(1)`
acting on `V` by `t(v) = t^q v` on `V^{p,q}` satisfies `p(t·γ)(t(v)) = t(p(γ)(v))`.
See more: Simpson, Higgs bundles and local systems (1992), §5, unnumbered, prose (p. 63).
Catalogue: rt-def-hodge-representation. -/
structure HodgeRepresentation (act : Circle → H ≃ₐc[ℂ] H) (w : ℤ) (V : Type*) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] where
  /-- The coaction `δ : V → V ⊗ H` of the representation `p`. -/
  coaction : V →ₗ[ℂ] V ⊗[ℂ] H
  coassoc : (TensorProduct.assoc ℂ V H H).toLinearMap ∘ₗ coaction.rTensor H ∘ₗ coaction =
    (Coalgebra.comul (R := ℂ) (A := H)).lTensor V ∘ₗ coaction
  counit : (Coalgebra.counit (R := ℂ) (A := H)).lTensor V ∘ₗ coaction =
    (TensorProduct.rid ℂ V).symm.toLinearMap
  /-- The Hodge decomposition `V = ⊕_{p+q=w} V^{p,q}`. -/
  hodge : {pq : ℤ × ℤ // pq.1 + pq.2 = w} → Submodule ℂ V
  isInternal : DirectSum.IsInternal hodge
  /-- The action `v ↦ t(v)` of `t ∈ U(1)` on `V`. -/
  circleAction : Circle → V →ₗ[ℂ] V
  circleAction_apply (t : Circle) (i : {pq : ℤ × ℤ // pq.1 + pq.2 = w}) (v : V) :
    v ∈ hodge i → circleAction t v = ((t ^ i.1.2 : Circle) : ℂ) • v
  compat (t : Circle) :
    ((act t).toLinearMap.lTensor V) ∘ₗ coaction ∘ₗ circleAction t =
      (circleAction t).rTensor H ∘ₗ coaction

end HopfAlgebra
