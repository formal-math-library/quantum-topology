/-
Two injective resolutions of a comodule give the same groups Cotor and Ext.
-/
import Canon.RingTheory.Coalgebra.ComoduleCategory
import Mathlib.Algebra.Homology.Homotopy

/-!
# Comparison of injective resolutions of a comodule

The groups `Cotor` and `Ext` of comodules over a coalgebra over a commutative ring are the
cohomology of complexes built from an injective resolution.  Any two resolutions of a comodule are
homotopy equivalent through comodule maps, so the groups do not depend on the resolution.

## Main results

* `AdditionalLemmas.exists_comp_eq`: a comodule map that vanishes on the kernel of a split comodule map
  `d` factors through `d` if its target is injective.
* `AdditionalLemmas.nonempty_homotopyEquiv`: the comparison of two resolutions.
* `AdditionalLemmas.nonempty_cotor_iso`, `AdditionalLemmas.nonempty_ext_iso`: the groups are the same.
-/

open CategoryTheory Coalgebra
open scoped TensorProduct

universe u v w w'

noncomputable section

namespace AdditionalLemmas

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

section Extension

variable {X Y Z : Type w} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z] {P : LeftComodule R C X} {Q : LeftComodule R C Y}
  {J : LeftComodule R C Z}

/-- **Maps to an injective comodule extend**: if the comodule map `d` has a linear map `h` backwards
with `d ∘ h ∘ d = d`, then every comodule map `g` to an injective comodule that vanishes on the
kernel of `d` factors through `d`. -/
theorem exists_comp_eq (hJ : J.IsInjective) {d : X →ₗ[R] Y} (hd : d ∈ P.hom Q)
    (hh : ∃ h : Y →ₗ[R] X, d ∘ₗ h ∘ₗ d = d) {g : X →ₗ[R] Z} (hg : g ∈ P.hom J)
    (hker : LinearMap.ker d ≤ LinearMap.ker g) : ∃ g' ∈ Q.hom J, g' ∘ₗ d = g := by
  obtain ⟨V, _, _, i, p, hpi, hi, hp⟩ := hJ
  obtain ⟨h, hh⟩ := hh
  have hd' : Q.coact ∘ₗ d = d.lTensor C ∘ₗ P.coact := hd
  have hg' : J.coact ∘ₗ g = g.lTensor C ∘ₗ P.coact := hg
  have hi' : extCoact C V ∘ₗ i = i.lTensor C ∘ₗ J.coact := hi
  have hp' : J.coact ∘ₗ p = p.lTensor C ∘ₗ extCoact C V := hp
  have hQ : extCoact C Y ∘ₗ Q.coact = Q.coact.lTensor C ∘ₗ Q.coact := Q.coassoc
  obtain ⟨φ, hφ⟩ : ∃ φ : Y →ₗ[R] V, φ ∘ₗ d = contr C V ∘ₗ i ∘ₗ g := by
    refine ⟨contr C V ∘ₗ i ∘ₗ g ∘ₗ h, LinearMap.ext fun x => ?_⟩
    have h1 : h (d x) - x ∈ LinearMap.ker d := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hh x
    have h2 : g (h (d x)) = g x := by
      rw [← sub_eq_zero, ← map_sub]
      exact hker h1
    simp [h2]
  refine ⟨p ∘ₗ φ.lTensor C ∘ₗ Q.coact, ?_, ?_⟩
  · change J.coact ∘ₗ p ∘ₗ φ.lTensor C ∘ₗ Q.coact =
      (p ∘ₗ φ.lTensor C ∘ₗ Q.coact).lTensor C ∘ₗ Q.coact
    calc _ = p.lTensor C ∘ₗ (extCoact C V ∘ₗ φ.lTensor C) ∘ₗ Q.coact := by
          rw [← LinearMap.comp_assoc, hp']
          rfl
      _ = p.lTensor C ∘ₗ (φ.lTensor C).lTensor C ∘ₗ Q.coact.lTensor C ∘ₗ Q.coact := by
          rw [extCoact_comp_lTensor, LinearMap.comp_assoc, hQ]
      _ = _ := by
          rw [LinearMap.lTensor_comp, LinearMap.lTensor_comp]
          rfl
  · calc _ = p ∘ₗ φ.lTensor C ∘ₗ d.lTensor C ∘ₗ P.coact := by
          rw [← hd']
          rfl
      _ = p ∘ₗ (φ ∘ₗ d).lTensor C ∘ₗ P.coact := by
          rw [LinearMap.lTensor_comp]
          rfl
      _ = p ∘ₗ (contr C V).lTensor C ∘ₗ i.lTensor C ∘ₗ g.lTensor C ∘ₗ P.coact := by
          rw [hφ, LinearMap.lTensor_comp, LinearMap.lTensor_comp]
          rfl
      _ = p ∘ₗ (contr C V).lTensor C ∘ₗ (i.lTensor C ∘ₗ J.coact) ∘ₗ g := by
          rw [← hg']
          rfl
      _ = (p ∘ₗ ((contr C V).lTensor C ∘ₗ extCoact C V) ∘ₗ i) ∘ₗ g := by
          rw [← hi']
          rfl
      _ = g := by
          rw [lTensor_contr_comp_extCoact, LinearMap.id_comp, hpi, LinearMap.id_comp]

end Extension

section Category

/-- The maps between two comodules form a group, and composition is bilinear. -/
@[reducible] def preadditive : Preadditive (ComodCat.{w} R C) where
  homGroup P Q := inferInstanceAs (AddCommGroup (P.comodule.hom Q.comodule))
  add_comp _ _ _ f f' g := Subtype.ext (LinearMap.comp_add f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (LinearMap.add_comp f.1 g'.1 g.1)

attribute [local instance] preadditive

variable {N : Type w} [AddCommGroup N] [Module R N] {Q : LeftComodule R C N}

/-- The differentials of an injective resolution are comodule maps. -/
theorem d_mem_hom (I : Q.InjectiveResolution) (i j : ℕ) :
    (I.X.d i j).hom ∈ (I.comod i).hom (I.comod j) := by
  by_cases h : i + 1 = j
  · subst h
    exact I.d_mem_hom i
  · rw [I.X.shape i j h]
    exact zero_mem _

/-- The complex of comodules `X⁰ → X¹ → ⋯` of an injective resolution. -/
def complex (I : Q.InjectiveResolution) : CochainComplex (ComodCat.{w} R C) ℕ where
  X s := ⟨I.X.X s, I.comod s⟩
  d i j := ⟨(I.X.d i j).hom, d_mem_hom I i j⟩
  shape i j h := Subtype.ext (congrArg ModuleCat.Hom.hom (I.X.shape i j h))
  d_comp_d' i j k _ _ := Subtype.ext (congrArg ModuleCat.Hom.hom (I.X.d_comp_d i j k))

/-- A comodule map from a term of a resolution to an injective comodule factors through the next
differential if it vanishes on its kernel. -/
theorem exists_d_comp_eq (I : Q.InjectiveResolution) {J : ComodCat.{w} R C}
    (hJ : J.comodule.IsInjective) (s : ℕ) (g : (complex I).X s ⟶ J)
    (hg : LinearMap.ker (I.X.d s (s + 1)).hom ≤ LinearMap.ker g.1) :
    ∃ g' : (complex I).X (s + 1) ⟶ J, (complex I).d s (s + 1) ≫ g' = g :=
  have ⟨g', hg', h⟩ := exists_comp_eq hJ (I.d_mem_hom s) (I.split s) g.2 hg
  ⟨⟨g', hg'⟩, Subtype.ext h⟩

/-- The same in positive degrees, where the kernel is the image of the differential before. -/
theorem exists_d_succ_comp_eq (I : Q.InjectiveResolution) {J : ComodCat.{w} R C}
    (hJ : J.comodule.IsInjective) (s : ℕ) (g : (complex I).X (s + 1) ⟶ J)
    (hg : (complex I).d s (s + 1) ≫ g = 0) :
    ∃ g' : (complex I).X (s + 2) ⟶ J, (complex I).d (s + 1) (s + 2) ≫ g' = g := by
  refine exists_d_comp_eq I hJ (s + 1) g ?_
  rw [I.exact s]
  rintro _ ⟨x, rfl⟩
  exact LinearMap.congr_fun (congrArg Subtype.val hg) x

/-- The coaugmentation of a resolution splits. -/
theorem exists_ι_comp_comp_eq (I : Q.InjectiveResolution) :
    ∃ r : I.X.X 0 →ₗ[R] N, I.ι ∘ₗ r ∘ₗ I.ι = I.ι := by
  obtain ⟨h, hh⟩ := I.split 0
  have hd (x : I.X.X 0) : x - h ((I.X.d 0 1).hom x) ∈ LinearMap.range I.ι := by
    rw [← I.exact_zero, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (LinearMap.congr_fun hh x).symm
  refine ⟨(LinearEquiv.ofInjective I.ι I.ι_injective).symm.toLinearMap ∘ₗ
    (LinearMap.id - h ∘ₗ (I.X.d 0 1).hom).codRestrict _ hd, LinearMap.ext fun n => ?_⟩
  have h0 : (I.X.d 0 1).hom (I.ι n) = 0 := by
    have : I.ι n ∈ LinearMap.ker (I.X.d 0 1).hom := I.exact_zero ▸ LinearMap.mem_range_self _ n
    exact this
  have h1 := congrArg Subtype.val ((LinearEquiv.ofInjective I.ι I.ι_injective).apply_symm_apply
    ((LinearMap.id - h ∘ₗ (I.X.d 0 1).hom).codRestrict _ hd (I.ι n)))
  refine h1.trans ?_
  change I.ι n - h ((I.X.d 0 1).hom (I.ι n)) = I.ι n
  rw [h0, map_zero, sub_zero]

/-- The composite of the coaugmentation and the first differential is zero. -/
theorem range_ι_le (I : Q.InjectiveResolution) {Z : Type w} [AddCommGroup Z] [Module R Z]
    (g : I.X.X 0 →ₗ[R] Z) (hg : g ∘ₗ I.ι = 0) :
    LinearMap.ker (I.X.d 0 1).hom ≤ LinearMap.ker g := by
  rw [I.exact_zero]
  rintro _ ⟨n, rfl⟩
  exact LinearMap.congr_fun hg n

/-- **Comparison of resolutions**: there is a map of complexes of comodules over the identity. -/
theorem exists_hom (I I' : Q.InjectiveResolution) :
    ∃ f : complex I ⟶ complex I', (f.f 0).1 ∘ₗ I.ι = I'.ι := by
  obtain ⟨f₀, hf₀, h₀⟩ := exists_comp_eq (I'.injective 0) I.ι_mem_hom (exists_ι_comp_comp_eq I)
    I'.ι_mem_hom (by rw [LinearMap.ker_eq_bot.2 I.ι_injective]; exact bot_le)
  let z : (complex I).X 0 ⟶ (complex I').X 0 := ⟨f₀, hf₀⟩
  have hz : ((z ≫ (complex I').d 0 1).1) ∘ₗ I.ι = 0 := by
    change ((I'.X.d 0 1).hom ∘ₗ f₀) ∘ₗ I.ι = 0
    rw [LinearMap.comp_assoc, h₀, LinearMap.range_le_ker_iff.1 I'.exact_zero.ge]
  obtain ⟨o, ho⟩ := exists_d_comp_eq I (J := (complex I').X 1) (I'.injective 1) 0
    (z ≫ (complex I').d 0 1) (range_ι_le I _ hz)
  refine ⟨CochainComplex.mkHom _ _ z o ho.symm fun n p => ?_, h₀⟩
  have h := exists_d_succ_comp_eq I (J := (complex I').X (n + 2)) (I'.injective (n + 2)) n
    (p.2.1 ≫ (complex I').d (n + 1) (n + 2)) (by
      rw [← Category.assoc, ← p.2.2, Category.assoc, HomologicalComplex.d_comp_d, Limits.comp_zero])
  exact ⟨h.choose, h.choose_spec.symm⟩

/-- A map of resolutions that vanishes on the coaugmentation is null homotopic. -/
theorem nonempty_homotopy {I I' : Q.InjectiveResolution} (e : complex I ⟶ complex I')
    (he : (e.f 0).1 ∘ₗ I.ι = 0) : Nonempty (Homotopy e 0) := by
  obtain ⟨z, hz⟩ := exists_d_comp_eq I (J := (complex I').X 0) (I'.injective 0) 0 (e.f 0)
    (range_ι_le I _ he)
  obtain ⟨o, ho⟩ := exists_d_succ_comp_eq I (J := (complex I').X 1) (I'.injective 1) 0
    (e.f 1 - z ≫ (complex I').d 0 1) (by
      rw [Preadditive.comp_sub, ← Category.assoc, hz, e.comm, sub_self])
  refine ⟨Homotopy.mkCoinductive e z hz.symm o (by rw [ho]; abel) fun n ⟨a, b, hp⟩ => ?_⟩
  have h := exists_d_succ_comp_eq I (J := (complex I').X (n + 2)) (I'.injective (n + 2)) (n + 1)
    (e.f (n + 2) - b ≫ (complex I').d (n + 1) (n + 2)) (by
      rw [Preadditive.comp_sub, ← e.comm, hp, Preadditive.add_comp, Category.assoc,
        HomologicalComplex.d_comp_d, Limits.comp_zero, zero_add, Category.assoc, sub_self])
  exact ⟨h.choose, by rw [h.choose_spec]; abel⟩

/-- **Two injective resolutions of a comodule are homotopy equivalent** as complexes of
comodules. -/
theorem nonempty_homotopyEquiv (I I' : Q.InjectiveResolution) :
    Nonempty (HomotopyEquiv (complex I) (complex I')) := by
  obtain ⟨f, hf⟩ := exists_hom I I'
  obtain ⟨g, hg⟩ := exists_hom I' I
  obtain ⟨h⟩ := nonempty_homotopy (f ≫ g - 𝟙 _) (LinearMap.ext fun n => sub_eq_zero.2
    ((congrArg (g.f 0).1 (LinearMap.congr_fun hf n)).trans (LinearMap.congr_fun hg n)))
  obtain ⟨h'⟩ := nonempty_homotopy (g ≫ f - 𝟙 _) (LinearMap.ext fun n => sub_eq_zero.2
    ((congrArg (f.f 0).1 (LinearMap.congr_fun hg n)).trans (LinearMap.congr_fun hf n)))
  exact ⟨⟨f, g, Homotopy.equivSubZero.symm h, Homotopy.equivSubZero.symm h'⟩⟩

/-- The functor `Hom_C(L, -)` from comodules to modules. -/
def homFunctor {L : Type w'} [AddCommGroup L] [Module R L] (P : LeftComodule R C L) :
    ComodCat.{w} R C ⥤ ModuleCat.{max w' w} R where
  obj S := ModuleCat.of R (P.hom S.comodule)
  map {S T} f := ModuleCat.ofHom ((LinearMap.llcomp R L S.carrier T.carrier f.1).restrict
    fun g hg => by
      have hf : T.comodule.coact ∘ₗ f.1 = f.1.lTensor C ∘ₗ S.comodule.coact := f.2
      have hg' : S.comodule.coact ∘ₗ g = g.lTensor C ∘ₗ P.coact := hg
      change T.comodule.coact ∘ₗ f.1 ∘ₗ g = (f.1 ∘ₗ g).lTensor C ∘ₗ P.coact
      rw [← LinearMap.comp_assoc, hf, LinearMap.comp_assoc, hg', LinearMap.lTensor_comp,
        LinearMap.comp_assoc])

/-- The functor `M □_C -` from comodules to modules. -/
def cotensorFunctor {M : Type w'} [AddCommGroup M] [Module R M] (P : RightComodule R C M) :
    ComodCat.{w} R C ⥤ ModuleCat.{max w' w} R where
  obj S := ModuleCat.of R (P.cotensor S.comodule)
  map {S T} f := ModuleCat.ofHom ((f.1.lTensor M).restrict fun x hx => by
    have hf : T.comodule.coact ∘ₗ f.1 = f.1.lTensor C ∘ₗ S.comodule.coact := f.2
    have hx' : TensorProduct.assoc R M C _ (P.coact.rTensor _ x) =
      S.comodule.coact.lTensor M x := hx
    have hn (y : M ⊗[R] S.carrier) : TensorProduct.assoc R M C _
        (P.coact.rTensor _ (f.1.lTensor M y)) =
        (f.1.lTensor C).lTensor M (TensorProduct.assoc R M C _ (P.coact.rTensor _ y)) := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp_all
      | tmul m y =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
        induction P.coact m using TensorProduct.induction_on <;>
          simp_all [TensorProduct.add_tmul]
    change TensorProduct.assoc R M C _ (P.coact.rTensor _ (f.1.lTensor M x)) =
      T.comodule.coact.lTensor M (f.1.lTensor M x)
    rw [hn, hx', ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      ← LinearMap.lTensor_comp, hf])
  map_id S := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (LinearMap.lTensor_id M S.carrier) x.1))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (LinearMap.lTensor_comp M g.1 f.1) x.1))

instance {L : Type w'} [AddCommGroup L] [Module R L] (P : LeftComodule R C L) :
    (homFunctor.{u, v, w, w'} P).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (LinearMap.add_comp x.1 g.1 f.1))

instance {M : Type w'} [AddCommGroup M] [Module R M] (P : RightComodule R C M) :
    (cotensorFunctor.{u, v, w, w'} P).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (LinearMap.lTensor_add M f.1 g.1) x.1))

/-- **The groups `Ext` do not depend on the injective resolution.** -/
theorem nonempty_ext_iso {L : Type w'} [AddCommGroup L] [Module R L] (P : LeftComodule R C L)
    (I I' : Q.InjectiveResolution) (s : ℕ) : Nonempty (P.Ext I s ≅ P.Ext I' s) := by
  obtain ⟨h⟩ := nonempty_homotopyEquiv I I'
  have e (J : Q.InjectiveResolution) :
      ((homFunctor P).mapHomologicalComplex _).obj (complex J) ≅ P.homComplex J :=
    HomologicalComplex.Hom.isoOfComponents (fun s => Iso.refl _) (by
      rintro i _ rfl
      have h : (P.homComplex J).d i (i + 1) = (homFunctor P).map ((complex J).d i (i + 1)) := by
        simp only [LeftComodule.homComplex, CochainComplex.of_d]
        rfl
      exact (Category.id_comp ((P.homComplex J).d i (i + 1))).trans
        (h.trans (Category.comp_id ((homFunctor P).map ((complex J).d i (i + 1)))).symm))
  exact ⟨HomologicalComplex.homologyMapIso (e I).symm s ≪≫
    ((homFunctor P).mapHomotopyEquiv h).toHomologyIso s ≪≫
      HomologicalComplex.homologyMapIso (e I') s⟩

/-- **The groups `Cotor` do not depend on the injective resolution.** -/
theorem nonempty_cotor_iso {M : Type w'} [AddCommGroup M] [Module R M] (P : RightComodule R C M)
    (I I' : Q.InjectiveResolution) (s : ℕ) : Nonempty (P.Cotor I s ≅ P.Cotor I' s) := by
  obtain ⟨h⟩ := nonempty_homotopyEquiv I I'
  have e (J : Q.InjectiveResolution) :
      ((cotensorFunctor P).mapHomologicalComplex _).obj (complex J) ≅ P.cotensorComplex J :=
    HomologicalComplex.Hom.isoOfComponents (fun s => Iso.refl _) (by
      rintro i _ rfl
      have h : (P.cotensorComplex J).d i (i + 1) =
          (cotensorFunctor P).map ((complex J).d i (i + 1)) := by
        simp only [RightComodule.cotensorComplex, CochainComplex.of_d]
        rfl
      exact (Category.id_comp ((P.cotensorComplex J).d i (i + 1))).trans
        (h.trans (Category.comp_id ((cotensorFunctor P).map ((complex J).d i (i + 1)))).symm))
  exact ⟨HomologicalComplex.homologyMapIso (e I).symm s ≪≫
    ((cotensorFunctor P).mapHomotopyEquiv h).toHomologyIso s ≪≫
      HomologicalComplex.homologyMapIso (e I') s⟩

end Category

end AdditionalLemmas

end
