import Canon.Lemmas.DerivedGeometry.EtaleLift.PushTests
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleCobaseChange
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechDescent
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Descent to the dg points that lift locally to a family

Let a set of dg points of a prestack be closed under maps, and let every dg point have a smooth
cover that carries it into the set.  In the slice under a dg point the set then contains the
objects receiving a map from the cover, and in the slice under one of its members these pull back
to those receiving a map from the cobase change of the cover, which is again a smooth cover.  So
coCartesian sections of modules descend to the set.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.2.2 and I.3.1.

## Main results

* `DerivedGeometry.CellExtension.exists_mem_range_comap_push`: covers pull back to covers.
* `DerivedGeometry.descends_fullSubcomplex_of_coveredObjects_subset`: descent to a set containing
  a covered set.
* `DerivedGeometry.descends_fullSubcomplex_of_locally_mem`: descent to the objects that lift
  locally, in a left fibration over dg algebras such as the dg points of a prestack.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)
open SSet.Truncated (HomotopyCategory)
open CommDGAlgCat (homologyZeroMap)

noncomputable section

namespace InfinityCat

variable {X : SSet.{u + 1}} [Quasicategory X] {c : X _⦋0⦌}

/-- An object of a slice receives an edge from another exactly when its arrow factors through
that of the other in the homotopy category. -/
theorem nonempty_edge_altSlice_iff (x y : (altSlice (SSet.const c : Δ[0] ⟶ X)) _⦋0⦌) :
    Nonempty (Edge x y) ↔
      ∃ φ, SSet.edgeClass (DerivedGeometry.slicePointEdge x) ≫ φ =
        SSet.edgeClass (DerivedGeometry.slicePointEdge y) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨t⟩ := DerivedGeometry.nonempty_compStruct_slicePointEdge e
    exact ⟨SSet.edgeClass (DerivedGeometry.forgetEdge e),
      (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨φ, rfl⟩ := TwoCells.exists_homMk_eq φ
    obtain ⟨a, α, rfl⟩ := exists_eq_coconeVertexOf_constEdge x
    obtain ⟨b, β, rfl⟩ := exists_eq_coconeVertexOf_constEdge y
    have hv : ∀ {z : X _⦋0⦌} (γ : Edge c z),
        (altSlice.forget (SSet.const c : Δ[0] ⟶ X)).app _
          (altSlice.coconeVertexOf (constEdge Δ[0] γ) z (ι₀_constEdge γ) (ι₁_constEdge γ)) = z :=
      fun γ => SSet.yonedaEquiv_const _
    have he : ∀ {z : X _⦋0⦌} (γ : Edge c z), (DerivedGeometry.slicePointEdge
        (altSlice.coconeVertexOf (constEdge Δ[0] γ) z (ι₀_constEdge γ) (ι₁_constEdge γ))).edge =
          γ.edge := fun γ => by
      refine Eq.trans (congrArg yonedaEquiv ?_) (Equiv.apply_symm_apply yonedaEquiv γ.edge)
      ext d t
      rfl
    obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hφ
    obtain ⟨e, -⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq (ι₀_constEdge α)
      (ι₁_constEdge α) (ι₀_constEdge β) (ι₁_constEdge β) (φ.ofEq (hv α) (hv β))
      (constCls_comp (σ.ofEq (he α) rfl (he β)))
    exact ⟨e⟩

omit [Quasicategory X] in
/-- Factoring one class through another depends on the edges alone. -/
theorem exists_comp_eq_edgeClass_iff {x x' y y' : X _⦋0⦌} (e : Edge c x) (e' : Edge c x')
    (g : Edge c y) (g' : Edge c y') (he : e.edge = e'.edge) (hg : g.edge = g'.edge) :
    (∃ δ, SSet.edgeClass e ≫ δ = SSet.edgeClass g) ↔
      ∃ δ, SSet.edgeClass e' ≫ δ = SSet.edgeClass g' := by
  obtain rfl : x = x' := e.tgt_eq.symm.trans ((congrArg (X.δ 0) he).trans e'.tgt_eq)
  obtain rfl : y = y' := g.tgt_eq.symm.trans ((congrArg (X.δ 0) hg).trans g'.tgt_eq)
  rw [Edge.ext he, Edge.ext hg]

omit [Quasicategory X] in
/-- A composite of classes, with the middle object renamed. -/
theorem edgeClass_ofEq_comp {a b b' d : X _⦋0⦌} (e : Edge a b) (f : Edge b d) (g : Edge a d)
    (h : b = b') (w : SSet.edgeClass e ≫ SSet.edgeClass f = SSet.edgeClass g) :
    SSet.edgeClass (e.ofEq rfl h) ≫ SSet.edgeClass (f.ofEq h rfl) = SSet.edgeClass g := by
  subst h
  exact w

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- Two points with the same image lie under a common point of a field. -/
theorem exists_field_of_comap_eq {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : A →+* C) (p : PrimeSpectrum B) (q : PrimeSpectrum C)
    (h : PrimeSpectrum.comap f p = PrimeSpectrum.comap g q) :
    ∃ (T : Type u) (_ : Field T) (a : B →+* T) (b : C →+* T),
      a.comp f = b.comp g ∧ RingHom.ker a = p.asIdeal := by
  let P := p.asIdeal
  let Q := q.asIdeal
  have hPQ : P.comap f = Q.comap g := congrArg PrimeSpectrum.asIdeal h
  let _ := (Ideal.ResidueField.map (P.comap f) P f rfl).toAlgebra
  let _ := (Ideal.ResidueField.map (P.comap f) Q g hPQ).toAlgebra
  obtain ⟨m, hm⟩ := Ideal.exists_maximal
    (TensorProduct (P.comap f).ResidueField P.ResidueField Q.ResidueField)
  let T := TensorProduct (P.comap f).ResidueField P.ResidueField Q.ResidueField ⧸ m
  let _ : Field T := Ideal.Quotient.field m
  let a₀ : P.ResidueField →+* T :=
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom
  let b₀ : Q.ResidueField →+* T :=
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨T, inferInstance, a₀.comp (algebraMap B _), b₀.comp (algebraMap C _), ?_, ?_⟩
  · refine RingHom.ext fun x => congrArg (Ideal.Quotient.mk m) ?_
    have h₁ := Ideal.ResidueField.map_algebraMap (P.comap f) P f rfl x
    have h₂ := Ideal.ResidueField.map_algebraMap (P.comap f) Q g hPQ x
    show algebraMap B P.ResidueField (f x) ⊗ₜ 1 = (1 : P.ResidueField) ⊗ₜ algebraMap C _ (g x)
    rw [← h₁, ← h₂]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul _
  · rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot a₀).1 a₀.injective,
      ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]

namespace CellExtension

open CommDGAlgCat (mapZeroHomology zeroClassEquiv zeroHomologyMap)

variable {R R' : CommDGAlgCat.{u} k} (E : CellExtension R) (ψ : R ⟶ R')

/-- **A prime over one covered by an extension is covered by its cobase change.** -/
theorem exists_mem_range_comap_push (hR : IsSemifree R) (hR' : IsSemifree R')
    {p : PrimeSpectrum R'.homologyZero}
    (h : PrimeSpectrum.comap (homologyZeroMap ψ) p ∈
      Set.range (PrimeSpectrum.comap (homologyZeroMap E.incl))) :
    p ∈ Set.range (PrimeSpectrum.comap (homologyZeroMap (E.push ψ).incl)) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree hR
  obtain ⟨GR'⟩ := FreeGenerators.nonempty_of_isSemifree hR'
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_total E hR)
  obtain ⟨T, _, a, b, hab, hker⟩ := exists_field_of_comap_eq (A := R.homologyZero)
    (B := R'.homologyZero) (C := E.total.homologyZero) (homologyZeroMap ψ)
    (homologyZeroMap E.incl) p r hr.symm
  let a' : R'.zeroHomology →+* T := a.comp (zeroClassEquiv R').toRingHom
  let b' : E.total.zeroHomology →+* T := b.comp (zeroClassEquiv E.total).toRingHom
  have hab' : ∀ s, b' (mapZeroHomology E.incl s) = a' (mapZeroHomology ψ s) := fun s => by
    rw [mapZeroHomology_eq_zeroHomologyMap, mapZeroHomology_eq_zeroHomologyMap]
    exact ((congrArg b (CommDGAlgCat.zeroClassEquiv_zeroHomologyMap _ s)).trans
      (DFunLike.congr_fun hab.symm _)).trans
        (congrArg a (CommDGAlgCat.zeroClassEquiv_zeroHomologyMap _ s).symm)
  let _ : Algebra k T := (a'.comp (algebraMap k _)).toAlgebra
  let χ₁ : R'.zeroHomology →ₐ[k] T := AlgHom.mk a' fun _ => rfl
  let χ₂ : E.total.zeroHomology →ₐ[k] T :=
    AlgHom.mk b' fun c => by
      show b' (algebraMap k _ c) = a' (algebraMap k _ c)
      rw [← (mapZeroHomology E.incl).commutes c, hab', (mapZeroHomology ψ).commutes]
  obtain ⟨Ψ, hΨ, -⟩ := exists_zeroHomology_push_desc ψ GR GR' GA χ₁ χ₂ hab'
  let c : (E.push ψ).total.homologyZero →+* T :=
    Ψ.toRingHom.comp (zeroClassEquiv (E.push ψ).total).symm.toRingHom
  have hc : c.comp (homologyZeroMap (E.push ψ).incl) = a := RingHom.ext fun x => by
    obtain ⟨y, rfl⟩ := (zeroClassEquiv R').surjective x
    show Ψ ((zeroClassEquiv (E.push ψ).total).symm
      (homologyZeroMap (E.push ψ).incl (zeroClassEquiv R' y))) = _
    rw [← CommDGAlgCat.zeroClassEquiv_zeroHomologyMap, RingEquiv.symm_apply_apply,
      ← mapZeroHomology_eq_zeroHomologyMap, hΨ]
    rfl
  refine ⟨⟨RingHom.ker c, RingHom.ker_isPrime c⟩, PrimeSpectrum.ext ?_⟩
  show (RingHom.ker c).comap _ = p.asIdeal
  rw [RingHom.comap_ker, hc, hker]

end CellExtension

/-- The class of a composite of maps of algebras. -/
theorem edgeClass_algebraEdge_comp {A B C : (semifreeAlgebras k).Obj} (f : A.1 ⟶ B.1)
    (g : B.1 ⟶ C.1) :
    SSet.edgeClass (algebraEdge f) ≫ SSet.edgeClass (algebraEdge g) =
      SSet.edgeClass (algebraEdge (R := A) (S := C) (f ≫ g)) :=
  (classOfHom_comp (homOfMap (X := A) (Y := B) f) (homOfMap (X := B) (Y := C) g)).trans
    (congrArg classOfHom (homOfMap_comp (X := A) (Y := B) (Z := C) f g).symm)

/-- **Factoring through a map is factoring through its cobase change, after composing.** -/
theorem exists_factor_push_iff {R R' T : (semifreeAlgebras k).Obj} (E : CellExtension R.1)
    (ψ : R.1 ⟶ R'.1) (q : E.semifreeTotal.1 ⟶ T.1) (φ : R.1 ⟶ T.1) (hq : E.incl ≫ q = φ)
    (hqi : InfinityCat.IsInvertibleEdge (algebraEdge q)) {v : (DGAlgebra k) _⦋0⦌}
    (γ : Edge (algebraVertex R') v) :
    (∃ δ, SSet.edgeClass (algebraEdge φ) ≫ δ =
        SSet.edgeClass (algebraEdge ψ) ≫ SSet.edgeClass γ) ↔
      ∃ δ, SSet.edgeClass (algebraEdge (R := R') (S := (E.push ψ).semifreeTotal (B := R'))
        (E.push ψ).incl) ≫ δ = SSet.edgeClass γ := by
  have := quasicategory_dgAlgebra k
  let P : (semifreeAlgebras k).Obj := (E.push ψ).semifreeTotal (B := R')
  have : IsIso (SSet.edgeClass (algebraEdge q)) := by
    exact (isInvertibleEdge_iff_isIso_class _).1 hqi
  constructor
  · rintro ⟨δ, hδ⟩
    obtain ⟨W, rfl⟩ : ∃ W, algebraVertex W = v := ⟨algebraOf v, algebraVertex_algebraOf v⟩
    obtain ⟨G, hG⟩ := exists_algebraEdge_eq γ
    obtain rfl : algebraEdge G = γ := SSet.Edge.ext hG
    obtain ⟨F, hF⟩ := exists_classOfHom_eq (X := E.semifreeTotal) (Y := W)
      (SSet.edgeClass (algebraEdge q) ≫ δ)
    obtain ⟨F, rfl⟩ := exists_homOfMap_eq F
    have hF' : SSet.edgeClass (algebraEdge F) = SSet.edgeClass (algebraEdge q) ≫ δ := hF
    obtain ⟨F', hF''⟩ := E.exists_incl_comp_eq F (ψ ≫ G) (by
      change SSet.edgeClass (algebraEdge (R := R) (S := W) (E.incl ≫ F)) =
        SSet.edgeClass (algebraEdge (R := R) (S := W) (ψ ≫ G))
      refine Eq.trans ((edgeClass_algebraEdge_comp (A := R) (B := E.semifreeTotal) (C := W)
        E.incl F).symm.trans ?_) (edgeClass_algebraEdge_comp (A := R) (B := R') (C := W) ψ G)
      refine ((congrArg (_ ≫ ·) hF').trans (Category.assoc _ _ _).symm).trans (Eq.trans ?_ hδ)
      refine congrArg (· ≫ δ) ?_
      subst hq
      exact edgeClass_algebraEdge_comp (A := R) (B := E.semifreeTotal) (C := T) E.incl q)
    refine ⟨SSet.edgeClass (algebraEdge (R := P) (S := W) (E.pushDesc ψ G F' hF'')), ?_⟩
    exact (edgeClass_algebraEdge_comp (A := R') (B := P) (C := W) _ _).trans
      (congrArg (fun f => SSet.edgeClass (algebraEdge (R := R') (S := W) f))
        (E.incl_pushDesc ψ G F' hF''))
  · rintro ⟨δ, hδ⟩
    refine ⟨inv (SSet.edgeClass (algebraEdge q)) ≫
      SSet.edgeClass (algebraEdge (R := E.semifreeTotal) (S := P) (E.pushHom ψ)) ≫ δ, ?_⟩
    subst hq
    refine Eq.trans (congrArg (· ≫ _) (edgeClass_algebraEdge_comp (A := R) (B := E.semifreeTotal)
      (C := T) E.incl q).symm) ?_
    rw [Category.assoc, IsIso.hom_inv_id_assoc]
    refine ((Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ δ) ?_)
      (Category.assoc _ _ _))).trans (congrArg (SSet.edgeClass (algebraEdge ψ) ≫ ·) hδ)
    exact ((edgeClass_algebraEdge_comp (A := R) (B := E.semifreeTotal) (C := P) E.incl
      (E.pushHom ψ)).trans (congrArg (fun f => SSet.edgeClass (algebraEdge (R := R) (S := P) f))
        (E.incl_pushHom ψ))).trans
      (edgeClass_algebraEdge_comp (A := R) (B := R') (C := P) ψ _).symm

/-- **Sections descend to a set of objects that contains the covered ones.** -/
theorem descends_fullSubcomplex_of_coveredObjects_subset
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
    {R : (semifreeAlgebras k).Obj} {ι : Type (u + 1)} {T : ι → (semifreeAlgebras k).Obj}
    (φ : ∀ i, R.1 ⟶ (T i).1)
    (hφ : ∀ i, CommDGAlgCat.IsFlatMap (φ i) ∧ (homologyZeroMap (φ i)).Smooth)
    (hcov : ∀ p : PrimeSpectrum R.1.homologyZero,
      ∃ i, p ∈ Set.range (PrimeSpectrum.comap (homologyZeroMap (φ i))))
    {P : Set ((altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌)}
    (hP : ∀ {a b}, Edge a b → a ∈ P → b ∈ P) (hsub : coveredObjects φ ⊆ P) :
    Descends (moduleFamilyProj k) (sliceBase R) (InfinityCat.fullSubcomplex _ P).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let f := altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)
  have hle : InfinityCat.fullSubcomplex _ (coveredObjects φ) ≤ InfinityCat.fullSubcomplex _ P :=
    fun _ _ hx e => hsub (hx e)
  have hall := descends_coveredObjects hflat φ
    (fun i => ⟨(hφ i).1, (hφ i).2.finitePresentation⟩) hcov
  rw [← Subcomplex.homOfLE_ι hle] at hall
  refine MarkedPair.Descends.of_comp_right ?_ hall
  refine MarkedPair.descends_homOfLE_of_forall_slice_base hq (altSlice.leftFibrations_forget _)
    (lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))) hP hle fun z _ x' hx => ?_
  obtain ⟨R', rfl⟩ : ∃ R', algebraVertex R' = x' := ⟨algebraOf x', algebraVertex_algebraOf x'⟩
  have hz : f.app _ z = algebraVertex R' :=
    (congrArg (f.app _) (SSet.yonedaEquiv_const z).symm).trans
      (((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hx)).trans
        (SSet.yonedaEquiv_const _))
  obtain ⟨ψ, hψ⟩ := exists_algebraEdge_eq ((slicePointEdge z).ofEq rfl hz)
  -- replace the cover by cell extensions
  choose E q hq' _ hqb hqi using fun i =>
    CellExtension.exists_semifree_factorization (B := R) (C := T i) (φ i)
  have hE : ∀ i, CommDGAlgCat.IsFlatMap (E i).incl ∧
      (CommDGAlgCat.mapZeroHomology (E i).incl).toRingHom.Smooth := fun i => by
    have hc : CommDGAlgCat.IsFlatMap ((E i).incl ≫ q i) := (hq' i).symm ▸ (hφ i).1
    refine ⟨CommDGAlgCat.IsFlatMap.of_comp_bijective (hqb i) hc,
      (mapZeroHomology_iff_homologyZeroMap RingHom.Smooth.respectsIso _).2 ?_⟩
    let e := RingEquiv.ofBijective _
      (CommDGAlgCat.bijective_homologyZeroMap_of_isHomologyBijective (hqb i))
    have hs := RingHom.Smooth.respectsIso.1 _ e.symm (hφ i).2
    convert hs using 1
    refine RingHom.ext fun c => (e.symm_apply_eq.2 ?_).symm
    exact (DFunLike.congr_fun (congrArg homologyZeroMap (hq' i).symm) c).trans
      (DFunLike.congr_fun (CommDGAlgCat.homologyZeroMap_comp _ _) c)
  let T' : ι → (semifreeAlgebras k).Obj := fun i => ((E i).push ψ).semifreeTotal (B := R')
  let φ' : ∀ i, R'.1 ⟶ (T' i).1 := fun i => ((E i).push ψ).incl
  refine ⟨coveredObjects φ', fun a => ?_, descends_coveredObjects hflat φ' (fun i => ?_)
    fun p => ?_⟩
  · have hm : ∀ {c : (DGAlgebra k) _⦋0⦌} {J : Type (u + 1)} {S : J → (DGAlgebra k) _⦋0⦌}
        (e : ∀ j, Edge c (S j)) (x : (altSlice (SSet.const c : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌),
        (∃ j, x ∈ imageVertices (altSlice.forget (SSet.const (altSlice.edgeVertex c (e j)) :
          Δ[0] ⟶ altSlice (SSet.const c : Δ[0] ⟶ DGAlgebra k)))) ↔
        ∃ j δ, SSet.edgeClass (e j) ≫ δ = SSet.edgeClass (slicePointEdge x) := fun e x => by
      refine exists_congr fun j => ((mem_imageVertices_forget_iff _ _).trans
        (nonempty_edge_altSlice_iff _ _)).trans ?_
      exact exists_comp_eq_edgeClass_iff _ _ _ _ (slicePointEdge_edgeVertex _) rfl
    let γ := (forgetEdge (slicePointEdge a)).ofEq hz rfl
    have hγ : SSet.edgeClass (algebraEdge ψ) ≫ SSet.edgeClass γ =
        SSet.edgeClass (slicePointEdge ((altSlice.forget _).app _ a)) := by
      rw [show algebraEdge ψ = (slicePointEdge z).ofEq rfl hz from SSet.Edge.ext hψ]
      exact edgeClass_ofEq_comp _ _ _ hz ((TwoCells.nonempty_compStruct_iff _ _ _).1
        (nonempty_compStruct_slicePointEdge (slicePointEdge a)))
    simp only [coveredObjects, Set.mem_iUnion]
    refine (hm (fun i => algebraEdge (φ i)) _).trans (Iff.trans ?_ (hm
      (fun i => algebraEdge (φ' i)) _).symm)
    refine exists_congr fun i => ?_
    rw [← hγ]
    refine Iff.trans ?_ (exists_comp_eq_edgeClass_iff (algebraEdge (φ' i)) _ γ _ rfl
      (slicePointEdge_postcomp f hx a).symm)
    exact exists_factor_push_iff (E i) ψ (q i) (φ i) (hq' i) (hqi i) γ
  · obtain ⟨h₁, h₂⟩ := (E i).isFlatMap_and_smooth_push ψ R.2 R'.2 (hE i).1 (hE i).2
    exact ⟨h₁, ((mapZeroHomology_iff_homologyZeroMap RingHom.Smooth.respectsIso _).1
      h₂).finitePresentation⟩
  · obtain ⟨i, r, hr⟩ := hcov (PrimeSpectrum.comap (homologyZeroMap ψ) p)
    refine ⟨i, (E i).exists_mem_range_comap_push ψ R.2 R'.2
      ⟨PrimeSpectrum.comap (homologyZeroMap (q i)) r, ?_⟩⟩
    rw [← hr, ← hq' i, CommDGAlgCat.homologyZeroMap_comp]
    exact (PrimeSpectrum.comap_comp_apply _ _ _).symm

/-- **Sections descend to the objects that lift locally to a set**: in a left fibration over dg
algebras, such as the dg points of a prestack, a set closed under maps into which every object
is carried by the members of a smooth cover. -/
theorem descends_fullSubcomplex_of_locally_mem
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
    {K : SSet.{u + 1}} [Quasicategory K] (π : K ⟶ DGAlgebra k) (hπ : SSet.leftFibrations π)
    (W : Set (K _⦋0⦌)) (hW : ∀ {a b}, Edge a b → a ∈ W → b ∈ W)
    (hcover : ∀ (x : K _⦋0⦌) {R : (semifreeAlgebras k).Obj} (_ : π.app _ x = algebraVertex R),
      ∃ (ι : Type (u + 1)) (T : ι → (semifreeAlgebras k).Obj) (φ : ∀ i, R.1 ⟶ (T i).1),
        (∀ i, CommDGAlgCat.IsFlatMap (φ i) ∧ (homologyZeroMap (φ i)).Smooth) ∧
        (∀ p : PrimeSpectrum R.1.homologyZero,
          ∃ i, p ∈ Set.range (PrimeSpectrum.comap (homologyZeroMap (φ i)))) ∧
        ∀ i, ∃ (y : K _⦋0⦌) (e : Edge x y), y ∈ W ∧
          π.app _ e.edge = (algebraEdge (φ i)).edge) :
    Descends (moduleFamilyProj k) (π ≫ lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1)))
      (InfinityCat.fullSubcomplex K W).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  refine MarkedPair.descends_fullSubcomplex_of_forall_slice_base hq hπ _ _ fun x x' hx => ?_
  obtain ⟨R, rfl⟩ : ∃ R, algebraVertex R = x' := ⟨algebraOf x', algebraVertex_algebraOf x'⟩
  have hxR : π.app _ x = algebraVertex R :=
    (congrArg (π.app _) (SSet.yonedaEquiv_const x).symm).trans
      (((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hx)).trans
        (SSet.yonedaEquiv_const _))
  obtain ⟨P, hP, hPedge, -⟩ := exists_preimage_of_trivialFibration
    (altSlice.trivialFibrations_postcomp_vertex hπ x hx)
    {a | (altSlice.forget (SSet.const x : Δ[0] ⟶ K)).app _ a ∈ W}
    fun e => hW (e.map (altSlice.forget _))
  obtain ⟨ι, T, φ, hφ, hcov, hlift⟩ := hcover x hxR
  refine ⟨P, hP, descends_fullSubcomplex_of_coveredObjects_subset hflat φ hφ hcov hPedge ?_⟩
  refine Set.iUnion_subset fun i => ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨y, e, hy, he⟩ := hlift i
  refine hPedge (slicePointEdge w) ?_
  have hpost : (altSlice.postcomp π hx).app _ (altSlice.edgeVertex x e) =
      altSlice.edgeVertex (algebraVertex R) (algebraEdge (φ i)) := by
    refine eq_of_slicePointEdge_eq ?_
    rw [slicePointEdge_postcomp, slicePointEdge_edgeVertex, slicePointEdge_edgeVertex, he]
  rw [← hpost]
  exact (hP _).1 (by rwa [Set.mem_ofPred_eq, forget_app_edgeVertex])

end DerivedGeometry

end
