import Canon.Lemmas.DerivedGeometry.SmoothDescent.LocusDescent
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Descent to the objects receiving a map from a finite cover

Let `φᵢ : R ⟶ Tᵢ` be finitely many maps, the composites of a faithfully flat `ψ : R ⟶ S` with
projections `S ⟶ Tᵢ` that exhibit `S` as their product.  Over the objects receiving a map from
`S`, the slices are those of the algebras, where the objects receiving a map from some `Tᵢ`
contain the loci of the idempotents of the projections.  So coCartesian sections descend from the
slice under `R` to the objects receiving a map from some `Tᵢ`.

## Main results

* `DerivedGeometry.coveredObjects`.
* `DerivedGeometry.descends_coveredObjects_of_product`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)

noncomputable section

namespace DerivedGeometry

section Slice

variable {X : SSet.{u}}

/-- The objects of a slice are determined by the arrows they carry. -/
theorem eq_of_slicePointEdge_eq {y : X _⦋0⦌}
    {a b : (altSlice (SSet.const y : Δ[0] ⟶ X)) _⦋0⦌}
    (h : (slicePointEdge a).edge = (slicePointEdge b).edge) : a = b := by
  have hG : a.1.1 = b.1.1 := by
    ext d ⟨⟨o, o'⟩, t⟩
    have e := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ X => f.app d t) (yonedaEquiv.injective h)
    let c : (Δ[0] : SSet.{u}).obj d :=
      (SSet.const (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)).app d t
    have ho : ∀ c c' : (Δ[0] : SSet.{u}).obj d, c = c' := fun c c' =>
      SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : o = c := ho _ _
    obtain rfl : o' = c := ho _ _
    exact e
  refine Subtype.ext (Prod.ext hG ?_ : a.1 = b.1)
  have ha := a.2.2
  have hb := b.2.2
  rw [hG, hb] at ha
  ext d o
  exact (congrArg (fun f : (Δ[0] ⊗ Δ[0] : SSet.{u}) ⟶ X => f.app d (o, o)) ha).symm

/-- The arrow carried by the vertex of an edge is the edge. -/
theorem slicePointEdge_edgeVertex {x y : X _⦋0⦌} (e : Edge x y) :
    (slicePointEdge (altSlice.edgeVertex x e)).edge = e.edge := by
  refine Eq.trans (congrArg yonedaEquiv ?_) (Equiv.apply_symm_apply yonedaEquiv e.edge)
  ext d t
  rfl

/-- An object is in the image of the slice under `c` exactly when `c` maps to it. -/
theorem mem_imageVertices_forget_iff (c x : X _⦋0⦌) :
    x ∈ imageVertices (altSlice.forget (SSet.const c : Δ[0] ⟶ X)) ↔ Nonempty (Edge c x) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨slicePointEdge w⟩
  · rintro ⟨e⟩
    exact ⟨altSlice.edgeVertex c e, forget_app_edgeVertex e⟩

/-- The image of a left fibration is closed under edges. -/
theorem imageVertices_of_edge {U : SSet.{u}} {f : U ⟶ X} (hf : leftFibrations f) {a b : X _⦋0⦌}
    (e : Edge a b) (ha : a ∈ imageVertices f) : b ∈ imageVertices f := by
  obtain ⟨w, rfl⟩ := ha
  obtain ⟨e', h₁, h₂⟩ := hf.exists_lift_edge w e.edge e.src_eq
  refine ⟨U.δ 0 e', ?_⟩
  rw [← e.tgt_eq, ← h₂, δ_naturality_apply]

/-- Objects with mapped images joined by an edge are joined, along a trivial fibration. -/
theorem nonempty_edge_of_trivialFibration {Y : SSet.{u}} {p : X ⟶ Y} (hp : trivialFibrations p)
    {a b : X _⦋0⦌} (e : Edge (p.app _ a) (p.app _ b)) : Nonempty (Edge a b) := by
  let P := vertexSubcomplex (Δ[1] : SSet.{u})
  have := hp _ (MorphismProperty.monomorphisms.infer_property P.ι)
  obtain ⟨σ, hσ⟩ := exists_hom_vertexSubcomplex fun t : (Δ[1] : SSet.{u}) _⦋0⦌ =>
    if t = stdSimplex.obj₀Equiv.symm 0 then a else b
  have sq : CommSq σ P.ι p (yonedaEquiv.symm e.edge) := ⟨by
    ext d y
    obtain ⟨t, rfl⟩ := exists_eq_map_const y
    refine (congrArg (p.app d) (NatTrans.naturality_apply σ _ _)).trans ?_
    rw [hσ, NatTrans.naturality_apply]
    refine Eq.trans ?_ (NatTrans.naturality_apply (yonedaEquiv.symm e.edge) _ t).symm
    congr 1
    by_cases ht : t = stdSimplex.obj₀Equiv.symm 0
    · rw [if_pos ht, ht]
      exact ((yonedaEquiv_symm_app_zero _).trans e.src_eq).symm
    · rw [if_neg ht]
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      obtain rfl : i = 1 := by fin_cases i <;> simp_all
      exact ((yonedaEquiv_symm_app_one _).trans e.tgt_eq).symm⟩
  have h : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, sq.lift.app _ t =
      if t = stdSimplex.obj₀Equiv.symm 0 then a else b := fun t =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left _)
      (⟨t, mem_vertexSubcomplex t⟩ : (P : SSet.{u}) _⦋0⦌)).trans (hσ t)
  exact ⟨Edge.mk (yonedaEquiv sq.lift)
    ((δ_one_yonedaEquiv _).trans ((h _).trans (if_pos rfl)))
    ((δ_zero_yonedaEquiv _).trans ((h _).trans (if_neg fun h₁ => absurd
      (stdSimplex.obj₀Equiv.symm.injective (a₁ := (1 : Fin 2)) (a₂ := 0) h₁) (by decide))))⟩

/-- The end of a postcomposed object of a slice is the image of its end. -/
theorem forget_app_postcomp {Y : SSet.{u}} (F : X ⟶ Y) {c : X _⦋0⦌} {c' : Y _⦋0⦌}
    (hc : (SSet.const c : Δ[0] ⟶ X) ≫ F = SSet.const c')
    (z : (altSlice (SSet.const c : Δ[0] ⟶ X)) _⦋0⦌) :
    (altSlice.forget (SSet.const c' : Δ[0] ⟶ Y)).app _ ((altSlice.postcomp F hc).app _ z) =
      F.app _ ((altSlice.forget (SSet.const c : Δ[0] ⟶ X)).app _ z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (altSlice.postcomp_forget F hc) (op ⦋0⦌)) z

/-- Along a trivial fibration, a set closed under edges is the preimage of one closed under
edges. -/
theorem exists_preimage_of_trivialFibration {Y : SSet.{u}} {p : X ⟶ Y} (hp : trivialFibrations p)
    (W : Set (X _⦋0⦌)) (hW : ∀ {a b : X _⦋0⦌}, Edge a b → a ∈ W → b ∈ W) :
    ∃ P : Set (Y _⦋0⦌), (∀ a, a ∈ W ↔ p.app _ a ∈ P) ∧
      (∀ {a b : Y _⦋0⦌}, Edge a b → a ∈ P → b ∈ P) ∧
      ∀ b ∈ P, ∃ a ∈ W, p.app _ a = b := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations hp
  have hps : ∀ b, p.app _ (s.app _ b) = b := fun b =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) b
  refine ⟨{b | s.app _ b ∈ W}, fun a => ?_, fun e ha => hW (e.map s) ha,
    fun b hb => ⟨_, hb, hps b⟩⟩
  obtain ⟨e₁⟩ := nonempty_edge_of_trivialFibration hp
    ((Edge.id (p.app _ a)).ofEq (hps (p.app _ a)).symm rfl)
  obtain ⟨e₂⟩ := nonempty_edge_of_trivialFibration hp
    ((Edge.id (p.app _ a)).ofEq rfl (hps (p.app _ a)).symm)
  exact ⟨fun ha => hW e₂ ha, fun ha => hW e₁ ha⟩

/-- An arrow out of an object of a slice of `X` lifts to the slice under a given object, over
itself. -/
theorem exists_edge_over [Quasicategory X] {c : X _⦋0⦌}
    (z : (altSlice (SSet.const c : Δ[0] ⟶ X)) _⦋0⦌) {y : X _⦋0⦌}
    (e : Edge ((altSlice.forget (SSet.const c : Δ[0] ⟶ X)).app _ z) y) :
    ∃ (z' : (altSlice (SSet.const c : Δ[0] ⟶ X)) _⦋0⦌) (ε : Edge z z'),
      (altSlice.forget (SSet.const c : Δ[0] ⟶ X)).app _ ε.edge = e.edge ∧
      (altSlice.forget (SSet.const c : Δ[0] ⟶ X)).app _ z' = y := by
  obtain ⟨t, h₁, h₂⟩ :=
    (altSlice.leftFibrations_forget (SSet.const c : Δ[0] ⟶ X)).exists_lift_edge z e.edge e.src_eq
  exact ⟨_, Edge.mk t h₁ rfl, h₂, by rw [δ_naturality_apply, h₂, e.tgt_eq]⟩

end Slice

variable {k : Type u} [CommRing k]

/-- The objects under `R` that receive a map from one of the `φᵢ`. -/
abbrev coveredObjects {R : (semifreeAlgebras k).Obj} {ι : Type*}
    {T : ι → (semifreeAlgebras k).Obj} (φ : ∀ i, R.1 ⟶ (T i).1) :
    Set ((altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌) :=
  ⋃ i, imageVertices (altSlice.forget (SSet.const (altSlice.edgeVertex (algebraVertex R)
    (algebraEdge (φ i))) : Δ[0] ⟶ altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)))

open CoherentNerve in
/-- A composite of maps of algebras gives an arrow under the source over the second map. -/
theorem exists_edge_edgeVertex_comp {R S T : (semifreeAlgebras k).Obj} (ψ : R.1 ⟶ S.1)
    (π : S.1 ⟶ T.1) :
    ∃ e : Edge (altSlice.edgeVertex (algebraVertex R) (algebraEdge ψ))
        (altSlice.edgeVertex (algebraVertex R) (algebraEdge (ψ ≫ π))),
      (altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)).app _ e.edge =
        (algebraEdge π).edge := by
  let P : AsSmall.{u + 1} (Fin 2) ⥤ (semifreeAlgebras k).Obj :=
    AsSmall.down ⋙ ComposableArrows.mk₁ (homOfMap (X := S) (Y := T) π)
  have hη : homOfMap (X := R) ψ ≫ homOfMap (X := S) (Y := T) π = homOfMap (ψ ≫ π) :=
    (homOfMap_comp _ _).symm
  let ηP : (Functor.const _).obj R ⟶ P :=
    { app := fun a => match a with
        | ⟨0⟩ => homOfMap (Y := S) ψ
        | ⟨1⟩ => homOfMap (ψ ≫ π)
      naturality := fun a b g => by
        match a, b with
        | ⟨0⟩, ⟨0⟩ =>
          refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans ?_)
          exact congrArg (_ ≫ ·) (P.map_id _).symm
        | ⟨0⟩, ⟨1⟩ => exact (Category.id_comp _).trans hη.symm
        | ⟨1⟩, ⟨1⟩ =>
          refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans ?_)
          exact congrArg (_ ≫ ·) (P.map_id _).symm
        | ⟨1⟩, ⟨0⟩ =>
          exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g.down) (by decide) }
  let ν : SSet.Edge (X := nerve (AsSmall.{u + 1} (Fin 2))) (nerveEquiv.symm ⟨0⟩)
      (nerveEquiv.symm ⟨1⟩) := nerve.edgeMk (AsSmall.up.map (homOfLE (Fin.zero_le 1)))
  refine ⟨(ν.map (toUnderSlice ηP)).ofEq (toUnderSlice_app_vertex ηP ⟨0⟩)
    (toUnderSlice_app_vertex ηP ⟨1⟩), ?_⟩
  refine Eq.trans (congrArg (fun η : nerve (AsSmall.{u + 1} (Fin 2)) ⟶
    SimplicialNerve (semifreeAlgebras k).Obj => η.app (op ⦋1⦌) ν.edge)
      (altSlice.lift_forget' _ _ _ _ : toUnderSlice ηP ≫ _ = _)) ?_
  exact congrArg (fun c => (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌) c)
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable [Algebra ℚ k]

/-- An edge of arrows out of `S` carries loci to the loci of its target arrow. -/
theorem mem_idempotentLocus_iff_of_edge {S R' : (semifreeAlgebras k).Obj}
    (r : pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex S))
    {w w' : (altSlice (SSet.const (algebraVertex S) : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌}
    (hw : (altSlice.forget (SSet.const (algebraVertex S) : Δ[0] ⟶ DGAlgebra k)).app _ w =
      algebraVertex R')
    (ε : Edge w w') (b : (altSlice (SSet.const (algebraVertex R') : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌)
    (hε : (forgetEdge ε).edge = (slicePointEdge b).edge) :
    w' ∈ idempotentLocus S r ↔ b ∈ idempotentLocus R' ((locusMap hw).hom r) :=
  pointMap_apply_eq_one_iff _ ε hw (slicePointEdge b) hε r

omit [Algebra ℚ k] in
/-- The arrow carried by the postcomposition of an object of a slice over `e` is `F e`. -/
theorem forgetEdge_map_postcomp {A : SSet.{u + 1}} (F : A ⟶ DGAlgebra k) {c : A _⦋0⦌}
    {c' : (DGAlgebra k) _⦋0⦌} (hc : (SSet.const c : Δ[0] ⟶ A) ≫ F = SSet.const c')
    {z z' : (altSlice (SSet.const c : Δ[0] ⟶ A)) _⦋0⦌} (ε : Edge z z') :
    (forgetEdge (ε.map (altSlice.postcomp F hc))).edge =
      F.app _ ((altSlice.forget (SSet.const c : Δ[0] ⟶ A)).app _ ε.edge) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (altSlice.postcomp_forget F hc) (op ⦋1⦌)) ε.edge

/-- **Descent to the objects receiving a map from a finite cover**, the cover factored through a
faithfully flat map to the product. -/
theorem descends_coveredObjects_of_product
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
      IsAugmentedCechConerve (algebraEdge φ) X →
      X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
      InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
        (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
    {n : ℕ}
    (hparts : ∀ (R' : (semifreeAlgebras k).Obj)
      (r' : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R')),
      CompleteOrthogonalIdempotents r' → Descends (moduleFamilyProj k) (sliceBase R')
        ((InfinityCat.fullSubcomplex _ (locusParts R' r')).ι ≫ snd _ _))
    {R S : (semifreeAlgebras k).Obj} {T : Fin n → (semifreeAlgebras k).Obj}
    (φ : ∀ i, R.1 ⟶ (T i).1) (ψ : R.1 ⟶ S.1) (π : ∀ i, S.1 ⟶ (T i).1)
    (hφ : ∀ i, ψ ≫ π i = φ i) (hψ : CommDGAlgCat.IsFaithfullyFlatMap ψ)
    (r : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex S))
    (hr : CompleteOrthogonalIdempotents r)
    (hπ : ∀ i, ∃ h : altSlice.edgeVertex (algebraVertex S) (algebraEdge (π i)) ∈
        idempotentLocus S (r i),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex _ (idempotentLocus S (r i)) :
        SSet.{u + 1})) ⟨_, (vertex_mem_fullSubcomplex_iff _).2 h⟩) :
    Descends (moduleFamilyProj k) (sliceBase R)
      (InfinityCat.fullSubcomplex _ (coveredObjects φ)).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let f := altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)
  have hf : leftFibrations f := altSlice.leftFibrations_forget _
  have := hf.innerFibration
  have : Quasicategory (altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) :=
    quasicategory_of_innerFibration f
  let ψv := altSlice.edgeVertex (algebraVertex R) (algebraEdge ψ)
  let g := altSlice.forget (SSet.const ψv : Δ[0] ⟶ _)
  have hg : leftFibrations g := altSlice.leftFibrations_forget _
  have hψv : f.app _ ψv = algebraVertex S := forget_app_edgeVertex _
  have hψv' : (SSet.const ψv : Δ[0] ⟶ _) ≫ f = SSet.const (algebraVertex S) :=
    (SSet.const_comp ψv f).trans (congrArg _ hψv)
  let p := altSlice.postcomp f hψv'
  have hp : trivialFibrations p := altSlice.trivialFibrations_postcomp_vertex hf ψv hψv'
  -- the cover lies over the product
  have hlift : ∀ i, ∃ a, g.app _ a = altSlice.edgeVertex (algebraVertex R) (algebraEdge (φ i)) ∧
      p.app _ a = altSlice.edgeVertex (algebraVertex S) (algebraEdge (π i)) := by
    intro i
    obtain ⟨e, he⟩ := exists_edge_edgeVertex_comp ψ (π i)
    refine ⟨altSlice.edgeVertex ψv e, (forget_app_edgeVertex e).trans (by rw [hφ]), ?_⟩
    refine eq_of_slicePointEdge_eq ?_
    rw [slicePointEdge_postcomp, slicePointEdge_edgeVertex, slicePointEdge_edgeVertex]
    exact he
  have hVU : coveredObjects φ ⊆ imageVertices g := by
    refine Set.iUnion_subset fun i => ?_
    obtain ⟨a, ha, -⟩ := hlift i
    rintro z ⟨w, rfl⟩
    exact imageVertices_of_edge hg (slicePointEdge w) ⟨a, ha⟩
  have hle : InfinityCat.fullSubcomplex _ (coveredObjects φ) ≤
      InfinityCat.fullSubcomplex _ (imageVertices g) := fun _ _ hx e => hVU (hx e)
  have hV : ∀ {a b : (altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌},
      Edge a b → a ∈ coveredObjects φ → b ∈ coveredObjects φ := fun e ha => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    exact Set.mem_iUnion.2 ⟨i, imageVertices_of_edge (altSlice.leftFibrations_forget _) e hi⟩
  have hrel : Descends (moduleFamilyProj k) ((InfinityCat.fullSubcomplex _ (imageVertices g)).ι ≫
      sliceBase R) (Subcomplex.homOfLE hle) := by
    refine MarkedPair.descends_homOfLE_of_forall_slice_base hq hf _
      (imageVertices_of_edge hg) hle fun χ hχ x' hx => ?_
    obtain ⟨R', rfl⟩ : ∃ R', algebraVertex R' = x' := ⟨algebraOf x', algebraVertex_algebraOf x'⟩
    obtain ⟨z, rfl⟩ := hχ
    obtain ⟨P, hP, hPedge, hPlift⟩ := exists_preimage_of_trivialFibration
      (altSlice.trivialFibrations_postcomp_vertex hf _ hx)
      {a | (altSlice.forget (SSet.const (g.app _ z) : Δ[0] ⟶ _)).app _ a ∈ coveredObjects φ}
      (fun e => hV (e.map (altSlice.forget _)))
    refine ⟨P, hP, ?_⟩
    have hz₀ : f.app _ (g.app _ z) = algebraVertex R' :=
      (congrArg (f.app _) (SSet.yonedaEquiv_const (g.app _ z)).symm).trans
        (((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hx)).trans
          (SSet.yonedaEquiv_const _))
    have hw : (altSlice.forget (SSet.const (algebraVertex S) : Δ[0] ⟶ DGAlgebra k)).app _
        (p.app _ z) = algebraVertex R' :=
      (forget_app_postcomp f hψv' z).trans hz₀
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (locusMap hw).hom.toRingHom := ⟨_, rfl⟩
    have hρr : CompleteOrthogonalIdempotents (ρ ∘ r) := hr.map ρ
    refine descends_fullSubcomplex_of_idempotentLoci (ρ ∘ r) hρr hparts P
      (fun e hb => hPedge e hb) fun i b hb => ?_
    rw [Function.comp_apply, hρ] at hb
    obtain ⟨t, ht⟩ := exists_section_of_trivialFibrations
      (altSlice.trivialFibrations_postcomp_vertex hf _ hx)
    obtain ⟨a, ha⟩ : ∃ a, (altSlice.postcomp f hx).app _ a = b :=
      ⟨t.app _ b, ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) b⟩
    subst ha
    refine (hP a).1 ?_
    obtain ⟨z', ε, hε, hz'⟩ := exists_edge_over z (slicePointEdge a)
    have hedge : (forgetEdge (ε.map p)).edge =
        (slicePointEdge ((altSlice.postcomp f hx).app _ a)).edge := by
      rw [slicePointEdge_postcomp, forgetEdge_map_postcomp, hε]
    have hw' : p.app _ z' ∈ idempotentLocus S (r i) :=
      (mem_idempotentLocus_iff_of_edge (r i) hw (ε.map p) _ hedge).2 hb
    obtain ⟨h, hinit⟩ := hπ i
    obtain ⟨c⟩ := hinit.nonempty_edge
      (⟨p.app _ z', (vertex_mem_fullSubcomplex_iff _).2 hw'⟩ :
        (InfinityCat.fullSubcomplex _ (idempotentLocus S (r i)) : SSet.{u + 1}) _⦋0⦌)
    obtain ⟨a₂, ha₂, hpa₂⟩ := hlift i
    obtain ⟨d⟩ := nonempty_edge_of_trivialFibration hp
      ((c.map (Subcomplex.ι _)).ofEq hpa₂.symm rfl)
    exact Set.mem_iUnion.2 ⟨i, (mem_imageVertices_forget_iff _ _).2 ⟨(d.map g).ofEq ha₂ hz'⟩⟩
  have h := (descends_receiving_of_faithfullyFlat hflat ψ hψ).comp hrel
  rwa [Subcomplex.homOfLE_ι] at h

end DerivedGeometry

end
