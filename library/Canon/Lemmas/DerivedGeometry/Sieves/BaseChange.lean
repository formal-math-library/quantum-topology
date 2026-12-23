import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceNerve
import Canon.Lemmas.DerivedGeometry.Sieves.Basic
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Base change of sieves on an object

An arrow out of `a` receives an edge from another exactly when it factors through it in the
homotopy category.  So if a family of arrows out of `c` is the base change of a family out of `a`
along `a ⟶ c`, in the weak sense that each square commutes and every cocone on it factors through
the new arrow, then the arrows out of `c` that factor through the new family are those whose
composites with `a ⟶ c` factor through the old one.

## Main results

* `InfinityCat.LeftLocalization.nonempty_edge_slice_iff`: edges of the arrows out of a point.
* `InfinityCat.LeftLocalization.preimage_sliceMap_sieve`: the preimage of a sieve.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S : SSet.{u}}

/-- The class of an edge in the homotopy category. -/
abbrev edgeClass {x y : S _⦋0⦌} (e : SSet.Edge x y) :
    HomotopyCategory.mk (V := (SSet.truncation 2).obj S) x ⟶ HomotopyCategory.mk y :=
  HomotopyCategory.homMk e.toTruncated

/-- The collapse of the cylinder on an edge onto a triangle with first vertex the start. -/
def sliceTriangle : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun w => if w.1 = 0 then 0 else w.2.succ, by
    have : ∀ a b a' b' : Fin 2, a ≤ a' → b ≤ b' →
        (if a = 0 then (0 : Fin 3) else b.succ) ≤ (if a' = 0 then 0 else b'.succ) := by decide
    exact fun p q h => this _ _ _ _ h.1 h.2⟩

/-- A triangle on the edge of an arrow out of `a` gives an edge of arrows over its third side. -/
theorem exists_edge_of_compStruct {a : S _⦋0⦌} {x y : (slice a) _⦋0⦌}
    {φ : SSet.Edge ((sliceEnd a).app _ x) ((sliceEnd a).app _ y)}
    (t : SSet.Edge.CompStruct (sliceEdge x) φ (sliceEdge y)) :
    ∃ ε : SSet.Edge x y, (ε.map (sliceEnd a)).edge = φ.edge := by
  let τ : Δ[2] ⟶ S := SSet.yonedaEquiv.symm t.simplex
  let v₀ : (Δ[2] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hface : ∀ i : Fin 3, τ.app _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i)) =
      S.δ i t.simplex := fun i => SSet.yonedaEquiv_symm_app_objEquiv_symm _ _
  have hv₀ : τ.app _ v₀ = a := by
    have e : v₀ = (Δ[2] : SSet.{u}).δ 1 (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 2)) :=
      SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl
    rw [e]
    refine (NatTrans.naturality_apply τ (SimplexCategory.δ (1 : Fin 2)).op _).trans ?_
    rw [hface, t.d₂]
    exact (sliceEdge x).src_eq
  have hstart : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      sliceTriangle ≫ τ = SSet.const a := by
    have : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
        sliceTriangle = SSet.const v₀ := by
      ext m z
      exact SSet.stdSimplex.ext _ _ fun i => rfl
    rw [← Category.assoc, this, SSet.const_comp, hv₀]
  let E : (Δ[1] : SSet.{u}) ⟶ slice a := sliceLift (sliceTriangle ≫ τ) hstart
  let e : (slice a) _⦋1⦌ := E.app _ arrow
  have hE : ∀ z : (Δ[1] : SSet.{u}) _⦋1⦌, (sliceEval a).app _ (cyl arrow (E.app _ z)) =
      τ.app _ (sliceTriangle.app _ (arrow, z)) := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (whiskerLeft_sliceLift_sliceEval (sliceTriangle ≫ τ) hstart) (op ⦋1⦌))
      ((arrow, z) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj (op ⦋1⦌))
  have hend : ∀ i : Fin 2, (sliceEdge ((slice a).δ i e)).edge =
      τ.app _ (sliceTriangle.app _ (arrow, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ i arrow))) :=
    fun i => by
    refine Eq.trans ?_ (hE _)
    refine congrArg (fun z => (sliceEval a).app _ (cyl arrow z)) ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply E (SimplexCategory.σ (0 : Fin 1)).op _).symm
    exact congrArg ((slice a).σ 0) (NatTrans.naturality_apply E (SimplexCategory.δ i).op arrow).symm
  refine ⟨SSet.Edge.mk e (eq_of_sliceEdge_eq ?_) (eq_of_sliceEdge_eq ?_), ?_⟩
  · rw [hend 1, show sliceTriangle.app _ (arrow, (Δ[1] : SSet.{u}).σ 0
        ((Δ[1] : SSet.{u}).δ 1 arrow)) = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 2) from
      SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl, hface]
    exact t.d₂
  · rw [hend 0, show sliceTriangle.app _ (arrow, (Δ[1] : SSet.{u}).σ 0
        ((Δ[1] : SSet.{u}).δ 0 arrow)) = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 1) from
      SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl, hface]
    exact t.d₁
  · rw [SSet.Edge.map_edge]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (endIncl_one_sliceEval a).symm (op ⦋1⦌)) e).trans ?_
    refine Eq.trans ?_ ((hface 0).trans t.d₀)
    refine (congrArg (fun z => (sliceEval a).app _ z) (Prod.ext ?_ rfl)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (whiskerLeft_sliceLift_sliceEval (sliceTriangle ≫ τ) hstart) (op ⦋1⦌))
        ((((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app _ arrow),
          arrow) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj (op ⦋1⦌))) |>.trans
      (congrArg (τ.app _) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))
    exact SSet.stdSimplex.ext _ _ fun i => rfl

variable [SSet.Quasicategory S]

/-- An arrow receives an edge from another exactly when it factors through it. -/
theorem nonempty_edge_slice_iff {a : S _⦋0⦌} (x y : (slice a) _⦋0⦌) :
    Nonempty (SSet.Edge x y) ↔
      ∃ φ, edgeClass (sliceEdge x) ≫ φ = edgeClass (sliceEdge y) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨h₁⟩ := nonempty_compStruct_upper e
    obtain ⟨h₂⟩ := nonempty_compStruct_lower e
    refine ⟨edgeClass (e.map (sliceEnd a)), ?_⟩
    rw [edgeClass, edgeClass, (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₁⟩,
      ← (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₂⟩]
    exact (congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)
  · rintro ⟨φ, hφ⟩
    obtain ⟨φ', rfl⟩ := TwoCells.exists_homMk_eq φ
    obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hφ
    exact ⟨(exists_edge_of_compStruct t).choose⟩

omit [SSet.Quasicategory S] in
/-- Factoring through a class depends on the edge alone. -/
theorem exists_comp_eq_iff_of_edge_eq {c x y y' : S _⦋0⦌}
    (f : HomotopyCategory.mk (V := (SSet.truncation 2).obj S) c ⟶ HomotopyCategory.mk x)
    {e : SSet.Edge c y} {e' : SSet.Edge c y'} (h : e.edge = e'.edge) :
    (∃ δ, f ≫ δ = edgeClass e) ↔ ∃ δ, f ≫ δ = edgeClass e' := by
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg (S.δ 0) h).trans e'.tgt_eq)
  rw [SSet.Edge.ext h]

/-- An edge of arrows out of `a` gives the triangle of their classes. -/
theorem edgeClass_sliceMap_sliceEnd {a : S _⦋0⦌} (v : (slice a) _⦋0⦌)
    (z : (slice v) _⦋0⦌) :
    edgeClass (sliceEdge v) ≫ edgeClass ((sliceEdge z).map (sliceEnd a)) =
      edgeClass (sliceEdge ((sliceEnd v).app _ z)) := by
  obtain ⟨h₁⟩ := nonempty_compStruct_upper (sliceEdge z)
  obtain ⟨h₂⟩ := nonempty_compStruct_lower (sliceEdge z)
  rw [edgeClass, edgeClass, (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₁⟩,
    ← (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₂⟩]
  exact (congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)

/-- **Sieves pull back to sieves of base changes.** Let `u'` be a family of arrows out of the end
of `v` such that each composite `v ≫ u' i` factors through `u i` and any arrow out of that end
whose composite with `v` factors through `u i` factors through `u' i`.  Then the preimage of the
sieve of `u'` is that of the sieve of `u`. -/
theorem preimage_sliceMap_sieve {ι : Type*} {a : S _⦋0⦌} (u : ι → (slice a) _⦋0⦌)
    (v : (slice a) _⦋0⦌) (u' : ι → (slice ((sliceEnd a).app _ v)) _⦋0⦌)
    (hw : ∀ i, ∃ β, edgeClass (sliceEdge (u i)) ≫ β =
      edgeClass (sliceEdge v) ≫ edgeClass (sliceEdge (u' i)))
    (hdesc : ∀ i (e : S _⦋0⦌) (γ : HomotopyCategory.mk (V := (SSet.truncation 2).obj S)
        ((sliceEnd a).app _ v) ⟶ HomotopyCategory.mk e) (β),
      edgeClass (sliceEdge (u i)) ≫ β = edgeClass (sliceEdge v) ≫ γ →
        ∃ δ, edgeClass (sliceEdge (u' i)) ≫ δ = γ) :
    (sieve u').preimage (sliceMap (sliceEnd a) v) = (sieve u).preimage (sliceEnd v) := by
  have key : ∀ z : (slice v) _⦋0⦌,
      (∃ i, Nonempty (SSet.Edge (u' i) ((sliceMap (sliceEnd a) v).app _ z))) ↔
        ∃ i, Nonempty (SSet.Edge (u i) ((sliceEnd v).app _ z)) := fun z => by
    simp only [nonempty_edge_slice_iff,
      exists_comp_eq_iff_of_edge_eq _ (map_sliceEdge_edge (sliceEnd a) v z).symm]
    constructor
    · rintro ⟨i, δ, hδ⟩
      obtain ⟨β, hβ⟩ := hw i
      refine ⟨i, β ≫ δ, ?_⟩
      rw [← Category.assoc, hβ, Category.assoc, hδ]
      exact edgeClass_sliceMap_sliceEnd v z
    · rintro ⟨i, β, hβ⟩
      exact ⟨i, hdesc i _ (edgeClass ((sliceEdge z).map (sliceEnd a))) β
        (hβ.trans (edgeClass_sliceMap_sliceEnd v z).symm)⟩
  exact DerivedGeometry.preimage_fullSubcomplex_eq _ _ key

end InfinityCat.LeftLocalization
