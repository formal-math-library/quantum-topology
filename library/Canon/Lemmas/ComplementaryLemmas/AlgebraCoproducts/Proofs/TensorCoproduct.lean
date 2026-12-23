import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.InvertiblePairing
import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.Proofs.FamilyAlgebras
import Canon.Lemmas.InfinityCat.CoproductFamilies

/-!
# The tensor product of commutative algebras is their coproduct

Let `e 0` and `e 1` be maps of commutative algebras from `a` to `b` in a symmetric monoidal
infinity-category. If their product exhibits the object of `b` as the tensor product of that of `a`
with itself, then `b` is, with `e 0` and `e 1`, the coproduct of two copies of `a` in the
infinity-category of commutative algebras (Lurie, *Higher algebra*, Proposition 3.2.4.7).

## Main result

* `ComplementaryLemmas.AlgebraCoproducts.isColimitCocone_of_isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

open InfinityCat.Operators

/-- A symmetric monoidal functor, read on commutative algebras, keeps products of maps. -/
theorem IsProductEdge.map {C C' : SymmetricMonoidalInfinityCategory.{u}} {P : C.total ⟶ C'.total}
    {Θ : (commutativeAlgebras C.proj : SSet.{u}) ⟶ (commutativeAlgebras C'.proj : SSet.{u})}
    (hΘ : NFin.{u} ◁ Θ ≫ value C' = value C ≫ P)
    {A B : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌} {e : Fin 2 → Edge A B}
    {s j : C.total _⦋1⦌} (h : IsProductEdge e s j) :
    IsProductEdge (fun k => (e k).map Θ) (P.app _ s) (P.app _ j) := by
  have hv {d : SimplexCategoryᵒᵖ} (x : NFin.{u}.obj d)
      (y : (commutativeAlgebras C.proj : SSet.{u}).obj d) :
      (value C').app d (x, Θ.app d y) = P.app d ((value C).app d (x, y)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hΘ d)
      ((x, y) : (NFin.{u} ⊗ (commutativeAlgebras C.proj : SSet.{u})).obj d)
  obtain ⟨⟨σ, h₂, h₁, h₀⟩, hc⟩ := h
  refine ⟨⟨P.app _ σ, ?_, ?_, ?_⟩, fun k => ?_⟩
  · rw [← δ_naturality_apply, h₂]
  · rw [← δ_naturality_apply, h₁]
  · rw [← δ_naturality_apply, h₀, ← σ_naturality_apply, hv]
  · obtain ⟨τ, τ', h₂, h₀, h₂', h₀', h₁⟩ := hc k
    refine ⟨P.app _ τ, P.app _ τ', ?_, ?_, ?_, ?_, ?_⟩
    · rw [← δ_naturality_apply, h₂]
    · rw [← δ_naturality_apply, h₀, ← σ_naturality_apply, hv]
    · rw [← δ_naturality_apply, h₂', ← σ_naturality_apply, hv]
    · rw [← δ_naturality_apply, h₀']
      exact (hv _ _).symm
    · rw [← δ_naturality_apply, ← δ_naturality_apply, h₁]

/-- **The tensor product of commutative algebras is their coproduct.** -/
theorem IsProductEdge.isColimitCocone {C : SymmetricMonoidalInfinityCategory.{u}}
    {A B : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌} {e : Fin 2 → Edge A B}
    {s j : C.total _⦋1⦌} (h : IsProductEdge e s j) (hj : IsCoCartesianEdge C.proj j) :
    InfinityCat.IsColimitCocone
      (DiscreteDiagram.family fun k : ULift.{u} (Fin 2) => (e k.down).edge) B := by
  refine DiscreteDiagram.isColimitCocone_family_of_forall_bijective
    (fun k : ULift.{u} (Fin 2) => e k.down) fun K w => ?_
  obtain ⟨φ, hφ, _⟩ := exists_isIso_familyAlgebra C K
  have h' := (h.map (value_constFunctor_comp C K hφ)).isIso_pairing
    ((isCoCartesianEdge_pointwise_iff _).2 fun k =>
      (congrArg (fun f : C.total ⟶ C.total => IsCoCartesianEdge C.proj (f.app _ j))
        (pointwiseConstMap_evalMap C K k)).mpr hj)
  let D : SSet.{u} := commutativeAlgebras C.proj
  let Θ := InfinityCat.constFunctor K D ≫ φ
  obtain ⟨hc⟩ := ((algebraMonoids (pointwise C K)).naturalMonoids
    (isOperatorCategory_homotopyIndex (algebraCategory (pointwise C K)))).nonempty_isColimit
      (HomotopyCategory.homMk ((e 0).map Θ).toTruncated)
      (HomotopyCategory.homMk ((e 1).map Θ).toTruncated)
  have := quasicategory_commutativeAlgebras_proj C
  have := quasicategory_commutativeAlgebras_proj (pointwise C K)
  let Φ := mapHomotopyCategory ((truncation 2).map φ)
  have : Φ.IsEquivalence := isEquivalence_hoFunctor_map (isEquivalence_of_isIso_map φ)
  let i (k : Fin 2) := HomotopyCategory.homMk ((e k).map (InfinityCat.constFunctor K D)).toTruncated
  refine ⟨fun v v' hv => Φ.map_injective ?_, fun m => ?_⟩
  · have hk (k : Fin 2) : Φ.map (i k) ≫ Φ.map v = Φ.map (i k) ≫ Φ.map v' :=
      (Φ.map_comp _ _).symm.trans ((congrArg Φ.map (congrFun hv ⟨k⟩)).trans (Φ.map_comp _ _))
    exact BinaryCofan.IsColimit.hom_ext hc (hk 0) (hk 1)
  · obtain ⟨l, h₀, h₁⟩ := BinaryCofan.IsColimit.desc' hc (Φ.map (m ⟨0⟩)) (Φ.map (m ⟨1⟩))
    obtain ⟨v, rfl⟩ := Φ.map_surjective
      (X := HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj D))
        ((InfinityCat.constFunctor K D).app _ B))
      (Y := HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj D)) w) l
    refine ⟨v, funext fun ⟨k⟩ => Φ.map_injective ((Φ.map_comp _ _).trans ?_)⟩
    fin_cases k
    · exact h₀
    · exact h₁

/-- The value of a commutative algebra at an edge. -/
theorem value_σ {C : SymmetricMonoidalInfinityCategory.{u}}
    (A : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌) (e : NFin.{u} _⦋1⦌) :
    (value C).app _ (e, (commutativeAlgebras C.proj : SSet.{u}).σ 0 A) =
      (algebraSection C.proj A).app _ e := by
  rw [← value_const]
  exact congrArg (fun z => (value C).app _ (e, z)) (const_app_one A e).symm

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} [IsSymmetricMonoidal q]

/-- **The tensor product of two copies of a commutative algebra is their coproduct.** Let `e 0` and
`e 1` be maps of commutative algebras from `a` to `b`, with values `ε 0` and `ε 1` at `⟨1⟩`. Let `s`
be the map from the value of `a` at `⟨2⟩` to that of `b` with these components, and let `J` be `s`
followed by the multiplication of `b`. If `J` is coCartesian, then `e 0` and `e 1` form a colimit
cocone. -/
theorem isColimitCocone_of_isCoCartesianEdge {a b : (commutativeAlgebras q : SSet.{u}) _⦋0⦌}
    (e : Fin 2 → Edge a b)
    {s : Edge ((algebraSection q a).app _ (NFin.pt 2)) ((algebraSection q b).app _ (NFin.pt 2))}
    {J : Edge ((algebraSection q a).app _ (NFin.pt 2)) ((algebraSection q b).app _ (NFin.pt 1))}
    {ε : Fin 2 → Edge ((algebraSection q a).app _ (NFin.pt 1))
      ((algebraSection q b).app _ (NFin.pt 1))}
    {d : Fin 2 → Edge ((algebraSection q a).app _ (NFin.pt 2))
      ((algebraSection q b).app _ (NFin.pt 1))}
    (hε : ∀ k, (ε k).edge = (evalVertex V (NFin.pt 1)).app _ (e k).edge.1)
    (hs : Nonempty (Edge.CompStruct s ((NFin.fold 2).map (algebraSection q b)) J))
    (hb : ∀ k, Nonempty (Edge.CompStruct s ((NFin.rho 2 k).map (algebraSection q b)) (d k)))
    (ha : ∀ k, Nonempty (Edge.CompStruct ((NFin.rho 2 k).map (algebraSection q a)) (ε k) (d k)))
    (hJ : IsCoCartesianEdge q J.edge) :
    IsColimitCocone (DiscreteDiagram.family fun k : ULift.{u} (Fin 2) => (e k.down).edge) b := by
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨V, q, inferInstance⟩
  refine IsProductEdge.isColimitCocone (C := C) (e := e) (s := s.edge) (j := J.edge)
    ⟨?_, fun k => ?_⟩ hJ
  · obtain ⟨σ⟩ := hs
    exact ⟨σ.simplex, σ.d₂, σ.d₁, σ.d₀.trans (value_σ (C := C) b _).symm⟩
  · obtain ⟨τ⟩ := hb k
    obtain ⟨τ'⟩ := ha k
    refine ⟨τ.simplex, τ'.simplex, τ.d₂, τ.d₀.trans (value_σ (C := C) b _).symm,
      τ'.d₂.trans (value_σ (C := C) a _).symm, ?_, τ.d₁.trans τ'.d₁.symm⟩
    refine (τ'.d₀.trans (hε k)).trans ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (commutativeAlgebraForget_ι C) (op ⦋1⦌)) (e k).edge).trans ?_)
    exact congrArg (fun z => (value C).app _ (z, (e k).edge))
      (const_app_one (A := (commutativeAlgebras q : SSet.{u})) (NFin.pt.{u} 1) (e k).edge)

end ComplementaryLemmas.AlgebraCoproducts
