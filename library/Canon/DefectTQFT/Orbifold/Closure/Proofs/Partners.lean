/-
Partners from an identity of numbers at the leaves.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Assembly
import Canon.DefectTQFT.Orbifold.Closure.Proofs.ManifoldSpan
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.FilledClosing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.LeafExpansion

/-!
# Partners from fillings

Graphs in one connected filling of a model surface span the spaces of its dual surfaces, so every
vector of a state sum there is a combination of their vectors.  Let every such graph have a
combination of graphs of a second category in the same filling, such that for graphs chosen leaf
by leaf in the filling of a list the number in the state sum is the combination of the numbers of
closed bordisms with the images of the combined figures.  Then the vectors of the state sum have
partners with the same closings.

## Main definitions

* `FieldTheoryResults.Orbifold.HasLeafIdentity`: the identity of numbers.

## Main results

* `FieldTheoryResults.Orbifold.hasPartners_of_leafIdentity`: partners from the identity at the leaves.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT Set Function

noncomputable section

universe v u u'

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {V : StateValues D Z}
  {C' : Type u'} [Category.{v} C'] [MonoidalCategory C'] [BraidedCategory C']
  [RightRigidCategory C'] [Preadditive C'] [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k}

open scoped Classical in
/-- **The identity at the leaves.**  To every graph in the filling of a model surface a combination
of graphs of the second category is given.  For every list, every choice of graphs at its leaves
and every connected bordism to the empty surface some gluing to the filling of the list gives the
state sum at the union of the graphs the combination of the numbers of the closed bordisms with
the unions of the given ones. -/
def HasLeafIdentity (hV : IsStateSum D Z V) (Z' : RTTheory k θ' r')
    (σ : ∀ g, OrderedTriangulation (atomSurface g).surface)
    (N : ∀ g, ExtendedBordismB BordismB.ExtendedSurface.empty (atomSurface g))
    (n : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB → ℕ)
    (c : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB), Fin (n g G) → k)
    (G' : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB),
      Fin (n g G) → CobordismGraph (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.ofExtended (C := C') (atomSurface g)) (N g).toBordismB) : Prop :=
  ∀ {I : Type v} (π : I → ℕ) (l : FreeMagma (Option I))
    (G : ∀ i : ListLeaf l, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface (π i.label)) (σ (π i.label)))
      (N (π i.label)).toBordismB)
    (W : ExtendedBordismB (listSurface (fun a => atomSurface (π a)) l)
      BordismB.ExtendedSurface.empty), ConnectedSpace W.toBordismB.carrier →
    ∃ (X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty)
      (j₁ : (listFilling (fun a => N (π a)) l).toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W.toBordismB.carrier → X.toBordismB.carrier),
      (listFilling (fun a => N (π a)) l).IsGluing W X j₁ j₂ ∧
      ∀ (G₁ : CobordismGraph (S := DecoratedSurface.empty)
          (S' := D.dualSurface (listSurface (fun a => atomSurface (π a)) l)
            (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
          (listFilling (fun a => N (π a)) l).toBordismB),
        G₁.figure = leafFigure (fun a => N (π a)) l (fun i => (G i).figure) →
      ∀ (τ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface)
        (h : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty τ)
        (T : (∀ i : ListLeaf l, Fin (n (π i.label) (G i))) →
          CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C'))
            (S' := DecoratedSurface.empty) X.toBordismB),
        (∀ f, (T f).figure = (leafFigure (fun a => N (π a)) l
          (fun i => (G' (π i.label) (G i) (f i)).figure)).map j₁) →
        (eqToHom (congrArg Z.obj h.symm) ≫ Z.unit.inv).hom
            ((V W (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l)
              τ).hom
              (fillingVector Z.map Z.unit
                (⟨_, G₁, (listFilling (fun a => N (π a)) l).weight⟩ :
                  DecoratedCobordism DecoratedSurface.empty
                    (D.dualSurface (listSurface (fun a => atomSurface (π a)) l)
                      (hV.listTriangulation (fun a => atomSurface (π a))
                        (fun a => σ (π a)) l))))) =
          ∑ f : ∀ i : ListLeaf l, Fin (n (π i.label) (G i)),
            (∏ i : ListLeaf l, c (π i.label) (G i) (f i)) * closedValue Z'.map Z'.unit
              (⟨X.toBordismB, T f, X.weight⟩ :
                DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C')
                  DecoratedSurface.empty)

open scoped Classical in
/-- **Partners from the identity at the leaves.** -/
theorem hasPartners_of_leafIdentity (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hV : IsStateSum D Z V) (Z' : RTTheory k θ' r')
    (σ : ∀ g, OrderedTriangulation (atomSurface g).surface)
    (N : ∀ g, ExtendedBordismB BordismB.ExtendedSurface.empty (atomSurface g))
    [∀ g, ConnectedSpace (N g).toBordismB.carrier]
    (n : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB → ℕ)
    (c : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB), Fin (n g G) → k)
    (G' : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB),
      Fin (n g G) → CobordismGraph (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.ofExtended (C := C') (atomSurface g)) (N g).toBordismB)
    (hid : HasLeafIdentity hV Z' σ N n c G') :
    HasPartners hV Z' := by
  -- every vector is a combination of vectors of graphs in the filling
  have hx : ∀ a : Σ g, hV.imageSpace (atomSurface g), ∃ (m : ℕ) (d : Fin m → k)
      (G : Fin m → CobordismGraph (S := DecoratedSurface.empty)
        (S' := D.dualSurface (atomSurface a.1) (σ a.1)) (N a.1).toBordismB),
      (hV.triangulationIncl (atomSurface a.1) (σ a.1)).hom a.2 =
        ∑ j, d j • fillingVector Z.map Z.unit ⟨_, G j, (N a.1).weight⟩ := fun a => by
    have : ConnectedSpace (D.dualSurface (atomSurface a.1) (σ a.1)).surface.carrier :=
      inferInstanceAs (ConnectedSpace (SkeinStructure.GraphBasis.Model.surface a.1).carrier)
    have hmem := (FurtherProofs.Orbifold.span_graphVectors_eq_top hθ hr Z
      (D.dualSurface (atomSurface a.1) (σ a.1)) (N a.1).toBordismB (N a.1).weight).ge
      (Submodule.mem_top (x := (hV.triangulationIncl (atomSurface a.1) (σ a.1)).hom a.2))
    obtain ⟨m, d, g, hg⟩ := Submodule.mem_span_set'.1 hmem
    exact ⟨m, d, fun j => (g j).2.choose, hg.symm.trans
      (Finset.sum_congr rfl fun j _ => congrArg (d j • ·) (g j).2.choose_spec.symm)⟩
  choose m d G hG using hx
  let A := fun a : Σ g, hV.imageSpace (atomSurface g) => atomSurface a.1
  let N' := fun a : Σ g, hV.imageSpace (atomSurface g) => N a.1
  let y : ∀ g, hV.imageSpace (atomSurface g) →
      Z'.obj (DecoratedSurface.ofExtended (atomSurface g)) := fun g x =>
    ∑ p : Σ j, Fin (n g (G ⟨g, x⟩ j)), (d ⟨g, x⟩ p.1 * c g (G ⟨g, x⟩ p.1) p.2) •
      fillingVector Z'.map Z'.unit ⟨_, G' g (G ⟨g, x⟩ p.1) p.2, (N g).weight⟩
  refine ⟨σ, y, fun l W hW τ h => ?_⟩
  obtain ⟨G₁, hG₁, h₁⟩ :=
    hV.exists_graphs_listValue_sum (A := A) N' Z (fun a => σ a.1) G d l
  obtain ⟨G₂, hG₂, h₂⟩ := exists_graphs_listVector_sum (A := A) N' Z'
    (J := fun a => Σ j, Fin (n a.1 (G a j))) (fun a p => G' a.1 (G a p.1) p.2)
    (fun a p => d a p.1 * c a.1 (G a p.1) p.2) l
  let L : Z.obj (D.dualSurface (listSurface A l)
      (hV.listTriangulation A (fun a => σ a.1) l)) →ₗ[k] k :=
    (eqToHom (congrArg Z.obj h.symm) ≫ Z.unit.inv).hom ∘ₗ
      (V W (hV.listTriangulation A (fun a => σ a.1) l) τ).hom
  let L' : Z'.obj (DecoratedSurface.ofExtended (listSurface A l)) →ₗ[k] k :=
    Z'.unit.inv.hom ∘ₗ (Z'.map (plainBordism W)).hom
  refine (congrArg L ((congrArg (fun w => hV.listValue A (fun a => σ a.1) w l)
    (funext hG)).trans h₁)).trans (Eq.trans ?_ (congrArg L' h₂).symm)
  rw [map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  let e : (Σ f : ∀ i : ListLeaf l, Fin (m i.label),
      ∀ i : ListLeaf l, Fin (n i.label.1 (G i.label (f i)))) ≃
      ∀ i : ListLeaf l, Σ j, Fin (n i.label.1 (G i.label j)) :=
    { toFun := fun p i => ⟨p.1 i, p.2 i⟩
      invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun f _ => ?_
  obtain ⟨X, j₁, j₂, hj, heq⟩ := hid Sigma.fst l (fun i => G i.label (f i)) W hW
  have hT : ∀ q, ∃ T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C'))
      (S' := DecoratedSurface.empty) X.toBordismB,
      T.figure = (G₂ (e ⟨f, q⟩)).figure.map j₁ := fun q =>
    (exists_graph_plainClosing hj (G₂ (e ⟨f, q⟩))).imp fun _ hT => hT.1
  choose T hT using hT
  refine (congrArg (_ * ·) (heq (G₁ f) (hG₁ f) τ h T fun q => (hT q).trans
    (congrArg (BordismFigure.map j₁) (hG₂ _)))).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [closedValue_eq_plainMap Z' hj _ (T q) (hT q), ← mul_assoc, ← Finset.prod_mul_distrib]
  rfl

end FieldTheoryResults.Orbifold

end
