/-
The algebras on an interval that algebras over AssocRL give: existence, and the case of sets.
-/
import Canon.FactorizationHomology.IntervalAlgebra.AssocRL.Witnesses.FirstLabel
import Canon.FactorizationHomology.IntervalAlgebra.AssocRL.Witnesses.Triples
import Canon.Lemmas.FactorizationHomology.AssocRL.DiscsRestriction
import Canon.Lemmas.FactorizationHomology.AssocRL.FullyFaithful
import Canon.Lemmas.FurtherTheory.SetCentres.TwoCentres
import Canon.Lemmas.InfinityCat.Witnesses.CommutativeMonoidAlgebras

/-!
# The algebra on an interval of a monoid with a pointed set at each side

Every algebra over `AssocRL` gives an algebra on every interval.  In sets with the cartesian
product, let a monoid `A` act from the right on a pointed set `P` and from the left on a pointed set
`Q`.  The algebra on the interval `J` that they give has the value `P` on the basic intervals with
the least element of `J`, the value `Q` on those with the greatest, and the value `A` on all others.
The inclusion of several intervals in one is the product in their order along `J`.

## Main results

* `ComparisonTheorems.IntervalAlgebra.exists_isAlgebraOf_of_isOperadMap`
* `ComparisonTheorems.IntervalAlgebra.IsAlgebraOf.exists_points`
* `ComparisonTheorems.IntervalAlgebra.exists_isAlgebraOf_triples`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Set
open InfinityCat FactorizationHomology FactorizationHomology.IntervalOp

namespace ComparisonTheorems.IntervalAlgebra

/-- Every algebra over `AssocRL` gives an algebra on every interval. -/
theorem exists_isAlgebraOf_of_isOperadMap (J : Set ℝ) {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [hq : IsSymmetricMonoidal q] {S : assocRL.{u + 1}.1 ⟶ V} (hS : IsOperadMap assocRL.2 q S) :
    ∃ T, IsAlgebraOf J q S T := by
  have := hq.isCoCartesianFibration.1
  obtain ⟨d, hd, -, -, G, -, h₂⟩ := exists_isEquivalence_discs J q
  let g : (intervalMaps J q : SSet.{u + 1}) _⦋0⦌ :=
    ⟨homVertexEquiv _ V (nerveMap (IntervalFam.toOperators J) ≫ S),
      (vertex_mem_fibre_iff _ _ _).2 ((homVertexEquiv _ _).symm.injective (by
        rw [homVertexEquiv_symm_map_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact congrArg (nerveMap (IntervalFam.toOperators J) ≫ ·) hS.1)),
      (vertex_mem_fullSubcomplex_iff _).2 ((congrArg (SendsInert q)
        (Equiv.symm_apply_apply _ _)).mpr fun f hf => isCoCartesianEdge_toOperators hS hf)⟩
  obtain ⟨K, K₀, K₁, hK⟩ := h₂.symm
  have key := FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_isInvertibleEdge (q := q)
    (intervalMaps J q).ι _ ((congrArg (Subcomplex.homOfLE inf_le_left ≫ ·)
      (fibre_ι_comp _ _)).trans (comp_const _ _)) (hK g)
  rw [δ_one_component, δ_zero_component, K₀, K₁] at key
  have h := (G.app _ g).2
  refine ⟨(homVertexEquiv _ V).symm (G.app _ g).1, hS, (vertex_mem_fullSubcomplex_iff _).1 h.1.2,
    (vertex_mem_fullSubcomplex_iff _).1 h.2, ?_⟩
  exact (congrArg₂ (fun x y => AreNaturallyEquivalentOver q x ((homVertexEquiv _ V).symm y))
    (Equiv.symm_apply_apply _ _) (congrArg (fun f => f.app (op ⦋0⦌) (G.app _ g)) hd)).mp key

open AssocRL

variable {A P Q : Type} [Monoid A] [MulAction Aᵐᵒᵖ P] [MulAction A Q] (p₀ : P) (q₀ : Q)

/-- The image of a point under a multimorphism is the product of its members, in the order of the
multimorphism. -/
theorem AssocRL.Triples.comp_functor_map {X Y : Operators.{1}}
    (z : TypeProd.noMember ⟶ (Triples.functor (A := A) p₀ q₀).obj X) (f : X ⟶ Y) (j : Fin Y.card) :
    (z ≫ (Triples.functor (A := A) p₀ q₀).map f).map j (fun i => i.elim0) =
      Triples.product p₀ q₀ ((f.fibre j).map fun i => ⟨X.colour i, z.map i fun i => i.elim0⟩)
        (Y.colour j) := by
  refine congrArg (fun l => Triples.product p₀ q₀ l (Y.colour j))
    (List.map_congr_left fun i hi => ?_)
  exact (Triples.extend_of_eq p₀ q₀ _ (f.mem_fibre.1 hi)).trans
    (congrArg (fun w => (⟨X.colour i, z.map i w⟩ : Triples.Element A P Q))
      (funext fun i => i.elim0))

/-- **The algebra on an interval of a monoid with a pointed set at each side.**  The points of its
value on a basic interval are the set of the colour of the interval, and the inclusion of several
basic intervals in one is the product in their order along the interval. -/
theorem IsAlgebraOf.exists_points {J : Set ℝ} {F : Fam.{0} J ⥤ TypeProd}
    (hF : IsAlgebraOf J TypeProd.proj (nerveMap (Triples.functor (A := A) p₀ q₀)) (nerveMap F)) :
    ∃ e : ∀ I : {I : Set ℝ // IsBasic J I},
        (TypeProd.noMember ⟶ F.obj (Fam.single I.2.isDiscLike)) ≃
          Triples.Value A P Q (IntervalFam.colour J I),
      ∀ (X : Fam.{0} J) (hX : ∀ i, IsBasic J (X.mem i)) (I : {I : Set ℝ // IsBasic J I})
        (f : X ⟶ Fam.single I.2.isDiscLike), (∀ i, f.down.1 i = some 0) →
        (∀ i j, i < j → ∀ x ∈ X.mem i, ∀ y ∈ X.mem j, x < y) →
        ∀ p, e I (p ≫ F.map f) = Triples.product p₀ q₀
          (List.ofFn fun i => ⟨_, e ⟨X.mem i, hX i⟩ (p ≫ F.map (toMember X i))⟩)
            (IntervalFam.colour J I) := by
  obtain ⟨α, hα⟩ := TypeProd.exists_iso_of_areNaturallyEquivalentOver
    (F := IntervalFam.toOperators.{0} J ⋙ Triples.functor (A := A) p₀ q₀)
    (G := IntervalFam.toFam J ⋙ F) hF.2.2.2
  let single (I : {I : Set ℝ // IsBasic J I}) : IntervalFam.{0} J := ⟨1, fun _ => I⟩
  let e (I : {I : Set ℝ // IsBasic J I}) : (TypeProd.noMember ⟶ F.obj (Fam.single I.2.isDiscLike)) ≃
      Triples.Value A P Q (IntervalFam.colour J I) :=
    (Iso.homToEquiv (α.symm.app (single I))).trans ((TypeProd.pointEquiv
      ⟨1, fun _ => Triples.Value A P Q (IntervalFam.colour J I)⟩).symm.trans
        (Equiv.funUnique (Fin 1) _))
  refine ⟨e, fun X hX I f hf hlt p => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X' : IntervalFam.{0} J, (IntervalFam.toFam J).obj X' = X :=
    ⟨⟨X.card, fun i => ⟨X.mem i, hX i⟩⟩, rfl⟩
  let w : ∀ i : Fin X.card, Triples.Value A P Q (X.colours.colour i) :=
    fun i => (p ≫ α.inv.app X).map i fun i => i.elim0
  have key : ∀ (I : {I : Set ℝ // IsBasic J I}) (f : X ⟶ single I),
      e I (p ≫ F.map ((IntervalFam.toFam J).map f)) = Triples.product p₀ q₀
        ((f.1.fibre (0 : Fin 1)).map fun i => ⟨_, w i⟩) (IntervalFam.colour J I) := by
    intro I f
    have h : (p ≫ F.map ((IntervalFam.toFam J).map f)) ≫ α.inv.app (single I) =
        (p ≫ α.inv.app X) ≫ (Triples.functor (A := A) p₀ q₀).map f.1 := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (p ≫ ·) (α.inv.naturality f)
    exact (congrArg (fun z : TypeProd.noMember ⟶
      (⟨1, fun _ => Triples.Value A P Q (IntervalFam.colour J I)⟩ : TypeProd) =>
        z.map (0 : Fin 1) fun i => i.elim0) h).trans
          (Triples.comp_functor_map p₀ q₀ (p ≫ α.inv.app X) f.1 (0 : Fin 1))
  have h₁ (i) : e ⟨X.mem i, hX i⟩ (p ≫ F.map (toMember ((IntervalFam.toFam J).obj X) i)) = w i := by
    obtain ⟨g, hg⟩ := exists_toFam_map_eq (Y := single ⟨X.mem i, hX i⟩)
      (toMember ((IntervalFam.toFam J).obj X) i)
    have hg' : g.1.map = FinPtd.rho.{0} X.card i := congrArg
      (fun f : (IntervalFam.toFam J).obj X ⟶ (IntervalFam.toFam J).obj (single ⟨X.mem i, hX i⟩) =>
        f.down.1) hg
    have hl : g.1.fibre (0 : Fin 1) = [i] := List.perm_singleton.1 ((List.perm_ext_iff_of_nodup
      (g.1.nodup_fibre (0 : Fin 1)) (List.nodup_singleton i)).2 fun i' => by
        rw [g.1.mem_fibre, hg', List.mem_singleton]
        exact Option.ite_none_right_eq_some.trans (and_iff_left rfl))
    rw [← hg, key, hl, List.map_singleton]
    exact Triples.product_singleton p₀ q₀ ⟨X.colours.colour i, w i⟩
  obtain ⟨f, rfl⟩ : ∃ f' : X ⟶ single I, (IntervalFam.toFam J).map f' = f :=
    exists_toFam_map_eq (Y := single I) f
  have hl : f.1.fibre (0 : Fin 1) = List.finRange X.card := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => ?_) (f.2.2 (0 : Fin 1))
      ((List.pairwise_lt_finRange _).imp fun h => hlt _ _ h) ((List.perm_ext_iff_of_nodup
        (f.1.nodup_fibre (0 : Fin 1)) (List.nodup_finRange _)).2 fun i => ?_)
    · obtain ⟨x, hx⟩ := (isBasic_mem X a).2.1
      obtain ⟨y, hy⟩ := (isBasic_mem X b).2.1
      exact absurd ((h x hx y hy).trans (h' y hy x hx)) (lt_irrefl _)
    · exact iff_of_true (f.1.mem_fibre.2 (hf i)) (List.mem_finRange i)
  rw [key, hl, List.ofFn_eq_map]
  refine congrArg (fun l => Triples.product p₀ q₀ l (IntervalFam.colour J I))
    (List.map_congr_left fun i _ => Sigma.ext rfl (heq_of_eq (h₁ i).symm))

/-- Every monoid with a pointed set at each side gives such an algebra on every interval. -/
theorem exists_isAlgebraOf_triples (J : Set ℝ) :
    ∃ (F : Fam.{0} J ⥤ TypeProd) (e : ∀ I : {I : Set ℝ // IsBasic J I},
        (TypeProd.noMember ⟶ F.obj (Fam.single I.2.isDiscLike)) ≃
          Triples.Value A P Q (IntervalFam.colour J I)),
      IsAlgebraOf J TypeProd.proj (nerveMap (Triples.functor (A := A) p₀ q₀)) (nerveMap F) ∧
      ∀ (X : Fam.{0} J) (hX : ∀ i, IsBasic J (X.mem i)) (I : {I : Set ℝ // IsBasic J I})
        (f : X ⟶ Fam.single I.2.isDiscLike), (∀ i, f.down.1 i = some 0) →
        (∀ i j, i < j → ∀ x ∈ X.mem i, ∀ y ∈ X.mem j, x < y) →
        ∀ p, e I (p ≫ F.map f) = Triples.product p₀ q₀
          (List.ofFn fun i => ⟨_, e ⟨X.mem i, hX i⟩ (p ≫ F.map (toMember X i))⟩)
            (IntervalFam.colour J I) := by
  obtain ⟨T, hT⟩ := exists_isAlgebraOf_of_isOperadMap J (Triples.isOperadMap_functor (A := A) p₀ q₀)
  obtain ⟨F, rfl⟩ : ∃ F : Fam.{0} J ⥤ TypeProd, nerveMap F = T :=
    ⟨_, nerveMap_functorOfNerveMap T⟩
  obtain ⟨e, he⟩ := hT.exists_points
  exact ⟨F, e, hT, he⟩

end ComparisonTheorems.IntervalAlgebra
