import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.CobordismLow.Structured.Proofs.Coproduct.Colour
import Canon.Lemmas.HigherCat.GammaPartition
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StructuredSymmetricMonoidal

/-!
# Splitting coloured bordisms into their colours

For a coloured kind of field, the bordisms all whose values have one colour form a subdiagram, and
keeping the points of that colour is a retraction onto it.  Keeping every colour at once is, at
every index, a weak equivalence from all bordisms onto the product of these subdiagrams: it is a
retract of a Segal map, along the sorting of the parts by colour.

## Main definitions

* `CobordismLow.Coproduct.Colouring.keep χ t`: the retraction onto the bordisms of colour `t`.
* `CobordismLow.Coproduct.Colouring.colourPart χ t`: the bordisms of colour `t`.

## Main results

* `CobordismLow.Coproduct.Colouring.isWeakEquivalence_pi_lift_toPart`: splitting by colour is a
  weak equivalence at every index.
* `CobordismLow.Coproduct.Colouring.isWeakEquivalence_toUnit_colourPart_zero`: with no label the
  bordisms of one colour form a weakly contractible space.
-/

open CategoryTheory Opposite Simplicial Limits Set MonoidalCategory CartesianMonoidalCategory
open Canon Canon.Bordism

namespace CobordismLow.Coproduct

variable {n m m' c : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}

namespace Colouring

variable (χ : Colouring D c) (t : Fin c)

/-- A family has colour `t` when all its values do. -/
def HasColour (σ : StructuredFamily (fieldStructure D) m k a) : Prop :=
  ∀ p, χ.colourAt σ p = t

/-- Reindexing keeps a single colour. -/
theorem HasColour.reindex {σ : StructuredFamily (fieldStructure D) m k b} (h : χ.HasColour t σ)
    (ψ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (f : a ⟶ b) : χ.HasColour t (σ.reindex ψ g f) :=
  fun _ => h _

/-- The relabelling that keeps the labels of the points of colour `t` and drops the others. -/
def keepLabel (m : ℕ) : Fin m → Fin c → Option (Fin m) :=
  fun β t' => if t' = t then some β else none

/-- Keeping the points of colour `t`, as a map of diagrams. -/
noncomputable def keep :
    StructuredFamily.gammaSpace (fieldStructure D) ⟶
      StructuredFamily.gammaSpace (fieldStructure D) where
  app A :=
    { app := fun L => ↾fun σ => χ.relabel σ (keepLabel t _) (fun _ => OrderHom.id) (𝟙 L.unop)
      naturality := fun L L' f => ConcreteCategory.hom_ext _ _ fun σ => by
        exact χ.relabel_comm_reindex σ _ _ (keepLabel t _) some some (keepLabel t _) fun β t' => by
          simp only [keepLabel]
          split <;> rfl }
  naturality A B u := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ => by
    exact χ.relabel_comm_reindex σ _ _ (keepLabel t _) u.1.toFun u.1.toFun (keepLabel t _)
      fun β t' => by
        simp only [keepLabel]
        split <;> cases h : u.1.toFun β <;> simp [h]

/-- The simplices of colour `t` at an index. -/
def colourSubcomplex (A : Canon.SegalGamma × (MultiSimplex n)ᵒᵖ) :
    ((StructuredFamily.gammaSpace (fieldStructure D)).obj A).Subcomplex where
  obj _ := {σ | χ.HasColour t σ}
  map _ _ h := HasColour.reindex χ t h _ _ _

/-- The bordisms all whose values have colour `t`. -/
noncomputable def colourPart : Canon.GammaSpace n :=
  Canon.subdiagram (StructuredFamily.gammaSpace (fieldStructure D)) (χ.colourSubcomplex t)
    fun {_ _} _ {_} _ h => HasColour.reindex χ t h _ _ _

/-- The inclusion of the bordisms of colour `t`. -/
noncomputable def colourPartι :
    χ.colourPart t ⟶ StructuredFamily.gammaSpace (fieldStructure D) :=
  Canon.subdiagramι (StructuredFamily.gammaSpace (fieldStructure D)) (χ.colourSubcomplex t)
    fun {_ _} _ {_} _ h => HasColour.reindex χ t h _ _ _

/-- What is kept has colour `t`. -/
theorem hasColour_keep (σ : StructuredFamily (fieldStructure D) m k a) :
    χ.HasColour t (χ.relabel σ (keepLabel t m) (fun _ => OrderHom.id) (𝟙 a)) := by
  rintro ⟨p, hp⟩
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp
  obtain ⟨-, β, hq, hβ⟩ := (χ.mem_part_relabel σ _ _ _).1 hγ
  simp only [keepLabel, Option.ite_none_right_eq_some] at hβ
  exact hβ.1

/-- Keeping the points of colour `t`, as a map onto the bordisms of colour `t`. -/
noncomputable def toPart :
    StructuredFamily.gammaSpace (fieldStructure D) ⟶ χ.colourPart t where
  app A := SSet.Subcomplex.lift ((χ.keep t).app A) (by
    rintro L _ ⟨σ, rfl⟩
    exact χ.hasColour_keep t σ)
  naturality A B u := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ =>
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app ((χ.keep t).naturality u) L) σ)

/-- Keeping the colour `t` retracts onto the bordisms of colour `t`. -/
theorem colourPartι_toPart : χ.colourPartι t ≫ χ.toPart t = 𝟙 (χ.colourPart t) := by
  refine NatTrans.ext (funext fun A => SSet.hom_ext fun L =>
    ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (Eq.trans ?_ (χ.relabel_id σ.1)))
  exact χ.relabel_congr σ.1 _ _ _ fun β p hp => by rw [keepLabel, if_pos (σ.2 _)]

/-- The map of labels that picks the pairs of colour `t`. -/
def pickLabel (m : ℕ) (t : Fin c) :
    Canon.SegalGamma.mk (m * c) ⟶ Canon.SegalGamma.mk m where
  toFun j := if (finProdFinEquiv.symm j).2 = t then some (finProdFinEquiv.symm j).1 else none

/-- The maps picking the colours split the labels, as the Segal morphisms say. -/
theorem pickLabel_segalMorphism (t : Fin c) (γ : Fin m) :
    HigherCat.Bridge.fromCanonGamma.map (pickLabel m t) ≫
        HigherCat.SegalGamma.segalMorphism m γ =
      HigherCat.SegalGamma.segalMorphism (m * c) (finProdFinEquiv (γ, t)) := by
  rw [← HigherCat.Bridge.fromCanonGamma_map_toCanonGamma
      (HigherCat.SegalGamma.segalMorphism (m * c) (finProdFinEquiv (γ, t))),
    ← HigherCat.Bridge.fromCanonGamma_map_toCanonGamma
      (HigherCat.SegalGamma.segalMorphism m γ),
    HigherCat.Bridge.toCanonGamma_map_segalMorphism,
    HigherCat.Bridge.toCanonGamma_map_segalMorphism]
  refine (Functor.map_comp _ _ _).symm.trans
    (congrArg _ (Canon.SegalGamma.hom_ext fun (j : Fin (m * c)) => ?_))
  change (if (finProdFinEquiv.symm j).2 = t then some (finProdFinEquiv.symm j).1 else none).bind
      (fun i => if i = γ then some (0 : Fin 1) else none) =
    if j = finProdFinEquiv (γ, t) then some (0 : Fin 1) else none
  obtain ⟨⟨β, t'⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h : t' = t <;> simp [h]

variable (K : (MultiSimplex n)ᵒᵖ) (M : ℕ)

/-- The Segal map of the pairs of a label and a colour onto the colours. -/
theorem isWeakEquivalence_pickLabel :
    HigherCat.IsWeakEquivalence (Pi.lift fun t : Fin c =>
      (StructuredFamily.gammaSpace (fieldStructure D)).map
        (((pickLabel M t, 𝟙 K) :
          ((Canon.SegalGamma.mk (M * c), K) : Canon.SegalGamma × (MultiSimplex n)ᵒᵖ) ⟶
            (Canon.SegalGamma.mk M, K)))) := by
  have hA := Canon.isSymmetricMonoidalNFoldSegalSpace_fieldStructure D
  have h := (HigherCat.Bridge.isSymmetricMonoidal_ofGammaSpace hA).isWeakEquivalence_pi_lift_map_app
    (fun m' K' => kanComplex_fieldStructure D (⟨m'⟩, K')) (ι := Fin c) (fun _ => M)
    (N := M * c) (fun t => HigherCat.Bridge.fromCanonGamma.map (pickLabel M t))
    ((Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans finProdFinEquiv))
    (fun t γ => pickLabel_segalMorphism t γ) K
  have e : ∀ t : Fin c,
      ((HigherCat.Bridge.ofGammaSpace (StructuredFamily.gammaSpace (fieldStructure D))).map
        (HigherCat.Bridge.fromCanonGamma.map (pickLabel M t))).app K =
      (StructuredFamily.gammaSpace (fieldStructure D)).map
        (((pickLabel M t, 𝟙 K) :
          ((Canon.SegalGamma.mk (M * c), K) : Canon.SegalGamma × (MultiSimplex n)ᵒᵖ) ⟶
            (Canon.SegalGamma.mk M, K))) := fun t => by
    show ((StructuredFamily.gammaSpace (fieldStructure D)).levels.map
      (HigherCat.Bridge.toCanonGamma.map _)).app K = _
    rw [HigherCat.Bridge.toCanonGamma_map_fromCanonGamma]
    rfl
  exact (congrArg (fun q : ∀ t : Fin c, _ => HigherCat.IsWeakEquivalence (Pi.lift q))
    (funext e)).mp h

/-- Labelling every point by its label and its colour, as a map at a fixed index. -/
noncomputable def sortByColour :
    (StructuredFamily.gammaSpace (fieldStructure D)).obj (Canon.SegalGamma.mk M, K) ⟶
      (StructuredFamily.gammaSpace (fieldStructure D)).obj (Canon.SegalGamma.mk (M * c), K) where
  app L := ↾fun σ =>
    χ.relabel σ (fun β t => some (finProdFinEquiv (β, t))) (fun _ => OrderHom.id) (𝟙 L.unop)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun σ => by
    exact χ.relabel_comm_reindex σ _ _ (fun β t => some (finProdFinEquiv (β, t))) some some
      (fun β t => some (finProdFinEquiv (β, t))) fun _ _ => rfl

/-- Forgetting the colour in the labels, keeping only the points whose colour is the one of their
label, as a map at a fixed index. -/
noncomputable def forgetSort :
    (StructuredFamily.gammaSpace (fieldStructure D)).obj (Canon.SegalGamma.mk (M * c), K) ⟶
      (StructuredFamily.gammaSpace (fieldStructure D)).obj (Canon.SegalGamma.mk M, K) where
  app L := ↾fun σ => χ.relabel σ
    (fun j t => if (finProdFinEquiv.symm j).2 = t then some (finProdFinEquiv.symm j).1 else none)
    (fun _ => OrderHom.id) (𝟙 L.unop)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun σ => by
    exact χ.relabel_comm_reindex σ _ _ _ some some _ fun j t => by
      simp only [Option.bind_some]
      split <;> rfl

/-- Sorting by colour and then picking a colour keeps that colour. -/
theorem sortByColour_pickLabel (t : Fin c) :
    χ.sortByColour K M ≫ (StructuredFamily.gammaSpace (fieldStructure D)).map
        (((pickLabel M t, 𝟙 K) :
          ((Canon.SegalGamma.mk (M * c), K) : Canon.SegalGamma × (MultiSimplex n)ᵒᵖ) ⟶
            (Canon.SegalGamma.mk M, K))) =
      (χ.keep t).app (Canon.SegalGamma.mk M, K) := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ =>
    (χ.reindex_relabel σ (fun β t => some (finProdFinEquiv (β, t))) (fun _ => OrderHom.id) (𝟙 _)
      (pickLabel M t).toFun (fun _ => OrderHom.id) (𝟙 _)).trans ?_
  show _ = χ.relabel σ (keepLabel t M) (fun _ => OrderHom.id) (𝟙 L.unop)
  rw [Category.comp_id]
  congr 1
  funext β t'
  simp only [pickLabel, keepLabel, Equiv.symm_apply_apply, Option.bind_some]

/-- Forgetting the sorting and then keeping a colour is picking it and then keeping it. -/
theorem forgetSort_toPart (t : Fin c) :
    χ.forgetSort K M ≫ (χ.toPart t).app (Canon.SegalGamma.mk M, K) =
      (StructuredFamily.gammaSpace (fieldStructure D)).map
        (((pickLabel M t, 𝟙 K) :
          ((Canon.SegalGamma.mk (M * c), K) : Canon.SegalGamma × (MultiSimplex n)ᵒᵖ) ⟶
            (Canon.SegalGamma.mk M, K))) ≫
        (χ.toPart t).app (Canon.SegalGamma.mk M, K) := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
  refine ((χ.relabel_relabel σ _ _ (𝟙 _) (keepLabel t M) _ (𝟙 _)).trans ?_).trans
    (χ.relabel_reindex σ _ (𝟙 _) (pickLabel M t).toFun (keepLabel t M) (fun _ => OrderHom.id)
      (𝟙 _)).symm
  congr 1
  funext j t'
  simp only [pickLabel, keepLabel]
  by_cases h : (finProdFinEquiv.symm j).2 = t' <;> by_cases h' : t' = t <;> simp_all

/-- Forgetting the sorting undoes sorting. -/
theorem sortByColour_forgetSort : χ.sortByColour K M ≫ χ.forgetSort K M = 𝟙 _ := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ =>
    ((χ.relabel_relabel σ _ _ (𝟙 _) _ _ (𝟙 _)).trans ?_).trans (χ.relabel_id σ)
  rw [Category.comp_id]
  congr 1
  funext β t'
  simp only [Equiv.symm_apply_apply, Option.bind_some, if_true]

/-- Splitting by colour is a weak equivalence at every index. -/
theorem isWeakEquivalence_pi_lift_toPart (A : Canon.SegalGamma × (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (Pi.lift fun t => (χ.toPart t).app A) := by
  obtain ⟨⟨M⟩, K⟩ := A
  refine HigherCat.IsWeakEquivalence.of_retractArrow ?_
    (isWeakEquivalence_pickLabel (D := D) K M (c := c))
  refine
    { i := Arrow.homMk (χ.sortByColour K M)
        (Limits.Pi.map fun t => (χ.colourPartι t).app (Canon.SegalGamma.mk M, K)) ?_
      r := Arrow.homMk (χ.forgetSort K M)
        (Limits.Pi.map fun t => (χ.toPart t).app (Canon.SegalGamma.mk M, K)) ?_
      retract := Arrow.hom_ext _ _ (χ.sortByColour_forgetSort K M)
        (Limits.Pi.hom_ext _ _ fun t => ?_) }
  · refine Limits.Pi.hom_ext _ _ fun t => ?_
    simp only [Arrow.mk_hom, Category.assoc, Pi.lift_π, Pi.map_π, Pi.lift_π_assoc]
    exact χ.sortByColour_pickLabel K M t
  · refine Limits.Pi.hom_ext _ _ fun t => ?_
    simp only [Arrow.mk_hom, Category.assoc, Pi.lift_π, Pi.map_π, Pi.lift_π_assoc]
    exact χ.forgetSort_toPart K M t
  · simp only [Arrow.comp_right, Arrow.id_right, Arrow.homMk_right, Category.assoc, Pi.map_π,
      Pi.map_π_assoc, Category.id_comp]
    exact (congrArg (_ ≫ ·) (NatTrans.congr_app (χ.colourPartι_toPart t) _)).trans
      (Category.comp_id _)

/-- With no label the bordisms of one colour form a weakly contractible space. -/
theorem isWeakEquivalence_toUnit_colourPart_zero :
    HigherCat.IsWeakEquivalence (toUnit ((χ.colourPart t).obj (Canon.SegalGamma.mk 0, K))) := by
  have h0 := (HigherCat.Bridge.isSymmetricMonoidal_ofGammaSpace
    (Canon.isSymmetricMonoidalNFoldSegalSpace_fieldStructure D)).2 0 K
  let F := fun _ : Fin 0 =>
    ((HigherCat.Bridge.ofGammaSpace (StructuredFamily.gammaSpace (fieldStructure D))).obj
      (1 : ℕ)).obj K
  have hterm : HigherCat.IsWeakEquivalence (toUnit (∏ᶜ F)) :=
    have : IsIso (toUnit (∏ᶜ F)) := ⟨⟨Pi.lift fun i => i.elim0,
      Limits.Pi.hom_ext _ _ fun i => i.elim0, toUnit_unique _ _⟩⟩
    HigherCat.isWeakEquivalence_of_isIso _
  have h := h0.comp hterm
  refine HigherCat.IsWeakEquivalence.of_retractArrow
    (f' := toUnit ((StructuredFamily.gammaSpace (fieldStructure D)).obj
      (Canon.SegalGamma.mk 0, K))) ?_ ?_
  · exact
      { i := Arrow.homMk ((χ.colourPartι t).app _) (𝟙 _) (toUnit_unique _ _)
        r := Arrow.homMk ((χ.toPart t).app _) (𝟙 _) (toUnit_unique _ _)
        retract := Arrow.hom_ext _ _ (NatTrans.congr_app (χ.colourPartι_toPart t) _)
          (toUnit_unique _ _) }
  · exact h.of_homotopyClass_eq (congrArg HigherCat.HomotopyClass.mk (toUnit_unique _ _))

end Colouring

end CobordismLow.Coproduct
