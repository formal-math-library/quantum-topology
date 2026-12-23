import Canon.Bridge.Proofs.InfinityCat.PrLTensor.OperatorArrows
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness

/-!
# Transformations of the diagrams of algebras consist of operators

Let a transformation join the diagrams of two algebras among presentable infinity-categories and
preserve small colimits at `{*, 1}`.  By the Segal condition its component at `{*, 1, …, n}` is on
each member that at `{*, 1}`, so all its components, and all edges of the transformation, are
operators.

## Main results

* `InfinityCat.PrLTensor.exists_operator_component`: the components.
* `InfinityCat.PrLTensor.exists_operator_edge`: all edges.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open InfinityCat.CatTransfer (intervalEdge intervalTriangle)

noncomputable section

namespace InfinityCat.PrLTensor

open PresentableFamily

/-- The lift of pointed finite sets to the universe of the operad, as the shape of transformations
of diagrams. -/
abbrev shape : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, u}.obj NFin.{u}

/-- The edge of the cylinder over a vertex. -/
abbrev verticalEdge (k : shape.{u} _⦋0⦌) : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
  (shape.{u}.σ 0 k, intervalEdge 0 1 (Fin.zero_le _))

variable (H : shape.{u} ⊗ Δ[1] ⟶ CatInfty.{u}) {a a' : NFin.{u + 1} ⟶ PrLTensor.{w, u}}

/-- The edges of an end of a transformation are those of its diagram. -/
theorem app_end (i : Fin 2) {D : shape.{u} ⟶ CatInfty.{u}}
    (hD : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = D)
    (s : shape.{u} _⦋1⦌) :
    H.app _ (s, intervalEdge i i le_rfl) = D.app _ s := by
  subst hD
  refine congrArg (H.app _) (Prod.ext rfl ?_)
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  fin_cases i <;> fin_cases l <;> rfl

/-- The vertices of an end of a transformation are those of its diagram. -/
theorem app_end_vertex (i : Fin 2) {D : shape.{u} ⟶ CatInfty.{u}}
    (hD : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = D)
    (k : shape.{u} _⦋0⦌) :
    H.app _ (k, stdSimplex.obj₀Equiv.symm i) = D.app _ k := by
  subst hD
  refine congrArg (H.app _) (Prod.ext rfl ?_)
  exact (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)

/-- The ends of an edge over a vertex. -/
theorem δ_verticalEdge (k : shape.{u} _⦋0⦌) :
    (shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ 1 (verticalEdge k) = (k, stdSimplex.obj₀Equiv.symm 0) ∧
      (shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ 0 (verticalEdge k) =
        (k, stdSimplex.obj₀Equiv.symm 1) :=
  ⟨Prod.ext (δ_comp_σ_succ_apply (S := shape.{u}) (n := 0) 0 k)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl),
    Prod.ext (δ_comp_σ_self_apply (S := shape.{u}) (n := 0) 0 k)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)⟩

/-- The values of an end of a transformation of diagrams of algebras. -/
theorem obj_app_end (i : Fin 2)
    (hD : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = diagram a)
    (k : shape.{u} _⦋0⦌) :
    (EnrichedFunctor.obj (H.app _ (k, stdSimplex.obj₀Equiv.symm i)) ⟨⟨0⟩⟩ : CatObj.{u}) =
      CatFamily.productObj (toCatFamily (vertexFamily (a.app _ (NFin.ofULift.app _ k)))) := by
  rw [app_end_vertex H i hD k]
  rfl

variable (h₀ : ι₀ ≫ H = diagram a) (h₁ : ι₁ ≫ H = diagram a')
include h₀ h₁

/-- A component has an arrow between the products. -/
theorem exists_componentArrow (k : shape.{u} _⦋0⦌) :
    ∃ f : CatFamily.productObj (toCatFamily (vertexFamily (a.app _ (NFin.ofULift.app _ k)))) ⟶
        CatFamily.productObj (toCatFamily (vertexFamily (a'.app _ (NFin.ofULift.app _ k)))),
      Straightening.arrowOfEdge (C := CatObj.{u}) (H.app _ (verticalEdge k)) = Arrow.mk f :=
  exists_arrow ((Edge.mk (verticalEdge k) (δ_verticalEdge k).1 (δ_verticalEdge k).2).map H)
    (obj_app_end H 0 h₀ k) (obj_app_end H 1 h₁ k)

variable (ha : IsOperadMap (𝟙 NFin.{u + 1}) proj.{w, u} a)
  (ha' : IsOperadMap (𝟙 NFin.{u + 1}) proj.{w, u} a')
  (hc : ∀ f : CatFamily.productObj (toCatFamily
        (vertexFamily (a.app _ (NFin.ofULift.app _ ⟨NFin.pt.{u} 1⟩)))) ⟶
      CatFamily.productObj (toCatFamily
        (vertexFamily (a'.app _ (NFin.ofULift.app _ ⟨NFin.pt.{u} 1⟩)))),
    Straightening.arrowOfEdge (C := CatObj.{u}) (H.app _ (verticalEdge ⟨NFin.pt.{u} 1⟩)) =
      Arrow.mk f → SSet.PreservesSmallColimits.{w} (X := (CatFamily.productObj _).carrier)
        (Y := (CatFamily.productObj _).carrier) f)
include ha ha' hc

/-- The component at `{*, 1, …, n}` is an operator over the identity. -/
theorem exists_operator_component (n : ℕ) :
    ∃ (f : CatFamily.productObj (toCatFamily
          (vertexFamily (a.app _ (NFin.ofULift.app _ ⟨NFin.pt.{u} n⟩)))) ⟶
        CatFamily.productObj (toCatFamily
          (vertexFamily (a'.app _ (NFin.ofULift.app _ ⟨NFin.pt.{u} n⟩)))))
      (o : toCatFamily (vertexFamily (a.app _ (NFin.ofULift.app _ ⟨NFin.pt.{u} n⟩))) ⟶
        toCatFamily (vertexFamily (a'.app _ (NFin.ofULift.app _ ⟨NFin.pt.{u} n⟩)))),
      IsMultilinear.{w} o ∧
        Straightening.arrowOfEdge (C := CatObj.{u}) (H.app _ (verticalEdge ⟨NFin.pt.{u} n⟩)) =
          Arrow.mk f ∧
        (ComposableArrows.mk₁ (show FinPtd.of.{u + 1}
            (vertexFamily (a.app _ (NFin.ofULift.app _ ⟨NFin.pt.{u} n⟩))).1 ⟶ FinPtd.of
            (vertexFamily (a'.app _ (NFin.ofULift.app _ ⟨NFin.pt.{u} n⟩))).1 from
              CatFamily.index o) : ComposableArrows FinPtd.{u + 1} 1) =
          NFin.{u + 1}.σ 0 (NFin.pt n) ∧
        AreNaturallyEquivalent f (CatFamily.productHom o) := by
  obtain ⟨v, hv⟩ := exists_componentArrow H h₀ h₁ ⟨NFin.pt.{u} n⟩
  obtain ⟨v₁, hv₁⟩ := exists_componentArrow H h₀ h₁ ⟨NFin.pt.{u} 1⟩
  let X := vertexFamily (a.app _ (NFin.ofULift.app _ (⟨NFin.pt.{u} n⟩ : shape.{u} _⦋0⦌)))
  let Y := vertexFamily (a'.app _ (NFin.ofULift.app _ (⟨NFin.pt.{u} n⟩ : shape.{u} _⦋0⦌)))
  suffices hproj : ∀ i : Fin n,
      ∃ φ : (toCatFamily X).member (Fin.cast (card_family_pt ha.1 n).symm i) ⟶
          (toCatFamily Y).member (Fin.cast (card_family_pt ha'.1 n).symm i),
        SSet.PreservesSmallColimits.{w} φ ∧ AreNaturallyEquivalent
          (v ≫ piSSetProj (X := (toCatFamily Y).member) (Fin.cast (card_family_pt ha'.1 n).symm i))
          (piSSetProj (X := (toCatFamily X).member) (Fin.cast (card_family_pt ha.1 n).symm i) ≫
            φ) by
    obtain ⟨o, ho, hvo, hidx⟩ := exists_operator_of_projections (card_family_pt ha.1 n)
      (card_family_pt ha'.1 n) hproj
    exact ⟨v, o, ho, hv, hidx, hvo⟩
  intro i
  let R := NFin.rho.{u} n i
  obtain ⟨E, hE, hEρ⟩ := exists_isEquivalence_diagramFunctor_rho ha n i
  obtain ⟨E', hE', hEρ'⟩ := exists_isEquivalence_diagramFunctor_rho ha' n i
  obtain ⟨-, _, G, hG, hG'⟩ := id hE'
  have hR₁ : shape.{u}.δ 1 ⟨R.edge⟩ = ⟨NFin.pt n⟩ := congrArg ULift.up R.src_eq
  have hR₀ : shape.{u}.δ 0 ⟨R.edge⟩ = ⟨NFin.pt 1⟩ := congrArg ULift.up R.tgt_eq
  -- the arrows of the diagrams at `ρ^i`
  have hD : Straightening.arrowOfEdge (C := CatObj.{u})
      (H.app _ ((⟨R.edge⟩ : shape.{u} _⦋1⦌), intervalEdge 0 0 le_rfl)) =
        Arrow.mk (show CatFamily.productObj (toCatFamily X) ⟶ CatFamily.productObj (toCatFamily
          (vertexFamily (a.app _ (NFin.ofULift.app _ (⟨NFin.pt.{u} 1⟩ : shape.{u} _⦋0⦌))))) from
            diagramFunctor a R) := by
    refine (congrArg Straightening.arrowOfEdge (app_end H 0 h₀ _)).trans ?_
    exact CatTransfer.arrowOfEdge_edge ((Edge.mk (X := shape.{u}) ⟨R.edge⟩ hR₁ hR₀).map (diagram a))
  have hD' : Straightening.arrowOfEdge (C := CatObj.{u})
      (H.app _ ((⟨R.edge⟩ : shape.{u} _⦋1⦌), intervalEdge 1 1 le_rfl)) =
        Arrow.mk (show CatFamily.productObj (toCatFamily Y) ⟶ CatFamily.productObj (toCatFamily
          (vertexFamily (a'.app _ (NFin.ofULift.app _ (⟨NFin.pt.{u} 1⟩ : shape.{u} _⦋0⦌))))) from
            diagramFunctor a' R) := by
    refine (congrArg Straightening.arrowOfEdge (app_end H 1 h₁ _)).trans ?_
    exact CatTransfer.arrowOfEdge_edge
      ((Edge.mk (X := shape.{u}) ⟨R.edge⟩ hR₁ hR₀).map (diagram a'))
  -- the two triangles over `ρ^i`
  let T : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌ :=
    (shape.{u}.σ 1 ⟨R.edge⟩, intervalTriangle 0 0 1 le_rfl (Fin.zero_le _))
  let T' : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌ :=
    (shape.{u}.σ 0 ⟨R.edge⟩, intervalTriangle 0 1 1 (Fin.zero_le _) le_rfl)
  have hint : ∀ {x y : (Δ[1] : SSet.{u + 1}) _⦋1⦌},
      (∀ l, stdSimplex.asOrderHom x l = stdSimplex.asOrderHom y l) → x = y :=
    fun h => SSet.stdSimplex.ext _ _ h
  have hd : ∀ j, H.app _ ((shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ j T) =
      CatInfty.{u}.δ j (H.app _ T) := fun j => SSet.δ_naturality_apply H j T
  have hd' : ∀ j, H.app _ ((shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ j T') =
      CatInfty.{u}.δ j (H.app _ T') := fun j => SSet.δ_naturality_apply H j T'
  let diag : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
    (⟨R.edge⟩, intervalEdge 0 1 (Fin.zero_le _))
  have t₂ : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ 2 T =
      ((⟨R.edge⟩ : shape.{u} _⦋1⦌), intervalEdge 0 0 le_rfl) :=
    Prod.ext (δ_comp_σ_succ_apply (S := shape.{u}) (n := 1) 1 _)
      (hint fun l => by fin_cases l <;> rfl)
  have t₀ : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ 0 T = verticalEdge ⟨NFin.pt.{u} 1⟩ :=
    Prod.ext ((δ_comp_σ_of_le_apply (S := shape.{u}) (n := 0) (i := (0 : Fin 2))
      (j := (0 : Fin 1)) le_rfl _).trans
      (congrArg _ hR₀)) (hint fun l => by fin_cases l <;> rfl)
  have t₁ : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ 1 T = diag :=
    Prod.ext (δ_comp_σ_self_apply (S := shape.{u}) (n := 1) 1 _)
      (hint fun l => by fin_cases l <;> rfl)
  have t₂' : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ 2 T' = verticalEdge ⟨NFin.pt.{u} n⟩ :=
    Prod.ext ((δ_comp_σ_of_gt_apply (S := shape.{u}) (n := 0) (i := (1 : Fin 2))
      (j := (0 : Fin 1)) (by decide)
      _).trans (congrArg _ hR₁)) (hint fun l => by fin_cases l <;> rfl)
  have t₀' : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ 0 T' =
      ((⟨R.edge⟩ : shape.{u} _⦋1⦌), intervalEdge 1 1 le_rfl) :=
    Prod.ext (δ_comp_σ_self_apply (S := shape.{u}) (n := 1) 0 _)
      (hint fun l => by fin_cases l <;> rfl)
  have t₁' : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ 1 T' = diag :=
    Prod.ext (δ_comp_σ_succ_apply (S := shape.{u}) (n := 1) 0 _)
      (hint fun l => by fin_cases l <;> rfl)
  let hδ : ∀ d : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌, CatInfty.{u} _⦋1⦌ := fun d => H.app _ d
  obtain ⟨g, hg⟩ := exists_arrow ((Edge.mk' diag).map H)
    (A := CatFamily.productObj (toCatFamily X))
    (B := CatFamily.productObj (toCatFamily
      (vertexFamily (a'.app _ (NFin.ofULift.app _ (⟨NFin.pt.{u} 1⟩ : shape.{u} _⦋0⦌))))))
    ((congrArg (fun z => (EnrichedFunctor.obj (H.app _ z) ⟨⟨0⟩⟩ : CatObj.{u}))
      (Prod.ext hR₁ (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))).trans
        (obj_app_end H 0 h₀ _))
    ((congrArg (fun z => (EnrichedFunctor.obj (H.app _ z) ⟨⟨0⟩⟩ : CatObj.{u}))
      (Prod.ext hR₀ (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))).trans
        (obj_app_end H 1 h₁ _))
  have e : AreNaturallyEquivalent g (diagramFunctor a R ≫ v₁) :=
    areNaturallyEquivalent_of_triangle (H.app _ T)
      (((congrArg Straightening.arrowOfEdge ((hd 2).symm.trans (congrArg hδ t₂))).trans hD))
      ((congrArg Straightening.arrowOfEdge ((hd 0).symm.trans (congrArg hδ t₀))).trans hv₁)
      ((congrArg Straightening.arrowOfEdge ((hd 1).symm.trans (congrArg hδ t₁))).trans hg)
  have e' : AreNaturallyEquivalent g (v ≫ diagramFunctor a' R) :=
    areNaturallyEquivalent_of_triangle (H.app _ T')
      ((congrArg Straightening.arrowOfEdge ((hd' 2).symm.trans (congrArg hδ t₂'))).trans hv)
      ((congrArg Straightening.arrowOfEdge ((hd' 0).symm.trans (congrArg hδ t₀'))).trans hD')
      ((congrArg Straightening.arrowOfEdge ((hd' 1).symm.trans (congrArg hδ t₁'))).trans hg)
  -- the member
  have := hE.1
  have := hE.2.1
  have := hE'.1
  refine ⟨E ≫ v₁ ≫ G, PresentableObj.preservesSmallColimits_comp
    hE.preservesSmallColimits (PresentableObj.preservesSmallColimits_comp
      (hc v₁ hv₁) ?_), ?_⟩
  · exact (show IsEquivalence G from ⟨hE'.2.1, hE'.1, E', hG'.symm, hG.symm⟩).preservesSmallColimits
  have k₁ :=
    ((hEρ'.comp_left v).symm.trans (e'.symm.trans (e.trans (hEρ.comp_right v₁)))).comp_right G
  have k₂ := (hG.comp_left (v ≫ piSSetProj (X := (toCatFamily Y).member)
    (Fin.cast (card_family_pt ha'.1 n).symm i)))
  simp only [Category.comp_id] at k₁ k₂
  exact k₂.trans k₁

/-- Every edge of the transformation is an operator over its map of pointed finite sets. -/
theorem exists_operator_edge (s : shape.{u} _⦋1⦌) (i j : Fin 2) (hij : i ≤ j)
    {k l : shape.{u} _⦋0⦌} (hk : shape.{u}.δ 1 s = k) (hl : shape.{u}.δ 0 s = l) :
    ∃ (f : CatFamily.productObj (toCatFamily
          (vertexFamily ((![a, a'] i).app _ (NFin.ofULift.app _ k)))) ⟶
        CatFamily.productObj (toCatFamily
          (vertexFamily ((![a, a'] j).app _ (NFin.ofULift.app _ l)))))
      (o : toCatFamily (vertexFamily ((![a, a'] i).app _ (NFin.ofULift.app _ k))) ⟶
        toCatFamily (vertexFamily ((![a, a'] j).app _ (NFin.ofULift.app _ l)))),
      IsMultilinear.{w} o ∧
        Straightening.arrowOfEdge (C := CatObj.{u}) (H.app _ (s, intervalEdge i j hij)) =
          Arrow.mk f ∧
        NFin.ofULift.app _ s = ComposableArrows.mk₁ (show FinPtd.of.{u + 1}
            (vertexFamily ((![a, a'] i).app _ (NFin.ofULift.app _ k))).1 ⟶ FinPtd.of
            (vertexFamily ((![a, a'] j).app _ (NFin.ofULift.app _ l))).1 from
              CatFamily.index o) ∧
        AreNaturallyEquivalent f (CatFamily.productHom o) := by
  -- an edge of an end
  have hend : ∀ (i : Fin 2) {b : NFin.{u + 1} ⟶ PrLTensor.{w, u}}
      (_ : b ≫ proj = 𝟙 _)
      (_ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = diagram b)
      (s : shape.{u} _⦋1⦌) {k l : shape.{u} _⦋0⦌} (_ : shape.{u}.δ 1 s = k)
      (_ : shape.{u}.δ 0 s = l),
      ∃ o : toCatFamily (vertexFamily (b.app _ (NFin.ofULift.app _ k))) ⟶
          toCatFamily (vertexFamily (b.app _ (NFin.ofULift.app _ l))),
        IsMultilinear.{w} o ∧
          Straightening.arrowOfEdge (C := CatObj.{u}) (H.app _ (s, intervalEdge i i le_rfl)) =
            Arrow.mk (show CatFamily.productObj (toCatFamily (vertexFamily
                (b.app _ (NFin.ofULift.app _ k)))) ⟶ CatFamily.productObj (toCatFamily
                (vertexFamily (b.app _ (NFin.ofULift.app _ l)))) from CatFamily.productHom o) ∧
          NFin.ofULift.app _ s = ComposableArrows.mk₁ (show FinPtd.of.{u + 1}
              (vertexFamily (b.app _ (NFin.ofULift.app _ k))).1 ⟶ FinPtd.of
              (vertexFamily (b.app _ (NFin.ofULift.app _ l))).1 from CatFamily.index o) := by
    intro i b hb hD s k l hk hl
    obtain ⟨o, ho, harrow, hidx⟩ := exists_operatorArrow_toCatInfty
      ((NFin.ofULift ≫ b).app _ s) (x := b.app _ (NFin.ofULift.app _ k))
      (y := b.app _ (NFin.ofULift.app _ l))
      ((SSet.δ_naturality_apply (NFin.ofULift ≫ b) 1 s).symm.trans (congrArg _ hk))
      ((SSet.δ_naturality_apply (NFin.ofULift ≫ b) 0 s).symm.trans (congrArg _ hl))
    exact ⟨o, ho, (congrArg Straightening.arrowOfEdge (app_end H i hD s)).trans harrow,
      (ConcreteCategory.congr_hom (congr_app hb (op ⦋1⦌)) (NFin.ofULift.app _ s)).symm.trans
        hidx⟩
  rcases (show (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 1) by
    fin_cases i <;> fin_cases j <;> simp_all) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨o, ho, hf, hs⟩ := hend 0 ha.1 h₀ s hk hl
    exact ⟨_, o, ho, hf, hs, areNaturallyEquivalent_refl _⟩
  · obtain ⟨o, ho, hf, hs⟩ := hend 1 ha'.1 h₁ s hk hl
    exact ⟨_, o, ho, hf, hs, areNaturallyEquivalent_refl _⟩
  -- an edge between the ends is one of the first end followed by a component
  obtain ⟨n, rfl⟩ : ∃ n, l = ⟨NFin.pt.{u} n⟩ :=
    ⟨(nerveEquiv l.down).card, ULift.ext _ _ (nerveEquiv.symm_apply_apply l.down).symm⟩
  obtain ⟨o, ho, hf, hs⟩ := hend 0 ha.1 h₀ s hk hl
  obtain ⟨f', o', ho', hf', hs', he'⟩ := exists_operator_component H h₀ h₁ ha ha' hc n
  let diag : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ := (s, intervalEdge 0 1 (Fin.zero_le _))
  obtain ⟨g, hg⟩ := exists_arrow ((Edge.mk' diag).map H)
    (A := CatFamily.productObj (toCatFamily (vertexFamily (a.app _ (NFin.ofULift.app _ k)))))
    (B := CatFamily.productObj (toCatFamily
      (vertexFamily (a'.app _ (NFin.ofULift.app _ (⟨NFin.pt.{u} n⟩ : shape.{u} _⦋0⦌))))))
    ((congrArg (fun z => (EnrichedFunctor.obj (H.app _ z) ⟨⟨0⟩⟩ : CatObj.{u}))
      (Prod.ext hk (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))).trans
        (obj_app_end H 0 h₀ _))
    ((congrArg (fun z => (EnrichedFunctor.obj (H.app _ z) ⟨⟨0⟩⟩ : CatObj.{u}))
      (Prod.ext hl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))).trans
        (obj_app_end H 1 h₁ _))
  let T : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌ :=
    (shape.{u}.σ 1 s, intervalTriangle 0 0 1 le_rfl (Fin.zero_le _))
  have t₂ : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ 2 T = (s, intervalEdge 0 0 le_rfl) :=
    Prod.ext (δ_comp_σ_succ_apply (S := shape.{u}) (n := 1) 1 _)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  have t₀ : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ 0 T = verticalEdge ⟨NFin.pt.{u} n⟩ :=
    Prod.ext ((δ_comp_σ_of_le_apply (S := shape.{u}) (n := 0) (i := (0 : Fin 2))
      (j := (0 : Fin 1)) le_rfl _).trans (congrArg _ hl))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  have t₁ : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ 1 T = diag :=
    Prod.ext (δ_comp_σ_self_apply (S := shape.{u}) (n := 1) 1 _)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  have hd : ∀ m, H.app _ ((shape.{u} ⊗ Δ[1] : SSet.{u + 1}).δ m T) =
      CatInfty.{u}.δ m (H.app _ T) := fun m => SSet.δ_naturality_apply H m T
  let hδ : ∀ d : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌, CatInfty.{u} _⦋1⦌ := fun d => H.app _ d
  have e := areNaturallyEquivalent_of_triangle (H.app _ T)
    ((congrArg Straightening.arrowOfEdge ((hd 2).symm.trans (congrArg hδ t₂))).trans hf)
    ((congrArg Straightening.arrowOfEdge ((hd 0).symm.trans (congrArg hδ t₀))).trans hf')
    ((congrArg Straightening.arrowOfEdge ((hd 1).symm.trans (congrArg hδ t₁))).trans hg)
  refine ⟨g, o ≫ o', isMultilinear_comp ho ho', hg, hs.trans
    (mk₁_comp_of_degenerate _ _ _ hs').symm, ?_⟩
  exact (congrArg (AreNaturallyEquivalent g) (CatFamily.productHom_comp o o').symm).mp
    (e.trans (he'.comp_left (CatFamily.productHom o)))

end InfinityCat.PrLTensor
