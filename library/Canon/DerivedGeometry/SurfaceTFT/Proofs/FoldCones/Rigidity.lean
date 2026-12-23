import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ConeMaps
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.InvertedEdges
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldCones.Endomorphism
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldCones.Lift
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldCones.Retraction
import Canon.Lemmas.InfinityCat.KanExtension.Decompose
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects

/-!
# Endomorphisms of the apex of a colimit cone on a bar construction

An endomorphism of the apex of a colimit cone on the bar construction in the operad of presentable
infinity-categories that preserves small colimits and fixes the retraction of the elements of the
cone on those of the diagram is an equivalence: it gives a homotopy of the cone in the operad,
and so an edge between the apices of two colimit cones.

## Main results

* `FieldTheoryResults.SurfaceTFT.isEquivalence_of_fixes_retraction`.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat InfinityCat.NerveCone InfinityCat.PrLTensor InfinityFoundations

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-- The functor of products keeps identities. -/
theorem productHom_id (X : CatFamily.{u}) : CatFamily.productHom (𝟙 X) = 𝟙 _ :=
  piSSet_hom_ext fun j => by
    ext d x
    rfl

/-! ### The shapes -/

/-- The shape of a cone of the next universe, in this one. -/
def lowerCone : Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⥤ Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) :=
  Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1))

/-- Lowering and raising a cone changes nothing. -/
theorem lowerCone_comp :
    lowerCone.{u} ⋙ Join.mapPair (DeltaN.changeUniverse.{u + 1, u} 1) (𝟭 (Fin 1)) = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun z => by rcases z with a | b <;> rfl)
    fun a b g => by cases g <;> rfl

/-- The map of a cone of the next universe to the lifted cone of this one. -/
def toLiftedCone : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1))) where
  app _ := ↾fun y => ⟨(y : ComposableArrows _ _) ⋙ lowerCone⟩
  naturality _ _ _ := rfl

theorem toLiftedCone_coneDiagram
    (C : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u}) :
    toLiftedCone ≫ coneDiagram C = C ≫ toCatInfty := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
  exact congrArg ((C ≫ toCatInfty).app d)
    ((Functor.assoc (y : ComposableArrows _ _) _ _).trans
      ((congrArg ((y : ComposableArrows _ _) ⋙ ·) lowerCone_comp).trans (Functor.comp_id _)))

section Interval

variable (K : Type u) [Category.{0} K]

/-- The vertex of the interval of an object of the double cone. -/
def doubleMarkObj (z : Join K (Fin 2)) : Fin 2 :=
  match z with
  | Join.left _a => 0
  | Join.right b => b

theorem doubleMarkObj_le {x y : Join K (Fin 2)} (g : x ⟶ y) :
    doubleMarkObj K x ≤ doubleMarkObj K y := by
  cases g with
  | left a b g => exact le_rfl
  | right a b g => exact leOfHom g
  | edge a b => exact Fin.zero_le _

/-- The position of a double cone in time. -/
def doubleMark : nerve (Join K (Fin 2)) ⟶ Δ[1] where
  app _ := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => doubleMarkObj K ((x : ComposableArrows (Join K (Fin 2)) _).obj i), fun _ _ hij =>
      doubleMarkObj_le K ((x : ComposableArrows (Join K (Fin 2)) _).map (homOfLE hij))⟩)
  naturality _ _ _ := rfl

/-- A double cone in a cone and time. -/
abbrev coneTime : nerve (Join K (Fin 2)) ⟶ Δ[1] ⊗ nerve (Join K (Fin 1)) :=
  lift (doubleMark K) (nerveMap (collapse K 1))

theorem endCone_coneTime (j : Fin 2) :
    endCone j ≫ coneTime K = lift (endCone j ≫ doubleMark K) (𝟙 _) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  rw [Category.assoc, lift_snd, lift_snd]
  have key : mapVertices K (endVertex j).toOrderHom ⋙ collapse K 1 = 𝟭 _ := by
    refine CategoryTheory.Functor.hext (fun z => ?_) fun a b g => ?_
    · rcases z with a | b
      · rfl
      · obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
    · cases g with
      | left a b g => rfl
      | right a b g =>
        obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
      | edge c d =>
        obtain rfl : d = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
  exact (SSet.hom_ext fun _ => rfl :
    _ = nerveMap (mapVertices K (endVertex j).toOrderHom ⋙ collapse K 1)).trans
      ((congrArg nerveMap key).trans (SSet.hom_ext fun _ => rfl))

theorem endCone_zero_doubleMark :
    endCone 0 ≫ doubleMark K = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y =>
    SSet.stdSimplex.ext _ _ fun i => ?_
  change doubleMarkObj K ((mapVertices K (endVertex (0 : Fin 2)).toOrderHom).obj
    ((y : ComposableArrows (Join K (Fin 1)) _).obj i)) = 0
  rcases (y : ComposableArrows (Join K (Fin 1)) _).obj i with a | b <;> rfl

end Interval

/-- The later of two times. -/
def timeMax : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _d := ↾fun z => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => max (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i), fun _ _ h =>
      max_le_max ((stdSimplex.asOrderHom z.1).monotone h) ((stdSimplex.asOrderHom z.2).monotone h)⟩)
  naturality _ _ _ := rfl

/-- **An endomorphism of the apex of a colimit cone that preserves small colimits and fixes the
retraction on the diagram is an equivalence.** -/
theorem isEquivalence_of_fixes_retraction
    (C : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u})
    (hC : IsColimitOver proj C) (hpt : (C ≫ proj).app _ (rightVertex _ 0 0) = NFin.pt.{u + 1} 1)
    {R : catElements (coneDiagram C) ⟶ apexCategory C} (hR : InvertsTransport (coneDiagram C) R)
    (hRi : AreNaturallyEquivalent (catElements.inclusion _ apexVertex.{u} ≫ R) (𝟙 _))
    (ψ : apexCategory C ⟶ apexCategory C) (hψc : SSet.PreservesSmallColimits.{w} ψ)
    (hψ : AreNaturallyEquivalent (barPull C ≫ R ≫ ψ) (barPull C ≫ R)) :
    InfinityCat.IsEquivalence ψ := by
  have hRe : InfinityCat.IsEquivalence (catElements.inclusion _ apexVertex.{u} ≫ R) :=
    (isEquivalence_of_isIso (𝟙 (apexCategory C))).of_areNaturallyEquivalent hRi.symm
  obtain ⟨H, hH₀, hH₁, hHl, hHr⟩ := exists_endomorphismTransformation hR hRe ψ hψ
  let L := nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1))
  have : Quasicategory CatInfty.{u} := InfinityCat.Straightening.quasicategory_catInfty
  let G : Δ[1] ⊗ L ⟶ CatInfty.{u} := (β_ Δ[1] L).hom ≫ toLiftedCone ▷ Δ[1] ≫ H
  have hends : (cylinderEnds L).ι ≫ G = (cylinderEnds L).ι ≫ snd _ _ ≫ C ≫ toCatInfty := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨t, y⟩, ht⟩ => ?_
    have hcone : (coneDiagram C).app d (toLiftedCone.app d y) = (C ≫ toCatInfty).app d y :=
      congrArg (fun φ : L ⟶ CatInfty.{u} => φ.app d y) (toLiftedCone_coneDiagram C)
    change H.app d (toLiftedCone.app d y, t) = (C ≫ toCatInfty).app d y
    rcases subsetCube.mem_boundary_one_iff.1 ht with h | h
    · obtain rfl : t = stdSimplex.const 1 0 d := SSet.stdSimplex.ext _ _ fun i =>
        le_antisymm (h ▸ (stdSimplex.asOrderHom t).monotone (Fin.le_last i)) (Fin.zero_le _)
      exact (congrArg (fun φ : SSet.uliftFunctor.{u + 1, u}.obj
        (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1))) ⟶ CatInfty.{u} =>
          φ.app d (toLiftedCone.app d y)) hH₀).trans hcone
    · obtain rfl : t = stdSimplex.const 1 1 d := SSet.stdSimplex.ext _ _ fun i =>
        le_antisymm (Fin.le_last _) (h ▸ (stdSimplex.asOrderHom t).monotone (Fin.zero_le i))
      exact (congrArg (fun φ : SSet.uliftFunctor.{u + 1, u}.obj
        (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1))) ⟶ CatInfty.{u} =>
          φ.app d (toLiftedCone.app d y)) hH₁).trans hcone
  have hvalue : ∀ v : L _⦋0⦌, (coneDiagram C).app _ (toLiftedCone.app _ v) =
      toCatInfty.app _ (C.app _ v) := fun v =>
    congrArg (fun φ : L ⟶ CatInfty.{u} => φ.app _ v) (toLiftedCone_coneDiagram C)
  -- the components
  have hedge : ∀ (v : L _⦋0⦌), ∃ e : Edge ((coneDiagram C).app _ (toLiftedCone.app _ v))
      ((coneDiagram C).app _ (toLiftedCone.app _ v)),
      e.edge = G.app (op ⦋1⦌) (intervalEdge, L.σ 0 v) ∧
      e.edge = SSet.yonedaEquiv (lift (SSet.const (toLiftedCone.app _ v)) (𝟙 Δ[1]) ≫ H) := by
    intro v
    let e := SSet.yonedaEquiv (lift (SSet.const (toLiftedCone.app _ v)) (𝟙 Δ[1]) ≫ H)
    refine ⟨Edge.mk e
      ((δ_one_component H _).trans (congrArg (fun φ : SSet.uliftFunctor.{u + 1, u}.obj
        (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1))) ⟶ CatInfty.{u} =>
          φ.app (op ⦋0⦌) (toLiftedCone.app _ v)) hH₀))
      ((δ_zero_component H _).trans (congrArg (fun φ : SSet.uliftFunctor.{u + 1, u}.obj
        (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1))) ⟶ CatInfty.{u} =>
          φ.app (op ⦋0⦌) (toLiftedCone.app _ v)) hH₁)), ?_, rfl⟩
    change H.app (op ⦋1⦌) _ = H.app (op ⦋1⦌) (toLiftedCone.app _ (L.σ 0 v), intervalEdge)
    refine congrArg (H.app (op ⦋1⦌)) (Prod.ext ?_ rfl)
    refine Eq.trans ?_ (SSet.σ_naturality_apply toLiftedCone 0 v).symm
    exact congrArg (fun r => (SSet.uliftFunctor.{u + 1, u}.obj _).map r (toLiftedCone.app _ v))
      (Subsingleton.elim _ _)
  have happly : ∀ (e : Edge ((coneDiagram C).app _ ⟨apexVertex.{u}⟩)
      ((coneDiagram C).app _ ⟨apexVertex.{u}⟩)), e.edge = SSet.yonedaEquiv
        (lift (SSet.const (⟨apexVertex.{u}⟩ : (SSet.uliftFunctor.{u + 1, u}.obj
          (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)))) _⦋0⦌)) (𝟙 Δ[1]) ≫ H) →
      AreNaturallyEquivalent (CatInfty.functor e).hom ψ := fun e he => by
    have h₁ := hHr e he
    have h₂ := hRi.comp_right ψ
    have h₃ := hRi.comp_left (CatInfty.functor e).hom
    rw [Category.assoc] at h₂
    exact ((congrArg (fun z => AreNaturallyEquivalent z _) (Category.comp_id _)).mp h₃.symm).trans
      (h₁.trans ((congrArg (AreNaturallyEquivalent _) (Category.id_comp ψ)).mp h₂))
  obtain ⟨H', hH', hH'ν, hH'G⟩ := exists_homotopy_lift C G hends fun v => by
    obtain ⟨e, he, heH⟩ := hedge v
    rcases hv : nerveEquiv v with a | b
    · obtain rfl : v = nerveEquiv.symm (Join.left a) := (Equiv.eq_symm_apply nerveEquiv).2 hv
      let k : (nerve (DeltaN.{u} 1)ᵒᵖ) _⦋0⦌ := nerveEquiv.symm ((DeltaN.changeUniverse 1).obj a)
      let v₀ : L _⦋0⦌ := nerveEquiv.symm (Join.left a)
      have hk : toLiftedCone.app _ v₀ =
          ⟨(nerveMap (Join.inclLeft _ (Fin 1))).app _ k⟩ :=
        congrArg ULift.up (ComposableArrows.ext₀ rfl)
      have key : ∀ (w : (SSet.uliftFunctor.{u + 1, u}.obj
            (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)))) _⦋0⦌)
          (_ : w = ⟨(nerveMap (Join.inclLeft _ (Fin 1))).app _ k⟩)
          (e : Edge ((coneDiagram C).app _ w) ((coneDiagram C).app _ w)),
          e.edge = SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ H) →
            AreNaturallyEquivalent (CatInfty.functor e).hom (𝟙 _) := by
        rintro _ rfl e he
        exact hHl k e he
      refine ⟨(CatInfty.functor e).hom, 𝟙 _, PresentableFamily.isMultilinear_id _, ?_, ?_, ?_⟩
      · rw [← he]
        exact CatTransfer.arrowOfEdge_edge e
      · exact Eq.trans (b := NFin.{u + 1}.σ 0 (NFin.pt (vertexFamily (C.app _ v₀)).1))
          (nerve.σ₀_mk₀_eq (FinPtd.of.{u + 1} _)).symm
          (congrArg (NFin.{u + 1}.σ 0) (ComposableArrows.ext₀ rfl))
      · exact (congrArg (AreNaturallyEquivalent _) (productHom_id _).symm).mp (key _ hk e heH)
    · obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : v = nerveEquiv.symm (Join.right 0) := (Equiv.eq_symm_apply nerveEquiv).2 hv
      obtain ⟨o, ho, hoe, hoi⟩ := exists_operator_of_single
        (X := vertexFamily (C.app _ (rightVertex _ 0 0)))
        (Y := vertexFamily (C.app _ (rightVertex _ 0 0)))
        (congrArg (fun z : ComposableArrows FinPtd.{u + 1} 0 => (z.obj 0).card) hpt)
        (congrArg (fun z : ComposableArrows FinPtd.{u + 1} 0 => (z.obj 0).card) hpt)
        (φ := ψ) hψc
      have key : ∀ (w : (SSet.uliftFunctor.{u + 1, u}.obj
            (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)))) _⦋0⦌)
          (_ : w = ⟨apexVertex.{u}⟩)
          (e : Edge ((coneDiagram C).app _ w) ((coneDiagram C).app _ w)),
          e.edge = SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ H) →
            ∃ hw : ((CatInfty.obj ((coneDiagram C).app _ w)).obj : SSet.{u}) = apexCategory C,
              AreNaturallyEquivalent (CatInfty.functor e).hom
                (eqToHom hw ≫ ψ ≫ eqToHom hw.symm) := by
        rintro _ rfl e he
        refine ⟨rfl, ?_⟩
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact happly e he
      obtain ⟨hw, hew⟩ := key _ (congrArg ULift.up (ComposableArrows.ext₀ rfl)) e heH
      refine ⟨(CatInfty.functor e).hom, o, ho, ?_, ?_, ?_⟩
      · rw [← he]
        exact CatTransfer.arrowOfEdge_edge e
      · exact hoi.trans (congrArg (NFin.{u + 1}.σ 0) hpt.symm)
      · exact AreNaturallyEquivalent.trans
          ((congrArg (AreNaturallyEquivalent _)
            ((Category.id_comp _).trans (Category.comp_id ψ))).mp hew) hoe
  let ε : ∀ v : L _⦋0⦌, Edge (X := (Δ[1] ⊗ L : SSet.{u + 1}))
      ((Δ[1] ⊗ L : SSet.{u + 1}).δ 1 (intervalEdge, L.σ 0 v))
      ((Δ[1] ⊗ L : SSet.{u + 1}).δ 0 (intervalEdge, L.σ 0 v)) := fun v => Edge.mk' _
  have hinv : ∀ v : L _⦋0⦌, InfinityCat.IsEquivalence (CatInfty.functor ((ε v).map G)).hom →
      PrLTensor.{w, u}.IsInvertibleEdge (H'.app _ (intervalEdge, L.σ 0 v)) := fun v hv => by
    refine PrLTensor.isInvertibleEdge_of_isEquivalence_functor ((ε v).map H') ?_
      (isEquivalence_functor_of_areNaturallyEquivalent hH'G (ε v) hv)
    have h := congrArg (fun φ : Δ[1] ⊗ L ⟶ NFin.{u + 1} => φ.app _ (intervalEdge, L.σ 0 v)) hH'ν
    exact h.symm ▸ SSet.σ_naturality_apply (C ≫ proj) 0 v ▸ isInvertibleEdge_σ _
  have hleft : ∀ a, InfinityCat.IsEquivalence
      (CatInfty.functor ((ε (nerveEquiv.symm (Join.left a))).map G)).hom := fun a => by
    obtain ⟨e, he, heH⟩ := hedge (nerveEquiv.symm (Join.left a))
    let k : (nerve (DeltaN.{u} 1)ᵒᵖ) _⦋0⦌ := nerveEquiv.symm ((DeltaN.changeUniverse 1).obj a)
    have key : ∀ (w : (SSet.uliftFunctor.{u + 1, u}.obj
          (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)))) _⦋0⦌)
        (_ : w = ⟨(nerveMap (Join.inclLeft _ (Fin 1))).app _ k⟩)
        (e : Edge ((coneDiagram C).app _ w) ((coneDiagram C).app _ w)),
        e.edge = SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ H) →
          InfinityCat.IsEquivalence (CatInfty.functor e).hom := by
      rintro _ rfl e he
      have : Quasicategory (CatInfty.obj ((coneDiagram C).app _
          ⟨(nerveMap (Join.inclLeft _ (Fin 1))).app _ k⟩)).obj := (CatInfty.obj _).property
      exact (isEquivalence_of_isIso (𝟙 _)).of_areNaturallyEquivalent (hHl k e he).symm
    exact CatTransfer.isEquivalence_functor (isInvertibleEdge_of_edge_eq he
      (isInvertibleEdge_catInfty_of_isEquivalence e
        (key _ (congrArg ULift.up (ComposableArrows.ext₀ rfl)) e heH)))
  let K := (DeltaN.{u + 1} 1)ᵒᵖ
  let m : L ⟶ Δ[1] := endCone 1 ≫ doubleMark K
  have hatEnd : ∀ j : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 L) ≫ H' = C := by
    refine fun j => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    have hj : (stdSimplex.const 1 j d, y) ∈ (cylinderEnds L).obj d := by
      fin_cases j
      · exact subsetCube.mem_boundary_one_iff.2 (Or.inl rfl)
      · exact subsetCube.mem_boundary_one_iff.2 (Or.inr rfl)
    exact congrArg (fun φ : (cylinderEnds L : SSet.{u + 1}) ⟶ PrLTensor.{w, u} =>
      φ.app d ⟨_, hj⟩) hH'
  -- the cone at the later end, along a homotopy to `C`
  let W : L ⊗ Δ[1] ⟶ PrLTensor.{w, u} :=
    lift (lift (snd _ _) (fst _ _ ≫ m) ≫ timeMax) (fst _ _) ≫ H'
  have hW₀ : ι₀ ≫ W = lift m (𝟙 L) ≫ H' := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    refine congrArg (fun z => H'.app d (z, y)) (SSet.stdSimplex.ext _ _ fun i => ?_)
    exact max_eq_right (Fin.zero_le _)
  have hW₁ : ι₁ ≫ W = C := by
    refine Eq.trans ?_ (hatEnd 1)
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    refine congrArg (fun z => H'.app d (z, y)) (SSet.stdSimplex.ext _ _ fun i => ?_)
    exact max_eq_left (Fin.le_last _)
  have hW : IsInvertibleTransformation W := fun v => by
    refine (isInvertibleEdge_iff_edge _).2 ?_
    rcases hv : nerveEquiv v with a | b
    · obtain rfl : v = nerveEquiv.symm (Join.left a) := (Equiv.eq_symm_apply nerveEquiv).2 hv
      refine (congrArg PrLTensor.{w, u}.IsInvertibleEdge
        (congrArg (fun z => H'.app _ (z, _)) (SSet.stdSimplex.ext _ _ fun i => ?_))).mp
        (hinv _ (hleft a))
      exact (max_eq_left (Fin.zero_le _)).symm
    · obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : v = nerveEquiv.symm (Join.right 0) := (Equiv.eq_symm_apply nerveEquiv).2 hv
      refine (congrArg PrLTensor.{w, u}.IsInvertibleEdge ?_).mp
        (isInvertibleEdge_σ
          (H'.app _ (stdSimplex.obj₀Equiv.symm 1, nerveEquiv.symm (Join.right 0))))
      refine (SSet.σ_naturality_apply H' 0 _).symm.trans
        (congrArg (H'.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) rfl))
      exact (max_eq_right (Fin.le_last _)).symm
  obtain ⟨V, hV₀, hV₁, hV⟩ := AreNaturallyEquivalent.symm ⟨W, hW₀, hW₁, hW⟩
  have : InnerFibration (proj.{w, u}) := PrLTensor.innerFibration_proj
  have : @InnerFibration _ (nerve FinPtd.{u + 1}) proj.{w, u} := PrLTensor.innerFibration_proj
  have hC' : IsColimitOver proj (lift m (𝟙 L) ≫ H') := by
    have h := IsColimitOver.comp_transformation (p := proj) V (fun k =>
      isCoCartesianEdge_of_invStruct proj ((isInvertibleEdge_iff_edge _).1 (hV k)))
      (a := 𝟙 L) (by rw [Category.id_comp, hV₀]; exact hC)
    rwa [Category.id_comp, hV₁] at h
  -- the edge of the two cones
  let P : nerve (Join K (Fin 2)) ⟶ PrLTensor.{w, u} := coneTime K ≫ H'
  have hP₀ : nerveMap (inclZero K 1) ≫ P = C := by
    rw [nerveMap_inclZero_eq_endCone, ← Category.assoc, endCone_coneTime, endCone_zero_doubleMark]
    exact hatEnd 0
  have hP₁ : nerveMap (mapVertices K (succVertices 0)) ≫ P = lift m (𝟙 L) ≫ H' := by
    refine Eq.trans ?_ (congrArg (· ≫ H') (endCone_coneTime K 1))
    exact congrArg (fun F => nerveMap (mapVertices K F) ≫ P)
      (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  have hcc := IsColimitOver.isCoCartesianEdge P (hP₀.symm ▸ hC) (hP₁.symm ▸ hC')
  let v₀ : L _⦋0⦌ := nerveEquiv.symm (Join.right 0)
  have hPe : SSet.yonedaEquiv (rightSimplex K 1 ≫ P) = H'.app _ (intervalEdge, L.σ 0 v₀) := by
    refine congrArg (H'.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) ?_)
    · fin_cases i <;> rfl
    · exact ComposableArrows.ext₁ rfl rfl (ULift.down_injective (Subsingleton.elim _ _))
  rw [hPe] at hcc
  obtain ⟨I⟩ := hcc.invStruct_of_degenerate (s := proj.app _ (C.app _ v₀))
    ((congrArg (fun φ : Δ[1] ⊗ L ⟶ NFin.{u + 1} => φ.app _ (intervalEdge, L.σ 0 v₀)) hH'ν).trans
      (SSet.σ_naturality_apply (C ≫ proj) 0 v₀))
  have hG₀ : InfinityCat.IsEquivalence (CatInfty.functor ((ε v₀).map G)).hom :=
    isEquivalence_functor_of_areNaturallyEquivalent hH'G.symm (ε v₀)
      (CatTransfer.isEquivalence_functor ((isInvertibleEdge_iff_edge _).2 ⟨I.map toCatInfty⟩))
  obtain ⟨e, he, heH⟩ := hedge v₀
  have key : ∀ (w : (SSet.uliftFunctor.{u + 1, u}.obj
        (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)))) _⦋0⦌) (_ : w = ⟨apexVertex.{u}⟩)
      (e : Edge ((coneDiagram C).app _ w) ((coneDiagram C).app _ w)),
      e.edge = SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ H) →
        InfinityCat.IsEquivalence (CatInfty.functor e).hom → InfinityCat.IsEquivalence ψ := by
    rintro _ rfl e he h
    exact h.of_areNaturallyEquivalent (happly e he)
  exact key _ (congrArg ULift.up (ComposableArrows.ext₀ rfl)) e heH
    (CatTransfer.isEquivalence_functor (isInvertibleEdge_of_edge_eq (f := (ε v₀).map G) he.symm
      (isInvertibleEdge_catInfty_of_isEquivalence _ hG₀)))

end FieldTheoryResults.SurfaceTFT

end
