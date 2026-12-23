import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Bridge.Proofs.InfinityCat.Sifted.ClosedUnderSiftedColimits
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.InfinityCat.Monadicity.SplitAbsolute
import Canon.Lemmas.InfinityCat.Subdiagram.Transformations

/-!
# Sifted colimits of animated algebras are formed value by value

Sifted colimits of spaces commute with finite products, so a sifted colimit of product-preserving
functors to spaces, formed value by value, preserves products.  It is therefore the colimit in
animated algebras, and evaluation of animated algebras takes sifted colimits to colimits.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10 (4).

## Main results

* `DerivedGeometry.exists_isColimitCocone_animated`: the colimit and its values.
* `DerivedGeometry.isColimitCocone_comp_evalAt_animated`: every colimit cocone has these values.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat InfinityCat.DiscreteDiagram

noncomputable section

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- A family of edges is a product in the homotopy category exactly when its fan is a limit. -/
theorem isHomotopyProduct_iff_nonempty_isLimit_fan {C : SSet.{u + 1}} {S : Type (u + 1)}
    {x : C _⦋0⦌} {a : S → C _⦋0⦌} (e : ∀ s, SSet.Edge x (a s)) :
    IsHomotopyProduct e ↔ Nonempty (IsLimit (Fan.mk _ fun s => homotopyHom (e s))) := by
  refine ⟨fun h => ?_, fun ⟨l⟩ w => (Function.bijective_iff_existsUnique _).2 fun m => ?_⟩
  · have hu : ∀ t : Fan fun s => homotopyObj (a s),
        ∃! m, ∀ s, m ≫ homotopyHom (e s) = t.proj s := fun t => by
      obtain ⟨w, hw⟩ := Truncated.HomotopyCategory.mk_surjective t.pt
      obtain ⟨pt, g⟩ := t
      subst hw
      obtain ⟨m, hm, hm'⟩ := (Function.bijective_iff_existsUnique _).1 (h w) fun s => g.app ⟨s⟩
      exact ⟨m, fun s => congrFun hm s, fun m' h' => hm' m' (funext h')⟩
    choose lift hlift huniq using hu
    exact ⟨Fan.IsLimit.mk _ lift hlift fun t m hm => huniq t m hm⟩
  · exact ⟨Fan.IsLimit.lift l m, funext fun s => Fan.IsLimit.fac l m s,
      fun m' hm' => Fan.IsLimit.hom_ext l _ _ fun s =>
        (congrFun hm' s).trans (Fan.IsLimit.fac l m s).symm⟩

/-- Reindexing a family of edges keeps products. -/
theorem isHomotopyProduct_reindex {C : SSet.{u + 1}} {S T : Type (u + 1)} (σ : T ≃ S)
    {x x' : C _⦋0⦌} {a : S → C _⦋0⦌} {a' : T → C _⦋0⦌} {e : ∀ s, SSet.Edge x (a s)}
    {e' : ∀ t, SSet.Edge x' (a' t)} (he : IsHomotopyProduct e) (hx : x' = x)
    (hee : ∀ t, (e' t).edge = (e (σ t)).edge) : IsHomotopyProduct e' := by
  have ha : ∀ t, a' t = a (σ t) := fun t =>
    (e' t).tgt_eq.symm.trans ((congrArg (C.δ 0) (hee t)).trans (e (σ t)).tgt_eq)
  refine IsHomotopyProduct.congr (e := fun t => e (σ t)) (fun w => ?_) hx ha hee
  exact (Equiv.piCongrLeft' (fun s => homotopyObj w ⟶ homotopyObj (a s)) σ.symm).bijective.comp
    (he w)

variable (k : Type u) [CommRing k] {K : SSet.{u + 1}}

/-- A colimit of animated algebras formed value by value preserves products. -/
theorem isProductPreservingAlgebra_of_isColimitCocone (hK : IsSifted K)
    {h : K ⊗ Δ[1] ⟶ (ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}}
    {x : ((ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x)
    (hev : ∀ v, IsColimitCocone (h ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} v)
      ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} v).app _ x))
    (hj : ∀ j, IsProductPreservingAlgebra k (SSet.homOfVertex ((ι₀ ≫ h).app _ j))) :
    IsProductPreservingAlgebra k (SSet.homOfVertex x) := by
  have hK' : SSet.IsSifted_o K := ⟨hK.1, (Export.isCofinal_iff_o _).1 hK.2⟩
  let T := (ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}
  refine ⟨?_, fun R S => ?_⟩
  · refine (takesToPoint_iff_isHomotopyProduct _ _).2 ?_
    let σ : PEmpty.{u + 2} ≃ ULift.{u + 1} (Fin 0) := Equiv.equivOfIsEmpty _ _
    let g : Fin 0 → (T ⟶ SSet.infinityCategoryOfSpaces.{u}) := fun s => s.elim0
    have hlim := nonempty_isLimit_fan_apex hK' hx (hev (opVertex ⟨0⟩)) g (fun s => s.elim0)
      (fun s => s.elim0) (fun s => s.elim0) (fun s => s.elim0) fun j => by
        have hp := isHomotopyProduct_reindex σ.symm
          (e' := fun s : ULift.{u + 1} (Fin 0) => (s.down.elim0 :
            SSet.Edge ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex
              (⟨0⟩ : PolynomialAlgebraCat k))).app _ ((ι₀ ≫ h).app _ j))
              ((s.down.elim0 : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌))))
          ((takesToPoint_iff_isHomotopyProduct _ _).1 (hj j).1)
          (evalAt_app_eq_homOfVertex _ _) fun s => s.down.elim0
        exact (nonempty_isLimit_fan_ulift_iff _).1
          ((isHomotopyProduct_iff_nonempty_isLimit_fan _).1
            (hp.congr rfl (fun s => s.down.elim0) fun s => s.down.elim0))
    exact isHomotopyProduct_reindex σ
      ((isHomotopyProduct_iff_nonempty_isLimit_fan _).2 ((nonempty_isLimit_fan_ulift_iff _).2 hlim))
      (evalAt_app_eq_homOfVertex _ _).symm fun s => s.elim
  · refine (takesToProduct_iff_isHomotopyProduct _ _ _).2 ?_
    let σ : ULift.{u + 1} (Fin 2) ≃ ULift.{u + 1} Bool :=
      Equiv.ulift.trans (finTwoEquiv.trans Equiv.ulift.symm)
    let E : ∀ s : Fin 2, SSet.Edge (opVertex (R.sum S))
        (pairTarget R S (σ ⟨s⟩)) := fun s => pairEdge (R.inl S) (R.inr S) (σ ⟨s⟩)
    let g : Fin 2 → (T ⟶ SSet.infinityCategoryOfSpaces.{u}) := fun s =>
      SSet.evalAt _ (pairTarget R S (σ ⟨s⟩))
    let α : Fin 2 → (T ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}) := fun s =>
      evalAtEdge _ (E s)
    have α₀ : ∀ s, ι₀ ≫ α s = SSet.evalAt _ (opVertex (R.sum S)) := fun s =>
      ι₀_evalAtEdge _ (E s)
    have α₁ : ∀ s, ι₁ ≫ α s = g s := fun s => ι₁_evalAtEdge _ (E s)
    have hlim := nonempty_isLimit_fan_apex hK' hx (hev _) g (fun s => hev _) α α₀ α₁ fun j => by
      have hp := isHomotopyProduct_reindex σ (e' := fun s : ULift.{u + 1} (Fin 2) =>
          MapEdge.component (α s.down) (α₀ s.down) (α₁ s.down) ((ι₀ ≫ h).app _ j))
        ((takesToProduct_iff_isHomotopyProduct _ _ _).1 ((hj j).2 R S))
        (evalAt_app_eq_homOfVertex _ _) fun s => component_evalAtEdge _ (E s.down) _
      exact (nonempty_isLimit_fan_ulift_iff fun s => homotopyHom
        (MapEdge.component (α s) (α₀ s) (α₁ s) ((ι₀ ≫ h).app _ j))).1
          ((isHomotopyProduct_iff_nonempty_isLimit_fan _).1 hp)
    refine isHomotopyProduct_reindex σ.symm
      ((isHomotopyProduct_iff_nonempty_isLimit_fan _).2 ((nonempty_isLimit_fan_ulift_iff fun s =>
        homotopyHom (MapEdge.component (α s) (α₀ s) (α₁ s) x)).2 hlim))
      (evalAt_app_eq_homOfVertex _ _).symm fun s => ?_
    refine Eq.trans ?_ (component_evalAtEdge _ (E (σ.symm s).down) x).symm
    obtain ⟨_ | _⟩ := s <;> rfl

variable {k}

/-- **A small sifted diagram of animated algebras has a colimit, formed value by value.** -/
theorem exists_isColimitCocone_animated (hK : IsSifted K) (hKs : ∀ n, Small.{u} (K.obj n))
    (q : K ⟶ animatedAlgebras k) :
    ∃ (h : K ⊗ Δ[1] ⟶ animatedAlgebras k) (x : (animatedAlgebras k) _⦋0⦌),
      ι₀ ≫ h = q ∧ IsColimitCocone h x ∧
        ∀ v, IsColimitCocone
          (h ≫ animatedAlgebras.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} v)
          ((animatedAlgebras.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} v).app _ x) := by
  have := animatedAlgebras.quasicategory k
  have hi : SSet.IsFullInclusion (animatedAlgebras.ι k) :=
    SSet.isFullInclusion_infinityCat_fullSubcomplex _
  obtain ⟨g, y, hg₀, hg, hev⟩ := exists_isColimitCocone_evalAt (q ≫ animatedAlgebras.ι k)
    fun v => hasColimitsOfShape_kanComplexNerve hKs (q ≫ animatedAlgebras.ι k ≫ SSet.evalAt _ v)
      |>.imp fun c => Exists.imp fun z hz => ⟨hz.1.trans (Category.assoc _ _ _).symm, hz.2⟩
  obtain ⟨hg₁, -⟩ := id hg
  have hy : IsProductPreservingAlgebra k (SSet.homOfVertex y) :=
    isProductPreservingAlgebra_of_isColimitCocone k hK hg₁ hev fun j => by
      rw [hg₀]
      exact (vertex_mem_fullSubcomplex_iff (P := {F | IsProductPreservingAlgebra k
        (SSet.homOfVertex F)}) _).1 (q.app _ j).2
  let x : (animatedAlgebras k) _⦋0⦌ := ⟨y, (vertex_mem_fullSubcomplex_iff (P :=
    {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)}) y).2 hy⟩
  obtain ⟨h, rfl⟩ := hi.exists_lift g fun v => by
    obtain ⟨l, t⟩ := v
    obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
    fin_cases j
    · refine ⟨q.app _ l, ?_⟩
      exact (congrArg (fun φ : K ⟶ _ => φ.app _ l) hg₀).symm.trans (congrArg (g.app _)
        (Prod.ext rfl (SSet.const_app_vertex (Z := K)
          (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) l)))
    · refine ⟨x, (SSet.const_app_vertex y l).symm.trans ?_⟩
      exact (congrArg (fun φ : K ⟶ _ => φ.app _ l) hg₁).symm.trans (congrArg (g.app _)
        (Prod.ext rfl (SSet.const_app_vertex (Z := K)
          (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) l)))
  have := hi.mono
  refine ⟨h, x, ?_, IsColimitCocone.of_fullInclusion hi hg, fun v => ?_⟩
  · rw [← cancel_mono (animatedAlgebras.ι k), Category.assoc]
    exact hg₀
  · rw [← Category.assoc]
    exact hev v

/-- **Evaluation takes small sifted colimits of animated algebras to colimits of spaces.** -/
theorem isColimitCocone_comp_evalAt_animated (hK : IsSifted K) (hKs : ∀ n, Small.{u} (K.obj n))
    {h : K ⊗ Δ[1] ⟶ animatedAlgebras k} {x : (animatedAlgebras k) _⦋0⦌}
    (hh : IsColimitCocone h x) (v : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌) :
    IsColimitCocone (h ≫ animatedAlgebras.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} v)
      ((animatedAlgebras.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} v).app _ x) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, y, hg₀, hg, hev⟩ := exists_isColimitCocone_animated hK hKs (ι₀ ≫ h)
  exact hg.comp_of_comp (hev v) hg₀.symm hh

end DerivedGeometry

end
