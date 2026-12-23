import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.ColimitComparison
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.ColimitEdge
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.EvalSimplex
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.FullPartColimits
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.InvertingSections
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.PointwiseColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitLifting

/-!
# Colimits of sections inverting a set of edges

A pointwise colimit of sections inverting a set of edges inverts them: along such an edge the
diagrams are joined by an invertible homotopy, and so are their colimits. So colimits of such
sections exist and are pointwise, as soon as at every vertex they exist and are preserved by the
arrows out of it.

## Main definitions

* `Canon.NerveSection.IsPointwiseColimit`

## Main results

* `Canon.NerveSection.exists_isPointwiseColimit`
* `Canon.NerveSection.isColimitCylinder_invertingPart`
* `Canon.NerveSection.IsPointwiseColimit.of_isColimitCylinder`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)
open scoped CategoryTheory.Join

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- A cylinder of sections which at every vertex is a colimit, after every arrow out of it. -/
def IsPointwiseColimit {A : SSet.{u}} (k : A ⊗ Δ[1] ⟶ sectionSpace p F)
    (z : (sectionSpace p F) _⦋0⦌) : Prop :=
  ∀ (v : X _⦋0⦌) (c : I) (h : (chain p v).right ⟶ c),
    SSet.IsColimitCylinder (k ≫ evalSpace v ≫ F.map h)
      ((evalSpace v ≫ F.map h).app _ z)

/-- The edge of a degenerate family along an edge is that of the section. -/
theorem isEquivalenceEdge_evalSimplex_iff (s : (sectionSpace p F) _⦋0⦌) (e : X _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((evalSimplex (p := p) (F := F) e).app (op ⦋1⦌)
        (((sectionSpace p F).σ 0 s, SSet.stdSimplex.objMk₁ 1) :
          (sectionSpace p F ⊗ Δ[1] : SSet.{u}) _⦋1⦌))) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        ((atParam s (SSet.stdSimplex.obj₀Equiv.symm 0)).app (m := op ⦋1⦌) e)) := by
  rw [show (SSet.stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) =
    SSet.stdSimplex.objEquiv.symm (𝟙 _) from SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl]
  let T : (X ⊗ SSet.stdSimplex.obj ⦋0⦌) _⦋1⦌ :=
    (lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))).app _ e
  have hr : (chain (fst X (SSet.stdSimplex.obj ⦋0⦌) ≫ p) T).right = (chain p e).right := rfl
  have key : (evalSimplex (p := p) (F := F) e).app (op ⦋1⦌)
      (((sectionSpace p F).σ 0 s, SSet.stdSimplex.objEquiv.symm (𝟙 _)) :
        (sectionSpace p F ⊗ Δ[1] : SSet.{u}) _⦋1⦌) =
      (F.map (eqToHom hr)).app _ ((s : NerveSection _ F).app T) := by
    refine map_app_congr s (x := ((X.map (SSet.stdSimplex.objEquiv
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) :
          (Δ[1] : SSet.{u}) _⦋1⦌)).op e, (SSet.stdSimplex.map (SimplexCategory.σ 0)).app _
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) : (X ⊗ SSet.stdSimplex.obj ⦋0⦌) _⦋1⦌))
      (y := T)
      (Prod.ext (X.map_id_apply (op ⦋1⦌) e)
        (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))) _ _ ?_
    have h : ∀ {g : op ⦋1⦌ ⟶ op ⦋1⦌} (hg : g = 𝟙 _),
        lastHom p g e = eqToHom (by rw [hg, X.map_id_apply]) := by
      rintro g rfl
      have key : ∀ (i : Fin 2) (hi : i = Fin.last 1) (e' : (chain p e).obj i = (chain p e).right),
          (chain p e).map (homOfLE (Fin.le_last i)) = eqToHom e' := by
        rintro i rfl e'
        exact (chain p e).map_id _
      refine (congrArg (_ ≫ ·) (key _ rfl (congrArg (chain p e).obj rfl))).trans ?_
      exact eqToHom_trans _ _
    refine (h rfl).trans ?_
    exact (eqToHom_trans _ _).symm
  refine ⟨fun h ↦ SSet.isEquivalenceEdge_of_map_eqToHom hr _ ?_, fun h ↦ ?_⟩
  · exact key ▸ h
  · rw [key]
    exact SSet.isEquivalenceEdge_mk'_app h _

variable {E : Set (X _⦋1⦌)}

/-- A pointwise colimit of sections inverting some edges inverts them. -/
theorem mem_invertingPart_of_isPointwiseColimit (hF : ∀ c, SSet.Quasicategory (F.obj c))
    {A : SSet.{u}} {k : A ⊗ Δ[1] ⟶ sectionSpace p F} {z : (sectionSpace p F) _⦋0⦌}
    (hk₁ : SSet.ι₁ ≫ k = SSet.const z) (hk : IsPointwiseColimit k z)
    (h₀ : ∀ a, (SSet.ι₀ ≫ k).app (op ⦋0⦌) a ∈ (invertingPart p F E).obj _) :
    z ∈ (invertingPart p F E).obj (op ⦋0⦌) := by
  refine mem_sectionPart_iff.2 fun b ↦ ?_
  obtain rfl : b = SSet.stdSimplex.obj₀Equiv.symm 0 :=
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  intro e he
  have := hF (chain p e).right
  let ev := evalSimplex (p := p) (F := F) e
  let H := k ▷ Δ[1] ≫ ev
  let L : SSet.Homotopy (SSet.ι₀ ≫ H) (SSet.ι₁ ≫ H) := SSet.Homotopy.ofCylinder H rfl rfl
  have hL₀ : SSet.ι₀ ≫ H = k ≫ evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) ≫
      F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) := by
    rw [← evalSimplex_vertex]
    rfl
  have hL₁ : SSet.ι₁ ≫ H = k ≫ evalSpace (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) ≫
      F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) := by
    rw [← evalSimplex_vertex]
    rfl
  let w := ev.app (op ⦋1⦌) (((sectionSpace p F).σ 0 z, SSet.stdSimplex.objMk₁ 1) :
    (sectionSpace p F ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
  let a : SSet.Edge ((F.obj _).δ 1 w) ((F.obj _).δ 0 w) := SSet.Edge.mk' w
  have hz : ∀ i : Fin 2, ev.app (op ⦋0⦌) ((z, SSet.stdSimplex.obj₀Equiv.symm i) :
      (sectionSpace p F ⊗ Δ[1] : SSet.{u}) _⦋0⦌) = (evalSpace (X.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e) ≫
          F.map (lastHom p (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e)).app _ z := fun i ↦ by
    rw [← evalSimplex_vertex]
    exact congrArg (fun y ↦ ev.app (op ⦋0⦌) ((z, y) : (sectionSpace p F ⊗ Δ[1] : SSet.{u}) _⦋0⦌))
      ((Δ[1] : SSet.{u}).map_id_apply _ _).symm
  have hδ : ∀ i : Fin 2, (F.obj _).δ i w = ev.app (op ⦋0⦌)
      ((z, (Δ[1] : SSet.{u}).δ i (SSet.stdSimplex.objMk₁ 1)) :
        (sectionSpace p F ⊗ Δ[1] : SSet.{u}) _⦋0⦌) := fun i ↦ by
    refine (NatTrans.naturality_apply ev (SimplexCategory.δ i).op _).symm.trans ?_
    refine congrArg
      (fun y ↦ ev.app (op ⦋0⦌) ((y, _) : (sectionSpace p F ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) ?_
    show (sectionSpace p F).δ i ((sectionSpace p F).σ 0 z) = z
    fin_cases i
    · exact (sectionSpace p F).δ_comp_σ_self_apply (i := 0) z
    · exact (sectionSpace p F).δ_comp_σ_succ_apply (i := 0) z
  have hsrc : SSet.IsColimitCylinder (SSet.ι₀ ≫ H) ((F.obj _).δ 1 w) := by
    rw [hL₀, hδ, show (Δ[1] : SSet.{u}).δ 1 (SSet.stdSimplex.objMk₁ 1) =
      SSet.stdSimplex.obj₀Equiv.symm 0 from SSet.stdSimplex.ext _ _ fun i ↦ by
        fin_cases i; rfl, hz]
    exact hk _ _ _
  have htgt : SSet.IsColimitCylinder (SSet.ι₁ ≫ H) ((F.obj _).δ 0 w) := by
    rw [hL₁, hδ, show (Δ[1] : SSet.{u}).δ 0 (SSet.stdSimplex.objMk₁ 1) =
      SSet.stdSimplex.obj₀Equiv.symm 1 from SSet.stdSimplex.ext _ _ fun i ↦ by
        fin_cases i; rfl, hz]
    exact hk _ _ _
  refine (isEquivalenceEdge_evalSimplex_iff z e).1
    (SSet.IsColimitCylinder.isEquivalenceEdge_of_start hsrc htgt L (fun x ↦ ?_) a ?_)
  · refine (isEquivalenceEdge_evalSimplex_iff ((SSet.ι₀ ≫ k).app _ x) e).2
      (mem_sectionPart_iff.1 (h₀ x) _ e he) |> SSet.isEquivalenceEdge_of_edge_eq (e' := ?_) ?_
    exact congrArg (fun y ↦ ev.app (op ⦋1⦌) ((y, _) : (sectionSpace p F ⊗ Δ[1] : SSet.{u}) _⦋1⦌))
      (NatTrans.naturality_apply (SSet.ι₀ ≫ k) (SimplexCategory.σ 0).op x).symm
  · show SSet.ι₁ ▷ Δ[1] ≫ k ▷ Δ[1] ≫ ev = _
    rw [← comp_whiskerRight_assoc, hk₁]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ ↦ ?_
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    refine Eq.trans ?_ (NatTrans.naturality_apply ev t.op _)
    refine congrArg (ev.app m) (Prod.ext ?_ (SSet.stdSimplex.objEquiv.injective ?_))
    · exact (congrArg (fun g ↦ (sectionSpace p F).map (Quiver.Hom.op g) z)
        (Subsingleton.elim (m.unop.const ⦋0⦌ 0) (t ≫ SimplexCategory.σ 0))).trans
          ((sectionSpace p F).map_comp_apply _ _ z)
    · exact ((congrArg (t ≫ ·) (show
        SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objMk₁.{u} 1) = 𝟙 _ by
        ext i; fin_cases i <;> rfl)).trans (Category.comp_id t)).symm


/-- The edge of evaluation at a vertex is that of the section there. -/
theorem isEquivalenceEdge_vertexEdge_of_evalSpace (t : (sectionSpace p F) _⦋1⦌) (x : X _⦋0⦌)
    (h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((evalSpace x).app (op ⦋1⦌) t))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (vertexEdge t x)) := by
  let c := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  have hr : (chain p (X.map c x)).right = (chain p x).right := (right_chain_map p c x).trans
    (congrArg (chain p x).obj (Subsingleton.elim (α := Fin 1) _ (Fin.last 0)))
  have key : ∀ (i : Fin 1) (e : (chain p x).obj i = (chain p x).right),
      (chain p x).map (homOfLE (Fin.le_last i)) = eqToHom e := fun i e ↦ by
    obtain rfl := Subsingleton.elim i (Fin.last 0)
    exact (chain p x).map_id _
  have hl : lastHom p c x = eqToHom hr := by
    unfold lastHom
    erw [key _ (congrArg (chain p x).obj (Subsingleton.elim (α := Fin 1) _ (Fin.last 0))),
      eqToHom_trans]
  refine SSet.isEquivalenceEdge_of_map_eqToHom hr _ ?_
  rw [← hl]
  exact h

variable {K : Type} [SmallCategory K]

/-- The diagram of a map on nerves has pointwise colimits, kept by the arrows out of the
vertices. -/
def HasPointwiseColimits
    (d : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⟶ sectionSpace p F) : Prop :=
  ∀ v : X _⦋0⦌, ∃ (k : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1] ⟶
      F.obj (chain p v).right) (z : (F.obj (chain p v).right) _⦋0⦌),
    SSet.ι₀ ≫ k = d ≫ evalSpace v ∧ SSet.ι₁ ≫ k = SSet.const z ∧
      ∀ (c : I) (h : (chain p v).right ⟶ c),
        SSet.IsColimitCylinder (k ≫ F.map h) ((F.map h).app _ z)

/-- Equivalent diagrams have pointwise colimits at the same time. -/
theorem HasPointwiseColimits.of_areEquivalentMaps (hF : ∀ c, SSet.Quasicategory (F.obj c))
    {d d' : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⟶ sectionSpace p F}
    (hd : HasPointwiseColimits d) (h : SSet.AreEquivalentMaps d' d) : HasPointwiseColimits d' := by
  intro v
  obtain ⟨k, z, hk₀, hk₁, hk⟩ := hd v
  have := hF (chain p v).right
  obtain ⟨μ, hμ⟩ := (h.postcomp (evalSpace v)).exists_homotopy
  let μ' : SSet.Homotopy ((d' ≫ evalSpace v) ≫ 𝟙 _) (SSet.ι₀ ≫ k) :=
    SSet.Homotopy.ofCylinder μ.h (μ.h₀.trans (Category.comp_id _).symm) (μ.h₁.trans hk₀.symm)
  obtain ⟨k', z', hk₀', hk₁', L, e, hL, he, hLe⟩ := SSet.exists_cylinder_of_homotopy
    (SSet.isCategoricalEquivalence_of_isIso (𝟙 (F.obj (chain p v).right))).hasHomotopyLifts
    (d' ≫ evalSpace v) hk₁ μ' fun x ↦ SSet.isEquivalenceEdge_of_edge_eq (e := μ.track x) rfl (hμ x)
  refine ⟨k', z', hk₀', hk₁', fun c f ↦ ?_⟩
  have := hF c
  let L' : SSet.Homotopy (k' ≫ F.map f) (k ≫ F.map f) :=
    SSet.Homotopy.ofCylinder (L.h ≫ F.map f)
      ((L.h₀_assoc _).trans (congrArg (· ≫ F.map f) (Category.comp_id k')))
      (L.h₁_assoc _)
  refine (SSet.IsColimitCylinder.iff_of_homotopy L'
    (fun x ↦ SSet.isEquivalenceEdge_of_edge_eq rfl (hL.postcomp (F.map f) x))
    (e.map (F.map f)) (he.map fun J ↦ J.map (F.map f)) ?_).2 (hk c f)
  show SSet.ι₁ ▷ Δ[1] ≫ L.h ≫ F.map f = _
  rw [reassoc_of% hLe, SSet.yonedaEquiv_symm_comp]
  rfl

/-- The cylinder of a map on the join starts at its diagram. -/
theorem ι₀_coneCylinder {Y : SSet.{u}}
    (g : SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1)) ⟶ Y) :
    SSet.ι₀ ≫ nerveCylinder K ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (JoinFill.joinCone K 0)) ≫ g =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (Join.inclLeft K (Fin 1))) ≫ g := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨y⟩ ↦ ?_
  let w : ComposableArrows (K ⋆ Fin 1) m.unop.len :=
    ((nerveCylinder.{u} K).app m ((SSet.ι₀ : _ ⟶ _ ⊗ Δ[1]).app m
      (⟨y⟩ : (SSet.uliftFunctor.{u, 0}.obj (nerve K)).obj m))).down ⋙ JoinFill.joinCone K 0
  suffices hw : w = (show ComposableArrows K m.unop.len from y) ⋙ Join.inclLeft K (Fin 1) from
    congrArg (fun c ↦ g.app m ⟨c⟩) hw
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Category.id_comp _)

/-- A pointwise colimit cone gives a pointwise colimit cylinder. -/
theorem IsPointwiseColimitCone.isPointwiseColimit (hF : ∀ c, SSet.Quasicategory (F.obj c))
    {g : SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1)) ⟶ sectionSpace p F}
    (hg : IsPointwiseColimitCone g) :
    IsPointwiseColimit (nerveCylinder K ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (JoinFill.joinCone K 0)) ≫ g)
      (g.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Join.right 0)⟩) := fun v c h ↦ by
  have := hF c
  have e := hg v c h (Join.right 0)
  rw [← JoinFill.whiskerRight_coneCylinder] at e
  have := (SSet.IsColimitCylinder.precomp_iff (JoinFill.ι₁_coneCylinder (g ≫ evalSpace v ≫ F.map h))
    _ fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final _
      JoinFill.isWeakEquivalence_structuredArrow_proj H H').1 e
  simp only [Category.assoc] at this ⊢
  exact this

variable (hF : ∀ c, SSet.Quasicategory (F.obj c))
  {d : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⟶ (invertingPart p F E : SSet.{u})}

include hF

/-- A diagram of sections inverting some edges with pointwise colimits has a colimit which is
pointwise one. -/
theorem exists_isPointwiseColimit
    (hd : HasPointwiseColimits (d ≫ (invertingPart p F E).ι)) :
    ∃ (k : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1] ⟶ (invertingPart p F E : SSet.{u}))
      (z : (invertingPart p F E : SSet.{u}) _⦋0⦌),
      SSet.ι₀ ≫ k = d ∧ SSet.ι₁ ≫ k = SSet.const z ∧ SSet.IsColimitCylinder k z ∧
        IsPointwiseColimit (k ≫ (invertingPart p F E).ι) z.1 := by
  obtain ⟨g, hgd, hg⟩ := exists_pointwiseCone hF _ hd
  obtain ⟨kc, z, h₀, h₁, hpt, hcol⟩ :
      ∃ (kc : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1] ⟶ sectionSpace p F)
        (z : (sectionSpace p F) _⦋0⦌), SSet.ι₀ ≫ kc = d ≫ (invertingPart p F E).ι ∧
          SSet.ι₁ ≫ kc = SSet.const z ∧ IsPointwiseColimit kc z ∧
            SSet.IsColimitCylinder kc z :=
    ⟨_, _, (ι₀_coneCylinder g).trans hgd, JoinFill.ι₁_coneCylinder g,
      hg.isPointwiseColimit hF, isColimitCylinder_of_pointwise hF g hg⟩
  have hz : z ∈ (invertingPart p F E).obj (op ⦋0⦌) :=
    mem_invertingPart_of_isPointwiseColimit hF h₁ hpt fun a ↦ by
      rw [h₀]
      exact (d.app _ a).2
  have hk : SSet.Subcomplex.range kc ≤ invertingPart p F E := by
    rintro l _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply kc]
    let y := (SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1]).map
      (SimplexCategory.const ⦋0⦌ l.unop v).op x
    refine SSet.prop_of_mem_fullSubcomplex (v := kc.app _ y)
      (P := fun v : (sectionSpace p F) _⦋0⦌ ↦
        InvertsOn E (atParam v (SSet.stdSimplex.obj₀Equiv.symm 0))) ?_
    rcases SSet.eq_or_eq_of_mem_boundary_one (m := op ⦋0⦌) (e := y.2)
      (by rw [SSet.boundary_obj_eq_univ 0 1]; trivial) with hs | hs
    · obtain he : y = (SSet.ι₀ : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⟶ _).app _ y.1 :=
        Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j ↦ hs j)
      rw [he, ← NatTrans.comp_app_apply, h₀]
      exact (d.app _ y.1).2
    · obtain he : y = (SSet.ι₁ : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⟶ _).app _ y.1 :=
        Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j ↦ hs j)
      rw [he, ← NatTrans.comp_app_apply, h₁, SSet.const_app]
      exact Set.mem_of_eq_of_mem ((congrArg (fun g ↦ (sectionSpace p F).map (Quiver.Hom.op g) z)
        (Subsingleton.elim _ (𝟙 _))).trans ((sectionSpace p F).map_id_apply _ z)) hz
  let k := SSet.Subcomplex.lift kc hk
  have hk₁ : SSet.ι₁ ≫ k = SSet.const (⟨z, hz⟩ : (invertingPart p F E : SSet.{u}) _⦋0⦌) := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) x
  refine ⟨k, ⟨z, hz⟩, ?_, hk₁, SSet.IsColimitCylinder.fullSubcomplex hk₁ ?_, hpt⟩
  · refine (cancel_mono (invertingPart p F E).ι).1 ?_
    rw [Category.assoc]
    exact h₀
  · exact hcol

variable {k : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1] ⟶ (invertingPart p F E : SSet.{u})}
  {z : (invertingPart p F E : SSet.{u}) _⦋0⦌}
  (hd : HasPointwiseColimits ((SSet.ι₀ ≫ k) ≫ (invertingPart p F E).ι))

include hd

/-- A colimit of sections inverting some edges is pointwise one, when pointwise colimits exist. -/
theorem IsPointwiseColimit.of_isColimitCylinder (hk : SSet.IsColimitCylinder k z) :
    IsPointwiseColimit (k ≫ (invertingPart p F E).ι) z.1 := fun v c h ↦ by
  obtain ⟨k', z', h₀, -, hk', hpt⟩ := exists_isPointwiseColimit hF hd
  have := hF c
  have := hpt v c h
  rw [Category.assoc] at this ⊢
  exact SSet.IsColimitCylinder.comp_of_ι₀_eq hk' hk h₀ _ this

/-- A pointwise colimit of sections inverting some edges is a colimit, when pointwise colimits
exist. -/
theorem isColimitCylinder_invertingPart (hk₁ : SSet.ι₁ ≫ k = SSet.const z)
    (hk : IsPointwiseColimit (k ≫ (invertingPart p F E).ι) z.1) :
    SSet.IsColimitCylinder k z := by
  obtain ⟨k', z', h₀, -, hk', hpt⟩ := exists_isPointwiseColimit hF hd
  have := quasicategory_sectionPart hF (InvertsOn (p := p) (F := F) E)
  obtain ⟨L, a, hstart, hend⟩ := hk'.exists_comparison hk₁ h₀
  have ha : SSet.IsEquivalenceEdge_o a := by
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' a.edge) rfl
      ((isEquivalenceEdge_sectionPart_iff hF a.edge).2 fun x ↦ ?_)
    refine isEquivalenceEdge_vertexEdge_of_evalSpace _ x ?_
    let f := (invertingPart p F E).ι ≫ evalSpace x ≫ F.map (𝟙 _)
    have hf := SSet.IsColimitCylinder.isEquivalenceEdge
      (F := (SSet.ι₀ ≫ k') ≫ f) (z := f.app _ z') (z' := f.app _ z) (k := k' ≫ f) (k' := k ≫ f)
      (by have := hpt x _ (𝟙 _); rw [Category.assoc] at this; exact this)
      (by have := hk x _ (𝟙 _); rw [Category.assoc] at this; exact this)
      (SSet.Homotopy.ofCylinder (L.h ≫ f) (L.h₀_assoc f) (L.h₁_assoc f)) (a.map f)
      (show SSet.ι₀ ▷ Δ[1] ≫ L.h ≫ f = _ by rw [reassoc_of% hstart]; simp only [Category.assoc])
      (show SSet.ι₁ ▷ Δ[1] ≫ L.h ≫ f = _ by
        rw [reassoc_of% hend, SSet.yonedaEquiv_symm_comp]
        rfl)
    refine SSet.isEquivalenceEdge_of_edge_eq (e := a.map f) ?_ hf
    show (evalSpace x ≫ F.map (𝟙 _)).app _ a.edge.1 = _
    rw [F.map_id, Category.comp_id]
    rfl
  exact (SSet.IsColimitCylinder.iff_of_homotopy L (L.isInvertible_of_ends ha hstart hend) a ha
    hend).1 hk'

end Canon.NerveSection
