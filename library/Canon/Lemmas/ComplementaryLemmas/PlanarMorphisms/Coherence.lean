/-
Renamings of loops that are natural in all morphisms of the cobordism categories.
-/
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Handle

/-!
# Coherence of the renamings of loops

The laws of planar composition hold for the morphisms of the categories `Cob3l k` up to natural
isomorphisms that rename loops.  Such isomorphisms are unique up to the numbering of the closed arcs
of the diagram: a handle on a cobordism in a hole is a handle on the composed cobordism, and it
tells the loop it lies on from all others.  So any two ways to pass from one form of an operation to
another agree on all loops but the closed arcs.

## Main results

* `ComplementaryLemmas.PlanarMorphisms.loop_eq_of_natural`: natural isomorphisms that rename loops agree on
  all loops but the closed arcs of the diagram.
-/

open CategoryTheory BarNatan

namespace ComplementaryLemmas.PlanarMorphisms

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- Renaming the loops moves the handle along. -/
theorem handleAt_transport {O O' : Smoothing k} (θ : O.Iso O') (l : O.Loop) :
    (handleAt O (Sum.inr (Sum.inr l))).transport θ θ =
      handleAt O' (Sum.inr (Sum.inr (θ.loop l))) := by
  have hr : ∀ x y : Port O' O', (Cobordism.id O).rel.r ((portEquiv θ θ).symm x)
      ((portEquiv θ θ).symm y) ↔ (Cobordism.id O').rel.r x y := fun x y => by
    rw [← Cobordism.transport_rel, Cobordism.transport_id]
  refine Cobordism.ext' hr (fun x => if_congr ?_ rfl rfl) rfl
  have h := hr x (Sum.inr (Sum.inr (θ.loop l)))
  rwa [portEquiv_symm_inr_inr, Equiv.symm_apply_apply] at h

/-- Every loop of the composed smoothing but the closed arcs of the diagram passes through a
hole. -/
theorem exists_holePort (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i))
    (l : (Σ i, (O i).Loop) ⊕ D.SubstLoop fun i => (O i).toArcDiagram) :
    ∃ s : Σ i, Port (O i) (O i), (D.mapGlue fun i => Cobordism.id (O i)).r
      (D.topLoop O O (Sum.inr l)) (D.holePort O O s.1 s.2) := by
  rcases l with ⟨i, l⟩ | γ
  · exact ⟨⟨i, Sum.inr (Sum.inr l)⟩, Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))))⟩
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    have h : (D.mapGlue fun i => Cobordism.id (O i)).r (D.topLoop O O (Sum.inr (Sum.inr γ)))
        (D.seamVertex O O z) := Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩)))))))
    rcases z with (q | ⟨i, p⟩) | ⟨i, p | y⟩
    · exact absurd rfl (γ.2 _ hz)
    · exact ⟨⟨i, Sum.inl p⟩, h⟩
    · exact ⟨⟨i, Sum.inl p⟩, h⟩
    · exact y.1.elim0

/-- A renaming of the loops of a composed smoothing that commutes with all cobordisms composed by
the diagram keeps all loops but the closed arcs of the diagram. -/
theorem loop_eq_self_of_commute {D : ArcDiagram ι ks k} (hD : D.IsDrawable)
    (O : ∀ i, Smoothing (ks i)) (θ : (D.smoothing O).Iso (D.smoothing O))
    (hθ : ∀ C : ∀ i, Cobordism (O i) (O i), Cob3l.homMk (D.map C) ≫ (renameLoops θ).hom =
      (renameLoops θ).hom ≫ Cob3l.homMk (D.map C))
    (l : (Σ i, (O i).Loop) ⊕ D.SubstLoop fun i => (O i).toArcDiagram) :
    θ.loop (Sum.inr l : D.SmoothingLoop O) = (Sum.inr l : D.SmoothingLoop O) := by
  obtain ⟨s, hs⟩ := exists_holePort D O l
  let m : (D.smoothing O).Loop := (Sum.inr l : D.SmoothingLoop O)
  have h := hθ (handleIn O s)
  rw [map_handleIn D O s hD hs] at h
  have hn : (renameLoops θ).hom ≫
      Cob3l.homMk (handleAt (D.smoothing O) (Sum.inr (Sum.inr (θ.loop m)))) =
      Cob3l.homMk (handleAt (D.smoothing O) (Sum.inr (Sum.inr m))) ≫ (renameLoops θ).hom :=
    (Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk (Cobordism.ofIso_comp_eq_comp_ofIso θ θ _ _
      (handleAt_transport θ m).symm)).trans (Cob3l.homMk_comp _ _).symm)
  exact homMk_handleAt_injective (D.smoothing O)
    ((cancel_epi (renameLoops θ).hom).1 (hn.trans h))

section Functor

variable {D : ArcDiagram ι ks k} {hD : D.IsDrawable} {B : Type*} [Category B]
  {G : B ⥤ ∀ i, Cob3l (ks i)} [G.Full] {F : B ⥤ Cob3l k}

/-- **Natural isomorphisms that rename loops are unique up to the numbering of the closed arcs**: if
two natural isomorphisms from the operation of a planar arc diagram to a functor rename the loops of
the smoothings, they agree on all loops but the closed arcs of the diagram. -/
theorem loop_eq_of_natural (α β : G ⋙ D.coblOp hD ≅ F) (X : B)
    {a b : (D.smoothing fun i => (G.obj X i).smoothing).Iso (F.obj X).smoothing}
    (ha : α.app X = renameLoops a) (hb : β.app X = renameLoops b)
    (l : (Σ i, (G.obj X i).smoothing.Loop) ⊕
      D.SubstLoop fun i => (G.obj X i).smoothing.toArcDiagram) :
    a.loop (Sum.inr l : D.SmoothingLoop _) = b.loop (Sum.inr l : D.SmoothingLoop _) := by
  have hθ : (renameLoops (a.trans b.symm)).hom = (α ≪≫ β.symm).hom.app X := by
    rw [renameLoops_trans, renameLoops_symm, ← ha, ← hb]
    rfl
  refine b.loop.symm.injective ((loop_eq_self_of_commute hD (fun i => (G.obj X i).smoothing)
    (a.trans b.symm) (fun C => ?_) l).trans (b.loop.symm_apply_apply _).symm)
  obtain ⟨g, hg⟩ := G.map_surjective (X := X) (Y := X) fun i => Cob3l.homMk (C i)
  rw [hθ, ← D.coblOp_map hD C]
  exact hg ▸ (α ≪≫ β.symm).hom.naturality g

end Functor

section Families

/-- A morphism of constant families over one index comes from one morphism. -/
theorem full_pi_fin_one (B : Type*) [Category B] :
    (Functor.pi' fun _ : Fin 1 => 𝟭 B).Full where
  map_surjective f := ⟨f 0, funext fun i => by
    obtain rfl := Subsingleton.elim 0 i
    rfl⟩

/-- A morphism of families with renamed indices comes from a morphism of families. -/
theorem full_pi_eval {J J' : Type*} (τ : J ≃ J') (B : J → Type*) [∀ j, Category (B j)] :
    (Functor.pi' fun c => Pi.eval B (τ.symm c)).Full where
  map_surjective {X Y} f := (Equiv.piCongrLeft' (fun j => X j ⟶ Y j) τ).surjective f

end Families

end ComplementaryLemmas.PlanarMorphisms
