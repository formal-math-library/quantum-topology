/-
The laws of planar composition for the morphisms of the cobordism categories, with the renamings
of the loops written out.
-/
import Canon.Lemmas.BarNatan.BracketOperation
import Canon.Lemmas.BarNatan.MorphismQuotient

/-!
# Planar composition of morphisms, up to the names of loops

A planar arc diagram acts on the morphisms of the categories `Cob3l k` by a functor, which is
additive in each hole (`BarNatan.ArcDiagram.coblOp`).  The loops of its values are named by the
diagram.  So a morphism placed into a radial diagram comes back between smoothings with other names
of loops, and morphisms placed into nested diagrams in one step and in two steps go between
smoothings whose loops are named differently.  Here the bijections of the names are written out, and
the cylinders along them are natural isomorphisms of functors: they depend on the smoothings alone
and carry one side to the other for all morphisms at once.

## Main definitions and results

* `ComplementaryLemmas.PlanarMorphisms.renameLoops`: the isomorphism of `Cob3l k` given by a renaming of
  loops.
* `ComplementaryLemmas.PlanarMorphisms.radialNatIso`: the radial diagram acts as the identity.
* `ComplementaryLemmas.PlanarMorphisms.reindexNatIso`: renaming the holes does not change the operation.
* `ComplementaryLemmas.PlanarMorphisms.substNatIso`: the operations are associative.
-/

open CategoryTheory BarNatan

namespace ComplementaryLemmas.PlanarMorphisms

variable {k : ℕ}

section Renaming

variable {O O' O'' : Smoothing k}

/-- A renaming of the loops of a smoothing, as an isomorphism of `Cob3l k`: a curtain over each arc
and a cylinder from each loop to the loop it is renamed to. -/
noncomputable def renameLoops (a : O.Iso O') : Cob3l.of O ≅ Cob3l.of O' :=
  Cob3l.isoMk (Cobordism.ofIso a) (Cobordism.ofIso a.symm) (Cobordism.ofIso_comp_ofIso_symm a)
    (Cobordism.ofIso_symm_comp_ofIso a)

/-- The trivial renaming is the identity. -/
theorem renameLoops_refl (O : Smoothing k) : renameLoops (Smoothing.Iso.refl O) = Iso.refl _ :=
  Iso.ext ((congrArg Cob3l.homMk (Cobordism.transport_refl (Cobordism.id O))).trans
    (Cob3l.homMk_id O))

/-- Renaming in two steps is renaming in one step. -/
theorem renameLoops_trans (a : O.Iso O') (b : O'.Iso O'') :
    renameLoops (a.trans b) = renameLoops a ≪≫ renameLoops b := by
  refine Iso.ext (Eq.symm ?_)
  refine (Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk ?_)
  rw [Cobordism.comp_ofIso, Cobordism.ofIso, Cobordism.transport_transport,
    Smoothing.Iso.trans_refl]
  rfl

/-- Renaming back is the inverse. -/
theorem renameLoops_symm (a : O.Iso O') : renameLoops a.symm = (renameLoops a).symm :=
  rfl

end Renaming

section Radial

/-- The operation of the radial diagram on single morphisms. -/
noncomputable abbrev radialOp (k : ℕ) (h : (ArcDiagram.radial k).IsDrawable) :
    Cob3l k ⥤ Cob3l k :=
  Functor.pi' (fun _ : Fin 1 => 𝟭 (Cob3l k)) ⋙ (ArcDiagram.radial k).coblOp h

/-- **The radial diagram acts as the identity** on all morphisms of `Cob3l k`, through the cylinders
along one renaming of loops for each smoothing: a loop of the smoothing in the hole keeps its name
up to the number of the hole. -/
noncomputable def radialNatIso (h : (ArcDiagram.radial k).IsDrawable) :
    radialOp k h ≅ 𝟭 (Cob3l k) :=
  NatIso.ofComponents (fun X => renameLoops (ArcDiagram.radialIso X.smoothing)) fun {X Y} f => by
    have hadd := (ArcDiagram.radial k).isSlotAdditive_coblOp h
    change (ArcDiagram.radial k).coblMap h (fun _ => f) ≫
      (renameLoops (ArcDiagram.radialIso Y.smoothing)).hom =
        (renameLoops (ArcDiagram.radialIso X.smoothing)).hom ≫ f
    refine Cob3l.hom_induction_obj
      (P := fun f : X ⟶ Y => (ArcDiagram.radial k).coblMap h (fun _ => f) ≫
        (renameLoops (ArcDiagram.radialIso Y.smoothing)).hom =
          (renameLoops (ArcDiagram.radialIso X.smoothing)).hom ≫ f) ?_ ?_ ?_ ?_ f
    · have h0 := hadd.map_update_zero (X := fun _ => X) (Y := fun _ => Y) (fun _ => 0) 0
      rw [Cob3l.update_const_fin_one] at h0
      exact (congrArg (· ≫ _) h0).trans (Limits.zero_comp.trans Limits.comp_zero.symm)
    · intro C
      have hC := (ArcDiagram.radial k).coblOp_map h (P := fun _ => X.smoothing)
        (P' := fun _ => Y.smoothing) fun _ => C
      exact (congrArg (· ≫ _) hC).trans ((Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk
        (Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _
          (ArcDiagram.radial_map_eq_transport C)).symm).trans (Cob3l.homMk_comp _ _).symm))
    · intro g₁ g₂ hg₁ hg₂
      have hs := hadd (fun _ => X) (fun _ => Y) (fun _ => g₁) 0 g₁ g₂
      rw [Cob3l.update_const_fin_one, Cob3l.update_const_fin_one, Cob3l.update_const_fin_one] at hs
      exact (congrArg (· ≫ _) hs).trans ((Preadditive.add_comp _ _ _ _ _ _).trans
        ((congrArg₂ (· + ·) hg₁ hg₂).trans (Preadditive.comp_add _ _ _ _ _ _).symm))
    · intro g hg
      have hs := hadd.map_update_neg (X := fun _ => X) (Y := fun _ => Y) (fun _ => g) 0 g
      rw [Cob3l.update_const_fin_one, Cob3l.update_const_fin_one] at hs
      exact (congrArg (· ≫ _) hs).trans ((Preadditive.neg_comp _ _).trans
        ((congrArg (-·) hg).trans (Preadditive.comp_neg _ _).symm))

end Radial

section Reindex

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {ι' : Type} [Fintype ι']
  [DecidableEq ι']

/-- The operation of a planar arc diagram whose holes have been renamed, on families of morphisms
indexed by the old names. -/
noncomputable abbrev reindexOp (e : ι ≃ ι') (D : ArcDiagram ι ks k)
    (h : (D.reindex e).IsDrawable) : (∀ i, Cob3l (ks i)) ⥤ Cob3l k :=
  Functor.pi' (fun j : ι' => Pi.eval (fun i => Cob3l (ks i)) (e.symm j)) ⋙
    (D.reindex e).coblOp h

omit [Fintype ι] in
/-- The operation of a diagram with renamed holes is additive in each hole. -/
theorem isSlotAdditive_reindexOp (e : ι ≃ ι') (D : ArcDiagram ι ks k)
    (h : (D.reindex e).IsDrawable) : IsSlotAdditive (reindexOp e D h) := by
  intro X Y f i₀ g g'
  obtain ⟨j₀, rfl⟩ := e.symm.surjective i₀
  have key : ∀ u : X (e.symm j₀) ⟶ Y (e.symm j₀),
      (fun j => Function.update f (e.symm j₀) u (e.symm j)) =
        Function.update (β := fun j => X (e.symm j) ⟶ Y (e.symm j)) (fun j => f (e.symm j)) j₀ u :=
    fun u => funext fun j => by
      by_cases hj : j = j₀
      · subst hj
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne fun hj' => hj (e.symm.injective hj')]
  have hadd := (D.reindex e).isSlotAdditive_coblOp h (fun j => X (e.symm j))
    (fun j => Y (e.symm j)) (fun j => f (e.symm j)) j₀ g g'
  rw [← key, ← key, ← key] at hadd
  exact hadd

/-- **Renaming the holes of a planar arc diagram does not change its operation** on all families of
morphisms, through the cylinders along one renaming of loops for each family of smoothings. -/
noncomputable def reindexNatIso (e : ι ≃ ι') (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (h : (D.reindex e).IsDrawable) : reindexOp e D h ≅ D.coblOp hD :=
  Cob3l.natIsoOfHomMk (isSlotAdditive_reindexOp e D h) (D.isSlotAdditive_coblOp hD)
    (fun X => renameLoops (ArcDiagram.reindexIso e D fun i => (X i).smoothing)) fun P P' C => by
      have hC : D.map C = ((D.reindex e).map fun j => C (e.symm j)).transport
          (ArcDiagram.reindexIso e D P) (ArcDiagram.reindexIso e D P') := by
        rw [ArcDiagram.reindex_map_eq_transport, Cobordism.transport_transport,
          Smoothing.Iso.symm_trans, Smoothing.Iso.symm_trans, Cobordism.transport_refl]
      exact (congrArg (· ≫ Cob3l.homMk (Cobordism.ofIso (ArcDiagram.reindexIso e D P')))
        ((D.reindex e).coblOp_map h fun j => C (e.symm j))).trans ((Cob3l.homMk_comp _ _).trans
          ((congrArg Cob3l.homMk (Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ hC).symm).trans
            ((Cob3l.homMk_comp _ _).symm.trans (congrArg
              (Cob3l.homMk (Cobordism.ofIso (ArcDiagram.reindexIso e D P)) ≫ ·)
              (D.coblOp_map hD C).symm))))

end Reindex

section Subst

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

/-- The renaming of loops between the smoothing composed in two steps and the smoothing composed in
one step: closed arcs and loops in the holes are matched, and closed curves are matched when they
run through the same marked points. -/
noncomputable def substIso (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) :
    (D.nestedSmoothing E O).Iso ((D.subst E).smoothing O) :=
  ArcDiagram.nestIso D E (fun i => (hE i).smoothing_pair) hD.smoothing_pair
    (hD.subst hE).smoothing_pair O

/-- Cobordisms composed in two steps and in one step differ by the renaming of loops. -/
theorem ofIso_substIso_comp (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)} (C : ∀ x, Cobordism (O x) (O' x)) :
    (Cobordism.ofIso (substIso D hD E hE O)).comp ((D.subst E).map C) =
      (D.nestedMap E C).comp (Cobordism.ofIso (substIso D hD E hE O')) := by
  have hls : ∀ x : Σ i, κ i, Even (ls x.1 x.2) := fun x => (O x).even
  obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => ((E i).smoothing fun j => O ⟨i, j⟩).even
  choose u hu using fun i => (hE i).exists_isCheckerboard fun j => hls ⟨i, j⟩
  obtain ⟨v, hv⟩ := (hD.subst hE).exists_isCheckerboard hls
  let e := portEquiv (substIso D hD E hE O) (substIso D hD E hE O')
  refine Cobordism.ofIso_comp_eq_comp_ofIso_of_weight _ _ _ _ (fun x y => ?_) (fun x => ?_)
    (ArcDiagram.nestedMap_closed D E C).symm
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact (ArcDiagram.nestedMap_rel_iff D E C (fun i => (hE i).smoothing_pair) hD.smoothing_pair
      (hD.subst hE).smoothing_pair x y).symm
  · obtain ⟨x, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    exact (ArcDiagram.nestedMap_weight D E C (fun i => (hE i).smoothing_pair) t ht u hu v hv
      hD.smoothing_pair (hD.subst hE).smoothing_pair x).symm

/-- **The operations of planar arc diagrams on morphisms are associative**: composing in two steps
and in one step agree on all families of morphisms, through the cylinders along one renaming of
loops for each family of smoothings. -/
noncomputable def substNatIso (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (h : (D.subst E).IsDrawable) : D.coblNested hD E hE ≅ (D.subst E).coblOp h :=
  Cob3l.natIsoOfHomMk (D.isSlotAdditive_coblNested hD E hE) ((D.subst E).isSlotAdditive_coblOp h)
    (fun X => renameLoops (substIso D hD E hE fun x => (X x).smoothing)) fun P P' C => by
      have hE' : (fun i => ((E i).coblOp (hE i)).map (X := fun j => Cob3l.of (P ⟨i, j⟩))
          (Y := fun j => Cob3l.of (P' ⟨i, j⟩)) fun j => Cob3l.homMk (C ⟨i, j⟩)) =
          fun i => Cob3l.homMk ((E i).map fun j => C ⟨i, j⟩) :=
        funext fun i => (E i).coblOp_map (hE i) fun j => C ⟨i, j⟩
      have h₁ : (D.coblNested hD E hE).map (X := fun x => Cob3l.of (P x))
          (Y := fun x => Cob3l.of (P' x)) (fun x => Cob3l.homMk (C x)) =
          Cob3l.homMk (D.nestedMap E C) :=
        (congrArg ((D.coblOp hD).map
          (X := fun i => ((E i).coblOp (hE i)).obj fun j => Cob3l.of (P ⟨i, j⟩))
          (Y := fun i => ((E i).coblOp (hE i)).obj fun j => Cob3l.of (P' ⟨i, j⟩))) hE').trans
          (D.coblOp_map hD _)
      exact (congrArg (· ≫ Cob3l.homMk (Cobordism.ofIso (substIso D hD E hE P'))) h₁).trans
        ((Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk
          (ofIso_substIso_comp D hD E hE C).symm).trans ((Cob3l.homMk_comp _ _).symm.trans
            (congrArg (Cob3l.homMk (Cobordism.ofIso (substIso D hD E hE P)) ≫ ·)
              ((D.subst E).coblOp_map h C).symm))))

end Subst

end ComplementaryLemmas.PlanarMorphisms
