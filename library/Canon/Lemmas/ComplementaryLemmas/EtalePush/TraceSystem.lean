import Canon.Lemmas.ComplementaryLemmas.EtalePush.TraceExists

/-!
# Traces of systems of étale sheaves

Let `q : Y ⟶ X` be finite, flat and of finite presentation. The trace `q_* G ⟶ F` is natural in the
étale sheaf `F` and its inverse image `G` (`ComplementaryLemmas.IsTrace.naturality`). So a diagram of étale
sheaves has exactly one trace (`ComplementaryLemmas.existsUnique_forall_isTrace`).
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {q : Y ⟶ X}

/-- A map `(a, b)` of pull-backs takes the values that the definition of the trace prescribes to
such values. -/
lemma map_mem_tracePairs' {F F' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {G G' : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} {u : F ⟶ (etalePush q).obj G}
    {u' : F' ⟶ (etalePush q).obj G'} {a : F ⟶ F'} {b : G ⟶ G'}
    (h : u ≫ (etalePush q).map b = a ≫ u') {V : X.Etale}
    {r : G.obj.obj (op (q.etaleBaseChange.obj V))} {s : F.obj.obj (op V)}
    (hrs : (r, s) ∈ tracePairs u V) :
    (b.hom.app (op (q.etaleBaseChange.obj V)) r, a.hom.app (op V) s) ∈ tracePairs u' V := by
  let T := (tracePairs u' V).comap
    ((b.hom.app (op (q.etaleBaseChange.obj V))).hom.prodMap (a.hom.app (op V)).hom)
  refine (AddSubgroup.closure_le T).2 ?_ hrs
  rintro ⟨r, _⟩ ⟨W, W', hW, d, s, hd, h1, h2, rfl⟩
  refine AddSubgroup.subset_closure ⟨W, W', hW, d, a.hom.app (op V) s, hd, ?_, ?_, ?_⟩
  · have h3 : b.hom.app _ (u.hom.app (op V) s) = u'.hom.app (op V) (a.hom.app (op V) s) :=
      congrArg (fun k ↦ k.hom.app (op V) s) h
    refine (NatTrans.naturality_apply b.hom (etaleOpen.ι _ W).op r).symm.trans ?_
    refine (congrArg (b.hom.app _) h1).trans ?_
    exact (NatTrans.naturality_apply b.hom (etaleOpen.ι _ W).op _).trans (congrArg _ h3)
  · refine (NatTrans.naturality_apply b.hom (etaleOpen.ι _ W').op r).symm.trans ?_
    exact (congrArg (b.hom.app _) h2).trans (map_zero (b.hom.app _).hom)
  · exact map_nsmul (a.hom.app (op V)).hom d s

variable [IsFinite q] [Flat q] [LocallyOfFinitePresentation q]

/-- The trace is natural: if the square of two pull-backs commutes, then so does that of their
traces. -/
theorem IsTrace.naturality {F F' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {G G' : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} {u : F ⟶ (etalePush q).obj G}
    {u' : F' ⟶ (etalePush q).obj G'}
    (hu : IsIso (((q.etaleBaseChange.sheafAdjunctionContinuous
      AddCommGrpCat.{u} _ _).homEquiv F G).symm u)) {t : (etalePush q).obj G ⟶ F}
    {t' : (etalePush q).obj G' ⟶ F'} (ht : IsTrace q u t) (ht' : IsTrace q u' t') {a : F ⟶ F'}
    {b : G ⟶ G'} (h : u ≫ (etalePush q).map b = a ≫ u') :
    (etalePush q).map b ≫ t' = t ≫ a := by
  ext V r
  let c := (etalePush q).map b ≫ t'
  let R : Sieve V.unop :=
    { arrows V' f := F'.obj.map f.op (c.hom.app V r) = F'.obj.map f.op ((t ≫ a).hom.app V r)
      downward_closed := by
        intro V' V'' f hf g
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hf] }
  have hR : R ∈ X.smallEtaleTopology V.unop := by
    refine (mem_smallEtaleTopology_iff _).2 fun v ↦ ?_
    obtain ⟨V', e, hv, s, hs⟩ := exists_mem_tracePairs hu V.unop r v
    refine ⟨V', e, ?_, hv⟩
    refine (NatTrans.naturality_apply c.hom e.op r).symm.trans (Eq.trans ?_
      (NatTrans.naturality_apply (t ≫ a).hom e.op r))
    exact (ht'.apply_eq (map_mem_tracePairs' h hs)).trans
      (congrArg (a.hom.app (op V')) (ht.apply_eq hs)).symm
  exact (isSheafFor_forget F' hR).isSeparatedFor.ext fun V' f hf ↦ hf

/-- Let `u : F ⟶ q_* G` make a diagram `G` of étale sheaves the inverse image of a diagram `F`.
There is exactly one trace `q_* G ⟶ F`. -/
theorem existsUnique_forall_isTrace {J : Type*} [Category* J]
    {F : J ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {G : J ⥤ Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (u : F ⟶ G ⋙ etalePush q)
    (hu : ∀ j, IsIso (((q.etaleBaseChange.sheafAdjunctionContinuous
      AddCommGrpCat.{u} _ _).homEquiv (F.obj j) (G.obj j)).symm (u.app j))) :
    ∃! t : G ⋙ etalePush q ⟶ F, ∀ j, IsTrace q (u.app j) (t.app j) := by
  choose t ht ht' using fun j ↦ existsUnique_isTrace (u.app j) (hu j)
  refine ⟨⟨t, fun i j f ↦ IsTrace.naturality (hu i) (ht i) (ht j) (u.naturality f).symm⟩, ht,
    fun t' h ↦ ?_⟩
  ext j : 2
  exact ht' j _ (h j)

end ComplementaryLemmas
