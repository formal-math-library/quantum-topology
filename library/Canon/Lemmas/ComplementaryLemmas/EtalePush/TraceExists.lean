import Canon.Lemmas.ComplementaryLemmas.EtalePush.LocalForm
import Canon.Lemmas.ComplementaryLemmas.EtalePush.LocalHom
import Canon.Lemmas.ComplementaryLemmas.EtalePush.OpenCovers

/-!
# Existence of traces

Let `q : Y ⟶ X` be finite, flat and of finite presentation, and let `G` be the inverse image of an
étale sheaf `F` along `q`. There is exactly one trace `q_* G ⟶ F`
(`ComplementaryLemmas.existsUnique_isTrace`).

Locally every section of `G` is a sum of sections whose trace the definition prescribes. These
values are well defined because their germs are: they are sums over the geometric points of the
fibre, with multiplicities.
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {q : Y ⟶ X} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (u : F ⟶ (etalePush q).obj G)

/-- The pairs of a section of `G` over `V ×_X Y` and a section of `F` over `V` that the definition
of the trace prescribes, and their sums. -/
def tracePairs (V : X.Etale) :
    AddSubgroup (G.obj.obj (op (q.etaleBaseChange.obj V)) × F.obj.obj (op V)) :=
  .closure {p | ∃ W W' : (q.etaleBaseChange.obj V).left.Opens, IsCompl W W' ∧
    ∃ (d : ℕ) (s : F.obj.obj (op V)), (∀ v, (W.ι ≫ pullback.fst V.hom q).finrank v = d) ∧
      G.obj.map (etaleOpen.ι _ W).op p.1 = G.obj.map (etaleOpen.ι _ W).op (u.hom.app (op V) s) ∧
        G.obj.map (etaleOpen.ι _ W').op p.1 = 0 ∧ p.2 = d • s}

variable {u}

/-- A trace takes the prescribed values. -/
lemma IsTrace.apply_eq {t : (etalePush q).obj G ⟶ F} (ht : IsTrace q u t) {V : X.Etale}
    {r : G.obj.obj (op (q.etaleBaseChange.obj V))} {s : F.obj.obj (op V)}
    (h : (r, s) ∈ tracePairs u V) : t.hom.app (op V) r = s := by
  let T : AddSubgroup (G.obj.obj (op (q.etaleBaseChange.obj V)) × F.obj.obj (op V)) :=
    AddMonoidHom.eqLocus ((t.hom.app (op V)).hom.comp (AddMonoidHom.fst _ _))
      (AddMonoidHom.snd (G.obj.obj (op (q.etaleBaseChange.obj V))) (F.obj.obj (op V)))
  refine (AddSubgroup.closure_le T).2 ?_ h
  rintro ⟨r, _⟩ ⟨W, W', hW, d, s, hd, h1, h2, rfl⟩
  exact ht V W W' hW d hd s r h1 h2

/-- An open subset with an open complement is closed. -/
lemma isClosed_opens_of_isCompl {Z : Scheme.{u}} {W W' : Z.Opens} (h : IsCompl W W') :
    IsClosed (W : Set Z) := by
  have h1 := TopologicalSpace.Opens.coe_disjoint.2 h.disjoint
  have h2 : (W : Set Z) ∪ W' = Set.univ := congrArg (fun k : Z.Opens ↦ (k : Set Z)) h.sup_eq_top
  rw [(IsCompl.of_eq (Set.disjoint_iff_inter_eq_empty.1 h1) h2).eq_compl]
  exact W'.isOpen.isClosed_compl

/-- The prescribed values are stable under restriction. -/
lemma map_mem_tracePairs [IsFinite q] [Flat q] {V V' : X.Etale} (f : V' ⟶ V)
    {r : G.obj.obj (op (q.etaleBaseChange.obj V))} {s : F.obj.obj (op V)}
    (h : (r, s) ∈ tracePairs u V) :
    (G.obj.map (q.etaleBaseChange.map f).op r, F.obj.map f.op s) ∈ tracePairs u V' := by
  let T := (tracePairs u V').comap
    ((G.obj.map (q.etaleBaseChange.map f).op).hom.prodMap (F.obj.map f.op).hom)
  refine (AddSubgroup.closure_le T).2 ?_ h
  rintro ⟨r, _⟩ ⟨W, W', hW, d, s, hd, h1, h2, rfl⟩
  refine AddSubgroup.subset_closure ⟨(q.etaleBaseChange.map f).left ⁻¹ᵁ W,
    (q.etaleBaseChange.map f).left ⁻¹ᵁ W', ?_, d, F.obj.map f.op s, fun v ↦ ?_, ?_, ?_, ?_⟩
  · exact hW.map (TopologicalSpace.Opens.comap (q.etaleBaseChange.map f).left.base.hom)
  · exact (finrank_preimage (MorphismProperty.Over.w f) (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _) W (isClosed_opens_of_isCompl hW) v).trans (hd _)
  · have h3 := map_eq_of_forall_mem G (etaleOpen.ι _ _ ≫ q.etaleBaseChange.map f)
      (fun z : ((q.etaleBaseChange.map f).left ⁻¹ᵁ W).toScheme ↦ z.2) h1
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply] at h3
    exact h3.trans (congrArg _ (NatTrans.naturality_apply u.hom f.op s).symm)
  · have h3 := map_eq_of_forall_mem G (etaleOpen.ι _ _ ≫ q.etaleBaseChange.map f)
      (fun z : ((q.etaleBaseChange.map f).left ⁻¹ᵁ W').toScheme ↦ z.2)
      (h2.trans (map_zero (G.obj.map (etaleOpen.ι _ W').op).hom).symm)
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, map_zero, map_zero] at h3
    exact h3
  · exact map_nsmul (F.obj.map f.op).hom d s

/-- The members of a partition have open complements. -/
lemma isCompl_iSup_ne {Z : Scheme.{u}} {ι : Type*} {W : ι → Z.Opens} (hW : ⨆ i, W i = ⊤)
    (hW' : Pairwise (Function.onFun Disjoint W)) (i : ι) :
    IsCompl (W i) (⨆ (j) (_ : j ≠ i), W j) := by
  refine ⟨disjoint_iSup₂_iff.2 fun j hj ↦ hW' hj.symm, codisjoint_iff.2 (top_unique ?_)⟩
  rw [← hW]
  refine iSup_le fun j ↦ ?_
  obtain rfl | hj := eq_or_ne j i
  · exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)

/-- Let `G` be the inverse image of `F`. Locally every section of `G` over `V ×_X Y` has a
prescribed trace. -/
theorem exists_mem_tracePairs [IsFinite q] [Flat q] [LocallyOfFinitePresentation q]
    (hu : IsIso (((q.etaleBaseChange.sheafAdjunctionContinuous
      AddCommGrpCat.{u} _ _).homEquiv F G).symm u))
    (V : X.Etale) (r : G.obj.obj (op (q.etaleBaseChange.obj V))) (v : V.left) :
    ∃ (V' : X.Etale) (e : V' ⟶ V), v ∈ Set.range e.left ∧
      ∃ s, (G.obj.map (q.etaleBaseChange.map e).op r, s) ∈ tracePairs u V' := by
  obtain ⟨V₁, e₁, ι, _, W, s, ⟨a, rfl⟩, hW, hW', h⟩ := exists_partition_eq hu V r v
  cases nonempty_fintype ι
  have hc (i : ι) := isClosed_opens_of_isCompl (isCompl_iSup_ne hW hW' i)
  let d (i : ι) : V₁.left → ℕ := ((W i).ι ≫ pullback.fst V₁.hom q).finrank
  have hd (i : ι) : IsLocallyConstant (d i) := isLocallyConstant_finrank_opens (W i) (hc i)
  let O : V₁.left.Opens := ⟨⋂ i, {b | d i b = d i a},
    isOpen_iInter_of_finite fun i ↦ (hd i).isOpen_fiber _⟩
  let j : etaleOpen V₁ O ⟶ V₁ := etaleOpen.ι V₁ O
  let g := (q.etaleBaseChange.map j).left
  have hW₂ : ⨆ i, g ⁻¹ᵁ W i = ⊤ := (Scheme.Hom.preimage_iSup g W).symm.trans
    ((congrArg (g ⁻¹ᵁ ·) hW).trans (Scheme.Hom.preimage_top g))
  have hc₂ (i : ι) : IsCompl (g ⁻¹ᵁ W i) (g ⁻¹ᵁ ⨆ (j) (_ : j ≠ i), W j) :=
    (isCompl_iSup_ne hW hW' i).map (TopologicalSpace.Opens.comap g.base.hom)
  choose b hb hb' using fun i ↦ exists_extend_zero G (hc₂ i)
    (u.hom.app (op (etaleOpen V₁ O)) (F.obj.map j.op (s i)))
  have hr : G.obj.map (q.etaleBaseChange.map (j ≫ e₁)).op r = ∑ i, b i := by
    refine eq_of_forall_etaleOpen G hW₂ fun k ↦ ?_
    have h1 (i : ι) (hi : i ≠ k) : G.obj.map (etaleOpen.ι _ (g ⁻¹ᵁ W k)).op (b i) = 0 := by
      refine (map_eq_of_forall_mem G (etaleOpen.ι _ (g ⁻¹ᵁ W k))
        (W := g ⁻¹ᵁ ⨆ (j) (_ : j ≠ i), W j) (fun z ↦ ?_)
        ((hb' i).trans (map_zero (G.obj.map (etaleOpen.ι _ _).op).hom).symm)).trans (map_zero _)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, TopologicalSpace.Opens.mem_iSup.2 ⟨hi.symm, z.2⟩⟩
    rw [map_sum, Fintype.sum_eq_single k h1, hb, Functor.map_comp, op_comp, Functor.map_comp_apply]
    have h2 := map_eq_of_forall_mem G (etaleOpen.ι _ (g ⁻¹ᵁ W k) ≫ q.etaleBaseChange.map j)
      (fun z : (g ⁻¹ᵁ W k).toScheme ↦ z.2) (h k)
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply] at h2
    exact h2.trans (congrArg _ (NatTrans.naturality_apply u.hom j.op (s k)).symm)
  refine ⟨_, j ≫ e₁, ⟨⟨a, Set.mem_iInter.2 fun _ ↦ rfl⟩, rfl⟩,
    ∑ i, d i a • F.obj.map j.op (s i), ?_⟩
  rw [hr, prod_mk_sum]
  refine AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.subset_closure
    ⟨_, _, hc₂ i, d i a, _, fun v ↦ ?_, hb i, hb' i, rfl⟩
  exact (finrank_preimage (MorphismProperty.Over.w j) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) (W i) (hc i) v).trans (Set.mem_iInter.1 v.2 i)

/-- Let `G` be the inverse image of `F` along a finite flat morphism of finite presentation. There
is at most one trace `q_* G ⟶ F`. -/
theorem IsTrace.eq [IsFinite q] [Flat q] [LocallyOfFinitePresentation q]
    (hu : IsIso (((q.etaleBaseChange.sheafAdjunctionContinuous
      AddCommGrpCat.{u} _ _).homEquiv F G).symm u))
    {t t' : (etalePush q).obj G ⟶ F} (ht : IsTrace q u t) (ht' : IsTrace q u t') : t = t' := by
  ext V r
  let R : Sieve V.unop :=
    { arrows V' f := F.obj.map f.op (t.hom.app V r) = F.obj.map f.op (t'.hom.app V r)
      downward_closed := by
        intro V' V'' f hf g
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hf] }
  have hR : R ∈ X.smallEtaleTopology V.unop := by
    refine (mem_smallEtaleTopology_iff _).2 fun v ↦ ?_
    obtain ⟨V', e, hv, s, hs⟩ := exists_mem_tracePairs hu V.unop r v
    refine ⟨V', e, ?_, hv⟩
    exact (NatTrans.naturality_apply t.hom e.op r).symm.trans ((ht.apply_eq hs).trans
      ((ht'.apply_eq hs).symm.trans (NatTrans.naturality_apply t'.hom e.op r)))
  exact (isSheafFor_forget F hR).isSeparatedFor.ext fun V' f hf ↦ hf

open scoped Classical in
/-- The germs of the prescribed traces of a section `r` are additive functions of `r`. -/
lemma exists_toPresheafFiber_eq [IsFinite q] [Flat q]
    (hu : IsIso (((q.etaleBaseChange.sheafAdjunctionContinuous
      AddCommGrpCat.{u} _ _).homEquiv F G).symm u))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {x : Spec (.of Ω) ⟶ X} {V : X.Etale}
    (v : (pointSmallEtale x).fiber.obj V) :
    ∃ T : G.obj.obj (op (q.etaleBaseChange.obj V)) →+
        ((pointSmallEtale x).presheafFiber.obj F.obj : AddCommGrpCat.{u}),
      ∀ r s, (r, s) ∈ tracePairs u V → T r = (pointSmallEtale x).toPresheafFiber V v F.obj s := by
  cases nonempty_fintype {y : Spec (.of Ω) ⟶ Y // y ≫ q = x}
  obtain ⟨m, hm⟩ := exists_multiplicity q x
  let e (y : {y : Spec (.of Ω) ⟶ Y // y ≫ q = x}) :=
    AddEquiv.ofBijective (stalkPullback u y.2).hom (bijective_stalkPullback hu y.2)
  let T : G.obj.obj (op (q.etaleBaseChange.obj V)) →+
      ((pointSmallEtale x).presheafFiber.obj F.obj : AddCommGrpCat.{u}) :=
    ∑ y, m y • (e y).symm.toAddMonoidHom.comp
      ((pointSmallEtale y.1).toPresheafFiber _ (geomLift y.2 v) G.obj).hom
  let T' := AddMonoidHom.eqLocus (T.comp (AddMonoidHom.fst _ (F.obj.obj (op V))))
    (((pointSmallEtale x).toPresheafFiber V v F.obj).hom.comp
      (AddMonoidHom.snd (G.obj.obj (op (q.etaleBaseChange.obj V))) _))
  refine ⟨T, fun r s h ↦ (AddSubgroup.closure_le T').2 ?_ h⟩
  rintro ⟨r, _⟩ ⟨W, W', hW, d, s, hd, h1, h2, rfl⟩
  change T r = (pointSmallEtale x).toPresheafFiber V v F.obj (d • s)
  let v₀ : Spec (.of Ω) ⟶ V.left := v.left
  have hv₀ : v₀ ≫ V.hom = x := Over.w v
  have h3 (y : {y : Spec (.of Ω) ⟶ Y // y ≫ q = x}) :
      m y • (e y).symm ((pointSmallEtale y.1).toPresheafFiber _ (geomLift y.2 v) G.obj r) =
        if pullback.lift v₀ y.1 (hv₀.trans y.2.symm) default ∈ W then
          m y • (pointSmallEtale x).toPresheafFiber V v F.obj s else 0 := by
    split_ifs with hy
    · refine congrArg (m y • ·) ((e y).symm_apply_eq.2 ?_)
      exact (toPresheafFiber_eq_of_etaleOpen G _ W hy h1).trans
        (ConcreteCategory.congr_hom (toPresheafFiber_stalkPullback u y.2 V v) s).symm
    · have hy' : (geomLift y.2 v).left (default : Spec (.of Ω)) ∈ W' :=
        (hW.sup_eq_top.ge (Set.mem_univ _)).resolve_left hy
      have h4 := toPresheafFiber_eq_of_etaleOpen G (geomLift y.2 v) W' hy'
        (h2.trans (map_zero (G.obj.map (etaleOpen.ι _ W').op).hom).symm)
      refine (congrArg (m y • (e y).symm ·) (h4.trans (map_zero _))).trans ?_
      rw [map_zero, smul_zero]
  have hT : T r = ∑ y, m y • (e y).symm
      ((pointSmallEtale y.1).toPresheafFiber _ (geomLift y.2 v) G.obj r) :=
    AddMonoidHom.finsetSum_apply _ _ _
  rw [hT, Finset.sum_congr rfl fun y _ ↦ h3 y, ← Finset.sum_filter, ← Finset.sum_smul, map_nsmul]
  exact congrArg (· • _) ((hm v₀ hv₀ W (isClosed_opens_of_isCompl hW)).symm.trans (hd _))

/-- The prescribed trace of a section is determined by the section. -/
lemma eq_zero_of_mem_tracePairs [IsFinite q] [Flat q]
    (hu : IsIso (((q.etaleBaseChange.sheafAdjunctionContinuous
      AddCommGrpCat.{u} _ _).homEquiv F G).symm u))
    {V : X.Etale} {s : F.obj.obj (op V)} (h : (0, s) ∈ tracePairs u V) : s = 0 := by
  let R : Sieve V :=
    { arrows V' f := F.obj.map f.op s = F.obj.map f.op 0
      downward_closed := by
        intro V' V'' f hf g
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hf] }
  have hR : R ∈ X.smallEtaleTopology V := by
    refine (mem_smallEtaleTopology_iff _).2 fun v ↦ ?_
    obtain ⟨Ω, _, _, w, rfl⟩ := exists_geometricPoint v
    let v : (pointSmallEtale (w ≫ V.hom)).fiber.obj V := Over.homMk w rfl
    obtain ⟨T, hT⟩ := exists_toPresheafFiber_eq hu v
    obtain ⟨V', f, v', hv', hf⟩ := ((pointSmallEtale (w ≫ V.hom)).toPresheafFiber_eq_iff' V v s 0).1
      ((hT 0 s h).symm.trans ((map_zero T).trans (map_zero _).symm))
    exact ⟨V', f, hf, v'.left (default : Spec (.of Ω)),
      congrArg (fun k ↦ k.left (default : Spec (.of Ω))) hv'⟩
  exact (isSheafFor_forget F hR).isSeparatedFor.ext fun V' f hf ↦ hf

variable (u) in
/-- Let `q : Y ⟶ X` be finite, flat and of finite presentation, and let `u : F ⟶ q_* G` make `G` the
inverse image of the étale sheaf `F`. There is exactly one trace `q_* G ⟶ F`. -/
theorem existsUnique_isTrace [IsFinite q] [Flat q] [LocallyOfFinitePresentation q]
    (hu : IsIso (((q.etaleBaseChange.sheafAdjunctionContinuous
      AddCommGrpCat.{u} _ _).homEquiv F G).symm u)) : ∃! t, IsTrace q u t := by
  obtain ⟨t, ht⟩ := exists_hom_of_forall_exists (P := ((etalePush q).obj G).obj) (F := F)
    (fun V ↦ tracePairs u V) (fun V V' f r s h ↦ map_mem_tracePairs f h)
    (fun V s h ↦ eq_zero_of_mem_tracePairs hu h) fun V r ↦ by
      let R : Sieve V :=
        { arrows V' f := ∃ s, (((etalePush q).obj G).obj.map f.op r, s) ∈ tracePairs u V'
          downward_closed := by
            rintro V' V'' f ⟨s, hs⟩ g
            refine ⟨F.obj.map g.op s, ?_⟩
            rw [op_comp, Functor.map_comp_apply]
            exact map_mem_tracePairs g hs }
      refine ⟨R, (mem_smallEtaleTopology_iff _).2 fun v ↦ ?_, fun V' f hf ↦ hf⟩
      obtain ⟨V', e, hv, hs⟩ := exists_mem_tracePairs hu V r v
      exact ⟨V', e, hs, hv⟩
  have ht' : IsTrace q u ⟨t⟩ := fun V W W' hW d hd s r h1 h2 ↦
    ht V r _ (AddSubgroup.subset_closure ⟨W, W', hW, d, s, hd, h1, h2, rfl⟩)
  exact ⟨⟨t⟩, ht', fun t'' h ↦ h.eq hu ht'⟩

end ComplementaryLemmas
