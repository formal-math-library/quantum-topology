/-
Split functors of two variables with invertible module part are Cartesian over the algebra part.
-/
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.StableSections.Values
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitSections

/-!
# Cartesian edges over the algebra part

An edge of functors of two variables on split families whose restriction to the module colour is
invertible is Cartesian over the algebra part (Lurie, *Higher algebra*, 4.2.3.2).

## Main results

* `FieldTheoryResults.DefectTriple.isInvertibleEdge_modulePoints_of_square`.
* `FieldTheoryResults.DefectTriple.isCartesianEdge_restrictSplitToAlgebra`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat ChainFactorization InfinityCat.LeftModulesCartesian
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge homMk_square)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E V : SSet.{u}} {p : E ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- The value of a family of maps at an edge, over a vertex of the parameters. -/
theorem uncurry_app_σ {A T W : SSet.{u}} (g : T ⟶ (ihom A).obj W) (e : A _⦋1⦌) (b : T _⦋0⦌) :
    (uncurry g).app (op ⦋1⦌) (e, T.σ 0 b) =
      ((homVertexEquiv A W).symm (g.app _ b)).app (op ⦋1⦌) e := by
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  exact congrArg ((uncurry g).app (op ⦋1⦌)) (Prod.ext rfl (const_app_one b e).symm)

/-- The track at a vertex, among all pairs. -/
theorem splitPairs_cylinderEdge_dropTracks (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) :
    (splitPairs E).app _ (cylinderEdge (dropTracks E) k) =
      (ComposableArrows.mk₁ (toDropModules (familyAt k)).hom, E.σ 0 k.2) := by
  rw [cylinderEdge_dropTracks]
  exact Prod.ext (CategoryTheory.nerveMap_app_mk₁ splitInclusion _) rfl

/-- The projection to a module point, among all pairs. -/
theorem splitPairs_pointEdge (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) (c : ModulePoint k) :
    (splitPairs E).app _ (pointEdge k c).edge =
      (ComposableArrows.mk₁ (toModule (familyAt k) c.down.2).hom, E.σ 0 k.2) :=
  Prod.ext (CategoryTheory.nerveMap_app_mk₁ splitInclusion _) rfl

/-- A split functor of two variables is coCartesian along the tracks. -/
theorem isCoCartesianEdge_track [Quasicategory E] (hp : InnerFibration p)
    {s : ((ihom (nerve SplitFamily.{u} ⊗ E)).obj V) _⦋0⦌}
    (hs : s ∈ coCartesianPairs p q (splitPairs E)) (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) :
    IsCoCartesianEdge q
      (((homVertexEquiv _ V).symm s).app _ (cylinderEdge (dropTracks E) k)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine hs _ ?_ ?_ <;> rw [splitPairs_cylinderEdge_dropTracks]
  · exact isCoCartesianEdge_toDropModules _
  · exact isCoCartesianEdge_σ hp _

/-- A split functor of two variables is coCartesian along the projections to the module points. -/
theorem isCoCartesianEdge_point [Quasicategory E] (hp : InnerFibration p)
    {s : ((ihom (nerve SplitFamily.{u} ⊗ E)).obj V) _⦋0⦌}
    (hs : s ∈ coCartesianPairs p q (splitPairs E)) (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌)
    (c : ModulePoint k) :
    IsCoCartesianEdge q (((homVertexEquiv _ V).symm s).app _ (pointEdge k c).edge) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine hs _ ?_ ?_ <;> rw [splitPairs_pointEdge]
  · exact isCoCartesianEdge_toModule _ _
  · exact isCoCartesianEdge_σ hp _

/-- The second component is a product of quasicategories. -/
theorem quasicategory_moduleValues [InnerFibration q] (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) :
    Quasicategory (moduleValues p q k) :=
  have : Quasicategory (fibre q ((splitProj p).app _ (moduleVertex k)) : SSet.{u}) :=
    quasicategory_fibre q _
  quasicategory_pi _

/-- **An edge of a fibre with coCartesian squares to the module points has invertible second
component.** -/
theorem isInvertibleEdge_modulePoints_of_square [IsSymmetricMonoidal q] {T : SSet.{u}}
    (F : (nerve SplitFamily.{u} ⊗ E) ⊗ T ⟶ V) (hF : F ≫ q = fst _ _ ≫ splitProj p)
    (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) {t t' : T _⦋0⦌} (l : Edge t t')
    (hpoint : ∀ (c : ModulePoint k) (b : T _⦋0⦌),
      IsCoCartesianEdge q (F.app _ ((pointEdge k c).edge, T.σ 0 b)))
    (hmod : V.IsInvertibleEdge
      (F.app _ ((nerve SplitFamily.{u} ⊗ E).σ 0 (moduleVertex k), l.edge)))
    (h : F.app _ ((nerve SplitFamily.{u} ⊗ E).σ 0 k, l.edge) ∈
      (fibre q ((splitProj p).app _ k)).obj (op ⦋1⦌)) :
    (moduleValues p q k).IsInvertibleEdge ((modulePoints (p := p) q k).app _ ⟨_, h⟩) := by
  have hqi := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have := quasicategory_moduleValues (p := p) (q := q) k
  let L := Edge.mk' (X := (fibre q ((splitProj p).app _ k) : SSet.{u})) ⟨_, h⟩
  refine (isInvertibleEdge_iff_edge (L.map (modulePoints (p := p) q k))).1
    (isInvertibleEdge_pi _ fun c => ?_)
  let F₁ := (pairEdge (pointEdge k c) (Edge.id t)).map F
  let F₂ := (pairEdge (Edge.id (moduleVertex k)) l).map F
  let F₃ := (pairEdge (Edge.id k) l).map F
  let F₄ := (pairEdge (pointEdge k c) (Edge.id t')).map F
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk F₁.toTruncated ≫ HomotopyCategory.homMk F₂.toTruncated)
  have hgc : IsCoCartesianEdge q g.edge :=
    IsCoCartesianEdge.comp_of_homMk_eq hqi hg.symm (hpoint c t)
      (isCoCartesianEdge_of_isInvertibleEdge hqi F₂ hmod)
  have hsq : HomotopyCategory.homMk F₃.toTruncated ≫ HomotopyCategory.homMk F₄.toTruncated =
      HomotopyCategory.homMk g.toTruncated :=
    (homMk_square F (pointEdge k c) l).symm.trans hg.symm
  have hm₀ : ((fibre q ((splitProj p).app _ k) : SSet.{u}).δ 1 L.edge).1 = F.app _ (k, t) :=
    F₃.src_eq
  have hm₁ : ((fibre q ((splitProj p).app _ k) : SSet.{u}).δ 0 L.edge).1 = F.app _ (k, t') :=
    F₃.tgt_eq
  let ι := (fibre q ((splitProj p).app _ k)).ι
  let e : Edge ((fibre q ((splitProj p).app _ k) : SSet.{u}).δ 0 L.edge).1
      (F.app _ (moduleVertex k, t')) :=
    Edge.mk F₄.edge (F₄.src_eq.trans hm₁.symm) F₄.tgt_eq
  let g' : Edge ((fibre q ((splitProj p).app _ k) : SSet.{u}).δ 1 L.edge).1
      (F.app _ (moduleVertex k, t')) := Edge.mk g.edge (g.src_eq.trans hm₀.symm) g.tgt_eq
  have hsq' : HomotopyCategory.homMk (L.map ι).toTruncated ≫ HomotopyCategory.homMk e.toTruncated =
      HomotopyCategory.homMk g'.toTruncated := by
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff F₃ F₄ g).2 hsq
    exact HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := L.map ι) (e₁₂ := e) (e₀₂ := g') s.simplex s.d₂ s.d₀ s.d₁).toTruncated
  have hover : q.app _ e.edge = ((pointEdge k c).map (splitProj p)).edge :=
    congrArg (fun φ : _ ⟶ NFin.{u} => φ.app (op ⦋1⦌) ((pointEdge k c).edge, T.σ 0 t')) hF
  have := isInvertibleEdge_transport_of_comp hqi (isAssociatedFunctor_modulePoints k c) L
    (e := e) (g := g') (hpoint c t') hover hsq' hgc
  have hQ : Quasicategory (fibre q ((splitProj p).app _ (moduleVertex k)) : SSet.{u}) :=
    quasicategory_fibre q _
  exact (isInvertibleEdge_iff_edge _).2 this

/-- An edge of symmetric monoidal functors that is invertible has invertible components. -/
theorem isInvertibleEdge_uncurry_app {A W : SSet.{u}} {q : W ⟶ NFin.{u}} {r : A ⟶ NFin.{u}}
    {e : (FunTensor r q : SSet.{u}) _⦋1⦌} (he : (FunTensor r q : SSet.{u}).IsInvertibleEdge e)
    (a : A _⦋0⦌) :
    W.IsInvertibleEdge ((uncurry (FunTensor r q).ι).app (op ⦋1⦌) (A.σ 0 a, e)) :=
  (congrArg W.IsInvertibleEdge (congrArg ((uncurry (FunTensor r q).ι).app (op ⦋1⦌))
    (Prod.ext (const_app_one a e) rfl :
      (lift (SSet.const a) (𝟙 (FunTensor r q : SSet.{u}))).app (op ⦋1⦌) e = (A.σ 0 a, e)))).mp
    (InfinityCat.LocalizationExistence.isInvertibleEdge_app
      (lift (SSet.const a) (𝟙 _) ≫ uncurry (FunTensor r q).ι) he)

variable (p q) in
/-- **Invertible at the module colour is Cartesian over the algebra part.** -/
theorem isCartesianEdge_restrictSplitToAlgebra [IsSymmetricMonoidal q] [Quasicategory E]
    (hp : InnerFibration p) (e : (splitSections p q : SSet.{u}) _⦋1⦌)
    (he : (FunTensor p q : SSet.{u}).IsInvertibleEdge ((restrictSplitToModule p q).app _ e)) :
    SSet.IsCartesianEdge (restrictSplitToAlgebra p q) e := by
  intro n σ τ hσ sq
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have := SectionKan.quasicategory_fullSections q p
    {x | IsSymMonFunctor p q ((homVertexEquiv E V).symm x)}
  let K : SSet.{u} := nerve SplitFamily.{u} ⊗ E
  let K₀ : K.Subcomplex := algebraPart E
  let Hn : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, Fin.last (n + 2)]
  let g₁ : (Hn : SSet.{u}) ⟶ (ihom K).obj V := σ ≫ (splitSections p q).ι
  let g₂ : Δ[n + 2] ⟶ (ihom (K₀ : SSet.{u})).obj V := τ ≫ (algebraSections p q).ι
  have hag : K₀.ι ▷ (Hn : SSet.{u}) ≫ uncurry g₁ = (K₀ : SSet.{u}) ◁ Hn.ι ≫ uncurry g₂ := by
    rw [← SectionKan.uncurry_pre, ← uncurry_natural_left]
    refine congrArg uncurry ?_
    rw [Category.assoc, ← SectionKan.restrict_ι (q := q) (P := coCartesianPairs p q (splitPairs E))
      (Q := coCartesianPairs p q ((algebraPart E).ι ≫ splitPairs E)) (algebraPart E).ι rfl
      (fun _ hs _ e => hs e.1)]
    exact (reassoc_of% sq.w) _
  let D := K₀.unionProd Hn
  let S : (D : SSet.{u}) ⟶ V :=
    (Subcomplex.unionProd.isPushout K₀ Hn).desc (uncurry g₁) (uncurry g₂) hag
  have hS₁ : Subcomplex.unionProd.ι₁ K₀ Hn ≫ S = uncurry g₁ := IsPushout.inl_desc _ _ _ _
  have hS₂ : Subcomplex.unionProd.ι₂ K₀ Hn ≫ S = uncurry g₂ := IsPushout.inr_desc _ _ _ _
  have hsec₁ : uncurry g₁ ≫ q = fst _ _ ≫ splitProj p := by
    have h := uncurry_sections_comp (σ ≫ Subcomplex.homOfLE (inf_le_left :
      splitSections p q ≤ sections q (splitProj p)))
    simpa [g₁] using h
  have hsec₂ : uncurry g₂ ≫ q = fst _ _ ≫ K₀.ι ≫ splitProj p := by
    have h := uncurry_sections_comp (τ ≫ Subcomplex.homOfLE (inf_le_left :
      algebraSections p q ≤ sections q (K₀.ι ≫ splitProj p)))
    simpa [g₂] using h
  have hS : S ≫ q = D.ι ≫ fst _ _ ≫ splitProj p := by
    apply (Subcomplex.unionProd.isPushout K₀ Hn).hom_ext
    · rw [reassoc_of% hS₁, hsec₁, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]
    · rw [reassoc_of% hS₂, hsec₂, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc]
  have hval : ∀ (x : K _⦋1⦌) (t : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (ht : t ∈ Hn.obj (op ⦋1⦌))
      (hm : (x, t) ∈ D.obj (op ⦋1⦌)),
      S.app _ ⟨(x, t), hm⟩ = (uncurry g₁).app (op ⦋1⦌) (x, ⟨t, ht⟩) := fun x t ht hm =>
    congrArg (fun φ => φ.app (op ⦋1⦌) (x, ⟨t, ht⟩)) hS₁
  have hcond : ∀ b : (Hn : SSet.{u}) _⦋0⦌,
      (g₁.app _ b) ∈ coCartesianPairs p q (splitPairs E) := fun b =>
    (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ b).2.2
  have hvert : ∀ b : (Δ[n + 2] : SSet.{u}) _⦋0⦌, b ∈ Hn.obj (op ⦋0⦌) := fun b => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    rw [mem_horn_iff]
    intro h
    obtain ⟨j, hji, hj⟩ : ∃ j : Fin (n + 3), j ≠ i ∧ j ≠ Fin.last (n + 2) := by
      by_cases h0 : i = 0
      · exact ⟨1, by simp [h0], by simp [Fin.ext_iff]⟩
      · exact ⟨0, Ne.symm h0, by simp [Fin.ext_iff]⟩
    rcases h.ge (Set.mem_univ j) with ⟨_, hk⟩ | hk
    · exact hji hk.symm
    · exact hj hk
  have := fun k => quasicategory_moduleValues (p := p) (q := q) k
  have : Quasicategory (nerve SplitFamily.{u} ⊗ E : SSet.{u}) := quasicategory_tensorObj _ E
  obtain ⟨L, hL, hLq⟩ := exists_lift_trackHorn (splitProj p) (dropTracks E)
    (endIncl_zero_dropTracks E) hq K₀ (range_dropTracks_le E)
    (range_endIncl_one_dropTracks_le E) (fun k => moduleValues p q k)
    (fun k => modulePoints (p := p) q k) (fun k => exists_isEquivalence_modulePoints k) S hS
    (fun b => by
      obtain ⟨⟨k, t⟩, hb⟩ := b
      let HD : Δ[1] ⊗ (D : SSet.{u}) ⟶ (D : SSet.{u}) :=
        Subcomplex.lift _ (range_track_le (dropTracks E) K₀ (range_dropTracks_le E) Hn)
      have hv : (HD.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
          (D : SSet.{u}).σ 0 ⟨(k, t), hb⟩)).1 =
          (cylinderEdge (dropTracks E) k, (Δ[n + 2] : SSet.{u}).σ 0 t) :=
        Prod.ext (cylinderEdge_eq_app (dropTracks E) k).symm rfl
      have hm := (HD.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
        (D : SSet.{u}).σ 0 ⟨(k, t), hb⟩)).2
      rw [hv] at hm
      refine (congrArg (IsCoCartesianEdge q) (((cylinderEdge_eq_app (HD ≫ S) _).trans
        (congrArg (S.app _) (Subtype.ext hv : _ = (⟨_, hm⟩ : (D : SSet.{u}) _⦋1⦌)))).trans
          ((hval _ _ (Hn.map _ (hvert t)) hm).trans
            (uncurry_app_σ g₁ _ ⟨t, hvert t⟩)))).mpr ?_
      exact isCoCartesianEdge_track hp (hcond _) k)
    (fun k l hl h hlast => by
      have hlH : l ∈ Hn.obj (op ⦋1⦌) := mem_horn_of_last_le l hl
      have hv := hval ((K).σ 0 k) l hlH
        ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hlH))
      have h' : (uncurry g₁).app (op ⦋1⦌) (K.σ 0 k, ⟨l, hlH⟩) ∈
          (fibre q ((splitProj p).app _ k)).obj (op ⦋1⦌) :=
        (congrArg (fun z => z ∈ (fibre q ((splitProj p).app _ k)).obj (op ⦋1⦌)) hv).mp h
      refine (congrArg (moduleValues p q k).IsInvertibleEdge
        (congrArg ((modulePoints (p := p) q k).app (op ⦋1⦌)) (Subtype.ext hv :
          (⟨_, h⟩ : (fibre q ((splitProj p).app _ k) : SSet.{u}) _⦋1⦌) = ⟨_, h'⟩))).mpr ?_
      refine isInvertibleEdge_modulePoints_of_square (uncurry g₁) hsec₁ k
        (Edge.mk' (X := (Hn : SSet.{u})) ⟨l, hlH⟩) (fun c b => ?_) ?_ h'
      · exact (congrArg (IsCoCartesianEdge q) (uncurry_app_σ g₁ _ b)).mpr
          (isCoCartesianEdge_point hp (hcond b) k c)
      · have hb : (moduleSplitInclusion E).app _ k.2 = moduleVertex k :=
          Prod.ext (InfinityCat.const_app_vertex (K := nerve SplitFamily.{u}) (nerveEquiv.symm moduleColour) k.2) rfl
        have hg : moduleSplitInclusion E ▷ (Hn : SSet.{u}) ≫ uncurry g₁ =
            E ◁ (σ ≫ restrictSplitToModule p q) ≫ uncurry (FunTensor p q).ι := by
          rw [← SectionKan.uncurry_pre, ← uncurry_natural_left]
          refine congrArg uncurry ?_
          simp only [g₁, Category.assoc]
          exact congrArg (σ ≫ ·) (SectionKan.restrict_ι (q := q) _ _ _).symm
        refine (congrArg V.IsInvertibleEdge ?_).mp (isInvertibleEdge_uncurry_app (r := p)
          (e := (σ ≫ restrictSplitToModule p q).app _ ⟨l, hlH⟩) ?_ k.2)
        · refine (congrArg (fun φ => φ.app (op ⦋1⦌) (E.σ 0 k.2, ⟨l, hlH⟩)) hg).symm.trans ?_
          refine congrArg (fun z => (uncurry g₁).app (op ⦋1⦌) (z, ⟨l, hlH⟩)) ?_
          exact (σ_naturality_apply (moduleSplitInclusion E) 0 k.2).trans
            (congrArg _ hb)
        · rcases eq_or_ne (stdSimplex.asOrderHom l 0) (Fin.last (n + 2)) with h0 | h0
          · have hdeg : (⟨l, hlH⟩ : (Hn : SSet.{u}) _⦋1⦌) =
                (Hn : SSet.{u}).σ 0 ((Hn : SSet.{u}).δ 0 ⟨l, hlH⟩) := by
              refine Subtype.ext (DFunLike.ext _ _ fun j => ?_)
              fin_cases j
              · exact h0.trans hlast.symm
              · rfl
            rw [hdeg, σ_naturality_apply]
            exact (isInvertibleEdge_iff_edge (Edge.id _)).1
              (CoreKan.isInvertibleEdge_of_invStruct ((Edge.InvStruct.invStructId _).ofEq rfl))
          · refine (congrArg (FunTensor p q : SSet.{u}).IsInvertibleEdge ?_).mpr he
            refine congrArg ((restrictSplitToModule p q).app (op ⦋1⦌)) ?_
            refine Eq.trans (congrArg (σ.app (op ⦋1⦌)) (Subtype.ext
              (DFunLike.ext _ _ fun j => ?_))) hσ
            fin_cases j
            · refine le_antisymm ?_ (hl 0)
              have := Fin.lt_last_iff_ne_last.2 h0
              exact Fin.le_def.2 (Nat.lt_succ_iff.1 (Fin.lt_def.1 this))
            · exact hlast)
  obtain ⟨g, hg⟩ := exists_hom_sections (π := q) (u := splitProj p) L hLq
  let g₀ := g ≫ (sections q (splitProj p)).ι
  have hg₁ : Hn.ι ≫ g₀ = g₁ := by
    refine uncurry_injective ?_
    rw [uncurry_natural_left, hg, ← hS₁, ← hL, ← Category.assoc, Subcomplex.unionProd.ι₁_ι]
  have hg₂ : g₀ ≫ (pre K₀.ι).app V = g₂ := by
    refine uncurry_injective ?_
    rw [SectionKan.uncurry_pre, hg, ← hS₂, ← hL, ← Category.assoc, Subcomplex.unionProd.ι₂_ι]
  have hr : Subcomplex.range g₀ ≤ splitSections p q := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun b => ?_)
    · rintro d _ ⟨x, rfl⟩
      exact (g.app d x).2
    · exact (congrArg (fun φ : (Hn : SSet.{u}) ⟶ (ihom K).obj V =>
        φ.app _ ⟨b, hvert b⟩ ∈ coCartesianPairs p q (splitPairs E)) hg₁).mpr (hcond ⟨b, hvert b⟩)
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift g₀ hr, ?_, ?_⟩
  · rw [← cancel_mono (splitSections p q).ι, Category.assoc, Subcomplex.lift_ι]
    exact hg₁
  · rw [← cancel_mono (algebraSections p q).ι, Category.assoc, restrictSplitToAlgebra]
    refine (congrArg (Subcomplex.lift g₀ hr ≫ ·) (SectionKan.restrict_ι (q := q)
      (P := coCartesianPairs p q (splitPairs E))
      (Q := coCartesianPairs p q ((algebraPart E).ι ≫ splitPairs E))
      (algebraPart E).ι rfl fun _ hs _ e => hs e.1)).trans ?_
    rw [Subcomplex.lift_ι_assoc]
    exact hg₂

end FieldTheoryResults.DefectTriple

end
