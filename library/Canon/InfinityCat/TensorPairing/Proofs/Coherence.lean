import Canon.InfinityCat.TensorPairing.Proofs.FreeComparison
import Canon.InfinityCat.TensorPairing.Proofs.Transpose

/-!
# Restriction along a pairing that is free on free objects

Let `F ⊣ U` be an adjunction over a base between `M` and `T`, `J ⊣ J'` one between `Z` and `L`,
`act : Z ⟶ M` and `P : L ⟶ T` maps over the base, and `θ` a natural equivalence over it from
`J' ≫ act` to `P ≫ U` whose composites with the unit are universal arrows to `U`.  Then restriction
along `P` matches the free objects of the sections on `T` and on `L`, so that it is an equivalence
under the hypotheses of the free comparison.  For left modules `M` is the module, `T` the modules
in it, `Z` the pairs of an object of the algebra and one of the module and `L` those of a module
and an object (Lurie, *Higher algebra*, Theorem 4.8.4.6).

## Main results

* `InfinityCat.isEquivalence_sectionsPrecomposition_of_adjunctions`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

open SSet.Truncated (HomotopyCategory)

/-- The transformation of a component of restriction along a transformation over the base. -/
theorem uncurry_component_sectionsPrecompTransformation {M N E B : SSet.{u}} {π : E ⟶ B}
    {m : M ⟶ B} {n : N ⟶ B} {P : (M ⟶ E) → Prop} {Q : (N ⟶ E) → Prop} (h : M ⊗ Δ[1] ⟶ N)
    (hh : h ≫ n = fst M Δ[1] ≫ m)
    (hPQ : ∀ (v : (Δ[1] : SSet.{u}) _⦋0⦌) (G : N ⟶ E), G ≫ π = n → Q G →
      P ((lift (𝟙 M) (SSet.const v) ≫ h) ≫ G))
    (d : (sectionsWith π n Q : SSet.{u}) _⦋0⦌) :
    uncurry ((lift (SSet.const d) (𝟙 Δ[1]) ≫ sectionsPrecompTransformation h hh hPQ) ≫
        (sectionsWith π m P).ι) = h ≫ (homVertexEquiv N E).symm d.1 := by
  rw [Category.assoc, sectionsPrecompTransformation_ι, lift_whiskerRight_assoc, const_comp,
    precompTransformation, uncurry_natural_left, uncurry_curry]
  ext d ⟨a, t⟩
  rfl

/-- The map of a restricted section. -/
theorem homVertexEquiv_symm_sectionsPrecomposition {M N E B : SSet.{u}} {π : E ⟶ B}
    {m : M ⟶ B} {n : N ⟶ B} {P : (M ⟶ E) → Prop} {Q : (N ⟶ E) → Prop} {F : M ⟶ N}
    (hF : F ≫ n = m) (hPQ : ∀ G : N ⟶ E, G ≫ π = n → Q G → P (F ≫ G))
    (x : (sectionsWith π n Q : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv M E).symm ((sectionsPrecomposition hF hPQ).app _ x).1 =
      F ≫ (homVertexEquiv N E).symm x.1 := by
  rw [Equiv.symm_apply_eq, ← HigherCat.pre_app_homVertexEquiv, Equiv.apply_symm_apply]
  rfl

variable {B E : SSet.{u}} [Quasicategory B] {π : E ⟶ B} [InnerFibration π]
  {M₀ T₀ Z₀ L₀ : SSet.QCat.{u}} {mM : M₀.obj ⟶ B} {mT : T₀.obj ⟶ B} {mZ : Z₀.obj ⟶ B}
  {mL : L₀.obj ⟶ B} [InnerFibration mM] [InnerFibration mT]
  {F : M₀ ⟶ T₀} {U : T₀ ⟶ M₀} {adj : Adjunction F U} {J : Z₀ ⟶ L₀} {J' : L₀ ⟶ Z₀}
  {adjJ : Adjunction J J'} {act : Z₀.obj ⟶ M₀.obj} {P : L₀.obj ⟶ T₀.obj}
  {PM : (M₀.obj ⟶ E) → Prop} {PT : (T₀.obj ⟶ E) → Prop} {PZ : (Z₀.obj ⟶ E) → Prop}
  {PL : (L₀.obj ⟶ E) → Prop}

/-- **Restriction along a pairing that is free on free objects is an equivalence** when
restriction along the action is one, the restrictions to free objects are conservative and the
colimits of the comparison of conservative functors exist and are preserved. -/
theorem isEquivalence_sectionsPrecomposition_of_adjunctions
    (hadj : adj.IsOver mM mT) (hadjJ : adjJ.IsOver mZ mL)
    (hact : act ≫ mM = mZ) (hP : P ≫ mT = mL)
    (hF : ∀ H, H ≫ π = mT → PT H → PM (F.hom ≫ H))
    (hU : ∀ H, H ≫ π = mM → PM H → PT (U.hom ≫ H))
    (hJ : ∀ H, H ≫ π = mL → PL H → PZ (J.hom ≫ H))
    (hJ' : ∀ H, H ≫ π = mZ → PZ H → PL (J'.hom ≫ H))
    (hA : ∀ H, H ≫ π = mM → PM H → PZ (act ≫ H))
    (hPr : ∀ H, H ≫ π = mT → PT H → PL (P ≫ H))
    {θ : L₀.obj ⊗ Δ[1] ⟶ M₀.obj} (hθ : θ ≫ mM = fst _ _ ≫ mL)
    (hθ₀ : ι₀ ≫ θ = J'.hom ≫ act) (hθ₁ : ι₁ ≫ θ = P ≫ U.hom)
    (hθi : IsInvertibleTransformation θ)
    (hfree : ∀ (z : Z₀.obj _⦋0⦌)
      (a : Edge (act.app _ z) (act.app _ (J'.hom.app _ (J.hom.app _ z))))
      (b : Edge (act.app _ (J'.hom.app _ (J.hom.app _ z)))
        (U.hom.app _ (P.app _ (J.hom.app _ z))))
      (e : Edge (act.app _ z) (U.hom.app _ (P.app _ (J.hom.app _ z)))),
      a.edge = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ adjJ.unit ≫ act) →
      b.edge = SSet.yonedaEquiv (lift (SSet.const (J.hom.app _ z)) (𝟙 Δ[1]) ≫ θ) →
      HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
          HomotopyCategory.homMk e.toTruncated →
      IsUniversalArrow U.hom e)
    (ha : IsEquivalence (sectionsPrecomposition (P := PZ) (Q := PM) (π := π) hact hA))
    (hcons : IsConservative (sectionsPrecomposition (P := PM) (Q := PT) (π := π) hadj.1 hF))
    (hcons' : IsConservative (sectionsPrecomposition (P := PZ) (Q := PL) (π := π) hadjJ.1 hJ))
    (hT : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (sectionsWith π mT PT : SSet.{u}))
    (hTseq : HasColimitsOfShape natNerve.{u} (sectionsWith π mT PT : SSet.{u}))
    (hL : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (sectionsWith π mL PL : SSet.{u}))
    (hLseq : HasColimitsOfShape natNerve.{u} (sectionsWith π mL PL : SSet.{u}))
    (hZseq : HasColimitsOfShape natNerve.{u} (sectionsWith π mZ PZ : SSet.{u}))
    (hR : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u})
      (sectionsPrecomposition (P := PL) (Q := PT) (π := π) hP hPr))
    (hRseq : PreservesColimitsOfShape natNerve.{u}
      (sectionsPrecomposition (P := PL) (Q := PT) (π := π) hP hPr))
    (hJseq : PreservesColimitsOfShape natNerve.{u}
      (sectionsPrecomposition (P := PZ) (Q := PL) (π := π) hadjJ.1 hJ)) :
    IsEquivalence (sectionsPrecomposition (P := PL) (Q := PT) (π := π) hP hPr) := by
  have : Quasicategory M₀.obj := M₀.property
  have : Quasicategory T₀.obj := T₀.property
  -- the action and the two composites with the pairing, as sections of the module
  let x := sectionVertex (π := mM) (P := fun _ => True) act hact trivial
  let w := sectionVertex (π := mM) (P := fun _ => True) (J.hom ≫ J'.hom ≫ act)
    (by rw [Category.assoc, Category.assoc, hact, hadjJ.2.1, hadjJ.1]) trivial
  let y := sectionVertex (π := mT) (P := fun _ => True) (J.hom ≫ P)
    (by rw [Category.assoc, hP, hadjJ.1]) trivial
  let postU : (sectionsWith mT mZ (fun _ => True) : SSet.{u}) ⟶
      (sectionsWith mM mZ (fun _ => True) : SSet.{u}) :=
    sectionsPostcomposition hadj.2.1 fun _ _ _ => trivial
  have hx : (homVertexEquiv Z₀.obj M₀.obj).symm x.1 = act :=
    homVertexEquiv_symm_sectionVertex ..
  have hy : (homVertexEquiv Z₀.obj T₀.obj).symm y.1 = J.hom ≫ P :=
    homVertexEquiv_symm_sectionVertex ..
  have hw : (homVertexEquiv Z₀.obj M₀.obj).symm w.1 = J.hom ≫ J'.hom ≫ act :=
    homVertexEquiv_symm_sectionVertex ..
  have hUy : (homVertexEquiv Z₀.obj M₀.obj).symm (postU.app _ y).1 = J.hom ≫ P ≫ U.hom := by
    rw [homVertexEquiv_symm_sectionsPostcomposition, hy, Category.assoc]
  obtain ⟨n', hn'⟩ := exists_sectionEdge (x := x) (y := w) (adjJ.unit ≫ act)
    (by rw [Category.assoc, hact, hadjJ.2.2.1])
    (by rw [← Category.assoc, adjJ.ι₀_unit, Category.id_comp, hx])
    (by rw [← Category.assoc, adjJ.ι₁_unit, Category.assoc, hw])
  obtain ⟨t, ht⟩ := exists_sectionEdge (x := w) (y := postU.app _ y) ((J.hom ▷ Δ[1]) ≫ θ)
    (by rw [Category.assoc, hθ, whiskerRight_fst_assoc, hadjJ.1])
    (by rw [ι₀_comp_assoc, hθ₀, hw]) (by rw [ι₁_comp_assoc, hθ₁, hUy])
  let SM : SSet.{u} := sectionsWith mM mZ fun _ => True
  have : Quasicategory SM := inferInstanceAs (Quasicategory (sectionsWith mM mZ _ : SSet.{u}))
  let n₂ := HomotopyCategory.homMk n'.toTruncated
  let t₂ := HomotopyCategory.homMk t.toTruncated
  obtain ⟨κ, hκ⟩ := TwoCells.exists_homMk_eq (n₂ ≫ t₂)
  -- transposed along the adjunction it compares the two free objects
  obtain ⟨n, ψ, hn, hψ, heq⟩ := hadj.exists_transpose κ fun z e he => by
    have hact' : ((homVertexEquiv Z₀.obj M₀.obj).symm x.1).app _ z = act.app _ z := by rw [hx]
    have hUy' : U.hom.app _ (((homVertexEquiv Z₀.obj T₀.obj).symm y.1).app _ z) =
        U.hom.app _ (P.app _ (J.hom.app _ z)) := by rw [hy]; rfl
    have hw' : ((homVertexEquiv Z₀.obj M₀.obj).symm w.1).app _ z =
        act.app _ (J'.hom.app _ (J.hom.app _ z)) := by rw [hw]; rfl
    have hUy'' : ((homVertexEquiv Z₀.obj M₀.obj).symm (postU.app _ y).1).app _ z =
        U.hom.app _ (P.app _ (J.hom.app _ z)) := by rw [hUy]; rfl
    let e' : Edge (act.app _ z) (U.hom.app _ (P.app _ (J.hom.app _ z))) :=
      Edge.mk e.edge (e.src_eq.trans hact') (e.tgt_eq.trans hUy')
    let a : Edge (act.app _ z) (act.app _ (J'.hom.app _ (J.hom.app _ z))) :=
      Edge.mk (edgeComponent n' z).edge ((edgeComponent n' z).src_eq.trans hact')
        ((edgeComponent n' z).tgt_eq.trans hw')
    let b : Edge (act.app _ (J'.hom.app _ (J.hom.app _ z)))
        (U.hom.app _ (P.app _ (J.hom.app _ z))) :=
      Edge.mk (edgeComponent t z).edge ((edgeComponent t z).src_eq.trans hw')
        ((edgeComponent t z).tgt_eq.trans hUy'')
    have hu : IsUniversalArrow U.hom e' := by
      refine hfree z a b e' ?_ ?_ ?_
      · change SSet.yonedaEquiv _ = _
        rw [hn']
      · change SSet.yonedaEquiv _ = _
        rw [ht, ← Category.assoc]
        refine congrArg (fun φ => SSet.yonedaEquiv (φ ≫ θ))
          (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
      · refine (homMk_comp_eq_of_edge_eq (a₁ := a) (b₁ := b) (c₁ := e')
          (d₁ := Edge.id _) (c := edgeComponent κ z) (d := Edge.id _) ?_ rfl rfl he ?_).trans ?_
        · exact (homMk_edgeComponent_comp hκ.symm z).trans
            ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm
        · rw [Edge.id_edge, Edge.id_edge, hUy'']
        · exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
    intro z'
    obtain ⟨φ, hφ⟩ := (hu.of_edge_eq (d' := ((homVertexEquiv Z₀.obj T₀.obj).symm y.1).app _ z)
      (by rw [hy]; rfl) (e' := Edge.mk e.edge (e.src_eq.trans hact') e.tgt_eq) rfl
      |>.of_edge_eq_of_eq hact'.symm (e' := e) rfl) z'
    exact ⟨φ, hφ⟩
  have hψ₀ : ι₀ ≫ edgeFamily ψ = act ≫ F.hom := by
    rw [ι₀_edgeFamily, homVertexEquiv_symm_sectionsPostcomposition, hx]
  have hψ₁ : ι₁ ≫ edgeFamily ψ = J.hom ≫ P := (ι₁_edgeFamily ψ).trans hy
  let h := sectionsPrecompTransformation (π := π) (n := mT) (Q := PT) (P := PZ) (edgeFamily ψ)
    (edgeFamily_comp ψ) fun v G hG hQ => forall_lift_const_one (R := fun φ => PZ (φ ≫ G)) _
      (by rw [hψ₀, Category.assoc]
          exact hA _ (by rw [Category.assoc, hG, hadj.1]) (hF G hG hQ))
      (by rw [hψ₁, Category.assoc]
          exact hJ _ (by rw [Category.assoc, hG, hP]) (hPr G hG hQ)) v
  have h₀ : ι₀ ≫ h = sectionsPrecomposition hadj.1 hF ≫ sectionsPrecomposition hact hA := by
    rw [← cancel_mono (sectionsWith π mZ PZ).ι, Category.assoc, sectionsPrecompTransformation_ι,
      ι₀_comp_assoc, show (ι₀ : (ihom T₀.obj).obj E ⟶ _) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from rfl,
      lift_const_precompTransformation,
      show lift (𝟙 Z₀.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ edgeFamily ψ =
        act ≫ F.hom from hψ₀, MonoidalClosed.pre_map]
    rfl
  have h₁ : ι₁ ≫ h = sectionsPrecomposition hP hPr ≫ sectionsPrecomposition hadjJ.1 hJ := by
    rw [← cancel_mono (sectionsWith π mZ PZ).ι, Category.assoc, sectionsPrecompTransformation_ι,
      ι₁_comp_assoc, show (ι₁ : (ihom T₀.obj).obj E ⟶ _) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from rfl,
      lift_const_precompTransformation,
      show lift (𝟙 Z₀.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ edgeFamily ψ =
        J.hom ≫ P from hψ₁, MonoidalClosed.pre_map]
    rfl
  have hE : Quasicategory E := quasicategory_of_innerFibration π
  have hinv : ∀ {X : SSet.{u}} {φ : X ⊗ Δ[1] ⟶ M₀.obj} (G : M₀.obj ⟶ E),
      IsInvertibleTransformation φ → IsInvertibleTransformation (φ ≫ G) := fun G hφ k =>
    isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map G) (by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl) ((hφ k).map G)
  have hcomp : ∀ (d : (sectionsWith π mT PT : SSet.{u}) _⦋0⦌)
      (η : Edge ((sectionsPrecomposition hadj.1 hF ≫ sectionsPrecomposition hact hA).app _ d)
        ((sectionsPrecomposition (P := PL) hP hPr ≫
          sectionsPrecomposition (P := PZ) hadjJ.1 hJ).app _ d)),
      edgeFamily η = edgeFamily ψ ≫ (homVertexEquiv T₀.obj E).symm d.1 →
      η.edge = SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ h) := fun d η hη => by
    refine SSet.yonedaEquiv.symm.injective ((cancel_mono (sectionsWith π mZ PZ).ι).1
      (uncurry_injective ?_))
    rw [Equiv.symm_apply_apply, uncurry_component_sectionsPrecompTransformation]
    exact hη
  have hh : IsInvertibleTransformation h := fun d => by
    obtain ⟨η, hη⟩ := exists_sectionEdge
      (x := (sectionsPrecomposition hadj.1 hF ≫ sectionsPrecomposition hact hA).app _ d)
      (y := (sectionsPrecomposition (P := PL) hP hPr ≫
          sectionsPrecomposition (P := PZ) hadjJ.1 hJ).app _ d)
      (edgeFamily ψ ≫ (homVertexEquiv T₀.obj E).symm d.1)
      (by rw [Category.assoc, (sectionsWith_vertex d).1, edgeFamily_comp])
      (by rw [← Category.assoc, hψ₀, NatTrans.comp_app_apply,
        homVertexEquiv_symm_sectionsPrecomposition, homVertexEquiv_symm_sectionsPrecomposition,
        Category.assoc])
      (by rw [← Category.assoc, hψ₁, NatTrans.comp_app_apply,
        homVertexEquiv_symm_sectionsPrecomposition, homVertexEquiv_symm_sectionsPrecomposition,
        Category.assoc])
    refine isInvertibleEdge_of_edge_eq (f := η) (hcomp d η hη)
      (isInvertibleEdge_of_edgeFamily η ?_)
    rw [hη]
    exact fun k => isInvertibleEdge_of_edge_eq
      (f := (Edge.mk' _).map ((homVertexEquiv T₀.obj E).symm d.1)) (by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl)
      ((hψ k).map _)
  refine isEquivalence_of_free_comparison ha h₀ h₁ hh hcons hcons' (fun k => ?_) hT hTseq hL hLseq
    hZseq hR hRseq hJseq
  obtain ⟨e₁, he₁, he₁K⟩ := hadj.exists_isUniversalArrow_restriction hF hU k
  obtain ⟨e', he', he'K⟩ := hadjJ.exists_isUniversalArrow_restriction hJ hJ'
    ((sectionsPrecomposition hact hA).app _ k)
  let K := (homVertexEquiv M₀.obj E).symm k.1
  have hK : K ≫ π = mM := (sectionsWith_vertex k).1
  let d := (sectionsPrecomposition (P := PT) hadj.2.1 hU).app _ k
  have hd : (homVertexEquiv T₀.obj E).symm d.1 = U.hom ≫ K :=
    homVertexEquiv_symm_sectionsPrecomposition ..
  obtain ⟨η, hη⟩ := exists_sectionEdge
    (x := (sectionsPrecomposition hadj.1 hF ≫ sectionsPrecomposition hact hA).app _ d)
    (y := (sectionsPrecomposition (P := PL) hP hPr ≫
          sectionsPrecomposition (P := PZ) hadjJ.1 hJ).app _ d)
    (edgeFamily ψ ≫ U.hom ≫ K)
    (by rw [Category.assoc, Category.assoc, hK]
        exact (congrArg (edgeFamily ψ ≫ ·) hadj.2.1).trans (edgeFamily_comp ψ))
    (by rw [← Category.assoc, hψ₀, NatTrans.comp_app_apply,
      homVertexEquiv_symm_sectionsPrecomposition, homVertexEquiv_symm_sectionsPrecomposition, hd,
      Category.assoc])
    (by rw [← Category.assoc, hψ₁, NatTrans.comp_app_apply,
      homVertexEquiv_symm_sectionsPrecomposition, homVertexEquiv_symm_sectionsPrecomposition, hd,
      Category.assoc])
  obtain ⟨φ, hφ⟩ := exists_sectionEdge
    (x := (sectionsPrecomposition (P := PL) hadjJ.2.1 hJ').app _
      ((sectionsPrecomposition hact hA).app _ k))
    (y := (sectionsPrecomposition (P := PL) hP hPr).app _ d) (θ ≫ K)
    (by rw [Category.assoc, hK, hθ])
    (by rw [← Category.assoc, hθ₀, homVertexEquiv_symm_sectionsPrecomposition,
      homVertexEquiv_symm_sectionsPrecomposition, Category.assoc])
    (by rw [← Category.assoc, hθ₁, homVertexEquiv_symm_sectionsPrecomposition, hd,
      Category.assoc])
  obtain ⟨e, he⟩ := exists_sectionEdge (x := (sectionsPrecomposition hact hA).app _ k)
    (y := (sectionsPrecomposition (P := PL) hP hPr ≫
          sectionsPrecomposition (P := PZ) hadjJ.1 hJ).app _ d) (edgeFamily κ ≫ K)
    (by rw [Category.assoc, hK, edgeFamily_comp])
    (by rw [← Category.assoc, ι₀_edgeFamily, hx, homVertexEquiv_symm_sectionsPrecomposition])
    (by rw [← Category.assoc, ι₁_edgeFamily, hUy, NatTrans.comp_app_apply,
      homVertexEquiv_symm_sectionsPrecomposition, homVertexEquiv_symm_sectionsPrecomposition, hd,
      Category.assoc, Category.assoc])
  refine ⟨d, e₁, η, _, e', φ, e, hcomp d η (hη.trans (by rw [hd])), he₁, he',
    isInvertibleEdge_of_edgeFamily φ (hφ ▸ hinv K hθi), ?_, ?_⟩
  · refine homMk_comp_eq_of_comp hK heq ?_ ?_ he
    · rw [edgeFamily_map_sectionsPrecomposition, hn, hx, Category.assoc]
      exact congrArg (_ ≫ ·) he₁K
    · exact hη.trans (by rw [edgeFamily_map_sectionsPostcomposition, Category.assoc])
  · refine (TwoCells.nonempty_compStruct_iff _ _ _).2
      (homMk_comp_eq_of_comp hK hκ.symm ?_ ?_ he)
    · rw [hn', Category.assoc]
      refine Eq.trans he'K (congrArg (_ ≫ ·) ?_)
      exact homVertexEquiv_symm_sectionsPrecomposition ..
    · rw [edgeFamily_map_sectionsPrecomposition, hφ, ht, Category.assoc]

end InfinityCat
